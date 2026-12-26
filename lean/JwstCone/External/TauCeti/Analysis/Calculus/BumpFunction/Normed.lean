/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from https://github.com/TauCetiProject/TauCeti, commit 8da081f38942c3b2b4930ac863f772106d6ef9d8,
-- file TauCeti/Analysis/Calculus/BumpFunction/Normed.lean. Shortened to the declarations needed here, and adapted to Lean 4.35.0.
module

public import Mathlib
public import JwstCone.External.TauCeti.MeasureTheory.Measure.Prod

/-! # Integrals and bounds against normalized smooth bumps -/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set
open scoped ContDiff Topology

namespace ContDiffBump

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]
  [MeasurableSpace E] {c : E} (f : ContDiffBump c)

/-- Normalization cannot enlarge the support, even when the normalizing integral vanishes. -/
theorem support_normed_subset (μ : Measure E) :
    Function.support (f.normed μ) ⊆ ball c f.rOut := by
  rw [← f.support_eq]
  exact fun t ht h ↦ ht (by simp [normed_def, h])

variable {μ : Measure E}

/-- If the bump has integral zero (including the nonintegrable case), its normalization is zero. -/
theorem normed_eq_zero_of_integral_eq_zero (h : ∫ t, f t ∂μ = 0) : f.normed μ = 0 := by
  ext t
  simp [normed_def, h]

/-- The normalized bump is integrable for every measure, since it vanishes when the
original bump is not integrable. -/
theorem integrable_normed' (μ : Measure E) : Integrable (f.normed μ) μ := by
  by_cases h : Integrable f μ
  · exact h.div_const _
  · rw [f.normed_eq_zero_of_integral_eq_zero (integral_undef h)]
    exact integrable_zero _ _ _

/-- A uniform distance bound on the outer ball passes to integrals weighted by a normalized
bump. Only the difference needs to be a.e. strongly measurable. If either weighted function
is nonintegrable, so is the other, and both integrals vanish. -/
theorem dist_integral_normed_smul_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : E → F} {B : ℝ} (hm : AEStronglyMeasurable (fun t ↦ a t - b t) μ)
    (hB : ∀ t ∈ ball c f.rOut, dist (a t) (b t) ≤ B) :
    dist (∫ t, f.normed μ t • a t ∂μ) (∫ t, f.normed μ t • b t ∂μ) ≤ B := by
  have hB0 := dist_nonneg.trans (hB c (mem_ball_self f.rOut_pos))
  have hi := f.integrable_normed' μ
  have hbound : ∀ᵐ t ∂μ, ‖f.normed μ t • (a t - b t)‖ ≤ f.normed μ t * B := by
    refine .of_forall fun t ↦ ?_
    by_cases ht : f.normed μ t = 0
    · simp [ht]
    rw [norm_smul, Real.norm_of_nonneg (f.nonneg_normed t), ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (hB t (f.support_normed_subset μ ht)) (f.nonneg_normed t)
  have hd : Integrable (fun t ↦ f.normed μ t • (a t - b t)) μ :=
    (hi.mul_const B).mono' (hi.aestronglyMeasurable.smul hm) hbound
  simp_rw [smul_sub] at hd
  by_cases ha : Integrable (fun t ↦ f.normed μ t • a t) μ
  · have hb : Integrable (fun t ↦ f.normed μ t • b t) μ :=
      (ha.sub hd).congr (.of_forall fun t ↦ by simp)
    rw [dist_eq_norm, ← integral_sub ha hb]
    simp_rw [← smul_sub]
    refine (norm_integral_le_of_norm_le (hi.mul_const B) hbound).trans ?_
    simp_rw [integral_mul_const, normed_def, integral_div]
    exact mul_le_of_le_one_left hB0 (div_self_le_one _)
  · have hb : ¬ Integrable (fun t ↦ f.normed μ t • b t) μ :=
      fun hb ↦ ha ((hb.add hd).congr (.of_forall fun t ↦ by simp))
    rwa [integral_undef ha, integral_undef hb, dist_self]

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

end ContDiffBump

