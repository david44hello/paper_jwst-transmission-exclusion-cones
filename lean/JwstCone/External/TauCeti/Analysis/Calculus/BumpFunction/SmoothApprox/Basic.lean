/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
-- Taken from https://github.com/TauCetiProject/TauCeti, commit 8da081f38942c3b2b4930ac863f772106d6ef9d8,
-- file TauCeti/Analysis/Calculus/BumpFunction/SmoothApprox/Basic.lean. Shortened to the declarations needed here, and adapted to Lean 4.35.0.
module

import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import JwstCone.External.TauCeti.Analysis.Calculus.BumpFunction.Convolution
public import JwstCone.External.TauCeti.Topology.MetricSpace.Lipschitz.Extension
import JwstCone.External.TauCeti.Analysis.Convolution.Basic

/-! # Smooth approximation retaining Lipschitz constants -/

public section

open ContinuousLinearMap Filter MeasureTheory Metric Set
open scoped Convolution ContDiff NNReal Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {K : ℝ≥0} {f : E → F}

/-- A Lipschitz function can be mollified with a normalized smooth bump of arbitrarily small
outer radius, retaining its Lipschitz constant and any prescribed strict uniform error. -/
theorem LipschitzWith.exists_contDiffBump_normed_convolution [MeasurableSpace E] [BorelSpace E]
    (hf : LipschitzWith K f) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ φ : ContDiffBump (0 : E), φ.rOut ≤ δ ∧
      ContDiff ℝ ∞ (φ.normed Measure.addHaar ⋆[lsmul ℝ ℝ, Measure.addHaar] f) ∧
      LipschitzWith K (φ.normed Measure.addHaar ⋆[lsmul ℝ ℝ, Measure.addHaar] f) ∧
      ∀ x, dist ((φ.normed Measure.addHaar ⋆[lsmul ℝ ℝ, Measure.addHaar] f) x) (f x) < ε := by
  obtain ⟨r, hr, hbound⟩ := exists_pos_mul_lt hε (K : ℝ)
  have hρ : 0 < min δ r := lt_min hδ hr
  let φ : ContDiffBump (0 : E) :=
    ⟨min δ r / 2, min δ r, half_pos hρ, half_lt_self hρ⟩
  refine ⟨φ, min_le_left _ _, ?_, hf.normed_convolution φ, fun x ↦ ?_⟩
  · exact φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      hf.continuous.locallyIntegrable
  · exact (hf.dist_normed_convolution_le φ x).trans_lt
      ((mul_le_mul_of_nonneg_left (min_le_right δ r) K.coe_nonneg).trans_lt hbound)

/-- Bounded real Lipschitz data on any subset have globally defined smooth approximations
with the same Lipschitz bound and the same closed interval of values.

No openness, closedness or nonemptiness is required of the subset. -/
theorem LipschitzOnWith.exists_contDiff_lipschitzWith_mem_Icc_dist_lt {f : E → ℝ} {s : Set E}
    (hf : LipschitzOnWith K f s) {a b : ℝ} (hab : a ≤ b)
    (hmem : ∀ x ∈ s, f x ∈ Icc a b) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ LipschitzWith K g ∧
      (∀ x, g x ∈ Icc a b) ∧ ∀ x ∈ s, dist (g x) (f x) < ε := by
  obtain ⟨u, hu, heq, hub⟩ := hf.extend_real_mem_Icc hab hmem
  borelize E
  obtain ⟨ρ, -, hsmooth, hLip, herr⟩ := hu.exists_contDiffBump_normed_convolution one_pos hε
  let g := ρ.normed Measure.addHaar ⋆[lsmul ℝ ℝ, Measure.addHaar] u
  have hi : ConvolutionExists (ρ.normed Measure.addHaar) u (lsmul ℝ ℝ) Measure.addHaar :=
    ρ.hasCompactSupport_normed.convolutionExists_left_of_continuous_right
      (lsmul ℝ ℝ) ρ.integrable_normed.locallyIntegrable hu.continuous
  refine ⟨g, hsmooth, hLip, ?_, ?_⟩
  · intro x
    exact ⟨le_convolution_lsmul_of_forall_le ρ.support_normed_eq.subset
        ρ.nonneg_normed ρ.integral_normed (hi x) (fun y _ => (hub y).1),
      convolution_lsmul_le_of_forall_le ρ.support_normed_eq.subset
        ρ.nonneg_normed ρ.integral_normed (hi x) (fun y _ => (hub y).2)⟩
  · intro x hx
    rw [heq hx]
    exact herr x

/-- A `K`-Lipschitz function is the pointwise limit of smooth functions `g n` with values in
`[-n, n]`, Lipschitz constant `K`, and `|g n| ≤ |f| + 1`. -/
theorem LipschitzWith.exists_seq_contDiff_lipschitzWith_tendsto {f : E → ℝ}
    (hf : LipschitzWith K f) :
    ∃ g : ℕ → E → ℝ, (∀ n, ContDiff ℝ ∞ (g n)) ∧ (∀ n x, |g n x| ≤ n) ∧
      (∀ n, LipschitzWith K (g n)) ∧ (∀ n x, |g n x| ≤ |f x| + 1) ∧
      ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x)) := by
  have H (n : ℕ) := (hf.lipschitzOnWith (s := {x | f x ∈ Icc (-(n : ℝ)) n}))
    |>.exists_contDiff_lipschitzWith_mem_Icc_dist_lt (neg_le_self n.cast_nonneg) (fun _ hx ↦ hx)
      (Nat.one_div_pos_of_nat (n := n))
  choose g hgs hgK hgI hgf using H
  have hclose {n : ℕ} {x : E} (hx : |f x| ≤ n) : |g n x - f x| ≤ 1 / ((n : ℝ) + 1) := by
    rw [← Real.dist_eq]; exact (hgf n x (abs_le.1 hx)).le
  refine ⟨g, hgs, fun n x ↦ abs_le.2 (hgI n x), hgK,
    fun n x ↦ ?_, fun x ↦ ?_⟩
  · by_cases hx : |f x| ≤ n
    · have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by simp)
      linarith [abs_sub_abs_le_abs_sub (g n x) (f x), hclose hx]
    · linarith [abs_le.2 (hgI n x), not_le.1 hx]
  · obtain ⟨N, hN⟩ := exists_nat_ge |f x|
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) ?_
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [Real.dist_eq]
    exact hclose (hN.trans (Nat.cast_le.2 hn))

