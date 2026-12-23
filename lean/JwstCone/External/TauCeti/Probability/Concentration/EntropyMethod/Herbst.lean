/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from https://github.com/TauCetiProject/TauCeti, commit 8da081f38942c3b2b4930ac863f772106d6ef9d8,
-- file TauCeti/Probability/Concentration/EntropyMethod/Herbst.lean. Shortened to the declarations needed here, and adapted to Lean 4.35.0.
module

public import Mathlib
public import JwstCone.External.TauCeti.MeasureTheory.Integral.Entropy.Basic
import JwstCone.External.TauCeti.Analysis.ODE.ScalarComparison
import JwstCone.External.TauCeti.Probability.Moments.Basic

/-! # Herbst's argument for a single random variable -/

public section

open MeasureTheory ProbabilityTheory Real Filter Set
open scoped NNReal Topology

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ}

/-- The entropy of `exp (t X)` in terms of the moment generating function `M = E exp (t X)`:
`Ent(exp (t X)) = t E[X exp (t X)] - M log M`. No integrability is needed, since both sides use
the same Bochner integrals. -/
theorem entropy_exp_mul_eq (t : ℝ) :
    μ.entropy (fun ω ↦ exp (t * X ω)) =
      t * ∫ ω, X ω * exp (t * X ω) ∂μ - mgf X μ t * log (mgf X μ t) := by
  have h : (fun ω ↦ exp (t * X ω) * log (exp (t * X ω))) =
      fun ω ↦ t * (X ω * exp (t * X ω)) := by
    ext ω
    rw [log_exp]
    ring
  rw [Measure.entropy_def, h, integral_const_mul, mgf]

/-- **Herbst's argument**, uncentred form. Let `μ` be a probability measure and `X` an
integrable random variable such that `exp (t X)` is integrable and
`Ent(exp (t X)) ≤ (t² v / 2) E exp (t X)` for every `t > 0`. Then
`cgf X μ t ≤ t E X + v t² / 2` for every `t > 0`. -/
theorem cgf_le_of_entropy_le [IsProbabilityMeasure μ] (hX : Integrable X μ) {v : ℝ}
    (hint : ∀ t : ℝ, 0 < t → Integrable (fun ω ↦ exp (t * X ω)) μ)
    (hent : ∀ t : ℝ, 0 < t →
      μ.entropy (fun ω ↦ exp (t * X ω)) ≤ t ^ 2 * v / 2 * mgf X μ t)
    {t : ℝ} (ht : 0 < t) :
    cgf X μ t ≤ t * ∫ ω, X ω ∂μ + v * t ^ 2 / 2 := by
  -- `ψ(s) = cgf X μ s - s E X` satisfies `s ψ'(s) - ψ(s) = Ent(exp (s X)) / E exp (s X)`.
  set m := ∫ ω, X ω ∂μ
  have hderiv (s : ℝ) (hs : 0 < s) :
      HasDerivAt (fun s ↦ cgf X μ s - s * m)
        ((∫ ω, X ω * exp (s * X ω) ∂μ) / mgf X μ s - m) s := by
    have hi : s ∈ interior (integrableExpSet X μ) :=
      interior_mono (show Set.Ioi (0 : ℝ) ⊆ integrableExpSet X μ from fun r hr ↦ hint r hr)
        (by rwa [interior_Ioi])
    have h := (analyticAt_cgf hi).differentiableAt.hasDerivAt
    rw [deriv_cgf hi] at h
    exact (h.sub ((hasDerivAt_id' s).mul_const m)).congr_deriv (by rw [one_mul])
  have hlim : Tendsto (fun s ↦ (cgf X μ s - s * m) / s) (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_cgf_div_nhdsGT_zero hX one_pos (by simpa using hint 1 one_pos)).sub_const m
    rw [sub_self] at h
    refine (tendsto_congr' ?_).1 h
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [sub_div, mul_div_cancel_left₀ _ hs.ne']
  -- The comparison lemma with `f(s) = s` and `g = v / 2` gives `ψ(t) ≤ t · (t v / 2)`.
  have key := le_mul_integral_of_differential_ineq (a := 0) (b := t + 1) (f := fun s ↦ s)
    (G := fun s ↦ cgf X μ s - s * m) (g := fun _ ↦ v / 2) differentiableOn_id
    (fun s hs ↦ hs.1) (fun s hs ↦ (hderiv s hs.1).differentiableAt.differentiableWithinAt)
    continuousOn_const hlim (fun s hs ↦ ?_) t ⟨ht, by linarith⟩
  · simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at key
    linarith
  · -- Divide `Ent(exp (s X)) ≤ (s² v / 2) M` by `M = mgf X μ s > 0`.
    have hM := mgf_pos (hint s hs.1)
    have h := hent s hs.1
    rw [entropy_exp_mul_eq, ← div_le_iff₀ hM, sub_div, mul_div_cancel_left₀ _ hM.ne',
      mul_div_assoc s] at h
    rw [(hderiv s hs.1).deriv, deriv_id'']
    simp only [one_mul, cgf]
    linarith

end TauCeti
