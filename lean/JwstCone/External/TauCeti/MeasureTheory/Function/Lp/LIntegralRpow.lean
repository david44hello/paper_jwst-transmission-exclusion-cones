/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from https://github.com/TauCetiProject/TauCeti, commit 8da081f38942c3b2b4930ac863f772106d6ef9d8,
-- file TauCeti/MeasureTheory/Function/Lp/LIntegralRpow.lean. Shortened to the declarations needed here, and adapted to Lean 4.35.0.
module

public import Mathlib

/-! # `Lᵖ` seminorm bounds out of bounds between the integrals `∫⁻ ‖·‖ₑ ^ p` -/

public section

namespace TauCeti

open Filter
open MeasureTheory
open scoped ENNReal NNReal Topology

/-- For a finite nonzero exponent, the `p`-th power of the `Lᵖ` seminorm of an a.e. measurable
`ℝ≥0∞`-valued function is the integral of the `p`-th power of that function. This is
`MeasureTheory.lintegral_rpow_enorm_eq_rpow_eLpNorm'` read at an `ℝ≥0∞`-valued exponent and at a
function whose enorm is the identity, which is the shape the extended-valued estimates use. -/
theorem eLpNorm_rpow_eq_lintegral {α : Type*} [MeasurableSpace α]
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) {f : α → ℝ≥0∞} {μ : Measure α}
    (hf : AEMeasurable f μ) :
    eLpNorm f p μ ^ p.toReal = ∫⁻ a, f a ^ p.toReal ∂μ := by
  rw [eLpNorm_eq_eLpNorm' hp0 hp hf.aestronglyMeasurable,
    ← lintegral_rpow_enorm_eq_rpow_eLpNorm' (ENNReal.toReal_pos hp0 hp)]
  simp

/-- At any nonzero exponent (including `∞`), an `ℝ≥0∞`-valued function with finite `Lᵖ` seminorm is
finite almost everywhere. -/
theorem ae_lt_top_of_eLpNorm_ne_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} (hp0 : p ≠ 0) {f : α → ℝ≥0∞} (h : eLpNorm f p μ ≠ ∞) :
    ∀ᵐ x ∂μ, f x < ∞ := by
  have hf : AEMeasurable f μ := (aestronglyMeasurable_of_eLpNorm_ne_top h).aemeasurable
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [eLpNorm_exponent_top hf.aestronglyMeasurable, eLpNormEssSup_eq_essSup_enorm] at h
    simp only [enorm_eq_self] at h
    exact ae_lt_of_essSup_lt h.lt_top
  · have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
    have hint : ∫⁻ x, f x ^ p.toReal ∂μ ≠ ∞ := by
      rw [← eLpNorm_rpow_eq_lintegral hp0 hp hf]
      exact (ENNReal.rpow_lt_top_of_nonneg hr.le h).ne
    filter_upwards [ae_lt_top' (hf.pow_const p.toReal) hint] with x hx
    rwa [← ENNReal.lt_rpow_inv_iff hr, ENNReal.top_rpow_of_pos (inv_pos.2 hr)] at hx

end TauCeti
