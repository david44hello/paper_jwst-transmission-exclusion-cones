/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from https://github.com/TauCetiProject/TauCeti, commit 8da081f38942c3b2b4930ac863f772106d6ef9d8,
-- file TauCeti/MeasureTheory/Function/Lp/TendstoExponentTop.lean. Shortened to the declarations needed here, and adapted to Lean 4.35.0.
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import JwstCone.External.TauCeti.Analysis.SpecialFunctions.Pow.NNReal

/-! # The `L^∞` seminorm as the limit of the `Lᵖ` seminorms -/

public section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace TauCeti

section ENorm

variable {α ε : Type*} [MeasurableSpace α] [TopologicalSpace ε] [ContinuousENorm ε]
  {μ : Measure α} {f : α → ε}

/-- **The `L^∞` seminorm is below the limit inferior of the `Lᵖ` seminorms.** For every measure
and every `f`, `eLpNorm f ∞ μ` is at most the `liminf` of `eLpNorm f p μ` as `p → ∞`. No
finiteness of the measure is needed. For almost everywhere strongly measurable `f`, the left side
is the essential supremum of `‖f‖ₑ`. -/
theorem eLpNorm_exponent_top_le_liminf :
    eLpNorm f ∞ μ ≤ liminf (fun p : ℝ≥0 ↦ eLpNorm f p μ) atTop := by
  by_cases hf : AEStronglyMeasurable f μ
  swap
  · simp [eLpNorm_of_not_aestronglyMeasurable hf]
  refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
  obtain ⟨s, hrs, hs⟩ := exists_between hr
  -- `‖f‖ₑ` reaches `s` on a set of positive measure, otherwise `s` bounds the essential supremum.
  set c := μ {x | s ≤ ‖f x‖ₑ}
  have hc0 : c ≠ 0 := fun hc ↦ hs.not_ge <| by
    rw [eLpNorm_exponent_top hf]
    exact essSup_le_of_ae_le s <| (ae_iff.2 (by simpa only [not_lt] using hc)).mono
      fun _ ↦ le_of_lt
  -- Chebyshev gives `s * min c 1 ^ (1 / p) ≤ eLpNorm f p μ`, and the left side tends to `s`.
  set c' := min c 1
  have hlim := (ENNReal.tendsto_const_mul_rpow_one_div_atTop s (c := c') (by simp [c', hc0])
    (by simp [c'])).comp (NNReal.tendsto_coe_atTop.2 tendsto_id)
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [hlim.eventually (lt_mem_nhds hrs), eventually_ne_atTop 0] with p hp hp0
  refine hp.le.trans ?_
  have hppos : 0 < (p : ℝ) := by positivity
  have hcheb := mul_meas_ge_le_pow_eLpNorm' μ (ENNReal.coe_ne_zero.2 hp0) ENNReal.coe_ne_top
    (f := f) s
  rw [ENNReal.coe_toReal] at hcheb
  rw [Function.comp_apply, id_eq, ← ENNReal.rpow_le_rpow_iff hppos,
    ENNReal.mul_rpow_of_nonneg _ _ hppos.le, ← ENNReal.rpow_mul, one_div_mul_cancel hppos.ne',
    ENNReal.rpow_one]
  exact (mul_le_mul' le_rfl (min_le_left c 1)).trans hcheb

/-- **The `Lᵖ` seminorms converge to the `L^∞` seminorm.** Against a finite measure, for every
`f`, `eLpNorm f p μ` tends to `eLpNorm f ∞ μ` as `p → ∞`. For almost everywhere strongly
measurable `f`, the limit is the essential supremum of `‖f‖ₑ`. -/
theorem tendsto_eLpNorm_atTop [IsFiniteMeasure μ] :
    Tendsto (fun p : ℝ≥0 ↦ eLpNorm f p μ) atTop (𝓝 (eLpNorm f ∞ μ)) := by
  by_cases hf : AEStronglyMeasurable f μ
  swap
  · simp [eLpNorm_of_not_aestronglyMeasurable hf]
  rcases eq_zero_or_neZero μ with rfl | _
  · simp
  refine tendsto_of_le_liminf_of_limsup_le eLpNorm_exponent_top_le_liminf ?_
  -- The comparison with the `L^∞` seminorm weighted by the root of the total mass.
  have hlim := (ENNReal.tendsto_const_mul_rpow_one_div_atTop (eLpNorm f ∞ μ) (c := μ Set.univ)
    (by simp [NeZero.ne μ]) (measure_ne_top μ _)).comp (NNReal.tendsto_coe_atTop.2 tendsto_id)
  refine (limsup_le_limsup (.of_forall fun p ↦ ?_)).trans_eq hlim.limsup_eq
  simpa using eLpNorm_le_eLpNorm_mul_rpow_measure_univ (le_top : (p : ℝ≥0∞) ≤ ∞) hf

end ENorm

end TauCeti
