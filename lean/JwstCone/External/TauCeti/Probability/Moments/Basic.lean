/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from https://github.com/TauCetiProject/TauCeti, commit 8da081f38942c3b2b4930ac863f772106d6ef9d8,
-- file TauCeti/Probability/Moments/Basic.lean. Shortened to the declarations needed here, and adapted to Lean 4.35.0.
module

public import Mathlib

/-! # Basic facts about moments and moment-generating functions -/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ}

section RightDerivative

open Real Filter Set
open scoped Topology

/-- **Jensen's inequality** for the moment generating function: under a probability measure,
`exp (t E X) ≤ E exp (t X)` for an integrable `X` with `exp (t X)` integrable. -/
theorem exp_mul_integral_le_mgf [IsProbabilityMeasure μ] (hX : Integrable X μ) {t : ℝ}
    (hexp : Integrable (fun ω ↦ exp (t * X ω)) μ) :
    exp (t * ∫ ω, X ω ∂μ) ≤ mgf X μ t := by
  rw [← integral_const_mul, mgf]
  exact ConvexOn.map_integral_le convexOn_exp continuous_exp.continuousOn isClosed_univ
    (Eventually.of_forall fun _ ↦ mem_univ _) (hX.const_mul t) hexp

/-- The right derivative of the moment generating function at `0` is the mean:
`(E exp (t X) - 1) / t → E X` as `t → 0⁺`, under a probability measure, for an integrable `X`
with `exp (t₀ X)` integrable for some `t₀ > 0`. Nothing is assumed for `t < 0`, so `0` need not
lie in the interior of `integrableExpSet X μ`. -/
theorem tendsto_mgf_sub_one_div_nhdsGT_zero [IsProbabilityMeasure μ] (hX : Integrable X μ)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (hexp : Integrable (fun ω ↦ exp (t₀ * X ω)) μ) :
    Tendsto (fun t ↦ (mgf X μ t - 1) / t) (𝓝[>] 0) (𝓝 (∫ ω, X ω ∂μ)) := by
  have hint (t : ℝ) (ht : t ∈ Ioc 0 t₀) : Integrable (fun ω ↦ exp (t * X ω)) μ :=
    integrable_exp_mul_of_nonneg_of_le hexp ht.1.le ht.2
  -- Write the difference quotient as the integral of `F t = (exp (t X) - 1) / t`.
  set F : ℝ → Ω → ℝ := fun t ω ↦ t⁻¹ * (exp (t * X ω) - 1) with hF
  have hquot : ∀ᶠ t in 𝓝[>] (0 : ℝ), (mgf X μ t - 1) / t = ∫ ω, F t ω ∂μ := by
    filter_upwards [Ioc_mem_nhdsGT ht₀] with t ht
    simp [hF, mgf, integral_sub (hint t ht) (integrable_const 1), integral_const_mul,
      div_eq_inv_mul]
  refine (tendsto_congr' hquot).2 <| tendsto_integral_filter_of_dominated_convergence
    (fun ω ↦ |X ω| + t₀⁻¹ * |exp (t₀ * X ω) - 1|) ?_ ?_
    (hX.abs.add ((hexp.sub (integrable_const 1)).abs.const_mul _)) ?_
  · exact Eventually.of_forall fun t ↦
      (((measurable_exp.comp_aemeasurable (hX.aemeasurable.const_mul t)).sub_const 1).const_mul
        t⁻¹).aestronglyMeasurable
  · -- For `t ∈ (0, t₀]`, `X ≤ F t ≤ F t₀` by convexity of `t ↦ exp (t X)`.
    filter_upwards [Ioc_mem_nhdsGT ht₀] with t ht
    refine Eventually.of_forall fun ω ↦ ?_
    have hlow : X ω ≤ F t ω := by
      simp only [hF]
      rw [← div_eq_inv_mul, le_div_iff₀ ht.1]
      linarith [add_one_le_exp (t * X ω)]
    have hup : F t ω ≤ t₀⁻¹ * (exp (t₀ * X ω) - 1) := by
      -- Secant slopes from `0` of the convex function `s ↦ exp (s X ω)` increase.
      have h := (convexOn_exp.comp_linearMap (LinearMap.mulRight ℝ (X ω))).secant_mono
        (a := 0) trivial trivial trivial ht.1.ne' ht₀.ne' ht.2
      simpa [hF, div_eq_inv_mul] using h
    have habs : t₀⁻¹ * (exp (t₀ * X ω) - 1) ≤ t₀⁻¹ * |exp (t₀ * X ω) - 1| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (inv_nonneg.2 ht₀.le)
    have hnn : 0 ≤ t₀⁻¹ * |exp (t₀ * X ω) - 1| :=
      mul_nonneg (inv_nonneg.2 ht₀.le) (abs_nonneg _)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [neg_abs_le (X ω), abs_nonneg (X ω)]
  · refine Eventually.of_forall fun ω ↦ ?_
    have hd : HasDerivAt (fun t ↦ exp (t * X ω)) (X ω) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (X ω)).exp
    simpa [hF] using hd.tendsto_slope_zero_right

/-- The right derivative of the cumulant generating function at `0` is the mean:
`cgf X μ t / t → E X` as `t → 0⁺`, under a probability measure, for an integrable `X` with
`exp (t₀ X)` integrable for some `t₀ > 0`. -/
theorem tendsto_cgf_div_nhdsGT_zero [IsProbabilityMeasure μ] (hX : Integrable X μ) {t₀ : ℝ}
    (ht₀ : 0 < t₀) (hexp : Integrable (fun ω ↦ exp (t₀ * X ω)) μ) :
    Tendsto (fun t ↦ cgf X μ t / t) (𝓝[>] 0) (𝓝 (∫ ω, X ω ∂μ)) := by
  have hint (t : ℝ) (ht : t ∈ Ioc 0 t₀) : Integrable (fun ω ↦ exp (t * X ω)) μ :=
    integrable_exp_mul_of_nonneg_of_le hexp ht.1.le ht.2
  -- `t E X ≤ cgf X μ t ≤ mgf X μ t - 1`, by Jensen and `log x ≤ x - 1`.
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_mgf_sub_one_div_nhdsGT_zero hX ht₀ hexp) ?_ ?_ <;>
    filter_upwards [Ioc_mem_nhdsGT ht₀] with t ht
  · rw [le_div_iff₀ ht.1, cgf, mul_comm, ← log_exp (t * _)]
    exact log_le_log (exp_pos _) (exp_mul_integral_le_mgf hX (hint t ht))
  · exact div_le_div_of_nonneg_right (log_le_sub_one_of_pos (mgf_pos (hint t ht))) ht.1.le

end RightDerivative

end TauCeti

