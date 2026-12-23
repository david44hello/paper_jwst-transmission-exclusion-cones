-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
public import JwstCone.Defs.Basic
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
public section

open Set Real Filter MeasureTheory
open scoped Topology

namespace JwstCone

noncomputable section

/-! The integrand has a removable singularity. The continuous representative
below also identifies the derivative at zero, where the tangent has slope one. -/

private def kernel := dslope (fun x : ℝ => 1 - exp (-x)) 0

private lemma kernel_cont : Continuous kernel := by
  rw [← continuousOn_univ]
  exact (continuousOn_dslope univ_mem).2 ⟨by fun_prop, by fun_prop⟩

private lemma kernel_eq {x : ℝ} (hx : x ≠ 0) : kernel x = (1 - exp (-x)) / x := by
  simp [kernel, dslope_of_ne _ hx, slope_def_field]

private lemma kernel_zero : kernel 0 = 1 := by
  have hd := (((hasDerivAt_id' (0 : ℝ)).neg.exp).const_sub 1)
  simp only [Pi.neg_apply] at hd
  rw [kernel, dslope_same, hd.deriv]
  simp

private lemma ein_kernel : ein = fun x => ∫ u in (0 : ℝ)..x, kernel u := by
  funext x
  apply intervalIntegral.integral_congr_ae
  filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0] with u hu _
  exact (kernel_eq hu).symm

private lemma ein_hasDeriv_kernel (x : ℝ) : HasDerivAt ein (kernel x) x := by
  rw [ein_kernel]
  exact intervalIntegral.integral_hasDerivAt_right
    (kernel_cont.intervalIntegrable _ _) (kernel_cont.stronglyMeasurableAtFilter _ _)
    kernel_cont.continuousAt

lemma ein_hasDeriv_zero : HasDerivAt ein 1 0 := kernel_zero ▸ ein_hasDeriv_kernel 0

lemma ein_hasDeriv {x : ℝ} (hx : 0 < x) : HasDerivAt ein ((1 - exp (-x)) / x) x :=
  (kernel_eq hx.ne') ▸ ein_hasDeriv_kernel x

lemma ein_cont : Continuous ein :=
  continuous_iff_continuousAt.2 fun x => (ein_hasDeriv_kernel x).continuousAt

@[simp] lemma ein_zero : ein 0 = 0 := by simp [ein]

lemma gamma_pos : 0 < eulerMascheroniConstant :=
  lt_trans (by norm_num) one_half_lt_eulerMascheroniConstant

private lemma logWeight_integrable :
    IntegrableOn (fun x : ℝ => log x * exp (-x)) (Ioi 0) := by
  by_contra h
  have hg := gamma_pos
  rw [eulerMascheroniConstant_eq_neg_integral_log, integral_undef h, neg_zero] at hg
  exact lt_irrefl _ hg

private lemma cont_log_product : Continuous fun x : ℝ => (1 - exp (-x)) * log x := by
  convert kernel_cont.mul continuous_mul_log using 1
  funext x
  by_cases hx : x = 0
  · simp [hx]
  rw [Pi.mul_apply, kernel_eq hx]
  field_simp

/-- Integration by parts on the positive half-line, keeping the boundary term
continuous at zero. -/
lemma ein_identity {x : ℝ} (hx : 0 ≤ x) :
    (∫ t in (0 : ℝ)..x, log t * exp (-t)) = (1 - exp (-x)) * log x - ein x := by
  let F := fun t : ℝ => (1 - exp (-t)) * log t - ein t
  have hd : ∀ t ∈ Ioo 0 x, HasDerivAt F (log t * exp (-t)) t := by
    intro t ht
    have ht0 := ht.1
    have h := (((hasDerivAt_id' t).neg.exp.const_sub 1).mul
      (Real.hasDerivAt_log ht0.ne')).sub (ein_hasDeriv ht0)
    convert h using 1
    simp only [Pi.neg_apply]
    ring
  have hi : IntervalIntegrable (fun t : ℝ => log t * exp (-t)) volume 0 x := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx]
    exact logWeight_integrable.mono_set Ioc_subset_Ioi_self
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx
    (cont_log_product.sub ein_cont).continuousOn hd hi]
  simp

private lemma tendsto_log_times_exp :
    Tendsto (fun x : ℝ => log x * exp (-x)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact mul_nonneg (log_nonneg hx) (exp_pos _).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simp only [pow_one]
    exact mul_le_mul_of_nonneg_right (by linarith [log_le_sub_one_of_pos hx]) (exp_pos _).le

lemma ein_asymptotic :
    Tendsto (fun x => ein x - log x) atTop (𝓝 eulerMascheroniConstant) := by
  rw [eulerMascheroniConstant_eq_neg_integral_log]
  have h := (intervalIntegral_tendsto_integral_Ioi 0 logWeight_integrable
    (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)).neg.sub tendsto_log_times_exp
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  dsimp
  rw [ein_identity hx]
  ring

lemma gap_tendsto : Tendsto kneeGap atTop (𝓝 0) := by
  have hl := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).add
    (tendsto_const_nhds (x := exp eulerMascheroniConstant))).log (by simp)
  rw [zero_add, log_exp] at hl
  have h := hl.sub ein_asymptotic
  rw [sub_self] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have heq : (x⁻¹ + exp eulerMascheroniConstant) * x =
      1 + exp eulerMascheroniConstant * x := by rw [add_mul, inv_mul_cancel₀ hx.ne']
  simp only [kneeGap, ← heq, Real.log_mul (by positivity : x⁻¹ + exp eulerMascheroniConstant ≠ 0) hx.ne']
  ring

end

end JwstCone
