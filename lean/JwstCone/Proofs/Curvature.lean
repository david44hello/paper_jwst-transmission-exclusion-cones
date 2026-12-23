-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
public import JwstCone.Proofs.Integral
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

/-! Second derivatives on positive optical depths and tangent inequalities
up to and including zero. -/

private lemma ein_slope_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => (1 - exp (-t)) / t)
      ((x * exp (-x) - 1 + exp (-x)) / x ^ 2) x := by
  have h := ((hasDerivAt_id' x).fun_neg.exp.const_sub 1).fun_div (hasDerivAt_id' x) hx.ne'
  convert h using 1
  ring

lemma ein_d2 {x : ℝ} (hx : 0 < x) :
    deriv (deriv ein) x = (x * exp (-x) - 1 + exp (-x)) / x ^ 2 := by
  apply HasDerivAt.deriv
  refine (ein_slope_deriv hx).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx] with y hy
  exact (ein_hasDeriv hy).deriv

lemma ein_strictConcave : StrictConcaveOn ℝ (Ici 0) ein := by
  apply strictConcaveOn_of_deriv2_neg (convex_Ici _) ein_cont.continuousOn
  rw [interior_Ici]
  intro x hx
  change 0 < x at hx
  change deriv (deriv ein) x < 0
  rw [ein_d2 hx, exp_neg]
  apply div_neg_of_neg_of_pos _ (by positivity)
  field_simp
  linarith [Real.add_one_lt_exp hx.ne']

lemma ein_strictMono : StrictMonoOn ein (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) ein_cont.continuousOn
  rw [interior_Ici]
  intro x hx
  change 0 < x at hx
  rw [(ein_hasDeriv hx).deriv]
  exact div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx))) hx

lemma ein_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ ein x := by
  simpa only [ein_zero] using ein_strictMono.monotoneOn (le_rfl : (0:ℝ) ∈ Ici 0) hx hx

lemma ein_log_deriv (x : ℝ) :
    HasDerivAt (fun t : ℝ => ein (exp t)) (1 - exp (-exp x)) x := by
  simpa only [Function.comp_def, div_mul_cancel₀ _ (exp_pos x).ne'] using
    (ein_hasDeriv (exp_pos x)).comp x (Real.hasDerivAt_exp x)

lemma ein_log_d2 (x : ℝ) :
    deriv (deriv (fun t => ein (exp t))) x = exp x * exp (-exp x) := by
  have hd : deriv (fun t => ein (exp t)) = fun t => 1 - exp (-exp t) :=
    funext fun t => (ein_log_deriv t).deriv
  rw [hd, ((Real.hasDerivAt_exp x).fun_neg.exp.const_sub 1).deriv]
  ring

lemma ein_log_strictConvex : StrictConvexOn ℝ univ (fun t => ein (exp t)) := by
  apply strictConvexOn_of_deriv2_pos convex_univ (ein_cont.comp continuous_exp).continuousOn
  intro x _
  change 0 < deriv (deriv (fun t => ein (exp t))) x
  rw [ein_log_d2]
  positivity

lemma phi_cont : Continuous phi := ein_cont.rexp

lemma phi_hasDeriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt phi (phi x * ((1 - exp (-x)) / x)) x := (ein_hasDeriv hx).exp

lemma phi_at_zero : HasDerivAt phi 1 0 := by
  unfold phi
  simpa using ein_hasDeriv_zero.exp

lemma phi_strictMono : StrictMonoOn phi (Ici 0) :=
  fun _ hx _ hy h => exp_lt_exp.mpr (ein_strictMono hx hy h)

lemma phi_d2 {x : ℝ} (hx : 0 < x) :
    deriv (deriv phi) x = phi x * exp (-x) / x ^ 2 * (x - 1 + exp (-x)) := by
  have hd := (phi_hasDeriv hx).fun_mul (ein_slope_deriv hx)
  have hh : deriv phi =ᶠ[𝓝 x] (fun t => phi t * ((1 - exp (-t)) / t)) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact (phi_hasDeriv hy).deriv
  rw [hh.deriv_eq, hd.deriv]
  ring

lemma phi_d2_pos {x : ℝ} (hx : 0 < x) : 0 < deriv (deriv phi) x := by
  rw [phi_d2 hx]
  have h : 0 < x - 1 + exp (-x) := by linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hx.ne')]
  unfold phi
  positivity

lemma phi_strictConvex : StrictConvexOn ℝ (Ici 0) phi := by
  apply strictConvexOn_of_deriv2_pos (convex_Ici _) phi_cont.continuousOn
  rw [interior_Ici]
  exact fun _ hx => phi_d2_pos hx

lemma phi_tangent_strict {u x : ℝ} (hu : 0 ≤ u) (hx : 0 ≤ x) (hne : x ≠ u) :
    phi u - u * deriv phi u + deriv phi u * x < phi x := by
  have hd : HasDerivAt phi (deriv phi u) u := by
    rcases hu.eq_or_lt with rfl | h
    · exact phi_at_zero.differentiableAt.hasDerivAt
    exact (phi_hasDeriv h).differentiableAt.hasDerivAt
  rcases lt_or_gt_of_ne hne with h | h
  · have hs := phi_strictConvex.slope_lt_of_hasDerivAt hx hu h hd
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr h)] at hs
    linarith
  · have hs := phi_strictConvex.lt_slope_of_hasDerivAt hu hx h hd
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr h)] at hs
    linarith

lemma phi_perspective {k z : ℝ} (hk : 0 < k) (hz : 0 ≤ z) :
    IsGreatest ((fun u => (phi u - u * deriv phi u) * k + deriv phi u * z) '' Ici 0)
      (k * phi (z / k)) := by
  have hx := div_nonneg hz hk.le
  constructor
  · refine ⟨z / k, hx, ?_⟩
    dsimp
    field_simp
    ring
  · rintro _ ⟨u,hu,rfl⟩
    dsimp
    rcases eq_or_ne (z / k) u with rfl | h
    · apply le_of_eq
      field_simp
      ring
    · have hlt := (mul_lt_mul_of_pos_right (phi_tangent_strict hu hx h) hk).le
      rw [add_mul, mul_assoc (deriv phi u), div_mul_cancel₀ _ hk.ne', mul_comm _ k] at hlt
      linarith

end

end JwstCone
