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

local notation "γ" => Real.eulerMascheroniConstant

/-! For `x > 0`, the sign of the derivative of `kneeGap` equals the sign of the signed residual
`1 + exp γ * x - exp x` (divided by a positive denominator on the positive ray). -/

private def residual (x : ℝ) := 1 + exp γ * x - exp x

private lemma residual_deriv (x : ℝ) : deriv residual x = exp γ - exp x := by
  unfold residual
  simpa only [Pi.sub_def, mul_one] using ((((hasDerivAt_id' x).const_mul (exp γ)).const_add 1).sub
    (Real.hasDerivAt_exp x)).deriv

private lemma residual_incr : StrictMonoOn residual (Icc 0 γ) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (by unfold residual; fun_prop) ?_
  rw [interior_Icc]
  exact fun x hx => by rw [residual_deriv]; exact sub_pos.mpr (exp_lt_exp.mpr hx.2)

private lemma residual_decr : StrictAntiOn residual (Ici γ) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _) (by unfold residual; fun_prop) ?_
  rw [interior_Ici]
  exact fun x hx => by rw [residual_deriv]; exact sub_neg.mpr (exp_lt_exp.mpr hx)

private lemma residual_pos_left {x : ℝ} (hx : 0 < x) (h : x ≤ γ) : 0 < residual x := by
  simpa [residual] using residual_incr (left_mem_Icc.mpr gamma_pos.le) ⟨hx.le, h⟩ hx

private lemma residual_neg_four : residual 4 < 0 := by
  have h : exp γ < exp 1 := exp_lt_exp.mpr (by linarith [eulerMascheroniConstant_lt_two_thirds])
  have ht : exp 4 = exp 1 ^ 4 := by simp
  unfold residual
  rw [ht]
  have h2 : 2 < exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1:ℝ) ≠ 0)]
  have h4 : (2:ℝ)^4 < exp 1 ^ 4 := by gcongr
  linarith [Real.exp_one_lt_d9]

lemma exists_knee : ∃ a : ℝ, γ < a ∧ exp a = 1 + exp γ * a := by
  have hg := residual_pos_left gamma_pos le_rfl
  have hu : γ ≤ 4 := by linarith [eulerMascheroniConstant_lt_two_thirds]
  obtain ⟨a, ha, he⟩ := intermediate_value_Icc' hu
    (show ContinuousOn residual (Icc γ 4) by unfold residual; fun_prop)
    (show 0 ∈ Icc (residual 4) (residual γ) from ⟨residual_neg_four.le, hg.le⟩)
  refine ⟨a, ha.1.lt_of_ne ?_, (sub_eq_zero.mp he).symm⟩
  rintro rfl
  exact hg.ne' he

lemma knee_above_gamma {a : ℝ} (ha : 0 < a) (he : exp a = 1 + exp γ * a) : γ < a :=
  lt_of_not_ge fun h => (residual_pos_left ha h).ne' (sub_eq_zero.mpr he.symm)

lemma knee_unique {a b : ℝ} (ha : 0 < a) (he : exp a = 1 + exp γ * a)
    (hb : 0 < b) (hf : exp b = 1 + exp γ * b) : a = b := by
  apply residual_decr.injOn (show a ∈ Ici γ from (knee_above_gamma ha he).le)
    (show b ∈ Ici γ from (knee_above_gamma hb hf).le)
  simp [residual, he, hf]

/-- The inverse lies on the lower real branch of the Lambert function. -/
lemma knee_branch {a : ℝ} (ha : 0 < a) (he : exp a = 1 + exp γ * a) :
    -a - exp (-γ) < -1 ∧
    (-a - exp (-γ)) * exp (-a - exp (-γ)) = -exp (-γ) * exp (-exp (-γ)) := by
  constructor
  · linarith [knee_above_gamma ha he, Real.add_one_lt_exp (neg_ne_zero.mpr gamma_pos.ne')]
  · rw [exp_sub, exp_neg a, exp_neg (exp (-γ)), exp_neg γ, he]
    field_simp
    ring

lemma gap_hasDeriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt kneeGap ((1 + exp γ * x - exp x) / (exp x * x * (1 + exp γ * x))) x := by
  have h1 : 0 < 1 + exp γ * x := by positivity
  have h := ((((hasDerivAt_id' x).const_mul (exp γ)).const_add 1).log h1.ne').sub
    (ein_hasDeriv hx)
  unfold kneeGap
  simp only [Pi.sub_def] at h
  convert h using 1
  rw [exp_neg]
  field_simp
  ring

private lemma gap_cont : ContinuousOn kneeGap (Ici 0) := by
  intro x hx
  have h0 : 0 ≤ x := hx
  exact ((continuousAt_const.add (continuousAt_const.mul (continuousAt_id' x))).log
    (by positivity : 1 + exp γ * x ≠ 0) |>.sub ein_cont.continuousAt).continuousWithinAt

lemma gap_incr {a : ℝ} (ha : 0 < a) (he : exp a = 1 + exp γ * a) :
    StrictMonoOn kneeGap (Icc 0 a) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (gap_cont.mono Icc_subset_Ici_self) ?_
  rw [interior_Icc]
  intro x hx
  have hx0 := hx.1
  rw [(gap_hasDeriv hx0).deriv]
  refine div_pos (show 0 < residual x from ?_) (by positivity)
  rcases le_total x γ with h | h
  · exact residual_pos_left hx0 h
  · have hr : residual a = 0 := sub_eq_zero.mpr he.symm
    exact hr ▸ residual_decr h (knee_above_gamma ha he).le hx.2

lemma gap_decr {a : ℝ} (ha : 0 < a) (he : exp a = 1 + exp γ * a) :
    StrictAntiOn kneeGap (Ici a) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _) (gap_cont.mono (Ici_subset_Ici.mpr ha.le)) ?_
  rw [interior_Ici]
  intro x hx
  have hax : a < x := hx
  have hx0 := ha.trans hax
  rw [(gap_hasDeriv hx0).deriv]
  refine div_neg_of_neg_of_pos (show residual x < 0 from ?_) (by positivity)
  have hr : residual a = 0 := sub_eq_zero.mpr he.symm
  have hga := knee_above_gamma ha he
  exact hr ▸ residual_decr hga.le (hga.trans hax).le hax

@[simp] lemma gap_zero : kneeGap 0 = 0 := by simp [kneeGap]

lemma gap_pos {x : ℝ} (hx : 0 < x) : 0 < kneeGap x := by
  obtain ⟨a, hga, he⟩ := exists_knee
  have ha := gamma_pos.trans hga
  by_cases h : x ≤ a
  · simpa only [gap_zero] using gap_incr ha he (left_mem_Icc.mpr ha.le) ⟨hx.le,h⟩ hx
  have hde := gap_decr ha he
  have hax : a ≤ x := le_of_not_ge h
  have hy : x < x + 1 := by linarith
  have hya : a ≤ x + 1 := hax.trans hy.le
  refine lt_of_le_of_lt ?_ (hde hax hya hy)
  apply le_of_tendsto gap_tendsto
  filter_upwards [eventually_ge_atTop (x + 1)] with z hz
  exact hde.antitoneOn hya (hya.trans hz) hz

lemma gap_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ kneeGap x := by
  rcases hx.eq_or_lt with rfl | h
  · exact gap_zero.ge
  · exact (gap_pos h).le

lemma gap_at_knee {a : ℝ} (he : exp a = 1 + exp γ * a) :
    kneeGap a = a - ein a := by rw [kneeGap, ← he, log_exp]

lemma gap_lt_knee {a x : ℝ} (ha : 0 < a) (he : exp a = 1 + exp γ * a)
    (hx : 0 ≤ x) (hne : x ≠ a) : kneeGap x < kneeGap a := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact gap_incr ha he ⟨hx,h.le⟩ (right_mem_Icc.mpr ha.le) h
  · exact gap_decr ha he le_rfl h.le h

lemma gap_le_knee {a x : ℝ} (ha : 0 < a) (he : exp a = 1 + exp γ * a) (hx : 0 ≤ x) :
    kneeGap x ≤ a - ein a := by
  rw [← gap_at_knee he]
  rcases eq_or_ne x a with rfl | h
  · exact le_rfl
  · exact (gap_lt_knee ha he hx h).le

lemma phi_upper {x : ℝ} (hx : 0 ≤ x) : phi x ≤ 1 + exp γ * x := by
  have h := sub_nonneg.mp (gap_nonneg hx)
  simpa [phi, exp_log (by positivity : 0 < 1 + exp γ * x)] using exp_le_exp.mpr h

lemma phi_lower {a x : ℝ} (ha : 0 < a) (he : exp a = 1 + exp γ * a) (hx : 0 ≤ x) :
    exp (-(a - ein a)) * (1 + exp γ * x) ≤ phi x := by
  have h := gap_le_knee ha he hx
  unfold kneeGap at h
  have hl : -(a - ein a) + log (1 + exp γ * x) ≤ ein x := by linarith
  rw [phi, ← exp_log (by positivity : 0 < 1 + exp γ * x), ← exp_add]
  exact exp_le_exp.mpr hl

end

end JwstCone
