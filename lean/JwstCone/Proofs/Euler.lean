-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
public import JwstCone.Proofs.Taylor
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

set_option maxHeartbeats 1000000

/-! Approximating Euler's constant by two corrected harmonic sums.
For each correction the adjacent-term difference is a function of t = 1/n.
Its derivative has constant sign, certified by polynomial identities. -/

private def corr (k x : ℝ) : ℝ :=
  x / 2 - x^2 / 12 + x^4 / 120 - x^6 / 252 + k * x^8 / 240

private def slopeCorr (k x : ℝ) : ℝ :=
  1 / 2 - x / 6 + x^3 / 30 - x^5 / 42 + k * x^7 / 30

private def step (k t : ℝ) : ℝ :=
  log (1+t) - t/(1+t) - corr k t + corr k (t/(1+t))

private def slopeStep (k t : ℝ) : ℝ :=
  (t + slopeCorr k (t/(1+t))) / (1+t)^2 - slopeCorr k t

private lemma corr_d (k x : ℝ) : HasDerivAt (corr k) (slopeCorr k x) x := by
  have h := hasDerivAt_id' x
  have hd := ((((h.div_const 2).fun_sub ((h.pow 2).div_const 12)).fun_add
    ((h.pow 4).div_const 120)).fun_sub ((h.pow 6).div_const 252)).fun_add
      (((h.pow 8).const_mul k).div_const 240)
  convert hd using 1
  · rfl
  unfold slopeCorr
  norm_num
  ring

private lemma step_d (k x : ℝ) (hx : 0 ≤ x) :
    HasDerivAt (step k) (slopeStep k x) x := by
  have h := hasDerivAt_id' x
  have h1 := h.const_add 1
  have hn : 1 + x ≠ 0 := by positivity
  have hq := h.fun_div h1 hn
  have hd := (((h1.log hn).fun_sub hq).fun_sub (corr_d k x)).fun_add
    ((corr_d k (x/(1+x))).comp x hq)
  convert hd using 1
  · rfl
  unfold slopeStep
  field_simp
  ring

private lemma step_zero (k : ℝ) : step k 0 = 0 := by simp [step]

private lemma step_cont (k : ℝ) : ContinuousOn (step k) (Ici 0) :=
  fun x hx => (step_d k x hx).continuousAt.continuousWithinAt

private lemma step6_sign (t : ℝ) (ht : 0 ≤ t) : 0 ≤ slopeStep 0 t := by
  have h : slopeStep 0 t = (3*t^8/10 + 3*t^9/5 + 7*t^10/15 + t^11/6 + t^12/42) / (1+t)^7 := by
    unfold slopeStep slopeCorr
    field_simp
    ring
  rw [h]
  positivity

private lemma step8_sign (t : ℝ) (ht : 0 ≤ t) : slopeStep 1 t ≤ 0 := by
  have h : -slopeStep 1 t =
      (5*t^10/6 + 5*t^11/2 + 709*t^12/210 + 181*t^13/70 + 247*t^14/210 + 3*t^15/10 +
        t^16/30) / (1+t)^9 := by
    unfold slopeStep slopeCorr
    field_simp
    ring
  rw [← neg_nonneg,h]
  positivity

private lemma step6_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ step 0 x := by
  have hm : MonotoneOn (step 0) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := slopeStep 0)
      (convex_Ici _) (step_cont 0) ?_ ?_
    · exact fun t ht => (step_d 0 t (interior_subset ht)).hasDerivWithinAt
    · exact fun t ht => step6_sign t (interior_subset ht)
  simpa only [step_zero] using hm (show (0:ℝ) ∈ Ici 0 from le_rfl) hx hx

private lemma step8_nonpos (x : ℝ) (hx : 0 ≤ x) : step 1 x ≤ 0 := by
  have hm : AntitoneOn (step 1) (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := slopeStep 1)
      (convex_Ici _) (step_cont 1) ?_ ?_
    · exact fun t ht => (step_d 1 t (interior_subset ht)).hasDerivWithinAt
    · exact fun t ht => step8_sign t (interior_subset ht)
  simpa only [step_zero] using hm (show (0:ℝ) ∈ Ici 0 from le_rfl) hx hx

private def corrected (k : ℝ) (n : ℕ) := (harmonic n : ℝ) - log n - corr k (n : ℝ)⁻¹

private lemma corrected_lim (k : ℝ) : Tendsto (corrected k) atTop (𝓝 eulerMascheroniConstant) := by
  have hc := ((corr_d k 0).continuousAt.tendsto).comp
    (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  unfold corrected
  simpa only [Pi.inv_apply, Function.comp_def, corr, zero_div, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, mul_zero, zero_add, sub_zero] using tendsto_harmonic_sub_log.sub hc

private lemma corrected_diff (k : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    corrected k n - corrected k (n+1) = step k (n:ℝ)⁻¹ := by
  have hpos : 0 < (n:ℝ) := by positivity
  have he : (n:ℝ)⁻¹ / (1+(n:ℝ)⁻¹) = (n+1:ℝ)⁻¹ := by field_simp
  have hl : log (1+(n:ℝ)⁻¹) = log (n+1) - log n := by
    rw [← log_div (by positivity) hpos.ne',add_div,div_self hpos.ne',one_div]
  unfold corrected step
  rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add_one, he, hl]
  ring

private lemma gamma_corrected :
    corrected 1 256 ≤ eulerMascheroniConstant ∧ eulerMascheroniConstant ≤ corrected 0 256 := by
  have hL : MonotoneOn (corrected 1) (Ici 1) := by
    apply monotoneOn_nat_Ici_of_le_succ
    intro n hn
    rw [← sub_nonpos, corrected_diff _ n hn]
    exact step8_nonpos _ (by positivity)
  have hR : AntitoneOn (corrected 0) (Ici 1) := by
    apply antitoneOn_nat_Ici_of_succ_le
    intro n hn
    rw [← sub_nonneg, corrected_diff _ n hn]
    exact step6_nonneg _ (by positivity)
  constructor
  · apply ge_of_tendsto (corrected_lim 1)
    filter_upwards [eventually_ge_atTop 256] with n hn
    exact hL (by decide) (show 1 ≤ n by omega) hn
  · apply le_of_tendsto (corrected_lim 0)
    filter_upwards [eventually_ge_atTop 256] with n hn
    exact hR (by decide) (show 1 ≤ n by omega) hn

private lemma log_two_bounds :
    (0.69314718055994530941723 : ℝ) < log 2 ∧ log 2 < (0.69314718055994530941724 : ℝ) := by
  have hi : exp (-0.69314718055994530941724) < 1 / 2 :=
    lt_of_le_of_lt (expPoly_even 12 _ (by norm_num)) (by norm_num [expPoly,Nat.factorial])
  have lo : 1 / 2 < exp (-0.69314718055994530941723) :=
    lt_of_lt_of_le (by norm_num [expPoly,Nat.factorial]) (expPoly_odd 12 _ (by norm_num))
  rw [show (1:ℝ) / 2 = exp (-log 2) by rw [exp_neg,exp_log (by norm_num : (0:ℝ) < 2),one_div],
    exp_lt_exp,neg_lt_neg_iff] at hi lo
  exact ⟨lo,hi⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
private lemma harmonic_value : (harmonic 256 : ℝ) =
    102120333780755602922415011407986918913493325085710168750386125102325162741298648605491283438121466698312402217 /
    16674490806895842671659008751776385350270324508909651849955453691538889375930032935391666564679008085339616000 := by
  norm_num

/-- A rational enclosure of the Euler–Mascheroni constant from the harmonic
sequence, using no tabulated values. -/
theorem gamma_enclosure :
    (0.57721566490153286060 : ℝ) < eulerMascheroniConstant ∧
    eulerMascheroniConstant < 0.57721566490153286061 := by
  have hl : log (256:ℝ) = 8 * log 2 := by
    have h := Real.log_pow (2:ℝ) 8
    norm_num only [show (2:ℝ)^8 = 256 by norm_num, Nat.cast_ofNat] at h
    exact h
  obtain ⟨hL,hR⟩ := gamma_corrected
  unfold corrected at hL hR
  rw [harmonic_value] at hL hR
  norm_num [corr, hl] at hL hR
  obtain ⟨l,u⟩ := log_two_bounds
  constructor <;> linarith

end

end JwstCone
