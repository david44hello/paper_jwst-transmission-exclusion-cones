-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
public import JwstCone.Proofs.Euler
public import JwstCone.Proofs.Identities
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

/-! Numerical bounds by rational polynomial evaluation. -/
set_option maxHeartbeats 900000
private lemma left_sign :
    expPoly 21 1.06141399527849776 *
      (expPoly 21 0.57721566490153286061 + 1.06141399527849776) >
        expPoly 20 0.57721566490153286060 := by
  norm_num [expPoly, Nat.factorial]

private lemma right_sign :
    expPoly 20 1.06141399527849777 *
      (expPoly 20 0.57721566490153286060 + 1.06141399527849777) <
        expPoly 21 0.57721566490153286061 := by
  norm_num [expPoly, Nat.factorial]

private lemma delta_left :
    (0.22648552999977089 : ℝ) ≤ 1.06141399527849776 - einPoly 21 1.06141399527849777 := by
  norm_num [einPoly, Nat.factorial]

private lemma delta_right :
    (1.06141399527849777 : ℝ) - einPoly 20 1.06141399527849776 ≤ 0.22648552999977094 := by
  norm_num [einPoly, Nat.factorial]

private lemma factor_left :
    (0.7973308796075245 : ℝ) ≤ expPoly 15 0.22648552999977094 := by
  norm_num [expPoly, Nat.factorial]

private lemma factor_right :
    expPoly 16 0.22648552999977089 < (0.7973308796075255 : ℝ) := by
  norm_num [expPoly, Nat.factorial]

local notation "γ" => Real.eulerMascheroniConstant

private lemma root_enclosure
    (hγ : (0.57721566490153286060 : ℝ) < γ ∧ γ < 0.57721566490153286061)
    (a : ℝ) (ha : IsKneeRoot a) :
    (1.06141399527849776 : ℝ) ≤ a ∧ a ≤ 1.06141399527849777 := by
  let f := fun t => exp (-t) * (exp (-γ) + t) - exp (-γ)
  have hgL : expPoly 21 0.57721566490153286061 ≤ exp (-γ) :=
    (expPoly_odd 10 _ (by norm_num)).trans (exp_le_exp.mpr (neg_le_neg hγ.2.le))
  have hgR : exp (-γ) ≤ expPoly 20 0.57721566490153286060 :=
    (exp_le_exp.mpr (neg_le_neg hγ.1.le)).trans (expPoly_even 10 _ (by norm_num))
  have hl : 0 ≤ f 1.06141399527849776 := by
    apply sub_nonneg.mpr
    refine hgR.trans (left_sign.le.trans (mul_le_mul (expPoly_odd 10 _ (by norm_num))
      (add_le_add_left hgL _) ?_ (exp_pos _).le))
    norm_num [expPoly, Nat.factorial]
  have hu : f 1.06141399527849777 ≤ 0 := by
    apply sub_nonpos.mpr
    refine le_trans (mul_le_mul (expPoly_even 10 _ (by norm_num)) (add_le_add_left hgR _)
      (by positivity) ?_) (right_sign.le.trans hgL)
    exact (exp_pos _).le.trans (expPoly_even 10 _ (by norm_num))
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc'
    (by norm_num : (1.06141399527849776 : ℝ) ≤ 1.06141399527849777)
    (show ContinuousOn f _ by unfold f; fun_prop) (show 0 ∈ Icc _ _ from ⟨hu,hl⟩)
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
  have hroot : exp x = 1 + exp γ * x := by
    unfold f at he
    rw [exp_neg x, exp_neg γ] at he
    field_simp at he
    linarith
  rw [knee_unique ha.1 ha.2 hx0 hroot]
  exact hx

private lemma delta_enclosure
    (hγ : (0.57721566490153286060 : ℝ) < γ ∧ γ < 0.57721566490153286061)
    (a : ℝ) (ha : IsKneeRoot a) :
    (0.22648552999977089 : ℝ) ≤ a - ein a ∧ a - ein a ≤ 0.22648552999977094 := by
  obtain ⟨hl,hr⟩ := root_enclosure hγ a ha
  have hL : 0 ≤ (1.06141399527849776 : ℝ) := by norm_num
  have hR : 0 ≤ (1.06141399527849777 : ℝ) := by norm_num
  exact ⟨delta_left.trans (sub_le_sub hl
    ((ein_strictMono.monotoneOn ha.1.le hR hr).trans (einPoly_odd 10 _ hR))),
    (sub_le_sub hr ((einPoly_even 10 _ hL).trans
      (ein_strictMono.monotoneOn hL ha.1.le hl))).trans delta_right⟩

theorem thm3A_digits_proof
    (τs : ℝ) (hτs : IsKneeRoot τs) :
    (1.0614139952784975 : ℝ) ≤ τs ∧ τs < 1.0614139952784985 ∧
      (0.2264855299997705 : ℝ) ≤ τs - ein τs ∧ τs - ein τs < 0.2264855299997715 ∧
      (0.7973308796075245 : ℝ) ≤ Real.exp (-(τs - ein τs)) ∧
        Real.exp (-(τs - ein τs)) < 0.7973308796075255 ∧
      (0.11324276495 : ℝ) ≤ (τs - ein τs) / 2 ∧ (τs - ein τs) / 2 < 0.11324276505 := by
  obtain ⟨hl,hr⟩ := root_enclosure gamma_enclosure τs hτs
  obtain ⟨hL,hR⟩ := delta_enclosure gamma_enclosure τs hτs
  have hfl := factor_left.trans ((expPoly_odd 7 _ (by norm_num)).trans
    (exp_le_exp.mpr (neg_le_neg hR)))
  have hfr := lt_of_le_of_lt ((exp_le_exp.mpr (neg_le_neg hL)).trans
    (expPoly_even 8 _ (by norm_num))) factor_right
  exact ⟨by linarith, by linarith, by linarith, by linarith, hfl, hfr, by linarith, by linarith⟩

theorem thm3A_lower_factor_proof
    (τs : ℝ) (hτs : IsKneeRoot τs) :
    (0.7973308796 : ℝ) < Real.exp (-(τs - ein τs)) := by
  have hf := (thm3A_digits_proof τs hτs).2.2.2.2.1
  exact lt_of_lt_of_le (by norm_num) hf

end

end JwstCone
