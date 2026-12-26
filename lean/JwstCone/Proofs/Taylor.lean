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

/-! Rational enclosures for the exponential and the entire exponential integral.
For `expPoly`, the adjacent Taylor polynomials alternate on the whole nonnegative ray because
differentiation takes the exponential truncation error to minus the preceding exponential error;
for `einPoly` on `x > 0`, differentiation gives `(1 - expPoly n x) / x`, relating the `Ein`
truncation error to the same-degree exponential error divided by `x`. -/

@[expose] def expPoly : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n+1 => fun x => expPoly n x + (-x) ^ (n+1) / (n+1).factorial

@[expose] def einPoly : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | n+1 => fun x => einPoly n x - (-x) ^ (n+1) / (n+1).factorial / (n+1 : ℕ)

private lemma expPoly_zero (n : ℕ) : expPoly n 0 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [expPoly, ih]

private lemma einPoly_zero (n : ℕ) : einPoly n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [einPoly, ih]

private lemma term_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (-y) ^ (n+1) / (n+1).factorial)
      (-((-x) ^ n / n.factorial)) x := by
  have h := (((hasDerivAt_id' x).fun_neg.pow (n + 1)).div_const ((n+1).factorial : ℝ))
  convert h using 1
  rw [Nat.factorial_succ]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
  field_simp

private lemma expPoly_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (expPoly (n+1)) (-expPoly n x) x := by
  induction n with
  | zero =>
    simpa [expPoly] using (term_deriv 0 x).const_add 1
  | succ n ih =>
    rw [expPoly]
    have hd := ih.fun_add (term_deriv (n+1) x)
    convert hd using 1
    rw [expPoly]
    ring

private lemma einPoly_cont (n : ℕ) : Continuous (einPoly n) := by
  induction n with
  | zero => rw [einPoly]; fun_prop
  | succ n ih => rw [einPoly]; fun_prop

private lemma einPoly_deriv (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (einPoly n) ((1 - expPoly n x) / x) x := by
  induction n with
  | zero => simpa [einPoly, expPoly] using hasDerivAt_const x (0 : ℝ)
  | succ n ih =>
    rw [einPoly]
    have hd := ih.fun_sub ((term_deriv n x).div_const (↑(n + 1 : ℕ) : ℝ))
    convert hd using 1
    rw [expPoly, Nat.factorial_succ]
    simp only [pow_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp
    ring

private lemma compare_ray {f g f' g' : ℝ → ℝ} (hc : Continuous f) (hd : Continuous g)
    (h0 : f 0 = g 0)
    (hf : ∀ x, 0 < x → HasDerivAt f (f' x) x)
    (hg : ∀ x, 0 < x → HasDerivAt g (g' x) x)
    (hle : ∀ x, 0 < x → f' x ≤ g' x) :
    ∀ x, 0 ≤ x → f x ≤ g x := by
  have hm : MonotoneOn (fun x => g x - f x) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => g' x - f' x)
      (convex_Ici _) (hd.sub hc).continuousOn ?_ ?_
    · rw [interior_Ici]
      exact fun x hx => ((hg x hx).fun_sub (hf x hx)).hasDerivWithinAt
    · rw [interior_Ici]
      exact fun x hx => sub_nonneg.mpr (hle x hx)
  intro x hx
  simpa [h0] using hm (show (0:ℝ) ∈ Ici 0 from le_rfl) hx hx

private lemma dexp_neg (x : ℝ) : HasDerivAt (fun t : ℝ => exp (-t)) (-exp (-x)) x := by
  simpa using (hasDerivAt_id' x).fun_neg.exp

private lemma expPoly_step_low {n : ℕ} (h : ∀ x, 0 ≤ x → exp (-x) ≤ expPoly n x) :
    ∀ x, 0 ≤ x → expPoly (n+1) x ≤ exp (-x) :=
  compare_ray (f' := fun t => -expPoly n t) (g' := fun t => -exp (-t))
    (continuous_iff_continuousAt.mpr fun x => (expPoly_deriv n x).continuousAt)
    (by fun_prop) (by simp [expPoly_zero]) (fun x _ => expPoly_deriv n x)
    (fun x _ => dexp_neg x) (fun x hx => neg_le_neg (h x hx.le))

private lemma expPoly_step_high {n : ℕ} (h : ∀ x, 0 ≤ x → expPoly n x ≤ exp (-x)) :
    ∀ x, 0 ≤ x → exp (-x) ≤ expPoly (n+1) x :=
  compare_ray (f' := fun t => -exp (-t)) (g' := fun t => -expPoly n t)
    (by fun_prop) (continuous_iff_continuousAt.mpr fun x => (expPoly_deriv n x).continuousAt)
    (by simp [expPoly_zero]) (fun x _ => dexp_neg x) (fun x _ => expPoly_deriv n x)
    (fun x hx => neg_le_neg (h x hx.le))

lemma expPoly_even (n : ℕ) : ∀ x, 0 ≤ x → exp (-x) ≤ expPoly (2*n) x := by
  induction n with
  | zero => exact fun x hx => exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  | succ n ih =>
    rw [Nat.mul_succ]
    exact expPoly_step_high (expPoly_step_low ih)

lemma expPoly_odd (n : ℕ) : ∀ x, 0 ≤ x → expPoly (2*n+1) x ≤ exp (-x) :=
  expPoly_step_low (expPoly_even n)

lemma einPoly_even (n : ℕ) : ∀ x, 0 ≤ x → einPoly (2*n) x ≤ ein x :=
  compare_ray (f' := fun t => (1 - expPoly (2*n) t) / t)
    (g' := fun t => (1 - exp (-t)) / t)
    (einPoly_cont _) ein_cont (by simp [einPoly_zero])
    (fun _ hx => einPoly_deriv _ hx) (fun _ hx => ein_hasDeriv hx)
    (fun x hx => div_le_div_of_nonneg_right (sub_le_sub_left (expPoly_even n x hx.le) _) hx.le)

lemma einPoly_odd (n : ℕ) : ∀ x, 0 ≤ x → ein x ≤ einPoly (2*n+1) x :=
  compare_ray (f' := fun t => (1 - exp (-t)) / t)
    (g' := fun t => (1 - expPoly (2*n+1) t) / t)
    ein_cont (einPoly_cont _) (by simp [einPoly_zero])
    (fun _ hx => ein_hasDeriv hx) (fun _ hx => einPoly_deriv _ hx)
    (fun x hx => div_le_div_of_nonneg_right (sub_le_sub_left (expPoly_odd n x hx.le) _) hx.le)

end

end JwstCone
