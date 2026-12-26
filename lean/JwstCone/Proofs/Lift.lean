-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public section

open Real

namespace JwstCone

noncomputable section

/-! One column index can encode molecules at different temperatures and
pressures, aerosol columns and a gray deck. The forbidden set of columns
is arbitrary and may include several columns of one molecule. -/
variable {ι κ M : Type*} [Fintype κ]

lemma sum_scale (K : ι → κ → ℝ) (c : κ → ℝ) (s : ℝ) (i : ι) :
    (∑ j, K i j * (s * c j)) = s * ∑ j, K i j * c j := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

lemma gauge (K : ι → κ → ℝ) (c : κ → ℝ) (r h d : ℝ) (hh : 0 < h)
    (hc : ∀ j, 0 ≤ c j) (hp : ∀ i, 0 < ∑ j, K i j * c j) :
    let c' := fun j => exp (-d / h) * c j
    (∀ i, r + d + h * log (∑ j, K i j * c' j) = r + h * log (∑ j, K i j * c j)) ∧
    (∀ j, 0 ≤ c' j) ∧ (∀ j, c' j = 0 ↔ c j = 0) ∧
    (∀ j k, c' j / c' k = c j / c k) := by
  intro c'
  refine ⟨?_, fun j => mul_nonneg (exp_pos _).le (hc j), ?_, ?_⟩
  · intro i
    unfold c'
    rw [sum_scale, Real.log_mul (exp_pos _).ne' (hp i).ne', log_exp]
    field_simp
    ring
  · intro j
    exact mul_eq_zero_iff_left (exp_pos _).ne'
  · intro j k
    exact mul_div_mul_left _ _ (exp_pos _).ne'

/-- Exponentiating and lowering solve both directions, including the shared
offset of each channel and all excluded coefficients. -/
lemma offset_iff (K : ι → κ → ℝ) (obs : ι → ℝ) (m : ι → M) (ref : M)
    (δ : M → ℝ) (ban : Set κ) (r₀ rbar h : ℝ) (hh : 0 < h) :
    (∃ (d : M → ℝ) (c : κ → ℝ), d ref = 0 ∧ (∀ a, |d a| ≤ δ a) ∧
      (∀ j, 0 ≤ c j) ∧ (∀ j ∈ ban, c j = 0) ∧
      (∀ i, 0 < ∑ j, K i j * c j) ∧
      (∀ i, obs i + d (m i) = r₀ + h * log (∑ j, K i j * c j))) ↔
    (∃ (α : M → ℝ) (c : κ → ℝ), α ref = 1 ∧
      (∀ a, exp (-δ a / h) ≤ α a ∧ α a ≤ exp (δ a / h)) ∧
      (∀ j, 0 ≤ c j) ∧ (∀ j ∈ ban, c j = 0) ∧
      (∀ i, α (m i) * exp ((obs i - rbar) / h) = ∑ j, K i j * c j)) := by
  constructor
  · rintro ⟨d,c,hr,hd,hc,hb,hp,he⟩
    let s := exp ((r₀ - rbar) / h)
    refine ⟨fun a => exp (d a / h), fun j => s * c j, by simp [hr], ?_,
      fun j => mul_nonneg (exp_pos _).le (hc j), fun j hj => by simp [hb j hj], ?_⟩
    · intro a
      simp only [abs_le] at hd
      exact ⟨exp_le_exp.mpr (div_le_div_of_nonneg_right (hd a).1 hh.le),
        exp_le_exp.mpr (div_le_div_of_nonneg_right (hd a).2 hh.le)⟩
    · intro i
      rw [sum_scale, ← exp_add]
      have hid : d (m i) / h + (obs i - rbar) / h =
          (r₀ - rbar) / h + log (∑ j, K i j * c j) := by
        field_simp
        linarith [he i]
      rw [hid, exp_add, exp_log (hp i)]
  · rintro ⟨α,c,hr,hd,hc,hb,he⟩
    let s := exp ((rbar - r₀) / h)
    have ha : ∀ a, 0 < α a := fun a => (exp_pos _).trans_le (hd a).1
    have hp (i : ι) : 0 < ∑ j, K i j * c j := by
      rw [← he i]
      exact mul_pos (ha _) (exp_pos _)
    refine ⟨fun a => log (α a) * h, fun j => s * c j, by simp [hr], ?_,
      fun j => mul_nonneg (exp_pos _).le (hc j), fun j hj => by simp [hb j hj], ?_, ?_⟩
    · intro a
      rw [abs_le, ← div_le_iff₀ hh, ← le_div_iff₀ hh]
      exact ⟨(Real.le_log_iff_exp_le (ha a)).mpr (hd a).1,
        (Real.log_le_iff_le_exp (ha a)).mpr (hd a).2⟩
    · intro i
      rw [sum_scale]
      exact mul_pos (exp_pos _) (hp i)
    · intro i
      unfold s
      rw [sum_scale, ← he i, log_mul (exp_pos _).ne' (mul_pos (ha _) (exp_pos _)).ne',
        log_exp, log_mul (ha _).ne' (exp_pos _).ne', log_exp]
      field_simp
      ring

lemma depth_box {obs base offset cap err : ℝ}
    (hc : |offset| ≤ cap) (he : |obs - (base + offset)| ≤ err) :
    obs - err - cap ≤ base ∧ base ≤ obs + err + cap := by
  rw [abs_le] at hc he
  constructor <;> linarith

end

end JwstCone
