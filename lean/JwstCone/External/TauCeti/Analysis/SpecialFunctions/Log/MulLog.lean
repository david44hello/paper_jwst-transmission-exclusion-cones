/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the Tau Ceti contributors
-/
-- Taken from https://github.com/TauCetiProject/TauCeti, commit 8da081f38942c3b2b4930ac863f772106d6ef9d8,
-- file TauCeti/Analysis/SpecialFunctions/Log/MulLog.lean. Shortened to the declarations needed here, and adapted to Lean 4.35.0.
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Jensen
import JwstCone.External.TauCeti.Analysis.SpecialFunctions.Log.Basic

/-! # Estimates for `x ↦ x * log x` and the logarithm -/
public section

namespace Real

/-- The `x log x` transform of a product, including zero and signed inputs. -/
theorem mul_log_mul (c t : ℝ) :
    (c * t) * log (c * t) = c * (t * log t) + (c * log c) * t := by
  have h := negMulLog_mul c t
  simp only [negMulLog_eq_neg] at h
  linear_combination -h

/-- The `x log x` transform under normalization by a nonzero scalar. -/
theorem mul_normalized_mul_log (c a : ℝ) (hc : c ≠ 0) :
    c * ((c⁻¹ * a) * log (c⁻¹ * a)) = a * log a - a * log c := by
  have h := congrArg (fun t : ℝ ↦ c * t) (mul_log_mul c⁻¹ a)
  simp only [log_inv] at h
  field_simp [hc] at h ⊢
  linarith

/-- The weighted logarithm of a quotient splits when a zero denominator forces the numerator
to vanish, including at zero. -/
theorem mul_log_div_of_zero_imp (a b : ℝ) (h : b = 0 → a = 0) :
    a * log (a / b) = a * log a - a * log b := by
  by_cases ha : a = 0
  · simp [ha]
  · have hb : b ≠ 0 := fun hb ↦ ha (h hb)
    exact mul_log_div _ hb

/-- If `|s| ≤ t`, then `‖s * log s‖ ≤ ‖t * log t‖ + 1`. The additive constant bounds
the negative part of `x * log x` on nonnegative inputs. -/
theorem norm_mul_log_le_of_abs_le {s t : ℝ} (hst : |s| ≤ t) :
    ‖s * log s‖ ≤ ‖t * log t‖ + 1 := by
  have ht : 0 ≤ t := (abs_nonneg s).trans hst
  have hnorm : ‖s * log s‖ = ‖|s| * log |s|‖ := by simp [log_abs]
  rw [hnorm, Real.norm_eq_abs]
  have hupper := convexOn_mul_log.le_max_of_mem_Icc
    (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr ht)
    (Set.mem_Icc.mpr ⟨abs_nonneg s, hst⟩)
  have hlower := self_sub_one_le_mul_log (abs_nonneg s)
  simp only [zero_mul, log_zero] at hupper
  apply abs_le.mpr
  constructor
  · linarith [norm_nonneg (t * log t), abs_nonneg s]
  · have hmax : max 0 (t * log t) ≤ ‖t * log t‖ := by
      rw [Real.norm_eq_abs]
      exact max_le (abs_nonneg _) (le_abs_self _)
    linarith

end Real

