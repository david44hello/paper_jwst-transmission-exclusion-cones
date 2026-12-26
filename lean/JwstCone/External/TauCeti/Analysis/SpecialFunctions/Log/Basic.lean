/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from https://github.com/TauCetiProject/TauCeti, commit 8da081f38942c3b2b4930ac863f772106d6ef9d8,
-- file TauCeti/Analysis/SpecialFunctions/Log/Basic.lean. Shortened to the declarations needed here, and adapted to Lean 4.35.0.
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Basic facts about the real logarithm -/

public section

namespace Real

/-- `x log (x / y) = x log x - x log y` for `y ≠ 0`, including `x = 0` (where both sides vanish
by `Real.log_zero`). -/
theorem mul_log_div (x : ℝ) {y : ℝ} (hy : y ≠ 0) : x * log (x / y) = x * log x - x * log y := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [log_div hx hy, mul_sub]

end Real

