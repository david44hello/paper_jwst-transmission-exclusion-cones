/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from https://github.com/TauCetiProject/TauCeti, commit 8da081f38942c3b2b4930ac863f772106d6ef9d8,
-- file TauCeti/Analysis/SpecialFunctions/Pow/NNReal.lean. Shortened to the declarations needed here, and adapted to Lean 4.35.0.
module

public import Mathlib

/-! # Real powers in `ℝ≥0∞` -/

public section

open scoped ENNReal NNReal Topology

namespace ENNReal

/-- For a finite nonzero base `a`, the power `y ↦ a ^ y` is continuous in the real exponent. -/
theorem continuous_const_rpow (a : ℝ≥0∞) (h0 : a ≠ 0) (htop : a ≠ ∞) :
    Continuous fun y : ℝ ↦ a ^ y := by
  have ha : 0 < a.toReal := toReal_pos h0 htop
  rw [← ofReal_toReal htop]
  simp_rw [ofReal_rpow_of_pos ha]
  exact continuous_ofReal.comp (Real.continuous_const_rpow ha.ne')

/-- For a finite nonzero `c`, the roots `c ^ (1 / p)` tend to `1` as the real exponent `p` tends
to infinity. -/
theorem tendsto_rpow_one_div_atTop {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) :
    Filter.Tendsto (fun p : ℝ ↦ c ^ (1 / p)) Filter.atTop (𝓝 1) := by
  simpa only [Function.comp_def, id, rpow_zero] using
    ((continuous_const_rpow c hc0 hc).tendsto 0).comp
      (tendsto_const_nhds.div_atTop Filter.tendsto_id)

/-- For a finite nonzero `c` and any `M : ℝ≥0∞`, `M * c ^ (1 / p)` tends to `M` as the real
exponent `p` tends to infinity. -/
theorem tendsto_const_mul_rpow_one_div_atTop (M : ℝ≥0∞) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) :
    Filter.Tendsto (fun p : ℝ ↦ M * c ^ (1 / p)) Filter.atTop (𝓝 M) := by
  simpa only [mul_one] using
    Tendsto.const_mul (tendsto_rpow_one_div_atTop hc0 hc) (.inl one_ne_zero)

end ENNReal

