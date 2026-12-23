/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from https://github.com/TauCetiProject/TauCeti, commit 8da081f38942c3b2b4930ac863f772106d6ef9d8,
-- file TauCeti/Probability/Distributions/Gaussian/Affine.lean. Shortened to the declarations needed here, and adapted to Lean 4.35.0.
module

public import Mathlib
public import JwstCone.External.TauCeti.MeasureTheory.Measure.Prod

/-! # Affine images of Gaussian measures -/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped MatrixOrder RealInnerProductSpace NNReal

namespace TauCeti.Probability

/-- An orthogonal combination of two independent standard Gaussians is standard Gaussian. -/
theorem gaussianReal_map_linear_combination (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
      (fun p : ℝ × ℝ ↦ a * p.1 + b * p.2) = gaussianReal 0 1 := by
  have hmap : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
      (fun p : ℝ × ℝ ↦ a * p.1 + b * p.2) =
      ((gaussianReal 0 1).map (fun x ↦ a * x)) ∗
        ((gaussianReal 0 1).map (fun y ↦ b * y)) := by
    rw [Measure.conv, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [hmap, gaussianReal_map_const_mul, gaussianReal_map_const_mul]
  simp only [mul_zero, mul_one, gaussianReal_conv_gaussianReal, zero_add]
  congr 1
  apply NNReal.coe_injective
  simpa using hab

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

end TauCeti.Probability

