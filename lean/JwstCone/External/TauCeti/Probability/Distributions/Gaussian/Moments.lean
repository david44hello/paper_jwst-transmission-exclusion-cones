/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from https://github.com/TauCetiProject/TauCeti, commit 8da081f38942c3b2b4930ac863f772106d6ef9d8,
-- file TauCeti/Probability/Distributions/Gaussian/Moments.lean. Shortened to the declarations needed here, and adapted to Lean 4.35.0.
module

public import Mathlib
import JwstCone.External.TauCeti.Probability.Moments.Basic
public import JwstCone.External.TauCeti.Analysis.Calculus.FDeriv.Pi.Lp
public import JwstCone.External.TauCeti.Analysis.Calculus.Gradient
public import JwstCone.External.TauCeti.Analysis.SpecialFunctions.Log.MulLog
public import JwstCone.External.TauCeti.Analysis.SpecialFunctions.Pow.NNReal
public import JwstCone.External.TauCeti.MeasureTheory.Constructions.Pi
public import JwstCone.External.TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
public import JwstCone.External.TauCeti.MeasureTheory.Integral.Bochner.Basic
public import JwstCone.External.TauCeti.MeasureTheory.Integral.Bochner.WithDensity
public import JwstCone.External.TauCeti.MeasureTheory.Integral.Pi
public import JwstCone.External.TauCeti.MeasureTheory.Measure.Prod
public import JwstCone.External.TauCeti.Probability.Distributions.Gaussian.Basic

/-! # Moments of the real Gaussian distribution -/

public section

open scoped Nat NNReal Real

open MeasureTheory ProbabilityTheory Real

namespace TauCeti.Probability

/-- The absolute value is integrable under every real Gaussian law. -/
theorem integrable_abs_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    Integrable (fun x : ℝ => |x|) (gaussianReal μ v) := by
  have h := ((memLp_id_gaussianReal' (μ := μ) (v := v) 1 (by simp)).integrable le_rfl).norm
  simpa using h

end TauCeti.Probability

