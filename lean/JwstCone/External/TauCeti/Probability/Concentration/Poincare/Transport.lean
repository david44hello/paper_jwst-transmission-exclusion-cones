/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from https://github.com/TauCetiProject/TauCeti, commit 8da081f38942c3b2b4930ac863f772106d6ef9d8,
-- file TauCeti/Probability/Concentration/Poincare/Transport.lean. Shortened to the declarations needed here, and adapted to Lean 4.35.0.
module

public import JwstCone.External.TauCeti.Probability.Concentration.Poincare.LogSobolev

/-! # Transport of Poincaré and log-Sobolev inequalities along linear maps and translations -/

public section

open MeasureTheory ProbabilityTheory

open scoped ContDiff

namespace MeasureTheory.Measure

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
  {μ : Measure E} {C : ℝ}

/-- Push a logarithmic Sobolev inequality forward along a smooth measurable embedding that
preserves the operator norm of the derivative of every test function. -/
private theorem LogSobolevInequality.map_of_norm_fderiv_comp (h : LogSobolevInequality μ C)
    {φ : E → F} (hφ : MeasurableEmbedding φ) (hφs : ContDiff ℝ ∞ φ)
    (hφd : ∀ (f : F → ℝ) (x : E), ‖fderiv ℝ (fun y ↦ f (φ y)) x‖ = ‖fderiv ℝ f (φ x)‖) :
    LogSobolevInequality (μ.map φ) C := by
  rw [LogSobolevInequality_def]
  intro f hf hdf hf2 hf2log
  have hdg : MemLp (fun x ↦ ‖fderiv ℝ (fun y ↦ f (φ y)) x‖) 2 μ := by
    simp only [hφd]
    exact hφ.memLp_map_measure_iff.1 hdf
  rw [entropy_map hφ, hφ.integral_map]
  calc _ ≤ 2 * C * ∫ x, ‖fderiv ℝ (fun y ↦ f (φ y)) x‖ ^ 2 ∂μ :=
        h.apply _ (hf.comp hφs) hdg (hφ.integrable_map_iff.1 hf2)
          (hφ.integrable_map_iff.1 hf2log)
    _ = 2 * C * ∫ x, ‖fderiv ℝ f (φ x)‖ ^ 2 ∂μ := by simp only [hφd]

section LinearIsometryEquiv

variable [BorelSpace E] [BorelSpace F]

/-- Pushing a measure forward along a linear isometry equivalence preserves the logarithmic
Sobolev inequality with the same constant. -/
theorem LogSobolevInequality.map_linearIsometryEquiv (h : LogSobolevInequality μ C)
    (e : E ≃ₗᵢ[ℝ] F) : LogSobolevInequality (μ.map e) C :=
  h.map_of_norm_fderiv_comp e.toHomeomorph.measurableEmbedding e.contDiff fun f x ↦ by
    have := e.toContinuousLinearEquiv.comp_right_fderiv (𝕜 := ℝ) (f := f) (x := x)
    simp only [Function.comp_def, LinearIsometryEquiv.coe_toContinuousLinearEquiv] at this
    rw [this]
    exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ e

end LinearIsometryEquiv

end MeasureTheory.Measure
