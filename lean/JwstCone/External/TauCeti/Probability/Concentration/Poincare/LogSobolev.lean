/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from https://github.com/TauCetiProject/TauCeti, commit 8da081f38942c3b2b4930ac863f772106d6ef9d8,
-- file TauCeti/Probability/Concentration/Poincare/LogSobolev.lean. Shortened to the declarations needed here, and adapted to Lean 4.35.0.
module

public import Mathlib
public import JwstCone.External.TauCeti.MeasureTheory.Integral.Entropy.Basic
public import JwstCone.External.TauCeti.Analysis.SpecialFunctions.Pow.NNReal
public import JwstCone.External.TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
public import JwstCone.External.TauCeti.MeasureTheory.Integral.Bochner.Basic
public import JwstCone.External.TauCeti.MeasureTheory.Measure.Prod

/-! # Poincaré and logarithmic Sobolev inequalities -/

public section

open MeasureTheory ProbabilityTheory

open scoped ContDiff unitInterval

namespace MeasureTheory.Measure

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- The measure `μ` on `E` satisfies the **logarithmic Sobolev inequality** with constant `C`:
`Ent_μ(f²) ≤ 2 C ∫ ‖∇f‖² dμ` for every smooth `f` with `‖∇f‖` square-integrable and `f²` and
`f² log f²` integrable. -/
def LogSobolevInequality (μ : Measure E) (C : ℝ) : Prop :=
  ∀ f : E → ℝ, ContDiff ℝ ∞ f → MemLp (fun x ↦ ‖fderiv ℝ f x‖) 2 μ →
    Integrable (fun x ↦ f x ^ 2) μ → Integrable (fun x ↦ f x ^ 2 * Real.log (f x ^ 2)) μ →
    entropy μ (fun x ↦ f x ^ 2) ≤ 2 * C * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ

/-- The defining condition for the logarithmic Sobolev inequality. -/
theorem LogSobolevInequality_def (μ : Measure E) (C : ℝ) :
    LogSobolevInequality μ C ↔
      ∀ f : E → ℝ, ContDiff ℝ ∞ f →
        MemLp (fun x ↦ ‖fderiv ℝ f x‖) 2 μ →
          Integrable (fun x ↦ f x ^ 2) μ →
            Integrable (fun x ↦ f x ^ 2 * Real.log (f x ^ 2)) μ →
              entropy μ (fun x ↦ f x ^ 2) ≤ 2 * C * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
  constructor <;> intro h f hf hdf hf2 hf2log
  · exact h f hf hdf hf2 hf2log
  · exact h f hf hdf hf2 hf2log

/-- Apply a logarithmic Sobolev inequality to an admissible test function. -/
theorem LogSobolevInequality.apply {μ : Measure E} {C : ℝ} (h : LogSobolevInequality μ C)
    (f : E → ℝ) (hf : ContDiff ℝ ∞ f)
    (hdf : MemLp (fun x ↦ ‖fderiv ℝ f x‖) 2 μ) (hf2 : Integrable (fun x ↦ f x ^ 2) μ)
    (hf2log : Integrable (fun x ↦ f x ^ 2 * Real.log (f x ^ 2)) μ) :
    entropy μ (fun x ↦ f x ^ 2) ≤ 2 * C * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ :=
  h f hf hdf hf2 hf2log

theorem LogSobolevInequality.mono {μ : Measure E} {C C' : ℝ} (h : LogSobolevInequality μ C)
    (hC : C ≤ C') : LogSobolevInequality μ C' := fun f hf hdf hf2 hf2log ↦
  (h f hf hdf hf2 hf2log).trans
    (mul_le_mul_of_nonneg_right (by linarith) (integral_nonneg fun _ ↦ sq_nonneg _))

end Definitions

end MeasureTheory.Measure

