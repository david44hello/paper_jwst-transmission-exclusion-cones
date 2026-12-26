/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from https://github.com/TauCetiProject/TauCeti, commit 8da081f38942c3b2b4930ac863f772106d6ef9d8,
-- file TauCeti/Probability/Distributions/Gaussian/Basic.lean. Shortened to the declarations needed here, and adapted to Lean 4.35.0.
module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-! # Closed forms for the real Gaussian density -/

public section

namespace TauCeti.Probability

open Filter ProbabilityTheory Real
open scoped Topology NNReal

/-- The derivative of the Gaussian density in its real argument is `-(x - μ) / v` times the
density. At zero variance both sides vanish. -/
theorem hasDerivAt_gaussianPDFReal (μ : ℝ) (v : ℝ≥0) (x : ℝ) :
    HasDerivAt (gaussianPDFReal μ v) (-(x - μ) / (v : ℝ) * gaussianPDFReal μ v x) x := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [gaussianPDFReal_zero_var]
  rw [gaussianPDFReal_def]
  -- the derivative of the exponent `-(x - μ) ^ 2 / (2 * v)`
  have hq := (((hasDerivAt_id' x).sub_const μ).fun_pow 2).fun_neg.div_const (2 * (v : ℝ))
  convert hq.exp.const_mul (√(2 * π * (v : ℝ)))⁻¹ using 1
  field_simp
  ring

/-- At positive variance, a function is integrable against `gaussianReal μ v` if and only if its
product with the Gaussian density is Lebesgue integrable. -/
theorem integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {g : ℝ → E} :
    MeasureTheory.Integrable g (gaussianReal μ v) ↔
      MeasureTheory.Integrable (fun x => gaussianPDFReal μ v x • g x) := by
  rw [gaussianReal_of_var_ne_zero μ hv,
    MeasureTheory.integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF μ v)
      (MeasureTheory.ae_of_all _ fun _ => gaussianPDF_lt_top)]
  simp only [toReal_gaussianPDF]

end TauCeti.Probability
