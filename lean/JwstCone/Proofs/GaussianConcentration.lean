-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import JwstCone.External.PaperLib.Probability.LogSobolev.Gaussian

/-!
# Gaussian concentration, in the form that display (15) uses

The inequality is due to Borell (1975) and Tsirelson, Ibragimov, and Sudakov (1976). The Lean proof is
the one of `ProbabilityTheory.measureReal_stdGaussian_sub_integral_ge_le_of_lipschitzWith` in PaperLib:
Gross's logarithmic Sobolev inequality for the Gaussian measure, and Herbst's argument. The files of
PaperLib and Tau Ceti that it needs are in `JwstCone/External/`.
-/

public section

namespace JwstCone

open MeasureTheory ProbabilityTheory

/-- For a standard Gaussian vector `z` in `ℝ^N` and an `L`-Lipschitz function `f`,
`P(f(z) ≥ E f(z) + t) ≤ exp(-t²/(2 L²))` for every `t ≥ 0`. For `L = 0` Lean reads the right side as `1`. -/
theorem gaussian_concentration {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℝ} {L : NNReal}
    (hf : LipschitzWith L f) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian (EuclideanSpace ℝ (Fin N))).real
        {z | (∫ x, f x ∂stdGaussian (EuclideanSpace ℝ (Fin N))) + t ≤ f z} ≤
      Real.exp (-t ^ 2 / (2 * (L : ℝ) ^ 2)) := by
  simpa only [le_sub_iff_add_le, add_comm] using
    measureReal_stdGaussian_sub_integral_ge_le_of_lipschitzWith hf ht

end JwstCone
