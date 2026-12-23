/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
-- Taken from https://github.com/TauCetiProject/TauCeti, commit 8da081f38942c3b2b4930ac863f772106d6ef9d8,
-- file TauCeti/Analysis/Calculus/BumpFunction/Convolution.lean. Shortened to the declarations needed here, and adapted to Lean 4.35.0.
module

public import Mathlib
import JwstCone.External.TauCeti.Analysis.Calculus.BumpFunction.Normed
import JwstCone.External.TauCeti.MeasureTheory.Measure.Prod
public import JwstCone.External.TauCeti.Analysis.Convolution.Basic
public import JwstCone.External.TauCeti.Analysis.SpecialFunctions.Pow.NNReal
public import JwstCone.External.TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
public import JwstCone.External.TauCeti.MeasureTheory.Integral.Bochner.Basic

/-! # Uniform approximation by normalized bumps -/

public section

open ContinuousLinearMap MeasureTheory Filter Metric
open scoped Convolution Topology Pointwise NNReal ENNReal ContDiff

namespace ContDiffBump

section Local

variable {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [HasContDiffBump G]
  [MeasurableSpace G] {μ : Measure G} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Convolution with a nonnegative normalized bump averages the differences of translates: if
`dist (g (x - t)) (g (y - t)) ≤ B` for every `t` in the support `ball 0 ρ.rOut` of the bump, then
the convolutions at `x` and `y` are within `B` of each other. -/
theorem dist_normed_convolution_le_of_dist_sub_le [OpensMeasurableSpace G]
    [SecondCountableTopologyEither G F] {g : G → F} (hg : Continuous g)
    (ρ : ContDiffBump (0 : G)) {x y : G} {B : ℝ}
    (hB : ∀ t ∈ Metric.ball (0 : G) ρ.rOut, dist (g (x - t)) (g (y - t)) ≤ B) :
    dist ((ρ.normed μ ⋆[lsmul ℝ ℝ, μ] g) x) ((ρ.normed μ ⋆[lsmul ℝ ℝ, μ] g) y) ≤ B := by
  simp only [convolution_def, lsmul_apply]
  refine ρ.dist_integral_normed_smul_le ?_ hB
  exact ((hg.comp (continuous_const.sub continuous_id)).sub
    (hg.comp (continuous_const.sub continuous_id))).aestronglyMeasurable

end Local

end ContDiffBump

/-- Convolution with a nonnegative normalized bump preserves the Lipschitz constant,
including for Banach-valued functions. -/
theorem LipschitzWith.normed_convolution {G F : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [HasContDiffBump G] [MeasurableSpace G] [OpensMeasurableSpace G]
    {μ : Measure G} [NormedAddCommGroup F] [NormedSpace ℝ F] [SecondCountableTopologyEither G F]
    {g : G → F} {K : ℝ≥0} (hg : LipschitzWith K g) (ρ : ContDiffBump (0 : G)) :
    LipschitzWith K (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] g) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ ρ.dist_normed_convolution_le_of_dist_sub_le hg.continuous
    fun t _ ↦ by simpa only [dist_sub_right] using hg.dist_le_mul (x - t) (y - t)

/-- A normalized bump of outer radius `r` changes a Lipschitz function by at most `K * r`. -/
theorem LipschitzWith.dist_normed_convolution_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E → F} {K : ℝ≥0} (hf : LipschitzWith K f) (φ : ContDiffBump (0 : E)) (x : E) :
    dist ((φ.normed μ ⋆[lsmul ℝ ℝ, μ] f) x) (f x) ≤ K * φ.rOut := by
  simp only [convolution_def, lsmul_apply]
  conv_lhs => rhs; rw [← φ.integral_normed_smul μ (f x)]
  refine φ.dist_integral_normed_smul_le
    (((hf.continuous.comp (continuous_const.sub continuous_id)).sub
      continuous_const).aestronglyMeasurable) fun t ht ↦ ?_
  refine (hf.dist_le_mul (x - t) x).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
  simpa using (mem_ball.1 ht).le

