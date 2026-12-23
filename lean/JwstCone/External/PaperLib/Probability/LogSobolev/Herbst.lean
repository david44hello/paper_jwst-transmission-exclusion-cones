-- Taken from https://github.com/google-deepmind/formal-papers, commit bad099820035dac0f20e8ee86ef297a3174c1c3e,
-- file PaperLib/Probability/LogSobolev/Herbst.lean. Shortened to the declarations needed here, and adapted to Lean 4.35.0.
module

public import Mathlib
public import JwstCone.External.TauCeti.Probability.Concentration.Poincare.Herbst
public import JwstCone.External.TauCeti.Analysis.Calculus.BumpFunction.SmoothApprox.Basic
public import JwstCone.External.TauCeti.Analysis.SpecialFunctions.Pow.NNReal
public import JwstCone.External.TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
public import JwstCone.External.TauCeti.MeasureTheory.Integral.Bochner.Basic
public import JwstCone.External.TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
public import JwstCone.External.TauCeti.MeasureTheory.Integral.Entropy.Basic
public import JwstCone.External.TauCeti.MeasureTheory.Integral.Prod.Basic
public import JwstCone.External.TauCeti.MeasureTheory.Measure.Prod
public import JwstCone.External.TauCeti.MeasureTheory.OuterMeasure.AE
public import JwstCone.External.TauCeti.Probability.Moments.Basic
public import JwstCone.External.TauCeti.Probability.Moments.SubGaussian.Basic

/-! # The Herbst Argument, Sub-Gaussian Tails, and Transportation–Entropy Inequalities -/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff Topology NNReal ENNReal

namespace MeasureTheory.Measure

section SubgaussianHelpers

private lemma measureReal_ge_le_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {C K : ℝ≥0}
    (h : HasSubgaussianMGF X (C * K ^ 2) μ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {x | ε ≤ X x} ≤ exp (-ε ^ 2 / (2 * (C : ℝ) * (K : ℝ) ^ 2)) := by
  have hc : 2 * ((C * K ^ 2 : ℝ≥0) : ℝ) = 2 * (C : ℝ) * (K : ℝ) ^ 2 := by push_cast; ring
  simpa only [hc] using h.measure_ge_le hε

end SubgaussianHelpers

/-! ### Part 3: One-sided `K`-Lipschitz tail bound on finite-dimensional normed spaces -/

section LipschitzHerbst

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ]

/-- **One-sided Herbst tail bound for `K`-Lipschitz observables.** On a finite-dimensional real
normed space `E` with measurable open sets, if a probability measure `μ` satisfies
`LogSobolevInequality μ C` (`C : ℝ≥0`), then every `K`-Lipschitz function `f : E → ℝ` satisfies
`μ.real {x | ε ≤ f x - ∫ y, f y ∂μ} ≤ exp (-ε ^ 2 / (2 * C * K ^ 2))` for all `ε ≥ 0`. -/
theorem LogSobolevInequality.measureReal_sub_integral_ge_le_of_lipschitzWith
    {C K : ℝ≥0} (hLSI : μ.LogSobolevInequality C) {f : E → ℝ} (hf : LipschitzWith K f)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {x | ε ≤ f x - ∫ y, f y ∂μ} ≤ exp (-ε ^ 2 / (2 * (C : ℝ) * (K : ℝ) ^ 2)) :=
  measureReal_ge_le_of_hasSubgaussianMGF
    (by simpa only [Real.toNNReal_coe] using hLSI.hasSubgaussianMGF_of_lipschitzWith hf) hε

end LipschitzHerbst

end MeasureTheory.Measure
