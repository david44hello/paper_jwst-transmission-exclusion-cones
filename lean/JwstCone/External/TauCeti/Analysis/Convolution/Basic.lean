/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from https://github.com/TauCetiProject/TauCeti, commit 8da081f38942c3b2b4930ac863f772106d6ef9d8,
-- file TauCeti/Analysis/Convolution/Basic.lean. Shortened to the declarations needed here, and adapted to Lean 4.35.0.
module

public import Mathlib
public import JwstCone.External.TauCeti.Analysis.SpecialFunctions.Pow.NNReal
public import JwstCone.External.TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
public import JwstCone.External.TauCeti.MeasureTheory.Integral.Bochner.Basic
public import JwstCone.External.TauCeti.MeasureTheory.Measure.Prod

/-! # Convolution existence and continuous linear maps -/

public section

open MeasureTheory
open scoped Convolution ENNReal

namespace MeasureTheory

open ContinuousLinearMap Filter Metric Topology

section OneSided

variable {G : Type*} [SeminormedAddCommGroup G] [MeasurableSpace G] {μ : Measure G}
  {ρ g : G → ℝ} {x₀ : G} {R c : ℝ}

/-- **Lower bounds survive mollification.** If `ρ` is a nonnegative kernel of integral `1`
supported in `ball 0 R` and `c ≤ g` on `ball x₀ R`, then `c ≤ (ρ ⋆ g) x₀`. -/
theorem le_convolution_lsmul_of_forall_le (hρs : Function.support ρ ⊆ ball 0 R)
    (hρ0 : ∀ y, 0 ≤ ρ y) (hρ1 : ∫ y, ρ y ∂μ = 1) (hg : ConvolutionExistsAt ρ g x₀ (lsmul ℝ ℝ) μ)
    (h : ∀ y ∈ ball x₀ R, c ≤ g y) : c ≤ (ρ ⋆[lsmul ℝ ℝ, μ] g) x₀ := by
  calc c = ∫ y, ρ y * c ∂μ := by rw [integral_mul_const, hρ1, one_mul]
    _ ≤ (ρ ⋆[lsmul ℝ ℝ, μ] g) x₀ := by
      rw [convolution_def]
      refine integral_mono ((integrable_of_integral_eq_one hρ1).mul_const c) hg.integrable
        fun y ↦ ?_
      by_cases hy : ρ y = 0
      · simp [hy]
      have hy' : y ∈ ball (0 : G) R := hρs hy
      rw [mem_ball_zero_iff] at hy'
      exact mul_le_mul_of_nonneg_left (h _ (by simpa [dist_eq_norm] using hy')) (hρ0 y)

/-- **Upper bounds survive mollification.** If `ρ` is a nonnegative kernel of integral `1`
supported in `ball 0 R` and `g ≤ c` on `ball x₀ R`, then `(ρ ⋆ g) x₀ ≤ c`. -/
theorem convolution_lsmul_le_of_forall_le (hρs : Function.support ρ ⊆ ball 0 R)
    (hρ0 : ∀ y, 0 ≤ ρ y) (hρ1 : ∫ y, ρ y ∂μ = 1) (hg : ConvolutionExistsAt ρ g x₀ (lsmul ℝ ℝ) μ)
    (h : ∀ y ∈ ball x₀ R, g y ≤ c) : (ρ ⋆[lsmul ℝ ℝ, μ] g) x₀ ≤ c := by
  have hneg : (ρ ⋆[lsmul ℝ ℝ, μ] fun y ↦ -g y) x₀ = -(ρ ⋆[lsmul ℝ ℝ, μ] g) x₀ := by
    simp [convolution_def, integral_neg]
  have := le_convolution_lsmul_of_forall_le (c := -c) (g := fun y ↦ -g y) hρs hρ0 hρ1
    (by simpa [ConvolutionExistsAt] using hg.integrable.neg) fun y hy ↦ neg_le_neg (h y hy)
  linarith

variable {ι : Type*} {l : Filter ι} {ρ : ι → G → ℝ}

end OneSided

end MeasureTheory
