/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from https://github.com/TauCetiProject/TauCeti, commit 8da081f38942c3b2b4930ac863f772106d6ef9d8,
-- file TauCeti/MeasureTheory/Integral/WithLp.lean. Shortened to the declarations needed here, and adapted to Lean 4.35.0.
module

public import Mathlib
public import JwstCone.External.TauCeti.Analysis.Calculus.FDeriv.Pi.Lp
public import JwstCone.External.TauCeti.MeasureTheory.Constructions.Pi
public import JwstCone.External.TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
public import JwstCone.External.TauCeti.MeasureTheory.Measure.Prod

/-! # Derivative energy on `L^p` products -/

public section

open MeasureTheory
open scoped ENNReal

namespace PiLp

section Gradient

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace 𝕜 (E i)] [∀ i, CompleteSpace (E i)]
  [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] [∀ i, SecondCountableTopology (E i)]

/-- Each coordinate of the gradient of a scalar function on `PiLp 2 E` inherits the `Lᵠ`
integrability of the norm of its derivative. -/
theorem memLp_norm_gradient_apply {ν : Measure (PiLp 2 E)} {f : PiLp 2 E → 𝕜} {q : ℝ≥0∞}
    (hf : MemLp (fun z ↦ ‖fderiv 𝕜 f z‖) q ν) (i : ι) :
    MemLp (fun z ↦ ‖gradient f z i‖) q ν :=
  hf.mono' (by fun_prop) (ae_of_all _ fun z ↦ by
    simpa only [Real.norm_of_nonneg (norm_nonneg _), TauCeti.norm_gradient_eq_norm_fderiv] using
      norm_apply_le (gradient f z) i)

/-- The derivative energy of a scalar function on `PiLp 2 E` under any measure is the sum over
the coordinates of the energies of the coordinates of its gradient. -/
theorem sum_lintegral_enorm_gradient_apply_sq (ν : Measure (PiLp 2 E)) (f : PiLp 2 E → 𝕜) :
    ∑ i, ∫⁻ z, ‖gradient f z i‖ₑ ^ 2 ∂ν = ∫⁻ z, ‖fderiv 𝕜 f z‖ₑ ^ 2 ∂ν := by
  rw [← lintegral_finsetSum' _ fun i _ ↦ by fun_prop]
  refine lintegral_congr fun z ↦ ?_
  rw [← ofReal_norm, ← TauCeti.norm_gradient_eq_norm_fderiv, ← ENNReal.ofReal_pow (norm_nonneg _),
    norm_sq_eq_of_L2, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

end Gradient

end PiLp
