/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from https://github.com/TauCetiProject/TauCeti, commit 8da081f38942c3b2b4930ac863f772106d6ef9d8,
-- file TauCeti/Analysis/Calculus/Gradient.lean. Shortened to the declarations needed here, and adapted to Lean 4.35.0.
module

public import Mathlib
-- Private: the derivative sum and scalar rules, the symmetry of second derivatives and the local
-- Lipschitz property of `C¹` maps are used only inside the proofs below.

/-! # The gradient is an isometric conjugate-linear image of the Fréchet derivative -/

public section

namespace TauCeti

open InnerProductSpace

open Filter
open scoped ComplexConjugate Gradient Topology

variable {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [CompleteSpace F] {f g : F → 𝕜} {x : F}

/-- The gradient has the same norm as the Fréchet derivative it represents: `toDual` is an
isometry. -/
theorem norm_gradient_eq_norm_fderiv (f : F → 𝕜) (x : F) : ‖∇ f x‖ = ‖fderiv 𝕜 f x‖ :=
  (toDual 𝕜 F).symm.norm_map _

/-- The gradient is the Riesz representative of the Fréchet derivative, pointwise: `∇ f` is
`(toDual 𝕜 F).symm ∘ fderiv 𝕜 f`. -/
theorem gradient_eq_toDual_symm_comp_fderiv (f : F → 𝕜) :
    ∇ f = (toDual 𝕜 F).symm ∘ fderiv 𝕜 f :=
  rfl

/-- The gradient of an arbitrary function is Borel measurable, as is its Fréchet derivative
(`measurable_fderiv`); no differentiability is assumed, the gradient being `0` where `f` is not
differentiable. -/
@[fun_prop]
theorem measurable_gradient [MeasurableSpace F] [BorelSpace F] (f : F → 𝕜) : Measurable (∇ f) := by
  rw [gradient_eq_toDual_symm_comp_fderiv]
  exact (toDual 𝕜 F).symm.continuous.measurable.comp (measurable_fderiv 𝕜 f)

end TauCeti
