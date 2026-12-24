/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
-- Taken from https://github.com/TauCetiProject/TauCeti, commit 8da081f38942c3b2b4930ac863f772106d6ef9d8,
-- file TauCeti/MeasureTheory/Integral/Bochner/WithDensity.lean. Shortened to the declarations needed here, and adapted to Lean 4.35.0.
module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Integrals against a measure with density -/

public section

open MeasureTheory

open scoped ENNReal

namespace TauCeti

namespace MeasureTheory

variable {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure α} {g : α → F} {ρ : α → ℝ} {s : Set α}

/-- For a measure presented by a real-valued density `ρ`, a function is integrable iff its scalar
product with `ρ` is integrable against the reference measure. The density need only be nonnegative
a.e.; the `ℝ≥0∞`-valued density used in the presentation is its `ENNReal.ofReal` lift. -/
theorem integrable_withDensity_ofReal_iff (hρ : AEMeasurable ρ μ) (hnn : 0 ≤ᵐ[μ] ρ) :
    Integrable g (μ.withDensity (fun x => ENNReal.ofReal (ρ x))) ↔
      Integrable (fun x => ρ x • g x) μ := by
  have hlt : ∀ᵐ x ∂μ, ENNReal.ofReal (ρ x) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [integrable_withDensity_iff_integrable_smul₀' hρ.ennreal_ofReal hlt]
  refine integrable_congr ?_
  filter_upwards [hnn] with x hx
  rw [ENNReal.toReal_ofReal hx]

/-- For a measure presented by a real-valued density `ρ`, integration is integration of the
`ρ`-weighted integrand against the reference measure. This is the integral counterpart of
`TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff`, and it needs no integrability
hypothesis: when the integrand is not integrable both sides are `0`.

It specializes Mathlib's `integral_withDensity_eq_integral_toReal_smul₀` to densities of the form
`ENNReal.ofReal ∘ ρ`, where the `toReal` of the density reduces to `ρ` itself. -/
theorem integral_withDensity_ofReal (hρ : AEMeasurable ρ μ) (hnn : 0 ≤ᵐ[μ] ρ) (g : α → F) :
    ∫ x, g x ∂(μ.withDensity fun x => ENNReal.ofReal (ρ x)) = ∫ x, ρ x • g x ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ hρ.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [hnn] with x hx
  rw [ENNReal.toReal_ofReal hx]

/-- Integrating a density that is nonnegative and measurable on `s` computes the real mass of `s`
under the measure presented by that density. The set `s` need only be null-measurable for the
reference measure. The nonnegativity and measurability hypotheses are only local to `s`, and no
integrability is needed: when the integral is infinite both sides are `0`. -/
theorem measureReal_withDensity_ofReal (hnn : 0 ≤ᵐ[μ.restrict s] ρ)
    (hs : NullMeasurableSet s μ) (hρ : AEMeasurable ρ (μ.restrict s)) :
    (μ.withDensity (fun x => ENNReal.ofReal (ρ x))).real s = ∫ x in s, ρ x ∂μ := by
  rw [measureReal_def, withDensity_apply₀ _ hs,
    integral_eq_lintegral_of_nonneg_ae hnn hρ.aestronglyMeasurable]

end MeasureTheory

end TauCeti
