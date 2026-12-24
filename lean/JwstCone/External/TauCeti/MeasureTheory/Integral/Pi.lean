/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from https://github.com/TauCetiProject/TauCeti, commit 8da081f38942c3b2b4930ac863f772106d6ef9d8,
-- file TauCeti/MeasureTheory/Integral/Pi.lean. Shortened to the declarations needed here, and adapted to Lean 4.35.0.
module

public import Mathlib
public import JwstCone.External.TauCeti.MeasureTheory.Constructions.Pi
import JwstCone.External.TauCeti.MeasureTheory.Function.Lp.Iterated
import JwstCone.External.TauCeti.MeasureTheory.Integral.Prod.Basic

/-! # Integrals over finite product measures -/

public section

open Function MeasureTheory MeasureTheory.Measure

open scoped ENNReal NNReal

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
  [∀ i, MeasurableSpace (α i)]

/-- Refreshing one coordinate with an independent sample preserves the lower integral over a
finite product of probability measures. -/
theorem lintegral_pi_update (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {g : (∀ i, α i) → ℝ≥0∞} (hg : Measurable g) (i : ι) :
    (∫⁻ x, ∫⁻ y, g (Function.update x i y) ∂μ i ∂Measure.pi μ) =
      ∫⁻ x, g x ∂Measure.pi μ := by
  have hm : Measurable (fun q : (∀ j, α j) × α i ↦ g (Function.update q.1 i q.2)) :=
    hg.comp measurable_update'
  apply lintegral_eq_of_lmarginal_eq (μ := μ) {i} hm.lintegral_prod_right hg
  simp only [lmarginal_singleton]
  funext x
  simp only [Function.update_idem]
  simp

/-- For an `Lᵖ` function on a finite product of σ-finite measures, almost every section along a
finite factor is again in `Lᵖ` under that factor. -/
theorem ae_memLp_pi_update {E : Type*} [TopologicalSpace E] [ESeminormedAddMonoid E]
    (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] (i : ι) [IsFiniteMeasure (μ i)] {p : ℝ≥0∞}
    {g : (∀ i, α i) → E} (hL : MemLp g p (Measure.pi μ)) :
    ∀ᵐ x ∂Measure.pi μ, MemLp (fun y ↦ g (Function.update x i y)) p (μ i) := by
  refine (MemLp.comp_of_map ?_ measurable_update'.aemeasurable).ae_memLp_prod_right
  rw [map_update_prod_pi]
  exact hL.smul_measure (measure_ne_top _ _)

/-- A predicate holding almost everywhere under a product of σ-finite measures also holds
almost everywhere along almost every section that varies one coordinate. -/
theorem ae_ae_pi_update (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] (i : ι)
    {p : (∀ i, α i) → Prop} (hp : ∀ᵐ x ∂Measure.pi μ, p x) :
    ∀ᵐ x ∂Measure.pi μ, ∀ᵐ y ∂μ i, p (update x i y) := by
  have hupdate : QuasiMeasurePreserving (fun q : (∀ j, α j) × α i ↦ update q.1 i q.2)
      ((Measure.pi μ).prod (μ i)) (Measure.pi μ) := by
    refine ⟨measurable_update', ?_⟩
    rw [map_update_prod_pi]
    exact Measure.smul_absolutelyContinuous
  exact ae_ae_of_ae_prod (hupdate.ae hp)

/-- The pullback `(y, a) ↦ T (update y i a)` of an integrable function `T` along the refresh of a
finite coordinate is integrable: the refresh pushes `Measure.pi P ⊗ P i` forward to a finite
multiple of `Measure.pi P` (`TauCeti.map_update_prod_pi`). -/
theorem integrable_comp_update_prod (P : ∀ i, Measure (α i)) [∀ i, SigmaFinite (P i)] (i : ι)
    [IsFiniteMeasure (P i)] {ε : Type*} [TopologicalSpace ε] [ESeminormedAddMonoid ε]
    {T : (∀ i, α i) → ε}
    (hT : Integrable T (Measure.pi P)) :
    Integrable (fun q : (∀ j, α j) × α i ↦ T (update q.1 i q.2)) ((Measure.pi P).prod (P i)) := by
  refine Integrable.comp_measurable ?_ measurable_update'
  rw [map_update_prod_pi]
  exact hT.smul_measure (measure_ne_top _ _)

end TauCeti
