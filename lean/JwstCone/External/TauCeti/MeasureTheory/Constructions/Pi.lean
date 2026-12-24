/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
-- Taken from https://github.com/TauCetiProject/TauCeti, commit 8da081f38942c3b2b4930ac863f772106d6ef9d8,
-- file TauCeti/MeasureTheory/Constructions/Pi.lean. Shortened to the declarations needed here, and adapted to Lean 4.35.0.
module

public import Mathlib
public import JwstCone.External.TauCeti.MeasureTheory.MeasurableSpace.Pi.SplitAt
import JwstCone.External.TauCeti.MeasureTheory.Measure.Prod

-- Access the outer-measure construction of `Measure.pi`, for product measures of non-σ-finite
-- factors.

/-! # Coordinate projections of finite product measures -/

public section

open Function MeasureTheory Set

open scoped ENNReal NNReal

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
  [∀ i, MeasurableSpace (α i)]

/-- **Splitting off one coordinate of a finite product measure.** `MeasurableEquiv.piSplitAt`,
which reads a product-distributed assignment as its value at `i₀` paired with its values at the
remaining indices, pushes `Measure.pi μ` forward to
`μ i₀ ⊗ Measure.pi fun j : {i // i ≠ i₀} => μ j`.

This is Mathlib's `MeasureTheory.measurePreserving_piEquivPiSubtypeProd` for the predicate
`(· = i₀)`, with the one-element factor collapsed to `μ i₀`. -/
theorem measurePreserving_piSplitAt (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] (i₀ : ι) :
    MeasurePreserving (MeasurableEquiv.piSplitAt i₀ α)
      (Measure.pi μ) ((μ i₀).prod (Measure.pi fun j : {i // i ≠ i₀} => μ j)) := by
  let _ : Unique {i : ι // i = i₀} := ⟨⟨⟨i₀, rfl⟩⟩, fun x => Subtype.ext x.property⟩
  let _ : Fintype {i : ι // i = i₀} := Subtype.fintype _
  have hfun :
      Prod.map (MeasurableEquiv.piUnique fun i : {i : ι // i = i₀} => α i) id ∘
        MeasurableEquiv.piEquivPiSubtypeProd α (· = i₀) =
      ⇑(MeasurableEquiv.piSplitAt i₀ α) := by
    funext x
    rw [MeasurableEquiv.piSplitAt_apply]
    -- The singleton factor evaluates at its default element `⟨i₀, rfl⟩`.
    rfl
  rw [← hfun]
  exact ((measurePreserving_piUnique fun i : {i : ι // i = i₀} => μ i).prod
    (MeasurePreserving.id (Measure.pi fun j : {i : ι // i ≠ i₀} => μ j))).comp
    (measurePreserving_piEquivPiSubtypeProd μ (· = i₀))

/-- **Resampling one coordinate.** Overwriting the `i`-th coordinate of a product sample by an
independent draw from `μ i` pushes `Measure.pi μ ⊗ μ i` forward to `μ i univ • Measure.pi μ`: the
discarded old coordinate contributes its total mass, which may be infinite. -/
theorem map_update_prod_pi (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] (i : ι) :
    Measure.map (fun q : (∀ j, α j) × α i => Function.update q.1 i q.2)
      ((Measure.pi μ).prod (μ i)) = μ i Set.univ • Measure.pi μ := by
  -- The refresh splits off the old coordinate, discards it and inserts the new one.
  let e := MeasurableEquiv.piSplitAt i α
  have hsplit := measurePreserving_piSplitAt μ i
  have hfun : (fun q : (∀ j, α j) × α i => Function.update q.1 i q.2) =
      e.symm ∘ Prod.swap ∘ Prod.map Prod.snd id ∘ Prod.map e id := by
    ext1 ⟨x, b⟩
    conv_lhs => rw [← e.symm_apply_apply x]
    exact MeasurableEquiv.update_piSplitAt_symm i (e x) b
  have hdrop : MeasurePreserving (Prod.snd : α i × (∀ j : {j // j ≠ i}, α j) → _)
      ((μ i).prod (Measure.pi fun j : {j // j ≠ i} => μ j))
      (μ i Set.univ • Measure.pi fun j : {j // j ≠ i} => μ j) :=
    ⟨measurable_snd, Measure.map_snd_prod⟩
  rw [hfun, ← Measure.map_map e.symm.measurable (by fun_prop),
    ← Measure.map_map measurable_swap (by fun_prop),
    ← Measure.map_map (measurable_snd.prodMap measurable_id) (e.measurable.prodMap measurable_id),
    (hsplit.prod (MeasurePreserving.id (μ i))).map_eq,
    (hdrop.prod (MeasurePreserving.id (μ i))).map_eq, Measure.prod_smul_left, Measure.map_smul,
    Measure.prod_swap, Measure.map_smul, (MeasurePreserving.symm e hsplit).map_eq]
  exacts [e.symm.measurable.aemeasurable, measurable_swap.aemeasurable]

/-- Resampling one probability coordinate of a product sample from an independent draw of that
coordinate's law preserves the product measure. -/
theorem measurePreserving_update_prod_pi (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    (i : ι) [IsProbabilityMeasure (μ i)] :
    MeasurePreserving (fun q : (∀ j, α j) × α i => Function.update q.1 i q.2)
      ((Measure.pi μ).prod (μ i)) (Measure.pi μ) :=
  ⟨measurable_update', by rw [map_update_prod_pi, measure_univ, one_smul]⟩

end TauCeti

