/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from https://github.com/TauCetiProject/TauCeti, commit 8da081f38942c3b2b4930ac863f772106d6ef9d8,
-- file TauCeti/MeasureTheory/Measure/Prod.lean. Shortened to the declarations needed here, and adapted to Lean 4.35.0.
module

public import Mathlib

/-! # Marginal masses and sections of product measures -/

public section

open scoped ENNReal

namespace MeasureTheory.Measure

/-- An almost-everywhere property on a product holds in almost every section, with the second
coordinate chosen first. -/
theorem ae_ae_snd_of_ae_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    {P : α × β → Prop} (h : ∀ᵐ p ∂μ.prod ν, P p) :
    ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, P (x, y) :=
  ae_ae_of_ae_prod (measurePreserving_swap.quasiMeasurePreserving.ae h)

variable {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
  [MeasurableSingletonClass β] {π : Measure (α × β)}

end MeasureTheory.Measure

