/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from https://github.com/TauCetiProject/TauCeti, commit 8da081f38942c3b2b4930ac863f772106d6ef9d8,
-- file TauCeti/Topology/MetricSpace/Lipschitz/Extension.lean. Shortened to the declarations needed here, and adapted to Lean 4.35.0.
module

public import Mathlib.Topology.MetricSpace.Lipschitz

/-! # Range-preserving real Lipschitz extension -/

public section

open Set
open scoped NNReal

/-- Real Lipschitz data valued in a nonempty closed interval have an extension with the
same Lipschitz constant and values in that interval on the whole space. -/
theorem LipschitzOnWith.extend_real_mem_Icc {X : Type*} [PseudoMetricSpace X]
    {f : X → ℝ} {s : Set X} {K : ℝ≥0} (hf : LipschitzOnWith K f s)
    {a b : ℝ} (hab : a ≤ b) (hmem : ∀ x ∈ s, f x ∈ Icc a b) :
    ∃ g : X → ℝ, LipschitzWith K g ∧ EqOn f g s ∧ ∀ x, g x ∈ Icc a b := by
  obtain ⟨g, hg, heq⟩ := hf.extend_real
  refine ⟨fun x => (projIcc a b hab (g x) : ℝ), ?_, ?_, fun x => (projIcc _ _ _ _).property⟩
  · simpa only [one_mul, Function.comp_def] using
      (LipschitzWith.subtype_val (Icc a b)).comp ((LipschitzWith.projIcc hab).comp hg)
  · intro x hx
    simp only [← heq hx, projIcc_of_mem hab (hmem x hx)]
