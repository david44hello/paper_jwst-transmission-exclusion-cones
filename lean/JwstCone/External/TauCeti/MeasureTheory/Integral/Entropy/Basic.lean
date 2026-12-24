/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from https://github.com/TauCetiProject/TauCeti, commit 8da081f38942c3b2b4930ac863f772106d6ef9d8,
-- file TauCeti/MeasureTheory/Integral/Entropy/Basic.lean. Shortened to the declarations needed here, and adapted to Lean 4.35.0.
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import JwstCone.External.TauCeti.Analysis.SpecialFunctions.Log.MulLog

/-! # Entropy of a function with respect to a measure -/

public section

open scoped ENNReal Topology
open Set

namespace MeasureTheory.Measure

/-- The **entropy** `Ent_μ(g) = ∫ g log g dμ - (∫ g dμ) log (∫ g dμ)` of a function `g`.
This is real-valued even for nonintegrable inputs: each nonintegrable Bochner integral is zero.
It uses `0 log 0 = 0` and, for signed inputs, `Real.log x = Real.log |x|`. -/
noncomputable def entropy {α : Type*} {_ : MeasurableSpace α} (μ : Measure α) (g : α → ℝ) : ℝ :=
  ∫ x, g x * Real.log (g x) ∂μ - (∫ x, g x ∂μ) * Real.log (∫ x, g x ∂μ)

/-- The defining equation for measure entropy. -/
theorem entropy_def {α : Type*} {_ : MeasurableSpace α} (μ : Measure α) (g : α → ℝ) :
    entropy μ g =
      ∫ x, g x * Real.log (g x) ∂μ - (∫ x, g x ∂μ) * Real.log (∫ x, g x ∂μ) :=
  (rfl)

/-- The entropy of a constant under an arbitrary measure. For infinite total mass,
`μ.real univ` and the entropy are zero. -/
theorem entropy_const {α : Type*} [MeasurableSpace α] (μ : Measure α) (c : ℝ) :
    entropy μ (fun _ ↦ c) =
      μ.real univ * (c * Real.log c) -
        (μ.real univ * c) * Real.log (μ.real univ * c) := by
  simp [entropy_def, integral_const, smul_eq_mul]

@[simp]
theorem entropy_const_of_isProbabilityMeasure {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (c : ℝ) :
    entropy μ (fun _ ↦ c) = 0 := by
  simp [entropy_const, probReal_univ]

/-- Every function on a subsingleton probability space has zero entropy. -/
@[simp]
theorem entropy_eq_zero_of_subsingleton {α : Type*} [MeasurableSpace α] [Subsingleton α]
    (μ : Measure α) [IsProbabilityMeasure μ] (g : α → ℝ) :
    entropy μ g = 0 := by
  obtain ⟨a⟩ := nonempty_of_isProbabilityMeasure μ
  have hg : g = fun _ ↦ g a := funext fun x ↦ congrArg g (Subsingleton.elim x a)
  rw [hg, entropy_const_of_isProbabilityMeasure]

/-- On a finite measure space, an a.e. strongly measurable real function is integrable if its
`x log x` transform is integrable. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.integrable_of_integrable_mul_log {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → ℝ}
    (hf : AEStronglyMeasurable f P)
    (hlog : Integrable (fun x ↦ f x * Real.log (f x)) P) : Integrable f P := by
  refine ((integrable_const (1 : ℝ)).add hlog.norm).mono' hf ?_
  filter_upwards with x
  simp only [Pi.add_apply, Real.norm_eq_abs]
  have hbound := Real.self_sub_one_le_mul_log (abs_nonneg (f x))
  rw [Real.log_abs] at hbound
  rw [abs_mul]
  linarith only [hbound,
    mul_le_mul_of_nonneg_left (le_abs_self (Real.log (f x))) (abs_nonneg (f x))]

/-- Functional entropy is nonnegative under a probability measure for an a.e. nonnegative
function, when the function and its `x log x` transform are integrable. -/
theorem entropy_nonneg {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {g : α → ℝ} (hg : 0 ≤ᵐ[μ] g)
    (hgi : Integrable g μ) (hlog : Integrable (fun x ↦ g x * Real.log (g x)) μ) :
    0 ≤ entropy μ g := by
  have h := Real.convexOn_mul_log.map_integral_le Real.continuous_mul_log.continuousOn
    isClosed_Ici hg hgi hlog
  rw [entropy_def]
  linarith

/-- Entropy is preserved by transporting both the measure and function through a measurable
embedding. -/
theorem entropy_map {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
    {μ : Measure α} {φ : α → β} (hφ : MeasurableEmbedding φ) (g : β → ℝ) :
    entropy (μ.map φ) g = entropy μ (g ∘ φ) := by
  simp only [entropy, hφ.integral_map, Function.comp_apply]

/-- Composing an a.e. measurable function with a measure-preserving map preserves its entropy. -/
theorem _root_.MeasureTheory.MeasurePreserving.entropy_comp {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    {φ : α → β} (hφ : MeasurePreserving φ μ ν) {g : β → ℝ} (hg : AEMeasurable g ν) :
    μ.entropy (fun x ↦ g (φ x)) = ν.entropy g := by
  have hg' : AEMeasurable g (μ.map φ) := hφ.map_eq.symm ▸ hg
  have hlog : AEMeasurable (fun x ↦ g x * Real.log (g x)) (μ.map φ) :=
    Real.continuous_mul_log.measurable.comp_aemeasurable hg'
  rw [← hφ.map_eq, entropy_def, entropy_def,
    integral_map hφ.measurable.aemeasurable hg'.aestronglyMeasurable,
    integral_map hφ.measurable.aemeasurable hlog.aestronglyMeasurable]

end MeasureTheory.Measure
