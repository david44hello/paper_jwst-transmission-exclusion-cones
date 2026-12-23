/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from https://github.com/TauCetiProject/TauCeti, commit 8da081f38942c3b2b4930ac863f772106d6ef9d8,
-- file TauCeti/MeasureTheory/Integral/Prod/Basic.lean. Shortened to the declarations needed here, and adapted to Lean 4.35.0.
module

public import Mathlib
import JwstCone.External.TauCeti.MeasureTheory.Measure.Prod

/-! # Product-measure helpers -/

public section

namespace TauCeti

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal ProbabilityTheory

variable {α β γ E : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {mγ : MeasurableSpace γ} {μ : Measure α} {ν : Measure β} {κ : Measure γ}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An a.e. nonnegative, a.e. strongly measurable function with a.e. integrable sections vanishes
almost everywhere where its second marginal vanishes. -/
theorem _root_.MeasureTheory.Measure.ae_eq_zero_of_marginal_right_eq_zero
    (μ : Measure α) (ν : Measure β)
    [SFinite μ] [SFinite ν] {g : α × β → ℝ}
    (hnonneg : 0 ≤ᵐ[μ.prod ν] g) (hg : AEStronglyMeasurable g (μ.prod ν))
    (hsections : ∀ᵐ y ∂ν, Integrable (fun x ↦ g (x, y)) μ) :
    ∀ᵐ p ∂μ.prod ν, (∫ x, g (x, p.2) ∂μ) = 0 → g p = 0 := by
  let b : β → ℝ := fun y ↦ ∫ x, g (x, y) ∂μ
  let bad : Set (β × α) := {p | b p.1 = 0 ∧ g (p.2, p.1) ≠ 0}
  have hbmeas : AEMeasurable (fun p : β × α ↦ b p.1) (ν.prod μ) :=
    hg.prod_swap.integral_prod_right'.aemeasurable.comp_quasiMeasurePreserving
      quasiMeasurePreserving_fst
  have hgmeas : AEMeasurable (fun p : β × α ↦ g (p.2, p.1)) (ν.prod μ) :=
    hg.prod_swap.aemeasurable
  have hbad : NullMeasurableSet bad (ν.prod μ) :=
    (nullMeasurableSet_eq_fun hbmeas aemeasurable_const).inter
      (nullMeasurableSet_eq_fun hgmeas aemeasurable_const).compl
  have hnull_sections : ∀ᵐ y ∂ν, μ (Prod.mk y ⁻¹' bad) = 0 := by
    filter_upwards [Measure.ae_ae_snd_of_ae_prod μ ν hnonneg, hsections] with y hy hyi
    by_cases hz : b y = 0
    · have hzero := (integral_eq_zero_iff_of_nonneg_ae hy hyi).mp hz
      apply measure_eq_zero_iff_ae_notMem.2
      filter_upwards [hzero] with x hx
      simp [bad, hx]
    · simp [bad, hz]
  have hbad_zero : (ν.prod μ) bad = 0 := by
    rw [Measure.prod_apply₀ hbad]
    exact lintegral_eq_zero_of_ae_eq_zero hnull_sections
  have hforward := measurePreserving_swap.quasiMeasurePreserving.ae
    (measure_eq_zero_iff_ae_notMem.1 hbad_zero)
  filter_upwards [hforward] with p hp
  intro hz
  by_contra hn
  exact hp ⟨hz, hn⟩

/-- The second marginal of an a.e. nonnegative product function is a.e. nonnegative. -/
theorem _root_.MeasureTheory.Measure.ae_nonneg_integral_prod_right
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν] {g : α × β → ℝ}
    (hnonneg : 0 ≤ᵐ[μ.prod ν] g) :
    0 ≤ᵐ[ν] fun y ↦ ∫ x, g (x, y) ∂μ := by
  filter_upwards [Measure.ae_ae_snd_of_ae_prod μ ν hnonneg] with _ hy
  exact integral_nonneg_of_ae hy

/-- An a.e. nonnegative, a.e. strongly measurable product function with a.e. integrable sections
becomes integrable when multiplied by an arbitrary (not necessarily measurable) second-factor
weight if its weighted second marginal is integrable. -/
theorem _root_.MeasureTheory.Measure.integrable_mul_comp_snd_of_integrable_marginal_mul
    (μ : Measure α) (ν : Measure β)
    [SFinite μ] [SFinite ν] {g : α × β → ℝ} {w : β → ℝ}
    (hnonneg : 0 ≤ᵐ[μ.prod ν] g) (hg : AEStronglyMeasurable g (μ.prod ν))
    (hsections : ∀ᵐ y ∂ν, Integrable (fun x ↦ g (x, y)) μ)
    (hmarg : Integrable (fun y ↦ (∫ x, g (x, y) ∂μ) * w y) ν) :
    Integrable (fun p ↦ g p * w p.2) (μ.prod ν) := by
  let b : β → ℝ := fun y ↦ ∫ x, g (x, y) ∂μ
  -- `w` is a.e. measurable where `b ≠ 0` (recover it from `b * w`), and `g` vanishes a.e. where
  -- `b = 0`, so `g * w ∘ snd` is a.e. strongly measurable
  have hbm : AEStronglyMeasurable (fun p : α × β ↦ b p.2) (μ.prod ν) :=
    hg.prod_swap.integral_prod_right'.comp_quasiMeasurePreserving quasiMeasurePreserving_snd
  have hbw : AEStronglyMeasurable (fun p : α × β ↦ b p.2 * w p.2) (μ.prod ν) :=
    hmarg.aestronglyMeasurable.comp_quasiMeasurePreserving quasiMeasurePreserving_snd
  have hmeas : AEStronglyMeasurable (fun p ↦ g p * w p.2) (μ.prod ν) := by
    refine ((hg.mul hbw).mul hbm.aemeasurable.inv.aestronglyMeasurable).congr ?_
    filter_upwards [Measure.ae_eq_zero_of_marginal_right_eq_zero μ ν hnonneg hg hsections]
      with p hp
    simp only [Pi.mul_apply, Pi.inv_apply]
    by_cases hb : b p.2 = 0
    · simp [hp hb]
    · field_simp
  apply (integrable_prod_iff' hmeas).2
  constructor
  · filter_upwards [hsections] with y hy
    exact hy.mul_const _
  · apply hmarg.norm.congr
    filter_upwards [Measure.ae_ae_snd_of_ae_prod μ ν hnonneg] with y hy
    have hb : 0 ≤ b y := integral_nonneg_of_ae hy
    calc
      ‖b y * w y‖ = b y * ‖w y‖ := by
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hb]
      _ = ∫ x, g (x, y) * ‖w y‖ ∂μ := (integral_mul_const _ _).symm
      _ = ∫ x, ‖g (x, y) * w y‖ ∂μ := by
        apply integral_congr_ae
        filter_upwards [hy] with x hx
        simp only [Pi.zero_apply] at hx
        simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg hx]

end TauCeti

