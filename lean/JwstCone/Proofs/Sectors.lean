-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
public import JwstCone.Proofs.Knee
public import JwstCone.Proofs.Curvature
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
public section

open Set Real Filter MeasureTheory
open scoped Topology

namespace JwstCone

noncomputable section

local notation "γ" => Real.eulerMascheroniConstant

section Finite

variable {ι : Type*} [Fintype ι]

lemma sectors (w τ : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (ht : ∀ i, 0 < τ i) :
    ein (exp (∑ i, w i * log (τ i))) ≤ ∑ i, w i * ein (τ i) ∧
    ∑ i, w i * ein (τ i) ≤ ein (∑ i, w i * τ i) := by
  constructor
  · simpa only [smul_eq_mul, exp_log (ht _)] using
      ein_log_strictConvex.convexOn.map_sum_le (fun i _ => hw i) hs
        (fun i _ => mem_univ (log (τ i)))
  · exact ein_strictConcave.concaveOn.le_map_sum (fun i _ => hw i) hs
      (fun i _ => (show τ i ∈ Ici 0 from (ht i).le))

lemma geometric_product (w τ : ι → ℝ) (ht : ∀ i, 0 < τ i) :
    exp (∑ i, w i * log (τ i)) = ∏ i, τ i ^ w i := by
  rw [exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [mul_comm, rpow_def_of_pos (ht i)]

lemma lifted_sectors (w τ : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (ht : ∀ i, 0 < τ i) :
    exp (∑ i, w i * ein (τ i)) ≤ ∑ i, w i * phi (τ i) ∧
    ∑ i, w i * phi (τ i) ≤ 1 + exp γ * ∑ i, w i * τ i := by
  constructor
  · exact convexOn_exp.map_sum_le (fun i _ => hw i) hs (fun i _ => mem_univ (ein (τ i)))
  · calc
      _ ≤ ∑ i, w i * (1 + exp γ * τ i) :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (phi_upper (ht i).le) (hw i))
      _ = _ := by
        simp only [mul_add, mul_one, Finset.sum_add_distrib, hs, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

lemma lifted_product (w τ : ι → ℝ) :
    exp (∑ i, w i * ein (τ i)) = ∏ i, phi (τ i) ^ w i := by
  simpa only [phi, log_exp] using geometric_product w (fun i => exp (ein (τ i))) (fun _ => exp_pos _)

/-- A precise error bound for replacing the root-mean-square radius by
the arithmetic mean. The numerator is the weighted variance. -/
lemma rms_bound (w R : ι → ℝ) (b : ℝ) (hb : 0 < b) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) (hr : ∀ i, b ≤ R i) :
    let m := ∑ i, w i * R i
    let q := ∑ i, w i * R i ^ 2
    m ≤ √q ∧ √q - m ≤ (∑ i, w i * (R i - m) ^ 2) / (2 * b) := by
  intro m q
  have hbm : b ≤ m := by
    calc
      b = ∑ i, w i * b := by rw [← Finset.sum_mul, hs, one_mul]
      _ ≤ m := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hr i) (hw i)
  have hvar : (∑ i, w i * (R i - m) ^ 2) = q - m ^ 2 := by
    calc
      _ = ∑ i, (w i * R i ^ 2 - (w i * R i) * (2 * m) + w i * m ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
          ← Finset.sum_mul, hs]
        change q - m * (2 * m) + 1 * m ^ 2 = _
        ring
  have hq : m ^ 2 ≤ q := by
    rw [← sub_nonneg, ← hvar]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have hm := Real.le_sqrt_of_sq_le hq
  refine ⟨hm, ?_⟩
  rw [hvar, le_div_iff₀ (by positivity : 0 < 2 * b)]
  calc
    _ ≤ (√q - m) * (√q + m) := mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hm)
    _ = q - m ^ 2 := by nlinarith [sq_sqrt ((sq_nonneg m).trans hq)]

end Finite

/-- Jensen inequalities for a probability distribution of sectors.
Ordinary real expectations are used when the means are finite. -/
lemma sector_integrals {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (τ : Ω → ℝ) (hp : ∀ᵐ z ∂μ, 0 < τ z) (ht : Integrable τ μ)
    (hl : Integrable (fun z => log (τ z)) μ) :
    ein (exp (∫ z, log (τ z) ∂μ)) ≤ (∫ z, ein (τ z) ∂μ) ∧
    (∫ z, ein (τ z) ∂μ) ≤ ein (∫ z, τ z ∂μ) ∧
    exp (∫ z, ein (τ z) ∂μ) ≤ (∫ z, phi (τ z) ∂μ) ∧
    (∫ z, phi (τ z) ∂μ) ≤ 1 + exp γ * (∫ z, τ z ∂μ) := by
  have hub : ∀ᵐ z ∂μ, phi (τ z) ≤ 1 + exp γ * τ z := hp.mono fun _ h => phi_upper h.le
  have hip : Integrable (fun z => phi (τ z)) μ :=
    ((integrable_const (μ := μ) (1 : ℝ)).add (ht.const_mul (exp γ))).mono_nonneg
      (phi_cont.comp_aestronglyMeasurable ht.aestronglyMeasurable)
      (Eventually.of_forall fun _ => (exp_pos _).le) hub
  have hie : Integrable (fun z => ein (τ z)) μ := by
    apply hip.mono_nonneg (ein_cont.comp_aestronglyMeasurable ht.aestronglyMeasurable)
      (hp.mono fun _ h => ein_nonneg h.le)
    exact Eventually.of_forall fun z => (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (ein (τ z)))
  have hc : (fun z => ein (exp (log (τ z)))) =ᵐ[μ] fun z => ein (τ z) :=
    hp.mono fun _ hz => by simp only [exp_log hz]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← integral_congr_ae hc]
    exact ein_log_strictConvex.convexOn.map_integral_le
      (ein_cont.comp continuous_exp).continuousOn isClosed_univ
      (Eventually.of_forall fun _ => mem_univ _) hl (hie.congr hc.symm)
  · exact ein_strictConcave.concaveOn.le_map_integral ein_cont.continuousOn isClosed_Ici
      (hp.mono fun _ h => h.le) ht hie
  · exact convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
      (Eventually.of_forall fun _ => mem_univ _) hie hip
  · have h := integral_mono_ae hip
      ((integrable_const (μ := μ) (1 : ℝ)).add (ht.const_mul (exp γ))) hub
    simpa [Pi.add_def, integral_add (integrable_const (1 : ℝ)) (ht.const_mul (exp γ)),
      integral_const_mul] using h

end

end JwstCone
