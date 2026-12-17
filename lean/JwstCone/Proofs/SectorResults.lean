-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
public import JwstCone.Proofs.Profile
public import JwstCone.Proofs.Consequences
public import JwstCone.Proofs.Sectors
public import JwstCone.Defs.Basic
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

variable {N Q : ℕ}

private lemma mean_radius {M : ℕ} (w τ : Fin M → ℝ) (hw1 : ∑ i, w i = 1) (b H : ℝ) :
    ∑ i, w i * (b + H * ein (τ i)) = b + H * ∑ i, w i * ein (τ i) := by
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul]
  rw [Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private lemma variance_sum {M : ℕ} (w d : Fin M → ℝ) (hw1 : ∑ i, w i = 1) :
    ∑ i, w i * (d i - ∑ j, w j * d j) ^ 2 =
      ∑ i, w i * d i ^ 2 - (∑ i, w i * d i) ^ 2 := by
  let m := ∑ i, w i * d i
  calc
    _ = ∑ i, (w i * d i ^ 2 - w i * d i * (2 * m) + w i * m ^ 2) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold m
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hw1]
      unfold m
      ring

theorem thm3B1_nonisothermal_proof (τ : ℝ → ℝ) (Rbot Hmin Hmax : ℝ)
    (hdiff : ∀ z, Rbot ≤ z → DifferentiableAt ℝ τ z) (hpos : ∀ z, Rbot ≤ z → 0 < τ z)
    (_hanti : StrictAntiOn τ (Set.Ici Rbot)) (hlim : Tendsto τ atTop (𝓝 0)) (hHmin : 0 < Hmin)
    (hH : ∀ z, Rbot ≤ z → Hmin ≤ opticalScaleHeight τ z ∧ opticalScaleHeight τ z ≤ Hmax) :
    IntegrableOn (fun z => 1 - Real.exp (-τ z)) (Set.Ioi Rbot) ∧
      Hmin * ein (τ Rbot) ≤ ∫ z in Set.Ioi Rbot, (1 - Real.exp (-τ z)) ∧
      ∫ z in Set.Ioi Rbot, (1 - Real.exp (-τ z)) ≤ Hmax * ein (τ Rbot) := by
  apply profile_bound Rbot Hmin Hmax τ (opticalScaleHeight τ) hpos hlim _ hHmin hH
  intro z hz
  unfold opticalScaleHeight
  rw [inv_inv, neg_neg]
  exact ((hdiff z hz).log (hpos z hz).ne').hasDerivAt

theorem thm3B2_sandwich_proof {M : ℕ} (w τ : Fin M → ℝ) (hw : ∀ ℓ, 0 ≤ w ℓ) (hw1 : ∑ ℓ, w ℓ = 1)
    (hτ : ∀ ℓ, 0 < τ ℓ) :
    ein (∏ ℓ, τ ℓ ^ w ℓ) ≤ ∑ ℓ, w ℓ * ein (τ ℓ) ∧
      ∑ ℓ, w ℓ * ein (τ ℓ) ≤ ein (∑ ℓ, w ℓ * τ ℓ) := by
  rw [← geometric_product w τ hτ]
  exact sectors w τ hw hw1 hτ

theorem thm3B2_lifted_proof {M : ℕ} (w τ : Fin M → ℝ) (hw : ∀ ℓ, 0 ≤ w ℓ) (hw1 : ∑ ℓ, w ℓ = 1)
    (hτ : ∀ ℓ, 0 < τ ℓ) (Rbot H : ℝ) (hH : 0 < H) :
    Real.exp ((∑ ℓ, w ℓ * (Rbot + H * ein (τ ℓ)) - Rbot) / H) = ∏ ℓ, phi (τ ℓ) ^ w ℓ ∧
      ∏ ℓ, phi (τ ℓ) ^ w ℓ ≤ ∑ ℓ, w ℓ * phi (τ ℓ) ∧
      ∑ ℓ, w ℓ * phi (τ ℓ) ≤ 1 + Real.exp Real.eulerMascheroniConstant * ∑ ℓ, w ℓ * τ ℓ := by
  rw [← lifted_product w τ]
  refine ⟨?_, lifted_sectors w τ hw hw1 hτ⟩
  rw [mean_radius w τ hw1 Rbot H, add_sub_cancel_left, mul_div_cancel_left₀ _ hH.ne']

theorem thm3B2_rms_proof {M : ℕ} (w τ : Fin M → ℝ) (hw : ∀ ℓ, 0 ≤ w ℓ) (hw1 : ∑ ℓ, w ℓ = 1)
    (hτ : ∀ ℓ, 0 < τ ℓ) (Rbot H Rstar : ℝ) (hRbot : 0 < Rbot) (hH : 0 < H) (_hRstar : 0 < Rstar) :
    ∑ ℓ, w ℓ * (Rbot + H * ein (τ ℓ)) ≤ Real.sqrt (∑ ℓ, w ℓ * (Rbot + H * ein (τ ℓ)) ^ 2) ∧
      Real.sqrt (∑ ℓ, w ℓ * (Rbot + H * ein (τ ℓ)) ^ 2) ≤
        ∑ ℓ, w ℓ * (Rbot + H * ein (τ ℓ)) +
          (∑ ℓ, w ℓ * (H * ein (τ ℓ)) ^ 2 - (∑ ℓ, w ℓ * (H * ein (τ ℓ))) ^ 2) / (2 * Rbot) ∧
      (Rbot + H * ein (∏ ℓ, τ ℓ ^ w ℓ)) ^ 2 / Rstar ^ 2 ≤
        (∑ ℓ, w ℓ * (Rbot + H * ein (τ ℓ)) ^ 2) / Rstar ^ 2 ∧
      Real.sqrt (∑ ℓ, w ℓ * (Rbot + H * ein (τ ℓ)) ^ 2) ≤
        Rbot + H * ein (∑ ℓ, w ℓ * τ ℓ) +
          (∑ ℓ, w ℓ * (H * ein (τ ℓ)) ^ 2 - (∑ ℓ, w ℓ * (H * ein (τ ℓ))) ^ 2) / (2 * Rbot) := by
  let d := fun ℓ => H * ein (τ ℓ)
  let R := fun ℓ => Rbot + d ℓ
  let m := ∑ ℓ, w ℓ * R ℓ
  let q := ∑ ℓ, w ℓ * R ℓ ^ 2
  let V := (∑ ℓ, w ℓ * d ℓ ^ 2) - (∑ ℓ, w ℓ * d ℓ) ^ 2
  have hr : ∀ ℓ, Rbot ≤ R ℓ := fun ℓ => le_add_of_nonneg_right
    (mul_nonneg hH.le (ein_nonneg (hτ ℓ).le))
  obtain ⟨hlo,hhi⟩ := rms_bound w R Rbot hRbot hw hw1 hr
  have hvar : (∑ ℓ, w ℓ * (R ℓ - m) ^ 2) = V := by
    have hm : m = Rbot + ∑ ℓ, w ℓ * d ℓ := by
      simp only [m, R, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul]
    rw [hm]
    simp only [R, add_sub_add_left_eq_sub]
    exact variance_sum w d hw1
  change √q - m ≤ (∑ ℓ, w ℓ * (R ℓ - m) ^ 2) / (2 * Rbot) at hhi
  rw [hvar] at hhi
  have hup : √q ≤ m + V / (2 * Rbot) := by linarith
  obtain ⟨hslo,hshi⟩ := thm3B2_sandwich_proof w τ hw hw1 hτ
  have hmean : m = Rbot + H * ∑ ℓ, w ℓ * ein (τ ℓ) := mean_radius w τ hw1 Rbot H
  refine ⟨hlo,hup,?_,hup.trans (add_le_add_left ?_ _)⟩
  · have hmin : Rbot + H * ein (∏ ℓ, τ ℓ ^ w ℓ) ≤ √q :=
      (add_le_add_right (mul_le_mul_of_nonneg_left hslo hH.le) Rbot).trans (hmean ▸ hlo)
    have hm0 := add_nonneg hRbot.le (mul_nonneg hH.le
      (ein_nonneg (show 0 ≤ ∏ ℓ, τ ℓ ^ w ℓ from
        Finset.prod_nonneg fun ℓ _ => Real.rpow_nonneg (hτ ℓ).le _)))
    have hq : 0 ≤ q := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact (sq_le_sq₀ hm0 (sqrt_nonneg _)).mpr hmin |>.trans_eq (sq_sqrt hq)
  · rw [hmean]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hshi hH.le) Rbot

theorem thm3B2_measure_proof {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (τ : Ω → ℝ) (_hτm : Measurable τ) (hτ : ∀ ω, 0 < τ ω) (hint : Integrable τ P)
    (hlog : Integrable (fun ω => Real.log (τ ω)) P) :
    ein (Real.exp (∫ ω, Real.log (τ ω) ∂P)) ≤ ∫ ω, ein (τ ω) ∂P ∧
      ∫ ω, ein (τ ω) ∂P ≤ ein (∫ ω, τ ω ∂P) ∧
      Real.exp (∫ ω, ein (τ ω) ∂P) ≤ ∫ ω, phi (τ ω) ∂P ∧
      ∫ ω, phi (τ ω) ∂P ≤ 1 + Real.exp Real.eulerMascheroniConstant * ∫ ω, τ ω ∂P := by
  exact sector_integrals τ (Eventually.of_forall hτ) hint hlog

end

end JwstCone
