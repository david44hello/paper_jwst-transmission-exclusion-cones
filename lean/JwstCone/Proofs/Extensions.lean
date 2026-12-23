-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
public import JwstCone.Defs.Basic
public import JwstCone.Proofs.Duality
public import JwstCone.Proofs.Consequences
public import JwstCone.Proofs.Sectors
public import JwstCone.Proofs.SectorResults
public import JwstCone.Proofs.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public section

open Set Real Filter MeasureTheory
open scoped Topology

namespace JwstCone

noncomputable section

variable {N Q : ℕ}

/-- Proof of real Farkas multiplier extraction from positive optimal slack via `v = -w`. -/
theorem thm1_farkas_of_pos_proof (I : Fin N → Fin Q → ℝ) (Dobs σ : Fin N → ℝ) (D0min D0max t : ℝ)
    (hQ : 0 < Q) (hI : ∀ i q, 0 < I i q) (hσ : ∀ i, 0 < σ i) (h0 : 0 < D0min)
    (h01 : D0min ≤ D0max) (h1 : D0max < 1) (ht : 0 ≤ t)
    (hpos : 0 < sStar I Dobs σ D0min D0max t) :
    ∃ (yp ym : Fin N → ℝ) (yhi ylo v : ℝ),
      (∀ i, 0 ≤ yp i) ∧ (∀ i, 0 ≤ ym i) ∧ 0 ≤ yhi ∧ 0 ≤ ylo ∧
      (∀ q, 0 ≤ (∑ i, (yp i * (Dobs i - 1 - t * σ i) - ym i * (Dobs i - 1 + t * σ i)) * I i q)
        + yhi - ylo + v) ∧
      (∀ q, 0 ≤ (∑ i, (yp i * (Dobs i - t * σ i) - ym i * (Dobs i + t * σ i)) * I i q) + v) ∧
      yhi * D0max - ylo * D0min + v < 0 := by
  obtain ⟨⟨yp, ym, yhi, ylo, w, hdual, heq⟩, _⟩ :=
    thm1_strong_duality_proof I Dobs σ D0min D0max t hQ hI hσ h0 h01 h1 ht
  obtain ⟨hyp, hym, hyhi, hylo, hocc, hunocc, _⟩ := hdual
  refine ⟨yp, ym, yhi, ylo, -w, hyp, hym, hyhi, hylo, ?_, ?_, ?_⟩
  · intro q
    have hq := hocc q
    linarith
  · intro q
    have hq := hunocc q
    linarith
  · unfold slackDualObjective at heq
    linarith

/-- Proof of continuous `M = ∞` radius-to-depth and `R_RMS` variance-correction bounds
combining `thm3B2_measure_proof` and `rms_integral` on the same probability space. -/
theorem thm3B2_measure_rms_proof {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (τ : Ω → ℝ) (hτm : Measurable τ) (hτ : ∀ ω, 0 < τ ω)
    (hint : Integrable τ P) (hlog : Integrable (fun ω => Real.log (τ ω)) P)
    (Rbot H Rstar : ℝ) (hRbot : 0 < Rbot) (hH : 0 < H) (_hRstar : 0 < Rstar)
    (hR2 : Integrable (fun ω => (Rbot + H * ein (τ ω)) ^ 2) P) :
    let R := fun ω => Rbot + H * ein (τ ω)
    let m := ∫ ω, R ω ∂P
    let q := ∫ ω, R ω ^ 2 ∂P
    m ≤ Real.sqrt q ∧
      Real.sqrt q ≤ m + (∫ ω, (R ω - m) ^ 2 ∂P) / (2 * Rbot) ∧
      (Rbot + H * ein (Real.exp (∫ ω, Real.log (τ ω) ∂P))) ^ 2 / Rstar ^ 2 ≤ q / Rstar ^ 2 ∧
      Real.sqrt q ≤ Rbot + H * ein (∫ ω, τ ω ∂P) + (∫ ω, (R ω - m) ^ 2 ∂P) / (2 * Rbot) := by
  intro R m q
  have hRp : ∀ᵐ ω ∂P, Rbot ≤ R ω :=
    Eventually.of_forall fun ω =>
      le_add_of_nonneg_right (mul_nonneg hH.le (ein_nonneg (hτ ω).le))
  have hRm : AEStronglyMeasurable R P :=
    ((continuous_const.add (continuous_const.mul ein_cont)).comp_aestronglyMeasurable
      hτm.aestronglyMeasurable)
  obtain ⟨hlo, hhi⟩ := rms_integral R Rbot hRbot hRp hRm hR2
  change m ≤ Real.sqrt q at hlo
  change Real.sqrt q - m ≤ (∫ ω, (R ω - m) ^ 2 ∂P) / (2 * Rbot) at hhi
  have hup : Real.sqrt q ≤ m + (∫ ω, (R ω - m) ^ 2 ∂P) / (2 * Rbot) := by linarith
  have hub : ∀ᵐ ω ∂P, phi (τ ω) ≤ 1 + Real.exp Real.eulerMascheroniConstant * τ ω :=
    Eventually.of_forall fun ω => phi_upper (hτ ω).le
  have hip : Integrable (fun ω => phi (τ ω)) P :=
    ((integrable_const (μ := P) (1 : ℝ)).add
      (hint.const_mul (Real.exp Real.eulerMascheroniConstant))).mono_nonneg
      (phi_cont.comp_aestronglyMeasurable hint.aestronglyMeasurable)
      (Eventually.of_forall fun _ => (Real.exp_pos _).le) hub
  have hie : Integrable (fun ω => ein (τ ω)) P :=
    hip.mono_nonneg (ein_cont.comp_aestronglyMeasurable hint.aestronglyMeasurable)
      (Eventually.of_forall fun ω => ein_nonneg (hτ ω).le)
      (Eventually.of_forall fun ω =>
        (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (ein (τ ω))))
  have hmean : m = Rbot + H * ∫ ω, ein (τ ω) ∂P := by
    change ∫ ω, (Rbot + H * ein (τ ω)) ∂P = Rbot + H * ∫ ω, ein (τ ω) ∂P
    rw [integral_add (integrable_const Rbot) (hie.const_mul H), integral_const, probReal_univ,
      one_smul, integral_const_mul]
  obtain ⟨hslo, hshi, _, _⟩ := thm3B2_measure_proof P τ hτm hτ hint hlog
  refine ⟨hlo, hup, ?_, hup.trans (add_le_add_left ?_ _)⟩
  · have hmin : Rbot + H * ein (Real.exp (∫ ω, Real.log (τ ω) ∂P)) ≤ Real.sqrt q :=
      (add_le_add_right (mul_le_mul_of_nonneg_left hslo hH.le) Rbot).trans (hmean ▸ hlo)
    have hm0 : 0 ≤ Rbot + H * ein (Real.exp (∫ ω, Real.log (τ ω) ∂P)) :=
      add_nonneg hRbot.le (mul_nonneg hH.le (ein_nonneg (Real.exp_pos _).le))
    have hq0 : 0 ≤ q := integral_nonneg fun _ => sq_nonneg _
    apply div_le_div_of_nonneg_right _ (sq_nonneg Rstar)
    exact ((sq_le_sq₀ hm0 (Real.sqrt_nonneg _)).mpr hmin).trans_eq (Real.sq_sqrt hq0)
  · rw [hmean]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hshi hH.le) Rbot

/-- Proof of end-to-end cloud-radius to slab-LP dual exclusion combining `instrument_slab` at
`d = 0`, `Real.sqrt_sq`, `thm3C_slab_necessary_proof`, and `thm3C_slab_farkas_proof` on one shared
matrix `K` (deck column `1` plus `e^γ`-scaled opacity columns) and one shared
nonnegative coefficient vector `c = Fin.cases κ (κ • w)` across all rows. -/
theorem thm3C_cloud_exclusion_proof (τs h rbar cl : ℝ) (hτs : IsKneeRoot τs) (hh : 0 < h)
    (hcl : 0 < cl) (hcl_le : cl ≤ Real.exp (-(τs - ein τs)))
    (S : Fin N → Fin Q → ℝ) (hS : ∀ i j, 0 ≤ S i j)
    (Dminus Dplus : Fin N → ℝ) (u v : Fin N → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hcol : ∀ j : Fin (Q + 1),
      ∑ i, (Fin.cases (1 : ℝ) (fun k => Real.exp Real.eulerMascheroniConstant * S i k) j) * v i ≤
        cl * ∑ i, (Fin.cases (1 : ℝ) (fun k => Real.exp Real.eulerMascheroniConstant * S i k) j) * u i)
    (hgap : ∑ i, u i * Real.exp ((Real.sqrt (Dplus i) - rbar) / h) <
      ∑ i, v i * Real.exp ((Real.sqrt (max (Dminus i) 0) - rbar) / h)) :
    ¬ ∃ (rcloud : ℝ) (w : Fin Q → ℝ) (r : Fin N → ℝ),
      (∀ j, 0 ≤ w j) ∧ (∀ i, 0 ≤ r i) ∧
      (∀ i, r i = rcloud + h * ein (∑ j, S i j * w j)) ∧
      (∀ i, r i ^ 2 ∈ Set.Icc (max (Dminus i) 0) (Dplus i)) := by
  let K : Fin N → Fin (Q + 1) → ℝ :=
    fun i => Fin.cases (1 : ℝ) (fun k => Real.exp Real.eulerMascheroniConstant * S i k)
  let eplus : Fin N → ℝ := fun i => (Real.sqrt (Dplus i) - rbar) / h
  let eminus : Fin N → ℝ := fun i => (Real.sqrt (max (Dminus i) 0) - rbar) / h
  rintro ⟨rcloud, w, r, hw, hr, hmod, hbox⟩
  let κ : ℝ := Real.exp ((rcloud - rbar) / h)
  have hκ : 0 < κ := Real.exp_pos _
  let c : Fin (Q + 1) → ℝ := Fin.cases κ (fun j => κ * w j)
  have hc : ∀ j : Fin (Q + 1), 0 ≤ c j := by
    intro j
    refine Fin.cases hκ.le (fun k => mul_nonneg hκ.le (hw k)) j
  have hKc : ∀ i, ∑ j : Fin (Q + 1), K i j * c j =
      κ + Real.exp Real.eulerMascheroniConstant * (κ * ∑ j : Fin Q, S i j * w j) := by
    intro i
    rw [Fin.sum_univ_succ]
    simp only [K, c, Fin.cases_zero, Fin.cases_succ, one_mul]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hfeas : ∀ i, Real.exp (eminus i) ≤ ∑ j, K i j * c j ∧
      cl * ∑ j, K i j * c j ≤ Real.exp (eplus i) := by
    intro i
    have hx : 0 ≤ ∑ j : Fin Q, S i j * w j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hS i j) (hw j)
    have hmodel : r i + 0 = rcloud + h * ein (∑ j : Fin Q, S i j * w j) := by
      rw [add_zero]
      exact hmod i
    obtain ⟨hslo, hshi⟩ := instrument_slab hτs.1 hτs.2 hx hh hmodel
    have hα : Real.exp ((0 : ℝ) / h) = 1 := by simp
    rw [hα, one_mul] at hslo hshi
    have hk_nn : 0 ≤ κ + Real.exp Real.eulerMascheroniConstant * (κ * ∑ j : Fin Q, S i j * w j) := by
      positivity
    have hcl_lo : cl * (∑ j : Fin (Q + 1), K i j * c j) ≤ Real.exp ((r i - rbar) / h) := by
      rw [hKc i]
      exact (mul_le_mul_of_nonneg_right hcl_le hk_nn).trans hslo
    have hcl_hi : Real.exp ((r i - rbar) / h) ≤ ∑ j : Fin (Q + 1), K i j * c j := by
      rw [hKc i]
      exact hshi
    have hsqrt : Real.sqrt (r i ^ 2) = r i := Real.sqrt_sq (hr i)
    have hslab : cl * (∑ j : Fin (Q + 1), K i j * c j) ≤
        Real.exp ((Real.sqrt (r i ^ 2) - rbar) / h) ∧
        Real.exp ((Real.sqrt (r i ^ 2) - rbar) / h) ≤ ∑ j : Fin (Q + 1), K i j * c j := by
      rw [hsqrt]
      exact ⟨hcl_lo, hcl_hi⟩
    obtain ⟨hneclo, hnechi⟩ :=
      thm3C_slab_necessary_proof h rbar (Dminus i) (Dplus i) (r i ^ 2)
        (∑ j : Fin (Q + 1), K i j * c j) cl hh hcl (sq_nonneg (r i)) (hbox i) hslab
    refine ⟨hneclo, ?_⟩
    rw [le_div_iff₀ hcl] at hnechi
    linarith
  exact thm3C_slab_farkas_proof K eplus eminus cl u v hu hv hcol hgap ⟨c, hc, hfeas⟩

end

end JwstCone
