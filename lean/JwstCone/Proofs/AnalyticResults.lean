-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
public import JwstCone.Proofs.Identities
public import JwstCone.Proofs.Profile
public import JwstCone.Proofs.Consequences
public import JwstCone.Proofs.Lift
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



theorem thm2A_gauge_proof (h r0 Δr : ℝ) (hh : 0 < h) (K : Fin N → Fin Q → ℝ) (c : Fin Q → ℝ)
    (hpos : ∀ i, 0 < ∑ j, K i j * c j) :
    (∀ i, logOpacityRadius h (r0 + Δr) K (Real.exp (-Δr / h) • c) i =
        logOpacityRadius h r0 K c i) ∧
      (∀ j, 0 ≤ c j → 0 ≤ (Real.exp (-Δr / h) • c) j) ∧
      (∀ j j', (Real.exp (-Δr / h) • c) j / (Real.exp (-Δr / h) • c) j' = c j / c j') ∧
      ∀ j, (Real.exp (-Δr / h) • c) j = 0 ↔ c j = 0 := by
  refine ⟨?_, fun j hj => mul_nonneg (exp_pos _).le hj, ?_, ?_⟩
  · intro i
    simp only [logOpacityRadius, Pi.smul_apply, smul_eq_mul, sum_scale,
      log_mul (exp_pos _).ne' (hpos i).ne', log_exp]
    field_simp
    ring
  · exact fun j j' => mul_div_mul_left _ _ (exp_pos _).ne'
  · exact fun j => mul_eq_zero_iff_left (exp_pos _).ne'

theorem thm2B_lifting_proof {M : ℕ} (K : Fin N → Fin Q → ℝ) (allowed : Fin Q → Prop)
    (ch : Fin N → Fin (M + 1)) (robs : Fin N → ℝ) (δ : Fin (M + 1) → ℝ) (h rbar : ℝ) (hh : 0 < h) :
    (∃ Δr : Fin (M + 1) → ℝ, Δr 0 = 0 ∧ (∀ m, |Δr m| ≤ δ m) ∧
        ∃ (r0 : ℝ) (c : Fin Q → ℝ), (∀ j, 0 ≤ c j) ∧ (∀ j, ¬ allowed j → c j = 0) ∧
          ∀ i, 0 < ∑ j, K i j * c j ∧ robs i + Δr (ch i) = logOpacityRadius h r0 K c i) ↔
      (∃ α : Fin (M + 1) → ℝ, α 0 = 1 ∧
        (∀ m, Real.exp (-δ m / h) ≤ α m ∧ α m ≤ Real.exp (δ m / h)) ∧
        ∃ c : Fin Q → ℝ, (∀ j, 0 ≤ c j) ∧ (∀ j, ¬ allowed j → c j = 0) ∧
          ∀ i, α (ch i) * Real.exp ((robs i - rbar) / h) = ∑ j, K i j * c j) := by
  let ban : Set (Fin Q) := {j | ¬allowed j}
  constructor
  · rintro ⟨d,hd,hd',r₀,c,hc,hb,he⟩
    obtain ⟨a,y,ha,ha',hy,hy',hs⟩ :=
      (offset_iff K robs ch 0 δ ban r₀ rbar h hh).mp
        ⟨d,c,hd,hd',hc,hb,fun i => (he i).1,fun i => (he i).2⟩
    exact ⟨a,ha,ha',y,hy,hy',hs⟩
  · rintro ⟨a,ha,ha',y,hy,hy',hs⟩
    obtain ⟨d,c,hd,hd',hc,hb,hp,he⟩ :=
      (offset_iff K robs ch 0 δ ban rbar rbar h hh).mpr ⟨a,y,ha,ha',hy,hy',hs⟩
    exact ⟨d,hd,hd',rbar,c,hc,hb,fun i => ⟨hp i,he i⟩⟩

theorem thm2B_additive_box_proof (Dobs Dbase ΔD ΔDmax t σ : ℝ) (hΔ : |ΔD| ≤ ΔDmax)
    (hfit : |Dobs - (Dbase + ΔD)| ≤ t * σ) :
    Dbase ∈ Set.Icc (Dobs - t * σ - ΔDmax) (Dobs + t * σ + ΔDmax) := by
  exact depth_box hΔ hfit

theorem eq7_ein_identity_proof (τ : ℝ) (hτ : 0 < τ) :
    ein τ = Real.log τ + Real.eulerMascheroniConstant + expIntE1 τ := by
  exact ein_eq_log_gamma_E1 hτ

theorem eq7_isothermal_proof (H τ0 R : ℝ) (hH : 0 < H) (hτ0 : 0 < τ0) :
    IntegrableOn (fun z => 1 - Real.exp (-(τ0 * Real.exp (-(z - R) / H)))) (Set.Ioi R) ∧
      ∫ z in Set.Ioi R, (1 - Real.exp (-(τ0 * Real.exp (-(z - R) / H)))) = H * ein τ0 := by
  let τ := fun z => τ0 * exp (-(z - R) / H)
  have hp : ∀ z ∈ Ici R, 0 < τ z := fun z _ => mul_pos hτ0 (exp_pos _)
  have hl : Tendsto τ atTop (𝓝 0) := by
    have ht : Tendsto (fun z : ℝ => -(z - R) / H) atTop atBot := by
      refine tendsto_atBot.2 fun b => ?_
      filter_upwards [eventually_ge_atTop (R - b * H)] with t ht
      exact (div_le_iff₀ hH).mpr (by linarith)
    simpa [τ, Function.comp_def] using (tendsto_exp_atBot.comp ht).const_mul τ0
  have hd : ∀ z ∈ Ici R, HasDerivAt (fun t => log (τ t)) (-H⁻¹) z := by
    intro z _
    simp only [τ, log_mul hτ0.ne' (exp_pos _).ne', log_exp]
    simpa [div_eq_mul_inv] using ((((hasDerivAt_id' z).sub_const R).fun_neg.div_const H).const_add (log τ0))
  obtain ⟨hi,hlo,hhi⟩ := profile_bound R H H τ (fun _ => H) hp hl hd hH
    (fun _ _ => ⟨le_rfl,le_rfl⟩)
  have he : τ R = τ0 := by simp [τ]
  rw [he] at hlo hhi
  exact ⟨hi,le_antisymm hhi hlo⟩

theorem thm3A_root_unique_proof : ∃! τ : ℝ, IsKneeRoot τ := by
  exact knee_exists_unique

theorem thm3A_kneeGap_proof (τs : ℝ) (hτs : IsKneeRoot τs) :
    kneeGap 0 = 0 ∧ Tendsto kneeGap atTop (𝓝 0) ∧ (∀ τ, 0 ≤ τ → 0 ≤ kneeGap τ) ∧
      (∀ τ, 0 ≤ τ → τ ≠ τs → kneeGap τ < kneeGap τs) ∧ kneeGap τs = τs - ein τs := by
  exact ⟨gap_zero, gap_tendsto, fun _ => gap_nonneg,
    fun _ => gap_lt_knee hτs.1 hτs.2, gap_at_knee hτs.2⟩

theorem thm3A_lambertW_proof (τs : ℝ) (hτs : IsKneeRoot τs) :
    -τs - Real.exp (-Real.eulerMascheroniConstant) < -1 ∧
      (-τs - Real.exp (-Real.eulerMascheroniConstant)) *
          Real.exp (-τs - Real.exp (-Real.eulerMascheroniConstant)) =
        -Real.exp (-Real.eulerMascheroniConstant) *
          Real.exp (-Real.exp (-Real.eulerMascheroniConstant)) ∧
      ∀ w : ℝ, w ≤ -1 →
        w * Real.exp w = -Real.exp (-Real.eulerMascheroniConstant) *
          Real.exp (-Real.exp (-Real.eulerMascheroniConstant)) →
        w = -τs - Real.exp (-Real.eulerMascheroniConstant) := by
  obtain ⟨h₁,h₂⟩ := knee_branch hτs.1 hτs.2
  refine ⟨h₁,h₂,?_⟩
  have hanti : StrictAntiOn (fun w : ℝ => w * exp w) (Iic (-1)) := by
    refine strictAntiOn_of_deriv_neg (convex_Iic _) (by fun_prop) ?_
    rw [interior_Iic]
    intro w hw
    rw [((hasDerivAt_id' w).fun_mul (Real.hasDerivAt_exp w)).deriv, ← add_mul]
    exact mul_neg_of_neg_of_pos (by change w < -1 at hw; linarith) (exp_pos _)
  exact fun _ hw he => hanti.injOn hw h₁.le (he.trans h₂.symm)

theorem thm3A_slab_proof (τs : ℝ) (hτs : IsKneeRoot τs) (κ τl : ℝ) (hκ : 0 < κ) (hτl : 0 ≤ τl) :
    Real.exp (-(τs - ein τs)) * (κ + Real.exp Real.eulerMascheroniConstant * τl) ≤
        κ * phi (τl / κ) ∧
      κ * phi (τl / κ) ≤ κ + Real.exp Real.eulerMascheroniConstant * τl ∧
      Real.exp (-(τs - ein τs)) * (κ + Real.exp Real.eulerMascheroniConstant * (κ * τs)) =
        κ * phi (κ * τs / κ) := by
  have hx := div_nonneg hτl hκ.le
  have hi := mul_le_mul_of_nonneg_left (phi_upper hx) hκ.le
  have lo := mul_le_mul_of_nonneg_left (phi_lower hτs.1 hτs.2 hx) hκ.le
  have eq : κ * (1 + exp eulerMascheroniConstant * (τl / κ)) =
      κ + exp eulerMascheroniConstant * τl := by field_simp
  rw [eq] at hi
  rw [mul_left_comm, eq] at lo
  refine ⟨lo,hi,?_⟩
  rw [mul_div_cancel_left₀ _ hκ.ne', (slab_contacts hτs.2).2]
  ring

theorem thm3A_phi_deriv_proof (τ : ℝ) (hτ : 0 < τ) :
    HasDerivAt phi (phi τ * ((1 - Real.exp (-τ)) / τ)) τ ∧
      0 < phi τ * ((1 - Real.exp (-τ)) / τ) ∧
      HasDerivAt (deriv phi) (phi τ * Real.exp (-τ) / τ ^ 2 * (τ - 1 + Real.exp (-τ))) τ ∧
      0 < phi τ * Real.exp (-τ) / τ ^ 2 * (τ - 1 + Real.exp (-τ)) := by
  have h := phi_d2_pos hτ
  have hd := (differentiableAt_of_deriv_ne_zero h.ne').hasDerivAt
  rw [phi_d2 hτ] at h hd
  exact ⟨phi_hasDeriv hτ, mul_pos (exp_pos _) (div_pos
    (sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hτ))) hτ), hd, h⟩

theorem thm3A_phi_strict_proof : StrictMonoOn phi (Set.Ioi 0) ∧ StrictConvexOn ℝ (Set.Ioi 0) phi := by
  exact ⟨phi_strictMono.mono Ioi_subset_Ici_self,
    phi_strictConvex.subset Ioi_subset_Ici_self (convex_Ioi _)⟩

theorem thm3A_phi_slope_zero_proof : HasDerivAt phi (phiSlope 0) 0 := by
  exact phiSlope_deriv le_rfl

theorem thm3A_perspective_proof (κ τl : ℝ) (hκ : 0 < κ) (hτl : 0 ≤ τl) :
    IsGreatest {v | ∃ u : ℝ, 0 ≤ u ∧ v = (phi u - u * phiSlope u) * κ + phiSlope u * τl}
        (κ * phi (τl / κ)) ∧
      ∀ u : ℝ, 0 ≤ u → u ≠ τl / κ →
        (phi u - u * phiSlope u) * κ + phiSlope u * τl < κ * phi (τl / κ) := by
  have hx := div_nonneg hτl hκ.le
  have hcontact : κ * phi (τl / κ) =
      (phi (τl / κ) - τl / κ * phiSlope (τl / κ)) * κ + phiSlope (τl / κ) * τl := by
    field_simp
    ring
  have hlt : ∀ u, 0 ≤ u → u ≠ τl / κ →
      (phi u - u * phiSlope u) * κ + phiSlope u * τl < κ * phi (τl / κ) := by
    intro u hu hne
    have h := mul_lt_mul_of_pos_right (phi_tangent_strict hu hx hne.symm) hκ
    rw [(phiSlope_deriv hu).deriv, add_mul, mul_assoc (phiSlope u), div_mul_cancel₀ _ hκ.ne'] at h
    linarith
  refine ⟨⟨⟨τl / κ,hx,hcontact⟩,?_⟩, hlt⟩
  rintro _ ⟨u,hu,rfl⟩
  rcases eq_or_ne u (τl / κ) with rfl | h
  · exact hcontact.ge
  · exact (hlt u hu h).le

end

end JwstCone
