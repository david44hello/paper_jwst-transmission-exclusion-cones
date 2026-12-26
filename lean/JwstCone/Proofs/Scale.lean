-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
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

private lemma scaled_row (K : Fin N → Fin Q → ℝ) (hK : ∀ i j, 0 ≤ K i j)
    (r : Fin N → ℝ) (s c : Fin Q → ℝ) (i : Fin N) :
    (∑ j, eqMatHi K r s i j * (exp (s j) * c j)) = (∑ j, K i j * c j) / exp (r i) := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold eqMatHi
  split
  next hz => simp [hz]
  next h =>
    rw [exp_sub, exp_sub, exp_log (lt_of_le_of_ne (hK i j) (Ne.symm h))]
    field_simp

theorem thm3C_sign_proof (Dminus Dplus : ℝ) :
    (Dplus < 0 → Set.Icc Dminus Dplus ∩ Set.Ici 0 = ∅) ∧
      (Dplus = 0 → Dminus ≤ 0 → Set.Icc Dminus Dplus ∩ Set.Ici 0 = {0}) ∧
      (Dplus ≤ 0 → ∀ D ∈ Set.Icc Dminus Dplus, ¬ 0 < D) := by
  refine ⟨?_, ?_, fun h _ hD => not_lt.mpr (hD.2.trans h)⟩
  · intro h
    exact Set.eq_empty_of_forall_notMem fun _ hx => (h.not_ge (hx.2.trans hx.1.2))
  · rintro rfl hmin
    ext x
    exact ⟨fun hx => le_antisymm hx.1.2 hx.2, fun hx => by
      rw [show x = 0 from hx]
      exact ⟨⟨hmin, le_rfl⟩,le_rfl⟩⟩

theorem thm3C_lift_proof (h rbar Dminus Dplus : ℝ) (hh : 0 < h) (hDp : 0 < Dplus) :
    StrictMonoOn (fun D : ℝ => Real.exp ((Real.sqrt D - rbar) / h)) (Set.Ici 0) ∧
      (∀ D, 0 ≤ D → (D ∈ Set.Icc (max Dminus 0) Dplus ↔
        Real.exp ((Real.sqrt D - rbar) / h) ∈
          Set.Icc (Real.exp ((Real.sqrt (max Dminus 0) - rbar) / h))
            (Real.exp ((Real.sqrt Dplus - rbar) / h)))) ∧
      (Dminus ≤ 0 → Set.Ioc 0 Dplus ⊆ Set.Icc (max Dminus 0) Dplus) := by
  have hm : StrictMonoOn (fun x : ℝ => exp ((√x - rbar) / h)) (Ici 0) := by
    intro x hx y _ hxy
    exact exp_lt_exp.mpr (div_lt_div_of_pos_right
      (sub_lt_sub_right (Real.sqrt_lt_sqrt hx hxy) _) hh)
  refine ⟨hm, ?_, ?_⟩
  · intro D hD
    exact and_congr (hm.le_iff_le (le_max_right _ _) hD).symm
      (hm.le_iff_le hD hDp.le).symm
  · intro h
    rw [max_eq_right h]
    exact Ioc_subset_Icc_self

theorem thm3C_slab_necessary_proof (h rbar Dminus Dplus D k cl : ℝ) (hh : 0 < h) (hcl : 0 < cl)
    (_hD0 : 0 ≤ D) (hD : D ∈ Set.Icc (max Dminus 0) Dplus)
    (hslab : cl * k ≤ Real.exp ((Real.sqrt D - rbar) / h) ∧
      Real.exp ((Real.sqrt D - rbar) / h) ≤ k) :
    Real.exp ((Real.sqrt (max Dminus 0) - rbar) / h) ≤ k ∧
      k ≤ Real.exp ((Real.sqrt Dplus - rbar) / h) / cl := by
  refine ⟨le_trans ?_ hslab.2, (le_div_iff₀ hcl).mpr ?_⟩
  · exact exp_le_exp.mpr (div_le_div_of_nonneg_right
      (sub_le_sub_right (sqrt_le_sqrt hD.1) _) hh.le)
  · rw [mul_comm]
    exact hslab.1.trans (exp_le_exp.mpr (div_le_div_of_nonneg_right
      (sub_le_sub_right (sqrt_le_sqrt hD.2) _) hh.le))

theorem thm3C_equilibration_proof (K : Fin N → Fin Q → ℝ) (hK : ∀ i j, 0 ≤ K i j)
    (eplus eminus rlo : Fin N → ℝ) (s : Fin Q → ℝ) (cl : ℝ) (_hcl : 0 < cl) (c : Fin Q → ℝ)
    (_hc : ∀ j, 0 ≤ c j) :
    (∀ i, cl * ∑ j, eqMatHi K eplus s i j * (Real.exp (s j) * c j) ≤ 1 ∧
        -(∑ j, eqMatLo K rlo s i j * (Real.exp (s j) * c j)) ≤ -Real.exp (eminus i - rlo i)) ↔
      ∀ i, Real.exp (eminus i) ≤ ∑ j, K i j * c j ∧ cl * ∑ j, K i j * c j ≤ Real.exp (eplus i) := by
  apply forall_congr'
  intro i
  change _ ∧ -(∑ j, eqMatHi K rlo s i j * (exp (s j) * c j)) ≤ _ ↔ _
  rw [scaled_row K hK eplus s c i, scaled_row K hK rlo s c i,
    neg_le_neg_iff, exp_sub, ← mul_div_assoc, div_le_iff₀ (exp_pos _), one_mul,
    div_le_div_iff_of_pos_right (exp_pos _), and_comm]

theorem thm3C_equilibration_bounds_proof (K : Fin N → Fin Q → ℝ) (hK : ∀ i j, 0 ≤ K i j)
    (eplus eminus rlo : Fin N → ℝ) (s : Fin Q → ℝ)
    (hs : ∀ i j, 0 < K i j → Real.log (K i j) - eplus i ≤ s j) (hr : ∀ i, eminus i ≤ rlo i)
    (hr' : ∀ i j, 0 < K i j → Real.log (K i j) - s j ≤ rlo i) :
    (∀ i j, eqMatHi K eplus s i j ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i j, eqMatLo K rlo s i j ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ i, -Real.exp (eminus i - rlo i) ∈ Set.Icc (-1 : ℝ) 0 := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    unfold eqMatHi
    split
    · exact ⟨le_rfl,zero_le_one⟩
    next h => exact ⟨(exp_pos _).le, exp_le_one_iff.mpr (sub_nonpos.mpr
      (hs i j (lt_of_le_of_ne (hK i j) (Ne.symm h))))⟩
  · intro i j
    unfold eqMatLo
    split
    · exact ⟨le_rfl,zero_le_one⟩
    next h => exact ⟨(exp_pos _).le, exp_le_one_iff.mpr (by
      linarith [hr' i j (lt_of_le_of_ne (hK i j) (Ne.symm h))])⟩
  · intro i
    exact ⟨neg_le_neg (exp_le_one_iff.mpr (sub_nonpos.mpr (hr i))), neg_nonpos.mpr (exp_pos _).le⟩

theorem thm3C_printed_shifts_proof (K : Fin N → Fin Q → ℝ) (eplus eminus : Fin N → ℝ)
    (hcol : ∀ j, ∃ i, 0 < K i j) :
    ∃ s : Fin Q → ℝ, (∀ i j, 0 < K i j → Real.log (K i j) - eplus i ≤ s j) ∧
      (∀ j, ∃ i, 0 < K i j ∧ s j = Real.log (K i j) - eplus i) ∧
      ∃ rlo : Fin N → ℝ, (∀ i, eminus i ≤ rlo i) ∧
        (∀ i j, 0 < K i j → Real.log (K i j) - s j ≤ rlo i) ∧
        ∀ i, rlo i = eminus i ∨ ∃ j, 0 < K i j ∧ rlo i = Real.log (K i j) - s j := by
  classical
  have hs (j : Fin Q) : ∃ b, (∀ i, 0 < K i j → log (K i j) - eplus i ≤ b) ∧
      ∃ i, 0 < K i j ∧ b = log (K i j) - eplus i := by
    let S := {i | 0 < K i j}
    have hS : S.Nonempty := hcol j
    let T := (fun i => log (K i j) - eplus i) '' S
    have ht : T.Finite := (Set.toFinite S).image _
    have hn : T.Nonempty := hS.image _
    obtain ⟨a,ha,hmax⟩ := hn.csSup_mem ht
    exact ⟨sSup T,fun i hi => le_csSup ht.bddAbove ⟨i,hi,rfl⟩,a,ha,hmax.symm⟩
  choose s hs₁ hs₂ using hs
  refine ⟨s,fun i j => hs₁ j i,hs₂,?_⟩
  let S (i : Fin N) := insert (eminus i)
    ((fun j => log (K i j) - s j) '' {j | 0 < K i j})
  have hS (i : Fin N) : (S i).Finite :=
    ((Set.toFinite _).image _).insert _
  have hne (i : Fin N) : (S i).Nonempty := ⟨_, Set.mem_insert _ _⟩
  refine ⟨fun i => sSup (S i), fun i => le_csSup (hS i).bddAbove (Set.mem_insert _ _),
    fun i j hj => le_csSup (hS i).bddAbove (Or.inr ⟨j,hj,rfl⟩), ?_⟩
  intro i
  rcases (hne i).csSup_mem (hS i) with he | ⟨j,hj,he⟩
  · exact Or.inl he
  · exact Or.inr ⟨j,hj,he.symm⟩

theorem thm3C_slab_farkas_proof (K : Fin N → Fin Q → ℝ) (eplus eminus : Fin N → ℝ) (cl : ℝ)
    (u v : Fin N → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hcol : ∀ j, ∑ i, K i j * v i ≤ cl * ∑ i, K i j * u i)
    (hgap : ∑ i, u i * Real.exp (eplus i) < ∑ i, v i * Real.exp (eminus i)) :
    ¬ ∃ c : Fin Q → ℝ, (∀ j, 0 ≤ c j) ∧
        ∀ i, Real.exp (eminus i) ≤ ∑ j, K i j * c j ∧ cl * ∑ j, K i j * c j ≤ Real.exp (eplus i) := by
  rintro ⟨c,hc,hr⟩
  apply hgap.not_ge
  calc
    _ ≤ ∑ i, v i * ∑ j, K i j * c j :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hr i).1 (hv i)
    _ = ∑ j, (∑ i, K i j * v i) * c j := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ j, (cl * ∑ i, K i j * u i) * c j :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hcol j) (hc j)
    _ = ∑ i, u i * (cl * ∑ j, K i j * c j) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hr i).2 (hu i)

end

end JwstCone
