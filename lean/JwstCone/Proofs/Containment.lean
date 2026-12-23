-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
public import JwstCone.Defs.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.NormNum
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

lemma flux_add (I : Fin N → Fin Q → ℝ) (u v : Fin Q → ℝ) (i : Fin N) :
    flux I (u + v) i = flux I u i + flux I v i := by
  simp [flux, mul_add, Finset.sum_add_distrib]

lemma total_flux_pos {I : Fin N → Fin Q → ℝ} {a b : ℝ} {u v : Fin Q → ℝ}
    (hi : ∀ i j, 0 < I i j) (h : IsContainment a b u v) (i : Fin N) :
    0 < flux I (u + v) i := by
  have hn (j : Fin Q) : 0 ≤ u j + v j := add_nonneg (h.1 j) (h.2.1 j)
  have hp : ∃ j, 0 < u j + v j := by
    by_contra! hs
    have hzero : (∑ j, (u j + v j)) = 0 := Finset.sum_eq_zero fun j _ => le_antisymm (hs j) (hn j)
    exact one_ne_zero (h.2.2.1.symm.trans hzero)
  obtain ⟨j,hj⟩ := hp
  exact Finset.sum_pos' (fun k _ => mul_nonneg (hi i k).le (hn k))
    ⟨j,Finset.mem_univ _,mul_pos (hi i j) hj⟩

private lemma feasible_area (a b : ℝ) (hQ : 0 < Q) (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    ∃ u v : Fin Q → ℝ, IsContainment a b u v := by
  have hQ' : 0 < (Q : ℝ) := by exact_mod_cast hQ
  refine ⟨fun _ => a / Q, fun _ => (1-a) / Q, fun _ => by positivity,
    fun _ => div_nonneg (by linarith) hQ'.le, ?_, ?_, ?_⟩
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  · simp [nsmul_eq_mul, mul_div_cancel₀ _ hQ'.ne']
  · simpa [nsmul_eq_mul, mul_div_cancel₀ _ hQ'.ne'] using hab

private lemma area_box {u v : Fin Q → ℝ} {a b : ℝ} (h : IsContainment a b u v) :
    (u,v) ∈ Icc (0 : (Fin Q → ℝ) × (Fin Q → ℝ)) 1 := by
  have ht (j : Fin Q) : u j + v j ≤ 1 := by
    rw [← h.2.2.1]
    exact Finset.single_le_sum (f := fun j => u j + v j)
      (fun k _ => add_nonneg (h.1 k) (h.2.1 k)) (Finset.mem_univ j)
  exact ⟨⟨h.1,h.2.1⟩, fun j => (le_add_of_nonneg_right (h.2.1 j)).trans (ht j),
    fun j => (le_add_of_nonneg_left (h.1 j)).trans (ht j)⟩

private lemma closed_forall {X : Type*} [TopologicalSpace X] {ι : Type*} (p : X → ι → Prop)
    (h : ∀ i, IsClosed {x | p x i}) : IsClosed {x | ∀ i, p x i} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter h

private lemma closed_area (a b : ℝ) :
    IsClosed {x : ℝ × (Fin Q → ℝ) × (Fin Q → ℝ) | IsContainment a b x.2.1 x.2.2} := by
  simp only [IsContainment, Set.ofPred_and]
  refine IsClosed.inter (closed_forall _ fun i => isClosed_le (by fun_prop) (by fun_prop))
    (IsClosed.inter (closed_forall _ fun i => isClosed_le (by fun_prop) (by fun_prop))
      (IsClosed.inter (isClosed_eq (by fun_prop) (by fun_prop))
        (IsClosed.inter (isClosed_le (by fun_prop) (by fun_prop))
          (isClosed_le (by fun_prop) (by fun_prop)))))

/-- Restrict to the compact box below one feasible parameter value. -/
private lemma minimum_exists (a b : ℝ) (p : ℝ → (Fin Q → ℝ) → (Fin Q → ℝ) → Prop)
    (hc : IsClosed {x : ℝ × (Fin Q → ℝ) × (Fin Q → ℝ) | p x.1 x.2.1 x.2.2})
    (hp : ∀ t u v, p t u v → 0 ≤ t ∧ IsContainment a b u v)
    (hn : ∃ t u v, p t u v) :
    ∃ u v, p (sInf {t | ∃ u v, p t u v}) u v := by
  obtain ⟨t,u,v,h⟩ := hn
  let S := {x : ℝ × (Fin Q → ℝ) × (Fin Q → ℝ) | p x.1 x.2.1 x.2.2}
  let B := Icc (0 : ℝ × (Fin Q → ℝ) × (Fin Q → ℝ)) (t,1)
  have hB : IsCompact (B ∩ S) := isCompact_Icc.inter_right hc
  have hmem (s : ℝ) (y z : Fin Q → ℝ) (hP : p s y z) (hst : s ≤ t) :
      (s,y,z) ∈ B ∩ S := by
    obtain ⟨hs,hyz⟩ := hp _ _ _ hP
    have hbox := area_box hyz
    exact ⟨⟨⟨hs,hbox.1⟩,hst,hbox.2⟩,hP⟩
  obtain ⟨⟨r,y,z⟩,hyz,hmin⟩ := hB.exists_isMinOn
    ⟨_,hmem _ _ _ h le_rfl⟩ continuous_fst.continuousOn
  have hl : IsLeast {s | ∃ u v, p s u v} r := by
    refine ⟨⟨y,z,hyz.2⟩,?_⟩
    rintro s ⟨u',v',h'⟩
    rcases le_total s t with hs | hs
    · exact hmin (hmem _ _ _ h' hs)
    · exact le_trans hyz.1.2.1 hs
  rw [hl.csInf_eq]
  exact ⟨y,z,hyz.2⟩

private lemma dominating_scale (d σ : Fin N → ℝ) (hs : ∀ i, 0 < σ i) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ i, |d i| ≤ t * σ i := by
  refine ⟨∑ i, |d i| / σ i, Finset.sum_nonneg (fun i _ => div_nonneg (abs_nonneg _) (hs i).le),
    fun i => (div_le_iff₀ (hs i)).mp ?_⟩
  exact Finset.single_le_sum (f := fun j => |d j| / σ j)
    (fun j _ => div_nonneg (abs_nonneg _) (hs j).le) (Finset.mem_univ i)

lemma fluxBar_pos {I : Fin N → Fin Q → ℝ} (hQ : 0 < Q) (hI : ∀ i j, 0 < I i j)
    (i : Fin N) : 0 < fluxBar I i := by
  let : NeZero Q := ⟨hQ.ne'⟩
  exact div_pos (Finset.sum_pos (fun j _ => hI i j) Finset.univ_nonempty) (by positivity)

lemma depth_slack_iff {I : Fin N → Fin Q → ℝ} {a b : ℝ} {u v : Fin Q → ℝ}
    (hi : ∀ i j, 0 < I i j) (h : IsContainment a b u v) (i : Fin N) (d w : ℝ) :
    |d - depthModel I u v i| ≤ w ↔
    |(d-1) * flux I u i + d * flux I v i| ≤ w * flux I (u+v) i := by
  have hp := total_flux_pos hi h i
  unfold depthModel
  rw [sub_div' hp.ne', abs_div, abs_of_pos hp, div_le_iff₀ hp]
  rw [flux_add]
  ring_nf

theorem eq1_containment_iff_proof (D0min D0max : ℝ) (μocc μout : Fin Q → ℝ) :
    ((∀ q, 0 ≤ μocc q ∧ μocc q ≤ μout q) ∧ ∑ q, μout q = 1 ∧
        D0min ≤ ∑ q, μocc q ∧ ∑ q, μocc q ≤ D0max) ↔
      IsContainment D0min D0max μocc (μout - μocc) := by
  simp only [IsContainment, Pi.sub_apply, add_sub_cancel, sub_nonneg]
  simp only [forall_and, and_assoc]

theorem eq1_brightness_example_proof :
    depthModel (![![1, 4]] : Fin 1 → Fin 2 → ℝ) ![0, 1 / 10] ![9 / 10, 0] 0 = 4 / 13 ∧
      depthModel (![![1, 1]] : Fin 1 → Fin 2 → ℝ) ![0, 1 / 10] ![9 / 10, 0] 0 = 1 / 10 := by
  norm_num [depthModel, flux, Fin.sum_univ_two]

theorem thm1_charnes_cooper_proof (I : Fin N → Fin Q → ℝ) (Dobs σ : Fin N → ℝ) (D0min D0max t : ℝ)
    (μocc μunocc : Fin Q → ℝ) (hI : ∀ i q, 0 < I i q)
    (hμ : IsContainment D0min D0max μocc μunocc) (i : Fin N) :
    |Dobs i - depthModel I μocc μunocc i| ≤ t * σ i ↔
      ((Dobs i - 1 - t * σ i) * flux I μocc i + (Dobs i - t * σ i) * flux I μunocc i ≤ 0 ∧
        -(Dobs i - 1 + t * σ i) * flux I μocc i - (Dobs i + t * σ i) * flux I μunocc i ≤ 0) := by
  rw [depth_slack_iff hI hμ, abs_le, flux_add]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem remark_L2_nonconvex_proof :
    (∀ x ∈ Set.Icc (0 : ℝ) 1,
        depthModel (![![1, 2]] : Fin 1 → Fin 2 → ℝ) ![1 / 2, 0] ![(1 - x) / 2, x / 2] 0 = 1 / (2 + x)) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (deriv fun y : ℝ => (1 - 1 / (2 + y)) ^ 2) ((-2 - 4 * x) / (2 + x) ^ 4) x ∧
          (-2 - 4 * x) / (2 + x) ^ 4 < 0) ∧
      ¬ ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun x : ℝ => (1 - 1 / (2 + x)) ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have hx0 := hx.1
    have hpos : 0 < (2+x) := by linarith
    norm_num [depthModel, flux, Fin.sum_univ_two]
    field_simp
    ring_nf
    field_simp
    exact add_comm _ _
  · intro x hx
    have hx0 := hx.1
    have hx2 : 0 < 2 + x := by linarith
    have hd (y : ℝ) (hy : 0 < 2 + y) : HasDerivAt (fun t : ℝ => (1 - 1 / (2+t)) ^ 2)
        (2 * (1 - 1 / (2+y)) / (2+y)^2) y := by
      have h := (((hasDerivAt_const y (1 : ℝ)).fun_div ((hasDerivAt_id' y).const_add 2)
        hy.ne').const_sub 1).pow 2
      convert h using 1
      norm_num
      ring
    refine ⟨?_, div_neg_of_neg_of_pos (by linarith) (by positivity)⟩
    have hloc : deriv (fun t : ℝ => (1 - 1 / (2+t)) ^ 2) =ᶠ[𝓝 x]
        fun y => 2 * (1 - 1 / (2+y)) / (2+y)^2 := by
      filter_upwards [lt_mem_nhds (show -2 < x by linarith)] with y hy
      exact (hd y (by linarith)).deriv
    refine HasDerivAt.congr_of_eventuallyEq ?_ hloc
    have h2 := (hasDerivAt_id' x).const_add 2
    have hh := ((((hasDerivAt_const x (1 : ℝ)).fun_div h2 hx2.ne').const_sub 1).const_mul 2).fun_div
      (h2.pow 2) (pow_ne_zero _ hx2.ne')
    convert hh using 1
    norm_num
    field_simp
    ring
  · intro h
    have hf := h.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    norm_num at hf

theorem thm1_feasible_proof (I : Fin N → Fin Q → ℝ) (Dobs σ : Fin N → ℝ) (D0min D0max t : ℝ)
    (hQ : 0 < Q) (hI : ∀ i q, 0 < I i q) (hσ : ∀ i, 0 < σ i) (h0 : 0 < D0min)
    (h01 : D0min ≤ D0max) (h1 : D0max < 1) (ht : 0 ≤ t) :
    (∃ μocc μunocc : Fin Q → ℝ, ∃ s : ℝ, SlackFeasible I Dobs σ D0min D0max t μocc μunocc s) ∧
      (∀ μocc μunocc s, SlackFeasible I Dobs σ D0min D0max t μocc μunocc s → 0 ≤ s) ∧
      ∃ μocc μunocc : Fin Q → ℝ,
        SlackFeasible I Dobs σ D0min D0max t μocc μunocc (sStar I Dobs σ D0min D0max t) := by
  obtain ⟨u,v,huv⟩ := feasible_area D0min D0max hQ h0 h01 h1
  obtain ⟨s,hs,hb⟩ := dominating_scale
    (fun i => (Dobs i - 1) * flux I u i + Dobs i * flux I v i) _ (fluxBar_pos hQ hI)
  have hw : SlackFeasible I Dobs σ D0min D0max t u v s := by
    refine ⟨huv, hs, fun i => (hb i).trans (le_add_of_nonneg_left ?_)⟩
    exact mul_nonneg (mul_nonneg ht (hσ i).le) (total_flux_pos hI huv i).le
  refine ⟨⟨u,v,s,hw⟩,fun _ _ _ h => h.2.1,?_⟩
  apply minimum_exists D0min D0max
    (fun r y z => SlackFeasible I Dobs σ D0min D0max t y z r) _
    (fun _ _ _ h => ⟨h.2.1,h.1⟩) ⟨s,u,v,hw⟩
  simp only [SlackFeasible, ofPred_and]
  exact (closed_area _ _).inter ((isClosed_le continuous_const continuous_fst).inter
    (closed_forall _ fun i => isClosed_le (by unfold flux; fun_prop) (by unfold flux; fun_prop)))

theorem thm1_within_iff_proof (I : Fin N → Fin Q → ℝ) (Dobs σ : Fin N → ℝ) (D0min D0max t : ℝ)
    (hQ : 0 < Q) (hI : ∀ i q, 0 < I i q) (hσ : ∀ i, 0 < σ i) (h0 : 0 < D0min)
    (h01 : D0min ≤ D0max) (h1 : D0max < 1) (ht : 0 ≤ t) :
    sStar I Dobs σ D0min D0max t = 0 ↔
      ∃ μocc μunocc : Fin Q → ℝ, IsContainment D0min D0max μocc μunocc ∧
        ∀ i, |Dobs i - depthModel I μocc μunocc i| ≤ t * σ i := by
  obtain ⟨_,_,u,v,hmin⟩ := thm1_feasible_proof I Dobs σ D0min D0max t hQ hI hσ h0 h01 h1 ht
  constructor
  · intro h
    rw [h] at hmin
    refine ⟨u,v,hmin.1,fun i => (depth_slack_iff hI hmin.1 i _ _).mpr ?_⟩
    simpa using hmin.2.2 i
  · rintro ⟨y,z,hc,h⟩
    apply le_antisymm _ hmin.2.1
    unfold sStar
    refine csInf_le ⟨0,?_⟩ ⟨y,z,hc,le_rfl,?_⟩
    · rintro _ ⟨_,_,hs⟩
      exact hs.2.1
    · intro i
      simpa using (depth_slack_iff hI hc i _ _).mp (h i)

theorem thm1_tStar_attained_proof (I : Fin N → Fin Q → ℝ) (Dobs σ : Fin N → ℝ) (D0min D0max : ℝ)
    (hQ : 0 < Q) (hI : ∀ i q, 0 < I i q) (hσ : ∀ i, 0 < σ i) (h0 : 0 < D0min)
    (h01 : D0min ≤ D0max) (h1 : D0max < 1) :
    0 ≤ tStarTLSE I Dobs σ D0min D0max ∧
      sStar I Dobs σ D0min D0max (tStarTLSE I Dobs σ D0min D0max) = 0 ∧
      ∀ t, 0 ≤ t → (sStar I Dobs σ D0min D0max t = 0 ↔ tStarTLSE I Dobs σ D0min D0max ≤ t) := by
  let P := fun t (u v : Fin Q → ℝ) => 0 ≤ t ∧ SlackFeasible I Dobs σ D0min D0max t u v 0
  have hp : {t | 0 ≤ t ∧ sStar I Dobs σ D0min D0max t = 0} = {t | ∃ u v, P t u v} := by
    ext t
    constructor
    · rintro ⟨ht,hs⟩
      obtain ⟨_,_,u,v,hmin⟩ := thm1_feasible_proof I Dobs σ D0min D0max t hQ hI hσ h0 h01 h1 ht
      rw [hs] at hmin
      exact ⟨u,v,ht,hmin⟩
    · rintro ⟨u,v,ht,hf⟩
      refine ⟨ht,(thm1_within_iff_proof I Dobs σ D0min D0max t hQ hI hσ h0 h01 h1 ht).mpr
        ⟨u,v,hf.1,fun i => (depth_slack_iff hI hf.1 i _ _).mpr ?_⟩⟩
      simpa using hf.2.2 i
  have hclosed : IsClosed {x : ℝ × (Fin Q → ℝ) × (Fin Q → ℝ) | P x.1 x.2.1 x.2.2} := by
    simp only [P, SlackFeasible, ofPred_and]
    exact (isClosed_le continuous_const continuous_fst).inter ((closed_area _ _).inter
      ((isClosed_le continuous_const continuous_const).inter
      (closed_forall _ fun i => isClosed_le (by unfold flux; fun_prop) (by unfold flux; fun_prop))))
  have hn : ∃ t u v, P t u v := by
    obtain ⟨u,v,hc⟩ := feasible_area D0min D0max hQ h0 h01 h1
    obtain ⟨t,ht,h⟩ := dominating_scale (fun i => Dobs i - depthModel I u v i) σ hσ
    exact ⟨t,show t ∈ {t | ∃ u v, P t u v} from hp ▸
      (show t ∈ {t | 0 ≤ t ∧ sStar I Dobs σ D0min D0max t = 0} from
        ⟨ht,(thm1_within_iff_proof I Dobs σ D0min D0max t hQ hI hσ h0 h01 h1 ht).mpr
          ⟨u,v,hc,h⟩⟩)⟩
  obtain ⟨u,v,hmin⟩ := minimum_exists D0min D0max P hclosed (fun _ _ _ h => ⟨h.1,h.2.1⟩) hn
  unfold tStarTLSE
  rw [hp]
  have hzero : sInf {t | ∃ u v, P t u v} ∈ {t | 0 ≤ t ∧ sStar I Dobs σ D0min D0max t = 0} := by
    rw [hp]
    exact ⟨u,v,hmin⟩
  refine ⟨hmin.1,hzero.2,fun t ht => ⟨?_,?_⟩⟩
  · intro hs
    apply csInf_le
    · refine ⟨0,?_⟩
      rintro _ ⟨_,_,h⟩
      exact h.1
    · rw [← hp]
      exact ⟨ht,hs⟩
  · intro hl
    have hc := hmin.2.1
    apply (thm1_within_iff_proof I Dobs σ D0min D0max t hQ hI hσ h0 h01 h1 ht).mpr
    refine ⟨u,v,hc,fun i => (depth_slack_iff hI hc i _ _).mpr ?_⟩
    have hi := hmin.2.2.2 i
    rw [zero_mul,add_zero] at hi
    exact hi.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl (hσ i).le)
      (total_flux_pos hI hc i).le)

end

end JwstCone
