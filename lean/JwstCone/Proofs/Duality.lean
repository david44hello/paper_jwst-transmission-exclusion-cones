-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
public import JwstCone.Proofs.Containment
public import JwstCone.Proofs.FiniteDuality
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.FinCases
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

open scoped Matrix

/-- Relabelling a finite list of inequalities and a finite list of columns
preserves the primal values and the dual certificate. -/
private lemma reindex_lp (hLP : LPStrongDuality) {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (b : ι → ℝ) (c : κ → ℝ)
    (hn : ∃ x : κ → ℝ, 0 ≤ x ∧ A *ᵥ x ≤ b)
    (hb : BddBelow {v | ∃ x : κ → ℝ, 0 ≤ x ∧ A *ᵥ x ≤ b ∧ v = c ⬝ᵥ x}) :
    ∃ y : ι → ℝ, 0 ≤ y ∧ 0 ≤ Aᵀ *ᵥ y + c ∧
      IsLeast {v | ∃ x : κ → ℝ, 0 ≤ x ∧ A *ᵥ x ≤ b ∧ v = c ⬝ᵥ x} (-(b ⬝ᵥ y)) := by
  let e := (Fintype.equivFin ι).symm
  let f := (Fintype.equivFin κ).symm
  have hp : {v | ∃ x, 0 ≤ x ∧ (A.submatrix e f) *ᵥ x ≤ b ∘ e ∧ v = (c ∘ f) ⬝ᵥ x} =
      {v | ∃ x, 0 ≤ x ∧ A *ᵥ x ≤ b ∧ v = c ⬝ᵥ x} := by
    ext v
    constructor
    · rintro ⟨x,hx,ha,hv⟩
      rw [Matrix.submatrix_mulVec_equiv] at ha
      refine ⟨x ∘ f.symm,fun j => hx _,?_,?_⟩
      · intro i
        simpa only [Function.comp_apply, Equiv.apply_symm_apply] using ha (e.symm i)
      · rw [dotProduct_comp_equiv_symm, hv]
    · rintro ⟨x,hx,ha,hv⟩
      refine ⟨x ∘ f,fun j => hx _,?_,?_⟩
      · rw [Matrix.submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
        exact fun i => ha _
      · rw [comp_equiv_dotProduct_comp_equiv, hv]
  obtain ⟨x,hx,hax⟩ := hn
  have hmem : c ⬝ᵥ x ∈ {v | ∃ y, 0 ≤ y ∧ (A.submatrix e f) *ᵥ y ≤ b ∘ e ∧ v = (c ∘ f) ⬝ᵥ y} :=
    hp.symm ▸ (show c ⬝ᵥ x ∈ {v | ∃ y, 0 ≤ y ∧ A *ᵥ y ≤ b ∧ v = c ⬝ᵥ y} from ⟨x,hx,hax,rfl⟩)
  obtain ⟨x',hx',hax',_⟩ := hmem
  obtain ⟨y,hy,hcol,hmin⟩ := hLP _ _ _ _ _ ⟨x',hx',hax'⟩ (hp.symm ▸ hb)
  refine ⟨y ∘ e.symm,fun i => hy _,?_,?_⟩
  · change 0 ≤ Aᵀ.submatrix f e *ᵥ y + c ∘ f at hcol
    rw [Matrix.submatrix_mulVec_equiv] at hcol
    intro j
    simpa only [Pi.add_apply, Pi.zero_apply, Function.comp_apply, Equiv.apply_symm_apply]
      using hcol (f.symm j)
  · rw [hp] at hmin
    rw [dotProduct_comp_equiv_symm]
    exact hmin

private lemma weak_lp {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ)
    (b : ι → ℝ) (c x : κ → ℝ) (y : ι → ℝ)
    (hx : 0 ≤ x) (ha : A *ᵥ x ≤ b) (hy : 0 ≤ y) (hc : 0 ≤ Aᵀ *ᵥ y + c) :
    -(b ⬝ᵥ y) ≤ c ⬝ᵥ x := by
  have h := dotProduct_nonneg_of_nonneg hx hc
  rw [dotProduct_add, Matrix.dotProduct_transpose_mulVec, dotProduct_comm x c] at h
  have hb := dotProduct_le_dotProduct_of_nonneg_left ha hy
  rw [dotProduct_comm b y]
  linarith

private abbrev Row (n : ℕ) := Fin n ⊕ Fin n ⊕ Fin 4
private abbrev Col (q : ℕ) := Fin q ⊕ Fin q ⊕ Unit

variable {N Q : ℕ}

private def primal (u v : Fin Q → ℝ) (s : ℝ) : Col Q → ℝ :=
  Sum.elim u (Sum.elim v (fun _ => s))

private def rows (p m : Fin N → ℝ) (a b c d : ℝ) : Row N → ℝ :=
  Sum.elim p (Sum.elim m ![a,b,c,d])

private def rhs (N : ℕ) (a b : ℝ) : Row N → ℝ := rows 0 0 b (-a) 1 (-1)

private def objective (Q : ℕ) (r : ℝ) : Col Q → ℝ := primal 0 0 r

private def coefficients (I : Fin N → Fin Q → ℝ) (D σ : Fin N → ℝ) (t : ℝ) :
    Matrix (Row N) (Col Q) ℝ :=
  Sum.elim (fun i => primal (fun j => (D i - 1 - t * σ i) * I i j)
      (fun j => (D i - t * σ i) * I i j) (-fluxBar I i))
    (Sum.elim (fun i => primal (fun j => -(D i - 1 + t * σ i) * I i j)
        (fun j => -(D i + t * σ i) * I i j) (-fluxBar I i))
      ![primal 1 0 0,primal (-1) 0 0,primal 1 1 0,primal (-1) (-1) 0])

private lemma objective_dot (u v : Fin Q → ℝ) (s r : ℝ) :
    objective Q r ⬝ᵥ primal u v s = r * s := by
  simp [objective, primal, dotProduct]

private lemma rhs_dot (p m : Fin N → ℝ) (a b yhi ylo r s : ℝ) :
    -(rhs N a b ⬝ᵥ rows p m yhi ylo r s) = slackDualObjective a b yhi ylo (s-r) := by
  simp [rhs, rows, dotProduct, Fin.sum_univ_four, slackDualObjective]
  ring

private lemma primal_exists (x : Col Q → ℝ) : ∃ u v s, x = primal u v s := by
  refine ⟨fun j => x (.inl j),fun j => x (.inr (.inl j)),x (.inr (.inr ())),?_⟩
  funext j
  rcases j with j | j | ⟨⟩ <;> rfl

private lemma rows_exists (y : Row N → ℝ) : ∃ p m a b c d, y = rows p m a b c d := by
  refine ⟨fun i => y (.inl i),fun i => y (.inr (.inl i)),y (.inr (.inr 0)),
    y (.inr (.inr 1)),y (.inr (.inr 2)),y (.inr (.inr 3)),?_⟩
  funext i
  rcases i with i | i | i
  · rfl
  · rfl
  · fin_cases i <;> rfl

private lemma primal_setup (I : Fin N → Fin Q → ℝ) (D σ : Fin N → ℝ) (t a b : ℝ)
    (u v : Fin Q → ℝ) (s : ℝ) :
    (0 ≤ primal u v s ∧ coefficients I D σ t *ᵥ primal u v s ≤ rhs N a b) ↔
      SlackFeasible I D σ a b t u v s := by
  simp only [Pi.le_def, Sum.forall, Pi.zero_apply, primal, Sum.elim_inl, Sum.elim_inr,
    forall_const, Matrix.mulVec, coefficients, rhs, rows, dotProduct, Fintype.sum_sum_type,
    Fintype.sum_unique, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, Pi.one_apply, Pi.neg_apply, Matrix.cons_val_zero,
    Matrix.cons_val_succ, mul_assoc, ← Finset.mul_sum, one_mul, zero_mul, neg_mul, Finset.sum_neg_distrib,
    Finset.sum_const_zero, add_zero]
  simp only [SlackFeasible, IsContainment, flux, Pi.add_apply, mul_add, Finset.sum_add_distrib, abs_le]
  constructor
  · rintro ⟨⟨hu,hv,hs⟩,hp,hm,hb,ha,he,hf⟩
    refine ⟨⟨hu,hv,by linarith,by linarith,hb⟩,hs,fun i => ?_⟩
    constructor <;> linarith [hp i,hm i]
  · rintro ⟨⟨hu,hv,he,ha,hb⟩,hs,h⟩
    refine ⟨⟨hu,hv,hs⟩,fun i => ?_,fun i => ?_,hb,?_,?_,?_⟩
    · linarith [(h i).2]
    · linarith [(h i).1]
    all_goals linarith

private lemma dual_setup (I : Fin N → Fin Q → ℝ) (D σ : Fin N → ℝ) (t : ℝ)
    (p m : Fin N → ℝ) (a b r s price : ℝ) :
    (0 ≤ rows p m a b r s ∧
      0 ≤ (coefficients I D σ t)ᵀ *ᵥ rows p m a b r s + objective Q price) ↔
    (∀ i, 0 ≤ p i) ∧ (∀ i, 0 ≤ m i) ∧ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ r ∧ 0 ≤ s ∧
    (∀ j, 0 ≤ (∑ i, (p i * (D i - 1 - t * σ i) - m i * (D i - 1 + t * σ i)) * I i j)
        + a - b - (s-r)) ∧
    (∀ j, 0 ≤ (∑ i, (p i * (D i - t * σ i) - m i * (D i + t * σ i)) * I i j) - (s-r)) ∧
    ∑ i, (p i + m i) * fluxBar I i ≤ price := by
  simp only [Pi.le_def, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  simp only [ Sum.forall, Pi.zero_apply, Pi.one_apply, Pi.neg_apply,
    primal, objective, Sum.elim_inl, Sum.elim_inr, forall_const, coefficients, rows, Fintype.sum_sum_type,
    Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true,
    Matrix.cons_val_zero, Matrix.cons_val_succ, one_mul, zero_mul, neg_mul,
    zero_add, add_zero]
  have hid (j : Fin Q) (f g : Fin N → ℝ) :
      (∑ i, (p i * f i - m i * g i) * I i j) =
      (∑ i, f i * I i j * p i) + ∑ i, -(g i * I i j) * m i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hv : (∑ i, (p i + m i) * fluxBar I i) =
      (∑ i, fluxBar I i * p i) + ∑ i, fluxBar I i * m i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hv]
  simp only [hid _ (fun i => D i - 1 - t * σ i) (fun i => D i - 1 + t * σ i),
    hid _ (fun i => D i - t * σ i) (fun i => D i + t * σ i), neg_mul,
    Finset.sum_neg_distrib]
  constructor
  · rintro ⟨⟨hp,hm,ha,hb,hr,hs⟩,hu,hv,hw⟩
    exact ⟨hp,hm,ha,hb,hr,hs,fun j => by linarith [hu j],
      fun j => by linarith [hv j],by linarith⟩
  · rintro ⟨hp,hm,ha,hb,hr,hs,hu,hv,hw⟩
    exact ⟨⟨hp,hm,ha,hb,hr,hs⟩,fun j => by linarith [hu j],
      fun j => by linarith [hv j],by linarith⟩

/-- A free normalization multiplier is the difference of the two nonnegative
multipliers for opposite normalization inequalities. For any slack-column `price`
at least the weighted spectral multiplier sum (chosen equal to that sum in
`thm1_farkas_proof`), weak duality bounds the dual objective by `price * s`,
and when `s = 0` this upper bound is zero. -/
private lemma weak_slack (I : Fin N → Fin Q → ℝ) (D σ : Fin N → ℝ) (t a b : ℝ)
    (u v : Fin Q → ℝ) (s : ℝ) (hf : SlackFeasible I D σ a b t u v s)
    (p m : Fin N → ℝ) (yhi ylo w price : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hm : ∀ i, 0 ≤ m i) (hh : 0 ≤ yhi) (hl : 0 ≤ ylo)
    (ho : ∀ j, 0 ≤ (∑ i, (p i * (D i - 1 - t * σ i) - m i * (D i - 1 + t * σ i)) * I i j)
        + yhi - ylo - w)
    (hu : ∀ j, 0 ≤ (∑ i, (p i * (D i - t * σ i) - m i * (D i + t * σ i)) * I i j) - w)
    (hprice : ∑ i, (p i + m i) * fluxBar I i ≤ price) :
    slackDualObjective a b yhi ylo w ≤ price * s := by
  have hw : max w 0 - max (-w) 0 = w := by
    rcases le_total w 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
      ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  obtain ⟨hx,hax⟩ := (primal_setup I D σ t a b u v s).mpr hf
  obtain ⟨hy,hay⟩ := (dual_setup I D σ t p m yhi ylo (max (-w) 0) (max w 0) price).mpr
    ⟨hp,hm,hh,hl,le_max_right _ _,le_max_right _ _,by rwa [hw],by rwa [hw],hprice⟩
  have h := weak_lp _ _ _ _ _ hx hax hy hay
  rw [rhs_dot,hw,objective_dot] at h
  exact h

lemma slack_weak_duality (I : Fin N → Fin Q → ℝ) (D σ : Fin N → ℝ) (t a b : ℝ)
    (u v : Fin Q → ℝ) (s : ℝ) (hf : SlackFeasible I D σ a b t u v s)
    (p m : Fin N → ℝ) (yhi ylo w : ℝ) (hd : SlackDualFeasible I D σ t p m yhi ylo w) :
    slackDualObjective a b yhi ylo w ≤ s := by
  obtain ⟨hp,hm,hh,hl,ho,hu,hc⟩ := hd
  simpa only [one_mul] using weak_slack I D σ t a b u v s hf p m yhi ylo w 1 hp hm hh hl ho hu hc

theorem thm1_farkas_proof (I : Fin N → Fin Q → ℝ) (Dobs σ : Fin N → ℝ) (D0min D0max t : ℝ)
    (hI : ∀ i q, 0 < I i q) (yp ym : Fin N → ℝ) (yhi ylo v : ℝ)
    (hyp : ∀ i, 0 ≤ yp i) (hym : ∀ i, 0 ≤ ym i) (hyhi : 0 ≤ yhi) (hylo : 0 ≤ ylo)
    (hocc : ∀ q, 0 ≤ (∑ i, (yp i * (Dobs i - 1 - t * σ i) - ym i * (Dobs i - 1 + t * σ i)) * I i q)
      + yhi - ylo + v)
    (hunocc : ∀ q, 0 ≤ (∑ i, (yp i * (Dobs i - t * σ i) - ym i * (Dobs i + t * σ i)) * I i q) + v)
    (hneg : yhi * D0max - ylo * D0min + v < 0) :
    ¬ ∃ μocc μunocc : Fin Q → ℝ, IsContainment D0min D0max μocc μunocc ∧
        ∀ i, |Dobs i - depthModel I μocc μunocc i| ≤ t * σ i := by
  rintro ⟨u,z,hc,hs⟩
  have hf : SlackFeasible I Dobs σ D0min D0max t u z 0 := by
    refine ⟨hc,le_rfl,fun i => ?_⟩
    simpa only [zero_mul,add_zero] using (depth_slack_iff hI hc i _ _).mp (hs i)
  have h := weak_slack I Dobs σ t D0min D0max u z 0 hf yp ym yhi ylo (-v) _
    hyp hym hyhi hylo (by simpa only [sub_neg_eq_add] using hocc)
    (by simpa only [sub_neg_eq_add] using hunocc) le_rfl
  unfold slackDualObjective at h
  linarith

theorem thm1_strong_duality_proof (I : Fin N → Fin Q → ℝ) (Dobs σ : Fin N → ℝ)
    (D0min D0max t : ℝ) (hQ : 0 < Q) (hI : ∀ i q, 0 < I i q) (hσ : ∀ i, 0 < σ i)
    (h0 : 0 < D0min) (h01 : D0min ≤ D0max) (h1 : D0max < 1) (ht : 0 ≤ t) :
    (∃ (yp ym : Fin N → ℝ) (yhi ylo w : ℝ), SlackDualFeasible I Dobs σ t yp ym yhi ylo w ∧
        slackDualObjective D0min D0max yhi ylo w = sStar I Dobs σ D0min D0max t) ∧
      ∀ (yp ym : Fin N → ℝ) (yhi ylo w : ℝ), SlackDualFeasible I Dobs σ t yp ym yhi ylo w →
        slackDualObjective D0min D0max yhi ylo w ≤ sStar I Dobs σ D0min D0max t := by
  obtain ⟨_,_,u,v,hmin⟩ := thm1_feasible_proof I Dobs σ D0min D0max t hQ hI hσ h0 h01 h1 ht
  refine ⟨?_,fun p m a b w hd => slack_weak_duality I Dobs σ t D0min D0max u v _ hmin p m a b w hd⟩
  let A := coefficients I Dobs σ t
  let b := rhs N D0min D0max
  let c := objective Q 1
  have hx : ∃ x, 0 ≤ x ∧ A *ᵥ x ≤ b :=
    ⟨primal u v _,(primal_setup I Dobs σ t D0min D0max u v _).mpr hmin⟩
  have he : {z | ∃ x, 0 ≤ x ∧ A *ᵥ x ≤ b ∧ z = c ⬝ᵥ x} =
      {s | ∃ u v, SlackFeasible I Dobs σ D0min D0max t u v s} := by
    ext z
    constructor
    · rintro ⟨x,hpx,hax,hz⟩
      obtain ⟨p,m,s,rfl⟩ := primal_exists x
      unfold c at hz
      rw [objective_dot,one_mul] at hz
      subst z
      exact ⟨p,m,(primal_setup _ _ _ _ _ _ _ _ _).mp ⟨hpx,hax⟩⟩
    · rintro ⟨p,m,h⟩
      obtain ⟨hx',ha'⟩ := (primal_setup _ _ _ _ _ _ _ _ _).mpr h
      exact ⟨primal p m z,hx',ha',by rw [show c = objective Q 1 from rfl, objective_dot,one_mul]⟩
  have hb : BddBelow {z | ∃ x, 0 ≤ x ∧ A *ᵥ x ≤ b ∧ z = c ⬝ᵥ x} := by
    rw [he]
    refine ⟨0,?_⟩
    rintro _ ⟨_,_,h⟩
    exact h.2.1
  obtain ⟨y,hy,hay,hymin⟩ := reindex_lp lpStrongDuality A b c hx hb
  obtain ⟨p,m,yh,yl,r,s,rfl⟩ := rows_exists y
  obtain ⟨hp,hm,hh,hl,_,_,ho,hu,hc⟩ :=
    (dual_setup I Dobs σ t p m yh yl r s 1).mp ⟨hy,hay⟩
  refine ⟨p,m,yh,yl,s-r,⟨hp,hm,hh,hl,ho,hu,hc⟩,?_⟩
  rw [he] at hymin
  unfold b at hymin
  rw [rhs_dot] at hymin
  exact hymin.csInf_eq.symm

end

end JwstCone
