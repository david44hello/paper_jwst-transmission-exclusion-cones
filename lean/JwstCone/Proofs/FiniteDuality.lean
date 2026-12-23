-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
public import JwstCone.Defs.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
public section

open Set

namespace JwstCone

noncomputable section

/-! A finite elimination argument for linear inequalities over the real
numbers. Each added half-space keeps the old admissible rays and adds the
intersections of pairs of rays with the new boundary. Simultaneously we
construct multipliers for every functional nonnegative on the new rays. -/

namespace FiniteDuality

open scoped Matrix

variable {n m : ℕ}

private abbrev Space (n : ℕ) := (Fin n → ℝ) × ℝ

private def pairing (c x : Space n) : ℝ := c.1 ⬝ᵥ x.1 + c.2 * x.2

private lemma pairing_sub (c a x : Space n) (r : ℝ) :
    pairing (c - r • a) x = pairing c x - r * pairing a x := by
  simp [pairing, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

private lemma pairing_combine (b x y : Space n) (p q : ℝ) :
    pairing b (p • x + q • y) = p * pairing b x + q * pairing b y := by
  simp [pairing, dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

/-- A single multiplier suffices on all of the old rays. Negative rows give
lower bounds and each positive row bounds all of them from above. -/
private lemma price_exists {X : Type} (S : Set X) (hS : S.Finite) (a f : X → ℝ)
    (hgood : ∀ x ∈ S, 0 ≤ a x → 0 ≤ f x)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, a x < 0 → 0 < a y → 0 ≤ a y * f x + -a x * f y) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ x ∈ S, r * a x ≤ f x := by
  let L := insert (0 : ℝ) ((fun x => f x / a x) '' {x ∈ S | a x < 0})
  have hL : L.Finite := ((hS.sep _).image _).insert _
  have hz : (0:ℝ) ∈ L := Set.mem_insert _ _
  refine ⟨sSup L, le_csSup hL.bddAbove hz, fun y hy => ?_⟩
  rcases lt_trichotomy (a y) 0 with h | h | h
  · exact (div_le_iff_of_neg h).mp (le_csSup hL.bddAbove (Or.inr ⟨y,⟨hy,h⟩,rfl⟩))
  · rw [h,mul_zero]
    exact hgood y hy h.ge
  · apply (le_div_iff₀ h).mp
    refine csSup_le ⟨0,hz⟩ ?_
    rintro _ (rfl | ⟨x,⟨hx,hx'⟩,rfl⟩)
    · exact div_nonneg (hgood y hy h.le) h.le
    · rw [div_le_iff_of_neg hx', ← mul_div_right_comm, div_le_iff₀ h]
      linarith [hpair x hx y hy hx' h]

private def feasible (a : Fin m → Space n) (s : Finset (Fin m)) (v : Space n) : Prop :=
  0 ≤ v ∧ ∀ i ∈ s, 0 ≤ pairing (a i) v

/-- For a finite family of half-spaces it suffices to test a linear form
on finitely many nonnegative vectors. If it passes, the multipliers certify
the inequality everywhere on the feasible cone. -/
private lemma elimination (a : Fin m → Space n) (s : Finset (Fin m)) :
    ∃ S : Set (Space n), S.Finite ∧ (∀ x ∈ S, feasible a s x) ∧
    ∀ b : Space n, (∀ x ∈ S, 0 ≤ pairing b x) →
      ∃ y : Fin m → ℝ, 0 ≤ y ∧
        ∀ x : Space n, 0 ≤ x → ∑ i ∈ s, y i * pairing (a i) x ≤ pairing b x := by
  induction s using Finset.induction_on with
  | empty =>
    let e := fun j : Fin n => ((Pi.single j (1:ℝ),0) : Space n)
    refine ⟨insert (0,1) (Set.range e), (Set.finite_range e).insert _, ?_, ?_⟩
    · rintro _ (rfl | ⟨i,rfl⟩)
      · exact ⟨⟨le_rfl,zero_le_one⟩,by simp⟩
      · refine ⟨⟨fun j => ?_,le_rfl⟩,by simp⟩
        simp [e,Pi.single_apply]
        split <;> simp
    · intro b hb
      have h1 : 0 ≤ b.1 := by
        intro j
        simpa [e,pairing] using hb (e j) (Or.inr ⟨j,rfl⟩)
      have h2 : 0 ≤ b.2 := by simpa [pairing] using hb (0,1) (Set.mem_insert _ _)
      refine ⟨0,le_rfl,fun x hx => ?_⟩
      rw [Finset.sum_empty]
      exact add_nonneg (dotProduct_nonneg_of_nonneg h1 hx.1) (mul_nonneg h2 hx.2)
  | @insert i s hi ih =>
    obtain ⟨S,hS,hmem,hcert⟩ := ih
    let P := pairing (a i)
    let combine := fun x y => P y • x + (-P x) • y
    let T := (S ∪ Set.image2 combine S S) ∩ {v | feasible a (insert i s) v}
    have hT : T.Finite := (hS.union (hS.image2 _ hS)).subset inter_subset_left
    refine ⟨T,hT,fun _ h => h.2,?_⟩
    intro b hb
    have hgood : ∀ x ∈ S, 0 ≤ P x → 0 ≤ pairing b x := by
      intro x hx hx'
      exact hb x ⟨Or.inl hx,(hmem x hx).1,(Finset.forall_mem_insert _ _ _).mpr ⟨hx',(hmem x hx).2⟩⟩
    have hpair : ∀ x ∈ S, ∀ y ∈ S, P x < 0 → 0 < P y →
        0 ≤ P y * pairing b x + -P x * pairing b y := by
      intro x hx y hy hx' hy'
      rw [← pairing_combine]
      apply hb
      refine ⟨Or.inr ⟨x,hx,y,hy,rfl⟩,?_,(Finset.forall_mem_insert _ _ _).mpr ⟨?_,?_⟩⟩
      · exact add_nonneg (smul_nonneg hy'.le (hmem x hx).1)
          (smul_nonneg (neg_nonneg.mpr hx'.le) (hmem y hy).1)
      · rw [pairing_combine]
        change 0 ≤ P y * P x + -P x * P y
        exact le_of_eq (by ring)
      · intro j hj
        rw [pairing_combine]
        exact add_nonneg (mul_nonneg hy'.le ((hmem x hx).2 j hj))
          (mul_nonneg (neg_nonneg.mpr hx'.le) ((hmem y hy).2 j hj))
    obtain ⟨r,hr,hr'⟩ := price_exists S hS P (pairing b) hgood hpair
    obtain ⟨y,hy,hy'⟩ := hcert (b - r • a i) (fun x hx => by
      rw [pairing_sub]
      exact sub_nonneg.mpr (hr' x hx))
    refine ⟨Function.update y i r,?_,fun x hx => ?_⟩
    · intro j
      by_cases he : j = i
      · simpa [he] using hr
      · simpa [Function.update_of_ne he] using hy j
    · rw [Finset.sum_insert hi, Function.update_self]
      have he : ∑ j ∈ s, Function.update y i r j * pairing (a j) x =
          ∑ j ∈ s, y j * pairing (a j) x := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Function.update_of_ne (show j ≠ i from fun he => hi (he ▸ hj))]
      have h := hy' x hx
      rw [pairing_sub] at h
      rw [he]
      linarith

/-- Write the constraints in homogeneous form using the additional
coordinate t. The coordinate vectors and the t-axis recover the dual
inequalities and the objective bound from the resulting certificate. -/
private lemma bound_to_dual (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c : Fin n → ℝ) (p : ℝ)
    (h : ∀ (x : Fin n → ℝ) (t : ℝ), 0 ≤ x → 0 ≤ t → A *ᵥ x ≤ t • b → p * t ≤ c ⬝ᵥ x) :
    ∃ y : Fin m → ℝ, 0 ≤ y ∧ (-Aᵀ) *ᵥ y ≤ c ∧ b ⬝ᵥ y ≤ -p := by
  let a := fun i => ((-A i, b i) : Space n)
  obtain ⟨S,_,hs,hcert⟩ := elimination a Finset.univ
  obtain ⟨y,hy,hy'⟩ := hcert (c,-p) (by
    intro z hz
    have hm := hs z hz
    have ha : A *ᵥ z.1 ≤ z.2 • b := by
      intro i
      have hi := hm.2 i (Finset.mem_univ _)
      simp only [pairing,a,neg_dotProduct] at hi
      change A i ⬝ᵥ z.1 ≤ z.2 * b i
      linarith
    have ht := h z.1 z.2 hm.1.1 hm.1.2 ha
    simp only [pairing]
    linarith)
  have hbound (z : Fin n → ℝ) (t : ℝ) (hz : 0 ≤ z) (ht : 0 ≤ t) :
      (b ⬝ᵥ y) * t - z ⬝ᵥ (Aᵀ *ᵥ y) ≤ c ⬝ᵥ z - p * t := by
    have hw := hy' (z,t) ⟨hz,ht⟩
    rw [Matrix.dotProduct_transpose_mulVec, dotProduct_comm b y]
    simp only [pairing,a,neg_dotProduct,neg_mul,neg_add_eq_sub,mul_sub,Finset.sum_sub_distrib,
      ← mul_assoc, ← Finset.sum_mul] at hw
    simpa only [dotProduct, Matrix.mulVec, sub_eq_add_neg] using hw
  refine ⟨y,hy,?_,?_⟩
  · rw [Matrix.neg_mulVec]
    intro j
    have h0 : 0 ≤ (Pi.single j (1:ℝ) : Fin n → ℝ) := by
      intro k
      simp [Pi.single_apply]
      split <;> simp
    simpa using hbound _ 0 h0 le_rfl
  · simpa using hbound 0 1 le_rfl zero_le_one

private def values (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) :=
  {v | ∃ x : Fin n → ℝ, 0 ≤ x ∧ A *ᵥ x ≤ b ∧ v = c ⬝ᵥ x}

/-- At positive scale divide by the scale. At zero scale, a direction
of negative cost would carry a feasible point below the lower bound. -/
private lemma homogeneous_lower (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (p : ℝ) (hlo : p ∈ lowerBounds (values A b c))
    (hne : ∃ x, 0 ≤ x ∧ A *ᵥ x ≤ b) (x : Fin n → ℝ) (t : ℝ)
    (hx : 0 ≤ x) (ht : 0 ≤ t) (ha : A *ᵥ x ≤ t • b) :
    p * t ≤ c ⬝ᵥ x := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [zero_smul] at ha
    rw [mul_zero]
    obtain ⟨u,hu,hau⟩ := hne
    by_contra! hn
    have hpu : p ≤ c ⬝ᵥ u := hlo ⟨u,hu,hau,rfl⟩
    let r := (p - 1 - c ⬝ᵥ u) / (c ⬝ᵥ x)
    have hr : 0 ≤ r := div_nonneg_of_nonpos (by linarith) hn.le
    have hv : A *ᵥ (u + r • x) ≤ b := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul]
      exact (add_le_of_nonpos_right (smul_nonpos_of_nonneg_of_nonpos hr ha)).trans hau
    have h := hlo (show c ⬝ᵥ (u + r • x) ∈ values A b c from
      ⟨_,add_nonneg hu (smul_nonneg hr hx),hv,rfl⟩)
    rw [dotProduct_add,dotProduct_smul,smul_eq_mul,show r * (c ⬝ᵥ x) = p - 1 - c ⬝ᵥ u from
      div_mul_cancel₀ _ hn.ne] at h
    linarith
  · have hv : A *ᵥ (t⁻¹ • x) ≤ b := by
      rw [Matrix.mulVec_smul]
      exact (smul_le_smul_of_nonneg_left ha (inv_nonneg.mpr ht.le)).trans_eq
        (inv_smul_smul₀ ht.ne' b)
    have h := hlo (show c ⬝ᵥ (t⁻¹ • x) ∈ values A b c from
      ⟨_,smul_nonneg (inv_nonneg.mpr ht.le) hx,hv,rfl⟩)
    rw [dotProduct_smul,smul_eq_mul,inv_mul_eq_div,le_div_iff₀ ht] at h
    exact h

private lemma weak (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (y : Fin m → ℝ) (t : ℝ) (hy : 0 ≤ y) (ha : (-Aᵀ) *ᵥ y ≤ t • c)
    (v : ℝ) (hv : v ∈ values A b c) : -(b ⬝ᵥ y) ≤ v * t := by
  obtain ⟨x,hx,hax,rfl⟩ := hv
  have h1 := dotProduct_le_dotProduct_of_nonneg_left ha hx
  have h2 := dotProduct_le_dotProduct_of_nonneg_left hax hy
  rw [Matrix.neg_mulVec,dotProduct_neg,Matrix.dotProduct_transpose_mulVec,
    dotProduct_smul,smul_eq_mul,dotProduct_comm x c] at h1
  rw [dotProduct_comm b y]
  linarith

/-- A lower bound is attained when the bound is the infimum. Apply
elimination to the transposed inequalities and use weak duality to
exclude any certificate against feasibility at this value. -/
private lemma attainment (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (hp : (values A b c).Nonempty) (hb : BddBelow (values A b c)) :
    sInf (values A b c) ∈ values A b c := by
  let p := sInf (values A b c)
  have h : ∀ y t, 0 ≤ y → 0 ≤ t → (-Aᵀ) *ᵥ y ≤ t • c → -p * t ≤ b ⬝ᵥ y := by
    intro y t hy ht ha
    have hw := weak A b c y t hy ha
    rcases ht.eq_or_lt with rfl | ht
    · obtain ⟨v,hv⟩ := hp
      simpa using (neg_le_neg (hw v hv))
    · have hl : -(b ⬝ᵥ y) / t ≤ p :=
        le_csInf hp fun v hv => (div_le_iff₀ ht).mpr (hw v hv)
      rw [div_le_iff₀ ht] at hl
      linarith
  obtain ⟨x,hx,ha,hc⟩ := bound_to_dual _ _ _ _ h
  rw [Matrix.transpose_neg, Matrix.transpose_transpose, neg_neg] at ha
  rw [neg_neg] at hc
  exact ⟨x,hx,ha,le_antisymm (csInf_le hb ⟨x,hx,ha,rfl⟩) hc⟩

/-- Separation in the original direction gives a dual point at the
infimum. The reverse direction above ensures this value is realized
by a feasible primal point. -/
private lemma solve : LPStrongDuality := by
  intro m n A b c hn hb
  have hp : (values A b c).Nonempty := by
    obtain ⟨x,hx,ha⟩ := hn
    exact ⟨_,x,hx,ha,rfl⟩
  let p := sInf (values A b c)
  have hl : p ∈ lowerBounds (values A b c) := fun _ h => csInf_le hb h
  have hv := attainment A b c hp hb
  obtain ⟨y,hy,ha,hy'⟩ :=
    bound_to_dual A b c p (homogeneous_lower A b c p hl hn)
  have hw := weak A b c y 1 hy (by simpa only [one_smul] using ha) p hv
  rw [mul_one] at hw
  have he : -(b ⬝ᵥ y) = p := le_antisymm hw (by linarith)
  refine ⟨y,hy,?_,he.symm ▸ (show IsLeast (values A b c) p from ⟨hv,hl⟩)⟩
  rw [Matrix.neg_mulVec] at ha
  exact neg_le_iff_add_nonneg'.mp ha

end FiniteDuality

/-- Strong duality for any finite, feasible, bounded-below linear program
in inequality form over the reals. -/
theorem lpStrongDuality : LPStrongDuality := FiniteDuality.solve

end

end JwstCone
