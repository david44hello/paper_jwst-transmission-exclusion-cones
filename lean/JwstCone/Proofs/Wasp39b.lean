-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
public import JwstCone.Defs.Wasp39b
public import JwstCone.Proofs.Duality
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
public section

/-!
# Proof of the certificate for WASP-39b (Appendix F)

The proof applies `thm1_farkas_proof` with `t = 5` and the five printed weights. The shift of the
detector NRS2 goes into its three error bars (`150 = 5 · 30`). All sums are then bounded over the
rounding intervals of the printed numbers. What remains are two inequalities between natural numbers
for each of the `87` spectra, and the kernel evaluates them.
-/

namespace JwstCone

noncomputable section

/-- The printed weights of the bins in which the mixtures are too low (`y⁺`). -/
def wasp39bWeightLow : Fin 5 → ℝ := ![797 / 10 ^ 4, 0, 2759 / 10 ^ 4, 1422 / 10 ^ 4, 0]

/-- The printed weights of the bins in which the mixtures are too high (`y⁻`). -/
def wasp39bWeightHigh : Fin 5 → ℝ := ![0, 4090 / 10 ^ 4, 0, 0, 930 / 10 ^ 4]

/-- The error bars after the shift is absorbed: `30` ppm more in the three NRS2 bins. -/
def wasp39bWide (σ : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![σ 0, σ 1, σ 2 + 30 / 10 ^ 6, σ 3 + 30 / 10 ^ 6, σ 4 + 30 / 10 ^ 6]

private lemma table_pos : ∀ (q : Fin 87) (i : Fin 5), 1 ≤ wasp39bTable q i := by
  decide +kernel

/-- First inequality of Theorem 1(3) for the hidden part, in units of `1 / (4 · 10^14)`. -/
private lemma hidden_check : ∀ q : Fin 87,
    797 * 1956306 * (2 * wasp39bTable q 0 + 1) + 2759 * 1956346 * (2 * wasp39bTable q 2 + 1) +
        1422 * 1956088 * (2 * wasp39bTable q 3 + 1) +
        4090 * 1957068 + 930 * 1955836 + 2 * 10 ^ 9 ≤
      4090 * 1957068 * (2 * wasp39bTable q 1) + 930 * 1955836 * (2 * wasp39bTable q 4) := by
  decide +kernel

/-- Second inequality of Theorem 1(3) for the visible part, in units of `1 / (4 · 10^14)`. -/
private lemma visible_check : ∀ q : Fin 87,
    4090 * 42932 * (2 * wasp39bTable q 1 + 1) + 930 * 44164 * (2 * wasp39bTable q 4 + 1) +
        797 * 43694 + 2759 * 43654 + 1422 * 43912 + 2 * 10 ^ 9 ≤
      797 * 43694 * (2 * wasp39bTable q 0) + 2759 * 43654 * (2 * wasp39bTable q 2) +
        1422 * 43912 * (2 * wasp39bTable q 3) := by
  decide +kernel

private lemma too_low_term {w c x a y : ℝ} (hw : 0 ≤ w) (hc : -a ≤ c) (ha : 0 ≤ a) (hx : 0 ≤ x)
    (hxy : x ≤ y) : -(w * (a * y)) ≤ w * c * x := by
  have hcx : -(a * y) ≤ c * x := by
    linarith [mul_le_mul_of_nonneg_left hxy ha, mul_le_mul_of_nonneg_right hc hx]
  linarith [mul_le_mul_of_nonneg_left hcx hw]

private lemma too_high_term {w c x a y : ℝ} (hw : 0 ≤ w) (hc : a ≤ c) (ha : 0 ≤ a) (hx : 0 ≤ x)
    (hyx : y ≤ x) : w * (a * y) ≤ w * c * x := by
  have hcx : a * y ≤ c * x := by
    linarith [mul_le_mul_of_nonneg_left hyx ha, mul_le_mul_of_nonneg_right hc hx]
  linarith [mul_le_mul_of_nonneg_left hcx hw]

private lemma brightness_bounds {I : Fin 5 → Fin 87 → ℝ}
    (hI : ∀ i q, |I i q - wasp39bBrightness i q| ≤ 1 / 20000) (i : Fin 5) (q : Fin 87) :
    0 < I i q ∧ (2 * (wasp39bTable q i : ℝ) - 1) / 20000 ≤ I i q ∧
      I i q ≤ (2 * (wasp39bTable q i : ℝ) + 1) / 20000 := by
  have hq := abs_le.mp (hI i q)
  have hone : (1 : ℝ) ≤ wasp39bTable q i := by exact_mod_cast table_pos q i
  unfold wasp39bBrightness at hq
  refine ⟨?_, ?_, ?_⟩ <;> linarith [hq.1, hq.2]

/-- The printed weights and `v = -5 / 10^6` satisfy the first two inequalities of Theorem 1(3) with
`y_hi = y_lo = 0`, for all values that round to the printed ones. -/
theorem wasp39b_multipliers (I : Fin 5 → Fin 87 → ℝ) (Dobs σ : Fin 5 → ℝ)
    (hI : ∀ i q, |I i q - wasp39bBrightness i q| ≤ 1 / 20000)
    (hD : ∀ i, |Dobs i - wasp39bDepth i| ≤ 1 / (2 * 10 ^ 6))
    (hσ : ∀ i, |σ i - wasp39bError i| ≤ 1 / (2 * 10 ^ 6)) (q : Fin 87) :
    0 ≤ (∑ i, (wasp39bWeightLow i * (Dobs i - 1 - 5 * wasp39bWide σ i) -
          wasp39bWeightHigh i * (Dobs i - 1 + 5 * wasp39bWide σ i)) * I i q) + 0 - 0 + -5 / 10 ^ 6 ∧
      0 ≤ (∑ i, (wasp39bWeightLow i * (Dobs i - 5 * wasp39bWide σ i) -
          wasp39bWeightHigh i * (Dobs i + 5 * wasp39bWide σ i)) * I i q) + -5 / 10 ^ 6 := by
  have hx := fun i => brightness_bounds hI i q
  have hd := fun i => abs_le.mp (hD i)
  have hs := fun i => abs_le.mp (hσ i)
  have hd0 := hd 0
  have hd1 := hd 1
  have hd2 := hd 2
  have hd3 := hd 3
  have hd4 := hd 4
  have hs0 := hs 0
  have hs1 := hs 1
  have hs2 := hs 2
  have hs3 := hs 3
  have hs4 := hs 4
  simp only [wasp39bDepth, wasp39bError, Matrix.cons_val] at hd0 hd1 hd2 hd3 hd4 hs0 hs1 hs2 hs3 hs4
  have hhid : ((797 * 1956306 * (2 * wasp39bTable q 0 + 1) +
      2759 * 1956346 * (2 * wasp39bTable q 2 + 1) + 1422 * 1956088 * (2 * wasp39bTable q 3 + 1) +
        4090 * 1957068 + 930 * 1955836 + 2 * 10 ^ 9 : ℕ) : ℝ) ≤
      (4090 * 1957068 * (2 * wasp39bTable q 1) + 930 * 1955836 * (2 * wasp39bTable q 4) : ℕ) :=
    Nat.cast_le.mpr (hidden_check q)
  have hvis : ((4090 * 42932 * (2 * wasp39bTable q 1 + 1) + 930 * 44164 * (2 * wasp39bTable q 4 + 1) +
        797 * 43694 + 2759 * 43654 + 1422 * 43912 + 2 * 10 ^ 9 : ℕ) : ℝ) ≤
      (797 * 43694 * (2 * wasp39bTable q 0) + 2759 * 43654 * (2 * wasp39bTable q 2) +
        1422 * 43912 * (2 * wasp39bTable q 3) : ℕ) :=
    Nat.cast_le.mpr (visible_check q)
  push_cast at hhid hvis
  simp only [Fin.sum_univ_five, wasp39bWeightLow, wasp39bWeightHigh, wasp39bWide, Matrix.cons_val]
  constructor
  · have h0 := too_low_term (w := 797 / 10 ^ 4) (c := Dobs 0 - 1 - 5 * σ 0) (a := 1956306 / (2 * 10 ^ 6))
      (by norm_num) (by linarith [hd0.1, hs0.2]) (by norm_num) (hx 0).1.le (hx 0).2.2
    have h1 := too_high_term (w := 4090 / 10 ^ 4) (c := -(Dobs 1 - 1 + 5 * σ 1))
      (a := 1957068 / (2 * 10 ^ 6)) (by norm_num) (by linarith [hd1.2, hs1.2]) (by norm_num)
      (hx 1).1.le (hx 1).2.1
    have h2 := too_low_term (w := 2759 / 10 ^ 4) (c := Dobs 2 - 1 - 5 * (σ 2 + 30 / 10 ^ 6))
      (a := 1956346 / (2 * 10 ^ 6)) (by norm_num) (by linarith [hd2.1, hs2.2]) (by norm_num)
      (hx 2).1.le (hx 2).2.2
    have h3 := too_low_term (w := 1422 / 10 ^ 4) (c := Dobs 3 - 1 - 5 * (σ 3 + 30 / 10 ^ 6))
      (a := 1956088 / (2 * 10 ^ 6)) (by norm_num) (by linarith [hd3.1, hs3.2]) (by norm_num)
      (hx 3).1.le (hx 3).2.2
    have h4 := too_high_term (w := 930 / 10 ^ 4) (c := -(Dobs 4 - 1 + 5 * (σ 4 + 30 / 10 ^ 6)))
      (a := 1955836 / (2 * 10 ^ 6)) (by norm_num) (by linarith [hd4.2, hs4.2]) (by norm_num)
      (hx 4).1.le (hx 4).2.1
    linarith
  · have h0 := too_high_term (w := 797 / 10 ^ 4) (c := Dobs 0 - 5 * σ 0) (a := 43694 / (2 * 10 ^ 6))
      (by norm_num) (by linarith [hd0.1, hs0.2]) (by norm_num) (hx 0).1.le (hx 0).2.1
    have h1 := too_low_term (w := 4090 / 10 ^ 4) (c := -(Dobs 1 + 5 * σ 1))
      (a := 42932 / (2 * 10 ^ 6)) (by norm_num) (by linarith [hd1.2, hs1.2]) (by norm_num)
      (hx 1).1.le (hx 1).2.2
    have h2 := too_high_term (w := 2759 / 10 ^ 4) (c := Dobs 2 - 5 * (σ 2 + 30 / 10 ^ 6))
      (a := 43654 / (2 * 10 ^ 6)) (by norm_num) (by linarith [hd2.1, hs2.2]) (by norm_num)
      (hx 2).1.le (hx 2).2.1
    have h3 := too_high_term (w := 1422 / 10 ^ 4) (c := Dobs 3 - 5 * (σ 3 + 30 / 10 ^ 6))
      (a := 43912 / (2 * 10 ^ 6)) (by norm_num) (by linarith [hd3.1, hs3.2]) (by norm_num)
      (hx 3).1.le (hx 3).2.1
    have h4 := too_low_term (w := 930 / 10 ^ 4) (c := -(Dobs 4 + 5 * (σ 4 + 30 / 10 ^ 6)))
      (a := 44164 / (2 * 10 ^ 6)) (by norm_num) (by linarith [hd4.2, hs4.2]) (by norm_num)
      (hx 4).1.le (hx 4).2.2
    linarith

/-- A fit with a shift of at most `150` ppm in the NRS2 bins is a fit without shift for the error
bars of `wasp39bWide`. -/
private lemma absorb_shift {Dobs σ model : Fin 5 → ℝ} {δ : ℝ} (hδ : |δ| ≤ 150 / 10 ^ 6)
    (hfit : ∀ i, |Dobs i - (![0, 0, δ, δ, δ] : Fin 5 → ℝ) i - model i| ≤ 5 * σ i) (i : Fin 5) :
    |Dobs i - model i| ≤ 5 * wasp39bWide σ i := by
  have hd := abs_le.mp hδ
  have hi := abs_le.mp (hfit i)
  rw [abs_le]
  fin_cases i <;> simp [wasp39bWide] at hi ⊢ <;> constructor <;> linarith [hi.1, hi.2, hd.1, hd.2]

theorem appendixF_wasp39b_certificate_proof (I : Fin 5 → Fin 87 → ℝ) (Dobs σ : Fin 5 → ℝ) (δ : ℝ)
    (hI : ∀ i q, |I i q - wasp39bBrightness i q| ≤ 1 / 20000)
    (hD : ∀ i, |Dobs i - wasp39bDepth i| ≤ 1 / (2 * 10 ^ 6))
    (hσ : ∀ i, |σ i - wasp39bError i| ≤ 1 / (2 * 10 ^ 6)) (hδ : |δ| ≤ 150 / 10 ^ 6) :
    ¬ ∃ μocc μunocc : Fin 87 → ℝ, IsContainment 0 1 μocc μunocc ∧
        ∀ i, |Dobs i - (![0, 0, δ, δ, δ] : Fin 5 → ℝ) i - depthModel I μocc μunocc i| ≤ 5 * σ i := by
  rintro ⟨μocc, μunocc, hμ, hfit⟩
  have hmult := wasp39b_multipliers I Dobs σ hI hD hσ
  refine thm1_farkas_proof I Dobs (wasp39bWide σ) 0 1 5 (fun i q => (brightness_bounds hI i q).1)
    wasp39bWeightLow wasp39bWeightHigh 0 0 (-5 / 10 ^ 6) ?_ ?_ le_rfl le_rfl
    (fun q => (hmult q).1) (fun q => (hmult q).2) (by norm_num)
    ⟨μocc, μunocc, hμ, absorb_shift hδ hfit⟩
  · intro i
    fin_cases i <;> norm_num [wasp39bWeightLow]
  · intro i
    fin_cases i <;> norm_num [wasp39bWeightHigh]

end

end JwstCone
