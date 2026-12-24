/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from https://github.com/TauCetiProject/TauCeti, commit 8da081f38942c3b2b4930ac863f772106d6ef9d8,
-- file TauCeti/Probability/Concentration/Poincare/Herbst.lean. Shortened to the declarations needed here, and adapted to Lean 4.35.0.
module

public import Mathlib
public import JwstCone.External.TauCeti.Probability.Concentration.Poincare.LogSobolev
import JwstCone.External.TauCeti.Analysis.Calculus.BumpFunction.SmoothApprox.Basic
import JwstCone.External.TauCeti.MeasureTheory.Integral.Bochner.Basic
import JwstCone.External.TauCeti.MeasureTheory.Integral.Bochner.Fatou
import JwstCone.External.TauCeti.Probability.Concentration.EntropyMethod.Herbst
import JwstCone.External.TauCeti.Probability.Moments.SubGaussian.Basic
public import JwstCone.External.TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
public import JwstCone.External.TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
public import JwstCone.External.TauCeti.MeasureTheory.OuterMeasure.AE

/-! # Herbst's argument: Lipschitz concentration under a logarithmic Sobolev inequality -/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff Topology NNReal

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ] {K : ℝ≥0}

section Bounded

variable {C : ℝ≥0} {G : E → ℝ} {M : ℝ}

/-- **Herbst's differential inequality.** For a smooth `G` with values in `[-M, M]` and gradient
bounded by `K`, the logarithmic Sobolev inequality applied to `exp (t G / 2)` gives
`t ∫ G exp (t G) dμ - H log H ≤ (C K² t² / 2) H`, where `H = ∫ exp (t G) dμ`. -/
private lemma LogSobolevInequality.mul_integral_mul_exp_sub_mgf_mul_log_le
    (h : LogSobolevInequality μ C) (hG : ContDiff ℝ ∞ G) (hGM : ∀ x, |G x| ≤ M)
    (hGK : ∀ x, ‖fderiv ℝ G x‖ ≤ K) (t : ℝ) :
    t * ∫ x, G x * exp (t * G x) ∂μ - mgf G μ t * log (mgf G μ t) ≤
      C * K ^ 2 * t ^ 2 / 2 * mgf G μ t := by
  let u : E → ℝ := fun y ↦ exp (t / 2 * G y)
  have hu : ContDiff ℝ ∞ u := (contDiff_const.mul hG).exp
  have hu2 (y : E) : u y ^ 2 = exp (t * G y) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hdu (y : E) : ‖fderiv ℝ u y‖ = exp (t / 2 * G y) * (|t / 2| * ‖fderiv ℝ G y‖) := by
    rw [(((hG.differentiable (by simp) y).hasFDerivAt.const_mul (t / 2)).exp).fderiv, norm_smul,
      norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  have hdu_sq (y : E) : ‖fderiv ℝ u y‖ ^ 2 ≤ K ^ 2 * t ^ 2 / 4 * exp (t * G y) := by
    have hK : ‖fderiv ℝ G y‖ ^ 2 ≤ (K : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hGK y) 2
    calc ‖fderiv ℝ u y‖ ^ 2 = t ^ 2 / 4 * ‖fderiv ℝ G y‖ ^ 2 * u y ^ 2 := by
          rw [hdu, mul_pow, mul_pow, sq_abs]; ring
      _ ≤ t ^ 2 / 4 * K ^ 2 * u y ^ 2 := by gcongr
      _ = K ^ 2 * t ^ 2 / 4 * exp (t * G y) := by rw [hu2]; ring
  have hint : Integrable (fun x ↦ exp (t * G x)) μ :=
    integrable_exp_mul_of_mem_Icc hG.continuous.aemeasurable (.of_forall fun x ↦ abs_le.1 (hGM x))
  have hGexp : Integrable (fun x ↦ G x * exp (t * G x)) μ :=
    hint.bdd_mul hG.continuous.aestronglyMeasurable (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact hGM x)
  have hdf : MemLp (fun x ↦ ‖fderiv ℝ u x‖) 2 μ :=
    .of_bound (hu.continuous_fderiv (by simp)).norm.aestronglyMeasurable
      (exp (|t / 2| * M) * (|t / 2| * K)) (.of_forall fun y ↦ by
        have he : exp (t / 2 * G y) ≤ exp (|t / 2| * M) := exp_le_exp.2 <|
          (le_abs_self _).trans (by rw [abs_mul]; gcongr; exact hGM y)
        rw [norm_norm, hdu]
        exact mul_le_mul he (mul_le_mul_of_nonneg_left (hGK y) (abs_nonneg _)) (by positivity)
          (by positivity))
  have hf2log : Integrable (fun x ↦ u x ^ 2 * log (u x ^ 2)) μ := by
    simp_rw [hu2, log_exp]
    exact (hGexp.const_mul t).congr (.of_forall fun x ↦ by ring)
  have hent : entropy μ (fun x ↦ u x ^ 2) =
      t * ∫ x, G x * exp (t * G x) ∂μ - mgf G μ t * log (mgf G μ t) := by
    simp_rw [hu2]
    exact TauCeti.entropy_exp_mul_eq t
  have hgrad : ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ ≤ K ^ 2 * t ^ 2 / 4 * mgf G μ t := by
    rw [mgf, ← integral_const_mul]
    exact integral_mono hdf.integrable_sq (hint.const_mul _) hdu_sq
  calc _ = entropy μ (fun x ↦ u x ^ 2) := hent.symm
    _ ≤ 2 * C * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ :=
        h.apply u hu hdf (by simpa only [hu2] using hint) hf2log
    _ ≤ 2 * C * (K ^ 2 * t ^ 2 / 4 * mgf G μ t) := by gcongr
    _ = C * K ^ 2 * t ^ 2 / 2 * mgf G μ t := by ring

/-- **Herbst's argument** at positive parameters, for a smooth `G` with values in `[-M, M]` and
gradient bounded by `K`: `∫ exp (t G) dμ ≤ exp (t ∫ G dμ + C K² t² / 2)` for `t > 0`. -/
private lemma LogSobolevInequality.mgf_le_of_pos (h : LogSobolevInequality μ C)
    (hG : ContDiff ℝ ∞ G) (hGM : ∀ x, |G x| ≤ M) (hGK : ∀ x, ‖fderiv ℝ G x‖ ≤ K) {t : ℝ}
    (ht : 0 < t) : mgf G μ t ≤ exp (t * ∫ x, G x ∂μ + C * K ^ 2 * t ^ 2 / 2) := by
  have hint (s : ℝ) : Integrable (fun x ↦ exp (s * G x)) μ :=
    integrable_exp_mul_of_mem_Icc hG.continuous.aemeasurable (.of_forall fun x ↦ abs_le.1 (hGM x))
  have hGint : Integrable G μ := .of_bound hG.continuous.aestronglyMeasurable M
    (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hGM x)
  -- Herbst's differential inequality is the entropy bound of Herbst's argument.
  have hcgf := TauCeti.cgf_le_of_entropy_le (v := C * K ^ 2) hGint (fun s _ ↦ hint s)
    (fun s _ ↦ by
      rw [TauCeti.entropy_exp_mul_eq]
      linarith [h.mul_integral_mul_exp_sub_mgf_mul_log_le hG hGM hGK s]) ht
  rw [← exp_cgf (hint t)]
  exact exp_le_exp.2 (by linarith)

/-- **Herbst's argument** for a smooth `G` with values in `[-M, M]` and gradient bounded by
`K`: `∫ exp (t G) dμ ≤ exp (t ∫ G dμ + C K² t² / 2)` for every `t`. -/
private lemma LogSobolevInequality.mgf_le (h : LogSobolevInequality μ C) (hG : ContDiff ℝ ∞ G)
    (hGM : ∀ x, |G x| ≤ M) (hGK : ∀ x, ‖fderiv ℝ G x‖ ≤ K) (t : ℝ) :
    mgf G μ t ≤ exp (t * ∫ x, G x ∂μ + C * K ^ 2 * t ^ 2 / 2) := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · -- Apply the positive case to `-G` at `-t`.
    have hneg := h.mgf_le_of_pos hG.neg (G := -G) (by simpa using hGM)
      (by simpa [fderiv_neg] using hGK) (neg_pos.2 ht)
    rw [mgf_neg, neg_neg, Pi.neg_def, integral_neg, neg_mul_neg, neg_sq] at hneg
    exact hneg
  · simp
  · exact h.mgf_le_of_pos hG hGM hGK ht

/-- **Herbst's argument** for a smooth `G` with values in `[-M, M]` and gradient bounded by `K`:
`G` is sub-Gaussian about its mean with variance proxy `C K²`. -/
private lemma LogSobolevInequality.hasSubgaussianMGF_of_contDiff (h : LogSobolevInequality μ C)
    (hG : ContDiff ℝ ∞ G) (hGM : ∀ x, |G x| ≤ M) (hGK : ∀ x, ‖fderiv ℝ G x‖ ≤ K) :
    HasSubgaussianMGF (fun x ↦ G x - ∫ y, G y ∂μ) (C * K ^ 2) μ where
  integrable_exp_mul t := by
    simp_rw [mul_sub, exp_sub]
    exact (integrable_exp_mul_of_mem_Icc hG.continuous.aemeasurable
      (.of_forall fun x ↦ abs_le.1 (hGM x))).div_const _
  mgf_le t := by
    simp_rw [sub_eq_add_neg]
    rw [mgf_add_const]
    calc mgf G μ t * exp (t * -∫ y, G y ∂μ)
        ≤ exp (t * ∫ x, G x ∂μ + C * K ^ 2 * t ^ 2 / 2) * exp (t * -∫ y, G y ∂μ) := by
          gcongr; exact h.mgf_le hG hGM hGK t
      _ = exp (↑(C * K ^ 2) * t ^ 2 / 2) := by
          rw [← exp_add]; congr 1; push_cast; ring

end Bounded

section Lipschitz

variable [FiniteDimensional ℝ E] {C : ℝ} {f : E → ℝ}

/-- **Herbst's argument.** Under the logarithmic Sobolev inequality with real constant `C`,
every `K`-Lipschitz function `f` is sub-Gaussian about its mean with variance proxy
`max C 0 * K²`: `∫ exp (t (f - ∫ f dμ)) dμ ≤ exp (max C 0 * K² t² / 2)` for every `t`,
and each of these exponential moments is finite. -/
theorem LogSobolevInequality.hasSubgaussianMGF_of_lipschitzWith (h : LogSobolevInequality μ C)
    (hf : LipschitzWith K f) :
    HasSubgaussianMGF (fun x ↦ f x - ∫ y, f y ∂μ) (C.toNNReal * K ^ 2) μ := by
  replace h : LogSobolevInequality μ C.toNNReal := h.mono C.le_coe_toNNReal
  obtain ⟨g, hgs, hgn, hglip, hgf, hlim⟩ := hf.exists_seq_contDiff_lipschitzWith_tendsto
  have hgK (n : ℕ) (x : E) : ‖fderiv ℝ (g n) x‖ ≤ K :=
    norm_fderiv_le_of_lipschitz ℝ (hglip n)
  have hsub (n : ℕ) := h.hasSubgaussianMGF_of_contDiff (hgs n) (hgn n) (hgK n)
  obtain ⟨B, hB⟩ := TauCeti.exists_forall_norm_le_of_integral_norm_sub_le (μ := μ) (NeZero.ne μ)
    (fun n ↦ .of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hgf n x)
    (fun n ↦ (hsub n).integrable.norm)
    (fun n ↦ by simpa only [Real.norm_eq_abs] using (hsub n).integral_abs_le)
  simp only [Real.norm_eq_abs] at hB
  -- Fatou's lemma gives every exponential moment of `f`.
  have hexp (t : ℝ) : Integrable (fun x ↦ exp (t * f x)) μ := by
    refine TauCeti.integrable_of_tendsto_of_integral_le
      (D := exp (|t| * B + C.toNNReal * K ^ 2 * t ^ 2 / 2))
      (.of_forall fun n ↦ integrable_exp_mul_of_mem_Icc (hgs n).continuous.aemeasurable
        (.of_forall fun x ↦ abs_le.1 (hgn n x)))
      (.of_forall fun _ ↦ .of_forall fun _ ↦ (exp_pos _).le)
      (.of_forall fun x ↦ ((hlim x).const_mul t).rexp) (.of_forall fun n ↦ ?_)
    rw [← mgf]
    refine (h.mgf_le (hgs n) (hgn n) (hgK n) t).trans (exp_le_exp.2 ?_)
    have : t * ∫ y, g n y ∂μ ≤ |t| * B :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB n) (abs_nonneg t))
    linarith
  have hset : integrableExpSet f μ = univ := eq_univ_of_forall hexp
  have hfint : Integrable f μ := integrable_of_mem_interior_integrableExpSet (by simp [hset])
  -- Dominated convergence identifies the limit of the means.
  have hm : Tendsto (fun n ↦ ∫ y, g n y ∂μ) atTop (𝓝 (∫ y, f y ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ |f x| + 1)
      (fun n ↦ (hgs n).continuous.aestronglyMeasurable) (hfint.abs.add (integrable_const 1))
      (fun n ↦ .of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hgf n x) (.of_forall hlim)
  -- The centred approximants converge to the centred `f`, so the bound passes to the limit.
  exact HasSubgaussianMGF.of_tendsto (l := atTop) (.of_forall hsub)
    (.of_forall fun x ↦ (hlim x).sub hm)

end Lipschitz

end MeasureTheory.Measure
