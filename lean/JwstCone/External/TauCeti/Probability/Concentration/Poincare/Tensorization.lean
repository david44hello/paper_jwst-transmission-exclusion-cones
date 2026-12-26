/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from https://github.com/TauCetiProject/TauCeti, commit 8da081f38942c3b2b4930ac863f772106d6ef9d8,
-- file TauCeti/Probability/Concentration/Poincare/Tensorization.lean. Shortened to the declarations needed here, and adapted to Lean 4.35.0.
module

public import Mathlib
public import JwstCone.External.TauCeti.Probability.Concentration.Poincare.LogSobolev
import JwstCone.External.TauCeti.MeasureTheory.Integral.Pi
import JwstCone.External.TauCeti.MeasureTheory.Integral.WithLp
import JwstCone.External.TauCeti.Analysis.Calculus.FDeriv.Pi.Lp
import JwstCone.External.TauCeti.MeasureTheory.Integral.Entropy.Pi
public import JwstCone.External.TauCeti.Analysis.SpecialFunctions.Pow.NNReal
public import JwstCone.External.TauCeti.MeasureTheory.Function.Lp.Iterated
public import JwstCone.External.TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
public import JwstCone.External.TauCeti.MeasureTheory.Integral.Bochner.Basic
public import JwstCone.External.TauCeti.MeasureTheory.Integral.Prod.Basic
public import JwstCone.External.TauCeti.MeasureTheory.Measure.Prod
public import JwstCone.External.TauCeti.MeasureTheory.OuterMeasure.AE

/-! # Poincaré and log-Sobolev tensorization on finite Hilbert products -/

public section

noncomputable section

open ProbabilityTheory
open scoped ENNReal NNReal ContDiff

namespace MeasureTheory.Measure

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, CompleteSpace (E i)] [∀ i, MeasurableSpace (E i)]
  [∀ i, BorelSpace (E i)] [∀ i, SecondCountableTopology (E i)]

/-- The energy decomposition `PiLp.sum_lintegral_enorm_gradient_apply_sq` under the product
law, with the coordinate energies read on `Measure.pi μ` and the total energy as a Bochner
integral. -/
private theorem sum_lintegral_norm_gradient_toLp_apply_sq (μ : ∀ i, Measure (E i))
    {f : PiLp 2 E → ℝ}
    (hD : MemLp (fun x ↦ ‖fderiv ℝ f x‖) 2 ((Measure.pi μ).map (WithLp.toLp 2))) :
    (∑ i, ∫⁻ x, (ENNReal.ofReal ‖gradient f (WithLp.toLp 2 x) i‖) ^ 2 ∂Measure.pi μ) =
      ENNReal.ofReal (∫ z, ‖fderiv ℝ f z‖ ^ 2 ∂(Measure.pi μ).map (WithLp.toLp 2)) := by
  have hE (z : PiLp 2 E) : ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2) = ‖fderiv ℝ f z‖ₑ ^ 2 := by
    rw [ENNReal.ofReal_pow (norm_nonneg (fderiv ℝ f z)), ofReal_norm]
  rw [ofReal_integral_eq_lintegral_ofReal hD.integrable_sq (ae_of_all _ fun z ↦ sq_nonneg _)]
  simp only [hE, ofReal_norm]
  rw [← PiLp.sum_lintegral_enorm_gradient_apply_sq]
  exact Finset.sum_congr rfl fun i _ ↦ (lintegral_map (f := fun z ↦ ‖gradient f z i‖ₑ ^ 2)
    (by fun_prop) (WithLp.measurable_toLp 2 _)).symm

/-- Let `Φ x` be a quantity attached to the section `y ↦ f (toLp (update x i y))` of a smooth `f`
on `PiLp 2 E` of finite derivative energy. If almost every section, being smooth and of finite
derivative energy, satisfies `Φ x ≤ c ∫ ‖D section‖²`, then the mean of `Φ` under the product is
at most `c` times the energy of the `i`-th coordinate of the gradient of `f`. -/
private theorem lintegral_le_of_le_energy_update [DecidableEq ι] (μ : ∀ i, Measure (E i))
    [∀ i, IsProbabilityMeasure (μ i)] (i : ι) {f : PiLp 2 E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hD : MemLp (fun x ↦ ‖fderiv ℝ f x‖) 2 ((Measure.pi μ).map (WithLp.toLp 2)))
    {c : ℝ} (hc : 0 ≤ c) {Φ : (∀ i, E i) → ℝ≥0∞}
    (hΦ : ∀ᵐ x ∂Measure.pi μ, ContDiff ℝ ∞ (fun y ↦ f (WithLp.toLp 2 (Function.update x i y))) →
      MemLp (fun y ↦ ‖fderiv ℝ (fun z ↦ f (WithLp.toLp 2 (Function.update x i z))) y‖) 2
        (μ i) →
      Φ x ≤ ENNReal.ofReal
        (c * ∫ y, ‖fderiv ℝ (fun z ↦ f (WithLp.toLp 2 (Function.update x i z))) y‖ ^ 2 ∂μ i)) :
    ∫⁻ x, Φ x ∂Measure.pi μ ≤
      ENNReal.ofReal c *
        ∫⁻ x, (ENNReal.ofReal ‖gradient f (WithLp.toLp 2 x) i‖) ^ 2 ∂Measure.pi μ := by
  have hsec : ∀ᵐ x ∂Measure.pi μ, Φ x ≤ ENNReal.ofReal c *
      ∫⁻ y, (ENNReal.ofReal ‖gradient f (WithLp.toLp 2 (Function.update x i y)) i‖) ^ 2 ∂μ i := by
    have hG : MemLp (fun x ↦ ‖gradient f (WithLp.toLp 2 x) i‖) 2 (Measure.pi μ) :=
      (PiLp.memLp_norm_gradient_apply hD i).comp_measurePreserving
        ((WithLp.measurable_toLp 2 _).measurePreserving _)
    filter_upwards [hΦ, TauCeti.ae_memLp_pi_update μ i hG] with x hxΦ hxG
    have hnorm (y : E i) :
        ‖fderiv ℝ (fun z ↦ f (WithLp.toLp 2 (Function.update x i z))) y‖ =
          ‖gradient f (WithLp.toLp 2 (Function.update x i y)) i‖ :=
      PiLp.norm_fderiv_update f x i y (hf.differentiable (by simp) _)
    have hle := hxΦ (hf.comp (PiLp.contDiff_toLp.comp (contDiff_update ∞ x i)))
      (by simpa only [hnorm] using hxG)
    simp only [hnorm] at hle
    rw [ENNReal.ofReal_mul hc, ofReal_integral_eq_lintegral_ofReal hxG.integrable_sq
      (ae_of_all _ fun y ↦ sq_nonneg _)] at hle
    simpa only [ENNReal.ofReal_pow (norm_nonneg _)] using hle
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal c *
        ∫⁻ y, (ENNReal.ofReal ‖gradient f (WithLp.toLp 2 (Function.update x i y)) i‖) ^ 2 ∂μ i
          ∂Measure.pi μ := lintegral_mono_ae hsec
    _ = _ := by
      have hGm : Measurable fun x : (∀ i, E i) ↦ ‖gradient f (WithLp.toLp 2 x) i‖ := by fun_prop
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        TauCeti.lintegral_pi_update μ (hGm.ennreal_ofReal.pow_const 2) i]

/-- The mean entropy of the one-coordinate sections of `f²`, for a smooth `f` on `PiLp 2 E` of
finite derivative energy, is bounded by the log-Sobolev inequality of the factor applied to each
section. -/
private theorem lintegral_entropyAlong_sq_le [DecidableEq ι] (μ : ∀ i, Measure (E i))
    [∀ i, IsProbabilityMeasure (μ i)] {C : ℝ≥0} (i : ι) (hμ : (μ i).LogSobolevInequality C)
    {f : PiLp 2 E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hD : MemLp (fun x ↦ ‖fderiv ℝ f x‖) 2 ((Measure.pi μ).map (WithLp.toLp 2)))
    (hF2 : Integrable (fun x ↦ f (WithLp.toLp 2 x) ^ 2) (Measure.pi μ))
    (hF2log : Integrable (fun x ↦ f (WithLp.toLp 2 x) ^ 2 *
      Real.log (f (WithLp.toLp 2 x) ^ 2)) (Measure.pi μ)) :
    (∫⁻ x, ENNReal.ofReal
        (TauCeti.entropyAlong μ (fun x ↦ f (WithLp.toLp 2 x) ^ 2) i x) ∂Measure.pi μ) ≤
      ENNReal.ofReal (2 * C) *
        ∫⁻ x, (ENNReal.ofReal ‖gradient f (WithLp.toLp 2 x) i‖) ^ 2 ∂Measure.pi μ := by
  refine lintegral_le_of_le_energy_update μ i hf hD (by positivity) ?_
  filter_upwards [TauCeti.ae_memLp_pi_update μ i (memLp_one_iff_integrable.2 hF2),
    TauCeti.ae_memLp_pi_update μ i (memLp_one_iff_integrable.2 hF2log)]
    with x hx2 hxlog hs hsecD
  rw [TauCeti.entropyAlong_def]
  exact ENNReal.ofReal_le_ofReal (hμ.apply _ hs hsecD (memLp_one_iff_integrable.1 hx2)
    (memLp_one_iff_integrable.1 hxlog))

/-- **Tensorization of the logarithmic Sobolev inequality.** A finite Hilbert product of
probability measures with a common nonnegative log-Sobolev constant satisfies the same
log-Sobolev inequality. -/
theorem LogSobolevInequality.piLp (μ : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]
    (C : ℝ≥0) (hμ : ∀ i, (μ i).LogSobolevInequality C) :
    ((Measure.pi μ).map (WithLp.toLp 2)).LogSobolevInequality C := by
  classical
  rw [LogSobolevInequality_def]
  intro f hf hD hf2 hf2log
  have hm := (WithLp.measurable_toLp 2 _).measurePreserving (Measure.pi μ)
  have hF2log : Integrable (fun x ↦ f (WithLp.toLp 2 x) ^ 2 *
      Real.log (f (WithLp.toLp 2 x) ^ 2)) (Measure.pi μ) :=
    hm.integrable_comp_of_integrable hf2log
  have hent : (Measure.pi μ).entropy (fun x ↦ f (WithLp.toLp 2 x) ^ 2) =
      ((Measure.pi μ).map (WithLp.toLp 2)).entropy (fun z ↦ f z ^ 2) :=
    hm.entropy_comp (g := fun z ↦ f z ^ 2) (hf.continuous.pow 2).aemeasurable
  have hv := (TauCeti.entropy_pi_le μ (ae_of_all _ fun x ↦ sq_nonneg (f (WithLp.toLp 2 x)))
    ((hf.continuous.measurable.comp hm.measurable).pow_const 2).aestronglyMeasurable
      hF2log).trans (Finset.sum_le_sum fun i _ ↦ lintegral_entropyAlong_sq_le μ i (hμ i) hf hD
        (hm.integrable_comp_of_integrable hf2) hF2log)
  rw [← Finset.mul_sum, sum_lintegral_norm_gradient_toLp_apply_sq μ hD,
    ← ENNReal.ofReal_mul (by positivity), hent] at hv
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
    (integral_nonneg fun _ ↦ sq_nonneg _))).mp hv

end MeasureTheory.Measure
