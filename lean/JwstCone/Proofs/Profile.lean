-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
public import JwstCone.Proofs.Knee
public import JwstCone.Proofs.Curvature
import Mathlib.Analysis.Convex.Integral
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

/-- The integral over a non-isothermal vertical profile. The derivative
of the log of the optical depth specifies its local decay scale height.
There is no continuity assumption on the scale height. -/
lemma profile_bound (b lo hi : ℝ) (τ H : ℝ → ℝ)
    (hpos : ∀ z ∈ Ici b, 0 < τ z) (hlim : Tendsto τ atTop (𝓝 0))
    (hlog : ∀ z ∈ Ici b, HasDerivAt (fun t => log (τ t)) (-(H z)⁻¹) z)
    (hlo : 0 < lo) (hH : ∀ z ∈ Ici b, H z ∈ Icc lo hi) :
    IntegrableOn (fun z => 1 - exp (-τ z)) (Ioi b) ∧
    lo * ein (τ b) ≤ (∫ z in Ioi b, 1 - exp (-τ z)) ∧
    (∫ z in Ioi b, 1 - exp (-τ z)) ≤ hi * ein (τ b) := by
  let F := fun z => -ein (τ z)
  let f := fun z => 1 - exp (-τ z)
  let g := fun z => f z / H z
  have hp (z : ℝ) (hz : z ∈ Ici b) : 0 < H z := hlo.trans_le (hH z hz).1
  have hf (z : ℝ) (hz : z ∈ Ici b) : 0 ≤ f z :=
    sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (hpos z hz).le))
  have hc : ContinuousOn τ (Ici b) := by
    have h : ContinuousOn (fun t => log (τ t)) (Ici b) :=
      fun z hz => (hlog z hz).continuousAt.continuousWithinAt
    exact h.rexp.congr fun z hz => (exp_log (hpos z hz)).symm
  have hd : ∀ z ∈ Ioi b, HasDerivAt F (g z) z := by
    intro z hz
    have h := ((ein_log_deriv (log (τ z))).comp z (hlog z (Ioi_subset_Ici_self hz))).fun_neg
    rw [exp_log (hpos z (Ioi_subset_Ici_self hz))] at h
    have hn : -((1 - exp (-τ z)) * -(H z)⁻¹) = g z := by
      unfold g f
      ring
    rw [hn] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hz] with t ht
    simp [Function.comp, F, exp_log (hpos t (Ioi_subset_Ici_self ht))]
  have hn : ∀ z ∈ Ioi b, 0 ≤ g z :=
    fun z hz => div_nonneg (hf z (Ioi_subset_Ici_self hz)) (hp z (Ioi_subset_Ici_self hz)).le
  have hFc : ContinuousWithinAt F (Ici b) b :=
    ((ein_cont.comp_continuousOn hc).neg) b self_mem_Ici
  have hFt : Tendsto F atTop (𝓝 0) := by
    simpa [F, Function.comp_def] using ((ein_cont.tendsto 0).comp hlim).neg
  have hgi : Integrable g (volume.restrict (Ioi b)) :=
    integrableOn_Ioi_deriv_of_nonneg hFc hd hn hFt
  have hval : (∫ z in Ioi b, g z) = ein (τ b) := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto hFc hd hgi hFt]
    simp [F]
  have hbounds : ∀ᵐ z ∂volume.restrict (Ioi b), lo * g z ≤ f z ∧ f z ≤ hi * g z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hzb := Ioi_subset_Ici_self hz
    have he : H z * g z = f z := mul_div_cancel₀ _ (hp z hzb).ne'
    exact ⟨(mul_le_mul_of_nonneg_right (hH z hzb).1 (hn z hz)).trans_eq he,
      he.symm.trans_le (mul_le_mul_of_nonneg_right (hH z hzb).2 (hn z hz))⟩
  have hfi : Integrable f (volume.restrict (Ioi b)) := by
    refine (hgi.const_mul hi).mono' ?_ ?_
    · have hcf : ContinuousOn f (Ici b) := continuousOn_const.sub hc.neg.rexp
      exact (hcf.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [hbounds, ae_restrict_mem measurableSet_Ioi] with z hb hz
      rw [Real.norm_of_nonneg (hf z (Ioi_subset_Ici_self hz))]
      exact hb.2
  refine ⟨hfi, ?_, ?_⟩
  · rw [← hval, ← integral_const_mul]
    exact integral_mono_ae (hgi.const_mul lo) hfi (hbounds.mono fun _ h => h.1)
  · rw [← hval, ← integral_const_mul]
    exact integral_mono_ae hfi (hgi.const_mul hi) (hbounds.mono fun _ h => h.2)

end

end JwstCone
