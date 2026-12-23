-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
public import JwstCone.Proofs.Knee
public import JwstCone.Proofs.Curvature
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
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

local notation "γ" => Real.eulerMascheroniConstant

/-- On a positive ray, the derivative of log minus Ein is exactly the
integrand of the tail integral. The limiting constant was computed from
the gamma integral. -/
lemma ein_eq_log_gamma_E1 {x : ℝ} (hx : 0 < x) :
    ein x = log x + γ + expIntE1 x := by
  let F := fun t => log t - ein t
  have hd : ∀ t ∈ Ici x, HasDerivAt F (exp (-t) / t) t := by
    intro t ht
    have ht0 := hx.trans_le ht
    have h := (Real.hasDerivAt_log ht0.ne').sub (ein_hasDeriv ht0)
    convert h using 1
    ring
  have hl : Tendsto F atTop (𝓝 (-γ)) := by
    simpa only [F, neg_sub] using ein_asymptotic.neg
  have hv := integral_Ioi_of_hasDerivAt_of_nonneg' hd
    (fun t ht => div_nonneg (exp_pos _).le (hx.trans ht).le) hl
  change expIntE1 x = -γ - (log x - ein x) at hv
  linarith

lemma einSlope_deriv {x : ℝ} (hx : 0 ≤ x) : HasDerivAt ein (einSlope x) x := by
  rcases hx.eq_or_lt with rfl | h
  · simpa [einSlope] using ein_hasDeriv_zero
  · simpa [einSlope, h.ne'] using ein_hasDeriv h

lemma phiSlope_deriv {x : ℝ} (hx : 0 ≤ x) : HasDerivAt phi (phiSlope x) x :=
  (einSlope_deriv hx).exp

lemma perspective_eq {k z : ℝ} (hk : 0 < k) (hz : 0 ≤ z) :
    k * phi (z / k) = sSup ((fun u => (phi u - u * phiSlope u) * k + phiSlope u * z) '' Ici 0) := by
  have h : ((fun u => (phi u - u * phiSlope u) * k + phiSlope u * z) '' Ici 0) =
      ((fun u => (phi u - u * deriv phi u) * k + deriv phi u * z) '' Ici 0) := by
    apply Set.image_congr
    intro u hu
    rw [(phiSlope_deriv hu).deriv]
  rw [h, (phi_perspective hk hz).csSup_eq]

lemma knee_exists_unique : ∃! a, IsKneeRoot a := by
  obtain ⟨a,ha,he⟩ := exists_knee
  have h := gamma_pos.trans ha
  exact ⟨a, ⟨h, he⟩, fun _ hb => knee_unique hb.1 hb.2 h he⟩

end

end JwstCone
