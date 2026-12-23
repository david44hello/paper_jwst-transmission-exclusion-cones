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

/-- If `a > 0`, `e^a = 1 + e^γ a`, `x ≥ 0`, `h > 0` and `r + d = cloud + h Ein(x)`, then the
normalized radius `exp(d/h) · exp((r - ref)/h)` lies in the two-sided slab. The optical
depth `κ x` and the cloud term `κ = exp((cloud - ref)/h)` use the same scale factor. -/
lemma instrument_slab {a x r d cloud ref h : ℝ} (ha : 0 < a)
    (he : exp a = 1 + exp γ * a) (hx : 0 ≤ x) (hh : 0 < h)
    (hmodel : r + d = cloud + h * ein x) :
    let κ := exp ((cloud - ref) / h)
    let τ := κ * x
    let raw := exp ((r - ref) / h)
    let α := exp (d / h)
    exp (-(a - ein a)) * (κ + exp γ * τ) ≤ α * raw ∧
    α * raw ≤ κ + exp γ * τ := by
  intro κ τ raw α
  have hκ : 0 < κ := exp_pos _
  have hid : α * raw = κ * phi x := by
    unfold α raw κ phi
    rw [← exp_add, ← exp_add]
    congr 1
    field_simp
    linarith
  rw [hid]
  constructor
  · convert mul_le_mul_of_nonneg_left (phi_lower ha he hx) hκ.le using 1
    unfold τ
    ring
  · convert mul_le_mul_of_nonneg_left (phi_upper hx) hκ.le using 1
    unfold τ
    ring

/-- `Φ(0) = 1`, and `Φ(a) = e^{-(a - Ein(a))} (1 + e^γ a)` if `e^a = 1 + e^γ a`. -/
lemma slab_contacts {a : ℝ} (he : exp a = 1 + exp γ * a) :
    phi 0 = 1 ∧ phi a = exp (-(a - ein a)) * (1 + exp γ * a) := by
  constructor
  · simp [phi]
  · rw [← he, ← exp_add, neg_sub, sub_add_cancel]
    rfl

lemma rms_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (R : Ω → ℝ) (b : ℝ) (hb : 0 < b) (hp : ∀ᵐ z ∂μ, b ≤ R z)
    (hmeas : AEStronglyMeasurable R μ) (hr : Integrable (fun z => R z ^ 2) μ) :
    let m := ∫ z, R z ∂μ
    let q := ∫ z, R z ^ 2 ∂μ
    m ≤ √q ∧ √q - m ≤ (∫ z, (R z - m) ^ 2 ∂μ) / (2 * b) := by
  intro m q
  have hi : Integrable R μ := by
    refine (hr.add (integrable_const (μ := μ) (1 : ℝ))).mono_nonneg hmeas
      (hp.mono fun z h => hb.le.trans h) ?_
    filter_upwards with z
    change R z ≤ R z ^ 2 + 1
    nlinarith [sq_nonneg (R z - 1)]
  have hbm : b ≤ m := by
    simpa [m] using integral_mono_ae (integrable_const (μ := μ) b) hi hp
  have hvar : (∫ z, (R z - m) ^ 2 ∂μ) = q - m ^ 2 := by
    have he : (fun z => (R z - m) ^ 2) = fun z => R z ^ 2 - 2 * m * R z + m ^ 2 := by
      funext z
      ring
    have hf : Integrable (fun z => R z ^ 2 - 2 * m * R z) μ := hr.sub (hi.const_mul (2 * m))
    rw [he, integral_add hf (integrable_const _),
      integral_sub hr (hi.const_mul (2 * m)), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    change q - 2 * m * m + m ^ 2 = _
    ring
  have hq : m ^ 2 ≤ q := by
    rw [← sub_nonneg, ← hvar]
    exact integral_nonneg (fun _ => sq_nonneg _)
  have hm := Real.le_sqrt_of_sq_le hq
  refine ⟨hm, ?_⟩
  rw [hvar, le_div_iff₀ (by positivity : 0 < 2 * b)]
  calc
    _ ≤ (√q - m) * (√q + m) := mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hm)
    _ = q - m ^ 2 := by nlinarith [sq_sqrt ((sq_nonneg m).trans hq)]

end

end JwstCone
