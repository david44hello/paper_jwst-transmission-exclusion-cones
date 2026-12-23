/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
-- Taken from https://github.com/TauCetiProject/TauCeti, commit 8da081f38942c3b2b4930ac863f772106d6ef9d8,
-- file TauCeti/Analysis/ODE/ScalarComparison.lean. Shortened to the declarations needed here, and adapted to Lean 4.35.0.
module

public import Mathlib

/-! # Scalar differential inequalities on intervals -/

public section

open Filter Set MeasureTheory
open scoped intervalIntegral Topology

namespace TauCeti

/-- **Comparison lemma for a quotient with a singular left endpoint.** Let `f > 0` and `G` be
differentiable on `(a, b)`, let `g` be continuous on `[a, b)`, and let `G / f → 0` at `a⁺`. If
`f G' - f' G ≤ f² g` on `(a, b)`, then `G x ≤ f x * ∫ y in a..x, g y` for every `x ∈ (a, b)`.
Neither `f` nor `G` needs to be defined at `a`. With `a = 0` and `G` a logarithmic moment
generating function, this solves the differential inequalities of Herbst's argument.

See Boucheron, Lugosi and Massart, *Concentration Inequalities*, Lemma 6.25 (p. 196), which
asks for more smoothness. -/
theorem le_mul_integral_of_differential_ineq {a b : ℝ} {f G g : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (Ioo a b)) (hfpos : ∀ x ∈ Ioo a b, 0 < f x)
    (hG : DifferentiableOn ℝ G (Ioo a b)) (hg : ContinuousOn g (Ico a b))
    (hlim : Tendsto (fun x ↦ G x / f x) (𝓝[>] a) (𝓝 0))
    (hineq : ∀ x ∈ Ioo a b, f x * deriv G x - deriv f x * G x ≤ f x ^ 2 * g x) :
    ∀ x ∈ Ioo a b, G x ≤ f x * ∫ y in a..x, g y := by
  intro x hx
  -- `ρ = G / f - ∫ g` is antitone on `(a, b)`, and tends to `0` at `a⁺`.
  set ρ : ℝ → ℝ := fun y ↦ G y / f y - ∫ z in a..y, g z with hρ
  have hgInt (y : ℝ) (hy : y ∈ Ioo a b) : IntervalIntegrable g volume a y := by
    refine (hg.mono ?_).intervalIntegrable
    simpa only [uIcc_of_le hy.1.le] using Icc_subset_Ico_right hy.2
  have hderiv (y : ℝ) (hy : y ∈ Ioo a b) :
      HasDerivAt ρ ((deriv G y * f y - G y * deriv f y) / f y ^ 2 - g y) y := by
    have hy' : Ioo a b ∈ 𝓝 y := isOpen_Ioo.mem_nhds hy
    refine ((hG.differentiableAt hy').hasDerivAt.div (hf.differentiableAt hy').hasDerivAt
      (hfpos y hy).ne').sub (intervalIntegral.integral_hasDerivAt_right (hgInt y hy) ?_ ?_)
    · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hg.mono Ioo_subset_Ico_self) y hy
    · exact hg.continuousAt (mem_of_superset hy' Ioo_subset_Ico_self)
  have hanti : AntitoneOn ρ (Ioo a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo a b)
      (fun y hy ↦ (hderiv y hy).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hderiv y (by simpa only [interior_Ioo] using hy)).differentiableAt
        |>.differentiableWithinAt) fun y hy ↦ ?_
    rw [interior_Ioo] at hy
    rw [(hderiv y hy).deriv, sub_nonpos, div_le_iff₀ (pow_pos (hfpos y hy) 2)]
    linarith [hineq y hy]
  have hprim : Tendsto (fun y ↦ ∫ z in a..y, g z) (𝓝[>] a) (𝓝 0) := by
    have hcont := intervalIntegral.continuousOn_primitive_interval' (hgInt x hx) left_mem_uIcc
    rw [uIcc_of_le hx.1.le] at hcont
    have := ((hcont a (left_mem_Icc.2 hx.1.le)).mono Ioo_subset_Icc_self).tendsto
    rwa [nhdsWithin_Ioo_eq_nhdsGT hx.1, intervalIntegral.integral_same] at this
  have hρlim : Tendsto ρ (𝓝[>] a) (𝓝 0) := by
    simpa only [sub_zero] using hlim.sub hprim
  have hρx : ρ x ≤ 0 := by
    refine ge_of_tendsto hρlim ?_
    filter_upwards [Ioo_mem_nhdsGT hx.1] with y hy
    exact hanti ⟨hy.1, hy.2.trans hx.2⟩ hx hy.2.le
  rw [hρ, sub_nonpos, div_le_iff₀ (hfpos x hx), mul_comm] at hρx
  exact hρx

end TauCeti
