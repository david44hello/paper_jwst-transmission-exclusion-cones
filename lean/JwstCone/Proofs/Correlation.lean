-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
public import JwstCone.Proofs.Taylor
public import JwstCone.Defs.Basic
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

variable {N Q : ℕ}

open scoped Matrix

/- The off-diagonal decay on the two sides of a row telescopes.
The two omitted tails are nonnegative. -/
private lemma ar_row {N : ℕ} (k : Fin N) (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    ∑ j, ‖ar1 N ρ k j‖ ≤ (1 + ρ) / (1 - ρ) := by
  let g := fun j : ℕ => if j ≤ k.val then ρ ^ (k.val+1-j)
    else 1 + ρ - ρ ^ (j-k.val)
  have hd (j : Fin N) : (1-ρ) * ‖ar1 N ρ k j‖ = g (j.val+1) - g j.val := by
    simp only [ar1, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 _)]
    rcases lt_trichotomy j.val k.val with h | h | h
    · have he : ((k.val : ℤ) - (j.val : ℤ)).natAbs = k.val - j.val := by omega
      rw [he]
      unfold g
      rw [ite_eq_left (show j.val + 1 ≤ k.val by omega),ite_eq_left h.le,
        show k.val + 1 - (j.val + 1) = k.val - j.val by omega,
        show k.val + 1 - j.val = (k.val - j.val) + 1 by omega,pow_succ]
      ring
    · simp [g,h]
    · have he : ((k.val : ℤ) - (j.val : ℤ)).natAbs = j.val - k.val := by omega
      rw [he]
      unfold g
      rw [ite_eq_right (by omega : ¬j.val+1 ≤ k.val),ite_eq_right h.not_ge,
        show j.val + 1 - k.val = j.val - k.val + 1 by omega,pow_succ]
      ring
  rw [le_div_iff₀ (sub_pos.mpr h1), mul_comm, Finset.mul_sum]
  simp_rw [hd]
  rw [Fin.sum_univ_eq_sum_range (fun j => g (j+1) - g j), Finset.sum_range_sub]
  unfold g
  rw [ite_eq_right k.isLt.not_ge,ite_eq_left (Nat.zero_le _)]
  exact (sub_le_self _ (pow_nonneg h0 _)).trans (sub_le_self _ (pow_nonneg h0 _))

theorem thm4_ar1_eigenvalue_proof (N : ℕ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (μ : ℝ)
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (ar1 N ρ)) μ) : μ ≤ (1 + ρ) / (1 - ρ) := by
  obtain ⟨k,hk⟩ := eigenvalue_mem_ball hμ
  have hd : ar1 N ρ k k = 1 := by simp [ar1]
  rw [Metric.mem_closedBall, Real.dist_eq, hd] at hk
  have hr := ar_row k ρ hρ0 hρ1
  rw [← Finset.add_sum_erase _ (fun j => ‖ar1 N ρ k j‖) (Finset.mem_univ k), hd, norm_one] at hr
  linarith [le_abs_self (μ-1)]

theorem thm4_ar1_proof (N : ℕ) [NeZero N] (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hR : (ar1 N ρ).IsHermitian) :
    Real.sqrt (lambdaMax hR) ≤ Real.sqrt ((1 + ρ) / (1 - ρ)) := by
  apply Real.sqrt_le_sqrt
  unfold lambdaMax
  apply Finset.sup'_le
  intro i _
  apply thm4_ar1_eigenvalue_proof N ρ hρ0 hρ1
  rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin']
  exact hR.eigenvalues_mem_spectrum_real i

theorem thm4_numbers_proof :
    -(5 : ℝ) ^ 2 / (2 * 1) = -12.5 ∧
      (3.725e-6 : ℝ) ≤ Real.exp (-12.5) ∧ Real.exp (-12.5) < 3.735e-6 ∧
      (1 + (0.25 : ℝ)) / (1 - 0.25) = 5 / 3 ∧
      (1.2905 : ℝ) ≤ Real.sqrt (5 / 3) ∧ Real.sqrt (5 / 3) < 1.2915 ∧
      (15.675 : ℝ) ≤ Real.sqrt 114 + 5 ∧ Real.sqrt 114 + 5 < 15.685 ∧
      (17.125 : ℝ) ≤ Real.sqrt 114 + 5 * Real.sqrt (5 / 3) ∧
        Real.sqrt 114 + 5 * Real.sqrt (5 / 3) < 17.135 := by
  have he : exp (-12.5) = exp (-0.5) ^ 25 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hl : (0.6065306 : ℝ) ≤ exp (-0.5) :=
    le_trans (by norm_num [expPoly, Nat.factorial]) (expPoly_odd 4 _ (by norm_num))
  have hu : exp (-0.5) ≤ (0.6065307 : ℝ) :=
    le_trans (expPoly_even 4 _ (by norm_num)) (by norm_num [expPoly,Nat.factorial])
  have h₁ : (1.29099 : ℝ) ≤ √(5/3) := le_sqrt_of_sq_le (by norm_num)
  have h₂ : √(5/3) < (1.29100 : ℝ) := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have h₃ : (10.677 : ℝ) ≤ √114 := le_sqrt_of_sq_le (by norm_num)
  have h₄ : √114 < (10.678 : ℝ) := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [he]
  refine ⟨by norm_num, ?_, ?_, by norm_num, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩
  · exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hl 25)
  · exact lt_of_le_of_lt (pow_le_pow_left₀ (exp_pos _).le hu 25) (by norm_num)

end

end JwstCone
