/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from https://github.com/TauCetiProject/TauCeti, commit 8da081f38942c3b2b4930ac863f772106d6ef9d8,
-- file TauCeti/MeasureTheory/Integral/Bochner/Basic.lean. Shortened to the declarations needed here, and adapted to Lean 4.35.0.
module

public import Mathlib

/-! # Additional lemmas for the Bochner integral -/

public section

open MeasureTheory Filter

open scoped ENNReal NNReal Function Topology

namespace TauCeti

/-- A family bounded in norm almost everywhere by a common real function, with uniformly bounded
`L¹` deviations from given centers, has uniformly bounded centers under any nonzero measure.
Only the norms of the deviations need to be integrable, and no measurability or integrability of
the envelope is required. -/
theorem exists_forall_norm_le_of_integral_norm_sub_le {ι Ω E : Type*}
    [MeasurableSpace Ω] [SeminormedAddGroup E] {μ : Measure Ω} (hμ : μ ≠ 0)
    {f : Ω → ℝ} {g : ι → Ω → E} {m : ι → E} {D : ℝ}
    (hgf : ∀ n, ∀ᵐ x ∂μ, ‖g n x‖ ≤ f x)
    (hint : ∀ n, Integrable (fun x ↦ ‖g n x - m n‖) μ)
    (hD : ∀ n, ∫ x, ‖g n x - m n‖ ∂μ ≤ D) : ∃ B, ∀ n, ‖m n‖ ≤ B := by
  -- Some sublevel set of the envelope has positive outer measure.
  obtain ⟨N, hN⟩ : ∃ N : ℕ, μ {x | f x ≤ N} ≠ 0 := by
    by_contra! H
    have hU : (⋃ N : ℕ, {x | f x ≤ N}) = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 (exists_nat_ge (f x))
    exact hμ (Measure.measure_univ_eq_zero.1 (by simpa [hU] using measure_iUnion_null_iff.2 H))
  -- Truncating the mass, rather than the measure, also handles infinite measures.
  let p := min (μ {x | f x ≤ N}) 1
  have hp0 : p ≠ 0 := ne_of_gt (lt_min (pos_iff_ne_zero.2 hN) zero_lt_one)
  have hp_top : p ≠ ∞ := ne_of_lt ((min_le_right _ _).trans_lt ENNReal.one_lt_top)
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  refine ⟨N + D / p.toReal, fun n ↦ ?_⟩
  have hD0 : 0 ≤ D := (integral_nonneg fun x ↦ norm_nonneg (g n x - m n)).trans (hD n)
  by_cases hm : ‖m n‖ ≤ N
  · exact hm.trans (le_add_of_nonneg_right (div_nonneg hD0 hp.le))
  have ht : 0 < ‖m n‖ - N := by linarith
  -- Markov's inequality does not require the envelope's sublevel set to be measurable.
  have hle : p ≤ μ {x | ‖m n‖ - N ≤ ‖g n x - m n‖} := by
    refine (min_le_left _ _).trans (measure_mono_ae ?_)
    filter_upwards [hgf n] with x hx hxf
    have : f x ≤ N := hxf
    have hnorm := norm_le_norm_add_norm_sub (g n x) (m n)
    linarith
  have hfin : μ {x | ‖m n‖ - N ≤ ‖g n x - m n‖} ≠ ∞ := by
    simpa only [Real.norm_of_nonneg (norm_nonneg _)] using
      ((hint n).measure_norm_ge_lt_top ht).ne
  have hpμ : p.toReal ≤ μ.real {x | ‖m n‖ - N ≤ ‖g n x - m n‖} := by
    rw [measureReal_def]
    exact ENNReal.toReal_mono hfin hle
  have hreal : (‖m n‖ - N) * p.toReal ≤ D :=
    (mul_le_mul_of_nonneg_left hpμ ht.le).trans <|
      (mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
        (hint n) (‖m n‖ - N)).trans (hD n)
  have : ‖m n‖ - N ≤ D / p.toReal := (le_div_iff₀ hp).2 hreal
  linarith

end TauCeti

