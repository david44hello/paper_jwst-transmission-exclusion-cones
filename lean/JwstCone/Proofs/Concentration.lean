-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
public import JwstCone.Defs.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.NormNum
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

open ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator

theorem thm4_cone_shift_proof {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : ConvexCone ℝ E) (μ0 ε : E) (hμ0 : μ0 ∈ K) :
    Metric.infDist (μ0 + ε) (K : Set E) ≤ Metric.infDist ε (K : Set E) := by
  rw [Metric.le_infDist (show (K : Set E).Nonempty from ⟨μ0,hμ0⟩)]
  intro y hy
  exact (Metric.infDist_le_dist_of_mem (x := μ0 + ε)
    (show μ0 + y ∈ (K : Set E) from K.add_mem hμ0 hy)).trans_eq (dist_add_left μ0 ε y)

theorem thm4_lipschitz_proof {N : ℕ} [NeZero N] (R A : Matrix (Fin N) (Fin N) ℝ) (hR : R.IsHermitian)
    (hA : A * A.transpose = R) (K : Set (EuclideanSpace ℝ (Fin N))) :
    LipschitzWith (Real.toNNReal (Real.sqrt (lambdaMax hR)))
      (fun z : EuclideanSpace ℝ (Fin N) => Metric.infDist (Matrix.toEuclideanLin A z) K) := by
  have hmul : A * Aᴴ = R := by rw [Matrix.conjTranspose_eq_transpose_of_trivial, hA]
  have hps : R.PosSemidef := hmul ▸ Matrix.posSemidef_self_mul_conjTranspose A
  have hl (i : Fin N) : hR.eigenvalues i ≤ lambdaMax hR :=
    Finset.le_sup' hR.eigenvalues (Finset.mem_univ i)
  have hnorm : ‖R‖ ≤ lambdaMax hR := by
    calc
      ‖R‖ = ‖(Matrix.diagonal (RCLike.ofReal ∘ hR.eigenvalues) : Matrix (Fin N) (Fin N) ℝ)‖ := by
        calc
          _ = ‖_‖ := congrArg norm hR.spectral_theorem
          _ = _ := by
            rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
              CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul]
      _ ≤ _ := by
        rw [Matrix.l2_opNorm_diagonal]
        apply (pi_norm_le_iff_of_nonneg ((hps.eigenvalues_nonneg 0).trans (hl 0))).mpr
        intro i
        simpa [Real.norm_eq_abs, abs_of_nonneg (hps.eigenvalues_nonneg i)] using hl i
  have hop : ‖A‖ ≤ √(lambdaMax hR) := by
    apply Real.le_sqrt_of_sq_le
    have he := Matrix.l2_opNorm_conjTranspose_mul_self Aᴴ
    rw [Matrix.conjTranspose_conjTranspose, hmul, Matrix.l2_opNorm_conjTranspose] at he
    rwa [sq, ← he]
  have hlin : LipschitzWith (Real.toNNReal (√(lambdaMax hR))) (Matrix.toEuclideanLin A) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, ← map_sub, dist_eq_norm, Real.coe_toNNReal _ (sqrt_nonneg _)]
    exact (A.l2_opNorm_mulVec (x-y)).trans (mul_le_mul_of_nonneg_right hop (norm_nonneg _))
  simpa only [one_mul, Function.comp_def] using (Metric.lipschitz_infDist_pt K).comp hlin

theorem thm4_concentration_proof {N : ℕ} [NeZero N] (hBTIS : BorellTIS N)
    (R A : Matrix (Fin N) (Fin N) ℝ) (hR : R.IsHermitian) (hRpd : R.PosDef)
    (hA : A * A.transpose = R)
    (K : ConvexCone ℝ (EuclideanSpace ℝ (Fin N))) (μ0 : EuclideanSpace ℝ (Fin N)) (hμ0 : μ0 ∈ K)
    (t : ℝ) (ht : 0 ≤ t) :
    (stdGaussian (EuclideanSpace ℝ (Fin N))).real
        {z | (∫ x, Metric.infDist (Matrix.toEuclideanLin A x) (K : Set (EuclideanSpace ℝ (Fin N)))
              ∂stdGaussian (EuclideanSpace ℝ (Fin N))) + t ≤
            Metric.infDist (μ0 + Matrix.toEuclideanLin A z) (K : Set (EuclideanSpace ℝ (Fin N)))} ≤
      Real.exp (-t ^ 2 / (2 * lambdaMax hR)) := by
  have hmax : 0 < lambdaMax hR :=
    (hRpd.eigenvalues_pos 0).trans_le (Finset.le_sup' hR.eigenvalues (Finset.mem_univ 0))
  let L := Real.toNNReal (√(lambdaMax hR))
  have hL : 0 < L := Real.toNNReal_pos.mpr (Real.sqrt_pos_of_pos hmax)
  have hb := hBTIS _ L hL (thm4_lipschitz_proof R A hR hA (K : Set _)) t ht
  unfold L at hb
  rw [Real.coe_toNNReal _ (sqrt_nonneg _), Real.sq_sqrt hmax.le] at hb
  refine le_trans (measureReal_mono ?_) hb
  intro z hz
  exact le_trans hz (thm4_cone_shift_proof K μ0 _ hμ0)

theorem thm4_iid_mean_proof {N : ℕ} (K : ConvexCone ℝ (EuclideanSpace ℝ (Fin N)))
    (hK : (K : Set (EuclideanSpace ℝ (Fin N))).Nonempty) :
    ∫ z, Metric.infDist z (K : Set (EuclideanSpace ℝ (Fin N))) ∂stdGaussian (EuclideanSpace ℝ (Fin N))
      ≤ Real.sqrt N := by
  let P := stdGaussian (EuclideanSpace ℝ (Fin N))
  have h2 (i : Fin N) : MemLp (fun z : EuclideanSpace ℝ (Fin N) => z i) 2 P :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (IsGaussian.memLp_two_id (μ := P))
  have he (i : Fin N) : (∫ z, (z i) ^ 2 ∂P) = 1 := by
    have hv := variance_eval_multivariateGaussian (μ := 0)
      (Matrix.PosSemidef.one : (1 : Matrix (Fin N) (Fin N) ℝ).PosSemidef) i
    rw [multivariateGaussian_zero_one,variance_eq_sub (h2 i)] at hv
    have hm : (∫ z, z i ∂P) = 0 :=
      integral_strongDual_stdGaussian (EuclideanSpace.proj (𝕜 := ℝ) i)
    simp only [Pi.pow_apply,hm,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      sub_zero, Matrix.one_apply_eq] at hv
    exact hv
  have hs : (∫ z, ‖z‖ ^ 2 ∂P) = N := by
    simp_rw [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rw [integral_finsetSum _ (fun i _ => (h2 i).integrable_sq)]
    simp [he]
  have hm : (∫ z, ‖z‖ ∂P) ≤ √(N:ℝ) := by
    have h := variance_nonneg (fun z => ‖z‖) P
    have hn : MemLp (fun z => ‖z‖) 2 P := (IsGaussian.memLp_two_id (μ := P)).norm
    rw [variance_eq_sub hn] at h
    exact Real.le_sqrt_of_sq_le ((sub_nonneg.mp h).trans_eq hs)
  obtain ⟨x,hx⟩ := hK
  have hzero : (0 : EuclideanSpace ℝ (Fin N)) ∈ closure (K : Set _) := by
    have hlim : Tendsto (fun t : ℝ => t • x) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((show Continuous (fun t : ℝ => t • x) by fun_prop).tendsto (0:ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    apply mem_closure_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact K.smul_mem ht hx
  apply le_trans _ hm
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => Metric.infDist_nonneg)
    IsGaussian.integrable_id.norm ?_
  filter_upwards with z
  have h := Metric.infDist_le_infDist_add_dist (s := (K : Set _)) (x := z) (y := 0)
  simpa only [Metric.infDist_zero_of_mem_closure hzero, zero_add, dist_zero_right] using h

end

end JwstCone
