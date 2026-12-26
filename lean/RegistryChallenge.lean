-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.NumberTheory.Harmonic.GammaDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.LinearAlgebra.Matrix.Gershgorin
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Geometry.Convex.Cone.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# Definitions for the theorems of *Starspots Alone Cannot Explain Two JWST Spectra of WASP-39b*

The named objects that the statements use.

* `ein τ = ∫₀^τ (1 - e^{-u})/u du`, the entire exponential integral `Ein` of display (7).
* `expIntE1 τ = ∫_τ^∞ e^{-u}/u du`, the exponential integral `E₁`.
* `phi τ = e^{Ein(τ)}`, the cloud-lifted function `Φ` of Theorem 3A(2).
* `einSlope u = (1 - e^{-u})/u` (with the value `1` at `u = 0`, its limit) and
  `phiSlope u = Φ(u)·einSlope u`, the slope `Φ'(u)` of Theorem 3A(2).
* `kneeGap τ = ln(1 + e^{γ} τ) - Ein(τ)`, the function `g` of Theorem 3A(1).
* `IsKneeRoot τ`: `τ > 0` and `e^{τ} = 1 + e^{γ} τ`, the equation of Theorem 3A(1).
* `flux I μ i = (I μ)_i`; `IsContainment`: display (1); `depthModel`: display (2);
  `fluxBar`, `SlackFeasible`, `sStar`, `tStarTLSE`: the slack LP of Theorem 1 and its tolerance;
  `SlackDualFeasible`, `slackDualObjective`: the dual of that LP; `LPStrongDuality`: the statement of
  the linear-programming duality theorem.
* `logOpacityRadius`: display (4), taking arbitrary real parameters `h`, `r0`, matrix `K`, and
  vector `c`. In `thm2A_gauge`, `h > 0` and positive weighted sums `(K c)_i > 0` are premises; in
  `thm2B_lifting`, `h > 0` is the premise, nonnegative masked coefficients appear on both
  existential sides, and positive weighted sums occur inside the radius-fit side and follow in
  reverse from positive bounded multipliers and the lifted equalities (`K` is unrestricted real).
* `opticalScaleHeight τ z = (-(d/dz) ln τ(z))⁻¹`, the scale height `H_τ` of Theorem 3B(1).
* `eqMatHi`, `eqMatLo`: the equilibrated matrices of display (14).
* `ar1 N ρ`: the Toeplitz matrix formula `R_{ij} = ρ^{|i-j|}` for arbitrary real `ρ` (an AR(1)
  correlation matrix on `|ρ| ≤ 1`; the eigenvalue theorems impose `0 ≤ ρ < 1`); `lambdaMax`: its
  largest eigenvalue (for any real symmetric matrix).
-/

@[expose] public section

namespace JwstCone

open Real MeasureTheory ProbabilityTheory
open scoped Matrix

/-! ## Theorem 3: the exponential integral, the knee and the lifted function -/

/-- Display (7): `Ein(τ) = ∫₀^τ (1 - e^{-u})/u du`. -/
noncomputable def ein (τ : ℝ) : ℝ := ∫ u in (0 : ℝ)..τ, (1 - Real.exp (-u)) / u

/-- The exponential integral `E₁(τ) = ∫_τ^∞ e^{-u}/u du`. -/
noncomputable def expIntE1 (τ : ℝ) : ℝ := ∫ u in Set.Ioi τ, Real.exp (-u) / u

/-- Theorem 3A(2): `Φ(τ) = e^{Ein(τ)}`. -/
noncomputable def phi (τ : ℝ) : ℝ := Real.exp (ein τ)

/-- `(1 - e^{-u})/u`, with the value `1` (its limit) at `u = 0`. -/
noncomputable def einSlope (u : ℝ) : ℝ := if u = 0 then 1 else (1 - Real.exp (-u)) / u

/-- Theorem 3A(2): the slope `Φ'(u) = Φ(u)(1 - e^{-u})/u` (value `1` at `u = 0`). -/
noncomputable def phiSlope (u : ℝ) : ℝ := phi u * einSlope u

/-- Theorem 3A(1): `g(τ) = ln(1 + e^{γ} τ) - Ein(τ)`. -/
noncomputable def kneeGap (τ : ℝ) : ℝ :=
  Real.log (1 + Real.exp Real.eulerMascheroniConstant * τ) - ein τ

/-- Theorem 3A(1): `τ` is a positive root of `e^{τ} = 1 + e^{γ} τ`. -/
def IsKneeRoot (τ : ℝ) : Prop :=
  0 < τ ∧ Real.exp τ = 1 + Real.exp Real.eulerMascheroniConstant * τ

/-- Theorem 3B(1): the optical-depth decay scale height `H_τ(z) = (-(∂/∂z) ln τ(z))⁻¹`. -/
noncomputable def opticalScaleHeight (τ : ℝ → ℝ) (z : ℝ) : ℝ :=
  (-(deriv (fun x => Real.log (τ x)) z))⁻¹

/-! ## Theorem 1: the linear program for starspot mixtures -/

variable {N Q : ℕ}

/-- `(I μ)_i = ∑_q I_{iq} μ_q`. -/
def flux (I : Fin N → Fin Q → ℝ) (μ : Fin Q → ℝ) (i : Fin N) : ℝ := ∑ q, I i q * μ q

/-- Display (1): `μ_occ, μ_unocc ≥ 0`, `1ᵀ(μ_occ + μ_unocc) = 1`, `D₀^min ≤ 1ᵀ μ_occ ≤ D₀^max`. -/
def IsContainment (D0min D0max : ℝ) (μocc μunocc : Fin Q → ℝ) : Prop :=
  (∀ q, 0 ≤ μocc q) ∧ (∀ q, 0 ≤ μunocc q) ∧ (∑ q, (μocc q + μunocc q) = 1) ∧
    D0min ≤ ∑ q, μocc q ∧ ∑ q, μocc q ≤ D0max

/-- Display (2): `D_model(λ_i) = (I μ_occ)_i / (I (μ_occ + μ_unocc))_i`. -/
noncomputable def depthModel (I : Fin N → Fin Q → ℝ) (μocc μunocc : Fin Q → ℝ) (i : Fin N) : ℝ :=
  flux I μocc i / flux I (μocc + μunocc) i

/-- Theorem 1: `F̄_i = (1/Q) ∑_q I_{iq}`. -/
noncomputable def fluxBar (I : Fin N → Fin Q → ℝ) (i : Fin N) : ℝ := (∑ q, I i q) / Q

/-- Theorem 1: the constraints of the normalized slack LP at tolerance `t`, with slack `s`. -/
def SlackFeasible (I : Fin N → Fin Q → ℝ) (Dobs σ : Fin N → ℝ) (D0min D0max t : ℝ)
    (μocc μunocc : Fin Q → ℝ) (s : ℝ) : Prop :=
  IsContainment D0min D0max μocc μunocc ∧ 0 ≤ s ∧
    ∀ i, |(Dobs i - 1) * flux I μocc i + Dobs i * flux I μunocc i| ≤
      t * σ i * flux I (μocc + μunocc) i + s * fluxBar I i

/-- Theorem 1: the optimal value `s*(t)` of the normalized slack LP. -/
noncomputable def sStar (I : Fin N → Fin Q → ℝ) (Dobs σ : Fin N → ℝ) (D0min D0max t : ℝ) : ℝ :=
  sInf {s | ∃ μocc μunocc : Fin Q → ℝ, SlackFeasible I Dobs σ D0min D0max t μocc μunocc s}

/-- Theorem 1(2): `t*_TLSE = inf {t ≥ 0 : s*(t) = 0}`. -/
noncomputable def tStarTLSE (I : Fin N → Fin Q → ℝ) (Dobs σ : Fin N → ℝ) (D0min D0max : ℝ) : ℝ :=
  sInf {t | 0 ≤ t ∧ sStar I Dobs σ D0min D0max t = 0}

/-- The dual of Theorem 1's slack LP: multipliers `y⁺, y⁻ ≥ 0` of the `2N` spectral rows,
`y_hi, y_lo ≥ 0` of the two area rows, and a free multiplier `w` of the normalization row; one
inequality per primal column (`μ_occ`, `μ_unocc`, `s`). -/
def SlackDualFeasible (I : Fin N → Fin Q → ℝ) (Dobs σ : Fin N → ℝ) (t : ℝ)
    (yp ym : Fin N → ℝ) (yhi ylo w : ℝ) : Prop :=
  (∀ i, 0 ≤ yp i) ∧ (∀ i, 0 ≤ ym i) ∧ 0 ≤ yhi ∧ 0 ≤ ylo ∧
    (∀ q, 0 ≤ (∑ i, (yp i * (Dobs i - 1 - t * σ i) - ym i * (Dobs i - 1 + t * σ i)) * I i q)
        + yhi - ylo - w) ∧
    (∀ q, 0 ≤ (∑ i, (yp i * (Dobs i - t * σ i) - ym i * (Dobs i + t * σ i)) * I i q) - w) ∧
    ∑ i, (yp i + ym i) * fluxBar I i ≤ 1

/-- The objective of the dual of Theorem 1's slack LP. -/
def slackDualObjective (D0min D0max yhi ylo w : ℝ) : ℝ := w - yhi * D0max + ylo * D0min

/-- The linear-programming duality theorem, for `min c·x` subject to `A x ≤ b`, `x ≥ 0`: a feasible
program whose objective is bounded below attains its minimum, and this minimum equals `-(b·y)` for
some `y ≥ 0` with `Aᵀ y + c ≥ 0` (a feasible point of the dual). -/
def LPStrongDuality : Prop :=
  ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ),
    (∃ x : Fin n → ℝ, 0 ≤ x ∧ A *ᵥ x ≤ b) →
    BddBelow {v | ∃ x : Fin n → ℝ, 0 ≤ x ∧ A *ᵥ x ≤ b ∧ v = c ⬝ᵥ x} →
    ∃ y : Fin m → ℝ, 0 ≤ y ∧ 0 ≤ Aᵀ *ᵥ y + c ∧
      IsLeast {v | ∃ x : Fin n → ℝ, 0 ≤ x ∧ A *ᵥ x ≤ b ∧ v = c ⬝ᵥ x} (-(b ⬝ᵥ y))

/-! ## Theorem 2: the log-opacity model -/

/-- Display (4): `r(λ_i) = r₀ + h ln(∑_j K_{ij} c_j)` for arbitrary real parameters `h`, `r0`,
matrix `K`, and vector `c` (the paper interprets `K` as combining nonnegative molecular, Mie, and
deck columns at positive scale `h > 0`). -/
noncomputable def logOpacityRadius (h r0 : ℝ) (K : Fin N → Fin Q → ℝ) (c : Fin Q → ℝ) (i : Fin N) :
    ℝ :=
  r0 + h * Real.log (∑ j, K i j * c j)

/-! ## Theorem 3C: the equilibrated matrices -/

/-- Display (14): `M̃^hi_{ij} = exp(ln K_{ij} - e_i^+ - s_j)`, and `0` where `K_{ij} = 0`. -/
noncomputable def eqMatHi (K : Fin N → Fin Q → ℝ) (eplus : Fin N → ℝ) (s : Fin Q → ℝ)
    (i : Fin N) (j : Fin Q) : ℝ :=
  if K i j = 0 then 0 else Real.exp (Real.log (K i j) - eplus i - s j)

/-- Display (14): `M̃^lo_{ij} = exp(ln K_{ij} - r_i^lo - s_j)`, and `0` where `K_{ij} = 0`. -/
noncomputable def eqMatLo (K : Fin N → Fin Q → ℝ) (rlo : Fin N → ℝ) (s : Fin Q → ℝ)
    (i : Fin N) (j : Fin Q) : ℝ :=
  if K i j = 0 then 0 else Real.exp (Real.log (K i j) - rlo i - s j)

/-! ## Theorem 4: correlated Gaussian noise -/

/-- The Toeplitz matrix formula `R_{ij} = ρ^{|i-j|}` for arbitrary real `ρ` (giving the AR(1)
correlation matrix on `|ρ| ≤ 1`; the compared eigenvalue theorems require `0 ≤ ρ < 1`). -/
def ar1 (N : ℕ) (ρ : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => ρ ^ Int.natAbs ((i : ℤ) - (j : ℤ))

/-- `λ_max(R)`, the largest eigenvalue of a real symmetric matrix `R` (of positive size). -/
noncomputable def lambdaMax {N : ℕ} [NeZero N] {R : Matrix (Fin N) (Fin N) ℝ}
    (hR : R.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty hR.eigenvalues

/-!
# The numbers printed in Appendix F for WASP-39b

These definitions copy the numbers that the paper prints in Appendix F and in the five-bin table of
Section 6.1. The five bins are `2.832`, `3.640`, `4.275`, `4.335` and `5.108` micrometers. The
detector NRS1 records the first two, and NRS2 records the last three.

* `wasp39bTable q i`: the printed brightness of spectrum `q` in bin `i`, times `10^4`.
* `wasp39bBrightness i q`: the same brightness as a real number.
* `wasp39bDepth i`, `wasp39bError i`: the printed depth and its error bar (ppm times `10^(-6)`).

Lean does not check how these numbers were obtained from the JWST data and from the stellar models.
-/

/-- Appendix F, table of `87` spectra in five bins: the printed brightness times `10^4`. The rows
follow the paper, first its left half and then its right half. A label with two numbers is a Kurucz
spectrum (temperature in K, position `μ`). The labels `a` and `b` are SPHINX spectra (`a`: `log g = 5.0`
and solar composition, `b`: `log g = 4.5` and metallicity `+0.25`). -/
def wasp39bTable : Fin 87 → Fin 5 → ℕ := ![
  ![ 5128,  5619,  5854,  5655,  5699], -- 3500, 1.0
  ![ 5024,  5519,  5754,  5551,  5595], -- 3500, 0.8
  ![ 4899,  5401,  5638,  5421,  5468], -- 3500, 0.6
  ![ 4731,  5241,  5481,  5245,  5298], -- 3500, 0.4
  ![ 4461,  4984,  5231,  4965,  5035], -- 3500, 0.2
  ![ 5854,  6253,  6429,  6213,  6210], -- 3750, 1.0
  ![ 5702,  6112,  6298,  6081,  6087], -- 3750, 0.8
  ![ 5521,  5949,  6144,  5920,  5937], -- 3750, 0.6
  ![ 5284,  5736,  5942,  5706,  5742], -- 3750, 0.4
  ![ 4921,  5405,  5630,  5380,  5455], -- 3750, 0.2
  ![ 6706,  6945,  7024,  6760,  6664], -- 4000, 1.0
  ![ 6471,  6739,  6839,  6582,  6507], -- 4000, 0.8
  ![ 6197,  6506,  6629,  6369,  6325], -- 4000, 0.6
  ![ 5850,  6208,  6360,  6100,  6096], -- 4000, 0.4
  ![ 5347,  5776,  5966,  5712,  5774], -- 4000, 0.2
  ![ 7464,  7579,  7580,  7289,  7119], -- 4250, 1.0
  ![ 7171,  7325,  7349,  7070,  6934], -- 4250, 0.8
  ![ 6826,  7031,  7087,  6812,  6718], -- 4250, 0.6
  ![ 6386,  6660,  6758,  6493,  6457], -- 4250, 0.4
  ![ 5757,  6132,  6294,  6051,  6106], -- 4250, 0.2
  ![ 8029,  8093,  8065,  7804,  7627], -- 4500, 1.0
  ![ 7718,  7819,  7818,  7568,  7428], -- 4500, 0.8
  ![ 7346,  7500,  7535,  7292,  7199], -- 4500, 0.6
  ![ 6868,  7099,  7185,  6952,  6921], -- 4500, 0.4
  ![ 6189,  6541,  6699,  6492,  6550], -- 4500, 0.2
  ![ 8526,  8569,  8540,  8332,  8182], -- 4750, 1.0
  ![ 8207,  8287,  8286,  8090,  7975], -- 4750, 0.8
  ![ 7831,  7963,  7998,  7809,  7739], -- 4750, 0.6
  ![ 7340,  7556,  7642,  7463,  7452], -- 4750, 0.4
  ![ 6647,  6993,  7154,  6996,  7068], -- 4750, 0.2
  ![ 9015,  9043,  9017,  8869,  8756], -- 5000, 1.0
  ![ 8697,  8757,  8764,  8624,  8542], -- 5000, 0.8
  ![ 8308,  8431,  8473,  8337,  8296], -- 5000, 0.6
  ![ 7816,  8020,  8113,  7986,  8002], -- 5000, 0.4
  ![ 7112,  7453,  7622,  7512,  7604], -- 5000, 0.2
  ![ 9512,  9525,  9510,  9428,  9362], -- 5250, 1.0
  ![ 9189,  9241,  9252,  9181,  9141], -- 5250, 0.8
  ![ 8805,  8910,  8957,  8888,  8883], -- 5250, 0.6
  ![ 8308,  8496,  8594,  8530,  8576], -- 5250, 0.4
  ![ 7595,  7926,  8100,  8048,  8163], -- 5250, 0.2
  ![10000, 10000, 10000, 10000, 10000], -- 5500, 1.0
  ![ 9678,  9716,  9741,  9745,  9771], -- 5500, 0.8
  ![ 9298,  9386,  9443,  9449,  9504], -- 5500, 0.6
  ![ 8798,  8968,  9074,  9084,  9184], -- 5500, 0.4
  ![ 8080,  8394,  8579,  8594,  8755], -- 5500, 0.2
  ![10497, 10471, 10492, 10570, 10645], -- 5750, 1.0
  ![10179, 10187, 10229, 10309, 10407], -- 5750, 0.8
  ![ 9798,  9857,  9928, 10008, 10134], -- 5750, 0.6
  ![ 9301,  9437,  9555,  9638,  9805], -- 5750, 0.4
  ![ 8575,  8861,  9055,  9140,  9363], -- 5750, 0.2
  ![10982, 10952, 10996, 11154, 11278], -- 6000, 1.0
  ![10663, 10669, 10728, 10884, 11037], -- 6000, 0.8
  ![10290, 10340, 10424, 10578, 10762], -- 6000, 0.6
  ![ 9793,  9919, 10045, 10196, 10426], -- 6000, 0.4
  ![ 9065,  9335,  9539,  9689,  9976], -- 6000, 0.2
  ![11466, 11432, 11494, 11729, 11879], -- 6250, 1.0
  ![11156, 11153, 11227, 11460, 11634], -- 6250, 0.8
  ![10788, 10825, 10922, 11149, 11356], -- 6250, 0.6
  ![10298, 10403, 10540, 10760, 11017], -- 6250, 0.4
  ![ 9565,  9813, 10028, 10241, 10565], -- 6250, 0.2
  ![11943, 11912, 11989, 12283, 12444], -- 6500, 1.0
  ![11630, 11638, 11725, 12014, 12203], -- 6500, 0.8
  ![11265, 11313, 11418, 11700, 11923], -- 6500, 0.6
  ![10780, 10888, 11031, 11304, 11579], -- 6500, 0.4
  ![10047, 10289, 10512, 10776, 11127], -- 6500, 0.2
  ![ 2283,  3645,  3984,  3917,  3882], -- 3000 a
  ![ 2477,  3784,  4138,  4084,  4066], -- 3100 a
  ![ 2740,  4038,  4407,  4359,  4354], -- 3200 a
  ![ 3142,  4496,  4891,  4843,  4843], -- 3300 a
  ![ 3543,  4970,  5392,  5342,  5346], -- 3400 a
  ![ 3767,  5189,  5613,  5562,  5569], -- 3500 a
  ![ 4338,  5848,  6301,  6244,  6264], -- 3600 a
  ![ 4625,  6071,  6508,  6446,  6482], -- 3700 a
  ![ 4873,  6219,  6627,  6563,  6614], -- 3800 a
  ![ 5798,  7213,  7659,  7599,  7700], -- 3900 a
  ![ 6380,  7756,  8202,  8145,  8290], -- 4000 a
  ![ 2330,  3698,  4058,  4074,  4107], -- 3000 b
  ![ 2575,  4010,  4399,  4415,  4447], -- 3100 b
  ![ 2747,  4206,  4608,  4621,  4649], -- 3200 b
  ![ 3112,  4695,  5133,  5140,  5162], -- 3300 b
  ![ 3457,  5129,  5587,  5584,  5594], -- 3400 b
  ![ 3871,  5614,  6082,  6076,  6069], -- 3500 b
  ![ 4383,  6198,  6677,  6669,  6665], -- 3600 b
  ![ 4927,  6765,  7241,  7223,  7226], -- 3700 b
  ![ 5443,  7175,  7610,  7585,  7599], -- 3800 b
  ![ 6136,  7802,  8228,  8202,  8270], -- 3900 b
  ![ 6666,  8152,  8537,  8490,  8648]  -- 4000 b
  ]

/-- Appendix F: the printed brightness `I_{iq}` of spectrum `q` in bin `i`. -/
noncomputable def wasp39bBrightness (i : Fin 5) (q : Fin 87) : ℝ := wasp39bTable q i / 10 ^ 4

/-- Section 6.1: the five printed depths, `22330`, `21048`, `22545`, `22739` and `21074` ppm. -/
noncomputable def wasp39bDepth : Fin 5 → ℝ :=
  ![22330 / 10 ^ 6, 21048 / 10 ^ 6, 22545 / 10 ^ 6, 22739 / 10 ^ 6, 21074 / 10 ^ 6]

/-- Section 6.1: the five printed error bars, `96`, `83`, `113`, `126` and `171` ppm. -/
noncomputable def wasp39bError : Fin 5 → ℝ :=
  ![96 / 10 ^ 6, 83 / 10 ^ 6, 113 / 10 ^ 6, 126 / 10 ^ 6, 171 / 10 ^ 6]

/-!
# The 51 compared statements of *Starspots Alone Cannot Explain Two JWST Spectra of WASP-39b* (fourth edition)

This file imports only Mathlib. It repeats the definitions of `lean/JwstCone/Defs/` and leaves the proofs
open. `lake comparator` checks that the library in `lean/` proves exactly these statements. No statement takes a
result from outside as a hypothesis, and no axioms are added. The proof of display (15) in Theorem 4 uses
Gaussian concentration, which the library proves with files from PaperLib and Tau Ceti
(`JwstCone/External/`).

The certificate of Appendix F concerns the printed values for the averaged G395H spectrum, including rounding.
Lean does not check how these numbers were obtained from the JWST data and the stellar models. The
following is also outside Lean: the bound of `6.1` error bars without shifts, the conditions on the
share of cool material, the second transit, WASP-107b, the remark in Appendix F on a common shift of all five
depths, both Carter et al. spectra, all other certificates, fits and simulations.
-/

open Filter
open scoped Topology

/-! ## Theorem 1 -/

/-- Display (1): pointwise containment `0 ≤ μ_occ ≤ μ_out` with `1ᵀ μ_out = 1` and the area bounds
is the same as display (1) for `(μ_occ, μ_unocc)` with `μ_unocc = μ_out - μ_occ`. -/
theorem eq1_containment_iff (D0min D0max : ℝ) (μocc μout : Fin Q → ℝ) :
    ((∀ q, 0 ≤ μocc q ∧ μocc q ≤ μout q) ∧ ∑ q, μout q = 1 ∧
        D0min ≤ ∑ q, μocc q ∧ ∑ q, μocc q ≤ D0max) ↔
      IsContainment D0min D0max μocc (μout - μocc) := by
  sorry

/-- The one-bin example after display (1), with one dim and one bright type, `I = (1, 4)`. The planet hides
`10%` of the disk, all of it bright, and the remaining `90%` is all dim. The depth is `0.4/(0.9 + 0.4) = 4/13`.
If both intensities are first normalized to one, `I = (1, 1)`, the same configuration gives `0.10`. -/
theorem eq1_brightness_example :
    depthModel (![![1, 4]] : Fin 1 → Fin 2 → ℝ) ![0, 1 / 10] ![9 / 10, 0] 0 = 4 / 13 ∧
      depthModel (![![1, 1]] : Fin 1 → Fin 2 → ℝ) ![0, 1 / 10] ![9 / 10, 0] 0 = 1 / 10 := by
  sorry

/-- Displays (3a)–(3b) (Charnes–Cooper): for strictly positive intensities `I > 0` and a
configuration satisfying display (1), the tolerance `|D_obs,i - D_model,i| ≤ t σ_i` is equivalent to
the pair of linear inequalities (3a), (3b). -/
theorem thm1_charnes_cooper (I : Fin N → Fin Q → ℝ) (Dobs σ : Fin N → ℝ) (D0min D0max t : ℝ)
    (μocc μunocc : Fin Q → ℝ) (hI : ∀ i q, 0 < I i q)
    (hμ : IsContainment D0min D0max μocc μunocc) (i : Fin N) :
    |Dobs i - depthModel I μocc μunocc i| ≤ t * σ i ↔
      ((Dobs i - 1 - t * σ i) * flux I μocc i + (Dobs i - t * σ i) * flux I μunocc i ≤ 0 ∧
        -(Dobs i - 1 + t * σ i) * flux I μocc i - (Dobs i + t * σ i) * flux I μunocc i ≤ 0) := by
  sorry

/-- Remark on squared residuals: with `N = 1`, `I = (1, 2)`, `μ_occ = (1/2, 0)`,
`μ_unocc = ((1-x)/2, x/2)` and `D_obs = 1`, the model depth is `1/(2+x)`, the squared residual
`(1 - 1/(2+x))²` has second derivative `(-2-4x)/(2+x)⁴ < 0` on `[0, 1]`, and it is not convex there. -/
theorem remark_L2_nonconvex :
    (∀ x ∈ Set.Icc (0 : ℝ) 1,
        depthModel (![![1, 2]] : Fin 1 → Fin 2 → ℝ) ![1 / 2, 0] ![(1 - x) / 2, x / 2] 0 = 1 / (2 + x)) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (deriv fun y : ℝ => (1 - 1 / (2 + y)) ^ 2) ((-2 - 4 * x) / (2 + x) ^ 4) x ∧
          (-2 - 4 * x) / (2 + x) ^ 4 < 0) ∧
      ¬ ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun x : ℝ => (1 - 1 / (2 + x)) ^ 2) := by
  sorry

/-- Theorem 1(1): for `Q > 0`, positive `I` and `σ`, `0 < D₀^min ≤ D₀^max < 1`, and `t ≥ 0`, the
slack LP is feasible, its slack is bounded below by `0`, and its minimum `s*(t)` is attained. -/
theorem thm1_feasible (I : Fin N → Fin Q → ℝ) (Dobs σ : Fin N → ℝ) (D0min D0max t : ℝ)
    (hQ : 0 < Q) (hI : ∀ i q, 0 < I i q) (hσ : ∀ i, 0 < σ i) (h0 : 0 < D0min)
    (h01 : D0min ≤ D0max) (h1 : D0max < 1) (ht : 0 ≤ t) :
    (∃ μocc μunocc : Fin Q → ℝ, ∃ s : ℝ, SlackFeasible I Dobs σ D0min D0max t μocc μunocc s) ∧
      (∀ μocc μunocc s, SlackFeasible I Dobs σ D0min D0max t μocc μunocc s → 0 ≤ s) ∧
      ∃ μocc μunocc : Fin Q → ℝ,
        SlackFeasible I Dobs σ D0min D0max t μocc μunocc (sStar I Dobs σ D0min D0max t) := by
  sorry

/-- Theorem 1(1): for `Q > 0`, positive `I` and `σ`, `0 < D₀^min ≤ D₀^max < 1`, and `t ≥ 0`, strong
duality holds with zero primal–dual gap: the dual of the slack LP attains `s*(t)`, and no
dual-feasible point exceeds it. -/
theorem thm1_strong_duality (I : Fin N → Fin Q → ℝ) (Dobs σ : Fin N → ℝ)
    (D0min D0max t : ℝ) (hQ : 0 < Q) (hI : ∀ i q, 0 < I i q) (hσ : ∀ i, 0 < σ i)
    (h0 : 0 < D0min) (h01 : D0min ≤ D0max) (h1 : D0max < 1) (ht : 0 ≤ t) :
    (∃ (yp ym : Fin N → ℝ) (yhi ylo w : ℝ), SlackDualFeasible I Dobs σ t yp ym yhi ylo w ∧
        slackDualObjective D0min D0max yhi ylo w = sStar I Dobs σ D0min D0max t) ∧
      ∀ (yp ym : Fin N → ℝ) (yhi ylo w : ℝ), SlackDualFeasible I Dobs σ t yp ym yhi ylo w →
        slackDualObjective D0min D0max yhi ylo w ≤ sStar I Dobs σ D0min D0max t := by
  sorry

/-- Theorem 1(2): for `Q > 0`, positive `I` and `σ`, `0 < D₀^min ≤ D₀^max < 1`, and `t ≥ 0`, the
observed spectrum lies within `t σ_D` of the containment set (1)–(2) if and only if `s*(t) = 0`. -/
theorem thm1_within_iff (I : Fin N → Fin Q → ℝ) (Dobs σ : Fin N → ℝ) (D0min D0max t : ℝ)
    (hQ : 0 < Q) (hI : ∀ i q, 0 < I i q) (hσ : ∀ i, 0 < σ i) (h0 : 0 < D0min)
    (h01 : D0min ≤ D0max) (h1 : D0max < 1) (ht : 0 ≤ t) :
    sStar I Dobs σ D0min D0max t = 0 ↔
      ∃ μocc μunocc : Fin Q → ℝ, IsContainment D0min D0max μocc μunocc ∧
        ∀ i, |Dobs i - depthModel I μocc μunocc i| ≤ t * σ i := by
  sorry

/-- Theorem 1(2): for `Q > 0`, positive `I` and `σ`, and `0 < D₀^min ≤ D₀^max < 1`, `t*_TLSE ≥ 0` is
attained, `s*(t*_TLSE) = 0`, and on `t ≥ 0` the zero-slack set is exactly the upper ray
`t ≥ t*_TLSE` (numerical bisection is outside the formalization). -/
theorem thm1_tStar_attained (I : Fin N → Fin Q → ℝ) (Dobs σ : Fin N → ℝ) (D0min D0max : ℝ)
    (hQ : 0 < Q) (hI : ∀ i q, 0 < I i q) (hσ : ∀ i, 0 < σ i) (h0 : 0 < D0min)
    (h01 : D0min ≤ D0max) (h1 : D0max < 1) :
    0 ≤ tStarTLSE I Dobs σ D0min D0max ∧
      sStar I Dobs σ D0min D0max (tStarTLSE I Dobs σ D0min D0max) = 0 ∧
      ∀ t, 0 ≤ t → (sStar I Dobs σ D0min D0max t = 0 ↔ tStarTLSE I Dobs σ D0min D0max ≤ t) := by
  sorry

/-- Theorem 1(3): for strictly positive intensities `I > 0`, a real Farkas certificate
`(y⁺, y⁻, y_hi, y_lo ≥ 0, v)` with `A_ubᵀ y + v 1 ≥ 0` and `y_hi D₀^max - y_lo D₀^min + v < 0`
proves that no configuration satisfying (1) lies within `t σ_D`. -/
theorem thm1_farkas (I : Fin N → Fin Q → ℝ) (Dobs σ : Fin N → ℝ) (D0min D0max t : ℝ)
    (hI : ∀ i q, 0 < I i q) (yp ym : Fin N → ℝ) (yhi ylo v : ℝ)
    (hyp : ∀ i, 0 ≤ yp i) (hym : ∀ i, 0 ≤ ym i) (hyhi : 0 ≤ yhi) (hylo : 0 ≤ ylo)
    (hocc : ∀ q, 0 ≤ (∑ i, (yp i * (Dobs i - 1 - t * σ i) - ym i * (Dobs i - 1 + t * σ i)) * I i q)
      + yhi - ylo + v)
    (hunocc : ∀ q, 0 ≤ (∑ i, (yp i * (Dobs i - t * σ i) - ym i * (Dobs i + t * σ i)) * I i q) + v)
    (hneg : yhi * D0max - ylo * D0min + v < 0) :
    ¬ ∃ μocc μunocc : Fin Q → ℝ, IsContainment D0min D0max μocc μunocc ∧
        ∀ i, |Dobs i - depthModel I μocc μunocc i| ≤ t * σ i := by
  sorry

/-- Theorem 1(3), existence of a certificate from a positive attained slack: under the Theorem 1 LP
hypotheses, whenever `0 < s*(t)`, the attained dual yields real multipliers `(y⁺, y⁻, y_hi, y_lo ≥ 0, v)` with `v = -w`
satisfying all premises of `thm1_farkas` (hence ruling out every contained fit within `t σ`). -/
theorem thm1_farkas_of_pos (I : Fin N → Fin Q → ℝ) (Dobs σ : Fin N → ℝ) (D0min D0max t : ℝ)
    (hQ : 0 < Q) (hI : ∀ i q, 0 < I i q) (hσ : ∀ i, 0 < σ i) (h0 : 0 < D0min)
    (h01 : D0min ≤ D0max) (h1 : D0max < 1) (ht : 0 ≤ t)
    (hpos : 0 < sStar I Dobs σ D0min D0max t) :
    ∃ (yp ym : Fin N → ℝ) (yhi ylo v : ℝ),
      (∀ i, 0 ≤ yp i) ∧ (∀ i, 0 ≤ ym i) ∧ 0 ≤ yhi ∧ 0 ≤ ylo ∧
      (∀ q, 0 ≤ (∑ i, (yp i * (Dobs i - 1 - t * σ i) - ym i * (Dobs i - 1 + t * σ i)) * I i q)
        + yhi - ylo + v) ∧
      (∀ q, 0 ≤ (∑ i, (yp i * (Dobs i - t * σ i) - ym i * (Dobs i + t * σ i)) * I i q) + v) ∧
      yhi * D0max - ylo * D0min + v < 0 := by
  sorry

/-! ## Theorem 2 -/

/-- Theorem 2A: for `h > 0` and positive weighted sums `(K c)_i > 0`, the rescaling (5) leaves
display (4) invariant and preserves nonnegativity, zero coefficients, and coefficient ratios with a
nonzero denominator. -/
theorem thm2A_gauge (h r0 Δr : ℝ) (hh : 0 < h) (K : Fin N → Fin Q → ℝ) (c : Fin Q → ℝ)
    (hpos : ∀ i, 0 < ∑ j, K i j * c j) :
    (∀ i, logOpacityRadius h (r0 + Δr) K (Real.exp (-Δr / h) • c) i =
        logOpacityRadius h r0 K c i) ∧
      (∀ j, 0 ≤ c j → 0 ≤ (Real.exp (-Δr / h) • c) j) ∧
      (∀ j j', c j' ≠ 0 →
        (Real.exp (-Δr / h) • c) j / (Real.exp (-Δr / h) • c) j' = c j / c j') ∧
      ∀ j, (Real.exp (-Δr / h) • c) j = 0 ↔ c j = 0 := by
  sorry

/-- Theorem 2B: for `h > 0`, display (4) holds with coefficients `c ≥ 0`, zero in the excluded columns,
with all `(K c)_i > 0` and with bounded channel offsets `|Δr_m| ≤ δ_m` (`Δr_0 = 0`) if and only if the
linear system (6) has a solution `c ≥ 0`, zero in the excluded columns, with multipliers
`α_m ∈ [e^{-δ_m/h}, e^{δ_m/h}]` (`α_0 = 1`). Channel `0` is the reference; `allowed` marks the columns kept. -/
theorem thm2B_lifting {M : ℕ} (K : Fin N → Fin Q → ℝ) (allowed : Fin Q → Prop)
    (ch : Fin N → Fin (M + 1)) (robs : Fin N → ℝ) (δ : Fin (M + 1) → ℝ) (h rbar : ℝ) (hh : 0 < h) :
    (∃ Δr : Fin (M + 1) → ℝ, Δr 0 = 0 ∧ (∀ m, |Δr m| ≤ δ m) ∧
        ∃ (r0 : ℝ) (c : Fin Q → ℝ), (∀ j, 0 ≤ c j) ∧ (∀ j, ¬ allowed j → c j = 0) ∧
          ∀ i, 0 < ∑ j, K i j * c j ∧ robs i + Δr (ch i) = logOpacityRadius h r0 K c i) ↔
      (∃ α : Fin (M + 1) → ℝ, α 0 = 1 ∧
        (∀ m, Real.exp (-δ m / h) ≤ α m ∧ α m ≤ Real.exp (δ m / h)) ∧
        ∃ c : Fin Q → ℝ, (∀ j, 0 ≤ c j) ∧ (∀ j, ¬ allowed j → c j = 0) ∧
          ∀ i, α (ch i) * Real.exp ((robs i - rbar) / h) = ∑ j, K i j * c j) := by
  sorry

/-- Section 3.2: the outer additive-depth box. A base depth fitting the observation within `t σ`
after an additive offset `|ΔD| ≤ ΔD_max` lies in `[D_obs - tσ - ΔD_max, D_obs + tσ + ΔD_max]`. -/
theorem thm2B_additive_box (Dobs Dbase ΔD ΔDmax t σ : ℝ) (hΔ : |ΔD| ≤ ΔDmax)
    (hfit : |Dobs - (Dbase + ΔD)| ≤ t * σ) :
    Dbase ∈ Set.Icc (Dobs - t * σ - ΔDmax) (Dobs + t * σ + ΔDmax) := by
  sorry

/-! ## Theorem 3A -/

/-- Display (7): `Ein(τ) = ln τ + γ + E₁(τ)` for `τ > 0`. -/
theorem eq7_ein_identity (τ : ℝ) (hτ : 0 < τ) :
    ein τ = Real.log τ + Real.eulerMascheroniConstant + expIntE1 τ := by
  sorry

/-- Display (7): for `H > 0`, `τ₀ > 0` and an isothermal annulus, with chord optical depth
`τ(z) = τ₀ e^{-(z-R)/H}` above the deck at `R`, `∫_R^∞ (1 - e^{-τ(z)}) dz = H Ein(τ₀)`. -/
theorem eq7_isothermal (H τ0 R : ℝ) (hH : 0 < H) (hτ0 : 0 < τ0) :
    IntegrableOn (fun z => 1 - Real.exp (-(τ0 * Real.exp (-(z - R) / H)))) (Set.Ioi R) ∧
      ∫ z in Set.Ioi R, (1 - Real.exp (-(τ0 * Real.exp (-(z - R) / H)))) = H * ein τ0 := by
  sorry

/-- Theorem 3A(1): the equation `e^{τ} = 1 + e^{γ} τ` has exactly one positive root `τ*`. -/
theorem thm3A_root_unique : ∃! τ : ℝ, IsKneeRoot τ := by
  sorry

/-- Theorem 3A(1): `g ≥ 0` on `[0, ∞)`, `g(0) = 0`, `g(τ) → 0` as `τ → ∞`, the unique global maximum
of `g` on `[0, ∞)` is at `τ*`, and its value is `Δ_knee = τ* - Ein(τ*)` (display (9)). -/
theorem thm3A_kneeGap (τs : ℝ) (hτs : IsKneeRoot τs) :
    kneeGap 0 = 0 ∧ Tendsto kneeGap atTop (𝓝 0) ∧ (∀ τ, 0 ≤ τ → 0 ≤ kneeGap τ) ∧
      (∀ τ, 0 ≤ τ → τ ≠ τs → kneeGap τ < kneeGap τs) ∧ kneeGap τs = τs - ein τs := by
  sorry

/-- Display (8): `w = -τ* - e^{-γ}` is the value of the lower Lambert branch `W₋₁` at
`-e^{-γ} e^{-e^{-γ}}`: `w < -1`, `w e^{w} = -e^{-γ} e^{-e^{-γ}}`, and `w` is the only solution `≤ -1`. -/
theorem thm3A_lambertW (τs : ℝ) (hτs : IsKneeRoot τs) :
    -τs - Real.exp (-Real.eulerMascheroniConstant) < -1 ∧
      (-τs - Real.exp (-Real.eulerMascheroniConstant)) *
          Real.exp (-τs - Real.exp (-Real.eulerMascheroniConstant)) =
        -Real.exp (-Real.eulerMascheroniConstant) *
          Real.exp (-Real.exp (-Real.eulerMascheroniConstant)) ∧
      ∀ w : ℝ, w ≤ -1 →
        w * Real.exp w = -Real.exp (-Real.eulerMascheroniConstant) *
          Real.exp (-Real.exp (-Real.eulerMascheroniConstant)) →
        w = -τs - Real.exp (-Real.eulerMascheroniConstant) := by
  sorry

/-- Displays (8)–(10), decimals: `τ* ≈ 1.061413995278498`, `Δ_knee ≈ 0.226485529999771`,
`e^{-Δ_knee} ≈ 0.797330879607525` and the centered half-width `Δ_knee/2 ≈ 0.1132427650`, given as rounding
intervals. The paper does not print the half-width. -/
theorem thm3A_digits (τs : ℝ) (hτs : IsKneeRoot τs) :
    (1.0614139952784975 : ℝ) ≤ τs ∧ τs < 1.0614139952784985 ∧
      (0.2264855299997705 : ℝ) ≤ τs - ein τs ∧ τs - ein τs < 0.2264855299997715 ∧
      (0.7973308796075245 : ℝ) ≤ Real.exp (-(τs - ein τs)) ∧
        Real.exp (-(τs - ein τs)) < 0.7973308796075255 ∧
      (0.11324276495 : ℝ) ≤ (τs - ein τs) / 2 ∧ (τs - ein τs) / 2 < 0.11324276505 := by
  sorry

/-- Appendix B gives the outward-rounded lower factor `0.7973308796 < e^{-Δ_knee}`. -/
theorem thm3A_lower_factor (τs : ℝ) (hτs : IsKneeRoot τs) :
    (0.7973308796 : ℝ) < Real.exp (-(τs - ein τs)) := by
  sorry

/-- Display (10): the closed perspective slab. For `κ > 0` and `τ_lift ≥ 0`, `κ Φ(τ_lift/κ)`
(linked to the channel-shifted radius model in `instrument_slab`, with both contacts in `slab_contacts`) satisfies
`e^{-Δ_knee}(κ + e^{γ} τ_lift) ≤ κ Φ(τ_lift/κ) ≤ κ + e^{γ} τ_lift`, with equality on the left at
`τ_lift = κ τ*`. -/
theorem thm3A_slab (τs : ℝ) (hτs : IsKneeRoot τs) (κ τl : ℝ) (hκ : 0 < κ) (hτl : 0 ≤ τl) :
    Real.exp (-(τs - ein τs)) * (κ + Real.exp Real.eulerMascheroniConstant * τl) ≤
        κ * phi (τl / κ) ∧
      κ * phi (τl / κ) ≤ κ + Real.exp Real.eulerMascheroniConstant * τl ∧
      Real.exp (-(τs - ein τs)) * (κ + Real.exp Real.eulerMascheroniConstant * (κ * τs)) =
        κ * phi (κ * τs / κ) := by
  sorry

/-- Display (10) for the radius model with a channel shift (proved in `JwstCone/Proofs/Consequences.lean`):
given `a > 0` solving `e^a = 1 + e^γ a`, `x ≥ 0`, `h > 0`, and `r + d = cloud + h Ein(x)`, the
normalized lifted radius `α · raw = exp(d/h) · exp((r - ref)/h)` lies in the two-sided closed slab
for `κ = exp((cloud - ref)/h)` and `τ = κ x`. -/
lemma instrument_slab {a x r d cloud ref h : ℝ} (ha : 0 < a)
    (he : Real.exp a = 1 + Real.exp Real.eulerMascheroniConstant * a) (hx : 0 ≤ x) (hh : 0 < h)
    (hmodel : r + d = cloud + h * ein x) :
    let κ := Real.exp ((cloud - ref) / h)
    let τ := κ * x
    let raw := Real.exp ((r - ref) / h)
    let α := Real.exp (d / h)
    Real.exp (-(a - ein a)) * (κ + Real.exp Real.eulerMascheroniConstant * τ) ≤ α * raw ∧
    α * raw ≤ κ + Real.exp Real.eulerMascheroniConstant * τ := by
  sorry

/-- Display (10), both endpoints of the normalized slab (proved in `JwstCone/Proofs/Consequences.lean`):
upper contact at zero (`Φ(0) = 1`) and the normalized contact identity at any solution `a` of
`e^a = 1 + e^γ a` (including `a = 0`; the distinct positive lower contact uses `thm3A_root_unique`). -/
lemma slab_contacts {a : ℝ} (he : Real.exp a = 1 + Real.exp Real.eulerMascheroniConstant * a) :
    phi 0 = 1 ∧ phi a = Real.exp (-(a - ein a)) * (1 + Real.exp Real.eulerMascheroniConstant * a) := by
  sorry

/-- Display (11): `Φ'(τ) = Φ(τ)(1 - e^{-τ})/τ > 0` and
`Φ''(τ) = Φ(τ) e^{-τ} τ^{-2} (τ - 1 + e^{-τ}) > 0` for `τ > 0`. -/
theorem thm3A_phi_deriv (τ : ℝ) (hτ : 0 < τ) :
    HasDerivAt phi (phi τ * ((1 - Real.exp (-τ)) / τ)) τ ∧
      0 < phi τ * ((1 - Real.exp (-τ)) / τ) ∧
      HasDerivAt (deriv phi) (phi τ * Real.exp (-τ) / τ ^ 2 * (τ - 1 + Real.exp (-τ))) τ ∧
      0 < phi τ * Real.exp (-τ) / τ ^ 2 * (τ - 1 + Real.exp (-τ)) := by
  sorry

/-- Theorem 3A(2): `Φ` is strictly increasing and strictly convex on `(0, ∞)`. -/
theorem thm3A_phi_strict : StrictMonoOn phi (Set.Ioi 0) ∧ StrictConvexOn ℝ (Set.Ioi 0) phi := by
  sorry

/-- Theorem 3A(2): at `u = 0` the slope `phiSlope 0 = 1` is the derivative of `Φ`. -/
theorem thm3A_phi_slope_zero : HasDerivAt phi (phiSlope 0) 0 := by
  sorry

/-- Theorem 3A(2): for `κ > 0` and `τ_lift ≥ 0`, the perspective `κ Φ(τ_lift/κ)` is the greatest
value over `u ≥ 0` of the tangents `(Φ(u) - u Φ'(u)) κ + Φ'(u) τ_lift`, attained; each tangent
value lies strictly below it away from the contact point `u = τ_lift/κ`. -/
theorem thm3A_perspective (κ τl : ℝ) (hκ : 0 < κ) (hτl : 0 ≤ τl) :
    IsGreatest {v | ∃ u : ℝ, 0 ≤ u ∧ v = (phi u - u * phiSlope u) * κ + phiSlope u * τl}
        (κ * phi (τl / κ)) ∧
      ∀ u : ℝ, 0 ≤ u → u ≠ τl / κ →
        (phi u - u * phiSlope u) * κ + phiSlope u * τl < κ * phi (τl / κ) := by
  sorry

/-! ## Theorem 3B -/

/-- Theorem 3B(1), display (12): if `τ` is differentiable, strictly positive, and strictly decreasing
on `[R_bot, ∞)` with `τ(z) → 0` as `z → ∞`, and `0 < H_τ,min ≤ H_τ(z) ≤ H_τ,max` for all
`z ≥ R_bot`, then `1 - e^{-τ(z)}` is integrable on `(R_bot, ∞)` and
`H_τ,min Ein(τ_bot) ≤ ∫_{R_bot}^∞ (1 - e^{-τ(z)}) dz ≤ H_τ,max Ein(τ_bot)`. -/
theorem thm3B1_nonisothermal (τ : ℝ → ℝ) (Rbot Hmin Hmax : ℝ)
    (hdiff : ∀ z, Rbot ≤ z → DifferentiableAt ℝ τ z) (hpos : ∀ z, Rbot ≤ z → 0 < τ z)
    (hanti : StrictAntiOn τ (Set.Ici Rbot)) (hlim : Tendsto τ atTop (𝓝 0)) (hHmin : 0 < Hmin)
    (hH : ∀ z, Rbot ≤ z → Hmin ≤ opticalScaleHeight τ z ∧ opticalScaleHeight τ z ≤ Hmax) :
    IntegrableOn (fun z => 1 - Real.exp (-τ z)) (Set.Ioi Rbot) ∧
      Hmin * ein (τ Rbot) ≤ ∫ z in Set.Ioi Rbot, (1 - Real.exp (-τ z)) ∧
      ∫ z in Set.Ioi Rbot, (1 - Real.exp (-τ z)) ≤ Hmax * ein (τ Rbot) := by
  sorry

/-- Theorem 3B(2), display (13), finite `M`: for weights `w ≥ 0` summing to `1` and `τ_ℓ > 0`,
`Ein(∏ τ_ℓ^{w_ℓ}) ≤ ∑ w_ℓ Ein(τ_ℓ) ≤ Ein(∑ w_ℓ τ_ℓ)`. -/
theorem thm3B2_sandwich {M : ℕ} (w τ : Fin M → ℝ) (hw : ∀ ℓ, 0 ≤ w ℓ) (hw1 : ∑ ℓ, w ℓ = 1)
    (hτ : ∀ ℓ, 0 < τ ℓ) :
    ein (∏ ℓ, τ ℓ ^ w ℓ) ≤ ∑ ℓ, w ℓ * ein (τ ℓ) ∧
      ∑ ℓ, w ℓ * ein (τ ℓ) ≤ ein (∑ ℓ, w ℓ * τ ℓ) := by
  sorry

/-- Theorem 3B(2), lifted space, finite `M`: for normalized nonnegative weights `w` (`w_ℓ ≥ 0`,
`∑ w_ℓ = 1`), positive optical depths `τ_ℓ > 0`, and positive scale height `H > 0`, with
`R_ℓ = R_bot + H Ein(τ_ℓ)` and `R_arith = ∑ w_ℓ R_ℓ`,
`exp((R_arith - R_bot)/H) = ∏ Φ(τ_ℓ)^{w_ℓ} ≤ ∑ w_ℓ Φ(τ_ℓ) ≤ 1 + e^{γ} ∑ w_ℓ τ_ℓ`. -/
theorem thm3B2_lifted {M : ℕ} (w τ : Fin M → ℝ) (hw : ∀ ℓ, 0 ≤ w ℓ) (hw1 : ∑ ℓ, w ℓ = 1)
    (hτ : ∀ ℓ, 0 < τ ℓ) (Rbot H : ℝ) (hH : 0 < H) :
    Real.exp ((∑ ℓ, w ℓ * (Rbot + H * ein (τ ℓ)) - Rbot) / H) = ∏ ℓ, phi (τ ℓ) ^ w ℓ ∧
      ∏ ℓ, phi (τ ℓ) ^ w ℓ ≤ ∑ ℓ, w ℓ * phi (τ ℓ) ∧
      ∑ ℓ, w ℓ * phi (τ ℓ) ≤ 1 + Real.exp Real.eulerMascheroniConstant * ∑ ℓ, w ℓ * τ ℓ := by
  sorry

/-- Theorem 3B(2), finite `M`: for normalized nonnegative weights `w`, positive `τ_ℓ`, and
`R_bot, H, R_⋆ > 0`, with `R_ℓ = R_bot + H Ein(τ_ℓ)`:
`R_arith ≤ R_RMS ≤ R_arith + Var_w(ΔR_ℓ)/(2 R_bot)` as in the paper.
The lower bound of (13) carries over to `D_eff = R_⋆^{-2} ∑ w_ℓ R_ℓ²`, and the upper
bound of (13) holds for `R_RMS` up to the same variance correction. -/
theorem thm3B2_rms {M : ℕ} (w τ : Fin M → ℝ) (hw : ∀ ℓ, 0 ≤ w ℓ) (hw1 : ∑ ℓ, w ℓ = 1)
    (hτ : ∀ ℓ, 0 < τ ℓ) (Rbot H Rstar : ℝ) (hRbot : 0 < Rbot) (hH : 0 < H) (hRstar : 0 < Rstar) :
    ∑ ℓ, w ℓ * (Rbot + H * ein (τ ℓ)) ≤ Real.sqrt (∑ ℓ, w ℓ * (Rbot + H * ein (τ ℓ)) ^ 2) ∧
      Real.sqrt (∑ ℓ, w ℓ * (Rbot + H * ein (τ ℓ)) ^ 2) ≤
        ∑ ℓ, w ℓ * (Rbot + H * ein (τ ℓ)) +
          (∑ ℓ, w ℓ * (H * ein (τ ℓ)) ^ 2 - (∑ ℓ, w ℓ * (H * ein (τ ℓ))) ^ 2) / (2 * Rbot) ∧
      (Rbot + H * ein (∏ ℓ, τ ℓ ^ w ℓ)) ^ 2 / Rstar ^ 2 ≤
        (∑ ℓ, w ℓ * (Rbot + H * ein (τ ℓ)) ^ 2) / Rstar ^ 2 ∧
      Real.sqrt (∑ ℓ, w ℓ * (Rbot + H * ein (τ ℓ)) ^ 2) ≤
        Rbot + H * ein (∑ ℓ, w ℓ * τ ℓ) +
          (∑ ℓ, w ℓ * (H * ein (τ ℓ)) ^ 2 - (∑ ℓ, w ℓ * (H * ein (τ ℓ))) ^ 2) / (2 * Rbot) := by
  sorry

/-- Theorem 3B(2), continuous limit `M = ∞`, with the expectations finite: for a probability measure
and a positive measurable `τ` with `E τ` and `E |ln τ|` finite, `Ein(exp E[ln τ]) ≤ E[Ein τ] ≤ Ein(E τ)` and
`exp(E[Ein τ]) ≤ E[Φ(τ)] ≤ 1 + e^{γ} E τ`. -/
theorem thm3B2_measure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (τ : Ω → ℝ) (hτm : Measurable τ) (hτ : ∀ ω, 0 < τ ω) (hint : Integrable τ P)
    (hlog : Integrable (fun ω => Real.log (τ ω)) P) :
    ein (Real.exp (∫ ω, Real.log (τ ω) ∂P)) ≤ ∫ ω, ein (τ ω) ∂P ∧
      ∫ ω, ein (τ ω) ∂P ≤ ein (∫ ω, τ ω ∂P) ∧
      Real.exp (∫ ω, ein (τ ω) ∂P) ≤ ∫ ω, phi (τ ω) ∂P ∧
      ∫ ω, phi (τ ω) ∂P ≤ 1 + Real.exp Real.eulerMascheroniConstant * ∫ ω, τ ω ∂P := by
  sorry

/-- Theorem 3B(2), general continuous `R_RMS` variance bound (proved in `JwstCone/Proofs/Consequences.lean`):
on a probability space, an a.e. strongly measurable radius `R` with `R ≥ b > 0` a.e. and integrable
`R²` satisfies `E[R] ≤ √(E[R²])` and `√(E[R²]) - E[R] ≤ Var(R) / (2 b)`. -/
lemma rms_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (R : Ω → ℝ) (b : ℝ) (hb : 0 < b) (hp : ∀ᵐ z ∂μ, b ≤ R z)
    (hmeas : AEStronglyMeasurable R μ) (hr : Integrable (fun z => R z ^ 2) μ) :
    let m := ∫ z, R z ∂μ
    let q := ∫ z, R z ^ 2 ∂μ
    m ≤ √q ∧ √q - m ≤ (∫ z, (R z - m) ^ 2 ∂μ) / (2 * b) := by
  sorry

/-- Theorem 3B(2), continuous limit `M = ∞` radius-to-depth and `R_RMS` variance-correction
bounds: on a probability space with positive
measurable `τ`, finite `E[τ]`, `E[|ln τ|]`, and `E[R²]` for `R = R_bot + H Ein(τ)` (`R_bot, H, R_⋆ > 0`),
proves `R_arith ≤ R_RMS ≤ R_arith + Var(R)/(2 R_bot)`, transfers the lower bound to area-averaged
transit depth `D_eff = R_⋆^{-2} E[R²]`, and transfers the upper bound to `R_RMS` with the same
variance correction. -/
theorem thm3B2_measure_rms {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (τ : Ω → ℝ) (hτm : Measurable τ) (hτ : ∀ ω, 0 < τ ω) (hint : Integrable τ P)
    (hlog : Integrable (fun ω => Real.log (τ ω)) P)
    (Rbot H Rstar : ℝ) (hRbot : 0 < Rbot) (hH : 0 < H) (hRstar : 0 < Rstar)
    (hR2 : Integrable (fun ω => (Rbot + H * ein (τ ω)) ^ 2) P) :
    let R := fun ω => Rbot + H * ein (τ ω)
    let m := ∫ ω, R ω ∂P
    let q := ∫ ω, R ω ^ 2 ∂P
    m ≤ Real.sqrt q ∧
      Real.sqrt q ≤ m + (∫ ω, (R ω - m) ^ 2 ∂P) / (2 * Rbot) ∧
      (Rbot + H * ein (Real.exp (∫ ω, Real.log (τ ω) ∂P))) ^ 2 / Rstar ^ 2 ≤ q / Rstar ^ 2 ∧
      Real.sqrt q ≤ Rbot + H * ein (∫ ω, τ ω ∂P) + (∫ ω, (R ω - m) ^ 2 ∂P) / (2 * Rbot) := by
  sorry

/-! ## Theorem 3C -/

/-- Theorem 3C, first case: `D⁺ < 0` gives an empty intersection with `[0, ∞)`, `D⁺ = 0` with
`D⁻ ≤ 0` gives `{0}`, and `D⁺ ≤ 0` leaves no positive depth in the box. -/
theorem thm3C_sign (Dminus Dplus : ℝ) :
    (Dplus < 0 → Set.Icc Dminus Dplus ∩ Set.Ici 0 = ∅) ∧
      (Dplus = 0 → Dminus ≤ 0 → Set.Icc Dminus Dplus ∩ Set.Ici 0 = {0}) ∧
      (Dplus ≤ 0 → ∀ D ∈ Set.Icc Dminus Dplus, ¬ 0 < D) := by
  sorry

/-- Theorem 3C, second case: for `h > 0` and `D⁺ > 0`, `D ↦ exp((√D - r̄)/h)` is strictly increasing
on `[0, ∞)`, and a depth `D ≥ 0` lies in `[max(D⁻, 0), D⁺]` if and only if its lifted value lies in
`[e^{e⁻}, e^{e⁺}]`; when `D⁻ ≤ 0`, the closed box contains `(0, D⁺]`. -/
theorem thm3C_lift (h rbar Dminus Dplus : ℝ) (hh : 0 < h) (hDp : 0 < Dplus) :
    StrictMonoOn (fun D : ℝ => Real.exp ((Real.sqrt D - rbar) / h)) (Set.Ici 0) ∧
      (∀ D, 0 ≤ D → (D ∈ Set.Icc (max Dminus 0) Dplus ↔
        Real.exp ((Real.sqrt D - rbar) / h) ∈
          Set.Icc (Real.exp ((Real.sqrt (max Dminus 0) - rbar) / h))
            (Real.exp ((Real.sqrt Dplus - rbar) / h)))) ∧
      (Dminus ≤ 0 → Set.Ioc 0 Dplus ⊆ Set.Icc (max Dminus 0) Dplus) := by
  sorry

/-- Theorem 3C: for `h > 0` and positive lower slab factor `cl > 0`, a depth `D ≥ 0` in
`[max(D⁻, 0), D⁺]` whose lifted value lies in the slab `cl * k ≤ exp((√D - r̄)/h) ≤ k`
(for a free real scalar `k`, specialized to `(K c)_i` in `thm3C_cloud_exclusion`, and e.g.
`cl = e^{-Δ_knee}` or a smaller positive factor) gives the necessary slab constraints
`e^{e⁻} ≤ k ≤ e^{e⁺}/cl`. -/
theorem thm3C_slab_necessary (h rbar Dminus Dplus D k cl : ℝ) (hh : 0 < h) (hcl : 0 < cl)
    (hD0 : 0 ≤ D) (hD : D ∈ Set.Icc (max Dminus 0) Dplus)
    (hslab : cl * k ≤ Real.exp ((Real.sqrt D - rbar) / h) ∧
      Real.exp ((Real.sqrt D - rbar) / h) ≤ k) :
    Real.exp ((Real.sqrt (max Dminus 0) - rbar) / h) ≤ k ∧
      k ≤ Real.exp ((Real.sqrt Dplus - rbar) / h) / cl := by
  sorry

/-- Theorem 3C, display (14b): for any column shifts `s` and row levels `r^lo`, the equilibrated
system in `c̃ = e^{s} c ≥ 0` is equivalent to the slab system `e^{e⁻_i} ≤ (K c)_i`,
`cl * (K c)_i ≤ e^{e⁺_i}` for entrywise nonnegative `K ≥ 0`, `c ≥ 0`, and positive factor `cl > 0`. -/
theorem thm3C_equilibration (K : Fin N → Fin Q → ℝ) (hK : ∀ i j, 0 ≤ K i j)
    (eplus eminus rlo : Fin N → ℝ) (s : Fin Q → ℝ) (cl : ℝ) (hcl : 0 < cl) (c : Fin Q → ℝ)
    (hc : ∀ j, 0 ≤ c j) :
    (∀ i, cl * ∑ j, eqMatHi K eplus s i j * (Real.exp (s j) * c j) ≤ 1 ∧
        -(∑ j, eqMatLo K rlo s i j * (Real.exp (s j) * c j)) ≤ -Real.exp (eminus i - rlo i)) ↔
      ∀ i, Real.exp (eminus i) ≤ ∑ j, K i j * c j ∧ cl * ∑ j, K i j * c j ≤ Real.exp (eplus i) := by
  sorry

/-- Theorem 3C, display (14): for entrywise nonnegative `K ≥ 0`, with `e⁻_i ≤ r^lo_i` on every row
`i` (including zero rows) and `s_j ≥ ln K_{ij} - e⁺_i`, `r^lo_i ≥ ln K_{ij} - s_j` on every positive
entry `K_{ij} > 0` (the printed maxima are such choices), the entries of `M̃^hi` and `M̃^lo` lie in
`[0, 1]` and the right-hand sides `-exp(e⁻_i - r^lo_i)` lie in `[-1, 0]`. -/
theorem thm3C_equilibration_bounds (K : Fin N → Fin Q → ℝ) (hK : ∀ i j, 0 ≤ K i j)
    (eplus eminus rlo : Fin N → ℝ) (s : Fin Q → ℝ)
    (hs : ∀ i j, 0 < K i j → Real.log (K i j) - eplus i ≤ s j) (hr : ∀ i, eminus i ≤ rlo i)
    (hr' : ∀ i j, 0 < K i j → Real.log (K i j) - s j ≤ rlo i) :
    (∀ i j, eqMatHi K eplus s i j ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i j, eqMatLo K rlo s i j ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ i, -Real.exp (eminus i - rlo i) ∈ Set.Icc (-1 : ℝ) 0 := by
  sorry

/-- Theorem 3C, display (14): when every column of `K ≥ 0` has a positive entry, the printed column
shifts `s_j = max_{i : K_{ij} > 0} (ln K_{ij} - e⁺_i)` and row levels
`r^lo_i = max({e⁻_i} ∪ {ln K_{ij} - s_j : K_{ij} > 0})` exist (`r^lo_i = e⁻_i` for a zero row) and meet the conditions of
`thm3C_equilibration_bounds` on `s` and `r^lo`. -/
theorem thm3C_printed_shifts (K : Fin N → Fin Q → ℝ) (eplus eminus : Fin N → ℝ)
    (hcol : ∀ j, ∃ i, 0 < K i j) :
    ∃ s : Fin Q → ℝ, (∀ i j, 0 < K i j → Real.log (K i j) - eplus i ≤ s j) ∧
      (∀ j, ∃ i, 0 < K i j ∧ s j = Real.log (K i j) - eplus i) ∧
      ∃ rlo : Fin N → ℝ, (∀ i, eminus i ≤ rlo i) ∧
        (∀ i j, 0 < K i j → Real.log (K i j) - s j ≤ rlo i) ∧
        ∀ i, rlo i = eminus i ∨ ∃ j, 0 < K i j ∧ rlo i = Real.log (K i j) - s j := by
  sorry

/-- Theorem 3C: a real dual witness `u, v ≥ 0` with `cl * (Kᵀ u) ≥ Kᵀ v` columnwise and
`∑ u_i e^{e⁺_i} < ∑ v_i e^{e⁻_i}` proves that the slab system with factor `cl` has no solution `c ≥ 0`. -/
theorem thm3C_slab_farkas (K : Fin N → Fin Q → ℝ) (eplus eminus : Fin N → ℝ) (cl : ℝ)
    (u v : Fin N → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hcol : ∀ j, ∑ i, K i j * v i ≤ cl * ∑ i, K i j * u i)
    (hgap : ∑ i, u i * Real.exp (eplus i) < ∑ i, v i * Real.exp (eminus i)) :
    ¬ ∃ c : Fin Q → ℝ, (∀ j, 0 ≤ c j) ∧
        ∀ i, Real.exp (eminus i) ≤ ∑ j, K i j * c j ∧ cl * ∑ j, K i j * c j ≤ Real.exp (eplus i) := by
  sorry

/-- Theorem 3C(4), from the cloud radii to the exclusion: for arbitrary nonnegative opacity templates
`S ≥ 0`, positive knee root `τ*`, `h > 0`, positive lower factor `0 < cl ≤ e^{-(τ* - Ein(τ*))}`, upper
ends `D⁺_i > 0`, and a real dual witness `(u, v ≥ 0)` on the shared matrix `K` (one deck column `1` plus `e^γ`-scaled
opacity columns) with column domination and strict gap, no cloud deck radius `rcloud`, shared
nonnegative weights `w ≥ 0`, and nonnegative radii `r ≥ 0` satisfy both `r_i = rcloud + h Ein((S w)_i)`
and `r_i² ∈ [max(D⁻_i, 0), D⁺_i]` across all bins. Derived end-to-end via `instrument_slab` at
`d = 0`, `Real.sqrt_sq`, `thm3C_slab_necessary`, and `thm3C_slab_farkas` on one shared nonnegative
coefficient vector `c = Fin.cases κ (κ • w)`. -/
theorem thm3C_cloud_exclusion (τs h rbar cl : ℝ) (hτs : IsKneeRoot τs) (hh : 0 < h)
    (hcl : 0 < cl) (hcl_le : cl ≤ Real.exp (-(τs - ein τs)))
    (S : Fin N → Fin Q → ℝ) (hS : ∀ i j, 0 ≤ S i j)
    (Dminus Dplus : Fin N → ℝ) (hDp : ∀ i, 0 < Dplus i)
    (u v : Fin N → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hcol : ∀ j : Fin (Q + 1),
      ∑ i, (Fin.cases (1 : ℝ) (fun k => Real.exp Real.eulerMascheroniConstant * S i k) j) * v i ≤
        cl * ∑ i, (Fin.cases (1 : ℝ) (fun k => Real.exp Real.eulerMascheroniConstant * S i k) j) * u i)
    (hgap : ∑ i, u i * Real.exp ((Real.sqrt (Dplus i) - rbar) / h) <
      ∑ i, v i * Real.exp ((Real.sqrt (max (Dminus i) 0) - rbar) / h)) :
    ¬ ∃ (rcloud : ℝ) (w : Fin Q → ℝ) (r : Fin N → ℝ),
      (∀ j, 0 ≤ w j) ∧ (∀ i, 0 ≤ r i) ∧
      (∀ i, r i = rcloud + h * ein (∑ j, S i j * w j)) ∧
      (∀ i, r i ^ 2 ∈ Set.Icc (max (Dminus i) 0) (Dplus i)) := by
  sorry

/-! ## Theorem 4 -/

/-- Theorem 4: for `μ₀` in a convex cone `𝒦`, `dist(μ₀ + ε, 𝒦) ≤ dist(ε, 𝒦)`. -/
theorem thm4_cone_shift {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : ConvexCone ℝ E) (μ0 ε : E) (hμ0 : μ0 ∈ K) :
    Metric.infDist (μ0 + ε) (K : Set E) ≤ Metric.infDist ε (K : Set E) := by
  sorry

/-- Theorem 4: for any `A` with `A Aᵀ = R` (such as `R^{1/2}`) and a nonempty set `𝒦`,
`z ↦ dist(A z, 𝒦)` is `√λ_max(R)`-Lipschitz. -/
theorem thm4_lipschitz {N : ℕ} [NeZero N] (R A : Matrix (Fin N) (Fin N) ℝ) (hR : R.IsHermitian)
    (hA : A * A.transpose = R) (K : Set (EuclideanSpace ℝ (Fin N))) (hK : K.Nonempty) :
    LipschitzWith (Real.toNNReal (Real.sqrt (lambdaMax hR)))
      (fun z : EuclideanSpace ℝ (Fin N) => Metric.infDist (Matrix.toEuclideanLin A z) K) := by
  sorry

/-- Theorem 4, display (15): for `N ≥ 1` and `ε = A z` with `A Aᵀ = R`,
`R` positive definite, `z` standard Gaussian, and `μ₀` in the convex cone `𝒦`,
`P(dist(μ₀ + ε, 𝒦) ≥ E[dist(ε, 𝒦)] + t) ≤ exp(-t²/(2 λ_max(R)))` for every `t ≥ 0`. -/
theorem thm4_concentration {N : ℕ} [NeZero N]
    (R A : Matrix (Fin N) (Fin N) ℝ) (hR : R.IsHermitian) (hRpd : R.PosDef)
    (hA : A * A.transpose = R)
    (K : ConvexCone ℝ (EuclideanSpace ℝ (Fin N))) (μ0 : EuclideanSpace ℝ (Fin N)) (hμ0 : μ0 ∈ K)
    (t : ℝ) (ht : 0 ≤ t) :
    (stdGaussian (EuclideanSpace ℝ (Fin N))).real
        {z | (∫ x, Metric.infDist (Matrix.toEuclideanLin A x) (K : Set (EuclideanSpace ℝ (Fin N)))
              ∂stdGaussian (EuclideanSpace ℝ (Fin N))) + t ≤
            Metric.infDist (μ0 + Matrix.toEuclideanLin A z) (K : Set (EuclideanSpace ℝ (Fin N)))} ≤
      Real.exp (-t ^ 2 / (2 * lambdaMax hR)) := by
  sorry

/-- Theorem 4 and Appendix E. For positive definite covariance in positive dimension, a
positive semidefinite factor realizes the centered Gaussian law and the Lipschitz bound.
Display (15) holds directly under that law for any point of the convex cone. -/
theorem thm4_from_covariance {N : ℕ} [NeZero N]
    (R : Matrix (Fin N) (Fin N) ℝ) (hR : R.PosDef)
    (K : ConvexCone ℝ (EuclideanSpace ℝ (Fin N))) (μ0 : EuclideanSpace ℝ (Fin N)) (hμ0 : μ0 ∈ K) :
    (∃ A : Matrix (Fin N) (Fin N) ℝ, A.PosSemidef ∧ A * A.transpose = R ∧
      (stdGaussian (EuclideanSpace ℝ (Fin N))).map (Matrix.toEuclideanLin A) =
        multivariateGaussian 0 R ∧
      LipschitzWith (Real.toNNReal (Real.sqrt (lambdaMax hR.isHermitian)))
        (fun z => Metric.infDist (Matrix.toEuclideanLin A z) (K : Set (EuclideanSpace ℝ (Fin N))))) ∧
    ∀ t : ℝ, 0 ≤ t →
      (multivariateGaussian 0 R).real
        {ε | (∫ x, Metric.infDist x (K : Set (EuclideanSpace ℝ (Fin N))) ∂multivariateGaussian 0 R) + t ≤
          Metric.infDist (μ0 + ε) (K : Set (EuclideanSpace ℝ (Fin N)))} ≤
        Real.exp (-t ^ 2 / (2 * lambdaMax hR.isHermitian)) := by
  sorry

/-- Theorem 4, i.i.d. case: for a nonempty convex cone `𝒦` and standard Gaussian `ε` in `ℝ^N`,
`E[dist(ε, 𝒦)] ≤ √N`. -/
theorem thm4_iid_mean {N : ℕ} (K : ConvexCone ℝ (EuclideanSpace ℝ (Fin N)))
    (hK : (K : Set (EuclideanSpace ℝ (Fin N))).Nonempty) :
    ∫ z, Metric.infDist z (K : Set (EuclideanSpace ℝ (Fin N))) ∂stdGaussian (EuclideanSpace ℝ (Fin N))
      ≤ Real.sqrt N := by
  sorry

/-- Theorem 4, AR(1) case: every eigenvalue of `R_{ij} = ρ^{|i-j|}` with `0 ≤ ρ < 1` is at most
`(1 + ρ)/(1 - ρ)`. -/
theorem thm4_ar1_eigenvalue (N : ℕ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (μ : ℝ)
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (ar1 N ρ)) μ) : μ ≤ (1 + ρ) / (1 - ρ) := by
  sorry

/-- Theorem 4, AR(1) case: for positive dimension `N`, `0 ≤ ρ < 1`, and symmetric `R = ar1 N ρ`,
`√λ_max(R) ≤ √((1 + ρ)/(1 - ρ))`. -/
theorem thm4_ar1 (N : ℕ) [NeZero N] (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hR : (ar1 N ρ).IsHermitian) :
    Real.sqrt (lambdaMax hR) ≤ Real.sqrt ((1 + ρ) / (1 - ρ)) := by
  sorry

/-- Numbers for Theorem 4. The value `e^{-12.5}` after Theorem 4 is the right side of (15) for
independent noise and `t = 5`. Appendix C uses `√114 + 5` and `√114 + 5√(5/3)` for `N = 114` bins, where
`5/3` is the bound `(1 + ρ)/(1 - ρ)` for `ρ = 0.25`. -/
theorem thm4_numbers :
    -(5 : ℝ) ^ 2 / (2 * 1) = -12.5 ∧
      (3.725e-6 : ℝ) ≤ Real.exp (-12.5) ∧ Real.exp (-12.5) < 3.735e-6 ∧
      (1 + (0.25 : ℝ)) / (1 - 0.25) = 5 / 3 ∧
      (1.2905 : ℝ) ≤ Real.sqrt (5 / 3) ∧ Real.sqrt (5 / 3) < 1.2915 ∧
      (15.675 : ℝ) ≤ Real.sqrt 114 + 5 ∧ Real.sqrt 114 + 5 < 15.685 ∧
      (17.125 : ℝ) ≤ Real.sqrt 114 + 5 * Real.sqrt (5 / 3) ∧
        Real.sqrt 114 + 5 * Real.sqrt (5 / 3) < 17.135 := by
  sorry

/-! ## Appendix F -/

/-- Appendix F, the certificate for WASP-39b. Take any brightness values `I`, depths `Dobs` and error
bars `σ` that round to the numbers printed in the paper (`87` spectra in five bins), and any shift `δ`
of at most `150` ppm of the depths measured with the detector NRS2 (the last three bins). Then no
mixture, with any hidden area between `0` and `1`, stays within five error bars in all five bins.
The proof is `thm1_farkas` with the printed weights. Lean checks the printed numbers, including their
rounding. It does not check how they were obtained from the JWST data and the stellar models. -/
theorem appendixF_wasp39b_certificate (I : Fin 5 → Fin 87 → ℝ) (Dobs σ : Fin 5 → ℝ) (δ : ℝ)
    (hI : ∀ i q, |I i q - wasp39bBrightness i q| ≤ 1 / 20000)
    (hD : ∀ i, |Dobs i - wasp39bDepth i| ≤ 1 / (2 * 10 ^ 6))
    (hσ : ∀ i, |σ i - wasp39bError i| ≤ 1 / (2 * 10 ^ 6)) (hδ : |δ| ≤ 150 / 10 ^ 6) :
    ¬ ∃ μocc μunocc : Fin 87 → ℝ, IsContainment 0 1 μocc μunocc ∧
        ∀ i, |Dobs i - (![0, 0, δ, δ, δ] : Fin 5 → ℝ) i - depthModel I μocc μunocc i| ≤ 5 * σ i := by
  sorry

end JwstCone
