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
# Definitions for the theorems of *Starspots Alone Cannot Explain the JWST Spectrum of WASP-39b*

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
  largest eigenvalue (for any real symmetric matrix); `BorellTIS N`: the Borell–TIS inequality for
  a standard Gaussian vector in `ℝ^N`, used as a named hypothesis.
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

/-- The Borell–TIS (Gaussian concentration) inequality for a standard Gaussian vector `z` in `ℝ^N`:
every `L`-Lipschitz `f` with `L > 0` satisfies `P(f(z) ≥ E f(z) + t) ≤ exp(-t²/(2L²))` for `t ≥ 0`. -/
def BorellTIS (N : ℕ) : Prop :=
  ∀ (f : EuclideanSpace ℝ (Fin N) → ℝ) (L : NNReal), 0 < L → LipschitzWith L f →
    ∀ t : ℝ, 0 ≤ t →
      (stdGaussian (EuclideanSpace ℝ (Fin N))).real
          {z | (∫ x, f x ∂stdGaussian (EuclideanSpace ℝ (Fin N))) + t ≤ f z} ≤
        Real.exp (-t ^ 2 / (2 * (L : ℝ) ^ 2))

end JwstCone
