# A guide to the Lean proofs of Theorems 1–4

Start with [the statements](JwstCone/Paper/Statements.lean): one theorem per claim, named by the
theorem, part or display of the paper. The objects they use are defined in
[Defs/Basic.lean](JwstCone/Defs/Basic.lean). [The map](CLAIM_MAP.tsv) links each claim to its theorem,
and lists the sentences that are not formalized, with the reason.

## The definitions

- `ein τ = ∫₀^τ (1 − e^{−u})/u du` is `Ein` of display (7); `expIntE1` is `E₁`; `phi τ = e^{Ein(τ)}` is `Φ`.
  `kneeGap τ = ln(1 + e^γ τ) − Ein(τ)` is `h` of Theorem 3A, and `IsKneeRoot τ` says `τ > 0` and
  `e^τ = 1 + e^γ τ`. The constant `Δ_knee` appears as `τ* − ein τ*` for the root `τ*`.
- Display (1) is `IsContainment`, display (2) is `depthModel`, and the slack LP of Theorem 1 is
  `SlackFeasible`, with optimal value `sStar` and tolerance `tStarTLSE`. Its dual is written out as
  `SlackDualFeasible` and `slackDualObjective`.
- Display (4) is `logOpacityRadius`, with the molecular, Mie and deck columns of the dictionary taken
  as one nonnegative matrix. The scale height `H_τ` of Theorem 3B(1) is `opticalScaleHeight`. The
  equilibrated matrices of display (14) are `eqMatHi` and `eqMatLo`.
- `ar1 N ρ` is the AR(1) correlation matrix and `lambdaMax` is the largest eigenvalue.

## What is proved

| Paper | Theorems | Takes as given |
|---|---|---|
| Display (1), (3a)–(3b), remarks of Section 2.1 | `eq1_containment_iff`, `eq1_brightness_example`, `thm1_charnes_cooper`, `remark_L2_nonconvex` | — |
| Theorem 1 | `thm1_feasible`, `thm1_within_iff`, `thm1_tStar_attained`, `thm1_farkas` | — |
| Theorem 1(1), strong duality | `thm1_strong_duality` | — |
| Theorems 2A, 2B, Section 3.2 | `thm2A_gauge`, `thm2B_lifting`, `thm2B_additive_box` | — |
| Display (7) | `eq7_ein_identity`, `eq7_isothermal` | — |
| Theorem 3A | `thm3A_root_unique`, `thm3A_kneeGap`, `thm3A_lambertW`, `thm3A_slab`, `thm3A_phi_deriv`, `thm3A_phi_strict`, `thm3A_phi_slope_zero`, `thm3A_perspective` | — |
| Theorem 3A, printed decimals and the factor 0.7973308796 | `thm3A_digits`, `thm3A_lower_factor` | — |
| Theorem 3B | `thm3B1_nonisothermal`, `thm3B2_sandwich`, `thm3B2_lifted`, `thm3B2_rms` | — |
| Theorem 3B(2), `M = ∞` | `thm3B2_measure` | — (stated with the means of `τ` and of `abs (ln τ)` finite) |
| Theorem 3C | `thm3C_sign`, `thm3C_lift`, `thm3C_slab_necessary`, `thm3C_equilibration`, `thm3C_equilibration_bounds`, `thm3C_printed_shifts`, `thm3C_slab_farkas` | — |
| Theorem 4 | `thm4_cone_shift`, `thm4_lipschitz`, `thm4_iid_mean`, `thm4_ar1_eigenvalue`, `thm4_ar1`, `thm4_numbers` | — |
| Theorem 4, display (15) | `thm4_concentration` | the Borell–TIS inequality (`BorellTIS`) |

## What is taken as given, with its source

It enters as a named hypothesis of the theorem that uses it, not as an axiom.

- `BorellTIS N`: for a standard Gaussian vector `z` in `ℝ^N` and an `L`-Lipschitz `f`,
  `P(f(z) ≥ E f(z) + t) ≤ exp(−t²/(2L²))` for `t ≥ 0`. A. S. Bandeira, M. T. Boedihardjo and
  R. van Handel, arXiv:2108.06312v2, Lemma 4.13.

## Where a Lean proof takes another route

- Theorem 1(1)–(2): attainment of `s*(t)` and of `t*_TLSE` is proved by compactness, after capping the
  slack (or the tolerance) at one feasible value, since the full feasible set is unbounded above.
  Strong duality applies the linear-programming duality theorem, itself proved here
  (`lpStrongDuality`, by finite elimination on homogeneous inequalities), to the slack LP.
- Theorem 3A: the limit `h(τ) → 0` comes from Mathlib's integral formula for γ. Display (8) is stated
  as the defining property of the lower Lambert branch: `w = −τ* − e^{−γ}` is the only solution
  `w ≤ −1` of `w e^w = −e^{−γ} e^{−e^{−γ}}`.
- Theorem 3A, decimals: the bracket `0.57721566490153286060 < γ < 0.57721566490153286061` is proved
  (`gamma_enclosure`) from Mathlib's definition of γ, by monotone corrections of `H_n − log n` at
  `n = 256` and exact rational arithmetic; the digits then follow from Taylor bounds.
- Theorem 3B(1): instead of the substitution `u = τ(z)`, the proof compares the integrand with the
  derivative of `−Ein(τ(z))`, which is positive, and integrates.
- Theorem 3B(2): the printed `R_RMS = R_arith + O(Var_w(ΔR_ℓ)/R_bot)` is proved with the explicit
  bound `Var_w(ΔR_ℓ)/(2 R_bot)`.
- Theorem 4: the Lipschitz bound and display (15) are stated for any matrix `A` with `A Aᵀ = R`, which
  includes `R^{1/2}`.

## How the release was checked

All checks below ran on the Lean files of this release with Lean and Mathlib v4.35.0.

- `bash scripts/check.sh` from an empty build: the statement hashes match, the library builds, and
  `#print axioms` for all 43 theorems of [the map](CLAIM_MAP.tsv) agrees with [AUDIT.md](AUDIT.md). Every
  theorem depends only on `propext`, `Classical.choice` and `Quot.sound`; `thm4_concentration` also
  takes the Borell–TIS inequality as a stated hypothesis.
- The safe declarations from all 21 declaration-bearing modules were exported and re-checked by
  independent kernels: leanchecker, leanchecker in paranoid mode, lean4lean, nanoda, con-leche and
  con-ron. All six export checker runs passed. Two compiler helpers, on which no theorem depends, are
  excluded from both the replay and the export.
- `lake comparator`, with NanoDa 0.4.32 selected as in [the comparator guide](../comparator/README.md),
  passed in standard and in `--paranoid` mode: each of the 43 theorems is proved with exactly the
  statement in `comparator/Challenge.lean` and only the three standard axioms.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0. See [LICENSE](LICENSE).
