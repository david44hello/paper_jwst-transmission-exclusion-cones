# Starspots Alone Cannot Explain the JWST Spectrum of WASP-39b: Lean proofs

Dave Goel

Can starspots alone imitate the spectrum of an exoplanet's atmosphere? This repository contains Lean 4 proofs for the paper *Starspots Alone Cannot Explain the JWST Spectrum of WASP-39b* (third edition, [doi:10.5281/zenodo.25326837](https://doi.org/10.5281/zenodo.25326837)). `lake comparator` checks 50 statements: the content of Theorems 1, 2A, 2B, 3A, 3B, 3C and 4, and the certificate for WASP-39b in Appendix F.

## The certificate for WASP-39b

Appendix F of the paper prints the brightness of 87 stellar spectra in five wavelength bins. The table in Section 6.1 prints five depths, five error bars and five weights. The theorem `appendixF_wasp39b_certificate` takes any brightness values, depths and error bars that round to the printed numbers, and any shift of at most 150 ppm of the depths measured with the detector NRS2. It says that no mixture of the 87 spectra, with any hidden area between 0 and 1, stays within five error bars in all five bins.

## The theorems

1. **Theorem 1 (all starspot mixtures at once).** Take any finite, nonempty list of stellar spectra with positive brightness, positive error bars, a tolerance `t ≥ 0`, and bounds `0 < D₀^min ≤ D₀^max < 1` for the hidden area. The question whether some mixture fits within `t` error bars becomes a linear program with a slack variable. The minimal slack is attained, and strong duality holds. Some mixture fits exactly when the minimal slack is zero. Otherwise there are multipliers that exclude all mixtures, and conversely any multipliers with the right signs and the three printed inequalities prove the exclusion.
2. **Theorems 2A and 2B (atmosphere model and offsets).** The isothermal model has an exact symmetry, and unknown radius offsets between detectors become linear variables.
3. **Theorem 3A (a sharp bound for cloudy planets).** The difference between `ln(1 + e^γ τ)` and `Ein(τ)` lies between 0 and `Δ_knee = 0.2264855…` for every optical depth `τ ≥ 0`, and both ends are attained. The digits are proved.
4. **Theorem 3B (uneven atmospheres).** Bounds for a varying scale height, and for finitely many sectors or a probability distribution around the limb.
5. **Theorem 3C (linear program for cloudy atmospheres).** Necessary linear conditions, a rescaling to entries in `[0, 1]`, and certificates that exclude, for one fixed scale height `h > 0`, all cloudy models of the given form without radius offsets.
6. **Theorem 4 (noise and a fixed cone).** A shift by a point of the convex cone cannot increase the distance to the cone. For Gaussian noise with a positive definite covariance matrix, the distance after such a shift rarely exceeds its mean value for pure noise by much. The mean is bounded for independent standard Gaussian noise and a nonempty convex cone, and the largest eigenvalue of the AR(1) correlation matrix is bounded for `0 ≤ ρ < 1`.

None of the 50 statements takes a result from outside as a hypothesis, and no axioms are added. Display `(15)` of Theorem 4 rests on the Gaussian concentration inequality (Borell 1975; Tsirelson, Ibragimov, and Sudakov 1976). Its Lean proof comes from two public libraries, [PaperLib](https://github.com/google-deepmind/formal-papers) and [Tau Ceti](https://github.com/TauCetiProject/TauCeti). The 45 files in [lean/JwstCone/External](lean/JwstCone/External) are shortened copies of their files, and [NOTICE](NOTICE) names the sources.

## What is not proved in Lean

Lean checks the numbers printed in the paper for the certificate, including their rounding. It does not check how these numbers were obtained from the JWST data and the stellar models. Also outside Lean are the bound of 6.1 error bars without shifts, the conditions on the share of cool material, the second transit of WASP-39b, WASP-107b, the remark in Appendix F on a common shift of all five depths, and all fits and simulations. [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) lists every statement with its place in the paper, and the remarks without a Lean statement.

## Files

- [lean/RegistryChallenge.lean](lean/RegistryChallenge.lean): the 50 statements with all their definitions in one file. It imports only Mathlib and leaves the proofs open.
- [lean/RegistrySolution.lean](lean/RegistrySolution.lean) and [lean/comparator.json](lean/comparator.json): the proofs from the library, and the configuration with which `lake comparator` checks them against the statements. It permits only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- [lean/formalization.yaml](lean/formalization.yaml): the description for the registry.
- [lean/README.md](lean/README.md): how to check the proofs. Lean and Mathlib have version `v4.35.0`.

Copyright (C) Dave Goel 2026–now. Licensed under the [Apache License 2.0](LICENSE).
