<!-- LIVE-LINKS-START -->
**Lean 4 and nanoda checked these proofs. Comparator checked the statements against the proofs. The earlier proof is registered on Palomar as [PALOMAR-2026-12-24-000084](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000084&version=1).**

The 51 statements use only Lean's three standard axioms, with no external results assumed. The earlier [v3.05 proof](https://github.com/david44hello/paper_jwst-transmission-exclusion-cones/tree/v3.05/lean) had 50 statements. Two take a covariance factor as input. The new statement supplies that factor for positive definite covariance.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda | an independent proof checker agrees with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | the earlier proof at the v3.05 tag was also checked by con-ron | registered December 24, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_jwst-transmission-exclusion-cones/
<!-- LIVE-LINKS-END -->

# Starspots Alone Cannot Explain Two JWST Spectra of WASP-39b

Theorem numbers as in version 4 of the paper.

[Paper, version 4](https://doi.org/10.5281/zenodo.25586303) · [Main repository](https://github.com/david44hello/paper_jwst-transmission-exclusion-cones)

This folder proves **51 statements** in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`): the content of Theorems 1, 2A, 2B, 3A, 3B, 3C and 4, and the certificate for WASP-39b in Appendix F. None of them takes a result from outside as a hypothesis, and no axioms are added. The linear programming duality theorem (`lpStrongDuality`), the 20 digits of Euler's constant (`gamma_enclosure`) and the Gaussian concentration inequality for Lipschitz functions (`gaussian_concentration`; Borell 1975; Tsirelson, Ibragimov, and Sudakov 1976) are proved here as well. The proof of the last one comes from two public libraries, [PaperLib](https://github.com/google-deepmind/formal-papers) and [Tau Ceti](https://github.com/TauCetiProject/TauCeti). The 45 files in [JwstCone/External](JwstCone/External) are shortened copies of their files, adapted to Lean `v4.35.0`, and [NOTICE](../NOTICE) names the sources.

Footnote 2 of paper version 4 links to the [v4 tag](https://github.com/david44hello/paper_jwst-transmission-exclusion-cones/tree/v4/lean). That edition took the Borell–TIS inequality as an input for display (15). The v3.05 proof and this folder both prove the Gaussian concentration inequality.

**Theorem 4.** In positive dimension, `thm4_from_covariance` starts with a positive definite covariance matrix and a point in a convex cone. Lean constructs a positive semidefinite factor, proves that it sends standard Gaussian noise to the centered Gaussian law with that covariance, and proves the Lipschitz estimate and (15). The bound on the mean distance by the square root of the dimension is formalized for the identity covariance only.

**The certificate for WASP-39b (`appendixF_wasp39b_certificate`).** Appendix F of the paper gives the certificate for the averaged G395H spectrum. It prints the brightness of 87 stellar spectra in five wavelength bins. The table in Section 6.1 prints five depths, five error bars and five weights. The theorem takes any brightness values, depths and error bars that round to the printed numbers, and any shift of at most 150 ppm of the depths measured with the detector NRS2. It says that no mixture of the 87 spectra, with any hidden area between 0 and 1, stays within five error bars in all five bins. The proof applies `thm1_farkas` with the printed weights and puts the shift into the error bars (150 = 5 · 30). Two inequalities between natural numbers then remain for each spectrum, and the kernel evaluates them.

Lean checks the printed numbers, including their rounding. It does not check how these numbers were obtained from the JWST data and the stellar models. Also outside Lean are both Carter et al. spectra behind the title, all other certificates, the bound of 6.1 error bars without shifts, the conditions on the share of cool material, the second transit of WASP-39b, WASP-107b, the remark in Appendix F on a common shift of all five depths, and all fits and simulations.

The comparison gives real multipliers and the attained infimum. It does not separately give the rational certificate refinement or the min–max formula. The continuous mean-radius calculation is inside the proof. The square-root form of the AR(1) estimate uses symmetry to define the largest eigenvalue. A separate statement bounds each real eigenvalue without a symmetry input.

[The guide](WHAT_TO_READ.md) explains the definitions and the scope of each theorem. It links to the claim map and the kernel axiom report.

`RegistryChallenge.lean` states the 51 theorems together with all their definitions. It imports only Mathlib and leaves the proofs open. `RegistrySolution.lean` imports the library, which proves them.

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It checks the digests of the statement files, scans the Lean sources (open proofs may stand only in `RegistryChallenge.lean`), builds the library and the two registry files, and compares the axiom reports with [AUDIT.md](AUDIT.md). It ends with:

       Audited 51 distinct declarations across 51 mapped rows (8 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

3. To compare the proofs with the 51 statements of `RegistryChallenge.lean`, run

       export PATH="$(lean --print-prefix)/bin:$PATH"
       lake comparator --config=comparator.json

   It ends with `Your solution is okay!`. The first line puts the checker `nanoda` on the path, which is part of the Lean toolchain.

4. `lake env lean PrintAxioms.lean` prints the 51 statements and their axioms.

Copyright (C) Dave Goel 2026–now. Licensed under the [Apache License 2.0](LICENSE).
