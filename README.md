# Starspots Alone Cannot Explain Two JWST Spectra of WASP-39b

Dave Goel · [Paper, version 4](https://doi.org/10.5281/zenodo.25586303) · [Proofs in this snapshot](lean/README.md)

## Lean 4 Verification

For the current version on the main branch, see the repository's Lean 4 source: https://github.com/david44hello/paper_jwst-transmission-exclusion-cones/tree/main/lean

The 51 statements checked with lake comparator using nanoda 0.4.32 cover Theorems 1, 2A, 2B, 3A, 3B, 3C and 4 and the Appendix F certificate for the printed numbers, including their rounding. The proofs use only Lean's three standard axioms and assume no external results. Theorem numbers as in version 4 of the paper.

For Theorem 4, Lean constructs a positive semidefinite square root of the positive definite covariance matrix. It proves the Lipschitz estimate and the probability bound (15) directly for the centered Gaussian law. The [earlier Palomar entry](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000084&version=1) at [v3.05](https://github.com/david44hello/paper_jwst-transmission-exclusion-cones/tree/v3.05/lean) has 50 statements. Its Lipschitz estimate and concentration bound take a matrix factor as an input.

Footnote 2 of paper version 4 links to the [v4 tag](https://github.com/david44hello/paper_jwst-transmission-exclusion-cones/tree/v4/lean). That edition took the Borell–TIS inequality as an input for display (15). The v3.05 proof and this folder both prove the Gaussian concentration inequality.

The Appendix F certificate uses the averaged Alderson G395H spectrum. The exclusions for the two Carter et al. spectra in the title are outside Lean. The extraction of the printed values from the JWST data and the stellar models, the other certificates, the fits and the simulations are not formalized. The [Lean guide](lean/README.md) describes the scope and credits PaperLib and Tau Ceti for the files adapted to prove Gaussian concentration.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_jwst-transmission-exclusion-cones/

Copyright (C) Dave Goel 2026–now. Licensed under the [Apache License 2.0](LICENSE).
