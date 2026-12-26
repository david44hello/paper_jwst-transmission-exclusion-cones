# Starspots Alone Cannot Explain Two JWST Spectra of WASP-39b

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v4` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/FALBW.SLTHA  
**Preprint (Zenodo, v4):** https://doi.org/10.5281/zenodo.25586303  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25326837  
**Hexagon Math:** https://hexagonmath.org/2612.04551

## Abstract

Starspots can imitate the signature of an atmosphere in the transmission spectrum of an exoplanet. Fits with two or three stellar temperatures leave open whether a richer mixture of starspots would explain a given spectrum. We test all mixtures from a list of model stellar spectra at once by linear programming, and each failure comes with a proof in exact arithmetic. For WASP-39b we use two JWST spectra by Carter et al. (2024), G395H and PRISM, from two transits. As expected, starspots alone fail. Every mixture of 87 model spectra between 3000 and 6500 K misses some bin of the first spectrum by more than 7.3 error bars, and some bin of the second by more than 6.9, where we leave out the saturated wavelengths. With still cooler spectra a mixture comes within five error bars only if more than a quarter of the disk is cooler than 3000 K. This assumes that the published error bars are adequate. An earlier analysis of the first transit (Alderson et al. 2023) gives 6.16 if we average its data over groups of three bins, but 4.51 in its 344 published bins, so there the test does not decide at our threshold of 5. For WASP-107b, 65 of these spectra give an exclusion as well, but twelve more remove it. We also prove a sharp bound for the transit radius of a planet with opaque clouds.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_jwst-transmission-exclusion-cones/tree/main/lean

The 51 statements checked with lake comparator using nanoda 0.4.32 cover Theorems 1, 2A, 2B, 3A, 3B, 3C and 4 and the Appendix F certificate for the printed numbers, including their rounding. The proofs use only Lean's three standard axioms and assume no external results. Theorem numbers as in version 4 of the paper.

For Theorem 4, Lean constructs a positive semidefinite square root of the positive definite covariance matrix. It proves the Lipschitz estimate and the probability bound (15) directly for the centered Gaussian law. The [earlier Palomar entry](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000084&version=1) at [v3.05](https://github.com/david44hello/paper_jwst-transmission-exclusion-cones/tree/v3.05/lean) has 50 statements. Its Lipschitz estimate and concentration bound take a matrix factor as an input.

Footnote 2 of paper version 4 links to the [v4 tag](https://github.com/david44hello/paper_jwst-transmission-exclusion-cones/tree/v4/lean). That edition took the Borell–TIS inequality as an input for display (15). The v3.05 proof and this folder both prove the Gaussian concentration inequality.

The Appendix F certificate uses the averaged Alderson G395H spectrum. The exclusions for the two Carter et al. spectra in the title are outside Lean. The extraction of the printed values from the JWST data and the stellar models, the other certificates, the fits and the simulations are not formalized. The [Lean guide](lean/README.md) describes the scope and credits PaperLib and Tau Ceti for the files adapted to prove Gaussian concentration.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_jwst-transmission-exclusion-cones/

## Contents

- `paper/jwst_transmission_exclusion_cones_v4.pdf`: the paper (v4, 29 pages).
- `paper/jwst_transmission_exclusion_cones_v4.tex`: its LaTeX source.
- `paper/fig1_tolerances.pdf, paper/fig2_wasp39b.pdf, paper/fig3_knee.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `lean/README.md` and `lean/CLAIM_MAP.tsv`: what is proved, and where it stands in the paper.
- `lean/RegistryChallenge.lean`: the statements for `lake comparator`.
- To check the Lean files, run `sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS`, then `(cd lean && bash scripts/check.sh)`.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors (see `NOTICE`). Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_jwst-transmission-exclusion-cones/tree/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_jwst-transmission-exclusion-cones/tree/main/timestamps/v2/SHA256SUMS.txt) (43 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 18:15:37 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980967** (`2026-12-20 18:45:50 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_jwst-transmission-exclusion-cones/tree/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_jwst-transmission-exclusion-cones/tree/main/timestamps/v3/SHA256SUMS.txt) (45 files: PDF, TeX source, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-23 01:20:23 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981260** (`2026-12-23 02:16:05 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_jwst-transmission-exclusion-cones/tree/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_jwst-transmission-exclusion-cones/tree/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 03:10:18 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981385** (`2026-12-24 03:40:08 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
