# Starspots Alone Cannot Explain the JWST Spectrum of WASP-39b

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))
**Version:** `v3` (2026-12-23, 01:25 UTC)
**Preprint:** [Zenodo (`v3`)](https://doi.org/10.5281/zenodo.25548361) · [latest version (Zenodo)](https://doi.org/10.5281/zenodo.25326837) · [Hexagon 2612.04551](https://hexagonmath.org/2612.04551) · [MathPreprints FALBW.SLTHA](https://mathpreprints.org/FALBW.SLTHA)
**GitHub release tag:** [`v3`](https://github.com/david44hello/paper_jwst-transmission-exclusion-cones/tree/v3)

[Read the `v3` paper](paper/jwst_transmission_exclusion_cones_v3.pdf) · [`v3` LaTeX source](paper/jwst_transmission_exclusion_cones_v3.tex)

## Abstract

Starspots can imitate the signature of an atmosphere in the transmission spectrum of an exoplanet. Fits with two or three stellar temperatures leave open whether a richer mixture of starspots would explain a given spectrum. We test all mixtures from a list of model stellar spectra at once by linear programming, and each failure comes with a proof in exact arithmetic. For the JWST spectrum of WASP-39b between 2.8 and 5.2 µm, every mixture of 87 model spectra between 3000 and 6500 K misses some wavelength bin by more than 6.1 error bars, and by more than 5 if the two detectors may be shifted by up to 150 ppm. A mixture within five error bars would need material cooler than 3000 K on more than a tenth of the stellar disk. A second transit, recorded with a single detector, confirms the exclusion outside the wavelengths where this detector was saturated. So starspots alone do not explain the spectrum of this planet, as expected. For WASP-107b, 65 of these spectra give an exclusion as well, but twelve more remove it. We also prove a sharp bound for the transit radius of a planet with opaque clouds.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_jwst-transmission-exclusion-cones/tree/v3/lean (checked with lake comparator using nanoda 0.4.32). 49 of 50 checked statements are proved unconditionally (Theorems 1, 2A, 2B, 3A, 3B, 3C, Theorem 4 without display (15), and the certificate of Appendix F for the numbers printed there), and 1 (display (15) of Theorem 4) is proved from the Borell–TIS inequality passed as a theorem input (not formalized in Lean, and not a custom Lean axiom). How the printed numbers follow from the JWST data and the stellar models, and all other computations with these data (fits, simulations and the other certificates), are not formalized in Lean.

## Contents

- `paper/jwst_transmission_exclusion_cones_v3.pdf` — the paper, version `v3` (28 pages; MD5 `0cfbdc22f26cd3f22d9b52a74b6a5baf`)
- `paper/jwst_transmission_exclusion_cones_v3.tex` — LaTeX source (MD5 `06c6d6e32b3fe34dc375c3573c559f3e`), with the figures `paper/fig1_tolerances.pdf`, `paper/fig2_wasp39b.pdf` and `paper/fig3_knee.pdf`
- `lean/` — Lean 4 formalization; see [`lean/README.md`](lean/README.md) and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv)
- `comparator/` — `lake comparator` challenge; see [`comparator/README.md`](comparator/README.md)
- `CITATION.cff` — citation metadata
- `SHA256SUMS` — checksums of the `v3` release files

Timestamp proofs are on the branch `main` under [`timestamps/`](https://github.com/david44hello/paper_jwst-transmission-exclusion-cones/tree/main/timestamps).

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–present. All rights reserved.
- Lean 4 formalization, comparator configuration and repository documentation: Copyright (C) Dave Goel 2026–present. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_jwst-transmission-exclusion-cones/tree/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_jwst-transmission-exclusion-cones/tree/main/timestamps/v2/SHA256SUMS.txt) (43 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 18:15:37 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980967** (`2026-12-20 18:45:50 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_jwst-transmission-exclusion-cones/tree/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_jwst-transmission-exclusion-cones/tree/main/timestamps/v3/SHA256SUMS.txt) (45 files: PDF, TeX source, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-23 01:20:23 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981260** (`2026-12-23 02:16:05 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
