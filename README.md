# Starspots Cannot Explain Two JWST Exoplanet Spectra

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v2` (December 20, 2026 — Page-1 Lean verification summary update, mathematics and Lean source unchanged; first version December 17, 2026)  
**Preprint:** [Zenodo (`v2`): 10.5281/zenodo.25459082](https://doi.org/10.5281/zenodo.25459082) · [Zenodo (latest version): 10.5281/zenodo.25326837](https://doi.org/10.5281/zenodo.25326837) · [Hexagon Math (`v1`): hexagon:2612.04551v1](https://hexagonmath.org/2612.04551v1) · [Timestamp proofs on `main`](https://github.com/david44hello/paper_jwst-transmission-exclusion-cones/tree/main/timestamps)

This repository contains the frozen manuscript ([`paper/jwst_transmission_exclusion_cones_v2.pdf`](paper/jwst_transmission_exclusion_cones_v2.pdf), `v2`), public LaTeX source ([`paper/jwst_transmission_exclusion_cones_v2.tex`](paper/jwst_transmission_exclusion_cones_v2.tex)), and Lean 4 formalization companion (`lean/` and `comparator/`) for *Starspots Cannot Explain Two JWST Exoplanet Spectra*.

## Summary

Transmission spectra of exoplanets taken with the James Webb Space Telescope (JWST) are shaped simultaneously by unocculted starspots and faculae (the transit light source effect), clouds and aerosols, and unknown inter-instrument offsets. We construct a convex exclusion framework built on four theorems: geometric containment of the transit chord inside the visible disk turns the rational stellar-contamination model into an always-feasible linear program with zero duality gap and exact-rational Farkas infeasibility certificates; bounded instrument offsets linearize under an exponential lift; and for opaque gray cloud decks, the exact Beer–Lambert radius `H Ein(τ)` never falls more than `H Δ_knee` below `H ln(1 + e^γ_E τ)`, where `Δ_knee = τ* − Ein(τ*) ≈ 0.226486` (`τ* ≈ 1.061414` in closed form via Lambert `W`) is sharp and attained. We also prove strict convexity of `e^Ein(τ)`, bound non-isothermal limbs and heterogeneous terminators, and establish a fixed-cone Gaussian concentration bound. Across sixteen archival JWST spectra of twelve planets, exact rational certificates show that WASP-39b and WASP-107b are incompatible at tolerance `t = 5` with the stated bare-rock or gray-opaque stellar-contamination dictionary, whereas all ten rocky and super-Earth spectra fit within `t ∈ [1.20, 2.46]`, and on K2-18b the joint DMS + DMDS improvement (`2.67`) remains well below `5`. The main results are verified in Lean.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/jwst_transmission_exclusion_cones_v2.pdf` | Frozen `v2` manuscript PDF (21 pages, MD5 `e39db895f1eaa6d6b3b9918af910cd5e`) |
| `paper/jwst_transmission_exclusion_cones_v2.tex` | Public LaTeX source for `v2` (MD5 `85bf178716cb458158d3cd2f0baf8a21`) |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`43` declarations across `23` `.lean` files, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, Lean files, and repository metadata |

Timestamp proofs (RFC 3161 and OpenTimestamps) are archived on `main` under [`timestamps/`](https://github.com/david44hello/paper_jwst-transmission-exclusion-cones/tree/main/timestamps).

## Lean 4 Verification Scope

The main results are verified in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) given the stated hypotheses described below, checked with `lake comparator` using `nanoda 0.4.32`. Theorems `1`, `2A`, `2B`, `3A`, `3B` (including the continuous `M = ∞` case with finite `E_w[τ]` and `E_w[|ln τ|]`), `3C`, and `4` are proved in Lean 4 from Lean's three standard axioms with zero custom axioms (`42` unconditional declarations — including linear-programming strong duality and the 20-digit `γ_E` enclosure — plus `1` conditional declaration taking the Borell–TIS inequality as an explicit hypothesis for display `(15)` of Theorem `4` only; `43` declarations total). The archival twelve-planet JWST audit, solver and verifier runs, observing-design simulations of Sections `5–7`, and the `~4.48σ` and `√Δχ²` remarks lie outside the Lean formalization. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem cross-references.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–present. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–present. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (43 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 18:15:37 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980967** (`2026-12-20 18:45:50 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
