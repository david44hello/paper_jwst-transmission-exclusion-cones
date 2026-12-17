# Starspots Cannot Explain Two JWST Exoplanet Spectra

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)

This repository contains the frozen manuscript (`v1`), public LaTeX source, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Starspots Cannot Explain Two JWST Exoplanet Spectra*.

## Summary

Transmission spectra of exoplanets taken with the James Webb Space Telescope (JWST) are shaped simultaneously by unocculted starspots and faculae (the transit light source effect), clouds and aerosols, and unknown inter-instrument offsets. We construct a convex exclusion framework built on four theorems: geometric containment of the transit chord inside the visible disk turns the rational stellar-contamination model into an always-feasible linear program with zero duality gap and exact-rational Farkas infeasibility certificates; bounded instrument offsets linearize under an exponential lift; and for opaque gray cloud decks, the exact Beer–Lambert radius `H Ein(τ)` never falls more than `H Δ_knee` below `H ln(1 + e^γ_E τ)`, where `Δ_knee = τ* − Ein(τ*) ≈ 0.226486` (`τ* ≈ 1.061414` in closed form via Lambert `W`) is sharp and attained. We also prove strict convexity of `e^Ein(τ)`, bound non-isothermal limbs and heterogeneous terminators, and establish a fixed-cone Gaussian concentration bound. Across sixteen archival JWST spectra of twelve planets, exact rational certificates show that WASP-39b and WASP-107b are incompatible at tolerance `t = 5` with the stated bare-rock or gray-opaque stellar-contamination dictionary, whereas all ten rocky and super-Earth spectra fit within `t ∈ [1.20, 2.46]`, and on K2-18b the joint DMS + DMDS improvement (`2.67`) remains well below `5`.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/jwst_transmission_exclusion_cones_v1.pdf` | Frozen `v1` manuscript PDF (21 pages) |
| `paper/jwst_transmission_exclusion_cones.tex` | Public LaTeX source for `v1` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`43` mapped declarations across `23` `.lean` files, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`43` mapped declarations: `42` proved directly — including linear-programming strong duality, the 20-digit `γ_E` enclosure, and the continuous case of Theorem 3B(2) with finite means of `τ` and `|ln τ|` — and `1` proved given the Borell–TIS inequality in display (15) of Theorem 4, `0` custom axioms; the archival JWST runs of Sections 5–7 remain in paper):** We verify in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`), checked with `lake comparator` using `nanoda 0.4.32`, the mathematical content of Theorems 1, 2A, 2B, 3A, 3B, 3C, and 4 from Lean's three standard axioms and, for display (15) of Theorem 4 only, the Borell–TIS inequality as an explicit hypothesis. The archival audit of Sections 5–7 is a record of computer runs and remains outside the formalization. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
