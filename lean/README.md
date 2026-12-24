<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-24-000084](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000084&version=1).**

The formalized main theorems are proved, given cited theorems from the literature (cited inputs and scope exceptions listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 24, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_jwst-transmission-exclusion-cones/
<!-- LIVE-LINKS-END -->

# Starspots Alone Cannot Explain the JWST Spectrum of WASP-39b: Lean proofs

The paper is *Starspots Alone Cannot Explain the JWST Spectrum of WASP-39b* (third edition, [doi:10.5281/zenodo.25326837](https://doi.org/10.5281/zenodo.25326837)), posted on the [main repository](https://github.com/david44hello/paper_jwst-transmission-exclusion-cones).

This folder proves **50 statements** in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`): the content of Theorems 1, 2A, 2B, 3A, 3B, 3C and 4, and the certificate for WASP-39b in Appendix F. Of these, 49 need no result from outside. One, `thm4_concentration` for display `(15)`, takes the Gaussian concentration inequality for Lipschitz functions as the hypothesis `BorellTIS N` (Borell 1975; Tsirelson, Ibragimov, and Sudakov 1976; Bandeira, Boedihardjo, and van Handel, Lemma 4.13, p. 29, `arXiv:2108.06312`). No axioms are added. The linear programming duality theorem (`lpStrongDuality`) and the 20 digits of Euler's constant (`gamma_enclosure`) are proved here as well.

**The certificate for WASP-39b (`appendixF_wasp39b_certificate`).** Appendix F of the paper prints the brightness of 87 stellar spectra in five wavelength bins, with five depths, five error bars and five weights. The theorem takes any brightness values, depths and error bars that round to the printed numbers, and any shift of at most 150 ppm of the depths measured with the detector NRS2. It says that no mixture of the 87 spectra, with any hidden area between 0 and 1, stays within five error bars in all five bins. The proof applies `thm1_farkas` with the printed weights and puts the shift into the error bars (150 = 5 · 30). Two inequalities between natural numbers then remain for each spectrum, and the kernel evaluates them.

Lean checks the numbers printed in Appendix F, including their rounding. It does not check how these numbers were obtained from the JWST data and the stellar models. Also outside Lean are the bound of 6.1 error bars without shifts, the conditions on the share of cool material, the second transit of WASP-39b, WASP-107b, the remark in Appendix F on a common shift of all five depths, and all fits and simulations.

[The guide](WHAT_TO_READ.md) explains the definitions and the scope of each theorem. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) gives the place of each statement in the paper, and [AUDIT.md](AUDIT.md) the axioms that Lean reports. The [comparison](../comparator/README.md) checks the statements against a file that imports only Mathlib.

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It checks the digests of the statement files, scans the Lean sources, builds the library and compares the axiom reports with [AUDIT.md](AUDIT.md). It ends with:

       Audited 50 distinct declarations across 50 mapped rows (8 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

3. `lake env lean PrintAxioms.lean` prints the 50 statements and their axioms.

Copyright (C) Dave Goel 2026–now. Licensed under the [Apache License 2.0](LICENSE).
