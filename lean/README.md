# Stellar-contamination cones, exponential-lift cloud bounds and terminator sandwiches in Lean

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_jwst-transmission-exclusion-cones).

The mathematical results of Theorems 1, 2A, 2B, 3A, 3B, 3C and 4 of the paper are proved here in
Lean 4. All rows but one use only Lean's standard axioms. Theorem 4's concentration bound takes one
published result as a stated hypothesis: the Borell–TIS inequality for a standard Gaussian vector.

The continuous case of Theorem 3B(2) is proved with the means of τ and of |ln τ| finite. The
observational audit of the paper is a record of computer runs and is not part of this directory.
The [guide](WHAT_TO_READ.md) lists every result with what it takes as given.

## How to verify

Install [Lean via elan](https://lean-lang.org/install/), Git, Bash, Python 3 and GNU coreutils. In
this directory run

```sh
bash scripts/check.sh
```

Lake uses the toolchain and dependencies pinned in this directory. The command checks the statement
hashes, builds the project and checks the axioms of each declaration in
[the map](CLAIM_MAP.tsv) against [AUDIT.md](AUDIT.md). A successful run ends with

```text
PASS Build, source scan and mapped declaration audit.
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0. See [LICENSE](LICENSE).
