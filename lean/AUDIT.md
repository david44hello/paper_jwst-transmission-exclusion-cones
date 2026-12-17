# Kernel axiom audit

Lean reported dependencies for 43 distinct declarations in 43 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 8.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `JwstCone.eq1_brightness_example` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.eq1_containment_iff` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.eq7_ein_identity` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.eq7_isothermal` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.remark_L2_nonconvex` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm1_charnes_cooper` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm1_farkas` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm1_feasible` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm1_strong_duality` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm1_tStar_attained` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm1_within_iff` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm2A_gauge` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm2B_additive_box` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm2B_lifting` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm3A_digits` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm3A_kneeGap` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm3A_lambertW` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm3A_lower_factor` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm3A_perspective` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm3A_phi_deriv` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm3A_phi_slope_zero` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm3A_phi_strict` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm3A_root_unique` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm3A_slab` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm3B1_nonisothermal` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm3B2_lifted` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm3B2_measure` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm3B2_rms` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm3B2_sandwich` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm3C_equilibration` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm3C_equilibration_bounds` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm3C_lift` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm3C_printed_shifts` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm3C_sign` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm3C_slab_farkas` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm3C_slab_necessary` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm4_ar1` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm4_ar1_eigenvalue` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm4_concentration` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm4_cone_shift` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm4_iid_mean` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm4_lipschitz` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm4_numbers` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
