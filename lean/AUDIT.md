# Kernel axiom audit

Lean reported dependencies for 51 distinct declarations in 51 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 8.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `JwstCone.appendixF_wasp39b_certificate` | 52 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.eq1_brightness_example` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.eq1_containment_iff` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.eq7_ein_identity` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.eq7_isothermal` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.instrument_slab` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.remark_L2_nonconvex` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.rms_integral` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.slab_contacts` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm1_charnes_cooper` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm1_farkas` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm1_farkas_of_pos` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm1_feasible` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm1_strong_duality` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm1_tStar_attained` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm1_within_iff` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm2A_gauge` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm2B_additive_box` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm2B_lifting` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm3A_digits` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm3A_kneeGap` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm3A_lambertW` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm3A_lower_factor` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm3A_perspective` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm3A_phi_deriv` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm3A_phi_slope_zero` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm3A_phi_strict` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm3A_root_unique` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm3A_slab` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm3B1_nonisothermal` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm3B2_lifted` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm3B2_measure` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm3B2_measure_rms` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm3B2_rms` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm3B2_sandwich` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm3C_cloud_exclusion` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm3C_equilibration` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm3C_equilibration_bounds` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm3C_lift` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm3C_printed_shifts` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm3C_sign` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm3C_slab_farkas` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm3C_slab_necessary` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm4_ar1` | 50 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm4_ar1_eigenvalue` | 49 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm4_concentration` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm4_cone_shift` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm4_from_covariance` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm4_iid_mean` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm4_lipschitz` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `JwstCone.thm4_numbers` | 51 | `Classical.choice`, `Quot.sound`, `propext` |
