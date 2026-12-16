# Kernel axiom audit

Lean reported dependencies for 21 distinct declarations in 20 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 12.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `BombieriLang.sec1_hypersurface_range` | 4 | `Quot.sound`, `propext` |
| `BombieriLang.sec1_monomial_count` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `BombieriLang.sec2_1_evaluation_kernel` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `BombieriLang.sec2_1_tangency` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `BombieriLang.sec2_dimension` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `BombieriLang.sec2_twist_coefficient` | 10 | `propext` |
| `BombieriLang.sec3_1_exponent` | 12 | `Quot.sound`, `propext` |
| `BombieriLang.sec3_no_rational_curves` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `BombieriLang.sec4_height_operations` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `BombieriLang.sec4_scaling` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `BombieriLang.sec4_strict_range` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `BombieriLang.sec5_boundary_point` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `BombieriLang.sec5_gauss_product` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `BombieriLang.sec5_height_chain` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `BombieriLang.sec5_line_point_height` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `BombieriLang.sec5_plucker` | 20 | `Quot.sound`, `propext` |
| `BombieriLang.sec5_point_in_basis` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `BombieriLang.sec5_proportional_list` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `BombieriLang.sec5_restrict_eval` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `BombieriLang.sec5_restrict_height` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `BombieriLang.sec5_root_height` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
