# The Geometric Bombieri–Lang Conjecture Proved for Very General Complete Intersections of Large Degree

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/AIDZY.FKQDM  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25560763  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25306094  
**Hexagon:** https://hexagonmath.org/2612.03057  

## Summary

We prove the strong geometric Bombieri–Lang conjecture for smooth complete intersections of dimension `n` in projective `N`-space whose degrees sum to at least `N + n + 1` and whose coefficients are very general over the algebraic numbers, including all very general moving hypersurfaces of degree at least `2N`. Over any finitely generated extension of an algebraically closed field of characteristic zero, every rational point on the variety, on any closed subvariety, or on any finite cover comes from constant models normalizing finitely many birationally constant subvarieties; losing `c` independent parameters over the algebraic numbers is allowed if the degree sum increases by `c`. Over a curve, we prove an explicit height bound for every rational point with no exceptional locus, including at the boundary degree.

## Repository Contents

- `paper/geometric_bombieri_lang_v2.pdf` — Frozen `v2` manuscript PDF (17 pages).
- `paper/geometric_bombieri_lang_v2.tex` — Public LaTeX source for `v2` (with `paper/figures/*.pdf`).
- `lean/`, `comparator/` — Pure-Mathlib Lean 4 formalization companion and `lake comparator` harness (pinned at tag [`v1.10`](https://github.com/david44hello/paper_geometric-bombieri-lang-complete-intersections/tree/v1.10/lean), Apache License 2.0).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_geometric-bombieri-lang-complete-intersections/tree/v1.10/lean (checked with `lake comparator` using `nanoda` 0.4.32). 14 of 21 checked statements are proved unconditionally (the hypersurface degree threshold and monomial counts of Section 1, the dimension, twist-coefficient, tangency, and evaluation-kernel algebra of Section 2 and Lemma 2.1, the exponent arithmetic of Proposition 3.1, the height scaling, tuple-operation, Plücker, basis-representation, and binary-form evaluation identities of Sections 4–5, and the Gauss-lemma and polynomial root-height bounds of Section 5 over a field with admissible absolute values (with no archimedean absolute values for the Gauss and root-height bounds)), and 7 (the genus lower bound of Section 3, the strict-range height bound of Section 4, and the binary-form restriction, line-point, proportional-list, joined boundary-point, and height-chain estimates of Section 5 (with no archimedean absolute values for the restriction, line-point, and joined boundary-point estimates)) are proved from four unformalized intermediate geometric inputs of this paper—the genus inequality (12), the nonnegative-degree line-bundle bounds (14)–(16), bounded proportional and skew recovery lists, and existence of a defining equation with nonzero restriction to the recovered line, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorems A and B themselves, the function-field height normalization for k(C), the incidence-variety geometry and adjunction of Section 2, the differential-form and line-bundle bounds of Sections 3–5, and Sections 6–10 are not formalized as stated.

## License

- Manuscript and figures (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 10:16:07 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981302** (`2026-12-23 10:39:51 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
