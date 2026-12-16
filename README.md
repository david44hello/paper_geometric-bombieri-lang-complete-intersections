# The Geometric Bombieri–Lang Conjecture Proved for Very General Complete Intersections of Large Degree

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1.10` (December 16, 2026)  
**Preprint:** [Hexagon `2612.03057`](https://hexagonmath.org/2612.03057) · [Zenodo Concept DOI `10.5281/zenodo.25306094`](https://doi.org/10.5281/zenodo.25306094) (`v1.10`: [10.5281/zenodo.25306095](https://doi.org/10.5281/zenodo.25306095))

This repository contains the frozen manuscript (`v1.10`), public LaTeX source, figures, and Lean 4 formalization companion (`lean/` and `comparator/`) for *The Geometric Bombieri–Lang Conjecture Proved for Very General Complete Intersections of Large Degree*.

## Summary

We prove the strong geometric Bombieri–Lang conjecture for smooth complete intersections of dimension `n` in projective `N`-space whose degrees sum to at least `N + n + 1` and whose coefficients are very general over the algebraic numbers, including all very general moving hypersurfaces of degree at least `2N`. Over any finitely generated extension of an algebraically closed field of characteristic zero, every rational point on the variety, on any closed subvariety, or on any finite cover comes from constant models normalizing finitely many birationally constant subvarieties; losing `c` independent parameters over the algebraic numbers is allowed if the degree sum increases by `c`. Over a curve, we prove an explicit height bound for every rational point with no exceptional locus, including at the boundary degree.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/geometric_bombieri_lang_v1.10.pdf` | Frozen `v1.10` manuscript PDF (17 pages) |
| `paper/geometric_bombieri_lang.tex` | Public LaTeX source for `v1.10` (with `paper/figures/*.pdf`) |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization companion (`21` unconditional elementary steps, `0` custom axioms) |
| `comparator/` | Frozen statement definitions and `lake comparator` configuration (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, figures, repository metadata, and frozen Lean statement digest |

## Lean 4 Verification Scope

- **Verified declarations (`21` unconditional `PROVED` / `0` `PROVED GIVEN`, `0` custom axioms):** Selected algebraic steps of the proofs in Sections 1–5 — the boundary height argument once the list of sections is given (the bound for the binary form, Gauss's lemma, the root bound, and the height of a point on a line through it), the evaluation kernel of Lemma 2.1, and the degree and genus counts — checked in Lean 4 (`v4.35.0`) with `lake comparator` using `nanoda 0.4.32`.
- **Scope boundary:** Theorems A and B themselves are not formalized.

See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [`lean/AUDIT.md`](lean/AUDIT.md) for the complete statement map and verification details.

## How to Verify

```bash
cd lean
bash scripts/check.sh
```

## License

- Manuscript and figures (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
