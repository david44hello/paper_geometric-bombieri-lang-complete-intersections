# Lean proofs: height steps toward the geometric Bombieri–Lang conjecture for very general complete intersections

This folder proves in Lean 4 selected steps of the proofs of the paper's two theorems, stated with Lean's mathematical library: the height argument at the boundary degree (the bound for the binary form, Gauss's lemma, the root bound, and the height of a point on a line through it, also joined into one statement from the skew array of the line), the evaluation kernel and tangency of Lemma 2.1, and the arithmetic of the degree counts, of the genus consequence of (12), and of the final inequalities of Theorem B. The height bounds are taken for a field whose absolute values satisfy the product formula and are all nonarchimedean, as for a function field. Every theorem is proved outright, with its hypotheses stated in full. Theorems A and B themselves are not formalized.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 21 distinct declarations across 20 mapped rows (12 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
