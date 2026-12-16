# What to read

This folder proves in Lean 4 selected steps of the proofs of Theorems A and B that can be stated with Lean's mathematical library (Mathlib). Theorems A and B themselves are not formalized: they concern projective varieties over function fields, absolute differential forms on the universal incidence variety, line bundles and their degrees, varieties of general type and rigidity of rational maps, and this folder does not construct these objects. Every Lean theorem here is proved outright, with its hypotheses stated in full. No result of another paper is assumed, and the Lean files contain no axioms of their own.

The paper's claims are listed in [CLAIM_MAP.tsv](CLAIM_MAP.tsv): the Lean theorem for each formalized step, or what is outside the formalization. The statements are in [BombieriLang/Paper/Statements.lean](BombieriLang/Paper/Statements.lean) and the shared definitions in [BombieriLang/Defs.lean](BombieriLang/Defs.lean). [AUDIT.md](AUDIT.md) lists the axioms Lean reports for each theorem: only `propext`, `Classical.choice` and `Quot.sound`.

## Heights

The height statements use Mathlib's `Height.logHeight` on a field `K` with admissible absolute values, that is, a family of absolute values satisfying the product formula. The results on Gauss's lemma, the root bound, the height of the binary form, the point on the line and the joined boundary bound assume that the family has no archimedean members (`Height.totalWeight K = 0`); scaling, the operations on tuples and the proportional list hold for every admissible family. For the function field k(C) of a smooth projective curve, the absolute values |z|_v = exp(−ord_v z) at all places v of C form such a family, and `logHeight` of a nonzero tuple is then the height h_C of (13). This identification is the paper's normalization; it is not formalized here. The Lean statements hold for every such family.

## Proved

- `sec1_hypersurface_range` (§1 and abstract): for n + 1 = N, d − N − n − 1 ≥ 0 if and only if d ≥ 2N (hypersurfaces, c = 0).
- `sec1_monomial_count` (§1, (1); also §7): for m ≥ 1 there are C(m + e − 1, e) exponent tuples in m variables of total degree e; for m = N + 1 this is M_i + 1 = C(N + d_i, d_i).
- `sec2_dimension` (§2): for s ≤ N and M_i ≥ 1, N + Σ(M_i − 1) = Σ M_i + (N − s), the dimension M + n of U.
- `sec2_twist_coefficient` (§2, (9)): with c = M − r and ε = D − N − n − 1 − c, the coefficient M + n − q − D + N + 1 of L is −ε for q = r and −ε − b for q = r + b.
- `sec2_1_tangency` (Lemma 2.1): over a commutative ring, x_j x^{I+e_h} = x_h x^{I+e_j}, so the two monomials obtained by differentiating along (8) cancel.
- `sec2_1_evaluation_kernel` (Lemma 2.1): over a field, for x ≠ 0 and d ≥ 1, a homogeneous polynomial of degree d vanishes at x if and only if it lies in the span of the products X^I (x_j X_h − x_h X_j) with deg I = d − 1.
- `sec3_1_exponent` (Proposition 3.1): for b ≤ n and c = M − r ≥ 0, M + n − r − b = n + c − b ≥ c ≥ 0.
- `sec3_no_rational_curves` (§3, after (12)): if 2g − 2 ≥ (ε + 1)δ with ε ≥ 0 and δ > 0 (δ = deg f*L), then g ≥ 2; in particular there are no rational curves and no lines. Inequality (12) itself is not formalized.
- `sec4_scaling` and `sec4_height_operations` (§4, (13)): for any field with admissible absolute values, scaling a tuple by a nonzero constant does not change its height, and reindexing (dropping or repeating entries), changing signs and adjoining zeros do not increase it.
- `sec4_strict_range` (§4 and Theorem B for ε > 0): for ε > 0, if deg 𝓜 ≥ 0 and deg 𝓜 is 2g − 2 + (H − ε h) or H − ε h, then deg 𝓜 ≤ B − ε h with B = H + max(2g − 2, 0), and h ≤ B/ε.
- `sec5_proportional_list` (§5, first case): if a list L = c x with c ≠ 0 has height at most B, then h(x) ≤ B.
- `sec5_plucker` (§5, (18)–(19)): P_{jh} = x_j v_h − x_h v_j does not change when t x is added to v; the rows p⁽¹⁾ = (P_{um})_m and p⁽²⁾ = (P_{wm})_m have minor P_{uw}² in columns u, w; and p⁽¹⁾ = x_u v − v_u x.
- `sec5_point_in_basis` (§5): over a field, if P_{uw} ≠ 0 then x = s₀ p⁽¹⁾ + t₀ p⁽²⁾ for some s₀, t₀.
- `sec5_restrict_eval` (§5, (20)): the one-variable polynomial `restrictLine a m p` takes at t the value F(t p⁽¹⁾ + p⁽²⁾) of the form F = Σ_j a_j Π_k y_{m(j,k)}: it is the binary form G(S, T) = F(S p⁽¹⁾ + T p⁽²⁾) in the chart T = 1.
- `sec5_gauss_product` (§5, before (22)): with no archimedean absolute values, the height of the coefficients of a product of two nonzero polynomials is the sum of the heights of their coefficients (Gauss's lemma at each place, summed).
- `sec5_root_height` (§5, (22), first line; also Lemma 6.2): with no archimedean absolute values, a root t of a nonzero polynomial gives a point [t : 1] of height at most the height of the coefficients.
- `sec5_restrict_height` (§5, (21)): with no archimedean absolute values, if the 2 × α matrix p is nonzero and G = `restrictLine a m p` is nonzero, the coefficients of G have height at most h(a) + d h(p), with h(p) the joint height of the two rows.
- `sec5_line_point_height` (§5, (22)): with no archimedean absolute values, if p ≠ 0 and G ≠ 0, every point x = s p⁽¹⁾ + t p⁽²⁾ with (s, t) ≠ (0, 0) at which the form vanishes has h(x) ≤ h(a) + (d + 1) h(p).
- `sec5_boundary_point` (§5, second case, (18)–(22) joined): with no archimedean absolute values, if the array P_{jh} = x_j v_h − x_h v_j has height at most B, P_{uw} ≠ 0, the form with coefficients a, h(a) ≤ B, vanishes at x, and its restriction to the line with rows (P_{um})_m and (P_{wm})_m is nonzero, then h(x) ≤ h(a) + (d + 1)B ≤ (d + 2)B.
- `sec5_height_chain` (§5, (22), and Theorem B for ε = 0): with B = Σ_j M_j h(a_j) + max(2g − 2, 0), M_j ≥ 1 and h(a_j) ≥ 0, one has h(a_i) ≤ B; and h([s₀:t₀]) ≤ h(G) ≤ h(a_i) + d_i B together with h(x) ≤ h([s₀:t₀]) + B give h(x) ≤ h(a_i) + (d_i + 1)B ≤ (d_* + 2)B for d_i ≤ d_*.

In `sec5_restrict_height`, `sec5_line_point_height` and `sec5_boundary_point` the restriction G is assumed nonzero; the evaluation identity `sec5_restrict_eval` does not need it. In the paper this is the choice of an equation, possibly with another index than in (18), whose restriction is nonzero because no line lies in X, by (12); no Lean statement derives it.

## Not formalized

Theorems A and B as stated; the smoothness and dimension of U and the adjunction formula (7); the generation of the twisted tangent bundle in Lemma 2.1 and the contraction isomorphism (9); the exact sequences (10)–(11), Proposition 3.1 and inequality (12); general type and the absence of images of abelian varieties (§3); the lists of sections (14)–(16) and their degrees, including (16) at ε = 0; the alternating form of §5 that produces the lists; and §§6–10 (geometric generic curves, finite morphisms, parameter spaces, rigidity, descent, normalizations), apart from the root bound used in Lemma 6.2 and the monomial count used in §7. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) names, for each, what is outside the formalization.

## Where Lean takes another route

The Lean statements quantify over all data with the stated properties, so several are more general than the printed steps: the height results hold for every field with admissible absolute values and no archimedean ones; a form of degree d is given by any list of coefficients and monomials (a monomial is a list of d variables, repetitions allowed); and the evaluation kernel holds over any field for any finite set of variables. The binary form (20) is treated in the chart T = 1; the point at infinity of the line is covered by `sec5_line_point_height`, which allows every (s, t) ≠ (0, 0).

## Comparing the statements

The folder [comparator](../comparator) holds `Challenge.lean`, which states the 21 theorems of `BombieriLang/Paper/Statements.lean` with their proofs left open, and `comparator.json`, which lists them and permits only the axioms `propext`, `Classical.choice` and `Quot.sound`. `lake comparator` checks that each listed theorem is proved in the library with exactly the challenge's statement and only those axioms. [comparator/README.md](../comparator/README.md) gives the commands.

## How this release was checked

All checks below ran on the same Lean files, with Lean 4.35.0 and Mathlib for Lean 4.35.0.

- `bash scripts/check.sh` from an empty build: exit 0, with the three lines given in [README.md](README.md).
- `#print axioms` for each of the 21 theorems: only `propext`, `Classical.choice` and `Quot.sound` (three of them use only `propext` and `Quot.sound`, and one uses only `propext`), as in [AUDIT.md](AUDIT.md); [PrintAxioms.lean](PrintAxioms.lean) repeats nine of them.
- The Lean kernel replayed the six modules containing declarations. The root module contains imports only.
- The export of the whole library (19,497 declaration records including dependencies) was checked by seven checker runs: `leanchecker`, `leanchecker-paranoid`, `lean4lean`, `con-leche` and `con-ron` (verified mode), NanoDa 0.4.19 and NanoDa 0.4.32. All seven passed. `lean4lean` and NanoDa count quotient and inductive declarations differently, so their record counts differ.
- `lake comparator` on the 21 theorems: four runs, standard and `--paranoid`, once with the NanoDa 0.4.19 bundled with the comparator and once with NanoDa 0.4.32. All four ended with `Your solution is okay!`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
