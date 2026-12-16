-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Definitions

Shared definitions for the Lean statements of the paper
*The geometric Bombieri–Lang conjecture for very general complete intersections in every
dimension*.

* `pluckerP x v j h = x_j v_h - x_h v_j` is the skew array (18) of the line through `x` and `v`.
* A homogeneous form of degree `d` in the coordinates `α` is written `F = ∑_j a_j ∏_{k<d} y_{m(j,k)}`
  with coefficients `a : ι → K` and monomials `m : ι → Fin d → α`; `formEval a m y` is its value at
  `y`. For the two rows `p (·, 0)` and `p (·, 1)` of a `2 × α` matrix `p`, `restrictLine a m p` is
  the polynomial `F(X p(·,0) + p(·,1))` in one variable: the binary form
  `G(S, T) = F(S p^{(1)} + T p^{(2)})` of (20) in the chart `[S : T] = [X : 1]`.
-/

@[expose] public section

namespace BombieriLang

/-- The skew array `P_{jh} = x_j v_h - x_h v_j` of (18). -/
def pluckerP {R α : Type*} [CommRing R] (x v : α → R) (j h : α) : R :=
  x j * v h - x h * v j

/-- The value `∑_j a_j ∏_{k<d} y_{m(j,k)}` of a degree-`d` form at `y`. -/
def formEval {K α ι : Type*} [CommRing K] [Fintype ι] {d : ℕ} (a : ι → K) (m : ι → Fin d → α)
    (y : α → K) : K :=
  ∑ j, a j * ∏ k, y (m j k)

/-- The restriction `F(X p(·,0) + p(·,1))` of the form `∑_j a_j ∏_{k<d} y_{m(j,k)}` to the line
spanned by the two rows of `p`, as a polynomial in `X` (the binary form (20) in the chart `T = 1`). -/
noncomputable def restrictLine {K α ι : Type*} [CommRing K] [Fintype ι] {d : ℕ} (a : ι → K)
    (m : ι → Fin d → α) (p : α × Fin 2 → K) : Polynomial K :=
  ∑ j, Polynomial.C (a j) *
    ∏ k, (Polynomial.C (p (m j k, 0)) * Polynomial.X + Polynomial.C (p (m j k, 1)))

end BombieriLang
