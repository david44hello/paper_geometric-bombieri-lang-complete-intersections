-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BombieriLang.Defs
public import BombieriLang.Proofs.Boundary
public import BombieriLang.Proofs.EvaluationKernel
public import BombieriLang.Proofs.Small
public import BombieriLang.Proofs.Heights
public import Mathlib.NumberTheory.Height.MvPolynomial
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal

/-!
# Statements

One theorem per formalized claim of the paper
*The geometric Bombieri–Lang conjecture for very general complete intersections in every
dimension*. Each docstring names the section of the paper. Theorems A and B concern varieties over
function fields, absolute differential forms, line bundles on curves and rigidity of maps, which
are beyond Lean's library; `CLAIM_MAP.tsv` records what is outside the formalization.

Heights are Mathlib's `Height.logHeight` on a field with admissible absolute values. For a function
field `k(C)` the absolute values are `|z|_v = e^{-ord_v z}` at the places `v` of `C`, all
nonarchimedean (`Height.totalWeight K = 0`), and `logHeight` is the height `h_C` of (13).
-/

@[expose] public section

open Height Polynomial

namespace BombieriLang

/-! ## §1 Introduction -/

/-- §1 and abstract. For a hypersurface (`s = 1`, `n = N - 1`) with `c = 0`, the condition
`ε = d - N - n - 1 ≥ 0` is `d ≥ 2N`. -/
theorem sec1_hypersurface_range (N n d : ℕ) (hn : n + 1 = N) :
    0 ≤ (d : ℤ) - N - n - 1 ↔ 2 * N ≤ d :=
  sec1_hypersurface_range_proof N n d hn

/-- §1, (1); also §7. There are `C(m + e - 1, e)` monomials of degree `e` in `m ≥ 1` variables;
for `m = N + 1` this is `M_i + 1 = C(N + d_i, d_i)`. -/
theorem sec1_monomial_count (m e : ℕ) (hm : 1 ≤ m) :
    (Finset.Nat.antidiagonalTuple m e).card = (m + e - 1).choose e :=
  sec1_monomial_count_proof m e hm

/-! ## §2 Absolute forms on the incidence variety -/

/-- §2, before (7). The dimension `N + ∑ (M_i - 1)` of the fibre product of the hyperplane
bundles is `M + n` with `n = N - s`. -/
theorem sec2_dimension (N s : ℕ) (hs : s ≤ N) (M : Fin s → ℕ) (hM : ∀ i, 1 ≤ M i) :
    N + ∑ i, (M i - 1) = ∑ i, M i + (N - s) :=
  sec2_dimension_proof N s hs M hM

/-- §2, after (9). With `c = M - r` and `ε = D - N - n - 1 - c`, the coefficient
`M + n - q - D + N + 1` of `L` in (9) is `-ε` for `q = r` and `-ε - b` for `q = r + b`. -/
theorem sec2_twist_coefficient (M n r b D N c ε : ℤ) (hc : c = M - r)
    (hε : ε = D - N - n - 1 - c) :
    M + n - r - D + N + 1 = -ε ∧ M + n - (r + b) - D + N + 1 = -ε - b :=
  sec2_twist_coefficient_proof M n r b D N c ε hc hε

/-- §2, Lemma 2.1, proof (tangency of (8)). The two monomials obtained by differentiation cancel:
`x_j x^{I + e_h} = x_h x^{I + e_j}`. -/
theorem sec2_1_tangency {R σ : Type*} [CommRing R] (x : σ → R) (I : σ →₀ ℕ) (j h : σ) :
    x j * MvPolynomial.eval x (MvPolynomial.monomial (I + Finsupp.single h 1) (1 : R)) =
      x h * MvPolynomial.eval x (MvPolynomial.monomial (I + Finsupp.single j 1) (1 : R)) :=
  sec2_1_tangency_proof x I j h

/-- §2, Lemma 2.1, proof. For `x ≠ 0` and `d ≥ 1`, a homogeneous polynomial `F` of degree `d`
vanishes at `x` exactly when it lies in the span of the products `X^I (x_j X_h - x_h X_j)` with
`deg I = d - 1`: these span the kernel of evaluation at `x`. -/
theorem sec2_1_evaluation_kernel {K σ : Type*} [Field K] [Fintype σ] [DecidableEq σ] (d : ℕ)
    (hd : 1 ≤ d) (x : σ → K) (hx : x ≠ 0) (F : MvPolynomial σ K) (hF : F.IsHomogeneous d) :
    MvPolynomial.eval x F = 0 ↔
      F ∈ Submodule.span K {P : MvPolynomial σ K | ∃ (I : σ →₀ ℕ) (j h : σ),
        (I.sum fun _ e => e) = d - 1 ∧
          P = MvPolynomial.monomial I 1 *
            (MvPolynomial.C (x j) * MvPolynomial.X h - MvPolynomial.C (x h) * MvPolynomial.X j)} :=
  sec2_1_evaluation_kernel_proof d hd x hx F hF

/-! ## §3 Subvarieties and special loci -/

/-- §3, proof of Proposition 3.1. For `b ≤ n` and `c = M - r ≥ 0`,
`M + n - r - b = n + c - b ≥ c ≥ 0`. -/
theorem sec3_1_exponent (M n r b : ℤ) (hb : b ≤ n) (hc : 0 ≤ M - r) :
    M + n - (r + b) = n + (M - r) - b ∧ M - r ≤ M + n - (r + b) ∧ 0 ≤ M + n - (r + b) :=
  sec3_1_exponent_proof M n r b hb hc

/-- §3, after (12). If `2g - 2 ≥ (ε + 1) deg f^*L` with `ε ≥ 0` and `deg f^*L > 0`, then the
genus is at least two; in particular there are no rational curves, including lines. -/
theorem sec3_no_rational_curves (g : ℕ) (ε δ : ℤ) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (h12 : (ε + 1) * δ ≤ 2 * (g : ℤ) - 2) : 2 ≤ g :=
  sec3_no_rational_curves_proof g ε δ hε hδ h12

/-! ## §4 Height from absolute rank -/

/-- §4, (13). Dropping or repeating entries, changing signs and adjoining zeros do not increase the
height. -/
theorem sec4_height_operations {K ι ι' : Type*} [Field K] [AdmissibleAbsValues K] [Finite ι]
    [Finite ι'] (x : ι → K) (f : ι' → ι) (sgn : ι' → K)
    (hsgn : ∀ β, sgn β = 1 ∨ sgn β = -1 ∨ sgn β = 0) :
    logHeight (fun β => sgn β * x (f β)) ≤ logHeight x :=
  sec4_height_operations_proof x f sgn hsgn

/-- §4, (13). The height does not depend on scaling (product formula). -/
theorem sec4_scaling {K ι : Type*} [Field K] [AdmissibleAbsValues K] [Finite ι] (x : ι → K)
    (c : K) (hc : c ≠ 0) : logHeight (c • x) = logHeight x :=
  sec4_scaling_proof x c hc

/-- §4, (14)–(16) and Theorem B for `ε > 0`. If `deg 𝓜 ≥ 0` and `deg 𝓜` is
`2g - 2 + (H - ε h_C(x))` or `H - ε h_C(x)`, then `deg 𝓜 ≤ B - ε h_C(x)` with
`B = H + max(2g - 2, 0)`, and for `ε > 0`, `h_C(x) ≤ B/ε`. -/
theorem sec4_strict_range (g : ℕ) (H ε hx degM : ℝ) (hε : 0 < ε) (h0 : 0 ≤ degM)
    (hM : degM = (2 * g - 2) + (H - ε * hx) ∨ degM = H - ε * hx) :
    degM ≤ H + max (2 * (g : ℝ) - 2) 0 - ε * hx ∧
      hx ≤ (H + max (2 * (g : ℝ) - 2) 0) / ε :=
  sec4_strict_range_proof g H ε hx degM hε h0 hM

/-! ## §5 Recovering the point at equality -/

/-- §5, (18)–(19). The skew array `P_{jh} = x_j v_h - x_h v_j` does not change when a multiple of
`x` is added to `v`; the rows `p^{(1)} = (P_{um})_m`, `p^{(2)} = (P_{wm})_m` have minor `P_{uw}²` in
columns `u, w`; and `p^{(1)} = x_u v - v_u x` lies in the span of `x, v`. -/
theorem sec5_plucker {R α : Type*} [CommRing R] (x v : α → R) (t : R) (u w j h : α) :
    pluckerP x (fun i => v i + t * x i) j h = pluckerP x v j h ∧
      pluckerP x v u u * pluckerP x v w w - pluckerP x v u w * pluckerP x v w u =
        pluckerP x v u w ^ 2 ∧
      (fun i => pluckerP x v u i) = x u • v - v u • x :=
  sec5_plucker_proof x v t u w j h

/-- §5, after (19). If `P_{uw} ≠ 0`, the point `x` is a combination `s₀ p^{(1)} + t₀ p^{(2)}` of the
basis (19) of the line. -/
theorem sec5_point_in_basis {F α : Type*} [Field F] (x v : α → F) (u w : α)
    (huw : pluckerP x v u w ≠ 0) :
    ∃ s₀ t₀ : F, x = s₀ • (fun i => pluckerP x v u i) + t₀ • (fun i => pluckerP x v w i) :=
  sec5_point_in_basis_proof x v u w huw

/-- §5, (20). The polynomial `restrictLine a m p` is the form restricted to the line:
its value at `t` is `F(t p^{(1)} + p^{(2)})`. -/
theorem sec5_restrict_eval {K α ι : Type*} [CommRing K] [Fintype ι] {d : ℕ} (a : ι → K)
    (m : ι → Fin d → α) (p : α × Fin 2 → K) (t : K) :
    (restrictLine a m p).eval t = formEval a m (fun i => t * p (i, 0) + p (i, 1)) :=
  sec5_restrict_eval_proof a m p t

/-- §5, before (22). At each place the minimum order of coefficients is additive on polynomial
products; summing, heights of forms are additive, with no archimedean error. -/
theorem sec5_gauss_product {K : Type*} [Field K] [AdmissibleAbsValues K]
    (hK : totalWeight K = 0) (P Q : K[X]) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    logHeight (fun i : (P * Q).support => (P * Q).coeff i) =
      logHeight (fun i : P.support => P.coeff i) + logHeight (fun i : Q.support => Q.coeff i) :=
  sec5_gauss_product_proof hK P Q hP hQ

/-- §5, (22) first line; also Lemma 6.2. A root `t` of a nonzero polynomial gives a point `[t : 1]`
of height at most the height of the coefficients. -/
theorem sec5_root_height {K : Type*} [Field K] [AdmissibleAbsValues K] (hK : totalWeight K = 0)
    (P : K[X]) (hP : P ≠ 0) (t : K) (ht : P.eval t = 0) :
    logHeight₁ t ≤ logHeight (fun i : P.support => P.coeff i) :=
  sec5_root_height_proof hK P hP t ht

/-- §5, (21). The coefficients of the binary restriction have height at most
`h_C(a_i) + d_i h_C(p)`, where `h_C(p)` is the joint height of the two rows. -/
theorem sec5_restrict_height {K α ι : Type*} [Field K] [AdmissibleAbsValues K] [Fintype ι]
    [Finite α] {d : ℕ} (hK : totalWeight K = 0) (a : ι → K) (m : ι → Fin d → α)
    (p : α × Fin 2 → K) (hp : p ≠ 0) (hG : restrictLine a m p ≠ 0) :
    logHeight (fun i : (restrictLine a m p).support => (restrictLine a m p).coeff i) ≤
      logHeight a + d * logHeight p :=
  sec5_restrict_height_proof hK a m p hp hG

/-- §5, (22). If the binary restriction of the form to the line is nonzero, every point
`x = s p^{(1)} + t p^{(2)}`, `(s, t) ≠ 0`, on the line at which the form vanishes has height at most
`h_C(a_i) + (d_i + 1) h_C(p)`. -/
theorem sec5_line_point_height {K α ι : Type*} [Field K] [AdmissibleAbsValues K] [Fintype ι]
    [Finite α] {d : ℕ} (hK : totalWeight K = 0) (a : ι → K) (m : ι → Fin d → α)
    (p : α × Fin 2 → K) (hp : p ≠ 0) (hG : restrictLine a m p ≠ 0) (s t : K)
    (hst : (s, t) ≠ (0, 0)) (hx : formEval a m (fun i => s * p (i, 0) + t * p (i, 1)) = 0) :
    logHeight (fun i => s * p (i, 0) + t * p (i, 1)) ≤ logHeight a + (d + 1 : ℝ) * logHeight p :=
  sec5_line_point_height_proof hK a m p hp hG s t hst hx

/-- §5, first case. If a list of height at most `B` is a nonzero multiple of `x`, then
`h_C(x) ≤ B`. -/
theorem sec5_proportional_list {K α : Type*} [Field K] [AdmissibleAbsValues K] [Finite α]
    (x L : α → K) (c : K) (hc : c ≠ 0) (hL : L = c • x) (B : ℝ) (hB : logHeight L ≤ B) :
    logHeight x ≤ B :=
  sec5_proportional_list_proof x L c hc hL B hB

/-- §5, second case, (18)–(22) joined. Let the skew array `P_{jh} = x_j v_h - x_h v_j` have height at
most `B`, with `P_{uw} ≠ 0`, let the form `F` with coefficients `a`, `h_C(a) ≤ B`, vanish at `x`, and
let its restriction to the line with basis `p^{(1)} = (P_{um})_m`, `p^{(2)} = (P_{wm})_m` be nonzero.
Then `h_C(x) ≤ h_C(a) + (d + 1) B ≤ (d + 2) B`. -/
theorem sec5_boundary_point {K α ι : Type*} [Field K] [AdmissibleAbsValues K] [Fintype ι]
    [Fintype α] {d : ℕ} (hK : totalWeight K = 0) (x v : α → K) (u w : α)
    (huw : pluckerP x v u w ≠ 0) (B : ℝ)
    (hP : logHeight (fun jh : α × α => pluckerP x v jh.1 jh.2) ≤ B) (a : ι → K)
    (m : ι → Fin d → α) (ha : logHeight a ≤ B) (hFx : formEval a m x = 0)
    (hG : restrictLine a m (fun ik : α × Fin 2 => pluckerP x v (![u, w] ik.2) ik.1) ≠ 0) :
    logHeight x ≤ logHeight a + (d + 1 : ℝ) * B ∧ logHeight x ≤ (d + 2 : ℝ) * B :=
  sec5_boundary_point_proof hK x v u w huw B hP a m ha hFx hG

/-- §5, (22) last steps and Theorem B for `ε = 0`. With `B = ∑ M_j h(a_j) + max(2g - 2, 0)`,
`M_j ≥ 1` and `h(a_j) ≥ 0`: `h(a_i) ≤ B`; and from `h([s₀:t₀]) ≤ h(G) ≤ h(a_i) + d_i B` and
`h(x) ≤ h([s₀:t₀]) + B`, `h(x) ≤ h(a_i) + (d_i + 1) B ≤ (d_* + 2) B` for `d_i ≤ d_*`. -/
theorem sec5_height_chain {s : ℕ} (M ha : Fin s → ℝ) (hM : ∀ j, 1 ≤ M j) (hha : ∀ j, 0 ≤ ha j)
    (g : ℕ) (B : ℝ) (hB : B = ∑ j, M j * ha j + max (2 * (g : ℝ) - 2) 0) (i : Fin s)
    (d dstar : ℕ) (hd : d ≤ dstar) (hx hst hG : ℝ) (h1 : hst ≤ hG) (h21 : hG ≤ ha i + d * B)
    (h2 : hx ≤ hst + B) :
    ha i ≤ B ∧ hx ≤ ha i + (d + 1) * B ∧ hx ≤ (dstar + 2) * B :=
  sec5_height_chain_proof M ha hM hha g B hB i d dstar hd hx hst hG h1 h21 h2

end BombieriLang
