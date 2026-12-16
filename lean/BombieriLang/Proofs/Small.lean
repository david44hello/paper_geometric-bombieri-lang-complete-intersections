-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BombieriLang.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Arithmetic and algebraic steps

Proofs of the counting and arithmetic steps of §§1–5 and of the Plücker identities of §5.
-/

public section

namespace BombieriLang

theorem sec1_hypersurface_range_proof (N n d : ℕ) (hn : n + 1 = N) :
    0 ≤ (d : ℤ) - N - n - 1 ↔ 2 * N ≤ d := by
  subst hn
  constructor <;> intro h <;> omega

theorem sec1_monomial_count_proof (m e : ℕ) (_hm : 1 ≤ m) :
    (Finset.Nat.antidiagonalTuple m e).card = (m + e - 1).choose e := by
  classical
  have e1 : Sym (Fin m) e ≃ (Finset.Nat.antidiagonalTuple m e) :=
    (Sym.equivNatSumOfFintype (Fin m) e).trans
      (Equiv.subtypeEquivRight fun P => Finset.Nat.mem_antidiagonalTuple.symm)
  rw [← Fintype.card_coe, ← Fintype.card_congr e1, Sym.card_sym_eq_choose, Fintype.card_fin]

theorem sec2_dimension_proof (N s : ℕ) (hs : s ≤ N) (M : Fin s → ℕ) (hM : ∀ i, 1 ≤ M i) :
    N + ∑ i, (M i - 1) = ∑ i, M i + (N - s) := by
  have h1 : ∑ i, (M i - 1) + s = ∑ i, M i := by
    have hc : ∑ i : Fin s, (M i - 1 + 1) = ∑ i, M i :=
      Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hM i)
    rw [← hc, Finset.sum_add_distrib]
    simp
  omega

theorem sec2_twist_coefficient_proof (M n r b D N c ε : ℤ) (hc : c = M - r)
    (hε : ε = D - N - n - 1 - c) :
    M + n - r - D + N + 1 = -ε ∧ M + n - (r + b) - D + N + 1 = -ε - b := by
  subst hε
  subst hc
  constructor <;> ring

theorem sec2_1_tangency_proof {R σ : Type*} [CommRing R] (x : σ → R) (I : σ →₀ ℕ) (j h : σ) :
    x j * MvPolynomial.eval x (MvPolynomial.monomial (I + Finsupp.single h 1) (1 : R)) =
      x h * MvPolynomial.eval x (MvPolynomial.monomial (I + Finsupp.single j 1) (1 : R)) := by
  simp only [MvPolynomial.eval_monomial, one_mul]
  rw [Finsupp.prod_add_index' (fun a => pow_zero (x a)) (fun a b c => pow_add (x a) b c),
    Finsupp.prod_add_index' (fun a => pow_zero (x a)) (fun a b c => pow_add (x a) b c),
    Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp)]
  ring

theorem sec3_1_exponent_proof (M n r b : ℤ) (hb : b ≤ n) (hc : 0 ≤ M - r) :
    M + n - (r + b) = n + (M - r) - b ∧ M - r ≤ M + n - (r + b) ∧ 0 ≤ M + n - (r + b) := by
  refine ⟨by ring, by omega, by omega⟩

theorem sec3_no_rational_curves_proof (g : ℕ) (ε δ : ℤ) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (h12 : (ε + 1) * δ ≤ 2 * (g : ℤ) - 2) : 2 ≤ g := by
  have h1 : (1 : ℤ) ≤ 2 * (g : ℤ) - 2 := by nlinarith
  omega

theorem sec4_strict_range_proof (g : ℕ) (H ε hx degM : ℝ) (hε : 0 < ε) (h0 : 0 ≤ degM)
    (hM : degM = (2 * g - 2) + (H - ε * hx) ∨ degM = H - ε * hx) :
    degM ≤ H + max (2 * (g : ℝ) - 2) 0 - ε * hx ∧
      hx ≤ (H + max (2 * (g : ℝ) - 2) 0) / ε := by
  have hmax1 := le_max_left (2 * (g : ℝ) - 2) 0
  have hmax2 := le_max_right (2 * (g : ℝ) - 2) 0
  have h1 : degM ≤ H + max (2 * (g : ℝ) - 2) 0 - ε * hx := by
    rcases hM with h | h <;> rw [h] <;> linarith
  refine ⟨h1, ?_⟩
  rw [le_div_iff₀ hε]
  linarith

theorem sec5_plucker_proof {R α : Type*} [CommRing R] (x v : α → R) (t : R) (u w j h : α) :
    pluckerP x (fun i => v i + t * x i) j h = pluckerP x v j h ∧
      pluckerP x v u u * pluckerP x v w w - pluckerP x v u w * pluckerP x v w u =
        pluckerP x v u w ^ 2 ∧
      (fun i => pluckerP x v u i) = x u • v - v u • x := by
  unfold pluckerP
  refine ⟨by ring, by ring, ?_⟩
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem sec5_point_in_basis_proof {F α : Type*} [Field F] (x v : α → F) (u w : α)
    (huw : pluckerP x v u w ≠ 0) :
    ∃ s₀ t₀ : F, x = s₀ • (fun i => pluckerP x v u i) + t₀ • (fun i => pluckerP x v w i) := by
  refine ⟨x w / pluckerP x v u w, -x u / pluckerP x v u w, ?_⟩
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  unfold pluckerP at huw ⊢
  field_simp
  ring

theorem sec5_height_chain_proof {s : ℕ} (M ha : Fin s → ℝ) (hM : ∀ j, 1 ≤ M j)
    (hha : ∀ j, 0 ≤ ha j) (g : ℕ) (B : ℝ) (hB : B = ∑ j, M j * ha j + max (2 * (g : ℝ) - 2) 0)
    (i : Fin s) (d dstar : ℕ) (hd : d ≤ dstar) (hx hst hG : ℝ) (h1 : hst ≤ hG)
    (h21 : hG ≤ ha i + d * B) (h2 : hx ≤ hst + B) :
    ha i ≤ B ∧ hx ≤ ha i + (d + 1) * B ∧ hx ≤ (dstar + 2) * B := by
  have hsum : M i * ha i ≤ ∑ j, M j * ha j :=
    Finset.single_le_sum (f := fun j => M j * ha j)
      (fun j _ => mul_nonneg (le_trans zero_le_one (hM j)) (hha j)) (Finset.mem_univ i)
  have hai : ha i ≤ M i * ha i := by nlinarith [hM i, hha i]
  have hmax := le_max_right (2 * (g : ℝ) - 2) 0
  have hB' : ha i ≤ B := by rw [hB]; linarith
  have hB0 : 0 ≤ B := le_trans (hha i) hB'
  have hd' : (d : ℝ) ≤ dstar := by exact_mod_cast hd
  have hdB : (d : ℝ) * B ≤ dstar * B := mul_le_mul_of_nonneg_right hd' hB0
  refine ⟨hB', by linarith, by linarith⟩

end BombieriLang
