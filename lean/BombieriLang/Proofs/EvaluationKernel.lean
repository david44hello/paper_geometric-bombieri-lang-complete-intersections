-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BombieriLang.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Finsupp.Order
import Mathlib.Tactic.Ring

/-!
# The evaluation kernel in a fixed degree

Fix a coordinate `j` with `x j ≠ 0`. Each relation moves one variable in a
monomial into the `j`-th coordinate. After multiplying by the same scalar
`(x j)^d` in every term, only the value at `x` times `X j ^ d` remains.
-/

public section

namespace BombieriLang

open MvPolynomial

variable {K σ : Type*} [Field K]

private noncomputable def relations (x : σ → K) (d : ℕ) : Submodule K (MvPolynomial σ K) :=
  Submodule.span K {P : MvPolynomial σ K | ∃ (I : σ →₀ ℕ) (j h : σ),
    (I.sum fun _ e => e) = d - 1 ∧
      P = monomial I 1 * (C (x j) * X h - C (x h) * X j)}

private lemma move_variable (x : σ → K) (j h : σ) (d n k : ℕ) (I : σ →₀ ℕ)
    (hI : I.degree = n) (hd : n + 1 + k = d) (a : K) :
    C (x j) ^ n * monomial I a * X j ^ k * (C (x j) * X h - C (x h) * X j)
      ∈ relations x d := by
  have hgen : monomial (I + Finsupp.single j k) 1 * (C (x j) * X h - C (x h) * X j)
      ∈ relations x d := by
    refine Submodule.subset_span ⟨I + Finsupp.single j k, j, h, ?_, rfl⟩
    change (I + Finsupp.single j k).degree = d - 1
    rw [map_add, Finsupp.degree_single, hI]
    omega
  have hmul := (relations x d).smul_mem (x j ^ n * a) hgen
  rw [smul_eq_C_mul, C_mul, map_pow, monomial_add_single] at hmul
  rw [show monomial I a = C a * monomial I 1 by rw [C_mul_monomial, mul_one]]
  convert hmul using 1
  ring

/-- `k` variables have already been moved to the pivot. The total degree
stays `d` during induction, so every replacement belongs to the same span. -/
private lemma reduce_monomial (x : σ → K) (j : σ) (d n k : ℕ) (I : σ →₀ ℕ)
    (hI : I.degree = n) (hd : n + k = d) (a : K) :
    C (x j) ^ n * monomial I a * X j ^ k - C (eval x (monomial I a)) * X j ^ d
      ∈ relations x d := by
  induction n generalizing I k with
  | zero =>
    rw [I.degree_eq_zero_iff.mp hI, monomial_zero', show k = d by omega]
    simp
  | succ n ih =>
    have hne : I ≠ 0 := by intro h; simp [h] at hI
    obtain ⟨h, hh⟩ := Finsupp.support_nonempty_iff.mpr hne
    have hle : Finsupp.single h 1 ≤ I :=
      Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hh))
    let J := I - Finsupp.single h 1
    have heq : J + Finsupp.single h 1 = I := tsub_add_cancel_of_le hle
    have hJ : J.degree = n := by
      have he := congrArg Finsupp.degree heq
      rw [map_add, Finsupp.degree_single, hI] at he
      exact Nat.succ.inj he
    have step := move_variable x j h d n k J hJ hd a
    have rest := (relations x d).smul_mem (x h) (ih (k + 1) J hJ (by omega))
    rw [smul_eq_C_mul] at rest
    rw [← heq, monomial_add_single, pow_one, map_mul, eval_X, C_mul]
    convert (relations x d).add_mem step rest using 1
    ring

/-- The products in the relative fields span the degree-`d` evaluation kernel. -/
theorem sec2_1_evaluation_kernel_proof {K σ : Type*} [Field K] [Fintype σ] [DecidableEq σ] (d : ℕ)
    (hd : 1 ≤ d) (x : σ → K) (hx : x ≠ 0) (F : MvPolynomial σ K) (hF : F.IsHomogeneous d) :
    MvPolynomial.eval x F = 0 ↔
      F ∈ Submodule.span K {P : MvPolynomial σ K | ∃ (I : σ →₀ ℕ) (j h : σ),
        (I.sum fun _ e => e) = d - 1 ∧
          P = MvPolynomial.monomial I 1 *
            (MvPolynomial.C (x j) * MvPolynomial.X h - MvPolynomial.C (x h) * MvPolynomial.X j)} := by
  -- Write the degree as one more than the degree of the monomial multipliers.
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  change eval x F = 0 ↔ F ∈ relations x (e + 1)
  constructor
  · intro hzero
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
    change x j ≠ 0 at hj
    have reduced : C (x j) ^ (e + 1) * F - C (eval x F) * X j ^ (e + 1) ∈ relations x (e + 1) := by
      rw [F.as_sum, map_sum, map_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply Submodule.sum_mem
      intro I hI
      have hdeg : I.degree = (e + 1) := (hF.degree_eq_sum_deg_support hI).symm
      simpa only [pow_zero, mul_one] using reduce_monomial x j (e + 1) (e + 1) 0 I hdeg (add_zero _) (F.coeff I)
    rw [hzero, map_zero, zero_mul, sub_zero, ← map_pow, ← smul_eq_C_mul] at reduced
    exact ((relations x (e + 1)).smul_mem_iff (pow_ne_zero (e + 1) hj)).mp reduced
  · intro hspan
    clear hF
    induction hspan using Submodule.span_induction with
    | mem P hP =>
      obtain ⟨I, j, h, _, rfl⟩ := hP
      simp [mul_comm (x h) (x j)]
    | zero => exact map_zero _
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul c p _ hp => rw [smul_eval, hp, mul_zero]

end BombieriLang
