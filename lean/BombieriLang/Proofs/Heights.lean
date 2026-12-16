-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BombieriLang.Defs
public import Mathlib.NumberTheory.Height.MvPolynomial
public import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Polynomial.Eval.Algebra

/-!
# Height estimates for a point on a line

We use the product formula with no archimedean places. The coefficient height
is the logarithmic height of the tuple of nonzero coefficients. After choosing
a chart, the Gauss norm measures precisely its local contribution. Both columns
of the matrix parametrizing the line enter a single height.
-/

public section

open Height Height.AdmissibleAbsValues Polynomial

namespace BombieriLang

variable {K : Type*} [Field K] {α ι : Type*}

private lemma coeff_tuple_ne {P : K[X]} (hP : P ≠ 0) :
    (fun i : P.support => P.coeff i) ≠ 0 := by
  obtain ⟨i, hi⟩ := Polynomial.support_nonempty.mpr hP
  exact Function.ne_iff.mpr ⟨⟨i, hi⟩, Polynomial.mem_support_iff.mp hi⟩

private lemma coeff_sup (v : AbsoluteValue K ℝ) {P : K[X]} (hP : P ≠ 0) :
    (⨆ i : P.support, v (P.coeff i)) = gaussNorm v 1 P := by
  have : Nonempty P.support := (Polynomial.support_nonempty.mpr hP).to_subtype
  apply le_antisymm
  · exact ciSup_le fun i => by simpa using P.le_gaussNorm v (show (0 : ℝ) ≤ 1 by norm_num) i
  · obtain ⟨i, hi⟩ := P.exists_eq_gaussNorm v 1
    rw [hi, one_pow, mul_one]
    by_cases h : i ∈ P.support
    · exact Finite.le_ciSup (fun k : P.support => v (P.coeff k)) ⟨i, h⟩
    · rw [notMem_support_iff.mp h, map_zero]
      exact Real.iSup_nonneg_of_nonnegHomClass v _

/-- A tuple of signs and zeros has height zero. -/
private lemma signs_logHeight [AdmissibleAbsValues K] [Finite α] (sgn : α → K)
    (hsgn : ∀ i, sgn i = 1 ∨ sgn i = -1 ∨ sgn i = 0) : logHeight sgn = 0 := by
  by_cases hz : sgn = 0
  · simp [hz]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
  have : Nonempty α := ⟨i⟩
  have hv (v : AbsoluteValue K ℝ) : (⨆ j, v (sgn j)) = 1 := by
    refine le_antisymm (ciSup_le fun j => ?_) (Finite.le_ciSup_of_le i ?_)
    · rcases hsgn j with h|h|h <;> simp [h]
    · change sgn i ≠ 0 at hi
      rcases hsgn i with h|h|h
      · simp [h]
      · simp [h]
      · exact (hi h).elim
  simp [logHeight, mulHeight_eq hz, hv]

/-- Signs and zero entries do not increase projective height. -/
theorem sec4_height_operations_proof {K ι ι' : Type*} [Field K] [AdmissibleAbsValues K] [Finite ι]
    [Finite ι'] (x : ι → K) (f : ι' → ι) (sgn : ι' → K)
    (hsgn : ∀ β, sgn β = 1 ∨ sgn β = -1 ∨ sgn β = 0) :
    logHeight (fun β => sgn β * x (f β)) ≤ logHeight x := by
  change logHeight (sgn * (x ∘ f)) ≤ logHeight x
  refine (logHeight_mul_le sgn (x ∘ f)).trans ?_
  rw [signs_logHeight sgn hsgn, zero_add]
  exact logHeight_comp_le f x

/-- Projective rescaling preserves height. -/
theorem sec4_scaling_proof {K ι : Type*} [Field K] [AdmissibleAbsValues K] [Finite ι] (x : ι → K)
    (c : K) (hc : c ≠ 0) : logHeight (c • x) = logHeight x := by
  exact logHeight_smul_eq_logHeight x hc

section Global

variable [AdmissibleAbsValues K]

private lemma mulHeight_nonarch (hK : totalWeight K = 0) {z : α → K} (hz : z ≠ 0) :
    mulHeight z = ∏ᶠ v : nonarchAbsVal (K := K), ⨆ i, v.val (z i) := by
  have h : archAbsVal (K := K) = 0 := Multiset.card_eq_zero.mp hK
  simp [mulHeight_eq hz, h]

private lemma finite_sup [Finite α] {z : α → K} (hz : z ≠ 0) :
    Function.HasFiniteMulSupport (fun v : nonarchAbsVal (K := K) => ⨆ i, v.val (z i)) := by
  have : Nonempty {i // z i ≠ 0} := nonempty_subtype.mpr (Function.ne_iff.mp hz)
  have eq (v : nonarchAbsVal (K := K)) :
      (⨆ i, v.val (z i)) = ⨆ i : {j // z j ≠ 0}, v.val (z i) := by
    have : Nonempty α := (Function.ne_iff.mp hz).nonempty
    apply le_antisymm
    · refine ciSup_le fun i => ?_
      by_cases hi : z i = 0
      · rw [hi, map_zero]
        exact Real.iSup_nonneg_of_nonnegHomClass v.val _
      · exact Finite.le_ciSup_of_le ⟨i, hi⟩ le_rfl
    · exact ciSup_le fun i => Finite.le_ciSup_of_le i.val le_rfl
  simp_rw [eq]
  exact Function.HasFiniteMulSupport.iSup (f := fun i : {j // z j ≠ 0} =>
    fun v : nonarchAbsVal (K := K) => v.val (z i)) fun i => hasFiniteMulSupport i.prop

private lemma gauss_finite {P : K[X]} (hP : P ≠ 0) :
    Function.HasFiniteMulSupport (fun v : nonarchAbsVal (K := K) => gaussNorm v.val 1 P) := by
  simp_rw [← coeff_sup _ hP]
  exact finite_sup (coeff_tuple_ne hP)

private lemma coeff_mulHeight (hK : totalWeight K = 0) {P : K[X]} (hP : P ≠ 0) :
    mulHeight (fun i : P.support => P.coeff i) =
      ∏ᶠ v : nonarchAbsVal (K := K), gaussNorm v.val 1 P := by
  rw [mulHeight_nonarch hK (coeff_tuple_ne hP)]
  exact finprod_congr fun v => coeff_sup v.val hP

/-- Over a field with no archimedean places, the coefficient height of
a product is the sum of the coefficient heights of its nonzero factors. -/
theorem sec5_gauss_product_proof {K : Type*} [Field K] [AdmissibleAbsValues K]
    (hK : totalWeight K = 0) (P Q : K[X]) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    logHeight (fun i : (P * Q).support => (P * Q).coeff i) =
      logHeight (fun i : P.support => P.coeff i) + logHeight (fun i : Q.support => Q.coeff i) := by
  simp only [logHeight_eq_log_mulHeight]
  rw [← Real.log_mul (mulHeight_ne_zero _) (mulHeight_ne_zero _), coeff_mulHeight hK hP,
      coeff_mulHeight hK hQ, coeff_mulHeight hK (mul_ne_zero hP hQ),
      ← finprod_mul_distrib (gauss_finite hP) (gauss_finite hQ)]
  exact congrArg Real.log <| finprod_congr fun v =>
    gaussNorm_mul (isNonarchimedean _ v.prop) zero_lt_one P Q

private lemma coeff_root_factor (hK : totalWeight K = 0) (t : K) :
    logHeight₁ t ≤ logHeight (fun i : (X - C t).support => (X - C t).coeff i) := by
  have h : archAbsVal (K := K) = 0 := Multiset.card_eq_zero.mp hK
  have hP : X - C t ≠ 0 := X_sub_C_ne_zero t
  apply Real.log_le_log (mulHeight₁_pos t)
  rw [mulHeight₁_eq, h, Multiset.map_zero, Multiset.prod_zero, one_mul, coeff_mulHeight hK hP]
  have hf : Function.HasFiniteMulSupport
      (fun v : nonarchAbsVal (K := K) => max (v.val t) 1) := by
    by_cases ht : t = 0
    · simp [ht, Function.HasFiniteMulSupport]
    exact (hasFiniteMulSupport ht).max (by simp [Function.HasFiniteMulSupport])
  refine finprod_le_finprod₀ hf (fun _ => le_max_of_le_right zero_le_one)
      (gauss_finite hP) fun v => max_le ?_ ?_
  · have hlo := le_gaussNorm v.val (X - C t) (show (0 : ℝ) ≤ 1 by norm_num) 0
    rw [Polynomial.coeff_sub, coeff_X_zero, coeff_C_zero] at hlo
    simpa using hlo
  · have hhi := le_gaussNorm v.val (X - C t) (show (0 : ℝ) ≤ 1 by norm_num) 1
    rw [Polynomial.coeff_sub, coeff_X_one, coeff_C] at hhi
    simpa using hhi

/-- The projective height of a finite root is bounded by the polynomial's coefficient height. -/
theorem sec5_root_height_proof {K : Type*} [Field K] [AdmissibleAbsValues K] (hK : totalWeight K = 0)
    (P : K[X]) (hP : P ≠ 0) (t : K) (ht : P.eval t = 0) :
    logHeight₁ t ≤ logHeight (fun i : P.support => P.coeff i) := by
  obtain ⟨Q, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr (show P.IsRoot t from ht)
  rw [sec5_gauss_product_proof hK _ _ (X_sub_C_ne_zero t) (right_ne_zero_of_mul hP)]
  exact (coeff_root_factor hK t).trans (le_add_of_nonneg_right (logHeight_nonneg _))

end Global

section Line

variable [Fintype ι] [Finite α] {d : ℕ}

private lemma restrict_gauss {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    (a : ι → K) (m : ι → Fin d → α) (p : α × Fin 2 → K) :
    gaussNorm v 1 (restrictLine a m p) ≤ (⨆ j, v (a j)) * (⨆ z, v (p z)) ^ d := by
  let _ : IsAbsoluteValue (gaussNorm v 1) := gaussNorm_isAbsoluteValue hv zero_lt_one
  let w := IsAbsoluteValue.toAbsoluteValue (gaussNorm v 1)
  have hw : IsNonarchimedean w := isNonarchimedean_gaussNorm v hv zero_le_one
  have hlin (i : α) : w (C (p (i, 0)) * X + C (p (i, 1))) ≤ ⨆ z, v (p z) := by
    apply (hw _ _).trans
    change max (gaussNorm v 1 (C (p (i, 0)) * X)) (gaussNorm v 1 (C (p (i, 1)))) ≤ _
    rw [C_mul_X_eq_monomial, gaussNorm_monomial, gaussNorm_C, one_pow, mul_one]
    exact max_le (Finite.le_ciSup_of_le (i, 0) le_rfl) (Finite.le_ciSup_of_le (i, 1) le_rfl)
  unfold restrictLine
  change w _ ≤ _
  refine hw.apply_sum_univ_le.trans <| Real.iSup_le (fun j => ?_)
    (mul_nonneg (Real.iSup_nonneg_of_nonnegHomClass v _)
      (pow_nonneg (Real.iSup_nonneg_of_nonnegHomClass v _) _))
  rw [w.map_mul, w.map_prod]
  apply mul_le_mul _ _ (Finset.prod_nonneg (fun _ _ => w.nonneg _))
      (Real.iSup_nonneg_of_nonnegHomClass v _)
  · exact (gaussNorm_C v 1 (a j)).trans_le (Finite.le_ciSup_of_le j le_rfl)
  · simpa using Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin d)))
      (f := fun k => w (C (p (m j k, 0)) * X + C (p (m j k, 1))))
      (g := fun _ => ⨆ z, v (p z)) (fun _ _ => w.nonneg _) (fun k _ => hlin (m j k))

variable [AdmissibleAbsValues K]

/-- The coefficient-height estimate for the binary restriction, with no error term. -/
theorem sec5_restrict_height_proof {K α ι : Type*} [Field K] [AdmissibleAbsValues K] [Fintype ι]
    [Finite α] {d : ℕ} (hK : totalWeight K = 0) (a : ι → K) (m : ι → Fin d → α)
    (p : α × Fin 2 → K) (hp : p ≠ 0) (hG : restrictLine a m p ≠ 0) :
    logHeight (fun i : (restrictLine a m p).support => (restrictLine a m p).coeff i) ≤
      logHeight a + d * logHeight p := by
  have ha : a ≠ 0 := by
    intro ha
    apply hG
    simp [restrictLine, ha]
  simp only [logHeight_eq_log_mulHeight]
  rw [← Real.log_pow, ← Real.log_mul (mulHeight_ne_zero _) (pow_ne_zero _ (mulHeight_ne_zero _))]
  apply Real.log_le_log (mulHeight_pos _)
  have hpow : Function.HasFiniteMulSupport
      (fun v : nonarchAbsVal (K := K) => (⨆ i, v.val (p i)) ^ d) := (finite_sup hp).pow d
  rw [coeff_mulHeight hK hG, mulHeight_nonarch hK ha, mulHeight_nonarch hK hp,
    finprod_pow (finite_sup hp), ← finprod_mul_distrib (finite_sup ha) hpow]
  refine finprod_le_finprod₀ (gauss_finite hG) (fun v => gaussNorm_nonneg _ _ zero_le_one)
    ((finite_sup ha).mul hpow) fun v => ?_
  exact restrict_gauss (isNonarchimedean _ v.prop) a m p

/-- The height of the point obtained from a finite root of a nonzero restriction. -/
private theorem line_point_logHeight (hK : totalWeight K = 0) (a : ι → K) (m : ι → Fin d → α)
    (p : α × Fin 2 → K) (hp : p ≠ 0) (hG : restrictLine a m p ≠ 0)
    (t : K) (ht : (restrictLine a m p).eval t = 0) :
    logHeight (fun i => t * p (i, 0) + p (i, 1)) ≤ logHeight a + (d + 1 : ℝ) * logHeight p := by
  have hroot := (sec5_root_height_proof hK _ hG t ht).trans (sec5_restrict_height_proof hK a m p hp hG)
  have hlin := logHeight_linearMap_apply_le p ![t, 1]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, hK,
    Nat.cast_zero, zero_mul, zero_add, ← logHeight₁_eq_logHeight] at hlin
  simp_rw [mul_comm t]
  linarith

end Line

section Recovery

variable {d : ℕ} [Fintype ι]

/-- Evaluation of the binary restriction on the finite chart. -/
theorem sec5_restrict_eval_proof {K α ι : Type*} [CommRing K] [Fintype ι] {d : ℕ} (a : ι → K)
    (m : ι → Fin d → α) (p : α × Fin 2 → K) (t : K) :
    (restrictLine a m p).eval t = formEval a m (fun i => t * p (i, 0) + p (i, 1)) := by
  simp [restrictLine, formEval, Polynomial.eval_finsetSum, Polynomial.eval_prod, mul_comm t]

/-- Rescaling a vector rescales the value by its degree. -/
private theorem formEval_smul (a : ι → K) (m : ι → Fin d → α) (x : α → K) (c : K) :
    formEval a m (c • x) = c ^ d * formEval a m x := by
  simp only [formEval, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_left_comm ..

/-- A root in either projective chart gives the point-height bound. -/
theorem sec5_line_point_height_proof {K α ι : Type*} [Field K] [AdmissibleAbsValues K] [Fintype ι]
    [Finite α] {d : ℕ} (hK : totalWeight K = 0) (a : ι → K) (m : ι → Fin d → α)
    (p : α × Fin 2 → K) (hp : p ≠ 0) (hG : restrictLine a m p ≠ 0) (s t : K)
    (hst : (s, t) ≠ (0, 0)) (hx : formEval a m (fun i => s * p (i, 0) + t * p (i, 1)) = 0) :
    logHeight (fun i => s * p (i, 0) + t * p (i, 1)) ≤ logHeight a + (d + 1 : ℝ) * logHeight p := by
  by_cases ht : t = 0
  · have hs : s ≠ 0 := fun he => hst (by simp [he, ht])
    have hxp : (fun i => s * p (i, 0) + t * p (i, 1)) = s • (fun i => p (i, 0)) :=
      funext fun i => by simp [ht]
    rw [hxp, logHeight_smul_eq_logHeight _ hs]
    have hsub := logHeight_comp_le (fun i => (i, 0)) p
    change logHeight (fun i => p (i, 0)) ≤ logHeight p at hsub
    nlinarith [logHeight_nonneg a, logHeight_nonneg p, Nat.cast_nonneg (α := ℝ) d]
  · have hxt : (fun i => s / t * p (i, 0) + p (i, 1)) =
        t⁻¹ • (fun i => s * p (i, 0) + t * p (i, 1)) := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
    have hroot : (restrictLine a m p).eval (s / t) = 0 := by
      rw [sec5_restrict_eval_proof, hxt, formEval_smul, hx, mul_zero]
    have h := line_point_logHeight hK a m p hp hG (s / t) hroot
    rwa [hxt, logHeight_smul_eq_logHeight _ (inv_ne_zero ht)] at h

end Recovery

end BombieriLang
