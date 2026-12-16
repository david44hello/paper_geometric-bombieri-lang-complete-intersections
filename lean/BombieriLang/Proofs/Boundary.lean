-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BombieriLang.Defs
public import BombieriLang.Proofs.Heights
public import BombieriLang.Proofs.Small
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Recovering the point at the boundary degree

A selected list of sections gives either the point up to rescaling or a
skew array. In the second case the two rows are selected *together*,
so that the same height bound applies to their combined tuple.
-/

public section

open Height

namespace BombieriLang

/-- Recovery from a proportional list. -/
theorem sec5_proportional_list_proof {K α : Type*} [Field K] [AdmissibleAbsValues K] [Finite α]
    (x L : α → K) (c : K) (hc : c ≠ 0) (hL : L = c • x) (B : ℝ) (hB : logHeight L ≤ B) :
    logHeight x ≤ B := by
  rwa [hL, sec4_scaling_proof x c hc] at hB

/-- Recovery from the skew array and a nonzero binary restriction. -/
theorem sec5_boundary_point_proof {K α ι : Type*} [Field K] [AdmissibleAbsValues K] [Fintype ι]
    [Fintype α] {d : ℕ} (hK : totalWeight K = 0) (x v : α → K) (u w : α)
    (huw : pluckerP x v u w ≠ 0) (B : ℝ)
    (hP : logHeight (fun jh : α × α => pluckerP x v jh.1 jh.2) ≤ B) (a : ι → K)
    (m : ι → Fin d → α) (ha : logHeight a ≤ B) (hFx : formEval a m x = 0)
    (hG : restrictLine a m (fun ik : α × Fin 2 => pluckerP x v (![u, w] ik.2) ik.1) ≠ 0) :
    logHeight x ≤ logHeight a + (d + 1 : ℝ) * B ∧ logHeight x ≤ (d + 2 : ℝ) * B := by
  let p : α × Fin 2 → K := fun ik => pluckerP x v (![u, w] ik.2) ik.1
  have hp : p ≠ 0 := fun he => huw (congrFun he (w, 0))
  have hpB : logHeight p ≤ B :=
    (logHeight_comp_le (fun ik : α × Fin 2 => (![u, w] ik.2, ik.1))
      (fun jh : α × α => pluckerP x v jh.1 jh.2)).trans hP
  obtain ⟨s, t, hst⟩ := sec5_point_in_basis_proof x v u w huw
  have hcoord : x = fun i => s * p (i, 0) + t * p (i, 1) := hst
  have hne : (s, t) ≠ (0, 0) := by
    rintro he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    have hx : x = 0 := by simpa using hst
    exact huw (by simp [hx, pluckerP])
  have hroot := sec5_line_point_height_proof hK a m p hp hG s t hne (hcoord ▸ hFx)
  rw [← hcoord] at hroot
  have hbound := hroot.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hpB (by positivity)))
  exact ⟨hbound, by linarith⟩

end BombieriLang
