/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo.Minkowski

/-!
# The light cone of `ℝ^{1, 1}` has two orbits

In two-dimensional Minkowski space `ℝ^{1, 1}` the future null vectors `p = (1, 1)` and
`q = (1, -1)` lie on the future light cone `H_0`, and no proper orthochronous isometry maps `p` to
`q`. Their pairing is `2`, so they lie on distinct rays. Thus the hypothesis
`m ≠ 0 ∨ finrank E ≠ 2` of
`PseudoInnerProductSpace.exists_mem_properOrthochronousGroup_apply_eq_of_ne` is forced.

## Main statements

* `Counterexample.MassShell.p_mem_massShell`, `Counterexample.MassShell.q_mem_massShell`.
* `Counterexample.MassShell.not_exists_apply_eq`: no proper orthochronous isometry maps `p` to `q`.
-/

@[expose] public section

open PseudoInnerProductSpace Module

namespace Counterexample.MassShell

attribute [local instance] ofIndefiniteDiagonal

/-- The future null vector `(1, 1)`. -/
def p : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ 1) fun _ ↦ 1

/-- The future null vector `(1, -1)`. -/
def q : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ 1) fun _ ↦ -1

@[simp] theorem p_inl (i : Fin 1) : p (Sum.inl i) = 1 := rfl
@[simp] theorem p_inr (i : Fin 1) : p (Sum.inr i) = 1 := rfl
@[simp] theorem q_inl (i : Fin 1) : q (Sum.inl i) = 1 := rfl
@[simp] theorem q_inr (i : Fin 1) : q (Sum.inr i) = -1 := rfl

theorem finrank_eq_two : finrank ℝ (Fin 1 ⊕ Fin 1 → ℝ) = 2 := by
  simp

theorem p_mem_massShell : p ∈ massShell (Pi.single (Sum.inl 0) 1) 0 := by
  rw [mem_massShell, pseudoInner_fin_one_sum, pseudoInner_single_right]
  simp

theorem q_mem_massShell : q ∈ massShell (Pi.single (Sum.inl 0) 1) 0 := by
  rw [mem_massShell, pseudoInner_fin_one_sum, pseudoInner_single_right]
  simp

/-- The nonzero pairing distinguishes the two rays. -/
theorem pseudoInner_p_q : pseudoInner ℝ p q = 2 := by
  rw [pseudoInner_fin_one_sum]
  norm_num [Finset.univ_unique]

/-- With all other hypotheses of `exists_mem_properOrthochronousGroup_apply_eq_of_ne`, the
conclusion fails at zero mass in dimension two. -/
theorem not_exists_apply_eq :
    ¬ ∃ f ∈ properOrthochronousGroup (Pi.single (Sum.inl 0) 1 : Fin 1 ⊕ Fin 1 → ℝ), f p = q := by
  rw [exists_mem_properOrthochronousGroup_apply_eq_iff_sameRay coindex_fin_one_sum
      isTimelike_single finrank_eq_two p_mem_massShell q_mem_massShell,
    sameRay_iff_pseudoInner_eq_zero_of_mem_massShell_zero coindex_fin_one_sum isTimelike_single
      p_mem_massShell q_mem_massShell, pseudoInner_p_q]
  exact two_ne_zero

/-- Only positivity fails in `exists_mem_properOrthochronousGroup_apply_eq_smul` for `p, q`
and scale `-1`. Even the prescribed image of the first vector would be past-directed. -/
theorem not_exists_apply_eq_neg :
    ¬ ∃ f ∈ properOrthochronousGroup (Pi.single (Sum.inl 0) 1 : Fin 1 ⊕ Fin 1 → ℝ),
      f p = (-1 : ℝ) • p := by
  rintro ⟨f, hf, hfp⟩
  have h := (mapsTo_massShell coindex_fin_one_sum isTimelike_single hf 0 p_mem_massShell).2
  rw [hfp, neg_one_smul, pseudoInner_neg_left, pseudoInner_single_right, p_inl] at h
  norm_num at h

/-- Only the dimension condition of
`exists_mem_properOrthochronousGroup_apply_eq_iff_sameRay` fails in three-dimensional Minkowski
space. Two transverse null vectors belong to the same orbit. -/
theorem exists_apply_eq_not_sameRay :
    let t := (Pi.single (Sum.inl 0) 1 : Fin 1 ⊕ Fin 2 → ℝ)
    ∃ p ∈ massShell t 0, ∃ q ∈ massShell t 0, ¬ SameRay ℝ p q ∧
      ∃ f ∈ properOrthochronousGroup t, f p = q := by
  let t := (Pi.single (Sum.inl 0) 1 : Fin 1 ⊕ Fin 2 → ℝ)
  have ht : IsTimelike t := isTimelike_single
  have hdim : 3 ≤ finrank ℝ (Fin 1 ⊕ Fin 2 → ℝ) := by simp
  obtain ⟨p, hp, hp0, -⟩ := exists_isNull_inner_nonpos coindex_fin_one_sum ht (by omega)
    (not_isFutureTimelike_zero (t := t))
  have hpm : p ∈ massShell t 0 := ⟨by simpa using hp0, hp.2⟩
  obtain ⟨q, hq, hpq⟩ := exists_mem_massShell_zero_pseudoInner_ne_zero ht hpm
  exact ⟨p, hpm, q, hq, fun h ↦ hpq
    ((sameRay_iff_pseudoInner_eq_zero_of_mem_massShell_zero coindex_fin_one_sum ht hpm hq).1 h),
    exists_mem_properOrthochronousGroup_apply_eq_of_massShell_zero coindex_fin_one_sum ht hdim
      hpm hq⟩

end Counterexample.MassShell
