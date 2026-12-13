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
`q`. Such an isometry also maps `q` to `p` (the null vector `w = f q` has `⟪w, q⟫ = ⟪q, p⟫ = 2`),
hence fixes `e₀` and reverses `e₁`, and has determinant `-1`. So the hypothesis
`m ≠ 0 ∨ finrank E ≠ 2` of
`PseudoInnerProductSpace.exists_mem_properOrthochronousGroup_apply_eq_of_ne` is forced.

## Main statements

* `Counterexample.MassShell.p_mem_massShell`, `Counterexample.MassShell.q_mem_massShell`.
* `Counterexample.MassShell.not_exists_apply_eq`: no proper orthochronous isometry maps `p` to `q`.
-/

@[expose] public section

open PseudoInnerProductSpace Module Matrix LieAlgebra.Orthogonal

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

/-- **No proper orthochronous isometry of `ℝ^{1, 1}` maps `(1, 1)` to `(1, -1)`.** -/
theorem not_exists_apply_eq :
    ¬ ∃ f ∈ properOrthochronousGroup (Pi.single (Sum.inl 0) 1 : Fin 1 ⊕ Fin 1 → ℝ), f p = q := by
  rintro ⟨f, hf, hfp⟩
  obtain ⟨hiso, hdet, -⟩ :=
    (mem_properOrthochronousGroup_iff coindex_fin_one_sum isTimelike_single).1 hf
  have h1 := pseudoInner_map_map hiso q q
  have h2 := pseudoInner_map_map hiso q p
  rw [hfp] at h2
  rw [pseudoInner_fin_one_sum, pseudoInner_fin_one_sum] at h1 h2
  simp only [p_inl, p_inr, q_inl, q_inr, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton] at h1 h2
  have hw : f q (Sum.inl 0) - f q (Sum.inr 0) = 0 := by
    have : (f q (Sum.inl 0) - f q (Sum.inr 0)) * (f q (Sum.inl 0) + f q (Sum.inr 0)) = 0 := by
      linear_combination h1
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · linarith
  have hfq : f q = p := by
    funext i
    rcases i with i | i <;> rw [Fin.fin_one_eq_zero i] <;> simp only [p_inl, p_inr] <;> linarith
  have he0 : (Pi.single (Sum.inl 0) 1 : Fin 1 ⊕ Fin 1 → ℝ) = (1 / 2 : ℝ) • (q + p) := by
    funext i
    rcases i with i | i <;> rw [Fin.fin_one_eq_zero i] <;> norm_num
  have he1 : (Pi.single (Sum.inr 0) 1 : Fin 1 ⊕ Fin 1 → ℝ) = (1 / 2 : ℝ) • (p - q) := by
    funext i
    rcases i with i | i <;> rw [Fin.fin_one_eq_zero i] <;> norm_num
  have hf0 : f (Pi.single (Sum.inl 0) 1) = Pi.single (Sum.inl 0) 1 := by
    rw [he0, map_smul, map_add, hfq, hfp]
    module
  have hf1 : f (Pi.single (Sum.inr 0) 1) = -Pi.single (Sum.inr 0) 1 := by
    rw [he1, map_smul, map_sub, hfq, hfp]
    module
  have hmat : LinearMap.toMatrix' f.toLinearMap = indefiniteDiagonal (Fin 1) (Fin 1) ℝ := by
    ext (i | i) (j | j) <;> rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j] <;>
      simp [LinearMap.toMatrix'_apply, hf0, hf1, indefiniteDiagonal]
  have hdet' : LinearEquiv.det f = -1 := Units.ext (by
    rw [LinearEquiv.coe_det, ← LinearMap.det_toMatrix', hmat, det_indefiniteDiagonal]
    norm_num)
  rw [hdet'] at hdet
  have := congrArg Units.val hdet
  norm_num at this

end Counterexample.MassShell
