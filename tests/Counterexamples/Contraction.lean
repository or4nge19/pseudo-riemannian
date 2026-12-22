/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.LinearAlgebra.Alternating.Contract

/-!
# The contraction depends on the vectors modulo `F` only for small `F`

`AlternatingMap.contract_eq_of_sub_mem` asks `F` to be spanned by at most as many vectors as there
are frame vectors. Without it the contraction sees the vectors themselves: on `V = F = ℚ`, spanned
by one vector, with no frame vectors and one contracted vector, `u (t, ·) = t`, and `1 - 0 ∈ F`
while `u ⌞ 1 ≠ u ⌞ 0`.
-/

@[expose] public section

open Module

/-- The spanning hypothesis of `AlternatingMap.contract_eq_of_sub_mem` is needed. -/
theorem AlternatingMap.exists_contract_ne_of_sub_mem :
    ∃ (u : ℚ [⋀^Unit ⊕ Empty]→ₗ[ℚ] ℚ) (t t' : Unit → ℚ),
      (∀ i, t i - t' i ∈ (⊤ : Submodule ℚ ℚ)) ∧ u.contract ⊤ t ≠ u.contract ⊤ t' ∧
        Fintype.card Empty < finrank ℚ (⊤ : Submodule ℚ ℚ) := by
  refine ⟨AlternatingMap.ofSubsingleton ℚ ℚ ℚ (Sum.inl ()) LinearMap.id, fun _ ↦ 1, fun _ ↦ 0,
    fun _ ↦ Submodule.mem_top, fun h ↦ ?_, by simp⟩
  have := congrArg (fun f ↦ f (Empty.elim : Empty → (⊤ : Submodule ℚ ℚ))) h
  simp [AlternatingMap.contract_apply] at this
