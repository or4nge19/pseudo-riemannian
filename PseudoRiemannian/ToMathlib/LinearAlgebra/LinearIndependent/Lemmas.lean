/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Basic.Real.Basic

/-!
# A map whose frame completes to a basis on a half-space

`LinearMap.injective_and_range_eq_ker`: a linear map `D` out of a space with basis `b`, into a
real space of one dimension more, such that `Fin.cons u (D ∘ b)` is linearly independent for every
`u` in the open half-space `{l > 0}` of a nonzero form `l`, is injective with range `ker l`. The
outward-first frame of a boundary parametrization is this shape: `u` ranges over outward vectors.
Every hypothesis is forced: `l = 0` leaves `D` free; the independence on the whole half-space
(not one `u`) is what places the range in `ker l`; one dimension more is what makes it all of
`ker l`.

Upstream target: `Mathlib/LinearAlgebra/LinearIndependent/Lemmas.lean`, beside
`LinearMap.injective_of_linearIndependent` and `linearIndependent_finCons`.
-/

@[expose] public section

open Module Function

/-- A linear map from a space with basis `b` into a space of one dimension more, whose frame
`D ∘ b` prefixed by any `u` with `l u > 0` is linearly independent, is injective with range
`ker l`. -/
theorem LinearMap.injective_and_range_eq_ker {E₀ E : Type*} [AddCommGroup E₀] [Module ℝ E₀]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {k : ℕ} (hE : finrank ℝ E = k + 1)
    (b : Basis (Fin k) ℝ E₀) (D : E₀ →ₗ[ℝ] E) {l : E →ₗ[ℝ] ℝ} (hl : l ≠ 0)
    (h : ∀ u, 0 < l u → LinearIndependent ℝ (Fin.cons u (D ∘ b) : Fin (k + 1) → E)) :
    Injective D ∧ LinearMap.range D = LinearMap.ker l := by
  obtain ⟨v, hv⟩ : ∃ v, l v ≠ 0 := not_forall.1 fun h' ↦ hl (LinearMap.ext h')
  have hpos : ∀ w, l w ≠ 0 → 0 < l ((l w)⁻¹ • w) := fun w hw ↦ by
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hw]
    exact one_pos
  have hDb : LinearIndependent ℝ (D ∘ b) := (linearIndependent_finCons.1 (h _ (hpos v hv))).1
  have hinj : Injective D := LinearMap.injective_of_linearIndependent b.span_eq hDb
  have hrange : LinearMap.range D = Submodule.span ℝ (Set.range (D ∘ b)) := by
    rw [LinearMap.range_eq_map, ← b.span_eq, Submodule.map_span, Set.range_comp]
  have hle : LinearMap.range D ≤ LinearMap.ker l := fun w hw ↦ not_not.1 fun hw' ↦
    (linearIndependent_finCons.1 (h _ (hpos w fun h0 ↦ hw' (LinearMap.mem_ker.2 h0)))).2
      (Submodule.smul_mem _ _ (hrange ▸ hw))
  refine ⟨hinj, Submodule.eq_of_le_of_finrank_eq hle ?_⟩
  have h1 := Module.Dual.finrank_ker_add_one_of_ne_zero hl
  rw [hE] at h1
  rw [LinearMap.finrank_range_of_inj hinj, finrank_eq_card_basis b, Fintype.card_fin]
  omega
