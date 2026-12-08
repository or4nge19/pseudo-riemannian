/-
Copyright (c) 2020 Nicolò Cavalleri. All rights reserved.
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolò Cavalleri, Sébastien Gouëzel, Heather Macbeth, Patrick Massot, Floris van Doorn,
  Matteo Cipollina
-/
module

public import Mathlib.Topology.VectorBundle.Basic

/-!
# Composition and inversion in bundle coordinates

`ContinuousLinearMap.inCoordinates_inverse`: `ContinuousLinearMap.inverse` commutes with
  `inCoordinates` (the fork's §`Inverse`), the local form of inverting a bundle map.

## Port

Staged from the owner's Mathlib fork `cipollina/pseudo-riemannian-levi-civita@4267689a16` (base
`9b198489ca`), `Mathlib/Topology/VectorBundle/Basic.lean`, under the fork's names (mode K in
`CLAUDE.md`). Delete this staging when the stack is merged into mathlib4. Adaptations to Mathlib
`d13f23b7` (Lean v4.34.1): the fork additions are extracted beside the upstream module, with
explicit context. `VectorBundle.completeSpace` is already upstream and is not copied.

`ContinuousLinearMap.inCoordinates_comp` is adapted from
`AutoFormalizer@e6a5f970c556ae61c99c185707630ee983eb3065`,
`Noether/Mathlib/Geometry/Manifold/VectorBundle/HomComp.lean`. Adaptations: public modules,
extraction to the topological bundle layer, additive monoid fibres, and semilinear maps over
three possibly different scalar fields. The proof still only cancels the middle frame.
-/

@[expose] public section

noncomputable section

open Bundle Set Topology

namespace ContinuousLinearMap

section Inverse

variable {B : Type*} [TopologicalSpace B] {B' : Type*} [TopologicalSpace B']
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  {E₁ : B → Type*} [∀ x, AddCommMonoid (E₁ x)] [∀ x, Module 𝕜 (E₁ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, TopologicalSpace (E₁ x)]
  [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  {E₂ : B' → Type*} [∀ x, AddCommMonoid (E₂ x)] [∀ x, Module 𝕜 (E₂ x)]
  [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, TopologicalSpace (E₂ x)]
  [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]

/-- `ContinuousLinearMap.inverse` intertwines `ContinuousLinearMap.inCoordinates` in the two
directions. Invertibility of `ϕ` is not needed: on the base sets of the reference trivializations
the coordinate legs are invertible, and `inverse` reverses composition with an invertible map
whether or not the middle map is invertible. -/
theorem inCoordinates_inverse {x₀ x : B} {y₀ y : B'} (ϕ : E₁ x →L[𝕜] E₂ y)
    (hx : x ∈ (trivializationAt F₁ E₁ x₀).baseSet)
    (hy : y ∈ (trivializationAt F₂ E₂ y₀).baseSet) :
    inCoordinates F₂ E₂ F₁ E₁ y₀ y x₀ x (inverse ϕ) =
      inverse (inCoordinates F₁ E₁ F₂ E₂ x₀ x y₀ y ϕ) := by
  rw [inCoordinates_eq hy hx, inCoordinates_eq hx hy, inverse_equiv_comp, inverse_comp_equiv,
    ContinuousLinearEquiv.symm_symm, ContinuousLinearMap.comp_assoc]

end Inverse

section Composition

variable {𝕜₁ 𝕜₂ 𝕜₃ B₁ B₂ B₃ F₁ F₂ F₃ : Type*}
  [NontriviallyNormedField 𝕜₁] [NontriviallyNormedField 𝕜₂] [NontriviallyNormedField 𝕜₃]
  {σ₁₂ : 𝕜₁ →+* 𝕜₂} {σ₂₃ : 𝕜₂ →+* 𝕜₃} {σ₁₃ : 𝕜₁ →+* 𝕜₃}
  [RingHomCompTriple σ₁₂ σ₂₃ σ₁₃]
  [TopologicalSpace B₁] [TopologicalSpace B₂] [TopologicalSpace B₃]
  {E₁ : B₁ → Type*} [∀ x, AddCommMonoid (E₁ x)] [∀ x, Module 𝕜₁ (E₁ x)]
  [NormedAddCommGroup F₁] [NormedSpace 𝕜₁ F₁]
  [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, TopologicalSpace (E₁ x)]
  [FiberBundle F₁ E₁] [VectorBundle 𝕜₁ F₁ E₁]
  {E₂ : B₂ → Type*} [∀ x, AddCommMonoid (E₂ x)] [∀ x, Module 𝕜₂ (E₂ x)]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜₂ F₂]
  [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, TopologicalSpace (E₂ x)]
  [FiberBundle F₂ E₂] [VectorBundle 𝕜₂ F₂ E₂]
  {E₃ : B₃ → Type*} [∀ x, AddCommMonoid (E₃ x)] [∀ x, Module 𝕜₃ (E₃ x)]
  [NormedAddCommGroup F₃] [NormedSpace 𝕜₃ F₃]
  [TopologicalSpace (TotalSpace F₃ E₃)] [∀ x, TopologicalSpace (E₃ x)]
  [FiberBundle F₃ E₃] [VectorBundle 𝕜₃ F₃ E₃]

/-- **Coordinate readouts preserve composition.** Only the middle point must belong to its
reference frame, where the two inserted coordinate maps cancel. -/
theorem inCoordinates_comp {x₁ : B₁} {x₂ : B₂} {x₃ : B₃}
    (y₁ : B₁) (y₂ : B₂) (y₃ : B₃) (hx₂ : x₂ ∈ (trivializationAt F₂ E₂ y₂).baseSet)
    (u : E₁ x₁ →SL[σ₁₂] E₂ x₂) (w : E₂ x₂ →SL[σ₂₃] E₃ x₃) :
    inCoordinates F₁ E₁ F₃ E₃ y₁ x₁ y₃ x₃ (w.comp u : E₁ x₁ →SL[σ₁₃] E₃ x₃) =
      (inCoordinates F₂ E₂ F₃ E₃ y₂ x₂ y₃ x₃ w).comp
        (inCoordinates F₁ E₁ F₂ E₂ y₁ x₁ y₂ x₂ u) := by
  ext v
  simp only [inCoordinates, ContinuousLinearMap.coe_comp, Function.comp_apply,
    Trivialization.symmL_continuousLinearMapAt _ hx₂]

end Composition

end ContinuousLinearMap
