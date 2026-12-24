/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.HomSection
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.PseudoRiemannian.Sharp

/-!
# The musical isomorphisms on sections

In a `C^n` pseudo-Riemannian bundle with finite-dimensional fibres, lowering an index on sections
is the bundle isomorphism `ContMDiffSection.clmApplyEquiv` at `pseudoInnerSL`, linear over the
`C^n` functions, and its inverse raises the index with `sharpL` (Lang, *Differential and Riemannian
Manifolds*, V, Proposition 6.1). No second construction of the musical isomorphisms is made.
-/

@[expose] public section

open Bundle
open scoped Manifold ContDiff

namespace Bundle

variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]
  [∀ x, T2Space (E x)] [∀ x, FiniteDimensional ℝ (E x)]
  [∀ x, PseudoInnerProductSpace ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E] [IsContMDiffPseudoRiemannianBundle IB n F E]

/-- **Lowering an index on sections** is the bundle isomorphism at `pseudoInnerSL`
(`σ ↦ (x ↦ ⟪σ x, ·⟫)`, by `ContMDiffSection.clmApplyEquiv_apply`), and its inverse raises the
index: `(♭⁻¹ η) x = ♯ (η x)`. -/
theorem clmApplyEquiv_pseudoInnerSL_symm_apply
    (h : ∀ x, (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := E x) :
      E x →L[ℝ] E x →L[ℝ] ℝ).IsInvertible)
    (η : Cₛ^n⟮IB; F →L[ℝ] ℝ, fun x ↦ E x →L[ℝ] ℝ⟯) (x : B) :
    (ContMDiffSection.clmApplyEquiv
        (⟨fun y ↦ PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := E y),
          contMDiff_pseudoInnerSL IB n F E⟩ :
          Cₛ^n⟮IB; F →L[ℝ] F →L[ℝ] ℝ, fun x ↦ E x →L[ℝ] E x →L[ℝ] ℝ⟯) h).symm η x =
      PseudoInnerProductSpace.sharpL (E x) (η x) :=
  (congrArg (fun L ↦ L (η x)) (PseudoInnerProductSpace.sharpL_eq_inverse (E := E x))).symm

end Bundle
