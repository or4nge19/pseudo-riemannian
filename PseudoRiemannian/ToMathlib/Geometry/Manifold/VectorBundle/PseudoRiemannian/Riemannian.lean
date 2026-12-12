/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.PseudoRiemannian

/-!
# Riemannian bundles are pseudo-Riemannian

A `C^n` Riemannian bundle, Mathlib's `IsContMDiffRiemannianBundle`, is a `C^n` pseudo-Riemannian
bundle for its inner product, seen as a pseudo-inner product through
`InnerProductSpace.toPseudoInnerProductSpace`. So every statement about pseudo-Riemannian bundles
applies to Riemannian ones.

## Main statements

* `IsContMDiffRiemannianBundle.toIsContMDiffPseudoRiemannianBundle`: the instance.
-/

@[expose] public section

open Bundle
open scoped Manifold ContDiff

section Riemannian

variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- A `C^n` Riemannian bundle is a `C^n` pseudo-Riemannian bundle for its inner product. -/
instance IsContMDiffRiemannianBundle.toIsContMDiffPseudoRiemannianBundle
    [h : IsContMDiffRiemannianBundle IB n F E] : IsContMDiffPseudoRiemannianBundle IB n F E := by
  obtain ⟨g, hg, hgE⟩ := h.exists_contMDiff
  exact ⟨g, hg, hgE⟩

end Riemannian
