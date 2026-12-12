/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.Instances.Real
public import PseudoRiemannian.ToMathlib.Analysis.Calculus.ContDiff.Extension

/-!
# `C^r` extension from the ranges of the Euclidean models with boundary and corners

The ranges of `modelWithCornersEuclideanHalfSpace` and `modelWithCornersEuclideanQuadrant` are
polyhedral cones. So a map `C^r` (`r : ℕ`) within either range at a point agrees near that point,
on the range, with a map `C^r` at the point, and conversely. Read in charts, this is what lets a
statement about maps on open sets apply to maps `C^r` within the range of a model with boundary or
corners. The derivatives of such an extension on the range are those of the map within the range
(`Set.EqOn.iteratedFDerivWithin_eq_iteratedFDeriv` with `ModelWithCorners.uniqueDiffOn`).

## Main statements

* `contDiffWithinAt_range_modelWithCornersEuclideanHalfSpace_iff`: the half-space model.
* `contDiffWithinAt_range_modelWithCornersEuclideanQuadrant_iff`: the quadrant model.
-/

@[expose] public section

open Set Filter Topology
open scoped Manifold

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {d r : ℕ}
  {f : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}

/-- A map is `C^r` (`r : ℕ`) within the range of the half-space model `𝓡∂ d` at `x` iff it agrees
near `x` on that range with a map `C^r` at `x`. -/
theorem contDiffWithinAt_range_modelWithCornersEuclideanHalfSpace_iff [NeZero d] :
    ContDiffWithinAt ℝ r f (range (𝓡∂ d)) x ↔
      ∃ g, f =ᶠ[𝓝[insert x (range (𝓡∂ d))] x] g ∧ ContDiffAt ℝ r g x := by
  have h : range (𝓡∂ d) = {y | ∀ j ∈ ({0} : Finset (Fin d)), 0 ≤ EuclideanSpace.proj j y} := by
    ext y
    simp [range_modelWithCornersEuclideanHalfSpace]
  rw [h]
  exact contDiffWithinAt_polyhedralCone_iff_exists_contDiffAt

/-- A map is `C^r` (`r : ℕ`) within the range of the quadrant model at `x` iff it agrees near `x`
on that range with a map `C^r` at `x`. -/
theorem contDiffWithinAt_range_modelWithCornersEuclideanQuadrant_iff :
    ContDiffWithinAt ℝ r f (range (modelWithCornersEuclideanQuadrant d)) x ↔
      ∃ g, f =ᶠ[𝓝[insert x (range (modelWithCornersEuclideanQuadrant d))] x] g ∧
        ContDiffAt ℝ r g x := by
  have h : range (modelWithCornersEuclideanQuadrant d) =
      {y | ∀ j ∈ (Finset.univ : Finset (Fin d)), 0 ≤ EuclideanSpace.proj j y} := by
    ext y
    simp [range_modelWithCornersEuclideanQuadrant]
  rw [h]
  exact contDiffWithinAt_polyhedralCone_iff_exists_contDiffAt
