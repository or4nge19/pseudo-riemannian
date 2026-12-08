/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Lowering manifold regularity from four to three

Pinned Mathlib lowers manifold regularity from `3` to `2` and from `2` to `1` by instances.
Differentiating curvature needs one more step: a `C⁴` manifold has a `C³` tangent frame, while
the curvature tensor is named on a `C²` manifold. This instance continues the pinned pattern.

## Main statements

* `instIsManifoldThreeOfFour`: a `C⁴` manifold is `C³`.

## References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Chapter 1 (smoothness classes of manifolds and bundles).
-/

public section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A `C⁴` manifold is `C³`. -/
instance instIsManifoldThreeOfFour [IsManifold I 4 M] : IsManifold I 3 M :=
  IsManifold.of_le (n := 4) (by norm_cast)

/-- The model of a manifold with corners is locally path-connected. -/
protected theorem ModelWithCorners.locallyPathConnectedSpace [NormedSpace ℝ E]
    (I : ModelWithCorners 𝕜 E H) : LocallyPathConnectedSpace H :=
  have := I.convex_range.locallyPathConnectedSpace
  I.isClosedEmbedding.isEmbedding.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
