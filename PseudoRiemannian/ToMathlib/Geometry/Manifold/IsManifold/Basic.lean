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

The product-range lemmas are from Noether `a44342eb`.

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

section RangeProd

open Set Filter Topology

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'}

namespace ModelWithCorners

/-- Membership in the range of a product model, componentwise. -/
theorem mem_range_prod {z : E × E'} : z ∈ range (I.prod J) ↔ z.1 ∈ range I ∧ z.2 ∈ range J := by
  rw [range_prod, mem_prod]

/-- The first projection maps the range of a product model into the range of the first factor. -/
theorem mapsTo_fst_range_prod : MapsTo Prod.fst (range (I.prod J)) (range I) :=
  fun _ hz => (mem_range_prod.1 hz).1

/-- The first projection is continuous within the range of a product model, into the range of
the first factor. -/
theorem tendsto_fst_nhdsWithin_range_prod (z : E × E') :
    Tendsto Prod.fst (𝓝[range (I.prod J)] z) (𝓝[range I] z.1) :=
  continuous_fst.continuousWithinAt.tendsto_nhdsWithin mapsTo_fst_range_prod

/-- A pair of maps into the ranges of two models is a map into the range of the product. -/
theorem mapsTo_prodMk_range_prod {α : Type*} {s : Set α} {f : α → E} {g : α → E'}
    (hf : MapsTo f s (range I)) (hg : MapsTo g s (range J)) :
    MapsTo (fun a => (f a, g a)) s (range (I.prod J)) :=
  fun _ ha => mem_range_prod.2 ⟨hf ha, hg ha⟩

end ModelWithCorners

end RangeProd
