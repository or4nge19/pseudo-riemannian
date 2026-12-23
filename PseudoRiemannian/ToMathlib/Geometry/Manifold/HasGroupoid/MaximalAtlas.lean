/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.HasGroupoid

/-!
# Two charted space structures with one maximal atlas

Two charted space structures `c₁`, `c₂` on `M` with the same structure groupoid `G` have the same
maximal atlas as soon as the atlas of one lies in the maximal atlas of the other. The theorem is
the uniqueness statement behind every structure defined by a choice of charts: the maximal atlas,
not the atlas, is the structure.

## Main statements

* `StructureGroupoid.maximalAtlas_subset_of_atlas_subset`: one inclusion of maximal atlases.
* `StructureGroupoid.atlas_subset_maximalAtlas_of_atlas_subset`: compatibility is symmetric.
* `StructureGroupoid.maximalAtlas_eq_of_atlas_subset`: equality of maximal atlases.
-/

@[expose] public section

namespace StructureGroupoid

variable {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  (G : StructureGroupoid H) (c₁ c₂ : ChartedSpace H M)

/-- If the atlas of `c₂` lies in the maximal atlas of `c₁`, a groupoid structure, the maximal
atlas of `c₁` lies in that of `c₂`. -/
theorem maximalAtlas_subset_of_atlas_subset (h₁ : @HasGroupoid H _ M _ c₁ G)
    (h : (let := c₂; atlas H M) ⊆ (let := c₁; G.maximalAtlas M)) :
    (let := c₁; G.maximalAtlas M) ⊆ (let := c₂; G.maximalAtlas M) := by
  intro e he
  let := c₂
  refine (mem_maximalAtlas_iff (G := G)).2 fun e' he' ↦ ?_
  let := c₁
  have := h₁
  exact ⟨G.compatible_of_mem_maximalAtlas he (h he'), G.compatible_of_mem_maximalAtlas (h he') he⟩

/-- If the atlas of `c₁` lies in the maximal atlas of `c₂`, a groupoid structure, the atlas of
`c₂` lies in the maximal atlas of `c₁`. -/
theorem atlas_subset_maximalAtlas_of_atlas_subset (h₂ : @HasGroupoid H _ M _ c₂ G)
    (h : (let := c₁; atlas H M) ⊆ (let := c₂; G.maximalAtlas M)) :
    (let := c₂; atlas H M) ⊆ (let := c₁; G.maximalAtlas M) := by
  intro e he
  let := c₁
  refine (mem_maximalAtlas_iff (G := G)).2 fun e' he' ↦ ?_
  let := c₂
  have := h₂
  exact ⟨G.compatible_of_mem_maximalAtlas (G.subset_maximalAtlas he) (h he'),
    G.compatible_of_mem_maximalAtlas (h he') (G.subset_maximalAtlas he)⟩

/-- **Two groupoid structures have one maximal atlas** as soon as the atlas of one lies in the
maximal atlas of the other. -/
theorem maximalAtlas_eq_of_atlas_subset (h₁ : @HasGroupoid H _ M _ c₁ G)
    (h₂ : @HasGroupoid H _ M _ c₂ G)
    (h : (let := c₁; atlas H M) ⊆ (let := c₂; G.maximalAtlas M)) :
    (let := c₁; G.maximalAtlas M) = (let := c₂; G.maximalAtlas M) :=
  (G.maximalAtlas_subset_of_atlas_subset c₁ c₂ h₁
    (G.atlas_subset_maximalAtlas_of_atlas_subset c₁ c₂ h₂ h)).antisymm
    (G.maximalAtlas_subset_of_atlas_subset c₂ c₁ h₂ h)

end StructureGroupoid
