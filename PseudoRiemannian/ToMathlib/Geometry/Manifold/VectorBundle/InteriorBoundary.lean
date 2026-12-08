/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.VerticalLift
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Interior points of vector bundles

A point of a bundle with vector-space model fibre is interior exactly when its base point is.
The fibre contributes no boundary; this follows directly from the native total-space chart.
-/

public section

open Bundle Set
open scoped Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V]

/-- A vector-space fibre adds no boundary to the total space. -/
theorem Bundle.isInteriorPoint_totalSpace_iff (v : TotalSpace F V) :
    (I.prod 𝓘(𝕜, F)).IsInteriorPoint v ↔ I.IsInteriorPoint v.proj := by
  rw [ModelWithCorners.IsInteriorPoint, extChartAt_totalSpace_apply
    (mem_baseSet_trivializationAt F V v.proj)]
  rw [modelWithCorners_prod_coe, Set.range_prodMap, interior_prod_eq]
  simp only [modelWithCornersSelf_coe, range_id, interior_univ, mem_prod, mem_univ,
    and_true, ModelWithCorners.IsInteriorPoint]

/-- A fibre bundle with vector-space model fibre over a boundaryless base is boundaryless. -/
instance Bundle.boundarylessManifold_totalSpace [BoundarylessManifold I M] :
    BoundarylessManifold (I.prod 𝓘(𝕜, F)) (TotalSpace F V) :=
  ⟨fun v ↦ (Bundle.isInteriorPoint_totalSpace_iff v).mpr BoundarylessManifold.isInteriorPoint⟩

end
