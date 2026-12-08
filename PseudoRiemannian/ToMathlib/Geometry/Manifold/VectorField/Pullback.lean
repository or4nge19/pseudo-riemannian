/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import Noether.FromMathlib.Geometry.Manifold.VectorField.Pullback

/-!
# Chart representatives of vector fields

The inverse-chart pullback is the tangent trivialization readout, so its differentiability
requires no completeness of the model space. The readout identities
(`mpullbackWithin_extChartAt_symm_apply`, `mpullbackWithin_extChartAt_symm_eqOn`) are noether's
`Noether/FromMathlib/Geometry/Manifold/VectorField/Pullback.lean`, consumed.
-/

public section

open Bundle Set Filter
open scoped Manifold Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The inverse-chart pullback of a differentiable vector field is differentiable in the
model range. The inverse derivative is the tangent trivialization, even for incomplete models. -/
theorem MDifferentiableAt.differentiableWithinAt_mpullbackWithin_vectorField
    {X : Π y : M, TangentSpace I y} {x : M} (hX : MDiffAt (T% X) x) :
    DifferentiableWithinAt 𝕜
      (VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm X (range I))
      (range I) (extChartAt I x x) := by
  have hsec := (mdifferentiableAt_section I X).mp hX
  have hw := hsec.mdifferentiableWithinAt (s := univ)
    |>.differentiableWithinAt_comp_extChartAt_symm
  simp only [preimage_univ, univ_inter] at hw
  refine hw.congr_of_eventuallyEq_of_mem ?_ (mem_range_self _)
  exact ((mpullbackWithin_extChartAt_symm_eqOn I X x).eventuallyEq_of_mem
    (extChartAt_target_mem_nhdsWithin x))
