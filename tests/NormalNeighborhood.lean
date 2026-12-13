/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Convex
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.NormalCoordinates
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.VectorSpace
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivitaSmooth

/-!
# Normal neighbourhoods and convex sets of the Minkowski plane

The Levi-Civita connection of the Minkowski plane has normal domains, convex neighbourhoods and a
smooth displacement vector on each of them, and its metric in normal coordinates is the metric of
the tangent space at the centre, with vanishing first derivatives there.
-/

open Set Filter Bundle CovariantDerivative PseudoRiemannian
open scoped Manifold ContDiff Topology

public noncomputable section

namespace NormalNeighborhoodTest

local notation "P" => ℝ × ℝ
local notation "I" => 𝓘(ℝ, P)

attribute [local instance] PseudoInnerProductSpace.prodDiff tangentPseudoInnerProductSpace

/-- Every point of the Minkowski plane has convex neighbourhoods inside any neighbourhood. -/
example (p : P) {W : Set P} (hW : W ∈ 𝓝 p) :
    ∃ U ⊆ W, p ∈ U ∧ (pseudoLeviCivitaConnection I P).IsConvexOpen U := by
  have := contMDiffCovariantDerivative_pseudoLeviCivitaConnection I P (n := 1)
  exact (pseudoLeviCivitaConnection I P).exists_isConvexOpen_subset
    BoundarylessManifold.isInteriorPoint hW

/-- On a convex set the displacement vector is smooth of every finite order. -/
example {U : Set P} (hU : (pseudoLeviCivitaConnection I P).IsConvexOpen U) :
    ∃ Δ : P × P → TangentBundle I P, ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, P)) 𝓘(ℝ, P).tangent 2 Δ
      (U ×ˢ U) ∧
      ∀ pq ∈ U ×ˢ U, (Δ pq).proj = pq.1 ∧
        (pseudoLeviCivitaConnection I P).exp (Δ pq) = pq.2 := by
  have := contMDiffCovariantDerivative_pseudoLeviCivitaConnection I P (n := 2)
  obtain ⟨Δ, hΔ, hspec⟩ := hU.exists_contMDiffOn_inverse (n := 2) (by norm_num)
  exact ⟨Δ, hΔ, fun pq hpq ↦ ⟨(hspec pq hpq).1, (hspec pq hpq).2.2.1⟩⟩

/-- At the centre of normal coordinates the metric is that of the tangent space, and its first
derivatives and Christoffel symbols vanish. -/
example (p : P) (a b : P) :
    (pseudoLeviCivitaConnection I P).normalMetric p 0 a b =
        pseudoInner ℝ (a : TangentSpace I p) b ∧
      fderiv ℝ ((pseudoLeviCivitaConnection I P).normalMetric p) 0 = 0 := by
  have := contMDiffCovariantDerivative_pseudoLeviCivitaConnection I P (n := 2)
  have := contMDiffCovariantDerivative_pseudoLeviCivitaConnection I P (n := 1)
  exact ⟨normalMetric_zero p BoundarylessManifold.isInteriorPoint a b,
    (hasFDerivAt_normalMetric_zero (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I) p
      BoundarylessManifold.isInteriorPoint).2.1⟩

end NormalNeighborhoodTest
