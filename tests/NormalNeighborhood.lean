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

The Levi-Civita connection of the Minkowski plane has normal domains, with radial geodesics of
initial velocity the logarithm, convex neighbourhoods and a smooth displacement vector on each of
them inverting `(π, exp)` on an open set, and its metric in normal coordinates is the metric of the
tangent space at the centre, differentiable there with vanishing first derivatives and Christoffel
symbols.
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

/-- **O'Neill, Proposition 3.31**: in a normal neighbourhood the radial geodesic runs from `p` to
`q` with initial velocity `log q`, and it is the only geodesic from `p` to `q` staying there. -/
example (p : P) :
    ∃ U : Set (TangentSpace I p), (pseudoLeviCivitaConnection I P).IsNormalDomain p U ∧
    ∀ q ∈ (pseudoLeviCivitaConnection I P).expAt p '' U,
      velocityWithin I (fun t : ℝ ↦ (pseudoLeviCivitaConnection I P).expAt p
          (t • (pseudoLeviCivitaConnection I P).logAt p U q)) (Icc 0 1) 0 =
        ⟨p, (pseudoLeviCivitaConnection I P).logAt p U q⟩ ∧
      (pseudoLeviCivitaConnection I P).expAt p
        ((1 : ℝ) • (pseudoLeviCivitaConnection I P).logAt p U q) = q ∧
      ∀ σ : ℝ → P, (pseudoLeviCivitaConnection I P).IsGeodesicOn σ (Icc 0 1) → σ 0 = p →
        σ 1 = q → MapsTo σ (Icc 0 1) ((pseudoLeviCivitaConnection I P).expAt p '' U) →
          EqOn σ (fun t ↦ (pseudoLeviCivitaConnection I P).expAt p
            (t • (pseudoLeviCivitaConnection I P).logAt p U q)) (Icc 0 1) := by
  have := contMDiffCovariantDerivative_pseudoLeviCivitaConnection I P (n := 1)
  obtain ⟨U, hU, -⟩ := (pseudoLeviCivitaConnection I P).exists_isNormalDomain
    BoundarylessManifold.isInteriorPoint univ_mem
  exact ⟨U, hU, fun q hq ↦ ⟨(hU.isGeodesicOn_radial_and_unique hq).2.2.2.2.1,
    (hU.isGeodesicOn_radial_and_unique hq).2.2.1,
    (hU.isGeodesicOn_radial_and_unique hq).2.2.2.2.2⟩⟩

/-- **O'Neill, Lemma 5.9**: on a convex set the displacement vector is smooth, its image is open,
and `(π, exp)` is a smooth diffeomorphism of that image onto `U × U` inverted by it. -/
example {U : Set P} (hU : (pseudoLeviCivitaConnection I P).IsConvexOpen U) :
    ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, P)) 𝓘(ℝ, P).tangent ∞
        ((pseudoLeviCivitaConnection I P).displacement U) (U ×ˢ U) ∧
      IsOpen ((pseudoLeviCivitaConnection I P).displacement U '' (U ×ˢ U)) ∧
      ∃ Φ : PartialDiffeomorph 𝓘(ℝ, P).tangent (𝓘(ℝ, P).prod 𝓘(ℝ, P)) (TangentBundle I P) (P × P) ∞,
        Φ.source = (pseudoLeviCivitaConnection I P).displacement U '' (U ×ˢ U) ∧
        Φ.target = U ×ˢ U ∧
        EqOn (Φ : TangentBundle I P → P × P)
          (fun v ↦ (v.proj, (pseudoLeviCivitaConnection I P).exp v)) Φ.source ∧
        EqOn (Φ.symm : P × P → TangentBundle I P)
          ((pseudoLeviCivitaConnection I P).displacement U) (U ×ˢ U) := by
  have := contMDiffCovariantDerivative_pseudoLeviCivitaConnection I P (n := ∞)
  have := contMDiffCovariantDerivative_pseudoLeviCivitaConnection I P (n := 1)
  exact ⟨hU.contMDiffOn_displacement (n := ⊤) le_top, hU.isOpen_image_displacement,
    hU.exists_partialDiffeomorph_displacement (n := ⊤) le_top⟩

/-- At the centre of normal coordinates the metric is that of the tangent space, it is
differentiable there with vanishing first derivatives, and its Christoffel symbols vanish. -/
example (p : P) (a b : P) :
    (pseudoLeviCivitaConnection I P).normalMetric p 0 a b =
        pseudoInner ℝ (a : TangentSpace I p) b ∧
      DifferentiableAt ℝ ((pseudoLeviCivitaConnection I P).normalMetric p) 0 ∧
      fderiv ℝ ((pseudoLeviCivitaConnection I P).normalMetric p) 0 = 0 ∧
      christoffel ((pseudoLeviCivitaConnection I P).normalMetric p) 0 = 0 := by
  have := contMDiffCovariantDerivative_pseudoLeviCivitaConnection I P (n := 1)
  exact ⟨normalMetric_zero p BoundarylessManifold.isInteriorPoint a b,
    hasFDerivAt_normalMetric_zero (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I) p
      BoundarylessManifold.isInteriorPoint⟩

end NormalNeighborhoodTest
