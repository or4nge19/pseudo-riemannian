/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Convex
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.TrivialTangent
public import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Normal domains need an interior point

`CovariantDerivative.exists_isNormalDomain` asks the centre to be an interior point of `M`. The
hypothesis cannot be dropped: on the closed half-line `EuclideanHalfSpace 1`, with its flat
connection, the boundary point `0` has no normal domain at all. A normal domain only exists at
interior points (`CovariantDerivative.IsNormalDomain.isInteriorPoint`): the outward vectors near
`0` leave the half-line at once, so no neighbourhood of `0` in `T_0M` lies in the domain of
`exp_0`.

## Main statements

* `Counterexample.NormalDomainBoundary.not_isInteriorPoint_zero`: `0` is a boundary point.
* `Counterexample.NormalDomainBoundary.not_exists_isNormalDomain`: the conclusion of
  `CovariantDerivative.exists_isNormalDomain` fails at `0`.
* `Counterexample.NormalDomainBoundary.not_exists_isConvexOpen`: the conclusion of
  `CovariantDerivative.exists_isConvexOpen_subset` (O'Neill, Proposition 5.7) fails at `0`.
-/

@[expose] public noncomputable section

open Set Bundle CovariantDerivative
open scoped Manifold ContDiff

namespace Counterexample.NormalDomainBoundary

local notation "F" => EuclideanSpace ℝ (Fin 1)
local notation "M" => EuclideanHalfSpace 1

instance : T2Space M := inferInstanceAs (T2Space {x : F // 0 ≤ x 0})

/-- The trivialization of the tangent bundle of the half-line at `0` is global. -/
theorem baseSet_trivializationAt :
    (trivializationAt F (TangentSpace (𝓡∂ 1) : M → Type _) (0 : M)).baseSet = univ := by
  rw [TangentBundle.trivializationAt_baseSet]
  rfl

/-- The flat connection on the tangent bundle of the closed half-line: the flat covariant
derivative of the global trivialization. -/
def flat : CovariantDerivative (𝓡∂ 1) F (TangentSpace (𝓡∂ 1) : M → Type _) where
  toFun := (trivializationAt F (TangentSpace (𝓡∂ 1) : M → Type _) (0 : M)).flatCovariantDerivative
    (𝓡∂ 1)
  isCovariantDerivativeOnUniv := by
    let e := trivializationAt F (TangentSpace (𝓡∂ 1) : M → Type _) (0 : M)
    exact baseSet_trivializationAt ▸ e.isCovariantDerivativeOn_flatCovariantDerivative (I := 𝓡∂ 1)

/-- The flat connection of the half-line is `C^n` for every `n`. -/
instance contMDiffCovariantDerivative_flat (n : ℕ∞ω) : ContMDiffCovariantDerivative flat n where
  contMDiff := by
    have : ContMDiffVectorBundle (n + 1) F (TangentSpace (𝓡∂ 1) : M → Type _) (𝓡∂ 1) :=
      ContMDiffVectorBundle.of_le (n := ω) le_top
    let e := trivializationAt F (TangentSpace (𝓡∂ 1) : M → Type _) (0 : M)
    exact baseSet_trivializationAt ▸ e.contMDiffCovariantDerivativeOn_flatCovariantDerivative

/-- `0` is a boundary point of the closed half-line. -/
theorem not_isInteriorPoint_zero : ¬ (𝓡∂ 1).IsInteriorPoint (0 : M) := by
  simp [ModelWithCorners.IsInteriorPoint, interior_range_modelWithCornersEuclideanHalfSpace]
  exact le_rfl

/-- **The interior point is forced in `CovariantDerivative.exists_isNormalDomain`**: at the boundary
point `0` of the half-line no normal domain of the flat connection exists, inside any
neighbourhood. -/
theorem not_exists_isNormalDomain :
    ¬ ∃ U : Set (TangentSpace (𝓡∂ 1) (0 : M)), flat.IsNormalDomain 0 U ∧
      flat.expAt 0 '' U ⊆ univ :=
  fun ⟨_, hU, _⟩ ↦ not_isInteriorPoint_zero hU.isInteriorPoint

/-- **The interior point is forced in `CovariantDerivative.exists_isConvexOpen_subset`**: no convex
open set of the flat half-line contains the boundary point `0`. -/
theorem not_exists_isConvexOpen : ¬ ∃ U : Set M, (0 : M) ∈ U ∧ flat.IsConvexOpen U :=
  fun ⟨_, h0, hU⟩ ↦ not_isInteriorPoint_zero (hU.isInteriorPoint h0)

end Counterexample.NormalDomainBoundary
