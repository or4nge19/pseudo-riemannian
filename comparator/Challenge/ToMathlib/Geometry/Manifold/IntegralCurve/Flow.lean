/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
public import Mathlib.Geometry.Manifold.IntegralCurve.Transform
public import Mathlib.Geometry.Manifold.Notation

/-!
# The certified core of `PseudoRiemannian.ToMathlib.Geometry.Manifold.IntegralCurve.Flow`

The definitions and certified statements of this library module, each with the context
it is declared in, extracted by `scripts/comparator_core.lean`. Generated: regenerate, never edit.
-/

section
@[expose] public noncomputable section
open Set Function
open scoped Manifold Topology
variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {v : (x : M) → TangentSpace I x}

/-- A vector field `v` on `M` is *complete* when through every point there passes an integral
curve defined for all time `t : ℝ`. The predicate records no choice of curve. -/
def IsMComplete (v : (x : M) → TangentSpace I x) : Prop :=
  ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v

end
end

section
@[expose] public noncomputable section
open Set Function
open scoped Manifold Topology
variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {v : (x : M) → TangentSpace I x}
namespace IsMComplete

/-- The *flow* of a complete vector field: `hc.flow t x` is the point reached at time `t` by a
chosen integral curve starting at `x`. For a `C¹` field on a Hausdorff manifold without boundary
the choice does not matter (`IsMComplete.flow_eq_of_isMIntegralCurve`). -/
def flow (hc : IsMComplete v) (t : ℝ) (x : M) : M := (hc x).choose t

end IsMComplete
end
end
