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
# The flow of a complete vector field

A vector field `v` on a manifold `M` is *complete* (`IsMComplete v`) when through every point
there passes an integral curve defined for all time `t : ℝ`. Choosing one through each point
defines the flow `IsMComplete.flow : ℝ → M → M`, with `flow 0 = id`. When `v` is `C¹` on a
Hausdorff manifold without boundary, integral curves are unique, so the flow agrees with every
global integral curve and satisfies the group law `flow (s + t) = flow s ∘ flow t`: it is an
additive action of `ℝ` on `M`, each `flow t` is a bijection with inverse `flow (-t)`, and
`t ↦ flow t` is a permutation representation.

## Main definitions

* `IsMComplete v`: `v` has an integral curve through every point, defined on all of `ℝ`.
* `IsMComplete.flow`: the flow map `ℝ → M → M`, defined from completeness alone.
* `IsMComplete.addAction`: the flow as an `AddAction ℝ M`.
* `IsMComplete.flowEquiv`, `IsMComplete.flowHom`: the time-`t` bijection and the permutation
  representation, read off from `IsMComplete.addAction`.

## Main statements

* `IsMComplete.flow_eq_of_isMIntegralCurve`: the flow agrees with every global integral curve
  through the base point, so it does not depend on the choice made in its definition.
* `IsMComplete.flow_add`: the group law `flow (s + t) = flow s ∘ flow t`.
* `IsMComplete.flow_neg_left`, `IsMComplete.flow_neg_right`: `flow (-t)` inverts `flow t`.
* `IsMComplete.forall_flow_eq_self_iff`: the fixed points of the flow are the zeros of `v`.

## Implementation notes

The definition of the flow needs only `IsMComplete v`. The `C¹` hypothesis `hv`, Hausdorffness
and the absence of boundary enter only through the uniqueness of integral curves
(`isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless`); without them `IsMComplete.flow` is a
choice. Smooth dependence on the initial point is `IsMComplete.contMDiffAt_flow`, and joint
smoothness is `IsMComplete.contMDiff_uncurry_flow`.

## TODO

* Build a `Flow ℝ M` from a complete `C¹` vector field on a Hausdorff Banach manifold without
  boundary; joint continuity is `IsMComplete.contMDiff_uncurry_flow`.
* Sufficient conditions for completeness, e.g. compactness of `M`.

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*][lee2012]
* Serge Lang, *Differential and Riemannian Manifolds*, Springer (1995), Chapter IV, §2.
* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, §16 A (the phase flow).

## Tags

flow, vector field, integral curve, one-parameter group
-/

@[expose] public noncomputable section

open Set Function
open scoped Manifold Topology

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {v : (x : M) → TangentSpace I x}

/-- A constant curve is an integral curve of `v` exactly when its value is a zero of `v`; the
reverse direction is `isMIntegralCurve_const`. -/
theorem isMIntegralCurve_const_iff {x₀ : M} :
    IsMIntegralCurve (fun _ : ℝ ↦ x₀) v ↔ v x₀ = 0 := by
  refine ⟨fun h => ?_, isMIntegralCurve_const⟩
  have h2 : HasMFDerivAt (𝓘(ℝ, ℝ)) I (fun _ : ℝ ↦ x₀) 0 0 := hasMFDerivAt_const ..
  have he : ((1 : ℝ →L[ℝ] ℝ).smulRight (v ((fun _ : ℝ ↦ x₀) 0))) = 0 :=
    (h 0).mfderiv.symm.trans h2.mfderiv
  simpa using congrArg (fun L => L (1 : ℝ)) he

/-- A vector field `v` on `M` is *complete* when through every point there passes an integral
curve defined for all time `t : ℝ`. The predicate records no choice of curve. -/
def IsMComplete (v : (x : M) → TangentSpace I x) : Prop :=
  ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v

namespace IsMComplete

/-- The *flow* of a complete vector field: `hc.flow t x` is the point reached at time `t` by a
chosen integral curve starting at `x`. For a `C¹` field on a Hausdorff manifold without boundary
the choice does not matter (`IsMComplete.flow_eq_of_isMIntegralCurve`). -/
def flow (hc : IsMComplete v) (t : ℝ) (x : M) : M := (hc x).choose t

@[simp] lemma flow_zero (hc : IsMComplete v) (x : M) : hc.flow 0 x = x := (hc x).choose_spec.1

/-- Each orbit `t ↦ hc.flow t x` is the integral curve through `x`. -/
lemma isMIntegralCurve_flow (hc : IsMComplete v) (x : M) :
    IsMIntegralCurve (fun t ↦ hc.flow t x) v := (hc x).choose_spec.2

/-- Each orbit `t ↦ hc.flow t x` is continuous. -/
lemma continuous_flow (hc : IsMComplete v) (x : M) : Continuous (fun t ↦ hc.flow t x) :=
  (hc.isMIntegralCurve_flow x).continuous

section Group

variable [IsManifold I 1 M] [T2Space M] [BoundarylessManifold I M]

/-- The flow agrees with every global integral curve through the base point, so it does not
depend on the choice made in its definition. -/
theorem flow_eq_of_isMIntegralCurve (hc : IsMComplete v)
    (hv : CMDiff 1 (T% v))
    {γ : ℝ → M} (hγ : IsMIntegralCurve γ v) {x : M} (h0 : γ 0 = x) (t : ℝ) :
    hc.flow t x = γ t := by
  have key : (fun s ↦ hc.flow s x) = γ :=
    isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) hv
      (hc.isMIntegralCurve_flow x) hγ (by rw [flow_zero, h0])
  exact congrFun key t

/-- The fixed points of the flow are exactly the zeros of `v`. -/
theorem forall_flow_eq_self_iff (hc : IsMComplete v)
    (hv : CMDiff 1 (T% v))
    {x₀ : M} : (∀ t, hc.flow t x₀ = x₀) ↔ v x₀ = 0 := by
  refine ⟨fun h => isMIntegralCurve_const_iff.1 ?_, fun h t => ?_⟩
  · have : (fun t ↦ hc.flow t x₀) = (fun _ : ℝ ↦ x₀) := funext h
    exact this ▸ hc.isMIntegralCurve_flow x₀
  · exact hc.flow_eq_of_isMIntegralCurve hv (isMIntegralCurve_const_iff.2 h) rfl t

/-- A zero of `v` is fixed by every `flow t`. -/
theorem flow_eq_self_of_eq_zero (hc : IsMComplete v)
    (hv : CMDiff 1 (T% v))
    {x₀ : M} (h : v x₀ = 0) (t : ℝ) : hc.flow t x₀ = x₀ :=
  (hc.forall_flow_eq_self_iff hv).2 h t

/-- The group law of the flow, `φ_{s+t} = φ_s ∘ φ_t`, pointwise; it follows from uniqueness of
integral curves. -/
theorem flow_add (hc : IsMComplete v)
    (hv : CMDiff 1 (T% v))
    (s t : ℝ) (x : M) : hc.flow (s + t) x = hc.flow s (hc.flow t x) := by
  have key : (fun u ↦ hc.flow u (hc.flow t x)) = ((fun u ↦ hc.flow u x) ∘ (· + t)) :=
    isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) hv
      (hc.isMIntegralCurve_flow _)
      ((hc.isMIntegralCurve_flow x).comp_add t)
      (by simp)
  exact (congrFun key s).symm

/-- The flow group law in composed form: `φ_{s+t} = φ_s ∘ φ_t`. -/
theorem flow_comp (hc : IsMComplete v)
    (hv : CMDiff 1 (T% v))
    (s t : ℝ) : hc.flow (s + t) = hc.flow s ∘ hc.flow t :=
  funext fun x ↦ hc.flow_add hv s t x

/-- `hc.flow (-t)` is a left inverse of `hc.flow t`. -/
theorem flow_neg_left (hc : IsMComplete v)
    (hv : CMDiff 1 (T% v))
    (t : ℝ) (x : M) : hc.flow (-t) (hc.flow t x) = x := by
  rw [← hc.flow_add hv, neg_add_cancel, flow_zero]

/-- `hc.flow (-t)` is a right inverse of `hc.flow t`. -/
theorem flow_neg_right (hc : IsMComplete v)
    (hv : CMDiff 1 (T% v))
    (t : ℝ) (x : M) : hc.flow t (hc.flow (-t) x) = x := by
  rw [← hc.flow_add hv, add_neg_cancel, flow_zero]

/-- The flow as an additive action of `ℝ` on `M`, whose axioms are `IsMComplete.flow_zero` and
`IsMComplete.flow_add`. It is a definition rather than an instance, as `Flow.toAddAction` is,
since it depends on `hc` and `hv`. -/
@[implicit_reducible]
def addAction (hc : IsMComplete v)
    (hv : CMDiff 1 (T% v)) : AddAction ℝ M where
  vadd := hc.flow
  add_vadd := hc.flow_add hv
  zero_vadd := hc.flow_zero

/-- The time-`t` flow as a bijection `M ≃ M`, read off from the additive action
(`AddAction.toPerm`); its inverse is the time-`(-t)` flow. -/
def flowEquiv (hc : IsMComplete v)
    (hv : CMDiff 1 (T% v))
    (t : ℝ) : M ≃ M :=
  letI := hc.addAction hv
  AddAction.toPerm t

@[simp] lemma flowEquiv_apply (hc : IsMComplete v)
    (hv : CMDiff 1 (T% v))
    (t : ℝ) (x : M) : hc.flowEquiv hv t x = hc.flow t x := rfl

/-- If the orbit of `x` revisits a point, it is periodic; `IsMIntegralCurve.periodic_of_eq`
applied to the orbit. -/
theorem periodic_flow_of_flow_eq (hc : IsMComplete v)
    (hv : CMDiff 1 (T% v))
    {x : M} {a b : ℝ} (h : hc.flow a x = hc.flow b x) :
    Function.Periodic (fun t ↦ hc.flow t x) (a - b) :=
  (hc.isMIntegralCurve_flow x).periodic_of_eq hv h

/-- If the orbit of `x` returns to `x` at time `S`, it is periodic with period `S`. -/
theorem periodic_flow_of_flow_eq_self (hc : IsMComplete v)
    (hv : CMDiff 1 (T% v))
    {x : M} {S : ℝ} (h : hc.flow S x = x) :
    Function.Periodic (fun t ↦ hc.flow t x) S := by
  have h0 : hc.flow S x = hc.flow 0 x := by rw [hc.flow_zero, h]
  simpa using hc.periodic_flow_of_flow_eq hv h0

/-- The permutation representation of the flow, the additive hom
`ℝ →+ Additive (Equiv.Perm M)` attached to the action (`AddAction.toPermHom`). For a `C^n` field,
`n ≥ 1`, on a Hausdorff Banach manifold without boundary its time-`t` maps are diffeomorphisms
(`IsMComplete.flowDiffeomorph`). -/
def flowHom (hc : IsMComplete v)
    (hv : CMDiff 1 (T% v)) :
    ℝ →+ Additive (Equiv.Perm M) :=
  letI := hc.addAction hv
  AddAction.toPermHom ℝ M

@[simp] lemma flowHom_apply (hc : IsMComplete v)
    (hv : CMDiff 1 (T% v))
    (t : ℝ) (x : M) : hc.flowHom hv (Multiplicative.ofAdd t) x = hc.flow t x := rfl

end Group

end IsMComplete
