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

Let `M` be a manifold and `v : (x : M) → TangentSpace I x` a vector field.  `v` is **complete**
when through every point `x` there passes a *global* integral curve — one defined for all time
`t : ℝ` (`IsMComplete`).  By uniqueness of integral curves
(`isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless`) that global curve is unique, so a complete
vector field determines a canonical **flow** `IsMComplete.flow : ℝ → M → M`, `flow t x = ` "the
point reached at time `t` from `x`".

The flow satisfies `flow 0 = id` (`flow_zero`) and the **group law**
`flow (s + t) = flow s ∘ flow t` (`flow_add`), i.e. it is an additive action of `ℝ` on `M`
(`IsMComplete.addAction`).  Consequently each `flow t` is a bijection with inverse `flow (-t)`
(`flowEquiv`), and `t ↦ flow t` is the associated permutation representation (`flowHom`).

Mathlib already has the target ontology: `Flow ℝ M` (`Mathlib.Dynamics.Flow`) is a **continuous**
additive action of `ℝ`, which is exactly a one-parameter group of transformations, and it comes
with `toHomeomorph`, `toAddAction`, `orbit`, `IsInvariant`, `restrict`, `reverse`.  What Mathlib
lacks is the *construction of a `Flow` from a complete vector field*.  Since `Flow` bundles
**joint** continuity in `(t, x)`, which needs dependence on initial conditions, this file supplies
only the algebraic layer (the `AddAction ℝ M`); joint smoothness of `(t, x) ↦ flow t x`, and the
time-`t` maps as diffeomorphisms, are in `IntegralCurve/FlowSmooth`.

## Main definitions

* `IsMComplete v` — `v` admits a global integral curve through every point.
* `IsMComplete.flow` — the flow map `ℝ → M → M`, defined from completeness alone.
* `IsMComplete.addAction` — the flow as an `AddAction ℝ M` (the Mathlib-native algebraic layer).
* `IsMComplete.flowEquiv` / `IsMComplete.flowHom` — the time-`t` bijection and the permutation
  representation, read off from `addAction`.

## Main results

* `IsMComplete.flow_eq_of_isMIntegralCurve` — the flow is independent of any choices: it agrees with
  *every* global integral curve through the base point.
* `IsMComplete.flow_add` — the group law `flow (s + t) = flow s ∘ flow t`.
* `IsMComplete.flow_neg_left` / `_neg_right` — `flow (-t)` inverts `flow t`.

## Implementation notes

The flow depends only on `IsMComplete v`; the `C¹` hypothesis `hv` enters exclusively through the
group-law theorems, where integral-curve uniqueness is invoked.  Smoothness of `flow t` in the base
point is the separate analytic question of smooth dependence on initial conditions, answered in
`IntegralCurve/FlowSmooth` (`IsMComplete.contMDiffAt_flow`).
Sufficient conditions for completeness (e.g. compactness of `M`, via a uniform existence time) are
left to follow-up.

## References

* [Lee, J. M. (2012). *Introduction to Smooth Manifolds*. Springer New York.][lee2012], §9.
* Arnold, *Mathematical Methods of Classical Mechanics*, §1 (phase flows).

## Tags

flow, vector field, integral curve, one-parameter group

## Provenance

Ported from AutoFormalizer (`Axiomatic_AI`, Apache 2.0),
`Noether/Mathlib/Geometry/Manifold/IntegralCurve/Flow.lean` at commit `e6a5f970` (Lean v4.33.0,
Mathlib `c92631ba`). Pin adaptations: module system (`public import`,
`@[expose] public noncomputable section`); docstrings reflowed to 100 columns, and references to
the unported `FlowContinuous.lean` (`IsMComplete.toFlow`) replaced by the smooth layer
`IntegralCurve/FlowSmooth`. Statements and proofs unchanged.
-/

@[expose] public noncomputable section

open Set Function
open scoped Manifold Topology

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {v : (x : M) → TangentSpace I x}

/-- **A constant curve is an integral curve of `v` iff its base point is an equilibrium** of `v`
(`v x₀ = 0`).  The `←` direction is Mathlib's `isMIntegralCurve_const`; this upgrades it to an
iff.  A pure fact about integral curves, independent of completeness. -/
theorem isMIntegralCurve_const_iff {x₀ : M} :
    IsMIntegralCurve (fun _ : ℝ ↦ x₀) v ↔ v x₀ = 0 := by
  refine ⟨fun h => ?_, isMIntegralCurve_const⟩
  have h2 : HasMFDerivAt (𝓘(ℝ, ℝ)) I (fun _ : ℝ ↦ x₀) 0 0 := hasMFDerivAt_const ..
  have he : ((1 : ℝ →L[ℝ] ℝ).smulRight (v ((fun _ : ℝ ↦ x₀) 0))) = 0 :=
    (h 0).mfderiv.symm.trans h2.mfderiv
  simpa using congrArg (fun L => L (1 : ℝ)) he

/-- A vector field `v` on `M` is **complete** when through every point there passes a *global*
integral curve, i.e. an integral curve defined for all time `t : ℝ`.  This is the honest hypothesis
under which `v` generates a flow (a one-parameter group of transformations); by uniqueness of
integral curves the global curve through each point is unique, so no choice is recorded in the
predicate. -/
def IsMComplete (v : (x : M) → TangentSpace I x) : Prop :=
  ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v

namespace IsMComplete

/-- The **flow** of a complete vector field: `hc.flow t x` is the point reached at time `t` by the
integral curve starting at `x`.  It is defined from completeness alone; canonicity (independence of
the underlying choice) is `flow_eq_of_isMIntegralCurve`. -/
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

/-- **The flow is canonical**: it agrees with *every* global integral curve through the base point,
so it does not depend on the choice made in its definition.  This is what makes `flow` a genuine
definition rather than a stored choice. -/
theorem flow_eq_of_isMIntegralCurve (hc : IsMComplete v)
    (hv : CMDiff 1 (T% v))
    {γ : ℝ → M} (hγ : IsMIntegralCurve γ v) {x : M} (h0 : γ 0 = x) (t : ℝ) :
    hc.flow t x = γ t := by
  have key : (fun s ↦ hc.flow s x) = γ :=
    isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) hv
      (hc.isMIntegralCurve_flow x) hγ (by rw [flow_zero, h0])
  exact congrFun key t

/-- **The fixed points of the flow are exactly the equilibria of `v`.** -/
theorem forall_flow_eq_self_iff (hc : IsMComplete v)
    (hv : CMDiff 1 (T% v))
    {x₀ : M} : (∀ t, hc.flow t x₀ = x₀) ↔ v x₀ = 0 := by
  refine ⟨fun h => isMIntegralCurve_const_iff.1 ?_, fun h t => ?_⟩
  · have : (fun t ↦ hc.flow t x₀) = (fun _ : ℝ ↦ x₀) := funext h
    exact this ▸ hc.isMIntegralCurve_flow x₀
  · exact hc.flow_eq_of_isMIntegralCurve hv (isMIntegralCurve_const_iff.2 h) rfl t

/-- **Equilibria are fixed points of the flow**: if `v x₀ = 0` then `x₀` is fixed by every `flow t`.
-/
theorem flow_eq_self_of_eq_zero (hc : IsMComplete v)
    (hv : CMDiff 1 (T% v))
    {x₀ : M} (h : v x₀ = 0) (t : ℝ) : hc.flow t x₀ = x₀ :=
  (hc.forall_flow_eq_self_iff hv).2 h t

/-- **The flow group law**: `φ_{s+t} = φ_s ∘ φ_t`, pointwise.  This is the defining property of a
one-parameter group of transformations, and follows from uniqueness of integral curves. -/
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

/-- `φ_{-t}` is a left inverse of `φ_t`. -/
theorem flow_neg_left (hc : IsMComplete v)
    (hv : CMDiff 1 (T% v))
    (t : ℝ) (x : M) : hc.flow (-t) (hc.flow t x) = x := by
  rw [← hc.flow_add hv, neg_add_cancel, flow_zero]

/-- `φ_{-t}` is a right inverse of `φ_t`. -/
theorem flow_neg_right (hc : IsMComplete v)
    (hv : CMDiff 1 (T% v))
    (t : ℝ) (x : M) : hc.flow t (hc.flow (-t) x) = x := by
  rw [← hc.flow_add hv, add_neg_cancel, flow_zero]

/-- **The flow as an additive action of `ℝ` on `M`** — the Mathlib-native algebraic layer of a
one-parameter group of transformations, whose axioms are exactly `flow_zero` and `flow_add`.  A
`def` rather than an `instance` (mirroring Mathlib's `Flow.toAddAction`), since it depends on `hc`
and `hv`. -/
@[implicit_reducible]
def addAction (hc : IsMComplete v)
    (hv : CMDiff 1 (T% v)) : AddAction ℝ M where
  vadd := hc.flow
  add_vadd := hc.flow_add hv
  zero_vadd := hc.flow_zero

/-- The time-`t` flow as a **bijection** `M ≃ M`, read off from the additive action
(`AddAction.toPerm`); its inverse is the time-`(-t)` flow. -/
def flowEquiv (hc : IsMComplete v)
    (hv : CMDiff 1 (T% v))
    (t : ℝ) : M ≃ M :=
  letI := hc.addAction hv
  AddAction.toPerm t

@[simp] lemma flowEquiv_apply (hc : IsMComplete v)
    (hv : CMDiff 1 (T% v))
    (t : ℝ) (x : M) : hc.flowEquiv hv t x = hc.flow t x := rfl

/-- **Closed orbits are periodic**: if the orbit of `x` revisits a point, it is periodic.  A
corollary of Mathlib's `IsMIntegralCurve.periodic_of_eq` applied to the orbit. -/
theorem periodic_flow_of_flow_eq (hc : IsMComplete v)
    (hv : CMDiff 1 (T% v))
    {x : M} {a b : ℝ} (h : hc.flow a x = hc.flow b x) :
    Function.Periodic (fun t ↦ hc.flow t x) (a - b) :=
  (hc.isMIntegralCurve_flow x).periodic_of_eq hv h

/-- **Closed orbits are periodic** (base-point form): if the orbit of `x` returns to `x` at time `S`
then it is periodic with period `S`. -/
theorem periodic_flow_of_flow_eq_self (hc : IsMComplete v)
    (hv : CMDiff 1 (T% v))
    {x : M} {S : ℝ} (h : hc.flow S x = x) :
    Function.Periodic (fun t ↦ hc.flow t x) S := by
  have h0 : hc.flow S x = hc.flow 0 x := by rw [hc.flow_zero, h]
  simpa using hc.periodic_flow_of_flow_eq hv h0

/-- **The permutation representation of the flow**: the additive hom `ℝ →+ Additive (Equiv.Perm M)`
attached to the action (`AddAction.toPermHom`).  This is the group-theoretic content of a global
flow; its time-`t` maps are diffeomorphisms (`IsMComplete.flowDiffeomorph`). -/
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
