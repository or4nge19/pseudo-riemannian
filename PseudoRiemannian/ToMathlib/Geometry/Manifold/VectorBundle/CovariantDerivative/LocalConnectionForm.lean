/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivialization

/-!
# Local connection forms

The difference between a connection and the flat derivative of a trivialization is a native
endomorphism-valued one-form. Its evaluation on a differentiable section records precisely
the correction to the derivative of its coordinate readout.

The complete scalar field and finite-dimensional model fibre are inherited from Mathlib's
`IsCovariantDerivativeOn.difference`. No finite-dimensionality of the base is required.

Ported from
`Noether/Mathlib/Geometry/Manifold/VectorBundle/CovariantDerivative/LocalConnectionForm.lean`
at `AutoFormalizer@e6a5f970c556ae61c99c185707630ee983eb3065`. Pin adaptations: public modules,
local imports, exposed data, omission of the unused `IsManifold I 1 M` instance, and a
decomposition lemma for the connection. The separate connection-form smoothness development
is not imported.
-/

public noncomputable section

open Bundle Function Set
open scoped Manifold Topology

namespace CovariantDerivative

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x : M, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] [ContMDiffVectorBundle 1 F V I]
  {cov : (Π x : M, V x) → (Π x : M, TangentSpace I x →L[𝕜] V x)}

variable (I) in
/-- **The local connection form of `∇` relative to a trivialization `e`.**

The difference between `∇` and the flat covariant derivative that `e` carries on its base set,
as a one-form valued in the endomorphisms of `V`.  These are the connection coefficients
(Christoffel data) of `∇` in the frame `e`; outside `e.baseSet` it is `0` by convention, inherited
from `IsCovariantDerivativeOn.difference`. -/
@[expose]
def localConnectionForm (e : Trivialization F (π F V)) [e.IsLinear 𝕜] [MemTrivializationAtlas e]
    (hcov : IsCovariantDerivativeOn F cov e.baseSet) (x : M) :
    V x →L[𝕜] TangentSpace I x →L[𝕜] V x :=
  hcov.difference (e.isCovariantDerivativeOn_flatCovariantDerivative (I := I)) x

/-- **The defining readout of the connection coefficients**: on a differentiable section, `Γ_e`
computes the deviation of `∇` from the flat derivative of the frame `e`. -/
@[simp]
theorem localConnectionForm_apply (e : Trivialization F (π F V)) [e.IsLinear 𝕜]
    [MemTrivializationAtlas e] (hcov : IsCovariantDerivativeOn F cov e.baseSet)
    {x : M} (hx : x ∈ e.baseSet := by trivial) {σ : Π x, V x} (hσ : MDiffAt (T% σ) x) :
    localConnectionForm I e hcov x (σ x) = cov σ x - e.flatCovariantDerivative I σ x :=
  IsCovariantDerivativeOn.difference_apply _ _ hx hσ

/-- A connection is the derivative of the coordinate readout plus its connection form. -/
theorem eq_flatCovariantDerivative_add_localConnectionForm
    (e : Trivialization F (π F V)) [e.IsLinear 𝕜] [MemTrivializationAtlas e]
    (hcov : IsCovariantDerivativeOn F cov e.baseSet)
    {x : M} (hx : x ∈ e.baseSet) {σ : Π x, V x} (hσ : MDiffAt (T% σ) x) :
    cov σ x = e.flatCovariantDerivative I σ x + localConnectionForm I e hcov x (σ x) := by
  rw [localConnectionForm_apply e hcov hx hσ]
  abel

/-- **`Γ_e` measures the failure of `e` to be a parallel frame.**  It vanishes on the value of a
differentiable section exactly when `∇` agrees there with the flat derivative of `e`.

In particular `Γ_e` is not identically zero for a general connection: it is zero at `x` on all
differentiable sections precisely when `e` is parallel for `∇` at `x`. -/
theorem localConnectionForm_apply_eq_zero_iff (e : Trivialization F (π F V)) [e.IsLinear 𝕜]
    [MemTrivializationAtlas e] (hcov : IsCovariantDerivativeOn F cov e.baseSet)
    {x : M} (hx : x ∈ e.baseSet := by trivial) {σ : Π x, V x} (hσ : MDiffAt (T% σ) x) :
    localConnectionForm I e hcov x (σ x) = 0 ↔ cov σ x = e.flatCovariantDerivative I σ x := by
  rw [localConnectionForm_apply e hcov hx hσ, sub_eq_zero]

/-- The flat connection of a trivialization has vanishing connection coefficients in that same
trivialization — the frame `e` is parallel for its own flat derivative.  This is the base case of
the transformation law and the sanity check that the normalisation is right. -/
@[simp]
theorem localConnectionForm_flatCovariantDerivative (e : Trivialization F (π F V)) [e.IsLinear 𝕜]
    [MemTrivializationAtlas e] {x : M} (hx : x ∈ e.baseSet := by trivial)
    {σ : Π x, V x} (hσ : MDiffAt (T% σ) x) :
    localConnectionForm I e (e.isCovariantDerivativeOn_flatCovariantDerivative (I := I))
      x (σ x) = 0 := by
  rw [localConnectionForm_apply e _ hx hσ, sub_self]

end CovariantDerivative
