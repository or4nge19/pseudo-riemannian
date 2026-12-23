/-
Copyright (c) 2025 Michael Rothgang, Pepa Montero, Archibald Browne, Enrique Díaz,
Juan José Madrigal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Rothgang, Pepa Montero, Archibald Browne, Enrique Díaz, Juan José Madrigal
-/
module

public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.Geometry.Manifold.Instances.Quotient
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.ContMDiffTransitions

/-!
# Quotients of manifolds

This is the part of Mathlib's `Mathlib.Geometry.Manifold.Instances.Quotient` (Mathlib PRs #46414
and #40727) merged after this library's Mathlib pin: delete it at the next version bump. The
lemma is Mathlib's. Mathlib's instance is stated for the charted space
`chartedSpaceOfRightInverse Quotient.out_eq`; the charted space instance at the pin is
`chartedSpace Quotient.mk_surjective`, so the instance here is `IsLocalHomeomorph.isManifold`, the
same theorem for that right inverse. Both structures have the same maximal atlas
(`MulAction.maximalAtlas_chartedSpaceOfRightInverse_out_eq`).

## Main results

* `MulAction.contMDiffTransitions_quotientMk`: if the action is `C^n`, the quotient map
  `M → orbitRel.Quotient G M` satisfies `ContMDiffTransitions`.
* the `IsManifold I n (orbitRel.Quotient G M)` instance: if, additionally, the action is free and
  properly discontinuous, the quotient is a `C^n` manifold.

## Tags

smooth manifold, smooth action, quotient manifold
-/

public noncomputable section

open scoped ContDiff

namespace MulAction

variable
  {M : Type*} [TopologicalSpace M]
  {G : Type*} [Group G] [MulAction G M]
  {H : Type*} [TopologicalSpace H] [ChartedSpace H M]
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω} [ContMDiffConstSMul I n G M]

/-- The quotient map of a group of is `C^n` homeomorphisms satisfies `ContMDiffTransitions`. -/
@[to_additive]
lemma contMDiffTransitions_quotientMk :
    ContMDiffTransitions I n (Quotient.mk (orbitRel G M)) := by
  intro x y hxy
  obtain ⟨g, rfl⟩ := mem_orbit_iff.mp (Quotient.exact hxy.symm)
  refine ⟨(g • ·), rfl, (contMDiff_const_smul g).contMDiffAt, .of_eq ?_⟩
  ext z
  simp

variable [ProperlyDiscontinuousSMul G M] [ContinuousConstSMul G M] [IsCancelSMul G M]
  [T2Space M] [LocallyCompactSpace M]

variable [IsManifold I n M]

/-- The quotient of a `C^n` manifold by a group of `C^n` homeomorphisms is a `C^n` manifold,
provided the group action is free and properly discontinuous. -/
@[to_additive]
instance : IsManifold I n (orbitRel.Quotient G M) :=
  isLocalHomeomorph_quotientMk_of_properlyDiscontinuousSMul.isManifold Quotient.mk_surjective
    contMDiffTransitions_quotientMk

end MulAction

end
