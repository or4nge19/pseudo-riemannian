/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.Geometry.Manifold.Diffeomorph
public import PseudoRiemannian.ToMathlib.Analysis.Normed.Affine.Isometry

/-!
# Diffeomorphisms of an action by `C^n` maps

An action of a group `G` on `M` by `C^n` maps (`ContMDiffConstSMul`, no structure on `G`) acts by
`C^n` diffeomorphisms, `MulAction.toDiffeomorph g`; Mathlib's `Diffeomorph` constructions from an
action ask a manifold structure on `G` and a jointly `C^n` action. A subgroup of such a group
acts by `C^n` maps, and the affine isometries of a normed space act by maps of every class.

## Main definitions

* `MulAction.toDiffeomorph`, `AddAction.toDiffeomorph`: `x ↦ g • x` as a diffeomorphism.

## Main statements

* `Diffeomorph.smul_eq_toDiffeomorph`: Mathlib's `Diffeomorph.smul` is its case of a jointly `C^n`
  action.
-/

@[expose] public section

open scoped Manifold ContDiff

section Action

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ∞ω} {G : Type*} [Group G] [MulAction G M] [ContMDiffConstSMul I n G M]

/-- The diffeomorphism `x ↦ g • x` of an action by `C^n` maps. -/
@[to_additive /-- The diffeomorphism `x ↦ g +ᵥ x` of an additive action by `C^n` maps. -/]
def MulAction.toDiffeomorph (g : G) : M ≃ₘ^n⟮I, I⟯ M where
  toFun := (g • ·)
  invFun := (g⁻¹ • ·)
  left_inv := inv_smul_smul g
  right_inv := smul_inv_smul g
  contMDiff_toFun := contMDiff_const_smul g
  contMDiff_invFun := contMDiff_const_smul g⁻¹

@[to_additive (attr := simp)]
theorem MulAction.coe_toDiffeomorph (g : G) :
    ⇑(MulAction.toDiffeomorph g : M ≃ₘ^n⟮I, I⟯ M) = (g • ·) :=
  rfl

/-- Mathlib's `Diffeomorph.smul` of a jointly `C^n` action, on a manifold `G`, is
`MulAction.toDiffeomorph`. -/
@[to_additive /-- Mathlib's `Diffeomorph.vadd` of a jointly `C^n` additive action is
`AddAction.toDiffeomorph`. -/]
theorem Diffeomorph.smul_eq_toDiffeomorph {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace 𝕜 E₀]
    {H₀ : Type*} [TopologicalSpace H₀] (I₀ : ModelWithCorners 𝕜 E₀ H₀) {G₀ : Type*} [Group G₀]
    [TopologicalSpace G₀] [ChartedSpace H₀ G₀] [MulAction G₀ M] [ContMDiffSMul I₀ I n G₀ M]
    (g : G₀) :
    letI : ContMDiffConstSMul I n G₀ M :=
      ⟨fun g ↦ ContMDiffSMul.contMDiff_const_smul (I := I₀) (M := M) g⟩
    Diffeomorph.smul I₀ I n g = MulAction.toDiffeomorph (I := I) (n := n) (M := M) g :=
  rfl

/-- A subgroup of a group acting by `C^n` maps acts by `C^n` maps. -/
@[to_additive /-- A subgroup of an additive group acting by `C^n` maps acts by `C^n` maps. -/]
instance Subgroup.contMDiffConstSMul (S : Subgroup G) : ContMDiffConstSMul I n S M where
  contMDiff_const_smul γ :=
    (contMDiff_const_smul (γ : G)).congr fun x ↦ (Subgroup.smul_def γ x).symm

end Action

/-- The affine isometries of a normed space act by maps of every class. -/
instance AffineIsometryEquiv.contMDiffConstSMul {𝕜 V : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] {n : ℕ∞ω} :
    ContMDiffConstSMul 𝓘(𝕜, V) n (V ≃ᵃⁱ[𝕜] V) V where
  contMDiff_const_smul e := e.toAffineIsometry.toContinuousAffineMap.contDiff.contMDiff
