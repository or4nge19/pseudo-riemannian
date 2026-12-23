/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.Topology.Algebra.ConstMulAction

/-!
# The group of affine isometries acts on the space

The affine isometries of a normed affine space `P` act on `P` by evaluation, faithfully and by
homeomorphisms, as `Homeomorph.applyMulAction` does for homeomorphisms. On a normed space an affine
isometry is its linear part followed by the translation by the image of `0`.

## Main definitions

* `AffineIsometryEquiv.applyMulAction`: the action of `P ≃ᵃⁱ[𝕜] P` on `P` by evaluation.

## Main statements

* `AffineIsometryEquiv.apply_eq_linearIsometryEquiv_add`: `e v = e.linearIsometryEquiv v + e 0`.
-/

@[expose] public section

namespace AffineIsometryEquiv

variable {𝕜 V P : Type*} [NormedField 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
  [PseudoMetricSpace P] [NormedAddTorsor V P]

/-- The group of affine isometries of `P` acts on `P` by evaluation. -/
instance applyMulAction : MulAction (P ≃ᵃⁱ[𝕜] P) P where
  smul e p := e p
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp]
theorem smul_def (e : P ≃ᵃⁱ[𝕜] P) (p : P) : e • p = e p :=
  rfl

/-- The action of the affine isometries is faithful. -/
instance apply_faithfulSMul : FaithfulSMul (P ≃ᵃⁱ[𝕜] P) P :=
  ⟨fun h ↦ ext h⟩

/-- Affine isometries act by homeomorphisms. -/
instance continuousConstSMul : ContinuousConstSMul (P ≃ᵃⁱ[𝕜] P) P :=
  ⟨fun e ↦ e.continuous⟩

/-- A group of affine isometries acts by homeomorphisms. -/
instance (S : Subgroup (P ≃ᵃⁱ[𝕜] P)) : ContinuousConstSMul S P where
  continuous_const_smul γ :=
    (continuous_const_smul (γ : P ≃ᵃⁱ[𝕜] P)).congr fun x ↦ (Subgroup.smul_def γ x).symm

/-- On a normed space, an affine isometry is its linear part followed by the translation by the
image of `0`. -/
theorem apply_eq_linearIsometryEquiv_add (e : V ≃ᵃⁱ[𝕜] V) (v : V) :
    e v = e.linearIsometryEquiv v + e 0 := by
  simpa using e.map_vadd 0 v

end AffineIsometryEquiv
