/-
Copyright (c) 2024 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel, Floris van Doorn
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import PseudoRiemannian.ToMathlib.Topology.VectorBundle.Basic

/-!
# Inversion of a differentiable family of continuous linear maps on a manifold

`MDifferentiable{WithinAt,At,On,}.clm_inverse`: the differentiability analogue of
`ContMDiffWithinAt.clm_inverse`. These are the fork's additions to
`Mathlib/Geometry/Manifold/MFDeriv/NormedSpace.lean`.

## Port

Staged from the owner's Mathlib fork `cipollina/pseudo-riemannian-levi-civita@4267689a16` (base
`9b198489ca`), `Mathlib/Geometry/Manifold/MFDeriv/NormedSpace.lean`, under the fork's names (mode K
in `CLAUDE.md`). Delete this staging when the stack is merged into mathlib4. Adaptations to Mathlib
`d13f23b7` (Lean v4.34.1): the fork additions are extracted beside the upstream module, with
explicit context.
-/

public section

open Set ChartedSpace IsManifold
open scoped Topology Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] {F₂ : Type*} [NormedAddCommGroup F₂]
  [NormedSpace 𝕜 F₂]

/-! ### Inversion of a family of continuous linear maps -/

/-- Pointwise inversion of a differentiable family of continuous linear maps is differentiable
within a set, at a point where the family is invertible. Only invertibility at the base point is
assumed. This is the differentiability analogue of `ContMDiffWithinAt.clm_inverse`. -/
theorem MDifferentiableWithinAt.clm_inverse [CompleteSpace F₁] {A : M → F₁ →L[𝕜] F₂} {s : Set M}
    {x : M} (hA : MDiffAt[s] A x) (hinv : (A x).IsInvertible) :
    MDiffAt[s] (fun y ↦ ContinuousLinearMap.inverse (A y) : M → F₂ →L[𝕜] F₁) x :=
  DifferentiableAt.comp_mdifferentiableWithinAt
    ((hinv.contDiffAt_map_inverse (n := 1)).differentiableAt one_ne_zero) hA

/-- Pointwise inversion of a differentiable family of continuous linear maps, invertible at the
base point, is differentiable at that point. -/
theorem MDifferentiableAt.clm_inverse [CompleteSpace F₁] {A : M → F₁ →L[𝕜] F₂} {x : M}
    (hA : MDiffAt A x) (hinv : (A x).IsInvertible) :
    MDiffAt (fun y ↦ ContinuousLinearMap.inverse (A y) : M → F₂ →L[𝕜] F₁) x :=
  DifferentiableAt.comp_mdifferentiableWithinAt
    ((hinv.contDiffAt_map_inverse (n := 1)).differentiableAt one_ne_zero) hA

/-- Pointwise inversion of a differentiable family of continuous linear maps, invertible on a set,
is differentiable on that set. -/
theorem MDifferentiableOn.clm_inverse [CompleteSpace F₁] {A : M → F₁ →L[𝕜] F₂} {s : Set M}
    (hA : MDiff[s] A) (hinv : ∀ x ∈ s, (A x).IsInvertible) :
    MDiff[s] (fun y ↦ ContinuousLinearMap.inverse (A y) : M → F₂ →L[𝕜] F₁) :=
  fun x hx ↦ (hA x hx).clm_inverse (hinv x hx)

/-- Pointwise inversion of a differentiable family of everywhere-invertible continuous linear maps
is differentiable. -/
theorem MDifferentiable.clm_inverse [CompleteSpace F₁] {A : M → F₁ →L[𝕜] F₂}
    (hA : MDiff A) (hinv : ∀ x, (A x).IsInvertible) :
    MDiff (fun y ↦ ContinuousLinearMap.inverse (A y) : M → F₂ →L[𝕜] F₁) :=
  fun x ↦ (hA x).clm_inverse (hinv x)
