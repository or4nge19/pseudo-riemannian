/-
Copyright (c) 2019 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel, Floris van Doorn
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# `C^n` inversion of a family of continuous linear maps

`ContDiff{WithinAt,At,On,}.clm_inverse`: pointwise `ContinuousLinearMap.inverse` of a `C^n` family
is `C^n` wherever the family is invertible. These are the fork's additions to §`MapInverse` of
`Mathlib/Analysis/Calculus/ContDiff/Operations.lean`, the base case of inverting a metric.

## Port

Staged from the owner's Mathlib fork `cipollina/pseudo-riemannian-levi-civita@4267689a16` (base
`9b198489ca`), `Mathlib/Analysis/Calculus/ContDiff/Operations.lean`, under the fork's names (mode K
in `CLAUDE.md`). Delete this staging when the stack is merged into mathlib4. Adaptations to Mathlib
`d13f23b7` (Lean v4.34.1): the fork additions are extracted beside the upstream module, with
explicit context. Universe-named variables become `Type*`; the source file's local instance-priority
override is unnecessary for these four lemmas.
-/

@[expose] public section

open ContinuousLinearMap
open scoped ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type*}
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {s : Set E} {x : E} {n : ℕ∞ω}

/-- Pointwise inversion of a `C^n` family of continuous linear maps is `C^n` within a set, at a
point where the family is invertible. Only invertibility at that point is assumed: the family is
then invertible nearby, and `ContinuousLinearMap.inverse` is `C^n` there. -/
theorem ContDiffWithinAt.clm_inverse [CompleteSpace F] {A : E → F →L[𝕜] G}
    (hA : ContDiffWithinAt 𝕜 n A s x) (hA' : (A x).IsInvertible) :
    ContDiffWithinAt 𝕜 n (fun y ↦ ContinuousLinearMap.inverse (A y)) s x :=
  hA'.contDiffAt_map_inverse.comp_contDiffWithinAt x hA

/-- Pointwise inversion of a `C^n` family of continuous linear maps, invertible at the base point,
is `C^n` at that point. -/
theorem ContDiffAt.clm_inverse [CompleteSpace F] {A : E → F →L[𝕜] G}
    (hA : ContDiffAt 𝕜 n A x) (hA' : (A x).IsInvertible) :
    ContDiffAt 𝕜 n (fun y ↦ ContinuousLinearMap.inverse (A y)) x :=
  hA'.contDiffAt_map_inverse.comp x hA

/-- Pointwise inversion of a `C^n` family of continuous linear maps, invertible on a set, is `C^n`
on that set. -/
theorem ContDiffOn.clm_inverse [CompleteSpace F] {A : E → F →L[𝕜] G}
    (hA : ContDiffOn 𝕜 n A s) (hA' : ∀ x ∈ s, (A x).IsInvertible) :
    ContDiffOn 𝕜 n (fun y ↦ ContinuousLinearMap.inverse (A y)) s :=
  fun x hx ↦ (hA x hx).clm_inverse (hA' x hx)

/-- Pointwise inversion of a `C^n` family of everywhere-invertible continuous linear maps
is `C^n`. -/
theorem ContDiff.clm_inverse [CompleteSpace F] {A : E → F →L[𝕜] G}
    (hA : ContDiff 𝕜 n A) (hA' : ∀ x, (A x).IsInvertible) :
    ContDiff 𝕜 n fun y ↦ ContinuousLinearMap.inverse (A y) :=
  contDiff_iff_contDiffAt.2 fun x ↦ hA.contDiffAt.clm_inverse (hA' x)
