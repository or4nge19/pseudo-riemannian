/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Topology.VectorBundle.Hom

/-!
# Continuous bilinear maps between fibres of vector bundles

The fibres of a topological vector bundle carry no norm, but each is linearly homeomorphic to its
normed model fibre. So a bilinear map between fibres that is continuous in the strong topology of
`E₁ x →L[𝕜] E₂ x →L[𝕜] E₃ x` is jointly continuous, and its flip is again continuous in that
topology. The trivializations enter the proofs only; the flip is the algebraic one.

## Main definitions

* `VectorBundle.flip`: the flip `w ↦ v ↦ b v w` of a continuous bilinear map between fibres.

## Main statements

* `VectorBundle.continuous₂`, `VectorBundle.continuous_toLinearMap₁₂`: a continuous bilinear map
  between fibres is jointly continuous.
-/

@[expose] public section

open Bundle

namespace VectorBundle

variable {𝕜 B : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]
  (F₁ : Type*) [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] {E₁ : B → Type*}
  [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)]
  [∀ x, TopologicalSpace (E₁ x)] [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
  (F₂ : Type*) [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] {E₂ : B → Type*}
  [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)]
  [∀ x, TopologicalSpace (E₂ x)] [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
  (F₃ : Type*) [NormedAddCommGroup F₃] [NormedSpace 𝕜 F₃] {E₃ : B → Type*}
  [TopologicalSpace (TotalSpace F₃ E₃)] [∀ x, AddCommGroup (E₃ x)] [∀ x, Module 𝕜 (E₃ x)]
  [∀ x, TopologicalSpace (E₃ x)] [∀ x, IsTopologicalAddGroup (E₃ x)]
  [∀ x, ContinuousSMul 𝕜 (E₃ x)] [FiberBundle F₃ E₃] [VectorBundle 𝕜 F₃ E₃]

include F₁ F₂ F₃ in
/-- **A continuous bilinear map between fibres is jointly continuous**: read in the
trivializations at `x` it is a continuous bilinear map of normed spaces. -/
theorem continuous₂ {x : B} (b : E₁ x →L[𝕜] E₂ x →L[𝕜] E₃ x) :
    Continuous fun p : E₁ x × E₂ x => b p.1 p.2 := by
  let e₁ := (trivializationAt F₁ E₁ x).continuousLinearEquivAt 𝕜 x
    (FiberBundle.mem_baseSet_trivializationAt F₁ E₁ x)
  let e₂ := (trivializationAt F₂ E₂ x).continuousLinearEquivAt 𝕜 x
    (FiberBundle.mem_baseSet_trivializationAt F₂ E₂ x)
  let e₃ := (trivializationAt F₃ E₃ x).continuousLinearEquivAt 𝕜 x
    (FiberBundle.mem_baseSet_trivializationAt F₃ E₃ x)
  let b' : F₁ →L[𝕜] F₂ →L[𝕜] F₃ :=
    ((e₂.arrowCongr e₃ : (E₂ x →L[𝕜] E₃ x) ≃L[𝕜] (F₂ →L[𝕜] F₃)) : _ →L[𝕜] _).comp
      (b.comp (e₁.symm : F₁ →L[𝕜] E₁ x))
  refine (e₃.symm.continuous.comp (b'.isBoundedBilinearMap.continuous.comp
    (e₁.continuous.prodMap e₂.continuous))).congr fun p => ?_
  simp [b']

include F₁ F₂ F₃ in
/-- `VectorBundle.continuous₂` in the form the exterior product `ContinuousAlternatingMap.wedge`
asks, through the underlying bilinear map. -/
theorem continuous_toLinearMap₁₂ {x : B} (b : E₁ x →L[𝕜] E₂ x →L[𝕜] E₃ x) :
    Continuous fun p : E₁ x × E₂ x => b.toLinearMap₁₂ p.1 p.2 :=
  continuous₂ F₁ F₂ F₃ b

/-- The *flip* `w ↦ v ↦ b v w` of a continuous bilinear map between fibres. It is continuous in
the strong topology because, read in the trivializations at `x`, it is the flip of a continuous
bilinear map of normed spaces. -/
def flip {x : B} (b : E₁ x →L[𝕜] E₂ x →L[𝕜] E₃ x) : E₂ x →L[𝕜] E₁ x →L[𝕜] E₃ x where
  toFun w :=
    { toFun := fun v => b v w
      map_add' := fun v v' => by simp
      map_smul' := fun t v => by simp
      cont := (continuous₂ F₁ F₂ F₃ b).comp (continuous_id.prodMk continuous_const) }
  map_add' w w' := ContinuousLinearMap.ext fun v => by simp
  map_smul' t w := ContinuousLinearMap.ext fun v => by simp
  cont := by
    let e₁ := (trivializationAt F₁ E₁ x).continuousLinearEquivAt 𝕜 x
      (FiberBundle.mem_baseSet_trivializationAt F₁ E₁ x)
    let e₂ := (trivializationAt F₂ E₂ x).continuousLinearEquivAt 𝕜 x
      (FiberBundle.mem_baseSet_trivializationAt F₂ E₂ x)
    let e₃ := (trivializationAt F₃ E₃ x).continuousLinearEquivAt 𝕜 x
      (FiberBundle.mem_baseSet_trivializationAt F₃ E₃ x)
    let b' : F₁ →L[𝕜] F₂ →L[𝕜] F₃ :=
      ((e₂.arrowCongr e₃ : (E₂ x →L[𝕜] E₃ x) ≃L[𝕜] (F₂ →L[𝕜] F₃)) : _ →L[𝕜] _).comp
        (b.comp (e₁.symm : F₁ →L[𝕜] E₁ x))
    let T : E₂ x →L[𝕜] E₁ x →L[𝕜] E₃ x :=
      ((e₁.arrowCongr e₃).symm : (F₁ →L[𝕜] F₃) →L[𝕜] (E₁ x →L[𝕜] E₃ x)).comp
        (b'.flip.comp (e₂ : E₂ x →L[𝕜] F₂))
    refine T.continuous.congr fun w => ContinuousLinearMap.ext fun v => ?_
    simp [T, b']

@[simp] theorem flip_apply {x : B} (b : E₁ x →L[𝕜] E₂ x →L[𝕜] E₃ x) (w : E₂ x) (v : E₁ x) :
    flip F₁ F₂ F₃ b w v = b v w :=
  rfl

end VectorBundle
