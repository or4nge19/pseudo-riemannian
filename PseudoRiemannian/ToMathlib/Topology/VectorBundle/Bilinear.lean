/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Topology.VectorBundle.Hom
public import PseudoRiemannian.ToMathlib.Topology.VectorBundle.Basic

/-!
# Continuous bilinear maps between fibres of vector bundles

The fibres of a topological vector bundle carry no norm, but they are normable
(`VectorBundle.isNormableSpace`). So a bilinear map between fibres that is continuous in the strong
topology of `E₁ x →L[𝕜] E₂ x →L[𝕜] E₃ x` is jointly continuous, and Mathlib's
`ContinuousLinearMap.flip` of normable spaces applies to it.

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
/-- **A continuous bilinear map between fibres is jointly continuous**: the fibres are normable
(`VectorBundle.isNormableSpace`), and for their norms it is a bounded bilinear map. -/
theorem continuous₂ {x : B} (b : E₁ x →L[𝕜] E₂ x →L[𝕜] E₃ x) :
    Continuous fun p : E₁ x × E₂ x => b p.1 p.2 := by
  let _ := VectorBundle.isNormableSpace 𝕜 F₁ E₁ x
  let _ := VectorBundle.isNormableSpace 𝕜 F₂ E₂ x
  let _ := VectorBundle.isNormableSpace 𝕜 F₃ E₃ x
  let _ := IsNormableSpace.toSeminormedAddCommGroup 𝕜 (E₁ x)
  let _ := IsNormableSpace.toNormedSpace 𝕜 (E₁ x)
  let _ := IsNormableSpace.toSeminormedAddCommGroup 𝕜 (E₂ x)
  let _ := IsNormableSpace.toNormedSpace 𝕜 (E₂ x)
  let _ := IsNormableSpace.toSeminormedAddCommGroup 𝕜 (E₃ x)
  let _ := IsNormableSpace.toNormedSpace 𝕜 (E₃ x)
  exact b.isBoundedBilinearMap.continuous

include F₁ F₂ F₃ in
/-- `VectorBundle.continuous₂` in the form the exterior product `ContinuousAlternatingMap.wedge`
asks, through the underlying bilinear map. -/
theorem continuous_toLinearMap₁₂ {x : B} (b : E₁ x →L[𝕜] E₂ x →L[𝕜] E₃ x) :
    Continuous fun p : E₁ x × E₂ x => b.toLinearMap₁₂ p.1 p.2 :=
  continuous₂ F₁ F₂ F₃ b

end VectorBundle
