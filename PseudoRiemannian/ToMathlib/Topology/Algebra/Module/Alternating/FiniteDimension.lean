/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.Algebra.Module.Alternating.Topology
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import PseudoRiemannian.ToMathlib.Topology.Algebra.Module.Multilinear.FiniteDimension

/-!
# Continuous alternating maps with values in a topological vector space

Two ways to build continuous alternating maps with values in a topological vector space `F`,
with no norm on the source or on `F`:

* an alternating map on a finite-dimensional Hausdorff space is continuous
  (`AlternatingMap.continuous_of_finiteDimensional`), so it is a continuous alternating map
  (`AlternatingMap.toContinuousAlternatingMap`); Hausdorff is forced, as the identity of the
  indiscrete real line shows;
* a scalar continuous alternating map `f` times a value depends continuously on the value,
  `z ↦ f.smulRight z`, for the topology of uniform convergence on bounded sets
  (`ContinuousAlternatingMap.continuous_smulRight`): Mathlib's `ContinuousMultilinearMap.smulRightL`
  without a norm.
-/

@[expose] public section

namespace ContinuousAlternatingMap

variable {𝕜 M F ι : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup M] [Module 𝕜 M]
  [TopologicalSpace M] [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F]

/-- **A scalar alternating map times a value is continuous in the value**: `z ↦ f.smulRight z`,
into the continuous alternating maps with values in a topological vector space. -/
theorem continuous_smulRight (f : M [⋀^ι]→L[𝕜] 𝕜) : Continuous fun z : F ↦ f.smulRight z := by
  have h : (fun z : F ↦ f.smulRight z) = fun z ↦
      ContinuousLinearMap.compContinuousAlternatingMapCLM 𝕜 M 𝕜 F ι
        (ContinuousLinearMap.toSpanSingletonCLE z) f :=
    funext fun z ↦ by ext v; simp
  rw [h]
  exact (continuous_eval_const f).comp
    ((ContinuousLinearMap.compContinuousAlternatingMapCLM 𝕜 M 𝕜 F ι).continuous.comp
      ContinuousLinearMap.toSpanSingletonCLE.continuous)

end ContinuousAlternatingMap

namespace AlternatingMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {E : Type*} [AddCommGroup E]
  [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [T2Space E]
  [FiniteDimensional 𝕜 E] {F : Type*} [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F]
  [ContinuousAdd F] [ContinuousSMul 𝕜 F] {ι : Type*} [Finite ι]

/-- **An alternating map on a finite-dimensional Hausdorff space is continuous**, with values in
any topological module with continuous addition and scalar multiplication. -/
theorem continuous_of_finiteDimensional (f : E [⋀^ι]→ₗ[𝕜] F) : Continuous f :=
  f.toMultilinearMap.continuous_of_finiteDimensional

/-- An alternating map on a finite-dimensional Hausdorff space, as a continuous one. -/
def toContinuousAlternatingMap (f : E [⋀^ι]→ₗ[𝕜] F) : E [⋀^ι]→L[𝕜] F :=
  { f with cont := f.continuous_of_finiteDimensional }

@[simp]
theorem coe_toContinuousAlternatingMap (f : E [⋀^ι]→ₗ[𝕜] F) :
    ⇑f.toContinuousAlternatingMap = ⇑f :=
  rfl

@[simp]
theorem toAlternatingMap_toContinuousAlternatingMap (f : E [⋀^ι]→ₗ[𝕜] F) :
    f.toContinuousAlternatingMap.toAlternatingMap = f :=
  rfl

end AlternatingMap
