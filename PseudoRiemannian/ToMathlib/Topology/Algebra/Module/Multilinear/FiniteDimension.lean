/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.Multilinear.Basic

/-!
# Multilinear maps on finite-dimensional spaces are continuous

A multilinear map on finitely many finite-dimensional Hausdorff topological vector spaces over a
complete nontrivially normed field is continuous, with values in any topological module with
continuous addition and scalar multiplication (`MultilinearMap.continuous_of_finiteDimensional`).
It is the multilinear case of Mathlib's `LinearMap.continuous_of_finiteDimensional`, by expansion
in bases. No norm is needed on the sources or the target.
-/

@[expose] public section

namespace MultilinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {ι : Type*} [Finite ι]
  {E : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)] [∀ i, TopologicalSpace (E i)]
  [∀ i, IsTopologicalAddGroup (E i)] [∀ i, ContinuousSMul 𝕜 (E i)] [∀ i, T2Space (E i)]
  [∀ i, FiniteDimensional 𝕜 (E i)] {F : Type*} [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F]
  [ContinuousAdd F] [ContinuousSMul 𝕜 F]

/-- **A multilinear map on finite-dimensional Hausdorff spaces is continuous**: it is a finite sum
of products of coordinates times fixed values. -/
theorem continuous_of_finiteDimensional (f : MultilinearMap (RingHom.id 𝕜) E F) :
    Continuous f := by
  classical
  cases nonempty_fintype ι
  let b (i : ι) := Module.finBasis 𝕜 (E i)
  have he : ⇑f = fun x ↦ ∑ w : ∀ i, Fin (Module.finrank 𝕜 (E i)),
      (∏ i, (b i).coord (w i) (x i)) • f fun i ↦ b i (w i) := funext fun x ↦ by
    conv_lhs => rw [← funext fun i ↦ (b i).sum_repr (x i)]
    rw [f.map_sum]
    exact Finset.sum_congr rfl fun w _ ↦ f.map_smul_univ _ _
  rw [he]
  exact continuous_finsetSum _ fun w _ ↦ (continuous_finsetProd _ fun i _ ↦
    ((b i).coord (w i)).continuous_of_finiteDimensional.comp (continuous_apply i)).smul
      continuous_const

end MultilinearMap
