/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Contraction

/-! # Contraction of a vector-valued bilinear map with a contravariant tensor

The identity of a finite projective module is canonically a tensor in its dual tensored
with the module. Pairing it with a bilinear map and a map out of the dual contracts one
pair of indices. For free modules this is the sum over any pair of dual bases.
-/

public section

open Module TensorProduct

namespace LinearMap

variable {R E F W : Type*} [CommSemiring R] [AddCommMonoid E] [Module R E]
  [AddCommMonoid F] [Module R F] [AddCommMonoid W] [Module R W] [Module.Finite R E]
  [Module.Projective R E]

/-- Contract the two arguments of a bilinear map using a map from the dual of the
first argument to the second. No basis, metric or scalar-valuedness is required. -/
@[expose] noncomputable def contractBilinear (B : E →ₗ[R] F →ₗ[R] W) (A : Dual R E →ₗ[R] F) :
    W :=
  TensorProduct.lift (B.compl₂ A).flip ((dualTensorHomEquiv R E E).symm LinearMap.id)

/-- The contraction in a finite basis and its dual. -/
theorem contractBilinear_eq_sum {ι : Type*} [Fintype ι] (b : Basis ι R E)
    (B : E →ₗ[R] F →ₗ[R] W) (A : Dual R E →ₗ[R] F) :
    contractBilinear B A = ∑ i, B (b i) (A (b.coord i)) := by
  classical
  have hid : (dualTensorHomEquiv R E E).symm LinearMap.id = ∑ i, b.coord i ⊗ₜ[R] b i := by
    apply (dualTensorHomEquiv R E E).injective
    rw [LinearEquiv.apply_symm_apply, map_sum]
    ext v
    simp [b.sum_repr]
  simp [contractBilinear, hid]

end LinearMap
