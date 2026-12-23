/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.GroupTheory.Perm.Subgroup
public import PseudoRiemannian.ToMathlib.LinearAlgebra.Alternating.DomCoprod
public import PseudoRiemannian.ToMathlib.Topology.Algebra.Module.Alternating.Basic

/-!
# Exterior products with a continuous pairing

Given continuous alternating maps `f` of degree `ι` and `g` of degree `κ` with values in `F` and
`G`, and a jointly continuous bilinear pairing `B : F → G → W`, their exterior product is a
continuous alternating map of degree `ι ⊕ κ` with values in `W`. Its underlying alternating map is
Mathlib's tensor-valued `AlternatingMap.domCoprod` followed by the linear map induced by `B`, and
it is a sum over the shuffles of the two blocks.

## Main definitions

* `ContinuousAlternatingMap.domCoprod`: the exterior product with a jointly continuous pairing.
* `ContinuousAlternatingMap.wedge`: the exterior product of maps on `Fin a` and `Fin b`, reindexed
  by `finSumFinEquiv` (Bourbaki, *Variétés* 7.8.2); its underlying map is `AlternatingMap.wedgeₗ`.

## Main statements

* `ContinuousAlternatingMap.domCoprod_apply`: the exterior product as a sum over permutations
  modulo permutations inside each block.
* `ContinuousAlternatingMap.domCoprod_compContinuousLinearMap`: pullback commutes with the
  exterior product.
* `ContinuousAlternatingMap.domCoprod_compContinuousAlternatingMap`: the exterior product is
  natural in the values, for maps of values that intertwine the pairings.
* `ContinuousAlternatingMap.domCoprod_apply_of_isEmpty_left`,
  `ContinuousAlternatingMap.domCoprod_apply_of_isEmpty_right`: with an empty block the exterior
  product is the pairing.

## Implementation notes

Continuity follows termwise from the joint continuity of the pairing. The source and coefficient
spaces need no norms, and no factorial is inverted.
-/

@[expose] public section

open Equiv
open scoped TensorProduct

namespace ContinuousAlternatingMap

variable {R M F G W ι κ : Type*} [CommSemiring R]
  [AddCommMonoid M] [Module R M] [TopologicalSpace M]
  [AddCommGroup F] [Module R F] [TopologicalSpace F]
  [AddCommGroup G] [Module R G] [TopologicalSpace G]
  [AddCommGroup W] [Module R W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Exterior multiplication with a jointly continuous bilinear pairing. -/
noncomputable def domCoprod {R M F G W ι κ : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [TopologicalSpace M]
    [AddCommGroup F] [Module R F] [TopologicalSpace F]
    [AddCommGroup G] [Module R G] [TopologicalSpace G]
    [AddCommGroup W] [Module R W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (B : F →ₗ[R] G →ₗ[R] W)
    (hB : Continuous fun p : F × G => B p.1 p.2)
    (f : M [⋀^ι]→L[R] F) (g : M [⋀^κ]→L[R] G) : M [⋀^ι ⊕ κ]→L[R] W :=
  { (TensorProduct.lift B).compAlternatingMap
      (f.toAlternatingMap.domCoprod g.toAlternatingMap) with
    cont := (continuous_finsetSum (f := fun σ v => TensorProduct.lift B
        (AlternatingMap.domCoprod.summand f.toAlternatingMap g.toAlternatingMap σ v)) Finset.univ
      fun σ _ => Quotient.inductionOn' σ fun σ =>
        ((continuous_const_smul (Perm.sign σ : ℤ)).comp (hB.comp
          ((f.cont.comp (continuous_pi fun i => continuous_apply (σ (Sum.inl i)))).prodMk
            (g.cont.comp (continuous_pi fun i => continuous_apply (σ (Sum.inr i))))))).congr
          fun _ => ((_root_.map_zsmul (TensorProduct.lift B) (Perm.sign σ : ℤ) _).trans
            (congrArg ((Perm.sign σ : ℤ) • ·) (TensorProduct.lift.tmul _ _))).symm).congr
      fun v => (_root_.map_sum (TensorProduct.lift B) _ _).symm.trans
        (congrArg (TensorProduct.lift B)
          ((_root_.sum_apply _ _ v).symm.trans (AlternatingMap.domCoprod_apply _ _ v).symm)) }

@[simp] theorem toAlternatingMap_domCoprod (B : F →ₗ[R] G →ₗ[R] W)
    (hB : Continuous fun p : F × G => B p.1 p.2)
    (f : M [⋀^ι]→L[R] F) (g : M [⋀^κ]→L[R] G) :
    (domCoprod B hB f g).toAlternatingMap =
      (TensorProduct.lift B).compAlternatingMap
        (f.toAlternatingMap.domCoprod g.toAlternatingMap) := rfl

/-- The exterior product is a sum over permutations modulo permutations inside each block. -/
theorem domCoprod_apply (B : F →ₗ[R] G →ₗ[R] W)
    (hB : Continuous fun p : F × G => B p.1 p.2)
    (f : M [⋀^ι]→L[R] F) (g : M [⋀^κ]→L[R] G) (v : ι ⊕ κ → M) :
    domCoprod B hB f g v = ∑ σ : Perm.ModSumCongr ι κ, TensorProduct.lift B
      (AlternatingMap.domCoprod.summand f.toAlternatingMap g.toAlternatingMap σ v) :=
  by
    change TensorProduct.lift B (f.toAlternatingMap.domCoprod g.toAlternatingMap v) = _
    simp only [AlternatingMap.domCoprod_apply, _root_.sum_apply, _root_.map_sum]

@[simp] theorem domCoprod_add_left [ContinuousAdd F] (B : F →ₗ[R] G →ₗ[R] W)
    (hB : Continuous fun p : F × G => B p.1 p.2)
    (f₁ f₂ : M [⋀^ι]→L[R] F) (g : M [⋀^κ]→L[R] G) :
    domCoprod B hB (f₁ + f₂) g = domCoprod B hB f₁ g + domCoprod B hB f₂ g := by
  apply toAlternatingMap_injective
  simp only [toAlternatingMap_domCoprod, toAlternatingMap_add, AlternatingMap.domCoprod_add_left,
    LinearMap.compAlternatingMap_add]

@[simp] theorem domCoprod_add_right [ContinuousAdd G] (B : F →ₗ[R] G →ₗ[R] W)
    (hB : Continuous fun p : F × G => B p.1 p.2)
    (f : M [⋀^ι]→L[R] F) (g₁ g₂ : M [⋀^κ]→L[R] G) :
    domCoprod B hB f (g₁ + g₂) = domCoprod B hB f g₁ + domCoprod B hB f g₂ := by
  apply toAlternatingMap_injective
  simp only [toAlternatingMap_domCoprod, toAlternatingMap_add, AlternatingMap.domCoprod_add_right,
    LinearMap.compAlternatingMap_add]

@[simp] theorem domCoprod_smul_left [ContinuousConstSMul R F] [ContinuousConstSMul R W]
    (B : F →ₗ[R] G →ₗ[R] W) (hB : Continuous fun p : F × G => B p.1 p.2)
    (c : R) (f : M [⋀^ι]→L[R] F) (g : M [⋀^κ]→L[R] G) :
    domCoprod B hB (c • f) g = c • domCoprod B hB f g := by
  apply toAlternatingMap_injective
  simp only [toAlternatingMap_domCoprod, toAlternatingMap_smul, AlternatingMap.domCoprod_smul_left,
    LinearMap.compAlternatingMap_smul]

@[simp] theorem domCoprod_smul_right [ContinuousConstSMul R G] [ContinuousConstSMul R W]
    (B : F →ₗ[R] G →ₗ[R] W) (hB : Continuous fun p : F × G => B p.1 p.2)
    (c : R) (f : M [⋀^ι]→L[R] F) (g : M [⋀^κ]→L[R] G) :
    domCoprod B hB f (c • g) = c • domCoprod B hB f g := by
  apply toAlternatingMap_injective
  simp only [toAlternatingMap_domCoprod, toAlternatingMap_smul, AlternatingMap.domCoprod_smul_right,
    LinearMap.compAlternatingMap_smul]

/-- Pullback commutes with exterior multiplication. -/
theorem domCoprod_compContinuousLinearMap {M' : Type*}
    [AddCommMonoid M'] [Module R M'] [TopologicalSpace M']
    (B : F →ₗ[R] G →ₗ[R] W) (hB : Continuous fun p : F × G => B p.1 p.2)
    (f : M [⋀^ι]→L[R] F) (g : M [⋀^κ]→L[R] G) (A : M' →L[R] M) :
    domCoprod B hB (f.compContinuousLinearMap A) (g.compContinuousLinearMap A) =
      (domCoprod B hB f g).compContinuousLinearMap A := by
  ext v
  simp only [domCoprod_apply, compContinuousLinearMap_apply]
  apply Finset.sum_congr rfl
  intro σ _
  induction σ using Quotient.inductionOn' with | h σ => rfl

@[simp] theorem domCoprod_pairing_add (B C : F →ₗ[R] G →ₗ[R] W)
    (hB : Continuous fun p : F × G => B p.1 p.2)
    (hC : Continuous fun p : F × G => C p.1 p.2)
    (f : M [⋀^ι]→L[R] F) (g : M [⋀^κ]→L[R] G) :
    domCoprod (B + C) (hB.add hC) f g = domCoprod B hB f g + domCoprod C hC f g := by
  ext v
  exact congrArg (fun L : F ⊗[R] G →ₗ[R] W =>
    L (f.toAlternatingMap.domCoprod g.toAlternatingMap v))
    ((TensorProduct.lift.equiv (RingHom.id R) F G W).map_add B C)

@[simp] theorem domCoprod_pairing_smul [ContinuousConstSMul R W]
    (c : R) (B : F →ₗ[R] G →ₗ[R] W)
    (hB : Continuous fun p : F × G => B p.1 p.2)
    (f : M [⋀^ι]→L[R] F) (g : M [⋀^κ]→L[R] G) :
    domCoprod (c • B) ((continuous_const_smul c).comp hB) f g = c • domCoprod B hB f g := by
  ext v
  exact congrArg (fun L : F ⊗[R] G →ₗ[R] W =>
    L (f.toAlternatingMap.domCoprod g.toAlternatingMap v))
    ((TensorProduct.lift.equiv (RingHom.id R) F G W).map_smul c B)

/-- An empty right block contributes one shuffle, so exterior multiplication is just pairing. -/
theorem domCoprod_apply_of_isEmpty_right [IsEmpty κ] (B : F →ₗ[R] G →ₗ[R] W)
    (hB : Continuous fun p : F × G => B p.1 p.2)
    (f : M [⋀^ι]→L[R] F) (g : M [⋀^κ]→L[R] G) (v : ι ⊕ κ → M) :
    domCoprod B hB f g v = B (f (v ∘ Sum.inl)) (g (v ∘ Sum.inr)) :=
  (congrArg (TensorProduct.lift B) (AlternatingMap.domCoprod_apply_of_isEmpty_right _ _ v)).trans
    (TensorProduct.lift.tmul _ _)

/-- An empty left block contributes one shuffle, so exterior multiplication is just pairing. -/
theorem domCoprod_apply_of_isEmpty_left [IsEmpty ι] (B : F →ₗ[R] G →ₗ[R] W)
    (hB : Continuous fun p : F × G => B p.1 p.2)
    (f : M [⋀^ι]→L[R] F) (g : M [⋀^κ]→L[R] G) (v : ι ⊕ κ → M) :
    domCoprod B hB f g v = B (f (v ∘ Sum.inl)) (g (v ∘ Sum.inr)) :=
  (congrArg (TensorProduct.lift B) (AlternatingMap.domCoprod_apply_of_isEmpty_left _ _ v)).trans
    (TensorProduct.lift.tmul _ _)

/-- The exterior product is natural in the values: post-composing the factors with `φF` and `φG`
and pairing by `B'` is post-composing the product with `φW`, when
`B' (φF u) (φG v) = φW (B u v)`. -/
theorem domCoprod_compContinuousAlternatingMap {F' G' W' : Type*}
    [AddCommGroup F'] [Module R F'] [TopologicalSpace F']
    [AddCommGroup G'] [Module R G'] [TopologicalSpace G']
    [AddCommGroup W'] [Module R W'] [TopologicalSpace W'] [IsTopologicalAddGroup W']
    (B : F →ₗ[R] G →ₗ[R] W) (hB : Continuous fun p : F × G => B p.1 p.2)
    (B' : F' →ₗ[R] G' →ₗ[R] W') (hB' : Continuous fun p : F' × G' => B' p.1 p.2)
    {φF : F →L[R] F'} {φG : G →L[R] G'} {φW : W →L[R] W'}
    (h : ∀ u v, B' (φF u) (φG v) = φW (B u v)) (f : M [⋀^ι]→L[R] F) (g : M [⋀^κ]→L[R] G) :
    domCoprod B' hB' (φF.compContinuousAlternatingMap f) (φG.compContinuousAlternatingMap g) =
      φW.compContinuousAlternatingMap (domCoprod B hB f g) := by
  ext v
  rw [ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply, domCoprod_apply,
    domCoprod_apply, _root_.map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  induction σ using Quotient.inductionOn' with | h σ =>
  rw [AlternatingMap.domCoprod.summand_mk'', AlternatingMap.domCoprod.summand_mk'',
    _root_.smul_apply, _root_.smul_apply, MultilinearMap.domDomCongr_apply,
    MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply,
    MultilinearMap.domCoprod_apply, Units.smul_def, Units.smul_def, _root_.map_zsmul,
    _root_.map_zsmul, _root_.map_zsmul, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
  exact congrArg (((Perm.sign σ : ℤˣ) : ℤ) • ·) (h _ _)

section Wedge

variable {a b : ℕ}

/-- The *exterior product* of continuous alternating maps of degrees `a` and `b` through a jointly
continuous pairing `B` (Bourbaki, *Variétés* 7.8.2 (1)): `domCoprod`, reindexed by
`finSumFinEquiv`. -/
noncomputable def wedge {R M F G W : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [TopologicalSpace M]
    [AddCommGroup F] [Module R F] [TopologicalSpace F]
    [AddCommGroup G] [Module R G] [TopologicalSpace G]
    [AddCommGroup W] [Module R W] [TopologicalSpace W] [IsTopologicalAddGroup W] {a b : ℕ}
    (B : F →ₗ[R] G →ₗ[R] W) (hB : Continuous fun p : F × G => B p.1 p.2)
    (f : M [⋀^Fin a]→L[R] F) (g : M [⋀^Fin b]→L[R] G) : M [⋀^Fin (a + b)]→L[R] W :=
  (domCoprod B hB f g).domDomCongr finSumFinEquiv

theorem wedge_apply (B : F →ₗ[R] G →ₗ[R] W) (hB : Continuous fun p : F × G => B p.1 p.2)
    (f : M [⋀^Fin a]→L[R] F) (g : M [⋀^Fin b]→L[R] G) (v : Fin (a + b) → M) :
    wedge B hB f g v = domCoprod B hB f g (v ∘ finSumFinEquiv) :=
  rfl

/-- Forgetting continuity, the exterior product is `AlternatingMap.wedgeₗ`. -/
@[simp] theorem toAlternatingMap_wedge (B : F →ₗ[R] G →ₗ[R] W)
    (hB : Continuous fun p : F × G => B p.1 p.2) (f : M [⋀^Fin a]→L[R] F)
    (g : M [⋀^Fin b]→L[R] G) :
    (wedge B hB f g).toAlternatingMap =
      AlternatingMap.wedgeₗ B f.toAlternatingMap g.toAlternatingMap :=
  rfl

@[simp] theorem wedge_add_left [ContinuousAdd F] (B : F →ₗ[R] G →ₗ[R] W)
    (hB : Continuous fun p : F × G => B p.1 p.2) (f₁ f₂ : M [⋀^Fin a]→L[R] F)
    (g : M [⋀^Fin b]→L[R] G) :
    wedge B hB (f₁ + f₂) g = wedge B hB f₁ g + wedge B hB f₂ g := by
  ext v
  simp [wedge_apply]

@[simp] theorem wedge_add_right [ContinuousAdd G] (B : F →ₗ[R] G →ₗ[R] W)
    (hB : Continuous fun p : F × G => B p.1 p.2) (f : M [⋀^Fin a]→L[R] F)
    (g₁ g₂ : M [⋀^Fin b]→L[R] G) :
    wedge B hB f (g₁ + g₂) = wedge B hB f g₁ + wedge B hB f g₂ := by
  ext v
  simp [wedge_apply]

@[simp] theorem wedge_smul_left [ContinuousConstSMul R F] [ContinuousConstSMul R W]
    (B : F →ₗ[R] G →ₗ[R] W) (hB : Continuous fun p : F × G => B p.1 p.2) (c : R)
    (f : M [⋀^Fin a]→L[R] F) (g : M [⋀^Fin b]→L[R] G) :
    wedge B hB (c • f) g = c • wedge B hB f g := by
  ext v
  simp [wedge_apply]

@[simp] theorem wedge_smul_right [ContinuousConstSMul R G] [ContinuousConstSMul R W]
    (B : F →ₗ[R] G →ₗ[R] W) (hB : Continuous fun p : F × G => B p.1 p.2) (c : R)
    (f : M [⋀^Fin a]→L[R] F) (g : M [⋀^Fin b]→L[R] G) :
    wedge B hB f (c • g) = c • wedge B hB f g := by
  ext v
  simp [wedge_apply]

theorem wedge_pairing_add (B C : F →ₗ[R] G →ₗ[R] W)
    (hB : Continuous fun p : F × G => B p.1 p.2) (hC : Continuous fun p : F × G => C p.1 p.2)
    (f : M [⋀^Fin a]→L[R] F) (g : M [⋀^Fin b]→L[R] G) :
    wedge (B + C) (hB.add hC) f g = wedge B hB f g + wedge C hC f g := by
  ext v
  rw [wedge_apply, domCoprod_pairing_add B C hB hC]
  rfl

theorem wedge_pairing_smul [ContinuousConstSMul R W] (c : R) (B : F →ₗ[R] G →ₗ[R] W)
    (hB : Continuous fun p : F × G => B p.1 p.2) (f : M [⋀^Fin a]→L[R] F)
    (g : M [⋀^Fin b]→L[R] G) :
    wedge (c • B) ((continuous_const_smul c).comp hB) f g = c • wedge B hB f g := by
  ext v
  rw [wedge_apply, domCoprod_pairing_smul c B hB]
  rfl

/-- Pullback commutes with the exterior product. -/
theorem wedge_compContinuousLinearMap {M' : Type*} [AddCommMonoid M'] [Module R M']
    [TopologicalSpace M'] (B : F →ₗ[R] G →ₗ[R] W) (hB : Continuous fun p : F × G => B p.1 p.2)
    (f : M [⋀^Fin a]→L[R] F) (g : M [⋀^Fin b]→L[R] G) (A : M' →L[R] M) :
    wedge B hB (f.compContinuousLinearMap A) (g.compContinuousLinearMap A) =
      (wedge B hB f g).compContinuousLinearMap A := by
  rw [wedge, wedge, domCoprod_compContinuousLinearMap, domDomCongr_compContinuousLinearMap]

/-- The exterior product is natural in the values, for maps of values that intertwine the
pairings. -/
theorem wedge_compContinuousAlternatingMap {F' G' W' : Type*}
    [AddCommGroup F'] [Module R F'] [TopologicalSpace F']
    [AddCommGroup G'] [Module R G'] [TopologicalSpace G']
    [AddCommGroup W'] [Module R W'] [TopologicalSpace W'] [IsTopologicalAddGroup W']
    (B : F →ₗ[R] G →ₗ[R] W) (hB : Continuous fun p : F × G => B p.1 p.2)
    (B' : F' →ₗ[R] G' →ₗ[R] W') (hB' : Continuous fun p : F' × G' => B' p.1 p.2)
    {φF : F →L[R] F'} {φG : G →L[R] G'} {φW : W →L[R] W'}
    (h : ∀ u v, B' (φF u) (φG v) = φW (B u v)) (f : M [⋀^Fin a]→L[R] F)
    (g : M [⋀^Fin b]→L[R] G) :
    wedge B' hB' (φF.compContinuousAlternatingMap f) (φG.compContinuousAlternatingMap g) =
      φW.compContinuousAlternatingMap (wedge B hB f g) := by
  ext v
  rw [wedge_apply, domCoprod_compContinuousAlternatingMap B hB B' hB' h]
  rfl

end Wedge

end ContinuousAlternatingMap
