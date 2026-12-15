/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Tensor
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.HomTrace
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion

/-!
# Lie differentiation of tensor fields

## Main statements

* `VectorField.lieDerivativeTensor` uses only the bracket and a local frame.
  `CovariantDerivative.lieDerivativeTensor_eq` compares it with any connection,
  retaining torsion in every slot. The evaluation formula on arbitrary test fields
  implies independence of the frame.
* `CovariantDerivative.tensor_domDomCongr` and `lieDerivativeTensor_domDomCongr`
  give naturality under permutations.
-/

public noncomputable section

open Bundle FiberBundle Function Filter VectorField
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {n : ℕ} {X Y : Π x : M, TangentSpace I x} {x : M}
  {T : Π x : M, (Fin n → TangentSpace I x) →ₘₗ[ℝ] ℝ}

namespace VectorField

/-- Bracket with a field constant in the preferred frame at the base point,
as an endomorphism of its tangent space. -/
@[expose] def frameBracket (I : ModelWithCorners ℝ E H) [IsManifold I 2 M]
    (X : Π x : M, TangentSpace I x) (x : M) : Module.End ℝ (TangentSpace I x) :=
  let e := trivializationAt E (TangentSpace I) x
  let W := fun (v : TangentSpace I x) (y : M) ↦
    e.symmL ℝ y (e.continuousLinearMapAt ℝ x v)
  have h (v) : MDiffAt (T% (W v)) x :=
    Trivialization.mdifferentiableAt_symmL_trivializationAt x _
  { toFun := fun v ↦ mlieBracket I X (W v) x
    map_add' := fun v w ↦ by
      have he : W (v + w) = W v + W w := by ext1; simp [W]
      rw [he, mlieBracket_add_right (h v) (h w)]
    map_smul' := fun c v ↦ by
      have he : W (c • v) = c • W v := by ext1; simp [W]
      rw [he, mlieBracket_const_smul_right (h v), RingHom.id_apply] }

/-- Lie differentiation on covariant tensor powers. The derivative of the components
is corrected by the brackets with the frame vectors. -/
@[expose] def lieDerivativeTensor (I : ModelWithCorners ℝ E H) [IsManifold I 2 M]
    (X : Π x : M, TangentSpace I x)
    (T : Π x : M, (Fin n → TangentSpace I x) →ₘₗ[ℝ] ℝ) (x : M) :
    (Fin n → TangentSpace I x) →ₘₗ[ℝ] ℝ :=
  let e := trivializationAt E (TangentSpace I) x
  (mvfderiv I (e.tensorCoordinates T) x (X x)).toMultilinearMap.compLinearMap
    (fun _ ↦ (e.continuousLinearMapAt ℝ x).toLinearMap) -
    (T x).sumInserts (frameBracket I X x)

end VectorField

namespace CovariantDerivative

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

/-- The order zero operator `∇_X - 𝓛_X` on vector fields. -/
@[expose] def lieEnd (X : Π x : M, TangentSpace I x) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  cov X x + cov.torsion x (X x)

/-- The correction includes torsion for a general connection. -/
theorem lieEnd_apply (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    cov.lieEnd X x (Y x) = cov Y x (X x) - mlieBracket I X Y x := by
  rw [lieEnd, add_apply, cov.torsion_apply hX hY]
  abel

/-- Comparison with the local connection matrix on the preferred frame. -/
theorem frameBracket_eq (hX : MDiffAt (T% X) x) (v : TangentSpace I x) :
    frameBracket I X x v =
      localConnectionForm I (trivializationAt E (TangentSpace I) x)
        cov.isCovariantDerivativeOn x v (X x) - cov.lieEnd X x v := by
  let e := trivializationAt E (TangentSpace I) x
  let w := e.continuousLinearMapAt ℝ x v
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  have hw : e.symmL ℝ x w = v := e.symmL_continuousLinearMapAt hx v
  have h := cov.lieEnd_apply hX
    (Trivialization.mdifferentiableAt_symmL_trivializationAt (I := I)
      (V := TangentSpace I) x w)
  rw [← localConnectionForm_symmL I e cov.isCovariantDerivativeOn hx, hw] at h
  rw [h, sub_sub_cancel]
  rfl

/-- **Difference of Lie and covariant differentiation.** The infinitesimal action
of `∇X + Tor(X, ·)` has one positive term for each covariant index. -/
theorem lieDerivativeTensor_eq (hX : MDiffAt (T% X) x) :
    lieDerivativeTensor I X T x =
      cov.tensor T x (X x) + (T x).sumInserts (cov.lieEnd X x).toLinearMap := by
  ext v
  simp only [lieDerivativeTensor, sub_apply, MultilinearMap.compLinearMap_apply,
    MultilinearMap.sumInserts_apply, cov.frameBracket_eq hX, MultilinearMap.map_update_sub,
    Finset.sum_sub_distrib, add_apply, tensor_apply, ContinuousLinearMap.coe_coe]
  rw [sub_sub_eq_add_sub, add_sub_right_comm]
  rfl

/-- Bracket formula on differentiable arguments. All dependence on their derivatives
cancels, leaving a multilinear function of their values. -/
theorem lieDerivativeTensor_apply_section (hX : MDiffAt (T% X) x)
    (hT : MDifferentiableAt I 𝓘(ℝ, E [×n]→L[ℝ] ℝ)
      ((trivializationAt E (TangentSpace I) x).tensorCoordinates T) x)
    {w : Fin n → Π y, TangentSpace I y} (hw : ∀ i, MDiffAt (T% (w i)) x) :
    lieDerivativeTensor I X T x (w · x) =
      mvfderiv I (fun y ↦ T y (w · y)) x (X x) -
        ∑ i, T x (update (w · x) i (mlieBracket I X (w i) x)) := by
  obtain ⟨cov⟩ := CovariantDerivative.nonempty I E (TangentSpace I : M → Type _)
  rw [cov.lieDerivativeTensor_eq hX, add_apply, cov.tensor_apply_section hT hw,
    MultilinearMap.sumInserts_apply]
  simp only [ContinuousLinearMap.coe_coe, fun i ↦ cov.lieEnd_apply hX (hw i),
    MultilinearMap.map_update_sub, Finset.sum_sub_distrib]
  abel

/-- Lie differentiation commutes with every permutation of the arguments. -/
theorem lieDerivativeTensor_domDomCongr (hX : MDiffAt (T% X) x)
    (hT : MDifferentiableAt I 𝓘(ℝ, E [×n]→L[ℝ] ℝ)
      ((trivializationAt E (TangentSpace I) x).tensorCoordinates T) x)
    (σ : Equiv.Perm (Fin n)) :
    lieDerivativeTensor I X (fun y ↦ (T y).domDomCongr σ) x =
      (lieDerivativeTensor I X T x).domDomCongr σ := by
  obtain ⟨cov⟩ := CovariantDerivative.nonempty I E (TangentSpace I : M → Type _)
  rw [cov.lieDerivativeTensor_eq hX, cov.lieDerivativeTensor_eq hX,
    cov.tensor_domDomCongr hT]
  ext v
  simp only [add_apply, MultilinearMap.sumInserts_apply, MultilinearMap.domDomCongr_apply]
  refine congrArg (_ + ·) (Fintype.sum_equiv σ.symm _ _ fun i ↦ ?_)
  exact congrArg (T x) (by
    simpa only [Equiv.apply_symm_apply] using!
      update_comp_eq_of_injective v σ.injective (σ.symm i) (cov.lieEnd X x (v i)))

end CovariantDerivative
