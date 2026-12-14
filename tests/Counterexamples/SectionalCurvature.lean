/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Flat
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.VectorSpace
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.SpaceForm
public import
  PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Difference
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Orientation
public import Mathlib.LinearAlgebra.Alternating.Curry

/-!
# Connections with zero sectional curvature at a nonflat point

The linear part of the connection form computes the entire curvature at the origin.
We use the oriented Euclidean volume in dimensions four and three to separate the two
hypotheses of `curvatureTensor_eq_of_hasConstantCurvatureAt`.

## Main statements

* `metric_with_torsion` gives a metric connection with the volume form as lowered curvature.
* `torsion_free_nonmetric` gives a symmetric connection with `R(e₁,e₂)e₁ = 3e₃`.
-/

@[expose] public noncomputable section

open NormedSpace
open Bundle CovariantDerivative PseudoRiemannian ContinuousLinearMap InnerProductSpace
open scoped Manifold ContDiff

namespace Counterexample.SectionalCurvature

attribute [local instance] tangentPseudoInnerProductSpace

section Linear

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (A : V →L[ℝ] V →L[ℝ] V →L[ℝ] V)

/-- A connection form linear in the base variable is smooth. -/
theorem regular {n : ℕ∞ω} :
    ContMDiffCovariantDerivative ((trivialTangent ℝ V).addOneForm fun x ↦ A x) n :=
  ContMDiffCovariantDerivative.addOneForm (trivialTangent ℝ V)
    ((contMDiff_tensor_iff_contDiff (f := ⇑A)).2
      (contDiff_clm_apply_iff.mpr fun v ↦ contDiff_clm_apply_iff.mpr fun w ↦
        ((A.flip v).flip w).contDiff))

attribute [local instance] regular

omit [FiniteDimensional ℝ V] in
/-- On constant fields, the derivative of the connection term at zero is the form itself. -/
theorem derivative_const (w v u : V) :
    (trivialTangent ℝ V).addOneForm (fun x ↦ A x)
      (fun x ↦ (trivialTangent ℝ V).addOneForm (fun y ↦ A y) (constField w) x
        (constField v x)) 0 (constField u 0) = constField (A u w v) 0 := by
  let L : V →L[ℝ] V := (A.flip w).flip v
  have he : (fun x ↦ (trivialTangent ℝ V).addOneForm (fun y ↦ A y) (constField w) x
      (constField v x)) = fun x ↦ constField (L x) x := by
    funext x
    exact trivialTangent_addOneForm_const_constField (A x) w x (constField v x)
  rw [he]
  refine (trivialTangent_addOneForm_const_apply (A 0) _ _ _).trans ?_
  have hz : @id (TangentSpace 𝓘(ℝ, V) (0 : V))
      (A 0 (constField (L 0) 0) (constField u 0)) = 0 :=
    (map_zero ((A.flip (L 0)).flip u))
  rw [hz, add_zero, trivialTangent_apply]
  have hd : fderiv ℝ (fun x ↦ fromTangentSpace (𝕜 := ℝ) x (constField (L x) x)) 0 = L :=
    L.fderiv
  rw [hd]
  rfl

/-- At the origin only the exterior derivative contributes to the curvature of `d + A`.
The argument of `addOneForm` takes the section first and the direction second. -/
theorem curvature_zero_apply (u v w : V) :
    ((trivialTangent ℝ V).addOneForm fun x ↦ A x).curvatureTensor 0
      (constField u 0) (constField v 0) (constField w 0) =
        constField (A u w v - A v w u) 0 := by
  unfold constField
  rw [curvatureTensor_apply_eq_extend, extend_constField, extend_constField, extend_constField,
    curvature_apply, mlieBracket_constField, map_zero, sub_zero, derivative_const,
    derivative_const]
  rfl

end Linear

attribute [local instance] regular

section Euclidean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (A : V →L[ℝ] V →L[ℝ] V →L[ℝ] V)

/-- A skew-adjoint perturbation preserves the Euclidean metric. -/
theorem compatible_of_skew
    (h : ∀ x u v w, inner ℝ (A x v u) w + inner ℝ v (A x w u) = 0) :
    ((trivialTangent ℝ V).addOneForm fun x ↦ A x).IsPseudoMetricCompatible := by
  rw [isPseudoMetricCompatible_iff]
  intro x X σ τ hX hσ hτ
  refine ((isPseudoMetricCompatible_iff _).1
    (isPseudoMetricCompatible_trivialTangent (V := V)) hX hσ hτ).trans ?_
  have he (Y : ∀ y : V, TangentSpace 𝓘(ℝ, V) y) :
      (trivialTangent ℝ V).addOneForm (fun y ↦ A y) Y x (X x) =
        trivialTangent ℝ V Y x (X x) + constField (A x (Y x) (X x)) x := rfl
  have hz : pseudoInner ℝ (constField (A x (σ x) (X x)) x) (τ x) +
      pseudoInner ℝ (σ x) (constField (A x (τ x) (X x)) x) = 0 := h x (X x) (σ x) (τ x)
  dsimp only
  rw [he, he, pseudoInner_add_left, pseudoInner_add_right, add_add_add_comm, hz, add_zero]

/-- The Riesz vector of a one-form, linear in the form. -/
def raiseLast : (V [⋀^Fin 1]→ₗ[ℝ] ℝ) →ₗ[ℝ] V where
  toFun f := (toDual ℝ V).symm
    ((AlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1)).symm f).toContinuousLinearMap
  map_add' f g := by rw [← map_add]; rfl
  map_smul' c f := by simp only [RingHom.id_apply]; rw [← map_smul]; rfl

/-- Contract the first slot and apply a linear operation to the remaining form. -/
def contract {n : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : (V [⋀^Fin n]→ₗ[ℝ] ℝ) →ₗ[ℝ] W) :
    (V [⋀^Fin (n + 1)]→ₗ[ℝ] ℝ) →ₗ[ℝ] V →L[ℝ] W where
  toFun f := (L.comp f.curryLeft).toContinuousLinearMap
  map_add' f g := by ext x; exact map_add L (f.curryLeft x) (g.curryLeft x)
  map_smul' c f := by ext x; exact map_smul L c (f.curryLeft x)

/-- Pairing the raised last index with a vector evaluates the form on that vector. -/
theorem inner_raiseLast (f : V [⋀^Fin 1]→ₗ[ℝ] ℝ) (v : V) :
    inner ℝ (raiseLast f) v = f ![v] := by
  unfold raiseLast
  rw [LinearMap.coe_mk, AddHom.coe_mk, toDual_symm_apply]
  exact congrArg f (funext fun i ↦ by fin_cases i; rfl)

end Euclidean

/-- The positively oriented volume in Euclidean coordinates. -/
def vol (n : ℕ) := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det

/-- The coordinate volume evaluates to one on the standard frame. -/
theorem vol_basis (n : ℕ) : vol n (EuclideanSpace.basisFun (Fin n) ℝ) = 1 :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det_self

section Four

local notation "E" => EuclideanSpace ℝ (Fin 4)

/-- The connection form `⟨Aₓ(u)v,w⟩ = vol(x,u,v,w)/2`, in section-first order. -/
def skew : E →L[ℝ] E →L[ℝ] E →L[ℝ] E :=
  (1 / 2 : ℝ) • (flipₗᵢ ℝ E E E).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (contract (contract (contract (raiseLast (V := E)))) (vol 4))

/-- The linear connection form defines a smooth connection. -/
local instance skewRegular {n : ℕ∞ω} :
    ContMDiffCovariantDerivative ((trivialTangent ℝ E).addOneForm fun x ↦ skew x) n :=
  regular skew

/-- Lowering the free index recovers half the volume. -/
theorem inner_skew (x u v w : E) :
    inner ℝ (skew x v u) w = 1 / 2 * vol 4 ![x, u, v, w] := by
  simp only [skew, smul_apply, comp_apply, real_inner_smul_left]
  exact congrArg ((1 / 2 : ℝ) * ·)
    (inner_raiseLast ((((vol 4).curryLeft x).curryLeft u).curryLeft v) w)

/-- The connection preserves the metric by alternation in the last two slots. -/
theorem compatible_skew :
    ((trivialTangent ℝ E).addOneForm fun x ↦ skew x).IsPseudoMetricCompatible := by
  apply compatible_of_skew
  intro x u v w
  rw [real_inner_comm (skew x w u) v, inner_skew, inner_skew]
  have hs : ![x, u, w, v] = ![x, u, v, w] ∘ Equiv.swap (2 : Fin 4) 3 := by
    funext i
    fin_cases i <;> rfl
  rw [hs, (vol 4).map_swap _ (by decide)]
  ring

/-- At the origin, the lowered curvature is the volume form. -/
theorem curvature_skew (u v w z : E) :
    pseudoInner ℝ (((trivialTangent ℝ E).addOneForm fun x ↦ skew x).curvatureTensor 0
      (constField u 0) (constField v 0) (constField w 0)) (constField z 0) =
        vol 4 ![u, v, w, z] := by
  rw [curvature_zero_apply]
  suffices inner ℝ (skew u w v - skew v w u) z = vol 4 ![u, v, w, z] from this
  have hs : ![v, u, w, z] = ![u, v, w, z] ∘ Equiv.swap (0 : Fin 4) 1 := by
    funext i
    fin_cases i <;> rfl
  rw [inner_sub_left, inner_skew, inner_skew, hs, (vol 4).map_swap _ (by decide)]
  ring

/-- Torsion-freeness in `curvatureTensor_eq_of_hasConstantCurvatureAt` is necessary.
Every sectional numerator vanishes, but the oriented frame detects curvature. -/
theorem metric_with_torsion :
    let D := (trivialTangent ℝ E).addOneForm fun x ↦ skew x
    D.IsPseudoMetricCompatible ∧ (∀ v w, pseudoInner ℝ (D.curvatureTensor 0 v w w) v = 0) ∧
      D.HasConstantCurvatureAt 0 0 ∧ D.curvatureTensor 0 ≠ 0 ∧ D.torsion ≠ 0 := by
  let D := (trivialTangent ℝ E).addOneForm fun x ↦ skew x
  have hz (v w : TangentSpace 𝓘(ℝ, E) (0 : E)) :
      pseudoInner ℝ (D.curvatureTensor 0 v w w) v = 0 :=
    (curvature_skew v w w v).trans
      ((vol 4).map_eq_zero_of_eq _ (i := 1) (j := 2) rfl (by decide))
  have hk : D.HasConstantCurvatureAt 0 0 := fun v w _ ↦ by
    rw [sectionalCurvature_def, hz, zero_div]
  have hn : D.curvatureTensor 0 ≠ 0 := by
    intro h
    let e := EuclideanSpace.basisFun (Fin 4) ℝ
    have he : ![e 0, e 1, e 2, e 3] = ⇑e := by funext i; fin_cases i <;> rfl
    have ha := curvature_skew (e 0) (e 1) (e 2) (e 3)
    rw [he, vol_basis, h] at ha
    simp at ha
  exact ⟨compatible_skew, hz, hk, hn, fun ht ↦ hn
    ((compatible_skew.curvatureTensor_eq_zero_iff_sectionalCurvature_eq_zero ht).2 hk)⟩

end Four

section Three

local notation "F" => EuclideanSpace ℝ (Fin 3)
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- The Euclidean cross product, defined by contraction with the coordinate volume. -/
def cross : F →L[ℝ] F →L[ℝ] F := contract (contract raiseLast) (vol 3)

/-- The scalar triple product. -/
theorem inner_cross (x y z : F) : inner ℝ (cross x y) z = vol 3 ![x, y, z] :=
  inner_raiseLast (((vol 3).curryLeft x).curryLeft y) z

/-- Interchanging the two arguments negates the cross product. -/
theorem cross_swap (x y : F) : cross y x = -cross x y := by
  apply ext_inner_right ℝ
  intro z
  have hs : ![y, x, z] = ![x, y, z] ∘ Equiv.swap (0 : Fin 3) 1 := by
    funext i
    fin_cases i <;> rfl
  rw [inner_neg_left, inner_cross, inner_cross, hs, (vol 3).map_swap _ (by decide)]

/-- The standard frame is positively oriented. -/
theorem cross_basis : cross (e 0) (e 1) = e 2 := by
  refine ext_inner_right_basis (e).toBasis fun i ↦ ?_
  have he : ![e 0, e 1, e 2] = ⇑e := by funext j; fin_cases j <;> rfl
  have h (i : Fin 3) : inner ℝ (e 2) (e i) = if (2 : Fin 3) = i then 1 else 0 :=
    orthonormal_iff_ite.mp (e).orthonormal _ _
  rw [OrthonormalBasis.coe_toBasis, h, inner_cross]
  fin_cases i
  · exact (vol 3).map_eq_zero_of_eq _ (i := 0) (j := 2) rfl (by decide)
  · exact (vol 3).map_eq_zero_of_eq _ (i := 1) (j := 2) rfl (by decide)
  · exact (congrArg (vol 3) he).trans (vol_basis 3)

/-- Symmetrize the tensor `u₁ (x × v)` in the two tangent arguments. -/
def symmetric : F →L[ℝ] F →L[ℝ] F →L[ℝ] F :=
  letI : NormedAddCommGroup (F →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] F) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let B := (compL ℝ F F (F →L[ℝ] F) (smulRightL ℝ F F (EuclideanSpace.proj 0))).comp cross
  let C := (smulRightL ℝ F (F →L[ℝ] F) (EuclideanSpace.proj 0)).comp cross
  { toFun := fun x ↦ B x + C x
    map_add' := fun x y ↦ by rw [map_add, map_add, add_add_add_comm]
    map_smul' := fun c x ↦ by rw [map_smul, map_smul, smul_add, RingHom.id_apply]
    cont := B.continuous.add C.continuous }

/-- The linear connection form defines a smooth connection. -/
local instance symmetricRegular {n : ℕ∞ω} :
    ContMDiffCovariantDerivative ((trivialTangent ℝ F).addOneForm fun x ↦ symmetric x) n :=
  regular symmetric

/-- The two summands of the symmetric connection form. -/
theorem symmetric_apply (x v u : F) :
    symmetric x v u = u 0 • cross x v + v 0 • cross x u := rfl

/-- Symmetry of the perturbation preserves zero torsion. -/
theorem torsion_symmetric :
    ((trivialTangent ℝ F).addOneForm fun x ↦ symmetric x).torsion = 0 := by
  funext x
  refine ((trivialTangent ℝ F).torsion_addOneForm_of_comm
    (A := fun y ↦ symmetric y) (x := x) ?_).trans ?_
  · intro u v
    exact add_comm ((fromTangentSpace (𝕜 := ℝ) x u) 0 • cross x v)
      ((fromTangentSpace (𝕜 := ℝ) x v) 0 • cross x u)
  · rw [torsion_trivialTangent_eq_zero]

/-- Curvature on the first two coordinate vectors distinguishes this connection from a
flat one. -/
theorem curvature_symmetric :
    ((trivialTangent ℝ F).addOneForm fun x ↦ symmetric x).curvatureTensor 0
      (constField (e 0) 0) (constField (e 1) 0) (constField (e 0) 0) =
        constField ((3 : ℝ) • e 2) 0 := by
  rw [curvature_zero_apply, symmetric_apply, symmetric_apply, cross_swap (e 0) (e 1),
    cross_basis]
  have h₀ : e 0 0 = 1 := by simp
  have h₁ : e 1 0 = 0 := by simp
  rw [h₀, h₁, zero_smul, one_smul, one_smul, zero_add]
  congr 2
  module

/-- Metric compatibility in `curvatureTensor_eq_of_hasConstantCurvatureAt` is necessary.
The symmetric connection has zero sectional numerators at a nonflat point. -/
theorem torsion_free_nonmetric :
    let D := (trivialTangent ℝ F).addOneForm fun x ↦ symmetric x
    D.torsion = 0 ∧ (∀ v w, pseudoInner ℝ (D.curvatureTensor 0 v w w) v = 0) ∧
      D.HasConstantCurvatureAt 0 0 ∧ D.curvatureTensor 0 ≠ 0 ∧ ¬ D.IsPseudoMetricCompatible := by
  let D := (trivialTangent ℝ F).addOneForm fun x ↦ symmetric x
  have hz (v w : TangentSpace 𝓘(ℝ, F) (0 : F)) :
      pseudoInner ℝ (D.curvatureTensor 0 v w w) v = 0 := by
    obtain ⟨v, rfl⟩ := (fromTangentSpace (𝕜 := ℝ) (0 : F)).symm.surjective v
    obtain ⟨w, rfl⟩ := (fromTangentSpace (𝕜 := ℝ) (0 : F)).symm.surjective w
    refine (congrArg (fun z ↦ pseudoInner ℝ z (constField v 0))
      (curvature_zero_apply symmetric v w w)).trans ?_
    suffices inner ℝ (symmetric v w w - symmetric w w v) v = 0 from this
    have h₁ := (vol 3).map_eq_zero_of_eq ![v, w, v] (i := 0) (j := 2) rfl (by decide)
    have h₂ := (vol 3).map_eq_zero_of_eq ![w, w, v] (i := 0) (j := 1) rfl (by decide)
    have h₃ := (vol 3).map_eq_zero_of_eq ![w, v, v] (i := 1) (j := 2) rfl (by decide)
    simp only [symmetric_apply, inner_sub_left, inner_add_left, real_inner_smul_left,
      inner_cross, h₁, h₂, h₃, mul_zero, add_zero, sub_zero]
  have hk : D.HasConstantCurvatureAt 0 0 := fun v w _ ↦ by
    rw [sectionalCurvature_def, hz, zero_div]
  have hn : D.curvatureTensor 0 ≠ 0 := by
    intro h
    have he := curvature_symmetric
    rw [h] at he
    have ha : (0 : F) = (3 : ℝ) • e 2 := he
    exact (smul_ne_zero (by norm_num : (3 : ℝ) ≠ 0) ((e).orthonormal.ne_zero 2)) ha.symm
  exact ⟨torsion_symmetric, hz, hk, hn, fun hm ↦ hn
    ((hm.curvatureTensor_eq_zero_iff_sectionalCurvature_eq_zero torsion_symmetric).2 hk)⟩

end Three

end Counterexample.SectionalCurvature
