/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Analysis.Calculus.KillingField
public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.PseudoFinrankOne
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Killing
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.VectorSpace
public import
  PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LieHom
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Infinitesimal conformal, affine and projective transformations

## Main statements

* `PseudoRiemannian.lieDerivativeTensor_metric` and `lieHom_pseudoInnerSL` identify
  the tensor and Hom actions on the metric with its intrinsic Lie derivative.
* `PseudoRiemannian.isConformalKillingWith_zero` identifies the zero factor equation
  with the existing Killing predicate.
* `PseudoRiemannian.isKilling_iff_exists_affine` classifies flat Killing fields
  without an extra regularity assumption.
* `CovariantDerivative.lieDerivativeConnection_apply` realizes the bracket formula
  as a tensor, for a connection with arbitrary torsion.
* `CovariantDerivative.IsProjectiveWith` is the pure trace equation for a one-form.
-/

public noncomputable section

open Bundle Filter VectorField
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {X Y Z : Π x : M, TangentSpace I x} {x : M}

namespace PseudoRiemannian

variable [IsManifold I 2 M] [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]

open CovariantDerivative FiberBundle PseudoInnerProductSpace in
/-- The Lie derivative of the metric as a two-slot tensor is the intrinsic metric
Lie derivative. The field acting on the metric can be arbitrary. -/
theorem lieDerivativeTensor_metric :
    lieDerivativeTensor I X (fun y ↦ MultilinearMap.ofBilinear
      (metricForm (V := TangentSpace I y))) x =
      MultilinearMap.ofBilinear (lieDerivativeMetric I X x).toLinearMap₁₂ := by
  ext v
  let e := trivializationAt E (TangentSpace I) x
  let a := fun i ↦ e.continuousLinearMapAt ℝ x (v i)
  let W := fun i y ↦ e.symmL ℝ y (a i)
  have hw (i) : MDiffAt (T% (W i)) x :=
    Trivialization.mdifferentiableAt_symmL_trivializationAt x (a i)
  have hx (i) : W i x = v i :=
    e.symmL_continuousLinearMapAt (mem_baseSet_trivializationAt E (TangentSpace I) x) _
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ a
  have hd := mvfderiv_comp_apply x L.mdifferentiableAt
    (mdifferentiableAt_tensorCoordinates_two_iff.mpr
      (mdifferentiableAt_pseudoInnerSL (I := I) x)) (X x)
  rw [mvfderiv_eq_fderiv, L.fderiv] at hd
  have hg := lieDerivativeMetric_apply (X := X) (hw 0) (hw 1)
  rw [hx, hx] at hg
  rw [MultilinearMap.ofBilinear_apply,
    ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, hg]
  simp only [lieDerivativeTensor, sub_apply, MultilinearMap.compLinearMap_apply,
    MultilinearMap.sumInserts_apply, Fin.sum_univ_two, MultilinearMap.ofBilinear_apply,
    Function.update_self, Function.update_of_ne zero_ne_one,
    Function.update_of_ne one_ne_zero, metricForm_apply, sub_add_eq_sub_sub]
  exact congrArg (fun r ↦ r - pseudoInner ℝ (mlieBracket I X (W 0) x) (v 1) -
    pseudoInner ℝ (v 0) (mlieBracket I X (W 1) x)) hd.symm

open CovariantDerivative PseudoInnerProductSpace in
/-- The action on the iterated Hom bundle of the metric is the intrinsic
metric Lie derivative, for any auxiliary connection, including one with torsion. -/
theorem lieHom_pseudoInnerSL (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hX : MDiffAt (T% X) x) :
    cov.lieHom (cov.homBundle (trivial I M ℝ))
        (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x (X x)
        (cov.lieEnd X x) ((cov.lieEnd X x).homEnd 0) = lieDerivativeMetric I X x := by
  have h := (cov.lieDerivativeTensor_two_eq_lieHom hX
    (mdifferentiableAt_pseudoInnerSL (I := I) x)).symm.trans lieDerivativeTensor_metric
  ext u v
  exact DFunLike.congr_fun (DFunLike.congr_fun (MultilinearMap.ofBilinear.injective h) u) v

/-- A differentiable vector field with infinitesimal conformal factor `σ`.
This equation uses the intrinsic metric Lie derivative. -/
@[expose] def IsConformalKillingWith (I : ModelWithCorners ℝ E H)
    [IsManifold I 2 M] [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
    [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
    (X : Π x : M, TangentSpace I x) (σ : M → ℝ) : Prop :=
  MDifferentiable I I.tangent (T% X) ∧
    ∀ x u v, lieDerivativeMetric I X x u v = 2 * σ x * pseudoInner ℝ u v

/-- Zero conformal factor recovers exactly the Killing fields. -/
@[simp] theorem isConformalKillingWith_zero :
    IsConformalKillingWith I X 0 ↔ IsKilling I X := by
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h x u v ↦ ?_⟩
  · ext x u v
    simpa using h x u v
  · simp [h]

/-- A nonzero quadratic form determines the conformal factor. -/
theorem IsConformalKillingWith.unique [Nontrivial E] {σ τ : M → ℝ}
    (hσ : IsConformalKillingWith I X σ) (hτ : IsConformalKillingWith I X τ) : σ = τ := by
  funext x
  have : Nontrivial (TangentSpace I x) := inferInstanceAs (Nontrivial E)
  obtain ⟨v, hv⟩ := PseudoInnerProductSpace.exists_inner_self_ne_zero (E := TangentSpace I x)
  exact mul_left_cancel₀ two_ne_zero
    (mul_right_cancel₀ hv ((hσ.2 x v v).symm.trans (hτ.2 x v v)))

/-- The diagonal version of the conformal Killing equation, by polarization. -/
theorem isConformalKillingWith_iff_diagonal {σ : M → ℝ} :
    IsConformalKillingWith I X σ ↔ MDifferentiable I I.tangent (T% X) ∧
      ∀ x v, lieDerivativeMetric I X x v v = 2 * σ x * pseudoInner ℝ v v := by
  refine and_congr_right fun _ ↦ ⟨fun h x v ↦ h x v v, fun h x u v ↦ ?_⟩
  have he := h x (u + v)
  simp only [map_add, add_apply, pseudoInner_add_left, pseudoInner_add_right, h,
    lieDerivativeMetric_symm (X := X) v u, real_pseudoInner_comm u v] at he
  linarith

end PseudoRiemannian

namespace CovariantDerivative

variable [T2Space M] [IsManifold I 3 M]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]

/-- The Lie derivative of a connection as a bilinear tensor. With the convention
`R(X,Y) = [∇_X, ∇_Y] - ∇_[X,Y]` its value on `Y` is `R(X,Y) + ∇_Y (∇_X - 𝓛_X)`. -/
@[expose] def lieDerivativeConnection
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov 1] (X : Π x : M, TangentSpace I x) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  cov.curvatureTensor x (X x) + (cov.homBundle cov) (cov.lieEnd X) x

/-- For a C² field the endomorphism `∇_X - 𝓛_X` is differentiable. -/
theorem mdifferentiableAt_lieEnd (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov 1] (hX : CMDiff 2 (T% X)) (x : M) :
    MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y) y (cov.lieEnd X y)) x := by
  have : IsManifold I ((2 : ℕ∞ω) + 1) M := .of_le (n := 3) (by norm_num)
  have : IsManifold I (minSmoothness ℝ 2) M := by
    simpa using (inferInstance : IsManifold I 2 M)
  have : IsManifold I (((2 : ℕ∞) : ℕ∞ω) + 1) M := .of_le (n := 3) (by norm_num)
  have : ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  refine (contMDiffAt_hom_section_of_apply (m := 2) (n := 1) (ϕ := cov.lieEnd X) x
    ?_).mdifferentiableAt one_ne_zero
  intro s hs W hW y hy
  have hw := hW.contMDiffAt (hs.mem_nhds hy)
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  have : ContMDiffVectorBundle (1 + 1) E (TangentSpace I : M → Type _) I := by
    norm_num
    infer_instance
  have hd := cov.contMDiffAt (n := 1) hw
    (by exact WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 2))
  have h₁ : CMDiffAt 1 (T% (fun z ↦ cov W z (X z))) y :=
    hd.clm_bundle_apply ((hX y).of_le (by norm_num))
  have h₂ := (hX y).mlieBracket_vectorField (m := 1) hw (by norm_num)
  refine ((h₁.sub_section h₂).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hs.mem_nhds hy] with z hz
  exact congrArg (TotalSpace.mk z) (cov.lieEnd_apply ((hX z).mdifferentiableAt two_ne_zero)
    ((hW.contMDiffAt (hs.mem_nhds hz)).mdifferentiableAt two_ne_zero))

/-- The bracket definition evaluated on test fields. No symmetry of the
connection is needed. -/
theorem lieDerivativeConnection_apply (hX : CMDiff 2 (T% X))
    (hY : MDiffAt (T% Y) x) (hZ : CMDiffAt 2 (T% Z) x) :
    cov.lieDerivativeConnection X x (Y x) (Z x) =
      mlieBracket I X (fun y ↦ cov Z y (Y y)) x -
        cov Z x (mlieBracket I X Y x) - cov (mlieBracket I X Z) x (Y x) := by
  have : IsManifold I (minSmoothness ℝ 2) M := by
    simpa using (inferInstance : IsManifold I 2 M)
  have : IsManifold I (((2 : ℕ∞) : ℕ∞ω) + 1) M := .of_le (n := 3) (by norm_num)
  have hx := (hX x).mdifferentiableAt two_ne_zero
  have hz := hZ.mdifferentiableAt two_ne_zero
  have ha := cov.mdifferentiableAt_lieEnd hX x
  have hb := ((hX x).mlieBracket_vectorField (m := 1) hZ (by norm_num)).mdifferentiableAt
    one_ne_zero
  have hc := ha.clm_bundle_apply hz
  have he : cov (fun y ↦ cov Z y (X y)) x =
      cov (mlieBracket I X Z) x + cov (fun y ↦ cov.lieEnd X y (Z y)) x := by
    rw [← cov.isCovariantDerivativeOnUniv.add hb hc]
    apply cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (cov.mdifferentiableAt_apply hZ hx) (mdifferentiableAt_add_section hb hc) univ_mem
    filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by norm_num : (2 : ℕ∞ω) ≠ ∞)).mp hZ]
      with y hy
    rw [Pi.add_apply, cov.lieEnd_apply ((hX y).mdifferentiableAt two_ne_zero)
      (hy.mdifferentiableAt two_ne_zero), add_sub_cancel]
  rw [lieDerivativeConnection, add_apply, add_apply, cov.curvatureTensor_apply hx hY hZ,
    curvature_apply, cov.homBundle_apply cov ha hz, he, add_apply,
    cov.lieEnd_apply hx (cov.mdifferentiableAt_apply hZ hY)]
  abel

/-- Infinitesimal preservation of an affine connection. -/
@[expose] def IsAffineField (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov 1] (X : Π x : M, TangentSpace I x) : Prop :=
  CMDiff 2 (T% X) ∧ cov.lieDerivativeConnection X = 0

/-- Infinitesimal projective equation with a specified one-form. No potential
is part of this condition. -/
@[expose] def IsProjectiveWith (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov 1] (X : Π x : M, TangentSpace I x)
    (α : Π x : M, TangentSpace I x →L[ℝ] ℝ) : Prop :=
  CMDiff 2 (T% X) ∧ ∀ x u v,
    cov.lieDerivativeConnection X x u v = α x u • v + α x v • u

/-- Infinitesimal affine symmetries have zero projective one-form, and conversely. -/
@[simp] theorem isProjectiveWith_zero :
    cov.IsProjectiveWith X 0 ↔ cov.IsAffineField X := by
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h x u v ↦ ?_⟩
  · ext x u v
    simpa using h x u v
  · simp [h]

/-- The projective one-form is unique, even in dimension zero. -/
theorem IsProjectiveWith.unique {α β : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    (hα : cov.IsProjectiveWith X α) (hβ : cov.IsProjectiveWith X β) : α = β := by
  ext x u
  by_cases hu : u = 0
  · simp [hu]
  have h := (hα.2 x u u).symm.trans (hβ.2 x u u)
  rw [← add_smul, ← add_smul] at h
  have he := smul_left_injective ℝ hu h
  linarith

end CovariantDerivative

namespace PseudoRiemannian

open CovariantDerivative NormedSpace PseudoInnerProductSpace
open scoped Manifold

attribute [local instance] tangentPseudoInnerProductSpace

/-- On a vector space with any constant nondegenerate symmetric metric the
intrinsic Killing fields are exactly the translations plus skew linear maps.
The regularity in `IsKilling` suffices. -/
theorem isKilling_iff_exists_affine {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [PseudoInnerProductSpace ℝ V]
    {Y : Π x : V, TangentSpace 𝓘(ℝ, V) x} :
    IsKilling 𝓘(ℝ, V) Y ↔ ∃ (A : V →L[ℝ] V) (b : V),
      (∀ v w, pseudoInner ℝ (A v) w + pseudoInner ℝ v (A w) = 0) ∧
        ∀ x, fromTangentSpace (𝕜 := ℝ) x (Y x) = A x + b := by
  let f := fun y : V ↦ fromTangentSpace (𝕜 := ℝ) y (Y y)
  rw [isKilling_iff_cov isPseudoMetricCompatible_trivialTangent torsion_trivialTangent_eq_zero]
  constructor
  · rintro ⟨hd, hk⟩
    have hf : Differentiable ℝ f := fun x ↦
      TangentBundle.mdifferentiableAt_section_model_space_iff.mp (hd x)
    have hs (x : V) (_ : x ∈ Set.univ) (v w : V) :
        pseudoInner ℝ (fderiv ℝ f x v) w + pseudoInner ℝ (fderiv ℝ f x w) v = 0 := by
      have h := hk x ((fromTangentSpace (𝕜 := ℝ) x).symm v)
        ((fromTangentSpace (𝕜 := ℝ) x).symm w)
      rw [trivialTangent_apply, trivialTangent_apply] at h
      rw [real_pseudoInner_comm v]
      exact h
    obtain ⟨A, b, hA, he⟩ := isOpen_univ.exists_affine_of_fderiv_skew isPreconnected_univ
      (B := pseudoInnerSL (𝕜 := ℝ) (E := V)) injective_pseudoInnerSL hf.differentiableOn hs
    refine ⟨A, b, fun v w ↦ ?_, fun x ↦ (he x (Set.mem_univ _)).2⟩
    rw [real_pseudoInner_comm (A w) v]
    exact hA v w
  · rintro ⟨A, b, hA, he⟩
    have hf (x : V) : HasFDerivAt f A x := by
      have h : f = fun y ↦ A y + b := funext he
      rw [h]
      exact A.hasFDerivAt.add_const b
    refine ⟨fun x ↦ TangentBundle.mdifferentiableAt_section_model_space_iff.mpr
      (hf x).differentiableAt, fun x u v ↦ ?_⟩
    rw [trivialTangent_apply, trivialTangent_apply, (hf x).fderiv]
    exact hA (fromTangentSpace (𝕜 := ℝ) x u) (fromTangentSpace (𝕜 := ℝ) x v)

end PseudoRiemannian
