/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Surface
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Hessian.Function
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Minkowski

/-!
# Lorentzian curvature regression

The tangent connection `D + x₁ dx₂ J`, with `J` exchanging the two coordinates,
preserves the Lorentzian form of signature `(1, 1)`. Its scalar curvature is `-2`
and its torsion is nonzero. This checks the curvature sign and the surface Ricci
identity without imposing torsion freeness.
-/

public section

open Bundle CovariantDerivative Filter PseudoRiemannian Set
open scoped Topology Manifold ContDiff

namespace MetricCurvatureRegression

local notation "P" => ℝ × ℝ
local notation "I" => 𝓘(ℝ, P)
local notation "TM" => (TangentSpace I : P → Type _)

attribute [local instance] PseudoInnerProductSpace.prodDiff tangentPseudoInnerProductSpace

@[expose] noncomputable def model (σ : ∀ x : P, TM x) : P → P :=
  fun x ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) x (σ x)

theorem model_mdiff {σ : ∀ x : P, TM x} {x : P}
    (hσ : MDifferentiableAt I (I).tangent (T% σ) x) : DifferentiableAt ℝ (model σ) x := by
  have h := (contMDiff_snd_tangentBundle_modelSpace P I (n := 1)).mdifferentiableAt
    (by simp) |>.comp x hσ
  exact mdifferentiableAt_iff_differentiableAt.mp h

theorem deriv_model (g : P → ℝ) (x : P) (v : TM x) :
    (mvfderiv I g x) v = (fderiv ℝ g x) (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v) :=
  congrArg (fun A : TM x →L[ℝ] ℝ ↦ A v)
    (mvfderiv_eq_fderiv (𝕜 := ℝ) (f := g) (x := x))

@[expose] noncomputable def connection : CovariantDerivative I P TM where
  toFun σ x := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap ∘L
    (fderiv ℝ (model σ) x +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (x.1 • (model σ x).swap)) ∘L
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).toContinuousLinearMap
  isCovariantDerivativeOnUniv := by
    constructor
    · intro σ τ x hσ hτ _
      have hs := model_mdiff hσ
      have ht := model_mdiff hτ
      have hadd : model (σ + τ) = model σ + model τ := by ext y <;> simp [model]
      rw [hadd, fderiv_add hs ht]
      ext v
      simp [model, smul_add]
      module
    · intro σ g x hσ hg _
      have hs := model_mdiff hσ
      have hg' := mdifferentiableAt_iff_differentiableAt.mp hg
      have hsmul : model (g • σ) = g • model σ := by ext y <;> simp [model]
      rw [hsmul, fderiv_smul hg' hs]
      ext v
      simp [-mvfderiv_eq_fderiv, model, smul_add, deriv_model]
      module

theorem model_cdiff {σ : ∀ x : P, TM x} {x : P} {n : ℕ∞ω}
    (hσ : ContMDiffAt I (I).tangent n (T% σ) x) : ContDiffAt ℝ n (model σ) x :=
  contMDiffAt_vectorSpace_iff_contDiffAt.mp hσ

theorem cdiff_hom_iff (σ : P → P →L[ℝ] P) (x : P) (n : ℕ∞ω) :
    ContMDiffAt I ((I).prod 𝓘(ℝ, P →L[ℝ] P)) n
      (fun y ↦ (⟨y, (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap ∘L
        σ y ∘L (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).toContinuousLinearMap⟩ :
        TotalSpace (P →L[ℝ] P) (fun z ↦ TM z →L[ℝ] TM z))) x ↔
      ContDiffAt ℝ n σ x := by
  rw [contMDiffAt_section_iff (IB := I) (F := P →L[ℝ] P) (E := fun z ↦ TM z →L[ℝ] TM z)]
  simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    TangentBundle.symmL_model_space, TangentBundle.continuousLinearMapAt_model_space]
  change ContMDiffAt I 𝓘(ℝ, P →L[ℝ] P) n σ x ↔ _
  exact contMDiffAt_iff_contDiffAt

instance : ContMDiffCovariantDerivative connection 1 where
  contMDiff := ⟨by
    intro σ hσ x _
    apply ContMDiffAt.contMDiffWithinAt
    apply (cdiff_hom_iff _ x 1).mpr
    have hs : ContDiff ℝ (1 + 1) (model σ) := by
      apply contDiff_iff_contDiffAt.mpr
      intro y
      exact model_cdiff ((hσ y (mem_univ y)).contMDiffAt Filter.univ_mem)
    have hs1 : ContDiff ℝ 1 (model σ) := hs.of_le (by norm_num)
    exact ((hs.fderiv_right (by simp)).add
      (contDiff_const.smulRight (contDiff_fst.smul
        (hs1.snd.prodMk hs1.fst)))).contDiffAt⟩

theorem inner_model (x : P) (u v : TM x) : pseudoInner ℝ u v =
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x u).1 *
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v).1 -
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x u).2 *
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v).2 := by
  change PseudoInnerProductSpace.prodDiffSL ℝ ℝ
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x u)
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v) = _
  simp only [PseudoInnerProductSpace.prodDiffSL_apply, Real.inner_apply]

theorem metric_compatible : connection.IsPseudoMetricCompatible := by
  rw [CovariantDerivative.isPseudoMetricCompatible_iff]
  intro x X σ τ _ hσ hτ
  have hs := model_mdiff hσ
  have ht := model_mdiff hτ
  have hinner : (fun y ↦ pseudoInner ℝ (σ y) (τ y)) =
      fun y ↦ (model σ y).1 * (model τ y).1 - (model σ y).2 * (model τ y).2 := by
    ext y
    exact inner_model y (σ y) (τ y)
  rw [hinner, deriv_model]
  have hd := ((hs.hasFDerivAt.fst.mul ht.hasFDerivAt.fst).sub
    (hs.hasFDerivAt.snd.mul ht.hasFDerivAt.snd)).fderiv
  erw [hd]
  change _ = PseudoInnerProductSpace.prodDiffSL ℝ ℝ
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x (connection σ x (X x))) (model τ x) +
    PseudoInnerProductSpace.prodDiffSL ℝ ℝ (model σ x)
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x (connection τ x (X x)))
  simp [connection, model, PseudoInnerProductSpace.prodDiffSL_apply]
  ring


@[expose] noncomputable def first : ∀ x : P, TM x := fun x ↦
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (1, 0)

@[expose] noncomputable def second : ∀ x : P, TM x := fun x ↦
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (0, 1)

theorem model_first : model first = fun _ ↦ (1, 0) := by
  funext x
  simp [model, first]

theorem model_second : model second = fun _ ↦ (0, 1) := by
  funext x
  simp [model, second]

theorem connection_model (σ X : ∀ x : P, TM x) (x : P) :
    model (fun y ↦ connection σ y (X y)) x =
      fderiv ℝ (model σ) x (model X x) + (model X x).2 • (x.1 • (model σ x).swap) := by
  simp [connection, model]

theorem second_first : (fun x ↦ connection first x (second x)) = fun x ↦ x.1 • second x := by
  funext x
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).injective
  change model (fun y ↦ connection first y (second y)) x = _
  rw [connection_model]
  rw [model_first]
  simp [model, second]

theorem first_first : (fun x ↦ connection first x (first x)) = 0 := by
  funext x
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).injective
  change model (fun y ↦ connection first y (first y)) x = _
  rw [connection_model]
  rw [model_first]
  simp

theorem first_second : (fun x ↦ connection second x (first x)) = 0 := by
  funext x
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).injective
  change model (fun y ↦ connection second y (first y)) x = _
  rw [connection_model, model_second]
  simp [model, first]

theorem bracket_zero : VectorField.mlieBracket I first second = 0 := by
  funext x
  simp only [Pi.zero_apply]
  rw [← VectorField.mlieBracketWithin_univ]
  rw [VectorField.mlieBracketWithin_eq_lieBracketWithin]
  change VectorField.lieBracketWithin ℝ (fun _ : P ↦ (1, 0)) (fun _ : P ↦ (0, 1)) univ x = 0
  simp [VectorField.lieBracketWithin]

theorem curvature_nonzero (x : P) :
    connection.curvature first second first x = second x := by
  rw [CovariantDerivative.curvature_apply, second_first, first_first, bracket_zero]
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).injective
  have hm : model (fun x ↦ x.1 • second x) = fun x ↦ (0, x.1) := by
    funext y
    simp [model, second]
  have hd : fderiv ℝ (fun y : P ↦ (0, y.1)) x =
      (0 : P →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ) :=
    ((hasFDerivAt_const (0 : ℝ) x).prodMk hasFDerivAt_fst).fderiv
  simp only [connection, ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, map_sub]
  have hm0 : model (0 : ∀ y : P, TM y) = 0 := by
    funext y
    simp [model]
  rw [hm, hd]
  simp [model, first, second, hm0]

theorem first_cdiff (x : P) (n : ℕ∞ω) :
    ContMDiffAt I (I).tangent n (T% first) x := by
  apply contMDiffAt_vectorSpace_iff_contDiffAt.mpr
  change ContDiffAt ℝ n (fun _ : P ↦ (1, 0)) x
  exact contDiffAt_const

theorem second_cdiff (x : P) (n : ℕ∞ω) :
    ContMDiffAt I (I).tangent n (T% second) x := by
  apply contMDiffAt_vectorSpace_iff_contDiffAt.mpr
  change ContDiffAt ℝ n (fun _ : P ↦ (0, 1)) x
  exact contDiffAt_const

theorem torsion_value (x : P) :
    connection.torsion x (first x) (second x) = -(x.1 • second x) := by
  rw [connection.torsion_apply ((first_cdiff x 1).mdifferentiableAt (by simp))
    ((second_cdiff x 1).mdifferentiableAt (by simp))]
  change (fun y ↦ connection second y (first y)) x -
    (fun y ↦ connection first y (second y)) x - VectorField.mlieBracket I first second x = _
  rw [first_second, second_first, bracket_zero]
  simp

theorem torsion_nonzero : connection.torsion (1, 0) ≠ 0 := by
  intro h
  have hv := torsion_value (1, 0)
  rw [h] at hv
  have hc := congrArg
    (fun v : TM (1, 0) ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) (1, 0) v).2) hv
  norm_num [second] at hc

theorem tensor_nonzero (x : P) :
    connection.curvatureTensor x (first x) (second x) (first x) = second x := by
  rw [connection.curvatureTensor_apply ((first_cdiff x 1).mdifferentiableAt (by simp))
    ((second_cdiff x 1).mdifferentiableAt (by simp)) (first_cdiff x 2)]
  exact curvature_nonzero x

theorem dimension_two : Module.finrank ℝ P = 2 := by simp

theorem scalar_value (x : P) : connection.scalarCurvature x = -2 := by
  have h := metric_compatible.curvatureTensor_eq_of_finrank_eq_two
    dimension_two x (first x) (second x) (first x)
  rw [tensor_nonzero] at h
  have h11 : pseudoInner ℝ (first x) (first x) = 1 := by
    simpa [first] using inner_model x (first x) (first x)
  have h21 : pseudoInner ℝ (second x) (first x) = 0 := by
    simpa [first, second] using inner_model x (second x) (first x)
  rw [h11, h21] at h
  have hv := congrArg (fun v : TM x ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v).2) h
  simp [first, second] at hv
  linarith

example (x : P) : connection.ricci x = -PseudoInnerProductSpace.pseudoInnerSL := by
  rw [metric_compatible.ricci_eq_smul_of_finrank_eq_two dimension_two x, scalar_value]
  norm_num
  exact neg_one_smul ℝ (PseudoInnerProductSpace.pseudoInnerSL : TM x →L[ℝ] TM x →L[ℝ] ℝ)

/-- A metric-compatible connection can have a nonsymmetric scalar Hessian.
The nonzero result checks the sign of the torsion correction. -/
theorem hessian_antisymmetry (x : P) :
    connection.hessian (trivial I P ℝ) (fun y : P ↦ y.2) x (first x) (second x) -
      connection.hessian (trivial I P ℝ) (fun y : P ↦ y.2) x (second x) (first x) = x.1 := by
  have hf : ContMDiffAt I 𝓘(ℝ) 2 (fun y : P ↦ y.2) x :=
    contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
  rw [connection.hessian_trivial_sub_hessian_trivial hf, torsion_value]
  rw [map_neg, map_smul, neg_neg, deriv_model]
  simp [second, fderiv_snd]

example :
    connection.hessian (trivial I P ℝ) (fun y : P ↦ y.2) (1, 0)
        (first (1, 0)) (second (1, 0)) ≠
      connection.hessian (trivial I P ℝ) (fun y : P ↦ y.2) (1, 0)
        (second (1, 0)) (first (1, 0)) := by
  have h := hessian_antisymmetry (1, 0)
  intro heq
  rw [heq, sub_self] at h
  norm_num at h

end MetricCurvatureRegression
