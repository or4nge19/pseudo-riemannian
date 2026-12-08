/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Local
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor

/-!
# Curvature of a nonflat line connection

The connection `∇σ = dσ + x₁ σ dx₂` on the trivial real line bundle over the plane has curvature
`dx₁ ∧ dx₂`. The value `R(∂₁, ∂₂)1 = 1` distinguishes the constructed tensor from the zero map
and checks the sign of the commutator. All native connection and regularity laws are proved.
-/

public section

open Bundle CovariantDerivative Filter Set
open scoped Topology Manifold ContDiff

namespace CurvatureRegression

local notation "P" => ℝ × ℝ
local notation "I" => 𝓘(ℝ, P)
local notation "L" => Bundle.Trivial P ℝ

theorem mdiff_iff (σ : ∀ x : P, L x) (x : P) :
    MDifferentiableAt I ((I).prod 𝓘(ℝ, ℝ)) (T% σ) x ↔ DifferentiableAt ℝ σ x := by
  rw [mdifferentiableAt_section]
  exact mdifferentiableAt_iff_differentiableAt

@[expose] noncomputable def connection : CovariantDerivative I ℝ L where
  toFun σ x := (fderiv ℝ σ x + (x.1 * σ x) • ContinuousLinearMap.snd ℝ ℝ ℝ) ∘L
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).toContinuousLinearMap
  isCovariantDerivativeOnUniv := by
    constructor
    · intro σ τ x hσ hτ _
      have hs := (mdiff_iff σ x).mp hσ
      have ht := (mdiff_iff τ x).mp hτ
      simp only [fderiv_add hs ht, Pi.add_apply, mul_add, add_smul,
        ContinuousLinearMap.add_comp]
      abel
    · intro σ g x hσ hg _
      have hs := (mdiff_iff σ x).mp hσ
      have hg' := mdifferentiableAt_iff_differentiableAt.mp hg
      ext v
      simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply]
      simp [fderiv_mul hg' hs, NormedSpace.fromTangentSpace, tangentSpaceCastModel]
      ring_nf
      rfl

theorem cdiff_iff (σ : ∀ x : P, L x) (x : P) (n : ℕ∞ω) :
    ContMDiffAt I ((I).prod 𝓘(ℝ, ℝ)) n (T% σ) x ↔ ContDiffAt ℝ n σ x := by
  rw [contMDiffAt_section]
  exact contMDiffAt_iff_contDiffAt

theorem cdiff_hom_iff (σ : P → P →L[ℝ] ℝ) (x : P) (n : ℕ∞ω) :
    ContMDiffAt I ((I).prod 𝓘(ℝ, P →L[ℝ] ℝ)) n
      (fun y ↦ (⟨y, σ y ∘L (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).toContinuousLinearMap⟩ :
        TotalSpace (P →L[ℝ] ℝ) (fun z ↦ TangentSpace I z →L[ℝ] L z))) x ↔
      ContDiffAt ℝ n σ x := by
  rw [contMDiffAt_section (IB := I) (F := P →L[ℝ] ℝ)
    (E := fun z ↦ TangentSpace I z →L[ℝ] L z)]
  simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    TangentBundle.symmL_model_space]
  change ContMDiffAt I 𝓘(ℝ, P →L[ℝ] ℝ) n
    (fun y ↦ (Bundle.Trivial.trivialization P ℝ).continuousLinearMapAt ℝ y ∘L σ y) x ↔ _
  simp only [Bundle.Trivial.continuousLinearMapAt_trivialization,
    ContinuousLinearMap.id_comp, contMDiffAt_iff_contDiffAt]

instance : ContMDiffCovariantDerivative connection 1 where
  contMDiff := ⟨by
    intro σ hσ x _
    apply ContMDiffAt.contMDiffWithinAt
    apply (cdiff_hom_iff _ x 1).mpr
    have hs : ContDiff ℝ (1 + 1) σ := by
      apply contDiff_iff_contDiffAt.mpr
      intro y
      exact (cdiff_iff σ y (1 + 1)).mp ((hσ y (mem_univ y)).contMDiffAt Filter.univ_mem)
    exact ((hs.fderiv_right (by simp)).add
      ((contDiff_fst.mul (hs.of_le (by norm_num))).smul contDiff_const)).contDiffAt⟩

@[expose] noncomputable def first : ∀ x : P, TangentSpace I x := fun x ↦
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (1, 0)

@[expose] noncomputable def second : ∀ x : P, TangentSpace I x := fun x ↦
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (0, 1)

theorem second_one : (fun x ↦ connection (fun _ ↦ 1) x (second x)) = Prod.fst := by
  ext x
  simp [connection, second]
  exact congrArg (fun f : P →L[ℝ] ℝ ↦ f (0, 1))
    (congrFun (fderiv_const (𝕜 := ℝ) (E := P) (1 : ℝ)) x)

theorem first_one : (fun x ↦ connection (fun _ ↦ 1) x (first x)) = 0 := by
  ext x
  simp [connection, first]
  exact congrArg (fun f : P →L[ℝ] ℝ ↦ f (1, 0))
    (congrFun (fderiv_const (𝕜 := ℝ) (E := P) (1 : ℝ)) x)

theorem bracket_zero : VectorField.mlieBracket I first second = 0 := by
  apply funext
  intro x
  simp only [Pi.zero_apply]
  rw [← VectorField.mlieBracketWithin_univ]
  rw [VectorField.mlieBracketWithin_eq_lieBracketWithin]
  change VectorField.lieBracketWithin ℝ (fun _ : P ↦ (1, 0)) (fun _ : P ↦ (0, 1)) univ x = 0
  simp [VectorField.lieBracketWithin]

theorem curvature_nonzero : connection.curvature first second (fun _ ↦ 1) 0 = 1 := by
  rw [CovariantDerivative.curvature_apply, second_one, first_one, bracket_zero]
  simp [connection, first, second, fderiv_fst]

theorem first_mdiff : MDifferentiableAt I (I).tangent (T% first) 0 := by
  apply ContMDiffAt.mdifferentiableAt (n := 1) _ (by simp)
  apply contMDiffAt_vectorSpace_iff_contDiffAt.mpr
  change ContDiffAt ℝ 1 (fun _ : P ↦ (1, 0)) 0
  exact contDiffAt_const

theorem second_mdiff : MDifferentiableAt I (I).tangent (T% second) 0 := by
  apply ContMDiffAt.mdifferentiableAt (n := 1) _ (by simp)
  apply contMDiffAt_vectorSpace_iff_contDiffAt.mpr
  change ContDiffAt ℝ 1 (fun _ : P ↦ (0, 1)) 0
  exact contDiffAt_const

theorem one_cdiff : ContMDiffAt I ((I).prod 𝓘(ℝ, ℝ)) 2
    (fun x ↦ (⟨x, 1⟩ : TotalSpace ℝ L)) 0 :=
  (cdiff_iff (fun _ ↦ 1) 0 2).mpr contDiffAt_const

example : connection.curvatureTensor 0 (first 0) (second 0) 1 = 1 := by
  rw [connection.curvatureTensor_apply first_mdiff second_mdiff one_cdiff]
  exact curvature_nonzero

example : connection.curvatureTensor 0 (second 0) (first 0) 1 = -1 := by
  rw [connection.curvatureTensor_swap]
  change -connection.curvatureTensor 0 (first 0) (second 0) 1 = -1
  rw [connection.curvatureTensor_apply first_mdiff second_mdiff one_cdiff, curvature_nonzero]

end CurvatureRegression
