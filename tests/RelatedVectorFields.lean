/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorField.LieAlgebra
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorField.Related

/-!
# Related brackets under a noninvertible projection

The projection `(x, y) ↦ x` relates `(x, 0)` and `(x², 1)` to `x` and `x²` on the line.
Their bracket projects to `x²`, fixing the sign and testing a map with nontrivial kernel.
The fields `(0, y)` and `(0, y²)` also test closure of the vertical fields under the bracket.
Native smooth and analytic section instances are tested with arbitrary normed model spaces.
-/

public noncomputable section

open Bundle VectorField
open scoped Manifold ContDiff Topology

namespace RelatedVectorFieldsRegression

local notation "P" => ℝ × ℝ
local notation "I" => 𝓘(ℝ, P)

@[expose] def linearField : (x : P) → TangentSpace I x := fun x ↦ (x.1, 0)

@[expose] def quadraticField : (x : P) → TangentSpace I x := fun x ↦ (x.1 * x.1, 1)

@[expose] def linearLine : (x : ℝ) → TangentSpace 𝓘(ℝ) x := fun x ↦ x

@[expose] def quadraticLine : (x : ℝ) → TangentSpace 𝓘(ℝ) x := fun x ↦ x * x

@[expose] def verticalLinear : (x : P) → TangentSpace I x := fun x ↦ (0, x.2)

@[expose] def verticalQuadratic : (x : P) → TangentSpace I x := fun x ↦ (0, x.2 * x.2)

theorem projection_deriv (x : P) (v : TangentSpace I x) :
    mfderiv I 𝓘(ℝ) Prod.fst x v = v.1 := by
  rw [mfderiv_eq_fderiv, fderiv_fst]
  rfl

theorem scalar_bracket (x : ℝ) :
    mlieBracket 𝓘(ℝ) linearLine quadraticLine x = x * x := by
  rw [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin]
  change lieBracketWithin ℝ (fun y : ℝ ↦ y) (fun y ↦ y * y) Set.univ x = _
  rw [lieBracketWithin_univ]
  change fderiv ℝ (fun y : ℝ ↦ y * y) x x - fderiv ℝ id x (x * x) = _
  have hd : fderiv ℝ (fun y : ℝ ↦ y * y) x =
      x • ContinuousLinearMap.id ℝ ℝ + x • ContinuousLinearMap.id ℝ ℝ :=
    ((hasFDerivAt_id x).mul (hasFDerivAt_id x)).fderiv
  rw [hd, fderiv_id]
  simp

theorem projection_bracket (x : P) :
    mfderiv I 𝓘(ℝ) Prod.fst x (mlieBracket I linearField quadraticField x) = x.1 * x.1 := by
  have hV : MDifferentiableAt I (I).tangent (T% linearField) x := by
    apply ContMDiffAt.mdifferentiableAt (n := 1) _ one_ne_zero
    apply (contMDiffAt_vectorSpace_iff_contDiffAt (V := linearField)).mpr
    exact contDiffAt_fst.prodMk contDiffAt_const
  have hW : MDifferentiableAt I (I).tangent (T% quadraticField) x := by
    apply ContMDiffAt.mdifferentiableAt (n := 1) _ one_ne_zero
    apply (contMDiffAt_vectorSpace_iff_contDiffAt (V := quadraticField)).mpr
    exact (contDiffAt_fst.mul contDiffAt_fst).prodMk contDiffAt_const
  have hV' : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ).tangent (T% linearLine) x.1 := by
    apply ContMDiffAt.mdifferentiableAt (n := 1) _ one_ne_zero
    apply (contMDiffAt_vectorSpace_iff_contDiffAt (V := linearLine)).mpr
    exact contDiffAt_id
  have hW' : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ).tangent (T% quadraticLine) x.1 := by
    apply ContMDiffAt.mdifferentiableAt (n := 1) _ one_ne_zero
    apply (contMDiffAt_vectorSpace_iff_contDiffAt (V := quadraticLine)).mpr
    exact contDiffAt_id.mul contDiffAt_id
  have h := mfderiv_apply_mlieBracket_of_related_of_mdifferentiableAt
    (V := linearField) (W := quadraticField) (V' := linearLine) (W' := quadraticLine)
    (contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst : ContMDiffAt I 𝓘(ℝ) 2 Prod.fst x)
    (by simp) hV hW hV' hW'
    (Filter.Eventually.of_forall fun y ↦ by rw [projection_deriv]; rfl)
    (Filter.Eventually.of_forall fun y ↦ by rw [projection_deriv]; rfl)
  exact h.trans (scalar_bracket x.1)

example : mfderiv I 𝓘(ℝ) Prod.fst (1, 0)
    (mlieBracket I linearField quadraticField (1, 0)) = (1 : ℝ) := by
  simpa using projection_bracket (1, 0)

example (x : P) : mfderiv I 𝓘(ℝ) Prod.fst x
    (mlieBracket I verticalLinear verticalQuadratic x) = (0 : ℝ) := by
  apply mfderiv_apply_mlieBracket_eq_zero_of_mdifferentiableAt
    (contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst : ContMDiffAt I 𝓘(ℝ) 2 Prod.fst x)
    (by simp)
  · apply ContMDiffAt.mdifferentiableAt (n := 1) _ one_ne_zero
    apply (contMDiffAt_vectorSpace_iff_contDiffAt (V := verticalLinear)).mpr
    exact contDiffAt_const.prodMk contDiffAt_snd
  · apply ContMDiffAt.mdifferentiableAt (n := 1) _ one_ne_zero
    apply (contMDiffAt_vectorSpace_iff_contDiffAt (V := verticalQuadratic)).mpr
    exact contDiffAt_const.prodMk (contDiffAt_snd.mul contDiffAt_snd)
  · exact Filter.Eventually.of_forall fun y ↦ by rw [projection_deriv]; rfl
  · exact Filter.Eventually.of_forall fun y ↦ by rw [projection_deriv]; rfl

@[expose] def eulerSection :
    Cₛ^∞⟮𝓘(ℝ); ℝ, (TangentSpace 𝓘(ℝ) : ℝ → Type _)⟯ where
  toFun := linearLine
  contMDiff_toFun := contMDiff_vectorSpace_iff_contDiff.mpr contDiff_id

@[expose] def quadraticSection :
    Cₛ^∞⟮𝓘(ℝ); ℝ, (TangentSpace 𝓘(ℝ) : ℝ → Type _)⟯ where
  toFun := quadraticLine
  contMDiff_toFun := contMDiff_vectorSpace_iff_contDiff.mpr (contDiff_id.mul contDiff_id)

-- A nonzero Lie algebra relation, checked against the actual scalar-field bracket calculation.
example : ⁅eulerSection, quadraticSection⁆ = quadraticSection := by
  apply ContMDiffSection.ext
  intro x
  exact scalar_bracket x

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M]

example : LieAlgebra ℝ Cₛ^∞⟮J; E, (TangentSpace J : M → Type _)⟯ := inferInstance

-- The centralizer of a smooth vector field is closed under the native Lie bracket.
example (U V W : Cₛ^∞⟮J; E, (TangentSpace J : M → Type _)⟯)
    (hUV : ⁅U, V⁆ = 0) (hUW : ⁅U, W⁆ = 0) : ⁅U, ⁅V, W⁆⁆ = 0 := by
  rw [leibniz_lie, hUV, hUW]
  simpa only [zero_lie, zero_add] using (lie_zero V)

end Smooth

section Analytic

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ω M]

example : LieAlgebra 𝕜 Cₛ^ω⟮J; E, (TangentSpace J : M → Type _)⟯ := inferInstance

end Analytic

end RelatedVectorFieldsRegression
