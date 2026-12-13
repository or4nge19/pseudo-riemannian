/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Conformal.Ricci
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Flat
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.VectorSpace
public import tests.Counterexamples.WeylDecomposition

/-!
# Obstructions for conformal changes

The flat Lorentz plane with Weyl form `x dy` has skew Ricci everywhere, so no
nondegenerate form on even a single fibre makes its curvature skew-adjoint.
On the rational plane the Schouten projection cannot invert the metric
Kulkarni–Nomizu map.
-/

@[expose] public section

open Bundle FiberBundle Module CovariantDerivative PseudoRiemannian PseudoInnerProductSpace
open scoped Manifold ContDiff

namespace WeylDecompositionTest

/-- Drop only `n - 2 ≠ 0` from `LinearMap.BilinForm.schouten_kulkarniNomizu`.
The symmetric dot product is nondegenerate and `2(n-1) = 2 ≠ 0`. -/
theorem schouten_kulkarniNomizu_ne_of_finrank_eq_two :
    2 * ((finrank ℚ (Fin 2 → ℚ) : ℚ) - 1) ≠ 0 ∧
      B₂.schouten nondegenerate_B₂ (B₂.kulkarniNomizu nondegenerate_B₂ B₂ B₂) ≠ B₂ := by
  constructor
  · norm_num [finrank_two]
  · rw [LinearMap.BilinForm.schouten_apply, finrank_two]
    norm_num
    exact nondegenerate_B₂.ne_zero.symm

end WeylDecompositionTest

namespace Counterexample.WeylPlane

attribute [local instance] PseudoInnerProductSpace.prodDiff tangentPseudoInnerProductSpace

local notation "P" => ℝ × ℝ
local notation "J" => 𝓘(ℝ, P)
local notation "∂₁" => constField ((1, 0) : P)
local notation "∂₂" => constField ((0, 1) : P)

/-- The one-form `x dy` in global flat coordinates. -/
noncomputable def alpha (p : P) : TangentSpace J p →L[ℝ] ℝ :=
  p.1 • mvfderiv J (ContinuousLinearMap.snd ℝ ℝ ℝ) p

/-- The nonclosed one-form is analytic. -/
theorem contMDiff_alpha (n : ℕ∞ω) :
    ContMDiff J ((J).prod 𝓘(ℝ, P →L[ℝ] ℝ)) n (fun p ↦ TotalSpace.mk' (P →L[ℝ] ℝ)
      (E := fun q ↦ TangentSpace J q →L[ℝ] ℝ) p (alpha p)) := by
  have hx : ContMDiff J 𝓘(ℝ) n (fun p : P ↦ p.1) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).contMDiff
  exact hx.smul_section (fun p ↦ contMDiffAt_trivial (n := n)
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).contMDiffAt (x := p)))

/-- The Weyl connection on the flat plane. -/
noncomputable abbrev weylConnection :=
  (trivialTangent ℝ P).addOneForm fun p ↦ weylTerm (alpha p)

/-- The example has all orders of regularity. -/
instance regular (n : ℕ∞ω) : ContMDiffCovariantDerivative weylConnection n :=
  contMDiffCovariantDerivative_addOneForm_weylTerm (contMDiff_alpha n)

/-- The Weyl perturbation leaves the torsion zero. -/
theorem torsion_eq_zero : weylConnection.torsion = 0 :=
  (torsion_addOneForm_weylTerm _ alpha).trans torsion_trivialTangent_eq_zero

/-- The perturbation has precisely Weyl's metric derivative. -/
theorem deriv_metric (p : P) (u v w : TangentSpace J p) :
    weylConnection.derivPseudoMetricTensor p v w u = -2 * alpha p u * pseudoInner ℝ v w :=
  isPseudoMetricCompatible_trivialTangent.derivPseudoMetricTensor_addOneForm_weylTerm alpha p u v w

/-- The coordinate fields are differentiable at every point. -/
theorem mdiff_const (p z : P) :
    MDifferentiableAt J ((J).prod 𝓘(ℝ, P))
      (fun y ↦ TotalSpace.mk' P (E := TangentSpace J) y (constField z y)) p := by
  rw [← extend_constField p z]
  exact mdifferentiableAt_extend J P ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm z)

/-- Dropping only closedness from `IsPseudoLeviCivitaConnection.ricci_symm_of_closed`
gives `Ric(∂₁,∂₂) - Ric(∂₂,∂₁) = -2`. -/
theorem ricci_sub_swap (p : P) :
    weylConnection.ricci p (∂₁ p) (∂₂ p) - weylConnection.ricci p (∂₂ p) (∂₁ p) = -2 := by
  have he : (fun y ↦ alpha y (∂₂ y)) = ContinuousLinearMap.fst ℝ ℝ ℝ := by
    funext y
    rw [alpha, mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv, smul_apply, smul_eq_mul]
    exact mul_one _
  have hz : (fun y ↦ alpha y (∂₁ y)) = fun _ ↦ (0 : ℝ) := by
    funext y
    rw [alpha, mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv, smul_apply, smul_eq_mul]
    exact mul_zero _
  rw [isPseudoLeviCivitaConnection_trivialTangent.ricci_sub_swap_eq_neg_finrank_mul
      (α := alpha) (D := weylConnection) (x := p) (X := ∂₁) (Y := ∂₂)
      (difference_addOneForm _ _) ((contMDiff_alpha 1 p).mdifferentiableAt one_ne_zero)
      (mdiff_const p (1, 0)) (mdiff_const p (0, 1)), he, hz, mlieBracket_constField,
    map_zero, mvfderiv_const, zero_apply, mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
  have h : ContinuousLinearMap.fst ℝ ℝ ℝ ((1, 0) : P) = 1 := rfl
  norm_num [finrank_prod, constField, h]

/-- With only closedness dropped, the curvature at each point even excludes a
nondegenerate form at that point for which the curvature endomorphism is skew-adjoint.
This necessary condition for local Levi-Civita metrizability holds in every signature. -/
theorem not_skewAdjoint (p : P) (B : LinearMap.BilinForm ℝ (TangentSpace J p))
    (hB : B.Nondegenerate) :
    ¬ B.IsSkewAdjoint (weylConnection.curvatureTensor p (∂₁ p) (∂₂ p)).toLinearMap := by
  intro h
  have he := weylConnection.ricci_sub_swap torsion_eq_zero p (∂₁ p) (∂₂ p)
  rw [ricci_sub_swap, h.trace_eq_zero hB two_ne_zero] at he
  norm_num at he

end Counterexample.WeylPlane
