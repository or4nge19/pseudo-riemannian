/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Bochner
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.BundleBochner
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.VectorSpace
public import tests.Counterexamples.MetricInnerWitness

/-!
# Obstructions to Bochner arguments

The connection `d + dx` on the trivial real line differentiates the constant unit section
to `dx`, although its metric square has zero derivative. On the Minkowski plane even a
symmetric trace-free tensor can be nonzero with zero metric square.

## Main statements

* `nonmetric_bochner_section` evaluates both sides of the bundle formula on the real line.
* `not_bochner_le` gives a smooth scalar function violating the indefinite estimate.
* `bochner_equality_nonzero_hessian` realizes a null tensor as an actual scalar Hessian.
-/

public section

open Bundle CovariantDerivative PseudoInnerProductSpace
open scoped Manifold

namespace Counterexample.Bochner

/-- Dropping only metric compatibility from `IsPseudoMetricCompatible.mvfderiv_inner_eq`
fails on a smooth constant section of the trivial Euclidean line. -/
theorem nonmetric_constant_pairing :
    ∃ (D : CovariantDerivative 𝓘(ℝ) ℝ (Trivial ℝ ℝ)) (s : Π y, Trivial ℝ ℝ y)
      (X : Π y : ℝ, TangentSpace 𝓘(ℝ) y),
      (∀ y, s y = (1 : ℝ)) ∧
      MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) (T% s) 0 ∧ ¬D.IsPseudoMetricCompatible ∧
        mvfderiv 𝓘(ℝ) (fun y ↦ pseudoInner ℝ (s y) (s y)) 0 (X 0) ≠
          pseudoInner ℝ (D s 0 (X 0)) (s 0) + pseudoInner ℝ (s 0) (D s 0 (X 0)) := by
  let D := (trivial 𝓘(ℝ) ℝ ℝ).addOneForm (fun _ ↦ ContinuousLinearMap.mul ℝ ℝ)
  let s : Π y, Trivial ℝ ℝ y := fun _ ↦ (1 : ℝ)
  let X : Π y : ℝ, TangentSpace 𝓘(ℝ) y := fun _ ↦ (1 : ℝ)
  have hs : MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) (T% s) (0 : ℝ) :=
    (mdifferentiableAt_section 𝓘(ℝ) s).2 mdifferentiableAt_const
  have hd : D s 0 (X 0) = (1 : ℝ) := by
    suffices (trivial 𝓘(ℝ) ℝ ℝ s 0 (X 0) : ℝ) + 1 * 1 = 1 from this
    rw [trivial_const, zero_apply, zero_add, one_mul]
  have h : mvfderiv 𝓘(ℝ) (fun y ↦ pseudoInner ℝ (s y) (s y)) 0 (X 0) ≠
      pseudoInner ℝ (D s 0 (X 0)) (s 0) + pseudoInner ℝ (s 0) (D s 0 (X 0)) := by
    have he : (fun y ↦ pseudoInner ℝ (s y) (s y)) = fun _ : ℝ ↦ (1 : ℝ) := by
      suffices pseudoInner ℝ (1 : ℝ) (1 : ℝ) = 1 from funext fun _ ↦ this
      simp [pseudoInner_eq_inner]
    rw [hd, he, mvfderiv_const, zero_apply]
    have hh := congrFun he 0
    suffices (0 : ℝ) ≠ pseudoInner ℝ (s 0) (s 0) + pseudoInner ℝ (s 0) (s 0) from this
    rw [hh]
    norm_num
  exact ⟨D, s, X, fun _ ↦ rfl, hs, fun hm ↦ h (hm.mvfderiv_inner_eq X hs hs), h⟩

section Line

open PseudoRiemannian FiberBundle NormedSpace
open scoped ContDiff

attribute [local instance] tangentPseudoInnerProductSpace

local notation "T" => TangentSpace 𝓘(ℝ) (0 : ℝ)
local notation "D" => pseudoLeviCivitaConnection 𝓘(ℝ) ℝ

/-- Deleting only metric compatibility from `IsPseudoMetricCompatible.bochner_section`
gives the false equality `0 = 1 + 1` for the unit field on the Euclidean line with `d + dx`. -/
theorem nonmetric_bochner_section :
    ∃ (C : CovariantDerivative 𝓘(ℝ) ℝ (TangentSpace 𝓘(ℝ) : ℝ → Type _))
      (s : Π y : ℝ, TangentSpace 𝓘(ℝ) y),
      ContMDiffCovariantDerivative C 1 ∧ ContMDiffAt 𝓘(ℝ) 𝓘(ℝ).tangent 2 (T% s) 0 ∧
        ¬C.IsPseudoMetricCompatible ∧ (∀ y, pseudoInner ℝ (s y) (s y) = 1) ∧
        2⁻¹ * laplacian 𝓘(ℝ) (fun y ↦ pseudoInner ℝ (s y) (s y)) 0 ≠
          pseudoInner ℝ ((D).roughLaplacian C s 0) (s 0) +
            metricContraction (metricForm.compl₁₂ (C s 0).toLinearMap (C s 0).toLinearMap) := by
  let A := ContinuousLinearMap.mul ℝ ℝ
  let C := (trivialTangent ℝ ℝ).addOneForm (fun _ ↦ A)
  let r := fromTangentSpace (𝕜 := ℝ) (0 : ℝ)
  let s := constField (1 : ℝ)
  have hc : ContMDiffCovariantDerivative C 1 :=
    contMDiffCovariantDerivative_trivialTangent_addOneForm_const A
  have hs : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ).tangent 2 (T% s) (0 : ℝ) := by
    dsimp only [s]
    rw [← extend_constField 0 (1 : ℝ)]
    exact contMDiffAt_extend ..
  have hq (y : ℝ) : pseudoInner ℝ (s y) (s y) = 1 := by
    suffices pseudoInner ℝ (1 : ℝ) 1 = 1 from this
    simp [pseudoInner_eq_inner]
  have h₁ (u : T) : C s 0 u = u := by
    rw [trivialTangent_addOneForm_const_constField]
    suffices (1 : ℝ) * r u = r u from this
    exact one_mul _
  have h₂ : ((D).hessian C s 0).toLinearMap₁₂ = metricForm (V := T) := by
    refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_
    have hv : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ).tangent (T% (constField (r v))) (0 : ℝ) := by
      rw [← extend_constField 0 (r v)]
      exact mdifferentiableAt_extend ..
    have hy : (D) (constField (r v)) 0 = 0 := by
      rw [ContinuousLinearMap.ext
        ((isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection 𝓘(ℝ)).uniqueness 𝓘(ℝ)
          isPseudoLeviCivitaConnection_trivialTangent hv), trivialTangent_constField]
    have he := (D).hessian_apply C s (C.mdifferentiableAt_covariantDerivative hs) hv u
    rw [hy, zero_apply, map_zero, sub_zero, trivialTangent_addOneForm_const_constField_comp,
      trivialTangent_addOneForm_const_constField] at he
    refine he.trans ?_
    suffices (1 : ℝ) * (r v) * (r u) = pseudoInner ℝ (r u) (r v) from this
    simp [pseudoInner_eq_inner, mul_comm]
  have htr : metricContraction (metricForm (V := T)) = 1 := by
    rw [metricContraction_metricForm]
    suffices (Module.finrank ℝ ℝ : ℝ) = 1 from this
    simp
  have hr : (D).roughLaplacian C s 0 = s 0 := by
    rw [roughLaplacian_apply, h₂]
    exact htr
  have hb : metricForm.compl₁₂ (C s 0).toLinearMap (C s 0).toLinearMap = metricForm (V := T) := by
    refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_
    exact congrArg₂ (pseudoInner ℝ) (h₁ u) (h₁ v)
  suffices h : 2⁻¹ * laplacian 𝓘(ℝ) (fun y ↦ pseudoInner ℝ (s y) (s y)) 0 ≠
      pseudoInner ℝ ((D).roughLaplacian C s 0) (s 0) +
        metricContraction (metricForm.compl₁₂ (C s 0).toLinearMap (C s 0).toLinearMap) from
    ⟨C, s, hc, hs, fun hm ↦ h (hm.bochner_section hs), hq, h⟩
  rw [hr, funext hq, laplacian, divergence_gradient_const, Pi.zero_apply, hq, hb, htr]
  norm_num

end Line

attribute [local instance] PseudoInnerProductSpace.prodDiff

open MetricInnerWitness

/-- Dropping only positivity from `metricNormSq_eq_zero_iff` fails even for a symmetric,
trace-free form, the square of a null covector. -/
theorem exists_traceFree_null :
    ∃ h : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ, h.toBilinForm.IsSymm ∧ metricTrace h = 0 ∧
      metricNormSq h = 0 ∧ h ≠ 0 := by
  refine ⟨ℓ.smulRight ℓ, ?_, ?_, metricNormSq_null_square, null_square_ne_zero⟩
  · constructor
    intro u v
    exact mul_comm (ℓ u) (ℓ v)
  · rw [metricTrace_smulRight, ℓ, sharpL_pseudoInnerSL, real_pseudoInnerSL_apply,
      prodDiff_pseudoInner]
    simp

open PseudoRiemannian NormedSpace
open scoped ContDiff

attribute [local instance] tangentPseudoInnerProductSpace

local notation "P" => ℝ × ℝ
local notation "I" => 𝓘(ℝ, ℝ × ℝ)
local notation "D" => pseudoLeviCivitaConnection (I) (P)

/-- Without just the positivity hypothesis in `PseudoRiemannian.bochner_eq_iff`, equality
holds at the origin for the square of a null coordinate with nonzero Hessian. -/
theorem bochner_equality_nonzero_hessian :
    ∃ f : P → ℝ, ContMDiffAt (I) 𝓘(ℝ) 3 f (0 : P) ∧
      2⁻¹ * laplacian (I) (fun y ↦ pseudoInner ℝ (gradient (I) f y) (gradient (I) f y)) 0 =
        pseudoInner ℝ (gradient (I) f 0) (gradient (I) (laplacian (I) f) 0) +
          (D).ricci 0 (gradient (I) f 0) (gradient (I) f 0) ∧
      (D).hessian (trivial (I) (P) ℝ) f 0 ≠ 0 := by
  let f : P → ℝ := ℓ * ℓ
  have hℓ : ContMDiffAt (I) 𝓘(ℝ) 3 ℓ (0 : P) :=
    contMDiffAt_iff_contDiffAt.mpr ℓ.contDiff.contDiffAt
  have hf : ContMDiffAt (I) 𝓘(ℝ) 3 f (0 : P) := hℓ.smul hℓ
  let e := (fromTangentSpace (𝕜 := ℝ) (0 : P)).symm
  let α := pseudoInnerSL (𝕜 := ℝ) (e (1, 1))
  have hd (u : TangentSpace (I) (0 : P)) : mvfderiv (I) ℓ 0 u = α u := by
    rw [mvfderiv_eq_fderiv, ℓ.hasFDerivAt.fderiv]
    rfl
  have h2 := hℓ.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)
  have he : (D).hessian (trivial (I) (P) ℝ) f 0 = (2 : ℝ) • α.smulRight α := by
    refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
    dsimp only [f]
    rw [(D).hessian_trivial_mul h2 h2, map_zero, hd, hd]
    simp only [smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    ring
  refine ⟨f, hf, ?_, ?_⟩
  · have hn : metricNormSq (α.smulRight α) = 0 := by
      rw [metricNormSq, metricInner_smulRight_smulRight, dualPseudoInnerSL_eq_pseudoInner_sharpL,
        sharpL_pseudoInnerSL]
      have hz : pseudoInner ℝ (e (1, 1)) (e (1, 1)) = 0 := by
        suffices ℓ (1, 1) = 0 from this
        simp [ℓ_apply]
      simp [hz]
    rw [bochner hf, he, metricNormSq_smul, hn, mul_zero, zero_add]
  · rw [he]
    intro h
    have h0 := congrArg (fun A : TangentSpace (I) (0 : P) →L[ℝ]
        TangentSpace (I) (0 : P) →L[ℝ] ℝ ↦ A (e (1, 0)) (e (1, 0))) h
    have h1 : α (e (1, 0)) = 1 := by
      suffices ℓ (1, 0) = 1 from this
      simp [ℓ_apply]
    norm_num [ContinuousLinearMap.smulRight_apply, h1] at h0

/-- Removing only definiteness from `PseudoRiemannian.bochner_le` reverses the inequality
strictly. On the Minkowski plane the product of the two coordinate covectors has Hessian
square `-2` at the origin. -/
theorem not_bochner_le :
    ∃ f : P → ℝ, ContMDiffAt (I) 𝓘(ℝ) 3 f (0 : P) ∧
      ¬ (PseudoInnerProductSpace.index (TangentSpace (I) (0 : P)) = 0 ∨
        PseudoInnerProductSpace.coindex (TangentSpace (I) (0 : P)) = 0) ∧
      2⁻¹ * laplacian (I) (fun y ↦ pseudoInner ℝ (gradient (I) f y) (gradient (I) f y)) 0 <
        pseudoInner ℝ (gradient (I) f 0) (gradient (I) (laplacian (I) f) 0) +
          (D).ricci 0 (gradient (I) f 0) (gradient (I) f 0) := by
  let a := pseudoInnerSL (𝕜 := ℝ) ((1, 0) : P)
  let b := pseudoInnerSL (𝕜 := ℝ) ((0, 1) : P)
  let f : P → ℝ := a * b
  have ha : ContMDiffAt (I) 𝓘(ℝ) 3 a (0 : P) :=
    contMDiffAt_iff_contDiffAt.mpr a.contDiff.contDiffAt
  have hb : ContMDiffAt (I) 𝓘(ℝ) 3 b (0 : P) :=
    contMDiffAt_iff_contDiffAt.mpr b.contDiff.contDiffAt
  have hf : ContMDiffAt (I) 𝓘(ℝ) 3 f (0 : P) := ha.smul hb
  let e := (fromTangentSpace (𝕜 := ℝ) (0 : P)).symm
  let α := pseudoInnerSL (𝕜 := ℝ) (e (1, 0))
  let β := pseudoInnerSL (𝕜 := ℝ) (e (0, 1))
  have da (u : TangentSpace (I) (0 : P)) : mvfderiv (I) a 0 u = α u := by
    rw [mvfderiv_eq_fderiv, a.hasFDerivAt.fderiv]
    rfl
  have db (u : TangentSpace (I) (0 : P)) : mvfderiv (I) b 0 u = β u := by
    rw [mvfderiv_eq_fderiv, b.hasFDerivAt.fderiv]
    rfl
  have h2 : (2 : ℕ∞ω) ≤ 3 := by norm_num
  have hh : (D).hessian (trivial (I) (P) ℝ) f 0 = α.smulRight β + β.smulRight α := by
    refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
    dsimp only [f]
    rw [(D).hessian_trivial_mul (ha.of_le h2) (hb.of_le h2), map_zero, map_zero, da, da, db, db]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    ring
  have hn : metricNormSq ((D).hessian (trivial (I) (P) ℝ) f 0) = -2 := by
    rw [hh, metricNormSq, metricInner_add_left, metricInner_smulRight_left,
      metricInner_smulRight_left]
    dsimp only [α, β]
    rw [sharpL_pseudoInnerSL, sharpL_pseudoInnerSL]
    suffices (a.smulRight b + b.smulRight a) (1, 0) (0, 1) +
        (a.smulRight b + b.smulRight a) (0, 1) (1, 0) = -2 from this
    norm_num [a, b, ContinuousLinearMap.smulRight_apply, prodDiff_pseudoInner]
  have hlt : 2⁻¹ * laplacian (I)
      (fun y ↦ pseudoInner ℝ (gradient (I) f y) (gradient (I) f y)) 0 <
      pseudoInner ℝ (gradient (I) f 0) (gradient (I) (laplacian (I) f) 0) +
        (D).ricci 0 (gradient (I) f 0) (gradient (I) f 0) := by
    rw [bochner hf, hn, add_assoc]
    exact add_lt_of_neg_left _ (by norm_num)
  exact ⟨f, hf, fun hd ↦ hlt.not_ge (bochner_le hf hd), hlt⟩

end Counterexample.Bochner
