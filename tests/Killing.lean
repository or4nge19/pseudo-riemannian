/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Killing.LieAlgebra
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Minkowski
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita

/-!
# Lorentzian Killing-field regressions

On the native Minkowski plane with metric `dx² - dt²`, the nonzero boost `(t, x)` is Killing.
The radial dilation `(x, t)` has metric Lie derivative `2g` and is not Killing. Computing both
from the intrinsic Lie-derivative formula checks the bracket sign and Lorentzian cancellation.
The constructed Levi-Civita connection then gives zero divergence for the boost.
Translations and boosts belong to the native smooth and analytic Killing Lie subalgebras;
their nonzero bracket is the negative time translation.
-/

public noncomputable section

open Bundle CovariantDerivative NormedSpace PseudoRiemannian
open scoped Manifold ContDiff

namespace KillingRegression

local notation "P" => ℝ × ℝ
local notation "I" => 𝓘(ℝ, P)
local notation "TM" => (TangentSpace I : P → Type _)

attribute [local instance] PseudoInnerProductSpace.prodDiff tangentPseudoInnerProductSpace

@[expose] def linearField (A : P →L[ℝ] P) (x : P) : TM x :=
  (fromTangentSpace (𝕜 := ℝ) x).symm (A x)

theorem contMDiff_linearField (A : P →L[ℝ] P) (n : ℕ∞ω) :
    ContMDiff I (I).tangent n (T% (linearField A)) := by
  apply contMDiff_vectorSpace_iff_contDiff.mpr
  change ContDiff ℝ n (fun x : P ↦ A x)
  exact A.contDiff

theorem inner_model (x : P) (u v : P) :
    pseudoInner ℝ ((fromTangentSpace (𝕜 := ℝ) x).symm u)
      ((fromTangentSpace (𝕜 := ℝ) x).symm v) = u.1 * v.1 - u.2 * v.2 := by
  change PseudoInnerProductSpace.prodDiffSL ℝ ℝ u v = _
  simp only [PseudoInnerProductSpace.prodDiffSL_apply, Real.inner_apply]

theorem lieDerivativeMetric_linearField (A : P →L[ℝ] P) (x : P) (u v : P) :
    lieDerivativeMetric I (linearField A) x
      ((fromTangentSpace (𝕜 := ℝ) x).symm u)
      ((fromTangentSpace (𝕜 := ℝ) x).symm v) =
      (A u).1 * v.1 - (A u).2 * v.2 + u.1 * (A v).1 - u.2 * (A v).2 := by
  let C (w : P) : ∀ y : P, TM y := fun y ↦ (fromTangentSpace (𝕜 := ℝ) y).symm w
  have hC (w : P) : MDifferentiableAt I (I).tangent
      (fun y : P ↦ (⟨y, C w y⟩ : TangentBundle I P)) x := by
    have hc : ContMDiffAt I (I).tangent 1
        (fun y : P ↦ (⟨y, C w y⟩ : TangentBundle I P)) x := by
      apply contMDiffAt_vectorSpace_iff_contDiffAt.mpr
      exact contDiffAt_const
    exact hc.mdifferentiableAt one_ne_zero
  have hinner : (fun y : P ↦ pseudoInner ℝ (C u y) (C v y)) =
      fun _ : P ↦ u.1 * v.1 - u.2 * v.2 := funext fun y ↦ inner_model y u v
  have hbr (w : P) : VectorField.mlieBracket I (linearField A) (C w) x =
      (fromTangentSpace (𝕜 := ℝ) x).symm (-A w) := by
    rw [← VectorField.mlieBracketWithin_univ,
      VectorField.mlieBracketWithin_eq_lieBracketWithin]
    change VectorField.lieBracketWithin ℝ (fun y : P ↦ A y) (fun _ ↦ w) Set.univ x = -A w
    simp [VectorField.lieBracketWithin]
  change lieDerivativeMetric I (linearField A) x (C u x) (C v x) = _
  rw [lieDerivativeMetric_apply (hC u) (hC v), hinner, hbr u, hbr v]
  simp only [mvfderiv_const, zero_apply, C]
  rw [inner_model, inner_model]
  simp only [Prod.fst_neg, Prod.snd_neg]
  ring

@[expose] def boost : ∀ x : P, TM x :=
  linearField ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ))

@[expose] def dilation : ∀ x : P, TM x := linearField (ContinuousLinearMap.id ℝ P)

-- The witness is nonzero, and its regularity includes the analytic endpoint.
example : boost (1, 0) ≠ 0 := by
  change ((0, 1) : P) ≠ ((0, 0) : P)
  norm_num

example : ContMDiff I (I).tangent ω (T% boost) := contMDiff_linearField _ _

theorem boost_isKilling : IsKilling I boost := by
  refine ⟨(contMDiff_linearField _ 1).mdifferentiable one_ne_zero, ?_⟩
  ext x u v
  obtain ⟨u, rfl⟩ := (fromTangentSpace (𝕜 := ℝ) x).symm.surjective u
  obtain ⟨v, rfl⟩ := (fromTangentSpace (𝕜 := ℝ) x).symm.surjective v
  change lieDerivativeMetric I (linearField _) x
    ((fromTangentSpace (𝕜 := ℝ) x).symm u)
    ((fromTangentSpace (𝕜 := ℝ) x).symm v) = 0
  rw [lieDerivativeMetric_linearField]
  simp

theorem dilation_lieDerivativeMetric (x : P) (u v : P) :
    lieDerivativeMetric I dilation x
      ((fromTangentSpace (𝕜 := ℝ) x).symm u)
      ((fromTangentSpace (𝕜 := ℝ) x).symm v) = 2 * (u.1 * v.1 - u.2 * v.2) := by
  rw [dilation, lieDerivativeMetric_linearField]
  simp only [ContinuousLinearMap.id_apply]
  ring

-- The timelike evaluation detects both the Lorentzian sign and the factor of two.
example : lieDerivativeMetric I dilation (0, 0)
    ((fromTangentSpace (𝕜 := ℝ) ((0, 0) : P)).symm (0, 1))
    ((fromTangentSpace (𝕜 := ℝ) ((0, 0) : P)).symm (0, 1)) = -2 := by
  rw [dilation_lieDerivativeMetric]
  norm_num

example : ¬ IsKilling I dilation := by
  intro h
  have hd := dilation_lieDerivativeMetric (0, 0) (1, 0) (1, 0)
  rw [h.lieDerivativeMetric_eq_zero] at hd
  norm_num at hd

example : (pseudoLeviCivitaConnection I P).divergence boost = 0 :=
  boost_isKilling.divergence_eq_zero (isPseudoMetricCompatible_pseudoLeviCivitaConnection I)
    (torsion_pseudoLeviCivitaConnection_eq_zero I)

@[expose] def translation (a : P) (x : P) : TM x :=
  (fromTangentSpace (𝕜 := ℝ) x).symm a

theorem contMDiff_translation (a : P) (n : ℕ∞ω) :
    ContMDiff I (I).tangent n (T% (translation a)) := by
  apply contMDiff_vectorSpace_iff_contDiff.mpr
  change ContDiff ℝ n (fun _ : P ↦ a)
  exact contDiff_const

theorem translation_isKilling (a : P) : IsKilling I (translation a) := by
  refine ⟨(contMDiff_translation a 1).mdifferentiable one_ne_zero, ?_⟩
  ext x u v
  obtain ⟨u, rfl⟩ := (fromTangentSpace (𝕜 := ℝ) x).symm.surjective u
  obtain ⟨v, rfl⟩ := (fromTangentSpace (𝕜 := ℝ) x).symm.surjective v
  change lieDerivativeMetric I (translation a) x (translation u x) (translation v x) = 0
  have hbr (w : P) : VectorField.mlieBracket I (translation a) (translation w) x = 0 := by
    rw [← VectorField.mlieBracketWithin_univ,
      VectorField.mlieBracketWithin_eq_lieBracketWithin]
    change VectorField.lieBracketWithin ℝ (fun _ : P ↦ a) (fun _ ↦ w) Set.univ x = 0
    simp [VectorField.lieBracketWithin]
  have hi : (fun y : P ↦ pseudoInner ℝ (translation u y) (translation v y)) =
      fun _ : P ↦ u.1 * v.1 - u.2 * v.2 := funext fun y ↦ inner_model y u v
  rw [lieDerivativeMetric_apply
    ((contMDiff_translation u 1).mdifferentiable one_ne_zero x)
    ((contMDiff_translation v 1).mdifferentiable one_ne_zero x), hi, hbr u, hbr v]
  simp

theorem boost_bracket_translation (a : P) :
    VectorField.mlieBracket I boost (translation a) = translation (-a.2, -a.1) := by
  funext x
  let A : P →L[ℝ] P :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  rw [← VectorField.mlieBracketWithin_univ,
    VectorField.mlieBracketWithin_eq_lieBracketWithin]
  change VectorField.lieBracketWithin ℝ (fun y : P ↦ A y) (fun _ ↦ a) Set.univ x = -A a
  simp [VectorField.lieBracketWithin]

@[expose] def boostSection (n : ℕ∞ω) : Cₛ^n⟮I; P, TM⟯ where
  toFun := boost
  contMDiff_toFun := contMDiff_linearField _ _

@[expose] def translationSection (n : ℕ∞ω) (a : P) : Cₛ^n⟮I; P, TM⟯ where
  toFun := translation a
  contMDiff_toFun := contMDiff_translation _ _

example : ⁅boostSection ∞, translationSection ∞ (1, 0)⁆ ∈
    (killingFields : LieSubalgebra ℝ Cₛ^∞⟮I; P, TM⟯) :=
  (killingFields : LieSubalgebra ℝ Cₛ^∞⟮I; P, TM⟯).lie_mem
    boost_isKilling (translation_isKilling (1, 0))

example : ⁅boostSection ω, translationSection ω (1, 0)⁆ ∈
    (killingFields : LieSubalgebra ℝ Cₛ^ω⟮I; P, TM⟯) :=
  (killingFields : LieSubalgebra ℝ Cₛ^ω⟮I; P, TM⟯).lie_mem
    boost_isKilling (translation_isKilling (1, 0))

-- The subalgebra closure is exercised on an actual nonzero bracket, with its sign computed.
example : ⁅boostSection ∞, translationSection ∞ (1, 0)⁆ (0, 0) ≠ 0 := by
  change VectorField.mlieBracket I boost (translation (1, 0)) (0, 0) ≠ 0
  rw [boost_bracket_translation]
  change ((-(0 : ℝ), -(1 : ℝ)) : P) ≠ ((0, 0) : P)
  norm_num

end KillingRegression
