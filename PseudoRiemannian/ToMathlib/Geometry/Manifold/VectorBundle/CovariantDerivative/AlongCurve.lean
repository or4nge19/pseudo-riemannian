/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Pullback
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Covariant differentiation along a curve

A section of `V` along a `C¹` curve `γ : 𝕜 → M` is a section of the pullback bundle `γ *ᵖ V`.
Its covariant derivative along `γ` is the pullback connection evaluated on the unit tangent
vector of the parameter line. It is additive, satisfies the Leibniz rule for scalar functions,
depends only on the germ of the section, and on a section of `V` restricted to `γ` it is the
covariant derivative in the direction of the velocity.

## Main definitions

* `CovariantDerivative.covDerivAlong`: the covariant derivative of a section along a curve.

## Main statements

* `CovariantDerivative.covDerivAlong_smul`: the Leibniz rule.
* `CovariantDerivative.covDerivAlong_congr_of_eventuallyEq`: locality.
* `CovariantDerivative.covDerivAlong_apply_section`: a restricted section is differentiated in
  the velocity direction.

## Implementation notes

A curve is a `C¹` map defined on all of `𝕜` (a `ContMDiffMap`), as `CovariantDerivative.pullback`
requires; a curve on an interval has to be extended to the whole line first.
-/

public section

open Bundle NormedSpace
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul 𝕜 (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [ContMDiffVectorBundle 1 F V I]
  (cov : CovariantDerivative I F V) (γ : C^1⟮𝓘(𝕜), 𝕜; I, M⟯)

/-- The covariant derivative of a section along a curve, obtained from the pullback connection. -/
@[expose] noncomputable def covDerivAlong
    (σ : Π t : 𝕜, ((γ : 𝕜 → M) *ᵖ V) t) (t : 𝕜) : ((γ : 𝕜 → M) *ᵖ V) t :=
  (cov.pullback γ) σ t ((fromTangentSpace (𝕜 := 𝕜) t).symm 1)

variable {σ τ : Π t : 𝕜, ((γ : 𝕜 → M) *ᵖ V) t} {t : 𝕜}

@[simp] theorem covDerivAlong_zero :
    cov.covDerivAlong γ (0 : Π t : 𝕜, ((γ : 𝕜 → M) *ᵖ V) t) = 0 := by
  funext t
  simp [covDerivAlong]

/-- Covariant differentiation along a curve is additive on sections differentiable at `t`. -/
theorem covDerivAlong_add
    (hσ : MDifferentiableAt 𝓘(𝕜) (𝓘(𝕜).prod 𝓘(𝕜, F))
      (fun u ↦ (⟨u, σ u⟩ : TotalSpace F ((γ : 𝕜 → M) *ᵖ V))) t)
    (hτ : MDifferentiableAt 𝓘(𝕜) (𝓘(𝕜).prod 𝓘(𝕜, F))
      (fun u ↦ (⟨u, τ u⟩ : TotalSpace F ((γ : 𝕜 → M) *ᵖ V))) t) :
    cov.covDerivAlong γ (σ + τ) t = cov.covDerivAlong γ σ t + cov.covDerivAlong γ τ t := by
  unfold covDerivAlong
  rw [(cov.pullback γ).isCovariantDerivativeOnUniv.add hσ hτ]
  rfl

/-- Constant scalars commute with covariant differentiation along a curve. -/
theorem covDerivAlong_const_smul (c : 𝕜)
    (hσ : MDifferentiableAt 𝓘(𝕜) (𝓘(𝕜).prod 𝓘(𝕜, F))
      (fun u ↦ (⟨u, σ u⟩ : TotalSpace F ((γ : 𝕜 → M) *ᵖ V))) t) :
    cov.covDerivAlong γ (c • σ) t = c • cov.covDerivAlong γ σ t := by
  unfold covDerivAlong
  rw [(cov.pullback γ).isCovariantDerivativeOnUniv.smul_const c hσ]
  rfl

/-- Negation commutes with covariant differentiation along a curve. -/
theorem covDerivAlong_neg
    (hσ : MDifferentiableAt 𝓘(𝕜) (𝓘(𝕜).prod 𝓘(𝕜, F))
      (fun u ↦ (⟨u, σ u⟩ : TotalSpace F ((γ : 𝕜 → M) *ᵖ V))) t) :
    cov.covDerivAlong γ (-σ) t = -cov.covDerivAlong γ σ t := by
  simpa only [neg_one_smul] using cov.covDerivAlong_const_smul γ (-1) hσ

/-- Subtraction commutes with covariant differentiation along a curve. -/
theorem covDerivAlong_sub
    (hσ : MDifferentiableAt 𝓘(𝕜) (𝓘(𝕜).prod 𝓘(𝕜, F))
      (fun u ↦ (⟨u, σ u⟩ : TotalSpace F ((γ : 𝕜 → M) *ᵖ V))) t)
    (hτ : MDifferentiableAt 𝓘(𝕜) (𝓘(𝕜).prod 𝓘(𝕜, F))
      (fun u ↦ (⟨u, τ u⟩ : TotalSpace F ((γ : 𝕜 → M) *ᵖ V))) t) :
    cov.covDerivAlong γ (σ - τ) t = cov.covDerivAlong γ σ t - cov.covDerivAlong γ τ t := by
  simpa only [sub_eq_add_neg, cov.covDerivAlong_neg γ hτ] using
    cov.covDerivAlong_add γ hσ (mdifferentiableAt_neg_section hτ)

/-- The Leibniz rule along a curve: a scalar coefficient contributes its ordinary derivative. -/
theorem covDerivAlong_smul {a : 𝕜 → 𝕜}
    (hσ : MDifferentiableAt 𝓘(𝕜) (𝓘(𝕜).prod 𝓘(𝕜, F))
      (fun u ↦ (⟨u, σ u⟩ : TotalSpace F ((γ : 𝕜 → M) *ᵖ V))) t)
    (ha : DifferentiableAt 𝕜 a t) :
    cov.covDerivAlong γ (a • σ) t =
      a t • cov.covDerivAlong γ σ t + deriv a t • σ t := by
  unfold covDerivAlong
  rw [(cov.pullback γ).isCovariantDerivativeOnUniv.leibniz hσ
    (mdifferentiableAt_iff_differentiableAt.mpr ha)]
  change a t • ((cov.pullback γ) σ t ((fromTangentSpace (𝕜 := 𝕜) t).symm 1)) +
    mvfderiv 𝓘(𝕜) a t ((fromTangentSpace (𝕜 := 𝕜) t).symm 1) • σ t = _
  rw [mvfderiv_eq_fderiv]
  rfl

/-- Covariant differentiation along a curve depends only on the germ of a differentiable section. -/
theorem covDerivAlong_congr_of_eventuallyEq
    (hσ : MDifferentiableAt 𝓘(𝕜) (𝓘(𝕜).prod 𝓘(𝕜, F))
      (fun u ↦ (⟨u, σ u⟩ : TotalSpace F ((γ : 𝕜 → M) *ᵖ V))) t)
    (hτ : MDifferentiableAt 𝓘(𝕜) (𝓘(𝕜).prod 𝓘(𝕜, F))
      (fun u ↦ (⟨u, τ u⟩ : TotalSpace F ((γ : 𝕜 → M) *ᵖ V))) t)
    (hστ : ∀ᶠ u in 𝓝 t, σ u = τ u) :
    cov.covDerivAlong γ σ t = cov.covDerivAlong γ τ t := by
  unfold covDerivAlong
  rw [(cov.pullback γ).isCovariantDerivativeOnUniv.congr_of_eventuallyEq hσ hτ
    Filter.univ_mem hστ]

/-- A section of `V` restricted to a curve is differentiated in the velocity direction. -/
theorem covDerivAlong_apply_section {σ : Π x : M, V x}
    (hσ : MDifferentiableAt I (I.prod 𝓘(𝕜, F)) (T% σ) (γ t)) :
    cov.covDerivAlong γ (fun u ↦ σ (γ u)) t =
      cov σ (γ t) (mfderiv 𝓘(𝕜) I γ t ((fromTangentSpace (𝕜 := 𝕜) t).symm 1)) := by
  unfold covDerivAlong
  rw [cov.pullback_apply_section γ hσ]
  rfl

end CovariantDerivative
