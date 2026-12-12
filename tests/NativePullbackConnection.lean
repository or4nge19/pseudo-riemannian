/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Pullback
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.Pullback

/-!
# A nontrivial connection pulled back along a quadratic map

The line connection `∇s = ds + s dx` pulls back along `f(t) = t²` to
`∇ᶠs = ds + 2t s dt`. In particular its value on the section `s(t) = t`, which does not
descend through the even map `f`, is `1 + 2t²`.
-/

public noncomputable section

open Bundle CovariantDerivative
open scoped Manifold ContDiff

namespace NativePullbackConnectionRegression

local notation "I" => 𝓘(ℝ)
local notation "V" => Bundle.Trivial ℝ ℝ

@[expose] def squareMap : C^1⟮I, ℝ; I, ℝ⟯ :=
  ⟨fun t ↦ t * t, contMDiff_iff_contDiff.mpr (contDiff_id.mul contDiff_id)⟩

@[expose] def lineConnection : CovariantDerivative I ℝ V :=
  (trivial I ℝ ℝ).addOneForm (fun _ ↦ ContinuousLinearMap.mul ℝ ℝ)

theorem lineConnection_apply (σ : ℝ → ℝ) (x v : ℝ) :
    lineConnection σ x v = fderiv ℝ σ x v + σ x * v := by
  change mvfderiv I σ x v + σ x * v = _
  rw [mvfderiv_eq_fderiv]
  rfl

theorem flat_line (σ : ℝ → ℝ) (x : ℝ) :
    (trivializationAt ℝ V x).flatCovariantDerivative I σ x = mvfderiv I σ x := by
  simp only [Trivialization.flatCovariantDerivative, Trivial.fiberBundle_trivializationAt',
    Trivial.symmL_trivialization, Trivial.continuousLinearMapAt_trivialization,
    ContinuousLinearMap.id_apply]
  exact ContinuousLinearMap.id_comp _

theorem local_form_line (x w v : ℝ) :
    localConnectionForm I (trivializationAt ℝ V x)
      lineConnection.isCovariantDerivativeOn x w v = w * v := by
  have hσ : MDifferentiableAt I ((I).prod 𝓘(ℝ))
      (fun y ↦ (⟨y, w⟩ : TotalSpace ℝ V)) x :=
    (mdifferentiableAt_section I _).mpr mdifferentiableAt_const
  rw [localConnectionForm_apply _ _ (FiberBundle.mem_baseSet_trivializationAt ℝ V x) hσ]
  change lineConnection (fun _ ↦ w) x v -
    (trivializationAt ℝ V x).flatCovariantDerivative I (fun _ ↦ w) x v = w * v
  rw [lineConnection_apply, flat_line]
  change fderiv ℝ (fun _ : ℝ ↦ w) x v + w * v -
    mvfderiv I (fun _ : ℝ ↦ w) x v = w * v
  simp
  rfl

-- A section of the pullback need not be the composition of a section with the base map.
theorem along_identity_differentiable (t : ℝ) : MDifferentiableAt I ((I).prod 𝓘(ℝ))
    (fun y ↦ (⟨y, y⟩ : TotalSpace ℝ ((squareMap : ℝ → ℝ) *ᵖ V))) t := by
  apply (mdifferentiableAt_section_pullback_iff («I» := I) (I' := I) (F := ℝ) («V» := V)
    (f := squareMap) (σ := fun y ↦ y)
    (squareMap.contMDiff t |>.mdifferentiableAt one_ne_zero)).mpr
  apply (mdifferentiableAt_totalSpace I _).mpr
  exact ⟨squareMap.contMDiff t |>.mdifferentiableAt one_ne_zero, mdifferentiableAt_id⟩

theorem flat_pullback_line (σ : ℝ → ℝ) (t : ℝ) :
    (show ℝ →L[ℝ] ℝ from
      (trivializationAt ℝ ((squareMap : ℝ → ℝ) *ᵖ V) t).flatCovariantDerivative I σ t) =
      mvfderiv I σ t := by
  have hread : (fun y ↦ (trivializationAt ℝ ((squareMap : ℝ → ℝ) *ᵖ V) t).continuousLinearMapAt
      ℝ y (σ y)) = σ := by
    funext y
    exact (Bundle.Pullback.continuousLinearMapAt_trivializationAt squareMap t y
      (show ((squareMap : ℝ → ℝ) *ᵖ V) y from σ y)).trans (by
        simp only [Trivial.fiberBundle_trivializationAt',
          Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply])
  ext
  change (trivializationAt ℝ ((squareMap : ℝ → ℝ) *ᵖ V) t).symmL ℝ t
    (mvfderiv I (fun y ↦ (trivializationAt ℝ ((squareMap : ℝ → ℝ) *ᵖ V) t).continuousLinearMapAt
      ℝ y (σ y)) t (1 : ℝ)) = mvfderiv I σ t (1 : ℝ)
  rw [Bundle.Pullback.symmL_trivializationAt]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.symmL_trivialization,
    ContinuousLinearMap.id_apply]
  rw [hread]

theorem square_deriv (t v : ℝ) : mfderiv I I squareMap t v = 2 * t * v := by
  rw [mfderiv_eq_fderiv]
  have hd : fderiv ℝ (fun y : ℝ ↦ y * y) t =
      t • ContinuousLinearMap.id ℝ ℝ + t • ContinuousLinearMap.id ℝ ℝ :=
    ((hasFDerivAt_id t).mul (hasFDerivAt_id t)).fderiv
  change fderiv ℝ (fun y : ℝ ↦ y * y) t v = _
  rw [hd]
  simp
  ring

theorem pullback_line_apply (σ : ℝ → ℝ) (t v : ℝ) :
    (show ℝ from (lineConnection.pullback squareMap) (fun y ↦ σ y) t v) =
      fderiv ℝ σ t v + 2 * t * σ t * v := by
  have hflat := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L v) (flat_pullback_line σ t)
  rw [mvfderiv_eq_fderiv] at hflat
  calc
    _ = (show ℝ from (trivializationAt ℝ ((squareMap : ℝ → ℝ) *ᵖ V) t).flatCovariantDerivative
        I σ t v) +
      localConnectionForm I (trivializationAt ℝ V (squareMap t))
        lineConnection.isCovariantDerivativeOn (squareMap t) (σ t)
          (mfderiv I I squareMap t v) := rfl
    _ = fderiv ℝ σ t v + σ t * (2 * t * v) := by
      exact congrArg₂ (fun a b : ℝ ↦ a + b) hflat
        ((local_form_line (squareMap t) (σ t) (mfderiv I I squareMap t v)).trans
          (congrArg (fun z : ℝ ↦ σ t * z) (square_deriv t v)))
    _ = _ := by ring

example (t : ℝ) :
    (show ℝ from (lineConnection.pullback squareMap) (fun y ↦ y) t (1 : ℝ)) =
    1 + 2 * t * t := by
  rw [pullback_line_apply]
  simp

example : ¬ ∃ σ : ℝ → ℝ, ∀ t, σ (squareMap t) = t := by
  rintro ⟨σ, hσ⟩
  have hp := hσ 1
  have hn := hσ (-1)
  norm_num [squareMap] at hp hn
  linarith

example (t : ℝ) :
    (show ℝ from lineConnection.covDerivAlong squareMap (fun y ↦ y) t) =
      1 + 2 * t ^ 2 := by
  simp only [covDerivAlong_eq_pullback]
  change (show ℝ from (lineConnection.pullback squareMap) (fun y ↦ y) t (1 : ℝ)) = _
  rw [pullback_line_apply]
  simp
  ring

example (t : ℝ) :
    (show ℝ from lineConnection.covDerivAlong squareMap (fun y ↦ squareMap y) t) =
      2 * t + 2 * t ^ 3 := by
  have hσ : MDifferentiableAt I ((I).prod I)
      (fun x ↦ (⟨x, x⟩ : TotalSpace ℝ V)) (squareMap t) :=
    (mdifferentiableAt_section I _).mpr mdifferentiableAt_id
  have h := lineConnection.covDerivAlong_apply_section squareMap (σ := fun x ↦ x) hσ
    ((squareMap.contMDiff t).mdifferentiableAt one_ne_zero)
  change (show ℝ from lineConnection.covDerivAlong squareMap (fun y ↦ squareMap y) t) =
    lineConnection (fun x ↦ x) (squareMap t) (mfderiv I I squareMap t (1 : ℝ)) at h
  calc
    _ = lineConnection (fun x ↦ x) (squareMap t)
        (mfderiv I I squareMap t (1 : ℝ)) := h
    _ = lineConnection (fun x ↦ x) (squareMap t) (2 * t * 1) :=
      congrArg (fun v : ℝ ↦ lineConnection (fun x ↦ x) (squareMap t) v) (square_deriv t 1)
    _ = fderiv ℝ (fun x : ℝ ↦ x) (squareMap t) (2 * t * 1) +
        squareMap t * (2 * t * 1) := lineConnection_apply _ _ _
    _ = 2 * t + 2 * t ^ 3 := by
      simp [squareMap]
      ring

example (a : ℝ → ℝ) (t : ℝ) (ha : DifferentiableAt ℝ a t) :
    lineConnection.covDerivAlong squareMap
        (a • (fun y ↦ (show ((squareMap : ℝ → ℝ) *ᵖ V) y from y))) t =
      a t • lineConnection.covDerivAlong squareMap (fun y ↦ y) t +
        deriv a t • (show ((squareMap : ℝ → ℝ) *ᵖ V) t from t) :=
  lineConnection.covDerivAlong_smul squareMap ((mdifferentiableAt_section_pullback_iff
    ((squareMap.contMDiff t).mdifferentiableAt one_ne_zero)).mp
      (along_identity_differentiable t)) ha

section ArbitraryModels

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {B : M' → Type*} [TopologicalSpace (TotalSpace F B)]
  [∀ x, AddCommGroup (B x)] [∀ x, Module 𝕜 (B x)] [∀ x, TopologicalSpace (B x)]
  [∀ x, IsTopologicalAddGroup (B x)] [∀ x, ContinuousSMul 𝕜 (B x)]
  [FiberBundle F B] [VectorBundle 𝕜 F B] [ContMDiffVectorBundle 1 F B J']

-- Neither model space is assumed finite dimensional or complete.
example (cov : CovariantDerivative J' F B) (f : C^1⟮J, M; J', M'⟯) :
    CovariantDerivative J F ((f : M → M') *ᵖ B) := cov.pullback f

end ArbitraryModels

end NativePullbackConnectionRegression
