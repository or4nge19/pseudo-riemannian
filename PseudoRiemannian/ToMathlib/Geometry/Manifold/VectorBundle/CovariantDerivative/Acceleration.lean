/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.IntegralCurve.Basic
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Reparametrization
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Smooth

/-!
# Acceleration of a curve

Given a covariant derivative on the tangent bundle of `M`, the acceleration of a `C¹` curve
`γ : 𝕜 → M` is the covariant derivative of its velocity along `γ`. Under a change of parameter
`φ` it scales by `(φ')²` and gains `φ''` times the velocity, also where `φ'` vanishes. In a local
trivialization of `TM` it is the derivative of the velocity's coordinates plus the local
connection form applied twice to the velocity: the second-order geodesic equation.

## Main definitions

* `CovariantDerivative.acceleration`: the covariant derivative of the velocity along a curve.

## Main statements

* `CovariantDerivative.acceleration_comp`: the reparametrization law.
* `CovariantDerivative.acceleration_eq_localConnectionForm`: the acceleration in a local
  trivialization.
* `CovariantDerivative.contMDiff_acceleration`: over `ℝ`, a `C^{n+2}` curve has a `C^n`
  acceleration when the connection is `C^n`, `n + 1 ≤ ∞`.

## Implementation notes

A curve is a `C¹` map defined on all of `𝕜` (a `ContMDiffMap`); a curve on an interval has to be
extended to the whole line before these results apply.
-/

public noncomputable section

open Bundle NormedSpace
open scoped Manifold ContDiff

section General

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

namespace CovariantDerivative

/-- The *acceleration* of a curve: the covariant derivative of its velocity along the curve. -/
@[expose] def acceleration (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (γ : C^1⟮𝓘(𝕜), 𝕜; I, M⟯) (t : 𝕜) : TangentSpace I (γ t) :=
  cov.covDerivAlong γ (fun u ↦ (velocity I γ u).2) t

/-- Reparametrization law: under `γ ∘ φ` the acceleration scales by `(φ')²`, and the second
derivative of `φ` contributes in the velocity direction. -/
theorem acceleration_comp (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (γ : C^1⟮𝓘(𝕜), 𝕜; I, M⟯) (φ : C^1⟮𝓘(𝕜), 𝕜; 𝓘(𝕜), 𝕜⟯) {t : 𝕜}
    (hγ : ContMDiffAt 𝓘(𝕜) I 2 γ (φ t)) (hφ : DifferentiableAt 𝕜 (deriv φ) t) :
    cov.acceleration (γ.comp φ) t =
      (deriv φ t) ^ 2 • cov.acceleration γ (φ t) +
        deriv (deriv φ) t •
          (show TangentSpace I (γ (φ t)) from (velocity I γ (φ t)).2) := by
  have hv := (hγ.velocity (m := 1) (by norm_num)).mdifferentiableAt one_ne_zero
  have hφt := (φ.contMDiff t).mdifferentiableAt one_ne_zero
  have hτ : MDifferentiableAt 𝓘(𝕜) (𝓘(𝕜).prod 𝓘(𝕜, E))
      (fun u ↦ (⟨u, (velocity I γ (φ u)).2⟩ :
        TotalSpace E ((γ.comp φ : 𝕜 → M) *ᵖ (TangentSpace I : M → Type _)))) t :=
    (mdifferentiableAt_section_pullback_iff
      ((γ.comp φ).contMDiff t |>.mdifferentiableAt one_ne_zero)).mpr (hv.comp t hφt)
  have hvel : (fun u ↦ (velocity I (γ.comp φ) u).2) =
      fun u ↦ deriv φ u • (velocity I γ (φ u)).2 := by
    funext u
    exact velocity_comp ((γ.contMDiff (φ u)).mdifferentiableAt one_ne_zero)
      (mdifferentiableAt_iff_differentiableAt.mp
        ((φ.contMDiff u).mdifferentiableAt one_ne_zero))
  change cov.covDerivAlong (γ.comp φ) (fun u ↦ (velocity I (γ.comp φ) u).2) t = _
  rw [hvel]
  let τ : Π u, ((γ.comp φ : 𝕜 → M) *ᵖ (TangentSpace I : M → Type _)) u :=
    fun u ↦ (velocity I γ (φ u)).2
  change cov.covDerivAlong (γ.comp φ) ((deriv φ) • τ) t = _
  rw [cov.covDerivAlong_smul (γ.comp φ) (σ := τ) hτ hφ]
  dsimp only [τ]
  rw [cov.covDerivAlong_comp γ φ
      ((hγ.velocity_pullback (m := 1) (by norm_num)).mdifferentiableAt one_ne_zero)]
  let w : TangentSpace I (γ (φ t)) := (velocity I γ (φ t)).2
  change deriv φ t • deriv φ t • cov.acceleration γ (φ t) + deriv (deriv φ) t • w =
    (deriv φ t) ^ 2 • cov.acceleration γ (φ t) + deriv (deriv φ) t • w
  rw [smul_smul, pow_two]

/-- The acceleration in a local trivialization `e` of the tangent bundle, for a curve whose
velocity is differentiable at `t`. -/
theorem acceleration_eq_localConnectionForm_of_mdifferentiableAt_velocity
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (γ : C^1⟮𝓘(𝕜), 𝕜; I, M⟯)
    (e : Trivialization E (π E (TangentSpace I : M → Type _))) [MemTrivializationAtlas e]
    {t : 𝕜} (ht : γ t ∈ e.baseSet) (hγ : MDifferentiableAt 𝓘(𝕜) I.tangent (velocity I γ) t) :
    cov.acceleration γ t = e.symmL 𝕜 (γ t)
        (deriv (fun u ↦ e.continuousLinearMapAt 𝕜 (γ u) (velocity I γ u).2) t) +
      localConnectionForm I e cov.isCovariantDerivativeOn (γ t)
        (velocity I γ t).2 (velocity I γ t).2 := by
  have hv := (mdifferentiableAt_section_pullback_iff
    ((γ.contMDiff t).mdifferentiableAt one_ne_zero)).mpr hγ
  have h := congrArg
    (fun A : TangentSpace 𝓘(𝕜) t →L[𝕜] ((γ : 𝕜 → M) *ᵖ (TangentSpace I : M → Type _)) t ↦
      A ((fromTangentSpace (𝕜 := 𝕜) t).symm 1))
    (cov.pullback_eq_flat_add_localConnectionForm γ e ht hv)
  change cov.acceleration γ t = _ at h
  refine h.trans ?_
  change (show TangentSpace I (γ t) from
    (e.pullback γ).flatCovariantDerivative 𝓘(𝕜) (fun u ↦ (velocity I γ u).2) t
      ((fromTangentSpace (𝕜 := 𝕜) t).symm 1)) +
    localConnectionForm I e cov.isCovariantDerivativeOn (γ t)
      (velocity I γ t).2 (velocity I γ t).2 = _
  congr 1
  change (e.pullback γ).symmL 𝕜 t
    (mvfderiv 𝓘(𝕜) (fun u ↦ (e.pullback γ).continuousLinearMapAt 𝕜 u
      (velocity I γ u).2) t ((fromTangentSpace (𝕜 := 𝕜) t).symm 1)) = _
  rw [Trivialization.pullback_symmL, mvfderiv_eq_fderiv]
  rfl

/-- The acceleration in a local trivialization `e` of the tangent bundle, for a curve that is
`C²` at `t`. -/
theorem acceleration_eq_localConnectionForm
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (γ : C^1⟮𝓘(𝕜), 𝕜; I, M⟯)
    (e : Trivialization E (π E (TangentSpace I : M → Type _))) [MemTrivializationAtlas e]
    {t : 𝕜} (ht : γ t ∈ e.baseSet) (hγ : ContMDiffAt 𝓘(𝕜) I 2 γ t) :
    cov.acceleration γ t = e.symmL 𝕜 (γ t)
        (deriv (fun u ↦ e.continuousLinearMapAt 𝕜 (γ u) (velocity I γ u).2) t) +
      localConnectionForm I e cov.isCovariantDerivativeOn (γ t)
        (velocity I γ t).2 (velocity I γ t).2 :=
  cov.acceleration_eq_localConnectionForm_of_mdifferentiableAt_velocity γ e ht
    ((hγ.velocity (m := 1) (by norm_num)).mdifferentiableAt one_ne_zero)

end CovariantDerivative

end General

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I 2 M] {n : ℕ∞ω} [IsManifold I (n + 2) M]

namespace CovariantDerivative

/-- A `C^{n+2}` curve has a `C^n` acceleration for a `C^n` connection, `n + 1 ≤ ∞`. -/
theorem contMDiff_acceleration (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov n] (γ : C^1⟮𝓘(ℝ), ℝ; I, M⟯)
    (hγ : ContMDiff 𝓘(ℝ) I (n + 2) γ) (hn : n + 1 ≤ ∞) :
    ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, E)) n
      (fun t ↦ (⟨t, cov.acceleration γ t⟩ :
        TotalSpace E ((γ : ℝ → M) *ᵖ (TangentSpace I : M → Type _)))) := by
  have hle : n + 1 ≤ n + 2 := by gcongr; norm_num
  have : IsManifold I (n + 1) M := IsManifold.of_le hle
  have : IsManifold I ((n + 1) + 1) M := by
    simpa only [add_assoc, one_add_one_eq_two] using
      (inferInstance : IsManifold I (n + 2) M)
  have : ContMDiffVectorBundle (n + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  exact cov.contMDiff_covDerivAlong γ (hγ.of_le hle) hn
    (fun t ↦ (hγ t).velocity_pullback (m := n + 1) (by
      simpa only [add_assoc, one_add_one_eq_two] using (le_rfl : n + 2 ≤ n + 2)))

end CovariantDerivative

end Real
