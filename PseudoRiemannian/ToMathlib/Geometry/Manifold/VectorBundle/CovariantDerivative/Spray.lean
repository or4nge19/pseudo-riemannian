/-
Copyright (c) 2025 Patrick Massot. All rights reserved.
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heather Macbeth, Patrick Massot, Michael Rothgang, Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LiftSmooth
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Acceleration
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.IntegralCurve.Basic
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.MDifferentiable
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# The geodesic spray on the tangent bundle

The geodesic vector field of a connection `∇` on `TM` is the vector field on `TM` whose value at
`v` is the horizontal lift of `v` at `v`. It is a second-order vector field: its tangent
projection at `v` is `v`, and its integral curves are the velocities of their projections. The
derivative of the velocity of a curve is the geodesic field plus the vertical lift of the
acceleration, so the velocity is an integral curve of the geodesic field near `t₀` exactly when
the acceleration vanishes near `t₀`. In the chart at `v` the field is `(v, -∇_v s)`, for the
section `s` through `v` constant in the tangent frame at `π v` (`CovariantDerivative.snd_geodVF`).

## Main definitions

* `CovariantDerivative.geodVF`: the geodesic vector field.

## Main statements

* `CovariantDerivative.velocity_proj_eventuallyEq`: an integral curve of the geodesic field is
  the velocity of its projection.
* `CovariantDerivative.mfderiv_velocity_eq_geodVF_add_verticalAt`: the derivative of the velocity
  is the geodesic field plus the vertical lift of the acceleration.
* `CovariantDerivative.isMIntegralCurveOn_velocity_iff`: on an open set, the velocity is an
  integral curve of the geodesic field exactly when the acceleration vanishes.
* `CovariantDerivative.contMDiff_geodVF`: the geodesic field of a `C^n` connection is `C^n`.
-/

public section

open Bundle Filter Set NormedSpace
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

/-- The *geodesic vector field* on `TM`: the horizontal lift of `v` at `v`. -/
@[expose] noncomputable def geodVF (v : TangentBundle I M) : TangentSpace I.tangent v :=
  cov.horizontalLift v v.2

/-- The geodesic field is a second-order vector field: its tangent projection is the vector
at which it is evaluated. -/
@[simp] theorem mfderiv_proj_geodVF (v : TangentBundle I M) :
    mfderiv I.tangent I (π E (TangentSpace I : M → Type _)) v (cov.geodVF v) = v.2 :=
  cov.mfderiv_proj_horizontalLift v v.2

/-- The geodesic field in the chart at `v`: its fibre component is `-∇_v s`, where `s` is the
section through `v` constant in the tangent frame at `π v`. -/
theorem snd_geodVF (v : TangentBundle I M) :
    (cov.geodVF v).2 = -cov (fun y ↦ (trivializationAt E (TangentSpace I) v.proj).symmL ℝ y v.2)
      v.proj v.2 := by
  change -((trivializationAt E (TangentSpace I) v.proj).continuousLinearMapAt ℝ v.proj
      (cov (fun y ↦ (trivializationAt E (TangentSpace I) v.proj).symmL ℝ y
        (trivializationAt E (TangentSpace I) v.proj v).2) v.proj v.2)) = _
  rw [TangentBundle.trivializationAt_self_snd,
    TangentBundle.continuousLinearMapAt_trivializationAt_self]
  rfl

/-- Near `t₀`, an integral curve of the geodesic field is the velocity of its projection. -/
theorem velocity_proj_eventuallyEq {c : ℝ → TangentBundle I M} {t₀ : ℝ}
    (hc : IsMIntegralCurveAt c cov.geodVF t₀) :
    velocity I (fun t ↦ (c t).proj) =ᶠ[𝓝 t₀] c := by
  filter_upwards [hc.mdifferentiableAt, hc.mfderiv] with t ht hct
  have h := congrArg
    (fun A : TangentSpace 𝓘(ℝ) t →L[ℝ] TangentSpace I (c t).proj ↦ A (1 : ℝ))
    (mfderiv_comp (I := 𝓘(ℝ)) (I' := I.tangent) (I'' := I) t
      (Bundle.hasMFDerivAt_proj (IB := I) (c t)).mdifferentiableAt ht)
  change mfderiv 𝓘(ℝ) I (fun u ↦ (c u).proj) t (1 : ℝ) =
    mfderiv I.tangent I (π E (TangentSpace I : M → Type _)) (c t)
      (mfderiv 𝓘(ℝ) I.tangent c t (1 : ℝ)) at h
  rw [hct, cov.mfderiv_proj_geodVF] at h
  exact (congrArg (TotalSpace.mk' E (c t).proj) h).trans (by rfl)

variable [FiniteDimensional ℝ E] [IsManifold I 2 M]

/-- The derivative of the velocity of a curve is the geodesic field plus the vertical lift of
the acceleration. -/
theorem mfderiv_velocity_eq_geodVF_add_verticalAt (γ : C^1⟮𝓘(ℝ), ℝ; I, M⟯) {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ) I.tangent (velocity I γ) t) :
    mfderiv 𝓘(ℝ) I.tangent (velocity I γ) t (1 : ℝ) =
      cov.geodVF (velocity I γ t) + verticalAt (IB := I) (velocity I γ t)
        (cov.acceleration γ t) := by
  let e := trivializationAt E (TangentSpace I : M → Type _) (γ t)
  have ht : γ t ∈ e.baseSet := mem_baseSet_trivializationAt E _ (γ t)
  have hread : (fun u ↦ e.continuousLinearMapAt ℝ (γ u) (velocity I γ u).2) =ᶠ[𝓝 t]
      (fun u ↦ (e (velocity I γ u)).2) := by
    filter_upwards [(γ.contMDiff.continuous.continuousAt).preimage_mem_nhds
      (e.open_baseSet.mem_nhds ht)] with u hu
    exact e.continuousLinearMapAt_apply_of_mem ℝ hu _
  let w : TangentSpace I (γ t) := (velocity I γ t).2
  have hΓ := localConnectionForm_symmL I e cov.isCovariantDerivativeOn ht
    (e (velocity I γ t)).2
  have hw : e.symmL ℝ (γ t) (e ⟨γ t, w⟩).2 = w :=
    (e.symmL_apply ht _).trans (e.symm_apply_apply_mk ht w)
  change localConnectionForm I e cov.isCovariantDerivativeOn (γ t)
    (e.symmL ℝ (γ t) (e ⟨γ t, w⟩).2) = _ at hΓ
  rw [hw] at hΓ
  have hd := Bundle.mfderiv_totalSpace hγ ((fromTangentSpace (𝕜 := ℝ) t).symm 1)
  refine hd.trans ?_
  apply Prod.ext
  · change (velocity I γ t).2 = (velocity I γ t).2 + 0
    exact (add_zero _).symm
  · change mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (fun u ↦ (e (velocity I γ u)).2) t (1 : ℝ) =
      -(e.continuousLinearMapAt ℝ (γ t)
        (cov (fun y ↦ e.symmL ℝ y (e (velocity I γ t)).2) (γ t) (velocity I γ t).2)) +
      e.continuousLinearMapAt ℝ (γ t) (cov.acceleration γ t)
    rw [mfderiv_eq_fderiv,
      cov.acceleration_eq_localConnectionForm_of_mdifferentiableAt_velocity γ e ht hγ,
      map_add, e.continuousLinearMapAt_symmL ht, hΓ, hread.deriv_eq]
    change deriv (fun u ↦ (e (velocity I γ u)).2) t = _
    abel

/-- The derivative of the velocity is the geodesic field at `t` exactly when the acceleration
vanishes at `t`. -/
theorem mfderiv_velocity_eq_geodVF_iff (γ : C^1⟮𝓘(ℝ), ℝ; I, M⟯) {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ) I.tangent (velocity I γ) t) :
    mfderiv 𝓘(ℝ) I.tangent (velocity I γ) t (1 : ℝ) = cov.geodVF (velocity I γ t) ↔
      cov.acceleration γ t = 0 := by
  rw [cov.mfderiv_velocity_eq_geodVF_add_verticalAt γ hγ, add_eq_left]
  exact (verticalAt_injective (IB := I) (velocity I γ t)).eq_iff' (map_zero _)

/-- The velocity is an integral curve of the geodesic field near `t₀` exactly when the
acceleration vanishes near `t₀`. -/
theorem isMIntegralCurveAt_velocity_iff (γ : C^1⟮𝓘(ℝ), ℝ; I, M⟯) {t₀ : ℝ}
    (hγ : ∀ᶠ t in 𝓝 t₀, MDifferentiableAt 𝓘(ℝ) I.tangent (velocity I γ) t) :
    IsMIntegralCurveAt (velocity I γ) cov.geodVF t₀ ↔ ∀ᶠ t in 𝓝 t₀, cov.acceleration γ t = 0 := by
  constructor
  · intro hg
    filter_upwards [hg.mfderiv, hγ] with t ht hdt
    exact (cov.mfderiv_velocity_eq_geodVF_iff γ hdt).mp ht
  · intro ha
    filter_upwards [ha, hγ] with t hat hdt
    have hd := hdt.hasMFDerivAt
    apply hd.congr_mfderiv
    apply ContinuousLinearMap.ext_ring
    change mfderiv 𝓘(ℝ) I.tangent (velocity I γ) t (1 : ℝ) =
      (1 : ℝ) • cov.geodVF (velocity I γ t)
    rw [one_smul]
    exact (cov.mfderiv_velocity_eq_geodVF_iff γ hdt).mpr hat

/-- On an open parameter set, the velocity is an integral curve of the geodesic field exactly
when the acceleration vanishes. -/
theorem isMIntegralCurveOn_velocity_iff (γ : C^1⟮𝓘(ℝ), ℝ; I, M⟯) {s : Set ℝ}
    (hs : IsOpen s) (hγ : ∀ t ∈ s, MDifferentiableAt 𝓘(ℝ) I.tangent (velocity I γ) t) :
    IsMIntegralCurveOn (velocity I γ) cov.geodVF s ↔ ∀ t ∈ s, cov.acceleration γ t = 0 := by
  rw [isMIntegralCurveOn_iff_isMIntegralCurveAt hs]
  constructor
  · intro h t ht
    have hreg : ∀ᶠ u in 𝓝 t, MDifferentiableAt 𝓘(ℝ) I.tangent (velocity I γ) u :=
      eventually_of_mem (hs.mem_nhds ht) fun u hu ↦ hγ u hu
    exact ((cov.isMIntegralCurveAt_velocity_iff γ hreg).mp (h t ht)).self_of_nhds
  · intro h t ht
    apply (cov.isMIntegralCurveAt_velocity_iff γ _).mpr
    · exact eventually_of_mem (hs.mem_nhds ht) fun u hu ↦ h u hu
    · exact eventually_of_mem (hs.mem_nhds ht) fun u hu ↦ hγ u hu

/-- The velocity is an integral curve of the geodesic field exactly when the acceleration
vanishes everywhere. -/
theorem isMIntegralCurve_velocity_iff (γ : C^1⟮𝓘(ℝ), ℝ; I, M⟯)
    (hγ : MDifferentiable 𝓘(ℝ) I.tangent (velocity I γ)) :
    IsMIntegralCurve (velocity I γ) cov.geodVF ↔ ∀ t, cov.acceleration γ t = 0 := by
  rw [isMIntegralCurve_iff_isMIntegralCurveOn,
    cov.isMIntegralCurveOn_velocity_iff γ isOpen_univ (fun t _ ↦ hγ t)]
  simp only [mem_univ, forall_const]

variable [T2Space M]

/-- For a `C^n` connection on a `C^{n+2}` manifold, `n + 1 ≤ ∞`, the geodesic field is `C^n`. -/
theorem contMDiff_geodVF {n : ℕ∞ω} [IsManifold I (n + 2) M]
    [ContMDiffCovariantDerivative cov n] (hn : n + 1 ≤ ∞) :
    ContMDiff I.tangent I.tangent.tangent n (T% cov.geodVF) := by
  have hle : n + 1 ≤ n + 2 := by gcongr; norm_num
  have : IsManifold I (n + 1) M := IsManifold.of_le hle
  have : IsManifold I ((n + 1) + 1) M := by
    simpa only [add_assoc, one_add_one_eq_two] using
      (inferInstance : IsManifold I (n + 2) M)
  have : ContMDiffVectorBundle (n + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  exact cov.contMDiff_horizontalLift hn contMDiff_id

end CovariantDerivative
