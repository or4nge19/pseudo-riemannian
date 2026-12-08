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

The geodesic vector field horizontally lifts each tangent vector at itself. Its integral curves
are the velocity lifts of their projections. The derivative of a velocity lift is the geodesic
field plus the vertical lift of intrinsic acceleration, so following the spray is equivalent
to zero acceleration. The local statement retains its neighbourhood quantifier. In the chart at
`v` the field reads `(v, -∇_v s_v)` (`snd_geodVF`), `s_v` the section through `v` constant in the
tangent frame at `π v`.

The definition `geodVF` follows `grunweg/mathlib4@c11addaed17c20ae3c31a5edccd169d1e0fbabdd`,
`Mathlib/Geometry/Manifold/VectorBundle/CovariantDerivative/Geodesics.lean` (PR #36036).
It uses the proved native `horizontalLift`. The projection, regularity and acceleration
identification are additions; geodesics use the existing zero-acceleration equation.
-/

public section

open Bundle Filter Set NormedSpace
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

/-- The **geodesic vector field** horizontally lifts each tangent vector at itself. -/
@[expose] noncomputable def geodVF (v : TangentBundle I M) : TangentSpace I.tangent v :=
  cov.horizontalLift v v.2

/-- The geodesic field is a second-order vector field: its tangent projection is the vector
at which it is evaluated. -/
@[simp] theorem mfderiv_proj_geodVF (v : TangentBundle I M) :
    mfderiv I.tangent I (π E (TangentSpace I : M → Type _)) v (cov.geodVF v) = v.2 :=
  cov.mfderiv_proj_horizontalLift v v.2

/-- **The geodesic field in the chart at `v`**: its fibre block is `-∇_v s_v`, with `s_v` the
section through `v` constant in the tangent frame at `π v`; its base block is `v`
(`mfderiv_proj_geodVF`). -/
theorem snd_geodVF (v : TangentBundle I M) :
    (cov.geodVF v).2 = -cov (fun y ↦ (trivializationAt E (TangentSpace I) v.proj).symmL ℝ y v.2)
      v.proj v.2 := by
  change -((trivializationAt E (TangentSpace I) v.proj).continuousLinearMapAt ℝ v.proj
      (cov (fun y ↦ (trivializationAt E (TangentSpace I) v.proj).symmL ℝ y
        (trivializationAt E (TangentSpace I) v.proj v).2) v.proj v.2)) = _
  rw [TangentBundle.trivializationAt_self_snd,
    TangentBundle.continuousLinearMapAt_trivializationAt_self]
  rfl

/-- An integral curve of the geodesic field is the actual velocity lift of its projection. -/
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

/-- **Acceleration is the vertical defect from the geodesic field** of the tangent to velocity. -/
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

/-- The second-order geodesic equation at a point is vanishing intrinsic acceleration. -/
theorem mfderiv_velocity_eq_geodVF_iff (γ : C^1⟮𝓘(ℝ), ℝ; I, M⟯) {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ) I.tangent (velocity I γ) t) :
    mfderiv 𝓘(ℝ) I.tangent (velocity I γ) t (1 : ℝ) = cov.geodVF (velocity I γ t) ↔
      cov.acceleration γ t = 0 := by
  rw [cov.mfderiv_velocity_eq_geodVF_add_verticalAt γ hγ, add_eq_left]
  exact (verticalAt_injective (IB := I) (velocity I γ t)).eq_iff' (map_zero _)

/-- **The geodesic germ condition is zero acceleration near the parameter.** The neighbourhood
quantifier cannot be replaced by vanishing acceleration just at the parameter. -/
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

/-- On an open parameter set, the velocity follows the spray exactly when acceleration
vanishes. No regularity of the connection is needed for this identification. -/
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

/-- Following the geodesic spray for all time is exactly zero acceleration for all time. -/
theorem isMIntegralCurve_velocity_iff (γ : C^1⟮𝓘(ℝ), ℝ; I, M⟯)
    (hγ : MDifferentiable 𝓘(ℝ) I.tangent (velocity I γ)) :
    IsMIntegralCurve (velocity I γ) cov.geodVF ↔ ∀ t, cov.acceleration γ t = 0 := by
  rw [isMIntegralCurve_iff_isMIntegralCurveOn,
    cov.isMIntegralCurveOn_velocity_iff γ isOpen_univ (fun t _ ↦ hγ t)]
  simp only [mem_univ, forall_const]

variable [T2Space M]

/-- The geodesic field inherits the connection's regularity. -/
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
