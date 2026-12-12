/-
Copyright (c) 2025 Patrick Massot. All rights reserved.
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heather Macbeth, Patrick Massot, Michael Rothgang, Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.Pullback
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.MFDeriv.Opens

/-!
# Velocity of manifold curves

The velocity of a curve `γ : 𝕜 → M`, over any nontrivially normed field, is its tangent map
applied to the unit tangent vector of the parameter. It obeys the chain rule on both sides: a
change of parameter multiplies it by the scalar derivative, and a map `φ` carries the velocity of
`γ` to that of `φ ∘ γ`. Its regularity loses one derivative, also as a section of the pullback
tangent bundle. Along an integral curve of a vector field the velocity germ is the field.

The velocity within a parameter set `s` uses the derivative within `s`, so closed and half-open
intervals, and curves into manifolds with corners, have one-sided velocities at their ends. On a
neighbourhood of `t` it is the velocity. Along an integral curve on `s` it is the field, at every
point where `s` is a set of unique differentiability.

A piecewise `C^n` curve on `[a, b]` is continuous there and `C^n` on the closed pieces cut out by a
finite set of breaks.

## Main definitions

* `velocity I γ t`: the tangent lift of `γ` at `t`, with the derivative as fibre component. Over
  `ℝ` it is the `velocity` of Mathlib PR #36036.
* `velocityWithin I γ s t`: the same with the derivative within `s`; it is more general than
  #36036's `velocity` by its parameter set (one-sided velocities, corners).
* `IsPiecewiseContMDiffOn I n γ a b`: `γ` is piecewise `C^n` on `[a, b]` (O'Neill's piecewise
  smooth curve segments, at regularity `n`).

## Main statements

* `velocity_model_space`: in a model vector space the velocity is the ordinary derivative.
* `velocity_comp`, `velocity_comp_left`: the chain rule for a change of parameter and for a map.
* `ContMDiffAt.velocity`, `ContMDiff.velocity`, `ContMDiffAt.velocity_pullback`: the velocity of
  a `C^(m+1)` curve is `C^m`.
* `TopologicalSpace.Opens.tangentSpaceCastModel_velocity`: in an open subset of a real normed
  space the velocity is the ordinary derivative, read in the chart frame.
* `IsMIntegralCurveAt.velocity_eventuallyEq`: the velocity germ of an integral curve is the field
  along the curve.
* `velocityWithin_univ`, `velocityWithin_of_mem_nhds`: the velocity within `univ`, or within a
  neighbourhood, is the velocity.
* `velocityWithin_comp_left`, `velocityWithin_comp`: the chain rule within a parameter set, for a
  map and for a change of parameter.
* `IsMIntegralCurveOn.velocityWithin_eq`: the velocity within `s` of an integral curve on `s` is
  the field.

## References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press
  (1983), Definition 1.17 (velocity) and the piecewise smooth curve segments of Chapter 5.
-/

public section

open Bundle NormedSpace Filter
open scoped Manifold ContDiff Topology

section Velocity

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The tangent lift of a curve, with its manifold derivative as fibre component. -/
@[expose] noncomputable def velocity (I : ModelWithCorners 𝕜 E H)
    (γ : 𝕜 → M) (t : 𝕜) : TangentBundle I M :=
  ⟨γ t, mfderiv 𝓘(𝕜) I γ t ((fromTangentSpace (𝕜 := 𝕜) t).symm 1)⟩

@[simp] theorem proj_velocity (γ : 𝕜 → M) (t : 𝕜) : (velocity I γ t).proj = γ t := rfl

/-- In a model vector space, velocity is the ordinary one-variable derivative. -/
theorem velocity_model_space (γ : 𝕜 → E) (t : 𝕜) :
    velocity 𝓘(𝕜, E) γ t = ⟨γ t, (fromTangentSpace (𝕜 := 𝕜) (γ t)).symm (deriv γ t)⟩ := by
  unfold velocity
  rw [mfderiv_eq_fderiv]
  rfl

/-- Parameter changes multiply velocity by their scalar derivative, including at zero speed. -/
theorem velocity_comp {γ : 𝕜 → M} {φ : 𝕜 → 𝕜} {t : 𝕜}
    (hγ : MDifferentiableAt 𝓘(𝕜) I γ (φ t)) (hφ : DifferentiableAt 𝕜 φ t) :
    (velocity I (γ ∘ φ) t).2 = deriv φ t • (velocity I γ (φ t)).2 := by
  have hs : mfderiv 𝓘(𝕜) 𝓘(𝕜) φ t ((fromTangentSpace (𝕜 := 𝕜) t).symm 1) =
      deriv φ t • (fromTangentSpace (𝕜 := 𝕜) (φ t)).symm 1 := by
    rw [mfderiv_eq_fderiv]
    change fderiv 𝕜 φ t 1 = deriv φ t * 1
    rw [mul_one]
    rfl
  change mfderiv 𝓘(𝕜) I (γ ∘ φ) t ((fromTangentSpace (𝕜 := 𝕜) t).symm 1) =
    deriv φ t • mfderiv 𝓘(𝕜) I γ (φ t) ((fromTangentSpace (𝕜 := 𝕜) (φ t)).symm 1)
  rw [mfderiv_comp t hγ (mdifferentiableAt_iff_differentiableAt.mpr hφ),
    ContinuousLinearMap.comp_apply, hs, map_smul]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] in
/-- The chain rule for velocities: the velocity of `φ ∘ γ` is the image of that of `γ` under
`dφ`. -/
theorem velocity_comp_left {φ : M → M'} {γ : 𝕜 → M} {t : 𝕜}
    (hφ : MDifferentiableAt I I' φ (γ t)) (hγ : MDifferentiableAt 𝓘(𝕜) I γ t) :
    (velocity I' (φ ∘ γ) t).2 = mfderiv I I' φ (γ t) (velocity I γ t).2 := by
  change mfderiv 𝓘(𝕜) I' (φ ∘ γ) t _ = mfderiv I I' φ (γ t) (mfderiv 𝓘(𝕜) I γ t _)
  rw [mfderiv_comp t hφ hγ]
  rfl

variable (I) in
/-- The tangent lift of a curve within a parameter set `s`, with the derivative within `s` as fibre
component. -/
@[expose] noncomputable def velocityWithin (γ : 𝕜 → M) (s : Set 𝕜) (t : 𝕜) : TangentBundle I M :=
  ⟨γ t, mfderivWithin 𝓘(𝕜) I γ s t ((fromTangentSpace (𝕜 := 𝕜) t).symm 1)⟩

@[simp] theorem proj_velocityWithin (γ : 𝕜 → M) (s : Set 𝕜) (t : 𝕜) :
    (velocityWithin I γ s t).proj = γ t := rfl

/-- The velocity within `univ` is the velocity. -/
@[simp] theorem velocityWithin_univ (γ : 𝕜 → M) : velocityWithin I γ Set.univ = velocity I γ := by
  funext t
  simp only [velocityWithin, velocity, mfderivWithin_univ]

/-- Within a neighbourhood of `t`, the velocity within the set is the velocity. -/
theorem velocityWithin_of_mem_nhds {γ : 𝕜 → M} {s : Set 𝕜} {t : 𝕜} (hs : s ∈ 𝓝 t) :
    velocityWithin I γ s t = velocity I γ t := by
  simp only [velocityWithin, velocity, mfderivWithin_of_mem_nhds hs]

/-- At a point where `s` is a set of unique differentiability, the velocity within `s` of a curve
differentiable there is its velocity. -/
theorem MDifferentiableAt.velocityWithin_eq {γ : 𝕜 → M} {s : Set 𝕜} {t : 𝕜}
    (hγ : MDifferentiableAt 𝓘(𝕜) I γ t) (hs : UniqueDiffWithinAt 𝕜 s t) :
    velocityWithin I γ s t = velocity I γ t := by
  simp only [velocityWithin, velocity,
    mfderivWithin_eq_mfderiv (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr hs) hγ]

/-- Shrinking the parameter set to a set of unique differentiability does not change the velocity
within it. -/
theorem velocityWithin_subset {γ : 𝕜 → M} {s s' : Set 𝕜} {t : 𝕜} (hss' : s ⊆ s')
    (hs : UniqueDiffWithinAt 𝕜 s t) (hγ : MDifferentiableWithinAt 𝓘(𝕜) I γ s' t) :
    velocityWithin I γ s t = velocityWithin I γ s' t := by
  simp only [velocityWithin,
    mfderivWithin_subset hss' (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr hs) hγ]

/-- In a model vector space, the velocity within `s` is the derivative within `s`. -/
theorem velocityWithin_model_space (γ : 𝕜 → E) (s : Set 𝕜) (t : 𝕜) :
    velocityWithin 𝓘(𝕜, E) γ s t =
      ⟨γ t, (fromTangentSpace (𝕜 := 𝕜) (γ t)).symm (derivWithin γ s t)⟩ := by
  unfold velocityWithin
  rw [mfderivWithin_eq_fderivWithin]
  rfl

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] in
/-- The chain rule within a parameter set of unique differentiability: the velocity within `s` of
`φ ∘ γ` is the image of that of `γ` under `dφ`. -/
theorem velocityWithin_comp_left {φ : M → M'} {γ : 𝕜 → M} {s : Set 𝕜} {t : 𝕜}
    (hφ : MDifferentiableAt I I' φ (γ t)) (hγ : MDifferentiableWithinAt 𝓘(𝕜) I γ s t)
    (hs : UniqueDiffWithinAt 𝕜 s t) :
    (velocityWithin I' (φ ∘ γ) s t).2 = mfderiv I I' φ (γ t) (velocityWithin I γ s t).2 := by
  simp only [velocityWithin, mfderiv_comp_mfderivWithin t hφ hγ
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr hs), ContinuousLinearMap.comp_apply]

/-- The velocity within `s` depends only on the germ of the curve within `s` and its value at the
point. -/
theorem Filter.EventuallyEq.velocityWithin_eq {γ₁ γ : 𝕜 → M} {s : Set 𝕜} {t : 𝕜}
    (hL : γ₁ =ᶠ[𝓝[s] t] γ) (ht : γ₁ t = γ t) :
    velocityWithin I γ₁ s t = velocityWithin I γ s t := by
  refine TotalSpace.ext ht ?_
  simp only [velocityWithin]
  rw [hL.mfderivWithin_eq ht]
  rfl

theorem Filter.EventuallyEq.velocityWithin_eq_of_mem {γ₁ γ : 𝕜 → M} {s : Set 𝕜} {t : 𝕜}
    (hL : γ₁ =ᶠ[𝓝[s] t] γ) (ht : t ∈ s) : velocityWithin I γ₁ s t = velocityWithin I γ s t :=
  hL.velocityWithin_eq (mem_of_mem_nhdsWithin ht hL :)

/-- The velocity within `s` depends only on the curve on `s` and its value at the point. -/
theorem velocityWithin_congr {γ₁ γ : 𝕜 → M} {s : Set 𝕜} {t : 𝕜} (hL : ∀ u ∈ s, γ₁ u = γ u)
    (ht : γ₁ t = γ t) : velocityWithin I γ₁ s t = velocityWithin I γ s t :=
  (Filter.eventuallyEq_of_mem self_mem_nhdsWithin hL).velocityWithin_eq ht

/-- The velocity within `s` at a point of `s` depends only on the curve on `s`. -/
theorem velocityWithin_congr_of_mem {γ₁ γ : 𝕜 → M} {s : Set 𝕜} {t : 𝕜}
    (hL : ∀ u ∈ s, γ₁ u = γ u) (ht : t ∈ s) : velocityWithin I γ₁ s t = velocityWithin I γ s t :=
  velocityWithin_congr hL (hL t ht)

/-- Intersecting the parameter set with a neighbourhood of `t` does not change the velocity within
it. -/
theorem velocityWithin_inter {γ : 𝕜 → M} {s u : Set 𝕜} {t : 𝕜} (hu : u ∈ 𝓝 t) :
    velocityWithin I γ (s ∩ u) t = velocityWithin I γ s t := by
  simp only [velocityWithin, mfderivWithin_inter hu]

/-- Parameter sets that agree near `t` give the same velocity at `t`. -/
theorem velocityWithin_congr_set {γ : 𝕜 → M} {s u : Set 𝕜} {t : 𝕜} (h : s =ᶠ[𝓝 t] u) :
    velocityWithin I γ s t = velocityWithin I γ u t := by
  simp only [velocityWithin, mfderivWithin_congr_set h]

/-- A constant curve has zero velocity within every parameter set. -/
@[simp] theorem velocityWithin_const (x : M) (s : Set 𝕜) (t : 𝕜) :
    velocityWithin I (fun _ : 𝕜 ↦ x) s t = ⟨x, 0⟩ := by
  simp only [velocityWithin, mfderivWithin_const, zero_apply]

/-- At a parameter where the curve is not differentiable within `s`, its velocity within `s` is
zero. -/
theorem velocityWithin_of_not_mdifferentiableWithinAt {γ : 𝕜 → M} {s : Set 𝕜} {t : 𝕜}
    (h : ¬MDifferentiableWithinAt 𝓘(𝕜) I γ s t) : velocityWithin I γ s t = ⟨γ t, 0⟩ := by
  simp only [velocityWithin, mfderivWithin_zero_of_not_mdifferentiableWithinAt h, zero_apply]

/-- **Reparametrization within parameter sets**: for `φ` mapping `s` into `u`, the velocity within
`s` of `γ ∘ φ` is the derivative within `s` of `φ` times the velocity within `u` of `γ`, at every
parameter where `s` is a set of unique differentiability. -/
theorem velocityWithin_comp {γ : 𝕜 → M} {φ : 𝕜 → 𝕜} {s u : Set 𝕜} {t : 𝕜}
    (hγ : MDifferentiableWithinAt 𝓘(𝕜) I γ u (φ t)) (hφ : DifferentiableWithinAt 𝕜 φ s t)
    (hsu : Set.MapsTo φ s u) (hs : UniqueDiffWithinAt 𝕜 s t) :
    (velocityWithin I (γ ∘ φ) s t).2 = derivWithin φ s t • (velocityWithin I γ u (φ t)).2 := by
  have hφ' : mfderivWithin 𝓘(𝕜) 𝓘(𝕜) φ s t ((fromTangentSpace (𝕜 := 𝕜) t).symm 1) =
      derivWithin φ s t • (fromTangentSpace (𝕜 := 𝕜) (φ t)).symm 1 := by
    rw [mfderivWithin_eq_fderivWithin]
    exact (mul_one (derivWithin φ s t)).symm
  simp only [velocityWithin, mfderivWithin_comp t hγ
    (mdifferentiableWithinAt_iff_differentiableWithinAt.mpr hφ) hsu.subset_preimage
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr hs), ContinuousLinearMap.comp_apply, hφ',
    map_smul]
  rfl

variable [IsManifold I 1 M]

/-- Velocity loses one derivative, locally and at every regularity degree. -/
theorem ContMDiffAt.velocity {γ : 𝕜 → M} {t : 𝕜} {m n : ℕ∞ω}
    (hγ : ContMDiffAt 𝓘(𝕜) I n γ t) (hmn : m + 1 ≤ n) :
    ContMDiffAt 𝓘(𝕜) I.tangent m (_root_.velocity I γ) t := by
  have hunit : ContMDiffAt 𝓘(𝕜) (𝓘(𝕜).tangent) m
      (fun u ↦ (⟨u, (fromTangentSpace (𝕜 := 𝕜) u).symm 1⟩ : TangentBundle 𝓘(𝕜) 𝕜)) t := by
    rw [contMDiffAt_section_iff]
    simp only [trivializationAt_model_space_apply]
    change ContMDiffAt 𝓘(𝕜) 𝓘(𝕜) m (fun _ : 𝕜 ↦ (1 : 𝕜)) t
    exact contMDiffAt_const
  exact (hγ.mfderiv_const hmn).clm_apply_of_inCoordinates hunit
    (hγ.of_le (le_self_add.trans hmn))

/-- The tangent lift of a `C^(n+1)` curve is `C^n`. -/
theorem ContMDiff.velocity {γ : 𝕜 → M} {m n : ℕ∞ω}
    (hγ : ContMDiff 𝓘(𝕜) I n γ) (hmn : m + 1 ≤ n) :
    ContMDiff 𝓘(𝕜) I.tangent m (_root_.velocity I γ) := fun t ↦ (hγ t).velocity hmn

/-- As a section of the pullback tangent bundle, the velocity has the regularity of the tangent
lift. -/
theorem ContMDiffAt.velocity_pullback {γ : C^1⟮𝓘(𝕜), 𝕜; I, M⟯} {t : 𝕜} {m n : ℕ∞ω}
    (hγ : ContMDiffAt 𝓘(𝕜) I n γ t) (hmn : m + 1 ≤ n) :
    ContMDiffAt 𝓘(𝕜) (𝓘(𝕜).prod 𝓘(𝕜, E)) m
      (fun u ↦ (⟨u, (_root_.velocity I γ u).2⟩ :
        TotalSpace E ((γ : 𝕜 → M) *ᵖ (TangentSpace I : M → Type _)))) t :=
  (contMDiffAt_section_pullback_iff (hγ.of_le (le_self_add.trans hmn))).mpr (hγ.velocity hmn)

end Velocity

namespace TopologicalSpace.Opens

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Opens V}

/-- The velocity of a curve in an open subset of a vector space is its ordinary derivative, read
in the chart frame. -/
theorem tangentSpaceCastModel_velocity {τ : ℝ → U} {t : ℝ}
    (hτ : DifferentiableAt ℝ (fun s ↦ (τ s : V)) t) :
    tangentSpaceCastModel 𝓘(ℝ, V) (τ t) (velocity 𝓘(ℝ, V) τ t).2 =
      deriv (fun s ↦ (τ s : V)) t := by
  have hm : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, V) τ t :=
    (mdifferentiableAt_subtypeVal_comp_iff U τ t).mp
      (mdifferentiableAt_iff_differentiableAt.mpr hτ)
  have h := velocity_comp_left (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)) (φ := (Subtype.val : U → V))
    ((contMDiff_subtype_val (n := 1) (τ t)).mdifferentiableAt one_ne_zero) hm
  rw [U.mfderiv_val, velocity_model_space] at h
  exact h.symm

end TopologicalSpace.Opens

section IntegralCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {γ : ℝ → M} {v : ∀ x : M, TangentSpace I x} {t₀ : ℝ}

/-- A local integral curve is differentiable throughout a neighbourhood of its parameter. -/
theorem IsMIntegralCurveAt.mdifferentiableAt (h : IsMIntegralCurveAt γ v t₀) :
    ∀ᶠ t in 𝓝 t₀, MDifferentiableAt 𝓘(ℝ) I γ t := by
  filter_upwards [h] with t ht
  exact ht.mdifferentiableAt

/-- The derivative of an integral curve evaluates to its defining vector field. -/
protected theorem IsMIntegralCurveAt.mfderiv (h : IsMIntegralCurveAt γ v t₀) :
    ∀ᶠ t in 𝓝 t₀, mfderiv 𝓘(ℝ) I γ t (1 : ℝ) = v (γ t) := by
  filter_upwards [h] with t ht
  have hd := congrArg (fun A : ℝ →L[ℝ] TangentSpace I (γ t) ↦ A 1) ht.mfderiv
  exact hd.trans (by simp)

/-- The velocity germ of an integral curve is the field evaluated along that curve. -/
protected theorem IsMIntegralCurveAt.velocity_eventuallyEq (h : IsMIntegralCurveAt γ v t₀) :
    velocity I γ =ᶠ[𝓝 t₀] (T% v) ∘ γ := by
  filter_upwards [h.mfderiv] with t ht
  change TotalSpace.mk' E (γ t) (mfderiv 𝓘(ℝ) I γ t (1 : ℝ)) =
    TotalSpace.mk' E (γ t) (v (γ t))
  exact congrArg (TotalSpace.mk' E (γ t)) ht

/-- The integral-curve condition retains its neighbourhood quantifier. -/
theorem IsMIntegralCurveAt.eventually_isMIntegralCurveAt (h : IsMIntegralCurveAt γ v t₀) :
    ∀ᶠ t in 𝓝 t₀, IsMIntegralCurveAt γ v t := eventually_eventually_nhds.2 h

/-- Over `ℝ` the velocity is `⟨γ t, dγ_t 1⟩`, the definition of `velocity` in Mathlib PR #36036. -/
theorem velocity_eq_mk_mfderiv_one (γ : ℝ → M) (t : ℝ) :
    velocity I γ t = ⟨γ t, mfderiv 𝓘(ℝ) I γ t (1 : ℝ)⟩ :=
  rfl

/-- The velocity within `s` of an integral curve on `s` is the field, at every point where `s` is a
set of unique differentiability. -/
theorem IsMIntegralCurveOn.velocityWithin_eq {s : Set ℝ} (h : IsMIntegralCurveOn γ v s)
    {t : ℝ} (ht : t ∈ s) (hs : UniqueDiffWithinAt ℝ s t) :
    velocityWithin I γ s t = ⟨γ t, v (γ t)⟩ := by
  have hd := (h t ht).mfderivWithin (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr hs)
  simp only [velocityWithin, hd]
  exact congrArg (TotalSpace.mk' E (γ t)) (one_smul ℝ (v (γ t)))

end IntegralCurve

section Piecewise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I) in
/-- `γ` is *piecewise `C^n`* on `[a, b]`: continuous there, and `C^n` on every closed subinterval
whose interior avoids a finite set of breaks (O'Neill's piecewise smooth curve segments, at
regularity `n`). -/
@[expose] def IsPiecewiseContMDiffOn (n : ℕ∞ω) (γ : ℝ → M) (a b : ℝ) : Prop :=
  ContinuousOn γ (Set.Icc a b) ∧ ∃ S : Finset ℝ, ∀ c d, a ≤ c → d ≤ b →
    (∀ t ∈ S, t ∉ Set.Ioo c d) → ContMDiffOn 𝓘(ℝ) I n γ (Set.Icc c d)

/-- A curve `C^n` on `[a, b]` is piecewise `C^n` there, with no breaks. -/
theorem ContMDiffOn.isPiecewiseContMDiffOn {n : ℕ∞ω} {γ : ℝ → M} {a b : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ) I n γ (Set.Icc a b)) : IsPiecewiseContMDiffOn I n γ a b :=
  ⟨hγ.continuousOn, ∅, fun _ _ hc hd _ ↦ hγ.mono (Set.Icc_subset_Icc hc hd)⟩

/-- A piecewise `C^n` curve is piecewise `C^m` for `m ≤ n`. -/
theorem IsPiecewiseContMDiffOn.of_le {m n : ℕ∞ω} {γ : ℝ → M} {a b : ℝ}
    (hγ : IsPiecewiseContMDiffOn I n γ a b) (hmn : m ≤ n) : IsPiecewiseContMDiffOn I m γ a b :=
  ⟨hγ.1, hγ.2.imp fun _ hS c d hc hd hcd ↦ (hS c d hc hd hcd).of_le hmn⟩

/-- A piecewise `C^n` curve on `[a, b]` is piecewise `C^n` on every subinterval. -/
theorem IsPiecewiseContMDiffOn.mono {n : ℕ∞ω} {γ : ℝ → M} {a b a' b' : ℝ}
    (hγ : IsPiecewiseContMDiffOn I n γ a b) (ha : a ≤ a') (hb : b' ≤ b) :
    IsPiecewiseContMDiffOn I n γ a' b' :=
  ⟨hγ.1.mono (Set.Icc_subset_Icc ha hb), hγ.2.imp fun _ hS c d hc hd hcd ↦
    hS c d (ha.trans hc) (hd.trans hb) hcd⟩

end Piecewise
