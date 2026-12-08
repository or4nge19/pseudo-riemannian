/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Acceleration
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.MetricPullback
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Killing
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Energy and Killing momentum along curves

Metric compatibility differentiates the squared velocity into twice its pairing with intrinsic
acceleration. For a Killing field and a torsion-free metric connection, only its pairing with
acceleration remains. Consequently both quantities are constant wherever the actual acceleration
vanishes, on any connected open parameter domain. All signatures, including null velocity, are
allowed; neither a positive tangent norm nor an extrinsic geodesic certificate is used.
-/

public section

open Bundle CovariantDerivative
open scoped Manifold ContDiff

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  {γ : C^1⟮𝓘(ℝ), ℝ; I, M⟯} {t : ℝ}

/-- **Energy derivative in every signature.** No division by the velocity or its squared length
is used, so stationary and null curves are included. -/
theorem deriv_inner_velocity (hcov : cov.IsMetricCompatible)
    (hγ : ContMDiffAt 𝓘(ℝ) I 2 γ t) :
    deriv (fun u ↦ inner ℝ (velocity I γ u).2 (velocity I γ u).2) t =
      2 * inner ℝ (cov.acceleration γ t)
        (show TangentSpace I (γ t) from (velocity I γ t).2) := by
  have hv := (hγ.velocity_pullback (m := 1) (by norm_num)).mdifferentiableAt one_ne_zero
  have h := hcov.deriv_inner_covDerivAlong γ hv hv
  change deriv (fun u ↦ inner ℝ (velocity I γ u).2 (velocity I γ u).2) t =
    inner ℝ (cov.acceleration γ t) (show TangentSpace I (γ t) from (velocity I γ t).2) +
    inner ℝ (show TangentSpace I (γ t) from (velocity I γ t).2) (cov.acceleration γ t) at h
  rw [h, PseudoInnerProductSpace.inner_comm (show TangentSpace I (γ t) from
    (velocity I γ t).2)]
  ring

/-- **Killing momentum derivative.** The Killing equation cancels the covariant derivative
of the field against the velocity, leaving its pairing with the curve's acceleration. -/
theorem IsKilling.deriv_inner_velocity {X : ∀ x : M, TangentSpace I x}
    (hX : IsKilling I X) (hcov : cov.IsMetricCompatible) (hT : cov.torsion = 0)
    (hγ : ContMDiffAt 𝓘(ℝ) I 2 γ t) :
    deriv (fun u ↦ inner ℝ (X (γ u))
      (show TangentSpace I (γ u) from (velocity I γ u).2)) t =
        inner ℝ (X (γ t)) (cov.acceleration γ t) := by
  have hv := (hγ.velocity_pullback (m := 1) (by norm_num)).mdifferentiableAt one_ne_zero
  have hXt := hX.mdifferentiable (γ t)
  have hXγ := hXt.pullback_section ((γ.contMDiff t).mdifferentiableAt one_ne_zero)
  have h := hcov.deriv_inner_covDerivAlong γ hXγ hv
  rw [cov.covDerivAlong_apply_section γ hXt] at h
  have hskew := ((isKilling_iff_cov hcov hT).mp hX).2 (γ t)
    (velocity I γ t).2 (velocity I γ t).2
  rw [PseudoInnerProductSpace.inner_comm (show TangentSpace I (γ t) from
    (velocity I γ t).2)] at hskew
  have hz : inner ℝ (cov X (γ t) (velocity I γ t).2)
      (show TangentSpace I (γ t) from (velocity I γ t).2) = 0 := by linarith
  change deriv (fun u ↦ inner ℝ (X (γ u))
    (show TangentSpace I (γ u) from (velocity I γ u).2)) t =
      inner ℝ (cov X (γ t) (velocity I γ t).2)
        (show TangentSpace I (γ t) from (velocity I γ t).2) +
      inner ℝ (X (γ t)) (cov.acceleration γ t) at h
  simpa only [hz, zero_add] using h

/-- Metric energy is constant on a connected open domain where intrinsic acceleration vanishes. -/
theorem inner_velocity_eq_of_acceleration_eq_zero (hcov : cov.IsMetricCompatible)
    {s : Set ℝ} (hs : IsOpen s) (hsc : IsPreconnected s)
    (hγ : ∀ t ∈ s, ContMDiffAt 𝓘(ℝ) I 2 γ t)
    (ha : ∀ t ∈ s, cov.acceleration γ t = 0)
    {a b : ℝ} (haS : a ∈ s) (hbS : b ∈ s) :
    inner ℝ (velocity I γ a).2 (velocity I γ a).2 =
      inner ℝ (velocity I γ b).2 (velocity I γ b).2 := by
  refine hs.is_const_of_deriv_eq_zero (f := fun u ↦
    inner ℝ (velocity I γ u).2 (velocity I γ u).2) hsc ?_ ?_ haS hbS
  · intro t ht
    have hv := ((hγ t ht).velocity (m := 1) (by norm_num)).mdifferentiableAt one_ne_zero
    exact (mdifferentiableAt_iff_differentiableAt.mp (hv.inner_bundle hv)).differentiableWithinAt
  · intro t ht
    rw [deriv_inner_velocity hcov (hγ t ht), ha t ht]
    change 2 * inner ℝ (0 : TangentSpace I (γ t))
      (show TangentSpace I (γ t) from (velocity I γ t).2) = 0
    exact (congrArg (fun r : ℝ ↦ 2 * r) (PseudoInnerProductSpace.inner_zero_left
      (show TangentSpace I (γ t) from (velocity I γ t).2))).trans (mul_zero 2)

/-- Killing momentum is constant along every solution of the actual zero-acceleration equation. -/
theorem IsKilling.inner_velocity_eq_of_acceleration_eq_zero
    {X : ∀ x : M, TangentSpace I x} (hX : IsKilling I X)
    (hcov : cov.IsMetricCompatible) (hT : cov.torsion = 0)
    {s : Set ℝ} (hs : IsOpen s) (hsc : IsPreconnected s)
    (hγ : ∀ t ∈ s, ContMDiffAt 𝓘(ℝ) I 2 γ t)
    (ha : ∀ t ∈ s, cov.acceleration γ t = 0)
    {a b : ℝ} (haS : a ∈ s) (hbS : b ∈ s) :
    inner ℝ (X (γ a)) (show TangentSpace I (γ a) from (velocity I γ a).2) =
      inner ℝ (X (γ b)) (show TangentSpace I (γ b) from (velocity I γ b).2) := by
  refine hs.is_const_of_deriv_eq_zero (f := fun u ↦ inner ℝ (X (γ u))
    (show TangentSpace I (γ u) from (velocity I γ u).2)) hsc ?_ ?_ haS hbS
  · intro t ht
    have hv := ((hγ t ht).velocity (m := 1) (by norm_num)).mdifferentiableAt one_ne_zero
    have hXt := (hX.mdifferentiable (γ t)).comp t
      ((γ.contMDiff t).mdifferentiableAt one_ne_zero)
    exact (mdifferentiableAt_iff_differentiableAt.mp
      (hXt.inner_bundle hv)).differentiableWithinAt
  · intro t ht
    rw [hX.deriv_inner_velocity hcov hT (hγ t ht), ha t ht]
    simp

end PseudoRiemannian
