/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.SdS.Vacuum
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Quadric
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivitaSmooth

/-! # Schwarzschild–de Sitter, end to end

The vacuum theorems of `PseudoRiemannian/Kottler.lean` and `SdS/Vacuum.lean` quantify over any
warped product with the Kottler data. This file builds one and discharges every hypothesis: the
static region `{r > 0, F(r) > 0}` of `F = SdS.lapse m Λ` with `-F dt² + dr²/F`
(`Opens.metricOfContDiffOn`), the round unit sphere `S² ⊆ V` with its induced metric (the
global instance `PseudoRiemannian.sphere.metric`), the warped metric `warpedMetric` with warping
function `r`, and the library's `leviCivitaConnection` on all three. The conclusion is that this
spacetime solves `G + Λ g = 0`, for every `m` and `Λ`; the base and warped metrics are `letI`s.
-/

public section

open NormedSpace ContinuousLinearMap CovariantDerivative PseudoRiemannian TopologicalSpace Module
open scoped Manifold ContDiff Topology

namespace KottlerTest

/-! ### The static base -/

@[expose] noncomputable def staticForm (f : ℝ → ℝ) (p : ℝ × ℝ) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
  -(f p.2 • (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (ContinuousLinearMap.fst ℝ ℝ ℝ)
      (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
    (f p.2)⁻¹ • (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (ContinuousLinearMap.snd ℝ ℝ ℝ)
      (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem staticForm_apply (f : ℝ → ℝ) (p u v : ℝ × ℝ) :
    staticForm f p u v = -(f p.2 * (u.1 * v.1)) + u.2 * v.2 / f p.2 := by
  simp [staticForm, div_eq_inv_mul]

variable (m Λ : ℝ)

theorem continuousOn_lapse :
    ContinuousOn (fun p : ℝ × ℝ ↦ PseudoRiemannian.SdS.lapse m Λ p.2)
      {p : ℝ × ℝ | 0 < p.2} := by
  have h : ContinuousOn (fun p : ℝ × ℝ ↦ 2 * m / p.2) {p : ℝ × ℝ | 0 < p.2} :=
    continuousOn_const.div continuous_snd.continuousOn fun p hp ↦ ne_of_gt hp
  exact (continuousOn_const.sub h).sub
    ((continuousOn_const.mul (continuous_snd.continuousOn.pow 2)).div_const _)

/-- The static region `{r > 0, F(r) > 0}` of Schwarzschild–de Sitter, between the horizons. -/
@[expose] def staticRegion : Opens (ℝ × ℝ) :=
  ⟨{p : ℝ × ℝ | 0 < p.2} ∩ (fun p : ℝ × ℝ ↦ PseudoRiemannian.SdS.lapse m Λ p.2) ⁻¹' Set.Ioi 0,
    (continuousOn_lapse m Λ).isOpen_inter_preimage (isOpen_lt continuous_const continuous_snd)
      isOpen_Ioi⟩

variable {m Λ}

theorem pos_of_mem {p : ℝ × ℝ} (hp : p ∈ staticRegion m Λ) : 0 < p.2 := hp.1

theorem lapse_ne_zero (p : ℝ × ℝ) (hp : p ∈ staticRegion m Λ) :
    PseudoRiemannian.SdS.lapse m Λ p.2 ≠ 0 :=
  (show 0 < PseudoRiemannian.SdS.lapse m Λ p.2 from hp.2).ne'

theorem contDiffAt_lapse (p : ℝ × ℝ) (hp : p ∈ staticRegion m Λ) :
    ContDiffAt ℝ 2 (PseudoRiemannian.SdS.lapse m Λ) p.2 := by
  change ContDiffAt ℝ 2 (fun r : ℝ ↦ 1 - 2 * m / r - Λ * r ^ 2 / 3) _
  exact (contDiffAt_const.sub (contDiffAt_const.div contDiffAt_id (pos_of_mem hp).ne')).sub
    ((contDiffAt_const.mul (contDiffAt_id.pow 2)).div_const _)

variable (m Λ)

/-- The static base `-F dt² + dr² / F` on the static region. -/
@[expose] noncomputable def base : PseudoRiemannianMetric 𝓘(ℝ, ℝ × ℝ) 2 (staticRegion m Λ) :=
  (staticRegion m Λ).metricOfContDiffOn (staticForm (PseudoRiemannian.SdS.lapse m Λ))
    (fun _ v w ↦ by rw [staticForm_apply, staticForm_apply]; ring)
    (fun x v hv ↦ (isInvertible_of_static (s := staticRegion m Λ)
      (fun p _ ↦ staticForm_apply _ p) x.2 (lapse_ne_zero _ x.2)).injective
        (ext fun w ↦ by simpa using hv w))
    (contDiffOn_of_static (s := staticRegion m Λ) (fun p _ ↦ staticForm_apply _ p)
      contDiffAt_lapse lapse_ne_zero)

/-- The radial coordinate, the warping function. -/
@[expose] def radius : staticRegion m Λ → ℝ := Prod.snd ∘ Subtype.val

theorem contMDiff_radius : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) 2 (radius m Λ) := fun _ ↦
  contMDiffAt_subtype_iff.mpr (contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd)

theorem radius_pos (b : staticRegion m Λ) : 0 < radius m Λ b := pos_of_mem b.2

/-! ### The sphere and the warped product -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (finrank ℝ V = 2 + 1)]

/-- **Schwarzschild–de Sitter**, `-F dt² + dr² / F + r² g_{S²}` on the static region times `S²`. -/
@[expose] noncomputable def metric :
    PseudoRiemannianMetric (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) 2
      (staticRegion m Λ × Metric.sphere (0 : V) 1) :=
  letI := (base m Λ).toPseudoInnerProductSpace
  letI : IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, ℝ × ℝ) 2 (ℝ × ℝ)
      (TangentSpace 𝓘(ℝ, ℝ × ℝ) : staticRegion m Λ → Type _) :=
    ⟨(base m Λ).metric, (base m Λ).contMDiff, fun _ _ _ ↦ rfl⟩
  warpedMetric 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (Metric.sphere (0 : V) 1) (radius m Λ) (contMDiff_radius m Λ)
    (radius_pos m Λ)

/-! ### Einstein's equation -/

/-- **The constructed Schwarzschild–de Sitter spacetime solves `G + Λ g = 0`** for the library's
Levi-Civita connection, for every mass `m` and cosmological constant `Λ`: every hypothesis of
`SdS.isEinsteinVacuum_of_lapse` is discharged by the construction. -/
theorem isEinsteinVacuum_leviCivitaConnection :
    letI := (metric m Λ (V := V)).toPseudoInnerProductSpace
    letI : IsContMDiffPseudoRiemannianBundle (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) (1 + 1)
        ((ℝ × ℝ) × EuclideanSpace ℝ (Fin 2))
        (TangentSpace (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) :
          staticRegion m Λ × Metric.sphere (0 : V) 1 → Type _) :=
      ⟨(metric m Λ).metric, (metric m Λ).contMDiff, fun _ _ _ ↦ rfl⟩
    letI := contMDiffCovariantDerivative_leviCivitaConnection (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2))
      (staticRegion m Λ × Metric.sphere (0 : V) 1) (n := 1)
    (leviCivitaConnection (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2))
      (staticRegion m Λ × Metric.sphere (0 : V) 1)).IsEinsteinVacuum Λ := by
  let _ := (base m Λ).toPseudoInnerProductSpace
  let _ := (metric m Λ (V := V)).toPseudoInnerProductSpace
  have : IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, ℝ × ℝ) (1 + 1) (ℝ × ℝ)
      (TangentSpace 𝓘(ℝ, ℝ × ℝ) : staticRegion m Λ → Type _) :=
    ⟨(base m Λ).metric, (base m Λ).contMDiff, fun _ _ _ ↦ rfl⟩
  have : IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, ℝ × ℝ) 1 (ℝ × ℝ)
      (TangentSpace 𝓘(ℝ, ℝ × ℝ) : staticRegion m Λ → Type _) := .of_le (n := 1 + 1) (by norm_num)
  have := contMDiffCovariantDerivative_leviCivitaConnection 𝓘(ℝ, ℝ × ℝ) (staticRegion m Λ) (n := 1)
  have : IsContMDiffPseudoRiemannianBundle (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) (1 + 1)
      ((ℝ × ℝ) × EuclideanSpace ℝ (Fin 2))
      (TangentSpace (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) :
        staticRegion m Λ × Metric.sphere (0 : V) 1 → Type _) :=
    ⟨(metric m Λ).metric, (metric m Λ).contMDiff, fun _ _ _ ↦ rfl⟩
  have : IsContMDiffPseudoRiemannianBundle (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) 1
      ((ℝ × ℝ) × EuclideanSpace ℝ (Fin 2))
      (TangentSpace (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) :
        staticRegion m Λ × Metric.sphere (0 : V) 1 → Type _) := .of_le (n := 1 + 1) (by norm_num)
  have := contMDiffCovariantDerivative_leviCivitaConnection (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2))
    (staticRegion m Λ × Metric.sphere (0 : V) 1) (n := 1)
  refine PseudoRiemannian.SdS.isEinsteinVacuum_of_lapse
    (covB := leviCivitaConnection 𝓘(ℝ, ℝ × ℝ) (staticRegion m Λ))
    (covF := leviCivitaConnection (𝓡 2) (Metric.sphere (0 : V) 1))
    (Opens.inner_metricOfContDiffOn _ _ _ _ _) (fun q _ ↦ staticForm_apply _ q)
    (isWarpedProduct_warpedMetric 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (Metric.sphere (0 : V) 1) (radius m Λ)
      (contMDiff_radius m Λ) (radius_pos m Λ))
    (isLeviCivitaConnection_leviCivitaConnection _)
    (isLeviCivitaConnection_leviCivitaConnection _)
    (isLeviCivitaConnection_leviCivitaConnection _) finrank_euclideanSpace_fin fun q ↦ ?_
  rw [isQuadricImmersion_coe_sphere.ricci_eq isIsometricImmersion_coe_sphere
    (isLeviCivitaConnection_leviCivitaConnection _) q,
    finrank_euclideanSpace_fin]
  norm_num

end KottlerTest
