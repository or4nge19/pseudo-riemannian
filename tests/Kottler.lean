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
warped product with the Kottler data. This file builds one and discharges every hypothesis: on an
open set `U` of the lapse region `{r > 0, F(r) ≠ 0}` of `F = SdS.lapse m Λ`, the base
`-F dt² + dr²/F` (`Opens.metricOfContDiffOn`), the round unit sphere `S² ⊆ V` with its induced
metric (the global instance `PseudoRiemannian.sphere.metric`), the warped metric `warpedMetric`
with warping function `r`, and the library's `leviCivitaConnection` on all three. The conclusion
is that this spacetime solves `G + Λ g = 0`, for every `m`, `Λ` and `U`; the base and warped
metrics are `letI`s.

The statement has content for every `m` and `Λ`: the lapse region is nonempty
(`lapseRegion_nonempty`). Its part `F > 0`, the static region between the horizons, is nonempty
exactly when `m ≤ 0` or `9m²Λ < 1` (`staticRegion_nonempty_iff`). For `m > 0` and `9m²Λ ≥ 1`
(Nariai and beyond) the statement on the static region is vacuous; on the lapse region it is not.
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

/-- The lapse region `{r > 0, F(r) ≠ 0}`, where `-F dt² + dr² / F` is a metric. -/
@[expose] def lapseRegion : Opens (ℝ × ℝ) :=
  ⟨{p : ℝ × ℝ | 0 < p.2} ∩ (fun p : ℝ × ℝ ↦ PseudoRiemannian.SdS.lapse m Λ p.2) ⁻¹' {0}ᶜ,
    (continuousOn_lapse m Λ).isOpen_inter_preimage (isOpen_lt continuous_const continuous_snd)
      isOpen_compl_singleton⟩

/-- The static region `{r > 0, F(r) > 0}` of Schwarzschild–de Sitter, between the horizons. -/
@[expose] def staticRegion : Opens (ℝ × ℝ) :=
  ⟨{p : ℝ × ℝ | 0 < p.2} ∩ (fun p : ℝ × ℝ ↦ PseudoRiemannian.SdS.lapse m Λ p.2) ⁻¹' Set.Ioi 0,
    (continuousOn_lapse m Λ).isOpen_inter_preimage (isOpen_lt continuous_const continuous_snd)
      isOpen_Ioi⟩

variable {m Λ}

theorem pos_of_mem {p : ℝ × ℝ} (hp : p ∈ lapseRegion m Λ) : 0 < p.2 := hp.1

theorem lapse_ne_zero {p : ℝ × ℝ} (hp : p ∈ lapseRegion m Λ) :
    PseudoRiemannian.SdS.lapse m Λ p.2 ≠ 0 :=
  hp.2

/-- The static region lies in the lapse region. -/
theorem staticRegion_le : staticRegion m Λ ≤ lapseRegion m Λ := fun _ hp ↦ ⟨hp.1, ne_of_gt hp.2⟩

/-- **The lapse region is nonempty for every `m` and `Λ`**: by Vieta
(`SdS.add_add_eq_zero_of_lapse_eq_zero`) the lapse does not vanish at all of `r = 1, 2, 3`. -/
theorem lapseRegion_nonempty : (lapseRegion m Λ : Set (ℝ × ℝ)).Nonempty := by
  by_cases h1 : PseudoRiemannian.SdS.lapse m Λ 1 = 0
  · by_cases h2 : PseudoRiemannian.SdS.lapse m Λ 2 = 0
    · refine ⟨(0, 3), by norm_num, fun h3 ↦ absurd
        (PseudoRiemannian.SdS.add_add_eq_zero_of_lapse_eq_zero (by norm_num) (by norm_num)
          (by norm_num) h1 h2 h3) (by norm_num)⟩
    · exact ⟨(0, 2), by norm_num, h2⟩
  · exact ⟨(0, 1), by norm_num, h1⟩

/-- **The static region is nonempty exactly when `m ≤ 0` or `9m²Λ < 1`**
(`SdS.exists_lapse_pos_iff`): for `m > 0` and `9m²Λ ≥ 1` the lapse is nowhere positive. -/
theorem staticRegion_nonempty_iff :
    (staticRegion m Λ : Set (ℝ × ℝ)).Nonempty ↔ m ≤ 0 ∨ 9 * m ^ 2 * Λ < 1 := by
  rw [← PseudoRiemannian.SdS.exists_lapse_pos_iff]
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨p.2, hp⟩, fun ⟨r, hr⟩ ↦ ⟨(0, r), hr⟩⟩

theorem contDiffAt_lapse {r : ℝ} (hr : r ≠ 0) :
    ContDiffAt ℝ 2 (PseudoRiemannian.SdS.lapse m Λ) r := by
  unfold PseudoRiemannian.SdS.lapse
  exact (contDiffAt_const.sub (contDiffAt_const.div contDiffAt_id hr)).sub
    ((contDiffAt_const.mul (contDiffAt_id.pow 2)).div_const _)

variable {U : Opens (ℝ × ℝ)}

/-- The base `-F dt² + dr² / F` on an open set of the lapse region. -/
@[expose] noncomputable def base (hU : U ≤ lapseRegion m Λ) :
    PseudoRiemannianMetric 𝓘(ℝ, ℝ × ℝ) 2 U :=
  U.metricOfContDiffOn (staticForm (PseudoRiemannian.SdS.lapse m Λ))
    (fun _ v w ↦ by rw [staticForm_apply, staticForm_apply]; ring)
    (fun x v hv ↦ (isInvertible_of_static (s := U)
      (fun p _ ↦ staticForm_apply _ p) x.2 (lapse_ne_zero (hU x.2))).injective
        (ext fun w ↦ by simpa using hv w))
    (contDiffOn_of_static (s := U) (fun p _ ↦ staticForm_apply _ p)
      (fun _ hp ↦ contDiffAt_lapse (pos_of_mem (hU hp)).ne') fun _ hp ↦ lapse_ne_zero (hU hp))

variable (U) in
/-- The radial coordinate, the warping function. -/
@[expose] def radius : U → ℝ := Prod.snd ∘ Subtype.val

variable (U) in
theorem contMDiff_radius : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) 2 (radius U) := fun _ ↦
  contMDiffAt_subtype_iff.mpr (contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd)

theorem radius_pos (hU : U ≤ lapseRegion m Λ) (b : U) : 0 < radius U b := pos_of_mem (hU b.2)

/-! ### The sphere and the warped product -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (finrank ℝ V = 2 + 1)]

/-- **Schwarzschild–de Sitter**, `-F dt² + dr² / F + r² g_{S²}` on `U × S²`. -/
@[expose] noncomputable def metric (hU : U ≤ lapseRegion m Λ) :
    PseudoRiemannianMetric (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) 2 (U × Metric.sphere (0 : V) 1) :=
  letI := (base hU).toPseudoInnerProductSpace
  letI : IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, ℝ × ℝ) 2 (ℝ × ℝ)
      (TangentSpace 𝓘(ℝ, ℝ × ℝ) : U → Type _) :=
    ⟨(base hU).metric, (base hU).contMDiff, fun _ _ _ ↦ rfl⟩
  warpedMetric 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (Metric.sphere (0 : V) 1) (radius U) (contMDiff_radius U)
    (radius_pos hU)

/-! ### Einstein's equation -/

/-- **The constructed Schwarzschild–de Sitter spacetime solves `G + Λ g = 0`** for the library's
Levi-Civita connection, for every mass `m`, cosmological constant `Λ` and open set `U` of the
lapse region: every hypothesis of `SdS.isEinsteinVacuum_of_lapse` is discharged by the
construction. With `U = lapseRegion m Λ` it has content for every `m` and `Λ`
(`lapseRegion_nonempty`); with `U = staticRegion m Λ` (`staticRegion_le`), exactly when `m ≤ 0`
or `9m²Λ < 1` (`staticRegion_nonempty_iff`). -/
theorem isEinsteinVacuum_leviCivitaConnection (hU : U ≤ lapseRegion m Λ) :
    letI := (metric hU (V := V)).toPseudoInnerProductSpace
    letI : IsContMDiffPseudoRiemannianBundle (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) (1 + 1)
        ((ℝ × ℝ) × EuclideanSpace ℝ (Fin 2))
        (TangentSpace (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) : U × Metric.sphere (0 : V) 1 → Type _) :=
      ⟨(metric hU).metric, (metric hU).contMDiff, fun _ _ _ ↦ rfl⟩
    letI := contMDiffCovariantDerivative_leviCivitaConnection (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2))
      (U × Metric.sphere (0 : V) 1) (n := 1)
    (leviCivitaConnection (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2))
      (U × Metric.sphere (0 : V) 1)).IsEinsteinVacuum Λ := by
  let _ := (base hU).toPseudoInnerProductSpace
  let _ := (metric hU (V := V)).toPseudoInnerProductSpace
  have : IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, ℝ × ℝ) (1 + 1) (ℝ × ℝ)
      (TangentSpace 𝓘(ℝ, ℝ × ℝ) : U → Type _) :=
    ⟨(base hU).metric, (base hU).contMDiff, fun _ _ _ ↦ rfl⟩
  have : IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, ℝ × ℝ) 1 (ℝ × ℝ)
      (TangentSpace 𝓘(ℝ, ℝ × ℝ) : U → Type _) := .of_le (n := 1 + 1) (by norm_num)
  have := contMDiffCovariantDerivative_leviCivitaConnection 𝓘(ℝ, ℝ × ℝ) U (n := 1)
  have : IsContMDiffPseudoRiemannianBundle (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) (1 + 1)
      ((ℝ × ℝ) × EuclideanSpace ℝ (Fin 2))
      (TangentSpace (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) : U × Metric.sphere (0 : V) 1 → Type _) :=
    ⟨(metric hU).metric, (metric hU).contMDiff, fun _ _ _ ↦ rfl⟩
  have : IsContMDiffPseudoRiemannianBundle (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) 1
      ((ℝ × ℝ) × EuclideanSpace ℝ (Fin 2))
      (TangentSpace (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) : U × Metric.sphere (0 : V) 1 → Type _) :=
    .of_le (n := 1 + 1) (by norm_num)
  have := contMDiffCovariantDerivative_leviCivitaConnection (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2))
    (U × Metric.sphere (0 : V) 1) (n := 1)
  refine PseudoRiemannian.SdS.isEinsteinVacuum_of_lapse
    (covB := leviCivitaConnection 𝓘(ℝ, ℝ × ℝ) U)
    (covF := leviCivitaConnection (𝓡 2) (Metric.sphere (0 : V) 1))
    (Opens.inner_metricOfContDiffOn _ _ _ _ _) (fun q _ ↦ staticForm_apply _ q)
    (isWarpedProduct_warpedMetric 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (Metric.sphere (0 : V) 1) (radius U)
      (contMDiff_radius U) (radius_pos hU))
    (isLeviCivitaConnection_leviCivitaConnection _)
    (isLeviCivitaConnection_leviCivitaConnection _)
    (isLeviCivitaConnection_leviCivitaConnection _) finrank_euclideanSpace_fin fun q ↦ ?_
  rw [isQuadricImmersion_coe_sphere.ricci_eq isIsometricImmersion_coe_sphere
    (isLeviCivitaConnection_leviCivitaConnection _) q,
    finrank_euclideanSpace_fin]
  norm_num

end KottlerTest
