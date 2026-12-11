/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.SdS.Vacuum
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.EinsteinLeviCivita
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

**Ricci-flat, not flat.** The Ricci tensor is `Λ g` (`ricci_metric`), so at `Λ = 0`, Schwarzschild,
the metric is Ricci-flat for every mass. Its curvature tensor vanishes at no point unless
`m = Λ = 0` (`curvatureTensor_ne_zero`): at a flat point the curvature `-F''/2` of the base
(O'Neill 7.42 (1)) and the Hessian `H^r = (F'/2) g` of the warping function (O'Neill 7.42 (2))
vanish, and `F' = F'' = 0` at `r > 0` forces `m = Λ = 0`. For `m ≠ 0` Schwarzschild is therefore
Ricci-flat and nowhere flat (`ricci_eq_zero_and_curvatureTensor_ne_zero_schwarzschild`), the
regression that separates Ricci-flatness from flatness. The Kretschmann invariant
`R_{abcd} R^{abcd} = 48m²/r⁶` is deferred: it needs the metric contraction of a `(0, 4)` tensor,
and `PseudoInnerProductSpace.metricInner` contracts bilinear forms only.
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

/-- **The constructed Schwarzschild–de Sitter spacetime solves Einstein's equation `G + Λ g = 0`**
(`PseudoRiemannian.SatisfiesEinstein`), for every mass `m`, cosmological constant `Λ` and open
set `U` of the lapse region: every hypothesis of `SdS.isEinsteinVacuum_of_lapse` is discharged by
the construction. With `U = lapseRegion m Λ` it has content for every `m` and `Λ`
(`lapseRegion_nonempty`); with `U = staticRegion m Λ` (`staticRegion_le`), exactly when `m ≤ 0`
or `9m²Λ < 1` (`staticRegion_nonempty_iff`). -/
theorem satisfiesEinstein_metric (hU : U ≤ lapseRegion m Λ) :
    letI := (metric hU (V := V)).toPseudoInnerProductSpace
    PseudoRiemannian.SatisfiesEinstein (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) (U × Metric.sphere (0 : V) 1) Λ 1
      0 := by
  let _ := (base hU).toPseudoInnerProductSpace
  let _ := (metric hU (V := V)).toPseudoInnerProductSpace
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

/-! ### Ricci-flat, not flat -/

/-- **The Ricci tensor of the constructed Kottler spacetime is `Λ g`**, for every `m`, `Λ` and `U`:
outside dimension two the vacuum equation is the Einstein condition
(`isEinsteinVacuum_iff_isEinstein`), with constant `2Λ / (4 - 2) = Λ`. -/
theorem ricci_metric (hU : U ≤ lapseRegion m Λ) (x : U × Metric.sphere (0 : V) 1) :
    letI := (metric hU (V := V)).toPseudoInnerProductSpace
    (leviCivitaConnection (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) (U × Metric.sphere (0 : V) 1)).ricci x =
      Λ • PseudoInnerProductSpace.innerSL := by
  let _ := (metric hU (V := V)).toPseudoInnerProductSpace
  rw [(isEinsteinVacuum_iff_isEinstein (by simp)).1 (satisfiesEinstein_metric hU (V := V)) x]
  norm_num

/-- **Schwarzschild is Ricci-flat**, for every mass `m`. -/
theorem ricci_eq_zero_schwarzschild (hU : U ≤ lapseRegion m 0)
    (x : U × Metric.sphere (0 : V) 1) :
    letI := (metric hU (V := V)).toPseudoInnerProductSpace
    (leviCivitaConnection (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) (U × Metric.sphere (0 : V) 1)).ricci x = 0 := by
  let _ := (metric hU (V := V)).toPseudoInnerProductSpace
  rw [ricci_metric hU x]
  ext u v
  simp

/-- At a flat point of the Kottler spacetime the base is flat: on horizontal vectors the curvature
is the lift of the curvature of the base (O'Neill 7.42 (1)). -/
theorem curvatureTensor_base_eq_zero_of_curvatureTensor_eq_zero (hU : U ≤ lapseRegion m Λ)
    {x : U × Metric.sphere (0 : V) 1}
    (h : letI := (metric hU (V := V)).toPseudoInnerProductSpace
      (leviCivitaConnection (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2))
        (U × Metric.sphere (0 : V) 1)).curvatureTensor x = 0) :
    letI := (base hU).toPseudoInnerProductSpace
    (leviCivitaConnection 𝓘(ℝ, ℝ × ℝ) U).curvatureTensor x.1 = 0 := by
  let _ := (base hU).toPseudoInnerProductSpace
  let _ := (metric hU (V := V)).toPseudoInnerProductSpace
  ext a b c
  have e := (isWarpedProduct_warpedMetric 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (Metric.sphere (0 : V) 1)
    (radius U) (contMDiff_radius U) (radius_pos hU)).curvatureTensor_inlT_inlT_inlT
    (cov := leviCivitaConnection (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) (U × Metric.sphere (0 : V) 1))
    (covB := leviCivitaConnection 𝓘(ℝ, ℝ × ℝ) U)
    (covF := leviCivitaConnection (𝓡 2) (Metric.sphere (0 : V) 1))
    (isLeviCivitaConnection_leviCivitaConnection _)
    (isLeviCivitaConnection_leviCivitaConnection _)
    (isLeviCivitaConnection_leviCivitaConnection _) (contMDiff_radius U x.1) a b c
  rw [h] at e
  exact congrArg (ContinuousLinearMap.fst ℝ _ _) e.symm

/-- At a flat point of the Kottler spacetime the scalar curvature `-F''` of the base vanishes:
`F''(r) = 0`. -/
theorem deriv_deriv_lapse_eq_zero_of_curvatureTensor_eq_zero (hU : U ≤ lapseRegion m Λ)
    {x : U × Metric.sphere (0 : V) 1}
    (h : letI := (metric hU (V := V)).toPseudoInnerProductSpace
      (leviCivitaConnection (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2))
        (U × Metric.sphere (0 : V) 1)).curvatureTensor x = 0) :
    deriv (deriv (PseudoRiemannian.SdS.lapse m Λ)) (x.1 : ℝ × ℝ).2 = 0 := by
  let _ := (base hU).toPseudoInnerProductSpace
  have hs := (isLeviCivitaConnection_leviCivitaConnection (I := 𝓘(ℝ, ℝ × ℝ)) (M := U)
    ).scalarCurvature_of_static_opens (Opens.inner_metricOfContDiffOn _ _ _ _ _)
    (fun q _ ↦ staticForm_apply _ q) (fun _ hp ↦ contDiffAt_lapse (pos_of_mem (hU hp)).ne') x.1
  exact neg_eq_zero.1 (hs.symm.trans (scalarCurvature_eq_zero_of_curvatureTensor_eq_zero _
    (curvatureTensor_base_eq_zero_of_curvatureTensor_eq_zero hU h)))

/-- At a flat point of the Kottler spacetime the Hessian of the warping function `r` vanishes:
`R(v, a) b = -(H^r(a, b) / r) v` (O'Neill 7.42 (2)) with `v ≠ 0` tangent to the sphere. -/
theorem hessian_radius_eq_zero_of_curvatureTensor_eq_zero (hU : U ≤ lapseRegion m Λ)
    {x : U × Metric.sphere (0 : V) 1}
    (h : letI := (metric hU (V := V)).toPseudoInnerProductSpace
      (leviCivitaConnection (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2))
        (U × Metric.sphere (0 : V) 1)).curvatureTensor x = 0)
    (a b : TangentSpace 𝓘(ℝ, ℝ × ℝ) x.1) :
    letI := (base hU).toPseudoInnerProductSpace
    ((leviCivitaConnection 𝓘(ℝ, ℝ × ℝ) U).hessian (CovariantDerivative.trivial 𝓘(ℝ, ℝ × ℝ) U ℝ)
      (radius U) x.1 a b : ℝ) = 0 := by
  let _ := (base hU).toPseudoInnerProductSpace
  let _ := (metric hU (V := V)).toPseudoInnerProductSpace
  have e := (isWarpedProduct_warpedMetric 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (Metric.sphere (0 : V) 1)
      (radius U) (contMDiff_radius U) (radius_pos hU)).curvatureTensor_inrT_inlT_inlT
      (cov := leviCivitaConnection (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) (U × Metric.sphere (0 : V) 1))
      (covB := leviCivitaConnection 𝓘(ℝ, ℝ × ℝ) U)
      (covF := leviCivitaConnection (𝓡 2) (Metric.sphere (0 : V) 1))
      (isLeviCivitaConnection_leviCivitaConnection _)
      (isLeviCivitaConnection_leviCivitaConnection _)
      (isLeviCivitaConnection_leviCivitaConnection _) (contMDiff_radius U x.1)
      (EuclideanSpace.single 0 1) a b
  rw [h] at e
  simp only [zero_apply] at e
  have hv : inrT 𝓘(ℝ, ℝ × ℝ) (𝓡 2) x (EuclideanSpace.single 0 1) ≠ 0 := fun h0 ↦
    (by simp : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) ≠ 0)
      ((snd_inrT x _).symm.trans ((congrArg (ContinuousLinearMap.snd ℝ
        (TangentSpace 𝓘(ℝ, ℝ × ℝ) x.1) (TangentSpace (𝓡 2) x.2)) h0).trans (map_zero _)))
  have hH := (smul_eq_zero.1 e.symm).resolve_right hv
  rw [neg_eq_zero, div_eq_zero_iff] at hH
  exact hH.resolve_right (radius_pos hU x.1).ne'

/-- At a flat point of the Kottler spacetime `F'(r) = 0`: the Hessian `H^r = (F'/2) g` of the
warping function vanishes, and the metric is nondegenerate. -/
theorem deriv_lapse_eq_zero_of_curvatureTensor_eq_zero (hU : U ≤ lapseRegion m Λ)
    {x : U × Metric.sphere (0 : V) 1}
    (h : letI := (metric hU (V := V)).toPseudoInnerProductSpace
      (leviCivitaConnection (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2))
        (U × Metric.sphere (0 : V) 1)).curvatureTensor x = 0) :
    deriv (PseudoRiemannian.SdS.lapse m Λ) (x.1 : ℝ × ℝ).2 = 0 := by
  let _ := (base hU).toPseudoInnerProductSpace
  have hH := (isLeviCivitaConnection_leviCivitaConnection (I := 𝓘(ℝ, ℝ × ℝ)) (M := U)
    ).hessian_snd_of_static_opens (Opens.inner_metricOfContDiffOn _ _ _ _ _)
    (fun q _ ↦ staticForm_apply _ q) (fun _ hp ↦ contDiffAt_lapse (pos_of_mem (hU hp)).ne') x.1
  have hL (a b : TangentSpace 𝓘(ℝ, ℝ × ℝ) x.1) :
      deriv (PseudoRiemannian.SdS.lapse m Λ) (x.1 : ℝ × ℝ).2 / 2 * inner ℝ a b = 0 :=
    (congrArg (fun L : TangentSpace 𝓘(ℝ, ℝ × ℝ) x.1 →L[ℝ]
      TangentSpace 𝓘(ℝ, ℝ × ℝ) x.1 →L[ℝ] ℝ ↦ L a b) hH).symm.trans
        (hessian_radius_eq_zero_of_curvatureTensor_eq_zero hU h a b)
  by_contra hF
  exact (by simp : ((1, 0) : ℝ × ℝ) ≠ 0) (PseudoInnerProductSpace.eq_zero_of_inner_eq_zero
    (𝕜 := ℝ) (E := TangentSpace 𝓘(ℝ, ℝ × ℝ) x.1) fun b ↦
      (mul_eq_zero.1 (hL (1, 0) b)).resolve_left (div_ne_zero hF two_ne_zero))

/-- **The Kottler spacetime is flat at no point unless `m = Λ = 0`**: at a flat point
`F'(r) = 2m/r² - 2Λr/3` and `F''(r) = -4m/r³ - 2Λ/3` both vanish, which at `r > 0` forces
`m = Λ = 0`. -/
theorem curvatureTensor_ne_zero (hU : U ≤ lapseRegion m Λ) (hmΛ : m ≠ 0 ∨ Λ ≠ 0)
    (x : U × Metric.sphere (0 : V) 1) :
    letI := (metric hU (V := V)).toPseudoInnerProductSpace
    (leviCivitaConnection (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) (U × Metric.sphere (0 : V) 1)).curvatureTensor
      x ≠ 0 := fun h ↦ by
  have hr := pos_of_mem (hU x.1.2)
  have h1 := deriv_lapse_eq_zero_of_curvatureTensor_eq_zero hU h
  have h2 := deriv_deriv_lapse_eq_zero_of_curvatureTensor_eq_zero hU h
  rw [(PseudoRiemannian.SdS.hasDerivAt_lapse m Λ hr.ne').deriv] at h1
  rw [(PseudoRiemannian.SdS.hasDerivAt_deriv_lapse m Λ hr.ne').deriv] at h2
  field_simp at h1 h2
  have hm : m = 0 := by linear_combination (h1 - h2) / 18
  subst hm
  refine hmΛ.elim (fun h ↦ h rfl) fun hΛ ↦ hΛ ?_
  have h3 : (x.1 : ℝ × ℝ).2 ^ 3 * Λ = 0 := by linear_combination -h1 / 2
  exact (mul_eq_zero.1 h3).resolve_left (pow_ne_zero 3 hr.ne')

/-- The static region of Schwarzschild is nonempty for every mass. -/
theorem staticRegion_nonempty_schwarzschild : (staticRegion m 0 : Set (ℝ × ℝ)).Nonempty :=
  staticRegion_nonempty_iff.2 (.inr (by simp))

/-- **Schwarzschild is Ricci-flat and not flat** (`m ≠ 0`, `Λ = 0`): its Ricci tensor vanishes and
its curvature tensor vanishes nowhere, on every open set `U` of the lapse region. The static region
is one (`staticRegion_le`), nonempty for every `m` (`staticRegion_nonempty_schwarzschild`). -/
theorem ricci_eq_zero_and_curvatureTensor_ne_zero_schwarzschild (hm : m ≠ 0)
    (hU : U ≤ lapseRegion m 0) (x : U × Metric.sphere (0 : V) 1) :
    letI := (metric hU (V := V)).toPseudoInnerProductSpace
    (leviCivitaConnection (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) (U × Metric.sphere (0 : V) 1)).ricci x = 0 ∧
      (leviCivitaConnection (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2))
        (U × Metric.sphere (0 : V) 1)).curvatureTensor x ≠ 0 :=
  ⟨ricci_eq_zero_schwarzschild hU x, curvatureTensor_ne_zero hU (.inl hm) x⟩

end KottlerTest
