/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Analysis.ODE.Gronwall
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.IntegralCurve.Basic
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinates
public import Mathlib.Topology.Connected.Clopen

/-!
# Covariant transport of ambient sections along a parametrized curve

The curve may be defined only on a time interval in the sense that its values outside
are arbitrary. In a local frame the difference of two sections with the same material
derivative solves a homogeneous linear ODE. A locally integrable majorant for the norm of the
directional connection coefficients suffices for uniqueness, including propagation from either
endpoint.

## Hypotheses

* The finite-rank fibre `[FiniteDimensional ℝ F]` is the **route**: Mathlib's tensoriality
  criterion behind `CovariantDerivative.difference`, hence `localConnectionForm` and
  `connectionCoeff`, needs it. The Grönwall step,
  `eq_zero_iff_of_norm_deriv_le_mul_of_intervalIntegrable`, works in every normed space. Owed
  (`docs/FidelityAudit.md`, "Weak evolution", census): the local connection form of a
  covariant derivative on a Banach fibre, and then these uniqueness theorems for Banach `F`.
  The same holds for `AlongCurve/Unique`.
* Local integrability of the connection-coefficient majorant `k` in
  `eqOn_comp_of_covariantDerivative_eq_of_integrableAtFilter` is **forced**: on the trivial
  line bundle over `ℝ` with `D σ = σ' - σ/t` (junk value at `t = 0`) and `γ = id`, the sections
  `t` and `0` both have zero covariant derivative and agree at `0`; the coefficient `1/t` is not
  integrable at `0`. Under `ContMDiffCovariantDerivative D 0` and a continuous velocity the
  majorant exists (`eqOn_comp_of_covariantDerivative_eq`).
-/

public section

open Bundle FiberBundle Filter Set NormedSpace MeasureTheory
open scoped Manifold ContDiff Topology NNReal

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V I]

/-- Ordinary derivative of the coordinates of an ambient section along a differentiable
curve, in the frame at a fixed point. The base manifold may have corners. -/
theorem hasDerivAt_readout_comp (D : CovariantDerivative I F V)
    {γ : ℝ → M} {t : ℝ} {o : M} {σ : Π x, V x}
    (hx : γ t ∈ (chartAt H o).source) (he : γ t ∈ (trivializationAt F V o).baseSet)
    (hγ : MDifferentiableAt 𝓘(ℝ) I γ t) (hσ : MDiffAt (T% σ) (γ t)) :
    let e := trivializationAt F V o
    let u : TangentSpace I (γ t) := (velocity I γ t).2
    HasDerivAt (fun z ↦ e.continuousLinearMapAt ℝ (γ z) (σ (γ z)))
      (e.continuousLinearMapAt ℝ (γ t) (D σ (γ t) u) -
        D.connectionCoeff o (extChartAt I o (γ t))
          ((trivializationAt E (TangentSpace I) o).continuousLinearMapAt ℝ (γ t) u)
          (e.continuousLinearMapAt ℝ (γ t) (σ (γ t)))) t := by
  let e := trivializationAt F V o
  let q (x : M) := e.continuousLinearMapAt ℝ x (σ x)
  let u : TangentSpace I (γ t) := (velocity I γ t).2
  have hq : MDiffAt q (γ t) := e.mdifferentiableAt_continuousLinearMapAt_section he hσ
  have hd := (mdifferentiableAt_iff_differentiableAt.mp (hq.comp t hγ)).hasDerivAt
  have hchain := mvfderiv_comp_apply t hq hγ ((fromTangentSpace (𝕜 := ℝ) t).symm 1)
  rw [mvfderiv_eq_fderiv] at hchain
  change deriv (q ∘ γ) t = mvfderiv I q (γ t) u at hchain
  change HasDerivAt (q ∘ γ) (e.continuousLinearMapAt ℝ (γ t) (D σ (γ t) u) -
    D.connectionCoeff o _ ((trivializationAt E (TangentSpace I) o).continuousLinearMapAt ℝ (γ t) u)
      (e.continuousLinearMapAt ℝ (γ t) (σ (γ t)))) t
  rw [D.connectionCoeff_apply hx he,
    Trivialization.symmL_continuousLinearMapAt _ he,
    Trivialization.symmL_continuousLinearMapAt (trivializationAt E (TangentSpace I) o)
      (by simpa using hx),
    localConnectionForm_apply _ _ he hσ, sub_apply, map_sub, sub_sub_cancel]
  change HasDerivAt (q ∘ γ) (e.continuousLinearMapAt ℝ (γ t)
    (e.symmL ℝ (γ t) (mvfderiv I q (γ t) u))) t
  rw [Trivialization.continuousLinearMapAt_symmL _ he, ← hchain]
  exact hd

/-- Equality of material derivatives propagates equality of sections where the directional
connection coefficients admit a locally integrable norm bound, including the approach to
each endpoint. No common eigenbasis or commutation relation on the coefficients is required. -/
theorem eqOn_comp_of_covariantDerivative_eq_of_integrableAtFilter (D : CovariantDerivative I F V)
    {γ : ℝ → M} {s : Set ℝ} (hs : IsPreconnected s) (hcγ : ContinuousOn γ s)
    (hγ : ∀ t ∈ interior s, MDifferentiableAt 𝓘(ℝ) I γ t)
    (hcoeff : ∀ o ∈ s, ∃ k : ℝ → ℝ, IntegrableAtFilter k (𝓝[s] o) volume ∧
      ∀ᶠ t in 𝓝[interior s] o ⊓ ae volume, ‖D.connectionCoeff (γ o) (extChartAt I (γ o) (γ t))
        ((trivializationAt E (TangentSpace I) (γ o)).continuousLinearMapAt ℝ (γ t)
          (velocity I γ t).2)‖ ≤ k t)
    {σ τ : Π x, V x} (hcσ : ContinuousOn ((T% σ) ∘ γ) s)
    (hcτ : ContinuousOn ((T% τ) ∘ γ) s)
    (hdσ : ∀ t ∈ interior s, MDiffAt (T% σ) (γ t))
    (hdτ : ∀ t ∈ interior s, MDiffAt (T% τ) (γ t))
    (hD : ∀ᵐ t, t ∈ interior s → D σ (γ t) (velocity I γ t).2 = D τ (γ t) (velocity I γ t).2)
    {a : ℝ} (ha : a ∈ s) (hinit : σ (γ a) = τ (γ a)) : ∀ t ∈ s, σ (γ t) = τ (γ t) := by
  intro b hb
  refine (hs.induction₂ (fun x y ↦ σ (γ x) = τ (γ x) ↔ σ (γ y) = τ (γ y)) ?_
    (fun _ _ _ _ _ _ ↦ Iff.trans) (fun _ _ _ _ ↦ Iff.symm) ha hb).mp hinit
  intro o ho
  let e := trivializationAt F V (γ o)
  let eT := trivializationAt E (TangentSpace I) (γ o)
  let φ := extChartAt I (γ o)
  let read (q : Π x, V x) (t : ℝ) := e.continuousLinearMapAt ℝ (γ t) (q (γ t))
  let A (t : ℝ) := -(D.connectionCoeff (γ o) (φ (γ t))
    (eT.continuousLinearMapAt ℝ (γ t) (velocity I γ t).2))
  obtain ⟨k, ⟨j, hj, hjk⟩, hk⟩ := hcoeff o ho
  obtain ⟨n, hn, m, hm, hnm⟩ := mem_inf_iff_superset.mp hk
  obtain ⟨w, hw, hkw⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hn
  have hloc : γ ⁻¹' ((chartAt H (γ o)).source ∩ e.baseSet) ∈ 𝓝[s] o :=
    (hcγ o ho).preimage_mem_nhdsWithin ((chartAt H (γ o)).open_source.inter e.open_baseSet
      |>.mem_nhds ⟨mem_chart_source _ _, mem_baseSet_trivializationAt F V _⟩)
  obtain ⟨z, hz, hzloc⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (inter_mem hloc hj)
  obtain ⟨l, r, hor, hframe⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hz hw)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hor.1 hor.2),
    self_mem_nhdsWithin] with y hyr hys
  let J := uIcc o y
  have hJs : J ⊆ s := hs.ordConnected.uIcc_subset ho hys
  have hJz (t : ℝ) (ht : t ∈ J) := hzloc
    ⟨(hframe (ordConnected_Ioo.uIcc_subset hor hyr ht)).1, hJs ht⟩
  have hJloc (t : ℝ) (ht : t ∈ J) := (hJz t ht).1
  have hJo : Ioo (min o y) (max o y) ⊆ interior s :=
    interior_maximal (Ioo_subset_Icc_self.trans hJs) isOpen_Ioo
  have hread (q : Π x, V x) (hc : ContinuousOn ((T% q) ∘ γ) s) :
      ContinuousOn (read q) J := by
    apply ((e.continuousOn.comp (hc.mono hJs) fun t ht ↦ e.mem_source.mpr (hJloc t ht).2).snd).congr
    exact fun t ht ↦ e.continuousLinearMapAt_apply_of_mem ℝ (hJloc t ht).2 _
  let f := read σ - read τ
  have hfc : ContinuousOn f J := (hread σ hcσ).sub (hread τ hcτ)
  have hdread (q : Π x, V x) (hq : ∀ t ∈ interior s, MDiffAt (T% q) (γ t))
      (t : ℝ) (ht : t ∈ Ioo (min o y) (max o y)) := D.hasDerivAt_readout_comp
    (hJloc t (Ioo_subset_Icc_self ht)).1 (hJloc t (Ioo_subset_Icc_self ht)).2
    (hγ t (hJo ht)) (hq t (hJo ht))
  have hfd : DifferentiableOn ℝ f (Ioo (min o y) (max o y)) := fun t ht ↦
    ((hdread σ hdσ t ht).sub (hdread τ hdτ t ht)).differentiableAt.differentiableWithinAt
  have hki : IntervalIntegrable k volume (min o y) (max o y) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le min_le_max).mpr
      (hjk.mono_set fun t ht ↦ (hJz t ht).2)
  have hgrowth : ∀ᵐ t, t ∈ Ioo (min o y) (max o y) → ‖deriv f t‖ ≤ k t * ‖f t‖ := by
    filter_upwards [hm, hD] with t htm htD ht
    have hnorm : ‖A t‖ ≤ k t := by
      simpa only [A, norm_neg, mem_ofPred_eq] using hnm ⟨hkw
        ⟨(hframe (ordConnected_Ioo.uIcc_subset hor hyr (Ioo_subset_Icc_self ht))).2, hJo ht⟩, htm⟩
    have hODE : HasDerivAt f (A t (f t)) t := by
      convert (hdread σ hdσ t ht).sub (hdread τ hdτ t ht) using 1
      change -(D.connectionCoeff (γ o) _ _ (read σ t - read τ t)) = _
      rw [map_sub, htD (hJo ht)]
      dsimp only [read, e, eT, φ]
      abel
    rw [hODE.deriv]
    exact ((A t).le_opNorm _).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
  have hequiv (t : ℝ) (ht : t ∈ J) : f t = 0 ↔ σ (γ t) = τ (γ t) := by
    rw [show f t = read σ t - read τ t from rfl, sub_eq_zero]
    have hmem := (hJloc t ht).2
    simpa only [read, ← e.coe_continuousLinearEquivAt_eq (R := ℝ) hmem] using
      (e.continuousLinearEquivAt ℝ _ hmem).injective.eq_iff (a := σ (γ t)) (b := τ (γ t))
  have hends := eq_zero_iff_of_norm_deriv_le_mul_of_intervalIntegrable min_le_max hfc
    hfd hki hgrowth
  rw [← hequiv o left_mem_uIcc, ← hequiv y right_mem_uIcc]
  rcases le_total o y with h | h
  · simpa [min_eq_left h, max_eq_right h] using hends
  · simpa [min_eq_right h, max_eq_left h] using hends.symm

/-- Equality of material derivatives propagates equality of sections where the directional
connection coefficients are locally bounded. Each bound concerns the interior germ of the
time interval, including the approach to an initial or terminal time. -/
theorem eqOn_comp_of_covariantDerivative_eq_of_eventually_le (D : CovariantDerivative I F V)
    {γ : ℝ → M} {s : Set ℝ} (hs : IsPreconnected s) (hcγ : ContinuousOn γ s)
    (hγ : ∀ t ∈ interior s, MDifferentiableAt 𝓘(ℝ) I γ t)
    (hcoeff : ∀ o ∈ s, ∃ K : ℝ≥0, ∀ᶠ t in 𝓝[interior s] o,
      ‖D.connectionCoeff (γ o) (extChartAt I (γ o) (γ t))
        ((trivializationAt E (TangentSpace I) (γ o)).continuousLinearMapAt ℝ (γ t)
          (velocity I γ t).2)‖₊ ≤ K)
    {σ τ : Π x, V x} (hcσ : ContinuousOn ((T% σ) ∘ γ) s)
    (hcτ : ContinuousOn ((T% τ) ∘ γ) s)
    (hdσ : ∀ t ∈ interior s, MDiffAt (T% σ) (γ t))
    (hdτ : ∀ t ∈ interior s, MDiffAt (T% τ) (γ t))
    (hD : ∀ᵐ t, t ∈ interior s → D σ (γ t) (velocity I γ t).2 = D τ (γ t) (velocity I γ t).2)
    {a : ℝ} (ha : a ∈ s) (hinit : σ (γ a) = τ (γ a)) : ∀ t ∈ s, σ (γ t) = τ (γ t) := by
  apply D.eqOn_comp_of_covariantDerivative_eq_of_integrableAtFilter hs hcγ hγ _ hcσ hcτ hdσ hdτ
    hD ha hinit
  intro o ho
  obtain ⟨K, hK⟩ := hcoeff o ho
  exact ⟨fun _ ↦ K, locallyIntegrableOn_const (K : ℝ) o ho,
    (hK.filter_mono inf_le_left).mono fun _ ht ↦ (show (_ : ℝ) ≤ K from ht)⟩

/-- The directional coefficients of a continuous connection vary continuously along a
continuous tangent lift in the chart at the point of evaluation. -/
theorem continuousWithinAt_connectionCoeff_apply [FiniteDimensional ℝ E] [T2Space M]
    (D : CovariantDerivative I F V) [ContMDiffCovariantDerivative D 0]
    {γ : ℝ → M} {v : Π t, TangentSpace I (γ t)} {s : Set ℝ} {o : ℝ}
    (hv : ContinuousWithinAt (fun t ↦ (⟨γ t, v t⟩ : TangentBundle I M)) s o) :
    ContinuousWithinAt (fun t ↦ D.connectionCoeff (γ o) (extChartAt I (γ o) (γ t))
      ((trivializationAt E (TangentSpace I) (γ o)).continuousLinearMapAt ℝ (γ t) (v t))) s o := by
  let φ := extChartAt I (γ o)
  let e := trivializationAt F V (γ o)
  let eT := trivializationAt E (TangentSpace I) (γ o)
  have : ContMDiffVectorBundle (0 + 1) F V I := by simpa using ‹ContMDiffVectorBundle 1 F V I›
  have : IsManifold I (0 + 1) M := by simpa using ‹IsManifold I 1 M›
  have hγ : ContinuousWithinAt γ s o :=
    (continuous_proj E (TangentSpace I)).continuousAt.comp_continuousWithinAt hv
  have ho : γ o ∈ φ.source := mem_extChartAt_source _
  have he : γ o ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  have hloc : ∀ᶠ t in 𝓝[s] o, γ t ∈ φ.source ∩ e.baseSet :=
    hγ.preimage_mem_nhdsWithin ((isOpen_extChartAt_source (I := I) (γ o)).inter e.open_baseSet
      |>.mem_nhds ⟨ho, he⟩)
  have hφ : Tendsto (φ ∘ γ) (𝓝[s] o) (𝓝[φ.target ∩ φ.symm ⁻¹' e.baseSet] (φ (γ o))) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(continuousAt_extChartAt (I := I) (γ o)).tendsto.comp hγ, ?_⟩
    filter_upwards [hloc] with t ht
    exact ⟨φ.map_source ht.1, by simpa only [Function.comp_apply, mem_preimage, φ.left_inv ht.1]
      using ht.2⟩
  have hdom : φ (γ o) ∈ φ.target ∩ φ.symm ⁻¹' e.baseSet :=
    ⟨φ.map_source ho, by simpa only [mem_preimage, φ.left_inv ho] using he⟩
  have hG := ((D.contDiffOn_connectionCoeff (n := 0) (by norm_num) (γ o)).continuousOn
    (φ (γ o)) hdom).tendsto.comp hφ
  have hT : γ o ∈ eT.baseSet := mem_baseSet_trivializationAt _ _ _
  have hV : ContinuousWithinAt (fun t ↦ eT.continuousLinearMapAt ℝ (γ t) (v t)) s o := by
    have hmem : (⟨γ o, v o⟩ : TangentBundle I M) ∈ eT.source := eT.mem_source.mpr hT
    have h := (eT.continuousOn.continuousAt (eT.open_source.mem_nhds hmem)).snd
    rw [ContinuousWithinAt, eT.continuousLinearMapAt_apply_of_mem ℝ hT (v o)]
    refine (h.tendsto.comp hv).congr' ?_
    filter_upwards [hγ.preimage_mem_nhdsWithin (eT.open_baseSet.mem_nhds hT)] with t ht
    exact (eT.continuousLinearMapAt_apply_of_mem ℝ ht (v t)).symm
  exact ContinuousWithinAt.clm_apply hG hV

/-- Transport along a curve with a continuous tangent lift. The prescribed velocities
agree with the derivative in the interior and give its one-sided traces at included endpoints. -/
theorem eqOn_comp_of_covariantDerivative_eq [FiniteDimensional ℝ E] [T2Space M]
    (D : CovariantDerivative I F V) [ContMDiffCovariantDerivative D 0]
    {γ : ℝ → M} {s : Set ℝ} (hs : IsPreconnected s) {v : Π t, TangentSpace I (γ t)}
    (hv : ContinuousOn (fun t ↦ (⟨γ t, v t⟩ : TangentBundle I M)) s)
    (hγ : ∀ t ∈ interior s, HasMFDerivAt 𝓘(ℝ) I γ t ((1 : ℝ →L[ℝ] ℝ).smulRight (v t)))
    {σ τ : Π x, V x} (hcσ : ContinuousOn ((T% σ) ∘ γ) s)
    (hcτ : ContinuousOn ((T% τ) ∘ γ) s)
    (hdσ : ∀ t ∈ interior s, MDiffAt (T% σ) (γ t))
    (hdτ : ∀ t ∈ interior s, MDiffAt (T% τ) (γ t))
    (hD : ∀ᵐ t, t ∈ interior s → D σ (γ t) (v t) = D τ (γ t) (v t))
    {a : ℝ} (ha : a ∈ s) (hinit : σ (γ a) = τ (γ a)) : ∀ t ∈ s, σ (γ t) = τ (γ t) := by
  have hvel (t : ℝ) (ht : t ∈ interior s) : (velocity I γ t).2 = v t := by
    have h := congrArg (fun A : ℝ →L[ℝ] TangentSpace I (γ t) ↦ A 1) (hγ t ht).mfderiv
    exact h.trans (by simp)
  have hcγ : ContinuousOn γ s :=
    (continuous_proj E (TangentSpace I)).comp_continuousOn hv
  apply D.eqOn_comp_of_covariantDerivative_eq_of_eventually_le hs hcγ
    (fun t ht ↦ (hγ t ht).mdifferentiableAt) _ hcσ hcτ hdσ hdτ _ ha hinit
  · intro o ho
    have h := D.continuousWithinAt_connectionCoeff_apply (hv o ho)
    obtain ⟨K, hK⟩ := h.nnnorm.tendsto.isBoundedUnder_le
    refine ⟨K, ?_⟩
    filter_upwards [hK.filter_mono (nhdsWithin_mono o interior_subset),
      self_mem_nhdsWithin] with t ht hts
    rwa [hvel t hts]
  · filter_upwards [hD] with t hDt ht
    simpa only [hvel t ht] using hDt ht

/-- Equal material derivatives and one common value determine the same section on a
worldline. The integral curve is used only on its time set. Its velocity field need only
be continuous along that curve. -/
theorem _root_.IsMIntegralCurveOn.eqOn_of_covariantDerivative_eq
    [FiniteDimensional ℝ E] [T2Space M]
    {γ : ℝ → M} {U : Π x, TangentSpace I x} {s : Set ℝ} (hγ : IsMIntegralCurveOn γ U s)
    (D : CovariantDerivative I F V) [ContMDiffCovariantDerivative D 0] (hs : IsPreconnected s)
    (hU : ContinuousOn ((T% U) ∘ γ) s)
    {σ τ : Π x, V x} (hcσ : ContinuousOn ((T% σ) ∘ γ) s)
    (hcτ : ContinuousOn ((T% τ) ∘ γ) s)
    (hdσ : ∀ t ∈ interior s, MDiffAt (T% σ) (γ t))
    (hdτ : ∀ t ∈ interior s, MDiffAt (T% τ) (γ t))
    (hD : ∀ᵐ t, t ∈ interior s → D σ (γ t) (U (γ t)) = D τ (γ t) (U (γ t)))
    {a : ℝ} (ha : a ∈ s) (hinit : σ (γ a) = τ (γ a)) : ∀ t ∈ s, σ (γ t) = τ (γ t) := by
  exact D.eqOn_comp_of_covariantDerivative_eq hs hU
    (fun _ ht ↦ (hγ.isMIntegralCurveAt (mem_interior_iff_mem_nhds.mp ht)).hasMFDerivAt)
    hcσ hcτ hdσ hdτ hD ha hinit

end CovariantDerivative
