/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.GeodesicEscape
import tests.Counterexamples.CurveLength
import tests.Counterexamples.IncompleteFlow
import tests.Counterexamples.Projection
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-!
# Sharpness of the escape lemma

Translation on the open ray reaches the missing end in unit time. On the closed half-line
a transverse field can start at the boundary with no past. A smooth vector field on an
incomplete model space can have a singleton maximal domain even without boundary.
-/

open Filter Set Manifold
open scoped Manifold Topology ContDiff

namespace Counterexample.Escape

open CurveLength in
/-- The maximal orbit through zero on `(-∞,1)` escapes every compact set at time one,
although the coordinate velocity has constant norm one. -/
theorem open_ray :
    let p : U := ⟨0, zero_lt_one⟩
    maximalIntegralCurveDomain unit p = Iio 1 ∧
      Tendsto (maximalIntegralCurve unit p) (𝓝[<] 1) (cocompact U) := by
  let p : U := ⟨0, zero_lt_one⟩
  have hv : CMDiff 1 (T% unit) := smooth_unit.of_le (by norm_num)
  obtain ⟨γ, hg, he, hlim⟩ := reaches_endpoint
  obtain ⟨hsub, heq⟩ := eqOn_maximalIntegralCurve hv isPreconnected_Iio (mem_Iio.mpr zero_lt_one)
    (x := p) (Subtype.ext (he 0 zero_lt_one)) hg
  have h1 : (1 : ℝ) ∉ maximalIntegralCurveDomain unit p := by
    intro h
    have hc := (isMIntegralCurveOn_maximalIntegralCurve hv p).continuousOn 1 h
    have ht := continuous_subtype_val.continuousAt.comp_continuousWithinAt (hc.mono hsub)
    have hval : (maximalIntegralCurve unit p 1).val = 1 :=
      tendsto_nhds_unique ht (hlim.congr' (eventually_mem_nhdsWithin.mono fun t ht ↦
        congrArg Subtype.val (heq ht).symm))
    exact (mem_Iio.mp (maximalIntegralCurve unit p 1).2).ne hval
  have hd : maximalIntegralCurveDomain unit p = Iio 1 := by
    refine Subset.antisymm (fun t ht ↦ lt_of_not_ge fun h ↦ h1 ?_) hsub
    exact (ordConnected_maximalIntegralCurveDomain unit p).out
      (zero_mem_maximalIntegralCurveDomain _ _) ht ⟨zero_le_one, h⟩
  exact ⟨hd, hd ▸ (tendsto_maximalIntegralCurve_cocompact_iff hv
    (isTangentToBoundary_of_boundaryless _)).mpr h1⟩

open IncompleteFlow in
/-- Without completeness of the model space the time gap to excluded times may vanish
even for the constant family of orbit points at time zero. -/
theorem incomplete_model :
    ContMDiff 𝓘(ℝ, c₀₀) 𝓘(ℝ, c₀₀).tangent 1 (T% field) ∧ IsTangentToBoundary field ∧
    (∀ᶠ t : ℝ in 𝓝[>] 0, t ∉ maximalIntegralCurveDomain field 0) ∧
      ¬ Tendsto (fun _ : ℝ ↦ maximalIntegralCurve field 0 0) (𝓝[>] 0) (cocompact c₀₀) := by
  refine ⟨incomplete_flow.1, incomplete_flow.2.1, ?_, fun h ↦ ?_⟩
  · rw [domain_zero]
    exact eventually_mem_nhdsWithin.mono fun _ ht ↦ (mem_Ioi.mp ht).ne'
  · obtain ⟨_, hx⟩ := (hasBasis_cocompact.tendsto_right_iff.mp h {0} isCompact_singleton).exists
    exact hx (maximalIntegralCurve_zero _ _)

open Projection Manifold.ConeStructure in
/-- A smooth field on a complete model space can have excluded past times arbitrarily
near the initial time if it is transverse to the boundary. -/
theorem closed_half_line :
    CMDiff 1 (T% dtH) ∧ ¬ IsTangentToBoundary dtH ∧
    (∀ᶠ t : ℝ in 𝓝[<] 0, t ∉ maximalIntegralCurveDomain dtH 0) ∧
      ¬ Tendsto (fun _ : ℝ ↦ maximalIntegralCurve dtH 0 0) (𝓝[<] 0)
        (cocompact (EuclideanHalfSpace 1)) := by
  have : T2Space (EuclideanHalfSpace 1) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 1) // 0 ≤ x 0})
  refine ⟨contMDiff_dtH, halfLine_not_isTangentToBoundary.2, ?_, fun h ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht
    intro hm
    have h0 := zero_mem_maximalIntegralCurveDomain dtH 0
    have hc := (isTimelikeCurveOn_maximalIntegralCurve contMDiff_dtH
      dtH_mem_timelike 0).isCausalCurveOn
    have he (s : ℝ) (hs : s ∈ maximalIntegralCurveDomain dtH 0) (hs0 : s ≤ 0) :
        maximalIntegralCurve dtH 0 s = 0 := by
      have hle := halfLine_le hs0 (hc.mono
        ((ordConnected_maximalIntegralCurveDomain dtH 0).out hs h0) ordConnected_Icc)
      rw [maximalIntegralCurve_zero] at hle
      apply Subtype.ext
      ext i
      rw [Subsingleton.elim i (0 : Fin 1)]
      exact le_antisymm hle (maximalIntegralCurve dtH 0 s).2
    have hsub := (ordConnected_maximalIntegralCurveDomain dtH 0).out hm h0
    obtain ⟨u, hu, hne⟩ := (hc.mono hsub ordConnected_Icc).exists_ne ht
    exact hne ((he u (hsub hu) hu.2).trans (he t hm (mem_Iio.mp ht).le).symm)
  · obtain ⟨_, hx⟩ := (hasBasis_cocompact.tendsto_right_iff.mp h {0} isCompact_singleton).exists
    exact hx (maximalIntegralCurve_zero _ _)

open Lean in
run_cmd do
  for n in [``tendsto_maximalIntegralCurve_cocompact, ``tendsto_maximalIntegralCurve_cocompact_iff,
      ``exists_maximalIntegralCurve_endpoint_of_notMem,
      ``CovariantDerivative.velocity_maximalGeodesic,
      ``CovariantDerivative.exists_geodesicDomain_endpoint_of_notMem,
      ``open_ray, ``incomplete_model, ``closed_half_line] do
    for dep in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains dep do
        throwError "{n} depends on {dep}"

end Counterexample.Escape
