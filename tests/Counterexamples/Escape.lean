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
On the whole line translation tests closedness of the constraint, compactness of the
initial data and the need for an exit when time is unbounded.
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

open Projection

/-- On the line, unit translation through any starting point is defined for all time. -/
theorem translation (x t : ℝ) :
    t ∈ maximalIntegralCurveDomain dt₁ x ∧ maximalIntegralCurve dt₁ x t = x + t := by
  have hg : IsMIntegralCurve (fun u ↦ x + u) dt₁ :=
    fun u ↦ hasMFDerivAt_iff_hasFDerivAt.mpr ((hasDerivAt_id' u).const_add x).hasFDerivAt
  obtain ⟨hd, he⟩ := eqOn_maximalIntegralCurve contMDiff_dt₁ isPreconnected_univ
    (mem_univ 0) (add_zero x) (hg.isMIntegralCurveOn univ)
  exact ⟨hd (mem_univ t), he (mem_univ t)⟩

/-- Dropping closedness loses the first exit point. Even with a complete field, a
singleton initial set and an exit at time one, the reached set is half-open. -/
theorem open_constraint :
    let A := Iio (1 : ℝ)
    (∃ t ∈ maximalIntegralCurveDomain dt₁ 0, 0 ≤ t ∧ maximalIntegralCurve dt₁ 0 t ∉ A) ∧
      ¬ IsCompact ((fun p : ℝ × ℝ ↦ maximalIntegralCurve dt₁ p.2 p.1) ''
        {p | p ∈ Ici 0 ×ˢ ({0} : Set ℝ) ∧ p.1 ∈ maximalIntegralCurveDomain dt₁ p.2 ∧
          MapsTo (maximalIntegralCurve dt₁ p.2) (Icc 0 p.1) A}) := by
  have he (t : ℝ) : maximalIntegralCurve dt₁ 0 t = t := (translation 0 t).2.trans (zero_add t)
  refine ⟨⟨1, (translation 0 1).1, zero_le_one, by rw [he]; exact lt_irrefl _⟩, fun hc ↦ ?_⟩
  apply (zero_lt_one : (0 : ℝ) < 1).not_ge
  refine isCompact_Ico_iff.mp (Eq.mp (congrArg IsCompact ?_) hc)
  ext y
  constructor
  · rintro ⟨⟨t, x⟩, ⟨⟨ht, hx⟩, -, hs⟩, rfl⟩
    obtain rfl : x = 0 := hx
    exact ⟨(ht : 0 ≤ t).trans (he t).ge, hs (right_mem_Icc.mpr ht)⟩
  · intro hy
    refine ⟨(y, 0), ⟨⟨hy.1, rfl⟩, (translation 0 y).1, ?_⟩, he y⟩
    intro s hs
    rw [he]
    exact hs.2.trans_lt hy.2

/-- Every point of the closed negative half-line exits under unit translation.
With all these points as initial data the reached set is already unbounded at time zero. -/
theorem noncompact_initial_data :
    let A := Iic (0 : ℝ)
    (∀ x ∈ A, ∃ t ∈ maximalIntegralCurveDomain dt₁ x, 0 ≤ t ∧ maximalIntegralCurve dt₁ x t ∉ A) ∧
      ¬ IsCompact ((fun p : ℝ × ℝ ↦ maximalIntegralCurve dt₁ p.2 p.1) ''
        {p | p ∈ Ici 0 ×ˢ A ∧ p.1 ∈ maximalIntegralCurveDomain dt₁ p.2 ∧
          MapsTo (maximalIntegralCurve dt₁ p.2) (Icc 0 p.1) A}) := by
  refine ⟨fun x hx ↦ ⟨1 - x, (translation x _).1, sub_nonneg.mpr (hx.trans zero_le_one), ?_⟩,
    fun hc ↦ not_bddBelow_Iic (0 : ℝ) (hc.bddBelow.mono ?_)⟩
  · rw [(translation x _).2, add_sub_cancel, mem_Iic]
    exact zero_lt_one.not_ge
  intro x hx
  refine ⟨(0, x), ⟨⟨le_rfl, hx⟩, (translation x 0).1, ?_⟩, maximalIntegralCurve_zero _ _⟩
  intro s hs
  rw [le_antisymm hs.2 hs.1, maximalIntegralCurve_zero]
  exact hx

/-- A closed constraint admitting a forward orbit that never exits can already
produce an unbounded set from one initial point. -/
theorem no_exit :
    (∀ t : ℝ, t ∈ maximalIntegralCurveDomain dt₁ 0) ∧
      ¬ IsCompact ((fun p : ℝ × ℝ ↦ maximalIntegralCurve dt₁ p.2 p.1) ''
        {p | p ∈ Ici 0 ×ˢ ({0} : Set ℝ) ∧ p.1 ∈ maximalIntegralCurveDomain dt₁ p.2 ∧
          MapsTo (maximalIntegralCurve dt₁ p.2) (Icc 0 p.1) univ}) := by
  refine ⟨fun t ↦ (translation 0 t).1, fun hc ↦ not_bddAbove_Ici (0 : ℝ) (hc.bddAbove.mono ?_)⟩
  intro t ht
  exact ⟨(t, 0), ⟨⟨ht, rfl⟩, (translation 0 t).1, mapsTo_univ _ _⟩,
    (translation 0 t).2.trans (zero_add t)⟩

open CurveLength in
/-- For translation towards the missing point of the open ray, the bounded-time
compactness criterion fails precisely at and after the first excluded time. -/
theorem compact_iff_before_one (T : ℝ) :
    let x : U := ⟨0, zero_lt_one⟩
    IsCompact ((fun p : ℝ × U ↦ maximalIntegralCurve unit p.2 p.1) ''
      {p | p ∈ Icc 0 T ×ˢ ({x} : Set U) ∧ p.1 ∈ maximalIntegralCurveDomain unit p.2 ∧
        MapsTo (maximalIntegralCurve unit p.2) (Icc 0 p.1) univ}) ↔ T < 1 := by
  intro x
  have hd : maximalIntegralCurveDomain unit x = Iio 1 := open_ray.1
  refine (isCompact_image_maximalIntegralCurve_iff (K := {x}) (smooth_unit.of_le (by norm_num))
    (isTangentToBoundary_of_boundaryless _) isCompact_singleton isClosed_univ T).trans ?_
  constructor
  · intro h
    refine lt_of_not_ge fun ht ↦ h x rfl 1 ⟨zero_lt_one, ht⟩ ?_ (mapsTo_univ _ _)
    rw [hd, inter_comm]
    rfl
  · rintro ht y (rfl : y = x) b hb he -
    have hm : b ∈ maximalIntegralCurveDomain unit x ∩ Ici 0 := by
      rw [hd]
      exact ⟨hb.2.trans_lt ht, hb.1.le⟩
    exact (he.subset hm).2.false

open Lean in
run_cmd do
  for n in [``tendsto_maximalIntegralCurve_cocompact, ``tendsto_maximalIntegralCurve_cocompact_iff,
      ``exists_maximalIntegralCurve_endpoint_of_notMem,
      ``eventually_mem_maximalIntegralCurveDomain_and_mem,
      ``isCompact_image_maximalIntegralCurve_iff,
      ``isCompact_image_maximalIntegralCurve_of_forall_exit,
      ``translation, ``open_constraint, ``noncompact_initial_data, ``no_exit,
      ``compact_iff_before_one,
      ``CovariantDerivative.velocity_maximalGeodesic,
      ``CovariantDerivative.exists_geodesicDomain_endpoint_of_notMem,
      ``open_ray, ``incomplete_model, ``closed_half_line] do
    for dep in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains dep do
        throwError "{n} depends on {dep}"

end Counterexample.Escape
