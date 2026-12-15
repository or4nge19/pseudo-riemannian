/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.TimeSeparationComparison
public import tests.Counterexamples.SqrtCylinder
public import tests.Counterexamples.HolderBubble

/-!
# Infinite separation on the flat cylinder with periodic time

Use the translation atlas of `Counterexample.SqrtCylinder`, now with the periodic
coordinate timelike. For any two points, sufficiently many windings make their
lifted displacement future timelike. Thus every pair has infinite separation.
-/

@[expose] public section

noncomputable section

open Set Filter Manifold Manifold.ConeStructure PseudoRiemannian TimeOrientation
open PseudoInnerProductSpace Counterexample.SqrtCylinder
open scoped Manifold Topology ContDiff ENNReal

namespace Counterexample.ViciousCylinder

local notation "P" => ℝ × ℝ
local notation "X" => ℝ × AddCircle (1 : ℝ)
local notation "I" => 𝓘(ℝ, P)
local notation "T" => ((0, 1) : P)

attribute [local instance] SqrtCylinder.charts SqrtCylinder.smooth PseudoInnerProductSpace.prodDiff

/-- Reverse the sign of the standard plane form so the periodic factor is time. -/
local instance metric (x : X) : PseudoInnerProductSpace ℝ (TangentSpace I x) :=
  rescale (V := P) (-1)

/-- The square of a vector is periodic speed squared minus spatial speed squared. -/
theorem inner (x : X) (v w : P) :
    pseudoInner ℝ (E := TangentSpace I x) v w = v.2 * w.2 - v.1 * w.1 := by
  suffices -1 * pseudoInner ℝ v w = v.2 * w.2 - v.1 * w.1 from this
  rw [prodDiff_pseudoInner, Real.inner_apply, Real.inner_apply]
  ring

/-- The periodic and nonperiodic directions have opposite signs. -/
local instance lorentzian : IsLorentzian I X := by
  constructor
  intro x
  refine coindex_eq_one_of_two_signs (E := TangentSpace I x) (u := T) (v := (1, 0)) ?_ ?_ ?_
  · exact (by simp [Module.finrank_prod] : Module.finrank ℝ P = 2)
  · norm_num [inner]
  · norm_num [inner]

/-- Every transition derivative between translation charts is the identity. -/
theorem transition {x y : X} (hy : y ∈ (chartAt P x).source) :
    tangentCoordChange I y x y = ContinuousLinearMap.id ℝ P := by
  rw [tangentCoordChange_def, ext_symm, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  apply chart_deriv
  rw [← ext_symm y, (extChartAt I y).left_inv (mem_extChartAt_source _)]
  exact hy

/-- The metric components are constant on every chart. -/
local instance regular : IsContMDiffPseudoRiemannianBundle I 0 P (TangentSpace I : X → Type _) := by
  refine isContMDiffPseudoRiemannianBundle_zero_of_continuousWithinAt fun x ↦ ?_
  let G := pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I x)
  suffices hc : ContinuousOn (metricInChart I x) (extChartAt I x).target from
    hc _ (mem_extChartAt_target x)
  refine (continuousOn_const (c := (G : P →L[ℝ] P →L[ℝ] ℝ))).congr ?_
  intro z hz
  refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
  rw [metricInChart_apply_of_mem_target hz]
  have hy : (extChartAt I x).symm z ∈ (chartAt P x).source := by
    rw [← extChartAt_source («I» := I)]
    exact (extChartAt I x).map_target hz
  have hv (u : P) :
      (trivializationAt P (TangentSpace I) x).symmL ℝ ((extChartAt I x).symm z) u = u := by
    have hbase : (extChartAt I x).symm z ∈
        (trivializationAt P (TangentSpace I) x).baseSet := by simpa using hy
    have he : (trivializationAt P (TangentSpace I) x).continuousLinearMapAt ℝ
        ((extChartAt I x).symm z) u = u := by
      exact ((trivializationAt P (TangentSpace I) x).continuousLinearMapAt_apply_of_mem
        ℝ hbase (y := u)).trans (congrArg (fun L : P →L[ℝ] P ↦ L u) (transition hy))
    exact (congrArg ((trivializationAt P (TangentSpace I) x).symmL ℝ
      ((extChartAt I x).symm z)) he.symm).trans
        ((trivializationAt P (TangentSpace I) x).symmL_continuousLinearMapAt hbase u)
  rw [hv, hv]
  rfl

/-- Choose increasing periodic time. -/
def orientation : TimeOrientation I X :=
  ofField (fun _ ↦ T) (by
    refine continuous_iff_continuousAt.2 fun x ↦
      (FiberBundle.continuousAt_totalSpace _ _).2 ⟨continuousAt_id, ?_⟩
    refine (continuousAt_const (y := T)).congr ?_
    filter_upwards [(chartAt P x).open_source.mem_nhds (mem_chart_source P x)] with y hy
    exact (congrArg (fun L : P →L[ℝ] P ↦ L T) (transition hy)).symm)
    (fun x ↦ by norm_num [IsTimelike, inner])

/-- A sufficiently long positive displacement in the periodic direction gives a
timelike segment on the quotient. -/
theorem chronoLT_proj (p v : P) (h : |v.1| < v.2) :
    orientation.coneStructure.ChronoLT (proj p) (proj (p + v)) := by
  let γ := fun s : ℝ ↦ p + s • v
  have hd : ContMDiff 𝓘(ℝ) I 1 γ :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff
  have ht : ∀ t ∈ Icc (0 : ℝ) 1, (velocity I (proj ∘ γ) t).2 ∈
      orientation.coneStructure.timelike.cone ((proj ∘ γ) t) := by
    intro t _
    have hv : deriv γ t = v := by
      simpa [γ] using (((hasDerivAt_id t).smul_const v).const_add p).deriv
    rw [velocity_comp_left ((contMDiff_proj _).mdifferentiableAt (by simp))
      ((hd t).mdifferentiableAt one_ne_zero), mfderiv_proj, velocity_model_space, hv]
    apply orientation.timecone_subset_timelike
    have hu : 0 < v.2 := (abs_nonneg _).trans_lt h
    suffices IsFutureTimelike (E := TangentSpace I (proj (γ t))) T v from this
    have hs : v.1 ^ 2 < v.2 ^ 2 := sq_lt_sq.mpr (h.trans_le (le_abs_self _))
    exact ⟨lt_of_lt_of_eq (by nlinarith) (inner (proj (γ t)) v v).symm,
      lt_of_lt_of_eq (by simpa using hu) (inner (proj (γ t)) v T).symm⟩
  simpa [γ] using chronoLT_of_contMDiff zero_lt_one
    ((contMDiff_proj.of_le (by simp)).comp hd) ht

/-- All pairs are chronologically related, including each point to itself. -/
theorem totally_vicious (p q : X) : orientation.coneStructure.ChronoLT p q := by
  obtain ⟨x, rfl⟩ := surjective_proj p
  obtain ⟨y, rfl⟩ := surjective_proj q
  obtain ⟨n, hn⟩ := exists_nat_gt (|(y - x).1| - (y - x).2)
  have he : proj (0, (n : ℝ)) = 0 := by
    clear hn
    induction n with
    | zero => rw [Nat.cast_zero]; exact map_zero proj
    | succ n ih =>
      rw [Nat.cast_succ, ← zero_add (0 : ℝ), ← Prod.mk_add_mk, map_add, ih, zero_add]
      exact Prod.ext rfl (AddCircle.coe_period (1 : ℝ))
  have h := chronoLT_proj x (y - x + (0, (n : ℝ))) (by
    simp only [Prod.fst_add, Prod.snd_add, add_zero]
    linarith)
  rwa [← add_assoc, add_sub_cancel, map_add, he, add_zero] at h

/-- Isolates global hyperbolicity in `timeSeparation_lt_top`. With periodic time,
every ordered pair on the flat cylinder has infinite time separation. -/
theorem infinite :
    ¬ orientation.coneStructure.IsGloballyHyperbolic ∧
      ∀ p q, orientation.timeSeparation p q = ⊤ := by
  refine ⟨fun h ↦ h.isCausal 0 (totally_vicious 0 0).causalPrec, fun p q ↦ ?_⟩
  exact orientation.timeSeparation_eq_top_of_chronoLT_self
    (orientation.coneStructure.causalLE_refl p) (totally_vicious p p) (totally_vicious p q).causalLE

end Counterexample.ViciousCylinder
