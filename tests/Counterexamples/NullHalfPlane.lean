/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import tests.Counterexamples.HalfSpace
public import tests.Counterexamples.HolderBubble

/-!
# A null boundary in a flat Lorentzian plane

In the coordinates `s = t - x` and `x` the Minkowski metric is `ds² + 2 ds dx`.
On the half-plane `s ≥ 0` the null generator of the boundary has no chronological past.
The metric components are constant on the entire model vector space, even outside the chart
target. Thus `not_isCausallyPlain` isolates boundarylessness in the metric plainness theorem.
-/

@[expose] public section

open Set Manifold Manifold.ConeStructure Bundle FiberBundle PseudoInnerProductSpace
open PseudoRiemannian
open scoped Manifold Topology

noncomputable section

namespace Counterexample.NullHalfPlane

local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "H" => EuclideanHalfSpace 2
local notation "𝓗" => 𝓡∂ 2

/-- Minkowski's form in null boundary coordinates. -/
def form : V →L[ℝ] V →L[ℝ] ℝ :=
  let s : StrongDual ℝ V := EuclideanSpace.proj 0
  let x : StrongDual ℝ V := EuclideanSpace.proj 1
  s.smulRight s + s.smulRight x + x.smulRight s

/-- The polar form in the order `(s, x)`. -/
theorem form_apply (u v : V) :
    form u v = u 0 * v 0 + u 0 * v 1 + u 1 * v 0 := rfl

/-- The constant metric on the half-plane. -/
local instance metric (p : H) : PseudoInnerProductSpace ℝ (TangentSpace 𝓗 p) :=
  ({
    pseudoInnerSL := form
    pseudoInner_conj_symm a b := by
      rw [conj_trivial, form_apply, form_apply]
      ring
    pseudoInner_nondegenerate v h := by
      have hs : form v !₂[0, 1] = 0 := h _
      have hx : form v !₂[1, 0] = 0 := h _
      simp [form_apply] at hs hx
      suffices (v : V) = 0 from this
      ext i
      fin_cases i <;> simp_all } : PseudoInnerProductSpace ℝ V)

/-- The two vectors `(1,0)` and `(1,-1)` have opposite signs. -/
local instance lorentzian : IsLorentzian 𝓗 H := by
  constructor
  intro p
  refine coindex_eq_one_of_two_signs (E := TangentSpace 𝓗 p)
    (u := !₂[1, 0]) (v := !₂[1, -1]) ?_ ?_ ?_
  · exact (by simp : Module.finrank ℝ V = 2)
  · suffices 0 < form !₂[1, 0] !₂[1, 0] from this
    norm_num [form_apply]
  · suffices form !₂[1, -1] !₂[1, -1] < 0 from this
    norm_num [form_apply]

/-- Orient by the constant timelike field `∂ₛ`. -/
def o : TimeOrientation 𝓗 H :=
  TimeOrientation.ofField (fun _ ↦ !₂[1, 0])
    ((tangentBundleModelSpaceHomeomorph 𝓗).symm.continuous.comp
      (continuous_id.prodMk continuous_const)) fun _ ↦ by
        suffices 0 < form !₂[1, 0] !₂[1, 0] from this
        norm_num [form_apply]

/-- The global frame is constant, including above the retraction of negative `s`. -/
theorem metricInChart_eq (p : H) : metricInChart 𝓗 p = fun _ ↦ form := by
  funext z
  let x := (extChartAt 𝓗 p).symm z
  have hx : x ∈ (trivializationAt V (TangentSpace 𝓗) p).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    trivial
  have hs (v : V) : (trivializationAt V (TangentSpace 𝓗) p).symm x v = v := by
    rw [← Trivialization.symmL_apply (R := ℝ) _ hx,
      TangentBundle.symmL_trivializationAt_eq_core (by trivial),
      tangentBundleCore_coordChange_model_space]
    rfl
  ext u v
  rw [metricInChart, inCoordinates_apply_eq₂ hx hx (by simp), hs, hs]
  simp
  rfl

/-- The exact chart-Lipschitz hypothesis, with constant zero. -/
theorem locallyLipschitz (p : H) :
    ∃ K, ∃ U ∈ 𝓝 (extChartAt 𝓗 p p), LipschitzOnWith K (metricInChart 𝓗 p) U := by
  rw [metricInChart_eq]
  exact ⟨0, univ, Filter.univ_mem, (LipschitzWith.const _).lipschitzOnWith⟩

/-- The null generator from the origin to the next unit of the boundary. -/
theorem causalPrec_boundary :
    o.coneStructure.CausalPrec 0 ((𝓗).symm !₂[0, 1]) := by
  have h : IsPiecewiseConeCurveOn 𝓗 1 (fun p ↦ (o.coneStructure.cone p : Set _))
      (fun t : ℝ ↦ (𝓗).symm (0 + t • !₂[0, 1])) (Icc 0 1) := by
    refine HalfSpace.affine ordConnected_Icc (fun t _ ↦ by simp) fun t _ ↦ ?_
    let p : H := (𝓗).symm (0 + t • !₂[0, 1])
    have he : (!₂[1, 0] : V) ∈ o.timecone p := by
      suffices 0 < form !₂[1, 0] !₂[1, 0] from ⟨this, this⟩
      norm_num [form_apply]
    refine (o.mem_coneStructure_cone_iff (v := !₂[0, 1]) he).2 ?_
    suffices (0 ≤ form !₂[0, 1] !₂[0, 1] ∧ (!₂[0, 1] : V) ≠ 0) ∧
        0 < form !₂[0, 1] !₂[1, 0] from this
    refine ⟨⟨by norm_num [form_apply], fun he ↦ ?_⟩, by norm_num [form_apply]⟩
    simpa using congrArg (fun v : V ↦ v 1) he
  refine ⟨_, h.isCausalCurveOn, ?_, by simp⟩
  rw [zero_smul, add_zero]
  exact (𝓗).left_inv (0 : H)

/-- The first coordinate of every future timelike vector is positive. -/
theorem pos_of_timelike (p : H) (v : TangentSpace 𝓗 p) (hv : v ∈ o.coneStructure.timelike.cone p) :
    0 < (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) v := by
  let w : V := v
  suffices 0 < w 0 from this
  have ht : 0 < form w w ∧ 0 < form w !₂[1, 0] :=
    o.interior_coneStructure_cone_subset p (o.coneStructure.timelike_cone_subset_interior p hv)
  simp [form_apply] at ht
  by_contra! h
  nlinarith [mul_nonpos_of_nonpos_of_nonneg h ht.2.le, sq_nonneg (w 0)]

/-- A timelike curve cannot end at the null boundary. -/
theorem chronoPast_eq_empty {q : H} (hq : q.val 0 = 0) :
    o.coneStructure.chronoPast {q} = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp ↦ ?_
  obtain ⟨γ, hγ, rfl, rfl⟩ := o.coneStructure.mem_chronoPast_singleton.1 hp
  have h : (γ 0).val 0 < (γ 1).val 0 :=
    HalfSpace.strictMonoOn hγ.isCausalCurveOn_timelike (EuclideanSpace.proj 0) pos_of_timelike
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one
  exact (γ 0).2.not_gt (h.trans_eq hq)

/-- Boundarylessness is forced in
`TimeOrientation.isCausallyPlain_coneStructure_of_locallyLipschitz`. The start of the null
segment lies outside the closure of the chronological past of its end. -/
theorem not_isCausallyPlain : ¬ o.coneStructure.IsCausallyPlain := by
  intro hp
  have h := hp.mem_closure_chronoPast causalPrec_boundary
  rw [chronoPast_eq_empty (by simp [modelWithCornersEuclideanHalfSpace_symm_apply]),
    closure_empty] at h
  exact h

/-- With the computed chart regularity, plainness would follow from boundarylessness. -/
theorem not_boundaryless : ¬ BoundarylessManifold 𝓗 H := by
  intro h
  exact not_isCausallyPlain
    (o.isCausallyPlain_coneStructure_of_locallyLipschitz locallyLipschitz)

end Counterexample.NullHalfPlane
