/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.Instances.Sign
public import PseudoRiemannian.ToMathlib.Analysis.Calculus.ContDiff.RCLike
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.MFDeriv.Tangent
public import PseudoRiemannian.ToMathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import PseudoRiemannian.ToMathlib.Topology.Algebra.Module.Alternating.Determinant

/-!
# Maps read in charts

A map between manifolds, read between two extended charts, carries chart readings of sets onto
chart readings of images, is injective where the map is, and has as derivative within the model
range the tangent coordinate changes around the tangent map. These are the facts that move chart
integrals and chart measures across charts and maps.

## Main statements

* `Manifold.image_extChartAt_comp_comp_symm`, `Manifold.injOn_extChartAt_comp_comp_symm`,
  `Manifold.hasFDerivWithinAt_extChartAt_comp_comp_symm`: a map read between two charts.
* `Manifold.image_extChartAt_comp_symm`, `Manifold.injOn_extChartAt_comp_symm`,
  `Manifold.hasFDerivWithinAt_extChartAt_comp_symm`: a chart transition.
* `Manifold.det_tangentCoordChange_conj`, `Manifold.isInvertible_tangentCoordChange`: the
  determinant is invariant under the coordinate changes, which are invertible.
* `IsOpen.measurableSet_extChartAt_target_inter`,
  `Manifold.measurableSet_extChartAt_target_inter_preimage`: readings of open and closed sets are
  measurable; `Manifold.isLindelof_extChartAt_source`: chart domains are Lindelöf when the model
  is second countable.
-/

@[expose] public section

open Set MeasureTheory Module Function
open scoped Manifold

noncomputable section

section Chart

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners 𝕜 E' H')
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- A map `f` read between the chart at `x` and the chart at `y` carries the reading of `A` onto
the reading of `f '' A`, for `A` inside the chart domain at `x` and the preimage of that at `y`. -/
theorem Manifold.image_extChartAt_comp_comp_symm (f : M → N) {x : M} {y : N} {A : Set M}
    (hA : A ⊆ (extChartAt I x).source ∩ f ⁻¹' (extChartAt J y).source) :
    (extChartAt J y ∘ f ∘ (extChartAt I x).symm) ''
        ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' A) =
      (extChartAt J y).target ∩ (extChartAt J y).symm ⁻¹' (f '' A) := by
  ext v
  constructor
  · rintro ⟨z, ⟨-, hz⟩, rfl⟩
    refine ⟨(extChartAt J y).map_source (hA hz).2, ?_⟩
    rw [mem_preimage, comp_apply, comp_apply, (extChartAt J y).left_inv (hA hz).2]
    exact mem_image_of_mem f hz
  · rintro ⟨hv, a, ha, hfa⟩
    refine ⟨extChartAt I x a, ⟨(extChartAt I x).map_source (hA ha).1, ?_⟩, ?_⟩
    · rw [mem_preimage, (extChartAt I x).left_inv (hA ha).1]
      exact ha
    · rw [comp_apply, comp_apply, (extChartAt I x).left_inv (hA ha).1, hfa,
        (extChartAt J y).right_inv hv]

/-- A map injective on `A`, read between the chart at `x` and the chart at `y`, is injective on
the reading of `A`. -/
theorem Manifold.injOn_extChartAt_comp_comp_symm {f : M → N} {A : Set M} (hf : InjOn f A)
    (x : M) {y : N} (hA : A ⊆ f ⁻¹' (extChartAt J y).source) :
    InjOn (extChartAt J y ∘ f ∘ (extChartAt I x).symm)
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' A) :=
  fun _ h₁ _ h₂ h ↦ (extChartAt I x).symm.injOn h₁.1 h₂.1
    (hf h₁.2 h₂.2 ((extChartAt J y).injOn (hA h₁.2) (hA h₂.2) h))

/-- The chart transition from `a` to `b` carries the reading of `A` in the chart at `a` onto its
reading in the chart at `b`, for `A` inside both chart domains. -/
theorem Manifold.image_extChartAt_comp_symm {a b : M} {A : Set M}
    (hA : A ⊆ (extChartAt I a).source ∩ (extChartAt I b).source) :
    (extChartAt I b ∘ (extChartAt I a).symm) ''
        ((extChartAt I a).target ∩ (extChartAt I a).symm ⁻¹' A) =
      (extChartAt I b).target ∩ (extChartAt I b).symm ⁻¹' A :=
  (Manifold.image_extChartAt_comp_comp_symm I I id hA).trans (by rw [image_id])

/-- The chart transition from `a` to `b` is injective where it is defined. -/
theorem Manifold.injOn_extChartAt_comp_symm (a b : M) :
    InjOn (extChartAt I b ∘ (extChartAt I a).symm)
      ((extChartAt I a).target ∩ (extChartAt I a).symm ⁻¹' (extChartAt I b).source) :=
  Manifold.injOn_extChartAt_comp_comp_symm I I (injOn_id _) a subset_rfl

/-- The chart transition from `a` to `b` has derivative `tangentCoordChange I a b` within the
model range, at every point where it is defined. -/
theorem Manifold.hasFDerivWithinAt_extChartAt_comp_symm [IsManifold I 1 M] {a b : M} {y : E}
    (hy : y ∈ (extChartAt I a).target ∩ (extChartAt I a).symm ⁻¹' (extChartAt I b).source) :
    HasFDerivWithinAt (extChartAt I b ∘ (extChartAt I a).symm)
      (tangentCoordChange I a b ((extChartAt I a).symm y)) (range I) y := by
  simpa only [(extChartAt I a).right_inv hy.1] using
    hasFDerivWithinAt_tangentCoordChange (I := I) ⟨(extChartAt I a).map_target hy.1, hy.2⟩

/-- Conjugating by the chart transition at `z` preserves the determinant. -/
theorem Manifold.det_tangentCoordChange_conj [IsManifold I 1 M] {b z : M}
    (hz : z ∈ (extChartAt I b).source) (L : E →L[𝕜] E) :
    ((tangentCoordChange I b z z).comp (L.comp (tangentCoordChange I z b z))).det = L.det := by
  have hinv : (tangentCoordChange I z b z).comp (tangentCoordChange I b z z) =
      ContinuousLinearMap.id 𝕜 E := by
    ext v
    rw [ContinuousLinearMap.comp_apply,
      tangentCoordChange_comp ⟨⟨hz, mem_extChartAt_source z⟩, hz⟩, tangentCoordChange_self hz,
      ContinuousLinearMap.id_apply]
  have hdet := congrArg ContinuousLinearMap.det hinv
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
    ContinuousLinearMap.coe_id, LinearMap.det_id] at hdet ⊢
  linear_combination (LinearMap.det (L : E →ₗ[𝕜] E)) * hdet

/-- The reading of an open set in a chart is measurable in the model. -/
theorem IsOpen.measurableSet_extChartAt_target_inter [MeasurableSpace E] [OpensMeasurableSpace E]
    {U : Set M} (hU : IsOpen U) (x : M) :
    MeasurableSet ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U) := by
  obtain ⟨V, hV, hVU⟩ := continuousOn_iff'.1 (continuousOn_extChartAt_symm (I := I) x) U hU
  rw [inter_comm, hVU, extChartAt_target I x]
  exact hV.measurableSet.inter
    (((chartAt H x).open_target.preimage I.continuous_symm).measurableSet.inter
      I.isClosed_range.measurableSet)

/-- A map differentiable at `w`, read between the chart at `x` and the chart at `y`, has
derivative `tangentCoordChange J (f w) y (f w) ∘ mfderiv f w ∘ tangentCoordChange I x w w`. -/
theorem Manifold.hasFDerivWithinAt_extChartAt_comp_comp_symm [IsManifold I 1 M] [IsManifold J 1 N]
    {f : M → N} {x : M} {y : N} {z : E} (hz : z ∈ (extChartAt I x).target)
    (hf : MDifferentiableAt I J f ((extChartAt I x).symm z))
    (hy : f ((extChartAt I x).symm z) ∈ (extChartAt J y).source) :
    HasFDerivWithinAt (extChartAt J y ∘ f ∘ (extChartAt I x).symm)
      ((tangentCoordChange J (f ((extChartAt I x).symm z)) y (f ((extChartAt I x).symm z))).comp
        ((mfderiv I J f ((extChartAt I x).symm z)).comp
          (tangentCoordChange I x ((extChartAt I x).symm z) ((extChartAt I x).symm z))))
      (range I) z := by
  have hy' : f ((extChartAt I x).symm z) ∈ (chartAt H' y).source := by
    rwa [← extChartAt_source (I := J)]
  rw [← mfderivWithin_extChartAt_symm hz, ← mfderiv_chartAt_eq_tangentCoordChange hy']
  exact hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 <|
    (hasMFDerivAt_extChartAt hy').comp_hasMFDerivWithinAt (f := f ∘ (extChartAt I x).symm) z
    (hf.hasMFDerivAt.comp_hasMFDerivWithinAt z
      (mdifferentiableWithinAt_extChartAt_symm hz).hasMFDerivWithinAt)

/-- A tangent coordinate change at a point of both chart domains is invertible. -/
theorem Manifold.isInvertible_tangentCoordChange [IsManifold I 1 M] {a b p : M}
    (hp : p ∈ (extChartAt I a).source ∩ (extChartAt I b).source) :
    (tangentCoordChange I a b p).IsInvertible :=
  ⟨ContinuousLinearEquiv.equivOfInverse (tangentCoordChange I a b p) (tangentCoordChange I b a p)
    (fun _ ↦ (tangentCoordChange_comp ⟨hp, hp.1⟩).trans (tangentCoordChange_self hp.1))
    fun _ ↦ (tangentCoordChange_comp ⟨⟨hp.2, hp.1⟩, hp.2⟩).trans (tangentCoordChange_self hp.2),
    rfl⟩

/-- At `p` in the chart domain at `x` with `f p` in that at `y`, `mfderiv f p` between the tangent
coordinate changes is the within derivative of `f` read between the two charts. -/
theorem Manifold.tangentCoordChange_mfderiv_apply [IsManifold I 1 M] [IsManifold J 1 N]
    {f : M → N} {x p : M} {y : N}
    (hp : p ∈ (extChartAt I x).source) (hf : MDifferentiableAt I J f p)
    (hfp : f p ∈ (extChartAt J y).source) (w : E) :
    tangentCoordChange J (f p) y (f p) (mfderiv I J f p (tangentCoordChange I x p p w)) =
      fderivWithin 𝕜 (extChartAt J y ∘ f ∘ (extChartAt I x).symm) (range I)
        (extChartAt I x p) w := by
  have h := Manifold.hasFDerivWithinAt_extChartAt_comp_comp_symm I J (f := f) (y := y)
    ((extChartAt I x).map_source hp) (by rwa [(extChartAt I x).left_inv hp])
    (by rwa [(extChartAt I x).left_inv hp])
  rw [(extChartAt I x).left_inv hp] at h
  exact (DFunLike.congr_fun (h.fderivWithin (I.uniqueDiffOn _
    (extChartAt_target_subset_range x ((extChartAt I x).map_source hp)))) w).symm

/-- If `mfderiv f p` read between the tangent coordinate changes of the charts at `x` and `y` is
an isomorphism `e`, then `mfderiv f p` is invertible. -/
theorem Manifold.isInvertible_mfderiv_of_apply_eq [IsManifold I 1 M] [IsManifold J 1 N]
    {f : M → N} {x p : M} {y : N}
    (hp : p ∈ (extChartAt I x).source) (hfp : f p ∈ (extChartAt J y).source) {e : E ≃L[𝕜] E'}
    (he : ∀ w, tangentCoordChange J (f p) y (f p) (mfderiv I J f p (tangentCoordChange I x p p w)) =
      e w) : (mfderiv I J f p).IsInvertible := by
  have hp' : p ∈ (extChartAt I x).source ∩ (extChartAt I p).source :=
    ⟨hp, mem_extChartAt_source p⟩
  have hfp' : f p ∈ (extChartAt J y).source ∩ (extChartAt J (f p)).source :=
    ⟨hfp, mem_extChartAt_source (f p)⟩
  have h1 : ∀ v, mfderiv I J f p v =
      tangentCoordChange J y (f p) (f p) (e (tangentCoordChange I p x p v)) := fun v ↦
    (congrArg (mfderiv I J f p) ((tangentCoordChange_comp ⟨⟨hp'.2, hp'.1⟩, hp'.2⟩).trans
      (tangentCoordChange_self hp'.2)).symm).trans
      (((tangentCoordChange_comp ⟨⟨hfp'.2, hfp'.1⟩, hfp'.2⟩).trans
        (tangentCoordChange_self hfp'.2)).symm.trans
        (congrArg (tangentCoordChange J y (f p) (f p)) (he _)))
  have heq : mfderiv I J f p = ((tangentCoordChange J y (f p) (f p)).comp
      ((e : E →L[𝕜] E').comp (tangentCoordChange I p x p)) : E →L[𝕜] E') :=
    ContinuousLinearMap.ext h1
  rw [heq]
  exact (Manifold.isInvertible_tangentCoordChange J ⟨hfp'.1, hfp'.2⟩).comp
    ((ContinuousLinearMap.isInvertible_equiv (f := e)).comp
      (Manifold.isInvertible_tangentCoordChange I ⟨hp'.2, hp'.1⟩))

/-- A chart domain is Lindelöf when the model is second countable. -/
theorem Manifold.isLindelof_extChartAt_source [SecondCountableTopology E] (x : M) :
    IsLindelof (extChartAt I x).source := by
  rw [← (extChartAt I x).symm_image_target_eq_source]
  exact (HereditarilyLindelofSpace.isLindelof _).image_of_continuousOn
    (continuousOn_extChartAt_symm x)


include I in
/-- A Lindelöf set of a manifold over a second countable model is hereditarily Lindelöf: it lies
in countably many chart domains, each homeomorphic to a subset of the model. -/
theorem Manifold.isLindelof_of_subset [SecondCountableTopology E] {S T : Set M}
    (hS : IsLindelof S) (hT : T ⊆ S) : IsLindelof T := by
  obtain ⟨t, ht, -, hSt⟩ := hS.elim_nhds_subcover (fun x ↦ (extChartAt I x).source)
    fun x _ ↦ extChartAt_source_mem_nhds x
  have hTt : T = ⋃ x ∈ t, (extChartAt I x).symm '' (extChartAt I x '' (T ∩
      (extChartAt I x).source)) := by
    refine Subset.antisymm (fun p hp ↦ ?_) (iUnion₂_subset fun x _ ↦ ?_)
    · obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.1 (hSt (hT hp))
      exact mem_iUnion₂.2 ⟨x, hx, by
        rw [(extChartAt I x).symm_image_image_of_subset_source inter_subset_right]
        exact ⟨hp, hpx⟩⟩
    · rw [(extChartAt I x).symm_image_image_of_subset_source inter_subset_right]
      exact inter_subset_left
  rw [hTt]
  exact ht.isLindelof_biUnion fun x _ ↦
    (HereditarilyLindelofSpace.isLindelof _).image_of_continuousOn
    ((continuousOn_extChartAt_symm x).mono (by
      rintro _ ⟨p, hp, rfl⟩
      exact (extChartAt I x).map_source hp.2))

/-- The reading of `O ∩ f ⁻¹' K` in a chart is measurable in the model, for `O` open, `f`
continuous on `O` and `K` closed. -/
theorem Manifold.measurableSet_extChartAt_target_inter_preimage [MeasurableSpace E] [BorelSpace E]
    {X : Type*} [TopologicalSpace X] {f : M → X} {K : Set X} (hK : IsClosed K) {O : Set M}
    (hO : IsOpen O) (hf : ContinuousOn f O) (x : M) :
    MeasurableSet ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (O ∩ f ⁻¹' K)) := by
  have hc : ContinuousOn (f ∘ (extChartAt I x).symm)
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' O) :=
    hf.comp ((continuousOn_extChartAt_symm x).mono inter_subset_left) fun _ hz ↦ hz.2
  obtain ⟨u, hu, hue⟩ := continuousOn_iff_isClosed.1 hc K hK
  have h : (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (O ∩ f ⁻¹' K) =
      u ∩ ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' O) := by
    rw [← hue]
    ext z
    simp only [mem_inter_iff, mem_preimage, comp_apply]
    tauto
  rw [h]
  exact hu.measurableSet.inter (hO.measurableSet_extChartAt_target_inter I x)

end Chart
