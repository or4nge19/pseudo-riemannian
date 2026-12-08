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
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.DifferentialForm.ExtDeriv

/-!
# The integral of a density

A density on `M` is a `W`-valued function of tangent frames,
`ρ : Π x : M, (Fin n → TangentSpace I x) → W`; one obeying the `|det|` law is an oriented top form
read against any orientation (`Orientation.exists_eq_frameSign_smul`), so no density carrier is
introduced. This file owns the ONE integral (Bourbaki, *Variétés* 10.1–10.4):

* `Manifold.IsChartPartition`: a countable set of chart centres with disjoint, chart-measurable
  pieces covering a set up to chart-null sets. The centres form a set, not a sequence `ℕ → M`,
  so an empty manifold carries the empty partition.
* `Manifold.chartDensity`: a density read in the chart at `x₀`, on the chart frame of the model
  basis `finBasisOfFinrankEq`.
* `Manifold.DensityIntegrable`, `Manifold.densityIntegral`: integrability over some chart
  partition of the support, and the sum of the chart integrals (`0` unless integrable).
* `Manifold.densityIntegral_zero`, `Manifold.densityIntegrable_of_isEmpty`,
  `Manifold.densityIntegral_of_isEmpty`, `Manifold.densityIntegral_of_not_completeSpace`.
* **Well-definedness** (T1), `Manifold.densityIntegral_eq_tsum`: for a density with the `|det|`
  law, every chart partition of the support computes the integral. The route is the common
  refinement: `Manifold.setIntegral_chartDensity_eq` changes chart on a piece
  (`integral_image_eq_integral_abs_det_fderiv_smul` against `Manifold.abs_det_smul_chartDensity`),
  `Manifold.hasSum_setIntegral_chartDensity` refines one piece by a partition, and
  `Manifold.tsum_setIntegral_chartDensity_eq` exchanges the two sums (no completeness of `W`).
* **Locality** (L1b), `Manifold.densityIntegral_eq_setIntegral`: a density supported in one chart
  integrates as its chart density there, with no integrability hypothesis: an integrable density
  is integrable on every chart domain (`Manifold.integrableOn_chartDensity_target`). On the
  model space it is the integral of the density on the model basis
  (`Manifold.densityIntegral_modelSpace`).
* **Naturality** (L1c, Bourbaki 10.4.2), `Manifold.densityIntegral_comp_diffeomorph`: a `C^1`
  diffeomorphism preserves the integral. `Manifold.exists_isChartPartition_comp_diffeomorph`
  transports a chart partition along `Φ`: the preimage of the pieces lies in countably many
  Lindelöf chart domains (`Manifold.isLindelof_extChartAt_source`), covered by countably many
  charts of `M` and cut into pieces by `Manifold.exists_isChartPartition`; each piece changes
  variables across `Φ` (`Manifold.setIntegral_chartDensity_comp`,
  `Manifold.integrableOn_chartDensity_comp_iff`, the area formula through a linear equivalence of
  the model bases, `Manifold.abs_det_smul_chartDensity_eq`), measurability crosses by Lusin–Souslin
  (`Manifold.measurableSet_extChartAt_target_inter_image`) and chart-null sets by
  `addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero`
  (`Manifold.addHaar_extChartAt_target_inter_image_eq_zero`,
  `Manifold.addHaar_extChartAt_target_inter_preimage_eq_zero`). The converse direction is the same
  construction along `Φ⁻¹` (`Manifold.comp_diffeomorph_symm_comp`); the pullback keeps the `|det|`
  law (`Manifold.comp_diffeomorph_abs_det_smul`).
* Chart transitions, over any nontrivially normed field: a map `f` read between charts carries
  chart readings onto chart readings of the image (`Manifold.image_extChartAt_comp_comp_symm`), is
  injective where `f` is (`Manifold.injOn_extChartAt_comp_comp_symm`), with derivative
  `tangentCoordChange ∘ mfderiv f ∘ tangentCoordChange`
  (`Manifold.hasFDerivWithinAt_extChartAt_comp_comp_symm`); `f = id` gives the chart transition
  (`Manifold.image_extChartAt_comp_symm`, `Manifold.injOn_extChartAt_comp_symm`,
  `Manifold.hasFDerivWithinAt_extChartAt_comp_symm`), and conjugating by it keeps determinants
  (`Manifold.det_tangentCoordChange_conj`). Open sets read measurably in every chart
  (`IsOpen.measurableSet_extChartAt_target_inter`), and so does every set read measurably in one
  chart containing it (`Manifold.measurableSet_extChartAt_target_inter`), as does `O ∩ f ⁻¹' K`
  for `f` continuous on the open `O` and `K` closed
  (`Manifold.measurableSet_extChartAt_target_inter_preimage`) and `P ∩ f ⁻¹' B` for `f`
  continuous on `P` (`Manifold.measurableSet_extChartAt_target_inter_inter_preimage`). Chart-null
  sets are chart-free (`Manifold.addHaar_extChartAt_target_inter_eq_zero`) and have measurable
  chart-null hulls over a Lindelöf set (`Manifold.exists_superset_addHaar_eq_zero`); a Lindelöf
  set of a manifold is hereditarily Lindelöf (`Manifold.isLindelof_of_subset`).
* Chart readings of `C¹` maps: open neighbourhoods on which a map `C¹` at a point reads Lipschitz
  between any two charts (`Manifold.exists_isOpen_lipschitzOnWith_extChartAt`), and antilipschitz
  where its derivative is injective (`Manifold.exists_isOpen_antilipschitz_extChartAt`, corners
  included, through `ContDiffWithinAt.exists_antilipschitzWith`).
* Null sets: `C¹` maps carry chart-null sets to sets whose chart readings are `H^k`-null, `k` the
  source dimension (`Manifold.hausdorffMeasure_extChartAt_image_eq_zero`); antilipschitz readings
  pull `H^k`-null sets back to chart-null sets
  (`Manifold.addHaar_extChartAt_target_inter_inter_preimage_eq_zero`); and chart-nullness is
  local (`Manifold.addHaar_extChartAt_target_inter_eq_zero_of_forall_mem_nhds`, Lindelöf).
* Partitions and families: chart partitions inside given open sets
  (`Manifold.exists_isChartPartition_of_subset`), and up to chart-null sets
  (`Manifold.IsChartPartition.mono`); integrability read on any one chart partition
  (`Manifold.densityIntegrable_iff`); the change of variables along a map differentiable only
  within the piece, through a derivative field `D`
  (`Manifold.setIntegral_chartDensity_comp_of_hasFDerivWithinAt`,
  `Manifold.integrableOn_chartDensity_comp_iff_of_hasFDerivWithinAt`); and matched chart
  partitions of two manifolds, piece by piece, compute one integral
  (`Manifold.densityIntegrable_and_densityIntegral_eq_of_matched`).
* Derivatives across charts: a tangent coordinate change is invertible
  (`Manifold.isInvertible_tangentCoordChange`), `mfderiv` read between charts is the coordinate
  changes around it (`Manifold.tangentCoordChange_mfderiv_apply`), so its invertibility is
  chart-free (`Manifold.isInvertible_mfderiv_of_apply_eq`); an injective `mfderiv` of a map `C¹` at
  a point stays injective nearby (`ContMDiffAt.eventually_injective_mfderiv`); for a map into the
  model, `mfderiv` on the coordinate change is the within derivative of the chart reading
  (`Manifold.mfderiv_tangentCoordChange_eq_fderivWithin`,
  `Manifold.isInvertible_mfderiv_of_fderivWithin`,
  `Manifold.differentiableWithinAt_comp_extChartAt_symm`), and open sets read as neighbourhoods
  within the model range (`Manifold.extChartAt_target_inter_preimage_mem_nhdsWithin`). On a set
  where `g` is `C¹` with injective derivative, `g` pulls `H^k`-null sets back to chart-null sets,
  `k` the dimension of `M`
  (`Manifold.addHaar_extChartAt_target_inter_preimage_eq_zero_of_hausdorffMeasure`).
* Forms read in their own chart: `C¹` forms read continuously
  (`DifferentialForm.continuousAt_chartRepr_extChartAt`,
  `DifferentialForm.chartRepr_extChartAt_apply_tangentCoordChange`); an odd form vanishing off
  `K` and continuous in its chart at a point outside the interior of `K` vanishes there
  (`DifferentialForm.eq_zero_of_notMem_interior`); its twisted exterior derivative vanishes there
  too when `K` is closed and the form is `C¹`
  (`DifferentialForm.twistedExtDeriv_eq_zero_of_notMem_interior`). Evaluated on frames through
  tangent coordinate changes and inverse chart derivatives it is continuous
  (`DifferentialForm.continuousAt_apply_tangentCoordChange`,
  `DifferentialForm.continuousAt_smul_apply_inverse_fderivWithin`).
* **Chart-null sets do not count**: densities agreeing off a set Haar-null in every chart are
  integrable together (`Manifold.densityIntegrable_congr`) and, one of them with the `|det|` law,
  have one integral (`Manifold.densityIntegral_congr`).
* **Dominated convergence** (`Manifold.densityIntegrable_and_tendsto_densityIntegral`): densities
  with the `|det|` law bounded by a multiple of one integrable density and converging off a
  chart-null set have an integrable limit, whose integral is the limit of theirs (one chart
  partition of the dominating support, dominated convergence on each piece and Tannery on the sum).
* **Additivity**: the zero density is integrable (`Manifold.densityIntegrable_zero`), and a sum of
  integrable densities with the `|det|` law is integrable with the sum of the integrals
  (`Manifold.densityIntegrable_add_and_densityIntegral_add`, and over a finite set
  `Manifold.densityIntegrable_finset_sum_and_densityIntegral_finset_sum`): one chart partition of
  the union of the two partitioned supports serves all three (T1).
* Oriented top forms: `DifferentialForm.orientedDensity o σ`, the density `b ↦ o.frameSign b • σ b`,
  with the `|det|` law (`DifferentialForm.orientedDensity_comp`); for a twisted form, odd in the
  orientation, it does not depend on the orientation field (`orientedDensity_eq_of_odd`).
* Twisted forms (Bourbaki 10.3.4): `DifferentialForm.twistedExtDeriv`, `d` of a form odd in the
  orientation of the model, read by carrying the orientation along the preferred chart
  transitions, odd again (`twistedExtDeriv_neg`). Carrying is a cocycle near each point
  (`Manifold.eventually_ite_det_tangentCoordChange`), so in a chart domain the twisted `d` is `d`
  of one ordinary form (`twistedExtDeriv_ite_eq_extDeriv`); an orientation on an open `U`
  (`Manifold.IsOrientationOn`, Bourbaki 10.2.3) is locally its own chart transport
  (`Manifold.IsOrientationOn.eventually_eq`), so there the twisted `d` is `d` of the ordinary form
  it reads (`twistedExtDeriv_eq_extDeriv`); a `C¹` twisted form has chart
  densities of its twisted `d` integrable near each point
  (`exists_integrableOn_chartDensity_twistedExtDeriv`, on a manifold of class `2`);
  `DifferentialForm.chartDensity_twistedExtDeriv` gives the chart identity at every point.
  A `C^0` top form also has a locally integrable density against an orientation carried from
  the point (`exists_integrableOn_chartDensity_of_contMDiffAt`). A form
  carried from one orientation has the regularity of the one carried from any other
  (`DifferentialForm.contMDiffAt_ite_det_of_odd`); carrying by the sign of the derivative of a
  `C¹` map into the model is the same cocycle (`Manifold.eventually_ite_det_mfderiv`); and a `C^m`
  form read through the inverse derivative of a `C^(m + 1)` map `φ` into the model,
  `y ↦ ω y ∘ (dφ y)⁻¹`, is `C^m`
  (`DifferentialForm.contMDiffAt_compContinuousLinearMap_inverse_mfderiv`, read in the chart: the
  chart representative against the inverse chart derivative), the pushforward of a form along a
  straightening.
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

/-- **The derivative read in two charts is the chart derivative**, applied: at `p` in the chart
domain at `x` with `f p` in that at `y`, `mfderiv f p` between the tangent coordinate changes is
the within derivative of `f` read between the two charts. -/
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

/-- **An invertible chart derivative makes `mfderiv` invertible**: if `mfderiv f p` read between
the tangent coordinate changes of the charts at `x` and `y` is an isomorphism `e`, `mfderiv f p`
is invertible. -/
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

section Local

open Filter Metric
open scoped Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H')
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

omit [FiniteDimensional ℝ E] in
/-- A neighbourhood of the chart image of `y` within the model range holds the chart reading of an
open neighbourhood of `y` inside any given neighbourhood and the chart domain. -/
theorem Manifold.exists_isOpen_extChartAt_target_inter_preimage_subset {y : M} {t : Set E}
    (ht : t ∈ 𝓝[range I] (extChartAt I y y)) {U : Set M} (hU : U ∈ 𝓝 y) :
    ∃ V : Set M, IsOpen V ∧ y ∈ V ∧ V ⊆ U ∩ (extChartAt I y).source ∧
      (extChartAt I y).target ∩ (extChartAt I y).symm ⁻¹' V ⊆ t := by
  have h : extChartAt I y ⁻¹' t ∩ (U ∩ (extChartAt I y).source) ∈ 𝓝 y :=
    inter_mem (by rw [← mem_map, map_extChartAt_nhds]; exact ht)
      (inter_mem hU (extChartAt_source_mem_nhds y))
  refine ⟨interior _, isOpen_interior, mem_interior_iff_mem_nhds.2 h,
    interior_subset.trans inter_subset_right, fun z hz ↦ ?_⟩
  have hz' := (interior_subset hz.2).1
  rwa [mem_preimage, (extChartAt I y).right_inv hz.1] at hz'

/-- **Local bi-Lipschitz reading of an immersion**: a map `C¹` at `y` with injective derivative
there is `C¹` on an open neighbourhood `V` of `y`, read between the charts at `y` and `f y` on
`V`, and its reading is antilipschitz on the chart reading of `V` (corners included). -/
theorem Manifold.exists_isOpen_antilipschitz_extChartAt [IsManifold I 1 M] [IsManifold J 1 N]
    {f : M → N} {y : M} (hf : ContMDiffAt I J 1 f y) (hinj : Injective (mfderiv I J f y)) :
    ∃ V : Set M, IsOpen V ∧ y ∈ V ∧
      V ⊆ (extChartAt I y).source ∩ f ⁻¹' (extChartAt J (f y)).source ∧
      (∀ p ∈ V, ContMDiffAt I J 1 f p) ∧ ∃ K : ℝ≥0,
        ∀ z ∈ (extChartAt I y).target ∩ (extChartAt I y).symm ⁻¹' V,
        ∀ z' ∈ (extChartAt I y).target ∩ (extChartAt I y).symm ⁻¹' V,
          dist z z' ≤ K * dist ((extChartAt J (f y) ∘ f ∘ (extChartAt I y).symm) z)
            ((extChartAt J (f y) ∘ f ∘ (extChartAt I y).symm) z') := by
  set D : E →L[ℝ] E' := mfderiv I J f y
  obtain ⟨K, -, hK⟩ := (LinearMap.injective_iff_antilipschitz (D : E →ₗ[ℝ] E')).1 hinj
  have hy := extChartAt_target_subset_range (I := I) y (mem_extChartAt_target y)
  obtain ⟨K', t, ht, hK't⟩ := (contMDiffAt_iff.1 hf).2.exists_antilipschitzWith I.convex_range hy
    (I.uniqueDiffOn _ hy) (hf.mdifferentiableAt one_ne_zero).hasMFDerivAt.2 hK
  obtain ⟨V, hVo, hyV, hVU, hVt⟩ := Manifold.exists_isOpen_extChartAt_target_inter_preimage_subset
    I ht (U := {p | ContMDiffAt I J 1 f p} ∩ f ⁻¹' (extChartAt J (f y)).source)
    (inter_mem ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hf)
      (hf.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (f y))))
  exact ⟨V, hVo, hyV, fun p hp ↦ ⟨(hVU hp).2, (hVU hp).1.2⟩, fun p hp ↦ (hVU hp).1.1, K',
    fun z hz z' hz' ↦ hK't.le_mul_dist ⟨z, hVt hz⟩ ⟨z', hVt hz'⟩⟩

omit [FiniteDimensional ℝ E] in
/-- **Local Lipschitz reading**: a map `C¹` at `y` with `f y` in the chart at `x` has, on an open
neighbourhood `V` of `y`, a Lipschitz reading between the charts at `y` and `x`. -/
theorem Manifold.exists_isOpen_lipschitzOnWith_extChartAt [IsManifold I 1 M] [IsManifold J 1 N]
    {f : M → N} {y : M} {x : N} (hf : ContMDiffAt I J 1 f y)
    (hy : f y ∈ (extChartAt J x).source) :
    ∃ V : Set M, IsOpen V ∧ y ∈ V ∧ V ⊆ (extChartAt I y).source ∩ f ⁻¹' (extChartAt J x).source ∧
      ∃ K : ℝ≥0, LipschitzOnWith K (extChartAt J x ∘ f ∘ (extChartAt I y).symm)
        ((extChartAt I y).target ∩ (extChartAt I y).symm ⁻¹' V) := by
  have hy' : f y ∈ (chartAt H' x).source := by rwa [← extChartAt_source (I := J)]
  obtain ⟨K, t, ht, hKt⟩ := ContDiffWithinAt.exists_lipschitzOnWith
    ((contMDiffAt_iff_of_mem_source (mem_chart_source H y) hy').1 hf).2 I.convex_range
  obtain ⟨V, hVo, hyV, hVU, hVt⟩ := Manifold.exists_isOpen_extChartAt_target_inter_preimage_subset
    I ht (U := f ⁻¹' (extChartAt J x).source)
    (hf.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source x).mem_nhds hy))
  exact ⟨V, hVo, hyV, fun p hp ↦ ⟨(hVU hp).2, (hVU hp).1⟩, K, hKt.mono hVt⟩

/-- **An injective derivative stays injective nearby** (finite dimension): read in charts the
derivative of a `C¹` map is continuous, and a map with a left inverse keeps one nearby. -/
theorem ContMDiffAt.eventually_injective_mfderiv [IsManifold I 1 M] [IsManifold J 1 N]
    [FiniteDimensional ℝ E'] {f : M → N} {q : M}
    (hf : ContMDiffAt I J 1 f q) (hinj : Injective (mfderiv I J f q)) :
    ∀ᶠ q' in 𝓝 q, Injective (mfderiv I J f q') := by
  have hcd := ((contMDiffAt_iff_of_mem_source (mem_chart_source H q)
    (mem_chart_source H' (f q))).1 hf).2
  have hc : ContinuousWithinAt (fderivWithin ℝ (extChartAt J (f q) ∘ f ∘ (extChartAt I q).symm)
      (range I)) (range I) (extChartAt I q q) :=
    (hcd.fderivWithin_right (m := 0) I.uniqueDiffOn (by simp)
      (extChartAt_target_subset_range q (mem_extChartAt_target q))).continuousWithinAt
  have hD : ∀ q' ∈ (extChartAt I q).source, MDifferentiableAt I J f q' →
      f q' ∈ (extChartAt J (f q)).source → ∀ w,
        tangentCoordChange J (f q') (f q) (f q') (mfderiv I J f q'
          (tangentCoordChange I q q' q' w)) =
        fderivWithin ℝ (extChartAt J (f q) ∘ f ∘ (extChartAt I q).symm) (range I)
          (extChartAt I q q') w :=
    fun q' hq' hfq' hfq'' w ↦ Manifold.tangentCoordChange_mfderiv_apply I J hq' hfq' hfq'' w
  have hD₀ : ∀ w, fderivWithin ℝ (extChartAt J (f q) ∘ f ∘ (extChartAt I q).symm) (range I)
      (extChartAt I q q) w = mfderiv I J f q w := fun w ↦
    (hD q (mem_extChartAt_source q) (hf.mdifferentiableAt one_ne_zero)
      (mem_extChartAt_source (f q)) w).symm.trans ((tangentCoordChange_self
        (mem_extChartAt_source (I := J) (f q))).trans
          (congrArg (mfderiv I J f q) (tangentCoordChange_self (I := I)
            (mem_extChartAt_source q) : tangentCoordChange I q q q w = w)))
  obtain ⟨G, hG⟩ := LinearMap.exists_leftInverse_of_injective
    (fderivWithin ℝ (extChartAt J (f q) ∘ f ∘ (extChartAt I q).symm) (range I)
      (extChartAt I q q) : E →ₗ[ℝ] E') (LinearMap.ker_eq_bot.2 fun w w' h ↦ hinj
        ((hD₀ w).symm.trans (h.trans (hD₀ w'))))
  have hG0 : (LinearMap.toContinuousLinearMap G).comp (fderivWithin ℝ
      (extChartAt J (f q) ∘ f ∘ (extChartAt I q).symm) (range I) (extChartAt I q q)) =
        ContinuousLinearMap.id ℝ E :=
    ContinuousLinearMap.ext fun w ↦ LinearMap.congr_fun hG w
  have hev : ∀ᶠ z in 𝓝[range I] extChartAt I q q,
      ((LinearMap.toContinuousLinearMap G).comp (fderivWithin ℝ
        (extChartAt J (f q) ∘ f ∘ (extChartAt I q).symm) (range I) z)).IsInvertible :=
    (continuousWithinAt_const.clm_comp hc).tendsto (ContinuousLinearEquiv.isOpen.mem_nhds
      (by rw [hG0]; exact ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩))
  filter_upwards [(tendsto_nhdsWithin_iff.2 ⟨continuousAt_extChartAt q, Eventually.of_forall
    fun q' ↦ by rw [extChartAt_coe]; exact mem_range_self _⟩).eventually hev,
    extChartAt_source_mem_nhds (I := I) q, (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hf,
    hf.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := J) (f q))]
    with q' hq' hq's hq'f hq'fs
  obtain ⟨e, he⟩ := hq'
  have hq'2 : q' ∈ (extChartAt I q).source ∩ (extChartAt I q').source :=
    ⟨hq's, mem_extChartAt_source q'⟩
  have hcs : ∀ v, tangentCoordChange I q q' q' (tangentCoordChange I q' q q' v) = v := fun v ↦
    (tangentCoordChange_comp ⟨⟨hq'2.2, hq'2.1⟩, hq'2.2⟩).trans (tangentCoordChange_self hq'2.2)
  have hDu : ∀ v, fderivWithin ℝ (extChartAt J (f q) ∘ f ∘ (extChartAt I q).symm) (range I)
      (extChartAt I q q') (tangentCoordChange I q' q q' v) =
        tangentCoordChange J (f q') (f q) (f q') (mfderiv I J f q' v) := fun v ↦
    (hD q' hq's (hq'f.mdifferentiableAt one_ne_zero) hq'fs _).symm.trans
      (congrArg (fun t ↦ tangentCoordChange J (f q') (f q) (f q') (mfderiv I J f q' t)) (hcs v))
  exact fun v v' h ↦ (hcs v).symm.trans ((congrArg (tangentCoordChange I q q' q')
    (e.injective ((DFunLike.congr_fun he _).trans ((congrArg G ((hDu v).trans
      ((congrArg _ h).trans (hDu v').symm))).trans (DFunLike.congr_fun he _).symm)))).trans
        (hcs v'))

omit [FiniteDimensional ℝ E] in
/-- **The derivative of a map into the model, read in a chart**: `mfderiv φ p` on the tangent
coordinate change from the chart at `x` is the within derivative of `φ` read in that chart. -/
theorem Manifold.mfderiv_tangentCoordChange_eq_fderivWithin [IsManifold I 1 M] {φ : M → E}
    {x p : M}
    (hp : p ∈ (extChartAt I x).source) (hφ : MDifferentiableAt I 𝓘(ℝ, E) φ p) (w : E) :
    mfderiv I 𝓘(ℝ, E) φ p (tangentCoordChange I x p p w) =
      fderivWithin ℝ (φ ∘ (extChartAt I x).symm) (range I) (extChartAt I x p) w :=
  (tangentCoordChange_self (mem_extChartAt_source (I := 𝓘(ℝ, E)) (φ p))).symm.trans
    ((Manifold.tangentCoordChange_mfderiv_apply I 𝓘(ℝ, E) hp hφ (y := φ p) (by simp) w).trans
      (by rw [extChartAt_model_space_eq_id]; rfl))

omit [FiniteDimensional ℝ E] in
/-- **An invertible chart derivative makes the derivative of a map into the model invertible.** -/
theorem Manifold.isInvertible_mfderiv_of_fderivWithin [IsManifold I 1 M] {φ : M → E} {x p : M}
    (hp : p ∈ (extChartAt I x).source) (hφ : MDifferentiableAt I 𝓘(ℝ, E) φ p)
    (hD : (fderivWithin ℝ (φ ∘ (extChartAt I x).symm) (range I)
      (extChartAt I x p)).IsInvertible) : (mfderiv I 𝓘(ℝ, E) φ p).IsInvertible := by
  obtain ⟨e, he⟩ := hD
  exact Manifold.isInvertible_mfderiv_of_apply_eq I 𝓘(ℝ, E) hp
    (mem_extChartAt_source (I := 𝓘(ℝ, E)) (φ p)) fun w ↦
      (tangentCoordChange_self (mem_extChartAt_source (I := 𝓘(ℝ, E)) (φ p))).trans
        ((Manifold.mfderiv_tangentCoordChange_eq_fderivWithin I hp hφ w).trans
          (DFunLike.congr_fun he w).symm)

omit [FiniteDimensional ℝ E] in
/-- **A neighbourhood within the model range from an open set**: the chart reading of an open
set is a neighbourhood within the model range of each of its points. -/
theorem Manifold.extChartAt_target_inter_preimage_mem_nhdsWithin {x : M} {V : Set M}
    (hV : IsOpen V) {z : E} (hz : z ∈ (extChartAt I x).target)
    (hzV : (extChartAt I x).symm z ∈ V) :
    (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' V ∈ 𝓝[range I] z := by
  rw [nhdsWithin_restrict'' _ (extChartAt_target_mem_nhdsWithin_of_mem hz),
    inter_eq_right.2 (extChartAt_target_subset_range x)]
  exact inter_mem self_mem_nhdsWithin
    (((continuousOn_extChartAt_symm x) z hz).preimage_mem_nhdsWithin (hV.mem_nhds hzV))

omit [FiniteDimensional ℝ E] in
/-- **A map into the model, read in a chart, is differentiable within the model range** at the
reading of a point of differentiability in the chart domain. -/
theorem Manifold.differentiableWithinAt_comp_extChartAt_symm [IsManifold I 1 M] {φ : M → E}
    {x p : M}
    (hp : p ∈ (extChartAt I x).source) (hφ : MDifferentiableAt I 𝓘(ℝ, E) φ p) :
    DifferentiableWithinAt ℝ (φ ∘ (extChartAt I x).symm) (range I) (extChartAt I x p) := by
  have h := ((mdifferentiableAt_iff_of_mem_source (by rwa [extChartAt_source] at hp)
    (by rw [chartAt_self_eq]; trivial : φ p ∈ (chartAt E (φ p)).source)).1 hφ).2
  rwa [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] at h

end Local

section Null

open Filter
open scoped Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H')
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- **Antilipschitz readings pull `H^k`-null sets back to chart-null sets**: if the reading of
`f` between the charts at `y` and `x` is antilipschitz on the reading of `V`, then `V ∩ f ⁻¹' Z`
is Haar-null in the chart at `y` whenever the reading of `Z` at `x` is `H^k`-null, `k` the
dimension at `y`. -/
theorem Manifold.addHaar_extChartAt_target_inter_inter_preimage_eq_zero {k : ℕ}
    (hk : finrank ℝ E = k) {f : M → N} {y : M} {x : N} {V : Set M}
    (hV : V ⊆ (extChartAt I y).source ∩ f ⁻¹' (extChartAt J x).source) {K : ℝ≥0}
    (hK : ∀ z ∈ (extChartAt I y).target ∩ (extChartAt I y).symm ⁻¹' V,
      ∀ z' ∈ (extChartAt I y).target ∩ (extChartAt I y).symm ⁻¹' V,
        dist z z' ≤ K * dist ((extChartAt J x ∘ f ∘ (extChartAt I y).symm) z)
          ((extChartAt J x ∘ f ∘ (extChartAt I y).symm) z'))
    {Z : Set N} (hZ : μH[k] (extChartAt J x '' (Z ∩ (extChartAt J x).source)) = 0) :
    Measure.addHaar ((extChartAt I y).target ∩ (extChartAt I y).symm ⁻¹' (V ∩ f ⁻¹' Z)) = 0 := by
  set r := (extChartAt I y).target ∩ (extChartAt I y).symm ⁻¹' (V ∩ f ⁻¹' Z)
  have hr : r ⊆ (extChartAt I y).target ∩ (extChartAt I y).symm ⁻¹' V :=
    inter_subset_inter_right _ (preimage_mono inter_subset_left)
  have hA : AntilipschitzWith K (r.domRestrict (extChartAt J x ∘ f ∘ (extChartAt I y).symm)) :=
    AntilipschitzWith.of_le_mul_dist fun a b ↦ hK a (hr a.2) b (hr b.2)
  have himg : (extChartAt J x ∘ f ∘ (extChartAt I y).symm) '' r ⊆
      extChartAt J x '' (Z ∩ (extChartAt J x).source) := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨f ((extChartAt I y).symm z), ⟨hz.2.2, (hV hz.2.1).2⟩, rfl⟩
  have h1 := hA.le_hausdorffMeasure_image (d := k) (Nat.cast_nonneg k) univ
  rw [image_univ, range_domRestrict, ← (isometry_subtype_coe (s := r)).hausdorffMeasure_image
    (Or.inl (Nat.cast_nonneg k)), Subtype.coe_image_univ] at h1
  have h0 : μH[k] r = 0 :=
    nonpos_iff_eq_zero.1 (h1.trans (by rw [measure_mono_null himg hZ, mul_zero]))
  have : (μH[k] : Measure E).IsAddHaarMeasure := by
    rw [← hk]
    infer_instance
  exact Measure.absolutelyContinuous_isAddHaarMeasure Measure.addHaar μH[k] h0

/-- **`C¹` maps carry chart-null sets to `H^k`-null sets**: for `f` `C¹` at every point of a
Lindelöf set `S` and `Z ⊆ S` Haar-null in every chart, the reading of `f '' Z` in every chart of
the target is `H^k`-null, `k` the dimension of the source. -/
theorem Manifold.hausdorffMeasure_extChartAt_image_eq_zero [IsManifold I 1 M] [IsManifold J 1 N]
    {k : ℕ} (hk : finrank ℝ E = k) {f : M → N} {S : Set M} (hS : IsLindelof S)
    (hf : ∀ y ∈ S, ContMDiffAt I J 1 f y) {Z : Set M} (hZS : Z ⊆ S)
    (hZ : ∀ y, Measure.addHaar ((extChartAt I y).target ∩ (extChartAt I y).symm ⁻¹' Z) = 0)
    (x : N) : μH[k] (extChartAt J x '' (f '' Z ∩ (extChartAt J x).source)) = 0 := by
  have hT : IsLindelof (Z ∩ f ⁻¹' (extChartAt J x).source) :=
    Manifold.isLindelof_of_subset I hS (inter_subset_left.trans hZS)
  have hV : ∀ y ∈ Z ∩ f ⁻¹' (extChartAt J x).source, ∃ V : Set M, IsOpen V ∧ y ∈ V ∧
      V ⊆ (extChartAt I y).source ∩ f ⁻¹' (extChartAt J x).source ∧
      ∃ K : ℝ≥0, LipschitzOnWith K (extChartAt J x ∘ f ∘ (extChartAt I y).symm)
        ((extChartAt I y).target ∩ (extChartAt I y).symm ⁻¹' V) := fun y hy ↦
    Manifold.exists_isOpen_lipschitzOnWith_extChartAt I J (hf y (hZS hy.1)) hy.2
  choose! V hVo hyV hVs K hK using hV
  obtain ⟨t, ht, htT, hTt⟩ := hT.elim_nhds_subcover V fun y hy ↦ (hVo y hy).mem_nhds (hyV y hy)
  have : (μH[k] : Measure E).IsAddHaarMeasure := by
    rw [← hk]
    infer_instance
  refine measure_mono_null (t := ⋃ y ∈ t, (extChartAt J x ∘ f ∘ (extChartAt I y).symm) ''
    ((extChartAt I y).target ∩ (extChartAt I y).symm ⁻¹' (V y ∩ Z))) ?_
    ((measure_biUnion_null_iff ht).2 fun y hy ↦ ?_)
  · rintro _ ⟨_, ⟨⟨p, hpZ, rfl⟩, hps⟩, rfl⟩
    obtain ⟨y, hy, hpy⟩ := mem_iUnion₂.1 (hTt ⟨hpZ, hps⟩)
    have hpsy := ((hVs y (htT y hy)) hpy).1
    refine mem_iUnion₂.2 ⟨y, hy, extChartAt I y p, ⟨(extChartAt I y).map_source hpsy, ?_⟩, ?_⟩
    · rw [mem_preimage, (extChartAt I y).left_inv hpsy]
      exact ⟨hpy, hpZ⟩
    · rw [comp_apply, comp_apply, (extChartAt I y).left_inv hpsy]
  · refine nonpos_iff_eq_zero.1 (((hK y (htT y hy)).mono (inter_subset_inter_right _
      (preimage_mono inter_subset_left))).hausdorffMeasure_image_le (Nat.cast_nonneg k)
        |>.trans ?_)
    rw [Measure.absolutelyContinuous_isAddHaarMeasure μH[k] Measure.addHaar
      (measure_mono_null (inter_subset_inter_right _ (preimage_mono inter_subset_right))
        (hZ y)), mul_zero]

/-- **Chart-nullness is local**: a set each point of which, in the domain of the chart at `x₀`,
has a neighbourhood meeting it in a set Haar-null in that chart, is Haar-null in that chart.
Countably many of the neighbourhoods cover its part in the chart domain (Lindelöf). -/
theorem Manifold.addHaar_extChartAt_target_inter_eq_zero_of_forall_mem_nhds {T : Set M} {x₀ : M}
    (hT : ∀ y ∈ T ∩ (extChartAt I x₀).source, ∃ V ∈ 𝓝 y, Measure.addHaar
      ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' (V ∩ T)) = 0) :
    Measure.addHaar ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' T) = 0 := by
  choose! V hV hVT using hT
  obtain ⟨t, ht, htT, hTt⟩ := (Manifold.isLindelof_of_subset I
    (Manifold.isLindelof_extChartAt_source I x₀) inter_subset_right).elim_nhds_subcover V hV
  refine measure_mono_null (fun w hw ↦ ?_)
    ((measure_biUnion_null_iff ht).2 fun y hy ↦ hVT y (htT y hy))
  obtain ⟨y, hy, hwy⟩ := mem_iUnion₂.1 (hTt ⟨hw.2, (extChartAt I x₀).map_target hw.1⟩)
  exact mem_iUnion₂.2 ⟨y, hy, hw.1, hwy, hw.2⟩

end Null

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ}

/-- A countable set `s` of chart centres with pairwise disjoint pieces `P x` inside the chart at
each `x ∈ s`, measurable in the model, covering `A` up to a set that is Haar-null in every chart
(no measure on `M` is asked). The centres form a set, not a sequence `ℕ → M`, so an empty
manifold carries the empty partition. -/
def Manifold.IsChartPartition (s : Set M) (P : M → Set M) (A : Set M) : Prop :=
  s.Countable ∧
    (∀ x ∈ s, MeasurableSet ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' P x)) ∧
    (∀ x ∈ s, P x ⊆ (extChartAt I x).source) ∧ s.PairwiseDisjoint P ∧
    ∀ x₀, Measure.addHaar ((extChartAt I x₀).target ∩
      (extChartAt I x₀).symm ⁻¹' (A \ ⋃ x ∈ s, P x)) = 0

/-- A density read in the chart at `x₀`: at `y`, its value on the chart frame of the model basis
`finBasisOfFinrankEq`, whose Haar measure it is integrated against. -/
def Manifold.chartDensity [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    (ρ : Π x : M, (Fin n → TangentSpace I x) → W) (x₀ : M) (y : E) : W :=
  ρ ((extChartAt I x₀).symm y) (⇑(tangentCoordChange I x₀ ((extChartAt I x₀).symm y)
    ((extChartAt I x₀).symm y)) ∘ ⇑(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)))

/-- **Integrable density** (Bourbaki, *Variétés* 10.1): a chart partition of its support up to
chart-null sets, on whose pieces the chart densities are integrable with summable norms. -/
def Manifold.DensityIntegrable [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    (ρ : Π x : M, (Fin n → TangentSpace I x) → W) : Prop :=
  ∃ sP : Set M × (M → Set M), Manifold.IsChartPartition I sP.1 sP.2 {x | ρ x ≠ 0} ∧
    (∀ x ∈ sP.1, IntegrableOn (Manifold.chartDensity I ρ x)
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' sP.2 x)
      (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar) ∧
    Summable fun x : sP.1 ↦ ∫ y in (extChartAt I (x : M)).target ∩
      (extChartAt I (x : M)).symm ⁻¹' sP.2 x, ‖Manifold.chartDensity I ρ x y‖
        ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar

open Classical in
/-- **The integral of a density** (Bourbaki, *Variétés* 10.1–10.4): the sum of its chart
integrals over a chart partition of its support; `0` unless integrable. The ONE integral: an
oriented top form enters as the density `b ↦ o.frameSign b • φ b` (`frameSign_comp_smul`). -/
def Manifold.densityIntegral [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    (ρ : Π x : M, (Fin n → TangentSpace I x) → W) : W :=
  if h : Manifold.DensityIntegrable I ρ then
    ∑' x : h.choose.1, ∫ y in (extChartAt I (x : M)).target ∩
      (extChartAt I (x : M)).symm ⁻¹' h.choose.2 x,
      Manifold.chartDensity I ρ x y ∂(finBasisOfFinrankEq ℝ E
        (Fact.out : finrank ℝ E = n)).addHaar
  else 0

/-- The zero density integrates to `0`. -/
theorem Manifold.densityIntegral_zero [IsManifold I 1 M] [Fact (finrank ℝ E = n)] :
    Manifold.densityIntegral I (0 : Π x : M, (Fin n → TangentSpace I x) → W) = 0 := by
  unfold Manifold.densityIntegral
  split_ifs
  · simp [Manifold.chartDensity]
  · rfl

/-- Without a complete value space every density integrates to `0`: the chart integrals are
Bochner's junk value. -/
theorem Manifold.densityIntegral_of_not_completeSpace [IsManifold I 1 M]
    [Fact (finrank ℝ E = n)] (hW : ¬CompleteSpace W)
    (ρ : Π x : M, (Fin n → TangentSpace I x) → W) : Manifold.densityIntegral I ρ = 0 := by
  unfold Manifold.densityIntegral
  split_ifs
  · simp [integral_of_not_completeSpace hW]
  · rfl

omit [NormedSpace ℝ W] in
/-- On an empty manifold every density is integrable: the empty partition. -/
theorem Manifold.densityIntegrable_of_isEmpty [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    [IsEmpty M] (ρ : Π x : M, (Fin n → TangentSpace I x) → W) :
    Manifold.DensityIntegrable I ρ :=
  ⟨(∅, fun _ ↦ ∅), ⟨countable_empty, fun x _ ↦ isEmptyElim x, fun x _ ↦ isEmptyElim x,
    pairwiseDisjoint_empty, fun x₀ ↦ isEmptyElim x₀⟩, fun x _ ↦ isEmptyElim x, summable_empty⟩

/-- On an empty manifold every density integrates to `0`. -/
theorem Manifold.densityIntegral_of_isEmpty [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    [IsEmpty M] (ρ : Π x : M, (Fin n → TangentSpace I x) → W) :
    Manifold.densityIntegral I ρ = 0 := by
  unfold Manifold.densityIntegral
  split_ifs
  · exact tsum_empty
  · rfl

omit [NormedSpace ℝ W] in
/-- The zero density is integrable: the empty partition. -/
theorem Manifold.densityIntegrable_zero [IsManifold I 1 M] [Fact (finrank ℝ E = n)] :
    Manifold.DensityIntegrable I (0 : Π x : M, (Fin n → TangentSpace I x) → W) :=
  ⟨(∅, fun _ ↦ ∅), ⟨countable_empty, fun _ h ↦ h.elim, fun _ h ↦ h.elim,
    pairwiseDisjoint_empty, fun x₀ ↦ by simp⟩, fun _ h ↦ h.elim, summable_empty⟩

/-- **Chart partitions inside given open sets**: a set covered by countably many open sets `U x`,
each inside the chart domain at `x`, and measurable in each of those charts, is the disjoint union
of pieces `P x ⊆ U x`. -/
theorem Manifold.exists_isChartPartition_of_subset {t S : Set M} {U : M → Set M}
    (ht : t.Countable) (hUo : ∀ x ∈ t, IsOpen (U x))
    (hUs : ∀ x ∈ t, U x ⊆ (extChartAt I x).source) (hS : S ⊆ ⋃ x ∈ t, U x)
    (hm : ∀ x ∈ t, MeasurableSet ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' S)) :
    ∃ P : M → Set M, Manifold.IsChartPartition I t P S ∧ ⋃ x ∈ t, P x = S ∧
      ∀ x ∈ t, P x ⊆ U x := by
  obtain ⟨ν, hν⟩ := countable_iff_exists_injOn.1 ht
  have hU : ⋃ x ∈ t, ((U x ∩ S) \ ⋃ x' ∈ t, ⋃ (_ : ν x' < ν x), U x') = S := by
    refine Subset.antisymm (iUnion₂_subset fun _ _ _ hz ↦ hz.1.2) fun z hz ↦ ?_
    obtain ⟨x₀, hx₀, hzx₀⟩ := mem_iUnion₂.1 (hS hz)
    obtain ⟨hmt, hms⟩ := Function.argminOn_mem ν {x | x ∈ t ∧ z ∈ U x}
      (⟨x₀, hx₀, hzx₀⟩ : ∃ x, x ∈ t ∧ z ∈ U x)
    refine mem_iUnion₂.2 ⟨_, hmt, ⟨hms, hz⟩, fun hU ↦ ?_⟩
    obtain ⟨x', hx', hU'⟩ := mem_iUnion₂.1 hU
    obtain ⟨hlt, hzx'⟩ := mem_iUnion.1 hU'
    exact Function.not_lt_argminOn ν {x | x ∈ t ∧ z ∈ U x} ⟨hx', hzx'⟩ hlt
  refine ⟨fun x ↦ ((U x ∩ S) \ ⋃ x' ∈ t, ⋃ (_ : ν x' < ν x), U x'),
    ⟨ht, fun x hx ↦ ?_, fun x hx _ hz ↦ hUs x hx hz.1.1, fun x hx x' hx' hne ↦ ?_, fun x₀ ↦ ?_⟩,
    hU, fun _ _ _ hz ↦ hz.1.1⟩
  · rw [preimage_sdiff, inter_sdiff_distrib_left, preimage_inter, inter_inter_distrib_left]
    exact (((hUo x hx).measurableSet_extChartAt_target_inter I x).inter (hm x hx)).diff
      ((isOpen_biUnion fun x' hx' ↦ isOpen_iUnion fun _ ↦
        hUo x' hx').measurableSet_extChartAt_target_inter I x)
  · rcases (hν.ne hx hx' hne).lt_or_gt with h | h
    · exact disjoint_left.2 fun z hz hz' ↦ hz'.2 (mem_iUnion₂.2 ⟨x, hx, mem_iUnion.2 ⟨h, hz.1.1⟩⟩)
    · exact disjoint_left.2 fun z hz hz' ↦ hz.2 (mem_iUnion₂.2 ⟨x', hx', mem_iUnion.2 ⟨h, hz'.1.1⟩⟩)
  · rw [hU, Set.sdiff_self, preimage_empty, inter_empty, measure_empty]

/-- **Chart partitions exist**: a set covered by countably many chart domains and measurable in each
of their charts is the disjoint union of pieces, one inside each chart domain. -/
theorem Manifold.exists_isChartPartition {t S : Set M} (ht : t.Countable)
    (hS : S ⊆ ⋃ x ∈ t, (extChartAt I x).source)
    (hm : ∀ x ∈ t, MeasurableSet ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' S)) :
    ∃ P : M → Set M, Manifold.IsChartPartition I t P S ∧ ⋃ x ∈ t, P x = S := by
  obtain ⟨P, hP, hU, -⟩ := Manifold.exists_isChartPartition_of_subset I ht
    (fun x _ ↦ isOpen_extChartAt_source x) (fun _ _ ↦ subset_rfl) hS hm
  exact ⟨P, hP, hU⟩

/-- A chart partition of `S` is one of every set inside `S` up to a chart-null set `N`. -/
theorem Manifold.IsChartPartition.mono {s : Set M} {P : M → Set M} {S S' N : Set M}
    (hP : Manifold.IsChartPartition I s P S) (hS : S' ⊆ S ∪ N)
    (hN : ∀ x₀, Measure.addHaar ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' N) = 0) :
    Manifold.IsChartPartition I s P S' :=
  ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, fun x₀ ↦ measure_mono_null
    (fun _ ⟨hw, hwS, hwP⟩ ↦ (hS hwS).elim (fun h ↦ Or.inl ⟨hw, h, hwP⟩) fun h ↦ Or.inr ⟨hw, h⟩)
    (measure_union_null (hP.2.2.2.2 x₀) (hN x₀))⟩

/-- **Measurability in a chart is chart-free**: a set inside the chart at `a`, measurable in that
chart, is measurable in every chart. -/
theorem Manifold.measurableSet_extChartAt_target_inter [IsManifold I 1 M] {a : M} {B : Set M}
    (hB : B ⊆ (extChartAt I a).source)
    (hm : MeasurableSet ((extChartAt I a).target ∩ (extChartAt I a).symm ⁻¹' B)) (b : M) :
    MeasurableSet ((extChartAt I b).target ∩ (extChartAt I b).symm ⁻¹' B) := by
  have hBb : (extChartAt I b).target ∩ (extChartAt I b).symm ⁻¹' B =
      (extChartAt I b).target ∩ (extChartAt I b).symm ⁻¹' (B ∩ (extChartAt I b).source) :=
    ext fun y ↦ ⟨fun h ↦ ⟨h.1, h.2, (extChartAt I b).map_target h.1⟩, fun h ↦ ⟨h.1, h.2.1⟩⟩
  have hs : MeasurableSet ((extChartAt I a).target ∩
      (extChartAt I a).symm ⁻¹' (B ∩ (extChartAt I b).source)) := by
    rw [preimage_inter, inter_inter_distrib_left]
    exact hm.inter ((isOpen_extChartAt_source b).measurableSet_extChartAt_target_inter I a)
  rw [hBb, ← Manifold.image_extChartAt_comp_symm I (a := a) (b := b)
    fun z (hz : z ∈ B ∩ (extChartAt I b).source) ↦ ⟨hB hz.1, hz.2⟩]
  exact measurable_image_of_fderivWithin hs
    (fun y hy ↦ (Manifold.hasFDerivWithinAt_extChartAt_comp_symm I (a := a) (b := b)
      ⟨hy.1, hy.2.2⟩).mono
      (inter_subset_left.trans (extChartAt_target_subset_range a)))
    ((Manifold.injOn_extChartAt_comp_symm I a b).mono
      (inter_subset_inter_right _ (preimage_mono inter_subset_right)))

omit [MeasurableSpace E] [BorelSpace E] in
/-- **The `|det|` law across charts**: at a point of both chart domains, the chart density at `b`
times `|det|` of the transition from `a` to `b` is the chart density at `a`. -/
theorem Manifold.abs_det_smul_chartDensity [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    {ρ : Π x : M, (Fin n → TangentSpace I x) → W}
    (hρ : ∀ x (L : E →L[ℝ] E) b, ρ x (⇑L ∘ b) = |L.det| • ρ x b) {a b z : M}
    (hz : z ∈ (extChartAt I a).source ∩ (extChartAt I b).source) :
    |(tangentCoordChange I a b z).det| • Manifold.chartDensity I ρ b (extChartAt I b z) =
      Manifold.chartDensity I ρ a (extChartAt I a z) := by
  have key : ⇑((tangentCoordChange I b z z).comp
        ((tangentCoordChange I a b z).comp (tangentCoordChange I z b z))) ∘
      (⇑(tangentCoordChange I b z z) ∘ ⇑(finBasisOfFinrankEq ℝ E
        (Fact.out : finrank ℝ E = n))) = ⇑(tangentCoordChange I a z z) ∘
      ⇑(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)) := by
    funext i
    simp only [comp_apply, ContinuousLinearMap.comp_apply,
      tangentCoordChange_comp ⟨⟨hz.2, mem_extChartAt_source z⟩, hz.2⟩,
      tangentCoordChange_self hz.2,
      tangentCoordChange_comp ⟨⟨hz.1, hz.2⟩, mem_extChartAt_source z⟩]
  unfold Manifold.chartDensity
  rw [(extChartAt I a).left_inv hz.1, (extChartAt I b).left_inv hz.2,
    ← Manifold.det_tangentCoordChange_conj I hz.2]
  exact (hρ z _ _).symm.trans (congrArg (ρ z) key)

/-- **Change of chart for a chart density** (the `|det|` law through
`integral_image_eq_integral_abs_det_fderiv_smul`): a set inside two chart domains, measurable in
the chart at `a`, has the same chart integral at `a` and at `b`. -/
theorem Manifold.setIntegral_chartDensity_eq [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    (μ : Measure E) [μ.IsAddHaarMeasure] {ρ : Π x : M, (Fin n → TangentSpace I x) → W}
    (hρ : ∀ x (L : E →L[ℝ] E) b, ρ x (⇑L ∘ b) = |L.det| • ρ x b) {a b : M} {A : Set M}
    (hA : A ⊆ (extChartAt I a).source ∩ (extChartAt I b).source)
    (hm : MeasurableSet ((extChartAt I a).target ∩ (extChartAt I a).symm ⁻¹' A)) :
    ∫ y in (extChartAt I b).target ∩ (extChartAt I b).symm ⁻¹' A,
        Manifold.chartDensity I ρ b y ∂μ =
      ∫ y in (extChartAt I a).target ∩ (extChartAt I a).symm ⁻¹' A,
        Manifold.chartDensity I ρ a y ∂μ := by
  rw [← Manifold.image_extChartAt_comp_symm I hA,
    integral_image_eq_integral_abs_det_fderiv_smul μ hm
      (fun y hy ↦ (Manifold.hasFDerivWithinAt_extChartAt_comp_symm I (a := a) (b := b)
        ⟨hy.1, (hA hy.2).2⟩).mono
        (inter_subset_left.trans (extChartAt_target_subset_range a)))
      ((Manifold.injOn_extChartAt_comp_symm I a b).mono
        (inter_subset_inter_right _ (preimage_mono fun _ hz ↦ (hA hz).2)))]
  refine setIntegral_congr_fun hm fun y hy ↦ ?_
  simpa only [comp_apply, (extChartAt I a).right_inv hy.1] using
    Manifold.abs_det_smul_chartDensity I hρ (hA hy.2)

/-- Integrability of a chart density on a set inside two chart domains, measurable in the chart
at `a`, does not depend on the chart. -/
theorem Manifold.integrableOn_chartDensity_iff [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    (μ : Measure E) [μ.IsAddHaarMeasure] {ρ : Π x : M, (Fin n → TangentSpace I x) → W}
    (hρ : ∀ x (L : E →L[ℝ] E) b, ρ x (⇑L ∘ b) = |L.det| • ρ x b) {a b : M} {A : Set M}
    (hA : A ⊆ (extChartAt I a).source ∩ (extChartAt I b).source)
    (hm : MeasurableSet ((extChartAt I a).target ∩ (extChartAt I a).symm ⁻¹' A)) :
    IntegrableOn (Manifold.chartDensity I ρ b)
        ((extChartAt I b).target ∩ (extChartAt I b).symm ⁻¹' A) μ ↔
      IntegrableOn (Manifold.chartDensity I ρ a)
        ((extChartAt I a).target ∩ (extChartAt I a).symm ⁻¹' A) μ := by
  rw [← Manifold.image_extChartAt_comp_symm I hA,
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ hm
      (fun y hy ↦ (Manifold.hasFDerivWithinAt_extChartAt_comp_symm I (a := a) (b := b)
        ⟨hy.1, (hA hy.2).2⟩).mono
        (inter_subset_left.trans (extChartAt_target_subset_range a)))
      ((Manifold.injOn_extChartAt_comp_symm I a b).mono
        (inter_subset_inter_right _ (preimage_mono fun _ hz ↦ (hA hz).2)))]
  refine integrableOn_congr_fun (fun y hy ↦ ?_) hm
  simpa only [comp_apply, (extChartAt I a).right_inv hy.1] using
    Manifold.abs_det_smul_chartDensity I hρ (hA hy.2)

/-- **Integrable in every chart**: a density with the `|det|` law, integrable over one chart
partition of its support with summable norms, has integrable chart density on the whole domain of
every chart. Each piece is carried into that chart (`Manifold.integrableOn_chartDensity_iff`),
their norms are dominated piecewise, and off them the density vanishes up to a chart-null set. -/
theorem Manifold.integrableOn_chartDensity_target [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    (μ : Measure E) [μ.IsAddHaarMeasure] {ρ : Π x : M, (Fin n → TangentSpace I x) → W}
    (hρ : ∀ x (L : E →L[ℝ] E) b, ρ x (⇑L ∘ b) = |L.det| • ρ x b) {s₀ : Set M}
    {P₀ : M → Set M} (hP₀ : Manifold.IsChartPartition I s₀ P₀ {x | ρ x ≠ 0})
    (hint : ∀ x ∈ s₀, IntegrableOn (Manifold.chartDensity I ρ x)
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' P₀ x) μ)
    (hsum : Summable fun x : s₀ ↦ ∫ y in (extChartAt I (x : M)).target ∩
      (extChartAt I (x : M)).symm ⁻¹' P₀ x, ‖Manifold.chartDensity I ρ x y‖ ∂μ) (a : M) :
    IntegrableOn (Manifold.chartDensity I ρ a) (extChartAt I a).target μ := by
  have : Countable s₀ := hP₀.1.to_subtype
  have hρn : ∀ x (L : E →L[ℝ] E) b, ‖ρ x (⇑L ∘ b)‖ = |L.det| • ‖ρ x b‖ := fun x L b ↦ by
    rw [hρ, norm_smul, Real.norm_eq_abs, abs_abs, smul_eq_mul]
  have hA : ∀ x₀ : s₀, (extChartAt I a).source ∩ P₀ x₀ ⊆
      (extChartAt I (x₀ : M)).source ∩ (extChartAt I a).source :=
    fun x₀ _ hz ↦ ⟨hP₀.2.2.1 x₀ x₀.2 hz.2, hz.1⟩
  have hm : ∀ x₀ : s₀, MeasurableSet ((extChartAt I (x₀ : M)).target ∩
      (extChartAt I (x₀ : M)).symm ⁻¹' ((extChartAt I a).source ∩ P₀ x₀)) := fun x₀ ↦ by
    rw [preimage_inter, inter_inter_distrib_left]
    exact ((isOpen_extChartAt_source a).measurableSet_extChartAt_target_inter I x₀).inter
      (hP₀.2.1 x₀ x₀.2)
  have ht : (extChartAt I a).target ∩ (extChartAt I a).symm ⁻¹' (extChartAt I a).source =
      (extChartAt I a).target :=
    inter_eq_left.2 fun _ hy ↦ (extChartAt I a).map_target hy
  rw [← ht]
  refine IntegrableOn.of_ae_sdiff_eq_zero (integrableOn_iUnion_of_summable_integral_norm
    (fun x₀ ↦ (Manifold.integrableOn_chartDensity_iff I μ hρ (hA x₀) (hm x₀)).2
      ((hint x₀ x₀.2).mono_set (inter_subset_inter_right _ (preimage_mono inter_subset_right))))
    (hsum.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun x₀ ↦
      (Manifold.setIntegral_chartDensity_eq I μ (ρ := fun x b ↦ ‖ρ x b‖) hρn (hA x₀)
        (hm x₀)).trans_le (setIntegral_mono_set (hint x₀ x₀.2).norm
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (inter_subset_inter_right _ (preimage_mono inter_subset_right)).eventuallyLE)))
    ((isOpen_extChartAt_source a).measurableSet_extChartAt_target_inter I a).nullMeasurableSet ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1
    (Measure.absolutelyContinuous_isAddHaarMeasure μ Measure.addHaar (hP₀.2.2.2.2 a))]
    with y hy hyd
  by_contra hne
  refine hy ⟨hyd.1.1, Classical.byContradiction fun hn ↦ hne (congrFun (not_not.1 hn) _),
    fun hU ↦ hyd.2 ?_⟩
  obtain ⟨x₀, hx₀, hw⟩ := mem_iUnion₂.1 hU
  exact mem_iUnion.2 ⟨⟨x₀, hx₀⟩, hyd.1.1, hyd.1.2, hw⟩

/-- **Refining one chart piece by a chart partition**: over a set `B` measurable in the chart at
`a`, the chart integral is the sum over the pieces of a chart partition of a set off which the
density vanishes, once the chart density is integrable on their union. -/
theorem Manifold.hasSum_setIntegral_chartDensity [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    (μ : Measure E) [μ.IsAddHaarMeasure] {ρ : Π x : M, (Fin n → TangentSpace I x) → W}
    {A : Set M} (hρA : ∀ x ∉ A, ∀ b, ρ x b = 0) {s : Set M} {P : M → Set M}
    (hP : Manifold.IsChartPartition I s P A) (a : M) {B : Set M}
    (hB : MeasurableSet ((extChartAt I a).target ∩ (extChartAt I a).symm ⁻¹' B))
    (hi : IntegrableOn (Manifold.chartDensity I ρ a)
      (⋃ x : s, (extChartAt I a).target ∩ (extChartAt I a).symm ⁻¹' (B ∩ P x)) μ) :
    HasSum (fun x : s ↦ ∫ y in (extChartAt I a).target ∩ (extChartAt I a).symm ⁻¹' (B ∩ P x),
        Manifold.chartDensity I ρ a y ∂μ)
      (∫ y in (extChartAt I a).target ∩ (extChartAt I a).symm ⁻¹' B,
        Manifold.chartDensity I ρ a y ∂μ) := by
  have : Countable s := hP.1.to_subtype
  rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hB.nullMeasurableSet
    (iUnion_subset fun x ↦ inter_subset_inter_right _ (preimage_mono inter_subset_left))]
  · refine hasSum_integral_iUnion (fun x ↦ ?_) (fun x x' hxx' ↦ ?_) hi
    · rw [preimage_inter, inter_inter_distrib_left]
      exact hB.inter (Manifold.measurableSet_extChartAt_target_inter I (hP.2.2.1 x x.2)
        (hP.2.1 x x.2) a)
    · exact (((hP.2.2.2.1 x.2 x'.2 (Subtype.coe_injective.ne hxx')).mono inter_subset_right
        inter_subset_right).preimage _).mono inter_subset_right inter_subset_right
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1
      (Measure.absolutelyContinuous_isAddHaarMeasure μ Measure.addHaar (hP.2.2.2.2 a))]
      with y hy hyd
    by_contra hne
    refine hy ⟨hyd.1.1, Classical.byContradiction fun hA ↦ hne (hρA _ hA _), fun hU ↦ hyd.2 ?_⟩
    obtain ⟨x, hx, hPx⟩ := mem_iUnion₂.1 hU
    exact mem_iUnion.2 ⟨⟨x, hx⟩, hyd.1.1, hyd.1.2, hPx⟩

/-- **Two chart partitions compute one sum** (common refinement): for a density with the `|det|`
law, a chart partition of the support with integrable pieces and summable norms gives the same sum
of chart integrals as every other chart partition of the support. No completeness of `W`: without
it every Bochner integral vanishes. -/
theorem Manifold.tsum_setIntegral_chartDensity_eq [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {ρ : Π x : M, (Fin n → TangentSpace I x) → W}
    (hρ : ∀ x (L : E →L[ℝ] E) b, ρ x (⇑L ∘ b) = |L.det| • ρ x b) {s₀ s : Set M}
    {P₀ P : M → Set M} (hP₀ : Manifold.IsChartPartition I s₀ P₀ {x | ρ x ≠ 0})
    (hint : ∀ x ∈ s₀, IntegrableOn (Manifold.chartDensity I ρ x)
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' P₀ x) μ)
    (hsum : Summable fun x : s₀ ↦ ∫ y in (extChartAt I (x : M)).target ∩
      (extChartAt I (x : M)).symm ⁻¹' P₀ x, ‖Manifold.chartDensity I ρ x y‖ ∂μ)
    (hP : Manifold.IsChartPartition I s P {x | ρ x ≠ 0}) :
    ∑' x : s, ∫ y in (extChartAt I (x : M)).target ∩ (extChartAt I (x : M)).symm ⁻¹' P x,
        Manifold.chartDensity I ρ x y ∂μ =
      ∑' x : s₀, ∫ y in (extChartAt I (x : M)).target ∩ (extChartAt I (x : M)).symm ⁻¹' P₀ x,
        Manifold.chartDensity I ρ x y ∂μ := by
  by_cases hW : CompleteSpace W
  swap
  · simp [integral_of_not_completeSpace hW]
  have : Countable s₀ := hP₀.1.to_subtype
  have hρ0 : ∀ x ∉ {x | ρ x ≠ 0}, ∀ b, ρ x b = 0 := fun x hx b ↦ by
    rw [not_not.1 hx]
    rfl
  have hρ0n : ∀ x ∉ {x | ρ x ≠ 0}, ∀ b, ‖ρ x b‖ = 0 := fun x hx b ↦ by
    rw [hρ0 x hx b, norm_zero]
  have hρn : ∀ x (L : E →L[ℝ] E) b, ‖ρ x (⇑L ∘ b)‖ = |L.det| • ‖ρ x b‖ := fun x L b ↦ by
    rw [hρ, norm_smul, Real.norm_eq_abs, abs_abs, smul_eq_mul]
  have hA : ∀ (x : s) (x₀ : s₀), P x ∩ P₀ x₀ ⊆
      (extChartAt I (x₀ : M)).source ∩ (extChartAt I (x : M)).source :=
    fun x x₀ z hz ↦ ⟨hP₀.2.2.1 x₀ x₀.2 hz.2, hP.2.2.1 x x.2 hz.1⟩
  have hm : ∀ (x : s) (x₀ : s₀), MeasurableSet ((extChartAt I (x₀ : M)).target ∩
      (extChartAt I (x₀ : M)).symm ⁻¹' (P x ∩ P₀ x₀)) := fun x x₀ ↦ by
    rw [preimage_inter, inter_inter_distrib_left]
    exact (Manifold.measurableSet_extChartAt_target_inter I (hP.2.2.1 x x.2) (hP.2.1 x x.2)
      x₀).inter (hP₀.2.1 x₀ x₀.2)
  have h1 : ∀ x₀ : s₀, HasSum (fun x : s ↦ ∫ y in (extChartAt I (x₀ : M)).target ∩
      (extChartAt I (x₀ : M)).symm ⁻¹' (P₀ x₀ ∩ P x), ‖Manifold.chartDensity I ρ x₀ y‖ ∂μ)
      (∫ y in (extChartAt I (x₀ : M)).target ∩ (extChartAt I (x₀ : M)).symm ⁻¹' P₀ x₀,
        ‖Manifold.chartDensity I ρ x₀ y‖ ∂μ) := fun x₀ ↦
    Manifold.hasSum_setIntegral_chartDensity I μ (ρ := fun x b ↦ ‖ρ x b‖) hρ0n hP x₀
      (hP₀.2.1 x₀ x₀.2) (IntegrableOn.mono_set (hint x₀ x₀.2).norm
        (iUnion_subset fun _ ↦ inter_subset_inter_right _ (preimage_mono inter_subset_left)))
  have h2 : ∀ x₀ : s₀, HasSum (fun x : s ↦ ∫ y in (extChartAt I (x₀ : M)).target ∩
      (extChartAt I (x₀ : M)).symm ⁻¹' (P₀ x₀ ∩ P x), Manifold.chartDensity I ρ x₀ y ∂μ)
      (∫ y in (extChartAt I (x₀ : M)).target ∩ (extChartAt I (x₀ : M)).symm ⁻¹' P₀ x₀,
        Manifold.chartDensity I ρ x₀ y ∂μ) := fun x₀ ↦
    Manifold.hasSum_setIntegral_chartDensity I μ hρ0 hP x₀ (hP₀.2.1 x₀ x₀.2)
      ((hint x₀ x₀.2).mono_set
        (iUnion_subset fun _ ↦ inter_subset_inter_right _ (preimage_mono inter_subset_left)))
  have hG : Summable (uncurry fun (x : s) (x₀ : s₀) ↦ ∫ y in (extChartAt I (x₀ : M)).target ∩
      (extChartAt I (x₀ : M)).symm ⁻¹' (P₀ x₀ ∩ P x), ‖Manifold.chartDensity I ρ x₀ y‖ ∂μ) :=
    ((summable_prod_of_nonneg (f := fun q : s₀ × s ↦ ∫ y in (extChartAt I (q.1 : M)).target ∩
      (extChartAt I (q.1 : M)).symm ⁻¹' (P₀ q.1 ∩ P q.2), ‖Manifold.chartDensity I ρ q.1 y‖ ∂μ)
      fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _).2
      ⟨fun x₀ ↦ (h1 x₀).summable, by simpa only [(h1 _).tsum_eq] using hsum⟩).prod_symm
  have hF : Summable (uncurry fun (x : s) (x₀ : s₀) ↦ ∫ y in (extChartAt I (x₀ : M)).target ∩
      (extChartAt I (x₀ : M)).symm ⁻¹' (P₀ x₀ ∩ P x), Manifold.chartDensity I ρ x₀ y ∂μ) :=
    hG.of_norm_bounded fun _ ↦ norm_integral_le_integral_norm _
  have h3 : ∀ x : s, HasSum (fun x₀ : s₀ ↦ ∫ y in (extChartAt I (x : M)).target ∩
      (extChartAt I (x : M)).symm ⁻¹' (P x ∩ P₀ x₀), Manifold.chartDensity I ρ x y ∂μ)
      (∫ y in (extChartAt I (x : M)).target ∩ (extChartAt I (x : M)).symm ⁻¹' P x,
        Manifold.chartDensity I ρ x y ∂μ) := fun x ↦
    Manifold.hasSum_setIntegral_chartDensity I μ hρ0 hP₀ x (hP.2.1 x x.2)
      (integrableOn_iUnion_of_summable_integral_norm
        (fun x₀ ↦ (Manifold.integrableOn_chartDensity_iff I μ hρ (hA x x₀) (hm x x₀)).2
          ((hint x₀ x₀.2).mono_set (inter_subset_inter_right _
            (preimage_mono inter_subset_right))))
        ((hG.prod_factor x).congr fun x₀ ↦ by
          simp only [uncurry_apply_pair]
          rw [inter_comm (P₀ _)]
          exact (Manifold.setIntegral_chartDensity_eq I μ (ρ := fun x b ↦ ‖ρ x b‖) hρn
            (hA x x₀) (hm x x₀)).symm))
  calc ∑' x : s, ∫ y in (extChartAt I (x : M)).target ∩ (extChartAt I (x : M)).symm ⁻¹' P x,
        Manifold.chartDensity I ρ x y ∂μ
      = ∑' (x : s) (x₀ : s₀), ∫ y in (extChartAt I (x : M)).target ∩
          (extChartAt I (x : M)).symm ⁻¹' (P x ∩ P₀ x₀), Manifold.chartDensity I ρ x y ∂μ :=
        tsum_congr fun x ↦ (h3 x).tsum_eq.symm
    _ = ∑' (x : s) (x₀ : s₀), ∫ y in (extChartAt I (x₀ : M)).target ∩
          (extChartAt I (x₀ : M)).symm ⁻¹' (P₀ x₀ ∩ P x), Manifold.chartDensity I ρ x₀ y ∂μ :=
        tsum_congr fun x ↦ tsum_congr fun x₀ ↦ by
          rw [inter_comm (P₀ _)]
          exact Manifold.setIntegral_chartDensity_eq I μ hρ (hA x x₀) (hm x x₀)
    _ = ∑' (x₀ : s₀) (x : s), ∫ y in (extChartAt I (x₀ : M)).target ∩
          (extChartAt I (x₀ : M)).symm ⁻¹' (P₀ x₀ ∩ P x), Manifold.chartDensity I ρ x₀ y ∂μ :=
        hF.tsum_comm.symm
    _ = _ := tsum_congr fun x₀ ↦ (h2 x₀).tsum_eq

/-- **Well-definedness** (T1): for an integrable density obeying the `|det|` law, every chart
partition of the support computes the integral. -/
theorem Manifold.densityIntegral_eq_tsum [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    {ρ : Π x : M, (Fin n → TangentSpace I x) → W}
    (hρ : ∀ x (L : E →L[ℝ] E) b, ρ x (⇑L ∘ b) = |L.det| • ρ x b)
    (hi : Manifold.DensityIntegrable I ρ) {s : Set M} {P : M → Set M}
    (hP : Manifold.IsChartPartition I s P {x | ρ x ≠ 0}) :
    Manifold.densityIntegral I ρ = ∑' x : s, ∫ y in (extChartAt I (x : M)).target ∩
      (extChartAt I (x : M)).symm ⁻¹' P x, Manifold.chartDensity I ρ x y
        ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar := by
  unfold Manifold.densityIntegral
  rw [dite_eq_left hi]
  exact (Manifold.tsum_setIntegral_chartDensity_eq I _ hρ hi.choose_spec.1 hi.choose_spec.2.1
    hi.choose_spec.2.2 hP).symm

omit [NormedAddCommGroup W] [NormedSpace ℝ W] in
/-- Densities agreeing off a chart-null set have almost everywhere equal chart densities on every
chart domain. -/
theorem Manifold.ae_chartDensity_eq [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    {ρ ρ' : Π x : M, (Fin n → TangentSpace I x) → W} {N : Set M}
    (hN : ∀ x₀, Measure.addHaar ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' N) = 0)
    (h : ∀ x ∉ N, ρ x = ρ' x) (x₀ : M) :
    ∀ᵐ w ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar,
      w ∈ (extChartAt I x₀).target →
        Manifold.chartDensity I ρ x₀ w = Manifold.chartDensity I ρ' x₀ w := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (Measure.absolutelyContinuous_isAddHaarMeasure
    (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar Measure.addHaar (hN x₀))]
    with w hw hwt
  unfold Manifold.chartDensity
  rw [h _ fun hwN ↦ hw ⟨hwt, hwN⟩]

omit [NormedSpace ℝ W] in
/-- **Integrability ignores chart-null sets**: a density agreeing with an integrable one off a set
Haar-null in every chart is integrable. No `|det|` law is asked. -/
theorem Manifold.DensityIntegrable.congr [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    {ρ ρ' : Π x : M, (Fin n → TangentSpace I x) → W} (hi : Manifold.DensityIntegrable I ρ)
    {N : Set M}
    (hN : ∀ x₀, Measure.addHaar ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' N) = 0)
    (h : ∀ x ∉ N, ρ x = ρ' x) : Manifold.DensityIntegrable I ρ' := by
  obtain ⟨⟨s, P⟩, hP, hint, hsum⟩ := hi
  exact ⟨(s, P), hP.mono I (fun x hx ↦ (em (x ∈ N)).elim Or.inr fun hxN ↦
      Or.inl fun h0 ↦ hx ((h x hxN).symm.trans h0)) hN,
    fun x hx ↦ (hint x hx).congr_fun_ae ((ae_restrict_iff' (hP.2.1 x hx)).2
      ((Manifold.ae_chartDensity_eq I hN h x).mono fun w hw hwQ ↦ hw hwQ.1)),
    hsum.congr fun x ↦ setIntegral_congr_ae (hP.2.1 x x.2)
      ((Manifold.ae_chartDensity_eq I hN h x).mono fun w hw hwQ ↦ by rw [hw hwQ.1])⟩

omit [NormedSpace ℝ W] in
/-- Integrability of densities agreeing off a chart-null set is the same. -/
theorem Manifold.densityIntegrable_congr [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    {ρ ρ' : Π x : M, (Fin n → TangentSpace I x) → W} {N : Set M}
    (hN : ∀ x₀, Measure.addHaar ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' N) = 0)
    (h : ∀ x ∉ N, ρ x = ρ' x) :
    Manifold.DensityIntegrable I ρ ↔ Manifold.DensityIntegrable I ρ' :=
  ⟨fun hi ↦ hi.congr I hN h, fun hi ↦ hi.congr I hN fun x hx ↦ (h x hx).symm⟩

/-- **The integral ignores chart-null sets**: densities agreeing off a set Haar-null in every chart
have one integral, one of them obeying the `|det|` law (which makes the integral well defined). -/
theorem Manifold.densityIntegral_congr [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    {ρ ρ' : Π x : M, (Fin n → TangentSpace I x) → W}
    (hρ : ∀ x (L : E →L[ℝ] E) b, ρ x (⇑L ∘ b) = |L.det| • ρ x b) {N : Set M}
    (hN : ∀ x₀, Measure.addHaar ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' N) = 0)
    (h : ∀ x ∉ N, ρ x = ρ' x) :
    Manifold.densityIntegral I ρ = Manifold.densityIntegral I ρ' := by
  by_cases hi : Manifold.DensityIntegrable I ρ'
  · have hP : Manifold.IsChartPartition I hi.choose.1 hi.choose.2 {x | ρ x ≠ 0} :=
      hi.choose_spec.1.mono I (fun x hx ↦ (em (x ∈ N)).elim Or.inr fun hxN ↦
        Or.inl fun h0 ↦ hx ((h x hxN).trans h0)) hN
    rw [Manifold.densityIntegral_eq_tsum I hρ (hi.congr I hN fun x hx ↦ (h x hx).symm) hP,
      Manifold.densityIntegral, dite_eq_left hi]
    exact tsum_congr fun x ↦ setIntegral_congr_ae (hi.choose_spec.1.2.1 x x.2)
      ((Manifold.ae_chartDensity_eq I hN h x).mono fun w hw hwQ ↦ hw hwQ.1)
  · rw [Manifold.densityIntegral, Manifold.densityIntegral, dite_eq_right hi,
      dite_eq_right fun hi' ↦ hi (hi'.congr I hN h)]

/-- **Integrability is read on every chart partition**: a density with the `|det|` law is
integrable iff it is integrable on the pieces of any one chart partition of its support, with
summable norms. -/
theorem Manifold.densityIntegrable_iff [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    {ρ : Π x : M, (Fin n → TangentSpace I x) → W}
    (hρ : ∀ x (L : E →L[ℝ] E) b, ρ x (⇑L ∘ b) = |L.det| • ρ x b) {s : Set M} {P : M → Set M}
    (hP : Manifold.IsChartPartition I s P {x | ρ x ≠ 0}) :
    Manifold.DensityIntegrable I ρ ↔
      (∀ x ∈ s, IntegrableOn (Manifold.chartDensity I ρ x)
        ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' P x)
        (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar) ∧
      Summable fun x : s ↦ ∫ y in (extChartAt I (x : M)).target ∩
        (extChartAt I (x : M)).symm ⁻¹' P x, ‖Manifold.chartDensity I ρ x y‖
          ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar := by
  refine ⟨fun hd ↦ ?_, fun h ↦ ⟨(s, P), hP, h.1, h.2⟩⟩
  obtain ⟨hP₀, hint, hsum⟩ := hd.choose_spec
  set s₀ := hd.choose.1
  set P₀ := hd.choose.2
  set μ := (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar
  refine ⟨fun x _ ↦ (Manifold.integrableOn_chartDensity_target I μ hρ hP₀ hint hsum x).mono_set
    inter_subset_left, ?_⟩
  have : Countable s₀ := hP₀.1.to_subtype
  have hρ0n : ∀ x ∉ {x | ρ x ≠ 0}, ∀ b, ‖ρ x b‖ = 0 := fun x hx b ↦ by
    rw [not_not.1 hx]
    exact norm_zero
  have hρn : ∀ x (L : E →L[ℝ] E) b, ‖ρ x (⇑L ∘ b)‖ = |L.det| • ‖ρ x b‖ := fun x L b ↦ by
    rw [hρ, norm_smul, Real.norm_eq_abs, abs_abs, smul_eq_mul]
  have hA : ∀ (x : s) (x₀ : s₀), P x ∩ P₀ x₀ ⊆
      (extChartAt I (x₀ : M)).source ∩ (extChartAt I (x : M)).source :=
    fun x x₀ z hz ↦ ⟨hP₀.2.2.1 x₀ x₀.2 hz.2, hP.2.2.1 x x.2 hz.1⟩
  have hm : ∀ (x : s) (x₀ : s₀), MeasurableSet ((extChartAt I (x₀ : M)).target ∩
      (extChartAt I (x₀ : M)).symm ⁻¹' (P x ∩ P₀ x₀)) := fun x x₀ ↦ by
    rw [preimage_inter, inter_inter_distrib_left]
    exact (Manifold.measurableSet_extChartAt_target_inter I (hP.2.2.1 x x.2) (hP.2.1 x x.2)
      x₀).inter (hP₀.2.1 x₀ x₀.2)
  have h1 : ∀ x₀ : s₀, HasSum (fun x : s ↦ ∫ y in (extChartAt I (x₀ : M)).target ∩
      (extChartAt I (x₀ : M)).symm ⁻¹' (P₀ x₀ ∩ P x), ‖Manifold.chartDensity I ρ x₀ y‖ ∂μ)
      (∫ y in (extChartAt I (x₀ : M)).target ∩ (extChartAt I (x₀ : M)).symm ⁻¹' P₀ x₀,
        ‖Manifold.chartDensity I ρ x₀ y‖ ∂μ) := fun x₀ ↦
    Manifold.hasSum_setIntegral_chartDensity I μ (ρ := fun x b ↦ ‖ρ x b‖) hρ0n hP x₀
      (hP₀.2.1 x₀ x₀.2) (IntegrableOn.mono_set (hint x₀ x₀.2).norm
        (iUnion_subset fun _ ↦ inter_subset_inter_right _ (preimage_mono inter_subset_left)))
  have hG : Summable (uncurry fun (x : s) (x₀ : s₀) ↦ ∫ y in (extChartAt I (x₀ : M)).target ∩
      (extChartAt I (x₀ : M)).symm ⁻¹' (P₀ x₀ ∩ P x), ‖Manifold.chartDensity I ρ x₀ y‖ ∂μ) :=
    ((summable_prod_of_nonneg (f := fun q : s₀ × s ↦ ∫ y in (extChartAt I (q.1 : M)).target ∩
      (extChartAt I (q.1 : M)).symm ⁻¹' (P₀ q.1 ∩ P q.2), ‖Manifold.chartDensity I ρ q.1 y‖ ∂μ)
      fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _).2
      ⟨fun x₀ ↦ (h1 x₀).summable, by simpa only [(h1 _).tsum_eq] using hsum⟩).prod_symm
  have hrow : ∀ x : s, (fun x₀ : s₀ ↦ ∫ y in (extChartAt I (x₀ : M)).target ∩
      (extChartAt I (x₀ : M)).symm ⁻¹' (P₀ x₀ ∩ P x), ‖Manifold.chartDensity I ρ x₀ y‖ ∂μ) =
      fun x₀ : s₀ ↦ ∫ y in (extChartAt I (x : M)).target ∩
        (extChartAt I (x : M)).symm ⁻¹' (P x ∩ P₀ x₀), ‖Manifold.chartDensity I ρ x y‖ ∂μ :=
    fun x ↦ funext fun x₀ ↦ by
      rw [inter_comm (P₀ _)]
      exact (Manifold.setIntegral_chartDensity_eq I μ (ρ := fun x b ↦ ‖ρ x b‖) hρn
        (hA x x₀) (hm x x₀)).symm
  have h3 : ∀ x : s, HasSum (fun x₀ : s₀ ↦ ∫ y in (extChartAt I (x : M)).target ∩
      (extChartAt I (x : M)).symm ⁻¹' (P x ∩ P₀ x₀), ‖Manifold.chartDensity I ρ x y‖ ∂μ)
      (∫ y in (extChartAt I (x : M)).target ∩ (extChartAt I (x : M)).symm ⁻¹' P x,
        ‖Manifold.chartDensity I ρ x y‖ ∂μ) := fun x ↦
    Manifold.hasSum_setIntegral_chartDensity I μ (ρ := fun x b ↦ ‖ρ x b‖) hρ0n hP₀ x
      (hP.2.1 x x.2) (integrableOn_iUnion_of_summable_integral_norm
        (fun x₀ ↦ (Manifold.integrableOn_chartDensity_iff I μ hρ (hA x x₀) (hm x x₀)).2
          ((hint x₀ x₀.2).mono_set (inter_subset_inter_right _
            (preimage_mono inter_subset_right))))
        ((hG.prod_factor x).congr fun x₀ ↦ congrFun (hrow x) x₀)).norm
  exact (hG.prod).congr fun x ↦ by
    simp only [uncurry_apply_pair]
    rw [hrow x]
    exact (h3 x).tsum_eq

/-- **Additivity of the density integral**: the sum of two integrable densities with the `|det|`
law is integrable, with the sum of the integrals. Route: one chart partition of the union of the
two partitioned supports serves both (`Manifold.densityIntegrable_iff`, T1). -/
theorem Manifold.densityIntegrable_add_and_densityIntegral_add [IsManifold I 1 M]
    [Fact (finrank ℝ E = n)] {ρ₁ ρ₂ : Π x : M, (Fin n → TangentSpace I x) → W}
    (hρ₁ : ∀ x (L : E →L[ℝ] E) b, ρ₁ x (⇑L ∘ b) = |L.det| • ρ₁ x b)
    (hρ₂ : ∀ x (L : E →L[ℝ] E) b, ρ₂ x (⇑L ∘ b) = |L.det| • ρ₂ x b)
    (h₁ : Manifold.DensityIntegrable I ρ₁) (h₂ : Manifold.DensityIntegrable I ρ₂) :
    Manifold.DensityIntegrable I (ρ₁ + ρ₂) ∧
      Manifold.densityIntegral I (ρ₁ + ρ₂) =
        Manifold.densityIntegral I ρ₁ + Manifold.densityIntegral I ρ₂ := by
  obtain ⟨⟨s₁, P₁⟩, hP₁, -, -⟩ := id h₁
  obtain ⟨⟨s₂, P₂⟩, hP₂, -, -⟩ := id h₂
  have hm : ∀ x, MeasurableSet ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹'
      ((⋃ y ∈ s₁, P₁ y) ∪ ⋃ y ∈ s₂, P₂ y)) := fun x ↦ by
    rw [preimage_union, inter_union_distrib_left, preimage_iUnion₂, preimage_iUnion₂,
      inter_iUnion₂, inter_iUnion₂]
    exact (MeasurableSet.biUnion hP₁.1 fun y hy ↦ Manifold.measurableSet_extChartAt_target_inter
      I (hP₁.2.2.1 y hy) (hP₁.2.1 y hy) x).union
      (MeasurableSet.biUnion hP₂.1 fun y hy ↦ Manifold.measurableSet_extChartAt_target_inter I
        (hP₂.2.2.1 y hy) (hP₂.2.1 y hy) x)
  obtain ⟨Q, hQ, -⟩ := Manifold.exists_isChartPartition I (hP₁.1.union hP₂.1)
    (union_subset
      (iUnion₂_subset fun y hy ↦ (hP₁.2.2.1 y hy).trans
        (subset_biUnion_of_mem (u := fun x ↦ (extChartAt I x).source) (Or.inl hy)))
      (iUnion₂_subset fun y hy ↦ (hP₂.2.2.1 y hy).trans
        (subset_biUnion_of_mem (u := fun x ↦ (extChartAt I x).source) (Or.inr hy))))
    fun x _ ↦ hm x
  have hN : ∀ x₀, Measure.addHaar ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹'
      (({x | ρ₁ x ≠ 0} \ ⋃ y ∈ s₁, P₁ y) ∪ ({x | ρ₂ x ≠ 0} \ ⋃ y ∈ s₂, P₂ y))) = 0 := fun x₀ ↦ by
    rw [preimage_union, inter_union_distrib_left]
    exact measure_union_null (hP₁.2.2.2.2 x₀) (hP₂.2.2.2.2 x₀)
  have hsub : ∀ S : Set M, S ⊆ {x | ρ₁ x ≠ 0} ∪ {x | ρ₂ x ≠ 0} →
      Manifold.IsChartPartition I (s₁ ∪ s₂) Q S := fun S hS ↦
    hQ.mono I (fun x hx ↦ (hS hx).elim
      (fun h ↦ (em (x ∈ ⋃ y ∈ s₁, P₁ y)).elim (fun h' ↦ Or.inl (Or.inl h'))
        fun h' ↦ Or.inr (Or.inl ⟨h, h'⟩))
      fun h ↦ (em (x ∈ ⋃ y ∈ s₂, P₂ y)).elim (fun h' ↦ Or.inl (Or.inr h'))
        fun h' ↦ Or.inr (Or.inr ⟨h, h'⟩)) hN
  have hQ₁ := hsub _ subset_union_left
  have hQ₂ := hsub _ subset_union_right
  have hQ₁₂ := hsub {x | (ρ₁ + ρ₂) x ≠ 0} fun x hx ↦ by
    by_contra h
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at h
    exact hx (by rw [Pi.add_apply, h.1, h.2, add_zero])
  obtain ⟨hi₁, hs₁⟩ := (Manifold.densityIntegrable_iff I hρ₁ hQ₁).1 h₁
  obtain ⟨hi₂, hs₂⟩ := (Manifold.densityIntegrable_iff I hρ₂ hQ₂).1 h₂
  have hρ : ∀ x (L : E →L[ℝ] E) b, (ρ₁ + ρ₂) x (⇑L ∘ b) = |L.det| • (ρ₁ + ρ₂) x b :=
    fun x L b ↦ (congrArg₂ (· + ·) (hρ₁ x L b) (hρ₂ x L b)).trans (smul_add _ _ _).symm
  have hcd : ∀ x, Manifold.chartDensity I (ρ₁ + ρ₂) x =
      Manifold.chartDensity I ρ₁ x + Manifold.chartDensity I ρ₂ x := fun _ ↦ rfl
  have hi : Manifold.DensityIntegrable I (ρ₁ + ρ₂) :=
    (Manifold.densityIntegrable_iff I hρ hQ₁₂).2 ⟨fun x hx ↦ by
      rw [hcd]
      exact (hi₁ x hx).add (hi₂ x hx),
      (hs₁.add hs₂).of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun x ↦ by
        rw [hcd, ← integral_add (hi₁ x x.2).norm (hi₂ x x.2).norm]
        exact integral_mono ((hi₁ x x.2).add (hi₂ x x.2)).norm
          ((hi₁ x x.2).norm.add (hi₂ x x.2).norm) fun y ↦ norm_add_le _ _⟩
  refine ⟨hi, ?_⟩
  rw [Manifold.densityIntegral_eq_tsum I hρ hi hQ₁₂, Manifold.densityIntegral_eq_tsum I hρ₁ h₁ hQ₁,
    Manifold.densityIntegral_eq_tsum I hρ₂ h₂ hQ₂]
  by_cases hW : CompleteSpace W
  · rw [← (Summable.of_norm_bounded hs₁ fun x ↦ norm_integral_le_integral_norm _).tsum_add
      (Summable.of_norm_bounded hs₂ fun x ↦ norm_integral_le_integral_norm _)]
    exact tsum_congr fun x ↦ by
      rw [hcd]
      exact integral_add (hi₁ x x.2) (hi₂ x x.2)
  · simp [integral_of_not_completeSpace hW]

/-- **Finite additivity of the density integral**: a finite sum of integrable densities with the
`|det|` law is integrable, with the sum of the integrals. -/
theorem Manifold.densityIntegrable_finset_sum_and_densityIntegral_finset_sum [IsManifold I 1 M]
    [Fact (finrank ℝ E = n)] {ι : Type*} (s : Finset ι)
    {ρ : ι → Π x : M, (Fin n → TangentSpace I x) → W}
    (hρ : ∀ i, ∀ x (L : E →L[ℝ] E) b, ρ i x (⇑L ∘ b) = |L.det| • ρ i x b)
    (hi : ∀ i ∈ s, Manifold.DensityIntegrable I (ρ i)) :
    Manifold.DensityIntegrable I (fun x b ↦ ∑ i ∈ s, ρ i x b) ∧
      Manifold.densityIntegral I (fun x b ↦ ∑ i ∈ s, ρ i x b) =
        ∑ i ∈ s, Manifold.densityIntegral I (ρ i) := by
  classical
  have key : (∀ x (L : E →L[ℝ] E) b,
      ∑ i ∈ s, ρ i x (⇑L ∘ b) = |L.det| • ∑ i ∈ s, ρ i x b) ∧
      Manifold.DensityIntegrable I (fun x b ↦ ∑ i ∈ s, ρ i x b) ∧
      Manifold.densityIntegral I (fun x b ↦ ∑ i ∈ s, ρ i x b) =
        ∑ i ∈ s, Manifold.densityIntegral I (ρ i) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨fun x L b ↦ (smul_zero _).symm, Manifold.densityIntegrable_zero I,
        Manifold.densityIntegral_zero I⟩
    | insert a s ha ih =>
      obtain ⟨h₀, h₁, h₂⟩ := ih fun i hi' ↦ hi i (Finset.mem_insert_of_mem hi')
      obtain ⟨h₃, h₄⟩ := Manifold.densityIntegrable_add_and_densityIntegral_add I (hρ a) h₀
        (hi a (Finset.mem_insert_self a s)) h₁
      simp only [Finset.sum_insert ha]
      exact ⟨fun x L b ↦ (congrArg₂ (· + ·) (hρ a x L b) (h₀ x L b)).trans (smul_add _ _ _).symm,
        h₃, h₄.trans (congrArg _ h₂)⟩
  exact key.2

/-- **Locality**: a density with the `|det|` law supported in one chart integrates as its chart
density there. The model space is the one-chart case. No integrability is assumed: an integrable
density is integrable in every chart (`Manifold.integrableOn_chartDensity_target`), so off
integrability both sides vanish. -/
theorem Manifold.densityIntegral_eq_setIntegral [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    {ρ : Π x : M, (Fin n → TangentSpace I x) → W}
    (hρ : ∀ x (L : E →L[ℝ] E) b, ρ x (⇑L ∘ b) = |L.det| • ρ x b) {x₀ : M}
    (hs : {x | ρ x ≠ 0} ⊆ (extChartAt I x₀).source) :
    Manifold.densityIntegral I ρ = ∫ y in (extChartAt I x₀).target, Manifold.chartDensity I ρ x₀ y
      ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar := by
  by_cases hi : IntegrableOn (Manifold.chartDensity I ρ x₀) (extChartAt I x₀).target
    (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar
  swap
  · rw [integral_undef hi]
    unfold Manifold.densityIntegral
    exact dite_eq_right fun hd ↦ hi (Manifold.integrableOn_chartDensity_target I _ hρ
      hd.choose_spec.1 hd.choose_spec.2.1 hd.choose_spec.2.2 x₀)
  have ht : (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' (extChartAt I x₀).source =
      (extChartAt I x₀).target :=
    inter_eq_left.2 fun _ hy ↦ (extChartAt I x₀).map_target hy
  have hP : Manifold.IsChartPartition I {x₀} (fun _ ↦ (extChartAt I x₀).source)
      {x | ρ x ≠ 0} :=
    ⟨countable_singleton x₀,
      fun x _ ↦ (isOpen_extChartAt_source x₀).measurableSet_extChartAt_target_inter I x,
      by rintro x rfl; exact subset_rfl, pairwiseDisjoint_singleton _ _,
      fun _ ↦ by rw [biUnion_singleton, sdiff_eq_empty.2 hs, preimage_empty, inter_empty,
        measure_empty]⟩
  rw [Manifold.densityIntegral_eq_tsum I hρ
    ⟨({x₀}, fun _ ↦ (extChartAt I x₀).source), hP, by rintro x rfl; rwa [ht],
      Summable.of_finite⟩ hP, tsum_singleton x₀
      fun x ↦ ∫ y in (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (extChartAt I x₀).source,
        Manifold.chartDensity I ρ x y
          ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar, ht]

/-- **On the model space** a density with the `|det|` law integrates as its value on the model
basis against that basis's Haar measure: locality (`Manifold.densityIntegral_eq_setIntegral`) in
the one chart. -/
theorem Manifold.densityIntegral_modelSpace [Fact (finrank ℝ E = n)]
    {ρ : Π x : E, (Fin n → TangentSpace 𝓘(ℝ, E) x) → W}
    (hρ : ∀ x (L : E →L[ℝ] E) b, ρ x (⇑L ∘ b) = |L.det| • ρ x b) :
    Manifold.densityIntegral 𝓘(ℝ, E) ρ = ∫ x, ρ x (finBasisOfFinrankEq ℝ E Fact.out)
      ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar := by
  rw [Manifold.densityIntegral_eq_setIntegral 𝓘(ℝ, E) hρ (x₀ := (0 : E))
    (by rw [extChartAt_model_space_eq_id]; exact subset_univ _)]
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_target, Measure.restrict_univ]
  unfold Manifold.chartDensity
  simp [chartAt_self_eq]
  rfl

open Filter in
open scoped Topology in
/-- **Dominated convergence for the density integral**: densities with the `|det|` law, integrable,
bounded by a fixed multiple of one integrable density, and converging off a chart-null set, have
an integrable limit whose integral is the limit of their integrals. Route: one chart partition of
the dominating support serves them all (T1); dominated convergence on each piece, then on the sum
(Tannery). -/
theorem Manifold.densityIntegrable_and_tendsto_densityIntegral [IsManifold I 1 M]
    [Fact (finrank ℝ E = n)] {ρ : ℕ → Π x : M, (Fin n → TangentSpace I x) → W}
    {ρ' ρ₀ : Π x : M, (Fin n → TangentSpace I x) → W}
    (hρ : ∀ m x (L : E →L[ℝ] E) b, ρ m x (⇑L ∘ b) = |L.det| • ρ m x b)
    (hρ' : ∀ x (L : E →L[ℝ] E) b, ρ' x (⇑L ∘ b) = |L.det| • ρ' x b)
    (hi : ∀ m, Manifold.DensityIntegrable I (ρ m)) (hρ₀ : Manifold.DensityIntegrable I ρ₀)
    {C : ℝ} (hdom : ∀ m x b, ‖ρ m x b‖ ≤ C * ‖ρ₀ x b‖) {N : Set M}
    (hN : ∀ x₀, Measure.addHaar ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' N) = 0)
    (hlim : ∀ x ∉ N, ∀ b, Tendsto (fun m ↦ ρ m x b) atTop (𝓝 (ρ' x b))) :
    Manifold.DensityIntegrable I ρ' ∧
      Tendsto (fun m ↦ Manifold.densityIntegral I (ρ m)) atTop
        (𝓝 (Manifold.densityIntegral I ρ')) := by
  obtain ⟨⟨s, P⟩, hP, hint, hsum⟩ := hρ₀
  set μ := (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar
  have : Countable s := hP.1.to_subtype
  have hz : ∀ x, ρ₀ x = 0 → ∀ m b, ρ m x b = 0 := fun x hx m b ↦
    norm_le_zero_iff.1 ((hdom m x b).trans (by rw [hx]; simp))
  have hPm : ∀ m, Manifold.IsChartPartition I s P {x | ρ m x ≠ 0} := fun m ↦
    hP.mono I (fun x hx ↦ Or.inl fun h0 ↦ hx (funext (hz x h0 m))) (N := ∅) fun _ ↦ by simp
  have hP' : Manifold.IsChartPartition I s P {x | ρ' x ≠ 0} :=
    hP.mono I (fun x hx ↦ (em (x ∈ N)).elim Or.inr fun hxN ↦ Or.inl fun h0 ↦ hx (funext fun b ↦
      tendsto_nhds_unique (hlim x hxN b) (by simp only [hz x h0 _ b]; exact tendsto_const_nhds)))
      hN
  have hae : ∀ x : M, ∀ᵐ y ∂μ, y ∈ (extChartAt I x).target →
      Tendsto (fun m ↦ Manifold.chartDensity I (ρ m) x y) atTop
        (𝓝 (Manifold.chartDensity I ρ' x y)) := fun x ↦ by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (Measure.absolutelyContinuous_isAddHaarMeasure
      μ Measure.addHaar (hN x))] with y hy hyt
    exact hlim _ (fun h ↦ hy ⟨hyt, h⟩) _
  have hmeas : ∀ m x, AEStronglyMeasurable (Manifold.chartDensity I (ρ m) x)
      (μ.restrict (extChartAt I x).target) := fun m x ↦
    (Manifold.integrableOn_chartDensity_target I μ (hρ m) (hi m).choose_spec.1
      (hi m).choose_spec.2.1 (hi m).choose_spec.2.2 x).aestronglyMeasurable
  have hbd : ∀ m x y, ‖Manifold.chartDensity I (ρ m) x y‖ ≤
      C * ‖Manifold.chartDensity I ρ₀ x y‖ := fun m x y ↦ hdom m _ _
  have hlimS : ∀ x ∈ s, ∀ᵐ y ∂(μ.restrict ((extChartAt I x).target ∩
      (extChartAt I x).symm ⁻¹' P x)), Tendsto (fun m ↦ Manifold.chartDensity I (ρ m) x y) atTop
        (𝓝 (Manifold.chartDensity I ρ' x y)) := fun x hx ↦
    (ae_restrict_iff' (hP.2.1 x hx)).2 ((hae x).mono fun y hy hyS ↦ hy hyS.1)
  have hmeas' : ∀ x ∈ s, AEStronglyMeasurable (Manifold.chartDensity I ρ' x)
      (μ.restrict ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' P x)) := fun x hx ↦
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun m ↦ (hmeas m x).mono_measure (Measure.restrict_mono inter_subset_left le_rfl))
      (hlimS x hx)
  have hbd' : ∀ x ∈ s, ∀ᵐ y ∂(μ.restrict ((extChartAt I x).target ∩
      (extChartAt I x).symm ⁻¹' P x)), ‖Manifold.chartDensity I ρ' x y‖ ≤
        C * ‖Manifold.chartDensity I ρ₀ x y‖ := fun x hx ↦
    (hlimS x hx).mono fun y hy ↦ le_of_tendsto' (tendsto_norm.comp hy) fun m ↦ hbd m x y
  have hint' : ∀ x ∈ s, IntegrableOn (Manifold.chartDensity I ρ' x)
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' P x) μ := fun x hx ↦
    Integrable.mono' ((hint x hx).norm.const_mul C) (hmeas' x hx) (hbd' x hx)
  have hle : ∀ x : s, ∫ y in (extChartAt I (x : M)).target ∩
      (extChartAt I (x : M)).symm ⁻¹' P x, ‖Manifold.chartDensity I ρ' x y‖ ∂μ ≤
        C * ∫ y in (extChartAt I (x : M)).target ∩ (extChartAt I (x : M)).symm ⁻¹' P x,
          ‖Manifold.chartDensity I ρ₀ x y‖ ∂μ := fun x ↦ by
    rw [← integral_const_mul]
    exact integral_mono_ae (hint' x x.2).norm ((hint x x.2).norm.const_mul C) (hbd' x x.2)
  have hi' : Manifold.DensityIntegrable I ρ' :=
    ⟨(s, P), hP', hint', Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      hle (hsum.mul_left C)⟩
  refine ⟨hi', ?_⟩
  rw [funext fun m ↦ Manifold.densityIntegral_eq_tsum I (hρ m) (hi m) (hPm m),
    Manifold.densityIntegral_eq_tsum I hρ' hi' hP']
  by_cases hW : CompleteSpace W
  · refine tendsto_tsum_of_dominated_convergence (hsum.mul_left C) (fun x ↦ ?_)
      (Eventually.of_forall fun m x ↦ ?_)
    · exact tendsto_integral_of_dominated_convergence (fun y ↦ C * ‖Manifold.chartDensity I ρ₀ x y‖)
        (fun m ↦ (hmeas m x).mono_measure (Measure.restrict_mono inter_subset_left le_rfl))
        ((hint x x.2).norm.const_mul C) (fun m ↦ Eventually.of_forall (hbd m x)) (hlimS x x.2)
    · rw [← integral_const_mul]
      exact norm_integral_le_of_norm_le ((hint x x.2).norm.const_mul C)
        (Eventually.of_forall (hbd m x))
  · simp only [integral_of_not_completeSpace hW, tsum_zero]
    exact tendsto_const_nhds

section Naturality

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H')
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

omit [FiniteDimensional ℝ E'] in
/-- **Measurability is carried by continuous injective maps** (Lusin–Souslin): for `f` continuous
and injective on `A`, a reading of `A` measurable in the chart at `x` makes the reading of `f '' A`
measurable in the chart at `y`. -/
theorem Manifold.measurableSet_extChartAt_target_inter_image {f : M → N} {x : M} {y : N}
    {A : Set M} (hA : A ⊆ (extChartAt I x).source ∩ f ⁻¹' (extChartAt J y).source)
    (hm : MeasurableSet ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' A))
    (hf : ContinuousOn f A) (hinj : InjOn f A) :
    MeasurableSet ((extChartAt J y).target ∩ (extChartAt J y).symm ⁻¹' (f '' A)) := by
  rw [← Manifold.image_extChartAt_comp_comp_symm I J f hA]
  exact hm.image_of_continuousOn_injOn
    ((continuousOn_extChartAt y).comp (hf.comp ((continuousOn_extChartAt_symm x).mono
      inter_subset_left) fun _ hz ↦ hz.2) fun _ hz ↦ (hA hz.2).2)
    (Manifold.injOn_extChartAt_comp_comp_symm I J hinj x fun _ ha ↦ (hA ha).2)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- **Measurability across a continuous map**: for `P` inside the chart at `y` and the
`f`-preimage of the chart at `x`, measurable in the chart at `y`, with `f` continuous on `P`, and
`B` measurable in the chart at `x`, the reading of `P ∩ f ⁻¹' B` at `y` is measurable. -/
theorem Manifold.measurableSet_extChartAt_target_inter_inter_preimage {f : M → N} {y : M} {x : N}
    {P : Set M} (hP : P ⊆ (extChartAt I y).source ∩ f ⁻¹' (extChartAt J x).source)
    (hPm : MeasurableSet ((extChartAt I y).target ∩ (extChartAt I y).symm ⁻¹' P))
    (hf : ContinuousOn f P) {B : Set N}
    (hB : MeasurableSet ((extChartAt J x).target ∩ (extChartAt J x).symm ⁻¹' B)) :
    MeasurableSet ((extChartAt I y).target ∩ (extChartAt I y).symm ⁻¹' (P ∩ f ⁻¹' B)) := by
  classical
  have hc : ContinuousOn (extChartAt J x ∘ f ∘ (extChartAt I y).symm)
      ((extChartAt I y).target ∩ (extChartAt I y).symm ⁻¹' P) :=
    (continuousOn_extChartAt x).comp (hf.comp ((continuousOn_extChartAt_symm y).mono
      inter_subset_left) fun _ hz ↦ hz.2) fun _ hz ↦ (hP hz.2).2
  have h : (extChartAt I y).target ∩ (extChartAt I y).symm ⁻¹' (P ∩ f ⁻¹' B) =
      ((extChartAt I y).target ∩ (extChartAt I y).symm ⁻¹' P) ∩
        ((extChartAt I y).target ∩ (extChartAt I y).symm ⁻¹' P).piecewise
          (extChartAt J x ∘ f ∘ (extChartAt I y).symm) (fun _ ↦ 0) ⁻¹'
            ((extChartAt J x).target ∩ (extChartAt J x).symm ⁻¹' B) := by
    ext z
    refine ⟨fun ⟨hz, hzP, hzB⟩ ↦ ⟨⟨hz, hzP⟩, ?_⟩, fun ⟨⟨hz, hzP⟩, hzB⟩ ↦ ⟨hz, hzP, ?_⟩⟩
    · rw [mem_preimage, piecewise_eq_of_mem _ _ _ (mem_inter hz hzP)]
      refine ⟨(extChartAt J x).map_source (hP hzP).2, ?_⟩
      rw [mem_preimage, comp_apply, comp_apply, (extChartAt J x).left_inv (hP hzP).2]
      exact hzB
    · rw [mem_preimage, piecewise_eq_of_mem _ _ _ (mem_inter hz hzP)] at hzB
      simpa only [mem_preimage, comp_apply, (extChartAt J x).left_inv (hP hzP).2] using hzB.2
  rw [h]
  exact hPm.inter (hc.measurable_piecewise continuousOn_const hPm hB)

/-- **Null sets are carried by differentiable maps** between manifolds of one dimension: a reading
of `A` Haar-null in the chart at `x` makes the reading of `f '' A` Haar-null in the chart at `y`,
for `f` differentiable on `A`. -/
theorem Manifold.addHaar_extChartAt_target_inter_image_eq_zero [IsManifold I 1 M]
    [IsManifold J 1 N] (hEE' : finrank ℝ E = finrank ℝ E') {f : M → N} {x : M} {y : N}
    {A : Set M} (hA : A ⊆ (extChartAt I x).source ∩ f ⁻¹' (extChartAt J y).source)
    (hf : ∀ a ∈ A, MDifferentiableAt I J f a)
    (h0 : Measure.addHaar ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' A) = 0) :
    Measure.addHaar ((extChartAt J y).target ∩ (extChartAt J y).symm ⁻¹' (f '' A)) = 0 := by
  obtain ⟨T⟩ : Nonempty (E ≃L[ℝ] E') := ⟨.ofFinrankEq hEE'⟩
  rw [← Manifold.image_extChartAt_comp_comp_symm I J f hA,
    ← T.image_symm_image ((extChartAt J y ∘ f ∘ (extChartAt I x).symm) '' _),
    ← image_comp T.symm]
  refine Measure.absolutelyContinuous_isAddHaarMeasure _ (Measure.map T Measure.addHaar) ?_
  rw [MeasurableEmbedding.map_apply (f := T) T.toHomeomorph.measurableEmbedding,
    T.injective.preimage_image]
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _
    (fun z hz ↦ ((T.symm : E' →L[ℝ] E).hasFDerivAt.comp_hasFDerivWithinAt z
      (Manifold.hasFDerivWithinAt_extChartAt_comp_comp_symm I J hz.1 (hf _ hz.2)
        (hA hz.2).2)).differentiableWithinAt.mono
      (inter_subset_left.trans (extChartAt_target_subset_range x))) h0

/-- **Chart-null sets are chart-free**: a set inside the chart at `a`, Haar-null in that chart, is
Haar-null in every chart. -/
theorem Manifold.addHaar_extChartAt_target_inter_eq_zero [IsManifold I 1 M] {a : M} {B : Set M}
    (hB : B ⊆ (extChartAt I a).source)
    (h0 : Measure.addHaar ((extChartAt I a).target ∩ (extChartAt I a).symm ⁻¹' B) = 0) (b : M) :
    Measure.addHaar ((extChartAt I b).target ∩ (extChartAt I b).symm ⁻¹' B) = 0 := by
  have h := Manifold.addHaar_extChartAt_target_inter_image_eq_zero I I rfl (f := id) (x := a)
    (y := b) (A := (extChartAt I b).source ∩ B) (fun _ hz ↦ ⟨hB hz.2, hz.1⟩)
    (fun _ _ ↦ mdifferentiableAt_id) (measure_mono_null (inter_subset_inter_right _
      (preimage_mono inter_subset_right)) h0)
  have hsE : (extChartAt I b).target ∩ (extChartAt I b).symm ⁻¹' ((extChartAt I b).source ∩ B) =
      (extChartAt I b).target ∩ (extChartAt I b).symm ⁻¹' B :=
    (extChartAt I b).symm.source_inter_preimage_target_inter B
  rwa [image_id, hsE] at h

/-- **Measurable chart-null hulls**: a chart-null set meets a Lindelöf set inside a set that is
measurable and Haar-null in every chart. -/
theorem Manifold.exists_superset_addHaar_eq_zero [IsManifold I 1 M] {S N : Set M}
    (hS : IsLindelof S)
    (hN : ∀ x, Measure.addHaar ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' N) = 0) :
    ∃ N' : Set M, N ∩ S ⊆ N' ∧ ∀ x,
      MeasurableSet ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' N') ∧
        Measure.addHaar ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' N') = 0 := by
  obtain ⟨t, ht, -, hSt⟩ := hS.elim_nhds_subcover (fun x ↦ (extChartAt I x).source)
    fun x _ ↦ extChartAt_source_mem_nhds (I := I) x
  have htgt : ∀ c : M, MeasurableSet (extChartAt I c).target := fun c ↦ by
    simpa using isOpen_univ.measurableSet_extChartAt_target_inter I c
  have hread : ∀ c : M, (extChartAt I c).target ∩ (extChartAt I c).symm ⁻¹'
      ((extChartAt I c).symm '' (toMeasurable Measure.addHaar ((extChartAt I c).target ∩
        (extChartAt I c).symm ⁻¹' N) ∩ (extChartAt I c).target)) =
      toMeasurable Measure.addHaar ((extChartAt I c).target ∩ (extChartAt I c).symm ⁻¹' N) ∩
        (extChartAt I c).target := fun c ↦ by
    ext z
    refine ⟨fun ⟨hz, w, hw, hwz⟩ ↦ ?_, fun hz ↦ ⟨hz.2, z, hz, rfl⟩⟩
    rwa [← (extChartAt I c).symm.injOn hw.2 hz hwz]
  have hsub : ∀ c : M, (extChartAt I c).symm '' (toMeasurable Measure.addHaar
      ((extChartAt I c).target ∩ (extChartAt I c).symm ⁻¹' N) ∩ (extChartAt I c).target) ⊆
        (extChartAt I c).source :=
    fun c ↦ image_subset_iff.2 fun _ hz ↦ (extChartAt I c).map_target hz.2
  refine ⟨⋃ c ∈ t, (extChartAt I c).symm '' (toMeasurable Measure.addHaar
    ((extChartAt I c).target ∩ (extChartAt I c).symm ⁻¹' N) ∩ (extChartAt I c).target),
    fun p ⟨hpN, hpS⟩ ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨c, hc, hpc⟩ := mem_iUnion₂.1 (hSt hpS)
    refine mem_iUnion₂.2 ⟨c, hc, extChartAt I c p, ⟨subset_toMeasurable _ _
      ⟨(extChartAt I c).map_source hpc, ?_⟩, (extChartAt I c).map_source hpc⟩,
        (extChartAt I c).left_inv hpc⟩
    rw [mem_preimage, (extChartAt I c).left_inv hpc]
    exact hpN
  · rw [preimage_iUnion₂, inter_iUnion₂]
    exact ⟨MeasurableSet.biUnion ht fun c _ ↦ Manifold.measurableSet_extChartAt_target_inter I
      (hsub c) (by rw [hread]; exact (measurableSet_toMeasurable _ _).inter (htgt c)) x,
      (measure_biUnion_null_iff ht).2 fun c _ ↦ Manifold.addHaar_extChartAt_target_inter_eq_zero I
        (hsub c) (by
          rw [hread]
          exact measure_mono_null inter_subset_left (by rw [measure_toMeasurable]; exact hN c))
        x⟩

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E'] in
/-- **Change of frame against a chart density**: for `p` in the chart at `y` and a linear map `K`
from the model `E` into `T_p N`, the density on the frame `K ∘ e` is the chart density at `y`
times `|det|` of `K` read in the chart and carried back by `T`, a linear equivalence taking the
model basis of `E` to that of `E'`. -/
theorem Manifold.abs_det_smul_chartDensity_eq [IsManifold J 1 N] [Fact (finrank ℝ E = n)]
    [Fact (finrank ℝ E' = n)] {ρ : Π y : N, (Fin n → TangentSpace J y) → W}
    (hρ : ∀ y (L : E' →L[ℝ] E') b, ρ y (⇑L ∘ b) = |L.det| • ρ y b) (T : E ≃L[ℝ] E')
    (hT : ∀ i, T (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n) i) =
      finBasisOfFinrankEq ℝ E' (Fact.out : finrank ℝ E' = n) i)
    {y p : N} (hp : p ∈ (extChartAt J y).source) (K : E →L[ℝ] E') :
    |((T.symm : E' →L[ℝ] E).comp ((tangentCoordChange J p y p).comp K)).det| •
        Manifold.chartDensity J ρ y (extChartAt J y p) =
      ρ p (⇑K ∘ ⇑(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n))) := by
  have key : ⇑((tangentCoordChange J y p p).comp (((T : E →L[ℝ] E').comp
      (((T.symm : E' →L[ℝ] E).comp ((tangentCoordChange J p y p).comp K)).comp
        (T.symm : E' →L[ℝ] E))).comp (tangentCoordChange J p y p))) ∘
      (⇑(tangentCoordChange J y p p) ∘ ⇑(finBasisOfFinrankEq ℝ E' (Fact.out : finrank ℝ E' = n))) =
      ⇑K ∘ ⇑(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)) := by
    funext i
    simp only [comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      tangentCoordChange_comp ⟨⟨hp, mem_extChartAt_source _⟩, hp⟩, tangentCoordChange_self hp,
      ← hT, T.symm_apply_apply, T.apply_symm_apply,
      tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hp⟩, mem_extChartAt_source _⟩,
      tangentCoordChange_self (mem_extChartAt_source _)]
  unfold Manifold.chartDensity
  rw [(extChartAt J y).left_inv hp]
  exact (congrArg (fun r : ℝ ↦ |r| • ρ p _) ((Manifold.det_tangentCoordChange_conj J hp _).trans
    (LinearMap.det_conj _ T.toLinearEquiv))).symm.trans ((hρ p _ _).symm.trans
      (congrArg (ρ p) key))

/-- **Chart-null sets pull back along a diffeomorphism**: a set Haar-null in every chart of `N` has
preimage Haar-null in every chart of `M`. -/
theorem Manifold.addHaar_extChartAt_target_inter_preimage_eq_zero [IsManifold I 1 M]
    [IsManifold J 1 N] (hEE' : finrank ℝ E = finrank ℝ E') (Φ : Diffeomorph I J M N 1)
    {Z : Set N}
    (hZ : ∀ y, Measure.addHaar ((extChartAt J y).target ∩ (extChartAt J y).symm ⁻¹' Z) = 0)
    (x : M) :
    Measure.addHaar ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (Φ ⁻¹' Z)) = 0 := by
  obtain ⟨u, hu, -, huc⟩ := ((Manifold.isLindelof_extChartAt_source I x).image
    Φ.continuous).elim_nhds_subcover (fun y ↦ (extChartAt J y).source)
      fun y _ ↦ extChartAt_source_mem_nhds y
  refine measure_mono_null (fun z hz ↦ ?_) ((measure_biUnion_null_iff hu).2 fun y _ ↦
    Manifold.addHaar_extChartAt_target_inter_image_eq_zero J I hEE'.symm (f := Φ.symm)
      (A := Z ∩ (extChartAt J y).source ∩ Φ.symm ⁻¹' (extChartAt I x).source)
      (fun _ ha ↦ ⟨ha.1.2, ha.2⟩) (fun _ _ ↦ Φ.symm.mdifferentiable one_ne_zero _)
      (measure_mono_null (inter_subset_inter_right _
        (preimage_mono fun _ ha ↦ ha.1.1)) (hZ y)))
  obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (huc (mem_image_of_mem Φ
    ((extChartAt I x).map_target hz.1)))
  exact mem_iUnion₂.2 ⟨y, hy, hz.1, Φ ((extChartAt I x).symm z), ⟨⟨hz.2, hzy⟩, by
    rw [mem_preimage, Φ.symm_apply_apply]; exact (extChartAt I x).map_target hz.1⟩,
    Φ.symm_apply_apply _⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] in
/-- The pullback of a density along a `C^1` diffeomorphism obeys the `|det|` law. -/
theorem Manifold.comp_diffeomorph_abs_det_smul [IsManifold I 1 M] [IsManifold J 1 N]
    (Φ : Diffeomorph I J M N 1) {ρ : Π y : N, (Fin n → TangentSpace J y) → W}
    (hρ : ∀ y (L : E' →L[ℝ] E') b, ρ y (⇑L ∘ b) = |L.det| • ρ y b) (x : M) (L : E →L[ℝ] E)
    (b : Fin n → E) :
    ρ (Φ x) (⇑(mfderiv I J Φ x) ∘ ⇑L ∘ b) = |L.det| • ρ (Φ x) (⇑(mfderiv I J Φ x) ∘ b) := by
  refine (congrArg (ρ (Φ x)) (funext fun i ↦ ?_)).trans
    ((hρ (Φ x) ((Φ.mfderivToContinuousLinearEquiv one_ne_zero x).toContinuousLinearMap.comp
      (L.comp (Φ.mfderivToContinuousLinearEquiv one_ne_zero x).symm.toContinuousLinearMap))
        (⇑(mfderiv I J Φ x) ∘ b)).trans (congrArg (fun r : ℝ ↦ |r| • _)
          (LinearMap.det_conj _ (Φ.mfderivToContinuousLinearEquiv one_ne_zero x).toLinearEquiv)))
  rw [← Φ.mfderivToContinuousLinearEquiv_coe one_ne_zero]
  exact congrArg (Φ.mfderivToContinuousLinearEquiv one_ne_zero x) (congrArg L
    ((Φ.mfderivToContinuousLinearEquiv one_ne_zero x).symm_apply_apply (b i))).symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] in
/-- Pulling back along `Φ` and then along `Φ⁻¹` returns the density. -/
theorem Manifold.comp_diffeomorph_symm_comp [IsManifold I 1 M] [IsManifold J 1 N]
    (Φ : Diffeomorph I J M N 1) (ρ : Π y : N, (Fin n → TangentSpace J y) → W) :
    (fun y b ↦ ρ (Φ (Φ.symm y)) (⇑(mfderiv I J Φ (Φ.symm y)) ∘ ⇑(mfderiv J I Φ.symm y) ∘ b)) =
      ρ := by
  funext y b
  rw [← comp_assoc, ← ContinuousLinearMap.coe_comp, ← mfderiv_comp y
    (Φ.mdifferentiable one_ne_zero _) (Φ.symm.mdifferentiable one_ne_zero y),
    (funext Φ.apply_symm_apply : ⇑Φ ∘ ⇑Φ.symm = id), mfderiv_id]
  exact congrArg (fun p ↦ ρ p b) (Φ.apply_symm_apply y)

/-- **Change of variables along a map with a derivative field** (the area formula for a density
across a map differentiable only within `A`): for `f` injective on `A`, whose reading between the
chart at `x` and the chart at `y` has derivative within the reading of `A` given by `D`, the chart
integral of a density over `f '' A` is the chart integral over `A` of its pullback along `D`. -/
theorem Manifold.setIntegral_chartDensity_comp_of_hasFDerivWithinAt [IsManifold I 1 M]
    [IsManifold J 1 N]
    [Fact (finrank ℝ E = n)] [Fact (finrank ℝ E' = n)]
    {ρ : Π y : N, (Fin n → TangentSpace J y) → W}
    (hρ : ∀ y (L : E' →L[ℝ] E') b, ρ y (⇑L ∘ b) = |L.det| • ρ y b) {f : M → N}
    (D : Π x : M, TangentSpace I x →L[ℝ] TangentSpace J (f x)) {x : M} {y : N}
    {A : Set M} (hA : A ⊆ (extChartAt I x).source ∩ f ⁻¹' (extChartAt J y).source)
    (hm : MeasurableSet ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' A))
    (hd : ∀ z ∈ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' A,
      HasFDerivWithinAt (extChartAt J y ∘ f ∘ (extChartAt I x).symm)
        ((tangentCoordChange J (f ((extChartAt I x).symm z)) y (f ((extChartAt I x).symm z))).comp
          ((D ((extChartAt I x).symm z)).comp
            (tangentCoordChange I x ((extChartAt I x).symm z) ((extChartAt I x).symm z))))
        ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' A) z)
    (hinj : InjOn f A) :
    ∫ v in (extChartAt J y).target ∩ (extChartAt J y).symm ⁻¹' (f '' A),
        Manifold.chartDensity J ρ y v
          ∂(finBasisOfFinrankEq ℝ E' (Fact.out : finrank ℝ E' = n)).addHaar =
      ∫ z in (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' A,
        Manifold.chartDensity I (fun x b ↦ ρ (f x) (⇑(D x) ∘ b)) x z
          ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar := by
  obtain ⟨T, hT⟩ : ∃ T : E ≃L[ℝ] E', ∀ i,
      T (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n) i) =
        finBasisOfFinrankEq ℝ E' (Fact.out : finrank ℝ E' = n) i :=
    ⟨((finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).equiv
      (finBasisOfFinrankEq ℝ E' (Fact.out : finrank ℝ E' = n))
        (Equiv.refl _)).toContinuousLinearEquiv, fun i ↦ by simp⟩
  refine ((Basis.measurePreserving_addHaar _ _ T hT).setIntegral_preimage_emb
    T.toHomeomorph.measurableEmbedding (Manifold.chartDensity J ρ y) _).symm.trans ?_
  rw [← T.image_symm_eq_preimage, ← Manifold.image_extChartAt_comp_comp_symm I J f hA,
    ← image_comp T.symm, integral_image_eq_integral_abs_det_fderiv_smul _ hm
      (fun z hz ↦ T.symm.hasFDerivAt.comp_hasFDerivWithinAt z (hd z hz))
      fun _ h₁ _ h₂ h ↦ Manifold.injOn_extChartAt_comp_comp_symm I J hinj x
        (fun _ ha ↦ (hA ha).2) h₁ h₂ (T.symm.injective h)]
  refine setIntegral_congr_fun hm fun z hz ↦ ?_
  simp only [comp_apply, ContinuousLinearEquiv.apply_symm_apply]
  exact Manifold.abs_det_smul_chartDensity_eq J hρ T hT (hA hz.2).2
    ((D ((extChartAt I x).symm z)).comp
      (tangentCoordChange I x ((extChartAt I x).symm z) ((extChartAt I x).symm z)))

/-- Integrability across a map with a derivative field: under the hypotheses of
`Manifold.setIntegral_chartDensity_comp_of_hasFDerivWithinAt`, a density is integrable on the
chart reading of `f '' A` iff its pullback along `D` is integrable on the chart reading of `A`. -/
theorem Manifold.integrableOn_chartDensity_comp_iff_of_hasFDerivWithinAt [IsManifold I 1 M]
    [IsManifold J 1 N]
    [Fact (finrank ℝ E = n)] [Fact (finrank ℝ E' = n)]
    {ρ : Π y : N, (Fin n → TangentSpace J y) → W}
    (hρ : ∀ y (L : E' →L[ℝ] E') b, ρ y (⇑L ∘ b) = |L.det| • ρ y b) {f : M → N}
    (D : Π x : M, TangentSpace I x →L[ℝ] TangentSpace J (f x)) {x : M} {y : N}
    {A : Set M} (hA : A ⊆ (extChartAt I x).source ∩ f ⁻¹' (extChartAt J y).source)
    (hm : MeasurableSet ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' A))
    (hd : ∀ z ∈ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' A,
      HasFDerivWithinAt (extChartAt J y ∘ f ∘ (extChartAt I x).symm)
        ((tangentCoordChange J (f ((extChartAt I x).symm z)) y (f ((extChartAt I x).symm z))).comp
          ((D ((extChartAt I x).symm z)).comp
            (tangentCoordChange I x ((extChartAt I x).symm z) ((extChartAt I x).symm z))))
        ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' A) z)
    (hinj : InjOn f A) :
    IntegrableOn (Manifold.chartDensity J ρ y)
        ((extChartAt J y).target ∩ (extChartAt J y).symm ⁻¹' (f '' A))
        (finBasisOfFinrankEq ℝ E' (Fact.out : finrank ℝ E' = n)).addHaar ↔
      IntegrableOn (Manifold.chartDensity I (fun x b ↦ ρ (f x) (⇑(D x) ∘ b)) x)
        ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' A)
        (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar := by
  obtain ⟨T, hT⟩ : ∃ T : E ≃L[ℝ] E', ∀ i,
      T (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n) i) =
        finBasisOfFinrankEq ℝ E' (Fact.out : finrank ℝ E' = n) i :=
    ⟨((finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).equiv
      (finBasisOfFinrankEq ℝ E' (Fact.out : finrank ℝ E' = n))
        (Equiv.refl _)).toContinuousLinearEquiv, fun i ↦ by simp⟩
  rw [← (Basis.measurePreserving_addHaar _ _ T hT).integrableOn_comp_preimage
    T.toHomeomorph.measurableEmbedding, ← T.image_symm_eq_preimage,
    ← Manifold.image_extChartAt_comp_comp_symm I J f hA, ← image_comp T.symm,
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul _ hm
      (fun z hz ↦ T.symm.hasFDerivAt.comp_hasFDerivWithinAt z (hd z hz))
      fun _ h₁ _ h₂ h ↦ Manifold.injOn_extChartAt_comp_comp_symm I J hinj x
        (fun _ ha ↦ (hA ha).2) h₁ h₂ (T.symm.injective h)]
  refine integrableOn_congr_fun (fun z hz ↦ ?_) hm
  simp only [comp_apply, ContinuousLinearEquiv.apply_symm_apply]
  exact Manifold.abs_det_smul_chartDensity_eq J hρ T hT (hA hz.2).2
    ((D ((extChartAt I x).symm z)).comp
      (tangentCoordChange I x ((extChartAt I x).symm z) ((extChartAt I x).symm z)))

/-- **Change of variables across a map** (the area formula for a density): for `f` differentiable
and injective on `A`, inside the chart at `x` and the `f`-preimage of the chart at `y` and
measurable in the chart at `x`, the chart integral of a density over `f '' A` is the chart integral
of its pullback over `A`. -/
theorem Manifold.setIntegral_chartDensity_comp [IsManifold I 1 M] [IsManifold J 1 N]
    [Fact (finrank ℝ E = n)] [Fact (finrank ℝ E' = n)]
    {ρ : Π y : N, (Fin n → TangentSpace J y) → W}
    (hρ : ∀ y (L : E' →L[ℝ] E') b, ρ y (⇑L ∘ b) = |L.det| • ρ y b) {f : M → N} {x : M} {y : N}
    {A : Set M} (hA : A ⊆ (extChartAt I x).source ∩ f ⁻¹' (extChartAt J y).source)
    (hm : MeasurableSet ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' A))
    (hf : ∀ a ∈ A, MDifferentiableAt I J f a) (hinj : InjOn f A) :
    ∫ v in (extChartAt J y).target ∩ (extChartAt J y).symm ⁻¹' (f '' A),
        Manifold.chartDensity J ρ y v
          ∂(finBasisOfFinrankEq ℝ E' (Fact.out : finrank ℝ E' = n)).addHaar =
      ∫ z in (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' A,
        Manifold.chartDensity I (fun x b ↦ ρ (f x) (⇑(mfderiv I J f x) ∘ b)) x z
          ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar :=
  Manifold.setIntegral_chartDensity_comp_of_hasFDerivWithinAt I J hρ (mfderiv I J f) hA hm
    (fun _ hz ↦ (Manifold.hasFDerivWithinAt_extChartAt_comp_comp_symm I J hz.1 (hf _ hz.2)
      (hA hz.2).2).mono (inter_subset_left.trans (extChartAt_target_subset_range x))) hinj

/-- Integrability across a map: under the hypotheses of `Manifold.setIntegral_chartDensity_comp`,
a density is integrable on the chart reading of `f '' A` iff its pullback is integrable on the
chart reading of `A`. -/
theorem Manifold.integrableOn_chartDensity_comp_iff [IsManifold I 1 M] [IsManifold J 1 N]
    [Fact (finrank ℝ E = n)] [Fact (finrank ℝ E' = n)]
    {ρ : Π y : N, (Fin n → TangentSpace J y) → W}
    (hρ : ∀ y (L : E' →L[ℝ] E') b, ρ y (⇑L ∘ b) = |L.det| • ρ y b) {f : M → N} {x : M} {y : N}
    {A : Set M} (hA : A ⊆ (extChartAt I x).source ∩ f ⁻¹' (extChartAt J y).source)
    (hm : MeasurableSet ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' A))
    (hf : ∀ a ∈ A, MDifferentiableAt I J f a) (hinj : InjOn f A) :
    IntegrableOn (Manifold.chartDensity J ρ y)
        ((extChartAt J y).target ∩ (extChartAt J y).symm ⁻¹' (f '' A))
        (finBasisOfFinrankEq ℝ E' (Fact.out : finrank ℝ E' = n)).addHaar ↔
      IntegrableOn (Manifold.chartDensity I (fun x b ↦ ρ (f x) (⇑(mfderiv I J f x) ∘ b)) x)
        ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' A)
        (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar :=
  Manifold.integrableOn_chartDensity_comp_iff_of_hasFDerivWithinAt I J hρ (mfderiv I J f) hA hm
    (fun _ hz ↦ (Manifold.hasFDerivWithinAt_extChartAt_comp_comp_symm I J hz.1 (hf _ hz.2)
      (hA hz.2).2).mono (inter_subset_left.trans (extChartAt_target_subset_range x))) hinj

/-- **Transport of a chart partition along a diffeomorphism**: a chart partition of the support of
`ρ` with integrable pieces and summable norms gives a chart partition of the support of its pullback
along `Φ` with the same properties and the same sum of chart integrals. The centres are countably
many charts of `M` covering the `Φ`-preimage of the pieces: that preimage lies in countably many
chart domains of `N`, each Lindelöf. -/
theorem Manifold.exists_isChartPartition_comp_diffeomorph [IsManifold I 1 M] [IsManifold J 1 N]
    [Fact (finrank ℝ E = n)] [Fact (finrank ℝ E' = n)] (Φ : Diffeomorph I J M N 1)
    {ρ : Π y : N, (Fin n → TangentSpace J y) → W}
    (hρ : ∀ y (L : E' →L[ℝ] E') b, ρ y (⇑L ∘ b) = |L.det| • ρ y b) {s : Set N}
    {P : N → Set N} (hP : Manifold.IsChartPartition J s P {y | ρ y ≠ 0})
    (hint : ∀ y ∈ s, IntegrableOn (Manifold.chartDensity J ρ y)
      ((extChartAt J y).target ∩ (extChartAt J y).symm ⁻¹' P y)
      (finBasisOfFinrankEq ℝ E' (Fact.out : finrank ℝ E' = n)).addHaar)
    (hsum : Summable fun y : s ↦ ∫ v in (extChartAt J (y : N)).target ∩
      (extChartAt J (y : N)).symm ⁻¹' P y, ‖Manifold.chartDensity J ρ y v‖
        ∂(finBasisOfFinrankEq ℝ E' (Fact.out : finrank ℝ E' = n)).addHaar) :
    ∃ tQ : Set M × (M → Set M), Manifold.IsChartPartition I tQ.1 tQ.2
        {x | (fun x b ↦ ρ (Φ x) (⇑(mfderiv I J Φ x) ∘ b)) x ≠ 0} ∧
      (∀ x ∈ tQ.1, IntegrableOn
        (Manifold.chartDensity I (fun x b ↦ ρ (Φ x) (⇑(mfderiv I J Φ x) ∘ b)) x)
        ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' tQ.2 x)
        (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar) ∧
      (Summable fun x : tQ.1 ↦ ∫ z in (extChartAt I (x : M)).target ∩
        (extChartAt I (x : M)).symm ⁻¹' tQ.2 x,
          ‖Manifold.chartDensity I (fun x b ↦ ρ (Φ x) (⇑(mfderiv I J Φ x) ∘ b)) x z‖
            ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar) ∧
      ∑' x : tQ.1, ∫ z in (extChartAt I (x : M)).target ∩
          (extChartAt I (x : M)).symm ⁻¹' tQ.2 x,
          Manifold.chartDensity I (fun x b ↦ ρ (Φ x) (⇑(mfderiv I J Φ x) ∘ b)) x z
            ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar =
        ∑' y : s, ∫ v in (extChartAt J (y : N)).target ∩ (extChartAt J (y : N)).symm ⁻¹' P y,
          Manifold.chartDensity J ρ y v
            ∂(finBasisOfFinrankEq ℝ E' (Fact.out : finrank ℝ E' = n)).addHaar := by
  have hsE : ∀ (x : M) (B : Set M), (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹'
      ((extChartAt I x).source ∩ B) = (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' B :=
    fun x B ↦ (extChartAt I x).symm.source_inter_preimage_target_inter B
  have hR : ∀ y ∈ s, ∀ x, MeasurableSet ((extChartAt I x).target ∩
      (extChartAt I x).symm ⁻¹' (Φ ⁻¹' P y)) := fun y hy x ↦ by
    rw [← hsE, inter_comm (extChartAt I x).source, ← Φ.symm_image_eq_preimage,
      ← image_inter_preimage]
    exact Manifold.measurableSet_extChartAt_target_inter_image J I
      (fun _ hv ↦ ⟨hP.2.2.1 y hy hv.1, hv.2⟩)
      (by
        rw [preimage_inter, inter_inter_distrib_left]
        exact (hP.2.1 y hy).inter (((isOpen_extChartAt_source x).preimage
          Φ.symm.continuous).measurableSet_extChartAt_target_inter J y))
      Φ.symm.continuous.continuousOn Φ.symm.injective.injOn
  obtain ⟨t, ht, -, htc⟩ := ((hP.1.isLindelof_biUnion fun y _ ↦
    Manifold.isLindelof_extChartAt_source J y).image Φ.symm.continuous).elim_nhds_subcover
      (fun x ↦ (extChartAt I x).source) fun x _ ↦ extChartAt_source_mem_nhds x
  obtain ⟨Q, hQ, hQU⟩ := Manifold.exists_isChartPartition I (S := Φ ⁻¹' ⋃ y ∈ s, P y) ht
    (fun x hx ↦ by
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 hx
      exact htc ⟨Φ x, mem_iUnion₂.2 ⟨y, hy, hP.2.2.1 y hy hxy⟩, Φ.symm_apply_apply x⟩)
    fun x _ ↦ by
      rw [preimage_iUnion₂, preimage_iUnion₂, inter_iUnion₂]
      exact MeasurableSet.biUnion hP.1 fun y hy ↦ hR y hy x
  have : Countable s := hP.1.to_subtype
  have : Countable t := ht.to_subtype
  have hρn : ∀ y (L : E' →L[ℝ] E') b, ‖ρ y (⇑L ∘ b)‖ = |L.det| • ‖ρ y b‖ := fun y L b ↦ by
    rw [hρ, norm_smul, Real.norm_eq_abs, abs_abs, smul_eq_mul]
  have hBsub : ∀ (x : t) (y : s), Q x ∩ Φ ⁻¹' P y ⊆
      (extChartAt I (x : M)).source ∩ Φ ⁻¹' (extChartAt J (y : N)).source :=
    fun x y _ hz ↦ ⟨hQ.2.2.1 x x.2 hz.1, hP.2.2.1 y y.2 hz.2⟩
  have hBm : ∀ (x : t) (y : s), MeasurableSet ((extChartAt I (x : M)).target ∩
      (extChartAt I (x : M)).symm ⁻¹' (Q x ∩ Φ ⁻¹' P y)) := fun x y ↦ by
    rw [preimage_inter, inter_inter_distrib_left]
    exact (hQ.2.1 x x.2).inter (hR y y.2 x)
  have hNU : ∀ y : s, ⋃ x : t, (extChartAt J (y : N)).target ∩
      (extChartAt J (y : N)).symm ⁻¹' (Φ '' (Q x ∩ Φ ⁻¹' P y)) =
        (extChartAt J (y : N)).target ∩ (extChartAt J (y : N)).symm ⁻¹' P y := fun y ↦ by
    rw [← inter_iUnion, ← preimage_iUnion]
    refine congrArg (fun S ↦ (extChartAt J (y : N)).target ∩ (extChartAt J (y : N)).symm ⁻¹' S)
      (Subset.antisymm (iUnion_subset fun x ↦ ?_) fun v hv ↦ ?_)
    · rintro _ ⟨z, ⟨-, hz⟩, rfl⟩
      exact hz
    · obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (hQU.ge (by
        rw [mem_preimage, Φ.apply_symm_apply]
        exact mem_iUnion₂.2 ⟨y, y.2, hv⟩ : Φ.symm v ∈ Φ ⁻¹' ⋃ y ∈ s, P y))
      exact mem_iUnion.2 ⟨⟨x, hx⟩, Φ.symm v, ⟨hzx, by rwa [mem_preimage, Φ.apply_symm_apply]⟩,
        Φ.apply_symm_apply v⟩
  have hMU : ∀ x : t, ⋃ y : s, (extChartAt I (x : M)).target ∩
      (extChartAt I (x : M)).symm ⁻¹' (Q x ∩ Φ ⁻¹' P y) =
        (extChartAt I (x : M)).target ∩ (extChartAt I (x : M)).symm ⁻¹' Q x := fun x ↦ by
    rw [← inter_iUnion, ← preimage_iUnion]
    refine congrArg (fun S ↦ (extChartAt I (x : M)).target ∩ (extChartAt I (x : M)).symm ⁻¹' S)
      (Subset.antisymm (iUnion_subset fun _ ↦ inter_subset_left) fun z hz ↦ ?_)
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (hQU.le (mem_iUnion₂.2 ⟨x, x.2, hz⟩))
    exact mem_iUnion.2 ⟨⟨y, hy⟩, hz, hzy⟩
  have hNd : ∀ y : s, Pairwise (Disjoint on fun x : t ↦ (extChartAt J (y : N)).target ∩
      (extChartAt J (y : N)).symm ⁻¹' (Φ '' (Q x ∩ Φ ⁻¹' P y))) := fun y x x' hxx' ↦
    ((((disjoint_image_iff Φ.injective).2 ((hQ.2.2.2.1 x.2 x'.2
      (Subtype.coe_injective.ne hxx')).mono inter_subset_left inter_subset_left)).preimage
        _).mono inter_subset_right inter_subset_right)
  have hMd : ∀ x : t, Pairwise (Disjoint on fun y : s ↦ (extChartAt I (x : M)).target ∩
      (extChartAt I (x : M)).symm ⁻¹' (Q x ∩ Φ ⁻¹' P y)) := fun x y y' hyy' ↦
    (((((hP.2.2.2.1 y.2 y'.2 (Subtype.coe_injective.ne hyy')).preimage Φ).mono
      inter_subset_right inter_subset_right).preimage _).mono inter_subset_right
        inter_subset_right)
  have hN : ∀ y : s, HasSum (fun x : t ↦ ∫ v in (extChartAt J (y : N)).target ∩
      (extChartAt J (y : N)).symm ⁻¹' (Φ '' (Q x ∩ Φ ⁻¹' P y)), Manifold.chartDensity J ρ y v
        ∂(finBasisOfFinrankEq ℝ E' (Fact.out : finrank ℝ E' = n)).addHaar)
      (∫ v in (extChartAt J (y : N)).target ∩ (extChartAt J (y : N)).symm ⁻¹' P y,
        Manifold.chartDensity J ρ y v
          ∂(finBasisOfFinrankEq ℝ E' (Fact.out : finrank ℝ E' = n)).addHaar) := fun y ↦ by
    rw [← hNU y]
    exact hasSum_integral_iUnion (fun x ↦ Manifold.measurableSet_extChartAt_target_inter_image
      I J (hBsub x y) (hBm x y) Φ.continuous.continuousOn Φ.injective.injOn) (hNd y)
        (by rw [hNU y]; exact hint y y.2)
  have hNn : ∀ y : s, HasSum (fun x : t ↦ ∫ v in (extChartAt J (y : N)).target ∩
      (extChartAt J (y : N)).symm ⁻¹' (Φ '' (Q x ∩ Φ ⁻¹' P y)), ‖Manifold.chartDensity J ρ y v‖
        ∂(finBasisOfFinrankEq ℝ E' (Fact.out : finrank ℝ E' = n)).addHaar)
      (∫ v in (extChartAt J (y : N)).target ∩ (extChartAt J (y : N)).symm ⁻¹' P y,
        ‖Manifold.chartDensity J ρ y v‖
          ∂(finBasisOfFinrankEq ℝ E' (Fact.out : finrank ℝ E' = n)).addHaar) := fun y ↦ by
    rw [← hNU y]
    exact hasSum_integral_iUnion (fun x ↦ Manifold.measurableSet_extChartAt_target_inter_image
      I J (hBsub x y) (hBm x y) Φ.continuous.continuousOn Φ.injective.injOn) (hNd y)
        (by rw [hNU y]; exact (hint y y.2).norm)
  have hG : Summable (uncurry fun (x : t) (y : s) ↦ ∫ v in (extChartAt J (y : N)).target ∩
      (extChartAt J (y : N)).symm ⁻¹' (Φ '' (Q x ∩ Φ ⁻¹' P y)), ‖Manifold.chartDensity J ρ y v‖
        ∂(finBasisOfFinrankEq ℝ E' (Fact.out : finrank ℝ E' = n)).addHaar) :=
    ((summable_prod_of_nonneg (f := fun q : s × t ↦ ∫ v in (extChartAt J (q.1 : N)).target ∩
      (extChartAt J (q.1 : N)).symm ⁻¹' (Φ '' (Q q.2 ∩ Φ ⁻¹' P q.1)),
        ‖Manifold.chartDensity J ρ q.1 v‖
          ∂(finBasisOfFinrankEq ℝ E' (Fact.out : finrank ℝ E' = n)).addHaar)
      fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _).2
      ⟨fun y ↦ (hNn y).summable, by simpa only [(hNn _).tsum_eq] using hsum⟩).prod_symm
  have hMi : ∀ x : t, IntegrableOn
      (Manifold.chartDensity I (fun x b ↦ ρ (Φ x) (⇑(mfderiv I J Φ x) ∘ b)) x)
      ((extChartAt I (x : M)).target ∩ (extChartAt I (x : M)).symm ⁻¹' Q x)
      (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar := fun x ↦ by
    rw [← hMU x]
    exact integrableOn_iUnion_of_summable_integral_norm
      (fun y ↦ (Manifold.integrableOn_chartDensity_comp_iff I J hρ (hBsub x y) (hBm x y)
        (fun _ _ ↦ Φ.mdifferentiable one_ne_zero _) Φ.injective.injOn).1
          ((hint y y.2).mono_set (inter_subset_inter_right _
            (preimage_mono (image_subset_iff.2 inter_subset_right)))))
      ((hG.prod_factor x).congr fun y ↦ Manifold.setIntegral_chartDensity_comp I J
        (ρ := fun y b ↦ ‖ρ y b‖) hρn (hBsub x y) (hBm x y)
          (fun _ _ ↦ Φ.mdifferentiable one_ne_zero _) Φ.injective.injOn)
  have hM : ∀ x : t, HasSum (fun y : s ↦ ∫ z in (extChartAt I (x : M)).target ∩
      (extChartAt I (x : M)).symm ⁻¹' (Q x ∩ Φ ⁻¹' P y),
        Manifold.chartDensity I (fun x b ↦ ρ (Φ x) (⇑(mfderiv I J Φ x) ∘ b)) x z
          ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar)
      (∫ z in (extChartAt I (x : M)).target ∩ (extChartAt I (x : M)).symm ⁻¹' Q x,
        Manifold.chartDensity I (fun x b ↦ ρ (Φ x) (⇑(mfderiv I J Φ x) ∘ b)) x z
          ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar) := fun x ↦ by
    rw [← hMU x]
    exact hasSum_integral_iUnion (hBm x) (hMd x) (by rw [hMU x]; exact hMi x)
  have hMn : ∀ x : t, HasSum (fun y : s ↦ ∫ z in (extChartAt I (x : M)).target ∩
      (extChartAt I (x : M)).symm ⁻¹' (Q x ∩ Φ ⁻¹' P y),
        ‖Manifold.chartDensity I (fun x b ↦ ρ (Φ x) (⇑(mfderiv I J Φ x) ∘ b)) x z‖
          ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar)
      (∫ z in (extChartAt I (x : M)).target ∩ (extChartAt I (x : M)).symm ⁻¹' Q x,
        ‖Manifold.chartDensity I (fun x b ↦ ρ (Φ x) (⇑(mfderiv I J Φ x) ∘ b)) x z‖
          ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar) := fun x ↦ by
    rw [← hMU x]
    exact hasSum_integral_iUnion (hBm x) (hMd x) (by rw [hMU x]; exact (hMi x).norm)
  refine ⟨(t, Q), ⟨hQ.1, hQ.2.1, hQ.2.2.1, hQ.2.2.2.1, fun x₀ ↦ ?_⟩, fun x hx ↦ hMi ⟨x, hx⟩,
    hG.prod.congr fun x ↦ (tsum_congr fun y ↦ Manifold.setIntegral_chartDensity_comp I J
      (ρ := fun y b ↦ ‖ρ y b‖) hρn (hBsub x y) (hBm x y)
        (fun _ _ ↦ Φ.mdifferentiable one_ne_zero _) Φ.injective.injOn).trans (hMn x).tsum_eq,
    ?_⟩
  · refine measure_mono_null ?_ (Manifold.addHaar_extChartAt_target_inter_preimage_eq_zero I J
      ((Fact.out : finrank ℝ E = n).trans (Fact.out : finrank ℝ E' = n).symm) Φ
        hP.2.2.2.2 x₀)
    exact inter_subset_inter_right _ (preimage_mono fun x hx ↦
      ⟨fun h0 ↦ hx.1 (funext fun b ↦ congrFun h0 _), fun h ↦ hx.2 (hQU.ge h)⟩)
  by_cases hW : CompleteSpace W
  swap
  · simp [integral_of_not_completeSpace hW]
  exact (tsum_congr fun x ↦ (hM x).tsum_eq.symm).trans ((tsum_congr fun x ↦ tsum_congr fun y ↦
    (Manifold.setIntegral_chartDensity_comp I J hρ (hBsub x y) (hBm x y)
      (fun _ _ ↦ Φ.mdifferentiable one_ne_zero _) Φ.injective.injOn).symm).trans
        ((hG.of_norm_bounded fun _ ↦ norm_integral_le_integral_norm _).tsum_comm.symm.trans
          (tsum_congr fun y ↦ (hN y).tsum_eq)))

/-- **Matched chart partitions compute one integral**: if the support of `ρ` on `M` is cut by a
chart partition into pieces `⋃ y, Q x y`, the support of `σ` on `N` into pieces `⋃ x, R x y`, and
each `Q x y` has the chart integral, the chart integral of the norm, and (given that of `R x y`)
the integrability of `R x y`, then `σ` integrable makes `ρ` integrable with the same integral. -/
theorem Manifold.densityIntegrable_and_densityIntegral_eq_of_matched [IsManifold I 1 M]
    [IsManifold J 1 N] [Fact (finrank ℝ E = n)] [Fact (finrank ℝ E' = n)]
    {ρ : Π x : M, (Fin n → TangentSpace I x) → W}
    (hρ : ∀ x (L : E →L[ℝ] E) b, ρ x (⇑L ∘ b) = |L.det| • ρ x b)
    {σ : Π y : N, (Fin n → TangentSpace J y) → W}
    (hσ : ∀ y (L : E' →L[ℝ] E') b, σ y (⇑L ∘ b) = |L.det| • σ y b)
    {s : Set M} {t : Set N} {Q : M → N → Set M} {R : M → N → Set N}
    (hQ : Manifold.IsChartPartition I s (fun x ↦ ⋃ y : t, Q x y) {x | ρ x ≠ 0})
    (hR : Manifold.IsChartPartition J t (fun y ↦ ⋃ x : s, R x y) {y | σ y ≠ 0})
    (hQm : ∀ x ∈ s, ∀ y ∈ t,
      MeasurableSet ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Q x y))
    (hRm : ∀ x ∈ s, ∀ y ∈ t,
      MeasurableSet ((extChartAt J y).target ∩ (extChartAt J y).symm ⁻¹' R x y))
    (hQd : ∀ x ∈ s, Pairwise (Disjoint on fun y : t ↦ Q x y))
    (hRd : ∀ y ∈ t, Pairwise (Disjoint on fun x : s ↦ R x y))
    (hi : ∀ x ∈ s, ∀ y ∈ t, IntegrableOn (Manifold.chartDensity J σ y)
      ((extChartAt J y).target ∩ (extChartAt J y).symm ⁻¹' R x y)
      (finBasisOfFinrankEq ℝ E' (Fact.out : finrank ℝ E' = n)).addHaar →
        IntegrableOn (Manifold.chartDensity I ρ x)
          ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Q x y)
          (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar)
    (hn : ∀ x ∈ s, ∀ y ∈ t, ∫ z in (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Q x y,
      ‖Manifold.chartDensity I ρ x z‖
        ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar
        = ∫ v in (extChartAt J y).target ∩ (extChartAt J y).symm ⁻¹' R x y,
          ‖Manifold.chartDensity J σ y v‖
            ∂(finBasisOfFinrankEq ℝ E' (Fact.out : finrank ℝ E' = n)).addHaar)
    (he : ∀ x ∈ s, ∀ y ∈ t, ∫ z in (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Q x y,
      Manifold.chartDensity I ρ x z ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar
        = ∫ v in (extChartAt J y).target ∩ (extChartAt J y).symm ⁻¹' R x y,
          Manifold.chartDensity J σ y v
            ∂(finBasisOfFinrankEq ℝ E' (Fact.out : finrank ℝ E' = n)).addHaar)
    (hσi : Manifold.DensityIntegrable J σ) :
    Manifold.DensityIntegrable I ρ ∧
      Manifold.densityIntegral I ρ = Manifold.densityIntegral J σ := by
  have : Countable s := hQ.1.to_subtype
  have : Countable t := hR.1.to_subtype
  set μ := (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar
  set ν := (finBasisOfFinrankEq ℝ E' (Fact.out : finrank ℝ E' = n)).addHaar
  obtain ⟨hRi, hRs⟩ := (Manifold.densityIntegrable_iff J hσ hR).1 hσi
  have hRU : ∀ y : t, (extChartAt J (y : N)).target ∩ (extChartAt J (y : N)).symm ⁻¹'
      (⋃ x : s, R x y) = ⋃ x : s, (extChartAt J (y : N)).target ∩
        (extChartAt J (y : N)).symm ⁻¹' R x y := fun y ↦ by rw [preimage_iUnion, inter_iUnion]
  have hQU : ∀ x : s, (extChartAt I (x : M)).target ∩ (extChartAt I (x : M)).symm ⁻¹'
      (⋃ y : t, Q x y) = ⋃ y : t, (extChartAt I (x : M)).target ∩
        (extChartAt I (x : M)).symm ⁻¹' Q x y := fun x ↦ by rw [preimage_iUnion, inter_iUnion]
  have hRd' : ∀ y : t, Pairwise (Disjoint on fun x : s ↦ (extChartAt J (y : N)).target ∩
      (extChartAt J (y : N)).symm ⁻¹' R x y) := fun y _ _ h ↦
    ((hRd y y.2 h).preimage _).mono inter_subset_right inter_subset_right
  have hQd' : ∀ x : s, Pairwise (Disjoint on fun y : t ↦ (extChartAt I (x : M)).target ∩
      (extChartAt I (x : M)).symm ⁻¹' Q x y) := fun x _ _ h ↦
    ((hQd x x.2 h).preimage _).mono inter_subset_right inter_subset_right
  have hNn : ∀ y : t, HasSum (fun x : s ↦ ∫ v in (extChartAt J (y : N)).target ∩
      (extChartAt J (y : N)).symm ⁻¹' R x y, ‖Manifold.chartDensity J σ y v‖ ∂ν)
      (∫ v in (extChartAt J (y : N)).target ∩ (extChartAt J (y : N)).symm ⁻¹' (⋃ x : s, R x y),
        ‖Manifold.chartDensity J σ y v‖ ∂ν) := fun y ↦ by
    rw [hRU y]
    exact hasSum_integral_iUnion (fun x ↦ hRm x x.2 y y.2) (hRd' y)
      (by rw [← hRU y]; exact (hRi y y.2).norm)
  have hNv : ∀ y : t, HasSum (fun x : s ↦ ∫ v in (extChartAt J (y : N)).target ∩
      (extChartAt J (y : N)).symm ⁻¹' R x y, Manifold.chartDensity J σ y v ∂ν)
      (∫ v in (extChartAt J (y : N)).target ∩ (extChartAt J (y : N)).symm ⁻¹' (⋃ x : s, R x y),
        Manifold.chartDensity J σ y v ∂ν) := fun y ↦ by
    rw [hRU y]
    exact hasSum_integral_iUnion (fun x ↦ hRm x x.2 y y.2) (hRd' y)
      (by rw [← hRU y]; exact hRi y y.2)
  have hG : Summable (uncurry fun (x : s) (y : t) ↦ ∫ v in (extChartAt J (y : N)).target ∩
      (extChartAt J (y : N)).symm ⁻¹' R x y, ‖Manifold.chartDensity J σ y v‖ ∂ν) :=
    ((summable_prod_of_nonneg (f := fun p : t × s ↦ ∫ v in (extChartAt J (p.1 : N)).target ∩
      (extChartAt J (p.1 : N)).symm ⁻¹' R p.2 p.1, ‖Manifold.chartDensity J σ p.1 v‖ ∂ν)
      fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _).2
      ⟨fun y ↦ (hNn y).summable, by simpa only [(hNn _).tsum_eq] using hRs⟩).prod_symm
  have hGQ : Summable (uncurry fun (x : s) (y : t) ↦ ∫ z in (extChartAt I (x : M)).target ∩
      (extChartAt I (x : M)).symm ⁻¹' Q x y, ‖Manifold.chartDensity I ρ x z‖ ∂μ) :=
    hG.congr fun p ↦ (hn p.1 p.1.2 p.2 p.2.2).symm
  have hQi : ∀ x : s, IntegrableOn (Manifold.chartDensity I ρ x)
      ((extChartAt I (x : M)).target ∩ (extChartAt I (x : M)).symm ⁻¹' (⋃ y : t, Q x y)) μ :=
    fun x ↦ by
      rw [hQU x]
      exact integrableOn_iUnion_of_summable_integral_norm
        (fun y ↦ hi x x.2 y y.2 ((hRi y y.2).mono_set (inter_subset_inter_right _
          (preimage_mono (subset_iUnion (fun x : s ↦ R x y) x)))))
        (hGQ.prod_factor x)
  have hMn : ∀ x : s, HasSum (fun y : t ↦ ∫ z in (extChartAt I (x : M)).target ∩
      (extChartAt I (x : M)).symm ⁻¹' Q x y, ‖Manifold.chartDensity I ρ x z‖ ∂μ)
      (∫ z in (extChartAt I (x : M)).target ∩ (extChartAt I (x : M)).symm ⁻¹' (⋃ y : t, Q x y),
        ‖Manifold.chartDensity I ρ x z‖ ∂μ) := fun x ↦ by
    rw [hQU x]
    exact hasSum_integral_iUnion (fun y ↦ hQm x x.2 y y.2) (hQd' x)
      (by rw [← hQU x]; exact (hQi x).norm)
  have hMv : ∀ x : s, HasSum (fun y : t ↦ ∫ z in (extChartAt I (x : M)).target ∩
      (extChartAt I (x : M)).symm ⁻¹' Q x y, Manifold.chartDensity I ρ x z ∂μ)
      (∫ z in (extChartAt I (x : M)).target ∩ (extChartAt I (x : M)).symm ⁻¹' (⋃ y : t, Q x y),
        Manifold.chartDensity I ρ x z ∂μ) := fun x ↦ by
    rw [hQU x]
    exact hasSum_integral_iUnion (fun y ↦ hQm x x.2 y y.2) (hQd' x)
      (by rw [← hQU x]; exact hQi x)
  have hρi : Manifold.DensityIntegrable I ρ :=
    ⟨(s, fun x ↦ ⋃ y : t, Q x y), hQ, fun x hx ↦ hQi ⟨x, hx⟩,
      hGQ.prod.congr fun x ↦ (hMn x).tsum_eq⟩
  refine ⟨hρi, ?_⟩
  rw [Manifold.densityIntegral_eq_tsum I hρ hρi hQ, Manifold.densityIntegral_eq_tsum J hσ hσi hR]
  by_cases hW : CompleteSpace W
  swap
  · simp [integral_of_not_completeSpace hW]
  calc ∑' x : s, ∫ z in (extChartAt I (x : M)).target ∩
        (extChartAt I (x : M)).symm ⁻¹' (⋃ y : t, Q x y), Manifold.chartDensity I ρ x z ∂μ
      = ∑' (x : s) (y : t), ∫ v in (extChartAt J (y : N)).target ∩
          (extChartAt J (y : N)).symm ⁻¹' R x y, Manifold.chartDensity J σ y v ∂ν :=
        tsum_congr fun x ↦ (hMv x).tsum_eq.symm.trans (tsum_congr fun y ↦ he x x.2 y y.2)
    _ = ∑' (y : t) (x : s), ∫ v in (extChartAt J (y : N)).target ∩
          (extChartAt J (y : N)).symm ⁻¹' R x y, Manifold.chartDensity J σ y v ∂ν :=
        (hG.of_norm_bounded fun _ ↦ norm_integral_le_integral_norm _).tsum_comm.symm
    _ = _ := tsum_congr fun y ↦ (hNv y).tsum_eq

end Naturality

/-- **Naturality** (Bourbaki 10.4.2): every `C^1` diffeomorphism preserves the integral of a
density, with no orientation hypothesis. -/
theorem Manifold.densityIntegral_comp_diffeomorph [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [MeasurableSpace E'] [BorelSpace E'] [Fact (finrank ℝ E' = n)]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
    (Φ : Diffeomorph I J M N 1) {ρ : Π y : N, (Fin n → TangentSpace J y) → W}
    (hρ : ∀ y (L : E' →L[ℝ] E') b, ρ y (⇑L ∘ b) = |L.det| • ρ y b) :
    Manifold.densityIntegral I (fun x b ↦ ρ (Φ x) (⇑(mfderiv I J Φ x) ∘ b)) =
      Manifold.densityIntegral J ρ := by
  by_cases hi : Manifold.DensityIntegrable J ρ
  · obtain ⟨tQ, hQ, hQi, hQs, heq⟩ := Manifold.exists_isChartPartition_comp_diffeomorph I J Φ hρ
      hi.choose_spec.1 hi.choose_spec.2.1 hi.choose_spec.2.2
    rw [Manifold.densityIntegral_eq_tsum I (Manifold.comp_diffeomorph_abs_det_smul I J Φ hρ)
      (⟨tQ, hQ, hQi, hQs⟩ : Manifold.DensityIntegrable I _) hQ, heq,
      Manifold.densityIntegral_eq_tsum J hρ hi hi.choose_spec.1]
  · rw [Manifold.densityIntegral, Manifold.densityIntegral, dite_eq_right hi,
      dite_eq_right fun hi' ↦ hi ?_]
    obtain ⟨tQ, hQ, hQi, hQs, -⟩ := Manifold.exists_isChartPartition_comp_diffeomorph J I Φ.symm
      (Manifold.comp_diffeomorph_abs_det_smul I J Φ hρ) hi'.choose_spec.1 hi'.choose_spec.2.1
        hi'.choose_spec.2.2
    rw [← Manifold.comp_diffeomorph_symm_comp I J Φ ρ]
    exact ⟨tQ, hQ, hQi, hQs⟩

/-- The density of a top form against a pointwise orientation (Bourbaki 10.4.3); a twisted top
form `η` has the density `orientedDensity o (η · (o ·))` for every `o`
(`orientedDensity_eq_of_odd`), and every density arises (`exists_eq_frameSign_smul`). -/
def DifferentialForm.orientedDensity (o : M → Orientation ℝ E (Fin n))
    (σ : Π x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] Bundle.Trivial M W x) :
    Π x : M, (Fin n → TangentSpace I x) → W :=
  fun x b ↦ (o x).frameSign b • σ x b

omit [MeasurableSpace E] [BorelSpace E] in
/-- The oriented density of a top form obeys the `|det|` law. -/
theorem DifferentialForm.orientedDensity_comp [Fact (finrank ℝ E = n)]
    (o : M → Orientation ℝ E (Fin n))
    (σ : Π x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] Bundle.Trivial M W x) (x : M) (L : E →L[ℝ] E)
    (b : Fin n → E) :
    DifferentialForm.orientedDensity I o σ x (⇑L ∘ b) =
      |L.det| • DifferentialForm.orientedDensity I o σ x b :=
  (o x).frameSign_comp_smul (σ x) b L

omit [MeasurableSpace E] [BorelSpace E] in
/-- **A twisted top form has one density** (Bourbaki 10.3.3, 10.4.3): for `η` odd in the
orientation, `orientedDensity o (η · (o ·))` does not depend on the orientation field `o`, which
need not be continuous. This is why no bundle of orientations is needed. -/
theorem DifferentialForm.orientedDensity_eq_of_odd [Fact (finrank ℝ E = n)]
    {η : Π x : M, Orientation ℝ E (Fin n) → TangentSpace I x [⋀^Fin n]→L[ℝ] Bundle.Trivial M W x}
    (hη : ∀ x o, η x (-o) = -η x o) (o o' : M → Orientation ℝ E (Fin n)) :
    DifferentialForm.orientedDensity I o (fun x ↦ η x (o x)) =
      DifferentialForm.orientedDensity I o' (fun x ↦ η x (o' x)) := by
  funext x b
  rcases (o x).eq_or_eq_neg (o' x) ((Fintype.card_fin n).trans (Fact.out : finrank ℝ E = n).symm)
    with h | h
  · simp only [DifferentialForm.orientedDensity, h]
  · simp only [DifferentialForm.orientedDensity, h, hη, ContinuousAlternatingMap.neg_apply]
    rw [Orientation.frameSign_neg (o' x) b, neg_smul_neg]

/-- **An immersion pulls `H^k`-null sets back to chart-null sets**, `k` the source dimension: on
the set where `g` is `C¹` with injective derivative. -/
theorem Manifold.addHaar_extChartAt_target_inter_preimage_eq_zero_of_hausdorffMeasure
    [IsManifold I 1 M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [MeasurableSpace E'] [BorelSpace E'] {k : ℕ} (hk : finrank ℝ E = k) {g : M → E'} {T : Set M}
    (hg : ∀ q ∈ T, ContMDiffAt I 𝓘(ℝ, E') 1 g q)
    (hinj : ∀ q ∈ T, Injective (mfderiv I 𝓘(ℝ, E') g q)) {Z : Set E'}
    (hZ : Measure.hausdorffMeasure (k : ℝ) Z = 0) (y₀ : M) :
    Measure.addHaar ((extChartAt I y₀).target ∩ (extChartAt I y₀).symm ⁻¹' (T ∩ g ⁻¹' Z)) =
      0 := by
  refine Manifold.addHaar_extChartAt_target_inter_eq_zero_of_forall_mem_nhds I
    fun y ⟨⟨hyT, _⟩, _⟩ ↦ ?_
  obtain ⟨V, hVo, hyV, hVs, -, K, hK⟩ :=
    Manifold.exists_isOpen_antilipschitz_extChartAt I 𝓘(ℝ, E') (hg y hyT) (hinj y hyT)
  exact ⟨V, hVo.mem_nhds hyV, measure_mono_null (inter_subset_inter_right _
    (preimage_mono (inter_subset_inter_right _ inter_subset_right)))
    (Manifold.addHaar_extChartAt_target_inter_eq_zero I
      (inter_subset_left.trans (hVs.trans inter_subset_left))
      (Manifold.addHaar_extChartAt_target_inter_inter_preimage_eq_zero I 𝓘(ℝ, E') hk hVs hK
        (by rw [extChartAt_model_space_eq_id, PartialEquiv.refl_source, inter_univ,
          PartialEquiv.refl_coe, image_id]; exact hZ)) y₀)⟩

section Twisted

open Bundle Filter Metric
open scoped Topology ContDiff

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A chart transition has nonzero determinant on the overlap of the two chart domains. -/
theorem Manifold.det_tangentCoordChange_ne_zero [IsManifold I 1 M] {a b p : M}
    (hp : p ∈ (extChartAt I a).source ∩ (extChartAt I b).source) :
    (tangentCoordChange I a b p).det ≠ 0 := by
  have h : (tangentCoordChange I b a p).comp (tangentCoordChange I a b p) =
      ContinuousLinearMap.id ℝ E :=
    ContinuousLinearMap.ext fun v ↦ (tangentCoordChange_comp ⟨hp, hp.1⟩).trans
      (tangentCoordChange_self hp.1)
  exact right_ne_zero_of_mul_eq_one ((LinearMap.det_comp _ _).symm.trans
    ((congrArg ContinuousLinearMap.det h).trans LinearMap.det_id))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **Carrying an orientation along charts is a cocycle near a point**: carrying `o` from the
chart at `x` to the chart at `y` by the sign of the transition determinant, then from `y` to the
chart at a nearby `z`, is carrying it from `x` to `z`. -/
theorem Manifold.eventually_ite_det_tangentCoordChange [IsManifold I 1 M] {x y : M}
    (hy : y ∈ (extChartAt I x).source) (o : Orientation ℝ E (Fin n)) :
    ∀ᶠ z in 𝓝 y, (if 0 < (tangentCoordChange I y z z).det then
        (if 0 < (tangentCoordChange I x y y).det then o else -o) else
        -(if 0 < (tangentCoordChange I x y y).det then o else -o)) =
      if 0 < (tangentCoordChange I x z z).det then o else -o := by
  have hc : ContinuousAt (fun z ↦ (tangentCoordChange I x y z).det) y :=
    ContinuousLinearMap.continuous_det.continuousAt.comp
      ((continuousOn_tangentCoordChange (I := I) x y).continuousAt
        (inter_mem (extChartAt_source_mem_nhds' hy) (extChartAt_source_mem_nhds y)))
  have hdet : ∀ z ∈ (extChartAt I x).source ∩ (extChartAt I y).source,
      (tangentCoordChange I x z z).det =
        (tangentCoordChange I y z z).det * (tangentCoordChange I x y z).det := fun z hz ↦
    (congrArg ContinuousLinearMap.det (ContinuousLinearMap.ext fun v ↦
      (tangentCoordChange_comp ⟨hz, mem_extChartAt_source z⟩).symm :
        tangentCoordChange I x z z =
          (tangentCoordChange I y z z).comp (tangentCoordChange I x y z))).trans
      (LinearMap.det_comp _ _)
  have ha : ∀ z ∈ (extChartAt I y).source, (tangentCoordChange I y z z).det ≠ 0 := fun z hz ↦
    Manifold.det_tangentCoordChange_ne_zero I ⟨hz, mem_extChartAt_source z⟩
  rcases (Manifold.det_tangentCoordChange_ne_zero I ⟨hy, mem_extChartAt_source y⟩).lt_or_gt
    with hb | hb
  · filter_upwards [hc.eventually (gt_mem_nhds hb), extChartAt_source_mem_nhds' hy,
      extChartAt_source_mem_nhds (I := I) y] with z hz hzx hzy
    rw [hdet z ⟨hzx, hzy⟩, ite_eq_right (not_lt.2 hb.le)]
    rcases (ha z hzy).lt_or_gt with ha' | ha'
    · rw [ite_eq_right (not_lt.2 ha'.le), neg_neg o, ite_eq_left (mul_pos_of_neg_of_neg ha' hz)]
    · rw [ite_eq_left ha', ite_eq_right (not_lt.2 (mul_neg_of_pos_of_neg ha' hz).le)]
  · filter_upwards [hc.eventually (lt_mem_nhds hb), extChartAt_source_mem_nhds' hy,
      extChartAt_source_mem_nhds (I := I) y] with z hz hzx hzy
    rw [hdet z ⟨hzx, hzy⟩, ite_eq_left hb]
    rcases (ha z hzy).lt_or_gt with ha' | ha'
    · rw [ite_eq_right (not_lt.2 ha'.le), ite_eq_right (not_lt.2 (mul_neg_of_neg_of_pos ha' hz).le)]
    · rw [ite_eq_left ha', ite_eq_left (mul_pos ha' hz)]

omit [MeasurableSpace E] [BorelSpace E] in
/-- **The exterior derivative of a twisted form** (Bourbaki 10.3.4): at `x`, carry `o` to nearby
points by the sign of the preferred chart transition and differentiate the ordinary form so
obtained. A twisted form is a function odd in the orientation of the model; no orientation bundle
enters. -/
def DifferentialForm.twistedExtDeriv [IsManifold I 1 M] {k : ℕ}
    (η : Π x : M, Orientation ℝ E (Fin n) → TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x)
    (x : M) (o : Orientation ℝ E (Fin n)) :
    TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] Trivial M W x :=
  DifferentialForm.extDeriv I
    (fun y ↦ η y (if 0 < (tangentCoordChange I x y y).det then o else -o)) x

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The twisted `d` of an odd form is odd. -/
theorem DifferentialForm.twistedExtDeriv_neg [IsManifold I 1 M] {k : ℕ}
    {η : Π x : M, Orientation ℝ E (Fin n) → TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x}
    (hη : ∀ x o, η x (-o) = -η x o) (x : M) (o : Orientation ℝ E (Fin n)) :
    DifferentialForm.twistedExtDeriv I η x (-o) = -DifferentialForm.twistedExtDeriv I η x o := by
  rw [DifferentialForm.twistedExtDeriv, DifferentialForm.twistedExtDeriv,
    ← DifferentialForm.extDeriv_neg]
  congr 1
  funext y
  by_cases hc : 0 < (tangentCoordChange I x y y).det <;>
    simp only [Pi.neg_apply, hc, ↓reduceIte, hη, neg_neg]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **The twisted `d` in a chart domain** is `d` of the ordinary form read by carrying one
orientation from the chart centre (Bourbaki 10.3.4): the carried orientations agree near each
point of the chart domain (`Manifold.eventually_ite_det_tangentCoordChange`). -/
theorem DifferentialForm.twistedExtDeriv_ite_eq_extDeriv [IsManifold I 1 M] {k : ℕ}
    (η : Π x : M, Orientation ℝ E (Fin n) → TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x)
    {x y : M} (hy : y ∈ (extChartAt I x).source) (o : Orientation ℝ E (Fin n)) :
    DifferentialForm.twistedExtDeriv I η y
        (if 0 < (tangentCoordChange I x y y).det then o else -o) =
      DifferentialForm.extDeriv I
        (fun z ↦ η z (if 0 < (tangentCoordChange I x z z).det then o else -o)) y :=
  DifferentialForm.extDeriv_congr_of_eventuallyEq I
    ((Manifold.eventually_ite_det_tangentCoordChange I hy o).mono fun z hz ↦ by rw [hz])

omit [MeasurableSpace E] [BorelSpace E] in
/-- In a chart, the density of a twisted exterior derivative is the ordinary derivative of
the carried orientation reading, multiplied by that orientation's sign on the model basis. -/
theorem DifferentialForm.chartDensity_twistedExtDeriv [IsManifold I 1 M] {k : ℕ}
    [Fact (finrank ℝ E = k + 1)]
    {η : Π x : M, Orientation ℝ E (Fin (k + 1)) → TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x}
    (hodd : ∀ x o, η x (-o) = -η x o)
    (o : M → Orientation ℝ E (Fin (k + 1))) (x₀ : M)
    (o₀ : Orientation ℝ E (Fin (k + 1))) {z : E} (hz : z ∈ (extChartAt I x₀).target) :
    Manifold.chartDensity I (DifferentialForm.orientedDensity I o
      (fun x ↦ DifferentialForm.twistedExtDeriv I η x (o x))) x₀ z =
    o₀.frameSign ⇑(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1)) •
      DifferentialForm.chartRepr I (DifferentialForm.extDeriv I (fun x ↦
        η x (if 0 < (tangentCoordChange I x₀ x x).det then o₀ else -o₀))) x₀ z
          ⇑(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1)) := by
  rw [DifferentialForm.orientedDensity_eq_of_odd I
    (DifferentialForm.twistedExtDeriv_neg I hodd) o
    (fun x ↦ if 0 < (tangentCoordChange I x₀ x x).det then o₀ else -o₀)]
  simp only [Manifold.chartDensity, DifferentialForm.orientedDensity,
    DifferentialForm.twistedExtDeriv_ite_eq_extDeriv I η ((extChartAt I x₀).map_target hz),
    DifferentialForm.chartRepr_apply_eq I _ x₀ hz, DifferentialForm.coord_self]
  exact congrArg (· • _) (Orientation.frameSign_ite_comp o₀
    (Manifold.det_tangentCoordChange_ne_zero I
      ⟨(extChartAt I x₀).map_target hz, mem_extChartAt_source _⟩) _)

/-- An **orientation on `U`** (Bourbaki 10.2.3): a pointwise linear orientation whose sign against
every chart frame is continuous on the chart over `U`. `U = univ` is an orientation of `M`. -/
def Manifold.IsOrientationOn [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    (o : M → Orientation ℝ E (Fin n)) (U : Set M) : Prop :=
  ∀ x₀ : M, ContinuousOn (fun x ↦ (o x).frameSign (⇑(tangentCoordChange I x₀ x x) ∘
    ⇑(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)))) ((chartAt H x₀).source ∩ U)

omit [MeasurableSpace E] [BorelSpace E] in
/-- **An orientation is locally the chart transport of its value** (Bourbaki 10.2.2 b): near
`x ∈ U`, `o y` is `o x` carried to `y` by the sign of the preferred chart transition. The frame
sign against the chart at `x` is continuous with values in `{-1, 0, 1}` and `± 1` at `x`. -/
theorem Manifold.IsOrientationOn.eventually_eq [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    {o : M → Orientation ℝ E (Fin n)} {U : Set M} (ho : Manifold.IsOrientationOn I o U)
    (hU : IsOpen U) {x : M} (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, (if 0 < (tangentCoordChange I x y y).det then o x else -o x) = o y := by
  have hx0 : ⇑(tangentCoordChange I x x x) ∘ ⇑(finBasisOfFinrankEq ℝ E
      (Fact.out : finrank ℝ E = n)) = ⇑(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)) :=
    funext fun _ ↦ tangentCoordChange_self (mem_extChartAt_source x)
  filter_upwards [((ho x).continuousAt (inter_mem (chart_source_mem_nhds H x)
    (hU.mem_nhds hx))).eventually_mem (Metric.ball_mem_nhds _ one_pos)] with y hy
  rw [Metric.mem_ball, Real.dist_eq, hx0, Orientation.frameSign_comp] at hy
  rcases lt_trichotomy (tangentCoordChange I x y y).det 0 with hd | hd | hd
  · rw [ite_eq_right (not_lt.2 hd.le)]
    rw [sign_neg hd, SignType.coe_neg, SignType.coe_one, neg_one_mul,
      ← Orientation.frameSign_neg] at hy
    rw [← Orientation.eq_of_frameSign_eq (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n))
      (Orientation.frameSign_eq_of_abs_sub_lt_one hy), neg_neg (o y)]
  · rw [hd, sign_zero, SignType.coe_zero, zero_mul, zero_sub, abs_neg,
      Orientation.frameSign] at hy
    rcases ((o x).someVector_apply_basis_ne_zero
      (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n))).lt_or_gt with h | h
    · rw [sign_neg h] at hy
      norm_num at hy
    · rw [sign_pos h] at hy
      norm_num at hy
  · rw [ite_eq_left hd]
    rw [sign_pos hd, SignType.coe_one, one_mul] at hy
    exact (Orientation.eq_of_frameSign_eq (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n))
      (Orientation.frameSign_eq_of_abs_sub_lt_one hy)).symm

omit [MeasurableSpace E] [BorelSpace E] in
/-- **`d` of a twisted form is `d` of any local orientation reading of it** (Bourbaki 10.3.4,
uniqueness): the twisted `d` does not depend on the chart used to transport the orientation. -/
theorem DifferentialForm.twistedExtDeriv_eq_extDeriv [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    {k : ℕ}
    {η : Π x : M, Orientation ℝ E (Fin n) → TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x}
    {o : M → Orientation ℝ E (Fin n)} {U : Set M} (ho : Manifold.IsOrientationOn I o U)
    (hU : IsOpen U) {x : M} (hx : x ∈ U) :
    DifferentialForm.twistedExtDeriv I η x (o x) =
      DifferentialForm.extDeriv I (fun y ↦ η y (o y)) x :=
  DifferentialForm.extDeriv_congr_of_eventuallyEq I
    ((ho.eventually_eq I hU hx).mono fun y hy ↦ by simp only [hy])

/-- **The twisted `d` of a `C¹` twisted form is locally integrable** in the chart at `x`: if the
ordinary form read by carrying `o₀` from the chart at `x` is `C¹` at `x`, then on a neighbourhood
of `x` the chart density of `orientedDensity o (d η · (o ·))` is, for every orientation field
`o`, the continuous `o₀.frameSign e • (d ω)(e)` on a compact piece of the model range. -/
theorem DifferentialForm.exists_integrableOn_chartDensity_twistedExtDeriv [IsManifold I 2 M]
    {k : ℕ} [Fact (finrank ℝ E = k + 1)]
    {η : Π x : M, Orientation ℝ E (Fin (k + 1)) → TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x}
    (hodd : ∀ x o, η x (-o) = -η x o) {x : M} {o₀ : Orientation ℝ E (Fin (k + 1))}
    (hη : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) 1 (fun y ↦ TotalSpace.mk'
      (E [⋀^Fin k]→L[ℝ] W) y (η y (if 0 < (tangentCoordChange I x y y).det then o₀ else -o₀))) x)
    (o : M → Orientation ℝ E (Fin (k + 1))) :
    ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ V ⊆ (extChartAt I x).source ∧
      IntegrableOn (Manifold.chartDensity I (DifferentialForm.orientedDensity I o fun y ↦
        DifferentialForm.twistedExtDeriv I η y (o y)) x)
        ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' V)
        (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1)).addHaar := by
  have : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le minSmoothness_of_isRCLikeNormedField.le
  have h2 := (DifferentialForm.contDiffWithinAt_chartRepr I hη).eventually (by simp)
  rw [insert_eq_of_mem (extChartAt_target_subset_range x (mem_extChartAt_target x))] at h2
  have hG : ∀ᶠ w in 𝓝[range I] extChartAt I x x, ContinuousWithinAt
      (DifferentialForm.chartRepr I (DifferentialForm.extDeriv I fun y ↦
        η y (if 0 < (tangentCoordChange I x y y).det then o₀ else -o₀)) x) (range I) w := by
    filter_upwards [eventually_eventually_nhdsWithin.2
      (DifferentialForm.chartRepr_extDeriv_eventuallyEq I hη), h2, self_mem_nhdsWithin]
      with w hw1 hw2 hw3
    exact ContinuousWithinAt.congr_of_eventuallyEq (f := DifferentialForm.extDerivChart I
      (fun y ↦ η y (if 0 < (tangentCoordChange I x y y).det then o₀ else -o₀)) x)
      ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E W).continuous.continuousAt
        |>.comp_continuousWithinAt
          (hw2.fderivWithin_right (m := 0) I.uniqueDiffOn (by norm_num) hw3).continuousWithinAt)
      hw1
      (hw1.self_of_nhdsWithin hw3)
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1 (hG.and (extChartAt_target_mem_nhdsWithin x))
  have hsub : (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹'
      ((extChartAt I x).source ∩ extChartAt I x ⁻¹' ball (extChartAt I x x) (ε / 2)) ⊆
        closedBall (extChartAt I x x) (ε / 2) ∩ range I := fun w hw ↦
    ⟨ball_subset_closedBall ((extChartAt I x).right_inv hw.1 ▸ hw.2.2),
      extChartAt_target_subset_range x hw.1⟩
  have hodd' : (DifferentialForm.orientedDensity I o fun y ↦
      DifferentialForm.twistedExtDeriv I η y (o y)) =
      DifferentialForm.orientedDensity I
        (fun y ↦ if 0 < (tangentCoordChange I x y y).det then o₀ else -o₀) fun y ↦
          DifferentialForm.twistedExtDeriv I η y
            (if 0 < (tangentCoordChange I x y y).det then o₀ else -o₀) :=
    DifferentialForm.orientedDensity_eq_of_odd I (DifferentialForm.twistedExtDeriv_neg I hodd) _ _
  refine ⟨(extChartAt I x).source ∩ extChartAt I x ⁻¹' ball (extChartAt I x x) (ε / 2),
    isOpen_extChartAt_preimage' x isOpen_ball,
    ⟨mem_extChartAt_source x, mem_ball_self (half_pos hε)⟩, inter_subset_left, ?_⟩
  refine ((ContinuousOn.integrableOn_compact ((isCompact_closedBall _ _).inter_right
    I.isClosed_range) fun w hw ↦ ((continuous_eval_const
      ⇑(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1))).continuousAt
        |>.comp_continuousWithinAt
          ((hεs ⟨closedBall_subset_ball (half_lt_self hε) hw.1, hw.2⟩).1.mono
            inter_subset_right)).const_smul
      (o₀.frameSign ⇑(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1)))).mono_set
    hsub).congr_fun (fun w hw ↦ ?_)
    ((isOpen_extChartAt_preimage' x isOpen_ball).measurableSet_extChartAt_target_inter I x)
  rw [hodd']
  simp only [Manifold.chartDensity, DifferentialForm.orientedDensity, Pi.smul_apply,
    Function.comp_apply, DifferentialForm.twistedExtDeriv_ite_eq_extDeriv I η hw.2.1,
    DifferentialForm.chartRepr_apply_eq I _ x hw.1, DifferentialForm.coord_self]
  exact congrArg (· • _) (Orientation.frameSign_ite_comp o₀
    (Manifold.det_tangentCoordChange_ne_zero I ⟨hw.2.1, mem_extChartAt_source _⟩) _).symm

/-- **A continuous top form is locally integrable** in the chart at `x`, against an orientation
carried from `x` near `x`: on a neighbourhood of `x` the chart density of `orientedDensity o τ` is
the continuous `(o x).frameSign e • τ(e)` on a compact piece of the model range. `C^0` at `x` is
Mathlib's: continuity on a neighbourhood. -/
theorem DifferentialForm.exists_integrableOn_chartDensity_of_contMDiffAt [IsManifold I 1 M]
    [Fact (finrank ℝ E = n)] {τ : Π x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] Trivial M W x}
    {x : M} (hτ : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin n]→L[ℝ] W)) 0
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin n]→L[ℝ] W) y (τ y)) x)
    {o : M → Orientation ℝ E (Fin n)}
    (ho : ∀ᶠ y in 𝓝 x, (if 0 < (tangentCoordChange I x y y).det then o x else -o x) = o y) :
    ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ V ⊆ (extChartAt I x).source ∧
      IntegrableOn (Manifold.chartDensity I (DifferentialForm.orientedDensity I o τ) x)
        ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' V)
        (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar := by
  have h2 := (DifferentialForm.contDiffWithinAt_chartRepr I hτ).eventually (by simp)
  rw [insert_eq_of_mem (extChartAt_target_subset_range x (mem_extChartAt_target x))] at h2
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1 (h2.and (extChartAt_target_mem_nhdsWithin x))
  obtain ⟨S, hS, hSo, hSx⟩ := eventually_nhds_iff.1 ho
  have hV : IsOpen ((extChartAt I x).source ∩ extChartAt I x ⁻¹' ball (extChartAt I x x) (ε / 2) ∩
      S) := (isOpen_extChartAt_preimage' x isOpen_ball).inter hSo
  have hsub : (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹'
      ((extChartAt I x).source ∩ extChartAt I x ⁻¹' ball (extChartAt I x x) (ε / 2) ∩ S) ⊆
        closedBall (extChartAt I x x) (ε / 2) ∩ range I := fun w hw ↦
    ⟨ball_subset_closedBall ((extChartAt I x).right_inv hw.1 ▸ hw.2.1.2),
      extChartAt_target_subset_range x hw.1⟩
  refine ⟨_, hV, ⟨⟨mem_extChartAt_source x, mem_ball_self (half_pos hε)⟩, hSx⟩,
    inter_subset_left.trans inter_subset_left, ?_⟩
  refine ((ContinuousOn.integrableOn_compact ((isCompact_closedBall _ _).inter_right
    I.isClosed_range) fun w hw ↦ ((continuous_eval_const
      ⇑(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n))).continuousAt
        |>.comp_continuousWithinAt
          ((hεs ⟨closedBall_subset_ball (half_lt_self hε) hw.1, hw.2⟩).1.continuousWithinAt.mono
            inter_subset_right)).const_smul
      ((o x).frameSign ⇑(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)))).mono_set
    hsub).congr_fun (fun w hw ↦ ?_) (hV.measurableSet_extChartAt_target_inter I x)
  simp only [Manifold.chartDensity, DifferentialForm.orientedDensity, Pi.smul_apply,
    Function.comp_apply, ← hS _ hw.2.2, DifferentialForm.chartRepr_apply_eq I _ x hw.1,
    DifferentialForm.coord_self]
  exact congrArg (· • _) (Orientation.frameSign_ite_comp (o x)
    (Manifold.det_tangentCoordChange_ne_zero I ⟨hw.2.1.1, mem_extChartAt_source _⟩) _).symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **A continuous form reads continuously in its own chart**: for a form field `C^m` at `x`, any
`m`, the chart representative at `x`, composed with the chart, is continuous at `x`. -/
theorem DifferentialForm.continuousAt_chartRepr_extChartAt [IsManifold I 1 M] {k : ℕ}
    {m : WithTop ℕ∞} {σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x} {x : M}
    (hσ : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) m
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] W) y (σ y)) x) :
    ContinuousAt (DifferentialForm.chartRepr I σ x ∘ extChartAt I x) x :=
  (continuousWithinAt_univ _ _).1 (((DifferentialForm.contDiffWithinAt_chartRepr I
    hσ).continuousWithinAt).comp (continuousAt_extChartAt (I := I) x).continuousWithinAt
      fun y _ ↦ by rw [extChartAt_coe]; exact mem_range_self _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The chart representative at `x`, at the chart image of `y`, on a frame `v`, is the form at `y`
on the frame carried from the chart at `x`. -/
theorem DifferentialForm.chartRepr_extChartAt_apply_tangentCoordChange [IsManifold I 1 M] {k : ℕ}
    (σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x) {x y : M}
    (hy : y ∈ (extChartAt I x).source) (v : Fin k → E) :
    DifferentialForm.chartRepr I σ x (extChartAt I x y) v =
      σ y (fun i ↦ tangentCoordChange I x y y (v i)) := by
  simp only [DifferentialForm.chartRepr_apply_eq I σ x ((extChartAt I x).map_source hy),
    (extChartAt I x).left_inv hy, DifferentialForm.coord_self]
  rfl

omit [MeasurableSpace E] [BorelSpace E] in
/-- **A continuous twisted form vanishing off `K` vanishes on the frontier of `K`**: at a point
where the form is `C^m`, any `m`, and which is not interior to `K`, the chart reading is a limit
of zeros. -/
theorem DifferentialForm.eq_zero_of_notMem_interior [IsManifold I 1 M] {k : ℕ}
    [Fact (finrank ℝ E = k + 1)] {m : WithTop ℕ∞}
    {η : Π x : M, Orientation ℝ E (Fin (k + 1)) → TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x}
    (hodd : ∀ x o, η x (-o) = -η x o) {K : Set M} (hηK : ∀ x ∉ K, η x = 0) {x : M}
    {o : Orientation ℝ E (Fin (k + 1))}
    (hη : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) m (fun y ↦ TotalSpace.mk'
      (E [⋀^Fin k]→L[ℝ] W) y (η y (if 0 < (tangentCoordChange I x y y).det then o else -o))) x)
    (hx : x ∉ interior K) : η x = 0 := by
  have hfreq : ∃ᶠ y in 𝓝 x, (DifferentialForm.chartRepr I (fun y ↦
      η y (if 0 < (tangentCoordChange I x y y).det then o else -o)) x ∘ extChartAt I x) y ∈
        ({0} : Set (E [⋀^Fin k]→L[ℝ] W)) := by
    refine ((mem_closure_iff_frequently.1 (by rw [closure_compl]; exact hx :
      x ∈ closure Kᶜ)).and_eventually (extChartAt_source_mem_nhds (I := I) x)).mono
        fun y ⟨hy, hys⟩ ↦ ContinuousAlternatingMap.ext fun v ↦ ?_
    rw [comp_apply, DifferentialForm.chartRepr_extChartAt_apply_tangentCoordChange I _ hys,
      hηK y hy]
    rfl
  have h0 := mem_singleton_iff.1 (isClosed_singleton.mem_of_frequently_of_tendsto hfreq
    (DifferentialForm.continuousAt_chartRepr_extChartAt I hη))
  have hid : (ContinuousLinearMap.id ℝ E).det = 1 := LinearMap.det_id
  have hT : tangentCoordChange I x x x = ContinuousLinearMap.id ℝ E :=
    ContinuousLinearMap.ext fun v ↦ tangentCoordChange_self (mem_extChartAt_source x)
  have hdet : 0 < (tangentCoordChange I x x x).det := by
    rw [hT, hid]
    exact one_pos
  have hox : η x o = 0 :=
    (congrArg (η x) (ite_eq_left hdet).symm).trans ((DifferentialForm.coord_self I (fun y ↦
      η y (if 0 < (tangentCoordChange I x y y).det then o else -o)) x).symm.trans
        ((DifferentialForm.chartRepr_extChartAt I _ (mem_extChartAt_source x)).symm.trans h0))
  funext o'
  rcases o'.eq_or_eq_neg o ((Fintype.card_fin (k + 1)).trans
    (Fact.out : finrank ℝ E = k + 1).symm) with h | h
  · rw [h, hox]
    rfl
  · rw [h, hodd, hox, neg_zero]
    rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The twisted exterior derivative vanishes outside the interior of a closed supporting set
where its orientation reading is `C¹`; class `2` gives continuity of that derivative. -/
theorem DifferentialForm.twistedExtDeriv_eq_zero_of_notMem_interior [IsManifold I 2 M] {k : ℕ}
    {η : Π x : M, Orientation ℝ E (Fin n) → TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x}
    {K : Set M} (hK : IsClosed K) (hηK : ∀ y ∉ K, η y = 0) {x : M}
    {o : Orientation ℝ E (Fin n)}
    (hη : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) 1 (fun y ↦ TotalSpace.mk'
      (E [⋀^Fin k]→L[ℝ] W) y (η y (if 0 < (tangentCoordChange I x y y).det then o else -o))) x)
    (hx : x ∉ interior K) : DifferentialForm.twistedExtDeriv I η x o = 0 := by
  have : IsManifold I (minSmoothness ℝ 2) M := .of_le (n := 2) (by simp)
  exact DifferentialForm.extDeriv_eq_zero_of_notMem_interior I hK
    (fun y hy ↦ congrFun (hηK y hy) _) hη hx

omit [MeasurableSpace E] [BorelSpace E] in
/-- **A continuous twisted form reads continuously in a foreign chart**: if the form, carried
from the chart at `y₀`, is `C^m` at `y₀ ∈` the chart domain at `x`, any `m`, then carried from the
chart at `x` and evaluated on a frame continuous at `y₀` read in that chart, it is continuous at
`y₀`. -/
theorem DifferentialForm.continuousAt_apply_tangentCoordChange [IsManifold I 1 M] {k : ℕ}
    [Fact (finrank ℝ E = k + 1)] {m : WithTop ℕ∞}
    {η : Π x : M, Orientation ℝ E (Fin (k + 1)) → TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x}
    (hodd : ∀ x o, η x (-o) = -η x o) {x y₀ : M} (hy₀ : y₀ ∈ (extChartAt I x).source)
    {o' : Orientation ℝ E (Fin (k + 1))}
    (hη : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) m (fun y ↦ TotalSpace.mk'
      (E [⋀^Fin k]→L[ℝ] W) y (η y (if 0 < (tangentCoordChange I y₀ y y).det then o' else -o')))
        y₀)
    (o : Orientation ℝ E (Fin (k + 1))) {w : M → Fin k → E} (hw : ContinuousAt w y₀) :
    ContinuousAt (fun y ↦ (η y (if 0 < (tangentCoordChange I x y y).det then o else -o)
      (fun i ↦ tangentCoordChange I x y y (w y i)) : W)) y₀ := by
  have hw' : ContinuousAt (fun y i ↦ tangentCoordChange I x y₀ y (w y i)) y₀ :=
    continuousAt_pi.2 fun i ↦ ((continuousOn_tangentCoordChange (I := I) x y₀).continuousAt
      (inter_mem (extChartAt_source_mem_nhds' hy₀) (extChartAt_source_mem_nhds y₀))).clm_apply
        ((continuous_apply i).continuousAt.comp hw)
  have hR : ContinuousAt (fun y ↦ (DifferentialForm.chartRepr I (fun y ↦
      η y (if 0 < (tangentCoordChange I y₀ y y).det then o' else -o')) y₀ ∘ extChartAt I y₀) y
        (fun i ↦ tangentCoordChange I x y₀ y (w y i))) y₀ :=
    continuous_eval.continuousAt.comp
      ((DifferentialForm.continuousAt_chartRepr_extChartAt I hη).prodMk hw')
  have hev : ∀ᶠ y in 𝓝 y₀, ((if 0 < (tangentCoordChange I y₀ y y).det then
      (if 0 < (tangentCoordChange I x y₀ y₀).det then o else -o) else
      -(if 0 < (tangentCoordChange I x y₀ y₀).det then o else -o)) =
        if 0 < (tangentCoordChange I x y y).det then o else -o) ∧
      y ∈ (extChartAt I x).source ∧ y ∈ (extChartAt I y₀).source :=
    Filter.Eventually.and (Manifold.eventually_ite_det_tangentCoordChange I hy₀ o)
      (Filter.Eventually.and (extChartAt_source_mem_nhds' hy₀) (extChartAt_source_mem_nhds y₀))
  have hval : ∀ᶠ y in 𝓝 y₀, (fun i ↦ tangentCoordChange I x y y (w y i)) =
      fun i ↦ tangentCoordChange I y₀ y y (tangentCoordChange I x y₀ y (w y i)) :=
    hev.mono fun y ⟨_, hyx, hyy⟩ ↦ funext fun i ↦
      (tangentCoordChange_comp ⟨⟨hyx, hyy⟩, mem_extChartAt_source y⟩).symm
  rcases (if 0 < (tangentCoordChange I x y₀ y₀).det then o else -o).eq_or_eq_neg o'
    ((Fintype.card_fin (k + 1)).trans (Fact.out : finrank ℝ E = k + 1).symm) with h | h
  · refine hR.congr_of_eventuallyEq ((hev.and hval).mono fun y ⟨⟨hy1, _, hyy⟩, hy2⟩ ↦
      (congrArg (fun v ↦ (η y (if 0 < (tangentCoordChange I x y y).det then o else -o) v : W))
        hy2).trans ((congrArg (fun X ↦ (η y X (fun i ↦ tangentCoordChange I y₀ y y
          (tangentCoordChange I x y₀ y (w y i))) : W)) ?_).symm.trans
            (DifferentialForm.chartRepr_extChartAt_apply_tangentCoordChange I (fun y ↦
              η y (if 0 < (tangentCoordChange I y₀ y y).det then o' else -o')) hyy _).symm))
    rw [← hy1, h]
  · refine hR.neg.congr_of_eventuallyEq ((hev.and hval).mono fun y ⟨⟨hy1, _, hyy⟩, hy2⟩ ↦
      (congrArg (fun v ↦ (η y (if 0 < (tangentCoordChange I x y y).det then o else -o) v : W))
        hy2).trans ((neg_neg _).symm.trans (congrArg Neg.neg
          ((congrArg (fun T ↦ (T (fun i ↦ tangentCoordChange I y₀ y y
            (tangentCoordChange I x y₀ y (w y i))) : W)) (hodd y _).symm).trans
          ((congrArg (fun X ↦ (η y X (fun i ↦ tangentCoordChange I y₀ y y
            (tangentCoordChange I x y₀ y (w y i))) : W))
            (?_ : -(if 0 < (tangentCoordChange I x y y).det then o else -o) =
              (if 0 < (tangentCoordChange I y₀ y y).det then o' else -o'))).trans
            (DifferentialForm.chartRepr_extChartAt_apply_tangentCoordChange I (fun y ↦
              η y (if 0 < (tangentCoordChange I y₀ y y).det then o' else -o')) hyy _).symm)))))
    rw [← hy1, h]
    split_ifs
    exacts [neg_neg o', neg_neg (-o')]

omit [MeasurableSpace E] [BorelSpace E] in
/-- **The straightened reading is continuous** at a point where the twisted form is `C^m`, any
`m`, and the straightening has invertible chart derivative continuous within the model range. -/
theorem DifferentialForm.continuousAt_smul_apply_inverse_fderivWithin [IsManifold I 1 M] {k : ℕ}
    [Fact (finrank ℝ E = k + 1)] {m : WithTop ℕ∞}
    {η : Π x : M, Orientation ℝ E (Fin (k + 1)) → TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x}
    (hodd : ∀ x o, η x (-o) = -η x o) {x y₀ : M} (hy₀ : y₀ ∈ (extChartAt I x).source)
    {o' : Orientation ℝ E (Fin (k + 1))}
    (hη : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) m (fun y ↦ TotalSpace.mk'
      (E [⋀^Fin k]→L[ℝ] W) y (η y (if 0 < (tangentCoordChange I y₀ y y).det then o' else -o')))
        y₀) {φ : M → E}
    (hD : (fderivWithin ℝ (φ ∘ (extChartAt I x).symm) (range I)
      (extChartAt I x y₀)).IsInvertible)
    (hDc : ContinuousWithinAt (fderivWithin ℝ (φ ∘ (extChartAt I x).symm) (range I)) (range I)
      (extChartAt I x y₀)) (o : Orientation ℝ E (Fin (k + 1))) (r : ℝ) (v : Fin k → E) :
    ContinuousAt (fun y ↦ ((SignType.sign (fderivWithin ℝ (φ ∘ (extChartAt I x).symm) (range I)
      (extChartAt I x y)).det : ℝ) * r) • (η y (if 0 < (tangentCoordChange I x y y).det then o
        else -o) (fun i ↦ tangentCoordChange I x y y ((fderivWithin ℝ (φ ∘ (extChartAt I x).symm)
          (range I) (extChartAt I x y)).inverse (v i))) : W)) y₀ := by
  have hext : Tendsto (extChartAt I x) (𝓝 y₀) (𝓝[range I] (extChartAt I x y₀)) :=
    tendsto_nhdsWithin_iff.2 ⟨continuousAt_extChartAt' hy₀, Eventually.of_forall fun y ↦ by
      rw [extChartAt_coe]; exact mem_range_self _⟩
  have hDy : ContinuousAt (fun y ↦ fderivWithin ℝ (φ ∘ (extChartAt I x).symm) (range I)
      (extChartAt I x y)) y₀ := hDc.tendsto.comp hext
  obtain ⟨D₀, hD₀⟩ := hD
  have hinv0 : ContinuousAt (ContinuousLinearMap.inverse : (E →L[ℝ] E) → (E →L[ℝ] E))
      (fderivWithin ℝ (φ ∘ (extChartAt I x).symm) (range I) (extChartAt I x y₀)) := by
    rw [← hD₀, ← ContinuousLinearMap.ringInverse_eq_inverse]
    exact NormedRing.inverse_continuousAt D₀.toUnit
  have hne : (fderivWithin ℝ (φ ∘ (extChartAt I x).symm) (range I)
      (extChartAt I x y₀)).det ≠ 0 := by
    rw [← hD₀]
    exact (LinearEquiv.isUnit_det' D₀.toLinearEquiv).ne_zero
  have hdetc : ContinuousAt (fun y ↦ (fderivWithin ℝ (φ ∘ (extChartAt I x).symm) (range I)
      (extChartAt I x y)).det) y₀ := ContinuousLinearMap.continuous_det.continuousAt.comp hDy
  have hsgn : ContinuousAt (fun y ↦ (SignType.sign (fderivWithin ℝ (φ ∘ (extChartAt I x).symm)
      (range I) (extChartAt I x y)).det : ℝ)) y₀ :=
    (continuous_of_discreteTopology (f := fun s : SignType ↦ (s : ℝ))).continuousAt.comp
      (f := fun y ↦ SignType.sign (fderivWithin ℝ (φ ∘ (extChartAt I x).symm) (range I)
        (extChartAt I x y)).det)
      ((continuousAt_sign_of_ne_zero hne).comp (f := fun y ↦ (fderivWithin ℝ
        (φ ∘ (extChartAt I x).symm) (range I) (extChartAt I x y)).det) hdetc)
  have hinvc : ContinuousAt (fun y ↦ (fderivWithin ℝ (φ ∘ (extChartAt I x).symm) (range I)
      (extChartAt I x y)).inverse) y₀ := hinv0.comp (f := fun y ↦ fderivWithin ℝ
    (φ ∘ (extChartAt I x).symm) (range I) (extChartAt I x y)) hDy
  exact (hsgn.mul continuousAt_const).smul
    (DifferentialForm.continuousAt_apply_tangentCoordChange I hodd hy₀ hη o
      (continuousAt_pi.2 fun i ↦ hinvc.clm_apply continuousAt_const))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **The sign of a derivative into the model is carried along charts**: for `φ : M → E`, `C¹`
at `y` with `det (dφ y) ≠ 0`, transporting `o` by the sign of `det (dφ y)` and then along the
chart transition from `y` to a nearby `z` is transporting it by the sign of `det (dφ z)`. -/
theorem Manifold.eventually_ite_det_mfderiv [IsManifold I 1 M] {φ : M → E} {y : M}
    (hφ : ContMDiffAt I 𝓘(ℝ, E) 1 φ y) (hd : (mfderiv I 𝓘(ℝ, E) φ y).det ≠ 0)
    (o : Orientation ℝ E (Fin n)) :
    ∀ᶠ z in 𝓝 y, (if 0 < (tangentCoordChange I y z z).det then
        (if 0 < (mfderiv I 𝓘(ℝ, E) φ y).det then o else -o) else
        -(if 0 < (mfderiv I 𝓘(ℝ, E) φ y).det then o else -o)) =
      if 0 < (mfderiv I 𝓘(ℝ, E) φ z).det then o else -o := by
  set D : M → E →L[ℝ] E := fun z ↦
    fderivWithin ℝ (φ ∘ (extChartAt I y).symm) (range I) (extChartAt I y z) with hDdef
  have hnear : ∀ᶠ z in 𝓝 y, ContMDiffAt I 𝓘(ℝ, E) 1 φ z :=
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hφ
  have hrange : ∀ p, extChartAt I y p ∈ range I := fun p ↦ by
    rw [extChartAt_coe]
    exact mem_range_self _
  have hdet : ∀ z ∈ (extChartAt I y).source, MDifferentiableAt I 𝓘(ℝ, E) φ z →
      (D z).det = (mfderiv I 𝓘(ℝ, E) φ z).det * (tangentCoordChange I y z z).det :=
    fun z hz hφz ↦ by
      obtain ⟨A, hA⟩ : ∃ A : E →L[ℝ] E, A = mfderiv I 𝓘(ℝ, E) φ z := ⟨_, rfl⟩
      rw [(ContinuousLinearMap.ext fun w ↦ by
        rw [ContinuousLinearMap.comp_apply, hA]
        exact (Manifold.mfderiv_tangentCoordChange_eq_fderivWithin I hz hφz w).symm :
          D z = A.comp (tangentCoordChange I y z z)), ← hA]
      exact LinearMap.det_comp _ _
  have hDy : D y = mfderiv I 𝓘(ℝ, E) φ y := ContinuousLinearMap.ext fun w ↦
    (Manifold.mfderiv_tangentCoordChange_eq_fderivWithin I (mem_extChartAt_source y)
      (hφ.mdifferentiableAt one_ne_zero) w).symm.trans
      (congrArg (mfderiv I 𝓘(ℝ, E) φ y) (tangentCoordChange_self (I := I)
        (mem_extChartAt_source y) : tangentCoordChange I y y y w = w))
  have hcd : ContDiffWithinAt ℝ 1 (φ ∘ (extChartAt I y).symm) (range I) (extChartAt I y y) := by
    simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] using
      ((contMDiffAt_iff_of_mem_source (mem_chart_source H y) (by rw [chartAt_self_eq]; trivial :
        φ y ∈ (chartAt E (φ y)).source)).1 hφ).2
  have hc : ContinuousAt (fun z ↦ (D z).det) y :=
    ContinuousLinearMap.continuous_det.continuousAt.comp
      ((hcd.fderivWithin_right (m := 0) I.uniqueDiffOn (by simp) (hrange y)).continuousWithinAt
        |>.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨continuousAt_extChartAt y,
          Eventually.of_forall hrange⟩))
  have ht : ∀ z ∈ (extChartAt I y).source, (tangentCoordChange I y z z).det ≠ 0 := fun z hz ↦
    Manifold.det_tangentCoordChange_ne_zero I ⟨hz, mem_extChartAt_source z⟩
  rcases hd.lt_or_gt with ha | ha
  · filter_upwards [hc.eventually (gt_mem_nhds (by rw [hDy]; exact ha : (D y).det < 0)), hnear,
      extChartAt_source_mem_nhds (I := I) y] with z hz hφz hzs
    rw [hdet z hzs (hφz.mdifferentiableAt one_ne_zero)] at hz
    rw [ite_eq_right (not_lt.2 ha.le)]
    rcases (ht z hzs).lt_or_gt with ht' | ht'
    · rw [ite_eq_right (not_lt.2 ht'.le), neg_neg o, ite_eq_left (by nlinarith)]
    · rw [ite_eq_left ht', ite_eq_right (not_lt.2 (by nlinarith))]
  · filter_upwards [hc.eventually (lt_mem_nhds (by rw [hDy]; exact ha : 0 < (D y).det)), hnear,
      extChartAt_source_mem_nhds (I := I) y] with z hz hφz hzs
    rw [hdet z hzs (hφz.mdifferentiableAt one_ne_zero)] at hz
    rw [ite_eq_left ha]
    rcases (ht z hzs).lt_or_gt with ht' | ht'
    · rw [ite_eq_right (not_lt.2 ht'.le), ite_eq_right (not_lt.2 (by nlinarith))]
    · rw [ite_eq_left ht', ite_eq_left (by nlinarith)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **A form read through the inverse derivative of a map into the model** (the pushforward of a
form along a local diffeomorphism, at its source): for `φ : M → E` of class `C^p` at `x` with
invertible derivative there and a form `τ` of class `C^m`, `m + 1 ≤ p`, `y ↦ τ y ∘ (dφ y)⁻¹` is
`C^m` at `x`. Read in the chart at `x`: the chart representative of `τ` composed with the inverse
of the chart derivative of `φ`. -/
theorem DifferentialForm.contMDiffAt_compContinuousLinearMap_inverse_mfderiv [IsManifold I 1 M]
    [CompleteSpace E] {k : ℕ} {m p : ℕ∞ω}
    (hm : m ≤ ∞) (hmp : m + 1 ≤ p) {φ : M → E} {x : M} (hφ : ContMDiffAt I 𝓘(ℝ, E) p φ x)
    (hd : (mfderiv I 𝓘(ℝ, E) φ x).IsInvertible)
    {τ : Π y : M, TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial M W y}
    (hτ : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) m
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] W) y (τ y)) x) :
    ContMDiffAt (M' := E [⋀^Fin k]→L[ℝ] W) I 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W) m
      (fun y ↦ (τ y).compContinuousLinearMap (mfderiv I 𝓘(ℝ, E) φ y).inverse) x := by
  have h1p : 1 ≤ p := le_add_self.trans hmp
  have hrange : ∀ q, extChartAt I x q ∈ range I := fun q ↦ by
    rw [extChartAt_coe]
    exact mem_range_self _
  set D : E → E →L[ℝ] E := fderivWithin ℝ (φ ∘ (extChartAt I x).symm) (range I) with hDdef
  have hcd : ContDiffWithinAt ℝ p (φ ∘ (extChartAt I x).symm) (range I) (extChartAt I x x) := by
    simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] using
      (contMDiffAt_iff.1 hφ).2
  have hD : ContDiffWithinAt ℝ m D (range I) (extChartAt I x x) :=
    hcd.fderivWithin_right I.uniqueDiffOn hmp (hrange x)
  have hnear : ∀ᶠ q in 𝓝 x, ContMDiffAt I 𝓘(ℝ, E) 1 φ q :=
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (hφ.of_le h1p)
  have hcomp : ∀ q ∈ (extChartAt I x).source, MDifferentiableAt I 𝓘(ℝ, E) φ q →
      ∀ A : E →L[ℝ] E, A = mfderiv I 𝓘(ℝ, E) φ q →
        D (extChartAt I x q) = A.comp (tangentCoordChange I x q q) :=
    fun q hq hφq A hA ↦ ContinuousLinearMap.ext fun w ↦ by
      rw [ContinuousLinearMap.comp_apply, hA]
      exact (Manifold.mfderiv_tangentCoordChange_eq_fderivWithin I hq hφq w).symm
  have hDx : D (extChartAt I x x) = mfderiv I 𝓘(ℝ, E) φ x := ContinuousLinearMap.ext fun w ↦
    (Manifold.mfderiv_tangentCoordChange_eq_fderivWithin I (mem_extChartAt_source x)
      ((hφ.of_le h1p).mdifferentiableAt one_ne_zero) w).symm.trans
      (congrArg (mfderiv I 𝓘(ℝ, E) φ x) (tangentCoordChange_self (I := I)
        (mem_extChartAt_source x) : tangentCoordChange I x x x w = w))
  obtain ⟨e, he⟩ : ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = mfderiv I 𝓘(ℝ, E) φ x := hd
  have hinv : ContDiffAt ℝ m ContinuousLinearMap.inverse (D (extChartAt I x x)) := by
    rw [hDx, ← he]
    exact contDiffAt_map_inverse e
  have hG : ContDiffWithinAt ℝ m (fun w ↦
      (DifferentialForm.chartRepr I τ x w).compContinuousLinearMap (D w).inverse) (range I)
      (extChartAt I x x) :=
    (((ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM (𝕜 := ℝ) (ι := Fin k)
      (E := E) (F := E) (G := W) (n := ⊤)).of_le hm).contDiffAt.comp_contDiffWithinAt
        (extChartAt I x x) (hinv.comp_contDiffWithinAt (extChartAt I x x) hD)).clm_apply
      (DifferentialForm.contDiffWithinAt_chartRepr I hτ)
  have hGc : ContMDiffAt I 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W) m (fun q ↦
      (DifferentialForm.chartRepr I τ x (extChartAt I x q)).compContinuousLinearMap
        (D (extChartAt I x q)).inverse) x :=
    (contMDiffWithinAt_univ.1 ((contMDiffWithinAt_iff_contDiffWithinAt.2 hG).comp x
      (contMDiffAt_extChartAt (n := m)).contMDiffWithinAt fun q _ ↦ hrange q))
  refine hGc.congr_of_eventuallyEq ?_
  filter_upwards [hnear, extChartAt_source_mem_nhds (I := I) x] with q hφq hq
  obtain ⟨A, hA⟩ : ∃ A : E →L[ℝ] E, A = mfderiv I 𝓘(ℝ, E) φ q := ⟨_, rfl⟩
  have hT := Manifold.isInvertible_tangentCoordChange I ⟨hq, mem_extChartAt_source q⟩
  rw [DifferentialForm.chartRepr_extChartAt I τ hq,
    DifferentialForm.coord_coordChange I τ (by rwa [← extChartAt_source (I := I)]),
    DifferentialForm.coord_self, hcomp q hq (hφq.mdifferentiableAt one_ne_zero) A hA,
    hT.inverse_comp_of_right]
  subst hA
  exact ContinuousAlternatingMap.ext fun v ↦
    congrArg (τ q) (funext fun i ↦ (hT.self_apply_inverse _).symm)

omit [MeasurableSpace E] [BorelSpace E] in
/-- **A twisted form carried from one orientation is carried from every one**: for `η` odd, the
ordinary form read by carrying `o'` from the chart at `x` is `±` the one carried from `o`, so it
has the same regularity at `x`. -/
theorem DifferentialForm.contMDiffAt_ite_det_of_odd [IsManifold I 1 M] {k : ℕ}
    [Fact (finrank ℝ E = n)] {m : ℕ∞ω}
    {η : Π x : M, Orientation ℝ E (Fin n) → TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x}
    (hodd : ∀ x o, η x (-o) = -η x o) {x : M} {o : Orientation ℝ E (Fin n)}
    (h : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) m (fun y ↦ TotalSpace.mk'
      (E [⋀^Fin k]→L[ℝ] W) y (η y (if 0 < (tangentCoordChange I x y y).det then o else -o))) x)
    (o' : Orientation ℝ E (Fin n)) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) m (fun y ↦ TotalSpace.mk'
      (E [⋀^Fin k]→L[ℝ] W) y (η y (if 0 < (tangentCoordChange I x y y).det then o' else -o')))
      x := by
  rcases o'.eq_or_eq_neg o ((Fintype.card_fin n).trans (Fact.out : finrank ℝ E = n).symm)
    with rfl | rfl
  · exact h
  · refine h.neg_section.congr_of_eventuallyEq (Eventually.of_forall fun y ↦
      congrArg (TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] W) y) ?_)
    by_cases hc : 0 < (tangentCoordChange I x y y).det
    · simp only [Pi.neg_apply, ite_eq_left hc, hodd]
    · simp only [Pi.neg_apply, ite_eq_right hc, neg_neg, hodd]

end Twisted
