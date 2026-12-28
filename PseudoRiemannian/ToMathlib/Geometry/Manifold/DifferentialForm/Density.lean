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
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Measure.Density

/-!
# The integral of a density

A *density* on a real manifold `M` of dimension `n` is a density on every tangent space,
`ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)`: on tangent frames it obeys the
`|det|` law `ρ x (L ∘ b) = |det L| • ρ x b` (`Module.Density.map_comp_continuousLinearMap`). Its
integral `Manifold.densityIntegral` integrates its direction against its measure
`Manifold.densityMeasure` (`PseudoRiemannian.ToMathlib.Geometry.Manifold.Measure.Density`). This
file reads integrability and the integral in the charts, through countable chart partitions of
the support, and derives the integral's linearity and limit theorems from Mathlib's, against the
measure of a nonnegative density that dominates the densities at hand
(`Manifold.densityIntegral_smulRight`).

## Main statements

* `Manifold.densityIntegrable_iff_of_basis`, `Manifold.densityIntegral_eq_tsum_of_basis`: any one
  chart partition of the support and any one basis of the model decide integrability and compute
  the integral, on the chart frames of that basis against its Haar measure.
* `Manifold.densityIntegrable_iff_exists_chartDensity`, `Manifold.densityIntegral_eq_tsum`: the
  same on the basis `Module.finBasisOfFinrankEq`, read by `Manifold.chartDensity`.
* `Manifold.densityIntegrable_modelSpace`, `Manifold.densityIntegral_modelSpace_of_basis`: on the
  model space, integrability and the integral are those of the value on any basis.
* `Manifold.densityIntegrable_add_and_densityIntegral_add`, `Manifold.densityIntegral_congr`,
  `Manifold.densityIntegral_eq_setIntegral`: additivity (`MeasureTheory.integral_add`); chart-null
  sets do not count; a density supported in one chart integrates as its chart density.
* `Manifold.densityIntegrable_and_tendsto_densityIntegral`: dominated convergence
  (`MeasureTheory.tendsto_integral_of_dominated_convergence`).
* `Manifold.IsChartPartition.exists_densityIntegrable_dominating` realizes chartwise
  absolute values on `Manifold.chartFrame` by one integrable density.
* `DifferentialForm.ofTwisted_eq_orientedDensity` identifies the density of an odd top form
  with its reading in any orientation.
* `DifferentialForm.absDensity`, `DifferentialForm.normDensity_orientedDensity`: the module `|σ|`
  of a top form, with no orientation; the norm of every oriented density of `σ`.

## Implementation notes

The linearity and limit theorems write the densities as `f • σ` for one nonnegative integrable
real density `σ` (`Manifold.exists_eq_smulRight`) and apply Mathlib to `f` against the measure of
`σ`. One basis decides integrability only for a normed space of values. The `|det|` law is part of
the object `Module.AbsDensity`, so no statement carries it as a hypothesis; a twisted form is a
function odd in the orientation of the model. Bourbaki defines the measure of a twisted top form
on a Hausdorff manifold without boundary (10.1.6, 10.4.3); here `M` need not be Hausdorff, and it
may have corners. Invariance under diffeomorphisms is in
`PseudoRiemannian.ToMathlib.Geometry.Manifold.DifferentialForm.DensityNaturality`.

## References

* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 10.1–10.4.
-/

@[expose] public section

open Set MeasureTheory Module Function
open scoped Manifold

noncomputable section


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

/-- A map `C¹` at `y` with injective derivative there is `C¹` on an open neighbourhood `V` of
`y`, read between the charts at `y` and `f y`, and its reading is antilipschitz on the chart
reading of `V`, corners included. -/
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
/-- A map `C¹` at `y` with `f y` in the chart at `x` has, on an open neighbourhood `V` of `y`, a
Lipschitz reading between the charts at `y` and `x`. -/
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

/-- In finite dimension, the derivative of a `C¹` map that is injective at a point stays injective
nearby: read in charts it is continuous, and a map with a left inverse keeps one nearby. -/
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
/-- For a map `φ` into the model, `mfderiv φ p` on the tangent coordinate change from the chart at
`x` is the within derivative of `φ` read in that chart. -/
theorem Manifold.mfderiv_tangentCoordChange_eq_fderivWithin [IsManifold I 1 M] {φ : M → E}
    {x p : M}
    (hp : p ∈ (extChartAt I x).source) (hφ : MDifferentiableAt I 𝓘(ℝ, E) φ p) (w : E) :
    mfderiv I 𝓘(ℝ, E) φ p (tangentCoordChange I x p p w) =
      fderivWithin ℝ (φ ∘ (extChartAt I x).symm) (range I) (extChartAt I x p) w :=
  (tangentCoordChange_self (mem_extChartAt_source (I := 𝓘(ℝ, E)) (φ p))).symm.trans
    ((Manifold.tangentCoordChange_mfderiv_apply I 𝓘(ℝ, E) hp hφ (y := φ p) (by simp) w).trans
      (by rw [extChartAt_model_space_eq_id]; rfl))

omit [FiniteDimensional ℝ E] in
/-- A map into the model whose within derivative read in a chart is invertible has invertible
`mfderiv`. -/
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
/-- The chart reading of an open set is a neighbourhood within the model range of each of its
points. -/
theorem Manifold.extChartAt_target_inter_preimage_mem_nhdsWithin {x : M} {V : Set M}
    (hV : IsOpen V) {z : E} (hz : z ∈ (extChartAt I x).target)
    (hzV : (extChartAt I x).symm z ∈ V) :
    (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' V ∈ 𝓝[range I] z := by
  rw [nhdsWithin_restrict'' _ (extChartAt_target_mem_nhdsWithin_of_mem hz),
    inter_eq_right.2 (extChartAt_target_subset_range x)]
  exact inter_mem self_mem_nhdsWithin
    (((continuousOn_extChartAt_symm x) z hz).preimage_mem_nhdsWithin (hV.mem_nhds hzV))

omit [FiniteDimensional ℝ E] in
/-- A map into the model, read in a chart, is differentiable within the model range at the reading
of a point of differentiability in the chart domain. -/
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

/-- If the reading of `f` between the charts at `y` and `x` is antilipschitz on the reading of
`V`, then `V ∩ f ⁻¹' Z` is Haar-null in the chart at `y` whenever the reading of `Z` at `x` is null
for the `k`-dimensional Hausdorff measure, `k` the dimension at `y`. -/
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

/-- For `f` `C¹` at every point of a Lindelöf set `S` and `Z ⊆ S` Haar-null in every chart, the
reading of `f '' Z` in every chart of the target is null for the `k`-dimensional Hausdorff measure,
`k` the dimension of the source. -/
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

/-- A set each point of which, in the domain of the chart at `x₀`, has a neighbourhood meeting it
in a set Haar-null in that chart, is Haar-null in that chart. -/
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

omit [MeasurableSpace E] [BorelSpace E] in
/-- In the dimension of the manifold, every tangent space has a basis indexed by `Fin n`. -/
instance Manifold.nonempty_basis_tangentSpace [Fact (finrank ℝ E = n)] (x : M) :
    Nonempty (Basis (Fin n) ℝ (TangentSpace I x)) :=
  ⟨finBasisOfFinrankEq ℝ E Fact.out⟩

omit [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace E] [BorelSpace E] in
/-- On the chart frame `T ∘ c` of vectors `c` of the model, a density on the tangent space takes the
value on `c` of its pullback to the model by the chart transition `T`. -/
theorem Manifold.apply_tangentCoordChange_comp_eq_comap [AddCommGroup W] [Module ℝ W]
    [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    (ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)) (x z : M) (c : Fin n → E) :
    ρ z (⇑(tangentCoordChange I x z z) ∘ c) =
      (ρ z).comap (tangentCoordChange I x z z).toLinearMap c :=
  (Module.Density.comap_apply (h := ⟨finBasisOfFinrankEq ℝ E Fact.out⟩) _ _ _).symm

/-- A set covered by countably many open sets `U x`, each inside the chart domain at `x`, and
measurable in each of those charts, is the disjoint union of pieces `P x ⊆ U x`. -/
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

/-- A set covered by countably many chart domains and measurable in each of their charts is the
disjoint union of pieces, one inside each chart domain. -/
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

/-- A set inside the chart at `a`, measurable in that chart, is measurable in every chart. -/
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
/-- At a point of both chart domains, the chart density at `b` times `|det|` of the transition
from `a` to `b` is the chart density at `a`. -/
theorem Manifold.abs_det_smul_chartDensity [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)} {a b z : M}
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
  unfold Manifold.chartDensity Manifold.chartValue
  rw [(extChartAt I a).left_inv hz.1, (extChartAt I b).left_inv hz.2,
    ← Manifold.det_tangentCoordChange_conj I hz.2]
  exact ((ρ z).map_comp_continuousLinearMap _ _).symm.trans (congrArg (ρ z) key)

/-- A set inside two chart domains, measurable in the chart at `a`, has the same chart integral
at `a` and at `b` (`MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul`). -/
theorem Manifold.setIntegral_chartDensity_eq [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)} {a b : M} {A : Set M}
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
    Manifold.abs_det_smul_chartDensity I (hA hy.2)

/-- Integrability of a chart density on a set inside two chart domains, measurable in the chart
at `a`, does not depend on the chart. -/
theorem Manifold.integrableOn_chartDensity_iff [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)} {a b : M} {A : Set M}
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
    Manifold.abs_det_smul_chartDensity I (hA hy.2)

/-- A density, integrable over one chart partition of its support with
summable norms, has integrable chart density on the whole domain of every chart. -/
theorem Manifold.integrableOn_chartDensity_target [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)} {s₀ : Set M}
    {P₀ : M → Set M} (hP₀ : Manifold.IsChartPartition I s₀ P₀ {x | ρ x ≠ 0})
    (hint : ∀ x ∈ s₀, IntegrableOn (Manifold.chartDensity I ρ x)
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' P₀ x) μ)
    (hsum : Summable fun x : s₀ ↦ ∫ y in (extChartAt I (x : M)).target ∩
      (extChartAt I (x : M)).symm ⁻¹' P₀ x, ‖Manifold.chartDensity I ρ x y‖ ∂μ) (a : M) :
    IntegrableOn (Manifold.chartDensity I ρ a) (extChartAt I a).target μ := by
  have : Countable s₀ := hP₀.1.to_subtype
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
    (fun x₀ ↦ (Manifold.integrableOn_chartDensity_iff I μ (hA x₀) (hm x₀)).2
      ((hint x₀ x₀.2).mono_set (inter_subset_inter_right _ (preimage_mono inter_subset_right))))
    (hsum.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun x₀ ↦
      (Manifold.setIntegral_chartDensity_eq I μ (ρ := fun x ↦ (ρ x).normDensity) (hA x₀)
        (hm x₀)).trans_le (setIntegral_mono_set (hint x₀ x₀.2).norm
          (Filter.Eventually.of_forall fun y ↦ norm_nonneg (Manifold.chartDensity I ρ x₀ y))
          (Filter.EventuallySubset.of_subset (inter_subset_inter_right _
            (preimage_mono inter_subset_right))))))
    ((isOpen_extChartAt_source a).measurableSet_extChartAt_target_inter I a).nullMeasurableSet ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1
    (Measure.absolutelyContinuous_isAddHaarMeasure μ Measure.addHaar (hP₀.2.2.2.2 a))]
    with y hy hyd
  by_contra hne
  refine hy ⟨hyd.1.1, Classical.byContradiction fun hn ↦ hne (DFunLike.congr_fun (not_not.1 hn) _),
    fun hU ↦ hyd.2 ?_⟩
  obtain ⟨x₀, hx₀, hw⟩ := mem_iUnion₂.1 hU
  exact mem_iUnion.2 ⟨⟨x₀, hx₀⟩, hyd.1.1, hyd.1.2, hw⟩

namespace Manifold

open scoped ENNReal

/-- **Measurability in the charts and a finite measure are chart-partition integrability**: a
density is measurable in the charts with a finite measure exactly when some chart partition of its
support carries, on every basis, integrable chart readings with summable norms (the chart-partition
form of `Manifold.DensityIntegrable`). No separation or countability of `M` is asked. -/
theorem chartMeasurable_and_isFiniteMeasure_iff [MeasurableSpace M] [BorelSpace M]
    [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)} :
    (ChartMeasurable I ρ ∧ IsFiniteMeasure (densityMeasure I ρ)) ↔
      ∃ sP : Set M × (M → Set M), IsChartPartition I sP.1 sP.2 {x | ρ x ≠ 0} ∧
        ∀ b : Basis (Fin n) ℝ E,
          (∀ x ∈ sP.1, IntegrableOn (fun y ↦ ρ ((extChartAt I x).symm y)
              (⇑(tangentCoordChange I x ((extChartAt I x).symm y) ((extChartAt I x).symm y)) ∘
                ⇑b)) ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' sP.2 x) b.addHaar) ∧
          Summable fun x : sP.1 ↦ ∫ y in (extChartAt I (x : M)).target ∩
            (extChartAt I (x : M)).symm ⁻¹' sP.2 x, ‖ρ ((extChartAt I (x : M)).symm y)
              (⇑(tangentCoordChange I (x : M) ((extChartAt I (x : M)).symm y)
                ((extChartAt I (x : M)).symm y)) ∘ ⇑b)‖ ∂b.addHaar := by
  constructor
  · rintro ⟨hm, hf⟩
    obtain ⟨t, ht, hae⟩ := exists_countable_ae_mem_biUnion_source (I := I) (ρ := ρ)
    have hVo : IsOpen (⋃ x ∈ t, (extChartAt I x).source) :=
      isOpen_biUnion fun x _ ↦ isOpen_extChartAt_source x
    obtain ⟨P, hP, -⟩ := Manifold.exists_isChartPartition I ht subset_rfl fun x _ ↦
      hVo.measurableSet_extChartAt_target_inter I x
    have hN : ∀ x₀ : M, Measure.addHaar ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹'
        ({x | ρ x ≠ 0} \ ⋃ x ∈ t, (extChartAt I x).source)) = 0 := fun x₀ ↦ by
      have hS := measurableSet_extChartAt_target_inter_preimage_of_measurableSet I x₀
        hVo.measurableSet.compl
      have h1 := (densityMeasure_apply_eq_zero_iff hVo.measurableSet.compl).1 (mem_ae_iff.1 hae)
        x₀ (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n))
      rw [chartMeasure_apply x₀ _ hVo.measurableSet.compl, lintegral_eq_zero_iff'
        ((hm x₀ _).eNorm.mono_measure (Measure.restrict_mono inter_subset_left le_rfl))] at h1
      refine Measure.absolutelyContinuous_isAddHaarMeasure Measure.addHaar
        (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar
          (measure_mono_null (fun y hy ↦ ?_) (ae_iff.1 ((ae_restrict_iff' hS).1 h1)))
      exact fun h ↦ hy.2.1 (eq_zero_of_chartValue_eq_zero hy.1 _
        (eNorm_eq_zero.1 (h ⟨hy.1, hy.2.2⟩)))
    have hP' : IsChartPartition I t P {x | ρ x ≠ 0} := hP.mono I (fun x hx ↦ by
      by_cases h : x ∈ ⋃ x ∈ t, (extChartAt I x).source
      exacts [Or.inl h, Or.inr ⟨hx, h⟩]) hN
    exact ⟨(t, P), hP', fun b ↦ ⟨fun x _ ↦ (integrableOn_chartValue_target hm x b).mono_set
      inter_subset_left, summable_setIntegral_norm_chartValue hm hP' b⟩⟩
  · rintro ⟨⟨s, P⟩, hP, hint⟩
    dsimp only at hP hint
    obtain ⟨hint₀, hsum₀⟩ := hint (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n))
    refine ⟨chartMeasurable_of_basis (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n))
      fun x₀ ↦
        (Manifold.integrableOn_chartDensity_target I _ hP hint₀ hsum₀ x₀).aestronglyMeasurable,
      ⟨?_⟩⟩
    have hPm : ∀ x ∈ s, MeasurableSet (P x) := fun x hx ↦
      measurableSet_of_subset_source I (hP.2.2.1 x hx) (hP.2.1 x hx)
    have hVm : MeasurableSet (⋃ x ∈ s, P x) := MeasurableSet.biUnion hP.1 hPm
    rw [← union_compl_self (⋃ x ∈ s, P x), measure_union disjoint_compl_right hVm.compl,
      hP.densityMeasure_compl_eq_zero, add_zero, measure_biUnion hP.1 hP.2.2.2.1 hPm]
    calc ∑' x : s, densityMeasure I ρ (P x)
        = ∑' x : s, ENNReal.ofReal (∫ y in (extChartAt I (x : M)).target ∩
          (extChartAt I (x : M)).symm ⁻¹' P x, ‖chartValue I ρ x
            (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)) y‖
              ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar) :=
          tsum_congr fun x ↦ by
            rw [densityMeasure_apply_of_subset _ (hPm x x.2) (hP.2.2.1 x x.2)]
            exact (ofReal_integral_norm_eq_lintegral_eNorm (hint₀ x x.2)).symm
      _ = ENNReal.ofReal (∑' x : s, ∫ y in (extChartAt I (x : M)).target ∩
          (extChartAt I (x : M)).symm ⁻¹' P x, ‖chartValue I ρ x
            (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)) y‖
              ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
            hsum₀).symm
      _ < ∞ := ENNReal.ofReal_lt_top

/-- **Integrability of a density is chart-partition integrability**: some chart partition of its
support carries, on every basis of the model, integrable chart readings with summable norms. -/
theorem densityIntegrable_iff_exists_isChartPartition [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)} :
    Manifold.DensityIntegrable I ρ ↔
      ∃ sP : Set M × (M → Set M), IsChartPartition I sP.1 sP.2 {x | ρ x ≠ 0} ∧
        ∀ b : Basis (Fin n) ℝ E,
          (∀ x ∈ sP.1, IntegrableOn (fun y ↦ ρ ((extChartAt I x).symm y)
              (⇑(tangentCoordChange I x ((extChartAt I x).symm y) ((extChartAt I x).symm y)) ∘
                ⇑b)) ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' sP.2 x) b.addHaar) ∧
          Summable fun x : sP.1 ↦ ∫ y in (extChartAt I (x : M)).target ∩
            (extChartAt I (x : M)).symm ⁻¹' sP.2 x, ‖ρ ((extChartAt I (x : M)).symm y)
              (⇑(tangentCoordChange I (x : M) ((extChartAt I (x : M)).symm y)
                ((extChartAt I (x : M)).symm y)) ∘ ⇑b)‖ ∂b.addHaar := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  exact densityIntegrable_iff_chartMeasurable.trans (chartMeasurable_and_isFiniteMeasure_iff I)

end Manifold

/-- An integrable density integrates to any common value of its chart sums over every chart
partition of its support and every basis of the model. -/
theorem Manifold.densityIntegral_eq_of_forall [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)}
    (hi : Manifold.DensityIntegrable I ρ) {w : W}
    (hw : ∀ (s : Set M) (P : M → Set M), Manifold.IsChartPartition I s P {x | ρ x ≠ 0} →
      ∀ b : Basis (Fin n) ℝ E, w = ∑' x : s, ∫ y in (extChartAt I (x : M)).target ∩
        (extChartAt I (x : M)).symm ⁻¹' P x, ρ ((extChartAt I (x : M)).symm y)
          (⇑(tangentCoordChange I (x : M) ((extChartAt I (x : M)).symm y)
            ((extChartAt I (x : M)).symm y)) ∘ ⇑b) ∂b.addHaar) :
    Manifold.densityIntegral I ρ = w := by
  obtain ⟨⟨s, P⟩, hP, -⟩ := (Manifold.densityIntegrable_iff_exists_isChartPartition I).1 hi
  dsimp only at hP
  exact (Manifold.densityIntegral_eq_tsum_chartValue hi hP
    (finBasisOfFinrankEq ℝ E Fact.out)).trans (hw s P hP _).symm

omit [FiniteDimensional ℝ E] in
/-- A density that is not integrable integrates to `0`. -/
theorem Manifold.densityIntegral_of_not_densityIntegrable [IsManifold I 1 M]
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)}
    (h : ¬Manifold.DensityIntegrable I ρ) : Manifold.densityIntegral I ρ = 0 :=
  ite_eq_right h

omit [FiniteDimensional ℝ E] in
/-- When the model has no basis indexed by `Fin n`, every density of degree `n` integrates to
`0`. -/
theorem Manifold.densityIntegral_of_isEmpty_basis [IsManifold I 1 M]
    [IsEmpty (Basis (Fin n) ℝ E)]
    (ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)) :
    Manifold.densityIntegral I ρ = 0 := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  by_cases h : Manifold.DensityIntegrable I ρ
  · rw [Manifold.densityIntegral_eq_integral_unit h, Manifold.densityMeasure_of_isEmpty_basis,
      integral_zero_measure]
  · exact ite_eq_right h

omit [NormedSpace ℝ W] [FiniteDimensional ℝ E] in
/-- On an empty manifold every density is integrable: the empty partition. -/
theorem Manifold.densityIntegrable_of_isEmpty [Module ℝ W] [IsManifold I 1 M] [IsEmpty M]
    (ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)) :
    Manifold.DensityIntegrable I ρ := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  refine Manifold.densityIntegrable_iff_chartMeasurable.2 ⟨fun x₀ ↦ isEmptyElim x₀, ⟨?_⟩⟩
  rw [Measure.eq_zero_of_isEmpty (Manifold.densityMeasure I ρ)]
  simp

/-- On an empty manifold every density integrates to `0`. -/
theorem Manifold.densityIntegral_of_isEmpty [IsManifold I 1 M] [IsEmpty M]
    (ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)) :
    Manifold.densityIntegral I ρ = 0 := by
  obtain h | ⟨⟨b⟩⟩ := isEmpty_or_nonempty (Basis (Fin n) ℝ E)
  · exact Manifold.densityIntegral_of_isEmpty_basis I ρ
  · have : Fact (finrank ℝ E = n) := ⟨(finrank_eq_card_basis b).trans (Fintype.card_fin n)⟩
    exact Manifold.densityIntegral_eq_of_forall I (Manifold.densityIntegrable_of_isEmpty I ρ)
      fun _ _ _ _ ↦ tsum_empty.symm

omit [NormedSpace ℝ W] [FiniteDimensional ℝ E] in
/-- The zero density is integrable: the empty partition. -/
theorem Manifold.densityIntegrable_zero [Module ℝ W] [IsManifold I 1 M] :
    Manifold.DensityIntegrable I
      (0 : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)) := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  refine Manifold.densityIntegrable_iff_chartMeasurable.2 ⟨Manifold.chartMeasurable_zero, ?_⟩
  rw [Manifold.densityMeasure_zero]
  infer_instance

/-- The zero density integrates to `0`. -/
theorem Manifold.densityIntegral_zero [IsManifold I 1 M] :
    Manifold.densityIntegral I (0 : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)) =
      0 := by
  obtain h | ⟨⟨b⟩⟩ := isEmpty_or_nonempty (Basis (Fin n) ℝ E)
  · exact Manifold.densityIntegral_of_isEmpty_basis I 0
  · have : Fact (finrank ℝ E = n) := ⟨(finrank_eq_card_basis b).trans (Fintype.card_fin n)⟩
    exact Manifold.densityIntegral_eq_of_forall I (Manifold.densityIntegrable_zero I)
      fun _ _ _ _ ↦ by
        simp only [Pi.zero_apply, Module.Density.coe_zero, integral_zero, tsum_zero]

/-- Without a complete value space every density integrates to `0`: the chart integrals are
Bochner's junk value. -/
theorem Manifold.densityIntegral_of_not_completeSpace [IsManifold I 1 M]
    (hW : ¬CompleteSpace W) (ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)) :
    Manifold.densityIntegral I ρ = 0 := by
  obtain h | ⟨⟨b⟩⟩ := isEmpty_or_nonempty (Basis (Fin n) ℝ E)
  · exact Manifold.densityIntegral_of_isEmpty_basis I ρ
  by_cases hi : Manifold.DensityIntegrable I ρ
  · have : Fact (finrank ℝ E = n) := ⟨(finrank_eq_card_basis b).trans (Fintype.card_fin n)⟩
    exact Manifold.densityIntegral_eq_of_forall I hi fun _ _ _ _ ↦ by
      simp [integral_of_not_completeSpace hW]
  · exact Manifold.densityIntegral_of_not_densityIntegrable I hi

/-- **One basis is enough** for a normed space `W`: a density is integrable when, on the pieces of
some chart partition of its support, its chart densities are integrable, with summable norms. -/
theorem Manifold.densityIntegrable_iff_exists_chartDensity [IsManifold I 1 M]
    [Fact (finrank ℝ E = n)] {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)} :
    Manifold.DensityIntegrable I ρ ↔
      ∃ sP : Set M × (M → Set M), Manifold.IsChartPartition I sP.1 sP.2 {x | ρ x ≠ 0} ∧
        (∀ x ∈ sP.1, IntegrableOn (Manifold.chartDensity I ρ x)
          ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' sP.2 x)
          (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar) ∧
        Summable fun x : sP.1 ↦ ∫ y in (extChartAt I (x : M)).target ∩
          (extChartAt I (x : M)).symm ⁻¹' sP.2 x, ‖Manifold.chartDensity I ρ x y‖
            ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar := by
  refine (Manifold.densityIntegrable_iff_exists_isChartPartition I).trans
    ⟨fun ⟨sP, hP, h⟩ ↦ ⟨sP, hP, h (finBasisOfFinrankEq ℝ E Fact.out)⟩,
      fun ⟨sP, hP, h⟩ ↦ ⟨sP, hP, fun b ↦ ?_⟩⟩
  unfold Manifold.chartDensity Manifold.chartValue at h
  simp only [Manifold.apply_tangentCoordChange_comp_eq_comap I ρ] at h ⊢
  simpa only [Module.Basis.integrableOn_addHaar_iff_of_abs_det
      (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)) b,
    Module.Basis.setIntegral_norm_addHaar_eq_of_abs_det
      (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)) b] using h

/-- An integrable density has integrable chart density on the whole domain of every chart. -/
theorem Manifold.DensityIntegrable.integrableOn_chartDensity_target [IsManifold I 1 M]
    [Fact (finrank ℝ E = n)] {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)}
    (hi : Manifold.DensityIntegrable I ρ) (a : M) :
    IntegrableOn (Manifold.chartDensity I ρ a) (extChartAt I a).target
      (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  obtain ⟨hm, hf⟩ := Manifold.densityIntegrable_iff_chartMeasurable.1 hi
  exact Manifold.integrableOn_chartValue_target hm a _

/-- For an integrable density, every chart partition of the support computes
the integral. -/
theorem Manifold.densityIntegral_eq_tsum [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)}
    (hi : Manifold.DensityIntegrable I ρ) {s : Set M} {P : M → Set M}
    (hP : Manifold.IsChartPartition I s P {x | ρ x ≠ 0}) :
    Manifold.densityIntegral I ρ = ∑' x : s, ∫ y in (extChartAt I (x : M)).target ∩
      (extChartAt I (x : M)).symm ⁻¹' P x, Manifold.chartDensity I ρ x y
        ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar :=
  Manifold.densityIntegral_eq_tsum_chartValue hi hP _

omit [NormedAddCommGroup W] [NormedSpace ℝ W] in
/-- Densities agreeing off a chart-null set have almost everywhere equal chart densities on every
chart domain. -/
theorem Manifold.ae_chartDensity_eq [Zero W] [SMul ℝ W] [IsManifold I 1 M]
    [Fact (finrank ℝ E = n)] {ρ ρ' : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)}
    {N : Set M}
    (hN : ∀ x₀, Measure.addHaar ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' N) = 0)
    (h : ∀ x ∉ N, ρ x = ρ' x) (x₀ : M) :
    ∀ᵐ w ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar,
      w ∈ (extChartAt I x₀).target →
        Manifold.chartDensity I ρ x₀ w = Manifold.chartDensity I ρ' x₀ w := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (Measure.absolutelyContinuous_isAddHaarMeasure
    (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar Measure.addHaar (hN x₀))]
    with w hw hwt
  unfold Manifold.chartDensity Manifold.chartValue
  rw [h _ fun hwN ↦ hw ⟨hwt, hwN⟩]

omit [NormedSpace ℝ W] in
/-- A density agreeing with an integrable one off a set Haar-null in every chart is integrable. -/
theorem Manifold.DensityIntegrable.congr [Module ℝ W] [IsManifold I 1 M]
    {ρ ρ' : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)}
    (hi : Manifold.DensityIntegrable I ρ)
    {N : Set M}
    (hN : ∀ x₀, Measure.addHaar ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' N) = 0)
    (h : ∀ x ∉ N, ρ x = ρ' x) : Manifold.DensityIntegrable I ρ' := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  obtain ⟨hm, hf⟩ := Manifold.densityIntegrable_iff_chartMeasurable.1 hi
  refine Manifold.densityIntegrable_iff_chartMeasurable.2 ⟨hm.congr hN h, ?_⟩
  rw [← Manifold.densityMeasure_congr hN h]
  exact hf

omit [NormedSpace ℝ W] in
/-- Integrability of densities agreeing off a chart-null set is the same. -/
theorem Manifold.densityIntegrable_congr [Module ℝ W] [IsManifold I 1 M]
    {ρ ρ' : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)} {N : Set M}
    (hN : ∀ x₀, Measure.addHaar ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' N) = 0)
    (h : ∀ x ∉ N, ρ x = ρ' x) :
    Manifold.DensityIntegrable I ρ ↔ Manifold.DensityIntegrable I ρ' :=
  ⟨fun hi ↦ hi.congr I hN h, fun hi ↦ hi.congr I hN fun x hx ↦ (h x hx).symm⟩

/-- Densities agreeing off a set Haar-null in every chart have the same integral. -/
theorem Manifold.densityIntegral_congr [IsManifold I 1 M]
    {ρ ρ' : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)} {N : Set M}
    (hN : ∀ x₀, Measure.addHaar ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' N) = 0)
    (h : ∀ x ∉ N, ρ x = ρ' x) :
    Manifold.densityIntegral I ρ = Manifold.densityIntegral I ρ' := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  by_cases hi : Manifold.DensityIntegrable I ρ
  · obtain ⟨-, hf⟩ := Manifold.densityIntegrable_iff_chartMeasurable.1 hi
    rw [Manifold.densityIntegral_eq_integral_unit hi,
      Manifold.densityIntegral_eq_integral_unit (hi.congr I hN h),
      ← Manifold.densityMeasure_congr hN h]
    exact integral_congr_ae ((Manifold.ae_densityMeasure_notMem hN).mono fun x hx ↦
      congrArg Module.Density.unit (h x hx))
  · rw [Manifold.densityIntegral_of_not_densityIntegrable I hi,
      Manifold.densityIntegral_of_not_densityIntegrable I fun hi' ↦
        hi (hi'.congr I hN fun x hx ↦ (h x hx).symm)]

/-- A density is integrable iff it is integrable on the pieces of any one
chart partition of its support, with summable norms. -/
theorem Manifold.densityIntegrable_iff [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)} {s : Set M} {P : M → Set M}
    (hP : Manifold.IsChartPartition I s P {x | ρ x ≠ 0}) :
    Manifold.DensityIntegrable I ρ ↔
      (∀ x ∈ s, IntegrableOn (Manifold.chartDensity I ρ x)
        ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' P x)
        (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar) ∧
      Summable fun x : s ↦ ∫ y in (extChartAt I (x : M)).target ∩
        (extChartAt I (x : M)).symm ⁻¹' P x, ‖Manifold.chartDensity I ρ x y‖
          ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar := by
  refine ⟨fun hd ↦ ?_, fun h ↦
    (Manifold.densityIntegrable_iff_exists_chartDensity I).2 ⟨(s, P), hP, h.1, h.2⟩⟩
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  obtain ⟨hm, hf⟩ := Manifold.densityIntegrable_iff_chartMeasurable.1 hd
  exact ⟨fun x _ ↦ (hd.integrableOn_chartDensity_target I x).mono_set inter_subset_left,
    Manifold.summable_setIntegral_norm_chartValue hm hP _⟩

/-- **Integrability does not depend on the basis**: a density is integrable exactly when, on the
pieces of any one chart partition of its support, its values on the chart frames of any basis `b`
of the model are integrable against `b.addHaar`, with summable norms. -/
theorem Manifold.densityIntegrable_iff_of_basis [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)} {s : Set M} {P : M → Set M}
    (hP : Manifold.IsChartPartition I s P {x | ρ x ≠ 0}) (b : Basis (Fin n) ℝ E) :
    Manifold.DensityIntegrable I ρ ↔
      (∀ x ∈ s, IntegrableOn (fun y ↦ ρ ((extChartAt I x).symm y)
          (⇑(tangentCoordChange I x ((extChartAt I x).symm y) ((extChartAt I x).symm y)) ∘ ⇑b))
        ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' P x) b.addHaar) ∧
      Summable fun x : s ↦ ∫ y in (extChartAt I (x : M)).target ∩
        (extChartAt I (x : M)).symm ⁻¹' P x, ‖ρ ((extChartAt I (x : M)).symm y)
          (⇑(tangentCoordChange I (x : M) ((extChartAt I (x : M)).symm y)
            ((extChartAt I (x : M)).symm y)) ∘ ⇑b)‖ ∂b.addHaar := by
  rw [Manifold.densityIntegrable_iff I hP]
  unfold Manifold.chartDensity Manifold.chartValue
  simp only [Manifold.apply_tangentCoordChange_comp_eq_comap I ρ]
  simp only [Module.Basis.integrableOn_addHaar_iff_of_abs_det
      (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)) b,
    Module.Basis.setIntegral_norm_addHaar_eq_of_abs_det
      (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)) b]

/-- **The integral depends on no choice**: every chart partition of the support of an integrable
density and every basis `b` of the model compute its integral, as the sum of the chart integrals
of its values on the chart frames of `b` against `b.addHaar`. -/
theorem Manifold.densityIntegral_eq_tsum_of_basis [IsManifold I 1 M]
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)}
    (hi : Manifold.DensityIntegrable I ρ) {s : Set M} {P : M → Set M}
    (hP : Manifold.IsChartPartition I s P {x | ρ x ≠ 0}) (b : Basis (Fin n) ℝ E) :
    Manifold.densityIntegral I ρ = ∑' x : s, ∫ y in (extChartAt I (x : M)).target ∩
      (extChartAt I (x : M)).symm ⁻¹' P x, ρ ((extChartAt I (x : M)).symm y)
        (⇑(tangentCoordChange I (x : M) ((extChartAt I (x : M)).symm y)
          ((extChartAt I (x : M)).symm y)) ∘ ⇑b) ∂b.addHaar :=
  Manifold.densityIntegral_eq_tsum_chartValue hi hP b

omit [FiniteDimensional ℝ E] in
/-- The sum of two integrable densities is integrable, with the sum of the
integrals: Mathlib's `MeasureTheory.integral_add` against the measure of `‖ρ₁‖ + ‖ρ₂‖`. -/
theorem Manifold.densityIntegrable_add_and_densityIntegral_add [IsManifold I 1 M]
    {ρ₁ ρ₂ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)}
    (h₁ : Manifold.DensityIntegrable I ρ₁) (h₂ : Manifold.DensityIntegrable I ρ₂) :
    Manifold.DensityIntegrable I (ρ₁ + ρ₂) ∧
      Manifold.densityIntegral I (ρ₁ + ρ₂) =
        Manifold.densityIntegral I ρ₁ + Manifold.densityIntegral I ρ₂ := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  obtain ⟨hm₁, hf₁⟩ := Manifold.densityIntegrable_iff_chartMeasurable.1 h₁
  obtain ⟨hm₂, hf₂⟩ := Manifold.densityIntegrable_iff_chartMeasurable.1 h₂
  obtain ⟨σ, hσ⟩ : ∃ σ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) ℝ (Fin n),
      σ = (fun x ↦ (ρ₁ x).normDensity) + fun x ↦ (ρ₂ x).normDensity := ⟨_, rfl⟩
  have hσb : ∀ x b, σ x b = ‖ρ₁ x b‖ + ‖ρ₂ x b‖ := fun x b ↦ by rw [hσ]; rfl
  have hσm : Manifold.ChartMeasurable I σ := hσ ▸ fun x₀ b ↦ (hm₁ x₀ b).norm.add (hm₂ x₀ b).norm
  have : IsFiniteMeasure (Manifold.densityMeasure I σ) := isFiniteMeasure_of_le _ (hσ ▸
    (Manifold.densityMeasure_add_le hm₁.normDensity).trans_eq (by
      rw [Manifold.densityMeasure_normDensity, Manifold.densityMeasure_normDensity]))
  have hσ₀ : ∀ x b, 0 ≤ σ x b := fun x b ↦ hσb x b ▸ add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hz : ∀ x, σ x = 0 → ∀ b, ρ₁ x b = 0 ∧ ρ₂ x b = 0 := fun x hx b ↦ by
    have h := hσb x b
    rw [hx, Module.Density.zero_apply, eq_comm,
      add_eq_zero_iff_of_nonneg (norm_nonneg _) (norm_nonneg _)] at h
    exact ⟨norm_eq_zero.1 h.1, norm_eq_zero.1 h.2⟩
  obtain ⟨f₁, -, -, he₁⟩ := Manifold.exists_eq_smulRight hσm hm₁ fun x hx ↦
    Module.Density.ext fun b ↦ (hz x hx b).1
  obtain ⟨f₂, -, -, he₂⟩ := Manifold.exists_eq_smulRight hσm hm₂ fun x hx ↦
    Module.Density.ext fun b ↦ (hz x hx b).2
  have hi₁ := (Manifold.densityIntegrable_smulRight_iff_of_isFiniteMeasure hσm).1 (he₁ ▸ h₁)
  have hi₂ := (Manifold.densityIntegrable_smulRight_iff_of_isFiniteMeasure hσm).1 (he₂ ▸ h₂)
  have hadd : ρ₁ + ρ₂ = fun x ↦ (σ x).smulRight ((f₁ + f₂) x) := by
    rw [he₁, he₂]
    exact funext fun x ↦ (Module.Density.smulRight_add _ _ _).symm
  refine ⟨hadd ▸ (Manifold.densityIntegrable_smulRight_iff_of_isFiniteMeasure hσm).2
    (hi₁.add hi₂), ?_⟩
  rw [hadd, Manifold.densityIntegral_smulRight_of_isFiniteMeasure hσ₀ hσm, he₁, he₂,
    Manifold.densityIntegral_smulRight_of_isFiniteMeasure hσ₀ hσm,
    Manifold.densityIntegral_smulRight_of_isFiniteMeasure hσ₀ hσm]
  exact integral_add hi₁ hi₂

/-- A finite sum of integrable densities is integrable, with the sum of the
integrals. -/
theorem Manifold.densityIntegrable_finset_sum_and_densityIntegral_finset_sum [IsManifold I 1 M]
    [Fact (finrank ℝ E = n)] {ι : Type*} (s : Finset ι)
    {ρ : ι → Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)}
    (hi : ∀ i ∈ s, Manifold.DensityIntegrable I (ρ i)) :
    Manifold.DensityIntegrable I (fun x ↦ ∑ i ∈ s, ρ i x) ∧
      Manifold.densityIntegral I (fun x ↦ ∑ i ∈ s, ρ i x) =
        ∑ i ∈ s, Manifold.densityIntegral I (ρ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨Manifold.densityIntegrable_zero I, Manifold.densityIntegral_zero I⟩
  | insert a s ha ih =>
    obtain ⟨h₁, h₂⟩ := ih fun i hi' ↦ hi i (Finset.mem_insert_of_mem hi')
    obtain ⟨h₃, h₄⟩ := Manifold.densityIntegrable_add_and_densityIntegral_add I
      (hi a (Finset.mem_insert_self a s)) h₁
    simp only [Finset.sum_insert ha]
    exact ⟨h₃, h₄.trans (congrArg _ h₂)⟩

/-- A density supported in one chart integrates as its chart density there.
No integrability is assumed: off it both sides vanish. -/
theorem Manifold.densityIntegral_eq_setIntegral [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)} {x₀ : M}
    (hs : {x | ρ x ≠ 0} ⊆ (extChartAt I x₀).source) :
    Manifold.densityIntegral I ρ = ∫ y in (extChartAt I x₀).target, Manifold.chartDensity I ρ x₀ y
      ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar := by
  by_cases hi : IntegrableOn (Manifold.chartDensity I ρ x₀) (extChartAt I x₀).target
    (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar
  swap
  · rw [integral_undef hi, Manifold.densityIntegral_of_not_densityIntegrable I fun hd ↦
      hi (hd.integrableOn_chartDensity_target I x₀)]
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
  rw [Manifold.densityIntegral_eq_tsum I
    ((Manifold.densityIntegrable_iff_exists_chartDensity I).2
      ⟨({x₀}, fun _ ↦ (extChartAt I x₀).source), hP, by rintro x rfl; rwa [ht],
        Summable.of_finite⟩) hP, tsum_singleton x₀
      fun x ↦ ∫ y in (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (extChartAt I x₀).source,
        Manifold.chartDensity I ρ x y
          ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar, ht]

/-- On the model space a density is integrable exactly when its value on any basis `b` is
integrable against `b.addHaar`. -/
theorem Manifold.densityIntegrable_modelSpace [Fact (finrank ℝ E = n)]
    {ρ : Π x : E, Module.AbsDensity ℝ (TangentSpace 𝓘(ℝ, E) x) W (Fin n)} (b : Basis (Fin n) ℝ E) :
    Manifold.DensityIntegrable 𝓘(ℝ, E) ρ ↔ Integrable (fun x ↦ ρ x b) b.addHaar := by
  have hP : Manifold.IsChartPartition 𝓘(ℝ, E) {(0 : E)} (fun _ ↦ univ) {x | ρ x ≠ 0} :=
    ⟨countable_singleton _, fun x _ ↦ by simp, fun x _ ↦ by simp, pairwiseDisjoint_singleton _ _,
      fun x ↦ by simp⟩
  rw [Manifold.densityIntegrable_iff_of_basis _ hP b, and_iff_left Summable.of_finite]
  simp only [forall_mem_singleton, extChartAt_model_space_eq_id, PartialEquiv.refl_target,
    preimage_univ, inter_univ, integrableOn_univ]
  simp [chartAt_self_eq]
  rfl

/-- On the model space a density integrates as its value on the model basis
against the Haar measure of that basis. -/
theorem Manifold.densityIntegral_modelSpace [Fact (finrank ℝ E = n)]
    {ρ : Π x : E, Module.AbsDensity ℝ (TangentSpace 𝓘(ℝ, E) x) W (Fin n)} :
    Manifold.densityIntegral 𝓘(ℝ, E) ρ = ∫ x, ρ x (finBasisOfFinrankEq ℝ E Fact.out)
      ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar := by
  rw [Manifold.densityIntegral_eq_setIntegral 𝓘(ℝ, E) (x₀ := (0 : E))
    (by rw [extChartAt_model_space_eq_id]; exact subset_univ _)]
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_target, Measure.restrict_univ]
  unfold Manifold.chartDensity Manifold.chartValue
  simp [chartAt_self_eq]
  rfl

/-- On the model space a density integrates as its value on any basis `b` against `b.addHaar`. -/
theorem Manifold.densityIntegral_modelSpace_of_basis [Fact (finrank ℝ E = n)]
    {ρ : Π x : E, Module.AbsDensity ℝ (TangentSpace 𝓘(ℝ, E) x) W (Fin n)} (b : Basis (Fin n) ℝ E) :
    Manifold.densityIntegral 𝓘(ℝ, E) ρ = ∫ x, ρ x b ∂b.addHaar := by
  rw [Manifold.densityIntegral_modelSpace]
  have h := (Module.Basis.setIntegral_addHaar_eq_of_abs_det (ρ := ρ)
    (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)) b univ).symm
  rw [setIntegral_univ, setIntegral_univ] at h
  convert h using 0

/-- `Manifold.densityIntegral_modelSpace_of_basis` for a density written on the vector space `E`
itself, `ρ x : Module.AbsDensity ℝ E W (Fin n)`, with no tangent space in its type. -/
theorem Manifold.densityIntegral_eq_integral_of_basis [Fact (finrank ℝ E = n)]
    (ρ : E → Module.AbsDensity ℝ E W (Fin n)) (b : Basis (Fin n) ℝ E) :
    Manifold.densityIntegral 𝓘(ℝ, E) (fun x ↦ ρ x) = ∫ x, ρ x b ∂b.addHaar :=
  Manifold.densityIntegral_modelSpace_of_basis b

open Filter in
open scoped Topology in
/-- **Dominated convergence theorem** for the density integral: integrable densities, bounded
everywhere by a fixed multiple of one integrable density and converging off a chart-null set,
have an integrable limit whose integral is the limit of their integrals. Mathlib's
`MeasureTheory.tendsto_integral_of_dominated_convergence` against the measure of `‖ρ₀‖`. -/
theorem Manifold.densityIntegrable_and_tendsto_densityIntegral [IsManifold I 1 M]
    {ρ : ℕ → Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)}
    {ρ' ρ₀ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)}
    (hi : ∀ m, Manifold.DensityIntegrable I (ρ m)) (hρ₀ : Manifold.DensityIntegrable I ρ₀)
    {C : ℝ} (hdom : ∀ m x b, ‖ρ m x b‖ ≤ C * ‖ρ₀ x b‖) {N : Set M}
    (hN : ∀ x₀, Measure.addHaar ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' N) = 0)
    (hlim : ∀ x ∉ N, ∀ b, Tendsto (fun m ↦ ρ m x b) atTop (𝓝 (ρ' x b))) :
    Manifold.DensityIntegrable I ρ' ∧
      Tendsto (fun m ↦ Manifold.densityIntegral I (ρ m)) atTop
        (𝓝 (Manifold.densityIntegral I ρ')) := by
  classical
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  obtain ⟨hm₀, hf₀⟩ := Manifold.densityIntegrable_iff_chartMeasurable.1 hρ₀
  obtain ⟨σ, hσ⟩ : ∃ σ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) ℝ (Fin n),
      σ = fun x ↦ (ρ₀ x).normDensity := ⟨_, rfl⟩
  have hσb : ∀ x b, σ x b = ‖ρ₀ x b‖ := fun x b ↦ by rw [hσ]; rfl
  have hσm : Manifold.ChartMeasurable I σ := hσ ▸ hm₀.normDensity
  have : IsFiniteMeasure (Manifold.densityMeasure I σ) := by
    rwa [hσ, Manifold.densityMeasure_normDensity]
  have hσ₀ : ∀ x b, 0 ≤ σ x b := fun x b ↦ hσb x b ▸ norm_nonneg _
  obtain ⟨ρ'', hρ''⟩ : ∃ ρ'' : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n),
      ρ'' = fun x ↦ if x ∈ N then 0 else ρ' x := ⟨_, rfl⟩
  have hρ'N : ∀ x ∉ N, ρ'' x = ρ' x := fun x hx ↦ by
    rw [hρ'']
    exact ite_eq_right hx
  have hlim'' : ∀ x b, x ∉ N → Tendsto (fun m ↦ ρ m x b) atTop (𝓝 (ρ'' x b)) :=
    fun x b hx ↦ hρ'N x hx ▸ hlim x hx b
  have hz : ∀ m x, σ x = 0 → ρ m x = 0 := fun m x hx ↦ Module.Density.ext fun b ↦
    norm_le_zero_iff.1 ((hdom m x b).trans (by rw [← hσb, hx, Module.Density.zero_apply, mul_zero]))
  have hm'' : Manifold.ChartMeasurable I ρ'' := fun x₀ b ↦
    aestronglyMeasurable_of_tendsto_ae atTop (fun m ↦
      (Manifold.densityIntegrable_iff_chartMeasurable.1 (hi m)).1 x₀ b)
      ((ae_restrict_iff' (Manifold.measurableSet_extChartAt_target I x₀)).2
        ((measure_eq_zero_iff_ae_notMem.1 (Measure.absolutelyContinuous_isAddHaarMeasure
          b.addHaar Measure.addHaar (hN x₀))).mono fun _ hy hyT ↦
            hlim'' _ _ fun h ↦ hy ⟨hyT, h⟩))
  have hz'' : ∀ x, σ x = 0 → ρ'' x = 0 := fun x hx ↦ by
    by_cases hxN : x ∈ N
    · rw [hρ'']
      exact ite_eq_left hxN
    · exact Module.Density.ext fun b ↦ tendsto_nhds_unique (hlim'' x b hxN)
        (tendsto_const_nhds.congr fun m ↦ by rw [hz m x hx])
  choose F hFm hF0 hF using fun m ↦ Manifold.exists_eq_smulRight hσm
    (Manifold.densityIntegrable_iff_chartMeasurable.1 (hi m)).1 (hz m)
  obtain ⟨F', hF'm, hF'0, hF'⟩ := Manifold.exists_eq_smulRight hσm hm'' hz''
  have hinv : ∀ (G : M → W) (ρ₁ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)),
      ρ₁ = (fun x ↦ (σ x).smulRight (G x)) → ∀ x b, σ x b ≠ 0 → G x = (σ x b)⁻¹ • ρ₁ x b :=
    fun G ρ₁ h x b hb ↦ by rw [h, Module.Density.smulRight_apply, inv_smul_smul₀ hb]
  have hbound : ∀ m x, ‖F m x‖ ≤ max C 0 := fun m x ↦ by
    by_cases hx : σ x = 0
    · rw [hF0 m x hx, norm_zero]
      exact le_max_right _ _
    obtain ⟨b, hb⟩ := Module.Density.exists_apply_ne_zero hx
    have hpos : 0 < σ x b := (hσ₀ x b).lt_of_ne' hb
    have h := hdom m x b
    rw [← hσb, congrArg (fun r : Module.AbsDensity ℝ _ _ _ ↦ r b) (congrFun (hF m) x),
      Module.Density.smulRight_apply, norm_smul, Real.norm_of_nonneg hpos.le, mul_comm] at h
    exact (le_of_mul_le_mul_right h hpos).trans (le_max_left _ _)
  have hlimF : ∀ x ∉ N, Tendsto (fun m ↦ F m x) atTop (𝓝 (F' x)) :=
    fun x hxN ↦ by
      by_cases hx : σ x = 0
      · simp only [hF0 _ x hx, hF'0 x hx]
        exact tendsto_const_nhds
      obtain ⟨b, hb⟩ := Module.Density.exists_apply_ne_zero hx
      simpa only [hinv _ _ (hF _) x b hb, hinv _ _ hF' x b hb] using
        (hlim'' x b hxN).const_smul (σ x b)⁻¹
  have hF'i : Integrable F' (Manifold.densityMeasure I σ) := Integrable.of_bound hF'm (max C 0)
    ((Manifold.ae_densityMeasure_notMem hN).mono fun x hx ↦
      le_of_tendsto' (hlimF x hx).norm fun m ↦ hbound m x)
  have hd'' : Manifold.DensityIntegrable I ρ'' :=
    hF' ▸ (Manifold.densityIntegrable_smulRight_iff hσm hF'm).2 hF'i
  refine ⟨hd''.congr I hN hρ'N, ?_⟩
  rw [← Manifold.densityIntegral_congr I hN hρ'N, hF',
    Manifold.densityIntegral_smulRight hσ₀ hσm hF'm]
  refine (tendsto_integral_of_dominated_convergence (fun _ ↦ max C 0) hFm (integrable_const _)
    (fun m ↦ ae_of_all _ (hbound m)) ((Manifold.ae_densityMeasure_notMem hN).mono hlimF)).congr
      fun m ↦ ?_
  rw [hF m, Manifold.densityIntegral_smulRight hσ₀ hσm (hFm m)]
section Naturality

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H')
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] in
/-- The chart reading of a density field pulled back along a field `D` of linear maps of the
tangent spaces. -/
theorem Manifold.chartDensity_comap [IsManifold I 1 M] [Fact (finrank ℝ E = n)] {f : M → N}
    (D : Π x : M, TangentSpace I x →L[ℝ] TangentSpace J (f x))
    (ρ : Π y : N, Module.AbsDensity ℝ (TangentSpace J y) W (Fin n)) (x₀ : M) (z : E) :
    Manifold.chartDensity I
        (fun x ↦ (ρ (f x)).comap (D x).toLinearMap) x₀ z =
      ρ (f ((extChartAt I x₀).symm z))
        (⇑(D ((extChartAt I x₀).symm z)) ∘ ⇑(tangentCoordChange I x₀
          ((extChartAt I x₀).symm z) ((extChartAt I x₀).symm z)) ∘
          ⇑(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n))) := by
  unfold Manifold.chartDensity Manifold.chartValue
  rw [Module.Density.comap_apply]
  rfl

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] in
/-- The chart reading of the norm of a pulled-back density field is the norm of its chart
reading. -/
theorem Manifold.chartDensity_comap_normDensity [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    {f : M → N} (D : Π x : M, TangentSpace I x →L[ℝ] TangentSpace J (f x))
    (ρ : Π y : N, Module.AbsDensity ℝ (TangentSpace J y) W (Fin n)) (x₀ : M) (z : E) :
    Manifold.chartDensity I (fun x ↦ ((ρ (f x)).normDensity).comap
        (D x).toLinearMap) x₀ z =
      ‖Manifold.chartDensity I
        (fun x ↦ (ρ (f x)).comap (D x).toLinearMap) x₀ z‖ := by
  rw [Manifold.chartDensity_comap I J D (fun y ↦ (ρ y).normDensity),
    Manifold.chartDensity_comap I J D ρ]
  rfl

omit [FiniteDimensional ℝ E'] in
/-- For `f` continuous and injective on `A`, a reading of `A` measurable in the chart at `x` makes
the reading of `f '' A` measurable in the chart at `y` (Lusin–Souslin). -/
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
/-- For `P` inside the chart at `y` and the `f`-preimage of the chart at `x`, measurable in the
chart at `y`, with `f` continuous on `P`, and `B` measurable in the chart at `x`, the reading of
`P ∩ f ⁻¹' B` at `y` is measurable. -/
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

/-- Between manifolds of the same dimension, for `f` differentiable on `A`, a reading of `A`
Haar-null in the chart at `x` makes the reading of `f '' A` Haar-null in the chart at `y`. -/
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

/-- A set inside the chart at `a`, Haar-null in that chart, is Haar-null in every chart. -/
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

/-- A chart-null set meets a Lindelöf set inside a set that is measurable and Haar-null in every
chart. -/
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
/-- For `p` in the chart at `y` and a linear map `K` from the model `E` into the tangent space at
`p`, the density on the frame `K ∘ e` is the chart density at `y` times `|det|` of `K` read in the
chart and carried back by `T`, a linear equivalence taking the model basis of `E` to that of
`E'`. -/
theorem Manifold.abs_det_smul_chartDensity_eq [IsManifold J 1 N] [Fact (finrank ℝ E = n)]
    [Fact (finrank ℝ E' = n)] {ρ : Π y : N, Module.AbsDensity ℝ (TangentSpace J y) W (Fin n)}
    (T : E ≃L[ℝ] E')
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
  unfold Manifold.chartDensity Manifold.chartValue
  rw [(extChartAt J y).left_inv hp]
  exact (congrArg (fun r : ℝ ↦ |r| • ρ p _) ((Manifold.det_tangentCoordChange_conj J hp _).trans
    (LinearMap.det_conj _ T.toLinearEquiv))).symm.trans
      (((ρ p).map_comp_continuousLinearMap _ _).symm.trans (congrArg (ρ p) key))

/-- Change of variables for a density along a map differentiable only within `A`: for `f`
injective on `A`, whose reading between the chart at `x` and the chart at `y` has derivative
within the reading of `A` given by `D`, the chart integral of a density over `f '' A` is the chart
integral over `A` of its pullback along `D`. -/
theorem Manifold.setIntegral_chartDensity_comp_of_hasFDerivWithinAt [IsManifold I 1 M]
    [IsManifold J 1 N]
    [Fact (finrank ℝ E = n)] [Fact (finrank ℝ E' = n)]
    {ρ : Π y : N, Module.AbsDensity ℝ (TangentSpace J y) W (Fin n)} {f : M → N}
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
        Manifold.chartDensity I (fun x ↦ (ρ (f x)).comap (D x).toLinearMap) x z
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
  rw [Manifold.chartDensity_comap I J D]
  exact Manifold.abs_det_smul_chartDensity_eq J T hT (hA hz.2).2
    ((D ((extChartAt I x).symm z)).comp
      (tangentCoordChange I x ((extChartAt I x).symm z) ((extChartAt I x).symm z)))

/-- Integrability across a map with a derivative field: under the hypotheses of
`Manifold.setIntegral_chartDensity_comp_of_hasFDerivWithinAt`, a density is integrable on the
chart reading of `f '' A` iff its pullback along `D` is integrable on the chart reading of `A`. -/
theorem Manifold.integrableOn_chartDensity_comp_iff_of_hasFDerivWithinAt [IsManifold I 1 M]
    [IsManifold J 1 N]
    [Fact (finrank ℝ E = n)] [Fact (finrank ℝ E' = n)]
    {ρ : Π y : N, Module.AbsDensity ℝ (TangentSpace J y) W (Fin n)} {f : M → N}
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
      IntegrableOn (Manifold.chartDensity I (fun x ↦ (ρ (f x)).comap (D x).toLinearMap) x)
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
  rw [Manifold.chartDensity_comap I J D]
  exact Manifold.abs_det_smul_chartDensity_eq J T hT (hA hz.2).2
    ((D ((extChartAt I x).symm z)).comp
      (tangentCoordChange I x ((extChartAt I x).symm z) ((extChartAt I x).symm z)))

/-- Change of variables for a density: for `f` differentiable and injective on `A`, with `A`
inside the chart at `x` and the `f`-preimage of the chart at `y` and measurable in the chart at
`x`, the chart integral of a density over `f '' A` is the chart integral of its pullback over
`A`. -/
theorem Manifold.setIntegral_chartDensity_comp [IsManifold I 1 M] [IsManifold J 1 N]
    [Fact (finrank ℝ E = n)] [Fact (finrank ℝ E' = n)]
    {ρ : Π y : N, Module.AbsDensity ℝ (TangentSpace J y) W (Fin n)} {f : M → N} {x : M} {y : N}
    {A : Set M} (hA : A ⊆ (extChartAt I x).source ∩ f ⁻¹' (extChartAt J y).source)
    (hm : MeasurableSet ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' A))
    (hf : ∀ a ∈ A, MDifferentiableAt I J f a) (hinj : InjOn f A) :
    ∫ v in (extChartAt J y).target ∩ (extChartAt J y).symm ⁻¹' (f '' A),
        Manifold.chartDensity J ρ y v
          ∂(finBasisOfFinrankEq ℝ E' (Fact.out : finrank ℝ E' = n)).addHaar =
      ∫ z in (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' A,
        Manifold.chartDensity I (fun x ↦ (ρ (f x)).comap (mfderiv I J f x).toLinearMap) x z
          ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar :=
  Manifold.setIntegral_chartDensity_comp_of_hasFDerivWithinAt I J (mfderiv I J f) hA hm
    (fun _ hz ↦ (Manifold.hasFDerivWithinAt_extChartAt_comp_comp_symm I J hz.1 (hf _ hz.2)
      (hA hz.2).2).mono (inter_subset_left.trans (extChartAt_target_subset_range x))) hinj

/-- Integrability across a map: under the hypotheses of `Manifold.setIntegral_chartDensity_comp`,
a density is integrable on the chart reading of `f '' A` iff its pullback is integrable on the
chart reading of `A`. -/
theorem Manifold.integrableOn_chartDensity_comp_iff [IsManifold I 1 M] [IsManifold J 1 N]
    [Fact (finrank ℝ E = n)] [Fact (finrank ℝ E' = n)]
    {ρ : Π y : N, Module.AbsDensity ℝ (TangentSpace J y) W (Fin n)} {f : M → N} {x : M} {y : N}
    {A : Set M} (hA : A ⊆ (extChartAt I x).source ∩ f ⁻¹' (extChartAt J y).source)
    (hm : MeasurableSet ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' A))
    (hf : ∀ a ∈ A, MDifferentiableAt I J f a) (hinj : InjOn f A) :
    IntegrableOn (Manifold.chartDensity J ρ y)
        ((extChartAt J y).target ∩ (extChartAt J y).symm ⁻¹' (f '' A))
        (finBasisOfFinrankEq ℝ E' (Fact.out : finrank ℝ E' = n)).addHaar ↔
      IntegrableOn
        (Manifold.chartDensity I (fun x ↦ (ρ (f x)).comap (mfderiv I J f x).toLinearMap) x)
        ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' A)
        (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar :=
  Manifold.integrableOn_chartDensity_comp_iff_of_hasFDerivWithinAt I J (mfderiv I J f) hA hm
    (fun _ hz ↦ (Manifold.hasFDerivWithinAt_extChartAt_comp_comp_symm I J hz.1 (hf _ hz.2)
      (hA hz.2).2).mono (inter_subset_left.trans (extChartAt_target_subset_range x))) hinj

/-- If the support of `ρ` on `M` is cut by a chart partition into pieces `⋃ y, Q x y`, the support
of `σ` on `N` into pieces `⋃ x, R x y`, and each `Q x y` has the chart integral, the chart integral
of the norm, and (given that of `R x y`) the integrability of `R x y`, then `σ` integrable makes
`ρ` integrable with the same integral. -/
theorem Manifold.densityIntegrable_and_densityIntegral_eq_of_matched [IsManifold I 1 M]
    [IsManifold J 1 N] [Fact (finrank ℝ E = n)] [Fact (finrank ℝ E' = n)]
    {ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)}
    {σ : Π y : N, Module.AbsDensity ℝ (TangentSpace J y) W (Fin n)}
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
  obtain ⟨hRi, hRs⟩ := (Manifold.densityIntegrable_iff J hR).1 hσi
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
    (Manifold.densityIntegrable_iff_exists_chartDensity I).2
      ⟨(s, fun x ↦ ⋃ y : t, Q x y), hQ, fun x hx ↦ hQi ⟨x, hx⟩,
        hGQ.prod.congr fun x ↦ (hMn x).tsum_eq⟩
  refine ⟨hρi, ?_⟩
  rw [Manifold.densityIntegral_eq_tsum I hρi hQ, Manifold.densityIntegral_eq_tsum J hσi hR]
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

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The oriented density of a top form reads `(o x).frameSign b • σ x b` on every frame, in the
degree of the dimension. -/
@[simp]
theorem DifferentialForm.orientedDensity_apply (o : M → Orientation ℝ E (Fin n))
    (σ : Π x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] Bundle.Trivial M W x) (x : M)
    [h : Nonempty (Basis (Fin n) ℝ (TangentSpace I x))] (b : Fin n → TangentSpace I x) :
    DifferentialForm.orientedDensity I o σ x b = (o x).frameSign b • σ x b :=
  Module.Density.ofOrientation_apply (h := h) (o x) _ b

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The oriented density of a top form is the density of the form against the orientation. -/
theorem DifferentialForm.orientedDensity_eq_ofOrientation (o : M → Orientation ℝ E (Fin n))
    (σ : Π x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] Bundle.Trivial M W x) (x : M) :
    DifferentialForm.orientedDensity I o σ x =
      Module.Density.ofOrientation (o x) (σ x).toAlternatingMap :=
  rfl

omit [MeasurableSpace E] [BorelSpace E] in
/-- The fibrewise density of an odd top form can be evaluated using any pointwise
orientation. The density itself needs no orientation field. -/
theorem DifferentialForm.ofTwisted_eq_orientedDensity [Fact (finrank ℝ E = n)]
    {η : Π x : M, Orientation ℝ E (Fin n) → TangentSpace I x [⋀^Fin n]→L[ℝ] Bundle.Trivial M W x}
    (hη : ∀ x o, η x (-o) = -η x o) (o : M → Orientation ℝ E (Fin n)) :
    (fun x : M ↦ Module.Density.ofTwisted (V := TangentSpace I x) (W := W)
      (fun ξ ↦ (η x ξ).toAlternatingMap)) =
        DifferentialForm.orientedDensity I o (fun x ↦ η x (o x)) :=
  funext fun x ↦ Module.Density.ofTwisted_eq (V := E) (W := W)
    (fun ξ ↦ (η x ξ).toAlternatingMap)
    (fun ξ ↦ congrArg ContinuousAlternatingMap.toAlternatingMap (hη x ξ)) (o x)

omit [MeasurableSpace E] [BorelSpace E] in
/-- A twisted top form has one density (Bourbaki, *Variétés* 10.3.3, 10.4.3): for `η` odd in the
orientation, `orientedDensity o (η · (o ·))` does not depend on the orientation field `o`, which
need not be continuous. -/
theorem DifferentialForm.orientedDensity_eq_of_odd [Fact (finrank ℝ E = n)]
    {η : Π x : M, Orientation ℝ E (Fin n) → TangentSpace I x [⋀^Fin n]→L[ℝ] Bundle.Trivial M W x}
    (hη : ∀ x o, η x (-o) = -η x o) (o o' : M → Orientation ℝ E (Fin n)) :
    DifferentialForm.orientedDensity I o (fun x ↦ η x (o x)) =
      DifferentialForm.orientedDensity I o' (fun x ↦ η x (o' x)) :=
  (DifferentialForm.ofTwisted_eq_orientedDensity I hη o).symm.trans
    (DifferentialForm.ofTwisted_eq_orientedDensity I hη o')

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
open Classical in
/-- The *module* `|σ|` of a top form (Bourbaki, *Variétés* 10.1.6): the density `b ↦ ‖σ x b‖` at
every point when the degree is the dimension (`DifferentialForm.absDensity_apply`), `0`
otherwise, with no orientation. It is the norm of the oriented density of `σ` against every
orientation field (`DifferentialForm.normDensity_orientedDensity`). -/
def DifferentialForm.absDensity
    (σ : Π x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] Bundle.Trivial M W x) :
    Π x : M, Module.AbsDensity ℝ (TangentSpace I x) ℝ (Fin n) := fun x ↦
  if h : Nonempty (Basis (Fin n) ℝ (TangentSpace I x)) then
    (Module.Density.ofOrientation h.some.orientation (σ x).toAlternatingMap).normDensity
  else 0

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp]
theorem DifferentialForm.absDensity_apply
    (σ : Π x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] Bundle.Trivial M W x) (x : M)
    [h : Nonempty (Basis (Fin n) ℝ (TangentSpace I x))] (b : Fin n → TangentSpace I x) :
    DifferentialForm.absDensity I σ x b = ‖σ x b‖ := by
  rw [DifferentialForm.absDensity, dite_eq_left h]
  exact Module.Density.normDensity_ofOrientation_apply _ _ b

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Evaluate an oriented density on a frame written in the model space. -/
@[simp]
theorem DifferentialForm.orientedDensity_apply_model (o : M → Orientation ℝ E (Fin n))
    (σ : Π x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] Bundle.Trivial M W x) (x : M)
    [h : Nonempty (Basis (Fin n) ℝ E)] (b : Fin n → E) :
    DifferentialForm.orientedDensity I o σ x b = (o x).frameSign b • σ x b :=
  DifferentialForm.orientedDensity_apply I o σ x (h := h) b

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Evaluate the absolute density on a frame written in the model space. -/
@[simp]
theorem DifferentialForm.absDensity_apply_model
    (σ : Π x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] Bundle.Trivial M W x) (x : M)
    [h : Nonempty (Basis (Fin n) ℝ E)] (b : Fin n → E) :
    DifferentialForm.absDensity I σ x b = ‖σ x b‖ :=
  DifferentialForm.absDensity_apply I σ x (h := h) b

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The norm of the oriented density of a top form is its module `|σ|`, against every orientation
field. -/
theorem DifferentialForm.normDensity_orientedDensity
    (o : M → Orientation ℝ E (Fin n))
    (σ : Π x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] Bundle.Trivial M W x) (x : M) :
    (DifferentialForm.orientedDensity I o σ x).normDensity = DifferentialForm.absDensity I σ x := by
  rcases isEmpty_or_nonempty (Basis (Fin n) ℝ (TangentSpace I x)) with h | h
  · exact Subsingleton.elim _ _
  · rw [DifferentialForm.absDensity, dite_eq_left h]
    exact Module.Density.normDensity_ofOrientation (o x) _ _

/-- On a set where `g` is `C¹` with injective derivative, `g` pulls sets null for the
`k`-dimensional Hausdorff measure back to chart-null sets, `k` the dimension of `M`. -/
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

section ChartFrame

variable [IsManifold I 1 M] [Fact (finrank ℝ E = n)]

/-- The basis used for the chart integral. -/
local notation "𝐞" => finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)

omit [MeasurableSpace E] [BorelSpace E] in
/-- The model basis carried from the chart at `c` to the tangent fibre at `x`. -/
def Manifold.chartFrame (c x : M) : Fin n → TangentSpace I x :=
  ⇑(tangentCoordChange I c x x) ∘ ⇑𝐞

omit [MeasurableSpace E] [BorelSpace E] in
/-- A chart density evaluates the density at the inverse chart point on its chart frame. -/
theorem Manifold.chartDensity_eq_apply_chartFrame
    (ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)) (c : M) (y : E) :
    Manifold.chartDensity I ρ c y =
      ρ ((extChartAt I c).symm y) (Manifold.chartFrame I c ((extChartAt I c).symm y)) :=
  rfl

/-- Prescribe the value of a density on each piece of a chart partition in the chart's own
frame. The density vanishes outside the pieces, even when they cover the set only almost
everywhere. Integrability and summability are required only in the respective charts. -/
theorem Manifold.IsChartPartition.exists_densityIntegrable
    {s A : Set M} {P : M → Set M} (hP : Manifold.IsChartPartition I s P A)
    {g : M → W} (hi : ∀ c ∈ s, IntegrableOn (g ∘ (extChartAt I c).symm)
      ((extChartAt I c).target ∩ (extChartAt I c).symm ⁻¹' P c) 𝐞.addHaar)
    (hs : Summable fun c : s ↦ ∫ y in (extChartAt I (c : M)).target ∩
      (extChartAt I (c : M)).symm ⁻¹' P c, ‖g ((extChartAt I (c : M)).symm y)‖ ∂𝐞.addHaar) :
    ∃ ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n),
      Manifold.DensityIntegrable I ρ ∧
      (∀ c ∈ s, ∀ x ∈ P c, ρ x (Manifold.chartFrame I c x) = g x) ∧
      ∀ x ∉ ⋃ c ∈ s, P c, ρ x = 0 := by
  have lift : ∀ x : M, ∃ ρ : Module.AbsDensity ℝ (TangentSpace I x) W (Fin n),
      (∀ c ∈ s, x ∈ P c → ρ (Manifold.chartFrame I c x) = g x) ∧
        (x ∉ ⋃ c ∈ s, P c → ρ = 0) := by
    intro x
    by_cases h : x ∈ ⋃ c ∈ s, P c
    · obtain ⟨c, hc, hx⟩ := mem_iUnion₂.1 h
      obtain ⟨L, hL⟩ := Manifold.isInvertible_tangentCoordChange I
        ⟨hP.2.2.1 c hc hx, mem_extChartAt_source x⟩
      let b := 𝐞.map L.toLinearEquiv
      refine ⟨Module.Density.ofBasis (χ := MulChar.abs ℝ) b (g x), ?_, fun hn ↦ (hn h).elim⟩
      intro c' hc' hx'
      obtain rfl : c = c' := by
        by_contra hn
        exact disjoint_left.1 (hP.2.2.2.1 hc hc' hn) hx hx'
      unfold Manifold.chartFrame
      rw [← hL]
      exact Module.Density.ofBasis_apply_self (χ := MulChar.abs ℝ) b (g x)
    · exact ⟨0, fun c hc hx ↦ (h (mem_iUnion₂.2 ⟨c, hc, hx⟩)).elim, fun _ ↦ rfl⟩
  choose ρ he hz using lift
  have he' : ∀ c ∈ s, EqOn (g ∘ (extChartAt I c).symm) (Manifold.chartDensity I ρ c)
      ((extChartAt I c).target ∩ (extChartAt I c).symm ⁻¹' P c) :=
    fun c hc _ hy ↦ (he _ c hc hy.2).symm
  refine ⟨ρ, (Manifold.densityIntegrable_iff_exists_chartDensity I).2
    ⟨(s, P), ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, fun c ↦ ?_⟩,
      fun c hc ↦ (hi c hc).congr_fun (he' c hc) (hP.2.1 c hc),
      hs.congr fun c ↦ setIntegral_congr_fun (hP.2.1 c c.2)
        fun _ hy ↦ congrArg norm (he' c c.2 hy)⟩, fun c hc x hx ↦ he x c hc hx, hz⟩
  exact measure_mono_null (t := ∅) (fun _ hy ↦ (hy.2.1 (hz _ hy.2.2)).elim) measure_empty

/-- The absolute value of a chartwise integrable scalar majorant with summable piece integrals
is realized by a single integrable density on the chart frames. -/
theorem Manifold.IsChartPartition.exists_densityIntegrable_dominating
    {s A : Set M} {P : M → Set M} (hP : Manifold.IsChartPartition I s P A)
    {g : M → ℝ} (hi : ∀ c ∈ s, IntegrableOn (g ∘ (extChartAt I c).symm)
      ((extChartAt I c).target ∩ (extChartAt I c).symm ⁻¹' P c) 𝐞.addHaar)
    (hs : Summable fun c : s ↦ ∫ y in (extChartAt I (c : M)).target ∩
      (extChartAt I (c : M)).symm ⁻¹' P c, |g ((extChartAt I (c : M)).symm y)| ∂𝐞.addHaar) :
    ∃ ρ₀ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) ℝ (Fin n),
      Manifold.DensityIntegrable I ρ₀ ∧ ∀ c ∈ s, ∀ x ∈ P c,
        ρ₀ x (Manifold.chartFrame I c x) = |g x| := by
  obtain ⟨ρ, hρ, he, -⟩ := hP.exists_densityIntegrable I (g := fun x ↦ ‖g x‖)
    (fun c hc ↦ (hi c hc).norm) (by simpa only [norm_norm, Real.norm_eq_abs, abs_abs] using hs)
  exact ⟨ρ, hρ, fun c hc x hx ↦ (he c hc x hx).trans (Real.norm_eq_abs _)⟩

end ChartFrame

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Carrying an orientation along charts is a cocycle near a point: carrying `o` from the chart
at `x` to the chart at `y` by the sign of the transition determinant, then from `y` to the chart at
a nearby `z`, is carrying it from `x` to `z`. -/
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
/-- In a chart domain, the twisted `d` is `d` of the ordinary form read by carrying one
orientation from the chart centre (Bourbaki, *Variétés* 10.3.4): the carried orientations agree
near each point of the chart domain. -/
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
  simp only [Manifold.chartDensity, Manifold.chartValue, DifferentialForm.orientedDensity_apply,
    DifferentialForm.twistedExtDeriv_ite_eq_extDeriv I η ((extChartAt I x₀).map_target hz),
    DifferentialForm.chartRepr_apply_eq I _ x₀ hz, DifferentialForm.coord_self]
  exact congrArg (· • _) (Orientation.frameSign_ite_comp o₀
    (Manifold.det_tangentCoordChange_ne_zero I
      ⟨(extChartAt I x₀).map_target hz, mem_extChartAt_source _⟩) _)

/-- The twisted `d` of a `C¹` twisted form is locally integrable in the chart at `x`: if the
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
  simp only [Manifold.chartDensity, Manifold.chartValue,
      DifferentialForm.orientedDensity_apply, Pi.smul_apply,
    Function.comp_apply, DifferentialForm.twistedExtDeriv_ite_eq_extDeriv I η hw.2.1,
    DifferentialForm.chartRepr_apply_eq I _ x hw.1, DifferentialForm.coord_self]
  exact congrArg (· • _) (Orientation.frameSign_ite_comp o₀
    (Manifold.det_tangentCoordChange_ne_zero I ⟨hw.2.1, mem_extChartAt_source _⟩) _).symm

/-- A top form continuous at `x` is locally integrable in the chart at `x`, against an orientation
carried from `x`: on a neighbourhood of `x` the chart density of `orientedDensity o τ` is the
continuous `(o x).frameSign e • τ(e)` on a compact piece of the model range. -/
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
  simp only [Manifold.chartDensity, Manifold.chartValue,
      DifferentialForm.orientedDensity_apply, Pi.smul_apply,
    Function.comp_apply, ← hS _ hw.2.2, DifferentialForm.chartRepr_apply_eq I _ x hw.1,
    DifferentialForm.coord_self]
  exact congrArg (· • _) (Orientation.frameSign_ite_comp (o x)
    (Manifold.det_tangentCoordChange_ne_zero I ⟨hw.2.1.1, mem_extChartAt_source _⟩) _).symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For a form field `C^m` at `x`, any `m`, the chart representative at `x`, composed with the
chart, is continuous at `x`. -/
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
/-- A twisted form vanishing off `K` vanishes at every point not interior to `K` where it is
`C^m`, any `m`: there the chart reading is a limit of zeros. -/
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
/-- If a twisted form, carried from the chart at `y₀`, is `C^m` at a point `y₀` of the chart
domain at `x`, any `m`, then carried from the chart at `x` and evaluated on a frame continuous at
`y₀` read in that chart, it is continuous at `y₀`. -/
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
/-- A twisted form read through the inverse chart derivative of a map into the model is
continuous at a point where the form is `C^m`, any `m`, and the map has invertible chart
derivative continuous within the model range. -/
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
/-- For `φ : M → E`, `C¹` at `y` with `det (dφ y) ≠ 0`, transporting `o` by the sign of
`det (dφ y)` and then along the chart transition from `y` to a nearby `z` is transporting it by the
sign of `det (dφ z)`. -/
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
/-- For `φ : M → E` of class `C^p` at `x` with invertible derivative there and a form `τ` of
class `C^m`, `m + 1 ≤ p`, the form `y ↦ τ y ∘ (dφ y)⁻¹` is `C^m` at `x`: the pushforward of a form
along a local diffeomorphism, read at its source. -/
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
/-- For `η` odd, the ordinary form read by carrying `o'` from the chart at `x` is `±` the one
carried from `o`, so it has the same regularity at `x`. -/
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
