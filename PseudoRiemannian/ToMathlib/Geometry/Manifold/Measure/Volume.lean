/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.DifferentialForm.DensityPositivity
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.HodgeStar

/-!
# The volume measure of a metric

The volume measure of a field `g` of bilinear forms of any signature is the measure of its volume
density, `Manifold.densityMeasure I (Manifold.volumeDensity I g)`; no further name is given to
it. For a pseudo-Riemannian metric `g` it is the measure of `g.pseudoInner`, and also of the
oriented density of the metric volume form for any orientation.

## Main statements

* `Manifold.map_restrict_densityMeasure_volumeDensity`: a partial diffeomorphism of class
  `m ≠ 0` carrying `g` to `g'` on its source carries the volume measure of `g` on the source to
  that of `g'` on the target, in any signature, with no separation or countability of the
  manifolds.
* `Manifold.isLocallyFiniteMeasure_volumeDensity`, `Manifold.isOpenPosMeasure_volumeDensity`: for
  a continuous field the volume measure is finite on compact sets; for a continuous
  nondegenerate one it charges every nonempty open set; both are instances for a
  pseudo-Riemannian metric.
* `Manifold.densityIntegral_smul_volumeDensity`: `f • vol` is integrable exactly when `f` is
  integrable for the volume measure, with integral `∫ f`.
* `PseudoRiemannian.densityMeasure_orientedDensity_volumeForm`: the metric volume form has the
  volume measure, against every orientation.
* `Manifold.densityMeasure_modelSpace`, `Manifold.densityMeasure_volumeDensity_eq_volume`: on a
  normed space the measure of a density is the Haar measure of any basis with the density of the
  value on that basis; on an inner product space the volume measure of the inner product is
  `MeasureTheory.volume`.
-/

@[expose] public section

open Set MeasureTheory Module
open scoped Manifold

noncomputable section

namespace Manifold

section Isometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  [MeasurableSpace N] [BorelSpace N] {n : ℕ} [Fact (finrank ℝ E' = n)]

/-- **Isometries preserve the volume measure**, in any signature: a partial diffeomorphism of
class `m ≠ 0` carrying `g` to `g'` on its source carries the measure of the volume density of `g`
on the source to that of `g'` on the target. -/
theorem map_restrict_densityMeasure_volumeDensity {m : WithTop ℕ∞} (hm : m ≠ 0)
    (Φ : PartialDiffeomorph I J M N m)
    {g : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {g' : Π y : N, TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ}
    (hΦ : ∀ x ∈ Φ.source, ∀ u w : TangentSpace I x,
      g' (Φ x) (mfderiv I J Φ x u) (mfderiv I J Φ x w) = g x u w) :
    ((densityMeasure I (volumeDensity (n := n) I g)).restrict Φ.source).map Φ =
      (densityMeasure J (volumeDensity (n := n) J g')).restrict Φ.target := by
  rw [← map_restrict_densityMeasure hm Φ (volumeDensity J g'),
    restrict_densityMeasure_congr Φ.open_source.measurableSet fun x hx ↦
      (volumeDensity_pullback I J g' (mfderiv I J Φ) g (hΦ x hx)).symm]

end Isometry

section Positivity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {n : ℕ} [Fact (finrank ℝ E = n)]
  {g : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}

/-- The volume density of a continuous field of bilinear forms is measurable in the charts. -/
theorem chartMeasurable_volumeDensity
    (hg : ∀ x, ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0
      (fun y ↦ Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) y (g y)) x) :
    ChartMeasurable I (volumeDensity (n := n) I g) :=
  chartMeasurable_of_basis (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)) fun x₀ ↦
    ContinuousOn.aestronglyMeasurable (fun y hy ↦ by
      have h := continuousWithinAt_chartDensity_of_mem_source I ((extChartAt I x₀).map_target hy)
        (continuousWithinAt_chartDensity_volumeDensity (n := n) I (hg ((extChartAt I x₀).symm y)))
      rw [(extChartAt I x₀).right_inv hy] at h
      exact h.mono (extChartAt_target_subset_range x₀))
      (measurableSet_extChartAt_target I x₀)

variable [MeasurableSpace M] [BorelSpace M]

/-- **The volume measure of a continuous field of bilinear forms is locally finite**, hence finite
on compact sets, in any signature. -/
theorem isLocallyFiniteMeasure_volumeDensity
    (hg : ∀ x, ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0
      (fun y ↦ Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) y (g y)) x) :
    IsLocallyFiniteMeasure (densityMeasure I (volumeDensity (n := n) I g)) :=
  isLocallyFiniteMeasure_densityMeasure (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n))
    fun x ↦
    (continuousWithinAt_chartDensity_volumeDensity (n := n) I (hg x)).mono
      (extChartAt_target_subset_range x)

/-- **The volume measure of a continuous nondegenerate field of bilinear forms charges every
nonempty open set**, in any signature, corners included. -/
theorem isOpenPosMeasure_volumeDensity
    (hg : ∀ x, ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0
      (fun y ↦ Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) y (g y)) x)
    (hnd : ∀ x (v : TangentSpace I x), (∀ w, g x v w = 0) → v = 0) :
    Measure.IsOpenPosMeasure (densityMeasure I (volumeDensity (n := n) I g)) := by
  classical
  refine ⟨fun U hU ⟨x, hx⟩ h0 ↦ ?_⟩
  have hc := chartMeasurable_volumeDensity (n := n) hg
  have h1 := (densityMeasure_apply_eq_zero_iff hU.measurableSet).1 h0 x
    (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n))
  rw [chartMeasure_apply x _ hU.measurableSet, lintegral_eq_zero_iff'
    ((hc x (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n))).eNorm.mono_measure
      (Measure.restrict_mono inter_subset_left le_rfl))] at h1
  have h2 := addHaar_extChartAt_target_inter_eq_zero_of_ae_chartDensity_eq_zero I
    (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar
    (ρ := volumeDensity (n := n) I g)
    (measurableSet_extChartAt_target_inter_preimage_of_measurableSet I x hU.measurableSet)
    (h1.mono fun y hy ↦ eNorm_eq_zero.1 hy)
  have h3 : volumeDensity (n := n) I g x ≠ 0 := fun h ↦
    (volumeDensity_ne_zero_iff I g x (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n))).2
      ⟨(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).linearIndependent, hnd x⟩
        (by rw [h]; rfl)
  have h4 := eq_zero_of_continuousWithinAt_chartDensity I
    (ρ := fun y ↦ if y ∈ U then volumeDensity (n := n) I g y else 0) (x := x)
    (by
      refine measure_mono_null (fun z hz ↦ ?_) h2
      exact ⟨hz.1, by simpa using hz.2⟩)
    ((continuousWithinAt_chartDensity_volumeDensity (n := n) I (hg x)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (mem_nhdsWithin_of_mem_nhds
        (extChartAt_preimage_mem_nhds (hU.mem_nhds hx))) fun z hz ↦ by
          simp only [chartDensity, chartValue, ite_eq_left (Set.mem_preimage.1 hz)])
      (by simp only [chartDensity, chartValue, extChartAt_to_inv, ite_eq_left hx]))
  exact h3 ((ite_eq_left hx).symm.trans h4)

/-- **Integration against the volume measure** of a continuous field of bilinear forms: `f • vol`
is integrable exactly when `f` is integrable for the volume measure, with integral `∫ f`, for `f`
almost everywhere strongly measurable. -/
theorem densityIntegral_smul_volumeDensity
    (hg : ∀ x, ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0
      (fun y ↦ Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) y (g y)) x) {f : M → ℝ}
    (hf : AEStronglyMeasurable f (densityMeasure I (volumeDensity (n := n) I g))) :
    (DensityIntegrable I (fun x ↦ f x • volumeDensity (n := n) I g x) ↔
        Integrable f (densityMeasure I (volumeDensity (n := n) I g))) ∧
      densityIntegral I (fun x ↦ f x • volumeDensity (n := n) I g x) =
        ∫ x, f x ∂densityMeasure I (volumeDensity (n := n) I g) := by
  have h : (fun x ↦ f x • volumeDensity (n := n) I g x) =
      fun x ↦ (volumeDensity (n := n) I g x).smulRight (f x) :=
    funext fun x ↦ Module.Density.ext fun b ↦ by
      rw [Module.Density.smul_apply, Module.Density.smulRight_apply, smul_eq_mul, smul_eq_mul,
        mul_comm]
  rw [h]
  exact ⟨densityIntegrable_smulRight_iff (chartMeasurable_volumeDensity hg) hf,
    densityIntegral_smulRight (volumeDensity_nonneg I g) (chartMeasurable_volumeDensity hg) hf⟩

end Positivity

section ModelSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- On a normed space, the measure of a density is the Haar measure of any basis `b` with density
the norm of the value on `b`. -/
theorem densityMeasure_modelSpace {ι W : Type*} [Fintype ι] [NormedAddCommGroup W]
    [NormedSpace ℝ W] (ρ : Π x : E, Module.AbsDensity ℝ (TangentSpace 𝓘(ℝ, E) x) W ι)
    (b : Basis ι ℝ E) :
    densityMeasure 𝓘(ℝ, E) ρ = b.addHaar.withDensity fun x ↦ ‖ρ x b‖ₑ := by
  have h := restrict_densityMeasure (ρ := ρ) (0 : E) b
  rw [extChartAt_model_space_eq_id, PartialEquiv.refl_source, Measure.restrict_univ] at h
  rw [h, chartMeasure]
  simp [chartValue, chartAt_self_eq]
  rfl

/-- **On an inner product space the volume measure of the inner product is Mathlib's volume.** -/
theorem densityMeasure_volumeDensity_eq_volume {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {g : Π x : F, TangentSpace 𝓘(ℝ, F) x →L[ℝ] TangentSpace 𝓘(ℝ, F) x →L[ℝ] ℝ}
    (hg : ∀ x (u v : F), g x u v = inner ℝ u v) :
    densityMeasure 𝓘(ℝ, F) (volumeDensity (n := finrank ℝ F) 𝓘(ℝ, F) g) = volume := by
  classical
  have h1 : ∀ x, ‖volumeDensity (n := finrank ℝ F) 𝓘(ℝ, F) g x
      (stdOrthonormalBasis ℝ F).toBasis‖ₑ = 1 := fun x ↦ by
    have : Nonempty (Basis (Fin (finrank ℝ F)) ℝ (TangentSpace 𝓘(ℝ, F) x)) := ⟨finBasis ℝ F⟩
    rw [volumeDensity_eq_one (n := finrank ℝ F) 𝓘(ℝ, F) g x (stdOrthonormalBasis ℝ F).toBasis
      (fun _ ↦ 1) (fun i j ↦ by
      rw [hg, OrthonormalBasis.coe_toBasis, OrthonormalBasis.inner_eq_ite]) fun _ ↦ abs_one,
      eNorm_one]
  rw [densityMeasure_modelSpace _ (stdOrthonormalBasis ℝ F).toBasis,
    ← (stdOrthonormalBasis ℝ F).addHaar_eq_volume, withDensity_congr_ae (g := 1) (ae_of_all _ h1),
    withDensity_one]

end ModelSpace

end Manifold

namespace PseudoRiemannian

open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]
  [MeasurableSpace X] [BorelSpace X] {k : ℕ∞ω} {m : ℕ} [Fact (finrank ℝ E = m)]

/-- The volume measure of a pseudo-Riemannian metric is locally finite. -/
instance (g : PseudoRiemannianMetric I k X) :
    IsLocallyFiniteMeasure (Manifold.densityMeasure I
      (Manifold.volumeDensity (n := m) I g.pseudoInner)) :=
  Manifold.isLocallyFiniteMeasure_volumeDensity fun x ↦ (g.contMDiff x).of_le zero_le

/-- The volume measure of a pseudo-Riemannian metric charges every nonempty open set. -/
instance (g : PseudoRiemannianMetric I k X) :
    Measure.IsOpenPosMeasure (Manifold.densityMeasure I
      (Manifold.volumeDensity (n := m) I g.pseudoInner)) :=
  Manifold.isOpenPosMeasure_volumeDensity (fun x ↦ (g.contMDiff x).of_le zero_le)
    g.nondegenerate

omit [BorelSpace X] in
/-- **The metric volume form has the volume measure** of the metric, against every orientation:
its oriented density is the volume density. -/
theorem densityMeasure_orientedDensity_volumeForm (g : PseudoRiemannianMetric I k X)
    (o : VectorBundleOrientation E (TangentSpace I : X → Type _) (Fin m)) :
    Manifold.densityMeasure I (DifferentialForm.orientedDensity I (fun y ↦ o y)
        fun y ↦ volumeForm g o y) =
      Manifold.densityMeasure I (Manifold.volumeDensity (n := m) I g.pseudoInner) :=
  congrArg _ (DifferentialForm.orientedDensity_ofDensity I _)

end PseudoRiemannian
