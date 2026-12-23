/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Topology.VectorBundle.FiniteDimensional
public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo.HodgeStar.ContDiff
public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo.HodgeStar.Wedge
public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo.Induced
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.PseudoRiemannian
public import PseudoRiemannian.ToMathlib.Topology.VectorBundle.Orientation

/-!
# The Hodge star of a `C^n` metric on a vector bundle

Let `E` be a real vector bundle of rank `m` with a `C^n` pseudo-Riemannian metric, `𝒱` any real
vector bundle, and `o y` an orientation of each fibre `E y`. The Hodge star
`⋆_y : (E y [⋀^k]→L 𝒱 y) →L (E y [⋀^l]→L 𝒱 y)`, `l + k = m`, is a `C^n` section of Mathlib's hom
bundle between the bundles of alternating maps within a set `s` at `x₀` as soon as the
orientations read in the trivialization at `x₀` are constant near `x₀` in `s`
(`Bundle.contMDiffWithinAt_hodgeStar`).
That hypothesis says that `o` is an orientation of `E` over a neighbourhood of `x₀` in `s` and is
forced: on the trivial line bundle over `ℝ` an orientation flipping at `0` has a star jumping
there. So the star of a twisted form, odd in the orientation, is `C^n` (Bourbaki 10.3.3), and an
orientation of `E` gives a `C^n` star everywhere (`Bundle.contMDiff_hodgeStar`) and the section
`Bundle.ContMDiffPseudoRiemannianMetric.hodgeStar`. At `k = 0` the star of `1` is the metric volume
form (`Bundle.contMDiffWithinAt_volumeForm`).

For a `C^n` pairing `b : 𝒱 ×_B 𝒲 → 𝒰` the metric pairing `x ↦ ⟪α x, β x⟫_{b x}` of `C^n` forms is a
`C^n` section of `𝒰`, with no orientation (`Bundle.contMDiffWithinAt_metricPairing`,
`Bundle.ContMDiffPseudoRiemannianMetric.metricPairing`), and `α ∧ ⋆β = ⟪α, β⟫ vol` holds on sections
(`Bundle.ContMDiffPseudoRiemannianMetric.wedge_hodgeStar_apply`).

In coordinates the star is the star of the metric carried to the model fibre, for the orientation
carried there (`ContinuousLinearMap.inCoordinates_hodgeStar`); the theorem is then the smoothness
of the star in a parameter (`ContinuousAlternatingMap.contDiffWithinAt_hodgeStar`). Every `n` and
every signature are covered, the base may have corners, and the fibres of `E` and `𝒱` carry no
norm. No smoothness of the base, of the bundles or of the orientation beyond its local constancy
is asked: neither `IsManifold` nor `ContMDiffVectorBundle`.

## References

* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 7.7–7.8 (the hom
  bundle and the bundle of alternating maps), 10.2.3 (orientations as continuous sections) and
  10.3.3 (twisted forms).
* S. Lang, *Fundamentals of Differential Geometry*, Chapter X, §4 (the star).
-/

@[expose] public section

noncomputable section

open Bundle Filter Module Set ContinuousAlternatingMap PseudoInnerProductSpace
open scoped Manifold Topology ContDiff

variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, IsTopologicalAddGroup (E x)]
  [∀ x, ContinuousSMul ℝ (E x)] [∀ x, FiniteDimensional ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {𝒱 : B → Type*} [TopologicalSpace (TotalSpace V 𝒱)] [∀ x, TopologicalSpace (𝒱 x)]
  [∀ x, AddCommGroup (𝒱 x)] [∀ x, Module ℝ (𝒱 x)] [∀ x, IsTopologicalAddGroup (𝒱 x)]
  [∀ x, ContinuousSMul ℝ (𝒱 x)] [FiberBundle V 𝒱] [VectorBundle ℝ V 𝒱] {k l : ℕ}

/-- **The star in coordinates**: in the trivializations at `x₀`, the Hodge star of the fibre over
`y` reads as the star of the metric carried to the model fibre
(`PseudoInnerProductSpace.inducedEquiv`), for the orientation carried there. -/
theorem ContinuousLinearMap.inCoordinates_hodgeStar [∀ x, PseudoInnerProductSpace ℝ (E x)]
    {x₀ y : B} (hy : y ∈ (trivializationAt F E x₀).baseSet)
    (hy' : y ∈ (trivializationAt V 𝒱 x₀).baseSet) (o : Orientation ℝ (E y) (Fin (finrank ℝ F)))
    (hkl : l + k = finrank ℝ F) :
    inCoordinates (F [⋀^Fin k]→L[ℝ] V) (fun y ↦ E y [⋀^Fin k]→L[ℝ] 𝒱 y)
        (F [⋀^Fin l]→L[ℝ] V) (fun y ↦ E y [⋀^Fin l]→L[ℝ] 𝒱 y) x₀ y x₀ y
        (hodgeStar (F := 𝒱 y)
          (Orientation.reindex ℝ (E y) (finCongr (VectorBundle.finrank_eq ℝ F E y).symm) o)
          (hkl.trans (VectorBundle.finrank_eq ℝ F E y).symm)) =
      letI := inducedEquiv ((trivializationAt F E x₀).continuousLinearEquivAt ℝ y hy).symm
      hodgeStar ((trivializationAt F E x₀).mapOrientation (Fin (finrank ℝ F)) hy o) hkl := by
  set τ := (trivializationAt F E x₀).continuousLinearEquivAt ℝ y hy
  set σ := (trivializationAt V 𝒱 x₀).continuousLinearEquivAt ℝ y hy'
  have hyj (j : ℕ) : y ∈ (trivializationAt (F [⋀^Fin j]→L[ℝ] V)
      (fun y ↦ E y [⋀^Fin j]→L[ℝ] 𝒱 y) x₀).baseSet := ⟨hy, hy'⟩
  have hcoord (j : ℕ) (φ : E y [⋀^Fin j]→L[ℝ] 𝒱 y) :
      (trivializationAt (F [⋀^Fin j]→L[ℝ] V) (fun y ↦ E y [⋀^Fin j]→L[ℝ] 𝒱 y)
        x₀).continuousLinearEquivAt ℝ y (hyj j) φ =
        ((σ : 𝒱 y →L[ℝ] V).compContinuousAlternatingMap φ).compContinuousLinearMap
          (τ.symm : F →L[ℝ] E y) :=
    ContinuousAlternatingMap.inCoordinates_eq (F₁ := F) (F₂ := V) hy hy'
  have hk (β : F [⋀^Fin k]→L[ℝ] V) :
      ((trivializationAt (F [⋀^Fin k]→L[ℝ] V) (fun y ↦ E y [⋀^Fin k]→L[ℝ] 𝒱 y)
        x₀).continuousLinearEquivAt ℝ y (hyj k)).symm β =
        (σ.symm : V →L[ℝ] 𝒱 y).compContinuousAlternatingMap
          (β.compContinuousLinearMap (τ : E y →L[ℝ] F)) := by
    rw [ContinuousLinearEquiv.symm_apply_eq, hcoord]
    ext v
    simp [Function.comp_def]
  have hor : Orientation.reindex ℝ F (finCongr τ.toLinearEquiv.finrank_eq)
      (Orientation.map _ τ.toLinearEquiv
        (Orientation.reindex ℝ (E y) (finCongr (VectorBundle.finrank_eq ℝ F E y).symm) o)) =
      (trivializationAt F E x₀).mapOrientation (Fin (finrank ℝ F)) hy o := by
    rw [Orientation.map_reindex, ← Orientation.reindex_trans,
      (Equiv.ext fun i ↦ Fin.ext rfl : (finCongr (VectorBundle.finrank_eq ℝ F E y).symm).trans
        (finCongr τ.toLinearEquiv.finrank_eq) = Equiv.refl _), Orientation.reindex_refl]
    rfl
  rw [ContinuousLinearMap.inCoordinates_eq (hyj k) (hyj l), ← hor]
  ext β w
  rw [(letI := inducedEquiv τ.symm; hodgeStar_map τ (fun v w ↦ by simp)
      (Orientation.reindex ℝ (E y) (finCongr (VectorBundle.finrank_eq ℝ F E y).symm) o)
      (hkl.trans (VectorBundle.finrank_eq ℝ F E y).symm) β),
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe, hcoord, hk,
    hodgeStar_compContinuousAlternatingMap]
  simp

open Classical in
/-- **The Hodge star of a `C^n` metric is `C^n`** within `s` at `x₀`, as a section of the bundle of
maps from `k`-forms to `l`-forms with values in any vector bundle `𝒱`, for orientations `o y` of
the fibres that, read in the trivialization at `x₀`, are constant near `x₀` in `s`. -/
theorem Bundle.contMDiffWithinAt_hodgeStar [∀ x, PseudoInnerProductSpace ℝ (E x)]
    [IsContMDiffPseudoRiemannianBundle IB n F E]
    (o : ∀ y, Orientation ℝ (E y) (Fin (finrank ℝ F))) {s : Set B} {x₀ : B}
    (ho : ∀ᶠ y in 𝓝[s] x₀, ∀ hy : y ∈ (trivializationAt F E x₀).baseSet,
      (trivializationAt F E x₀).mapOrientation (Fin (finrank ℝ F)) hy (o y) =
        (trivializationAt F E x₀).mapOrientation (Fin (finrank ℝ F))
          (FiberBundle.mem_baseSet_trivializationAt' x₀) (o x₀))
    (hkl : l + k = finrank ℝ F) :
    ContMDiffWithinAt IB (IB.prod 𝓘(ℝ, (F [⋀^Fin k]→L[ℝ] V) →L[ℝ] (F [⋀^Fin l]→L[ℝ] V))) n
      (fun y ↦ TotalSpace.mk' ((F [⋀^Fin k]→L[ℝ] V) →L[ℝ] (F [⋀^Fin l]→L[ℝ] V))
        (E := fun y ↦ (E y [⋀^Fin k]→L[ℝ] 𝒱 y) →L[ℝ] (E y [⋀^Fin l]→L[ℝ] 𝒱 y)) y
        (hodgeStar (F := 𝒱 y)
          (Orientation.reindex ℝ (E y) (finCongr (VectorBundle.finrank_eq ℝ F E y).symm) (o y))
          (hkl.trans (VectorBundle.finrank_eq ℝ F E y).symm))) s x₀ := by
  obtain ⟨g, hg, hgE⟩ := (‹_› : IsContMDiffPseudoRiemannianBundle IB n F E).exists_contMDiff
  have hx₀ : x₀ ∈ (trivializationAt F E x₀).baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  have hx₀' : x₀ ∈ (trivializationAt V 𝒱 x₀).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' x₀
  let G : B → PseudoInnerProductSpace ℝ F := fun y ↦
    if hy : y ∈ (trivializationAt F E x₀).baseSet then
      inducedEquiv ((trivializationAt F E x₀).continuousLinearEquivAt ℝ y hy).symm
    else inducedEquiv ((trivializationAt F E x₀).continuousLinearEquivAt ℝ x₀ hx₀).symm
  have hGy (y : B) (hy : y ∈ (trivializationAt F E x₀).baseSet) :
      G y = inducedEquiv ((trivializationAt F E x₀).continuousLinearEquivAt ℝ y hy).symm :=
    dite_eq_left_of_eq_true (eq_true hy)
  have hG : ContMDiffAt IB 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ) n
      (fun y ↦ (id (letI := G y; pseudoInnerSL) : F →L[ℝ] F →L[ℝ] ℝ)) x₀ := by
    refine (contMDiffAt_totalSpace_iff.1 (hg x₀)).2.congr_of_eventuallyEq ?_
    filter_upwards [(trivializationAt F E x₀).open_baseSet.mem_nhds hx₀] with y hy
    rw [hGy y hy]
    exact ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun u' ↦
      (hgE y _ _).trans (trivializationAt_bilinearForm_apply hy (g y) u u').symm
  have hS : ContMDiffAt IB 𝓘(ℝ, (F [⋀^Fin k]→L[ℝ] V) →L[ℝ] (F [⋀^Fin l]→L[ℝ] V)) n
      (fun y ↦ letI := G y; (hodgeStar ((trivializationAt F E x₀).mapOrientation
        (Fin (finrank ℝ F)) hx₀ (o x₀)) hkl : (F [⋀^Fin k]→L[ℝ] V) →L[ℝ] F [⋀^Fin l]→L[ℝ] V)) x₀ :=
    contMDiffAt_iff_source.2 (contMDiffWithinAt_iff_contDiffWithinAt.2
      (contDiffWithinAt_hodgeStar (g := fun q ↦ G ((extChartAt IB x₀).symm q))
        (contMDiffWithinAt_iff_contDiffWithinAt.1 (contMDiffAt_iff_source.1 hG)) _ hkl))
  rw [contMDiffWithinAt_hom_bundle]
  refine ⟨contMDiffWithinAt_id, hS.contMDiffWithinAt.congr_of_eventuallyEq ?_ ?_⟩
  · filter_upwards [mem_nhdsWithin_of_mem_nhds
      ((trivializationAt F E x₀).open_baseSet.mem_nhds hx₀), mem_nhdsWithin_of_mem_nhds
      ((trivializationAt V 𝒱 x₀).open_baseSet.mem_nhds hx₀'), ho] with y hy hy' hoy
    rw [ContinuousLinearMap.inCoordinates_hodgeStar hy hy', hoy hy, hGy y hy]
  · rw [ContinuousLinearMap.inCoordinates_hodgeStar hx₀ hx₀', hGy x₀ hx₀]

/-- **The Hodge star of a `C^n` metric is `C^n` at `x₀`** for orientations of the fibres that,
read in the trivialization at `x₀`, are constant near `x₀`. -/
theorem Bundle.contMDiffAt_hodgeStar [∀ x, PseudoInnerProductSpace ℝ (E x)]
    [IsContMDiffPseudoRiemannianBundle IB n F E]
    (o : ∀ y, Orientation ℝ (E y) (Fin (finrank ℝ F))) {x₀ : B}
    (ho : ∀ᶠ y in 𝓝 x₀, ∀ hy : y ∈ (trivializationAt F E x₀).baseSet,
      (trivializationAt F E x₀).mapOrientation (Fin (finrank ℝ F)) hy (o y) =
        (trivializationAt F E x₀).mapOrientation (Fin (finrank ℝ F))
          (FiberBundle.mem_baseSet_trivializationAt' x₀) (o x₀))
    (hkl : l + k = finrank ℝ F) :
    ContMDiffAt IB (IB.prod 𝓘(ℝ, (F [⋀^Fin k]→L[ℝ] V) →L[ℝ] (F [⋀^Fin l]→L[ℝ] V))) n
      (fun y ↦ TotalSpace.mk' ((F [⋀^Fin k]→L[ℝ] V) →L[ℝ] (F [⋀^Fin l]→L[ℝ] V))
        (E := fun y ↦ (E y [⋀^Fin k]→L[ℝ] 𝒱 y) →L[ℝ] (E y [⋀^Fin l]→L[ℝ] 𝒱 y)) y
        (hodgeStar (F := 𝒱 y)
          (Orientation.reindex ℝ (E y) (finCongr (VectorBundle.finrank_eq ℝ F E y).symm) (o y))
          (hkl.trans (VectorBundle.finrank_eq ℝ F E y).symm))) x₀ :=
  contMDiffWithinAt_univ.1 (contMDiffWithinAt_hodgeStar o (by rwa [nhdsWithin_univ]) hkl)

/-- **The Hodge star of a `C^n` metric is `C^n` on `s`** for orientations of the fibres that, read
in the trivialization at each point of `s`, are constant near it in `s`. -/
theorem Bundle.contMDiffOn_hodgeStar [∀ x, PseudoInnerProductSpace ℝ (E x)]
    [IsContMDiffPseudoRiemannianBundle IB n F E]
    (o : ∀ y, Orientation ℝ (E y) (Fin (finrank ℝ F))) {s : Set B}
    (ho : ∀ x₀ ∈ s, ∀ᶠ y in 𝓝[s] x₀, ∀ hy : y ∈ (trivializationAt F E x₀).baseSet,
      (trivializationAt F E x₀).mapOrientation (Fin (finrank ℝ F)) hy (o y) =
        (trivializationAt F E x₀).mapOrientation (Fin (finrank ℝ F))
          (FiberBundle.mem_baseSet_trivializationAt' x₀) (o x₀))
    (hkl : l + k = finrank ℝ F) :
    ContMDiffOn IB (IB.prod 𝓘(ℝ, (F [⋀^Fin k]→L[ℝ] V) →L[ℝ] (F [⋀^Fin l]→L[ℝ] V))) n
      (fun y ↦ TotalSpace.mk' ((F [⋀^Fin k]→L[ℝ] V) →L[ℝ] (F [⋀^Fin l]→L[ℝ] V))
        (E := fun y ↦ (E y [⋀^Fin k]→L[ℝ] 𝒱 y) →L[ℝ] (E y [⋀^Fin l]→L[ℝ] 𝒱 y)) y
        (hodgeStar (F := 𝒱 y)
          (Orientation.reindex ℝ (E y) (finCongr (VectorBundle.finrank_eq ℝ F E y).symm) (o y))
          (hkl.trans (VectorBundle.finrank_eq ℝ F E y).symm))) s :=
  fun x₀ hx₀ ↦ contMDiffWithinAt_hodgeStar o (ho x₀ hx₀) hkl

/-- **The Hodge star of a `C^n` metric and an orientation is `C^n`.** -/
theorem Bundle.contMDiff_hodgeStar [∀ x, PseudoInnerProductSpace ℝ (E x)]
    [IsContMDiffPseudoRiemannianBundle IB n F E]
    (o : VectorBundleOrientation F E (Fin (finrank ℝ F))) (hkl : l + k = finrank ℝ F) :
    ContMDiff IB (IB.prod 𝓘(ℝ, (F [⋀^Fin k]→L[ℝ] V) →L[ℝ] (F [⋀^Fin l]→L[ℝ] V))) n
      (fun y ↦ TotalSpace.mk' ((F [⋀^Fin k]→L[ℝ] V) →L[ℝ] (F [⋀^Fin l]→L[ℝ] V))
        (E := fun y ↦ (E y [⋀^Fin k]→L[ℝ] 𝒱 y) →L[ℝ] (E y [⋀^Fin l]→L[ℝ] 𝒱 y)) y
        (hodgeStar (F := 𝒱 y)
          (Orientation.reindex ℝ (E y) (finCongr (VectorBundle.finrank_eq ℝ F E y).symm) (o y))
          (hkl.trans (VectorBundle.finrank_eq ℝ F E y).symm))) :=
  fun x₀ ↦ contMDiffAt_hodgeStar (⇑o) (o.eventually_mapOrientation_eq' x₀) hkl

/-- **The metric volume form of a `C^n` metric is `C^n`** within `s` at `x₀`, as a section of the
bundle of top forms, for orientations as in `Bundle.contMDiffWithinAt_hodgeStar`: it is the star
of the constant function `1`. -/
theorem Bundle.contMDiffWithinAt_volumeForm [∀ x, PseudoInnerProductSpace ℝ (E x)]
    [IsContMDiffPseudoRiemannianBundle IB n F E]
    (o : ∀ y, Orientation ℝ (E y) (Fin (finrank ℝ F))) {s : Set B} {x₀ : B}
    (ho : ∀ᶠ y in 𝓝[s] x₀, ∀ hy : y ∈ (trivializationAt F E x₀).baseSet,
      (trivializationAt F E x₀).mapOrientation (Fin (finrank ℝ F)) hy (o y) =
        (trivializationAt F E x₀).mapOrientation (Fin (finrank ℝ F))
          (FiberBundle.mem_baseSet_trivializationAt' x₀) (o x₀)) :
    ContMDiffWithinAt IB (IB.prod 𝓘(ℝ, F [⋀^Fin (finrank ℝ F)]→L[ℝ] ℝ)) n
      (fun y ↦ TotalSpace.mk' (F [⋀^Fin (finrank ℝ F)]→L[ℝ] ℝ)
        (E := fun y ↦ E y [⋀^Fin (finrank ℝ F)]→L[ℝ] Trivial B ℝ y) y
        ((volumeForm (Orientation.reindex ℝ (E y)
          (finCongr (VectorBundle.finrank_eq ℝ F E y).symm) (o y))).domDomCongr
            (finCongr (VectorBundle.finrank_eq ℝ F E y)))) s x₀ := by
  have h1 : ContMDiffWithinAt IB (IB.prod 𝓘(ℝ, F [⋀^Fin 0]→L[ℝ] ℝ)) n
      (fun y ↦ TotalSpace.mk' (F [⋀^Fin 0]→L[ℝ] ℝ)
        (E := fun y ↦ E y [⋀^Fin 0]→L[ℝ] Trivial B ℝ y) y
        (constOfIsEmpty ℝ (E y) (Fin 0) (1 : ℝ))) s x₀ :=
    contMDiffWithinAt_totalSpace_iff.2 ⟨contMDiffWithinAt_id,
      contMDiffWithinAt_const (c := constOfIsEmpty ℝ F (Fin 0) (1 : ℝ)).congr
        (fun y _ ↦ ContinuousAlternatingMap.ext fun w ↦ by
          rw [FiberBundle.trivializationAt_continuousAlternatingMap_apply]
          simp [inCoordinates])
        (ContinuousAlternatingMap.ext fun w ↦ by
          rw [FiberBundle.trivializationAt_continuousAlternatingMap_apply]
          simp [inCoordinates])⟩
  exact ((contMDiffWithinAt_hodgeStar (𝒱 := Trivial B ℝ) o ho
    (Nat.add_zero (finrank ℝ F))).clm_bundle_apply h1).congr
      (fun y _ ↦ congrArg (TotalSpace.mk' _ y) (by
        rw [hodgeStar_constOfIsEmpty]
        ext v
        simp))
      (congrArg (TotalSpace.mk' _ x₀) (by
        rw [hodgeStar_constOfIsEmpty]
        ext v
        simp))

/-- **The metric volume form of a `C^n` metric and an orientation is `C^n`.** -/
theorem Bundle.contMDiff_volumeForm [∀ x, PseudoInnerProductSpace ℝ (E x)]
    [IsContMDiffPseudoRiemannianBundle IB n F E]
    (o : VectorBundleOrientation F E (Fin (finrank ℝ F))) :
    ContMDiff IB (IB.prod 𝓘(ℝ, F [⋀^Fin (finrank ℝ F)]→L[ℝ] ℝ)) n
      (fun y ↦ TotalSpace.mk' (F [⋀^Fin (finrank ℝ F)]→L[ℝ] ℝ)
        (E := fun y ↦ E y [⋀^Fin (finrank ℝ F)]→L[ℝ] Trivial B ℝ y) y
        ((volumeForm (Orientation.reindex ℝ (E y)
          (finCongr (VectorBundle.finrank_eq ℝ F E y).symm) (o y))).domDomCongr
            (finCongr (VectorBundle.finrank_eq ℝ F E y)))) :=
  fun x₀ ↦ contMDiffWithinAt_univ.1 (contMDiffWithinAt_volumeForm (⇑o)
    (by rw [nhdsWithin_univ]; exact o.eventually_mapOrientation_eq' x₀))

/-- **The Hodge star of a metric and an orientation**, from `k`-forms to `l`-forms with values in
`𝒱`, as a `C^n` section of the bundle of continuous linear maps. -/
def Bundle.ContMDiffPseudoRiemannianMetric.hodgeStar
    (g : ContMDiffPseudoRiemannianMetric IB n F E)
    (o : VectorBundleOrientation F E (Fin (finrank ℝ F))) (hkl : l + k = finrank ℝ F) :
    ContMDiffSection IB ((F [⋀^Fin k]→L[ℝ] V) →L[ℝ] (F [⋀^Fin l]→L[ℝ] V)) n
      (fun y ↦ (E y [⋀^Fin k]→L[ℝ] 𝒱 y) →L[ℝ] (E y [⋀^Fin l]→L[ℝ] 𝒱 y)) where
  toFun y := letI := g.toPseudoInnerProductSpace y
    ContinuousAlternatingMap.hodgeStar
      (Orientation.reindex ℝ (E y) (finCongr (VectorBundle.finrank_eq ℝ F E y).symm) (o y))
      (hkl.trans (VectorBundle.finrank_eq ℝ F E y).symm)
  contMDiff_toFun := letI := g.toPseudoInnerProductSpace; contMDiff_hodgeStar o hkl

/-- **Conformal invariance of the star section in the middle degree**: on `k`-forms of a bundle
of rank `2 k`, the star of `c g` is that of `g` for a nowhere-zero `C^n` function `c`, positive or
with `k` even (`ContinuousAlternatingMap.hodgeStar_rescale_middle`). -/
theorem Bundle.ContMDiffPseudoRiemannianMetric.hodgeStar_rescale
    (g : ContMDiffPseudoRiemannianMetric IB n F E) {c : B → ℝ} (hc : ContMDiff IB 𝓘(ℝ) n c)
    (hc0 : ∀ b, c b ≠ 0) (o : VectorBundleOrientation F E (Fin (finrank ℝ F))) {k : ℕ}
    (hkk : k + k = finrank ℝ F) (hpos : (∀ b, 0 < c b) ∨ Even k) :
    (g.rescale hc hc0).hodgeStar (V := V) (𝒱 := 𝒱) o hkk = g.hodgeStar o hkk :=
  ContMDiffSection.ext fun y ↦
    letI := g.toPseudoInnerProductSpace y
    letI : NeZero (c y) := ⟨hc0 y⟩
    hodgeStar_rescale_middle (c y) _ _ (hpos.imp (· y) id)

/-- The star section at `y` is the Hodge star of the fibre over `y`. -/
@[simp]
theorem Bundle.ContMDiffPseudoRiemannianMetric.hodgeStar_apply
    (g : ContMDiffPseudoRiemannianMetric IB n F E)
    (o : VectorBundleOrientation F E (Fin (finrank ℝ F))) (hkl : l + k = finrank ℝ F) (y : B) :
    g.hodgeStar (V := V) (𝒱 := 𝒱) o hkl y = letI := g.toPseudoInnerProductSpace y
      ContinuousAlternatingMap.hodgeStar
        (Orientation.reindex ℝ (E y) (finCongr (VectorBundle.finrank_eq ℝ F E y).symm) (o y))
        (hkl.trans (VectorBundle.finrank_eq ℝ F E y).symm) :=
  rfl

/-! ### The metric pairing of forms with values in vector bundles -/

section Pairing

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {𝒲 : B → Type*} [TopologicalSpace (TotalSpace W 𝒲)] [∀ x, TopologicalSpace (𝒲 x)]
  [∀ x, AddCommGroup (𝒲 x)] [∀ x, Module ℝ (𝒲 x)] [∀ x, IsTopologicalAddGroup (𝒲 x)]
  [∀ x, ContinuousSMul ℝ (𝒲 x)] [FiberBundle W 𝒲] [VectorBundle ℝ W 𝒲]
  {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  {𝒰 : B → Type*} [TopologicalSpace (TotalSpace U 𝒰)] [∀ x, TopologicalSpace (𝒰 x)]
  [∀ x, AddCommGroup (𝒰 x)] [∀ x, Module ℝ (𝒰 x)] [∀ x, IsTopologicalAddGroup (𝒰 x)]
  [∀ x, ContinuousSMul ℝ (𝒰 x)] [FiberBundle U 𝒰] [VectorBundle ℝ U 𝒰]

omit [∀ x, IsTopologicalAddGroup (E x)] in
/-- **The metric pairing in coordinates**: in the trivializations at `x₀`, the pairing of forms over
`y` reads as the pairing for the metric carried to the model fibre and the pairing `b` read in
coordinates. -/
theorem ContinuousAlternatingMap.inCoordinates_metricPairing [∀ x, PseudoInnerProductSpace ℝ (E x)]
    {x₀ y : B}
    (hy : y ∈ (trivializationAt F E x₀).baseSet) (hV : y ∈ (trivializationAt V 𝒱 x₀).baseSet)
    (hW : y ∈ (trivializationAt W 𝒲 x₀).baseSet) (hU : y ∈ (trivializationAt U 𝒰 x₀).baseSet)
    (b : 𝒱 y →L[ℝ] 𝒲 y →L[ℝ] 𝒰 y) (α : E y [⋀^Fin k]→L[ℝ] 𝒱 y)
    (β : E y [⋀^Fin k]→L[ℝ] 𝒲 y) :
    (trivializationAt U 𝒰 x₀ ⟨y, metricPairing b k α β⟩).2 =
      letI := inducedEquiv ((trivializationAt F E x₀).continuousLinearEquivAt ℝ y hy).symm
      metricPairing (ContinuousLinearMap.inCoordinates V 𝒱 (W →L[ℝ] U)
        (fun x ↦ 𝒲 x →L[ℝ] 𝒰 x) x₀ y x₀ y b) k (inCoordinates F V x₀ y x₀ y α)
          (inCoordinates F W x₀ y x₀ y β) := by
  set τ := (trivializationAt F E x₀).continuousLinearEquivAt ℝ y hy
  have h (u : 𝒱 y) (v : 𝒲 y) : ContinuousLinearMap.inCoordinates V 𝒱 (W →L[ℝ] U)
      (fun x ↦ 𝒲 x →L[ℝ] 𝒰 x) x₀ y x₀ y b
        (((trivializationAt V 𝒱 x₀).continuousLinearEquivAt ℝ y hV : 𝒱 y →L[ℝ] V) u)
        (((trivializationAt W 𝒲 x₀).continuousLinearEquivAt ℝ y hW : 𝒲 y →L[ℝ] W) v) =
      ((trivializationAt U 𝒰 x₀).continuousLinearEquivAt ℝ y hU : 𝒰 y →L[ℝ] U) (b u v) := by
    rw [inCoordinates_apply_eq₂ hV hW hU]
    simp [hV, hW, hU, Trivialization.coe_linearMapAt_of_mem]
  rw [ContinuousAlternatingMap.inCoordinates_eq (F₁ := F) (F₂ := V) hy hV,
    ContinuousAlternatingMap.inCoordinates_eq (F₁ := F) (F₂ := W) hy hW,
    (letI := inducedEquiv τ.symm; metricPairing_map _ τ.symm (fun _ _ ↦ rfl) k _ _),
    metricPairing_compContinuousAlternatingMap _ b _ _
      ((trivializationAt U 𝒰 x₀).continuousLinearEquivAt ℝ y hU : 𝒰 y →L[ℝ] U) h]
  rfl

omit [∀ x, IsTopologicalAddGroup (E x)] in
open Classical in
/-- **The metric pairing of `C^n` forms with values in vector bundles is `C^n`** within `s` at
`x₀`: for a `C^n` metric and a `C^n` pairing `b : 𝒱 ×_B 𝒲 → 𝒰` of the values,
`x ↦ ⟪α x, β x⟫_{b x}` is a `C^n` section of `𝒰`. No orientation is asked. -/
theorem Bundle.contMDiffWithinAt_metricPairing [∀ x, PseudoInnerProductSpace ℝ (E x)]
    [IsContMDiffPseudoRiemannianBundle IB n F E]
    {b : Π x, 𝒱 x →L[ℝ] 𝒲 x →L[ℝ] 𝒰 x} {α : Π x, E x [⋀^Fin k]→L[ℝ] 𝒱 x}
    {β : Π x, E x [⋀^Fin k]→L[ℝ] 𝒲 x} {s : Set B} {x₀ : B}
    (hb : ContMDiffWithinAt IB (IB.prod 𝓘(ℝ, V →L[ℝ] W →L[ℝ] U)) n (fun x ↦ TotalSpace.mk'
      (V →L[ℝ] W →L[ℝ] U) (E := fun x ↦ 𝒱 x →L[ℝ] 𝒲 x →L[ℝ] 𝒰 x) x (b x)) s x₀)
    (hα : ContMDiffWithinAt IB (IB.prod 𝓘(ℝ, F [⋀^Fin k]→L[ℝ] V)) n (fun x ↦ TotalSpace.mk'
      (F [⋀^Fin k]→L[ℝ] V) (E := fun x ↦ E x [⋀^Fin k]→L[ℝ] 𝒱 x) x (α x)) s x₀)
    (hβ : ContMDiffWithinAt IB (IB.prod 𝓘(ℝ, F [⋀^Fin k]→L[ℝ] W)) n (fun x ↦ TotalSpace.mk'
      (F [⋀^Fin k]→L[ℝ] W) (E := fun x ↦ E x [⋀^Fin k]→L[ℝ] 𝒲 x) x (β x)) s x₀) :
    ContMDiffWithinAt IB (IB.prod 𝓘(ℝ, U)) n
      (fun x ↦ TotalSpace.mk' U x (metricPairing (b x) k (α x) (β x))) s x₀ := by
  obtain ⟨g, hg, hgE⟩ := (‹_› : IsContMDiffPseudoRiemannianBundle IB n F E).exists_contMDiff
  have hx₀ : x₀ ∈ (trivializationAt F E x₀).baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  let G : B → PseudoInnerProductSpace ℝ F := fun y ↦
    if hy : y ∈ (trivializationAt F E x₀).baseSet then
      inducedEquiv ((trivializationAt F E x₀).continuousLinearEquivAt ℝ y hy).symm
    else inducedEquiv ((trivializationAt F E x₀).continuousLinearEquivAt ℝ x₀ hx₀).symm
  have hGy (y : B) (hy : y ∈ (trivializationAt F E x₀).baseSet) :
      G y = inducedEquiv ((trivializationAt F E x₀).continuousLinearEquivAt ℝ y hy).symm :=
    dite_eq_left_of_eq_true (eq_true hy)
  have hG : ContMDiffAt IB 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ) n
      (fun y ↦ (id (letI := G y; pseudoInnerSL) : F →L[ℝ] F →L[ℝ] ℝ)) x₀ := by
    refine (contMDiffAt_totalSpace_iff.1 (hg x₀)).2.congr_of_eventuallyEq ?_
    filter_upwards [(trivializationAt F E x₀).open_baseSet.mem_nhds hx₀] with y hy
    rw [hGy y hy]
    exact ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun u' ↦
      (hgE y _ _).trans (trivializationAt_bilinearForm_apply hy (g y) u u').symm
  rw [contMDiffWithinAt_totalSpace_iff] at hα hβ ⊢
  rw [contMDiffWithinAt_hom_bundle] at hb
  simp only [FiberBundle.trivializationAt_continuousAlternatingMap_apply] at hα hβ
  have hP : ContMDiffWithinAt IB 𝓘(ℝ, U) n (fun y ↦ letI := G y; metricPairing
      (ContinuousLinearMap.inCoordinates V 𝒱 (W →L[ℝ] U) (fun x ↦ 𝒲 x →L[ℝ] 𝒰 x) x₀ y x₀ y (b y))
        k (inCoordinates F V x₀ y x₀ y (α y)) (inCoordinates F W x₀ y x₀ y (β y))) s x₀ :=
    contMDiffWithinAt_iff_source.2 (contMDiffWithinAt_iff_contDiffWithinAt.2
      (contDiffWithinAt_metricPairing (g := fun q ↦ G ((extChartAt IB x₀).symm q))
        (contMDiffWithinAt_iff_contDiffWithinAt.1
          (contMDiffWithinAt_iff_source.1 hG.contMDiffWithinAt))
        (contMDiffWithinAt_iff_contDiffWithinAt.1 (contMDiffWithinAt_iff_source.1 hb.2))
        (contMDiffWithinAt_iff_contDiffWithinAt.1 (contMDiffWithinAt_iff_source.1 hα.2))
        (contMDiffWithinAt_iff_contDiffWithinAt.1 (contMDiffWithinAt_iff_source.1 hβ.2))))
  have hV₀ := FiberBundle.mem_baseSet_trivializationAt' (F := V) (E := 𝒱) x₀
  have hW₀ := FiberBundle.mem_baseSet_trivializationAt' (F := W) (E := 𝒲) x₀
  have hU₀ := FiberBundle.mem_baseSet_trivializationAt' (F := U) (E := 𝒰) x₀
  refine ⟨hα.1, hP.congr_of_eventuallyEq ?_ ?_⟩
  · filter_upwards [mem_nhdsWithin_of_mem_nhds
      ((trivializationAt F E x₀).open_baseSet.mem_nhds hx₀), mem_nhdsWithin_of_mem_nhds
      ((trivializationAt V 𝒱 x₀).open_baseSet.mem_nhds hV₀), mem_nhdsWithin_of_mem_nhds
      ((trivializationAt W 𝒲 x₀).open_baseSet.mem_nhds hW₀), mem_nhdsWithin_of_mem_nhds
      ((trivializationAt U 𝒰 x₀).open_baseSet.mem_nhds hU₀)] with y hy hyV hyW hyU
    rw [ContinuousAlternatingMap.inCoordinates_metricPairing hy hyV hyW hyU, hGy y hy]
  · rw [ContinuousAlternatingMap.inCoordinates_metricPairing hx₀ hV₀ hW₀ hU₀, hGy x₀ hx₀]

/-- **The metric pairing of two `C^n` sections of `Λ^k E^* ⊗ 𝒱` and `Λ^k E^* ⊗ 𝒲`** along a
pairing `b : 𝒱 ×_B 𝒲 → 𝒰`, a `C^n` section of `𝒰`: `x ↦ ⟪α x, β x⟫_{b x}`. -/
def Bundle.ContMDiffPseudoRiemannianMetric.metricPairing
    (g : ContMDiffPseudoRiemannianMetric IB n F E) (b : Pairing IB V W U 𝒱 𝒲 𝒰 n)
    (α : Cₛ^n⟮IB; F [⋀^Fin k]→L[ℝ] V, fun x ↦ E x [⋀^Fin k]→L[ℝ] 𝒱 x⟯)
    (β : Cₛ^n⟮IB; F [⋀^Fin k]→L[ℝ] W, fun x ↦ E x [⋀^Fin k]→L[ℝ] 𝒲 x⟯) : Cₛ^n⟮IB; U, 𝒰⟯ where
  toFun x := letI := g.toPseudoInnerProductSpace x; ContinuousAlternatingMap.metricPairing (b x) k
    (α x) (β x)
  contMDiff_toFun x₀ := letI := g.toPseudoInnerProductSpace
    contMDiffWithinAt_univ.1 (contMDiffWithinAt_metricPairing (b.contMDiff x₀).contMDiffWithinAt
      (α.contMDiff x₀).contMDiffWithinAt (β.contMDiff x₀).contMDiffWithinAt)

omit [∀ x, IsTopologicalAddGroup (E x)] in
@[simp]
theorem Bundle.ContMDiffPseudoRiemannianMetric.metricPairing_apply
    (g : ContMDiffPseudoRiemannianMetric IB n F E) (b : Pairing IB V W U 𝒱 𝒲 𝒰 n)
    (α : Cₛ^n⟮IB; F [⋀^Fin k]→L[ℝ] V, fun x ↦ E x [⋀^Fin k]→L[ℝ] 𝒱 x⟯)
    (β : Cₛ^n⟮IB; F [⋀^Fin k]→L[ℝ] W, fun x ↦ E x [⋀^Fin k]→L[ℝ] 𝒲 x⟯) (x : B) :
    g.metricPairing b α β x = letI := g.toPseudoInnerProductSpace x
      ContinuousAlternatingMap.metricPairing (b x) k (α x) (β x) :=
  rfl

/-- **`α ∧ ⋆β = ⟪α, β⟫ vol` on sections**, for a metric and an orientation of the bundle: at each
point the wedge of `α` with the star of `β` is the metric volume form of the fibre times the
pairing section `g.metricPairing b α β`. -/
theorem Bundle.ContMDiffPseudoRiemannianMetric.wedge_hodgeStar_apply
    (g : ContMDiffPseudoRiemannianMetric IB n F E) (b : Pairing IB V W U 𝒱 𝒲 𝒰 n)
    (o : VectorBundleOrientation F E (Fin (finrank ℝ F))) (hkl : l + k = finrank ℝ F)
    (α : Cₛ^n⟮IB; F [⋀^Fin k]→L[ℝ] V, fun x ↦ E x [⋀^Fin k]→L[ℝ] 𝒱 x⟯)
    (β : Cₛ^n⟮IB; F [⋀^Fin k]→L[ℝ] W, fun x ↦ E x [⋀^Fin k]→L[ℝ] 𝒲 x⟯) (y : B) :
    (wedge (b y).toLinearMap₁₂ (VectorBundle.continuous_toLinearMap₁₂ V W U (b y)) (α y)
        (g.hodgeStar (V := W) (𝒱 := 𝒲) o hkl y (β y))).domDomCongr
          (finCongr (by rw [VectorBundle.finrank_eq ℝ F E y]; omega)) =
      (letI := g.toPseudoInnerProductSpace y; volumeForm (Orientation.reindex ℝ (E y)
        (finCongr (VectorBundle.finrank_eq ℝ F E y).symm) (o y))).smulRight
          (g.metricPairing b α β y) :=
  letI := g.toPseudoInnerProductSpace y
  wedge_hodgeStar (b y) (VectorBundle.continuous_toLinearMap₁₂ V W U (b y)) _
    (hkl.trans (VectorBundle.finrank_eq ℝ F E y).symm) (α y) (β y)

end Pairing
