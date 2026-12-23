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
public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo.HodgeStar.Naturality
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

omit [FiniteDimensional ℝ F] [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]
  [∀ x, FiniteDimensional ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E] in
/-- **The star of a function** in degree `l` with `l + 0 = m`: the function times the metric
volume form, reindexed to `Fin l` (`hodgeStar_fin_zero` at `l = m`). -/
theorem ContinuousAlternatingMap.hodgeStar_constOfIsEmpty {E₀ W : Type*} [AddCommGroup E₀]
    [Module ℝ E₀] [TopologicalSpace E₀] [IsTopologicalAddGroup E₀] [ContinuousSMul ℝ E₀]
    [FiniteDimensional ℝ E₀] [PseudoInnerProductSpace ℝ E₀] [AddCommGroup W] [Module ℝ W]
    [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℝ W]
    (o : Orientation ℝ E₀ (Fin (finrank ℝ E₀))) (hl : l + 0 = finrank ℝ E₀) (c : W) :
    hodgeStar o hl (constOfIsEmpty ℝ E₀ (Fin 0) c) =
      ((volumeForm o).domDomCongr (finCongr hl.symm)).smulRight c := by
  have h : l = finrank ℝ E₀ := hl
  subst h
  ext v
  rw [hodgeStar_fin_zero]
  rfl

/-- **The star in coordinates**: in the trivializations at `x₀`, the Hodge star of the fibre over
`y` reads as the star of the metric carried to the model fibre
(`PseudoInnerProductSpace.induced`), for the orientation carried there. -/
theorem ContinuousLinearMap.inCoordinates_hodgeStar [∀ x, PseudoInnerProductSpace ℝ (E x)]
    {x₀ y : B} (hy : y ∈ (trivializationAt F E x₀).baseSet)
    (hy' : y ∈ (trivializationAt V 𝒱 x₀).baseSet) (o : Orientation ℝ (E y) (Fin (finrank ℝ F)))
    (hkl : l + k = finrank ℝ F) :
    inCoordinates (F [⋀^Fin k]→L[ℝ] V) (fun y ↦ E y [⋀^Fin k]→L[ℝ] 𝒱 y)
        (F [⋀^Fin l]→L[ℝ] V) (fun y ↦ E y [⋀^Fin l]→L[ℝ] 𝒱 y) x₀ y x₀ y
        (hodgeStar (F := 𝒱 y)
          (Orientation.reindex ℝ (E y) (finCongr (VectorBundle.finrank_eq ℝ F E y).symm) o)
          (hkl.trans (VectorBundle.finrank_eq ℝ F E y).symm)) =
      letI := induced ((trivializationAt F E x₀).continuousLinearEquivAt ℝ y hy).symm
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
  rw [(letI := induced τ.symm; hodgeStar_map τ (fun v w ↦ by simp)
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
      induced ((trivializationAt F E x₀).continuousLinearEquivAt ℝ y hy).symm
    else induced ((trivializationAt F E x₀).continuousLinearEquivAt ℝ x₀ hx₀).symm
  have hGy (y : B) (hy : y ∈ (trivializationAt F E x₀).baseSet) :
      G y = induced ((trivializationAt F E x₀).continuousLinearEquivAt ℝ y hy).symm :=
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
