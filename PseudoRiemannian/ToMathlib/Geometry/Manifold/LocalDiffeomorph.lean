/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import PseudoRiemannian.ToMathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Restricting a partial diffeomorphism to an open set

The restriction `Φ.restrOpen s hs` of a partial diffeomorphism `Φ` to an open set `s` has source
`Φ.source ∩ s` and the same maps, as `OpenPartialHomeomorph.restrOpen` does for partial
homeomorphisms. Composition with a `C^n` partial diffeomorphism preserves `C^m` regularity,
`m ≤ n`, at points of its source. On a Banach manifold, a map that is `C^n` at an interior point,
`minSmoothness 𝕜 1 ≤ n`, with invertible derivative there, maps the neighbourhood filter of the
point onto that of its image.

## Main definitions

* `PartialDiffeomorph.restrOpen`: the restriction of a partial diffeomorphism to an open set.

## Main statements

* `PartialDiffeomorph.contMDiffAt_comp_iff`: `f ∘ Φ` is `C^m` at `x` iff `f` is `C^m` at `Φ x`.
* `ContMDiffAt.map_nhds_eq_of_isInvertible_mfderiv`,
  `Manifold.image_mem_nhds_of_isInvertible_mfderiv`: a map with invertible derivative at an
  interior point maps neighbourhoods onto neighbourhoods.
-/

open Set Filter
open scoped Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {G : Type*} [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] {n : WithTop ℕ∞}

namespace PartialDiffeomorph

public section

/-- The restriction of a partial diffeomorphism to an open set `s`: source `Φ.source ∩ s`,
target `Φ.target ∩ Φ.symm ⁻¹' s`, and the same maps. -/
@[expose]
def restrOpen (Φ : PartialDiffeomorph I J M N n) (s : Set M) (hs : IsOpen s) :
    PartialDiffeomorph I J M N n where
  __ := Φ.toOpenPartialHomeomorph.restrOpen s hs
  contMDiffOn_toFun := Φ.contMDiffOn_toFun.mono inter_subset_left
  contMDiffOn_invFun := Φ.contMDiffOn_invFun.mono inter_subset_left

variable (Φ : PartialDiffeomorph I J M N n) {s : Set M} (hs : IsOpen s)

@[simp]
theorem restrOpen_source : (Φ.restrOpen s hs).source = Φ.source ∩ s := rfl

@[simp]
theorem restrOpen_target : (Φ.restrOpen s hs).target = Φ.target ∩ Φ.symm ⁻¹' s := rfl

@[simp]
theorem coe_restrOpen : ⇑(Φ.restrOpen s hs) = Φ := rfl

@[simp]
theorem coe_restrOpen_symm : ⇑(Φ.restrOpen s hs).symm = Φ.symm := rfl

/-- Regularity through a partial diffeomorphism: for `x` in the source of a `C^n` partial
diffeomorphism `Φ` and `m ≤ n`, `f ∘ Φ` is `C^m` at `x` exactly when `f` is `C^m` at `Φ x`. -/
theorem contMDiffAt_comp_iff {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
    {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners 𝕜 E'' H''}
    {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H'' M''] {f : N → M''} {x : M}
    (hx : x ∈ Φ.source) {m : WithTop ℕ∞} (hm : m ≤ n) :
    ContMDiffAt I I'' m (f ∘ Φ) x ↔ ContMDiffAt J I'' m f (Φ x) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp x ((Φ.contMDiffOn.contMDiffAt
    (Φ.open_source.mem_nhds hx)).of_le hm)⟩
  have hs : ContMDiffAt J I n Φ.symm (Φ x) :=
    Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds (Φ.map_source hx))
  have hev : (f ∘ Φ) ∘ Φ.symm =ᶠ[𝓝 (Φ x)] f := by
    filter_upwards [Φ.open_target.mem_nhds (Φ.map_source hx)] with z hz
    exact congrArg f (Φ.right_inv hz)
  exact (ContMDiffAt.comp_of_eq h (hs.of_le hm) (Φ.left_inv hx)).congr_of_eventuallyEq hev.symm

end

end PartialDiffeomorph

public section

open Set Filter Topology
open scoped Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners 𝕜 E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-- A map `C^n` at an interior point, with invertible derivative, maps `𝓝 x` onto `𝓝 (f x)`. -/
theorem ContMDiffAt.map_nhds_eq_of_isInvertible_mfderiv [CompleteSpace E] {f : M → M'}
    {x : M} {n : ℕ∞ω} (hf : ContMDiffAt I I' n f x) (hn : minSmoothness 𝕜 1 ≤ n)
    (hx : I.IsInteriorPoint x) (hd : (mfderiv I I' f x).IsInvertible) :
    map f (𝓝 x) = 𝓝 (f x) := by
  obtain ⟨e, he⟩ : ∃ e : E ≃L[𝕜] E', (e : E →L[𝕜] E') = mfderiv I I' f x := hd
  have hr := range_mem_nhds_isInteriorPoint hx
  have hs : HasStrictFDerivAt (writtenInExtChartAt I I' x f) (e : E →L[𝕜] E')
      (extChartAt I x x) := by
    rw [he, (hf.mdifferentiableAt (one_pos.trans_le (le_minSmoothness.trans hn)).ne').mfderiv,
      fderivWithin_of_mem_nhds hr]
    exact ((contMDiffAt_iff.1 hf).2.contDiffAt hr).hasStrictFDerivAt_of_minSmoothness hn
  have hg := hs.map_nhds_eq_of_equiv
  have hmem : range I' ∈ 𝓝 (writtenInExtChartAt I I' x f (extChartAt I x x)) :=
    hg ▸ mem_map.2 (univ_mem' fun y ↦ by simp [writtenInExtChartAt])
  have hev : f =ᶠ[𝓝 x] (extChartAt I' (f x)).symm ∘ writtenInExtChartAt I I' x f ∘
      extChartAt I x := by
    filter_upwards [chart_source_mem_nhds H x,
      (contMDiffAt_iff.1 hf).1.preimage_mem_nhds (chart_source_mem_nhds H' (f x))] with y hy hfy
    simp [writtenInExtChartAt, (chartAt H x).left_inv hy, (chartAt H' (f x)).left_inv hfy]
  rw [map_congr hev, ← map_map, ← map_map, map_extChartAt_nhds, nhdsWithin_eq_nhds.2 hr, hg,
    ← nhdsWithin_eq_nhds.2 hmem]
  simpa [writtenInExtChartAt] using map_extChartAt_symm_nhdsWithin_range (I := I') (f x)

variable (I) in
/-- A map `C¹` near an interior point, with invertible derivative, carries neighbourhoods to
neighbourhoods. -/
theorem Manifold.image_mem_nhds_of_isInvertible_mfderiv [IsRCLikeNormedField 𝕜] [CompleteSpace E]
    {φ : M → M'} {U : Set M} {x : M} (hU : U ∈ 𝓝 x) (hφ : ContMDiffOn I I' 1 φ U)
    (hx : I.IsInteriorPoint x) (hd : (mfderiv I I' φ x).IsInvertible) :
    φ '' U ∈ 𝓝 (φ x) :=
  (hφ.contMDiffAt hU).map_nhds_eq_of_isInvertible_mfderiv (by simp) hx hd ▸ image_mem_map hU

end
