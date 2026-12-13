/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.BumpFunction
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.Defs

/-!
# Timelike vector fields of finite regularity

A cone structure whose timelike cones are nonempty carries a timelike vector field of every
finite regularity the manifold allows: on a σ-compact Hausdorff `C^{n+1}` manifold modelled on a
finite-dimensional space there is a `C^n` section of the tangent bundle with values in the timelike
cones (`ConeStructure.exists_contMDiffSection_mem_timelike`). Near each point a timelike vector,
constant in a trivialization of the tangent bundle, stays timelike, because the timelike cones are
the interior of the cone bundle; a bump covering subordinate to these neighbourhoods glues them.
The sum of the nonnegative bump multiples needs no normalisation: convex cones are closed under
positive scaling and addition, and some summand is nonzero at every point.

## Main statements

* `ConvexCone.sum_mem`: a convex cone contains every nonempty finite sum of its elements.
* `ConeStructure.exists_contMDiffSection_mem_timelike`: a `C^n` timelike vector field on a
  `C^{n+1}` manifold, corners included.

## Implementation notes

The smooth-atlas construction, Mathlib's `exists_contMDiffSection_forall_mem_convex_of_local`,
asks for a `C^∞` manifold, through smooth partitions of unity. Bump functions in coordinates have
the regularity of the atlas (`SmoothBumpFunction.contMDiff_of_le`), and the tangent bundle of a
`C^{n+1}` manifold is a `C^n` vector bundle, so the selection holds at finite regularity.
-/

@[expose] public section

open Set Function Bundle
open scoped Manifold ContDiff Topology

/-- A convex cone contains every nonempty finite sum of its elements. A cone without `0`, such as
a blunt one, contains no empty sum. -/
theorem ConvexCone.sum_mem {𝕜 F ι : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid F]
    [SMul 𝕜 F] {K : ConvexCone 𝕜 F} {t : Finset ι} {g : ι → F} (ht : t.Nonempty)
    (hg : ∀ i ∈ t, g i ∈ K) : ∑ i ∈ t, g i ∈ K := by
  induction ht using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hg a (by simp)
  | cons a t ha ht ih =>
    rw [Finset.sum_cons]
    exact K.add_mem (hg a (by simp)) (ih fun i hi ↦ hg i (by simp [hi]))

/-- A convex cone contains a finitely supported sum of vectors that lie in it wherever they are
nonzero, when one of them lies in it. -/
theorem ConvexCone.finsum_mem {𝕜 F ι : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid F]
    [SMul 𝕜 F] {K : ConvexCone 𝕜 F} {g : ι → F} (hfin : (support g).Finite)
    (hg : ∀ i, g i ≠ 0 → g i ∈ K) (hne : ∃ i, g i ∈ K) : ∑ᶠ i, g i ∈ K := by
  rw [finsum_eq_sum g hfin]
  rcases hfin.toFinset.eq_empty_or_nonempty with h | h
  · obtain ⟨i, hi⟩ := hne
    rw [h, Finset.sum_empty]
    have hgi : g i = 0 := by
      by_contra hgi
      have : i ∈ hfin.toFinset := hfin.mem_toFinset.2 hgi
      simp [h] at this
    exact hgi ▸ hi
  exact K.sum_mem h fun i hi ↦ hg i (hfin.mem_toFinset.1 hi)

namespace Manifold.ConeStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {C : ConeStructure I M}

/-- **Timelike vector fields of finite regularity.** On a σ-compact Hausdorff `C^{n+1}` manifold
modelled on a finite-dimensional space, corners included, a cone structure with nonempty timelike
cones has a `C^n` timelike vector field. Beats Mathlib's smooth-atlas selection
`exists_contMDiffSection_forall_mem_convex_of_local` by asking a `C^{n+1}` atlas only. -/
theorem exists_contMDiffSection_mem_timelike [FiniteDimensional ℝ E] [T2Space M]
    [SigmaCompactSpace M] {n : ℕ∞} [IsManifold I (n + 1) M]
    (hne : ∀ x, (C.timelike.cone x : Set (TangentSpace I x)).Nonempty) :
    ∃ V : Cₛ^n⟮I; E, TangentSpace I⟯, ∀ x, V x ∈ C.timelike.cone x := by
  have := TangentBundle.contMDiffVectorBundle (I := I) (M := M) (n := n)
  have : IsManifold I n M := .of_le (n := n + 1) le_self_add
  choose w hw using hne
  set e : M → Trivialization E (TotalSpace.proj : TangentBundle I M → M) :=
    fun y ↦ trivializationAt E (TangentSpace I) y
  set s : M → Π z : M, TangentSpace I z := fun y z ↦ (e y).symm z (e y ⟨y, w y⟩).2
  have hs : ∀ y, ContMDiffOn I (I.prod 𝓘(ℝ, E)) n (fun z ↦ TotalSpace.mk' E z (s y z))
      (e y).baseSet := fun y ↦
    (e y).contMDiffOn_section_baseSet_iff.2 (contMDiffOn_const.congr fun z hz ↦ by
      simp only [s]
      rw [(e y).apply_mk_symm hz])
  have hy : ∀ y, y ∈ (e y).baseSet := fun y ↦ FiberBundle.mem_baseSet_trivializationAt' y
  have hU : ∀ y, {z | z ∈ (e y).baseSet ∧ s y z ∈ C.timelike.cone z} ∈ 𝓝 y := fun y ↦ by
    have hc : ContinuousAt (fun z ↦ (⟨z, s y z⟩ : TangentBundle I M)) y :=
      (hs y).continuousOn.continuousAt ((e y).open_baseSet.mem_nhds (hy y))
    have hsy : s y y = w y := (e y).symm_apply_apply_mk (hy y) (w y)
    have hint : (⟨y, s y y⟩ : TangentBundle I M) ∈ interior C.totalSet := by
      rw [hsy]
      exact hw y
    filter_upwards [hc.preimage_mem_nhds (isOpen_interior.mem_nhds hint),
      (e y).open_baseSet.mem_nhds (hy y)] with z hz hz'
    exact ⟨hz', hz⟩
  obtain ⟨ι, f, hf⟩ := SmoothBumpCovering.exists_isSubordinate I isClosed_univ fun y _ ↦ hU y
  refine ⟨⟨fun z ↦ ∑ᶠ i, f i z • s (f.c i) z, ContMDiff.finsum_section_of_locallyFinite
    (f.locallyFinite.subset fun i z hz ↦ mem_support.2 fun h0 ↦ hz (by simp [h0]))
    fun i ↦ ContMDiffOn.smul_section_of_tsupport
      ((f i).contMDiff_of_le (n := n) (WithTop.coe_le_coe.2 le_top)).contMDiffOn
      (e (f.c i)).open_baseSet
      ((hf i).trans fun z hz ↦ hz.1) (hs (f.c i))⟩, fun z ↦ ?_⟩
  refine ConvexCone.finsum_mem ((f.locallyFinite.point_finite z).subset fun i hi ↦
    mem_support.2 fun h0 ↦ hi (by simp [h0])) (fun i hi ↦ ?_)
    ⟨f.ind z (mem_univ z), ?_⟩
  · have hz : z ∈ support (f i) := mem_support.2 fun h0 ↦ hi (by simp [h0])
    exact (C.timelike.cone z).smul_mem ((f i).nonneg.lt_of_ne' hz)
      ((hf i) (subset_tsupport _ hz)).2
  · have h1 := (f.eventuallyEq_one z (mem_univ z)).self_of_nhds
    rw [h1, Pi.one_apply, one_smul]
    exact ((hf _) (subset_tsupport _ (by rw [mem_support, h1]; exact one_ne_zero))).2

end Manifold.ConeStructure
