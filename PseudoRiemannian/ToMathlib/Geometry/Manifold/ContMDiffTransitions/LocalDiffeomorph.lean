/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Algebra.SMul
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.HasGroupoid.MaximalAtlas
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Instances.Quotient
-- `IsLocalDiffeomorphAt` is not exposed at this pin: `isLocalDiffeomorphAt_iff` reads its body
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Étale maps and quotient manifolds

A map `f : M → M'` with a `C^m` local section through every point of `M'` has the universal
property of a quotient (Bourbaki, *Variétés* 5.9.1 (iv), 5.9.5): `φ : M' → N` is `C^m` iff `φ ∘ f`
is, and a `C^m` map constant on the fibres of `f` factors through `f` uniquely. Submersions and
surjective local diffeomorphisms supply the sections; the étale statements below are its instances.

For a local homeomorphism `f` with `C^n` transitions (`ContMDiffTransitions`) and a right inverse
`g`, the pushed-forward structure `hf.chartedSpaceOfRightInverse hg` makes `f` a local
diffeomorphism, and its maximal atlas does not depend on `g`; conversely a local diffeomorphism
has `C^n` transitions, and every structure on `M'` making `f` a local diffeomorphism has the
maximal atlas of the pushed-forward one (5.9.5, "une structure et une seule"). A principal
covering `IsQuotientCoveringMap f G` of a `C^n` action has `C^n` transitions: orbit spaces and the
quotients `V ⧸ Λ` by discrete subgroups are its instances.

## Main definitions

* `OpenPartialHomeomorph.toPartialDiffeomorph`: a chart of the maximal atlas as a partial
  diffeomorphism onto its image in the model.

## Main statements

* `ContMDiffAt.of_comp_of_section`, `contMDiff_comp_iff_of_forall_section`,
  `existsUnique_comp_eq_of_forall_section`: the universal property from local sections.
* `IsLocalDiffeomorphAt.contMDiffAt_comp_iff`, `IsLocalDiffeomorph.contMDiff_comp_iff`,
  `IsLocalDiffeomorph.existsUnique_comp_eq`: the étale case, two models.
* `IsLocalDiffeomorph.comp`: composites of local diffeomorphisms.
* `IsLocalDiffeomorph.contMDiffTransitions`: a local diffeomorphism has `C^n` transitions.
* `IsLocalHomeomorph.isLocalDiffeomorph_of_rightInverse`, `IsLocalHomeomorph.isLocalDiffeomorph`:
  `f` is a local diffeomorphism for the pushed-forward structure.
* `IsLocalHomeomorph.maximalAtlas_chartedSpaceOfRightInverse_eq`: the maximal atlas does not
  depend on the right inverse.
* `IsLocalDiffeomorph.maximalAtlas_chartedSpaceOfRightInverse_eq`: it is the maximal atlas of any
  structure making `f` a local diffeomorphism.
* `IsQuotientCoveringMap.contMDiffTransitions`, `MulAction.isLocalDiffeomorph_quotientMk`,
  `AddSubgroup.isManifold_quotient`: principal coverings, orbit spaces, `V ⧸ Λ`.

## Implementation notes

`IsLocalDiffeomorphAt` is not exposed at this pin; `isLocalDiffeomorphAt_iff` states its body, so
that the other files destructure and build it through that lemma.

Only `chartAt` of the pushed-forward structure depends on the right inverse; no statement here
reads it, so they all hold for the charted space instance on `orbitRel.Quotient G M` whichever
right inverse it uses (`MulAction.maximalAtlas_chartedSpaceOfRightInverse_out_eq`).

## References

* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 5.8.1,
  5.9.1 (iv), 5.9.5.
* S. Lang, *Fundamentals of Differential Geometry*, II §2.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology Manifold ContDiff

section Section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners 𝕜 E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] {H'' : Type*} [TopologicalSpace H'']
  {J : ModelWithCorners 𝕜 E'' H''} {N : Type*} [TopologicalSpace N] [ChartedSpace H'' N]
  {f : M → M'} {φ : M' → N} {m n : ℕ∞ω}

/-- A local diffeomorphism at `x` is a partial diffeomorphism near `x`: the body of
`IsLocalDiffeomorphAt`. -/
theorem isLocalDiffeomorphAt_iff {x : M} :
    IsLocalDiffeomorphAt I I' n f x ↔
      ∃ Φ : PartialDiffeomorph I I' M M' n, x ∈ Φ.source ∧ EqOn f Φ Φ.source :=
  Iff.rfl

/-- **Regularity descends along a local section** (Bourbaki 5.9.1 (iv)): if `s` is `C^m` at `y`
and a right inverse of `f` near `y`, then `φ` is `C^m` at `y` as soon as `φ ∘ f` is `C^m` at
`s y`. -/
theorem ContMDiffAt.of_comp_of_section {s : M' → M} {y : M'} (hs : ContMDiffAt I' I m s y)
    (hfs : f ∘ s =ᶠ[𝓝 y] id) (hφ : ContMDiffAt I J m (φ ∘ f) (s y)) :
    ContMDiffAt I' J m φ y :=
  (hφ.comp y hs).congr_of_eventuallyEq (hfs.mono fun _ hz ↦ congrArg φ hz.symm)

/-- Through a map with a `C^m` local section at every point, `φ` is `C^m` as soon as `φ ∘ f`
is. -/
theorem ContMDiff.of_comp_of_forall_section
    (hs : ∀ y, ∃ s : M' → M, ContMDiffAt I' I m s y ∧ f ∘ s =ᶠ[𝓝 y] id)
    (hφ : ContMDiff I J m (φ ∘ f)) : ContMDiff I' J m φ := fun y ↦
  (hs y).elim fun _ h ↦ h.1.of_comp_of_section h.2 (hφ _)

/-- **The universal property** (Bourbaki 5.9.5) of a `C^m` map with a `C^m` local section at every
point: `φ` is `C^m` iff `φ ∘ f` is. -/
theorem contMDiff_comp_iff_of_forall_section (hf : ContMDiff I I' m f)
    (hs : ∀ y, ∃ s : M' → M, ContMDiffAt I' I m s y ∧ f ∘ s =ᶠ[𝓝 y] id) :
    ContMDiff I J m (φ ∘ f) ↔ ContMDiff I' J m φ :=
  ⟨ContMDiff.of_comp_of_forall_section hs, fun h ↦ h.comp hf⟩

/-- **Descent of maps**: through a map with a `C^m` local section at every point, a `C^m` map
constant on the fibres of `f` is `φ ∘ f` for exactly one `φ`, and that `φ` is `C^m`. -/
theorem existsUnique_comp_eq_of_forall_section
    (hs : ∀ y, ∃ s : M' → M, ContMDiffAt I' I m s y ∧ f ∘ s =ᶠ[𝓝 y] id) {ψ : M → N}
    (hψ : ContMDiff I J m ψ) (hψf : Function.FactorsThrough ψ f) :
    ∃! φ : M' → N, φ ∘ f = ψ ∧ ContMDiff I' J m φ := by
  have hsurj : f.Surjective := fun y ↦ (hs y).elim fun s h ↦ ⟨s y, h.2.self_of_nhds⟩
  obtain ⟨g, hg⟩ := hsurj.hasRightInverse
  have hφ : (ψ ∘ g) ∘ f = ψ := funext fun x ↦ hψf (hg (f x))
  exact ⟨ψ ∘ g, ⟨hφ, ContMDiff.of_comp_of_forall_section hs (by rw [hφ]; exact hψ)⟩,
    fun _ h ↦ hsurj.injective_comp_right (h.1.trans hφ.symm)⟩

/-- **The universal property at a point** through a `C^n` local diffeomorphism at `x`, `m ≤ n`. -/
theorem IsLocalDiffeomorphAt.contMDiffAt_comp_iff {x : M} (hf : IsLocalDiffeomorphAt I I' n f x)
    (hm : m ≤ n) : ContMDiffAt I J m (φ ∘ f) x ↔ ContMDiffAt I' J m φ (f x) := by
  refine ⟨fun h ↦ (hf.contMDiffAt_localInverse.of_le hm).of_comp_of_section
    hf.localInverse_eventuallyEq_right ?_, fun h ↦ h.comp x (hf.contMDiffAt.of_le hm)⟩
  rwa [hf.localInverse_left_inv hf.localInverse_mem_target]

/-- A surjective `C^n` local diffeomorphism has a `C^m` local section at every point, `m ≤ n`. -/
theorem IsLocalDiffeomorph.exists_contMDiffAt_section (hf : IsLocalDiffeomorph I I' n f)
    (hsurj : f.Surjective) (hm : m ≤ n) (y : M') :
    ∃ s : M' → M, ContMDiffAt I' I m s y ∧ f ∘ s =ᶠ[𝓝 y] id := by
  obtain ⟨x, rfl⟩ := hsurj y
  exact ⟨(hf x).localInverse, (hf x).contMDiffAt_localInverse.of_le hm,
    (hf x).localInverse_eventuallyEq_right⟩

/-- **The universal property** (Bourbaki 5.9.5, étale case): through a surjective `C^n` local
diffeomorphism, `φ` is `C^m` iff `φ ∘ f` is, `m ≤ n`. -/
theorem IsLocalDiffeomorph.contMDiff_comp_iff (hf : IsLocalDiffeomorph I I' n f)
    (hsurj : f.Surjective) (hm : m ≤ n) : ContMDiff I J m (φ ∘ f) ↔ ContMDiff I' J m φ :=
  contMDiff_comp_iff_of_forall_section (hf.contMDiff.of_le hm)
    (hf.exists_contMDiffAt_section hsurj hm)

/-- **Descent of maps** through a surjective `C^n` local diffeomorphism, `m ≤ n`. -/
theorem IsLocalDiffeomorph.existsUnique_comp_eq (hf : IsLocalDiffeomorph I I' n f)
    (hsurj : f.Surjective) (hm : m ≤ n) {ψ : M → N} (hψ : ContMDiff I J m ψ)
    (hψf : Function.FactorsThrough ψ f) : ∃! φ : M' → N, φ ∘ f = ψ ∧ ContMDiff I' J m φ :=
  existsUnique_comp_eq_of_forall_section (hf.exists_contMDiffAt_section hsurj hm) hψ hψf

/-- A composite of local diffeomorphisms is a local diffeomorphism. -/
theorem IsLocalDiffeomorph.comp {g : M' → N} (hg : IsLocalDiffeomorph I' J n g)
    (hf : IsLocalDiffeomorph I I' n f) : IsLocalDiffeomorph I J n (g ∘ f) :=
  fun x ↦ IsLocalDiffeomorphAt.comp (K := J) (P := N) (hf x) (hg (f x))

/-- **The converse of the quotient construction**: a `C^n` local diffeomorphism has `C^n`
transitions. -/
theorem IsLocalDiffeomorph.contMDiffTransitions (hf : IsLocalDiffeomorph I I' n f) :
    ContMDiffTransitions I n f := by
  intro x y hxy
  obtain ⟨Φ, hy, heq⟩ := isLocalDiffeomorphAt_iff.1 (hf y)
  have hfx : f x ∈ Φ.target := by
    rw [hxy, heq hy]
    exact Φ.map_source hy
  refine ⟨Φ.symm ∘ f, ?_, (Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds hfx)).comp x
    (hf.contMDiff x), ?_⟩
  · rw [Function.comp_apply, hxy, heq hy]
    exact Φ.toPartialEquiv.left_inv hy
  · filter_upwards [(hf.contMDiff x).continuousAt.preimage_mem_nhds
      (Φ.open_target.mem_nhds hfx)] with z hz
    exact (heq (Φ.toPartialEquiv.map_target hz)).trans (Φ.toPartialEquiv.right_inv hz)

/-- The local inverses of a `C^n` local diffeomorphism are `C^n` on their source. -/
theorem IsLocalDiffeomorph.contMDiffOn_localInverseAt (hf : IsLocalDiffeomorph I I' n f)
    (x : M) : ContMDiffOn I' I n (hf.isLocalHomeomorph.localInverseAt x)
      (hf.isLocalHomeomorph.localInverseAt x).source := by
  set lx := hf.isLocalHomeomorph.localInverseAt x
  intro w hw
  obtain ⟨Φ, hp, heq⟩ := isLocalDiffeomorphAt_iff.1 (hf (lx w))
  have hfp : f (lx w) = w := hf.isLocalHomeomorph.apply_localInverseAt_of_mem hw
  have hwt : w ∈ Φ.target := hfp ▸ heq hp ▸ Φ.map_source hp
  have hΦw : Φ.symm w ∈ lx.target := by
    rw [← hfp, heq hp]
    convert lx.map_source hw using 1
    exact Φ.toPartialEquiv.left_inv hp
  have hΦ : ContMDiffAt I' I n Φ.symm w :=
    Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds hwt)
  refine (hΦ.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [lx.open_source.mem_nhds hw, Φ.open_target.mem_nhds hwt,
    (lx.continuousAt hw).preimage_mem_nhds (lx.open_target.mem_nhds (lx.map_source hw)),
    hΦ.continuousAt.preimage_mem_nhds (lx.open_target.mem_nhds hΦw)] with w' hw' hw't hlt hΦt
  refine hf.isLocalHomeomorph.injOn_localInverseAt_target hlt hΦt ?_
  rw [hf.isLocalHomeomorph.apply_localInverseAt_of_mem hw']
  exact ((heq (Φ.toPartialEquiv.map_target hw't)).trans (Φ.toPartialEquiv.right_inv hw't)).symm

end Section

section Atlas

variable {M : Type*} [TopologicalSpace M]
  {H : Type*} [TopologicalSpace H] [ChartedSpace H M]
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
  {M' : Type*} [TopologicalSpace M']
  {f : M → M'} {g : M' → M}

/-- A chart of the maximal atlas, as a partial diffeomorphism onto its image in the model. -/
def OpenPartialHomeomorph.toPartialDiffeomorph {φ : OpenPartialHomeomorph M H}
    (hφ : φ ∈ IsManifold.maximalAtlas I n M) : PartialDiffeomorph I I M H n where
  toPartialEquiv := φ.toPartialEquiv
  open_source := φ.open_source
  open_target := φ.open_target
  contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas hφ
  contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas hφ

@[simp]
theorem OpenPartialHomeomorph.coe_toPartialDiffeomorph {φ : OpenPartialHomeomorph M H}
    (hφ : φ ∈ IsManifold.maximalAtlas I n M) : ⇑(φ.toPartialDiffeomorph hφ) = φ :=
  rfl

@[simp]
theorem OpenPartialHomeomorph.coe_toPartialDiffeomorph_symm {φ : OpenPartialHomeomorph M H}
    (hφ : φ ∈ IsManifold.maximalAtlas I n M) : ⇑(φ.toPartialDiffeomorph hφ).symm = φ.symm :=
  rfl

@[simp]
theorem OpenPartialHomeomorph.toPartialDiffeomorph_source {φ : OpenPartialHomeomorph M H}
    (hφ : φ ∈ IsManifold.maximalAtlas I n M) : (φ.toPartialDiffeomorph hφ).source = φ.source :=
  rfl

namespace IsLocalHomeomorph

/-- The pushed-forward atlas contains every local inverse of `f` followed by every chart of the
maximal atlas of `M`, not only those at the points `g y`. -/
theorem localInverseAt_trans_mem_maximalAtlas [IsManifold I n M]
    (hf : IsLocalHomeomorph f) (hg : Function.RightInverse g f) (h : ContMDiffTransitions I n f)
    (x : M) {φ : OpenPartialHomeomorph M H} (hφ : φ ∈ IsManifold.maximalAtlas I n M) :
    letI : ChartedSpace H M' := hf.chartedSpaceOfRightInverse hg
    (hf.localInverseAt x).trans φ ∈ IsManifold.maximalAtlas I n M' := by
  let : ChartedSpace H M' := hf.chartedSpaceOfRightInverse hg
  rw [IsManifold.maximalAtlas, mem_maximalAtlas_iff]
  rintro - ⟨y, rfl⟩
  constructor
  · rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, φ.symm.trans_assoc,
      ← (hf.localInverseAt x).symm.trans_assoc]
    exact symm_trans_trans_mem_contDiffGroupoid_of_contMDiffOn hφ
      (IsManifold.chart_mem_maximalAtlas _)
      (hf.contMDiffOn_localInverseAt_symm_trans h _ _)
      (hf.contMDiffOn_localInverseAt_symm_trans h _ _)
  · rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      (chartAt H (g y)).symm.trans_assoc, ← (hf.localInverseAt (g y)).symm.trans_assoc]
    exact symm_trans_trans_mem_contDiffGroupoid_of_contMDiffOn
      (IsManifold.chart_mem_maximalAtlas _) hφ
      (hf.contMDiffOn_localInverseAt_symm_trans h _ _)
      (hf.contMDiffOn_localInverseAt_symm_trans h _ _)

/-- **`f` is a local diffeomorphism** for the pushed-forward structure. -/
theorem isLocalDiffeomorph_of_rightInverse [IsManifold I n M]
    (hf : IsLocalHomeomorph f) (hg : Function.RightInverse g f) (h : ContMDiffTransitions I n f) :
    letI : ChartedSpace H M' := hf.chartedSpaceOfRightInverse hg
    IsLocalDiffeomorph I I n f := by
  let : ChartedSpace H M' := hf.chartedSpaceOfRightInverse hg
  intro x
  have hx : chartAt H x ∈ IsManifold.maximalAtlas I n M := IsManifold.chart_mem_maximalAtlas x
  refine isLocalDiffeomorphAt_iff.2 ⟨(OpenPartialHomeomorph.toPartialDiffeomorph hx).trans
    (OpenPartialHomeomorph.toPartialDiffeomorph
      (hf.localInverseAt_trans_mem_maximalAtlas hg h x hx)).symm, ⟨mem_chart_source H x, ?_⟩, ?_⟩
  · have ht : chartAt H x x ∈ ((hf.localInverseAt x).trans (chartAt H x)).target := by
      rw [OpenPartialHomeomorph.trans_target]
      exact ⟨(chartAt H x).map_source (mem_chart_source H x), by
        simp [(chartAt H x).left_inv (mem_chart_source H x)]⟩
    exact ht
  · intro z hz
    have hz' : f z = ((hf.localInverseAt x).trans (chartAt H x)).symm (chartAt H x z) := by
      rw [OpenPartialHomeomorph.coe_trans_symm, Function.comp_apply, (chartAt H x).left_inv hz.1,
        hf.localInverseAt_symm]
    exact hz'

/-- **`f` is a local diffeomorphism** for the pushed-forward structure of a surjection. -/
theorem isLocalDiffeomorph [IsManifold I n M]
    (hf : IsLocalHomeomorph f) (hf' : f.Surjective) (h : ContMDiffTransitions I n f) :
    letI : ChartedSpace H M' := hf.chartedSpace hf'
    IsLocalDiffeomorph I I n f :=
  hf.isLocalDiffeomorph_of_rightInverse _ h

/-- **The maximal atlas does not depend on the right inverse** (Bourbaki 5.9.5). -/
theorem maximalAtlas_chartedSpaceOfRightInverse_eq [IsManifold I n M]
    (hf : IsLocalHomeomorph f) {g g' : M' → M} (hg : Function.RightInverse g f)
    (hg' : Function.RightInverse g' f) (h : ContMDiffTransitions I n f) :
    @IsManifold.maximalAtlas 𝕜 _ E _ _ H _ I n M' _ (hf.chartedSpaceOfRightInverse hg) =
      @IsManifold.maximalAtlas 𝕜 _ E _ _ H _ I n M' _ (hf.chartedSpaceOfRightInverse hg') := by
  refine StructureGroupoid.maximalAtlas_eq_of_atlas_subset _ _ _
    (hf.isManifold_of_rightInverse hg h).toHasGroupoid
    (hf.isManifold_of_rightInverse hg' h).toHasGroupoid ?_
  rintro - ⟨y, rfl⟩
  exact hf.localInverseAt_trans_mem_maximalAtlas hg' h _ (IsManifold.chart_mem_maximalAtlas _)

end IsLocalHomeomorph

variable [ChartedSpace H M']

/-- **Uniqueness** (Bourbaki 5.8.1, 5.9.5): for every structure on `M'` making `f` a `C^n` local
diffeomorphism, every local inverse of `f` followed by a chart of the maximal atlas of `M` lies in
its maximal atlas. -/
theorem IsLocalDiffeomorph.localInverseAt_trans_mem_maximalAtlas [IsManifold I n M']
    (hf : IsLocalDiffeomorph I I n f) (x : M)
    {φ : OpenPartialHomeomorph M H} (hφ : φ ∈ IsManifold.maximalAtlas I n M) :
    (hf.isLocalHomeomorph.localInverseAt x).trans φ ∈ IsManifold.maximalAtlas I n M' := by
  rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
  refine ⟨(contMDiffOn_of_mem_maximalAtlas hφ).comp
    ((hf.contMDiffOn_localInverseAt x).mono fun _ h ↦ h.1) fun _ h ↦ h.2, ?_⟩
  rw [OpenPartialHomeomorph.coe_trans_symm, hf.isLocalHomeomorph.localInverseAt_symm]
  exact (hf.contMDiff.contMDiffOn (s := univ)).comp
    ((contMDiffOn_symm_of_mem_maximalAtlas hφ).mono fun _ h ↦ h.1) fun _ _ ↦ mem_univ _

/-- **Uniqueness of the quotient structure** (Bourbaki 5.9.5, "une structure et une seule"): the
pushed-forward structure has the maximal atlas of every structure on `M'` making `f` a `C^n` local
diffeomorphism. -/
theorem IsLocalDiffeomorph.maximalAtlas_chartedSpaceOfRightInverse_eq [IsManifold I n M]
    [IsManifold I n M'] (hf : IsLocalDiffeomorph I I n f) (hg : Function.RightInverse g f) :
    @IsManifold.maximalAtlas 𝕜 _ E _ _ H _ I n M' _
        (hf.isLocalHomeomorph.chartedSpaceOfRightInverse hg) =
      IsManifold.maximalAtlas I n M' := by
  refine StructureGroupoid.maximalAtlas_eq_of_atlas_subset _ _ _
    (hf.isLocalHomeomorph.isManifold_of_rightInverse hg hf.contMDiffTransitions).toHasGroupoid
    IsManifold.toHasGroupoid ?_
  rintro - ⟨y, rfl⟩
  exact hf.localInverseAt_trans_mem_maximalAtlas _ (IsManifold.chart_mem_maximalAtlas _)

end Atlas

section Covering

variable {M : Type*} [TopologicalSpace M]
  {H : Type*} [TopologicalSpace H] [ChartedSpace H M]
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
  {M' : Type*} [TopologicalSpace M'] {f : M → M'}

/-- **The transitions of a principal covering** of a `C^n` action are `C^n`: orbit spaces,
`V ⧸ Λ` and every quotient by a deck group are instances. -/
@[to_additive /-- **The transitions of a principal covering** of a `C^n` additive action are
`C^n`. -/]
theorem IsQuotientCoveringMap.contMDiffTransitions {G : Type*} [Group G] [MulAction G M]
    [ContMDiffConstSMul I n G M] (hf : IsQuotientCoveringMap f G) : ContMDiffTransitions I n f := by
  intro x y hxy
  obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.1 (hf.apply_eq_iff_mem_orbit.1 hxy.symm)
  exact ⟨(g • ·), rfl, (contMDiff_const_smul g).contMDiffAt,
    Eventually.of_forall fun _ ↦ hf.map_smul g⟩

namespace MulAction

variable {G : Type*} [Group G] [MulAction G M] [ContMDiffConstSMul I n G M]
  [ProperlyDiscontinuousSMul G M] [ContinuousConstSMul G M] [IsCancelSMul G M]
  [T2Space M] [LocallyCompactSpace M] [IsManifold I n M]

/-- The orbit map of a free, properly discontinuous `C^n` action is a `C^n` local
diffeomorphism. -/
@[to_additive /-- The orbit map of a free, properly discontinuous `C^n` additive action is a
`C^n` local diffeomorphism. -/]
theorem isLocalDiffeomorph_quotientMk :
    IsLocalDiffeomorph I I n (Quotient.mk (orbitRel G M)) :=
  isLocalHomeomorph_quotientMk_of_properlyDiscontinuousSMul.isLocalDiffeomorph
    Quotient.mk_surjective contMDiffTransitions_quotientMk

/-- The charted space of `orbitRel.Quotient G M` pushed forward by `Quotient.out` has the maximal
atlas of the instance. -/
@[to_additive /-- The charted space of `orbitRel.Quotient G M` pushed forward by `Quotient.out`
has the maximal atlas of the instance. -/]
theorem maximalAtlas_chartedSpaceOfRightInverse_out_eq :
    @IsManifold.maximalAtlas 𝕜 _ E _ _ H _ I n (orbitRel.Quotient G M) _
        (isLocalHomeomorph_quotientMk_of_properlyDiscontinuousSMul.chartedSpaceOfRightInverse
          Quotient.out_eq) =
      IsManifold.maximalAtlas I n (orbitRel.Quotient G M) :=
  isLocalDiffeomorph_quotientMk.maximalAtlas_chartedSpaceOfRightInverse_eq Quotient.out_eq

end MulAction

end Covering

section Torus

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {V : Type*} [NormedAddCommGroup V]
  [NormedSpace 𝕜 V] (Λ : AddSubgroup V)

/-- The translations of a normed space are analytic; a subgroup acts by its translations. -/
instance {n : ℕ∞ω} : ContMDiffConstVAdd 𝓘(𝕜, V) n V V where
  contMDiff_const_vadd _ := (contDiff_const.add contDiff_id).contMDiff

/-- **`V ⧸ Λ` is an analytic manifold** for a discrete subgroup `Λ`, on Mathlib's quotient type
(the one `AddCircle` is), over any nontrivially normed field. -/
theorem AddSubgroup.isManifold_quotient (hΛ : IsDiscrete (Λ : Set V)) :
    letI := (Λ.isAddQuotientCoveringMap_of_comm hΛ).isLocalHomeomorph.chartedSpace (H := V)
      QuotientAddGroup.mk_surjective
    IsManifold 𝓘(𝕜, V) ω (V ⧸ Λ) :=
  (Λ.isAddQuotientCoveringMap_of_comm hΛ).isLocalHomeomorph.isManifold (H := V)
    QuotientAddGroup.mk_surjective (Λ.isAddQuotientCoveringMap_of_comm hΛ).contMDiffTransitions

end Torus
