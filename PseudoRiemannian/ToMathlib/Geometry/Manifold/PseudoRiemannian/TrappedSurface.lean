/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.SubmanifoldExpansion
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.TimeOrientation
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivitaSmooth

/-!
# Spacelike immersions, future null normals and trapped surfaces

A **spacelike immersion** `ι : N → M` into a pseudo-Riemannian manifold is a map whose pullback
form `ι^* g` is negative definite: every nonzero tangent vector of `N` goes to a spacelike vector
(`⟪v, v⟫ < 0` in the signature `(+, -, …, -)`). The pullback form is then a metric on `N`
(`IsSpacelikeImmersion.metric`), for which `ι` is an isometric immersion.

For a time orientation of a Lorentzian `M`, a **future null normal** of `ι` at `p` is a vector of
`T_{ι p} M` in the future causal cone, null, and orthogonal to `dι (T_p N)`. A **closed future
trapped surface** (O'Neill, Definition 14.60) is a compact, nonempty, boundaryless `N` of
codimension two, immersed spacelike, whose expansion `θ_p(k)`
(`PseudoRiemannian.IsIsometricImmersion.nullExpansion`) for the induced metric and the
Levi-Civita connection of `M` is negative along every future null normal.

For a connection `∇` on `TM`, the future null normals normalized by `θ_p(k) = -dim N` form a
**compact** subset of the pullback bundle `ι^* TM` whenever `N` is compact and the expansion of
`∇` vanishes along no future null normal (`TimeOrientation.isCompact_normalizedFutureNullNormals`);
a future null normal of negative expansion has a unique positive multiple among them. Compactness
uses a `C²` immersion, a `C⁰` metric and a `C⁰` connection, in every codimension, and Hausdorff
`M` and `N`. For a closed future trapped surface and the Levi-Civita connection this is the
compactness used by Penrose's theorem.

## Main definitions

* `PseudoRiemannian.IsSpacelikeImmersion J I r ι`: a `C^r` map with negative definite `ι^* g`.
* `PseudoRiemannian.IsSpacelikeImmersion.metric`: the induced metric `ι^* g`.
* `PseudoRiemannian.TimeOrientation.IsFutureNullNormal`: a future null normal at a point.
* `PseudoRiemannian.TimeOrientation.IsClosedFutureTrappedSurface`: a closed future trapped
  surface.
* `PseudoRiemannian.TimeOrientation.normalizedFutureNullNormals`: the future null normals with
  `θ_p(k) = -dim N`, a subset of the pullback bundle `ι^* TM`.

## Main statements

* `PseudoRiemannian.IsSpacelikeImmersion.isIsometricImmersion`: `ι` is an isometric immersion
  for the induced metric.
* `PseudoRiemannian.TimeOrientation.existsUnique_pos_smul_mem_normalizedFutureNullNormals`: every
  future null normal of negative expansion has a unique normalized positive multiple.
* `PseudoRiemannian.TimeOrientation.isCompact_normalizedFutureNullNormals`: **the normalized
  future null normals of a compact immersion with negative expansion form a compact set.**
* `TimeOrientation.IsClosedFutureTrappedSurface.isCompact_normalizedFutureNullNormals`: the case of
  a closed future trapped surface.

Differs from PaperLib's `IsClosedTrappedSurface` in fixing the Levi-Civita connection where theirs
takes an arbitrary connection, in quantifying over pointwise future null normals where theirs takes
an ordered global null pair, and in allowing immersions where theirs requires an embedding; the
compactness theorem needs neither codimension two nor a boundaryless source.

## Conventions

The signature is `(+, -, …, -)`: timelike vectors have `0 < ⟪v, v⟫`, spacelike ones `⟪v, v⟫ < 0`.
O'Neill uses `(-, +, …, +)`; his statements transfer by `g ↦ -g`.

## References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Chapter 14 (Definition 14.60 and Theorem 14.61).
* Michael Kunzinger, Roland Steinbauer, James A. Vickers, *The Penrose singularity theorem in
  regularity C^{1,1}*, Classical Quantum Gravity 32 (2015).
-/

public section

open Bundle Set Filter Module PseudoInnerProductSpace
open scoped Manifold ContDiff Topology

namespace PseudoRiemannian

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  {ι : N → M} {r : ℕ∞ω}

/-! ### Spacelike immersions -/

variable (J I) in
/-- A `C^r` **spacelike immersion**: a `C^r` map whose pullback form is negative definite, so that
`dι` sends every nonzero tangent vector to a spacelike vector (`⟪v, v⟫ < 0`). The differential is
then injective and the pullback form nondegenerate. -/
def IsSpacelikeImmersion (r : ℕ∞ω) (ι : N → M) : Prop :=
  ContMDiff J I r ι ∧ ∀ p (u : TangentSpace J p), u ≠ 0 → pullbackForm J I ι p u u < 0

theorem isSpacelikeImmersion_iff : IsSpacelikeImmersion J I r ι ↔
    ContMDiff J I r ι ∧ ∀ p (u : TangentSpace J p), u ≠ 0 →
      pseudoInner ℝ (mfderiv J I ι p u) (mfderiv J I ι p u) < 0 := by
  simp only [IsSpacelikeImmersion, pullbackForm_apply]

namespace IsSpacelikeImmersion

theorem contMDiff (hi : IsSpacelikeImmersion J I r ι) : ContMDiff J I r ι :=
  And.left hi

/-- A spacelike immersion sends nonzero vectors to spacelike vectors. -/
theorem pseudoInner_mfderiv_neg (hi : IsSpacelikeImmersion J I r ι) {p : N}
    {u : TangentSpace J p} (hu : u ≠ 0) :
    pseudoInner ℝ (mfderiv J I ι p u) (mfderiv J I ι p u) < 0 :=
  (isSpacelikeImmersion_iff.1 hi).2 p u hu

theorem of_le {s : ℕ∞ω} (hi : IsSpacelikeImmersion J I r ι) (hsr : s ≤ r) :
    IsSpacelikeImmersion J I s ι :=
  ⟨hi.contMDiff.of_le hsr, And.right hi⟩

/-- The pullback form of a spacelike immersion is nondegenerate. -/
theorem nondegenerate (hi : IsSpacelikeImmersion J I r ι) (p : N) (u : TangentSpace J p)
    (hu : ∀ w, pullbackForm J I ι p u w = 0) : u = 0 := by
  by_contra h
  exact (And.right hi p u h).ne (hu u)

/-- The differential of a spacelike immersion is injective. -/
theorem injective_mfderiv (hi : IsSpacelikeImmersion J I r ι) (p : N) :
    Function.Injective (mfderiv J I ι p) := by
  refine (injective_iff_map_eq_zero _).2 fun u hu ↦ hi.nondegenerate p u fun w ↦ ?_
  rw [pullbackForm_apply, hu, pseudoInner_zero_left]

variable [FiniteDimensional ℝ F] [IsManifold J 1 N] [IsManifold I 1 M]
  [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)]

/-- The metric `ι^* g` induced by a spacelike immersion of class `C^r`, `1 ≤ r`, a `C⁰` metric
on `N`; it is negative definite (`pseudoInner_metric_neg`). -/
@[expose] noncomputable def metric (hi : IsSpacelikeImmersion J I r ι) (hr : 1 ≤ r) :
    PseudoRiemannianMetric J 0 N :=
  haveI : IsManifold J (0 + 1) N := by norm_num; infer_instance
  Bundle.ContMDiffPseudoRiemannianMetric.pullback ι (hi.contMDiff.of_le (by simpa using hr))
    hi.nondegenerate

theorem pseudoInner_metric (hi : IsSpacelikeImmersion J I r ι) (hr : 1 ≤ r) (p : N)
    (u v : TangentSpace J p) :
    letI := (hi.metric hr).toPseudoInnerProductSpace
    pseudoInner ℝ u v = pseudoInner ℝ (mfderiv J I ι p u) (mfderiv J I ι p v) :=
  haveI : IsManifold J (0 + 1) N := by norm_num; infer_instance
  Bundle.ContMDiffPseudoRiemannianMetric.inner_pullback (n := 0) _ _ p u v

/-- The induced metric of a spacelike immersion is negative definite. -/
theorem pseudoInner_metric_neg (hi : IsSpacelikeImmersion J I r ι) (hr : 1 ≤ r) {p : N}
    {u : TangentSpace J p} (hu : u ≠ 0) :
    letI := (hi.metric hr).toPseudoInnerProductSpace
    pseudoInner ℝ u u < 0 := by
  rw [hi.pseudoInner_metric hr]
  exact hi.pseudoInner_mfderiv_neg hu

/-- A spacelike immersion is an isometric immersion for its induced metric. -/
theorem isIsometricImmersion (hi : IsSpacelikeImmersion J I r ι) (hr : 1 ≤ r) :
    letI := (hi.metric hr).toPseudoInnerProductSpace
    IsIsometricImmersion J I r ι :=
  letI := (hi.metric hr).toPseudoInnerProductSpace
  ⟨hi.contMDiff, fun p ↦ isIsometricAt_iff.2 fun u v ↦ (hi.pseudoInner_metric hr p u v).symm⟩

end IsSpacelikeImmersion

/-- An isometric immersion of a negative definite metric is a spacelike immersion. -/
theorem IsIsometricImmersion.isSpacelikeImmersion
    [∀ p : N, PseudoInnerProductSpace ℝ (TangentSpace J p)] (h : IsIsometricImmersion J I r ι)
    (hneg : ∀ (p : N) (u : TangentSpace J p), u ≠ 0 → pseudoInner ℝ u u < 0) :
    IsSpacelikeImmersion J I r ι :=
  ⟨h.contMDiff, fun p u hu ↦ by rw [pullbackForm_apply, h.inner_mfderiv]; exact hneg p u hu⟩

/-! ### Future null normals -/

namespace TimeOrientation

variable [IsManifold I 1 M] [IsLorentzian I M] (o : TimeOrientation I M)

variable (J) in
/-- A **future null normal** of `ι` at `p`: a vector of `T_{ι p} M` in the future causal cone,
null, and orthogonal to `dι (T_p N)`. -/
def IsFutureNullNormal (ι : N → M) (p : N) (k : (ι *ᵖ (TangentSpace I : M → Type _)) p) : Prop :=
  k ∈ o.coneStructure.cone (ι p) ∧ pseudoInner ℝ k k = 0 ∧
    ∀ u : TangentSpace J p, pseudoInner ℝ k (mfderivAlong J I ι p u) = 0

variable {o} {p : N} {k : (ι *ᵖ (TangentSpace I : M → Type _)) p}

theorem isFutureNullNormal_iff : o.IsFutureNullNormal J ι p k ↔
    k ∈ o.coneStructure.cone (ι p) ∧ pseudoInner ℝ k k = 0 ∧
      ∀ u : TangentSpace J p, pseudoInner ℝ k (mfderivAlong J I ι p u) = 0 :=
  Iff.rfl

namespace IsFutureNullNormal

theorem mem_cone (hk : o.IsFutureNullNormal J ι p k) : k ∈ o.coneStructure.cone (ι p) :=
  hk.1

theorem pseudoInner_self (hk : o.IsFutureNullNormal J ι p k) : pseudoInner ℝ k k = 0 :=
  hk.2.1

theorem pseudoInner_mfderiv (hk : o.IsFutureNullNormal J ι p k) (u : TangentSpace J p) :
    pseudoInner ℝ k (mfderivAlong J I ι p u) = 0 :=
  hk.2.2 u

theorem ne_zero (hk : o.IsFutureNullNormal J ι p k) : k ≠ 0 := by
  rintro rfl
  exact o.coneStructure.blunt (ι p) hk.1

/-- A positive multiple of a future null normal is one. -/
theorem smul (hk : o.IsFutureNullNormal J ι p k) {c : ℝ} (hc : 0 < c) :
    o.IsFutureNullNormal J ι p (c • k) :=
  ⟨(o.coneStructure.cone (ι p)).smul_mem hc hk.1, by
    simp [pseudoInner_smul_left, pseudoInner_smul_right, hk.2.1],
    fun u ↦ by simp [pseudoInner_smul_left, hk.2.2 u]⟩

end IsFutureNullNormal

/-! ### Closed future trapped surfaces -/

variable [IsManifold I 2 M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold J 2 N]

variable (o J) in
/-- A **closed future trapped surface** (O'Neill, Definition 14.60): a compact, nonempty,
boundaryless `N` of codimension two, immersed spacelike of class `C²`, whose expansion for the
induced metric and the Levi-Civita connection of `M` is negative along every future null normal.
No embedding, global normal frame, extension of the normals or achronality is required. -/
def IsClosedFutureTrappedSurface
    [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)] (ι : N → M) : Prop :=
  Nonempty N ∧ CompactSpace N ∧ BoundarylessManifold J N ∧ finrank ℝ E = finrank ℝ F + 2 ∧
    ∃ hi : IsSpacelikeImmersion J I 2 ι,
      letI := (hi.metric one_le_two).toPseudoInnerProductSpace
      ∀ p k, o.IsFutureNullNormal J ι p k →
        (hi.isIsometricImmersion one_le_two).nullExpansion
          (CovariantDerivative.pseudoLeviCivitaConnection I M) p k < 0

/-- The spacelike immersion underlying a closed future trapped surface. -/
theorem IsClosedFutureTrappedSurface.isSpacelikeImmersion
    [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
    (hP : o.IsClosedFutureTrappedSurface J ι) : IsSpacelikeImmersion J I 2 ι :=
  hP.2.2.2.2.choose

/-- A closed future trapped surface has nonempty image. -/
theorem IsClosedFutureTrappedSurface.nonempty_range
    [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
    (hP : o.IsClosedFutureTrappedSurface J ι) : (range ι).Nonempty :=
  have := hP.1
  Set.range_nonempty _

/-- The image of a closed future trapped surface is compact, including at self-intersections. -/
theorem IsClosedFutureTrappedSurface.isCompact_range
    [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
    (hP : o.IsClosedFutureTrappedSurface J ι) : IsCompact (range ι) :=
  have := hP.2.1
  _root_.isCompact_range hP.isSpacelikeImmersion.contMDiff.continuous

/-- Unpack strict trapping for any proof of spacelikeness of the given immersion. -/
theorem IsClosedFutureTrappedSurface.nullExpansion_neg
    [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
    (hP : o.IsClosedFutureTrappedSurface J ι) (hi : IsSpacelikeImmersion J I 2 ι)
    (hk : o.IsFutureNullNormal J ι p k) :
    letI := (hi.metric one_le_two).toPseudoInnerProductSpace
    (hi.isIsometricImmersion one_le_two).nullExpansion
      (CovariantDerivative.pseudoLeviCivitaConnection I M) p k < 0 := by
  obtain ⟨-, -, -, -, _, hθ⟩ := hP
  exact hθ p k hk

/-- The parameter manifold of a closed future trapped surface has no boundary. -/
theorem IsClosedFutureTrappedSurface.boundarylessManifold
    [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
    (hP : o.IsClosedFutureTrappedSurface J ι) : BoundarylessManifold J N :=
  hP.2.2.1

/-- A closed future trapped surface has codimension two. -/
theorem IsClosedFutureTrappedSurface.finrank_eq
    [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
    (hP : o.IsClosedFutureTrappedSurface J ι) : finrank ℝ E = finrank ℝ F + 2 :=
  hP.2.2.2.1

/-! ### Normalized future null normals -/

section Normalized

variable [∀ p : N, PseudoInnerProductSpace ℝ (TangentSpace J p)]
  (h : IsIsometricImmersion J I 2 ι) (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

variable (o) in
/-- The future null normals normalized by `θ_p(k) = -dim N`, a subset of the pullback bundle
`ι^* TM`. For a trapped surface it is compact and meets every future normal null ray once. -/
def normalizedFutureNullNormals : Set (TotalSpace E (ι *ᵖ (TangentSpace I : M → Type _))) :=
  {z | o.IsFutureNullNormal J ι z.proj z.2 ∧ h.nullExpansion cov z.proj z.2 = -(finrank ℝ F : ℝ)}

@[simp]
theorem mem_normalizedFutureNullNormals {z : TotalSpace E (ι *ᵖ (TangentSpace I : M → Type _))} :
    z ∈ o.normalizedFutureNullNormals h cov ↔
      o.IsFutureNullNormal J ι z.proj z.2 ∧
        h.nullExpansion cov z.proj z.2 = -(finrank ℝ F : ℝ) :=
  Iff.rfl

/-- Every future null normal of negative expansion has a unique positive multiple in the
normalized set: `r = dim N / (-θ_p(k))`. -/
theorem existsUnique_pos_smul_mem_normalizedFutureNullNormals
    (hk : o.IsFutureNullNormal J ι p k) (hθ : h.nullExpansion cov p k < 0) :
    ∃! r : ℝ, 0 < r ∧
      (⟨p, r • k⟩ : TotalSpace E (ι *ᵖ (TangentSpace I : M → Type _))) ∈
        o.normalizedFutureNullNormals h cov := by
  have hd : (0 : ℝ) < finrank ℝ F :=
    Nat.cast_pos.2 (h.finrank_pos_of_nullExpansion_ne_zero cov hθ.ne)
  refine ⟨(finrank ℝ F : ℝ) / -h.nullExpansion cov p k,
    ⟨div_pos hd (neg_pos.2 hθ), hk.smul (div_pos hd (neg_pos.2 hθ)), ?_⟩, ?_⟩
  · simp only [IsIsometricImmersion.nullExpansion_smul]
    field_simp [hθ.ne]
  · rintro r ⟨-, -, hr⟩
    simp only [IsIsometricImmersion.nullExpansion_smul] at hr
    field_simp [hθ.ne]
    linarith

/-- **Compactness of the normalized future null normals.** For a compact `N`, a `C²` isometric
immersion into a `C⁰` metric and a `C⁰` connection whose expansion vanishes along no future null
normal, the future null normals normalized by `θ_p(k) = -dim N` form a compact subset of the
pullback bundle `ι^* TM`. Neither the codimension nor the boundary of `N` matters. -/
theorem isCompact_normalizedFutureNullNormals [CompactSpace N] [T2Space N] [T2Space M]
    [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)]
    [CovariantDerivative.ContMDiffCovariantDerivative cov 0]
    (hθ : ∀ p k, o.IsFutureNullNormal J ι p k → h.nullExpansion cov p k ≠ 0) :
    IsCompact (o.normalizedFutureNullNormals h cov) := by
  set K := o.normalizedFutureNullNormals h cov
  set d : ℝ := (finrank ℝ F : ℝ)
  have : LocallyCompactSpace H' := J.locallyCompactSpace
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace H' N
  have hιc : Continuous ι := h.contMDiff.continuous
  have hemb := inducing_pullbackTotalSpaceEmbedding E (TangentSpace I : M → Type _) ι
  -- the local statement: near every point, `K` is contained in a compact subset of `K`
  have hloc (p₀ : N) : ∃ V : Set N, IsOpen V ∧ p₀ ∈ V ∧ ∃ L ⊆ K, IsCompact L ∧
      ∀ z ∈ K, z.proj ∈ V → z ∈ L := by
    set e := trivializationAt E (TangentSpace I : M → Type _) (ι p₀)
    set eN := trivializationAt F (TangentSpace J : N → Type _) p₀
    set U := ι ⁻¹' e.baseSet ∩ eN.baseSet
    have hU : IsOpen U := (e.open_baseSet.preimage hιc).inter eN.open_baseSet
    have hp₀ : p₀ ∈ U := ⟨FiberBundle.mem_baseSet_trivializationAt E _ (ι p₀),
      FiberBundle.mem_baseSet_trivializationAt F _ p₀⟩
    obtain ⟨C, hC, hp₀C, hCU⟩ := exists_compact_subset hU hp₀
    -- the patch: base points in `C`, unit vectors in the trivialization of `TM`
    set k : N × E → TangentBundle I M := fun q ↦ ⟨ι q.1, e.symm (ι q.1) q.2⟩
    have hk : ContinuousOn k (U ×ˢ univ) :=
      e.continuousOn_symm.comp (hιc.comp continuous_fst |>.prodMk continuous_snd).continuousOn
        fun q hq ↦ ⟨hq.1.1, mem_univ _⟩
    set θ : N × E → ℝ := fun q ↦ h.nullExpansion cov q.1 (e.symm (ι q.1) q.2)
    have hθc : ContinuousOn θ (U ×ˢ univ) :=
      (h.continuousOn_nullExpansion_symm cov e).mono (prod_mono inter_subset_left subset_rfl)
    set S : Set (N × E) := C ×ˢ Metric.sphere (0 : E) 1
    set X : Set (N × E) := k ⁻¹' (o.coneStructure.totalSet ∪ {v | v.2 = 0})
    set Y : Set (N × E) := (fun q ↦ pseudoInner ℝ (k q).2 (k q).2) ⁻¹' {0}
    set Z : F → Set (N × E) := fun u ↦
      (fun q ↦ pseudoInner ℝ (k q).2 (mfderiv J I ι q.1 (eN.symm q.1 u))) ⁻¹' {0}
    set A : Set (N × E) := S ∩ (((X ∩ Y) ∩ ⋂ u, Z u) ∩ θ ⁻¹' Iic 0)
    have hCS : S ⊆ U ×ˢ univ := prod_mono hCU (subset_univ _)
    have hA : IsCompact A := by
      refine (hC.prod (isCompact_sphere (0 : E) 1)).of_isClosed_subset ?_ inter_subset_left
      have hcl : IsClosed S := hC.isClosed.prod (Metric.isClosed_sphere (x := (0 : E)) (ε := 1))
      have e1 : IsClosed (S ∩ X) :=
        (hk.mono hCS).preimage_isClosed_of_isClosed hcl o.isClosedConeBundle_coneStructure
      have e2 : IsClosed (S ∩ Y) :=
        (continuous_pseudoInner_self_tangentBundle.comp_continuousOn (hk.mono hCS))
          |>.preimage_isClosed_of_isClosed hcl isClosed_singleton
      have e3 : IsClosed (S ∩ ⋂ u, Z u) := by
        rw [inter_iInter]
        refine isClosed_iInter fun u ↦ ?_
        have hm : ContinuousOn (fun q : N × E ↦ (⟨ι q.1, mfderiv J I ι q.1 (eN.symm q.1 u)⟩ :
            TangentBundle I M)) (U ×ˢ univ) :=
          (h.contMDiff.continuous_tangentMap one_le_two).comp_continuousOn
            (eN.continuousOn_symm.comp (continuous_fst.prodMk continuous_const).continuousOn
              fun q (hq : q ∈ U ×ˢ univ) ↦ ⟨hq.1.2, mem_univ _⟩)
        have hpair : ContinuousOn (fun q : N × E ↦
            pseudoInner ℝ (k q).2 (mfderiv J I ι q.1 (eN.symm q.1 u))) (U ×ˢ univ) :=
          contMDiffOn_zero_iff.1 (ContMDiffOn.pseudoInner_bundle (IB := I) (n := 0)
            (IM := J.prod 𝓘(ℝ, E))
            (b := fun q : N × E ↦ ι q.1) (v := fun q ↦ e.symm (ι q.1) q.2)
            (w := fun q ↦ mfderiv J I ι q.1 (eN.symm q.1 u))
            (contMDiffOn_zero_iff.2 hk) (contMDiffOn_zero_iff.2 hm))
        exact (hpair.mono hCS).preimage_isClosed_of_isClosed hcl isClosed_singleton
      have e4 : IsClosed (S ∩ θ ⁻¹' Iic 0) :=
        (hθc.mono hCS).preimage_isClosed_of_isClosed hcl isClosed_Iic
      have hAeq : A = (S ∩ X) ∩ (S ∩ Y) ∩ (S ∩ ⋂ u, Z u) ∩ (S ∩ θ ⁻¹' Iic 0) := by
        ext q
        simp only [A, mem_inter_iff]
        tauto
      rw [hAeq]
      exact ((e1.inter e2).inter e3).inter e4
    have hsymm_smul (b : M) (hb : b ∈ e.baseSet) (c : ℝ) (w : E) :
        e.symm b (c • w) = c • e.symm b w := by
      rw [← e.symmL_apply (R := ℝ) hb, map_smul, e.symmL_apply (R := ℝ) hb]
    have hsymm_ne (b : M) (hb : b ∈ e.baseSet) (w : E) (hw : w ≠ 0) : e.symm b w ≠ 0 := by
      intro h0
      have h1 := congrArg Prod.snd (e.apply_mk_symm hb w)
      rw [h0] at h1
      exact hw (h1.symm.trans (map_zero (e.continuousLinearEquivAt ℝ b hb)))
    have hθsmul (p : N) (c : ℝ) (v : TangentSpace I (ι p)) :
        h.nullExpansion cov p (c • v) = c * h.nullExpansion cov p v :=
      h.nullExpansion_smul cov c v
    have hfnn_smul (p : N) (c : ℝ) (hc : 0 < c) (v : TangentSpace I (ι p))
        (hv : o.IsFutureNullNormal J ι p v) : o.IsFutureNullNormal J ι p (c • v) :=
      hv.smul hc
    -- the normalizing map, scaling inside the trivialization
    set Φ : N × E → TotalSpace E (ι *ᵖ (TangentSpace I : M → Type _)) :=
      fun q ↦ ⟨q.1, e.symm (ι q.1) ((d / -θ q) • q.2)⟩
    -- points of the patch are future null normals
    have hAnormal (q : N × E) (hq : q ∈ A) :
        o.IsFutureNullNormal J ι q.1 (e.symm (ι q.1) q.2) := by
      obtain ⟨⟨hqC, hqS⟩, ⟨⟨⟨hcone, hnull⟩, hnor⟩, -⟩⟩ := hq
      have hb : ι q.1 ∈ e.baseSet := (hCU hqC).1
      have hw : q.2 ≠ 0 := by
        rintro h0
        simp [h0] at hqS
      refine ⟨?_, hnull, fun u ↦ ?_⟩
      · rcases hcone with hcone | hcone
        · exact hcone
        · exact absurd hcone (hsymm_ne _ hb _ hw)
      · rw [← eN.symm_apply_apply_mk (hCU hqC).2 u]
        exact mem_iInter.1 hnor _
    have hθneg (q : N × E) (hq : q ∈ A) : θ q < 0 :=
      lt_of_le_of_ne hq.2.2 (hθ _ _ (hAnormal q hq))
    have hΦ : ContinuousOn Φ A := by
      refine hemb.continuousOn_iff.2 ?_
      have hc : ContinuousOn (fun q ↦ d / -θ q) A :=
        continuousOn_const.div (hθc.mono (hCS.trans' inter_subset_left)).neg
          fun q hq ↦ (neg_pos.2 (hθneg q hq)).ne'
      exact continuous_fst.continuousOn.prodMk (e.continuousOn_symm.comp
        ((hιc.comp continuous_fst).continuousOn.prodMk (hc.smul continuous_snd.continuousOn))
        fun q hq ↦ ⟨(hCU hq.1.1).1, mem_univ _⟩)
    refine ⟨interior C, isOpen_interior, hp₀C, Φ '' A, ?_, hA.image_of_continuousOn hΦ, ?_⟩
    · -- the image lies in `K`
      rintro _ ⟨q, hq, rfl⟩
      have hb : ι q.1 ∈ e.baseSet := (hCU hq.1.1).1
      have hd : 0 < d := Nat.cast_pos.2
        (h.finrank_pos_of_nullExpansion_ne_zero cov (hθneg q hq).ne)
      have hc : 0 < d / -θ q := div_pos hd (neg_pos.2 (hθneg q hq))
      have he := hsymm_smul _ hb (d / -θ q) q.2
      have h2 : o.IsFutureNullNormal J ι q.1 (e.symm (ι q.1) ((d / -θ q) • q.2)) := by
        rw [he]
        exact hfnn_smul q.1 _ hc _ (hAnormal q hq)
      have h1 : h.nullExpansion cov q.1 (e.symm (ι q.1) ((d / -θ q) • q.2)) =
          d / -θ q * θ q := by
        rw [he, hθsmul]
      exact ⟨h2, h1.trans (by field_simp [(hθneg q hq).ne]; rfl)⟩
    · -- every normalized normal over `interior C` is in the image
      intro z hz hzC
      obtain ⟨hzn, hzθ⟩ := hz
      have hb : ι z.proj ∈ e.baseSet := (hCU (interior_subset hzC)).1
      set w : E := (e ⟨ι z.proj, z.2⟩).2
      have h1 : e.symm (ι z.proj) w = z.2 := e.symm_apply_apply_mk hb z.2
      have hw : w ≠ 0 := by
        intro h0
        have h2 : e.symm (ι z.proj) w = 0 := by
          rw [h0, ← e.symmL_apply (R := ℝ) hb, map_zero]
        exact hzn.ne_zero (h1.symm.trans h2)
      have hnw : 0 < ‖w‖ := norm_pos_iff.2 hw
      have hd : 0 < d := Nat.cast_pos.2
        (h.finrank_pos_of_nullExpansion_ne_zero cov (hθ _ _ hzn))
      have hsym : e.symm (ι z.proj) (‖w‖⁻¹ • w) = ‖w‖⁻¹ • e.symm (ι z.proj) w :=
        hsymm_smul _ hb _ _
      have hk' : o.IsFutureNullNormal J ι z.proj (e.symm (ι z.proj) (‖w‖⁻¹ • w)) := by
        rw [hsym, h1]
        exact hfnn_smul _ _ (inv_pos.2 hnw) _ hzn
      have hθq : θ (z.proj, ‖w‖⁻¹ • w) = ‖w‖⁻¹ * -d := by
        simp only [θ]
        rw [hsym, hθsmul, h1, hzθ]
      refine ⟨(z.proj, ‖w‖⁻¹ • w), ⟨⟨interior_subset hzC, ?_⟩, ?_⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnw.ne']
      · refine ⟨⟨⟨Or.inl hk'.1, hk'.2.1⟩, mem_iInter.2 fun u ↦ hk'.2.2 _⟩, ?_⟩
        rw [mem_preimage, hθq]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (norm_nonneg w)) (neg_nonpos.2 hd.le)
      · have hcoef : d / -(‖w‖⁻¹ * -d) * ‖w‖⁻¹ = 1 := by
          field_simp
        have hscale : (d / -θ (z.proj, ‖w‖⁻¹ • w)) • ‖w‖⁻¹ • w = w := by
          rw [hθq, smul_smul, hcoef, one_smul]
        simp only [Φ]
        rw [hscale, h1]
  -- finitely many patches cover `N`
  choose V hVo hpV L hLK hLc hKL using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V hVo
    fun p _ ↦ mem_iUnion.2 ⟨p, hpV p⟩
  have hKt : K = ⋃ p ∈ t, L p := by
    refine Subset.antisymm (fun z hz ↦ ?_) (iUnion₂_subset fun p _ ↦ hLK p)
    obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 (ht (mem_univ z.proj))
    exact mem_iUnion₂.2 ⟨p, hp, hKL p z hz hzp⟩
  rw [hKt]
  exact t.isCompact_biUnion fun p _ ↦ hLc p

end Normalized

/-- **The normalized future null normals of a closed future trapped surface are compact**, for
the metric induced by any of its spacelike-immersion proofs and the Levi-Civita connection. -/
theorem IsClosedFutureTrappedSurface.isCompact_normalizedFutureNullNormals [T2Space N] [T2Space M]
    [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
    (hP : o.IsClosedFutureTrappedSurface J ι) (hi : IsSpacelikeImmersion J I 2 ι) :
    letI := (hi.metric one_le_two).toPseudoInnerProductSpace
    IsCompact (o.normalizedFutureNullNormals (hi.isIsometricImmersion one_le_two)
      (CovariantDerivative.pseudoLeviCivitaConnection I M)) := by
  obtain ⟨-, hc, -, -, hi', hθ⟩ := hP
  let _i := (hi.metric one_le_two).toPseudoInnerProductSpace
  have : IsManifold I (0 + 2) M := by norm_num; infer_instance
  have : IsContMDiffPseudoRiemannianBundle I (0 + 1) E (TangentSpace I : M → Type _) := by
    norm_num; infer_instance
  have : CovariantDerivative.ContMDiffCovariantDerivative
      (CovariantDerivative.pseudoLeviCivitaConnection I M) 0 :=
    CovariantDerivative.contMDiffCovariantDerivative_pseudoLeviCivitaConnection I M
  exact _root_.PseudoRiemannian.TimeOrientation.isCompact_normalizedFutureNullNormals _ _
    fun p k hk ↦ (hθ p k hk).ne

end TimeOrientation

end PseudoRiemannian
