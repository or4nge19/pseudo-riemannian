/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Analytic.Within
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# `C^r` extension across a polyhedral cone

Let `C = {y | ∀ j ∈ s, 0 ≤ ℓ j y}` be a polyhedral cone in a real normed space, and `U` an open
set. A map `C^r` within `C ∩ U`, `r : ℕ`, is the restriction of a map `C^r` on an open set
containing `C ∩ U`. This is Hestenes reflection, one facet at a time: the oblique reflections
`y ↦ y + (cᵢ - 1) ℓ(y) v` (`cᵢ < 0`, `ℓ v = 1`) fix the facet and map `{ℓ ≤ 0}` into `{ℓ ≥ 0}`, and
weights solving a Vandermonde system match the two Taylor series on the facet. A cone with empty
interior is first projected onto the subspace cut out by its implicit equalities.

Pointwise, a map is `C^r` within `C` at `x` iff it agrees near `x` on `insert x C` with a map
`C^r` at `x`, as an analytic map within any set agrees with an analytic map at the point
(`analyticWithinAt_iff_exists_analyticAt`). The ranges of `modelWithCornersEuclideanHalfSpace`,
`modelWithCornersEuclideanQuadrant` and of products of such models are polyhedral cones.

## Main statements

* `ContDiffOn.exists_isOpen_contDiffOn_extension`: extension across a polyhedral cone.
* `ContDiffOn.exists_contDiffOn_extension`: its local form.
* `contDiffWithinAt_polyhedralCone_iff_exists_contDiffAt`: its pointwise form.
* `contDiffWithinAt_omega_iff_exists_contDiffAt`: the pointwise form at `ω`, for every set.
* `Set.EqOn.iteratedFDerivWithin_eq_iteratedFDeriv`: an extension has, on a set of unique
  differentiability, the derivatives of the map within it.
* `HasFTaylorSeriesUpToOn.exists_contDiffOn_extension_of_nonneg`: extension across one facet.
* `HasFTaylorSeriesUpToOn.union`: Taylor series glue across relatively closed pieces.
* `ContinuousMultilinearMap.sum_smul_compContinuousLinearMap_id_add_smulRight`: the matching of
  Taylor series, given weights from `Matrix.exists_sum_mul_pow_eq_of_injective`.

The polyhedral statements beat Hestenes' half-space theorem (`ℝⁿ`) by allowing corners and cones
with empty interior, in any real normed space, without completeness.

## Implementation notes

Neither completeness nor finite dimension is assumed. Across a cone with nonempty interior, an
interior point makes derivatives within the cone unique. A cone with empty interior lies in the
closed subspace of its implicit equalities, which has finite codimension and so a continuous
projection `π` onto it in any normed space; `π ⁻¹' C` has nonempty interior. Openness of `U` is
needed: with `s = ∅`, `U = {0} ∪ {1 / n}` and `f (1 / n) = (-1) ^ n / n²`, `f` is `C¹` within `U`
but has no `C¹` extension. Convexity is needed beyond polyhedral cones: on the closed set
`{y ≤ 0} ∪ {x⁴ ≤ y}` of the plane, with nonempty interior, the map `x³ • 1_{y > 0}` is `C¹` within
the set and agrees near the origin with no map `C¹` there
(`Counterexample.ContDiffExtension.not_exists_contDiffAt` in `tests/Counterexamples`).
In finite dimension, Whitney's `Convex.contDiffWithinAt_iff_exists_contDiffAt` covers every closed
convex set, these cones included; the polyhedral statements here hold in every real normed space.

## TODO

* Extension for `r = ∞`: Seeley's combination `∑ₖ aₖ φ(-bₖ ℓ(y)) f(y - (1 + bₖ) ℓ(y) v)` on
  `ℓ < 0`, with `∑ₖ aₖ (-bₖ) ^ j = 1` for every `j` and `∑ₖ |aₖ| bₖ ^ j < ∞`.

## References

* M. R. Hestenes, *Extension of the range of a differentiable function*, Duke Math. J. 8 (1941),
  183–192.
* R. T. Seeley, *Extension of `C^∞` functions defined in a half space*, Proc. Amer. Math. Soc. 15
  (1964), 625–626.
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

open Matrix in
/-- A Vandermonde system with distinct nodes is solvable: every right-hand side `b` is a family of
power sums `∑ aᵢ cᵢ ^ k`. -/
theorem Matrix.exists_sum_mul_pow_eq_of_injective {K : Type*} [Field K] {n : ℕ} {c : Fin n → K}
    (hc : Function.Injective c) (b : Fin n → K) :
    ∃ a : Fin n → K, ∀ k : Fin n, ∑ i, a i * c i ^ (k : ℕ) = b k :=
  ⟨b ᵥ* (vandermonde c)⁻¹, fun k ↦ by
    simpa [Matrix.vecMul, dotProduct] using congrFun (by
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _
        (isUnit_iff_ne_zero.2 (det_vandermonde_ne_zero_iff.2 hc)), Matrix.vecMul_one] :
      b ᵥ* (vandermonde c)⁻¹ ᵥ* vandermonde c = b) k⟩

/-- Hestenes matching: if `∑ aᵢ cᵢ ^ k = 1` for `k ≤ r`, the average of a multilinear map of
arity `m ≤ r` over the maps `id + (cᵢ - 1) • (ℓ ⬝ v)` is the map itself (for `ℓ v = 1` these are
the oblique reflections scaling `ℓ` by `cᵢ`; the identity does not need it). -/
theorem ContinuousMultilinearMap.sum_smul_compContinuousLinearMap_id_add_smulRight
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {m r : ℕ} (hm : m ≤ r)
    (φ : ContinuousMultilinearMap 𝕜 (fun _ : Fin m ↦ E) F) (ℓ : E →L[𝕜] 𝕜) (v : E)
    {ι : Type*} (s : Finset ι) {a c : ι → 𝕜}
    (hac : ∀ k ≤ r, ∑ i ∈ s, a i * c i ^ k = 1) :
    ∑ i ∈ s, a i • φ.compContinuousLinearMap
      (fun _ ↦ ContinuousLinearMap.id 𝕜 E + (c i - 1) • ℓ.smulRight v) = φ := by
  classical
  ext h
  calc (∑ i ∈ s, a i • φ.compContinuousLinearMap
        (fun _ ↦ ContinuousLinearMap.id 𝕜 E + (c i - 1) • ℓ.smulRight v)) h
      = ∑ i ∈ s, a i • φ ((fun k : Fin m ↦ c i • (ℓ (h k) • v)) + fun k ↦ h k - ℓ (h k) • v) := by
        rw [sum_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [smul_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply]
        congr 2
        ext k
        simp [sub_smul, smul_smul]
        abel
    _ = ∑ t : Finset (Fin m), (∑ i ∈ s, a i * c i ^ t.card) •
          φ (t.piecewise (fun k ↦ ℓ (h k) • v) fun k ↦ h k - ℓ (h k) • v) := by
        simp only [φ.map_add_univ, Finset.smul_sum, Finset.sum_smul, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_smul, ← Finset.prod_const, ← φ.map_piecewise_smul]
        congr 2
        ext k
        by_cases hk : k ∈ t <;> simp [hk, smul_smul]
    _ = ∑ t : Finset (Fin m), φ (t.piecewise (fun k ↦ ℓ (h k) • v) fun k ↦ h k - ℓ (h k) • v) :=
        Finset.sum_congr rfl fun t _ ↦ by
          rw [hac _ (t.card_le_univ.trans (by simpa using hm)), one_smul]
    _ = φ h := by
        rw [← φ.map_add_univ]
        congr 1
        ext k
        simp

/-- Gluing Taylor series across relatively closed pieces: a series of `f` on `s` and on `t` is
one on `s ∪ t` when neither piece accumulates at a point of the other outside it. Without that
(`s = {0}`, `t = (0, 1]`, `f = 1` at `0` and `0` on `t`) continuity fails at the seam. -/
theorem HasFTaylorSeriesUpToOn.union {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {n : ℕ∞ω} {f : E → F} {p : E → FormalMultilinearSeries 𝕜 E F} {s t : Set E}
    (hs : HasFTaylorSeriesUpToOn n f p s) (ht : HasFTaylorSeriesUpToOn n f p t)
    (hst : s ∩ closure t ⊆ t) (hts : t ∩ closure s ⊆ s) :
    HasFTaylorSeriesUpToOn n f p (s ∪ t) where
  zero_eq x hx := hx.elim (hs.zero_eq x) (ht.zero_eq x)
  fderivWithin m hm x hx := by
    by_cases hxs : x ∈ s
    · refine (hs.fderivWithin m hm x hxs).union ?_
      by_cases hxt : x ∈ t
      · exact ht.fderivWithin m hm x hxt
      · exact .of_notMem_closure fun hc ↦ hxt (hst ⟨hxs, hc⟩)
    · exact (HasFDerivWithinAt.of_notMem_closure fun hc ↦ hxs (hts ⟨hx.resolve_left hxs, hc⟩)).union
        (ht.fderivWithin m hm x (hx.resolve_left hxs))
  cont m hm x hx := by
    by_cases hxs : x ∈ s
    · refine (hs.cont m hm x hxs).union ?_
      by_cases hxt : x ∈ t
      · exact ht.cont m hm x hxt
      · exact continuousWithinAt_of_notMem_closure fun hc ↦ hxt (hst ⟨hxs, hc⟩)
    · exact (continuousWithinAt_of_notMem_closure fun hc ↦
        hxs (hts ⟨hx.resolve_left hxs, hc⟩)).union (ht.cont m hm x (hx.resolve_left hxs))

/-- A finite sum of maps with Taylor series has the sum of the series. -/
theorem HasFTaylorSeriesUpToOn.sum {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {n : ℕ∞ω} {s : Set E} {ι : Type*} {u : Finset ι} {f : ι → E → F}
    {p : ι → E → FormalMultilinearSeries 𝕜 E F}
    (h : ∀ i ∈ u, HasFTaylorSeriesUpToOn n (f i) (p i) s) :
    HasFTaylorSeriesUpToOn n (fun x ↦ ∑ i ∈ u, f i x) (fun x m ↦ ∑ i ∈ u, p i x m) s := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    refine ⟨fun x _ ↦ by simp, fun m _ x _ ↦ ?_, fun m _ ↦ by simpa using continuousOn_const⟩
    simp only [Finset.sum_empty]
    convert hasFDerivWithinAt_const (0 : E [×m]→L[𝕜] F) x s
    ext
    simp
  | insert i u hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i u)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- Hestenes extension across one facet: a map with a Taylor series up to order `r : ℕ` on
`A ∩ {0 ≤ ℓ} ∩ U`, `U` open, `A` stable under `y ↦ y + t • v` (`t ≥ 0`, `0 < ℓ v`), is the
restriction to `{0 ≤ ℓ}` of a map `C^r` within `A ∩ W`, `W` an open set containing
`{0 ≤ ℓ} ∩ U`: on `{ℓ < 0}` it is `∑ aᵢ f (y + (cᵢ - 1) ℓ(y) (ℓ v)⁻¹ v)`, `cᵢ = -(i + 1)`. -/
theorem HasFTaylorSeriesUpToOn.exists_contDiffOn_extension_of_nonneg {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℕ}
    {A U : Set E} {ℓ : E →L[ℝ] ℝ} {v : E} (hv : 0 < ℓ v)
    (hA : ∀ y ∈ A, ∀ t : ℝ, 0 ≤ t → y + t • v ∈ A) (hU : IsOpen U) {f : E → F}
    {p : E → FormalMultilinearSeries ℝ E F}
    (hf : HasFTaylorSeriesUpToOn r f p (A ∩ {y | 0 ≤ ℓ y} ∩ U)) :
    ∃ W, IsOpen W ∧ {y | 0 ≤ ℓ y} ∩ U ⊆ W ∧
      ∃ G : E → F, ContDiffOn ℝ r G (A ∩ W) ∧ EqOn G f {y | 0 ≤ ℓ y} := by
  classical
  obtain ⟨a, ha⟩ := Matrix.exists_sum_mul_pow_eq_of_injective (n := r + 1)
    (c := fun i ↦ -((i : ℕ) + 1 : ℝ)) (fun i j hij ↦ Fin.ext (by simpa using hij)) 1
  obtain ⟨L, hL⟩ : ∃ L : Fin (r + 1) → E →L[ℝ] E, L = fun i : Fin (r + 1) ↦
      .id ℝ E + (-((i : ℕ) + 1 : ℝ) - 1) • ℓ.smulRight ((ℓ v)⁻¹ • v) := ⟨_, rfl⟩
  have hLy (i : Fin (r + 1)) (y : E) :
      L i y = y + ((-((i : ℕ) + 1 : ℝ) - 1) * ℓ y * (ℓ v)⁻¹) • v := by
    simp [hL, smul_smul, mul_assoc]
  have hLℓ (i : Fin (r + 1)) (y : E) : ℓ (L i y) = -((i : ℕ) + 1 : ℝ) * ℓ y := by
    simp [hLy, hv.ne']
    ring
  have hLU (i : Fin (r + 1)) (y : E) (hy : ℓ y = 0) : L i y = y := by
    simp [hLy, hy]
  obtain ⟨V, hV⟩ : ∃ V : Set E, V = U ∩ ⋂ i, L i ⁻¹' U := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : E → FormalMultilinearSeries ℝ E F, P = fun y m ↦ if 0 ≤ ℓ y then p y m
      else ∑ i, (a i • ContinuousLinearMap.id ℝ F).compContinuousMultilinearMap
        ((p (L i y) m).compContinuousLinearMap fun _ ↦ L i) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : E → F, G = fun y ↦ if 0 ≤ ℓ y then f y else ∑ i, a i • f (L i y) :=
    ⟨_, rfl⟩
  have hpos : HasFTaylorSeriesUpToOn r G P (A ∩ V ∩ {y | 0 ≤ ℓ y}) :=
    ((hf.mono fun y (hy : y ∈ A ∩ V ∩ {y | 0 ≤ ℓ y}) ↦
      ⟨⟨hy.1.1, hy.2⟩, (hV ▸ hy.1.2).1⟩).congr_series fun m _ y hy ↦ by
      simp [hP, hy.2.out]).congr fun y hy ↦ by simp [hG, hy.2.out]
  have hneg : HasFTaylorSeriesUpToOn r (fun y ↦ ∑ i, a i • f (L i y)) P
      (A ∩ V ∩ {y | ℓ y ≤ 0}) :=
    (HasFTaylorSeriesUpToOn.sum fun i _ ↦ ((hf.compContinuousLinearMap (L i)).mono
      fun y (hy : y ∈ A ∩ V ∩ {y | ℓ y ≤ 0}) ↦ ⟨⟨hLy i y ▸ hA y hy.1.1 _ (mul_nonneg
        (mul_nonneg_of_nonpos_of_nonpos (by linarith) hy.2.out) (inv_nonneg.2 hv.le)), by
        rw [Set.mem_ofPred_eq, hLℓ]
        exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 (by positivity)) hy.2.out⟩,
        mem_iInter.1 (hV ▸ hy.1.2).2 i⟩).continuousLinearMap_comp
      (a i • ContinuousLinearMap.id ℝ F)).congr_series fun m hm y hy ↦ by
      by_cases h0 : 0 ≤ ℓ y
      · simp only [hP, hLU _ y (le_antisymm hy.2 h0)]
        rw [ite_eq_left h0]
        refine Eq.trans ?_
          (ContinuousMultilinearMap.sum_smul_compContinuousLinearMap_id_add_smulRight
            (by exact_mod_cast hm) (p y m) ℓ ((ℓ v)⁻¹ • v) Finset.univ fun k hk ↦ by
              simpa using ha ⟨k, Nat.lt_succ_of_le hk⟩)
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ext h
        simp [hL]
      · simp [hP, h0]
  have hVo : IsOpen V :=
    hV ▸ hU.inter (isOpen_iInter_of_finite fun i ↦ hU.preimage (L i).continuous)
  have hglue : ContDiffOn ℝ r G (A ∩ V) :=
    ((hpos.union (hneg.congr fun y hy ↦ by
        by_cases h0 : 0 ≤ ℓ y
        · exact (hpos.zero_eq y ⟨hy.1, h0⟩).symm.trans (hneg.zero_eq y hy)
        · simp [hG, h0])
      (fun y hy ↦ ⟨hy.1.1, closure_minimal inter_subset_right
        (isClosed_le ℓ.continuous continuous_const) hy.2⟩)
      (fun y hy ↦ ⟨hy.1.1, closure_minimal inter_subset_right
        (isClosed_le continuous_const ℓ.continuous) hy.2⟩)).contDiffOn).mono fun y hy ↦
      (le_total 0 (ℓ y)).elim (fun h ↦ Or.inl ⟨hy, h⟩) fun h ↦ Or.inr ⟨hy, h⟩
  refine ⟨V ∪ (U ∩ {y | 0 < ℓ y}), hVo.union (hU.inter (isOpen_lt continuous_const ℓ.continuous)),
    fun y hy ↦ ?_, G, fun y hy ↦ ?_, fun y hy ↦ by simp [hG, hy.out]⟩
  · rcases hy.1.out.eq_or_lt with h | h
    · refine Or.inl (hV ▸ ⟨hy.2, mem_iInter.2 fun i ↦ ?_⟩)
      rw [mem_preimage, hLU i y h.symm]
      exact hy.2
    · exact Or.inr ⟨hy.2, h⟩
  · rcases hy.2 with hyV | hyU
    · exact (contDiffWithinAt_inter (hVo.mem_nhds hyV)).1
        ((hglue y ⟨hy.1, hyV⟩).mono fun z hz ↦ by exact ⟨hz.1.1, hz.2⟩)
    · exact (contDiffWithinAt_inter ((hU.inter (isOpen_lt continuous_const ℓ.continuous)).mem_nhds
        hyU)).1 ((hf.contDiffOn y ⟨⟨hy.1, hyU.2.out.le⟩, hyU.1⟩).mono (fun z hz ↦ by
          exact ⟨⟨hz.1.1, hz.2.2.out.le⟩, hz.2.1⟩) |>.congr (fun z hz ↦ by simp [hG, hz.2.2.out.le])
          (by simp [hG, hyU.2.out.le]))

/-- Hestenes extension across a polyhedral cone with nonempty interior: a map `C^r` (`r : ℕ`)
within `{y | ∀ j ∈ s, 0 ≤ ℓ j y} ∩ U`, `U` open, is the restriction of a map `C^r` on an open set
containing `{y | ∀ j ∈ s, 0 ≤ ℓ j y} ∩ U`; one facet at a time by
`HasFTaylorSeriesUpToOn.exists_contDiffOn_extension_of_nonneg`, reflecting along an interior
point. `ContDiffOn.exists_isOpen_contDiffOn_extension` drops the interior point. -/
theorem ContDiffOn.exists_isOpen_contDiffOn_extension_of_nonempty_interior {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*}
    {s : Finset ι} {ℓ : ι → E →L[ℝ] ℝ} (hs : (interior {y | ∀ j ∈ s, 0 ≤ ℓ j y}).Nonempty) {r : ℕ}
    {U : Set E} (hU : IsOpen U) {f : E → F}
    (hf : ContDiffOn ℝ r f ({y | ∀ j ∈ s, 0 ≤ ℓ j y} ∩ U)) :
    ∃ W, IsOpen W ∧ {y | ∀ j ∈ s, 0 ≤ ℓ j y} ∩ U ⊆ W ∧
      ∃ G : E → F, ContDiffOn ℝ r G W ∧ EqOn G f ({y | ∀ j ∈ s, 0 ≤ ℓ j y} ∩ U) := by
  classical
  obtain ⟨v, hv⟩ := hs
  induction s using Finset.induction_on generalizing U f with
  | empty =>
    exact ⟨U, hU, inter_subset_right, f,
      hf.mono fun y hy ↦ ⟨fun j hj ↦ absurd hj (Finset.notMem_empty j), hy⟩, eqOn_refl f _⟩
  | insert k T hk ih =>
    have hvT : v ∈ interior {y | ∀ j ∈ T, 0 ≤ ℓ j y} :=
      interior_mono (s := {y | ∀ j ∈ insert k T, 0 ≤ ℓ j y}) (t := {y | ∀ j ∈ T, 0 ≤ ℓ j y})
        (fun y hy j hj ↦ hy j (Finset.mem_insert_of_mem hj)) hv
    by_cases h0 : ℓ k = 0
    · simp only [Finset.forall_mem_insert, h0, zero_apply, le_refl,
        true_and] at hf ⊢
      exact ih hU hf hvT
    have hpos : 0 < ℓ k v := by
      simpa [← ((ℓ k).isOpenMap_of_ne_zero h0).preimage_interior_eq_interior_preimage
        (ℓ k).continuous, interior_Ici] using
        interior_mono (s := {y | ∀ j ∈ insert k T, 0 ≤ ℓ j y}) (t := ℓ k ⁻¹' Ici 0)
          (fun y hy ↦ hy k (Finset.mem_insert_self k T)) hv
    obtain ⟨W₁, hW₁, hsub₁, G₁, hG₁, hEq₁⟩ :=
      ((hf.ftaylorSeriesWithin ((uniqueDiffOn_convex (s := {y | ∀ j ∈ insert k T, 0 ≤ ℓ j y})
          (fun x hx y hy a b ha hb _ j hj ↦ by
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          exact add_nonneg (mul_nonneg ha (hx j hj)) (mul_nonneg hb (hy j hj))) ⟨v, hv⟩).inter
          hU)).mono fun y hy ↦ by exact ⟨(Finset.forall_mem_insert _ _ _).2 ⟨hy.1.2, hy.1.1⟩, hy.2⟩
        ).exists_contDiffOn_extension_of_nonneg (A := {y | ∀ j ∈ T, 0 ≤ ℓ j y}) hpos
        (fun y hy t ht j hj ↦ by
          rw [map_add, map_smul, smul_eq_mul]
          exact add_nonneg (hy j hj) (mul_nonneg ht (interior_subset hvT j hj))) hU
    obtain ⟨W, hW, hsub, G, hG, hEq⟩ := ih hW₁ hG₁ hvT
    exact ⟨W, hW, fun y hy ↦ hsub ⟨fun j hj ↦ hy.1 j (Finset.mem_insert_of_mem hj),
      hsub₁ ⟨hy.1 k (Finset.mem_insert_self k T), hy.2⟩⟩, G, hG, fun y hy ↦
      (hEq ⟨fun j hj ↦ hy.1 j (Finset.mem_insert_of_mem hj),
        hsub₁ ⟨hy.1 k (Finset.mem_insert_self k T), hy.2⟩⟩).trans
        (hEq₁ (hy.1 k (Finset.mem_insert_self k T)))⟩

/-- **Hestenes extension across a polyhedral cone.** A map `C^r` (`r : ℕ`) within
`C ∩ U`, `C = {y | ∀ j ∈ s, 0 ≤ ℓ j y}` and `U` open, is the restriction of a map `C^r` on an open
set containing `C ∩ U`. No hypothesis on the cone: one with empty interior lies in the closed
subspace cut out by its implicit equalities, which has finite codimension; for a continuous
projection `π` onto it, `π ⁻¹' C` is a cone with nonempty interior and `f ∘ π` agrees with `f` on
`C`. This beats Hestenes' half-space theorem by allowing corners and degenerate cones, in any real
normed space. -/
theorem ContDiffOn.exists_isOpen_contDiffOn_extension {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} {s : Finset ι}
    {ℓ : ι → E →L[ℝ] ℝ} {r : ℕ} {U : Set E} (hU : IsOpen U) {f : E → F}
    (hf : ContDiffOn ℝ r f ({y | ∀ j ∈ s, 0 ≤ ℓ j y} ∩ U)) :
    ∃ W, IsOpen W ∧ {y | ∀ j ∈ s, 0 ≤ ℓ j y} ∩ U ⊆ W ∧
      ∃ G : E → F, ContDiffOn ℝ r G W ∧ EqOn G f ({y | ∀ j ∈ s, 0 ≤ ℓ j y} ∩ U) := by
  classical
  let s₀ := s.filter fun j ↦ ∀ y, (∀ i ∈ s, 0 ≤ ℓ i y) → ℓ j y = 0
  let L : E →L[ℝ] (s₀ → ℝ) := ContinuousLinearMap.pi fun j ↦ ℓ j
  obtain ⟨P, hP⟩ := L.ker_closedComplemented_of_finiteDimensional_range
  let π : E →L[ℝ] E := L.ker.subtypeL ∘L P
  have hπ₀ (j : ι) (hj : j ∈ s₀) (y : E) : ℓ j (π y) = 0 :=
    congrFun (LinearMap.mem_ker.1 (P y).2) ⟨j, hj⟩
  have hπ (y : E) (hy : ∀ i ∈ s, 0 ≤ ℓ i y) : π y = y :=
    congrArg Subtype.val (hP ⟨y, LinearMap.mem_ker.2 (funext fun j ↦
      (Finset.mem_filter.1 j.2).2 y hy)⟩)
  have hw (j : ι) (hj : j ∈ s) (hj₀ : j ∉ s₀) : ∃ w, (∀ i ∈ s, 0 ≤ ℓ i w) ∧ 0 < ℓ j w := by
    obtain ⟨w, hw, hne⟩ : ∃ w, (∀ i ∈ s, 0 ≤ ℓ i w) ∧ ℓ j w ≠ 0 := by
      simpa [s₀, hj] using hj₀
    exact ⟨w, hw, (hw j hj).lt_of_ne' hne⟩
  choose! w hwC hwj using hw
  let s₁ := s.filter (· ∉ s₀)
  have hy₀C (i : ι) (hi : i ∈ s) : 0 ≤ ℓ i (∑ j ∈ s₁, w j) := by
    rw [map_sum]
    exact Finset.sum_nonneg fun j hj ↦
      hwC j (Finset.mem_filter.1 hj).1 (Finset.mem_filter.1 hj).2 i hi
  have hy₀ (j : ι) (hj : j ∈ s₁) : 0 < ℓ j (∑ j ∈ s₁, w j) := by
    rw [map_sum]
    exact (hwj j (Finset.mem_filter.1 hj).1 (Finset.mem_filter.1 hj).2).trans_le
      (Finset.single_le_sum (fun i hi ↦ hwC i (Finset.mem_filter.1 hi).1
        (Finset.mem_filter.1 hi).2 j (Finset.mem_filter.1 hj).1) hj)
  have hint : (interior {y | ∀ j ∈ s, 0 ≤ (ℓ j ∘L π) y}).Nonempty := by
    refine ⟨∑ j ∈ s₁, w j, mem_interior.2 ⟨{y | ∀ j ∈ s₁, 0 < ℓ j (π y)}, ?_, ?_, ?_⟩⟩
    · intro y hy j hj
      by_cases hj₀ : j ∈ s₀
      · exact (hπ₀ j hj₀ y).ge
      · exact (hy j (Finset.mem_filter.2 ⟨hj, hj₀⟩)).le
    · simp only [ofPred_forall]
      exact isOpen_biInter_finset fun j _ ↦ isOpen_lt continuous_const (by fun_prop)
    · intro j hj
      rw [hπ _ hy₀C]
      exact hy₀ j hj
  have hmem (y : E) (hy : y ∈ {y | ∀ j ∈ s, 0 ≤ ℓ j y} ∩ U) :
      y ∈ {y | ∀ j ∈ s, 0 ≤ (ℓ j ∘L π) y} ∩ π ⁻¹' U := by
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · rw [ContinuousLinearMap.comp_apply, hπ y hy.1]
      exact hy.1 j hj
    · rw [mem_preimage, hπ y hy.1]
      exact hy.2
  have hfπ : ContDiffOn ℝ r (f ∘ π) ({y | ∀ j ∈ s, 0 ≤ (ℓ j ∘L π) y} ∩ π ⁻¹' U) :=
    (hf.comp_continuousLinearMap π).mono fun y hy ↦ ⟨hy.1, hy.2⟩
  obtain ⟨W, hW, hsub, G, hG, hGf⟩ :=
    hfπ.exists_isOpen_contDiffOn_extension_of_nonempty_interior hint (hU.preimage π.continuous)
  exact ⟨W, hW, fun y hy ↦ hsub (hmem y hy), G, hG, fun y hy ↦
    (hGf (hmem y hy)).trans (congrArg f (hπ y hy.1))⟩

/-- Extension across a polyhedral cone near a point: a map `C^r` (`r : ℕ`) within
`{y | ∀ j, 0 ≤ ℓ j y} ∩ U`, `U` open, is near each point of `{y | ∀ j, 0 ≤ ℓ j y} ∩ U` the
restriction of a map `C^r` on a neighbourhood. The local form of
`ContDiffOn.exists_isOpen_contDiffOn_extension`. -/
theorem ContDiffOn.exists_contDiffOn_extension {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} [Fintype ι]
    {ℓ : ι → E →L[ℝ] ℝ} {r : ℕ} {U : Set E} (hU : IsOpen U) {f : E → F}
    (hf : ContDiffOn ℝ r f ({y | ∀ j, 0 ≤ ℓ j y} ∩ U)) {x₀ : E}
    (hx₀ : x₀ ∈ {y | ∀ j, 0 ≤ ℓ j y} ∩ U) :
    ∃ V ∈ 𝓝 x₀, ∃ G : E → F, ContDiffOn ℝ r G V ∧ EqOn G f ({y | ∀ j, 0 ≤ ℓ j y} ∩ V) := by
  obtain ⟨W, hW, hsub, G, hG, hEq⟩ := ContDiffOn.exists_isOpen_contDiffOn_extension
    (s := Finset.univ) (ℓ := ℓ) hU (hf.mono fun y hy ↦ ⟨fun j ↦ hy.1 j (Finset.mem_univ j), hy.2⟩)
  exact ⟨W ∩ U, inter_mem (hW.mem_nhds (hsub ⟨fun j _ ↦ hx₀.1 j, hx₀.2⟩)) (hU.mem_nhds hx₀.2),
    G, hG.mono inter_subset_left, fun y hy ↦ hEq ⟨fun j _ ↦ hy.1 j, hy.2.2⟩⟩

/-- On a closed set `s`, if every map `C^n` on `s ∩ u`, `u` open, agrees on `s ∩ u` with a map
`C^n` on an open set containing `s ∩ u`, then a map is `C^n` within `s` at `x` iff it agrees near
`x` on `insert x s` with a map `C^n` at `x`. -/
theorem IsClosed.contDiffWithinAt_iff_exists_contDiffAt {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {s : Set E} (hs : IsClosed s) {n : ℕ} {f : E → F} {x : E}
    (H : ∀ u, IsOpen u → ContDiffOn 𝕜 n f (s ∩ u) →
      ∃ g w, IsOpen w ∧ s ∩ u ⊆ w ∧ ContDiffOn 𝕜 n g w ∧ EqOn g f (s ∩ u)) :
    ContDiffWithinAt 𝕜 n f s x ↔ ∃ g, f =ᶠ[𝓝[insert x s] x] g ∧ ContDiffAt 𝕜 n g x := by
  refine ⟨fun hf ↦ ?_, fun ⟨g, hfg, hg⟩ ↦ hg.contDiffWithinAt.congr_of_eventuallyEq_insert hfg⟩
  by_cases hx : x ∈ s
  · obtain ⟨u, hu, hxu, hfu⟩ := hf.contDiffOn' le_rfl (by simp)
    rw [insert_eq_of_mem hx] at hfu ⊢
    obtain ⟨g, w, hw, hsw, hg, hgf⟩ := H u hu hfu
    exact ⟨g, mem_of_superset (inter_mem_nhdsWithin s (hu.mem_nhds hxu)) fun y hy ↦ (hgf hy).symm,
      hg.contDiffAt (hw.mem_nhds (hsw ⟨hx, hxu⟩))⟩
  · refine ⟨fun _ ↦ f x, mem_nhdsWithin.2 ⟨sᶜ, hs.isOpen_compl, hx, fun y hy ↦ ?_⟩,
      contDiffAt_const⟩
    rcases hy.2 with rfl | hys
    · rfl
    · exact absurd hys hy.1

/-- **`C^r` within a polyhedral cone is the restriction of a `C^r` map.** A map is `C^r`
(`r : ℕ`) within `C = {y | ∀ j ∈ s, 0 ≤ ℓ j y}` at `x` iff it agrees near `x` on `insert x C` with
a map `C^r` at `x`; the form of `analyticWithinAt_iff_exists_analyticAt`. The ranges of
`modelWithCornersEuclideanHalfSpace`, `modelWithCornersEuclideanQuadrant` and their products are
such cones. -/
theorem contDiffWithinAt_polyhedralCone_iff_exists_contDiffAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type*} {s : Finset ι} {ℓ : ι → E →L[ℝ] ℝ} {r : ℕ} {f : E → F} {x : E} :
    ContDiffWithinAt ℝ r f {y | ∀ j ∈ s, 0 ≤ ℓ j y} x ↔
      ∃ g, f =ᶠ[𝓝[insert x {y | ∀ j ∈ s, 0 ≤ ℓ j y}] x] g ∧ ContDiffAt ℝ r g x := by
  refine IsClosed.contDiffWithinAt_iff_exists_contDiffAt ?_ fun u hu hf ↦ ?_
  · simp only [ofPred_forall]
    exact isClosed_biInter fun j _ ↦ isClosed_le continuous_const (ℓ j).continuous
  · obtain ⟨W, hW, hsub, G, hG, hGf⟩ := hf.exists_isOpen_contDiffOn_extension hu
    exact ⟨G, W, hW, hsub, hG, hGf⟩

/-- An analytic map within any set is near each point the restriction of a map analytic at that
point: the `C^ω` form of `analyticWithinAt_iff_exists_analyticAt`, with no hypothesis on the set.
-/
theorem contDiffWithinAt_omega_iff_exists_contDiffAt {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [CompleteSpace F] {s : Set E} {f : E → F} {x : E} :
    ContDiffWithinAt 𝕜 ω f s x ↔ ∃ g, f =ᶠ[𝓝[insert x s] x] g ∧ ContDiffAt 𝕜 ω g x := by
  rw [contDiffWithinAt_omega_iff_analyticWithinAt, analyticWithinAt_iff_exists_analyticAt]
  refine exists_congr fun g ↦ and_congr_right fun _ ↦ ⟨fun h ↦ h.contDiffAt, fun h ↦ ?_⟩
  rw [← contDiffWithinAt_univ, contDiffWithinAt_omega_iff_analyticWithinAt,
    analyticWithinAt_univ] at h
  exact h

/-- Maps that agree on a set of unique differentiability have the same derivatives within it; at a
point where one of them is `C^n`, these are its derivatives, to order `n`. So an extension of `f`
from `s` has the derivatives of `f` within `s` on `s`. -/
theorem Set.EqOn.iteratedFDerivWithin_eq_iteratedFDeriv {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {f g : E → F} {s : Set E} {x : E} {n : ℕ∞ω} {k : ℕ} (hfg : EqOn f g s)
    (hs : UniqueDiffOn 𝕜 s) (hg : ContDiffAt 𝕜 n g x) (hx : x ∈ s) (hk : k ≤ n) :
    iteratedFDerivWithin 𝕜 k f s x = iteratedFDeriv 𝕜 k g x :=
  (iteratedFDerivWithin_congr hfg hx k).trans
    (_root_.iteratedFDerivWithin_eq_iteratedFDeriv hs (hg.of_le hk) hx)
