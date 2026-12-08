/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# `C^r` extension across a polyhedral cone

Hestenes reflection (Stokes F5): a map `C^r` within `{y | ∀ j ∈ s, 0 ≤ ℓ j y} ∩ U`, `r : ℕ`, `U`
open, the cone with nonempty interior, is the restriction of a map `C^r` on an open set
containing it (`ContDiffOn.exists_isOpen_contDiffOn_extension`); for linearly independent `ℓ`
this is the local form `ContDiffOn.exists_contDiffOn_extension_of_linearIndependent`. One facet at
a time: the oblique reflections `y ↦ y + (cᵢ - 1) ℓ(y) v` (`cᵢ < 0`, `ℓ v = 1`) fix the facet,
map `{ℓ ≤ 0}` into `{ℓ ≥ 0}`, and keep the other constraints when `v` is interior; the weights
`aᵢ` solve the Vandermonde system `∑ aᵢ cᵢ ^ k = 1`, `k ≤ r`
(`Matrix.exists_sum_mul_pow_eq_of_injective`), which is exactly the matching of the two Taylor
series on the facet (`ContinuousMultilinearMap.sum_smul_compContinuousLinearMap_id_add_smulRight`);
the pieces glue by `HasFTaylorSeriesUpToOn.union`.

Hypotheses. No completeness and no finite dimensionality (Final6's `FiniteDimensional ℝ E` on
the local form is cut): only uniqueness of derivatives within the convex cone, which its interior
point gives. Forced: `IsOpen U` (`s = ∅`, `r = 1`, `U = {0} ∪ {1 / n}`, `f (1 / n) = (-1) ^ n / n²`
is `C¹` within `U` with derivative `0`, while a `C¹` extension has slopes near `±2` on
`[1 / (n + 1), 1 / n]`). The route's, not shown forced: nonempty interior (cones with empty
interior are Whitney's problem, owed); `r : ℕ` (`r + 1` moments; `r = ∞` needs Seeley's infinite
family, owed, with whether `CompleteSpace F` is then forced); in the facet step, the stability of
`A` along `v` and `0 < ℓ v`. Linear independence in the local form is one way to an interior
point, not forced (a repeated functional).

Upstream target: a new `Mathlib/Analysis/Calculus/ContDiff/Extension.lean`;
`HasFTaylorSeriesUpToOn.union` beside `HasFTaylorSeriesUpToOn.mono`, the multilinear identity in
`Topology/Algebra/Module/Multilinear/Basic.lean`, the Vandermonde solution in
`LinearAlgebra/Vandermonde.lean`.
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

/-- **Hestenes matching**: if `∑ aᵢ cᵢ ^ k = 1` for `k ≤ r`, the average of a multilinear map of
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

/-- **Gluing Taylor series** across relatively closed pieces: a series of `f` on `s` and on `t` is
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

/-- **Hestenes extension across one facet**: a map with a Taylor series up to order `r : ℕ` on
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

/-- **Hestenes extension across a polyhedral cone**: a map `C^r` (`r : ℕ`) within
`{y | ∀ j ∈ s, 0 ≤ ℓ j y} ∩ U`, `U` open, the cone with nonempty interior, is the restriction of
a map `C^r` on an open set containing `{y | ∀ j ∈ s, 0 ≤ ℓ j y} ∩ U`; one facet at a time by
`HasFTaylorSeriesUpToOn.exists_contDiffOn_extension_of_nonneg`, reflecting along an interior
point. -/
theorem ContDiffOn.exists_isOpen_contDiffOn_extension {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} {s : Finset ι}
    {ℓ : ι → E →L[ℝ] ℝ} (hs : (interior {y | ∀ j ∈ s, 0 ≤ ℓ j y}).Nonempty) {r : ℕ}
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

/-- **Extension across a simplicial cone** (F5, the L3a corner brick; Hestenes reflection in each
active facet): a map `C^r` within `{∀ j, 0 ≤ ℓ j}`, `ℓ` independent, extends `C^r` near a point.
The local form of `ContDiffOn.exists_isOpen_contDiffOn_extension`: independence gives `v` with
`ℓ j v = 1` for all `j`, an interior point of the cone. -/
theorem ContDiffOn.exists_contDiffOn_extension_of_linearIndependent {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {d : ℕ} {ℓ : Fin d → E →L[ℝ] ℝ} (hℓ : LinearIndependent ℝ ℓ) {r : ℕ}
    {U : Set E} (hU : IsOpen U) {f : E → F} (hf : ContDiffOn ℝ r f ({y | ∀ j, 0 ≤ ℓ j y} ∩ U))
    {x₀ : E} (hx₀ : x₀ ∈ {y | ∀ j, 0 ≤ ℓ j y} ∩ U) :
    ∃ V ∈ 𝓝 x₀, ∃ G : E → F, ContDiffOn ℝ r G V ∧ EqOn G f ({y | ∀ j, 0 ≤ ℓ j y} ∩ V) := by
  obtain ⟨v, hv⟩ := LinearMap.range_eq_top.1 (by
    rw [← Submodule.span_eq (LinearMap.range (LinearMap.pi fun j ↦ (ℓ j : E →ₗ[ℝ] ℝ))),
      LinearMap.coe_range]
    exact span_flip_eq_top_iff_linearIndependent.2 (Fintype.linearIndependent_iff.2 fun g hg ↦
      Fintype.linearIndependent_iff.1 hℓ g (ContinuousLinearMap.ext fun y ↦ by
        simpa using congrFun hg y))) fun _ ↦ (1 : ℝ)
  obtain ⟨W, hW, hsub, G, hG, hEq⟩ := ContDiffOn.exists_isOpen_contDiffOn_extension
    (s := Finset.univ) (ℓ := ℓ) ⟨v, interior_maximal (t := ⋂ j, {y | 0 < ℓ j y})
      (s := {y | ∀ j ∈ Finset.univ, 0 ≤ ℓ j y})
      (fun y hy j _ ↦ (mem_iInter.1 hy j).out.le)
      (isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const (ℓ j).continuous)
      (mem_iInter.2 fun j ↦ by
        rw [Set.mem_ofPred_eq, (by simpa using congrFun hv j : ℓ j v = 1)]
        exact one_pos)⟩ hU
    (hf.mono fun y hy ↦ ⟨fun j ↦ hy.1 j (Finset.mem_univ j), hy.2⟩)
  exact ⟨W ∩ U, inter_mem (hW.mem_nhds (hsub ⟨fun j _ ↦ hx₀.1 j, hx₀.2⟩)) (hU.mem_nhds hx₀.2),
    G, hG.mono inter_subset_left, fun y hy ↦ hEq ⟨fun j _ ↦ hy.1 j, hy.2.2⟩⟩
