/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Module.Bases
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Extend
public import PseudoRiemannian.ToMathlib.Topology.MetricSpace.Ultra.Completion

/-!
# `t`-orthogonal families and Schauder bases of ultrametric normed spaces

A family `e : ι → X` in a normed space over a normed field is `t`-orthogonal when every finite
linear combination dominates each of its terms up to the factor `t`:
`t * (‖l i‖ * ‖e i‖) ≤ ‖∑ j, l j • e j‖`. For `t = 1` this is orthogonality in van Rooij's sense;
over `ℝ` the construction below stops at `t ≤ 1/2` (`exists_riesz_chain_not_tOrthogonal`).

The file proves the non-archimedean Gram–Schmidt theorem: an ultrametric normed space with a
countable set of dense span, over a **complete** field, has, for every `0 < t < 1`, a
`t`-orthogonal family with dense span, and hence an unconditional Schauder basis whose
coordinates obey `‖coord i y‖ * ‖e i‖ ≤ t⁻¹ * ‖y‖`. The space itself is **not** assumed complete,
nor finite-dimensional, and the field is not assumed ultrametric (it is, as soon as `X ≠ 0`).

## Main results

* `exists_riesz_coset`: Riesz's lemma with the witness kept inside a prescribed coset `x + D`.
  Mathlib's `riesz_lemma` proves the same bound for a point chosen by its proof; a greedy
  orthogonalisation has to prescribe the point.
* `TOrthogonal`: the `t`-orthogonality predicate, with its coefficient functionals
  (`TOrthogonal.spanCoord` on the span, `TOrthogonal.coord` on the whole space).
* `tOrthogonal_of_riesz`: a sequence obtained by successive Riesz steps over an increasing chain
  of subspaces is `t`-orthogonal for `t` below all partial products of the rates. This is the one
  place where `IsUltrametricDist X` is used.
* `TOrthogonal.toUnconditionalSchauderBasis`: a `t`-orthogonal family of nonzero vectors with
  dense span is an unconditional Schauder basis, with coordinate bound `t⁻¹`.
* `exists_unconditionalSchauderBasis_of_countable_dense_span` and
  `exists_unconditionalSchauderBasis_of_separableSpace`: the Gram–Schmidt theorem.

## Sharpness

Each hypothesis of the Gram–Schmidt theorem is refuted by a theorem, not by a failed compile:

* `exists_riesz_chain_not_tOrthogonal`: over `ℝ` a Riesz chain with all rates `1` is not
  `t`-orthogonal for any `t > 1/2`, so `IsUltrametricDist X` cannot be dropped from
  `tOrthogonal_of_riesz`;
* `not_nonempty_unconditionalSchauderBasis_nat_of_finiteDimensional`: the `ℕ`-indexed form of
  the conclusion is false in finite dimension, which is why the index set is a subset of `ℕ`;
* `UniformSpace.Completion.isEmpty_unconditionalSchauderBasis_of_not_completeSpace`: over an
  incomplete ultrametric field, `Completion 𝕜` is an ultrametric Banach space with a one-point
  set of dense span and no Schauder basis at all, so `CompleteSpace 𝕜` cannot be dropped.

## References

A. C. M. van Rooij, *Non-Archimedean Functional Analysis*, Dekker 1978, 3.16 and 5.5, is the
classical statement for spaces of countable type; it is cited here through Schikhof's survey,
the book itself having not been consulted. The proof below is elementary and self-contained.

Upstream target: a new `Mathlib/Analysis/Normed/Module/Bases/Ultrametric.lean`.
-/

@[expose] public section

open Filter Topology

section Riesz

variable {𝕜 : Type*} [NormedField 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **Riesz's lemma inside a coset.** For a closed subspace `D`, a point `x ∉ D` and `s < 1`
there is a `d ∈ D` such that `x - d` is at distance at least `s * ‖x - d‖` from `D`.
`riesz_lemma` gives the same bound for a point chosen by its proof; here the point is prescribed
modulo `D`, which is what a greedy orthogonalisation needs. -/
theorem exists_riesz_coset {D : Submodule 𝕜 X} (hD : IsClosed (D : Set X)) {x : X} (hx : x ∉ D)
    {s : ℝ} (hs : s < 1) : ∃ d ∈ D, x - d ∉ D ∧ ∀ y ∈ D, s * ‖x - d‖ ≤ ‖x - d - y‖ := by
  have hne : (D : Set X).Nonempty := ⟨0, D.zero_mem⟩
  have hδ : 0 < Metric.infDist x (D : Set X) :=
    lt_of_le_of_ne Metric.infDist_nonneg fun h ↦ hx ((hD.mem_iff_infDist_zero hne).2 h.symm)
  rcases le_or_gt s 0 with hs0 | hs0
  · exact ⟨0, D.zero_mem, by simpa using hx, fun y _ ↦
      (mul_nonpos_of_nonpos_of_nonneg hs0 (norm_nonneg _)).trans (norm_nonneg _)⟩
  · set δ := Metric.infDist x (D : Set X)
    have hlt : δ < δ / s := by rw [lt_div_iff₀ hs0]; nlinarith
    obtain ⟨d, hd, hdlt⟩ := (Metric.infDist_lt_iff hne).1 hlt
    refine ⟨d, hd, fun hmem ↦ hx (by simpa using D.add_mem hmem hd), fun y hy ↦ ?_⟩
    have h1 : δ ≤ ‖x - d - y‖ := by
      have h2 := Metric.infDist_le_dist_of_mem (x := x) (D.add_mem hd hy)
      rw [dist_eq_norm] at h2
      simpa [sub_sub] using h2
    have h3 : ‖x - d‖ < δ / s := by rwa [dist_eq_norm] at hdlt
    calc s * ‖x - d‖ ≤ s * (δ / s) := by gcongr
      _ = δ := by field_simp
      _ ≤ ‖x - d - y‖ := h1

end Riesz

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] {ι : Type*}

variable (𝕜) in
/-- A family `e : ι → X` is `t`-orthogonal when every finite linear combination dominates each of
its terms up to the factor `t`. For `t = 1` this is van Rooij's orthogonality. -/
def TOrthogonal (t : ℝ) (e : ι → X) : Prop :=
  ∀ (l : ι →₀ 𝕜) (i : ι), t * (‖l i‖ * ‖e i‖) ≤ ‖Finsupp.linearCombination 𝕜 e l‖

private theorem isUniformInducing_subtypeL (S : Submodule 𝕜 X) : IsUniformInducing S.subtypeL :=
  isUniformEmbedding_subtype_val.isUniformInducing

private theorem denseRange_subtypeL {S : Submodule 𝕜 X} (hd : Dense (S : Set X)) :
    DenseRange S.subtypeL := by
  simpa [DenseRange, Submodule.coe_subtypeL, Subtype.range_coe] using hd

namespace TOrthogonal

variable {t : ℝ} {e : ι → X}

/-- A `t`-orthogonal family of nonzero vectors is linearly independent. -/
theorem linearIndependent (h : TOrthogonal 𝕜 t e) (ht : 0 < t) (he : ∀ i, e i ≠ 0) :
    LinearIndependent 𝕜 e := by
  rw [linearIndependent_iff]
  intro l hl
  ext i
  have h1 := h l i
  rw [hl, norm_zero] at h1
  have h2 : ‖l i‖ * ‖e i‖ ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) ht
  have h3 : 0 < ‖e i‖ := norm_pos_iff.2 (he i)
  have h4 : ‖l i‖ ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) h3
  simpa using le_antisymm h4 (norm_nonneg _)

/-- The restriction of a `t`-orthogonal family along an injection is `t`-orthogonal. -/
theorem comp_injective (h : TOrthogonal 𝕜 t e) {κ : Type*} {f : κ → ι}
    (hf : Function.Injective f) : TOrthogonal 𝕜 t (e ∘ f) := by
  intro l j
  have h1 := h (l.mapDomain f) (f j)
  rwa [Finsupp.mapDomain_apply_of_injective hf, Finsupp.linearCombination_mapDomain] at h1

/-- `t`-orthogonality bounds the coefficients of a vector of the span by its norm. -/
theorem norm_repr_le (h : TOrthogonal 𝕜 t e) (ht : 0 < t) (he : ∀ i, e i ≠ 0) (i : ι)
    (y : Submodule.span 𝕜 (Set.range e)) :
    ‖(h.linearIndependent ht he).repr y i‖ ≤ (t * ‖e i‖)⁻¹ * ‖y‖ := by
  have hrepr := (h.linearIndependent ht he).linearCombination_repr y
  have key := h ((h.linearIndependent ht he).repr y) i
  rw [hrepr] at key
  have hei : 0 < ‖e i‖ := norm_pos_iff.2 (he i)
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
  calc ‖(h.linearIndependent ht he).repr y i‖ * (t * ‖e i‖)
      = t * (‖(h.linearIndependent ht he).repr y i‖ * ‖e i‖) := by ring
    _ ≤ ‖(y : X)‖ := key
    _ = ‖y‖ := rfl

/-- The `i`-th coefficient functional on the span of a `t`-orthogonal family, of norm at most
`(t * ‖e i‖)⁻¹`. The field is not assumed complete here. -/
noncomputable def spanCoord (h : TOrthogonal 𝕜 t e) (ht : 0 < t) (he : ∀ i, e i ≠ 0) (i : ι) :
    Submodule.span 𝕜 (Set.range e) →L[𝕜] 𝕜 :=
  LinearMap.mkContinuous ((Finsupp.lapply i).comp (h.linearIndependent ht he).repr)
    (t * ‖e i‖)⁻¹ fun y ↦ h.norm_repr_le ht he i y

theorem spanCoord_apply (h : TOrthogonal 𝕜 t e) (ht : 0 < t) (he : ∀ i, e i ≠ 0) (i : ι)
    (y : Submodule.span 𝕜 (Set.range e)) :
    h.spanCoord ht he i y = (h.linearIndependent ht he).repr y i := rfl

theorem norm_spanCoord_le (h : TOrthogonal 𝕜 t e) (ht : 0 < t) (he : ∀ i, e i ≠ 0) (i : ι) :
    ‖h.spanCoord ht he i‖ ≤ (t * ‖e i‖)⁻¹ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

variable [CompleteSpace 𝕜]

/-- The `i`-th coefficient functional of a `t`-orthogonal family on the whole space, the
continuous extension of `spanCoord` across the closure of the span. Its value off that closure
is arbitrary, so every lemma about it asks for a dense span. -/
noncomputable def coord (h : TOrthogonal 𝕜 t e) (ht : 0 < t) (he : ∀ i, e i ≠ 0) (i : ι) :
    X →L[𝕜] 𝕜 :=
  (h.spanCoord ht he i).extend (Submodule.span 𝕜 (Set.range e)).subtypeL

theorem coord_coe (h : TOrthogonal 𝕜 t e) (ht : 0 < t) (he : ∀ i, e i ≠ 0)
    (hd : Dense (Submodule.span 𝕜 (Set.range e) : Set X)) (i : ι)
    (y : Submodule.span 𝕜 (Set.range e)) :
    h.coord ht he i (y : X) = (h.linearIndependent ht he).repr y i :=
  ContinuousLinearMap.extend_eq (h.spanCoord ht he i) (denseRange_subtypeL hd)
    (isUniformInducing_subtypeL _) y

theorem norm_coord_le (h : TOrthogonal 𝕜 t e) (ht : 0 < t) (he : ∀ i, e i ≠ 0)
    (hd : Dense (Submodule.span 𝕜 (Set.range e) : Set X)) (i : ι) :
    ‖h.coord ht he i‖ ≤ (t * ‖e i‖)⁻¹ :=
  (ContinuousLinearMap.opNorm_extend_le (f := h.spanCoord ht he i)
      (e := (Submodule.span 𝕜 (Set.range e)).subtypeL) (N := 1) (denseRange_subtypeL hd)
      fun x ↦ by simp).trans (by simpa using h.norm_spanCoord_le ht he i)

@[simp]
theorem coord_apply_self (h : TOrthogonal 𝕜 t e) (ht : 0 < t) (he : ∀ i, e i ≠ 0)
    (hd : Dense (Submodule.span 𝕜 (Set.range e) : Set X)) (i : ι) :
    h.coord ht he i (e i) = 1 := by
  have hmem : e i ∈ Submodule.span 𝕜 (Set.range e) := Submodule.subset_span ⟨i, rfl⟩
  rw [show e i = ((⟨e i, hmem⟩ : Submodule.span 𝕜 (Set.range e)) : X) from rfl,
    h.coord_coe ht he hd, (h.linearIndependent ht he).repr_eq_single i ⟨e i, hmem⟩ rfl]
  simp

theorem coord_apply_of_ne (h : TOrthogonal 𝕜 t e) (ht : 0 < t) (he : ∀ i, e i ≠ 0)
    (hd : Dense (Submodule.span 𝕜 (Set.range e) : Set X)) {i j : ι} (hij : i ≠ j) :
    h.coord ht he i (e j) = 0 := by
  have hmem : e j ∈ Submodule.span 𝕜 (Set.range e) := Submodule.subset_span ⟨j, rfl⟩
  rw [show e j = ((⟨e j, hmem⟩ : Submodule.span 𝕜 (Set.range e)) : X) from rfl,
    h.coord_coe ht he hd, (h.linearIndependent ht he).repr_eq_single j ⟨e j, hmem⟩ rfl]
  simp [Ne.symm hij]

/-- The uniform bound `‖coord i y‖ * ‖e i‖ ≤ t⁻¹ * ‖y‖`: the constant does not depend on `i`,
although the norm of `coord i` alone does. -/
theorem norm_coord_mul_norm_le (h : TOrthogonal 𝕜 t e) (ht : 0 < t) (he : ∀ i, e i ≠ 0)
    (hd : Dense (Submodule.span 𝕜 (Set.range e) : Set X)) (i : ι) (y : X) :
    ‖h.coord ht he i y‖ * ‖e i‖ ≤ t⁻¹ * ‖y‖ := by
  have hei : 0 < ‖e i‖ := norm_pos_iff.2 (he i)
  have h1 : ‖h.coord ht he i y‖ ≤ (t * ‖e i‖)⁻¹ * ‖y‖ :=
    ((h.coord ht he i).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (h.norm_coord_le ht he hd i) (norm_nonneg y))
  calc ‖h.coord ht he i y‖ * ‖e i‖ ≤ ((t * ‖e i‖)⁻¹ * ‖y‖) * ‖e i‖ := by gcongr
    _ = t⁻¹ * ‖y‖ := by field_simp

/-- The expansion of a vector in a `t`-orthogonal family with dense span converges to it,
unconditionally. `X` is **not** assumed complete: the partial sums are compared with `y`
directly, and the comparison is where `IsUltrametricDist X` is used. -/
theorem hasSum_coord [IsUltrametricDist X] (h : TOrthogonal 𝕜 t e) (ht : 0 < t) (ht1 : t ≤ 1)
    (he : ∀ i, e i ≠ 0) (hd : Dense (Submodule.span 𝕜 (Set.range e) : Set X)) (y : X) :
    HasSum (fun i ↦ h.coord ht he i y • e i) y := by
  classical
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨z, hzmem, hz⟩ : ∃ z ∈ (Submodule.span 𝕜 (Set.range e) : Set X), ‖y - z‖ < t * ε := by
    obtain ⟨z, hzmem, hz⟩ := Metric.mem_closure_iff.1 (hd.closure_eq ▸ Set.mem_univ y)
      (t * ε) (by positivity)
    exact ⟨z, hzmem, by rwa [dist_eq_norm] at hz⟩
  set z' : Submodule.span 𝕜 (Set.range e) := ⟨z, hzmem⟩
  set l := (h.linearIndependent ht he).repr z'
  refine ⟨l.support, fun B hB ↦ ?_⟩
  have h1 : z = ∑ i ∈ l.support, l i • e i := by
    have h2 := (h.linearIndependent ht he).linearCombination_repr z'
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at h2
    exact h2.symm
  have hzsum : z = ∑ i ∈ B, h.coord ht he i z • e i :=
    calc z = ∑ i ∈ l.support, l i • e i := h1
      _ = ∑ i ∈ B, l i • e i := Finset.sum_subset hB fun i _ hi ↦ by
          rw [Finsupp.notMem_support_iff.1 hi, zero_smul]
      _ = ∑ i ∈ B, h.coord ht he i z • e i := Finset.sum_congr rfl fun i _ ↦ by
          rw [show z = (z' : X) from rfl, h.coord_coe ht he hd i]
  have hdiff : ∑ i ∈ B, h.coord ht he i y • e i - y
      = ∑ i ∈ B, h.coord ht he i (y - z) • e i - (y - z) := by
    simp only [map_sub, sub_smul, Finset.sum_sub_distrib]
    rw [← hzsum]
    abel
  have hb : ‖∑ i ∈ B, h.coord ht he i (y - z) • e i‖ ≤ t⁻¹ * ‖y - z‖ :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ ↦ by
      rw [norm_smul]
      exact h.norm_coord_mul_norm_le ht he hd i _
  have hinv : 1 ≤ t⁻¹ := (one_le_inv₀ ht).2 ht1
  rw [dist_eq_norm, hdiff]
  calc ‖∑ i ∈ B, h.coord ht he i (y - z) • e i - (y - z)‖
      ≤ max ‖∑ i ∈ B, h.coord ht he i (y - z) • e i‖ ‖y - z‖ := by
        have h3 := IsUltrametricDist.norm_add_le_max
          (∑ i ∈ B, h.coord ht he i (y - z) • e i) (-(y - z))
        rwa [norm_neg, ← sub_eq_add_neg] at h3
    _ ≤ t⁻¹ * ‖y - z‖ := max_le hb (le_mul_of_one_le_left (norm_nonneg _) hinv)
    _ < t⁻¹ * (t * ε) := by gcongr
    _ = ε := by field_simp

/-- A `t`-orthogonal family of nonzero vectors with dense span in an ultrametric normed space
over a complete field is an unconditional Schauder basis. -/
noncomputable def toUnconditionalSchauderBasis [IsUltrametricDist X] (h : TOrthogonal 𝕜 t e)
    (ht : 0 < t) (ht1 : t ≤ 1) (he : ∀ i, e i ≠ 0)
    (hd : Dense (Submodule.span 𝕜 (Set.range e) : Set X)) :
    UnconditionalSchauderBasis ι 𝕜 X where
  basis := e
  coord := h.coord ht he
  ortho i j := by
    rcases eq_or_ne i j with rfl | hij
    · simp [h.coord_apply_self ht he hd]
    · simp [h.coord_apply_of_ne ht he hd hij, Ne.symm hij]
  expansion y := h.hasSum_coord ht ht1 he hd y

@[simp]
theorem coe_toUnconditionalSchauderBasis [IsUltrametricDist X] (h : TOrthogonal 𝕜 t e)
    (ht : 0 < t) (ht1 : t ≤ 1) (he : ∀ i, e i ≠ 0)
    (hd : Dense (Submodule.span 𝕜 (Set.range e) : Set X)) :
    ⇑(h.toUnconditionalSchauderBasis ht ht1 he hd) = e := rfl

@[simp]
theorem toUnconditionalSchauderBasis_coord [IsUltrametricDist X] (h : TOrthogonal 𝕜 t e)
    (ht : 0 < t) (ht1 : t ≤ 1) (he : ∀ i, e i ≠ 0)
    (hd : Dense (Submodule.span 𝕜 (Set.range e) : Set X)) :
    (h.toUnconditionalSchauderBasis ht ht1 he hd).coord = h.coord ht he := rfl

/-- The basis constant of a `t`-orthogonal basis is `t⁻¹`. -/
theorem norm_coord_toUnconditionalSchauderBasis_mul_norm_le [IsUltrametricDist X]
    (h : TOrthogonal 𝕜 t e) (ht : 0 < t) (ht1 : t ≤ 1) (he : ∀ i, e i ≠ 0)
    (hd : Dense (Submodule.span 𝕜 (Set.range e) : Set X)) (i : ι) (y : X) :
    ‖(h.toUnconditionalSchauderBasis ht ht1 he hd).coord i y‖ *
        ‖h.toUnconditionalSchauderBasis ht ht1 he hd i‖ ≤ t⁻¹ * ‖y‖ :=
  h.norm_coord_mul_norm_le ht he hd i y

end TOrthogonal

/-! ### Riesz chains

A sequence built by successive Riesz steps over an increasing chain of subspaces is
`t`-orthogonal as soon as the ambient norm is ultrametric.
-/

/-- **A Riesz chain is uniformly `t`-orthogonal.** If `e n` is `s n`-far from a subspace `D n`
containing `e 0, …, e (n-1)`, then `e` is `t`-orthogonal for every `t` below all the partial
products of the rates. Without `IsUltrametricDist X` this is false
(`exists_riesz_chain_not_tOrthogonal`). -/
theorem tOrthogonal_of_riesz [IsUltrametricDist X] {e : ℕ → X} {D : ℕ → Submodule 𝕜 X}
    {s : ℕ → ℝ} (hs₀ : ∀ n, 0 < s n) (hs₁ : ∀ n, s n ≤ 1)
    (hmem : ∀ m n : ℕ, m < n → e m ∈ D n)
    (hR : ∀ n, ∀ y ∈ D n, s n * ‖e n‖ ≤ ‖e n - y‖)
    {t : ℝ} (hT : ∀ n, t ≤ ∏ m ∈ Finset.range n, s m) : TOrthogonal 𝕜 t e := by
  have main : ∀ n : ℕ, ∀ l : ℕ →₀ 𝕜, (∀ i, n ≤ i → l i = 0) → ∀ i : ℕ,
      (∏ m ∈ Finset.range n, s m) * (‖l i‖ * ‖e i‖)
        ≤ ‖Finsupp.linearCombination 𝕜 e l‖ := by
    intro n
    induction n with
    | zero =>
      intro l hl i
      have hz : l = 0 := by ext j; exact hl j (Nat.zero_le j)
      simp [hz]
    | succ n ih =>
      intro l hl i
      have hsne : s n ≠ 0 := (hs₀ n).ne'
      set Q := ∏ m ∈ Finset.range n, s m
      have hQpos : 0 < Q := Finset.prod_pos fun m _ ↦ hs₀ m
      have hQle : Q ≤ 1 := Finset.prod_le_one₀ (fun m _ ↦ (hs₀ m).le) fun m _ ↦ hs₁ m
      have hprod : (∏ m ∈ Finset.range (n + 1), s m) = Q * s n := Finset.prod_range_succ _ _
      set l' := l.erase n with hl'
      have hl'zero : ∀ j, n ≤ j → l' j = 0 := by
        intro j hj
        rcases eq_or_lt_of_le hj with rfl | hlt
        · simp [hl']
        · rw [hl', Finsupp.erase_ne (by omega : j ≠ n)]
          exact hl j (by omega)
      set v := Finsupp.linearCombination 𝕜 e l with hv
      set v' := Finsupp.linearCombination 𝕜 e l' with hv'
      have hvv : v = v' + l n • e n := by
        conv_lhs => rw [hv, ← Finsupp.erase_add_single n l]
        rw [map_add, Finsupp.linearCombination_single]
      have hv'mem : v' ∈ D n := by
        rw [hv', Finsupp.linearCombination_apply, Finsupp.sum]
        refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ (hmem j n ?_)
        by_contra hcon
        exact (Finsupp.mem_support_iff.1 hj) (hl'zero j (Nat.le_of_not_lt hcon))
      have htop : s n * (‖l n‖ * ‖e n‖) ≤ ‖v‖ := by
        rcases eq_or_ne (l n) 0 with h0 | h0
        · rw [h0]; simp
        · have hy : (-(l n)⁻¹) • v' ∈ D n := Submodule.smul_mem _ _ hv'mem
          have hfac : v = l n • (e n - (-(l n)⁻¹) • v') := by
            rw [hvv, smul_sub, smul_smul, mul_neg, mul_inv_cancel₀ h0, neg_smul, one_smul,
              sub_neg_eq_add, add_comm]
          rw [hfac, norm_smul]
          calc s n * (‖l n‖ * ‖e n‖) = ‖l n‖ * (s n * ‖e n‖) := by ring
            _ ≤ ‖l n‖ * ‖e n - (-(l n)⁻¹) • v'‖ := by gcongr; exact hR n _ hy
      have hinv : 1 ≤ (s n)⁻¹ := by
        have hp := hs₀ n
        have hc : s n * (s n)⁻¹ = 1 := mul_inv_cancel₀ hsne
        nlinarith [inv_pos.2 hp, hs₁ n]
      rcases lt_trichotomy i n with hi | hi | hi
      · have hvle : ‖v'‖ ≤ (s n)⁻¹ * ‖v‖ := by
          have heq : v' = v + -(l n • e n) := by rw [hvv]; abel
          have hult : ‖v'‖ ≤ max ‖v‖ ‖l n • e n‖ := by
            have h4 := IsUltrametricDist.norm_add_le_max v (-(l n • e n))
            rwa [norm_neg, ← heq] at h4
          have hb : ‖l n • e n‖ ≤ (s n)⁻¹ * ‖v‖ := by
            rw [norm_smul, le_inv_mul_iff₀ (hs₀ n)]
            exact htop
          have hb2 : ‖v‖ ≤ (s n)⁻¹ * ‖v‖ := le_mul_of_one_le_left (norm_nonneg v) hinv
          exact hult.trans (max_le hb2 hb)
        have hli : l' i = l i := by rw [hl', Finsupp.erase_ne (by omega : i ≠ n)]
        have hIH := ih l' hl'zero i
        rw [hli] at hIH
        rw [hprod]
        calc Q * s n * (‖l i‖ * ‖e i‖) = s n * (Q * (‖l i‖ * ‖e i‖)) := by ring
          _ ≤ s n * ‖v'‖ := by gcongr; exact (hs₀ n).le
          _ ≤ s n * ((s n)⁻¹ * ‖v‖) := by gcongr; exact (hs₀ n).le
          _ = ‖v‖ := by field_simp
      · rw [hprod, hi]
        have hnn : 0 ≤ s n * (‖l n‖ * ‖e n‖) :=
          mul_nonneg (hs₀ n).le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        calc Q * s n * (‖l n‖ * ‖e n‖) = Q * (s n * (‖l n‖ * ‖e n‖)) := by ring
          _ ≤ 1 * (s n * (‖l n‖ * ‖e n‖)) := mul_le_mul_of_nonneg_right hQle hnn
          _ = s n * (‖l n‖ * ‖e n‖) := one_mul _
          _ ≤ ‖v‖ := htop
      · rw [hl i (by omega)]; simp
  intro l i
  obtain ⟨n, hn⟩ := Finset.exists_nat_subset_range l.support
  have hl : ∀ j, n ≤ j → l j = 0 := by
    intro j hj
    by_contra hcon
    have hmemj := hn (Finsupp.mem_support_iff.2 hcon)
    rw [Finset.mem_range] at hmemj
    omega
  exact (mul_le_mul_of_nonneg_right (hT n) (by positivity)).trans (main n l hl i)

/-! ### The greedy Gram–Schmidt recursion

Nothing in this section is ultrametric: it produces a Riesz chain, and `tOrthogonal_of_riesz`
turns it into a `t`-orthogonal family. The rates are chosen so that their partial products stay
above `t`.
-/

section Gram

/-- The decreasing sequence `1 = a 0 > a 1 > ⋯ > t` whose successive ratios are the rates used by
the recursion: the products of the rates telescope to `a n ≥ t`. -/
private noncomputable def rieszLevel (t : ℝ) (n : ℕ) : ℝ := t + (1 - t) / (n + 1)

/-- The Riesz rate at step `n`. -/
private noncomputable def rieszRate (t : ℝ) (n : ℕ) : ℝ := rieszLevel t (n + 1) / rieszLevel t n

private theorem rieszLevel_zero (t : ℝ) : rieszLevel t 0 = 1 := by simp [rieszLevel]

private theorem rieszLevel_gt {t : ℝ} (ht1 : t < 1) (n : ℕ) : t < rieszLevel t n := by
  have h : 0 < (1 - t) / ((n : ℝ) + 1) := div_pos (by linarith) (by positivity)
  simp only [rieszLevel]; linarith

private theorem rieszLevel_pos {t : ℝ} (ht : 0 < t) (ht1 : t < 1) (n : ℕ) :
    0 < rieszLevel t n := ht.trans (rieszLevel_gt ht1 n)

private theorem rieszLevel_succ_lt {t : ℝ} (ht1 : t < 1) (n : ℕ) :
    rieszLevel t (n + 1) < rieszLevel t n := by
  have h : (1 - t) / (((n + 1 : ℕ) : ℝ) + 1) < (1 - t) / ((n : ℝ) + 1) := by
    apply div_lt_div_of_pos_left (by linarith) (by positivity)
    push_cast; linarith
  simp only [rieszLevel]; linarith

private theorem rieszRate_pos {t : ℝ} (ht : 0 < t) (ht1 : t < 1) (n : ℕ) : 0 < rieszRate t n :=
  div_pos (rieszLevel_pos ht ht1 _) (rieszLevel_pos ht ht1 _)

private theorem rieszRate_lt_one {t : ℝ} (ht : 0 < t) (ht1 : t < 1) (n : ℕ) :
    rieszRate t n < 1 :=
  (div_lt_one (rieszLevel_pos ht ht1 n)).2 (rieszLevel_succ_lt ht1 n)

private theorem prod_rieszRate {t : ℝ} (ht : 0 < t) (ht1 : t < 1) (n : ℕ) :
    ∏ m ∈ Finset.range n, rieszRate t m = rieszLevel t n := by
  induction n with
  | zero => simp [rieszLevel_zero]
  | succ n ih =>
    have hne := (rieszLevel_pos ht ht1 n).ne'
    rw [Finset.prod_range_succ, ih, rieszRate]
    field_simp

private theorem le_prod_rieszRate {t : ℝ} (ht : 0 < t) (ht1 : t < 1) (n : ℕ) :
    t ≤ ∏ m ∈ Finset.range n, rieszRate t m := by
  rw [prod_rieszRate ht ht1]
  exact (rieszLevel_gt ht1 n).le

variable (𝕜) in
/-- What one Gram–Schmidt step must deliver: a vector outside `D` that is `s`-far from `D` and
that absorbs `xs n` once `D` already contains `xs 0, …, xs (n-1)`. -/
private def GramGood (xs : ℕ → X) (s : ℝ) (n : ℕ) (D : Submodule 𝕜 X) (v : X) : Prop :=
  v ∉ D ∧ (∀ y ∈ D, s * ‖v‖ ≤ ‖v - y‖) ∧
    ((∀ m < n, xs m ∈ D) → xs n ∈ D ⊔ Submodule.span 𝕜 {v})

private theorem exists_gramGood {D : Submodule 𝕜 X} (hD : IsClosed (D : Set X)) (hDt : D ≠ ⊤)
    {s : ℝ} (hs : s < 1) (xs : ℕ → X) (n : ℕ) : ∃ v, GramGood 𝕜 xs s n D v := by
  by_cases hxn : xs n ∈ D
  · obtain ⟨x, hx⟩ : ∃ x : X, x ∉ D := by
      by_contra hcon
      exact hDt (eq_top_iff.2 fun x _ ↦ not_not.1 (not_exists.1 hcon x))
    obtain ⟨d, _, hne, hR⟩ := exists_riesz_coset hD hx hs
    exact ⟨x - d, hne, hR, fun _ ↦ Submodule.mem_sup_left hxn⟩
  · obtain ⟨d, hd, hne, hR⟩ := exists_riesz_coset hD hxn hs
    refine ⟨xs n - d, hne, hR, fun _ ↦ ?_⟩
    have hmem : d + (xs n - d) ∈ D ⊔ Submodule.span 𝕜 {xs n - d} :=
      Submodule.add_mem_sup hd (Submodule.mem_span_singleton_self _)
    simpa using hmem

variable (𝕜) in
open Classical in
/-- The vector chosen at one step, with junk value `0` when no good vector exists. -/
private noncomputable def gramPick (xs : ℕ → X) (s : ℝ) (n : ℕ) (D : Submodule 𝕜 X) : X :=
  if h : ∃ v, GramGood 𝕜 xs s n D v then h.choose else 0

variable (𝕜) in
/-- The increasing chain of finitely generated subspaces. -/
private noncomputable def gramSub (xs : ℕ → X) (s : ℕ → ℝ) : ℕ → Submodule 𝕜 X
  | 0 => ⊥
  | n + 1 => gramSub xs s n ⊔ Submodule.span 𝕜 {gramPick 𝕜 xs (s n) n (gramSub xs s n)}

variable (𝕜) in
/-- The Gram–Schmidt sequence. -/
private noncomputable def gramVec (xs : ℕ → X) (s : ℕ → ℝ) (n : ℕ) : X :=
  gramPick 𝕜 xs (s n) n (gramSub 𝕜 xs s n)

variable (𝕜) in
private theorem gramSub_succ (xs : ℕ → X) (s : ℕ → ℝ) (n : ℕ) :
    gramSub 𝕜 xs s (n + 1) = gramSub 𝕜 xs s n ⊔ Submodule.span 𝕜 {gramVec 𝕜 xs s n} := rfl

variable (𝕜) in
private theorem gramSub_mono (xs : ℕ → X) (s : ℕ → ℝ) : Monotone (gramSub 𝕜 xs s) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [gramSub_succ]
  exact le_sup_left

variable (𝕜) in
private theorem gramSub_fg (xs : ℕ → X) (s : ℕ → ℝ) (n : ℕ) : (gramSub 𝕜 xs s n).FG := by
  induction n with
  | zero => exact Submodule.fg_bot
  | succ n ih => exact ih.sup (Submodule.fg_span_singleton _)

variable (𝕜) in
private theorem gramVec_mem_succ (xs : ℕ → X) (s : ℕ → ℝ) (n : ℕ) :
    gramVec 𝕜 xs s n ∈ gramSub 𝕜 xs s (n + 1) := by
  rw [gramSub_succ]
  exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)

variable (𝕜) in
private theorem gramVec_mem_of_lt (xs : ℕ → X) (s : ℕ → ℝ) {m n : ℕ} (h : m < n) :
    gramVec 𝕜 xs s m ∈ gramSub 𝕜 xs s n :=
  gramSub_mono 𝕜 xs s h (gramVec_mem_succ 𝕜 xs s m)

variable (𝕜) in
private theorem gramSub_finiteDimensional (xs : ℕ → X) (s : ℕ → ℝ) (n : ℕ) :
    FiniteDimensional 𝕜 (gramSub 𝕜 xs s n) :=
  (Submodule.fg_iff_finiteDimensional _).1 (gramSub_fg 𝕜 xs s n)

variable (𝕜) in
private theorem gramSub_isClosed [CompleteSpace 𝕜] (xs : ℕ → X) (s : ℕ → ℝ) (n : ℕ) :
    IsClosed ((gramSub 𝕜 xs s n : Submodule 𝕜 X) : Set X) :=
  have := gramSub_finiteDimensional 𝕜 xs s n
  Submodule.closed_of_finiteDimensional _

variable (𝕜) in
private theorem gramSub_ne_top (hX : ¬ FiniteDimensional 𝕜 X) (xs : ℕ → X) (s : ℕ → ℝ) (n : ℕ) :
    gramSub 𝕜 xs s n ≠ ⊤ := by
  intro hcon
  have hfd := gramSub_finiteDimensional 𝕜 xs s n
  rw [hcon] at hfd
  exact hX (Module.Finite.equiv Submodule.topEquiv)

variable (𝕜) in
private theorem gramVec_good [CompleteSpace 𝕜] (xs : ℕ → X) {s : ℕ → ℝ}
    (hs₁ : ∀ n, s n < 1) (n : ℕ) (hn : gramSub 𝕜 xs s n ≠ ⊤) :
    GramGood 𝕜 xs (s n) n (gramSub 𝕜 xs s n) (gramVec 𝕜 xs s n) := by
  have hex := exists_gramGood (gramSub_isClosed 𝕜 xs s n) hn (hs₁ n) xs n
  rw [gramVec, gramPick, dite_eq_left hex]
  exact hex.choose_spec

variable (𝕜) in
/-- Once the chain has reached `⊤` the recursion returns the junk value `0`. -/
private theorem gramVec_eq_zero_of_top (xs : ℕ → X) (s : ℕ → ℝ) (n : ℕ)
    (hn : gramSub 𝕜 xs s n = ⊤) : gramVec 𝕜 xs s n = 0 := by
  have hex : ¬ ∃ v, GramGood 𝕜 xs (s n) n (gramSub 𝕜 xs s n) v := by
    rintro ⟨v, hv, -⟩
    exact hv (hn ▸ Submodule.mem_top)
  rw [gramVec, gramPick, dite_eq_right hex]

variable (𝕜) in
private theorem gramVec_ne_zero [CompleteSpace 𝕜] (xs : ℕ → X) {s : ℕ → ℝ}
    (hs₁ : ∀ n, s n < 1) (n : ℕ) (hn : gramSub 𝕜 xs s n ≠ ⊤) : gramVec 𝕜 xs s n ≠ 0 := fun hcon ↦
  (gramVec_good 𝕜 xs hs₁ n hn).1 (hcon ▸ (gramSub 𝕜 xs s n).zero_mem)

variable (𝕜) in
/-- The Riesz inequality holds at every step, trivially so after stabilisation. -/
private theorem gramVec_riesz [CompleteSpace 𝕜] (xs : ℕ → X) {s : ℕ → ℝ} (hs₁ : ∀ n, s n < 1)
    (n : ℕ) : ∀ y ∈ gramSub 𝕜 xs s n, s n * ‖gramVec 𝕜 xs s n‖ ≤ ‖gramVec 𝕜 xs s n - y‖ := by
  intro y hy
  by_cases hn : gramSub 𝕜 xs s n = ⊤
  · rw [gramVec_eq_zero_of_top 𝕜 xs s n hn]; simp
  · exact (gramVec_good 𝕜 xs hs₁ n hn).2.1 y hy

variable (𝕜) in
private theorem xs_mem_gramSub [CompleteSpace 𝕜] (xs : ℕ → X) {s : ℕ → ℝ} (hs₁ : ∀ n, s n < 1) :
    ∀ n, ∀ m < n, xs m ∈ gramSub 𝕜 xs s n := by
  intro n
  induction n with
  | zero => intro m hm; exact absurd hm (Nat.not_lt_zero m)
  | succ n ih =>
    intro m hm
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hlt | rfl
    · exact gramSub_mono 𝕜 xs s (Nat.le_succ n) (ih m hlt)
    · by_cases hn : gramSub 𝕜 xs s m = ⊤
      · exact gramSub_mono 𝕜 xs s (Nat.le_succ m) (hn ▸ Submodule.mem_top)
      · exact (gramVec_good 𝕜 xs hs₁ m hn).2.2 ih

variable (𝕜) in
private theorem gramSub_le_span (xs : ℕ → X) (s : ℕ → ℝ) (n : ℕ) :
    gramSub 𝕜 xs s n ≤ Submodule.span 𝕜 (Set.range (gramVec 𝕜 xs s)) := by
  induction n with
  | zero => exact bot_le
  | succ n ih =>
    rw [gramSub_succ]
    exact sup_le ih (Submodule.span_le.2
      (Set.singleton_subset_iff.2 (Submodule.subset_span ⟨n, rfl⟩)))

variable (𝕜) in
private theorem dense_span_gramVec [CompleteSpace 𝕜] (xs : ℕ → X) {s : ℕ → ℝ}
    (hs₁ : ∀ n, s n < 1) (hxs : Dense (Submodule.span 𝕜 (Set.range xs) : Set X)) :
    Dense (Submodule.span 𝕜 (Set.range (gramVec 𝕜 xs s)) : Set X) := by
  have hle : Submodule.span 𝕜 (Set.range xs) ≤
      Submodule.span 𝕜 (Set.range (gramVec 𝕜 xs s)) := by
    rw [Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    exact gramSub_le_span 𝕜 xs s (m + 1) (xs_mem_gramSub 𝕜 xs hs₁ (m + 1) m (Nat.lt_succ_self m))
  exact hxs.mono hle

end Gram

/-! ### Non-archimedean Gram–Schmidt -/

section CountableType

/-- A countable set with dense span can be enumerated, after adding `0`. -/
theorem exists_seq_dense_span {S : Set X} (hS : S.Countable)
    (hd : Dense (Submodule.span 𝕜 S : Set X)) :
    ∃ xs : ℕ → X, Dense (Submodule.span 𝕜 (Set.range xs) : Set X) := by
  obtain ⟨xs, hxs⟩ := (hS.insert 0).exists_eq_range (Set.insert_nonempty 0 S)
  refine ⟨xs, hd.mono ?_⟩
  rw [← hxs]
  exact Submodule.span_mono (Set.subset_insert 0 S)

/-- Discarding the zero vectors of a family does not change its span. -/
theorem span_range_restrict_ne_zero (e : ℕ → X) :
    Submodule.span 𝕜 (Set.range fun i : {n : ℕ // e n ≠ 0} ↦ e i) =
      Submodule.span 𝕜 (Set.range e) := by
  refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨i, rfl⟩
    exact ⟨i, rfl⟩
  · rintro _ ⟨n, rfl⟩
    by_cases hn : e n = 0
    · rw [hn]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨⟨n, hn⟩, rfl⟩

variable [CompleteSpace 𝕜] [IsUltrametricDist X]

/-- **Non-archimedean Gram–Schmidt.** In an ultrametric normed space with a countable set of
dense span, over a complete field, every `0 < t < 1` is achieved by a `t`-orthogonal sequence
with dense span. The sequence has a zero term only when `X` is finite-dimensional. -/
theorem exists_tOrthogonal_of_countable_dense_span {t : ℝ} (ht : 0 < t) (ht1 : t < 1) {S : Set X}
    (hS : S.Countable) (hd : Dense (Submodule.span 𝕜 S : Set X)) :
    ∃ e : ℕ → X, TOrthogonal 𝕜 t e ∧ Dense (Submodule.span 𝕜 (Set.range e) : Set X) ∧
      (¬ FiniteDimensional 𝕜 X → ∀ n, e n ≠ 0) := by
  obtain ⟨xs, hxs⟩ := exists_seq_dense_span hS hd
  have hs₀ := rieszRate_pos ht ht1
  have hs₁ := rieszRate_lt_one ht ht1
  refine ⟨gramVec 𝕜 xs (rieszRate t), ?_, dense_span_gramVec 𝕜 xs hs₁ hxs, fun hfd n ↦ ?_⟩
  · exact tOrthogonal_of_riesz (D := gramSub 𝕜 xs (rieszRate t)) hs₀ (fun n ↦ (hs₁ n).le)
      (fun m n hmn ↦ gramVec_mem_of_lt 𝕜 xs _ hmn) (gramVec_riesz 𝕜 xs hs₁)
      (le_prod_rieszRate ht ht1)
  · exact gramVec_ne_zero 𝕜 xs hs₁ n (gramSub_ne_top 𝕜 hfd xs _ n)

/-- **Gram–Schmidt, as a basis.** An ultrametric normed space with a countable set of dense span,
over a complete field, has for every `0 < t < 1` an unconditional Schauder basis indexed by a
subset of `ℕ` whose coordinates obey `‖coord i y‖ * ‖b i‖ ≤ t⁻¹ * ‖y‖`. `X` is not assumed
complete, and `𝕜` is not assumed ultrametric — it is, as soon as `X ≠ 0`. -/
theorem exists_unconditionalSchauderBasis_of_countable_dense_span {t : ℝ} (ht : 0 < t)
    (ht1 : t < 1) {S : Set X} (hS : S.Countable) (hd : Dense (Submodule.span 𝕜 S : Set X)) :
    ∃ (I : Set ℕ) (b : UnconditionalSchauderBasis I 𝕜 X),
      TOrthogonal 𝕜 t b ∧ ∀ (i : I) (y : X), ‖b.coord i y‖ * ‖b i‖ ≤ t⁻¹ * ‖y‖ := by
  obtain ⟨e, he, hdense, -⟩ := exists_tOrthogonal_of_countable_dense_span (𝕜 := 𝕜) ht ht1 hS hd
  have he' : TOrthogonal 𝕜 t fun i : {n : ℕ // e n ≠ 0} ↦ e i :=
    he.comp_injective Subtype.val_injective
  have hd' : Dense (Submodule.span 𝕜 (Set.range fun i : {n : ℕ // e n ≠ 0} ↦ e i) : Set X) := by
    rw [span_range_restrict_ne_zero]
    exact hdense
  exact ⟨{n : ℕ | e n ≠ 0}, he'.toUnconditionalSchauderBasis ht ht1.le (fun i ↦ i.2) hd', he',
    he'.norm_coord_toUnconditionalSchauderBasis_mul_norm_le ht ht1.le (fun i ↦ i.2) hd'⟩

/-- The `ℕ`-indexed form, with the hypothesis it needs: `X` infinite-dimensional
(`not_nonempty_unconditionalSchauderBasis_nat_of_finiteDimensional`). -/
theorem exists_unconditionalSchauderBasis_nat_of_countable_dense_span {t : ℝ} (ht : 0 < t)
    (ht1 : t < 1) {S : Set X} (hS : S.Countable) (hd : Dense (Submodule.span 𝕜 S : Set X))
    (hfd : ¬ FiniteDimensional 𝕜 X) :
    ∃ b : UnconditionalSchauderBasis ℕ 𝕜 X,
      TOrthogonal 𝕜 t b ∧ ∀ (i : ℕ) (y : X), ‖b.coord i y‖ * ‖b i‖ ≤ t⁻¹ * ‖y‖ := by
  obtain ⟨e, he, hdense, hne⟩ := exists_tOrthogonal_of_countable_dense_span (𝕜 := 𝕜) ht ht1 hS hd
  exact ⟨he.toUnconditionalSchauderBasis ht ht1.le (hne hfd) hdense, he,
    he.norm_coord_toUnconditionalSchauderBasis_mul_norm_le ht ht1.le (hne hfd) hdense⟩

/-- A separable ultrametric normed space over a complete field has, for every `0 < t < 1`, an
unconditional Schauder basis with coordinate bound `t⁻¹`. -/
theorem exists_unconditionalSchauderBasis_of_separableSpace [TopologicalSpace.SeparableSpace X]
    {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    ∃ (I : Set ℕ) (b : UnconditionalSchauderBasis I 𝕜 X),
      TOrthogonal 𝕜 t b ∧ ∀ (i : I) (y : X), ‖b.coord i y‖ * ‖b i‖ ≤ t⁻¹ * ‖y‖ := by
  obtain ⟨S, hS, hd⟩ := TopologicalSpace.exists_countable_dense X
  exact exists_unconditionalSchauderBasis_of_countable_dense_span ht ht1 hS
    (hd.mono Submodule.subset_span)

end CountableType

/-! ### Sharpness

Three theorems, each false without the hypothesis it certifies.
-/

section Sharp

/-- Over `ℝ`, in `ℝ × ℝ` with the sup norm: the first step of a Riesz chain with rate `1`. -/
private def rieszChainVec : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | 1 => (1, 1)
  | _ => 0

/-- The subspaces of that chain. -/
private def rieszChainSub : ℕ → Submodule ℝ (ℝ × ℝ)
  | 0 => ⊥
  | 1 => Submodule.span ℝ {((1 : ℝ), (0 : ℝ))}
  | _ => ⊤

private theorem rieszChainVec_mem : ∀ m n : ℕ, m < n → rieszChainVec m ∈ rieszChainSub n := by
  intro m n hmn
  match n with
  | 0 => omega
  | 1 =>
    obtain rfl : m = 0 := by omega
    exact Submodule.mem_span_singleton_self _
  | (_ + 2) => exact Submodule.mem_top

private theorem rieszChainVec_riesz :
    ∀ n, ∀ y ∈ rieszChainSub n, (1 : ℝ) * ‖rieszChainVec n‖ ≤ ‖rieszChainVec n - y‖ := by
  intro n y hy
  match n with
  | 0 =>
    obtain rfl : y = 0 := (Submodule.mem_bot ℝ).1 hy
    simp
  | 1 =>
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    have h1 : ‖rieszChainVec 1‖ = 1 := by simp [rieszChainVec, Prod.norm_def]
    have h2 : (1 : ℝ) ≤ ‖rieszChainVec 1 - a • ((1 : ℝ), (0 : ℝ))‖ := by
      simp only [rieszChainVec, Prod.norm_def, Prod.smul_mk, Prod.fst_sub, Prod.snd_sub,
        smul_eq_mul, mul_one, mul_zero, sub_zero]
      exact le_max_of_le_right (by simp)
    rw [one_mul, h1]
    exact h2
  | (_ + 2) => simp [rieszChainVec]

/-- **`IsUltrametricDist X` cannot be dropped from `tOrthogonal_of_riesz`.** Over `ℝ` there is a
Riesz chain with every rate equal to `1` — so every partial product is `1` — whose family is not
`t`-orthogonal for any `t > 1/2`. -/
theorem exists_riesz_chain_not_tOrthogonal :
    ∃ (e : ℕ → ℝ × ℝ) (D : ℕ → Submodule ℝ (ℝ × ℝ)),
      (∀ m n : ℕ, m < n → e m ∈ D n) ∧
        (∀ n, ∀ y ∈ D n, (1 : ℝ) * ‖e n‖ ≤ ‖e n - y‖) ∧
        ∀ t : ℝ, 1 / 2 < t → ¬ TOrthogonal ℝ t e := by
  refine ⟨rieszChainVec, rieszChainSub, rieszChainVec_mem, rieszChainVec_riesz, fun t ht h ↦ ?_⟩
  set l : ℕ →₀ ℝ := Finsupp.single 0 1 + Finsupp.single 1 (-1 / 2) with hldef
  have key := h l 0
  have hl : l 0 = 1 := by simp [hldef]
  have hv : Finsupp.linearCombination ℝ rieszChainVec l = ((1 / 2 : ℝ), (-1 / 2 : ℝ)) := by
    rw [hldef, map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single]
    ext <;> simp [rieszChainVec]
    norm_num
  have hn : ‖(((1 / 2 : ℝ), (-1 / 2 : ℝ)) : ℝ × ℝ)‖ = 1 / 2 := by
    simp only [Prod.norm_def, Real.norm_eq_abs]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_neg (by norm_num : (-1 / 2 : ℝ) < 0)]
    norm_num
  have he0 : ‖rieszChainVec 0‖ = 1 := by simp [rieszChainVec, Prod.norm_def]
  rw [hl, hv, hn, he0] at key
  norm_num at key
  linarith

/-- **The `ℕ`-indexed conclusion is false in finite dimension**, which is why Gram–Schmidt
indexes its basis by a subset of `ℕ`: the basis vectors are linearly independent. -/
theorem not_nonempty_unconditionalSchauderBasis_nat_of_finiteDimensional
    [FiniteDimensional 𝕜 X] : ¬ Nonempty (UnconditionalSchauderBasis ℕ 𝕜 X) := by
  rintro ⟨b⟩
  have hfin := b.linearIndependent.finite
  exact not_finite ℕ

namespace UniformSpace.Completion

/-- Over an incomplete normed field the completion has no nonzero continuous functional: a
functional is multiplication by its value at `1`, and an invertible value makes the coercion
surjective. -/
theorem eq_zero_of_not_completeSpace (h𝕜 : ¬ CompleteSpace 𝕜) (c : Completion 𝕜 →L[𝕜] 𝕜) :
    c = 0 := by
  set k : 𝕜 := c ((1 : 𝕜) : Completion 𝕜) with hk
  have hψ : ∀ x : Completion 𝕜, ((c x : 𝕜) : Completion 𝕜) = k • x := by
    intro x
    refine Completion.induction_on x
      (isClosed_eq ((Completion.continuous_coe 𝕜).comp c.continuous) (continuous_const_smul k))
      fun a ↦ ?_
    have ha : ((a : 𝕜) : Completion 𝕜) = a • ((1 : 𝕜) : Completion 𝕜) := by
      rw [← Completion.coe_smul, smul_eq_mul, mul_one]
    have hca : c ((a : 𝕜) : Completion 𝕜) = a * k := by rw [ha, map_smul, smul_eq_mul]
    rw [hca, ← Completion.coe_smul, smul_eq_mul, mul_comm]
  by_cases hk0 : k = 0
  · ext x
    have hx := hψ x
    rw [hk0, zero_smul] at hx
    exact Completion.coe_injective 𝕜 (hx.trans Completion.coe_zero.symm)
  · refine absurd ?_ h𝕜
    have hsurj : Function.Surjective ((↑) : 𝕜 → Completion 𝕜) := fun x ↦ ⟨k⁻¹ * c x, by
      rw [← smul_eq_mul, Completion.coe_smul, hψ x, smul_smul, inv_mul_cancel₀ hk0, one_smul]⟩
    exact ((Completion.isUniformInducing_coe 𝕜).completeSpace_congr hsurj).2 inferInstance

/-- Hence it has no Schauder basis at all, for any index set and any summation filter. -/
theorem isEmpty_generalSchauderBasis_of_not_completeSpace {β : Type*} {L : SummationFilter β}
    [L.NeBot] (h𝕜 : ¬ CompleteSpace 𝕜) :
    IsEmpty (GeneralSchauderBasis β 𝕜 (Completion 𝕜) L) := by
  refine ⟨fun b ↦ ?_⟩
  have h0 : (fun i ↦ b.coord i ((1 : 𝕜) : Completion 𝕜) • b i) = fun _ ↦ 0 := by
    funext i
    rw [eq_zero_of_not_completeSpace h𝕜 (b.coord i)]
    simp
  have h1 := b.expansion ((1 : 𝕜) : Completion 𝕜)
  rw [h0] at h1
  have h2 : ((1 : 𝕜) : Completion 𝕜) = 0 := h1.unique hasSum_zero
  exact one_ne_zero (Completion.coe_injective 𝕜 (h2.trans Completion.coe_zero.symm))

/-- **`CompleteSpace 𝕜` cannot be dropped from Gram–Schmidt.** Over an incomplete ultrametric
field, the completion of `𝕜` is an ultrametric Banach space with a one-point set of dense span
— every hypothesis of `exists_unconditionalSchauderBasis_of_countable_dense_span` except
completeness of the field — and it has no unconditional Schauder basis whatsoever. -/
theorem isEmpty_unconditionalSchauderBasis_of_not_completeSpace [IsUltrametricDist 𝕜]
    (h𝕜 : ¬ CompleteSpace 𝕜) :
    IsUltrametricDist (Completion 𝕜) ∧ CompleteSpace (Completion 𝕜) ∧
      (∃ S : Set (Completion 𝕜), S.Countable ∧
        Dense (Submodule.span 𝕜 S : Set (Completion 𝕜))) ∧
      ∀ β : Type, IsEmpty (UnconditionalSchauderBasis β 𝕜 (Completion 𝕜)) := by
  refine ⟨inferInstance, inferInstance, ⟨{((1 : 𝕜) : Completion 𝕜)}, Set.countable_singleton _,
    (Completion.denseRange_coe (α := 𝕜)).mono ?_⟩,
    fun β ↦ isEmpty_generalSchauderBasis_of_not_completeSpace h𝕜⟩
  rintro _ ⟨a, rfl⟩
  have ha : ((a : 𝕜) : Completion 𝕜) = a • ((1 : 𝕜) : Completion 𝕜) := by
    rw [← Completion.coe_smul, smul_eq_mul, mul_one]
  rw [ha]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

end UniformSpace.Completion

end Sharp
