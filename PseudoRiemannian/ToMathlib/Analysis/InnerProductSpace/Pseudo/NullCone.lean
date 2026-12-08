/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo.Causal
public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo.MetricTrace
public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.PseudoFinrankOne
public import PseudoRiemannian.ToMathlib.LinearAlgebra.BilinearForm.NullCone
public import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# Bilinear forms vanishing on the null cone of a pseudo-inner product

On a real pseudo-inner product space `V` (a nondegenerate symmetric form `g = ⟪·, ·⟫`), a
continuous symmetric bilinear form `B` with `B v v = 0` for every null `v` is a multiple of `g`
as soon as `V` has a nonzero null vector
(`PseudoInnerProductSpace.exists_eq_smul_innerSL_of_isNull`), and every bilinear form is such a
multiple when `V` has rank at most one
(`PseudoInnerProductSpace.exists_eq_smul_innerSL_of_rank_le_one`, from the line case
`PseudoInnerProductSpace.eq_smul_innerSL_of_finrank_eq_one`). These two cases are exactly the
cases in which the conclusion holds for every such `B`
(`PseudoInnerProductSpace.forall_exists_eq_smul_innerSL_iff`): a space of rank at least two
without nonzero null vectors carries `B = ⟪u, ·⟫ ⟪u, ·⟫`, which vanishes on the null cone `{0}`
and is not a multiple of `g`.

In finite dimension a nonzero null vector exists exactly when `g` is indefinite, that is when the
index and the coindex are both positive
(`PseudoInnerProductSpace.exists_isNull_iff_index_ne_zero_and_coindex_ne_zero`): a timelike and a
spacelike vector span a null direction (`exists_isNull_of_inner_self_neg_of_pos`), and a null `k`
pairs nontrivially with some `x`, so `k + s x` takes both signs. The sharp finite-dimensional
dichotomy is therefore "`index ≠ 0 ∧ coindex ≠ 0`, or `finrank ≤ 1`"
(`forall_exists_eq_smul_innerSL_iff_of_finiteDimensional`), and rigidity holds in **every
indefinite signature** `(p, q)`, `p, q ≥ 1`
(`exists_eq_smul_innerSL_of_index_ne_zero_of_coindex_ne_zero`), signature `(2, 2)` included.
The Lorentzian case (index `1`) holds **in every dimension**
(`exists_eq_smul_innerSL_of_index_eq_one`): dimension `≥ 3` is not needed, and in dimension two,
where the null cone is two lines, the two conditions `B k k = 0` cut the three-dimensional space of
symmetric forms down to the line of `g`.

When `V` is finite-dimensional the factor is the metric trace over the dimension
(`PseudoInnerProductSpace.eq_metricTrace_div_smul_innerSL`).

## Hypotheses

* `hB`, symmetry of `B`: FORCED; a nonzero antisymmetric form vanishes on every vector, and in
  Minkowski space it is not a multiple of `g`.
* `hk : IsNull k` in `exists_eq_smul_innerSL_of_isNull`: FORCED; on Euclidean `ℝ²` (no nonzero
  null vector) the form `B = dx²` vanishes on the null cone `{0}` and is not a multiple of `g`
  (`JacobsonTest.euclidean_plane_dx_sq` in `tests/Jacobson.lean`).
* `hind : index V ≠ 0` and `hcoind : coindex V ≠ 0` in
  `exists_eq_smul_innerSL_of_index_ne_zero_of_coindex_ne_zero` and
  `exists_isNull_of_index_ne_zero_of_coindex_ne_zero`: each FORCED, by Euclidean `ℝ²` (index `0`)
  and by its negative, `-dx² - dy²` (coindex `0`), with `B = dx²`
  (`JacobsonTest.euclidean_plane_not_rigid`, `JacobsonTest.negative_plane_not_rigid`).
* `hind : index V = 1` in `exists_eq_smul_innerSL_of_index_eq_one` and
  `exists_isNull_of_index_eq_one`: a specialization (the Lorentzian case), not a forced hypothesis.
  For the first the sharp hypothesis is `index V ≠ 0 ∧ coindex V ≠ 0`, or rank at most one
  (`forall_exists_eq_smul_innerSL_iff_of_finiteDimensional`); for the second it is
  `index V ≠ 0 ∧ coindex V ≠ 0` alone (`exists_isNull_iff_index_ne_zero_and_coindex_ne_zero`),
  since rank at most one gives no nonzero null vector.
* `hdim : 2 ≤ finrank ℝ V` in `exists_isNull_of_index_eq_one`: FORCED; in dimension one every
  nonzero vector is non-null (`inner_self_ne_zero_of_finrank_eq_one`).
* `[FiniteDimensional ℝ V]` in `exists_isNull_iff_index_ne_zero_and_coindex_ne_zero`: FORCED for
  the forward direction; `index` and `coindex` are the junk `0` in infinite dimension
  (`finiteDimensional_of_index_pos`), where indefinite spaces have null vectors.
* `hnull`: the property under study.
* `ht`, `hu` in `exists_isNull_of_inner_self_neg_of_pos`: FORCED; a definite space has no nonzero
  null vector.

## Implementation notes

`exists_isTimelike_of_index_ne_zero`, `exists_inner_self_pos_of_coindex_ne_zero` and
`one_le_coindex_of_pos` are facts about the signature, not the null cone. Their intended home is
`ToMathlib/Analysis/InnerProductSpace/Pseudo.lean`, next to `one_le_index_of_neg`. They stay here
because the move rebuilds the 163 library modules that import that file, and because their proofs
use `negDef_iff`, `posDef_iff`, `finrank_le_coindex` (`PseudoSum.lean`) and `IsTimelike`
(`Pseudo/Causal.lean`), which are declared downstream of it. The move would inline these, as
`one_le_index_of_neg` does, and state the first lemma as `∃ t : V, inner ℝ t t < 0`.
-/
public section

open Module

namespace PseudoInnerProductSpace

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [PseudoInnerProductSpace ℝ V]

/-! ### Null vectors from the signature -/

/-- **A timelike and a spacelike vector span a null direction**: with `u'` the projection of `u`
orthogonal to `t`, the vector `√(-⟪t, t⟫) u' + √⟪u', u'⟫ t` is null and pairs nontrivially with
`t`, `⟪k, t⟫ = √⟪u', u'⟫ ⟪t, t⟫`. -/
theorem exists_isNull_of_inner_self_neg_of_pos {t u : V} (ht : inner ℝ t t < 0)
    (hu : 0 < inner ℝ u u) : ∃ k : V, IsNull k ∧ inner ℝ k t ≠ 0 := by
  have htt : inner ℝ t t ≠ 0 := ht.ne
  set u' := u - (inner ℝ u t / inner ℝ t t) • t
  have hu't : inner ℝ u' t = 0 := by
    simp only [u', inner_sub_left, real_inner_smul_left]
    field_simp
    ring
  have hu'u' : inner ℝ u u ≤ inner ℝ u' u' := by
    have e : inner ℝ u' u' = inner ℝ u u - inner ℝ u t ^ 2 / inner ℝ t t := by
      simp only [u', inner_sub_left, inner_sub_right, real_inner_smul_left, inner_smul_right,
        inner_comm t u]
      field_simp
      ring
    rw [e, sub_eq_add_neg, le_add_iff_nonneg_right, neg_nonneg]
    exact div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ht.le
  have hpos : 0 < inner ℝ u' u' := hu.trans_le hu'u'
  have htu' : inner ℝ t u' = 0 := by rw [inner_comm]; exact hu't
  have hkt : inner ℝ (√(-inner ℝ t t) • u' + √(inner ℝ u' u') • t) t ≠ 0 := by
    simp only [inner_add_left, real_inner_smul_left, hu't, mul_zero, zero_add]
    exact mul_ne_zero (Real.sqrt_pos.mpr hpos).ne' ht.ne
  refine ⟨√(-inner ℝ t t) • u' + √(inner ℝ u' u') • t, ⟨?_, fun h0 ↦ hkt ?_⟩, hkt⟩
  · simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right, hu't,
      htu']
    have h1 := Real.mul_self_sqrt (neg_nonneg.mpr ht.le)
    have h2 := Real.mul_self_sqrt hpos.le
    linear_combination (inner ℝ u' u') * h1 + (inner ℝ t t) * h2
  · rw [h0, inner_zero_left]

/-- A positive index gives a timelike vector: a maximal negative definite subspace is nonzero. -/
theorem exists_isTimelike_of_index_ne_zero (h : index V ≠ 0) : ∃ t : V, IsTimelike t := by
  have : FiniteDimensional ℝ V := finiteDimensional_of_index_pos (Nat.pos_of_ne_zero h)
  obtain ⟨N, hN, hdef⟩ := exists_finrank_eq_sigNeg_and_negDef (toQuadraticForm V)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := N) fun hb ↦ by
    rw [hb, finrank_bot] at hN
    exact h hN.symm
  exact ⟨v, negDef_iff.mp hdef v hv hv0⟩

/-- A positive coindex gives a spacelike vector with `⟪u, u⟫ > 0`. -/
theorem exists_inner_self_pos_of_coindex_ne_zero (h : coindex V ≠ 0) :
    ∃ u : V, 0 < inner ℝ u u := by
  have : FiniteDimensional ℝ V := finiteDimensional_of_coindex_pos (Nat.pos_of_ne_zero h)
  obtain ⟨P, hP, hdef⟩ := exists_finrank_eq_sigPos_and_posDef (toQuadraticForm V)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := P) fun hb ↦ by
    rw [hb, finrank_bot] at hP
    exact h hP.symm
  exact ⟨v, posDef_iff.mp hdef v hv hv0⟩

/-- One vector of positive square forces positive coindex, the companion of
`one_le_index_of_neg`: its line is a positive definite subspace (**`finrank_le_coindex`**). -/
theorem one_le_coindex_of_pos [FiniteDimensional ℝ V] {v : V} (hv : v ≠ 0)
    (h : 0 < inner ℝ v v) : 1 ≤ coindex V := by
  have key := finrank_le_coindex (E := V) (P := ℝ ∙ v) fun w hw hw0 ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    have hc : c ≠ 0 := by rintro rfl; exact hw0 (zero_smul ℝ v)
    rw [real_inner_smul_left, inner_smul_right, ← mul_assoc]
    exact mul_pos (mul_self_pos.mpr hc) h
  rwa [finrank_span_singleton hv] at key

/-- **An indefinite metric has a null vector**: positive index and coindex give a timelike and a
spacelike vector (**`exists_isNull_of_inner_self_neg_of_pos`**). -/
theorem exists_isNull_of_index_ne_zero_of_coindex_ne_zero (hind : index V ≠ 0)
    (hcoind : coindex V ≠ 0) : ∃ k : V, IsNull k := by
  obtain ⟨t, ht⟩ := exists_isTimelike_of_index_ne_zero hind
  obtain ⟨u, hu⟩ := exists_inner_self_pos_of_coindex_ne_zero hcoind
  obtain ⟨k, hk, -⟩ := exists_isNull_of_inner_self_neg_of_pos ht hu
  exact ⟨k, hk⟩

/-- **A nonzero null vector exists exactly when the metric is indefinite**, in finite dimension:
`(∃ k, IsNull k) ↔ index V ≠ 0 ∧ coindex V ≠ 0`. For the forward direction, a null `k` pairs
nontrivially with some `x` by nondegeneracy, `p = ⟪k, x⟫ ≠ 0`, and with `c = 1 / (|⟪x, x⟫| + 1)`
the vectors `k ∓ c p x` have `⟪·, ·⟫ = c p² (∓2 + c ⟪x, x⟫)`, of both signs
(**`one_le_index_of_neg`**, **`one_le_coindex_of_pos`**). -/
theorem exists_isNull_iff_index_ne_zero_and_coindex_ne_zero [FiniteDimensional ℝ V] :
    (∃ k : V, IsNull k) ↔ index V ≠ 0 ∧ coindex V ≠ 0 := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ exists_isNull_of_index_ne_zero_of_coindex_ne_zero h.1 h.2⟩
  obtain ⟨x, hx⟩ : ∃ x : V, inner ℝ k x ≠ 0 := by
    by_contra! h
    exact hk.2 (eq_zero_of_inner_eq_zero h)
  set p := inner ℝ k x
  set q := inner ℝ x x
  set c : ℝ := 1 / (|q| + 1)
  have hc : 0 < c := by positivity
  have hcq : |c * q| < 1 := by
    rw [abs_mul, abs_of_pos hc, div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    exact lt_add_one _
  have hp2 : 0 < p ^ 2 := by positivity
  have hval (s : ℝ) : inner ℝ (k + s • x) (k + s • x) = s * (2 * p + s * q) := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
      inner_comm x k, hk.1, p, q]
    ring
  obtain ⟨hcq1, hcq2⟩ := abs_lt.mp hcq
  have hneg : inner ℝ (k + (-(c * p)) • x) (k + (-(c * p)) • x) < 0 := by
    rw [hval]
    nlinarith [mul_pos hc hp2]
  have hpos : 0 < inner ℝ (k + (c * p) • x) (k + (c * p) • x) := by
    rw [hval]
    nlinarith [mul_pos hc hp2]
  refine ⟨Nat.one_le_iff_ne_zero.mp (one_le_index_of_neg (fun h0 ↦ ?_) hneg),
    Nat.one_le_iff_ne_zero.mp (one_le_coindex_of_pos (fun h0 ↦ ?_) hpos)⟩
  · rw [h0, inner_zero_left] at hneg
    exact lt_irrefl 0 hneg
  · rw [h0, inner_zero_left] at hpos
    exact lt_irrefl 0 hpos

/-- **A Lorentz vector space of dimension at least two has a null vector**: index `1` and
dimension `≥ 2` give coindex `≥ 1` (**`exists_isNull_of_index_ne_zero_of_coindex_ne_zero`**). -/
theorem exists_isNull_of_index_eq_one (hind : index V = 1) (hdim : 2 ≤ finrank ℝ V) :
    ∃ k : V, IsNull k := by
  have : FiniteDimensional ℝ V := finiteDimensional_of_index_pos (by omega)
  have hc := coindex_add_index_eq_finrank V
  exact exists_isNull_of_index_ne_zero_of_coindex_ne_zero (by omega) (by omega)

/-! ### Rigidity on the null cone -/

/-- **A symmetric form vanishing on the null cone is a multiple of the metric** once there is a
nonzero null vector. No dimension, signature or finiteness is assumed: the null vector and
nondegeneracy give a hyperbolic pair, and
**`LinearMap.BilinForm.exists_eq_smul_of_apply_self_eq_zero`** applies. -/
theorem exists_eq_smul_innerSL_of_isNull {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : ∀ u v, B u v = B v u)
    {k : V} (hk : IsNull k) (hnull : ∀ v, inner ℝ v v = 0 → B v v = 0) :
    ∃ c : ℝ, B = c • (innerSL : V →L[ℝ] V →L[ℝ] ℝ) := by
  set g : LinearMap.BilinForm ℝ V := (innerSL : V →L[ℝ] V →L[ℝ] ℝ).toBilinForm
  have hgv (v w : V) : g v w = inner ℝ v w := innerSL_apply v w
  have hg : g.IsSymm := ⟨fun v w ↦ by rw [hgv, hgv, inner_comm]⟩
  have hk' : g k ≠ 0 := fun h0 ↦ hk.2 (eq_zero_of_inner_eq_zero fun w ↦ by
    rw [← hgv, h0, LinearMap.zero_apply])
  obtain ⟨c, hc⟩ := LinearMap.BilinForm.exists_eq_smul_of_apply_self_eq_zero (B := B.toBilinForm)
    hg ⟨hB⟩ ⟨2, two_ne_zero, by norm_num⟩ ((hgv k k).trans hk.1) hk'
    fun v hv ↦ hnull v ((hgv v v).symm.trans hv)
  refine ⟨c, ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_⟩
  have h := LinearMap.congr_fun₂ hc u v
  rw [ContinuousLinearMap.toBilinForm_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    hgv] at h
  rw [h, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, innerSL_apply]

/-- **In rank at most one every bilinear form is a multiple of the metric**: the zero space, or
a line, where it is **`eq_smul_innerSL_of_finrank_eq_one`**. -/
theorem exists_eq_smul_innerSL_of_rank_le_one (h : Module.rank ℝ V ≤ 1)
    (B : V →L[ℝ] V →L[ℝ] ℝ) : ∃ c : ℝ, B = c • (innerSL : V →L[ℝ] V →L[ℝ] ℝ) := by
  obtain ⟨v₀, hv₀⟩ := rank_le_one_iff.mp h
  by_cases h0 : v₀ = 0
  · refine ⟨0, ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_⟩
    obtain ⟨a, rfl⟩ := hv₀ u
    simp [h0]
  · exact ⟨_, eq_smul_innerSL_of_finrank_eq_one ((finrank_eq_one_iff_of_nonzero' v₀ h0).mpr hv₀)
      h0 B⟩

/-- **The sharp form of null-cone rigidity**: every continuous symmetric bilinear form vanishing
on the null cone is a multiple of the metric if and only if `V` has a nonzero null vector or rank
at most one. Otherwise `B = ⟪u, ·⟫ ⟪u, ·⟫`, for any `u ≠ 0`, is a counterexample: it vanishes on
the null cone `{0}`, and `B w w = 0 ≠ ⟪u, u⟫ ⟪w, w⟫` for `w ⊥ u`, `w ≠ 0`. -/
theorem forall_exists_eq_smul_innerSL_iff :
    (∀ B : V →L[ℝ] V →L[ℝ] ℝ, (∀ u v, B u v = B v u) → (∀ v, inner ℝ v v = 0 → B v v = 0) →
      ∃ c : ℝ, B = c • (innerSL : V →L[ℝ] V →L[ℝ] ℝ)) ↔
      (∃ k : V, IsNull k) ∨ Module.rank ℝ V ≤ 1 := by
  refine ⟨fun H ↦ ?_, ?_⟩
  · by_contra! hc
    obtain ⟨hnn, hrank⟩ := hc
    have hiso : ∀ v : V, inner ℝ v v = 0 → v = 0 := fun v hv ↦ by
      by_contra hv0
      exact hnn v ⟨hv, hv0⟩
    have hrank : ¬ ∃ v₀ : V, ∀ v, ∃ r : ℝ, r • v₀ = v := fun h ↦
      (not_le.mpr hrank) (rank_le_one_iff.mpr h)
    push Not at hrank
    obtain ⟨u, hu⟩ := hrank 0
    have hu0 : u ≠ 0 := fun h ↦ (hu 0) (by simp [h])
    obtain ⟨w', hw'⟩ := hrank u
    have huu : inner ℝ u u ≠ 0 := fun h ↦ hu0 (hiso u h)
    set w := w' - (inner ℝ u w' / inner ℝ u u) • u
    have huw : inner ℝ u w = 0 := by
      simp only [w, inner_sub_right, inner_smul_right]
      field_simp
      ring
    have hw0 : w ≠ 0 := fun h ↦ hw' _ (sub_eq_zero.mp h).symm
    let φ : V →L[ℝ] ℝ := (innerSL : V →L[ℝ] V →L[ℝ] ℝ) u
    obtain ⟨c, hc⟩ := H (φ.smulRight φ) (fun a b ↦ by simp [mul_comm])
      fun v hv ↦ by simp [hiso v hv]
    have h1 := congrArg (fun C : V →L[ℝ] V →L[ℝ] ℝ ↦ C u u) hc
    have h2 := congrArg (fun C : V →L[ℝ] V →L[ℝ] ℝ ↦ C w w) hc
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
      φ, real_innerSL_apply, huw, mul_zero] at h1 h2
    rw [innerSL_apply] at h1 h2
    have hcu : c = inner ℝ u u := mul_right_cancel₀ huu h1.symm
    rw [hcu] at h2
    exact (mul_ne_zero huu fun h ↦ hw0 (hiso w h)) h2.symm
  · rintro (⟨k, hk⟩ | h) B hB hnull
    · exact exists_eq_smul_innerSL_of_isNull hB hk hnull
    · exact exists_eq_smul_innerSL_of_rank_le_one h B

/-- **The sharp form of null-cone rigidity in finite dimension**: every continuous symmetric
bilinear form vanishing on the null cone is a multiple of the metric if and only if the metric is
indefinite (`index V ≠ 0 ∧ coindex V ≠ 0`) or `finrank ℝ V ≤ 1`.
**`forall_exists_eq_smul_innerSL_iff`** with
**`exists_isNull_iff_index_ne_zero_and_coindex_ne_zero`**. -/
theorem forall_exists_eq_smul_innerSL_iff_of_finiteDimensional [FiniteDimensional ℝ V] :
    (∀ B : V →L[ℝ] V →L[ℝ] ℝ, (∀ u v, B u v = B v u) → (∀ v, inner ℝ v v = 0 → B v v = 0) →
      ∃ c : ℝ, B = c • (innerSL : V →L[ℝ] V →L[ℝ] ℝ)) ↔
      (index V ≠ 0 ∧ coindex V ≠ 0) ∨ finrank ℝ V ≤ 1 := by
  rw [forall_exists_eq_smul_innerSL_iff, exists_isNull_iff_index_ne_zero_and_coindex_ne_zero,
    ← finrank_eq_rank, Nat.cast_le_one]

/-- **Null-cone rigidity in every indefinite signature** `(p, q)`, `p, q ≥ 1`: positive index and
coindex give a null vector (**`exists_isNull_of_index_ne_zero_of_coindex_ne_zero`**). -/
theorem exists_eq_smul_innerSL_of_index_ne_zero_of_coindex_ne_zero (hind : index V ≠ 0)
    (hcoind : coindex V ≠ 0) {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : ∀ u v, B u v = B v u)
    (hnull : ∀ v, inner ℝ v v = 0 → B v v = 0) :
    ∃ c : ℝ, B = c • (innerSL : V →L[ℝ] V →L[ℝ] ℝ) :=
  have ⟨_, hk⟩ := exists_isNull_of_index_ne_zero_of_coindex_ne_zero hind hcoind
  exists_eq_smul_innerSL_of_isNull hB hk hnull

/-- **Null-cone rigidity in a Lorentz vector space, in every dimension**: in dimension `≥ 2`,
index `1` leaves coindex `≥ 1`
(**`exists_eq_smul_innerSL_of_index_ne_zero_of_coindex_ne_zero`**), and dimension `≤ 1` is rank at
most one. -/
theorem exists_eq_smul_innerSL_of_index_eq_one (hind : index V = 1)
    {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : ∀ u v, B u v = B v u)
    (hnull : ∀ v, inner ℝ v v = 0 → B v v = 0) :
    ∃ c : ℝ, B = c • (innerSL : V →L[ℝ] V →L[ℝ] ℝ) := by
  have : FiniteDimensional ℝ V := finiteDimensional_of_index_pos (by omega)
  rcases le_or_gt 2 (finrank ℝ V) with h | h
  · have hc := coindex_add_index_eq_finrank V
    exact exists_eq_smul_innerSL_of_index_ne_zero_of_coindex_ne_zero (by omega) (by omega) hB hnull
  · refine exists_eq_smul_innerSL_of_rank_le_one ?_ B
    rw [← finrank_eq_rank]
    exact_mod_cast Nat.lt_succ_iff.mp h

/-- **The factor is the metric trace over the dimension**: `B = c g` forces
`c n = tr_g B`. For `V = 0` both sides vanish. -/
theorem eq_metricTrace_div_smul_innerSL [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    [T2Space V] [FiniteDimensional ℝ V] {B : V →L[ℝ] V →L[ℝ] ℝ} {c : ℝ}
    (h : B = c • (innerSL : V →L[ℝ] V →L[ℝ] ℝ)) :
    B = (metricTrace B / finrank ℝ V) • (innerSL : V →L[ℝ] V →L[ℝ] ℝ) := by
  rcases eq_or_ne (finrank ℝ V) 0 with h0 | h0
  · have : Subsingleton V := finrank_zero_iff.mp h0
    exact ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ by
      simp [Subsingleton.elim u 0]
  · rw [h, metricTrace_smul_innerSL]
    field_simp

end PseudoInnerProductSpace
