/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.PseudoSum
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Causal character and timecones

A vector `v` of a pseudo-inner product space is *timelike* if `⟪v, v⟫ < 0`, *null* if
`⟪v, v⟫ = 0` and `v ≠ 0`, *spacelike* if `⟪v, v⟫ > 0` or `v = 0`, and *causal* if it is timelike
or null (O'Neill, Definition 3.3 and §5). The signature convention is "mostly plus", index `1` for
a Lorentz vector space. Relative to a timelike `t`, a causal `v` is *future-directed* when
`⟪v, t⟫ < 0`, that is, when it lies in the causal cone of `t` (O'Neill, §5, before 5.29): the time
orientation is the vector `t`, data, with no quotient.

In a Lorentz vector space (`index E = 1`), the orthogonal complement of a timelike vector is
spacelike (O'Neill, Lemma 5.26), whence the Cauchy–Schwarz inequality on it. From this:
* two future-directed causal vectors have `⟪v, w⟫ ≤ 0`, strictly if one is timelike (O'Neill,
  Lemma 5.29 and Exercise 5.3), so the future causal cone is a convex cone and the time
  orientation of `t` is that of every future timelike `t'`;
* a causal vector is future- or past-directed;
* Cauchy–Schwarz runs backwards on timelike vectors (O'Neill, Proposition 5.30), and so does the
  triangle inequality on future causal vectors (O'Neill, Corollary 5.31);
* the future causal cone is self-dual: a vector pairing non-positively with every future causal
  vector is causal or zero (in every signature).

## Main definitions

* `PseudoInnerProductSpace.IsTimelike`, `IsNull`, `IsSpacelike`, `IsCausal`: causal character.
* `PseudoInnerProductSpace.IsFutureCausal t v`, `IsFutureTimelike t v`: future-directed relative
  to `t`.

## Main statements

* `isCausal_iff`, `isSpacelike_iff_not_isCausal`: the trichotomy.
* `inner_self_pos_of_inner_eq_zero`: `t^⊥` is spacelike for timelike `t` (O'Neill 5.26).
* `inner_sq_le_of_inner_eq_zero`: Cauchy–Schwarz on `t^⊥`.
* `inner_self_mul_inner_self_le`: the **reversed Cauchy–Schwarz inequality** (O'Neill 5.30).
* `IsFutureCausal.inner_nonpos`, `IsFutureCausal.inner_neg_of_isTimelike`: the timecones
  (O'Neill 5.29).
* `IsFutureCausal.add`, `IsFutureTimelike.add`, `isFutureCausal_congr`, `isFutureTimelike_congr`,
  `IsCausal.isFutureCausal_or_neg`: convexity of the cones, change of reference vector, and the
  past/future dichotomy.
* `inner_self_nonpos_of_forall_inner_nonpos`: self-duality of the future causal cone.
* `sqrt_neg_inner_add_le`: the **reversed triangle inequality** (O'Neill 5.31).

## References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Definition 3.3, Lemmas 5.26–5.29, Proposition 5.30, Corollary 5.31.
-/

open Module

namespace PseudoInnerProductSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [PseudoInnerProductSpace ℝ E]

@[expose] public section

/-- A timelike vector: `⟪v, v⟫ < 0` (O'Neill, Definition 3.3). -/
def IsTimelike (v : E) : Prop := pseudoInner ℝ v v < 0

/-- A null (lightlike) vector: `⟪v, v⟫ = 0` and `v ≠ 0` (O'Neill, Definition 3.3). -/
def IsNull (v : E) : Prop := pseudoInner ℝ v v = 0 ∧ v ≠ 0

/-- A spacelike vector: `⟪v, v⟫ > 0` or `v = 0` (O'Neill, Definition 3.3). -/
def IsSpacelike (v : E) : Prop := 0 < pseudoInner ℝ v v ∨ v = 0

/-- A causal (nonspacelike) vector: timelike or null (O'Neill, §5). -/
def IsCausal (v : E) : Prop := pseudoInner ℝ v v ≤ 0 ∧ v ≠ 0

/-- A causal vector future-directed relative to `t`: `⟪v, t⟫ < 0`, the causal cone of a
timelike `t` (O'Neill, §5). -/
def IsFutureCausal (t v : E) : Prop := IsCausal v ∧ pseudoInner ℝ v t < 0

/-- A timelike vector future-directed relative to `t`: in the timecone of `t` (O'Neill, §5). -/
def IsFutureTimelike (t v : E) : Prop := IsTimelike v ∧ pseudoInner ℝ v t < 0

end

public section

variable {t t' u v w x y : E}

/-! ### Causal character -/

theorem IsTimelike.ne_zero (h : IsTimelike v) : v ≠ 0 := by
  rintro rfl
  simp [IsTimelike] at h

theorem IsTimelike.isCausal (h : IsTimelike v) : IsCausal v := ⟨h.le, h.ne_zero⟩

theorem IsNull.isCausal (h : IsNull v) : IsCausal v := ⟨h.1.le, h.2⟩

theorem isCausal_iff : IsCausal v ↔ IsTimelike v ∨ IsNull v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim IsTimelike.isCausal IsNull.isCausal⟩
  rcases h.1.lt_or_eq with h' | h'
  · exact .inl h'
  · exact .inr ⟨h', h.2⟩

theorem isSpacelike_iff_not_isCausal : IsSpacelike v ↔ ¬ IsCausal v := by
  simp only [IsSpacelike, IsCausal, not_and_or, not_le, not_not]

theorem IsFutureTimelike.isFutureCausal (h : IsFutureTimelike t v) : IsFutureCausal t v :=
  ⟨h.1.isCausal, h.2⟩

theorem IsFutureCausal.ne_zero (h : IsFutureCausal t v) : v ≠ 0 := h.1.2

theorem IsFutureCausal.smul (h : IsFutureCausal t v) {c : ℝ} (hc : 0 < c) :
    IsFutureCausal t (c • v) := by
  refine ⟨⟨?_, smul_ne_zero hc.ne' h.ne_zero⟩, ?_⟩
  · rw [real_pseudoInner_smul_left, pseudoInner_smul_right, ← mul_assoc]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg c) h.1.1
  · rw [real_pseudoInner_smul_left]
    exact mul_neg_of_pos_of_neg hc h.2

/-- A timelike vector is future-directed relative to itself. -/
theorem IsTimelike.isFutureTimelike_self (h : IsTimelike t) : IsFutureTimelike t t := ⟨h, h⟩

/-! ### Lorentz vector spaces -/

/-- No two orthogonal timelike vectors in a Lorentz vector space: they would span a negative
definite plane, of dimension `2 > index E`. -/
theorem not_isTimelike_of_inner_eq_zero (hE : index E = 1) (hu : IsTimelike u)
    (huv : pseudoInner ℝ u v = 0) : ¬ IsTimelike v := by
  intro hv
  have hvu : pseudoInner ℝ v u = 0 := by rw [real_pseudoInner_comm]; exact huv
  have hli : LinearIndependent ℝ ![u, v] := by
    rw [LinearIndependent.pair_iff]
    intro s r h
    have h1 := congrArg (pseudoInner ℝ u) h
    have h2 := congrArg (pseudoInner ℝ v) h
    simp only [pseudoInner_add_right, pseudoInner_smul_right, huv, hvu, pseudoInner_zero_right,
      mul_zero,
      add_zero, zero_add] at h1 h2
    exact ⟨(mul_eq_zero.mp h1).resolve_right hu.ne, (mul_eq_zero.mp h2).resolve_right hv.ne⟩
  have hN : ∀ z ∈ Submodule.span ℝ (Set.range ![u, v]), z ≠ 0 → pseudoInner ℝ z z < 0 := by
    intro z hz hz0
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hz
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hz0 ⊢
    simp only [pseudoInner_add_left, pseudoInner_add_right, real_pseudoInner_smul_left,
      pseudoInner_smul_right, huv,
      hvu, mul_zero, add_zero, zero_add]
    have hc : c 0 ≠ 0 ∨ c 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hz0 (by simp [h.1, h.2])
    have h0 : c 0 * (c 0 * pseudoInner ℝ u u) ≤ 0 := by nlinarith [hu.le, mul_self_nonneg (c 0)]
    have h1 : c 1 * (c 1 * pseudoInner ℝ v v) ≤ 0 := by nlinarith [hv.le, mul_self_nonneg (c 1)]
    rcases hc with hc | hc
    · have : c 0 * (c 0 * pseudoInner ℝ u u) < 0 := by
        rw [← mul_assoc]; exact mul_neg_of_pos_of_neg (mul_self_pos.mpr hc) hu
      linarith
    · have : c 1 * (c 1 * pseudoInner ℝ v v) < 0 := by
        rw [← mul_assoc]; exact mul_neg_of_pos_of_neg (mul_self_pos.mpr hc) hv
      linarith
  have : FiniteDimensional ℝ E := finiteDimensional_of_index_pos (by omega)
  have h := finrank_le_index hN
  rw [finrank_span_eq_card hli, Fintype.card_fin, hE] at h
  omega

/-- The orthogonal complement of a timelike vector is spacelike (O'Neill, Lemma 5.26). A
null `v ⊥ u` is perturbed inside `u^⊥` to a timelike vector, using nondegeneracy. -/
theorem inner_self_pos_of_inner_eq_zero (hE : index E = 1) (hu : IsTimelike u)
    (huv : pseudoInner ℝ u v = 0) (hv : v ≠ 0) : 0 < pseudoInner ℝ v v := by
  by_contra hle
  push Not at hle
  rcases hle.lt_or_eq with hneg | hnull
  · exact not_isTimelike_of_inner_eq_zero hE hu huv hneg
  obtain ⟨z, hz⟩ : ∃ z, pseudoInner ℝ v z ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (eq_zero_of_pseudoInner_eq_zero h)
  have hvu : pseudoInner ℝ v u = 0 := by rw [real_pseudoInner_comm]; exact huv
  set z' := z - (pseudoInner ℝ u z / pseudoInner ℝ u u) • u with hz'
  have huz' : pseudoInner ℝ u z' = 0 := by
    rw [hz', pseudoInner_sub_right, pseudoInner_smul_right, div_mul_cancel₀ _ hu.ne, sub_self]
  have hvz' : pseudoInner ℝ v z' = pseudoInner ℝ v z := by
    rw [hz', pseudoInner_sub_right, pseudoInner_smul_right, hvu, mul_zero, sub_zero]
  set a := pseudoInner ℝ v z'
  have ha : a ≠ 0 := by rw [hvz']; exact hz
  set ε := 1 / (|pseudoInner ℝ z' z'| + 1) with hε
  have hε0 : 0 < ε := by positivity
  have hεz : ε * pseudoInner ℝ z' z' < 1 := by
    rw [hε, one_div, inv_mul_lt_iff₀ (by positivity), mul_one]
    linarith [le_abs_self (pseudoInner ℝ z' z')]
  set w := v + (-(ε * a)) • z'
  refine not_isTimelike_of_inner_eq_zero hE hu (v := w) ?_ ?_
  · simp only [w, pseudoInner_add_right, pseudoInner_smul_right, huv, huz', mul_zero, add_zero]
  · have hz'v : pseudoInner ℝ z' v = a := real_pseudoInner_comm _ _
    have e : pseudoInner ℝ w w = ε * a ^ 2 * (ε * pseudoInner ℝ z' z' - 2) := by
      simp only [w, pseudoInner_add_left, pseudoInner_add_right, real_pseudoInner_smul_left,
        pseudoInner_smul_right,
        hnull, hz'v]
      ring
    change pseudoInner ℝ w w < 0
    rw [e]
    exact mul_neg_of_pos_of_neg (by positivity) (by linarith)

/-- A causal vector is not orthogonal to a timelike vector. -/
theorem IsTimelike.inner_ne_zero (hE : index E = 1) (hu : IsTimelike u) (hv : IsCausal v) :
    pseudoInner ℝ u v ≠ 0 :=
  fun h ↦ (inner_self_pos_of_inner_eq_zero hE hu h hv.2).not_ge hv.1

/-- The annihilator of a timelike velocity is spacelike for the inverse metric.
In particular the nonzero material characteristics of a timelike flow are disjoint
from the null characteristics of a Lorentzian wave operator. -/
theorem IsTimelike.dualInnerSL_pos_of_annihilates [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [T2Space E] [FiniteDimensional ℝ E] (hE : index E = 1) (hu : IsTimelike u)
    {ξ : E →L[ℝ] ℝ} (hξ : ξ ≠ 0) (hz : ξ u = 0) : 0 < dualPseudoInnerSL E ξ ξ := by
  rw [dualPseudoInnerSL_eq_pseudoInner_sharpL]
  apply inner_self_pos_of_inner_eq_zero hE hu ((pseudoInner_sharpL_right u ξ).trans hz)
  intro h
  apply hξ
  rw [← pseudoInnerSL_sharpL ξ, h, map_zero]

/-- Cauchy–Schwarz on `u^⊥`, a spacelike subspace for timelike `u`. -/
theorem inner_sq_le_of_inner_eq_zero (hE : index E = 1) (hu : IsTimelike u)
    (hx : pseudoInner ℝ u x = 0) (hy : pseudoInner ℝ u y = 0) :
    pseudoInner ℝ x y ^ 2 ≤ pseudoInner ℝ x x * pseudoInner ℝ y y := by
  have h (s : ℝ) : 0 ≤ pseudoInner ℝ y y * (s * s) + 2 * pseudoInner ℝ x y * s +
    pseudoInner ℝ x x := by
    have hz : pseudoInner ℝ u (x + s • y) = 0 := by
      simp only [pseudoInner_add_right, pseudoInner_smul_right, hx, hy, mul_zero, add_zero]
    have hpos : 0 ≤ pseudoInner ℝ (x + s • y) (x + s • y) := by
      by_cases h0 : x + s • y = 0
      · rw [h0, pseudoInner_zero_left]
      · exact (inner_self_pos_of_inner_eq_zero hE hu hz h0).le
    have e : pseudoInner ℝ (x + s • y) (x + s • y) =
        pseudoInner ℝ y y * (s * s) + 2 * pseudoInner ℝ x y * s + pseudoInner ℝ x x := by
      simp only [pseudoInner_add_left, pseudoInner_add_right, real_pseudoInner_smul_left,
        pseudoInner_smul_right]
      rw [real_pseudoInner_comm x y]
      ring
    linarith
  have hd := discrim_le_zero h
  rw [discrim] at hd
  nlinarith

/-- The orthogonal decomposition along a timelike `u`: `v = (⟪u, v⟫ / ⟪u, u⟫) u + v'`,
`v' ⊥ u`. -/
theorem inner_sub_smul_eq_zero (hu : IsTimelike u) (v : E) :
    pseudoInner ℝ u (v - (pseudoInner ℝ u v / pseudoInner ℝ u u) • u) = 0 := by
  rw [pseudoInner_sub_right, pseudoInner_smul_right, div_mul_cancel₀ _ hu.ne, sub_self]

/-- **The reversed Cauchy–Schwarz inequality** (O'Neill, Proposition 5.30):
`⟪u, u⟫ ⟪v, v⟫ ≤ ⟪u, v⟫²` for timelike `u` and every `v`. -/
theorem inner_self_mul_inner_self_le (hE : index E = 1) (hu : IsTimelike u) (v : E) :
    pseudoInner ℝ u u * pseudoInner ℝ v v ≤ pseudoInner ℝ u v ^ 2 := by
  set a := pseudoInner ℝ u v / pseudoInner ℝ u u
  set v' := v - a • u
  have h0 : pseudoInner ℝ u v' = 0 := inner_sub_smul_eq_zero hu v
  have h0' : pseudoInner ℝ v' u = 0 := by rw [real_pseudoInner_comm]; exact h0
  have hv : v = a • u + v' := by simp [v']
  have hv' : 0 ≤ pseudoInner ℝ v' v' := by
    by_cases h : v' = 0
    · rw [h, pseudoInner_zero_left]
    · exact (inner_self_pos_of_inner_eq_zero hE hu h0 h).le
  have e1 : pseudoInner ℝ v v = a ^ 2 * pseudoInner ℝ u u + pseudoInner ℝ v' v' := by
    rw [hv]
    simp only [pseudoInner_add_left, pseudoInner_add_right, real_pseudoInner_smul_left,
      pseudoInner_smul_right, h0, h0']
    ring
  have e2 : pseudoInner ℝ u v = a * pseudoInner ℝ u u := by
    rw [hv, pseudoInner_add_right, pseudoInner_smul_right, h0, add_zero]
  rw [e1, e2]
  nlinarith [hu.le, mul_nonpos_of_nonpos_of_nonneg hu.le hv']

/-- The decomposition of a future causal `v` along a timelike `t`: `v = a t + v'` with `a > 0`,
`v' ⊥ t` and `⟪v', v'⟫ ≤ a² (-⟪t, t⟫)`. -/
theorem IsFutureCausal.exists_decomp (ht : IsTimelike t) (hv : IsFutureCausal t v) :
    ∃ a v', 0 < a ∧ pseudoInner ℝ t v' = 0 ∧ v = a • t + v' ∧
      pseudoInner ℝ v' v' ≤ a ^ 2 * -pseudoInner ℝ t t := by
  set a := pseudoInner ℝ t v / pseudoInner ℝ t t
  set v' := v - a • t
  have h0 : pseudoInner ℝ t v' = 0 := inner_sub_smul_eq_zero ht v
  have h0' : pseudoInner ℝ v' t = 0 := by rw [real_pseudoInner_comm]; exact h0
  have hv' : v = a • t + v' := by simp [v']
  have ha : 0 < a := div_pos_of_neg_of_neg (by rw [real_pseudoInner_comm]; exact hv.2) ht
  refine ⟨a, v', ha, h0, hv', ?_⟩
  have e1 : pseudoInner ℝ v v = a ^ 2 * pseudoInner ℝ t t + pseudoInner ℝ v' v' := by
    rw [hv']
    simp only [pseudoInner_add_left, pseudoInner_add_right, real_pseudoInner_smul_left,
      pseudoInner_smul_right, h0, h0']
    ring
  linarith [hv.1.1]

/-- Future causal vectors pair non-positively (O'Neill, Lemma 5.29 and Exercise 5.3). -/
theorem IsFutureCausal.inner_nonpos (hE : index E = 1) (ht : IsTimelike t)
    (hv : IsFutureCausal t v) (hw : IsFutureCausal t w) : pseudoInner ℝ v w ≤ 0 := by
  obtain ⟨a, v', ha, hv0, rfl, hva⟩ := hv.exists_decomp ht
  obtain ⟨b, w', hb, hw0, rfl, hwb⟩ := hw.exists_decomp ht
  have hv0' : pseudoInner ℝ v' t = 0 := by rw [real_pseudoInner_comm]; exact hv0
  have hcs := inner_sq_le_of_inner_eq_zero hE ht hv0 hw0
  have hv'0 : 0 ≤ pseudoInner ℝ v' v' := by
    by_cases h : v' = 0
    · rw [h, pseudoInner_zero_left]
    · exact (inner_self_pos_of_inner_eq_zero hE ht hv0 h).le
  have hw'0 : 0 ≤ pseudoInner ℝ w' w' := by
    by_cases h : w' = 0
    · rw [h, pseudoInner_zero_left]
    · exact (inner_self_pos_of_inner_eq_zero hE ht hw0 h).le
  set c := -pseudoInner ℝ t t
  have hc : 0 < c := neg_pos.mpr ht
  have hprod : pseudoInner ℝ v' w' ^ 2 ≤ (a * b * c) ^ 2 := by
    calc pseudoInner ℝ v' w' ^ 2 ≤ pseudoInner ℝ v' v' * pseudoInner ℝ w' w' := hcs
      _ ≤ (a ^ 2 * c) * (b ^ 2 * c) := mul_le_mul hva hwb hw'0 (by positivity)
      _ = (a * b * c) ^ 2 := by ring
  have hle : pseudoInner ℝ v' w' ≤ a * b * c := abs_le_of_sq_le_sq' hprod (by positivity) |>.2
  have e : pseudoInner ℝ (a • t + v') (b • t + w') = -(a * b * c) + pseudoInner ℝ v' w' := by
    simp only [pseudoInner_add_left, pseudoInner_add_right, real_pseudoInner_smul_left,
      pseudoInner_smul_right, hv0',
      hw0, c]
    ring
  rw [e]
  linarith

/-- A future timelike and a future causal vector pair negatively (O'Neill, Lemma 5.29). -/
theorem IsFutureCausal.inner_neg_of_isTimelike (hE : index E = 1) (ht : IsTimelike t)
    (hv : IsFutureCausal t v) (hv' : IsTimelike v) (hw : IsFutureCausal t w) :
    pseudoInner ℝ v w < 0 := by
  rcases (hv.inner_nonpos hE ht hw).lt_or_eq with h | h
  · exact h
  · exfalso
    -- `w ⊥ v` with `v` timelike forces `w` spacelike
    exact hv'.inner_ne_zero hE hw.1 h

/-- The future causal cone is convex: sums of future causal vectors are future causal. -/
theorem IsFutureCausal.add (hE : index E = 1) (ht : IsTimelike t) (hv : IsFutureCausal t v)
    (hw : IsFutureCausal t w) : IsFutureCausal t (v + w) := by
  have hvw := hv.inner_nonpos hE ht hw
  have hlt : pseudoInner ℝ (v + w) t < 0 := by
    rw [pseudoInner_add_left]
    linarith [hv.2, hw.2]
  refine ⟨⟨?_, fun h ↦ by rw [h, pseudoInner_zero_left] at hlt; exact lt_irrefl _ hlt⟩, hlt⟩
  have e : pseudoInner ℝ (v + w) (v + w) = pseudoInner ℝ v v + 2 * pseudoInner ℝ v w +
    pseudoInner ℝ w w := by
    simp only [pseudoInner_add_left, pseudoInner_add_right]
    rw [real_pseudoInner_comm v w]
    ring
  rw [e]
  linarith [hv.1.1, hw.1.1]

/-- The future timecone is convex: sums of future timelike vectors are future timelike. -/
theorem IsFutureTimelike.add (hE : index E = 1) (ht : IsTimelike t) (hv : IsFutureTimelike t v)
    (hw : IsFutureTimelike t w) : IsFutureTimelike t (v + w) := by
  have hvw := hv.isFutureCausal.inner_nonpos hE ht hw.isFutureCausal
  refine ⟨?_, (hv.isFutureCausal.add hE ht hw.isFutureCausal).2⟩
  have e : pseudoInner ℝ (v + w) (v + w) = pseudoInner ℝ v v + 2 * pseudoInner ℝ v w +
    pseudoInner ℝ w w := by
    simp only [pseudoInner_add_left, pseudoInner_add_right]
    rw [real_pseudoInner_comm v w]
    ring
  rw [IsTimelike, e]
  exact add_neg_of_neg_of_nonpos
    (add_neg_of_neg_of_nonpos hv.1 (mul_nonpos_of_nonneg_of_nonpos zero_le_two hvw)) hw.1.le

/-- Change of reference vector: the time orientation of `t` is that of every future timelike
`t'`. -/
theorem isFutureCausal_congr (hE : index E = 1) (ht : IsTimelike t)
    (ht' : IsFutureTimelike t t') : IsFutureCausal t v ↔ IsFutureCausal t' v := by
  have htt' : IsFutureTimelike t' t := ⟨ht, by rw [real_pseudoInner_comm]; exact ht'.2⟩
  refine ⟨fun h ↦ ⟨h.1, ?_⟩, fun h ↦ ⟨h.1, ?_⟩⟩
  · rw [real_pseudoInner_comm]
    exact ht'.isFutureCausal.inner_neg_of_isTimelike hE ht ht'.1 h
  · rw [real_pseudoInner_comm]
    exact htt'.isFutureCausal.inner_neg_of_isTimelike hE ht'.1 ht h

/-- A causal vector is future- or past-directed. -/
theorem IsCausal.isFutureCausal_or_neg (hE : index E = 1) (ht : IsTimelike t) (hv : IsCausal v) :
    IsFutureCausal t v ∨ IsFutureCausal t (-v) := by
  have h : pseudoInner ℝ v t ≠ 0 := by rw [real_pseudoInner_comm]; exact ht.inner_ne_zero hE hv
  rcases h.lt_or_gt with h | h
  · exact .inl ⟨hv, h⟩
  · refine .inr ⟨⟨?_, neg_ne_zero.mpr hv.2⟩, ?_⟩
    · rw [pseudoInner_neg_left, pseudoInner_neg_right, neg_neg]
      exact hv.1
    · rw [pseudoInner_neg_left]
      linarith

/-- Change of reference vector for timelike vectors: the timelike vectors future-directed for
a causal `t` are those future-directed for every future timelike `t'`. The reference `t` may be
null; for causal vectors it must be timelike (`isFutureCausal_congr`). -/
theorem isFutureTimelike_congr (hE : index E = 1) (ht : IsCausal t)
    (ht' : IsFutureTimelike t t') : IsFutureTimelike t v ↔ IsFutureTimelike t' v := by
  have htf : IsFutureCausal t' t := ⟨ht, by rw [real_pseudoInner_comm]; exact ht'.2⟩
  refine ⟨fun h ↦ ⟨h.1, ?_⟩, fun h ↦ ⟨h.1, ?_⟩⟩
  · rcases h.1.isCausal.isFutureCausal_or_neg hE ht'.1 with h' | h'
    · exact h'.2
    · have hneg : IsTimelike (-v) := by
        rw [IsTimelike, pseudoInner_neg_left, pseudoInner_neg_right, neg_neg]
        exact h.1
      have hlt := h'.inner_neg_of_isTimelike hE ht'.1 hneg htf
      rw [pseudoInner_neg_left] at hlt
      linarith [h.2]
  · exact IsFutureCausal.inner_neg_of_isTimelike hE ht'.1 ⟨h.1.isCausal, h.2⟩ h.1 htf

/-- The future causal cone is self-dual: a vector pairing non-positively with every future
causal vector is causal or zero. If `Δ = α t + δ` were spacelike, the future null vector
`μ t + δ`, `μ² (-⟪t, t⟫) = ⟪δ, δ⟫`, would pair positively with it. No signature is assumed. -/
theorem inner_self_nonpos_of_forall_inner_nonpos (ht : IsTimelike t)
    {Δ : E} (h : ∀ w, IsFutureCausal t w → pseudoInner ℝ Δ w ≤ 0) : pseudoInner ℝ Δ Δ ≤ 0 := by
  set α := pseudoInner ℝ t Δ / pseudoInner ℝ t t
  set δ := Δ - α • t
  have h0 : pseudoInner ℝ t δ = 0 := inner_sub_smul_eq_zero ht Δ
  have h0' : pseudoInner ℝ δ t = 0 := by rw [real_pseudoInner_comm]; exact h0
  have hΔ : Δ = α • t + δ := by simp [δ]
  set c := -pseudoInner ℝ t t
  have hc : 0 < c := neg_pos.mpr ht
  have e1 : pseudoInner ℝ Δ Δ = -(α ^ 2 * c) + pseudoInner ℝ δ δ := by
    rw [hΔ]
    simp only [pseudoInner_add_left, pseudoInner_add_right, real_pseudoInner_smul_left,
      pseudoInner_smul_right, h0, h0',
      c]
    ring
  rw [e1]
  by_contra hpos
  push Not at hpos
  set μ := √(pseudoInner ℝ δ δ / c)
  have hδ : 0 < pseudoInner ℝ δ δ := by nlinarith [sq_nonneg α]
  have hμ2 : μ ^ 2 * c = pseudoInner ℝ δ δ := by
    rw [Real.sq_sqrt (div_nonneg hδ.le hc.le), div_mul_cancel₀ _ hc.ne']
  have hμ : 0 < μ := Real.sqrt_pos.mpr (div_pos hδ hc)
  have hμα : α < μ := by
    have : α ^ 2 < μ ^ 2 := by nlinarith
    exact (abs_lt_of_sq_lt_sq' this hμ.le).2
  set w := μ • t + δ
  have hwt : pseudoInner ℝ w t = -(μ * c) := by
    simp only [w, pseudoInner_add_left, real_pseudoInner_smul_left, h0', c]
    ring
  have hw : IsFutureCausal t w := by
    refine ⟨⟨?_, fun h ↦ ?_⟩, ?_⟩
    · have e : pseudoInner ℝ w w = -(μ ^ 2 * c) + pseudoInner ℝ δ δ := by
        simp only [w, pseudoInner_add_left, pseudoInner_add_right, real_pseudoInner_smul_left,
          pseudoInner_smul_right,
          h0, h0', c]
        ring
      rw [e, hμ2]
      simp
    · rw [h, pseudoInner_zero_left] at hwt
      nlinarith
    · rw [hwt]
      nlinarith
  have hΔw : pseudoInner ℝ Δ w = -(α * μ * c) + pseudoInner ℝ δ δ := by
    rw [hΔ]
    simp only [w, pseudoInner_add_left, pseudoInner_add_right, real_pseudoInner_smul_left,
      pseudoInner_smul_right, h0,
      h0', c]
    ring
  have := h w hw
  rw [hΔw, ← hμ2] at this
  nlinarith

/-- Reversed Cauchy–Schwarz in square-root form, including null vectors in the same cone. -/
theorem IsFutureCausal.sqrt_mul_sqrt_le_neg_inner (hE : index E = 1) (ht : IsTimelike t)
    (hv : IsFutureCausal t v) (hw : IsFutureCausal t w) :
    √(-pseudoInner ℝ v v) * √(-pseudoInner ℝ w w) ≤ -pseudoInner ℝ v w := by
  have hcs : pseudoInner ℝ v v * pseudoInner ℝ w w ≤ pseudoInner ℝ v w ^ 2 := by
    rcases hv.1.1.lt_or_eq with h | h
    · exact inner_self_mul_inner_self_le hE h w
    · rw [h, zero_mul]
      exact sq_nonneg _
  rw [← Real.sqrt_mul (neg_nonneg.mpr hv.1.1)]
  refine Real.sqrt_le_iff.mpr ⟨neg_nonneg.mpr (hv.inner_nonpos hE ht hw), ?_⟩
  nlinarith

/-- Dual characterization of proper time by future timelike supporting covectors.
The null case follows by testing against `v + ε t`; it needs no timelike endpoint assumption. -/
theorem IsFutureCausal.le_sqrt_neg_inner_of_forall (ht : IsTimelike t)
    (hv : IsFutureCausal t v) {L : ℝ}
    (h : ∀ u, IsFutureTimelike t u → L * √(-pseudoInner ℝ u u) ≤ -pseudoInner ℝ v u) :
    L ≤ √(-pseudoInner ℝ v v) := by
  rcases hv.1.1.lt_or_eq with hvv | hvv
  · have htest := h v ⟨hvv, hv.2⟩
    have hs : 0 < √(-pseudoInner ℝ v v) := Real.sqrt_pos.mpr (neg_pos.mpr hvv)
    have hsq := Real.sq_sqrt (neg_nonneg.mpr hvv.le)
    nlinarith
  · rw [hvv, neg_zero, Real.sqrt_zero]
    by_contra hnot
    have hLp : 0 < L := lt_of_not_ge hnot
    let ε : ℝ := L ^ 2 / (-pseudoInner ℝ v t)
    have hε : 0 < ε := div_pos (sq_pos_of_pos hLp) (neg_pos.mpr hv.2)
    have hεeq : ε * (-pseudoInner ℝ v t) = L ^ 2 := div_mul_cancel₀ _ (neg_ne_zero.mpr hv.2.ne)
    have hpair : pseudoInner ℝ v (v + ε • t) = ε * pseudoInner ℝ v t := by
      rw [pseudoInner_add_right, pseudoInner_smul_right, hvv, zero_add]
    have hnorm : pseudoInner ℝ (v + ε • t) (v + ε • t) =
        2 * ε * pseudoInner ℝ v t + ε ^ 2 * pseudoInner ℝ t t := by
      simp only [pseudoInner_add_left, pseudoInner_add_right, real_pseudoInner_smul_left,
        pseudoInner_smul_right, hvv]
      rw [real_pseudoInner_comm v t]
      ring
    have hneg : pseudoInner ℝ (v + ε • t) (v + ε • t) < 0 := by
      rw [hnorm]
      have := mul_neg_of_pos_of_neg (sq_pos_of_pos hε) ht
      have := mul_neg_of_pos_of_neg (mul_pos (by norm_num : (0 : ℝ) < 2) hε) hv.2
      linarith
    have hu : IsFutureTimelike t (v + ε • t) := by
      refine ⟨hneg, ?_⟩
      rw [pseudoInner_add_left, real_pseudoInner_smul_left]
      exact add_neg hv.2 (mul_neg_of_pos_of_neg hε ht)
    have htest := h (v + ε • t) hu
    rw [hpair] at htest
    have hsq := mul_self_le_mul_self (mul_nonneg hLp.le (Real.sqrt_nonneg _)) htest
    have hs := Real.sq_sqrt (neg_nonneg.mpr hneg.le)
    have htest' : L ^ 2 * (-(2 * ε * pseudoInner ℝ v t + ε ^ 2 * pseudoInner ℝ t t)) ≤
        ε ^ 2 * pseudoInner ℝ v t ^ 2 := by
      nlinarith [hs]
    have he : ε ^ 2 * pseudoInner ℝ v t ^ 2 = L ^ 4 := by
      calc
        _ = (ε * (-pseudoInner ℝ v t)) ^ 2 := by ring
        _ = _ := by rw [hεeq]; ring
    have hnonpos : L ^ 2 * (ε ^ 2 * pseudoInner ℝ t t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ht.le)
    have hmain : L ^ 2 * (2 * ε * pseudoInner ℝ v t) = -(2 * L ^ 4) := by
      calc
        _ = -(2 * L ^ 2 * (ε * (-pseudoInner ℝ v t))) := by ring
        _ = _ := by rw [hεeq]; ring
    nlinarith [pow_pos hLp 4]

/-- **The reversed triangle inequality** (O'Neill, Corollary 5.31): for future causal `v` and
`w`, `√(-⟪v, v⟫) + √(-⟪w, w⟫) ≤ √(-⟪v + w, v + w⟫)`. -/
theorem sqrt_neg_inner_add_le (hE : index E = 1) (ht : IsTimelike t) (hv : IsFutureCausal t v)
    (hw : IsFutureCausal t w) :
    √(-pseudoInner ℝ v v) + √(-pseudoInner ℝ w w) ≤ √(-pseudoInner ℝ (v + w) (v + w)) := by
  have hvw := hv.inner_nonpos hE ht hw
  have hA : 0 ≤ -pseudoInner ℝ v v := neg_nonneg.mpr hv.1.1
  have hB : 0 ≤ -pseudoInner ℝ w w := neg_nonneg.mpr hw.1.1
  have hAB := hv.sqrt_mul_sqrt_le_neg_inner hE ht hw
  have e : pseudoInner ℝ (v + w) (v + w) = pseudoInner ℝ v v + 2 * pseudoInner ℝ v w +
    pseudoInner ℝ w w := by
    simp only [pseudoInner_add_left, pseudoInner_add_right]
    rw [real_pseudoInner_comm v w]
    ring
  have hS : 0 ≤ -pseudoInner ℝ (v + w) (v + w) := by rw [e]; linarith
  rw [Real.le_sqrt (by positivity) hS, e, add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]
  linarith

end

end PseudoInnerProductSpace
