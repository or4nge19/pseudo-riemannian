/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# Symmetric bilinear forms vanishing on a null cone

Let `g` and `B` be symmetric bilinear forms on a vector space `V` over a field `K`, and suppose
`B v v = 0` for every `g`-null vector `v` (`g v v = 0`). If `g` has a **hyperbolic pair**, two
null vectors `k`, `l` with `g k l ≠ 0`, then `B = (B k l / g k l) • g`
(`LinearMap.BilinForm.eq_smul_of_apply_self_eq_zero_of_hyperbolic`). A null vector `k` outside
the radical (`g k ≠ 0`) completes to a hyperbolic pair, so the same holds with one such `k`
(`LinearMap.BilinForm.exists_eq_smul_of_apply_self_eq_zero`).

No nondegeneracy, signature or dimension is assumed. Over `ℝ` a hyperbolic pair exists exactly
when `g` is indefinite; in particular the conclusion holds for a Lorentzian form in dimension `2`,
where the null cone is two lines, and the dimension `≥ 3` of the usual textbook statement is not
needed.

## Proof

Write `V = span {k, l} ⊕ W` with `W = {k, l}ᗮ`; for `w ∈ W` and `s ≠ 0`,
`s k - (g w w / (2 s g k l)) l + w` is null. Evaluating `B` on it at `s = 1`, `s = -1` and
`s = t` with `t² ≠ 1` gives `B w w = c g w w`, `B k w = 0` and (exchanging `k` and `l`)
`B l w = 0`, where `c = B k l / g k l`; expanding a general vector gives `B v v = c g v v`, and
polarization (Mathlib's `LinearMap.BilinForm.ext_of_isSymm`) gives `B = c • g`.

## Hypotheses

Every hypothesis is FORCED.

* `hg`, `g` symmetric: for `g = g₀ + A`, `g₀` symmetric with a hyperbolic pair `k`, `l` and
  `A ≠ 0` alternating with `A k l ≠ -g₀ k l`, the form `B = g₀` vanishes on the null cone of `g`
  (which is that of `g₀`) and is not a multiple of `g`. On `ℚ²`: `g₀ = x₁y₂ + x₂y₁`,
  `A = x₁y₂ - x₂y₁`, `g = 2 x₁y₂`.
* `hB`, `B` symmetric: on `ℚ²` with `g = x₁y₂ + x₂y₁`, the alternating `B = x₁y₂ - x₂y₁` vanishes
  on every vector and is not a multiple of `g`.
* `[NeZero (2 : K)]`, the hypothesis of Mathlib's polarization section: over any field of
  characteristic two, for instance `GaloisField 2 2` (where `hK` holds), on `K³` with
  `g = x₁y₂ + x₂y₁ + x₃y₃` (hyperbolic pair `e₁`, `e₂`), the form `B = x₁y₃ + x₃y₁` vanishes on
  the diagonal, `B e₁ e₂ = 0 = g e₁ e₃` and `B e₁ e₃ = 1`.
* `hK : ∃ t, t ≠ 0 ∧ t ^ 2 ≠ 1`, i.e. `K` is not `ZMod 3` (given `2 ≠ 0`). It enters only the
  cross term `B k w = 0` of the screen step: `B w w = c g w w` uses `s = ±1` alone, and for a
  `g`-null `w` the values `s = ±1` also give `B k w = 0`. So over `ZMod 3` only `B k w` and `B l w`
  for anisotropic `w ∈ {k, l}ᗮ` can fail, and the conclusion still holds when `{k, l}ᗮ` is
  spanned by `g`-null vectors. The witness: with the same `g` over `ZMod 3`, `{e₁, e₂}ᗮ = ⟨e₃⟩` is
  anisotropic, the null cone is the four lines through `e₁`, `e₂`, `e₁ + e₂ ± e₃`, and
  `B = x₁y₃ + x₃y₁ - x₂y₃ - x₃y₂` vanishes on it (`B v v = 2 v₃ (v₁ - v₂)`) but `B e₁ e₃ = 1`.
* `hk`, `hl`, `hkl`, the hyperbolic pair, and `hk'`, a null `k` outside the radical: for
  `g = x₁y₁` on `ℚ²` the null cone is the line through `e₂ = k`, which lies in the radical, and
  `B = x₁y₂ + x₂y₁` vanishes on it with `B e₁ e₂ = 1`, `g e₁ e₂ = 0`. A definite real form in
  dimension `≥ 2` has no nonzero null vector, and every `B` qualifies; over `ℝ` the sharp
  dichotomy is `PseudoInnerProductSpace.forall_exists_eq_smul_innerSL_iff`.
* `hnull`: the property under study; without it `B` is arbitrary.

All five finite-dimensional counterexamples (`hg`, `hB`, characteristic two, `ZMod 3`, the
radical) are compiled in `tests/Jacobson.lean`.
-/

public section

open LinearMap (BilinForm)

namespace LinearMap.BilinForm

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {g B : BilinForm K V}

/-- The expansion of a symmetric bilinear form on `a • k + b • l + w`. -/
theorem IsSymm.apply_add_add_self {F : BilinForm K V} (hF : F.IsSymm) (a b : K) (k l w : V) :
    F (a • k + b • l + w) (a • k + b • l + w) = a ^ 2 * F k k + b ^ 2 * F l l + F w w +
      2 * a * b * F k l + 2 * a * F k w + 2 * b * F l w := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hF.eq l k, hF.eq w k, hF.eq w l]
  ring

variable [NeZero (2 : K)]

/-- The screen step: on `w ⊥ k, l`, a form vanishing on the null cone agrees with
`(B k l / g k l) • g` on the diagonal and pairs trivially with `k`. -/
theorem apply_self_eq_and_apply_eq_zero_of_hyperbolic (hg : g.IsSymm) (hB : B.IsSymm)
    (hK : ∃ t : K, t ≠ 0 ∧ t ^ 2 ≠ 1) {k l w : V}
    (hk : g k k = 0) (hl : g l l = 0) (hkl : g k l ≠ 0) (hkw : g k w = 0) (hlw : g l w = 0)
    (hnull : ∀ v, g v v = 0 → B v v = 0) :
    B w w = B k l / g k l * g w w ∧ B k w = 0 := by
  -- `s • k - (g w w / (2 s g k l)) • l + w` is null; `s` times the value of `B` on it
  have key (s : K) (hs : s ≠ 0) : s * (B w w - B k l / g k l * g w w) + 2 * s ^ 2 * B k w -
      g w w / g k l * B l w = 0 := by
    obtain ⟨b, hb⟩ : ∃ b : K, 2 * s * b * g k l = -g w w :=
      ⟨-(g w w / (2 * s * g k l)), by field_simp⟩
    have hb' : g w w / g k l = -2 * s * b := by
      rw [div_eq_iff hkl]
      linear_combination hb
    have hv : g (s • k + b • l + w) (s • k + b • l + w) = 0 := by
      rw [hg.apply_add_add_self, hk, hl, hkw, hlw]
      linear_combination hb
    have h := hnull _ hv
    rw [hB.apply_add_add_self, hnull k hk, hnull l hl] at h
    have e1 : g w w / g k l * B l w = -2 * s * b * B l w := by rw [hb']
    have e2 : B k l / g k l * g w w = -2 * s * b * B k l := by
      rw [div_mul_eq_mul_div, mul_div_assoc, hb']
      ring
    linear_combination s * h - s * e2 - e1
  have h1 := key 1 one_ne_zero
  have hm1 := key (-1) (neg_ne_zero.mpr one_ne_zero)
  obtain ⟨t, ht0, ht1⟩ := hK
  have ht := key t ht0
  have hD : B w w - B k l / g k l * g w w = 0 := by
    have : 2 * (B w w - B k l / g k l * g w w) = 0 := by linear_combination h1 - hm1
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  refine ⟨by linear_combination hD, ?_⟩
  rw [hD, mul_zero, zero_add] at h1 ht
  have : 2 * (t ^ 2 - 1) * B k w = 0 := by linear_combination ht - h1
  rcases mul_eq_zero.mp this with h | h
  · exact absurd ((mul_eq_zero.mp h).resolve_left two_ne_zero) (sub_ne_zero.mpr ht1)
  · exact h

/-- **A symmetric form vanishing on the null cone of a form with a hyperbolic pair is a multiple
of it**: if `g`, `B` are symmetric, `k`, `l` are `g`-null with `g k l ≠ 0`, and `B v v = 0`
whenever `g v v = 0`, then `B = (B k l / g k l) • g`. Over a field with `2 ≠ 0` other than
`ZMod 3`; no nondegeneracy, signature or dimension is assumed. -/
theorem eq_smul_of_apply_self_eq_zero_of_hyperbolic (hg : g.IsSymm) (hB : B.IsSymm)
    (hK : ∃ t : K, t ≠ 0 ∧ t ^ 2 ≠ 1) {k l : V}
    (hk : g k k = 0) (hl : g l l = 0) (hkl : g k l ≠ 0)
    (hnull : ∀ v, g v v = 0 → B v v = 0) : B = (B k l / g k l) • g := by
  have hlk : g l k ≠ 0 := by rwa [hg.eq]
  refine ext_of_isSymm hB ⟨fun x y ↦ ?_⟩ fun v ↦ ?_
  · simp only [LinearMap.smul_apply, smul_eq_mul, hg.eq x y]
  -- decompose `v = α k + β l + w` with `w ⊥ k, l`
  obtain ⟨α, hα⟩ : ∃ α : K, α * g k l = g v l := ⟨g v l / g k l, div_mul_cancel₀ _ hkl⟩
  obtain ⟨β, hβ⟩ : ∃ β : K, β * g k l = g v k := ⟨g v k / g k l, div_mul_cancel₀ _ hkl⟩
  obtain ⟨w, hw⟩ : ∃ w : V, w = v - α • k - β • l := ⟨_, rfl⟩
  have hv : v = α • k + β • l + w := by rw [hw]; abel
  have hkw : g k w = 0 := by
    simp only [hw, map_sub, map_smul, smul_eq_mul, hk, hg.eq k v]
    linear_combination -hβ
  have hlw : g l w = 0 := by
    simp only [hw, map_sub, map_smul, smul_eq_mul, hl, hg.eq l v, hg.eq l k]
    linear_combination -hα
  obtain ⟨hww, hBkw⟩ :=
    apply_self_eq_and_apply_eq_zero_of_hyperbolic hg hB hK hk hl hkl hkw hlw hnull
  obtain ⟨-, hBlw⟩ := apply_self_eq_and_apply_eq_zero_of_hyperbolic hg hB hK hl hk hlk hlw hkw
    hnull
  have hc : B k l = B k l / g k l * g k l := (div_mul_cancel₀ _ hkl).symm
  rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, hv, hB.apply_add_add_self,
    hg.apply_add_add_self, hnull k hk, hnull l hl, hk, hl, hkw, hlw, hBkw, hBlw, hww]
  linear_combination 2 * α * β * hc

/-- **The null-cone rigidity of a symmetric form with a null vector outside its radical**: if
`k` is `g`-null and `g k ≠ 0`, every symmetric `B` vanishing on the null cone of `g` is a
multiple of `g`. Completing `k` to a hyperbolic pair reduces this to
**`eq_smul_of_apply_self_eq_zero_of_hyperbolic`**. -/
theorem exists_eq_smul_of_apply_self_eq_zero (hg : g.IsSymm) (hB : B.IsSymm)
    (hK : ∃ t : K, t ≠ 0 ∧ t ^ 2 ≠ 1) {k : V} (hk : g k k = 0) (hk' : g k ≠ 0)
    (hnull : ∀ v, g v v = 0 → B v v = 0) : ∃ c : K, B = c • g := by
  obtain ⟨x, hx⟩ : ∃ x, g k x ≠ 0 := by
    by_contra! h
    exact hk' (LinearMap.ext h)
  obtain ⟨r, hr⟩ : ∃ r : K, 2 * r * g k x = g x x := ⟨g x x / (2 * g k x), by field_simp⟩
  have hl : g (x - r • k) (x - r • k) = 0 := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hk,
      hg.eq x k]
    linear_combination -hr
  have hkl : g k (x - r • k) ≠ 0 := by
    simpa only [map_sub, map_smul, smul_eq_mul, hk, mul_zero, sub_zero] using hx
  exact ⟨_, eq_smul_of_apply_self_eq_zero_of_hyperbolic hg hB hK hk hl hkl hnull⟩

end LinearMap.BilinForm
