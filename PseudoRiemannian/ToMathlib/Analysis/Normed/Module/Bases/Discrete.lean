/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import PseudoRiemannian.ToMathlib.Analysis.Normed.Module.Bases
public import PseudoRiemannian.ToMathlib.Analysis.Normed.Module.Bases.Ultrametric

/-!
# Orthogonal bases over a discretely normed field

Over a complete field whose nonzero norms all lie in `ρ ^ ℤ` for some `1 < ρ`, **every**
ultrametric normed space has an unconditional Schauder basis whose coordinates obey
`‖b.coord i y‖ * ‖b i‖ ≤ ρ * ‖y‖`, with no restriction on its size, on its completeness, or on
the characteristic. Applying this to `ρ ^ (1 / m)` pushes the constant down to any `C > 1`, and
below `1` no basis at all can be bounded (`one_le_of_norm_coord_mul_norm_le`).

The proof rounds the norm up to the next power of `ρ`, a gauge for which the triangle inequality
is exact on the value group, and runs Zorn's lemma on the sets that are orthogonal for that
gauge: discreteness makes the infimum of the gauge over a coset attained, which is what turns a
maximal orthogonal set into one with dense span and loses no constant.

## Main results

* `exists_tOrthogonal_set_of_norm_mem_zpow`: a `ρ⁻¹`-orthogonal subset with dense span, indexed
  by itself;
* `exists_unconditionalSchauderBasis_of_norm_mem_zpow`: the same set as an unconditional
  Schauder basis, with the coordinate bound `ρ`;
* `exists_unconditionalSchauderBasis_of_norm_mem_zpow_of_one_lt`: the constant improved to any
  `C > 1`;
* `one_le_of_norm_coord_mul_norm_le`: no Schauder basis obeys the bound with a constant `< 1`,
  so the two theorems above are sharp up to the endpoint `C = 1`;
* `isUltrametricDist_of_ne_zero`: an ultrametric normed space with a nonzero vector has an
  ultrametric scalar field.

## Hypotheses

`CompleteSpace 𝕜` cannot be dropped: over an incomplete ultrametric field the completion of `𝕜`
is an ultrametric Banach space with no Schauder basis at all
(`UniformSpace.Completion.isEmpty_unconditionalSchauderBasis_of_not_completeSpace`).
Discreteness of the norm excludes `ℝ` and `ℂ` outright, and is not decoration either: over a
complete ultrametric field of characteristic `2` that is not spherically complete, `ℓ^∞(ℕ, 𝕜)`
carries no unconditional Schauder basis at all, since one would make alternating precomposition
analytic (`contDiff_compContinuousLinearMapCLM_of_unconditionalBasis_source`), against McCarthy,
github.com/Deicyde/alternating-analytic-counterexample, 2026
(`Counterexample.isEmpty_unconditionalSchauderBasis_boundedContinuousFunction`); over other
densely valued fields that are not spherically complete it is expected, not shown.
`X` is not assumed complete, and `𝕜` is not assumed ultrametric: by
`isUltrametricDist_of_ne_zero` it is one as soon as `X` has a nonzero vector, which is also what
makes the witness above — stated for an ultrametric `𝕜` — apply here.

## References

J.-P. Serre, *Endomorphismes complètement continus des espaces de Banach p-adiques*, Publ. Math.
IHÉS **12** (1962), 69–85, Proposition 1 and its Corollaire (p. 70): if the valuation of `K` is
discrete then every Banach space over `K` satisfying condition (N) — every norm lies in the
closure of the value group — is isometric to a space `c(I)`, and every Banach space over `K` is
isomorphic as a topological vector space to such a space. Serre states Proposition 1 as
"cf. Monna [8] et Fleischer [5]", so the discrete case is theirs and only its proof is his: he
reduces modulo the maximal ideal and lifts a basis of the residue space `E₀ / m E₀` (Lemme 1),
so his `E` is complete and his statement is isometric; the proof here is the Zorn argument on
gauge-orthogonal sets, it does not mention the residue space, `X` is not assumed complete, and
condition (N) is replaced by the distortion `ρ` of the rounding gauge — Serre's own renorming
step in the Corollaire — which is why the conclusion is a bounded basis rather than an
orthonormal one.

Upstream target: a new `Mathlib/Analysis/Normed/Module/Bases/Discrete.lean`.
-/

@[expose] public section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A single nonzero vector transports the ultrametric inequality from an ultrametric normed
space back to its scalar field: test it on `(a + b) • x` and divide by `‖x‖`. -/
theorem isUltrametricDist_of_ne_zero [IsUltrametricDist X] {x : X} (hx : x ≠ 0) :
    IsUltrametricDist 𝕜 := by
  have hx0 : (0 : ℝ) < ‖x‖ := norm_pos_iff.2 hx
  refine IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun a b ↦ ?_
  have h : ‖a • x + b • x‖ ≤ max ‖a • x‖ ‖b • x‖ := IsUltrametricDist.norm_add_le_max _ _
  rw [← add_smul, norm_smul, norm_smul, norm_smul, ← max_mul_of_nonneg _ _ hx0.le] at h
  exact le_of_mul_le_mul_right h hx0

/-! ### The rounding gauge -/

section Gauge

/-- The norm rounded up to the next power of `ρ`. -/
private noncomputable def gaugeN (ρ : ℝ) (x : X) : ℝ :=
  if ‖x‖ = 0 then 0 else ρ ^ ⌈Real.logb ρ ‖x‖⌉

private theorem gaugeN_zero (ρ : ℝ) : gaugeN ρ (0 : X) = 0 := by simp [gaugeN]

private theorem gaugeN_of_ne {ρ : ℝ} {x : X} (hx : x ≠ 0) :
    gaugeN ρ x = ρ ^ ⌈Real.logb ρ ‖x‖⌉ := by simp [gaugeN, hx]

private theorem gaugeN_pos {ρ : ℝ} (hρ : 1 < ρ) {x : X} (hx : x ≠ 0) : 0 < gaugeN ρ x := by
  rw [gaugeN_of_ne hx]
  exact zpow_pos (one_pos.trans hρ) _

private theorem gaugeN_nonneg {ρ : ℝ} (hρ : 1 < ρ) (x : X) : 0 ≤ gaugeN ρ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact (gaugeN_zero ρ).ge
  · exact (gaugeN_pos hρ hx).le

private theorem gaugeN_le_zpow_iff {ρ : ℝ} (hρ : 1 < ρ) {x : X} (hx : x ≠ 0) (z : ℤ) :
    gaugeN ρ x ≤ ρ ^ z ↔ ‖x‖ ≤ ρ ^ z := by
  rw [gaugeN_of_ne hx, zpow_le_zpow_iff_right₀ hρ, Int.ceil_le,
    Real.logb_le_iff_le_rpow hρ (norm_pos_iff.2 hx), Real.rpow_intCast]

/-- The gauge dominates the norm: rounding goes up. -/
private theorem norm_le_gaugeN {ρ : ℝ} (hρ : 1 < ρ) (x : X) : ‖x‖ ≤ gaugeN ρ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [gaugeN_zero]
  · have h := (gaugeN_le_zpow_iff hρ hx ⌈Real.logb ρ ‖x‖⌉).1 (gaugeN_of_ne hx).le
    rwa [← gaugeN_of_ne hx] at h

/-- Rounding up to `ρ ^ ℤ` distorts the norm by at most `ρ`. -/
private theorem gaugeN_le_mul {ρ : ℝ} (hρ : 1 < ρ) (x : X) : gaugeN ρ x ≤ ρ * ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [gaugeN_zero]
  · have hρ0 : ρ ≠ 0 := (one_pos.trans hρ).ne'
    set m := ⌈Real.logb ρ ‖x‖⌉ with hm
    have hnot : ¬ ‖x‖ ≤ ρ ^ (m - 1) := fun h ↦ by
      have h' := (gaugeN_le_zpow_iff hρ hx (m - 1)).2 h
      rw [gaugeN_of_ne hx, zpow_le_zpow_iff_right₀ hρ] at h'
      omega
    have hsplit : ρ ^ m = ρ * ρ ^ (m - 1) := by
      rw [mul_comm, ← zpow_add_one₀ hρ0, sub_add_cancel]
    rw [gaugeN_of_ne hx, ← hm, hsplit]
    exact mul_le_mul_of_nonneg_left (not_le.1 hnot).le (one_pos.trans hρ).le

/-- The gauge is homogeneous exactly because the norms of `𝕜` lie in `ρ ^ ℤ`. -/
private theorem gaugeN_smul {ρ : ℝ} (hρ : 1 < ρ)
    (hdisc : ∀ a : 𝕜, a ≠ 0 → ∃ k : ℤ, ‖a‖ = ρ ^ k) (a : 𝕜) (x : X) :
    gaugeN ρ (a • x) = ‖a‖ * gaugeN ρ x := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [gaugeN_zero]
  rcases eq_or_ne x 0 with rfl | hx
  · simp [gaugeN_zero]
  obtain ⟨j, hj⟩ := hdisc a ha
  have hρ0 : 0 < ρ := one_pos.trans hρ
  have hlog : Real.logb ρ ‖a • x‖ = (j : ℝ) + Real.logb ρ ‖x‖ := by
    rw [norm_smul, Real.logb_mul (norm_ne_zero_iff.2 ha) (norm_ne_zero_iff.2 hx), hj,
      ← Real.rpow_intCast, Real.logb_rpow hρ0 hρ.ne']
  rw [gaugeN_of_ne (smul_ne_zero ha hx), gaugeN_of_ne hx, hlog, Int.ceil_intCast_add,
    zpow_add₀ hρ0.ne', hj]

/-- The gauge inherits the ultrametric inequality from the norm, without loss. -/
private theorem gaugeN_add_le_max [IsUltrametricDist X] {ρ : ℝ} (hρ : 1 < ρ) (x y : X) :
    gaugeN ρ (x + y) ≤ max (gaugeN ρ x) (gaugeN ρ y) := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [zero_add]
    exact le_max_right _ _
  rcases eq_or_ne y 0 with rfl | hy
  · rw [add_zero]
    exact le_max_left _ _
  rcases eq_or_ne (x + y) 0 with hxy | hxy
  · rw [hxy, gaugeN_zero]
    exact le_max_of_le_left (gaugeN_nonneg hρ x)
  have hnorm : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := IsUltrametricDist.norm_add_le_max x y
  rcases le_total (gaugeN ρ x) (gaugeN ρ y) with h | h
  · refine le_max_of_le_right ?_
    rw [gaugeN_of_ne hy, gaugeN_le_zpow_iff hρ hxy, ← gaugeN_of_ne hy]
    exact hnorm.trans (max_le ((norm_le_gaugeN hρ x).trans h) (norm_le_gaugeN hρ y))
  · refine le_max_of_le_left ?_
    rw [gaugeN_of_ne hx, gaugeN_le_zpow_iff hρ hxy, ← gaugeN_of_ne hx]
    exact hnorm.trans (max_le (norm_le_gaugeN hρ x) ((norm_le_gaugeN hρ y).trans h))

private theorem gaugeN_neg (ρ : ℝ) (x : X) : gaugeN ρ (-x) = gaugeN ρ x := by
  simp only [gaugeN, norm_neg]

private theorem gaugeN_sub_le_max [IsUltrametricDist X] {ρ : ℝ} (hρ : 1 < ρ) (x y : X) :
    gaugeN ρ (x - y) ≤ max (gaugeN ρ x) (gaugeN ρ y) := by
  have h := gaugeN_add_le_max hρ x (-y)
  rwa [gaugeN_neg, ← sub_eq_add_neg] at h

end Gauge

/-! ### Zorn's lemma on gauge-orthogonal sets -/

section Zorn

variable (𝕜) in
/-- The finite linear combination coded by `l : X →₀ 𝕜`, the vectors serving as their own
index. -/
private noncomputable def comb (l : X →₀ 𝕜) : X := Finsupp.linearCombination 𝕜 (id : X → X) l

private theorem comb_mem_span {S : Set X} {l : X →₀ 𝕜} (hl : (↑l.support : Set X) ⊆ S) :
    comb 𝕜 l ∈ Submodule.span 𝕜 S := by
  rw [comb, Finsupp.linearCombination_apply, Finsupp.sum]
  exact Submodule.sum_mem _ fun x hx ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (hl (Finset.mem_coe.2 hx)))

variable (𝕜) in
/-- A set is gauge-orthogonal when every finite combination of its elements dominates each of
its terms for the gauge, with no constant lost. -/
private def GaugeOrth (ρ : ℝ) (S : Set X) : Prop :=
  ∀ l : X →₀ 𝕜, (↑l.support : Set X) ⊆ S → ∀ x : X, gaugeN ρ (l x • x) ≤ gaugeN ρ (comb 𝕜 l)

private theorem gaugeOrth_empty {ρ : ℝ} (hρ : 1 < ρ) : GaugeOrth 𝕜 ρ (∅ : Set X) := by
  intro l hl x
  have hl0 : l = 0 := by
    rw [← Finsupp.support_eq_empty]
    exact Finset.coe_eq_empty.1 (Set.subset_empty_iff.1 hl)
  rw [hl0, Finsupp.zero_apply, zero_smul, gaugeN_zero]
  exact gaugeN_nonneg hρ _

/-- **The orthogonal step.** A vector whose gauge is minimal on its coset modulo the span can be
added to a gauge-orthogonal set. No constant is lost: this is what discreteness buys. -/
private theorem gaugeOrth_insert [IsUltrametricDist X] {ρ : ℝ} (hρ : 1 < ρ)
    (hdisc : ∀ a : 𝕜, a ≠ 0 → ∃ k : ℤ, ‖a‖ = ρ ^ k) {S : Set X} (hS : GaugeOrth 𝕜 ρ S) {x' : X}
    (hx' : ∀ w ∈ Submodule.span 𝕜 S, gaugeN ρ x' ≤ gaugeN ρ (x' - w)) :
    GaugeOrth 𝕜 ρ (insert x' S) := by
  classical
  intro l hl x
  have hl'S : (↑(l.erase x').support : Set X) ⊆ S := by
    intro y hy
    rw [Finsupp.support_erase, Finset.mem_coe, Finset.mem_erase] at hy
    rcases hl (Finset.mem_coe.2 hy.2) with h | h
    · exact absurd h hy.1
    · exact h
  have hv : comb 𝕜 l = comb 𝕜 (l.erase x') + l x' • x' := by
    conv_lhs => rw [← Finsupp.erase_add_single x' l]
    rw [comb, comb, map_add, Finsupp.linearCombination_single]
    rfl
  have hwmem : comb 𝕜 (l.erase x') ∈ Submodule.span 𝕜 S := comb_mem_span hl'S
  have htop : gaugeN ρ (l x' • x') ≤ gaugeN ρ (comb 𝕜 l) := by
    rcases eq_or_ne (l x') 0 with h0 | h0
    · rw [h0, zero_smul, gaugeN_zero]
      exact gaugeN_nonneg hρ _
    · have hfac : comb 𝕜 l = l x' • (x' - (-(l x')⁻¹) • comb 𝕜 (l.erase x')) := by
        rw [hv, smul_sub, smul_smul, mul_neg, mul_inv_cancel₀ h0, neg_smul, one_smul,
          sub_neg_eq_add, add_comm]
      rw [hfac, gaugeN_smul hρ hdisc, gaugeN_smul hρ hdisc]
      exact mul_le_mul_of_nonneg_left (hx' _ (Submodule.smul_mem _ _ hwmem)) (norm_nonneg _)
  have hwle : gaugeN ρ (comb 𝕜 (l.erase x')) ≤ gaugeN ρ (comb 𝕜 l) := by
    have h1 : comb 𝕜 (l.erase x') = comb 𝕜 l - l x' • x' := by rw [hv]; abel
    rw [h1]
    exact (gaugeN_sub_le_max hρ _ _).trans (max_le le_rfl htop)
  by_cases hx : x = x'
  · rw [hx]
    exact htop
  · have h2 : l x = (l.erase x') x := by rw [Finsupp.erase_ne hx]
    rw [h2]
    exact (hS (l.erase x') hl'S x).trans hwle

/-- **Zorn plus discreteness.** A maximal gauge-orthogonal set has span dense for the gauge: a
point at gauge distance bounded below from the span would have a coset representative of least
gauge, and that representative could be added to the set. -/
private theorem exists_gaugeOrth_dense [IsUltrametricDist X] {ρ : ℝ} (hρ : 1 < ρ)
    (hdisc : ∀ a : 𝕜, a ≠ 0 → ∃ k : ℤ, ‖a‖ = ρ ^ k) :
    ∃ S : Set X, (0 : X) ∉ S ∧ GaugeOrth 𝕜 ρ S ∧
      ∀ x : X, ∀ ε : ℝ, 0 < ε → ∃ w ∈ Submodule.span 𝕜 S, gaugeN ρ (x - w) < ε := by
  classical
  obtain ⟨S, -, hmax⟩ := zorn_subset_nonempty {S : Set X | (0 : X) ∉ S ∧ GaugeOrth 𝕜 ρ S}
    (fun c hc hchain hne ↦ ⟨⋃₀ c, ⟨by
        rintro ⟨s, hs, h0⟩
        exact (hc hs).1 h0, by
        intro l hl x
        obtain ⟨s, hs, hls⟩ := hchain.directedOn.exists_mem_subset_of_finite_of_subset_sUnion hne
          l.support.finite_toSet hl
        exact (hc hs).2 l hls x⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩)
    ∅ ⟨Set.notMem_empty _, gaugeOrth_empty hρ⟩
  have hS := hmax.prop
  refine ⟨S, hS.1, hS.2, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨x, ε, hε, hfar⟩ := hcon
  have hne : ∀ w ∈ Submodule.span 𝕜 S, x - w ≠ 0 := fun w hw h0 ↦ by
    have h := hfar w hw
    rw [h0, gaugeN_zero] at h
    linarith
  obtain ⟨b, hb⟩ : ∃ b : ℤ, ρ ^ b < ε := by
    obtain ⟨n, hn, -⟩ := exists_mem_Ioc_zpow hε hρ
    exact ⟨n, hn⟩
  obtain ⟨k, ⟨w₀, hw₀, hk⟩, hleast⟩ := Int.exists_least_of_bdd
    (P := fun k ↦ ∃ w ∈ Submodule.span 𝕜 S, gaugeN ρ (x - w) = ρ ^ k)
    ⟨b, fun z ⟨w, hw, hz⟩ ↦
      ((zpow_lt_zpow_iff_right₀ hρ).1 (hb.trans_le (hz ▸ hfar w hw))).le⟩
    ⟨_, 0, Submodule.zero_mem _, gaugeN_of_ne (ρ := ρ) (hne 0 (Submodule.zero_mem _))⟩
  have hx'ne : x - w₀ ≠ 0 := hne w₀ hw₀
  have key : ∀ w ∈ Submodule.span 𝕜 S, gaugeN ρ (x - w₀) ≤ gaugeN ρ (x - w₀ - w) := by
    intro w hw
    have hmem : w₀ + w ∈ Submodule.span 𝕜 S := Submodule.add_mem _ hw₀ hw
    have hj : gaugeN ρ (x - (w₀ + w)) = ρ ^ ⌈Real.logb ρ ‖x - (w₀ + w)‖⌉ :=
      gaugeN_of_ne (hne _ hmem)
    have hkj : k ≤ ⌈Real.logb ρ ‖x - (w₀ + w)‖⌉ := hleast _ ⟨w₀ + w, hmem, hj⟩
    rw [sub_sub, hk, hj]
    exact zpow_le_zpow_right₀ hρ.le hkj
  have hins : insert (x - w₀) S ∈ {S : Set X | (0 : X) ∉ S ∧ GaugeOrth 𝕜 ρ S} := by
    refine ⟨fun h0 ↦ ?_, gaugeOrth_insert hρ hdisc hS.2 key⟩
    rcases h0 with h0 | h0
    · exact hx'ne h0.symm
    · exact hS.1 h0
  have hsub : insert (x - w₀) S ⊆ S := hmax.le_of_ge hins (Set.subset_insert _ _)
  have hxS : x - w₀ ∈ Submodule.span 𝕜 S := Submodule.subset_span (hsub (Set.mem_insert _ _))
  have hzero := key (x - w₀) hxS
  rw [sub_self, gaugeN_zero] at hzero
  exact absurd (gaugeN_pos hρ hx'ne) (not_lt.2 hzero)

end Zorn

/-! ### Serre's theorem -/

/-- Over a field whose nonzero norms lie in `ρ ^ ℤ`, an ultrametric normed space of any size has
a `ρ⁻¹`-orthogonal subset with dense span, indexed by itself. -/
theorem exists_tOrthogonal_set_of_norm_mem_zpow [IsUltrametricDist X] {ρ : ℝ} (hρ : 1 < ρ)
    (hdisc : ∀ a : 𝕜, a ≠ 0 → ∃ k : ℤ, ‖a‖ = ρ ^ k) :
    ∃ S : Set X, (0 : X) ∉ S ∧ TOrthogonal 𝕜 ρ⁻¹ (fun i : S ↦ (i : X)) ∧
      Dense (Submodule.span 𝕜 S : Set X) := by
  classical
  obtain ⟨S, h0, hNO, hdense⟩ := exists_gaugeOrth_dense (𝕜 := 𝕜) (X := X) hρ hdisc
  have hρ0 : (0 : ℝ) < ρ := one_pos.trans hρ
  refine ⟨S, h0, ?_, ?_⟩
  · intro l i
    have hL : (↑(l.mapDomain Subtype.val).support : Set X) ⊆ S := by
      intro y hy
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support (Finset.mem_coe.1 hy))
      exact j.2
    have hcomb : comb 𝕜 (l.mapDomain Subtype.val)
        = Finsupp.linearCombination 𝕜 (fun i : S ↦ (i : X)) l := by
      rw [comb, Finsupp.linearCombination_mapDomain]
      rfl
    have key := hNO (l.mapDomain Subtype.val) hL (i : X)
    rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective, hcomb] at key
    calc ρ⁻¹ * (‖l i‖ * ‖(i : X)‖) = ρ⁻¹ * ‖l i • (i : X)‖ := by rw [norm_smul]
      _ ≤ ρ⁻¹ * gaugeN ρ (l i • (i : X)) := by gcongr; exact norm_le_gaugeN hρ _
      _ ≤ ρ⁻¹ * gaugeN ρ (Finsupp.linearCombination 𝕜 (fun i : S ↦ (i : X)) l) := by gcongr
      _ ≤ ρ⁻¹ * (ρ * ‖Finsupp.linearCombination 𝕜 (fun i : S ↦ (i : X)) l‖) := by
          gcongr
          exact gaugeN_le_mul hρ _
      _ = ‖Finsupp.linearCombination 𝕜 (fun i : S ↦ (i : X)) l‖ := by field_simp
  · intro x
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨w, hw, hlt⟩ := hdense x ε hε
    exact ⟨w, hw, by rw [dist_eq_norm]; exact (norm_le_gaugeN hρ _).trans_lt hlt⟩

/-- **Serre's theorem.** Over a complete field whose nonzero norms lie in `ρ ^ ℤ`, `1 < ρ`,
every ultrametric normed space has an unconditional Schauder basis, indexed by a subset of the
space itself, whose coordinates obey `‖b.coord i y‖ * ‖b i‖ ≤ ρ * ‖y‖`. No countability, no
completeness of `X`, no hypothesis on the characteristic. -/
theorem exists_unconditionalSchauderBasis_of_norm_mem_zpow [CompleteSpace 𝕜]
    [IsUltrametricDist X] {ρ : ℝ} (hρ : 1 < ρ)
    (hdisc : ∀ a : 𝕜, a ≠ 0 → ∃ k : ℤ, ‖a‖ = ρ ^ k) :
    ∃ (S : Set X) (b : UnconditionalSchauderBasis S 𝕜 X),
      TOrthogonal 𝕜 ρ⁻¹ b ∧ ∀ (i : S) (y : X), ‖b.coord i y‖ * ‖b i‖ ≤ ρ * ‖y‖ := by
  obtain ⟨S, h0, hT, hd⟩ := exists_tOrthogonal_set_of_norm_mem_zpow (X := X) hρ hdisc
  have hρ0 : (0 : ℝ) < ρ := one_pos.trans hρ
  have ht : (0 : ℝ) < ρ⁻¹ := inv_pos.2 hρ0
  have ht1 : ρ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hρ.le
  have he : ∀ i : S, (i : X) ≠ 0 := fun i hi ↦ h0 (hi ▸ i.2)
  have hd' : Dense (Submodule.span 𝕜 (Set.range fun i : S ↦ (i : X)) : Set X) := by
    rwa [Subtype.range_coe]
  refine ⟨S, hT.toUnconditionalSchauderBasis ht ht1 he hd', hT, fun i y ↦ ?_⟩
  simpa [inv_inv] using
    hT.norm_coord_toUnconditionalSchauderBasis_mul_norm_le ht ht1 he hd' i y

/-- The constant of Serre's theorem can be pushed to any `C > 1`: the norms lie in `ρ ^ ℤ` as
soon as they lie in `(ρ ^ (1 / m)) ^ ℤ`, and `ρ ^ (1 / m) ≤ C` for `m` large. -/
theorem exists_unconditionalSchauderBasis_of_norm_mem_zpow_of_one_lt [CompleteSpace 𝕜]
    [IsUltrametricDist X] {ρ C : ℝ} (hρ : 1 < ρ) (hC : 1 < C)
    (hdisc : ∀ a : 𝕜, a ≠ 0 → ∃ k : ℤ, ‖a‖ = ρ ^ k) :
    ∃ (S : Set X) (b : UnconditionalSchauderBasis S 𝕜 X),
      ∀ (i : S) (y : X), ‖b.coord i y‖ * ‖b i‖ ≤ C * ‖y‖ := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ρ < C ^ m := pow_unbounded_of_one_lt ρ hC
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp only [pow_zero] at hm
    linarith
  have hρ0 : (0 : ℝ) < ρ := one_pos.trans hρ
  set σ : ℝ := ρ ^ ((m : ℝ)⁻¹) with hσ
  have hσm : σ ^ m = ρ := Real.rpow_inv_natCast_pow hρ0.le hm0
  have hσ0 : (0 : ℝ) < σ := Real.rpow_pos_of_pos hρ0 _
  have hσ1 : 1 < σ := by
    rw [hσ]
    exact Real.one_lt_rpow_iff_of_pos hρ0 |>.2 (Or.inl ⟨hρ, by positivity⟩)
  have hσC : σ < C := lt_of_pow_lt_pow_left₀ m (by linarith) (by rw [hσm]; exact hm)
  have hdisc' : ∀ a : 𝕜, a ≠ 0 → ∃ k : ℤ, ‖a‖ = σ ^ k := by
    intro a ha
    obtain ⟨k, hk⟩ := hdisc a ha
    refine ⟨m * k, ?_⟩
    rw [zpow_mul, zpow_natCast, hσm, hk]
  obtain ⟨S, b, -, hb⟩ :=
    exists_unconditionalSchauderBasis_of_norm_mem_zpow (X := X) hσ1 hdisc'
  exact ⟨S, b, fun i y ↦ (hb i y).trans (mul_le_mul_of_nonneg_right hσC.le (norm_nonneg y))⟩

/-! ### Sharpness -/

/-- No Schauder basis obeys the coordinate bound with a constant below `1`: the bound at the
basis vector `b i` itself reads `‖b i‖ ≤ C * ‖b i‖`. -/
theorem one_le_of_norm_coord_mul_norm_le {β : Type*} {L : SummationFilter β}
    (b : GeneralSchauderBasis β 𝕜 X L) (i : β) {C : ℝ}
    (h : ∀ y : X, ‖b.coord i y‖ * ‖b i‖ ≤ C * ‖y‖) : 1 ≤ C := by
  have hne : b i ≠ 0 := fun h0 ↦ by
    have h1 : (1 : 𝕜) = 0 := by rw [← b.coord_apply_self i, h0, map_zero]
    exact one_ne_zero h1
  have hpos : 0 < ‖b i‖ := norm_pos_iff.2 hne
  have h1 := h (b i)
  rw [b.coord_apply_self i, norm_one, one_mul] at h1
  exact le_of_mul_le_mul_right (by linarith) hpos
