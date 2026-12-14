/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.Projection
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# An affine vector field on finitely supported sequences

Equip `c₀₀` with the norm inherited from `ℓ∞`. The field `e₀ + shift x` has no integral
curve through zero on a nontrivial interval. Indeed, any vanishing coordinate at a
second time gives a zero of the preceding coordinate strictly between the two times,
by Rolle's theorem. Eventually this would force the constant derivative one to vanish.

## Main statements

* `domain_zero` computes the maximal domain.
* `incomplete_flow` isolates completeness in both endpoint theorems.
-/

@[expose] public noncomputable section

open Set Filter Manifold Manifold.ConeStructure
open scoped Manifold Topology

namespace Counterexample.IncompleteFlow

/-- Finitely supported sequences as a subspace of the bounded sequences. -/
def c₀₀ : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ⊤) where
  carrier := {x | ∀ᶠ i in atTop, x i = 0}
  zero_mem' := Eventually.of_forall fun _ ↦ rfl
  add_mem' := fun {x y} hx hy ↦ (hx.and hy).mono fun i hi ↦ by
    exact (congrArg₂ (· + ·) hi.1 hi.2).trans (zero_add _)
  smul_mem' := fun c _ hx ↦ hx.mono fun i hi ↦ by
    exact (congrArg (c • ·) hi).trans (smul_zero _)

/-- The right shift, inserting a zero at the head. -/
def shift : c₀₀ →L[ℝ] c₀₀ := by
  let f (x : c₀₀) (i : ℕ) : ℝ := Nat.casesOn i 0 (fun j ↦ x.val j)
  have hb (x : c₀₀) (i : ℕ) : ‖f x i‖ ≤ ‖x‖ := by
    cases i with
    | zero => simp [f]
    | succ i => exact lp.norm_apply_le_norm ENNReal.top_ne_zero x.val i
  have hf (x : c₀₀) : Memℓp (f x) ⊤ := memℓp_infty ⟨‖x‖, by
    rintro _ ⟨i, rfl⟩
    exact hb x i⟩
  have ht (x : c₀₀) : ∀ᶠ i in atTop, f x i = 0 := by
    obtain ⟨n, hn⟩ := eventually_atTop.1 (x.2 : ∀ᶠ i in atTop, x.val i = 0)
    filter_upwards [eventually_ge_atTop (n + 1)] with i hi
    cases i with
    | zero => rfl
    | succ i => exact hn i (Nat.le_of_succ_le_succ hi)
  let L : c₀₀ →ₗ[ℝ] c₀₀ := {
    toFun := fun x ↦ ⟨⟨f x, hf x⟩, ht x⟩
    map_add' := fun x y ↦ by
      apply Subtype.ext
      apply lp.ext
      funext i
      cases i with
      | zero => exact (zero_add (0 : ℝ)).symm
      | succ => rfl
    map_smul' := fun c x ↦ by
      apply Subtype.ext
      apply lp.ext
      funext i
      cases i with
      | zero => exact (smul_zero c : c • (0 : ℝ) = 0).symm
      | succ => rfl }
  exact L.mkContinuous 1 fun x ↦ by
    rw [one_mul]
    exact lp.norm_le_of_forall_le (f := (L x).val) (norm_nonneg _) (hb x)

/-- The sequence with first coordinate one and all remaining coordinates zero. -/
def head : c₀₀ := ⟨lp.single ⊤ 0 1, (eventually_gt_atTop 0).mono fun _ hi ↦
  lp.single_apply_ne _ _ _ hi.ne'⟩

/-- The nonvanishing affine field `e₀ + shift x`. -/
def field (x : c₀₀) : TangentSpace 𝓘(ℝ, c₀₀) x := head + shift x

/-- Evaluation of one coordinate on the subspace. -/
def coord (i : ℕ) : c₀₀ →L[ℝ] ℝ :=
  (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) ⊤ i).comp c₀₀.subtypeL

/-- The zeroth component of the field never vanishes. -/
theorem coord_zero (x : c₀₀) : coord 0 (head + shift x) = 1 := by
  rw [map_add]
  have h : coord 0 head = 1 :=
    lp.single_apply_self (E := fun _ : ℕ ↦ ℝ) ⊤ 0 1
  rw [h]
  exact add_zero _

/-- All other components of the field read the preceding coordinate. -/
theorem coord_succ (x : c₀₀) (i : ℕ) : coord (i + 1) (head + shift x) = coord i x := by
  rw [map_add]
  have h : coord (i + 1) head = 0 :=
    lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) ⊤ 0 1 (Nat.succ_ne_zero i)
  rw [h, zero_add]
  rfl

/-- Rolle's theorem on the interval between zero and a second time, in either order. -/
theorem between {s : Set ℝ} (hs : IsPreconnected s) (h₀ : 0 ∈ s)
    {t : ℝ} (ht : t ∈ s) (hne : t ≠ 0) {f g : ℝ → ℝ}
    (hd : ∀ r ∈ s, HasDerivWithinAt f (g r) s r) (he : f t = f 0) :
    ∃ r ∈ s, r ≠ 0 ∧ g r = 0 := by
  have h {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) (hab : a < b) (heq : f a = f b) :
      ∃ r ∈ Ioo a b, g r = 0 := by
    have hi := (isPreconnected_iff_ordConnected.mp hs).out ha hb
    refine exists_hasDerivAt_eq_zero hab
      (fun r hr ↦ ((hd r (hi hr)).mono hi).continuousWithinAt) heq fun r hr ↦ ?_
    exact (hd r (hi (Ioo_subset_Icc_self hr))).hasDerivAt
      (mem_of_superset (Icc_mem_nhds hr.1 hr.2) hi)
  rcases hne.lt_or_gt with hlt | hgt
  · obtain ⟨r, hr, hg⟩ := h ht h₀ hlt he
    exact ⟨r, (isPreconnected_iff_ordConnected.mp hs).out ht h₀ (Ioo_subset_Icc_self hr),
      hr.2.ne, hg⟩
  · obtain ⟨r, hr, hg⟩ := h h₀ ht hgt he.symm
    exact ⟨r, (isPreconnected_iff_ordConnected.mp hs).out h₀ ht (Ioo_subset_Icc_self hr),
      hr.1.ne', hg⟩

/-- Every coordinate of a solution starting at zero is nonzero at every other time. -/
theorem coord_ne_zero {γ : ℝ → c₀₀} {s : Set ℝ} (hs : IsPreconnected s) (h₀ : 0 ∈ s)
    (he : γ 0 = 0) (hγ : IsMIntegralCurveOn γ field s) (i : ℕ) :
    ∀ t ∈ s, t ≠ 0 → coord i (γ t) ≠ 0 := by
  have hd (j : ℕ) (r : ℝ) (hr : r ∈ s) :
      HasDerivWithinAt (coord j ∘ γ) (coord j (head + shift (γ r))) s r := by
    have h : HasDerivWithinAt γ (head + shift (γ r)) s r :=
      hasDerivWithinAt_iff_hasFDerivWithinAt.mpr
        (hasMFDerivWithinAt_iff_hasFDerivWithinAt.mp (hγ r hr))
    exact (coord j).hasFDerivAt.comp_hasDerivWithinAt r h
  induction i with
  | zero =>
    intro t ht hn hz
    obtain ⟨r, _, _, hr⟩ := between hs h₀ ht hn (hd 0) (by simp [hz, he])
    exact one_ne_zero ((coord_zero _).symm.trans hr)
  | succ i ih =>
    intro t ht hn hz
    obtain ⟨r, hr, hr', hz'⟩ := between hs h₀ ht hn (hd (i + 1)) (by simp [hz, he])
    exact ih r hr hr' ((coord_succ _ i).symm.trans hz')

/-- The maximal domain at zero is a singleton. -/
theorem domain_zero : maximalIntegralCurveDomain field 0 = {0} := by
  refine eq_singleton_iff_unique_mem.mpr ⟨zero_mem_maximalIntegralCurveDomain _ _, ?_⟩
  rintro t ⟨γ, s, hs, h₀, ht, he, hγ⟩
  by_contra ht'
  obtain ⟨i, hi⟩ := ((γ t).2 : ∀ᶠ i in atTop, (γ t).val i = 0).exists
  exact coord_ne_zero hs h₀ he hγ i t ht ht' hi

/-- Completeness in the two inextendibility lemmas is necessary. A smooth nonvanishing
field on a boundaryless normed space has a maximal curve with both endpoints. -/
theorem incomplete_flow :
    ContMDiff 𝓘(ℝ, c₀₀) 𝓘(ℝ, c₀₀).tangent 1 (T% field) ∧ IsTangentToBoundary field ∧
    (∀ x, field x ≠ 0) ∧ ¬ IsFutureInextendibleOn (maximalIntegralCurve field 0)
      (maximalIntegralCurveDomain field 0) ∧ ¬ IsPastInextendibleOn (maximalIntegralCurve field 0)
      (maximalIntegralCurveDomain field 0) ∧ ¬ CompleteSpace c₀₀ := by
  have hdiff : ContDiff ℝ 1 (fun x : c₀₀ ↦ head + shift x) := contDiff_const.add shift.contDiff
  have hv : ContMDiff 𝓘(ℝ, c₀₀) 𝓘(ℝ, c₀₀).tangent 1 (T% field) := fun x ↦
    (Bundle.contMDiffAt_section_iff (E := (TangentSpace 𝓘(ℝ, c₀₀) : c₀₀ → Type))
      (s := field) x).2 (by simpa [field] using hdiff.contMDiff x)
  have hb := isTangentToBoundary_of_boundaryless field
  have hn (x : c₀₀) : field x ≠ 0 := fun h ↦ one_ne_zero
    ((coord_zero x).symm.trans ((congrArg (coord 0) h).trans (map_zero _)))
  have hf : ¬ IsFutureInextendibleOn (maximalIntegralCurve field 0)
      (maximalIntegralCurveDomain field 0) :=
    not_isFutureInextendibleIn_of_isGreatest (b := 0) (by rw [domain_zero]; exact
      isGreatest_singleton) (mem_univ _)
  exact ⟨hv, hb, hn, hf, not_isPastInextendibleIn_of_isLeast
    (a := 0) (by rw [domain_zero]; exact isLeast_singleton) (mem_univ _), fun _ ↦
      hf (isFutureInextendibleOn_maximalIntegralCurve hv hb hn 0)⟩

end Counterexample.IncompleteFlow
