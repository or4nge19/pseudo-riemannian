/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import tests.Counterexamples.BranchingLine
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.Ladder

/-!
# Compact emeralds on a non-Hausdorff manifold

On the branching line take positive velocities on the common stem and at its two tips,
with empty cones beyond them. A nontrivial causal journey ends at or before a tip.
A compact emerald consists of a compact interval on the stem when present, possibly
another tip, and compact intersections on the two closed outgoing rays.
-/

@[expose] public section

open Set Manifold Manifold.ConeStructure MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace Counterexample.BranchingLine

local notation "𝓛" => 𝓘(ℝ)

/-- Positive velocities up to and including both origins. -/
def stem : ConeStructure 𝓛 X where
  cone p := {
    carrier := {v | c p ≤ 0 ∧ 0 < mvfderiv 𝓛 c p v}
    smul_mem' := fun a ha v hv ↦ by
      refine ⟨hv.1, ?_⟩
      rw [map_smul, smul_eq_mul]
      exact mul_pos ha hv.2
    add_mem' := fun u hu v hv ↦ by
      refine ⟨hu.1, ?_⟩
      rw [map_add]
      exact add_pos hu.2 hv.2 }
  blunt p h := by
    have hh : 0 < mvfderiv 𝓛 c p 0 := h.2
    exact hh.ne' (map_zero _)

/-- A point on the negative stem is determined by its coordinate. -/
theorem eq_left_of_neg {p : X} (hp : c p < 0) : p = X.left (c p) := by
  cases p with
  | left => rfl
  | right t => exact (not_lt.mpr t.2 hp).elim

/-- Each chart supplies a global smooth section of the coordinate through its centre. -/
theorem branch (p : X) : ∃ f : ℝ → X, ContMDiff 𝓛 𝓛 1 f ∧ c ∘ f = id ∧ f (c p) = p := by
  refine ⟨(extChartAt 𝓛 p).symm, ?_, funext (c_extChartAt_symm p), ?_⟩
  · have ht : (extChartAt 𝓛 p).target = univ := by
      rw [extChartAt_target, ModelWithCorners.range_eq_univ]
      cases p <;> simp only [inter_univ] <;> rfl
    exact contMDiffOn_univ.mp (ht ▸ contMDiffOn_extChartAt_symm (I := 𝓛) p)
  · rw [← coe_extChartAt p]
    exact (extChartAt 𝓛 p).left_inv (mem_extChartAt_source p)

/-- The causal relation off the diagonal is exactly increasing coordinate before the split. -/
theorem stem_causalPrec_iff {p r : X} :
    stem.CausalPrec p r ↔ c p < c r ∧ c r ≤ 0 := by
  have hc : ContMDiff 𝓛 𝓛 1 c := contMDiff_c.of_le (by simp)
  constructor
  · intro h
    refine ⟨h.lt_of_mvfderiv_pos (C := stem) hc (ContinuousLinearMap.id ℝ ℝ)
      (fun _ _ hv ↦ hv.2), ?_⟩
    obtain ⟨γ, hγ, rfl, rfl⟩ := h
    have hcont := continuous_c.comp_continuousOn hγ.continuousOn
    have he : (fun t ↦ min (c (γ t)) 0) =ᵐ[volume.restrict (Icc 0 1)] c ∘ γ := by
      filter_upwards [hγ.ae_mem_cone] with t ht
      exact min_eq_left ht.2.1
    exact min_eq_left_iff.mp (Measure.eqOn_Icc_of_ae_eq volume zero_ne_one he
      (continuous_inf.comp_continuousOn (hcont.prodMk continuousOn_const)) hcont
      (right_mem_Icc.mpr zero_le_one))
  · rintro ⟨hlt, hr⟩
    obtain ⟨f, hf, he, hfr⟩ := branch r
    have hcf (x : ℝ) : c (f x) = x := congrFun he x
    have hfp : f (c p) = p :=
      (eq_left_of_neg (by rw [hcf]; exact hlt.trans_le hr : c (f (c p)) < 0)).trans
        ((congrArg X.left (hcf _)).trans (eq_left_of_neg (hlt.trans_le hr)).symm)
    suffices stem.CausalPrec (f (c p)) (f (c r)) by rwa [hfp, hfr] at this
    refine causalPrec_of_contMDiff hlt hf fun t ht ↦ ⟨(hcf t).le.trans (ht.2.trans hr), ?_⟩
    have hd := velocity_comp_left (hc.mdifferentiableAt one_ne_zero)
      (hf.mdifferentiableAt one_ne_zero (x := t))
    rw [he] at hd
    suffices 0 < mvfderiv 𝓛 c (f t) (velocity 𝓛 f t).2 from this
    have hd' : mvfderiv 𝓛 c (f t) (velocity 𝓛 f t).2 = 1 := by
      refine hd.symm.trans ?_
      simp [velocity, mfderiv_id]
      rfl
    rw [hd']
    exact zero_lt_one

/-- This cone structure is causal but its causal order is not closed. -/
theorem stem_not_isClosed : ¬ IsClosed {z : X × X | stem.CausalLE z.1 z.2} := by
  intro h
  have ha : stem.IsCausal := fun p hp ↦ (lt_irrefl (c p)) (stem_causalPrec_iff.mp hp).1
  exact not_t2Space (stem.isCausallySimple_iff.mpr ⟨ha, h⟩).t2Space

/-- Description of the reflexive relation on the nonpositive stem. -/
theorem stem_le_of_neg {p r : X} (hp : c p < 0) (h : c p ≤ c r) (hr : c r ≤ 0) :
    stem.CausalLE p r := by
  rcases h.eq_or_lt with he | hl
  · have heq : p = r := (eq_left_of_neg hp).trans
      ((congrArg X.left he).trans (eq_left_of_neg (he ▸ hp)).symm)
    exact stem.causalLE_iff.mpr (.inl heq)
  exact (stem_causalPrec_iff.mpr ⟨hl, hr⟩).causalLE

/-- Coordinate is nondecreasing along the reflexive relation. -/
theorem stem_le {p r : X} (h : stem.CausalLE p r) : c p ≤ c r := by
  rcases stem.causalLE_iff.mp h with rfl | h
  · exact le_rfl
  exact (stem_causalPrec_iff.mp h).1.le

variable {A B : Set X}

/-- On either closed outgoing ray, compact intersections are compact because the coordinate
is injective there. -/
theorem compact_ray (hA : IsCompact A) (hB : IsCompact B) {R : Set X} (hR : IsClosed R)
    (hi : InjOn c R) : IsCompact (A ∩ B ∩ R) := by
  have he : A ∩ B ∩ R = A ∩ R ∩ c ⁻¹' (c '' (B ∩ R)) := by
    ext x
    constructor
    · rintro ⟨⟨ha, hb⟩, hr⟩
      exact ⟨⟨ha, hr⟩, x, ⟨hb, hr⟩, rfl⟩
    · rintro ⟨⟨ha, hr⟩, y, ⟨hb, hy⟩, h⟩
      exact ⟨⟨ha, hi hy hr h ▸ hb⟩, hr⟩
  rw [he]
  exact (hA.inter_right hR).inter_right
    (((hB.inter_right hR).image continuous_c).isClosed.preimage continuous_c)

/-- The contributions of the two outgoing rays are compact. -/
theorem compact_nonneg (hA : IsCompact A) (hB : IsCompact B) :
    IsCompact (A ∩ B ∩ {x | 0 ≤ c x}) := by
  have hl : ∀ x ∈ S₂ᶜ, x = X.left (c x) := by
    rintro (t | t) ht
    · rfl
    exact (ht (Or.inr (mem_range_self t))).elim
  have hr : ∀ x ∈ (range X.left)ᶜ, x = q (.inr (c x)) := by
    rintro (t | t) ht
    · exact (ht (mem_range_self t)).elim
    exact (q_inr_of_nonneg t.2).symm
  have he : {x | 0 ≤ c x} = S₂ᶜ ∪ (range X.left)ᶜ := by
    ext x
    cases x with
    | left t => simp [S₂]
    | right t => simp; exact t.2
  rw [he, inter_union_distrib_left]
  refine (compact_ray hA hB isOpen_S₂.isClosed_compl ?_).union
    (compact_ray hA hB isOpen_range_left.isClosed_compl ?_)
  · intro x hx y hy h
    exact (hl x hx).trans ((congrArg X.left h).trans (hl y hy).symm)
  · intro x hx y hy h
    exact (hr x hx).trans ((congrArg (fun u ↦ q (.inr u)) h).trans (hr y hy).symm)

/-- If an emerald meets the negative stem, a single compact interval inside the emerald
covers all its negative points. -/
theorem compact_stem (hA : IsCompact A) (hB : IsCompact B) :
    ∃ K ⊆ stem.causalFuture A ∩ stem.causalPast B, IsCompact K ∧
      ∀ x ∈ stem.causalFuture A ∩ stem.causalPast B, c x < 0 → x ∈ K := by
  let E := stem.causalFuture A ∩ stem.causalPast B
  by_cases hn : ∃ x ∈ E, c x < 0
  swap
  · exact ⟨∅, empty_subset _, isCompact_empty, fun x hx h ↦ (hn ⟨x, hx, h⟩).elim⟩
  obtain ⟨x, ⟨⟨a, ha, hax⟩, b, hb, hxb⟩, hx⟩ := hn
  have bound {u v : X} (hu : c u < 0) (h : stem.CausalLE u v) : c v ≤ 0 := by
    rcases stem.causalLE_iff.mp h with rfl | h
    · exact hu.le
    exact (stem_causalPrec_iff.mp h).2
  obtain ⟨p, hp, hmin⟩ := hA.exists_isMinOn ⟨a, ha⟩ continuous_c.continuousOn
  obtain ⟨r, ⟨hr, hr0⟩, hmax⟩ :=
    (hB.inter_right (isClosed_le continuous_c (continuous_const (y := (0 : ℝ))))).exists_isMaxOn
      ⟨b, hb, bound hx hxb⟩ continuous_c.continuousOn
  have hp0 : c p < 0 := ((hmin ha).trans (stem_le hax)).trans_lt hx
  obtain ⟨f, hf, he, hfr⟩ := branch r
  have hcf (t : ℝ) : c (f t) = t := congrFun he t
  refine ⟨f '' Icc (c p) (c r), ?_, isCompact_Icc.image hf.continuous, ?_⟩
  · rintro _ ⟨t, ⟨ht, ht'⟩, rfl⟩
    have hu := ht'.trans (hr0 : c r ≤ 0)
    refine ⟨⟨p, hp, stem_le_of_neg hp0 (ht.trans_eq (hcf t).symm) ((hcf t).le.trans hu)⟩,
      r, hr, ?_⟩
    rcases ht'.eq_or_lt with rfl | h
    · exact stem.causalLE_iff.mpr (.inl hfr)
    exact (stem_causalPrec_iff.mpr ⟨(hcf t).trans_lt h, hr0⟩).causalLE
  · rintro y ⟨⟨u, hu, huy⟩, v, hv, hyv⟩ hy
    refine ⟨c y, ⟨(hmin hu).trans (stem_le huy), (stem_le hyv).trans
      (hmax ⟨hv, bound hy hyv⟩)⟩, ?_⟩
    exact (eq_left_of_neg ((hcf _).trans_lt hy)).trans
      ((congrArg X.left (hcf _)).trans (eq_left_of_neg hy).symm)

/-- The Hausdorff hypothesis of `isClosed_causalLE_of_isCompact` cannot be removed.
All compact pairs give compact emeralds, whereas `stem_not_isClosed` refutes closedness. -/
theorem compact_emerald (hA : IsCompact A) (hB : IsCompact B) :
    IsCompact (stem.causalFuture A ∩ stem.causalPast B) := by
  let E := stem.causalFuture A ∩ stem.causalPast B
  obtain ⟨K, hK, hc, hneg⟩ := compact_stem hA hB
  have hf : {x | c x = 0}.Finite := by
    refine (finite_singleton (X.right ⟨0, le_rfl⟩) |>.insert (X.left 0)).subset ?_
    rintro (t | t) ht
    · exact Or.inl (congrArg X.left ht)
    exact Or.inr (congrArg X.right (Subtype.ext ht))
  have he : E = K ∪ (A ∩ B ∩ {x | 0 ≤ c x}) ∪ (E ∩ {x | c x = 0}) := by
    ext x
    constructor
    · intro hx
      rcases lt_trichotomy (c x) 0 with h | h | h
      · exact Or.inl (Or.inl (hneg x hx h))
      · exact Or.inr ⟨hx, h⟩
      obtain ⟨⟨p, hp, hpx⟩, r, hr, hxr⟩ := hx
      rcases stem.causalLE_iff.mp hpx with rfl | hpx
      · rcases stem.causalLE_iff.mp hxr with rfl | hxr
        · exact Or.inl (Or.inr ⟨⟨hp, hr⟩, h.le⟩)
        exact (h.not_ge ((stem_le hxr.causalLE).trans (stem_causalPrec_iff.mp hxr).2)).elim
      exact (h.not_ge (stem_causalPrec_iff.mp hpx).2).elim
    · rintro ((hk | ⟨⟨ha, hb⟩, _⟩) | ⟨hx, _⟩)
      · exact hK hk
      · exact ⟨⟨x, ha, stem.causalLE_refl _⟩, x, hb, stem.causalLE_refl _⟩
      exact hx
  suffices IsCompact E from this
  rw [he]
  exact (hc.union (compact_nonneg hA hB)).union (hf.inter_of_right E).isCompact

end Counterexample.BranchingLine
