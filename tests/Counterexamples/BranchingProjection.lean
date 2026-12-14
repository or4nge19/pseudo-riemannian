/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import tests.Counterexamples.BranchingFlow
public import tests.Counterexamples.BranchingEmerald
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.Projection

/-!
# Projection can fail on the branching line

With positive velocities the two origins together are Cauchy. No continuous retraction
can separate them. Although the global integral curves are nonunique, every possible
choice in the definition of the maximal curve has the same unbounded time coordinate.

## Main statements

* `no_projection` isolates Hausdorffness in the projection theorem.
* `inextendible` proves that this model cannot refute either endpoint conclusion.
-/

@[expose] public noncomputable section

open Set Filter Manifold Manifold.ConeStructure
open scoped Manifold ContDiff Topology

namespace Counterexample.BranchingFlow

open Counterexample.BranchingLine

/-- Positive velocities in the common coordinate of the two branches. -/
def future : ConeStructure 𝓘(ℝ) X where
  cone p := {
    carrier := {u | 0 < mvfderiv 𝓘(ℝ) c p u}
    smul_mem' := fun a ha u hu ↦ by
      rw [mem_ofPred_eq, map_smul, smul_eq_mul]
      exact mul_pos ha hu
    add_mem' := fun u hu w hw ↦ by
      rw [mem_ofPred_eq, map_add]
      exact add_pos hu hw }
  blunt p h := by
    have hh : 0 < mvfderiv 𝓘(ℝ) c p 0 := h
    exact hh.ne' (map_zero (mvfderiv 𝓘(ℝ) c p))

/-- Both branch points together. -/
def origins : Set X := {x | c x = 0}

/-- The coordinate field is timelike, even at the split. -/
theorem timelike_v (x : X) : v x ∈ future.timelike.cone x := by
  have hc : Continuous (fun z : TangentBundle 𝓘(ℝ) X ↦ mvfderiv 𝓘(ℝ) c z.1 z.2) :=
    (continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).continuous).comp
      (contMDiff_c.continuous_tangentMap (by simp))
  have ho : IsOpen future.totalSet := isOpen_lt (continuous_const (y := (0 : ℝ))) hc
  rw [mem_timelike_cone, ho.interior_eq]
  suffices 0 < mvfderiv 𝓘(ℝ) c x (v x) from this
  rw [← coe_extChartAt x, mvfderiv, mfderiv_extChartAt_self]
  exact zero_lt_one

/-- No point with nonnegative coordinate belongs to both charts. -/
theorem disjoint_charts {x : X} (hx : 0 ≤ c x) (h : x ∈ range X.left) (h' : x ∈ S₂) :
    False := by
  obtain ⟨t, rfl⟩ := h
  rcases h' with ⟨u, hu, he⟩ | ⟨u, he⟩
  · cases he
    exact (not_lt.mpr hx) hu
  · cases he

/-- A preconnected subset of the two nonnegative rays lifts to a single copy of the line. -/
theorem lift_nonneg {A : Set X} (ha : IsPreconnected A) (hn : ∀ x ∈ A, 0 ≤ c x) :
    ∃ f : ℝ → X, Continuous f ∧ ∀ x ∈ A, f (c x) = x := by
  have hcov : A ⊆ range X.left ∪ S₂ := by
    rintro (t | t) _
    · exact Or.inl (mem_range_self t)
    · exact Or.inr (Or.inr (mem_range_self t))
  by_cases h : A ⊆ range X.left
  · exact ⟨X.left, continuous_left, fun x hx ↦ chart₁.left_inv (h hx)⟩
  refine ⟨_, continuous_q_inr, fun x hx ↦ chart₂.left_inv ?_⟩
  by_contra hn'
  obtain ⟨y, hy, hy'⟩ := not_subset.mp h
  obtain ⟨z, hz, hl, hr⟩ := ha _ _ isOpen_range_left isOpen_S₂ hcov
    ⟨x, hx, (hcov hx).resolve_right hn'⟩ ⟨y, hy, (hcov hy).resolve_left hy'⟩
  exact disjoint_charts (hn z hz) hl hr

/-- Every doubly inextendible timelike curve meets one and only one origin. -/
theorem cauchy_origins : future.IsCauchyHypersurface origins := by
  have hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 c := contMDiff_c.of_le (by simp)
  have ha : future.IsAchronal origins := fun p hp q hq h ↦
    (h.causalPrec.lt_of_mvfderiv_pos (C := future) hc (ContinuousLinearMap.id ℝ ℝ)
      (fun _ _ hv ↦ hv)).ne ((hp : c p = 0).trans (Eq.symm hq))
  refine ha.isCauchyHypersurface fun γ s h hp hf ↦ ?_
  have hs := isPreconnected_iff_ordConnected.mpr (IsPiecewiseConeCurveOn.ordConnected h)
  have hm : Monotone fun t : s ↦ c (γ t) := fun u w huw ↦
    h.isCausalCurveOn.monotoneOn_comp hc (ContinuousLinearMap.id ℝ ℝ)
      (fun _ _ hv ↦ (hv : 0 < mvfderiv 𝓘(ℝ) c _ _).le) u.2 w.2 huw
  have hneg : ∃ t ∈ s, c (γ t) < 0 := by
    by_contra! hnn
    obtain ⟨f, hfc, he⟩ := lift_nonneg (hs.image γ h.continuousOn) (by
      rintro _ ⟨t, ht, rfl⟩
      exact hnn t ht)
    have hb : BddBelow (range fun t : s ↦ c (γ t)) := ⟨0, by
      rintro _ ⟨t, rfl⟩
      exact hnn _ t.2⟩
    exact hp _ trivial (((hfc.tendsto _).comp (tendsto_atBot_ciInf hm hb)).congr
      fun t ↦ he _ (mem_image_of_mem _ t.2))
  obtain ⟨a, ha', hca⟩ := hneg
  by_cases hlt : ∀ t ∈ s, c (γ t) < 0
  · have hb : BddAbove (range fun t : s ↦ c (γ t)) := ⟨0, by
      rintro _ ⟨t, rfl⟩
      exact (hlt _ t.2).le⟩
    exact (hf _ trivial (((continuous_left.tendsto _).comp (tendsto_atTop_ciSup hm hb)).congr
      fun t ↦ (eq_left_of_neg (hlt _ t.2)).symm)).elim
  push Not at hlt
  obtain ⟨b, hb, hcb⟩ := hlt
  exact hs.intermediate_value ha' hb (continuous_c.comp_continuousOn h.continuousOn)
    ⟨hca.le, hcb⟩

/-- Hausdorffness in `IsCauchyHypersurface.exists_projection` is necessary.
Continuity and the retraction identity alone would separate the two origins. -/
theorem no_projection :
    ¬ T2Space X ∧ ContMDiff 𝓘(ℝ) 𝓘(ℝ).tangent 1 (T% v) ∧ IsTangentToBoundary v ∧
      (∀ x, v x ∈ future.timelike.cone x) ∧ future.IsCauchyHypersurface origins ∧
      ¬ ∃ π : C(X, origins), ∀ y : origins, π y = y := by
  refine ⟨not_t2Space, contMDiff_v.of_le (by simp), isTangentToBoundary_of_boundaryless _,
    timelike_v, cauchy_origins, ?_⟩
  rintro ⟨π, hπ⟩
  let f : X → X := Subtype.val ∘ π
  have hc : Continuous f := continuous_subtype_val.comp π.continuous
  have hl : f (X.left 0) = X.left 0 := congrArg Subtype.val (hπ ⟨_, rfl⟩)
  have hr : f (X.right ⟨0, le_rfl⟩) = X.right ⟨0, le_rfl⟩ :=
    congrArg Subtype.val (hπ ⟨_, rfl⟩)
  have h₁ : ∀ᶠ t in 𝓝 (0 : ℝ), f (X.left t) ∈ range X.left :=
    ((hc.comp continuous_left).tendsto 0).eventually
      (isOpen_range_left.mem_nhds (hl.symm ▸ mem_range_self 0 : f (X.left 0) ∈ range X.left))
  have h₂ : ∀ᶠ t in 𝓝 (0 : ℝ), f (q (.inr t)) ∈ S₂ :=
    ((hc.comp continuous_q_inr).tendsto 0).eventually (isOpen_S₂.mem_nhds (by
      rw [Function.comp_apply, q_inr_of_nonneg le_rfl, hr]
      exact Or.inr (mem_range_self _)))
  obtain ⟨t, ht, h₁t, h₂t⟩ := Filter.nonempty_of_mem
    (inter_mem_nhdsWithin (Iio (0 : ℝ)) (h₁.and h₂))
  rw [q_inr_of_neg ht] at h₂t
  exact disjoint_charts (ge_of_eq (π (X.left t)).2) h₁t h₂t

/-- A global integral curve passes through every point. -/
theorem complete_v : IsMComplete v := by
  rintro (t | ⟨t, ht⟩)
  · exact ⟨_, by simp, isMIntegralCurve_left.comp_add t⟩
  · exact ⟨_, by simp [q_inr_of_nonneg ht], isMIntegralCurve_right.comp_add t⟩

/-- Every choice in the maximal curve has the same affine time coordinate. -/
theorem time_maximal (x : X) (t : ℝ) : c (maximalIntegralCurve v x t) = c x + t := by
  have ht : t ∈ maximalIntegralCurveDomain v x := complete_v.maximalIntegralCurveDomain_eq_univ x
    ▸ mem_univ t
  rw [maximalIntegralCurve, dite_eq_left ht]
  obtain ⟨s, hs, h₀, hts, he, hγ⟩ := ht.choose_spec
  have hd (r : ℝ) (hr : r ∈ s) : HasDerivWithinAt (c ∘ ht.choose) 1 s r := by
    have hh := hγ.hasDerivWithinAt (t₀ := r) hr (mem_extChartAt_source _)
    rw [coe_extChartAt, tangentCoordChange_eq] at hh
    exact hh
  have h := hs.convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun r hr ↦ (hd r hr).hasFDerivWithinAt) (C := 0)
    (φ := ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)) (fun _ _ ↦ by simp) h₀ hts
  simp [he, Real.norm_eq_abs] at h
  linarith

/-- Both inextendibility conclusions hold for the branching field without Hausdorffness.
Changing the chosen branch cannot produce a finite endpoint. -/
theorem inextendible (x : X) :
    IsFutureInextendibleOn (maximalIntegralCurve v x) (maximalIntegralCurveDomain v x) ∧
    IsPastInextendibleOn (maximalIntegralCurve v x) (maximalIntegralCurveDomain v x) := by
  rw [complete_v.maximalIntegralCurveDomain_eq_univ]
  constructor
  · intro y _ h
    have he := ((continuous_c.tendsto y).comp h).eventually (gt_mem_nhds (lt_add_one (c y)))
    obtain ⟨t, ht, hl⟩ := ((eventually_ge_atTop
      (⟨c y + 1 - c x, trivial⟩ : (univ : Set ℝ))).and he).exists
    have hl' : c (maximalIntegralCurve v x t) < c y + 1 := hl
    rw [time_maximal] at hl'
    linarith [Subtype.coe_le_coe.2 ht]
  · intro y _ h
    have he := ((continuous_c.tendsto y).comp h).eventually (lt_mem_nhds (sub_one_lt (c y)))
    obtain ⟨t, ht, hl⟩ := ((eventually_le_atBot
      (⟨c y - 1 - c x, trivial⟩ : (univ : Set ℝ))).and he).exists
    have hl' : c y - 1 < c (maximalIntegralCurve v x t) := hl
    rw [time_maximal] at hl'
    linarith [Subtype.coe_le_coe.2 ht]

end Counterexample.BranchingFlow
