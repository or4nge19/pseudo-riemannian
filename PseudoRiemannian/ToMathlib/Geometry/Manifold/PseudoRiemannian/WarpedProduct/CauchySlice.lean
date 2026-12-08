/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.WarpedProduct.CausalCut
public import PseudoRiemannian.ToMathlib.Topology.Order.CompactSlice

/-! # Cauchy slices of round Robertson–Walker spacetimes

Every maximal causal chain meets every cosmic-time slice exactly once. Compactness
of the spatial sphere and interpolation of two events give existence without any
regularity assumption on the chain. This identifies the initial data met by all
inextendible causal histories through an event.
-/

public section

open Set Real TopologicalSpace InnerProductGeometry
open scoped Manifold ContDiff Topology

namespace PseudoRiemannian.RobertsonWalker

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}
  [Fact (Module.finrank ℝ V = n+1)] {J : Opens ℝ}
local notation "S" => Metric.sphere (0 : V) 1
local notation "Iₜ" => 𝓘(ℝ, ℝ)
local notation "Iₛ" => 𝓡 n
local notation "Iₘ" => (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 n))
variable {f : J → ℝ} [∀ p : J × Metric.sphere (0 : V) 1,
    PseudoInnerProductSpace ℝ (TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 n)) p)]
  (hW : letI := (base J).toPseudoInnerProductSpace
    IsWarpedProduct 𝓘(ℝ, ℝ) (𝓡 n) (Metric.sphere (0 : V) 1) f)
  {η : ℝ → ℝ} (hη : ∀ b : J, HasDerivAt η (f b)⁻¹ b)
  (hηC : ContMDiff Iₜ 𝓘(ℝ) 1 (η ∘ (Subtype.val : J → ℝ)))

  (hJ : Convex ℝ (J : Set ℝ)) (hr : 1 < Module.rank ℝ V)

local notation "R" => CausalRel (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 n))
    (liftB 𝓘(ℝ, ℝ) (𝓡 n) (unitTime J))

include hW hη hηC hJ hr

/-- In conformal time angular distance is the exact speed bound. -/
theorem causalRel_iff_angle_le (p q : J × S) :
    R p q ↔ angle (p.2 : V) q.2 ≤ η q.1 - η p.1 := by
  simpa only [angle, norm_eq_of_mem_sphere, one_mul, div_one, real_inner_comm (p.2 : V)] using
    causalRel_iff_arccos_inner_le hW hη hηC hJ hr (u := p.1) (v := q.1) (x := p.2) (y := q.2)

/-- Distinct causally related events are strictly ordered in cosmic time. -/
theorem lt_of_causalRel_of_ne {p q : J × S} (hc : R p q) (hne : p ≠ q) :
    p.1 < q.1 := by
  have hm := strictMonoOn_conformalParameter
    (by let _ := (base J).toPseudoInnerProductSpace; exact hW.pos) hη hJ
  have ha := (causalRel_iff_angle_le hW hη hηC hJ hr p q).mp hc
  have ht : (p.1 : ℝ) ≤ q.1 := (hm.le_iff_le p.1.2 q.1.2).mp
      (sub_nonneg.mp ((angle_nonneg ..).trans ha))
  apply lt_of_le_of_ne (show p.1 ≤ q.1 from ht)
  intro h
  apply hne
  rw [h, sub_self] at ha
  exact Prod.ext h (Subtype.ext (eq_of_angle_eq_zero_of_norm_eq
    (ha.antisymm (angle_nonneg ..)) (by simp)))

/-- Each maximal chain for the spacetime's causal relation crosses every slice exactly once. -/
theorem existsUnique_mem_slice_of_isMaxChain {c : Set (J × S)} (hc : IsMaxChain R c) (t : J) :
    ∃! x : S, (t,x) ∈ c := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_pos (by
      rw [Fact.out (p := Module.finrank ℝ V = n+1)]; omega)
  have := rank_pos_iff_nontrivial.mp (zero_lt_one.trans hr)
  have : Nonempty S := (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort
  have hm := strictMonoOn_conformalParameter
    (by let _ := (base J).toPseudoInnerProductSpace; exact hW.pos) hη hJ
  have hcont (p : S) : Continuous (fun x : S ↦ angle (p : V) x) := by
    simp only [angle, norm_eq_of_mem_sphere, one_mul, div_one]
    fun_prop
  obtain ⟨x,hx⟩ := hc.exists_mem_compact_slice (r := R) (fun p ↦ CausalRel.refl p)
    (fun {_ _ _} h k ↦ CausalRel.trans h k) (fun p : J × S ↦ p.1)
    (fun {_ _} h ↦ lt_of_causalRel_of_ne hW hη hηC hJ hr h) t
    (fun x : S ↦ (t,x)) (fun p ↦ by
      simp_rw [causalRel_iff_angle_le hW hη hηC hJ hr]
      exact (isClosed_le (hcont p.2) continuous_const).union (isClosed_le
        (by simpa only [angle_comm (p.2 : V)] using hcont p.2) continuous_const))
    (fun p hp ↦ ⟨p.2, (causalRel_iff_angle_le hW hη hηC hJ hr _ _).mpr (by
        simpa [angle_self (ne_zero_of_mem_sphere one_ne_zero p.2)] using sub_nonneg.mpr
            (hm.monotoneOn p.1.2 t.2 hp))⟩)
    (fun q hq ↦ ⟨q.2, (causalRel_iff_angle_le hW hη hηC hJ hr _ _).mpr (by
        simpa [angle_self (ne_zero_of_mem_sphere one_ne_zero q.2)] using sub_nonneg.mpr
            (hm.monotoneOn t.2 q.1.2 hq))⟩)
    (fun {p q} hpq hp hq ↦ by
      obtain ⟨z,hpz,hqz⟩ := (exists_angle_le_and_angle_le_iff hr p.2 q.2 (η t-η p.1)
          (η q.1-η t)).mpr
        ⟨sub_nonneg.mpr (hm.monotoneOn p.1.2 t.2 hp), sub_nonneg.mpr (hm.monotoneOn t.2 q.1.2 hq),
        by linarith [(causalRel_iff_angle_le hW hη hηC hJ hr _ _).mp hpq]⟩
      exact ⟨z,(causalRel_iff_angle_le hW hη hηC hJ hr _ _).mpr hpz,(causalRel_iff_angle_le hW hη
          hηC hJ hr _ _).mpr
        (by rwa [angle_comm (z : V)])⟩)
  refine ⟨x,hx,fun y hy ↦ by
    by_contra hn
    have hne : (t,y) ≠ (t,x) := fun he ↦ hn (congrArg Prod.snd he)
    exact (hc.1 hy hx hne).elim (fun h ↦ lt_irrefl t (lt_of_causalRel_of_ne hW hη hηC hJ hr h hne))
      (fun h ↦ lt_irrefl t (lt_of_causalRel_of_ne hW hη hηC hJ hr h (Ne.symm hne)))⟩

/-- The maximal histories are exactly the graphs over cosmic time of continuous
curves with angular speed at most one in conformal time. The estimate is global and
includes nonsmooth causal histories. -/
theorem isMaxChain_iff_exists_causal_graph (c : Set (J × S)) :
    IsMaxChain R c ↔ ∃ γ : J → S, Continuous γ ∧ c = range (fun t ↦ (t,γ t)) ∧
      ∀ u v, angle (γ u : V) (γ v) ≤ |η v - η u| := by
  classical
  constructor
  · intro hc
    choose γ hγ huniq using fun t : J ↦ existsUnique_mem_slice_of_isMaxChain hW hη hηC hJ hr hc t
    have hangle (u v : J) : angle (γ u : V) (γ v) ≤ |η v - η u| := by
      rcases eq_or_ne u v with rfl | hne
      · simp [angle_self (ne_zero_of_mem_sphere one_ne_zero (γ u))]
      have hp : (u,γ u) ≠ (v,γ v) := fun h ↦ hne (congrArg Prod.fst h)
      rcases hc.1 (hγ u) (hγ v) hp with h | h
      · exact ((causalRel_iff_angle_le hW hη hηC hJ hr _ _).mp h).trans (le_abs_self _)
      · rw [angle_comm, abs_sub_comm]
        exact ((causalRel_iff_angle_le hW hη hηC hJ hr _ _).mp h).trans (le_abs_self _)
    refine ⟨γ,continuous_iff_continuousAt.mpr (fun u ↦ ?_), ?_, hangle⟩
    · apply tendsto_iff_dist_tendsto_zero.mpr
      have ht := ((hηC.continuous.continuousAt (x := u)).const_sub (η u)).abs
      apply squeeze_zero (fun v ↦ dist_nonneg)
          (fun v ↦ (dist_le_angle_sphere (γ v) (γ u)).trans (hangle v u))
      simpa only [Function.comp_apply, sub_self, abs_zero] using ht
    · ext ⟨t,x⟩
      exact ⟨fun h ↦ ⟨t,Prod.ext rfl (huniq t x h).symm⟩, fun ⟨u,hu⟩ ↦ hu ▸ hγ u⟩
  · rintro ⟨γ,_,rfl,hγ⟩
    have hm := strictMonoOn_conformalParameter
      (by let _ := (base J).toPseudoInnerProductSpace; exact hW.pos) hη hJ
    have ordered (u v : J) (huv : u ≤ v) : R (u,γ u) (v,γ v) :=
      (causalRel_iff_angle_le hW hη hηC hJ hr _ _).mpr (by
        simpa only [abs_of_nonneg (sub_nonneg.mpr (hm.monotoneOn u.2 v.2 huv))] using hγ u v)
    constructor
    · rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩ _
      exact (le_total u v).imp (ordered u v) (ordered v u)
    · intro b hb hsub
      apply Subset.antisymm hsub
      rintro ⟨u,y⟩ hy
      refine ⟨u,?_⟩
      by_contra hn
      have hmem := hsub (mem_range_self u)
      exact (hb hmem hy hn).elim
        (fun h ↦ lt_irrefl u (lt_of_causalRel_of_ne hW hη hηC hJ hr h hn))
        (fun h ↦ lt_irrefl u (lt_of_causalRel_of_ne hW hη hηC hJ hr h (Ne.symm hn)))

/-- Every maximal causal history through an event meets a prescribed part of an earlier
slice precisely when the whole causal cut on that slice lies in that part. -/
theorem forall_maxChain_meets_slice_iff {u v : J} (huv : u ≤ v) (x : S) (B : Set S) :
    (∀ c : Set (J × S), IsMaxChain R c → (v,x) ∈ c → ∃ y ∈ B, (u,y) ∈ c) ↔
      ∀ y : S, R (u,y) (v,x) → y ∈ B := by
  constructor
  · intro h y hy
    obtain ⟨c,hc,hsub⟩ := (IsChain.pair hy).exists_maxChain
    obtain ⟨z,hz,hzc⟩ := h c hc (hsub (by simp))
    obtain ⟨w,_,hw⟩ := existsUnique_mem_slice_of_isMaxChain hW hη hηC hJ hr hc u
    exact ((hw y (hsub (by simp))).trans (hw z hzc).symm) ▸ hz
  · intro h c hc hv
    obtain ⟨y,hy,_⟩ := existsUnique_mem_slice_of_isMaxChain hW hη hηC hJ hr hc u
    refine ⟨y,h y ?_,hy⟩
    by_cases he : (u,y) = (v,x)
    · rw [he]
    · exact (hc.1 hy hv he).resolve_right fun h' ↦
        (lt_of_causalRel_of_ne hW hη hηC hJ hr h' (Ne.symm he)).not_ge huv

end PseudoRiemannian.RobertsonWalker
