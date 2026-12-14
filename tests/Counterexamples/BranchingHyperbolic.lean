/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import tests.Counterexamples.BranchingLine
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.CauchyHyperbolic

/-!
# A noncompact emerald on the branching line

The branching line is paracompact. For the empty cones, the emerald of two compact
arcs ending at different origins is their half-open common stem. This isolates
Hausdorffness in the criterion by pairs of inextendible rays.
-/

@[expose] public section

open Set Filter Manifold Manifold.ConeStructure
open scoped Topology Manifold

namespace Counterexample.BranchingLine

local notation "𝓛" => 𝓘(ℝ)

/-- Pull the cover back to each copy of the real line. The refinements lifted by the
common coordinate remain locally finite, even at the two origins. -/
theorem paracompactSpace : ParacompactSpace X where
  locallyFinite_refinement ι U ho hu := by
    have aux (f : ℝ → X) (hf : Continuous f) :
        ∃ V : ι → Set X, (∀ i, IsOpen (V i)) ∧ LocallyFinite V ∧ (∀ i, V i ⊆ U i) ∧
          ∀ t, c (f t) = t → ∃ i, f t ∈ V i := by
      obtain ⟨W, hW, hcov, hlf, hsub⟩ := precise_refinement (fun i ↦ f ⁻¹' U i)
        (fun i ↦ (ho i).preimage hf) (by rw [← preimage_iUnion, hu, preimage_univ])
      refine ⟨fun i ↦ U i ∩ c ⁻¹' W i, fun i ↦ (ho i).inter ((hW i).preimage continuous_c),
        (hlf.preimage_continuous continuous_c).subset (fun _ ↦ inter_subset_right),
        fun _ ↦ inter_subset_left, fun t ht ↦ ?_⟩
      obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.1 hcov t
      exact ⟨i, hsub i hi, by rwa [mem_preimage, ht]⟩
    obtain ⟨V, hV, hfV, hsV, hL⟩ := aux _ continuous_left
    obtain ⟨W, hW, hfW, hsW, hR⟩ := aux _ continuous_q_inr
    refine ⟨ι ⊕ ι, Sum.elim V W, Sum.rec hV hW, iUnion_eq_univ_iff.2 ?_, hfV.sumElim hfW,
      Sum.rec (fun i ↦ ⟨i, hsV i⟩) (fun i ↦ ⟨i, hsW i⟩)⟩
    rintro (t | t)
    · obtain ⟨i, hi⟩ := hL t rfl
      exact ⟨.inl i, hi⟩
    · obtain ⟨i, hi⟩ := hR t (c_q (.inr t))
      rw [q_inr_of_nonneg t.2] at hi
      exact ⟨.inr i, hi⟩

/-- The zero section is closed, since the derivative of the common coordinate is the
identity in both charts. -/
theorem bot_isClosedConeBundle : (⊥ : ConeStructure 𝓛 X).IsClosedConeBundle := by
  have hd (x : X) : mfderiv 𝓛 𝓛 c x = ContinuousLinearMap.id ℝ ℝ := by
    rw [← coe_extChartAt x]
    exact mfderiv_extChartAt_self
  have hf := (contMDiff_c.continuous_tangentMap (by simp))
  have hg := continuous_snd.comp ((tangentBundleModelSpaceHomeomorph 𝓛).continuous.comp hf)
  rw [IsClosedConeBundle, totalSet_bot, empty_union]
  have he : (Prod.snd ∘ tangentBundleModelSpaceHomeomorph 𝓛 ∘ tangentMap 𝓛 𝓛 c) =
      fun v : TangentBundle 𝓛 X ↦ (v.2 : ℝ) := by
    funext v
    simp only [Function.comp_apply, tangentMap, hd]
    rfl
  rw [he] at hg
  have h := isClosed_eq hg (continuous_const (y := (0 : ℝ)))
  exact h

/-- The two compact arcs ending at the two origins have noncompact intersection. -/
theorem bot_not_isGloballyHyperbolic : ¬ (⊥ : ConeStructure 𝓛 X).IsGloballyHyperbolic := by
  intro h
  let K := Icc (-1 : ℝ) 0
  have he := h.isCompact_causalFuture_inter_causalPast
    ((isCompact_Icc (a := (-1 : ℝ)) (b := 0)).image continuous_left)
    ((isCompact_Icc (a := (-1 : ℝ)) (b := 0)).image continuous_q_inr)
  rw [causalFuture_bot, causalPast_bot] at he
  have hn : (0 : ℝ) ∈ closure (Ico (-1 : ℝ) 0) := by
    rw [closure_Ico (by norm_num)]
    exact ⟨by norm_num, le_rfl⟩
  have hs : Ico (-1 : ℝ) 0 ⊆ c '' (X.left '' K ∩ (fun t ↦ q (.inr t)) '' K) := by
    intro t ht
    have ht' : t ∈ K := ⟨ht.1, ht.2.le⟩
    exact ⟨_, ⟨⟨t, ht', rfl⟩, ⟨t, ht', q_inr_of_neg ht.2⟩⟩, rfl⟩
  obtain ⟨_, ⟨⟨t, -, rfl⟩, ⟨u, -, hu⟩⟩, ht⟩ :=
    closure_minimal hs (he.image continuous_c).isClosed hn
  have hu0 : u = 0 := (c_q (.inr u)).symm.trans ((congrArg c hu).trans ht)
  simp only [hu0, q_inr_of_nonneg le_rfl] at hu
  cases hu

/-- Only `T2Space X` fails in `isGloballyHyperbolic_of_no_inextendible_pair`.
The empty cones admit no causal ray at all. -/
theorem not_t2Space_of_no_inextendible_pair : ¬ T2Space X := by
  intro h
  have := paracompactSpace
  refine bot_not_isGloballyHyperbolic (isGloballyHyperbolic_of_no_inextendible_pair
    bot_isClosedConeBundle fun α _ hα _ _ _ ↦ ?_)
  exact absurd (hα.causalPrec_of_lt (mem_Ici.2 le_rfl) (mem_Ici.2 zero_le_one) zero_lt_one)
    not_causalPrec_bot

end Counterexample.BranchingLine
