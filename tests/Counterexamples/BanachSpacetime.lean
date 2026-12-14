/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.EMetricSpace.Paracompact
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.CauchyHyperbolic
public import tests.CausalEngine
public import tests.Counterexamples.SigmaCompactModel

/-!
# Global hyperbolicity detects finite dimension in Banach spacetimes

Equip `ℝ × F` with the constant cones `‖x‖ ≤ t`, `0 < t`. Completeness suffices to
exclude pairs of inextendible rays related by the closure of the causal relation.
Global hyperbolicity would make the closed unit ball of `F` compact.
-/

@[expose] public section

open Set Filter Manifold Manifold.ConeStructure
open scoped Manifold Topology ENNReal

noncomputable section

namespace Counterexample.BanachSpacetime

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The nonzero part of the epigraph of the norm, with time first. -/
def cone : ConvexCone ℝ (ℝ × F) where
  carrier := {v | ‖v.2‖ ≤ v.1 ∧ 0 < v.1}
  smul_mem' c hc v hv := ⟨by
    rw [Prod.smul_snd, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left hv.1 hc.le, mul_pos hc hv.2⟩
  add_mem' v hv w hw := ⟨(norm_add_le _ _).trans (add_le_add hv.1 hw.1), add_pos hv.2 hw.2⟩

/-- On the line this is the cone of the Minkowski plane. -/
theorem cone_real : cone ℝ = CausalEngineTest.minkowskiCone := rfl

/-- The cone omits its vertex. -/
theorem blunt : (cone F).Blunt := fun h ↦ lt_irrefl (0 : ℝ) h.2

/-- The constant cone structure of the norm. -/
abbrev spacetime := const (cone F) (blunt F)

/-- Restoring the vertex gives the closed epigraph. -/
theorem insert_zero_cone : insert 0 (cone F : Set (ℝ × F)) = {v | ‖v.2‖ ≤ v.1} := by
  ext x
  constructor
  · rintro (rfl | h)
    · simp
    · exact h.1
  · intro hx
    rcases ((norm_nonneg _).trans hx).eq_or_lt with he | ht
    · exact Or.inl (Prod.ext he.symm
        (norm_eq_zero.1 (le_antisymm (le_trans hx he.ge) (norm_nonneg _))))
    · exact Or.inr ⟨hx, ht⟩

/-- The cones form a continuous bundle. -/
theorem isContinuous : (spacetime F).IsContinuous := by
  refine const_isContinuous _ ?_ ⟨(1, 0), ?_⟩
  · rw [insert_zero_cone]
    exact isClosed_le continuous_snd.norm continuous_fst
  · exact interior_maximal (s := (cone F : Set (ℝ × F)))
      (t := {x : ℝ × F | ‖x.2‖ < x.1})
      (fun x hx ↦ ⟨le_of_lt hx, (norm_nonneg _).trans_lt hx⟩)
      (isOpen_lt continuous_snd.norm continuous_fst) (by simp)

variable {F}

/-- The time difference bounds the full chord in the product norm. -/
theorem norm_sub_le {p q : ℝ × F} (h : (spacetime F).CausalLE p q) :
    ‖q - p‖ ≤ q.1 - p.1 := by
  rcases (spacetime F).causalLE_iff.1 h with he | h
  · subst q
    simp
  have hc := const_sub_mem_closure_of_causalPrec (blunt F) h
  have hd : ‖(q - p).2‖ ≤ (q - p).1 :=
    closure_minimal (s := (cone F : Set (ℝ × F))) (fun _ hv ↦ hv.1)
      (isClosed_le continuous_snd.norm continuous_fst) hc
  rw [Prod.norm_def, Real.norm_eq_abs, abs_of_nonneg ((norm_nonneg _).trans hd), max_eq_left hd]
  rfl

/-- Every future-inextendible causal curve reaches arbitrarily late times. -/
theorem exists_lt_fst [CompleteSpace F] {γ : ℝ → ℝ × F} {s : Set ℝ}
    (hγ : (spacetime F).IsCausalCurveOn γ s) (hi : IsFutureInextendibleOn γ s) (c : ℝ) :
    ∃ t ∈ s, c < (γ t).1 := by
  by_contra! hc
  have := (hi.nonempty ⟨γ 0, trivial⟩).coe_sort
  have hchord (u v : s) (h : u ≤ v) : ‖γ v - γ u‖ ≤ (γ v).1 - (γ u).1 :=
    norm_sub_le (hγ.causalLE_of_le u.2 v.2 h)
  have hmono : Monotone fun u : s ↦ (γ u).1 := fun u v h ↦
    sub_nonneg.1 ((norm_nonneg _).trans (hchord u v h))
  have hbdd : BddAbove (range fun u : s ↦ (γ u).1) := ⟨c, by rintro _ ⟨u, rfl⟩; exact hc u u.2⟩
  have hC : CauchySeq fun u : s ↦ γ u := by
    refine Metric.cauchySeq_iff'.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 (tendsto_atTop_ciSup hmono hbdd).cauchySeq ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    exact (hchord N n hn).trans_lt ((le_abs_self _).trans_lt (by
      simpa only [Real.dist_eq] using hN n hn))
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hC
  exact hi x trivial hx

variable (F)

/-- The pair condition holds for every Banach space. -/
theorem forall_exists_notMem_closure [CompleteSpace F] :
    ∀ α β : ℝ → ℝ × F, (spacetime F).IsCausalCurveOn α (Ici 0) →
      IsFutureInextendibleOn α (Ici 0) → (spacetime F).IsCausalCurveOn β (Iic 0) →
      IsPastInextendibleOn β (Iic 0) → ∃ a ∈ Ici (0 : ℝ), ∃ b ∈ Iic (0 : ℝ),
        (α a, β b) ∉ closure {z : (ℝ × F) × (ℝ × F) |
          (spacetime F).CausalLE z.1 z.2} := by
  intro α β hα hi _ _
  obtain ⟨a, ha, h⟩ := exists_lt_fst hα hi (β 0).1
  refine ⟨a, ha, 0, le_rfl, fun hc ↦ h.not_ge ?_⟩
  exact closure_minimal (fun _ hz ↦ sub_nonneg.1 ((norm_nonneg _).trans (norm_sub_le hz)))
    (isClosed_le (continuous_fst.comp continuous_fst) (continuous_fst.comp continuous_snd)) hc

/-- Global hyperbolicity is equivalent to finite spatial dimension. -/
theorem isGloballyHyperbolic_iff : (spacetime F).IsGloballyHyperbolic ↔ FiniteDimensional ℝ F := by
  constructor
  · intro h
    have hK := (h.isCompact_diamond (-1, 0) (1, 0)).image continuous_snd
    refine FiniteDimensional.of_isCompact_closedBall₀ ℝ one_pos
      (hK.of_isClosed_subset Metric.isClosed_closedBall ?_)
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    refine ⟨(0, x), (spacetime F).mem_diamond.2
      ⟨(const_causalPrec _ ?_).causalLE, (const_causalPrec _ ?_).causalLE⟩, rfl⟩
    · exact ⟨by simpa using hx, by simp⟩
    · exact ⟨by simpa using hx, by simp⟩
  · intro h
    exact isGloballyHyperbolic_of_no_inextendible_pair (isContinuous F).isClosedConeBundle
      (forall_exists_notMem_closure F)

/-- The Banach space of bounded sequences contains the infinite-dimensional
subspace `c₀₀`, so its spacetime fails global hyperbolicity. -/
theorem not_isGloballyHyperbolic_lp :
    ¬ (spacetime (lp (fun _ : ℕ ↦ ℝ) ∞)).IsGloballyHyperbolic := by
  intro h
  have := (isGloballyHyperbolic_iff _).1 h
  exact SigmaCompactModel.not_finiteDimensional inferInstance

/-- Isolates finite dimensionality in `isGloballyHyperbolic_of_no_inextendible_pair`.
The closed cones on this paracompact Hausdorff manifold exclude all inextendible pairs. -/
theorem not_finiteDimensional_lp :
    ¬ FiniteDimensional ℝ (ℝ × lp (fun _ : ℕ ↦ ℝ) ∞) := fun _ ↦
  not_isGloballyHyperbolic_lp (isGloballyHyperbolic_of_no_inextendible_pair
    (isContinuous _).isClosedConeBundle (forall_exists_notMem_closure _))

end Counterexample.BanachSpacetime
