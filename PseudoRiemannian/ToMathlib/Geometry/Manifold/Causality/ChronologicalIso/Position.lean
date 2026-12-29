/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Topology.Baire.Lemmas

/-!
# Vectors in general position

If the vectors `N v` avoid every proper subspace for an open and dense set of parameters `v`, then there are
arbitrarily many of them such that any `n` are independent, in dimension `n`. This can be done for two families at once.
-/

@[expose] public section

namespace PseudoRiemannian.ChronologicalIso

open Set Topology Module

/-- Every proper subspace of the dual has a nonzero common annihilator. -/
theorem exists_annihilated {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {p : Submodule ℝ (W →L[ℝ] ℝ)} (hp : p ≠ ⊤) : ∃ w : W, w ≠ 0 ∧ ∀ a ∈ p, a w = 0 := by
  let L := (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := W) (F' := ℝ)).symm
  have h1 := Subspace.finrank_add_finrank_dualCoannihilator_eq (p.map L.toLinearMap)
  have h2 : finrank ℝ (p.map L.toLinearMap) < finrank ℝ W := by
    rw [LinearEquiv.finrank_map_eq L p, ← Subspace.dual_finrank_eq (K := ℝ) (V := W), ← L.finrank_eq]
    exact Submodule.finrank_lt hp
  have h3 : (p.map L.toLinearMap).dualCoannihilator ≠ ⊥ := fun h => by
    rw [h, finrank_bot, add_zero] at h1; exact h2.ne h1
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h3
  exact ⟨w, hw0, fun a ha => (Submodule.mem_dualCoannihilator _).1 hw (L a) (Submodule.mem_map_of_mem ha)⟩

theorem dense_iInter_finite {T ι : Type*} [TopologicalSpace T] [Finite ι] {O : ι → Set T} (ho : ∀ i, IsOpen (O i))
    (hd : ∀ i, Dense (O i)) : Dense (⋂ i, O i) := by
  have := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, IsOpen (⋂ i ∈ s, O i) ∧ Dense (⋂ i ∈ s, O i) := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s _ ih =>
      rw [Finset.set_biInter_insert]
      exact ⟨(ho a).inter ih.1, (hd a).inter_of_isOpen_left ih.2 (ho a)⟩
  simpa using (key Finset.univ).2

/-- `N v` avoids every proper subspace for most `v`. -/
def Generic {T W : Type*} [TopologicalSpace T] [AddCommGroup W] [Module ℝ W] (N : T → W) : Prop :=
  ∀ p : Submodule ℝ W, p ≠ ⊤ → IsOpen {v | N v ∉ p} ∧ Dense {v | N v ∉ p}

universe u

theorem exists_general_position {T : Type*} {W W' : Type u} [TopologicalSpace T] [Nonempty T] [AddCommGroup W]
    [Module ℝ W] [FiniteDimensional ℝ W] [AddCommGroup W'] [Module ℝ W'] [FiniteDimensional ℝ W']
    {N : T → W} {N' : T → W'}
    (hN : Generic N) (hN' : Generic N') {n : ℕ} (hn : finrank ℝ W = n) (hn' : finrank ℝ W' = n) (k : ℕ) :
    ∃ v : Fin k → T, ∀ s : Finset (Fin k), s.card ≤ n →
      LinearIndepOn ℝ (fun i => N (v i)) (s : Set (Fin k)) ∧ LinearIndepOn ℝ (fun i => N' (v i)) (s : Set (Fin k)) := by
  classical
  induction k with
  | zero => exact ⟨Fin.elim0, fun s _ => by simp [Finset.eq_empty_of_isEmpty s]⟩
  | succ k ih =>
    obtain ⟨v, hv⟩ := ih
    have small : ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (M : T → V), finrank ℝ V = n →
        ∀ s : {s : Finset (Fin k) // s.card < n}, Submodule.span ℝ ((fun i => M (v i)) '' (s.1 : Set (Fin k))) ≠ ⊤ := by
      intro V _ _ _ M hV s h
      have h1 : finrank ℝ (Submodule.span ℝ ((s.1.image fun i => M (v i) : Finset V) : Set V)) ≤ _ :=
        finrank_span_finset_le_card (R := ℝ) (s.1.image fun i => M (v i))
      rw [Finset.coe_image, h, finrank_top, hV] at h1
      exact (h1.trans Finset.card_image_le).not_gt s.2
    have d1 := dense_iInter_finite (fun s => (hN _ (small N hn s)).1) fun s => (hN _ (small N hn s)).2
    have d2 := dense_iInter_finite (fun s => (hN' _ (small N' hn' s)).1) fun s => (hN' _ (small N' hn' s)).2
    have o1 := isOpen_iInter_of_finite fun s => (hN _ (small N hn s)).1
    obtain ⟨t, ht⟩ := (d1.inter_of_isOpen_left d2 o1).nonempty
    rw [mem_inter_iff, mem_iInter, mem_iInter] at ht
    refine ⟨Fin.cons t v, fun s hs => ?_⟩
    let s' : Finset (Fin k) := Finset.univ.filter fun i => i.succ ∈ s
    have e1 : ∀ i, i ∈ s' ↔ i.succ ∈ s := fun i => by simp [s']
    have step : ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] (M : T → V),
        LinearIndepOn ℝ (fun i => M (v i)) (s' : Set _) →
        (∀ h : s'.card < n, M t ∉ Submodule.span ℝ ((fun i => M (v i)) '' (s' : Set (Fin k)))) →
        LinearIndepOn ℝ (fun i => M ((Fin.cons t v : Fin (k + 1) → T) i)) (s : Set (Fin (k + 1))) := by
      intro V _ _ M h1 h2
      have h3 : LinearIndepOn ℝ (fun i => M ((Fin.cons t v : Fin (k + 1) → T) i)) (Fin.succ '' (s' : Set (Fin k))) :=
        LinearIndepOn.image_of_comp Fin.succ _ h1
      by_cases h0 : (0 : Fin (k + 1)) ∈ s
      · have e2 : (s : Set (Fin (k + 1))) = insert 0 (Fin.succ '' (s' : Set (Fin k))) := by
          ext i
          refine Fin.cases ?_ (fun i => ?_) i
          · simp [h0]
          · simp [e1]
        have e3 : s'.card < n := by
          have : (insert 0 (s'.map (Fin.succEmb k))).card ≤ s.card := Finset.card_le_card fun i hi => by
            rcases Finset.mem_insert.1 hi with rfl | hi
            · exact h0
            · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
              exact (e1 j).1 hj
          rw [Finset.card_insert_of_notMem (by simp), Finset.card_map] at this
          omega
        rw [e2, linearIndepOn_insert (by simp)]
        refine ⟨h3, ?_⟩
        rw [image_image]
        exact h2 e3
      · have e2 : (s : Set (Fin (k + 1))) = Fin.succ '' (s' : Set (Fin k)) := by
          ext i
          refine Fin.cases ?_ (fun i => ?_) i
          · simp [h0]
          · simp [e1]
        rw [e2]; exact h3
    have hs' : s'.card ≤ n := by
      have : (s'.map (Fin.succEmb k)).card ≤ s.card := Finset.card_le_card fun i hi => by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
        exact (e1 j).1 hj
      rw [Finset.card_map] at this
      omega
    exact ⟨step N (hv s' hs').1 fun h => ht.1 ⟨s', h⟩, step N' (hv s' hs').2 fun h => ht.2 ⟨s', h⟩⟩

end PseudoRiemannian.ChronologicalIso
