/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.ChronologicalIso.Separated

/-!
# Maps that respect enough functions

A map between spaces of dimension `n` that transforms each of `n + 1` functions in general position by a function of
one variable has the same finite order of differentiability as the functions.
-/

@[expose] public section

namespace PseudoRiemannian.ChronologicalIso

open Set Filter Topology Module
open scoped ContDiff

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- A vector on which enough independent covectors vanish is zero. -/
theorem eq_zero_of_linearIndepOn {ι : Type*} {a : ι → W →L[ℝ] ℝ} {s : Finset ι} (hs : s.card = finrank ℝ W)
    (h : LinearIndepOn ℝ a (s : Set ι)) {w : W} (hw : ∀ i ∈ s, a i w = 0) : w = 0 := by
  have hfin : finrank ℝ (W →L[ℝ] ℝ) = finrank ℝ W := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := W) (F' := ℝ)).finrank_eq]
    exact Subspace.dual_finrank_eq (K := ℝ) (V := W)
  have h1 : Submodule.span ℝ (range fun i : (s : Set ι) => a i) = ⊤ :=
    LinearIndependent.span_eq_top_of_card_eq_finrank' h (by simp [hfin, hs])
  refine (SeparatingDual.eq_zero_iff_forall_dual_eq_zero (R := ℝ) w).2 fun f => ?_
  have h2 : f ∈ Submodule.span ℝ (range fun i : (s : Set ι) => a i) := h1 ▸ Submodule.mem_top
  induction h2 using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hw i i.2
  | zero => rfl
  | add x y _ _ hx hy => rw [add_apply, hx, hy, add_zero]
  | smul c x _ hx => rw [smul_apply, hx, smul_zero]

/-- The first `n` functions are coordinates, and the last one depends on each of them. -/
theorem exists_coordinates_of_independent {n k : ℕ} (hk : 2 ≤ k) (hn : finrank ℝ W = n)
    {U : Fin (n + 1) → W → ℝ} {z₀ : W}
    (hU : ∀ i, ContDiffAt ℝ k (U i) z₀)
    (hli : ∀ s : Finset (Fin (n + 1)), s.card ≤ n → LinearIndepOn ℝ (fun i => fderiv ℝ (U i) z₀) (s : Set _)) :
    ∃ e : OpenPartialHomeomorph W (Fin n → ℝ), z₀ ∈ e.source ∧ (∀ z, e z = fun j => U j.castSucc z) ∧
      ContDiffAt ℝ k e z₀ ∧ ContDiffAt ℝ k e.symm (e z₀) ∧ ContDiffAt ℝ k (U (Fin.last n) ∘ e.symm) (e z₀) ∧
      ∀ j, fderiv ℝ (U (Fin.last n) ∘ e.symm) (e z₀) (Pi.single j 1) ≠ 0 := by
  have hk0 : (k : ℕ∞ω) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  classical
  have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  let D : W →L[ℝ] (Fin n → ℝ) := .pi fun j => fderiv ℝ (U j.castSucc) z₀
  have hinj : Function.Injective D := (injective_iff_map_eq_zero _).2 fun w hw => by
    refine eq_zero_of_linearIndepOn (s := Finset.univ.map Fin.castSuccEmb) (by simp [hn])
      (hli _ (by simp)) fun i hi => ?_
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
    exact congrFun hw j
  let L : W ≃L[ℝ] (Fin n → ℝ) :=
    (LinearEquiv.ofInjectiveOfFinrankEq D.toLinearMap hinj (by simp [hn])).toContinuousLinearEquiv
  have hf : ContDiffAt ℝ k (fun z j => U (Fin.castSucc j) z) z₀ := contDiffAt_pi.2 fun j => hU _
  have hL : HasFDerivAt (fun z j => U (Fin.castSucc j) z) (L : W →L[ℝ] (Fin n → ℝ)) z₀ :=
    hasFDerivAt_pi.2 fun j => ((hU _).differentiableAt hk0).hasFDerivAt
  let e := hf.toOpenPartialHomeomorph _ hL hk0
  have he : ∀ z, e z = fun j => U j.castSucc z := fun z => rfl
  have hz : z₀ ∈ e.source := hf.mem_toOpenPartialHomeomorph_source hL hk0
  have hs : ContDiffAt ℝ k e.symm (e z₀) := hf.to_localInverse hL hk0
  have hs0 : e.symm (e z₀) = z₀ := e.left_inv hz
  have hH : ContDiffAt ℝ k (U (Fin.last n) ∘ e.symm) (e z₀) := ContDiffAt.comp _ (by rw [hs0]; exact hU _) hs
  refine ⟨e, hz, he, hf, hs, hH, fun j hj => ?_⟩
  have h1 : HasFDerivAt (U (Fin.last n)) ((fderiv ℝ (U (Fin.last n) ∘ e.symm) (e z₀)).comp
      (L : W →L[ℝ] (Fin n → ℝ))) z₀ := by
    refine (HasFDerivAt.comp z₀ (hH.differentiableAt hk0).hasFDerivAt hL).congr_of_eventuallyEq ?_
    filter_upwards [e.open_source.mem_nhds hz] with z hz'
    exact (congrArg _ (e.left_inv hz')).symm
  have h2 : L.symm (Pi.single j 1) = 0 := by
    refine eq_zero_of_linearIndepOn (s := Finset.univ.erase j.castSucc) (by simp [hn])
      (hli _ (by simp)) fun i hi => ?_
    induction i using Fin.lastCases with
    | last =>
      rw [h1.fderiv]
      simpa using hj
    | cast k =>
      have h3 : L (L.symm (Pi.single j 1)) k = 0 := by
        rw [L.apply_symm_apply]
        exact Pi.single_eq_of_ne (fun h => (Finset.mem_erase.1 hi).1 (by rw [h])) _
      exact h3
  have h3 := congrFun ((L.symm.map_eq_zero_iff).1 h2) j
  simp at h3

/-- Matching clocks can use either orientation of the parameter on each curve. -/
theorem contDiffAt_of_clocks_of_monotone_or_antitone {k : ℕ} (hk : 2 ≤ k)
    {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W'] {n : ℕ}
    (hn2 : 2 ≤ n) (hn : finrank ℝ W = n) (hn' : finrank ℝ W' = n) {U : Fin (n + 1) → W → ℝ}
    {U' : Fin (n + 1) → W' → ℝ} {Ψ : W → W'} {z₀ : W} {θ : Fin (n + 1) → ℝ → ℝ}
    (hU : ∀ i, ContDiffAt ℝ k (U i) z₀) (hU' : ∀ i, ContDiffAt ℝ k (U' i) (Ψ z₀))
    (hli : ∀ s : Finset (Fin (n + 1)), s.card ≤ n → LinearIndepOn ℝ (fun i => fderiv ℝ (U i) z₀) (s : Set _))
    (hli' : ∀ s : Finset (Fin (n + 1)), s.card ≤ n → LinearIndepOn ℝ (fun i => fderiv ℝ (U' i) (Ψ z₀)) (s : Set _))
    (hΨ : ContinuousAt Ψ z₀)
    (hθ : ∀ i, ∃ V ∈ 𝓝 (U i z₀), (MonotoneOn (θ i) V ∨ AntitoneOn (θ i) V) ∧ ContinuousOn (θ i) V)
    (heq : ∀ i, ∀ᶠ z in 𝓝 z₀, U' i (Ψ z) = θ i (U i z)) : ContDiffAt ℝ k Ψ z₀ := by
  obtain ⟨e, hz, he, he1, he2, hH, hH'⟩ := exists_coordinates_of_independent hk hn hU hli
  obtain ⟨e', hz', he', -, he2', hG, hG'⟩ := exists_coordinates_of_independent hk hn' hU' hli'
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn2
  let φ (j : Fin n) := θ j.castSucc
  have hφ0 : (fun j => φ j (e z₀ j)) = e' (Ψ z₀) := by
    rw [he, he']; exact funext fun j => ((heq _).self_of_nhds).symm
  have hs0 : e.symm (e z₀) = z₀ := e.left_inv hz
  -- the map in coordinates
  have hall : ∀ᶠ z in 𝓝 z₀, z ∈ e.source ∧ Ψ z ∈ e'.source ∧ ∀ i, U' i (Ψ z) = θ i (U i z) :=
    (e.open_source.eventually_mem hz).and ((hΨ.eventually (e'.open_source.eventually_mem hz')).and
      (eventually_all.2 heq))
  have hφe : ∀ z, (∀ i, U' i (Ψ z) = θ i (U i z)) → (fun j => φ j (e z j)) = e' (Ψ z) := fun z h => by
    rw [he, he']; exact funext fun j => (h _).symm
  have key : ∀ j, ContDiffAt ℝ k (φ j) (e z₀ j) := by
    have h0 : (U (Fin.last n) ∘ e.symm) (e z₀) = U (Fin.last n) z₀ := congrArg _ hs0
    obtain ⟨V, hV, hV', -⟩ := hθ (Fin.last n)
    refine contDiffAt_separated hk (H := U (Fin.last n) ∘ e.symm) (G := U' (Fin.last n) ∘ e'.symm)
      (ψ := θ (Fin.last n)) (U := V) hH (by rw [hφ0]; exact hG) hH' (by rw [hφ0]; exact hG') (by rw [h0]; exact hV)
      hV' ?_ fun j => ?_
    · have h1 : Tendsto e.symm (𝓝 (e z₀)) (𝓝 z₀) := by
        have := he2.continuousAt.tendsto; rwa [hs0] at this
      filter_upwards [h1.eventually hall, e.open_target.mem_nhds (e.map_source hz)] with r ⟨_, h2, h3⟩ h4
      have h5 := hφe _ h3
      rw [e.right_inv h4] at h5
      rw [h5, Function.comp_apply, e'.left_inv h2]
      exact h3 _
    · obtain ⟨V, hV, -, hV'⟩ := hθ j.castSucc
      have h1 : V ∈ 𝓝 (e z₀ j) := by rw [he]; exact hV
      filter_upwards [eventually_mem_nhds_iff.2 h1] with x hx using hV'.continuousAt hx
  have h1 : ContDiffAt ℝ k (fun (r : Fin n → ℝ) (j : Fin n) => φ j (r j)) (e z₀) :=
    contDiffAt_pi.2 fun j => (key j).comp (e z₀) (by fun_prop : ContDiffAt ℝ k (fun r : Fin n → ℝ => r j) (e z₀))
  have h2 : ContDiffAt ℝ k (fun z => e'.symm (fun j => φ j (e z j))) z₀ :=
    ContDiffAt.comp (g := e'.symm) z₀ (by rw [hφ0]; exact he2')
      (ContDiffAt.comp (g := fun (r : Fin n → ℝ) (j : Fin n) => φ j (r j)) z₀ h1 he1)
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [hall] with z ⟨_, h3, h4⟩
  rw [hφe z h4, e'.left_inv h3]

end PseudoRiemannian.ChronologicalIso
