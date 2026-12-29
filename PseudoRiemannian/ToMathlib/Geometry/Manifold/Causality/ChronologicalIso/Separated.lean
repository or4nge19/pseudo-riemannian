/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Monotone

/-!
# Maps that act on each coordinate separately

Let `G (φ r) = ψ (H r)`, where `φ` changes each coordinate by itself, `ψ` is monotone or antitone, and `G` and `H` are
`k` times continuously differentiable with nonzero partial derivatives. Then `φ` is `k` times continuously
differentiable. Only one point of differentiability of `ψ` is used, on a level set of `H`.
-/

@[expose] public section

namespace PseudoRiemannian.ChronologicalIso

open Set Filter Topology MeasureTheory
open scoped ContDiff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The point `r₀` with two coordinates changed to `y.1` and `y.2`. -/
noncomputable def plane (r₀ : ι → ℝ) (i j : ι) (y : ℝ × ℝ) : ι → ℝ :=
  r₀ + (y.1 - r₀ i) • Pi.single i 1 + (y.2 - r₀ j) • Pi.single j 1

omit [Fintype ι] in
theorem plane_self (r₀ : ι → ℝ) (i j : ι) : plane r₀ i j (r₀ i, r₀ j) = r₀ := by simp [plane]

theorem contDiff_plane (r₀ : ι → ℝ) (i j : ι) {n : ℕ∞ω} : ContDiff ℝ n (plane r₀ i j) := by
  unfold plane; fun_prop

omit [Fintype ι] in
theorem plane_apply {r₀ : ι → ℝ} {i j : ι} (hij : i ≠ j) (y : ℝ × ℝ) (k : ι) :
    plane r₀ i j y k = if k = i then y.1 else if k = j then y.2 else r₀ k := by
  rcases eq_or_ne k i with rfl | hi
  · simp [plane, hij]
  rcases eq_or_ne k j with rfl | hj
  · simp [plane, hi]
  · simp [plane, hi, hj]

/-- The derivatives gain one order. -/
theorem contDiffAt_separated_succ {H G : (ι → ℝ) → ℝ} {φ : ι → ℝ → ℝ} {ψ : ℝ → ℝ} {r₀ : ι → ℝ}
    {m k : ℕ} (hk : 2 ≤ k) (hm : m < k)
    (hH : ContDiffAt ℝ k H r₀) (hG : ContDiffAt ℝ k G fun i => φ i (r₀ i))
    (hH' : ∀ i, fderiv ℝ H r₀ (Pi.single i 1) ≠ 0) (hG' : ∀ i, fderiv ℝ G (fun i => φ i (r₀ i)) (Pi.single i 1) ≠ 0)
    {U : Set ℝ} (hU : U ∈ 𝓝 (H r₀)) (hψ : MonotoneOn ψ U ∨ AntitoneOn ψ U)
    (heq : ∀ᶠ r in 𝓝 r₀, G (fun i => φ i (r i)) = ψ (H r)) (hφ : ∀ i, ContDiffAt ℝ m (φ i) (r₀ i)) {i j : ι}
    (hij : i ≠ j) : ContDiffAt ℝ (m + 1 : ℕ) (φ i) (r₀ i) := by
  have hk0 : (k : ℕ∞ω) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hk2 : (1 : ℕ∞ω) + 1 ≤ k := by exact_mod_cast hk
  have hm2 : (m : ℕ∞ω) + 1 ≤ k := by exact_mod_cast hm
  let Φ (r : ι → ℝ) : ι → ℝ := fun k => φ k (r k)
  have hφc : ∀ k, ContinuousAt (φ k) (r₀ k) := fun k => (hφ k).continuousAt
  have hΦ : ContDiffAt ℝ m Φ r₀ := contDiffAt_pi.2 fun k =>
    (hφ k).comp r₀ (by fun_prop : ContDiffAt ℝ m (fun r : ι → ℝ => r k) r₀)
  -- solve for the coordinate `j` on the levels of `H`
  let F (v : (ℝ × ℝ) × ℝ) : ℝ := H (plane r₀ i j (v.1.1, v.2)) - v.1.2
  let u : (ℝ × ℝ) × ℝ := ((r₀ i, H r₀), r₀ j)
  have hp : plane r₀ i j (u.1.1, u.2) = r₀ := plane_self r₀ i j
  have hF : ContDiffAt ℝ k F u := by
    have h1 : ContDiffAt ℝ k (fun v : (ℝ × ℝ) × ℝ => plane r₀ i j (v.1.1, v.2)) u :=
      ((contDiff_plane r₀ i j).comp (by fun_prop)).contDiffAt
    exact (ContDiffAt.comp (g := H) u (by rw [hp]; exact hH) h1).sub (by fun_prop)
  have hF' : (fderiv ℝ F u ∘L .inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
    have h1 : HasFDerivAt H (fderiv ℝ H r₀) (plane r₀ i j (r₀ i, r₀ j)) := by
      rw [plane_self]; exact (hH.differentiableAt hk0).hasFDerivAt
    have h2 : HasDerivAt (fun y : ℝ => plane r₀ i j (r₀ i, y)) (Pi.single j 1) (r₀ j) := by
      have := (((hasDerivAt_id (r₀ j)).sub_const (r₀ j)).smul_const (Pi.single j (1 : ℝ) : ι → ℝ)).const_add
        (r₀ + (r₀ i - r₀ i) • Pi.single i 1)
      simpa [plane] using this
    have h3 : HasDerivAt (fun y => F ((r₀ i, H r₀), y)) (fderiv ℝ H r₀ (Pi.single j 1)) (r₀ j) :=
      (h1.comp_hasDerivAt (r₀ j) h2).sub_const _
    have h4 : HasDerivAt (fun y => F ((r₀ i, H r₀), y)) (fderiv ℝ F u ((0, 0), 1)) (r₀ j) := by
      have h5 : HasDerivAt (fun y : ℝ => (((r₀ i, H r₀), y) : (ℝ × ℝ) × ℝ)) ((0, 0), 1) (r₀ j) :=
        (hasDerivAt_const (r₀ j) (r₀ i, H r₀)).prodMk (hasDerivAt_id (r₀ j))
      exact (hF.differentiableAt hk0).hasFDerivAt.comp_hasDerivAt (r₀ j) h5
    have h6 : fderiv ℝ F u ((0, 0), 1) ≠ 0 := by rw [h4.unique h3]; exact hH' j
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ h6), ?_⟩
    ext
    simp; rfl
  let Y := hF.implicitFunction hk0 hF'
  have hY : ContDiffAt ℝ k Y (r₀ i, H r₀) := hF.contDiffAt_implicitFunction hk0 hF'
  have hY0 : Y (r₀ i, H r₀) = r₀ j := hF.implicitFunction_apply_self hk0 hF'
  let ρ (w : ℝ × ℝ) : ι → ℝ := plane r₀ i j (w.1, Y w)
  have hρ : ContDiffAt ℝ k ρ (r₀ i, H r₀) := (contDiff_plane r₀ i j).contDiffAt.comp _ (contDiffAt_fst.prodMk hY)
  have hρ0 : ρ (r₀ i, H r₀) = r₀ := by simp only [ρ, hY0, plane_self]
  have hlevel : ∀ᶠ w in 𝓝 (r₀ i, H r₀), H (ρ w) = w.2 := by
    filter_upwards [hF.eventually_apply_implicitFunction hk0 hF'] with w hw
    have : F (w, Y w) = 0 := hw.trans (by simp only [F, hp]; exact sub_self _)
    exact sub_eq_zero.1 this
  -- the good points of the coordinate space
  have hdH : ContDiffAt ℝ 1 (fderiv ℝ H) r₀ := hH.fderiv_right (m := 1) hk2
  have hdG : ContDiffAt ℝ 1 (fderiv ℝ G) (Φ r₀) := ContDiffAt.fderiv_right (m := 1) hG hk2
  have good : ∀ᶠ r in 𝓝 r₀, (∀ᶠ r' in 𝓝 r, G (Φ r') = ψ (H r')) ∧ ContDiffAt ℝ k H r ∧ ContDiffAt ℝ k G (Φ r) ∧
      fderiv ℝ G (Φ r) (Pi.single i 1) ≠ 0 ∧ ContDiffAt ℝ m Φ r ∧ ContinuousAt (φ i) (r i) := by
    have c1 : ContinuousAt Φ r₀ := hΦ.continuousAt
    have c2 : ContinuousAt (fun r => fderiv ℝ G (Φ r) (Pi.single i 1)) r₀ :=
      (ContinuousAt.comp (g := fderiv ℝ G) hdG.continuousAt c1).clm_apply continuousAt_const
    have c3 : ∀ᶠ x in 𝓝 (r₀ i), ContinuousAt (φ i) x :=
      ((hφ i).eventually (by simp)).mono fun x hx => hx.continuousAt
    filter_upwards [heq.eventually_nhds, hH.eventually (by simp), c1.eventually (ContDiffAt.eventually hG (by simp)),
      c2.eventually_ne (hG' i), hΦ.eventually (by simp), (continuous_apply i).continuousAt.eventually c3] with
      r h1 h2 h3 h4 h5 h6 using ⟨h1, h2, h3, h4, h5, h6⟩
  -- a level at which `ψ` has a derivative
  have hall : ∀ᶠ w in 𝓝 (r₀ i, H r₀), H (ρ w) = w.2 ∧ ContDiffAt ℝ k ρ w ∧
      ((∀ᶠ r' in 𝓝 (ρ w), G (Φ r') = ψ (H r')) ∧ ContDiffAt ℝ k H (ρ w) ∧ ContDiffAt ℝ k G (Φ (ρ w)) ∧
      fderiv ℝ G (Φ (ρ w)) (Pi.single i 1) ≠ 0 ∧ ContDiffAt ℝ m Φ (ρ w) ∧ ContinuousAt (φ i) (ρ w i)) :=
    hlevel.and ((hρ.eventually (by simp)).and (hρ.continuousAt.eventually (by rw [hρ0]; exact good)))
  rw [nhds_prod_eq] at hall
  obtain ⟨A, hA, B, hB, hAB⟩ := Filter.eventually_prod_iff.1 hall
  obtain ⟨c, hcB, hc⟩ : ∃ c, B c ∧ DifferentiableAt ℝ ψ c := by
    obtain ⟨V, hVU, hVo, hV⟩ := mem_nhds_iff.1 (inter_mem hU hB)
    have h1 : ∀ᵐ x, x ∈ V → DifferentiableWithinAt ℝ ψ V x :=
      by
        rcases hψ with hψ | hψ
        · exact (hψ.mono fun x hx => (hVU hx).1).ae_differentiableWithinAt_of_mem
        have ha : MonotoneOn (-ψ) V := (hψ.mono fun x hx => (hVU hx).1).neg
        filter_upwards [ha.ae_differentiableWithinAt_of_mem] with x hx h
        simpa using (hx h).neg
    have h2 : 0 < volume V := hVo.measure_pos volume ⟨_, hV⟩
    obtain ⟨c, hc, hc'⟩ := (frequently_ae_mem_iff.2 h2.ne').and_eventually h1 |>.exists
    exact ⟨c, (hVU hc).2, (hc' hc).differentiableAt (hVo.mem_nhds hc)⟩
  have hx : ∀ᶠ x in 𝓝 (r₀ i), HasDerivAt (φ i)
      (deriv ψ c * fderiv ℝ H (ρ (x, c)) (Pi.single i 1) / fderiv ℝ G (Φ (ρ (x, c))) (Pi.single i 1)) x := by
    filter_upwards [hA] with x hxA
    obtain ⟨h1, -, h2, h3, h4, h5, -, h6⟩ := hAB hxA hcB
    simp only at h1
    set y := Y (x, c)
    have hr : ρ (x, c) = plane r₀ i j (x, y) := rfl
    have hri : ρ (x, c) i = x := by rw [hr, plane_apply hij]; simp
    rw [hri] at h6
    have k1 : HasDerivAt (fun x' : ℝ => plane r₀ i j (x', y)) (Pi.single i 1) x := by
      have := ((((hasDerivAt_id x).sub_const (r₀ i)).smul_const (Pi.single i (1 : ℝ) : ι → ℝ)).const_add r₀).add_const
        ((y - r₀ j) • Pi.single j (1 : ℝ))
      simpa [plane] using this
    have k2 : HasDerivAt (fun x' => ψ (H (plane r₀ i j (x', y))))
        (deriv ψ c * fderiv ℝ H (ρ (x, c)) (Pi.single i 1)) x := by
      have k3 := (h3.differentiableAt hk0).hasFDerivAt.comp_hasDerivAt x k1
      refine HasDerivAt.comp x ?_ k3
      change HasDerivAt ψ _ (H (ρ (x, c)))
      rw [h1]; exact hc.hasDerivAt
    let γ (z : ℝ) : ι → ℝ := Φ (ρ (x, c)) + (z - φ i x) • Pi.single i 1
    have hγ0 : γ (φ i x) = Φ (ρ (x, c)) := by simp [γ]
    have k4 : ∀ x', Φ (plane r₀ i j (x', y)) = γ (φ i x') := fun x' => by
      ext k
      rcases eq_or_ne k i with rfl | hk
      · simp only [Φ, γ, hr, Pi.add_apply, plane_apply hij]; simp
      · simp only [Φ, γ, hr, Pi.add_apply, plane_apply hij]; simp [hk]
    have k5 : HasDerivAt (G ∘ γ) (fderiv ℝ G (Φ (ρ (x, c))) (Pi.single i 1)) (φ i x) := by
      have k6 : HasDerivAt γ (Pi.single i 1) (φ i x) := by
        have := (((hasDerivAt_id (φ i x)).sub_const (φ i x)).smul_const (Pi.single i (1 : ℝ) : ι → ℝ)).const_add
          (Φ (ρ (x, c)))
        simpa [γ] using this
      have k7 : HasFDerivAt G (fderiv ℝ G (Φ (ρ (x, c)))) (γ (φ i x)) := by
        rw [hγ0]; exact (h4.differentiableAt hk0).hasFDerivAt
      exact k7.comp_hasDerivAt (φ i x) k6
    refine HasDerivAt.of_comp_left h6 k5 k2 h5 ?_
    have k8 : Tendsto (fun x' : ℝ => plane r₀ i j (x', y)) (𝓝 x) (𝓝 (ρ (x, c))) := k1.continuousAt
    filter_upwards [k8.eventually h2] with x' hx'
    rw [Function.comp_apply, Function.comp_apply, ← k4]; exact hx'
  obtain ⟨-, a1, -, a3, a4, a5, a6, -⟩ := hAB hA.self_of_nhds hcB
  have b1 : ContDiffAt ℝ m (fun x : ℝ => ρ (x, c)) (r₀ i) :=
    (ContDiffAt.comp (g := ρ) (r₀ i) a1 (by fun_prop)).of_le (by exact_mod_cast hm.le)
  have b2 : ContDiffAt ℝ m (fun x : ℝ => fderiv ℝ H (ρ (x, c)) (Pi.single i 1)) (r₀ i) :=
    ((ContDiffAt.comp (g := fderiv ℝ H) (r₀ i) (a3.fderiv_right (m := m) hm2) b1)).clm_apply contDiffAt_const
  have b3 : ContDiffAt ℝ m (fun x : ℝ => fderiv ℝ G (Φ (ρ (x, c))) (Pi.single i 1)) (r₀ i) :=
    (ContDiffAt.comp (g := fderiv ℝ G) (r₀ i) (a4.fderiv_right (m := m) hm2)
      (ContDiffAt.comp (g := Φ) (r₀ i) a6 b1)).clm_apply contDiffAt_const
  have b4 := ((contDiffAt_const (c := deriv ψ c)).mul b2).div b3 a5
  rw [Nat.cast_add, Nat.cast_one]
  refine (contDiffAt_succ_iff_hasFDerivAt (n := m)).2 ⟨fun x => ContinuousLinearMap.toSpanSingleton ℝ _,
    ⟨_, hx, fun x hx => hx.hasFDerivAt⟩, ?_⟩
  exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).contDiff.contDiffAt.comp (r₀ i) b4

/-- The same argument on a new level at each step gives all the available derivatives. -/
theorem contDiffAt_separated [Nontrivial ι] {k : ℕ} (hk : 2 ≤ k) {H G : (ι → ℝ) → ℝ} {φ : ι → ℝ → ℝ} {ψ : ℝ → ℝ}
    {r₀ : ι → ℝ}
    (hH : ContDiffAt ℝ k H r₀) (hG : ContDiffAt ℝ k G fun i => φ i (r₀ i))
    (hH' : ∀ i, fderiv ℝ H r₀ (Pi.single i 1) ≠ 0) (hG' : ∀ i, fderiv ℝ G (fun i => φ i (r₀ i)) (Pi.single i 1) ≠ 0)
    {U : Set ℝ} (hU : U ∈ 𝓝 (H r₀)) (hψ : MonotoneOn ψ U ∨ AntitoneOn ψ U)
    (heq : ∀ᶠ r in 𝓝 r₀, G (fun i => φ i (r i)) = ψ (H r)) (hφ : ∀ i, ∀ᶠ x in 𝓝 (r₀ i), ContinuousAt (φ i) x) (i : ι) :
    ContDiffAt ℝ k (φ i) (r₀ i) := by
  have h0 : ∀ i, ContDiffAt ℝ (0 : ℕ) (φ i) (r₀ i) := fun i =>
    contDiffAt_zero.2 ⟨_, hφ i, fun x hx => ContinuousAt.continuousWithinAt hx⟩
  suffices ∀ m : ℕ, m ≤ k → ∀ i, ContDiffAt ℝ m (φ i) (r₀ i) from this k le_rfl i
  intro m
  induction m with
  | zero => exact fun _ => h0
  | succ m ih =>
    intro hm i
    obtain ⟨j, hj⟩ := exists_ne i
    exact contDiffAt_separated_succ hk hm hH hG hH' hG' hU hψ heq (ih (by omega)) hj.symm

end PseudoRiemannian.ChronologicalIso
