/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.ChronologicalIso.Quadratic

/-!
# The local chronology theorem

Only the sign of the interval is compared. In particular the argument works
for the restriction of a chronological relation to a sufficiently small
neighborhood, without any assertion about globally null-related events.
-/

@[expose] public section

namespace PseudoRiemannian.ChronologicalIso

universe u

open Filter Set Topology Module
open scoped ContDiff

variable {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {W' : Type u} [NormedAddCommGroup W'] [NormedSpace ℝ W']
  {σ : W → W → ℝ} {τ : W' → W' → ℝ} {p : W} {f : OpenPartialHomeomorph W W'}

/-- A negative direction with positive definite orthogonal complement. -/
def Lorentz (B : W →L[ℝ] W →L[ℝ] ℝ) : Prop :=
  ∃ a, B a a < 0 ∧ ∀ v ≠ 0, B a v = 0 → 0 < B v v

theorem Lorentz.spatial {B : W →L[ℝ] W →L[ℝ] ℝ} (h : Lorentz B) (hn : 3 ≤ finrank ℝ W) :
    ∃ w, 0 < B w w := by
  obtain ⟨a,-,ha⟩ := h
  have e : (B a).toLinearMap.ker ≠ ⊥ := fun eq => by
    have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp eq)
    rw [finrank_self] at hle
    omega
  obtain ⟨w,hw,hw'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot e
  exact ⟨w, ha w hw' hw⟩

theorem map_null {k : ℕ} (C : Cones k σ f.source) (C' : Cones k τ f.target)
    (h : ∀ x ∈ f.source, ∀ y ∈ f.source, σ x y < 0 ↔ τ (f x) (f y) < 0)
    {x y : W} (hx : x ∈ f.source) (hy : y ∈ f.source) (e : σ x y = 0) : τ (f x) (f y) = 0 := by
  rcases eq_or_ne x y with rfl | hne
  · exact C'.diag _ (f.map_source hx)
  refine le_antisymm (le_of_not_gt fun ht => ?_) (not_lt.mp fun ht => e.not_lt ((h _ hx _ hy).mpr ht))
  have ht' := (C'.partial (f.map_source hx) (f.map_source hy)).continuousAt.comp (f.continuousAt hx)
  have m : IsLocalMin (fun z => σ z y) x := by
    filter_upwards [f.open_source.eventually_mem hx, ht'.eventually (eventually_gt_nhds ht)] with z hz hz'
    exact e.le.trans (not_lt.mp fun lt => (not_lt.mpr (le_of_lt hz')) ((h _ hz _ hy).mp lt))
  exact ((C.nonzero _ hx _ hy).mpr hne) m.fderiv_eq_zero

/-- Equality on the boundary follows from equality of the open timelike sets. -/
theorem matches_of_neg {k : ℕ} (C : Cones k σ f.source) (C' : Cones k τ f.target)
    (h : ∀ x ∈ f.source, ∀ y ∈ f.source, σ x y < 0 ↔ τ (f x) (f y) < 0) : Matches f σ τ := by
  have h' : ∀ x ∈ f.target, ∀ y ∈ f.target, τ x y < 0 ↔ σ (f.symm x) (f.symm y) < 0 := by
    intro x hx y hy
    rw [h _ (f.map_target hx) _ (f.map_target hy), f.right_inv hx, f.right_inv hy]
  intro x hx y hy
  refine ⟨map_null C C' h hx hy, fun e => ?_⟩
  simpa only [f.left_inv hx, f.left_inv hy] using
    map_null (f := f.symm) C' C h' (f.map_source hx) (f.map_source hy) e

/-- The timelike (either orientation) relation agrees in the two charts. -/
def SameSign (f : W → W') (σ : W → W → ℝ) (τ : W' → W' → ℝ) (p : W) : Prop :=
  ∀ᶠ z in 𝓝 (p,p), σ z.1 z.2 < 0 ↔ τ (f z.1) (f z.2) < 0

variable [FiniteDimensional ℝ W] [FiniteDimensional ℝ W']

theorem regular (S : IntervalAt σ p) (T : IntervalAt τ (f p)) (hs : Lorentz (hessian σ p))
    (hn : 3 ≤ finrank ℝ W) (he : finrank ℝ W' = finrank ℝ W) (hp : p ∈ f.source)
    (h : SameSign f σ τ p) : ContDiffAt ℝ ∞ f p := by
  refine contDiffAt_infty.mpr fun n => ?_
  obtain ⟨U,hU,hc⟩ := S.cones hn (k := n + 2) (by omega)
  obtain ⟨V,hV,hc'⟩ := T.cones (by omega) (k := n + 2) (by omega)
  obtain ⟨B,hB,hb⟩ := square_nhds h
  obtain ⟨D,hD,ho,hd⟩ := mem_nhds_iff.mp
    (inter_mem hB (inter_mem hU ((f.continuousAt hp).preimage_mem_nhds hV)))
  let g := f.restrOpen D ho
  have h1 : Cones (n + 2) σ g.source := hc _ g.open_source fun _ hx => (hD hx.2).2.1
  have h2 : Cones (n + 2) τ g.target := hc' _ g.open_target fun y hy => by
    have m : g (g.symm y) ∈ V := (hD (g.map_target hy).2).2.2
    rwa [g.right_inv hy] at m
  have hg : Matches g σ τ :=
    matches_of_neg h1 h2 fun x hx y hy => hb x (hD hx.2).1 y (hD hy.2).1
  have hgp : p ∈ g.source := ⟨hp,hd⟩
  obtain ⟨w,hw⟩ := hs.spatial hn
  obtain ⟨v,hv,-⟩ := hs
  have hcne := S.cone_nonempty hn hv hw (g.open_source.mem_nhds hgp)
  exact (hg.contDiffAt h1 h2 (d := finrank ℝ W - 1) (by omega) (by omega) (by omega) hgp hcne).of_le
    (by exact_mod_cast (by omega : n ≤ n + 2))

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ W'] in
theorem compare_sign {g : W → W'} (S : IntervalAt σ p)
    (sm : ContDiffAt ℝ 2 (Function.uncurry τ) (g p,g p))
    (diag : ∀ᶠ y in 𝓝 (g p), τ y y = 0)
    (symm : ∀ᶠ z in 𝓝 (g p,g p), τ z.1 z.2 = τ z.2 z.1)
    (hg : ContDiffAt ℝ 2 g p) (h : SameSign g σ τ p) (v : W) :
    (hessian σ p v v < 0 → hessian τ (g p) (fderiv ℝ g p v) (fderiv ℝ g p v) ≤ 0) ∧
    (0 < hessian σ p v v → 0 ≤ hessian τ (g p) (fderiv ℝ g p v) (fderiv ℝ g p v)) := by
  let c (t : ℝ) := p + t • v
  have hc : ContDiffAt ℝ 2 c 0 := by unfold c; fun_prop
  have hc0 : c 0 = p := by simp [c]
  have hd : HasDerivAt c v 0 := by simpa [c] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p
  have t : Tendsto c (𝓝[>] 0) (𝓝 p) := by
    simpa only [hc0] using hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have h1 := (t.prodMk_nhds (tendsto_const_nhds (x := p))).eventually h
  have h2 := S.limit v
  have ht : ContDiffAt ℝ 2 (fun y => τ y (g p)) (g p) :=
    ContDiffAt.comp (g := Function.uncurry τ) (f := fun y => (y,g p)) _ sm
      (contDiffAt_id.prodMk contDiffAt_const)
  have h3 := quadratic_limit ht diag.self_of_nhds (normal_diag_of sm diag symm).self_of_nhds
    (c := g ∘ c) (ContDiffAt.comp _ (by rw [hc0]; exact hg) hc) (by rw [Function.comp_apply, hc0])
    (HasFDerivAt.comp_hasDerivAt (l := g) 0 (by rw [hc0]; exact (hg.differentiableAt two_ne_zero).hasFDerivAt) hd)
  have e : ∀ᶠ s : ℝ in 𝓝[>] 0, σ (c s) p / s ^ 2 < 0 ↔ τ (g (c s)) (g p) / s ^ 2 < 0 := by
    filter_upwards [h1, self_mem_nhdsWithin] with s hs hs'
    have hpos := pow_pos (show 0 < s from hs') 2
    rw [div_lt_iff₀ hpos, div_lt_iff₀ hpos, zero_mul]
    exact hs
  constructor
  · intro hv
    have := le_of_tendsto h3 ((e.and (h2.eventually (eventually_lt_nhds
      (div_neg_of_neg_of_pos hv two_pos)))).mono fun _ hz => (hz.1.mp hz.2).le)
    unfold hessian normal
    linarith
  · intro hv
    have := ge_of_tendsto h3 ((e.and (h2.eventually (eventually_gt_nhds
      (div_pos hv two_pos)))).mono fun _ hz => not_lt.mp fun hlt => hz.2.not_gt (hz.1.mpr hlt))
    unfold hessian normal
    linarith

end PseudoRiemannian.ChronologicalIso
