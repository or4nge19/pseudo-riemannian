/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.ChronologicalIso.Conformal

/-!
# Hawking–King–McCarthy–Malament, strongly causal case

We use the Alexandrov basis formulation of strong causality and describe
the local Lorentzian geometry by a signed squared interval. In a convex
normal neighborhood this is the radial quadric of the logarithm, negated
if the signature convention is positive on timelike vectors. Only its
germ at the diagonal matters. No global closedness of the causal relation
or existence of a global time function is required.
-/

@[expose] public section

namespace PseudoRiemannian.ChronologicalIso

universe u

open Manifold Filter Topology Set Module
open scoped ContDiff

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {R : M → M → Prop} {S : N → N → Prop}

/-- Chronological diamonds are neighborhoods of their points and form
a basis. This is the topological formulation of strong causality. -/
structure DiamondBasis (R : M → M → Prop) : Prop where
  nhds : ∀ a p b, R a p → R p b → ∀ᶠ x in 𝓝 p, R a x ∧ R x b
  basis : ∀ p, ∀ U ∈ 𝓝 p, ∃ a b, R a p ∧ R p b ∧ ∀ x, R a x → R x b → x ∈ U

theorem DiamondBasis.continuous (r : DiamondBasis R) (s : DiamondBasis S)
    (f : M ≃ N) (h : ∀ x y, R x y ↔ S (f x) (f y)) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun p U hU => ?_
  obtain ⟨a,b,ha,hb,hu⟩ := s.basis _ U hU
  obtain ⟨a,rfl⟩ := f.surjective a
  obtain ⟨b,rfl⟩ := f.surjective b
  change ∀ᶠ x in 𝓝 p, f x ∈ U
  filter_upwards [r.nhds a p b ((h _ _).mpr ha) ((h _ _).mpr hb)] with x hx
  exact hu _ ((h _ _).mp hx.1) ((h _ _).mp hx.2)

variable {W W' : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ W H} {J : ModelWithCorners ℝ W' H'}
  [ChartedSpace H M] [ChartedSpace H' N]

/-- A signed squared interval in the chart at x. The diagonal Hessian is
twice the metric, in the convention with negative timelike square. -/
structure WorldFunction (I : ModelWithCorners ℝ W H) (R : M → M → Prop) (Q : M → W → ℝ)
    (x : M) (σ : W → W → ℝ) : Prop extends IntervalAt σ (extChartAt I x x) where
  signature : Lorentz (hessian σ (extChartAt I x x))
  metric : ∀ v, hessian σ (extChartAt I x x) v v = 2 * Q x v
  timelike : ∀ᶠ z in 𝓝 (extChartAt I x x, extChartAt I x x),
    σ z.1 z.2 < 0 ↔ R ((extChartAt I x).symm z.1) ((extChartAt I x).symm z.2) ∨
      R ((extChartAt I x).symm z.2) ((extChartAt I x).symm z.1)

/-- Local interval formulation. The quadratic form Q is evaluated on
vectors in the chart at their own base point, as in mfderiv. -/
def HasIntervals (I : ModelWithCorners ℝ W H) (R : M → M → Prop) (Q : M → W → ℝ) : Prop :=
  ∀ x, ∃ σ, WorldFunction I R Q x σ

variable [I.Boundaryless] [J.Boundaryless]
  {Q : M → W → ℝ} {P : N → W' → ℝ}

/-- The extended chart as an open partial homeomorphism. -/
noncomputable def coords (I : ModelWithCorners ℝ W H) [I.Boundaryless] (x : M) :
    OpenPartialHomeomorph M W := (chartAt H x).transHomeomorph I.toHomeomorph

theorem coords_mem (I : ModelWithCorners ℝ W H) [I.Boundaryless] (x : M) :
    x ∈ (coords I x).source := mem_chart_source H x

variable [FiniteDimensional ℝ W] [FiniteDimensional ℝ W']

omit [I.Boundaryless] in
/-- Construct the interval data from the infinitesimal squared interval.
One test curve per tangent vector suffices, for instance a radial geodesic. -/
theorem WorldFunction.of_curves {x : M} {σ : W → W → ℝ}
    (sm : ContDiffAt ℝ ∞ (Function.uncurry σ) (extChartAt I x x, extChartAt I x x))
    (diag : ∀ᶠ y in 𝓝 (extChartAt I x x), σ y y = 0)
    (symm : ∀ᶠ z in 𝓝 (extChartAt I x x, extChartAt I x x), σ z.1 z.2 = σ z.2 z.1)
    (sig : ∃ a, Q x a < 0 ∧ ∀ v ≠ 0, Q x (a + v) = Q x (a - v) → 0 < Q x v)
    (lim : ∀ v : W, ∃ c : ℝ → W, ContDiffAt ℝ 2 c 0 ∧ c 0 = extChartAt I x x ∧
      HasDerivAt c v 0 ∧ Tendsto (fun t : ℝ => σ (c t) (extChartAt I x x) / t ^ 2)
      (𝓝[>] 0) (𝓝 (Q x v)))
    (ord : ∀ᶠ z in 𝓝 (extChartAt I x x, extChartAt I x x),
      σ z.1 z.2 < 0 ↔ R ((extChartAt I x).symm z.1) ((extChartAt I x).symm z.2) ∨
        R ((extChartAt I x).symm z.2) ((extChartAt I x).symm z.1)) :
    WorldFunction I R Q x σ := by
  let p := extChartAt I x x
  let D := hessian σ p
  have h : ContDiffAt ℝ 2 (fun y => σ y p) p :=
    ContDiffAt.comp (g := Function.uncurry σ) (f := fun y => (y,p)) p (sm.of_le (by simp))
      (contDiffAt_id.prodMk contDiffAt_const)
  have hs : ∀ v w, D v w = D w v := fun v w => h.isSymmSndFDerivAt (by simp) v w
  have e : ∀ v, D v v = 2 * Q x v := fun v => by
    obtain ⟨c,hc,hc0,hv,hl⟩ := lim v
    have he : D v v / 2 = Q x v := tendsto_nhds_unique
      (quadratic_limit h diag.self_of_nhds (normal_diag_of (sm.of_le (by simp)) diag symm).self_of_nhds
        hc hc0 hv) hl
    linarith
  obtain ⟨a,ha,hv⟩ := sig
  have hl : Lorentz D := by
    refine ⟨a, by rw [e]; linarith, fun v hne h0 => ?_⟩
    have hp := hv v hne (by
      have h1 := e (a + v)
      have h2 := e (a - v)
      simp only [map_add, map_sub, add_apply, sub_apply, hs v a, h0] at h1 h2
      linarith)
    rw [e]; linarith
  exact ⟨⟨sm,diag,symm,hl.nonsingular hs⟩,hl,e,ord⟩

omit [I.Boundaryless] in
/-- Construct the interval data from the infinitesimal squared interval.
This only requires limits along straight lines in the chart. -/
theorem WorldFunction.of_limit {x : M} {σ : W → W → ℝ}
    (sm : ContDiffAt ℝ ∞ (Function.uncurry σ) (extChartAt I x x, extChartAt I x x))
    (diag : ∀ᶠ y in 𝓝 (extChartAt I x x), σ y y = 0)
    (symm : ∀ᶠ z in 𝓝 (extChartAt I x x, extChartAt I x x), σ z.1 z.2 = σ z.2 z.1)
    (sig : ∃ a, Q x a < 0 ∧ ∀ v ≠ 0, Q x (a + v) = Q x (a - v) → 0 < Q x v)
    (lim : ∀ v : W, Tendsto (fun t : ℝ => σ (extChartAt I x x + t • v) (extChartAt I x x) / t ^ 2)
      (𝓝[>] 0) (𝓝 (Q x v)))
    (ord : ∀ᶠ z in 𝓝 (extChartAt I x x, extChartAt I x x),
      σ z.1 z.2 < 0 ↔ R ((extChartAt I x).symm z.1) ((extChartAt I x).symm z.2) ∨
        R ((extChartAt I x).symm z.2) ((extChartAt I x).symm z.1)) :
    WorldFunction I R Q x σ := by
  refine of_curves sm diag symm sig (fun v => ?_) ord
  exact ⟨fun t => extChartAt I x x + t • v, by fun_prop, by simp,
    by simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add (extChartAt I x x), lim v⟩

theorem in_charts (A : HasIntervals I R Q) (B : HasIntervals J S P)
    (hn : 3 ≤ finrank ℝ W) (he : finrank ℝ W' = finrank ℝ W)
    (f : M ≃ₜ N) (h : ∀ x y, R x y ↔ S (f x) (f y)) (x : M) :
    ContMDiffAt I J ∞ f x ∧ ∃ c : ℝ, 0 < c ∧ ∀ v, P (f x) (mfderiv I J f x v) = c * Q x v := by
  obtain ⟨σ,hσ⟩ := A x
  obtain ⟨τ,hτ⟩ := B (f x)
  let a := coords I x
  let b := coords J (f x)
  let p := a x
  let g := (a.symm.transHomeomorph f).trans b
  have hx : x ∈ a.source := coords_mem I x
  have hy : f x ∈ b.source := coords_mem J (f x)
  have hp : a.symm p = x := a.left_inv hx
  have hgp : g p = b (f x) := congrArg (fun y => b (f y)) hp
  have hm : p ∈ g.source := ⟨a.map_source hx, show f (a.symm p) ∈ b.source by rwa [hp]⟩
  have hg : Tendsto g (𝓝 p) (𝓝 (b (f x))) := by simpa only [hgp] using (g.continuousAt hm).tendsto
  have eq : ∀ᶠ y in 𝓝 p, b.symm (g y) = f (a.symm y) := by
    filter_upwards [g.open_source.eventually_mem hm] with y hy using b.left_inv hy.2
  have rel : SameSign g σ τ p := by
    have ts : ∀ᶠ z in 𝓝 (p,p), σ z.1 z.2 < 0 ↔
        R (a.symm z.1) (a.symm z.2) ∨ R (a.symm z.2) (a.symm z.1) := hσ.timelike
    have tt : ∀ᶠ z in 𝓝 (b (f x),b (f x)), τ z.1 z.2 < 0 ↔
        S (b.symm z.1) (b.symm z.2) ∨ S (b.symm z.2) (b.symm z.1) := hτ.timelike
    filter_upwards [ts, ((hg.comp continuousAt_fst.tendsto).prodMk_nhds
      (hg.comp continuousAt_snd.tendsto)).eventually tt, eq.prod_nhds eq] with ⟨u,v⟩ hu hv e
    exact hu.trans ((or_congr ((h _ _).trans (by simp only [Function.comp_apply, e.1, e.2]))
      ((h _ _).trans (by simp only [Function.comp_apply, e.1, e.2]))).trans hv.symm)
  obtain ⟨reg, -, c, hc, hc'⟩ := local_hkmm (f := g) (p := p) (τ := τ) hσ.toIntervalAt
    (by rw [hgp]; exact hτ.toIntervalAt) hσ.signature (by rw [hgp]; exact hτ.signature) hn he hm rel
  have sm : ContMDiffAt I J ∞ f x := contMDiffAt_iff.mpr
    ⟨f.continuous.continuousAt, reg.contDiffWithinAt⟩
  have hd : HasFDerivAt g (show W →L[ℝ] W' from mfderiv I J f x) p := by
    have e := (sm.mdifferentiableAt (by simp)).hasMFDerivAt.2
    rw [I.range_eq_univ, hasFDerivWithinAt_univ] at e
    exact e
  refine ⟨sm,c,hc,fun v => ?_⟩
  have e := hc' v
  rw [hgp, hd.fderiv] at e
  have e' : 2 * P (f x) (mfderiv I J f x v) = c * (2 * Q x v) :=
    (hτ.metric _).symm.trans (e.trans (congrArg (c * ·) (hσ.metric v)))
  linarith

/-- Hawking–King–McCarthy–Malament for strongly causal spacetimes of equal
dimension at least three. The input is just a bijection of events and the
equivalence for strict chronology. The factor multiplies the metric itself. -/
theorem hkmm (A : HasIntervals I R Q) (B : HasIntervals J S P)
    (r : DiamondBasis R) (s : DiamondBasis S)
    (hn : 3 ≤ finrank ℝ W) (he : finrank ℝ W' = finrank ℝ W)
    (f : M ≃ N) (h : ∀ x y, R x y ↔ S (f x) (f y)) :
    ContMDiff I J ∞ f ∧ ContMDiff J I ∞ f.symm ∧
    ∃ Ω : M → ℝ, (∀ x, 0 < Ω x) ∧ ∀ x v, P (f x) (mfderiv I J f x v) = Ω x * Q x v := by
  have h' : ∀ x y, S x y ↔ R (f.symm x) (f.symm y) := fun x y => by
    rw [h, f.apply_symm_apply, f.apply_symm_apply]
  let g : M ≃ₜ N := ⟨f, r.continuous s f h, s.continuous r f.symm h'⟩
  have forward := in_charts A B hn he g h
  have backward := in_charts B A (by omega) he.symm g.symm h'
  choose Ω pos eq using fun x => (forward x).2
  exact ⟨fun x => (forward x).1, fun x => (backward x).1, Ω, pos, eq⟩

end PseudoRiemannian.ChronologicalIso
