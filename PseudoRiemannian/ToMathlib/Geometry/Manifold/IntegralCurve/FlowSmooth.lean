/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.IntegralCurve.Flow
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.IntegralCurve.LocalFlow

/-!
# Smooth dependence of the flow of a complete vector field

The flow `(t, x) ↦ φ_t x` of a complete vector field of class `C^n` (`1 ≤ n ≤ ∞`) on a Hausdorff
boundaryless manifold modelled on a Banach space is jointly `C^n`
(`IsMComplete.contMDiffAt_uncurry_flow`), and its time-`t` maps form a one-parameter group of
`C^n` diffeomorphisms (`IsMComplete.flowDiffeomorph`). By uniqueness of integral curves the flow
agrees near `{0} × M` with the smooth local flow `exists_contMDiffOn_isMIntegralCurveOn`, so it is
jointly `C^n` there (`IsMComplete.exists_forall_contMDiffAt_uncurry_flow`); the connectedness
("clopen") argument on `ℝ` with the group law makes every time-`t` map `C^n`
(`IsMComplete.contMDiffAt_flow`), and `φ (t, x) = φ_{t₀} (φ (t - t₀, x))` transports joint
smoothness from `{0} × M` to every time.

## Main statements

* `IsMComplete.exists_forall_contMDiffAt_uncurry_flow`: joint smoothness near `{0} × M`.
* `IsMComplete.eventually_forall_contMDiffAt_flow`: locally uniform smooth dependence on the
  initial point.
* `IsMComplete.contMDiffAt_flow`, `IsMComplete.contMDiff_flow_apply`: **every time-`t` flow map is
  `C^n`**.
* `IsMComplete.flowDiffeomorph`: **the flow as a one-parameter group of `C^n` diffeomorphisms**.
* `IsMComplete.mfderiv_flow_apply_generator`: the flow preserves its generator.
* `IsMComplete.contMDiffAt_uncurry_flow`, `IsMComplete.contMDiff_uncurry_flow`: **joint
  smoothness of the flow**.

## Provenance

Port of the complete-field API of AutoFormalizer (`Axiomatic_AI`, Apache 2.0),
`Noether/Mathlib/Geometry/Manifold/IntegralCurve/FlowSmooth.lean` at commit `e6a5f970` (Lean
v4.33.0, Mathlib `c92631ba`): `eventually_forall_contMDiffAt_flow` (generalized from `n : ℕ` to
`n : ℕ∞`), `contMDiffAt_flow`, `contMDiff_flow_apply`, `flowDiffeomorph`, `flowDiffeomorph_apply`,
`mfderiv_flow_apply_generator`, `contMDiffAt_uncurry_flow`, `contMDiff_uncurry_flow`. Pin
adaptations: module system; the proofs are re-routed through the local flow of
`IntegralCurve/LocalFlow` (which works without completeness) instead of the origin's
identification of each orbit's chart representative with `ODE.localFlow` (the hinge lemma
`picardFunctional_extChartAt_flow_eq_zero`) and the time-rescaling suspension of the complete field
on `ℝ × M` (`VectorField.prod`, `VectorField.timeSmulSuspension`,
`IsMComplete.timeSmulSuspension`, `flow_timeSmulSuspension`), which are therefore not ported: the
suspension now runs once, in the model space (`ContDiffOn.exists_contDiffOn_isIntegralCurveOn`).
The clopen argument of `contMDiffAt_flow` and the proof of `mfderiv_flow_apply_generator` are the
origin's. Not ported: the variational-equation section (`contMDiffAt_mfderiv_flow`,
`hasDerivAt_fderiv_of_eventually_hasDerivAt`, `hasDerivAt_fderiv_extChartAt_flow`), which no target
here uses.
-/

@[expose] public section

open Set Function Filter
open scoped Manifold Topology ContDiff

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {v : (x : M) → TangentSpace I x}

namespace IsMComplete

variable [BoundarylessManifold I M] [CompleteSpace E] [T2Space M] {n : ℕ∞} [IsManifold I n M]

/-- **The flow of a complete `C^n` vector field is jointly `C^n` near `{0} × M`**: by uniqueness of
integral curves it agrees there with the smooth local flow. -/
theorem exists_forall_contMDiffAt_uncurry_flow (hc : IsMComplete v) (hn : 1 ≤ n)
    (hv : CMDiff n (T% v)) (x₀ : M) :
    ∃ ε > (0 : ℝ), ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧ ∀ q ∈ Ioo (-ε) ε ×ˢ U,
      ContMDiffAt (𝓘(ℝ).prod I) I n (fun q : ℝ × M ↦ hc.flow q.1 q.2) q := by
  have hv1 : CMDiff 1 (T% v) := hv.of_le (by exact_mod_cast hn)
  obtain ⟨ε, hε, U, hUo, hx₀U, F, hF, hF0, hFc⟩ :=
    exists_contMDiffOn_isMIntegralCurveOn hn (Eventually.of_forall fun y ↦ hv y)
  have heq : EqOn (fun q : ℝ × M ↦ hc.flow q.1 q.2) F (Ioo (-ε) ε ×ˢ U) := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (t₀ := 0)
      ⟨neg_lt_zero.2 hε, hε⟩ hv1 ((hc.isMIntegralCurve_flow y).isMIntegralCurveOn _) (hFc y hy)
      (by rw [hc.flow_zero, hF0]) ht
  refine ⟨ε, hε, U, hUo, hx₀U, fun q hq ↦ ?_⟩
  have hD : Ioo (-ε) ε ×ˢ U ∈ 𝓝 q := (isOpen_Ioo.prod hUo).mem_nhds hq
  exact (hF.contMDiffAt hD).congr_of_eventuallyEq (eventuallyEq_of_mem hD heq)

/-- **Smooth dependence of the flow on initial conditions, locally uniformly**: for a complete
`C^n` vector field (`1 ≤ n ≤ ∞`) there is, at each point, a time window `(-ε, ε)` and a
neighbourhood on which every time-`t` flow map is `C^n`. -/
theorem eventually_forall_contMDiffAt_flow (hc : IsMComplete v) (hn : 1 ≤ n)
    (hv : CMDiff n (T% v)) (x₀ : M) :
    ∃ ε > (0 : ℝ), ∀ᶠ y in 𝓝 x₀, ∀ t ∈ Ioo (-ε) ε,
      ContMDiffAt I I n (fun x => hc.flow t x) y := by
  obtain ⟨ε, hε, U, hUo, hx₀U, h⟩ := hc.exists_forall_contMDiffAt_uncurry_flow hn hv x₀
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hUo.mem_nhds hx₀U] with y hy t ht
  exact (h (t, y) ⟨ht, hy⟩).comp y (contMDiffAt_const.prodMk contMDiffAt_id)

/-- **The time-`t` flow map of a complete `C^n` vector field is `C^n`, for every `t`** and every
order `1 ≤ n ≤ ∞` — smooth dependence on initial conditions, globalized in time by the
connectedness ("clopen") argument on `ℝ` from the group law. -/
theorem contMDiffAt_flow (hc : IsMComplete v) (hn : 1 ≤ n) (hv : CMDiff n (T% v)) (t : ℝ)
    (x₀ : M) : ContMDiffAt I I n (fun x => hc.flow t x) x₀ := by
  have hv1 : CMDiff 1 (T% v) := hv.of_le (by exact_mod_cast hn)
  set A : Set ℝ := {s : ℝ | ContMDiffAt I I n (fun x => hc.flow s x) x₀} with hA
  have key : ∀ s : ℝ, ∃ η > (0:ℝ),
      ∀ s' : ℝ, |s' - s| < η → s' ∈ A → ∀ u : ℝ, |u - s| < η → u ∈ A := by
    intro s
    obtain ⟨ε, hε, Hy⟩ := hc.eventually_forall_contMDiffAt_flow hn hv (hc.flow s x₀)
    obtain ⟨W, hWsub, hWopen, hWmem⟩ := mem_nhds_iff.mp Hy
    have hpre : (fun u : ℝ => hc.flow u x₀) ⁻¹' W ∈ 𝓝 s :=
      (hc.continuous_flow x₀).continuousAt.preimage_mem_nhds (hWopen.mem_nhds hWmem)
    obtain ⟨η₀, hη₀, hη₀sub⟩ := Metric.mem_nhds_iff.mp hpre
    refine ⟨min η₀ (ε/2), lt_min hη₀ (by linarith), fun s' hs' hs'A u hu => ?_⟩
    have hs'W : hc.flow s' x₀ ∈ W := by
      refine hη₀sub ?_
      rw [Metric.mem_ball, Real.dist_eq]
      exact lt_of_lt_of_le hs' (min_le_left _ _)
    have hus' : u - s' ∈ Ioo (-ε) ε := by
      have h1 : |u - s| < ε/2 := lt_of_lt_of_le hu (min_le_right _ _)
      have h2 : |s' - s| < ε/2 := lt_of_lt_of_le hs' (min_le_right _ _)
      rw [abs_lt] at h1 h2
      constructor <;> [linarith [h1.1, h2.2]; linarith [h1.2, h2.1]]
    have hcomp : ContMDiffAt I I n (fun x => hc.flow (u - s') x) (hc.flow s' x₀) :=
      hWsub hs'W (u - s') hus'
    have hres : ContMDiffAt I I n (fun x => hc.flow (u - s') (hc.flow s' x)) x₀ :=
      ContMDiffAt.comp (I' := I) x₀ hcomp hs'A
    have heqf : (fun x => hc.flow (u - s') (hc.flow s' x)) = (fun x => hc.flow u x) := by
      funext x
      rw [← hc.flow_add hv1]
      congr 1
      ring
    rwa [heqf] at hres
  have h0A : (0:ℝ) ∈ A := by
    show ContMDiffAt I I n (fun x => hc.flow 0 x) x₀
    have hid0 : (fun x => hc.flow 0 x) = fun x : M => x := funext hc.flow_zero
    rw [hid0]
    exact contMDiffAt_id
  have hopen : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro s hs
    obtain ⟨η, hη, Hstep⟩ := key s
    refine Filter.mem_of_superset (Metric.ball_mem_nhds s hη) (fun u hu => ?_)
    rw [Metric.mem_ball, Real.dist_eq] at hu
    exact Hstep s (by simpa using hη) hs u hu
  have hclosed : IsClosed A := by
    rw [← closure_subset_iff_isClosed]
    intro s hs
    obtain ⟨η, hη, Hstep⟩ := key s
    obtain ⟨s', hs'mem, hs'A⟩ := mem_closure_iff_nhds.mp hs _ (Metric.ball_mem_nhds s hη)
    rw [Metric.mem_ball, Real.dist_eq] at hs'mem
    exact Hstep s' hs'mem hs'A s (by simpa using hη)
  have huniv : A = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, h0A⟩
  have htA : t ∈ A := huniv ▸ mem_univ t
  exact htA

/-- Function form: the time-`t` flow map is `C^n`, `1 ≤ n ≤ ∞`. -/
theorem contMDiff_flow_apply (hc : IsMComplete v) (hn : 1 ≤ n) (hv : CMDiff n (T% v)) (t : ℝ) :
    ContMDiff I I n (fun x => hc.flow t x) :=
  fun x₀ => hc.contMDiffAt_flow hn hv t x₀

/-- **The flow of a complete `C^n` vector field is a one-parameter group of `C^n`
diffeomorphisms**, all orders `1 ≤ n ≤ ∞`. -/
noncomputable def flowDiffeomorph (hc : IsMComplete v) (hn : 1 ≤ n) (hv : CMDiff n (T% v))
    (t : ℝ) : M ≃ₘ^n⟮I, I⟯ M where
  toEquiv := hc.flowEquiv (hv.of_le (by exact_mod_cast hn)) t
  contMDiff_toFun := hc.contMDiff_flow_apply hn hv t
  contMDiff_invFun := hc.contMDiff_flow_apply hn hv (-t)

@[simp] theorem flowDiffeomorph_apply (hc : IsMComplete v) (hn : 1 ≤ n) (hv : CMDiff n (T% v))
    (t : ℝ) (x : M) : hc.flowDiffeomorph hn hv t x = hc.flow t x := rfl

/-- **The flow preserves its own generator**: `dφ_s (v x) = v (φ_s x)`. Both sides are the
`t`-derivative at `0` of the shifted orbit `t ↦ φ_{t+s} x`, once as an integral curve and once by
the chain rule through the group law. -/
theorem mfderiv_flow_apply_generator (hc : IsMComplete v) (hn : 1 ≤ n) (hv : CMDiff n (T% v))
    (s : ℝ) (x : M) : mfderiv I I (fun y => hc.flow s y) x (v x) = v (hc.flow s x) := by
  have hγ := hc.isMIntegralCurve_flow x
  have hv1 : CMDiff 1 (T% v) := hv.of_le (by exact_mod_cast hn)
  have hne : ((n : ℕ∞ω)) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hn).ne'
  have hδ := (hγ.comp_add s) 0
  have hdiff : MDifferentiableAt I I (fun y => hc.flow s y) (hc.flow 0 x) :=
    (hc.contMDiffAt_flow hn hv s (hc.flow 0 x)).mdifferentiableAt hne
  have hcomp := hdiff.hasMFDerivAt.comp 0 (hγ 0)
  have hfun : (fun t => hc.flow t x) ∘ (· + s) =
      (fun y => hc.flow s y) ∘ fun t => hc.flow t x := by
    funext t
    show hc.flow (t + s) x = hc.flow s (hc.flow t x)
    rw [add_comm, hc.flow_add hv1 s t x]
  rw [hfun] at hδ
  have huniq := hasMFDerivAt_unique hδ hcomp
  have happ := DFunLike.congr_fun huniq (1 : ℝ)
  rw [← hc.flow_zero x]
  have hG : ((1 : ℝ →L[ℝ] ℝ).smulRight (v (hc.flow 0 x))) 1 = v (hc.flow 0 x) := by
    simp
  calc (mfderiv I I (fun y => hc.flow s y) (hc.flow 0 x)) (v (hc.flow 0 x))
      = (mfderiv I I (fun y => hc.flow s y) (hc.flow 0 x))
          (((1 : ℝ →L[ℝ] ℝ).smulRight (v (hc.flow 0 x))) 1) := by rw [hG]
    _ = ((1 : ℝ →L[ℝ] ℝ).smulRight (v (hc.flow s (hc.flow 0 x)))) 1 := happ.symm
    _ = v (hc.flow s (hc.flow 0 x)) := by simp

/-- **Joint smoothness of the flow map**: for a complete `C^n` vector field, `(t, x) ↦ φ_t x` is
`C^n` on `ℝ × M`, all orders `1 ≤ n ≤ ∞`. Near `(t₀, x₀)` it is `φ_{t₀} ∘ φ ∘ (t - t₀, x)`, the
composite of a `C^n` time-`t₀` map with the flow near `{0} × M`. -/
theorem contMDiffAt_uncurry_flow (hc : IsMComplete v) (hn : 1 ≤ n) (hv : CMDiff n (T% v))
    (p : ℝ × M) : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I n (fun q : ℝ × M => hc.flow q.1 q.2) p := by
  have hv1 : CMDiff 1 (T% v) := hv.of_le (by exact_mod_cast hn)
  obtain ⟨ε, hε, U, -, hU, h⟩ := hc.exists_forall_contMDiffAt_uncurry_flow hn hv p.2
  have h1 := h (0, p.2) ⟨⟨by linarith, hε⟩, hU⟩
  have hsub : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) n (fun t : ℝ ↦ t - p.1) :=
    (contDiff_id.sub contDiff_const).contMDiff
  have hshift : ContMDiffAt (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) n
      (fun q : ℝ × M ↦ (q.1 - p.1, q.2)) p :=
    (hsub.contMDiffAt.comp p contMDiffAt_fst).prodMk contMDiffAt_snd
  have h2 := h1.comp_of_eq hshift (by simp)
  have h3 := (hc.contMDiffAt_flow hn hv p.1 p.2).comp_of_eq h2 (by simp [hc.flow_zero])
  refine h3.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ ?_)
  simp only [comp_apply]
  rw [← hc.flow_add hv1]
  congr 1
  ring

/-- **Joint smoothness of the flow map**, function form: `(t, x) ↦ φ_t x` is `C^n` on `ℝ × M`. -/
theorem contMDiff_uncurry_flow (hc : IsMComplete v) (hn : 1 ≤ n) (hv : CMDiff n (T% v)) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I n (fun q : ℝ × M => hc.flow q.1 q.2) :=
  fun p => hc.contMDiffAt_uncurry_flow hn hv p

end IsMComplete
