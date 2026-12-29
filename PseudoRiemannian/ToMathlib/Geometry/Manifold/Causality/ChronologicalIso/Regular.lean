/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.ChronologicalIso.Clocks

/-!
# Regularity of a map preserving null separation

At p choose n + 1 points q on its cone, simultaneously in general position
for the two sets of normals. At each q complete the cone of p to coordinates.
The corresponding axes give clocks on the two sides with matched level sets.
-/

@[expose] public section

namespace PseudoRiemannian.ChronologicalIso

universe u

open Set Filter Topology Module

variable {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {W' : Type u} [NormedAddCommGroup W'] [NormedSpace ℝ W']
  {k d : ℕ} {σ : W → W → ℝ} {τ : W' → W' → ℝ} {p q : W}
  {f : OpenPartialHomeomorph W W'}

def Matches (f : OpenPartialHomeomorph W W') (σ : W → W → ℝ) (τ : W' → W' → ℝ) : Prop :=
  ∀ x ∈ f.source, ∀ y ∈ f.source, σ x y = 0 ↔ τ (f x) (f y) = 0

/-- Restriction to a cone, with its relative topology. -/
noncomputable def Matches.homeo (h : Matches f σ τ) (hp : p ∈ f.source) :
    Cone σ f.source p ≃ₜ Cone τ f.target (f p) where
  toFun q := ⟨f q, f.map_source q.2.1, (h _ hp _ q.2.1).mp q.2.2.1, fun e => q.2.2.2 (f.injOn hp q.2.1 e)⟩
  invFun q := ⟨f.symm q, f.map_target q.2.1, (h _ hp _ (f.map_target q.2.1)).mpr
    (by rw [f.right_inv q.2.1]; exact q.2.2.1),
    fun e => q.2.2.2 ((congrArg f e).trans (f.right_inv q.2.1))⟩
  left_inv q := Subtype.ext (f.left_inv q.2.1)
  right_inv q := Subtype.ext (f.right_inv q.2.1)
  continuous_toFun := Continuous.subtype_mk
    (f.continuousOn.comp_continuous continuous_induced_dom fun q => q.2.1) _
  continuous_invFun := Continuous.subtype_mk
    (f.continuousOn_symm.comp_continuous continuous_induced_dom fun q => q.2.1) _

omit [NormedSpace ℝ W] in
theorem Matches.generic (h : Matches f σ τ) (C' : Cones k τ f.target) (hp : p ∈ f.source) :
    Generic fun q : Cone σ f.source p => normal τ (f p) (f q) := by
  intro V hV
  have g := C'.generic _ (f.map_source hp) V hV
  exact ⟨g.1.preimage (h.homeo hp).continuous, g.2.preimage (h.homeo hp).isOpenMap⟩

/-- The change of parameter on a short piece of the axis. -/
theorem Matches.reparam (h : Matches f σ τ) (C' : Cones k τ f.target)
    {a : Fin (d + 1) → W} (ha : ∀ i, a i ∈ f.source) (hq : q ∈ f.source)
    {L : ℝ → W} {M : ℝ → W'} (A : Axis k σ a q L) (B : Axis k τ (f ∘ a) (f q) M) :
    ∃ θ : ℝ → ℝ, θ 0 = 0 ∧ (∀ᶠ s in 𝓝 (0 : ℝ), M (θ s) = f (L s)) ∧
      ∃ V ∈ 𝓝 (0 : ℝ), (MonotoneOn θ V ∨ AntitoneOn θ V) ∧ ContinuousOn θ V := by
  let θ (s : ℝ) := τ (f (L s)) (f (a 0))
  have hL : Tendsto L (𝓝 0) (𝓝 q) := by simpa only [A.zero] using A.smooth.continuousAt.tendsto
  have hf := (f.continuousAt hq).tendsto.comp hL
  have hmem := hL.eventually (f.open_source.eventually_mem hq)
  have he : ∀ᶠ s in 𝓝 (0 : ℝ), M (θ s) = f (L s) := by
    filter_upwards [hmem, hf.eventually B.unique, A.onCone] with s hs hu ho
    exact hu fun i hi => (h _ hs _ (ha i)).mp (ho i hi)
  have h0 : θ 0 = 0 := by
    unfold θ
    rw [A.zero]
    exact (h _ hq _ (ha 0)).mp (by simpa only [A.zero] using A.param.self_of_nhds)
  have hc : ∀ᶠ s in 𝓝 (0 : ℝ), ContinuousAt θ s := by
    filter_upwards [hmem, A.smooth.eventually (by simp)] with s hs hds
    exact (C'.partial (f.map_source hs) (f.map_source (ha 0))).continuousAt.comp (f := f ∘ L)
      ((f.continuousAt hs).comp hds.continuousAt)
  obtain ⟨ε, hε, hh⟩ := Metric.eventually_nhds_iff_ball.mp (he.and (hc.and (A.param.and hmem)))
  rw [Real.ball_eq_Ioo] at hh
  let V := Ioo (0 - ε) (0 + ε)
  have hV : V ∈ 𝓝 0 := Ioo_mem_nhds (by linarith) (by linarith)
  have co : ContinuousOn θ V := fun s hs => (hh s hs).2.1.continuousWithinAt
  have inj : InjOn θ V := by
    intro s hs t ht hst
    obtain ⟨h1, -, h2, h3⟩ := hh s hs
    obtain ⟨k1, -, k2, k3⟩ := hh t ht
    rw [hst, k1] at h1
    rw [f.injOn k3 h3 h1, h2] at k2
    exact k2
  exact ⟨θ, h0, he, V, hV, (co.strictMonoOn_of_injOn_Ioo (by linarith) inj).imp
    StrictMonoOn.monotoneOn StrictAntiOn.antitoneOn, co⟩

variable [FiniteDimensional ℝ W] [FiniteDimensional ℝ W']

theorem Matches.clocks (h : Matches f σ τ) (C : Cones k σ f.source) (C' : Cones k τ f.target)
    (hn : finrank ℝ W = d + 1) (hn' : finrank ℝ W' = d + 1) (hp : p ∈ f.source)
    (hq : q ∈ f.source) (hz : σ p q = 0) (hne : p ≠ q) :
    ∃ (u : W → ℝ) (v : W' → ℝ) (θ : ℝ → ℝ), ContDiffAt ℝ k u p ∧ ContDiffAt ℝ k v (f p) ∧
      fderiv ℝ u p = -normal σ p q ∧ fderiv ℝ v (f p) = -normal τ (f p) (f q) ∧
      (∃ V ∈ 𝓝 (u p), (MonotoneOn θ V ∨ AntitoneOn θ V) ∧ ContinuousOn θ V) ∧
      ∀ᶠ x in 𝓝 p, v (f x) = θ (u x) := by
  let t : Cone σ f.source q := ⟨p, hp, (C.symm _ hq _ hp).trans hz, hne.symm⟩
  obtain ⟨b, hb, hl, hl'⟩ := complete_normals (C.generic _ hq) (h.generic C' hq) (t := t)
    ((C.nonzero _ hq _ hp).mpr hne.symm)
    ((C'.nonzero _ (f.map_source hq) _ (f.map_source hp)).mpr (fun e => hne (f.injOn hp hq e.symm)))
    (d := d) (by rw [dual_dim, hn]) (by rw [dual_dim, hn'])
  let a (i) : W := b i
  have ha : ∀ i, a i ∈ f.source := fun i => (b i).2.1
  have ha0 : a 0 = p := congrArg Subtype.val hb
  obtain ⟨L, A⟩ := C.axis hn hq ha (fun i => (b i).2.2.1) hl
  obtain ⟨M, B⟩ := C'.axis hn' (f.map_source hq) (a := f ∘ a) (fun i => f.map_source (ha i))
    (fun i => (h _ hq _ (ha i)).mp (b i).2.2.1) hl'
  obtain ⟨θ, h0, he, hθ⟩ := h.reparam C' ha hq A B
  obtain ⟨u, hu, hu0, du, eu⟩ := C.clock hp hq hz ha0 A
  obtain ⟨v, hv, -, dv, ev⟩ := C'.clock (f.map_source hp) (f.map_source hq) ((h _ hp _ hq).mp hz)
    (congrArg f ha0) B
  refine ⟨u, v, θ, hu, hv, du, dv, by rw [hu0]; exact hθ, ?_⟩
  have tu : Tendsto u (𝓝 p) (𝓝 0) := hu0 ▸ hu.continuousAt.tendsto
  have tl : Tendsto L (𝓝 0) (𝓝 q) := by simpa only [A.zero] using A.smooth.continuousAt.tendsto
  obtain ⟨V, hV, -, hc⟩ := hθ
  have tt : Tendsto θ (𝓝 0) (𝓝 0) := by simpa only [h0] using (hc.continuousAt hV).tendsto
  filter_upwards [f.open_source.eventually_mem hp, (tl.comp tu).eventually (f.open_source.eventually_mem hq),
    tu.eventually he, (tendsto_id.prodMk_nhds tu).eventually eu,
    ((f.continuousAt hp).tendsto.prodMk_nhds (tt.comp tu)).eventually ev] with x hx hx' h1 h2 h3
  change σ x (L (u x)) = 0 ↔ _ at h2
  change τ (f x) (M (θ (u x))) = 0 ↔ _ at h3
  apply h3.mp
  rw [h1]
  exact (h _ hx _ hx').mp (h2.mpr rfl)

/-- Finite regularity version, so the normal neighborhoods may depend on k. -/
theorem Matches.contDiffAt (h : Matches f σ τ) (C : Cones k σ f.source) (C' : Cones k τ f.target)
    (hd : 2 ≤ d + 1) (hn : finrank ℝ W = d + 1) (hn' : finrank ℝ W' = d + 1)
    (hp : p ∈ f.source) (hc : Nonempty (Cone σ f.source p)) : ContDiffAt ℝ k f p := by
  obtain ⟨b, hb⟩ := exists_general_position (C.generic _ hp) (h.generic C' hp)
    (dual_dim.trans hn) (dual_dim.trans hn') (d + 1 + 1)
  choose u v θ hu hv du dv hθ he using fun i => h.clocks C C' hn hn' hp (b i).2.1 (b i).2.2.1 (b i).2.2.2
  refine contDiffAt_of_clocks_of_monotone_or_antitone C.degree hd hn hn' hu hv
    ?_ ?_ (f.continuousAt hp) hθ he
  · intro s hs
    simp only [du]
    exact (hb s hs).1.neg
  · intro s hs
    simp only [dv]
    exact (hb s hs).2.neg

end PseudoRiemannian.ChronologicalIso
