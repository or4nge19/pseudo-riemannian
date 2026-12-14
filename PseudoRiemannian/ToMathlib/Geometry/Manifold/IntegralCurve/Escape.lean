/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.IntegralCurve.Maximal

/-!
# Escape at a finite endpoint of the maximal flow

A compact set admits a common time of existence in both directions. If times on an orbit
approach an excluded time, the orbit must therefore eventually miss every compact set.
The estimate is uniform over the initial points, even on a Banach manifold with corners.
-/

public section

open Set Filter Manifold
open scoped Manifold Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
  {v : (x : M) → TangentSpace I x}

/-- **Uniform escape lemma.** If the time between a point of an orbit and an excluded
time tends to zero, the orbit points leave every compact set. Both times and even the
initial point may vary along the filter. -/
theorem tendsto_maximalIntegralCurve_cocompact (hv : CMDiff 1 (T% v))
    (htan : IsTangentToBoundary v) {α : Type*} {l : Filter α} {x : α → M} {s t : α → ℝ}
    (hs : ∀ᶠ a in l, s a ∈ maximalIntegralCurveDomain v (x a))
    (ht : ∀ᶠ a in l, t a ∉ maximalIntegralCurveDomain v (x a))
    (hst : Tendsto (fun a ↦ t a - s a) l (𝓝 0)) :
    Tendsto (fun a ↦ maximalIntegralCurve v (x a) (s a)) l (cocompact M) := by
  refine hasBasis_cocompact.tendsto_right_iff.mpr fun K hK ↦ ?_
  obtain ⟨U, V, hU, -, h0, hV, hUV⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℝ))) hK (isOpen_maximalIntegralCurveDomain hv htan)
    (by
      rintro ⟨_, y⟩ ⟨rfl : _ = (0 : ℝ), _⟩
      exact zero_mem_maximalIntegralCurveDomain v y)
  filter_upwards [hs, ht, hst.eventually (hU.eventually_mem (h0 rfl))] with a ha hb hu
  intro hk
  have hm : t a - s a ∈ maximalIntegralCurveDomain v (maximalIntegralCurve v (x a) (s a)) :=
    hUV (a := (t a - s a, maximalIntegralCurve v (x a) (s a))) ⟨hu, hV hk⟩
  rw [(maximalIntegralCurveDomain_maximalIntegralCurve hv ha).1, mem_ofPred, sub_add_cancel] at hm
  exact hb hm

/-- At a finite time the maximal integral curve escapes every compact set exactly when that
time is excluded. Approaching within the domain excludes the arbitrary value off the orbit. -/
theorem tendsto_maximalIntegralCurve_cocompact_iff (hv : CMDiff 1 (T% v))
    (htan : IsTangentToBoundary v) {x : M} {b : ℝ} :
    Tendsto (maximalIntegralCurve v x) (𝓝[maximalIntegralCurveDomain v x] b) (cocompact M) ↔
      b ∉ maximalIntegralCurveDomain v x := by
  constructor
  · intro h hb
    have he := hasBasis_cocompact.tendsto_right_iff.mp h {maximalIntegralCurve v x b}
      isCompact_singleton
    exact he.self_of_nhdsWithin hb rfl
  · intro hb
    refine tendsto_maximalIntegralCurve_cocompact hv htan (x := fun _ ↦ x)
      (s := id) (t := fun _ ↦ b) self_mem_nhdsWithin (Eventually.of_forall fun _ ↦ hb) ?_
    simpa only [sub_self] using (tendsto_const_nhds (x := b)).sub
      (tendsto_id.mono_left (nhdsWithin_le_nhds (a := b) (s := maximalIntegralCurveDomain v x)))

/-- A missed positive time gives a finite right endpoint. The maximal forward interval
is exactly half-open and the trajectory leaves every compact set as it approaches the end. -/
theorem exists_maximalIntegralCurve_endpoint_of_notMem (hv : CMDiff 1 (T% v))
    (htan : IsTangentToBoundary v) {x : M} {T : ℝ} (hT : 0 < T)
    (ht : T ∉ maximalIntegralCurveDomain v x) :
    ∃ b ∈ Ioc (0 : ℝ) T, maximalIntegralCurveDomain v x ∩ Ici 0 = Ico 0 b ∧
      Tendsto (maximalIntegralCurve v x) (𝓝[<] b) (cocompact M) := by
  let D := maximalIntegralCurveDomain v x
  have ho : IsOpen D := (isOpen_maximalIntegralCurveDomain hv htan).preimage
    (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ ↦ x))
  have h0 := zero_mem_maximalIntegralCurveDomain v x
  have hc := ordConnected_maximalIntegralCurveDomain v x
  have hle : T ∈ upperBounds D := fun _ ha ↦ le_of_not_gt fun h ↦
    ht (hc.out h0 ha ⟨hT.le, h.le⟩)
  have hlt : ∀ a ∈ D, a < sSup D := by
    intro a ha
    obtain ⟨u, hu, hau⟩ := ((ho.eventually_mem ha).filter_mono
      (nhdsWithin_le_nhds (s := Ioi a))).and self_mem_nhdsWithin |>.exists
    exact lt_of_lt_of_le hau (le_csSup ⟨T, hle⟩ hu)
  have he : D ∩ Ici 0 = Ico 0 (sSup D) := by
    ext a
    refine ⟨fun h ↦ ⟨h.2, hlt a h.1⟩, fun h ↦ ⟨?_, h.1⟩⟩
    obtain ⟨u, hu, hau⟩ := exists_lt_of_lt_csSup (s := D) ⟨0, h0⟩ h.2
    exact hc.out h0 hu ⟨h.1, hau.le⟩
  refine ⟨sSup D, ⟨hlt 0 h0, csSup_le ⟨0, h0⟩ hle⟩, he, ?_⟩
  have hm : D ∈ 𝓝[<] (sSup D) :=
    mem_of_superset (Ico_mem_nhdsLT (hlt 0 h0)) (he ▸ inter_subset_left)
  exact ((tendsto_maximalIntegralCurve_cocompact_iff hv htan).mpr
    (fun hb ↦ (hlt _ hb).false)).mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hm))
