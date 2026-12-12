/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.EMetricSpace.VariationOnFromTo
public import Mathlib.Topology.Order.ProjIcc
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.LocalTime
public import PseudoRiemannian.ToMathlib.Topology.ContinuousMap.Lipschitz

/-!
# Limit curves

O'Neill's Lemma 14.13 and Lemma 14.14 with a genuine limit curve, for closed cone structures.

Strong causality on a compact set `K` (O'Neill, Definition 14.11) forces every future
inextendible causal curve to leave `K` for good (`IsStronglyCausalOn.eventually_notMem`, O'Neill's
Lemma 14.13). It also bounds the lengths of the causal curves contained in `K`, and with that bound
causal paths in `K` whose endpoints converge to `p ≠ q` have a subsequence that, after increasing
reparametrization, converges uniformly to a causal path from `p` to `q`
(`exists_tendsto_isCausalPath`). O'Neill's Lemma 14.14 only produces a broken geodesic
(quasi-limit) and needs a smooth metric; Minguzzi's Theorem 2.14 (case (i)) produces the limit
curve for closed cone structures with a complete Riemannian metric in the statement. On a
`σ`-compact manifold, future inextendible causal rays from points converging to `p` have a
subsequence converging locally uniformly, after increasing homeomorphic reparametrizations, to a
future inextendible causal ray from `p` (`exists_tendsto_isFutureInextendible`; Minguzzi's
Lemma 2.1, for the future half).

The statements mention no auxiliary metric: convergence is in `C(unitInterval, M)` and
`C(Ici 0, M)` with the compact-open topology. Inside the proofs, a bump-covering embedding in
`ℓ^∞` (`SmoothBumpCovering.lpEmbedding`, of a neighbourhood of `K`, or proper on all of `M`) stands
in for Minguzzi's complete Riemannian metric `h` (Nomizu–Ozeki): it gives the arc-length
reparametrizations, a uniform Lipschitz bound for Arzelà–Ascoli, and the comparison with the
charts. The cone condition passes to the limit through local time functions in charts
(`ConeStructure.IsCausalCurveOn.mul_norm_sub_le`): only the closedness of the cone bundle is used.

## Main statements

* `ConeStructure.isStronglyCausalAt_iff_forall_Icc`: strong causality tested on causal curves on
  any compact parameter interval.
* `ConeStructure.IsStronglyCausalOn.eventually_notMem`: O'Neill, Lemma 14.13, for every cone
  structure, without any regularity.
* `ConeStructure.IsClosed.exists_eVariationOn_le`: under strong causality on a compact set, the
  causal curves contained in it have uniformly bounded length.
* `ConeStructure.IsClosed.isCausalCurveOn_of_tendsto`: a limit of reparametrized causal curves,
  with speed bounded below, is causal.
* `ConeStructure.exists_tendsto_isCausalPath`: the limit curve theorem for causal paths.
* `ConeStructure.exists_tendsto_isFutureInextendible`: the limit curve theorem for future
  inextendible causal rays.
* `exists_strictMono_eVariationOn_eq`, `exists_strictMono_eVariationOn_eq_Ici`: arc-length
  reparametrizations on `[0, 1]` and `[0, ∞)`, as increasing homeomorphisms.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press (1983):
  Definition 14.11 (p. 407), Lemma 14.13 (p. 408), Lemma 14.14 (p. 409).
* E. Minguzzi, *Causality theory for closed cone structures with applications*, Rev. Math. Phys.
  31 (2019) 1930001, arXiv:1709.06494: Theorem 2.12 (p. 27), Theorem 2.13, Lemma 2.1 and
  Theorem 2.14 (pp. 28–29).
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology Manifold NNReal ENNReal

/-- If `κ (u - t) ≤ l (g u - g t)` for all `u ∈ (t, t + δ]`, then `κ ≤ l (g' t)`. -/
theorem HasDerivAt.le_of_forall_Ioc {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → F} {v : F} {t δ κ : ℝ} (l : StrongDual ℝ F) (hg : HasDerivAt g v t) (hδ : 0 < δ)
    (h : ∀ u ∈ Ioc t (t + δ), κ * (u - t) ≤ l (g u - g t)) : κ ≤ l v := by
  have hs : Tendsto (slope g t) (𝓝[>] t) (𝓝 v) :=
    (hasDerivAt_iff_tendsto_slope.1 hg).mono_left (nhdsGT_le_nhdsNE t)
  refine ge_of_tendsto ((l.continuous.tendsto v).comp hs) ?_
  filter_upwards [Ioc_mem_nhdsGT (lt_add_of_pos_right t hδ)] with u hu
  rw [Function.comp_apply, slope_def_module, map_smul, smul_eq_mul,
    le_inv_mul_iff₀ (sub_pos.2 hu.1)]
  linarith [h u hu, mul_comm κ (u - t)]

/-- **Arc-length reparametrization on `[0, 1]`.** A curve on `[0, 1]` in a pseudometric space,
continuous and of bounded variation, that is constant on no subinterval, is an increasing
reparametrization of a curve of constant speed: there is an increasing homeomorphism `σ` of `[0, 1]`
with `var(f, [σ a, σ b]) = var(f, [0, 1]) · (b - a)`. -/
theorem exists_strictMono_eVariationOn_eq {F : Type*} [PseudoMetricSpace F] {f : ℝ → F}
    (hf : ContinuousOn f (Icc 0 1)) (hbv : BoundedVariationOn f (Icc 0 1))
    (hne : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a < b → eVariationOn f (Icc a b) ≠ 0) :
    ∃ σ : C(unitInterval, unitInterval), StrictMono σ ∧ σ 0 = 0 ∧ σ 1 = 1 ∧
      ∀ a b : unitInterval, a ≤ b → eVariationOn f (Icc (σ a : ℝ) (σ b)) =
        ENNReal.ofReal ((eVariationOn f (Icc 0 1)).toReal * (b - a)) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  set v : ℝ → ℝ := variationOnFromTo f (Icc 0 1) 0 with hv
  have hvar : ∀ α ∈ Icc (0 : ℝ) 1, ∀ β ∈ Icc (0 : ℝ) 1, α ≤ β →
      eVariationOn f (Icc α β) = ENNReal.ofReal (v β - v α) := by
    intro α hα β hβ hαβ
    have hsub : Icc α β ⊆ Icc 0 1 := Icc_subset_Icc hα.1 hβ.2
    rw [hv, ← variationOnFromTo.add hbv.locallyBoundedVariationOn h0 hα hβ, add_sub_cancel_left,
      variationOnFromTo.eq_of_le _ _ hαβ, inter_eq_right.2 hsub,
      ENNReal.ofReal_toReal (hbv.mono hsub)]
  have hv0 : v 0 = 0 := variationOnFromTo.self _ _ 0
  have hmono : StrictMonoOn v (Icc 0 1) := fun α hα β hβ hαβ ↦ by
    have h := hne α hα β hβ hαβ
    rw [hvar α hα β hβ hαβ.le, ne_eq, ENNReal.ofReal_eq_zero, not_le] at h
    linarith
  have hvc : ContinuousOn v (Icc 0 1) := fun x hx ↦
    (hbv.continuousWithinAt_variationOnFromTo_iff h0 hx).2 (hf x hx)
  set ℓ := (eVariationOn f (Icc 0 1)).toReal with hℓdef
  have hℓ : ℓ = v 1 := by
    rw [hℓdef, hvar 0 h0 1 h1 zero_le_one, hv0, sub_zero, ENNReal.toReal_ofReal]
    exact hv0 ▸ hmono.monotoneOn h0 h1 zero_le_one
  have hℓpos : 0 < ℓ := hℓ ▸ hv0 ▸ hmono h0 h1 zero_lt_one
  have hvmem : ∀ x : unitInterval, v x / ℓ ∈ Icc (0 : ℝ) 1 := fun x ↦
    ⟨div_nonneg (hv0 ▸ hmono.monotoneOn h0 x.2 x.2.1) hℓpos.le,
      (div_le_one hℓpos).2 (hℓ ▸ hmono.monotoneOn x.2 h1 x.2.2)⟩
  set g : unitInterval → unitInterval := fun x ↦ ⟨v x / ℓ, hvmem x⟩
  have hg : StrictMono g := fun x y hxy ↦ Subtype.mk_lt_mk.2
    (div_lt_div_of_pos_right (hmono x.2 y.2 hxy) hℓpos)
  have hgc : Continuous g := ((hvc.comp_continuous continuous_subtype_val fun x ↦ x.2).div_const
    ℓ).subtype_mk _
  have hg0 : g 0 = 0 := Subtype.ext (by simp [g, hv0])
  have hg1 : g 1 = 1 := Subtype.ext (by simp [g, ← hℓ, hℓpos.ne'])
  have hgs : Function.Surjective g := fun y ↦ intermediate_value_univ 0 1 hgc
    ⟨by rw [hg0]; exact unitInterval.nonneg', by rw [hg1]; exact unitInterval.le_one'⟩
  set e := StrictMono.orderIsoOfSurjective g hg hgs
  have he : ∀ y, g (e.symm y) = y := fun y ↦ e.apply_symm_apply y
  refine ⟨⟨e.symm, e.symm.continuous⟩, e.symm.strictMono, e.symm_apply_eq.2 hg0.symm,
    e.symm_apply_eq.2 hg1.symm, fun a b hab ↦ ?_⟩
  have hval : ∀ y, v (e.symm y) = ℓ * y := fun y ↦ by
    have h : v (e.symm y) / ℓ = y := congrArg Subtype.val (he y)
    rw [div_eq_iff hℓpos.ne'] at h
    rw [h, mul_comm]
  simp only [ContinuousMap.coe_mk]
  rw [hvar _ (e.symm a).2 _ (e.symm b).2 (e.symm.monotone hab), hval, hval, mul_sub]

/-- The projection of a linear order with the order topology onto `[a, ∞)` is continuous. -/
theorem continuous_projIci {α : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α]
    {a : α} : Continuous (projIci a) :=
  (continuous_const.max continuous_id).subtype_mk _

/-- The extension of a map on `[a, ∞)`, constant on `(-∞, a]`, is continuous iff the map is. -/
theorem continuous_IciExtend_iff {α β : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] [TopologicalSpace β] {a : α} {f : Ici a → β} :
    Continuous (IciExtend f) ↔ Continuous f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp continuous_projIci⟩
  have hfx : IciExtend f ∘ Subtype.val = f := funext fun x ↦ IciExtend_of_mem f x.2
  exact hfx ▸ h.comp continuous_subtype_val

/-- **Arc-length reparametrization on `[0, ∞)`.** A curve on `[0, ∞)` in a pseudometric space,
continuous and of locally bounded variation, of infinite total variation and constant on no
subinterval, is an increasing reparametrization of a curve of unit speed: there is an increasing
homeomorphism `σ` of `[0, ∞)` with `var(f, [σ a, σ b]) = b - a`. -/
theorem exists_strictMono_eVariationOn_eq_Ici {F : Type*} [PseudoMetricSpace F] {f : ℝ → F}
    (hf : ContinuousOn f (Ici 0)) (hbv : LocallyBoundedVariationOn f (Ici 0))
    (htop : eVariationOn f (Ici 0) = ⊤)
    (hne : ∀ a ∈ Ici (0 : ℝ), ∀ b ∈ Ici (0 : ℝ), a < b → eVariationOn f (Icc a b) ≠ 0) :
    ∃ σ : C(Ici (0 : ℝ), Ici (0 : ℝ)), StrictMono σ ∧ Function.Surjective σ ∧
      σ ⟨0, mem_Ici.2 le_rfl⟩ = ⟨0, mem_Ici.2 le_rfl⟩ ∧
      ∀ a b : Ici (0 : ℝ), a ≤ b →
        eVariationOn f (Icc (σ a : ℝ) (σ b)) = ENNReal.ofReal (b - a) := by
  have h0 : (0 : ℝ) ∈ Ici (0 : ℝ) := mem_Ici.2 le_rfl
  set v : ℝ → ℝ := variationOnFromTo f (Ici 0) 0 with hv
  have hvar : ∀ α ∈ Ici (0 : ℝ), ∀ β ∈ Ici (0 : ℝ), α ≤ β →
      eVariationOn f (Icc α β) = ENNReal.ofReal (v β - v α) := by
    intro α hα β hβ hαβ
    have hsub : Icc α β ⊆ Ici 0 := (Icc_subset_Ici_iff hαβ).2 hα
    have hfin := hbv α β hα hβ
    rw [inter_eq_right.2 hsub] at hfin
    rw [hv, ← variationOnFromTo.add hbv h0 hα hβ, add_sub_cancel_left,
      variationOnFromTo.eq_of_le _ _ hαβ, inter_eq_right.2 hsub, ENNReal.ofReal_toReal hfin]
  have hv0 : v 0 = 0 := variationOnFromTo.self _ _ 0
  have hmono : StrictMonoOn v (Ici 0) := fun α hα β hβ hαβ ↦ by
    have h := hne α hα β hβ hαβ
    rw [hvar α hα β hβ hαβ.le, ne_eq, ENNReal.ofReal_eq_zero, not_le] at h
    linarith
  have hvnn : ∀ x ∈ Ici (0 : ℝ), 0 ≤ v x := fun x hx ↦ hv0 ▸ hmono.monotoneOn h0 hx hx
  have hvc : ContinuousOn v (Ici 0) := by
    intro x hx
    have hx1 : x ∈ Icc (0 : ℝ) (x + 1) := ⟨hx, by linarith⟩
    have hbvx : BoundedVariationOn f (Icc 0 (x + 1)) := by
      have h := hbv 0 (x + 1) h0 (le_trans hx (by linarith))
      rwa [inter_eq_right.2 Icc_subset_Ici_self] at h
    have hcont := (hbvx.continuousWithinAt_variationOnFromTo_iff
      (left_mem_Icc.2 (by linarith [mem_Ici.1 hx] : (0 : ℝ) ≤ x + 1)) hx1).2
      ((hf x hx).mono Icc_subset_Ici_self)
    have heq : EqOn v (variationOnFromTo f (Icc 0 (x + 1)) 0) (Icc 0 (x + 1)) := fun y hy ↦ by
      rw [hv, variationOnFromTo.eq_of_le _ _ hy.1, variationOnFromTo.eq_of_le _ _ hy.1,
        inter_eq_right.2 Icc_subset_Ici_self, inter_eq_right.2 (Icc_subset_Icc le_rfl hy.2)]
    refine (hcont.congr heq (heq hx1)).mono_of_mem_nhdsWithin ?_
    exact mem_nhdsWithin.2 ⟨Iio (x + 1), isOpen_Iio, by simp, fun y hy ↦ ⟨hy.2, hy.1.le⟩⟩
  have hunb : ∀ R : ℝ, ∃ T ∈ Ici (0 : ℝ), R ≤ v T := by
    intro R
    by_contra hR
    push Not at hR
    refine absurd htop (ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := R)) ?_)
    rw [eVariationOn.eq_biSup_inter_Icc]
    refine iSup₂_le fun q hq ↦ ?_
    have hsub : Icc q.1 q.2 ⊆ Ici 0 := (Icc_subset_Ici_iff hq.2.2).2 hq.1
    rw [inter_eq_right.2 hsub]
    calc eVariationOn f (Icc q.1 q.2) ≤ eVariationOn f (Icc 0 q.2) :=
          eVariationOn.mono f (Icc_subset_Icc hq.1 le_rfl)
      _ = ENNReal.ofReal (v q.2 - v 0) := hvar 0 h0 q.2 hq.2.1 hq.2.1
      _ ≤ ENNReal.ofReal R :=
        ENNReal.ofReal_le_ofReal (by rw [hv0, sub_zero]; exact (hR _ hq.2.1).le)
  set g : Ici (0 : ℝ) → Ici (0 : ℝ) := fun x ↦ ⟨v x, hvnn x x.2⟩
  have hg : StrictMono g := fun x y hxy ↦ Subtype.mk_lt_mk.2 (hmono x.2 y.2 hxy)
  have hgs : Function.Surjective g := by
    intro y
    obtain ⟨T, hT, hyT⟩ := hunb y
    obtain ⟨t, ht, hty⟩ := intermediate_value_Icc (mem_Ici.1 hT) (hvc.mono Icc_subset_Ici_self)
      ⟨hv0.symm ▸ y.2, hyT⟩
    exact ⟨⟨t, ht.1⟩, Subtype.ext hty⟩
  have hg0 : g ⟨0, h0⟩ = ⟨0, h0⟩ := Subtype.ext hv0
  set e := StrictMono.orderIsoOfSurjective g hg hgs
  have hval : ∀ y, v (e.symm y) = y := fun y ↦ congrArg Subtype.val (e.apply_symm_apply y)
  refine ⟨⟨e.symm, e.symm.continuous⟩, e.symm.strictMono, e.symm.surjective,
    e.symm_apply_eq.2 hg0.symm, fun a b hab ↦ ?_⟩
  simp only [ContinuousMap.coe_mk]
  rw [hvar _ (e.symm a).2 _ (e.symm b).2 (e.symm.monotone hab), hval, hval]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A curve locally Lipschitz in charts, read through a map locally Lipschitz in charts, is locally
Lipschitz. -/
theorem IsLocallyLipschitzCurveOn.locallyLipschitzOn_comp {F : Type*} [PseudoMetricSpace F]
    {Ψ : M → F} (hΨ : ∀ x, ∃ N ∈ 𝓝 x, ∃ A : ℝ≥0, ∀ y ∈ N, ∀ z ∈ N,
      dist (Ψ y) (Ψ z) ≤ A * dist (extChartAt I x y) (extChartAt I x z))
    {γ : ℝ → M} {s : Set ℝ} (h : IsLocallyLipschitzCurveOn I γ s) :
    LocallyLipschitzOn s (Ψ ∘ γ) := by
  intro t ht
  obtain ⟨U, hU, K, -, hlip⟩ := h t ht
  obtain ⟨N, hN, A, hA⟩ := hΨ (γ t)
  refine ⟨A * K, U ∩ γ ⁻¹' N, inter_mem hU ((h.continuousWithinAt ht).preimage_mem_nhdsWithin hN),
    LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_⟩
  calc dist ((Ψ ∘ γ) u) ((Ψ ∘ γ) v)
      ≤ A * dist (extChartAt I (γ t) (γ u)) (extChartAt I (γ t) (γ v)) := hA _ hu.2 _ hv.2
    _ ≤ A * (K * dist u v) := by gcongr; exact hlip.dist_le_mul u hu.1 v hv.1
    _ = (A * K : ℝ≥0) * dist u v := by push_cast; ring

namespace Manifold.ConeStructure

variable {C : ConeStructure I M} {p : M} {γ : ℝ → M} {s : Set ℝ}

/-! ### Strong causality -/

theorem isStronglyCausalAt_iff : C.IsStronglyCausalAt p ↔ ∀ U ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ U ∧
    ∀ γ : ℝ → M, C.IsCausalCurveOn γ (Icc 0 1) → γ 0 ∈ V → γ 1 ∈ V → MapsTo γ (Icc 0 1) U :=
  Iff.rfl

theorem isStronglyCausalOn_iff {K : Set M} :
    C.IsStronglyCausalOn K ↔ ∀ p ∈ K, C.IsStronglyCausalAt p :=
  Iff.rfl

/-- Strong causality at `p` tested on causal curves on any compact parameter interval. -/
theorem isStronglyCausalAt_iff_forall_Icc :
    C.IsStronglyCausalAt p ↔ ∀ U ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ U ∧ ∀ (γ : ℝ → M) (a b : ℝ),
      C.IsCausalCurveOn γ (Icc a b) → γ a ∈ V → γ b ∈ V → MapsTo γ (Icc a b) U := by
  refine ⟨fun h U hU ↦ ?_, fun h U hU ↦ ?_⟩
  · obtain ⟨V, hV, hVU, hγ⟩ := h U hU
    refine ⟨V, hV, hVU, fun γ a b hc ha hb t ht ↦ ?_⟩
    rcases (ht.1.trans ht.2).eq_or_lt with hab | hab
    · rw [le_antisymm (ht.2.trans_eq hab.symm) ht.1]
      exact hVU ha
    have hd : 0 < b - a := sub_pos.2 hab
    have hη := hc.comp_mul_add_of_pos hd a
    rw [preimage_mul_add_Icc hd, sub_self, zero_div, div_self hd.ne'] at hη
    have hmaps := hγ _ hη (by simpa using ha) (by simpa using hb)
    have hu : (t - a) / (b - a) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.2 ht.1) hd.le, (div_le_one hd).2 (by linarith [ht.2])⟩
    have key : (b - a) * ((t - a) / (b - a)) + a = t := by field_simp; ring
    have := hmaps hu
    simp only [key] at this
    exact this
  · obtain ⟨V, hV, hVU, hγ⟩ := h U hU
    exact ⟨V, hV, hVU, fun γ hc h0 h1 ↦ hγ γ 0 1 hc h0 h1⟩

theorem IsStronglyCausalOn.isStronglyCausalAt {K : Set M} (h : C.IsStronglyCausalOn K)
    (hp : p ∈ K) : C.IsStronglyCausalAt p :=
  h p hp

theorem IsStronglyCausalOn.mono {K K' : Set M} (h : C.IsStronglyCausalOn K) (hK : K' ⊆ K) :
    C.IsStronglyCausalOn K' :=
  fun _ hp ↦ h _ (hK hp)

@[simp]
theorem isStronglyCausalOn_empty : C.IsStronglyCausalOn ∅ := fun _ h ↦ h.elim

@[simp]
theorem isStronglyCausalOn_singleton : C.IsStronglyCausalOn {p} ↔ C.IsStronglyCausalAt p := by
  simp [IsStronglyCausalOn]

theorem isStronglyCausalOn_union {K K' : Set M} :
    C.IsStronglyCausalOn (K ∪ K') ↔ C.IsStronglyCausalOn K ∧ C.IsStronglyCausalOn K' := by
  simp only [IsStronglyCausalOn, mem_union, or_imp, forall_and]

theorem isStronglyCausalOn_iUnion {ι : Sort*} {K : ι → Set M} :
    C.IsStronglyCausalOn (⋃ i, K i) ↔ ∀ i, C.IsStronglyCausalOn (K i) := by
  exact ⟨fun h i q hq ↦ h q (mem_iUnion.2 ⟨i, hq⟩),
    fun h q hq ↦ (mem_iUnion.1 hq).elim fun i hi ↦ h i q hi⟩

/-- Strong causality passes to narrower cones: fewer causal curves. -/
theorem IsStronglyCausalAt.mono_cone {C' : ConeStructure I M} (h : C'.IsStronglyCausalAt p)
    (hC : ∀ x, C.cone x ≤ C'.cone x) : C.IsStronglyCausalAt p :=
  fun U hU ↦ (h U hU).imp fun _ ⟨hV, hVU, hγ⟩ ↦ ⟨hV, hVU, fun γ hc ↦ hγ γ (hc.mono_cone hC)⟩

theorem IsStronglyCausalOn.mono_cone {C' : ConeStructure I M} {K : Set M}
    (h : C'.IsStronglyCausalOn K) (hC : ∀ x, C.cone x ≤ C'.cone x) : C.IsStronglyCausalOn K :=
  fun _ hp ↦ (h _ hp).mono_cone hC

/-- Strong causality is invariant under time reversal. -/
theorem IsStronglyCausalAt.reverse (h : C.IsStronglyCausalAt p) :
    C.reverse.IsStronglyCausalAt p := by
  refine fun U hU ↦ (h U hU).imp fun V ⟨hV, hVU, hγ⟩ ↦ ⟨hV, hVU, fun γ hc h0 h1 t ht ↦ ?_⟩
  have hη := hc.comp_mul_add_of_neg (neg_one_lt_zero) 1
  rw [reverse_reverse] at hη
  have hpre : (fun t : ℝ ↦ -1 * t + 1) ⁻¹' Icc 0 1 = Icc 0 1 := by
    ext u
    simp only [mem_preimage, mem_Icc]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  rw [hpre] at hη
  have hmaps := hγ _ hη (by simpa using h1) (by simpa using h0)
  have hu : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have := hmaps hu
  simpa using this

@[simp]
theorem isStronglyCausalAt_reverse_iff : C.reverse.IsStronglyCausalAt p ↔ C.IsStronglyCausalAt p :=
  ⟨fun h ↦ by simpa using h.reverse, IsStronglyCausalAt.reverse⟩

@[simp]
theorem isStronglyCausalOn_reverse_iff {K : Set M} :
    C.reverse.IsStronglyCausalOn K ↔ C.IsStronglyCausalOn K :=
  forall₂_congr fun _ _ ↦ isStronglyCausalAt_reverse_iff

/-- **O'Neill, Lemma 14.13.** Under strong causality on a compact set `K`, a future inextendible
causal curve eventually leaves `K` never to return. This holds for every cone structure: neither
regularity of the cones nor a smooth metric is needed (O'Neill: smooth metrics). -/
theorem IsStronglyCausalOn.eventually_notMem {K : Set M} (hK : IsCompact K)
    (hSC : C.IsStronglyCausalOn K) (hγ : C.IsCausalCurveOn γ s)
    (hinext : IsFutureInextendibleOn γ s) : ∀ᶠ t : s in atTop, γ t ∉ K := by
  by_contra hfreq
  rw [not_eventually] at hfreq
  simp only [not_not] at hfreq
  obtain ⟨t₀, -⟩ := hfreq.exists
  have : Nonempty s := ⟨t₀⟩
  obtain ⟨x, hxK, hx⟩ := hK.exists_mapClusterPt_of_frequently hfreq
  refine hinext x (mem_univ x) ?_
  by_contra hnt
  obtain ⟨U, hU, hfU⟩ := not_tendsto_iff_exists_frequently_notMem.1 hnt
  obtain ⟨V, hV, -, hcurve⟩ := isStronglyCausalAt_iff_forall_Icc.1 (hSC x hxK) U hU
  have hfV : ∃ᶠ t : s in atTop, γ t ∈ V := hx.frequently hV
  rw [frequently_atTop] at hfU hfV
  obtain ⟨t₁, -, ht₁⟩ := hfV t₀
  obtain ⟨u, hu, hut⟩ := hfU t₁
  obtain ⟨t₂, ht₂, ht₂V⟩ := hfV u
  have hmaps := hcurve γ t₁ t₂ (hγ.mono (hγ.ordConnected.out t₁.2 t₂.2) ordConnected_Icc) ht₁ ht₂V
  exact hut (hmaps ⟨hu, ht₂⟩)

/-! ### Causal curves do not pause -/

/-- A causal curve on `[a, b]`, `a < b`, is not constant. -/
theorem IsCausalCurveOn.exists_ne {a b : ℝ} (hγ : C.IsCausalCurveOn γ (Icc a b))
    (hab : a < b) : ∃ t ∈ Icc a b, γ t ≠ γ a := by
  by_contra hc
  push Not at hc
  have hconst : C.IsCausalCurveOn (fun _ ↦ γ a) (Icc a b) := hγ.congr fun t ht ↦ hc t ht
  have hne : (ae (volume.restrict (Icc a b))).NeBot := by
    rw [ae_neBot, ne_eq, Measure.restrict_eq_zero, Real.volume_Icc]
    simpa using hab
  obtain ⟨t, -, ht⟩ := ((C.isCausalCurveOn_iff).1 hconst).2.2.exists
  have h0 : (velocity I (fun _ : ℝ ↦ γ a) t).2 = 0 := by
    simp [velocity, mfderiv_const]
    rfl
  rw [h0] at ht
  exact C.blunt _ ht

/-! ### Limits of causal curves -/

section Limit

variable [IsManifold I 1 M] [FiniteDimensional ℝ E]

/-- **The cone condition passes to limits** (Minguzzi, Theorem 2.12, for a closed cone structure).
Let `Ψ` be a map into a normed space, locally Lipschitz in charts, and locally antilipschitz in
charts near `K`. If causal curves `γ n` on `s`, reparametrized by increasing continuous maps `σ n`
of `s`, converge locally uniformly to a curve `Γ` in `K` with `Ψ ∘ Γ` Lipschitz, and their speeds
measured by `Ψ` are eventually bounded below by `κ > 0`, then `Γ` is a causal curve on `s`. -/
theorem IsClosed.isCausalCurveOn_of_tendsto {F : Type*} [NormedAddCommGroup F] (hC : C.IsClosed)
    {Ψ : M → F} {K : Set M}
    (hΨ : ∀ x, ∃ N ∈ 𝓝 x, ∃ A : ℝ≥0, ∀ y ∈ N, ∀ z ∈ N,
      dist (Ψ y) (Ψ z) ≤ A * dist (extChartAt I x y) (extChartAt I x z))
    (hΨK : ∀ x ∈ K, ∃ N ∈ 𝓝 x, ∃ A : ℝ≥0, ∀ y ∈ N, ∀ z ∈ N,
      dist (extChartAt I x y) (extChartAt I x z) ≤ A * dist (Ψ y) (Ψ z))
    (hs : s.OrdConnected) {γ : ℕ → ℝ → M} (hγ : ∀ n, C.IsCausalCurveOn (γ n) s)
    {σ : ℕ → ℝ → ℝ} (hσ : ∀ n, MonotoneOn (σ n) s) (hσc : ∀ n, ContinuousOn (σ n) s)
    (hσs : ∀ n, MapsTo (σ n) s s) {Γ : ℝ → M} (hΓ : ContinuousOn Γ s) (hΓK : MapsTo Γ s K)
    {L : ℝ≥0} (hL : ∀ a ∈ s, ∀ b ∈ s, dist (Ψ (Γ a)) (Ψ (Γ b)) ≤ L * dist a b)
    {κ : ℝ} (hκ : 0 < κ)
    (hspeed : ∀ᶠ n in atTop, ∀ a ∈ s, ∀ b ∈ s, a ≤ b →
      ENNReal.ofReal (κ * (b - a)) ≤ eVariationOn (Ψ ∘ γ n) (Icc (σ n a) (σ n b)))
    (hpt : ∀ t ∈ s, Tendsto (fun n ↦ γ n (σ n t)) atTop (𝓝 (Γ t)))
    (hloc : ∀ a b, Icc a b ⊆ s → ∀ W, IsOpen W → MapsTo Γ (Icc a b) W →
      ∀ᶠ n in atTop, MapsTo (fun t ↦ γ n (σ n t)) (Icc a b) W) :
    C.IsCausalCurveOn Γ s := by
  have hLL : IsLocallyLipschitzCurveOn I Γ s := by
    intro t ht
    obtain ⟨N, hN, A, hA⟩ := hΨK (Γ t) (hΓK ht)
    refine ⟨s ∩ Γ ⁻¹' (N ∩ (chartAt H (Γ t)).source), inter_mem self_mem_nhdsWithin
      (hΓ t ht (inter_mem hN (chart_source_mem_nhds H (Γ t)))), A * L, fun u hu ↦ ?_,
      LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_⟩
    · rw [extChartAt_source]
      exact hu.2.2
    · calc dist ((extChartAt I (Γ t) ∘ Γ) u) ((extChartAt I (Γ t) ∘ Γ) v)
          ≤ A * dist (Ψ (Γ u)) (Ψ (Γ v)) := hA _ hu.2.1 _ hv.2.1
        _ ≤ A * (L * dist u v) := by gcongr; exact hL u hu.1 v hv.1
        _ = (A * L : ℝ≥0) * dist u v := by push_cast; ring
  refine (C.isCausalCurveOn_iff).2 ⟨hs, hLL, ?_⟩
  filter_upwards [hLL.ae_mdifferentiableWithinAt hs, hs.ae_restrict_mem_interior] with t hdiff hti
  have hsn : s ∈ 𝓝 t := mem_interior_iff_mem_nhds.1 hti
  have hsn' : ∀ᶠ u in 𝓝 t, u ∈ s := hsn
  have hts : t ∈ s := mem_of_mem_nhds hsn
  have hmd : MDifferentiableAt 𝓘(ℝ) I Γ t := hdiff.mdifferentiableAt hsn
  refine ⟨hmd, ?_⟩
  have hgd : HasDerivAt (extChartAt I (Γ t) ∘ Γ) (velocity I Γ t).2 t := by
    have h := (hmd.mdifferentiableWithinAt (s := univ)).hasDerivWithinAt_extChartAt
    rw [velocityWithin_univ] at h
    exact hasDerivWithinAt_univ.1 h
  have hsrc : ∀ᶠ y in 𝓝 (Γ t), y ∈ (chartAt H (Γ t)).source := chart_source_mem_nhds H (Γ t)
  -- the approximants stay near `Γ t` on short intervals after `t`
  have happrox : ∀ W, IsOpen W → Γ t ∈ W → ∃ δ > 0, ∀ u ∈ Ioc t (t + δ), u ∈ s ∧ Γ u ∈ W ∧
      ∀ᶠ n in atTop, σ n t ≤ σ n u ∧ C.IsCausalCurveOn (γ n) (Icc (σ n t) (σ n u)) ∧
        MapsTo (γ n) (Icc (σ n t) (σ n u)) W := by
    intro W hW hxW
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
      (hsn'.and (hmd.continuousAt.preimage_mem_nhds (hW.mem_nhds hxW)))
    refine ⟨ε / 2, half_pos hε, fun u hu ↦ ?_⟩
    have hmem : ∀ r ∈ Icc t u, r ∈ Metric.ball t ε := fun r hr ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hr.1)]
      linarith [hr.2, hu.2]
    have hsub : Icc t u ⊆ s := fun r hr ↦ (hball r (hmem r hr)).1
    have hmaps : MapsTo Γ (Icc t u) W := fun r hr ↦ (hball r (hmem r hr)).2
    have hus : u ∈ s := hsub ⟨hu.1.le, le_rfl⟩
    refine ⟨hus, hmaps ⟨hu.1.le, le_rfl⟩, ?_⟩
    filter_upwards [hloc t u hsub W hW hmaps] with n hn
    refine ⟨hσ n hts hus hu.1.le, (hγ n).mono (hs.out (hσs n hts) (hσs n hus)) ordConnected_Icc,
      fun r hr ↦ ?_⟩
    obtain ⟨r', hr', rfl⟩ := intermediate_value_Icc hu.1.le ((hσc n).mono hsub) hr
    exact hn hr'
  -- chords of the approximants pass to the limit
  have hlim : ∀ (l : StrongDual ℝ E) (u : ℝ), u ∈ s → Γ u ∈ (chartAt H (Γ t)).source →
      ∀ β : ℝ, (∀ᶠ n in atTop, β ≤ l (extChartAt I (Γ t) (γ n (σ n u)) -
        extChartAt I (Γ t) (γ n (σ n t)))) →
      β ≤ l (extChartAt I (Γ t) (Γ u) - extChartAt I (Γ t) (Γ t)) := by
    intro l u hus hΓu β hβ
    have hu' : Γ u ∈ (extChartAt I (Γ t)).source := by rw [extChartAt_source]; exact hΓu
    exact ge_of_tendsto ((l.continuous.tendsto _).comp
      (((continuousAt_extChartAt' hu').tendsto.comp (hpt u hus)).sub
        ((continuousAt_extChartAt' (mem_extChartAt_source (Γ t))).tendsto.comp
          (hpt t hts)))) hβ
  -- the velocity lies in the cone with `0` added
  have hmem : (velocity I Γ t).2 ∈ insert 0 (C.cone (Γ t) : Set (TangentSpace I (Γ t))) := by
    by_contra hv
    obtain ⟨l, hlpos, hlv⟩ := (C.cone (Γ t)).exists_pos_and_neg_of_notMem (E := E)
      (C.blunt (Γ t)) (hC.isClosed_insert_zero_cone (Γ t)) hv
    obtain ⟨c, hc, hev⟩ := hC.exists_eventually_mul_norm_le hlpos
    obtain ⟨W, hWP, hWo, hxW⟩ := eventually_nhds_iff.1 (hsrc.and hev)
    obtain ⟨δ, hδ, hu⟩ := happrox W hWo hxW
    refine absurd (hgd.le_of_forall_Ioc l hδ fun u hut ↦ ?_) (not_le.2 hlv)
    obtain ⟨hus, hΓu, hn⟩ := hu u hut
    rw [zero_mul]
    refine hlim l u hus (hWP _ hΓu).1 0 (hn.mono fun n ⟨hle, hcaus, hmaps⟩ ↦ ?_)
    exact (mul_nonneg hc.le (norm_nonneg _)).trans (hcaus.mul_norm_sub_le hc.le
      (fun y hy ↦ (hWP y hy).1) (fun y hy ↦ (hWP y hy).2) hle hmaps)
  -- the velocity does not vanish
  have hne : (velocity I Γ t).2 ≠ 0 := by
    obtain ⟨ω, hω⟩ := (C.cone (Γ t)).exists_pos (E := E) (C.blunt (Γ t))
      (hC.isClosed_insert_zero_cone (Γ t))
    obtain ⟨c, hc, hev⟩ := hC.exists_eventually_mul_norm_le hω
    obtain ⟨N, hN, A, hA⟩ := hΨ (Γ t)
    have hN' : ∀ᶠ y in 𝓝 (Γ t), y ∈ N := hN
    obtain ⟨W, hWP, hWo, hxW⟩ := eventually_nhds_iff.1 ((hsrc.and hev).and hN')
    obtain ⟨δ, hδ, hu⟩ := happrox W hWo hxW
    have hpos : 0 < c * κ / ((A : ℝ) + 1) := by positivity
    suffices hle : c * κ / ((A : ℝ) + 1) ≤ ω (velocity I Γ t).2 by
      intro h0
      have hω0 : ω (velocity I Γ t).2 = 0 := by
        rw [h0]
        exact map_zero ω
      rw [hω0] at hle
      exact absurd hle (not_le.2 hpos)
    refine hgd.le_of_forall_Ioc ω hδ fun u hut ↦ ?_
    obtain ⟨hus, hΓu, hn⟩ := hu u hut
    refine hlim ω u hus (hWP _ hΓu).1.1 _
      ((hn.and hspeed).mono fun n ⟨⟨hle, hcaus, hmaps⟩, hsp⟩ ↦ ?_)
    have hvarφ := hcaus.eVariationOn_le hc (fun y hy ↦ (hWP y hy).1.1)
      (fun y hy ↦ (hWP y hy).1.2) hle hmaps
    have hvarΨ : eVariationOn (Ψ ∘ γ n) (Icc (σ n t) (σ n u)) ≤
        ENNReal.ofReal ((A : ℝ) + 1) *
          eVariationOn (extChartAt I (Γ t) ∘ γ n) (Icc (σ n t) (σ n u)) := by
      refine eVariationOn.le_mul_of_edist_le fun y hy z hz ↦ ?_
      simp only [Function.comp_apply]
      rw [edist_dist, edist_dist, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ((hA _ (hWP _ (hmaps hy)).2 _
        (hWP _ (hmaps hz)).2).trans ?_)
      gcongr
      linarith
    have hchain : ENNReal.ofReal (κ * (u - t)) ≤ ENNReal.ofReal (((A : ℝ) + 1) *
        ((ω (extChartAt I (Γ t) (γ n (σ n u))) - ω (extChartAt I (Γ t) (γ n (σ n t)))) / c)) := by
      calc ENNReal.ofReal (κ * (u - t))
          ≤ eVariationOn (Ψ ∘ γ n) (Icc (σ n t) (σ n u)) := hsp t hts u hus hut.1.le
        _ ≤ ENNReal.ofReal ((A : ℝ) + 1) *
            eVariationOn (extChartAt I (Γ t) ∘ γ n) (Icc (σ n t) (σ n u)) := hvarΨ
        _ ≤ ENNReal.ofReal ((A : ℝ) + 1) * ENNReal.ofReal
            ((ω (extChartAt I (Γ t) (γ n (σ n u))) - ω (extChartAt I (Γ t) (γ n (σ n t)))) /
              c) := by gcongr
        _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
    rcases ENNReal.ofReal_le_ofReal_iff'.1 hchain with hchain | hchain
    · have hA1 : (0 : ℝ) < (A : ℝ) + 1 := by positivity
      have h2 : ((A : ℝ) + 1) * ((ω (extChartAt I (Γ t) (γ n (σ n u))) -
          ω (extChartAt I (Γ t) (γ n (σ n t)))) / c) = ((A : ℝ) + 1) *
          (ω (extChartAt I (Γ t) (γ n (σ n u))) - ω (extChartAt I (Γ t) (γ n (σ n t)))) / c := by
        ring
      rw [h2, le_div_iff₀ hc] at hchain
      rw [map_sub, div_mul_eq_mul_div, div_le_iff₀ hA1]
      linarith
    · exact absurd hchain (not_le.2 (mul_pos hκ (sub_pos.2 hut.1)))
  exact hmem.resolve_left hne

/-- **Length bound under strong causality.** Under strong causality on a compact set `K` of a
closed cone structure, the causal curves contained in `K` have uniformly bounded length, measured by
any map `Ψ` locally Lipschitz in charts. This is the bound behind O'Neill's Lemma 14.14 and the
length hypothesis of Minguzzi's Theorem 2.13. -/
theorem IsClosed.exists_eVariationOn_le [T2Space M] {F : Type*} [NormedAddCommGroup F]
    (hC : C.IsClosed) {K : Set M} (hK : IsCompact K) (hSC : C.IsStronglyCausalOn K) {Ψ : M → F}
    (hΨ : ∀ x, ∃ N ∈ 𝓝 x, ∃ A : ℝ≥0, ∀ y ∈ N, ∀ z ∈ N,
      dist (Ψ y) (Ψ z) ≤ A * dist (extChartAt I x y) (extChartAt I x z)) :
    ∃ L : ℝ, ∀ (γ : ℝ → M) (a b : ℝ), C.IsCausalCurveOn γ (Icc a b) → MapsTo γ (Icc a b) K →
      eVariationOn (Ψ ∘ γ) (Icc a b) ≤ ENNReal.ofReal L := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have key : ∀ x ∈ K, ∃ V ∈ 𝓝 x, ∃ Lx : ℝ, 0 ≤ Lx ∧ ∀ (γ : ℝ → M) (a b : ℝ),
      C.IsCausalCurveOn γ (Icc a b) → ∀ T ⊆ Icc a b, T.Nonempty → (∀ u ∈ T, γ u ∈ V) →
        eVariationOn (Ψ ∘ γ) (Icc (sInf T) (sSup T)) ≤ ENNReal.ofReal Lx := by
    intro x hx
    obtain ⟨ω, hω⟩ := (C.cone x).exists_pos (E := E) (C.blunt x) (hC.isClosed_insert_zero_cone x)
    obtain ⟨c, hc, hev⟩ := hC.exists_eventually_mul_norm_le hω
    obtain ⟨N, hN, A, hA⟩ := hΨ x
    have hN' : ∀ᶠ y in 𝓝 x, y ∈ N := hN
    have hsrc : ∀ᶠ y in 𝓝 x, y ∈ (chartAt H x).source := chart_source_mem_nhds H x
    have hωc : ∀ᶠ y in 𝓝 x, dist (ω (extChartAt I x y)) (ω (extChartAt I x x)) < 1 :=
      Metric.tendsto_nhds.1 (ω.continuous.continuousAt.comp (continuousAt_extChartAt x)) 1 one_pos
    obtain ⟨W, hW, hWc, hWsub⟩ := exists_mem_nhds_isClosed_subset (((hsrc.and hev).and hN').and hωc)
    obtain ⟨V, hV, hVW, hVcurve⟩ := isStronglyCausalAt_iff_forall_Icc.1 (hSC x hx) W hW
    refine ⟨V, hV, A * (2 / c), by positivity, fun γ a b hγ T hT hTne hTV ↦ ?_⟩
    have hbdd₁ : BddBelow T := ⟨a, fun u hu ↦ (hT hu).1⟩
    have hbdd₂ : BddAbove T := ⟨b, fun u hu ↦ (hT hu).2⟩
    have hal : a ≤ sInf T := le_csInf hTne fun u hu ↦ (hT hu).1
    have hrb : sSup T ≤ b := csSup_le hTne fun u hu ↦ (hT hu).2
    have hlr : sInf T ≤ sSup T := csInf_le_csSup hTne hbdd₁ hbdd₂
    have hsub : Icc (sInf T) (sSup T) ⊆ Icc a b := Icc_subset_Icc hal hrb
    have hγc : ContinuousOn γ (Icc a b) := fun u hu ↦
      hγ.isLocallyLipschitzCurveOn.continuousWithinAt hu
    have hmaps : MapsTo γ (Icc (sInf T) (sSup T)) W := by
      rcases hlr.eq_or_lt with hlr' | hlr'
      · intro u hu
        obtain ⟨u₀, hu₀⟩ := hTne
        have h1 : u₀ = sInf T :=
          le_antisymm ((le_csSup hbdd₂ hu₀).trans_eq hlr'.symm) (csInf_le hbdd₁ hu₀)
        rw [le_antisymm (hu.2.trans_eq hlr'.symm) hu.1, ← h1]
        exact hVW (hTV u₀ hu₀)
      · have hIoo : MapsTo γ (Ioo (sInf T) (sSup T)) W := by
          intro u hu
          obtain ⟨u₁, hu₁T, hu₁⟩ := exists_lt_of_csInf_lt hTne hu.1
          obtain ⟨u₂, hu₂T, hu₂⟩ := exists_lt_of_lt_csSup hTne hu.2
          exact hVcurve γ u₁ u₂ (hγ.mono (Icc_subset_Icc (hT hu₁T).1 (hT hu₂T).2)
            ordConnected_Icc) (hTV u₁ hu₁T) (hTV u₂ hu₂T) ⟨hu₁.le, hu₂.le⟩
        intro u hu
        rw [← closure_Ioo hlr'.ne] at hu hsub
        exact hWc.closure_subset (closure_mono hIoo.image_subset
          ((hγc.mono hsub).image_closure (mem_image_of_mem γ hu)))
    have hγ' : C.IsCausalCurveOn γ (Icc (sInf T) (sSup T)) := hγ.mono hsub ordConnected_Icc
    have hvarφ := hγ'.eVariationOn_le hc (fun y hy ↦ (hWsub hy).1.1.1)
      (fun y hy ↦ (hWsub hy).1.1.2) hlr hmaps
    have hvarΨ : eVariationOn (Ψ ∘ γ) (Icc (sInf T) (sSup T)) ≤
        ENNReal.ofReal A * eVariationOn (extChartAt I x ∘ γ) (Icc (sInf T) (sSup T)) := by
      refine eVariationOn.le_mul_of_edist_le fun y hy z hz ↦ ?_
      simp only [Function.comp_apply]
      rw [edist_dist, edist_dist, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hA _ (hWsub (hmaps hy)).1.2 _ (hWsub (hmaps hz)).1.2)
    have hbound : (ω (extChartAt I x (γ (sSup T))) - ω (extChartAt I x (γ (sInf T)))) / c ≤
        2 / c := by
      have h1 := (hWsub (hmaps ⟨hlr, le_rfl⟩)).2
      have h2 := (hWsub (hmaps ⟨le_rfl, hlr⟩)).2
      rw [Real.dist_eq, abs_lt] at h1 h2
      gcongr
      linarith
    calc eVariationOn (Ψ ∘ γ) (Icc (sInf T) (sSup T))
        ≤ ENNReal.ofReal A * eVariationOn (extChartAt I x ∘ γ) (Icc (sInf T) (sSup T)) := hvarΨ
      _ ≤ ENNReal.ofReal A * ENNReal.ofReal (2 / c) := by
        gcongr
        exact hvarφ.trans (ENNReal.ofReal_le_ofReal hbound)
      _ = ENNReal.ofReal (A * (2 / c)) := (ENNReal.ofReal_mul A.2).symm
  choose! V hV Lx hLx0 hLx using key
  obtain ⟨t, htK, hcover⟩ := hK.elim_nhds_subcover V hV
  refine ⟨∑ x ∈ t, Lx x, fun γ a b hγ hγK ↦ ?_⟩
  rcases lt_or_ge b a with hba | hab
  · rw [Icc_eq_empty (not_le.2 hba), eVariationOn.subsingleton _ subsingleton_empty]
    exact zero_le
  classical
  let T : M → Set ℝ := fun x ↦ {u ∈ Icc a b | γ u ∈ V x}
  let l : M → ℝ := fun x ↦ if (T x).Nonempty then sInf (T x) else b + 1
  let r : M → ℝ := fun x ↦ if (T x).Nonempty then sSup (T x) else a
  have hcov : Icc a b ⊆ ⋃ x ∈ t, Icc (l x) (r x) := by
    intro u hu
    obtain ⟨x, hxt, hux⟩ := mem_iUnion₂.1 (hcover (hγK hu))
    have huT : u ∈ T x := ⟨hu, hux⟩
    refine mem_iUnion₂.2 ⟨x, hxt, ?_⟩
    have hne : (T x).Nonempty := ⟨u, huT⟩
    simp only [l, r, hne, ↓reduceIte]
    exact ⟨csInf_le (⟨a, fun v hv ↦ hv.1.1⟩ : BddBelow (T x)) huT,
      le_csSup (⟨b, fun v hv ↦ hv.1.2⟩ : BddAbove (T x)) huT⟩
  refine (eVariationOn.Icc_le_sum_of_subset t l r hcov).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun x hx ↦ hLx0 x (htK x hx)]
  refine Finset.sum_le_sum fun x hxt ↦ ?_
  by_cases hne : (T x).Nonempty
  · simp only [l, r, hne, ↓reduceIte]
    exact hLx x (htK x hxt) γ a b hγ (T x) (fun u hu ↦ hu.1) hne fun u hu ↦ hu.2
  · simp only [l, r, hne, ↓reduceIte]
    rw [Icc_eq_empty (not_le.2 (by linarith)), eVariationOn.subsingleton _ subsingleton_empty]
    exact zero_le

variable (C) in
/-- **Limit curve theorem for causal paths** (O'Neill, Lemma 14.14, with a genuine limit curve;
Minguzzi, Theorem 2.14 (i)). In a closed cone structure, let causal paths `c n` lie in a compact set
`K` on which strong causality holds, with initial points converging to `p` and final points to
`q ≠ p`. Then a subsequence, after increasing reparametrizations `σ n` of `[0, 1]`, converges
uniformly to a causal path from `p` to `q`.

O'Neill only obtains a broken geodesic and a length inequality, for a smooth metric; Minguzzi needs
a complete Riemannian metric `h` and `h`-arc-length parametrizations in the statement. Here the
convergence is in `C(unitInterval, M)` with the compact-open topology, and only the closedness of
the cone structure is used. -/
theorem exists_tendsto_isCausalPath [T2Space M] (hC : C.IsClosed) {K : Set M} (hK : IsCompact K)
    (hSC : C.IsStronglyCausalOn K) {c : ℕ → C(unitInterval, M)} (hc : ∀ n, C.IsCausalPath (c n))
    (hcK : ∀ n t, c n t ∈ K) {p q : M} (hp : Tendsto (fun n ↦ c n 0) atTop (𝓝 p))
    (hq : Tendsto (fun n ↦ c n 1) atTop (𝓝 q)) (hpq : p ≠ q) :
    ∃ (φ : ℕ → ℕ) (σ : ℕ → C(unitInterval, unitInterval)) (Γ : C(unitInterval, M)),
      StrictMono φ ∧ (∀ n, StrictMono (σ n) ∧ σ n 0 = 0 ∧ σ n 1 = 1) ∧
      C.IsCausalPath Γ ∧ Γ 0 = p ∧ Γ 1 = q ∧
      Tendsto (fun n ↦ (c (φ n)).comp (σ n)) atTop (𝓝 Γ) := by
  classical
  -- a bump-covering embedding of a neighbourhood of `K`
  obtain ⟨t, ⟨fs⟩⟩ := SmoothBumpCovering.exists_of_isCompact (I := I) hK
  set w : t → ℝ := fun _ ↦ 1
  have hw : ∀ i, w i ≠ 0 := fun _ ↦ one_ne_zero
  set Ψ := fs.lpEmbedding w
  have hΨc : Continuous Ψ := fs.continuous_lpEmbedding w
  have hΨinj : InjOn Ψ K := fs.injOn_lpEmbedding w hw
  have hpK : p ∈ K := hK.isClosed.mem_of_tendsto hp (Eventually.of_forall fun n ↦ hcK n 0)
  have hqK : q ∈ K := hK.isClosed.mem_of_tendsto hq (Eventually.of_forall fun n ↦ hcK n 1)
  -- the curves on `ℝ`
  set γ : ℕ → ℝ → M := fun n ↦ IccExtend zero_le_one (c n)
  have hγc : ∀ n, Continuous (γ n) := fun n ↦ continuous_IccExtend_iff.2 (c n).continuous
  have hγK : ∀ n, MapsTo (γ n) (Icc 0 1) K := fun n _ _ ↦ hcK n _
  have hγval : ∀ n (x : unitInterval), γ n x = c n x := fun n x ↦ IccExtend_val _ _ x
  have hγ0 : ∀ n, γ n 0 = c n 0 := fun n ↦ hγval n 0
  have hγ1 : ∀ n, γ n 1 = c n 1 := fun n ↦ hγval n 1
  obtain ⟨Lb, hLb⟩ := hC.exists_eVariationOn_le hK hSC (fs.exists_dist_lpEmbedding_le w)
  have hvarL : ∀ n, eVariationOn (Ψ ∘ γ n) (Icc 0 1) ≤ ENNReal.ofReal (max Lb 0) := fun n ↦
    (hLb (γ n) 0 1 (hc n) (hγK n)).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hbv : ∀ n, BoundedVariationOn (Ψ ∘ γ n) (Icc 0 1) := fun n ↦
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hvarL n)
  have hpause : ∀ n, ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a < b →
      eVariationOn (Ψ ∘ γ n) (Icc a b) ≠ 0 := by
    intro n a ha b hb hab h0
    obtain ⟨u, hu, hne⟩ := ((hc n).mono (Icc_subset_Icc ha.1 hb.2) ordConnected_Icc).exists_ne hab
    have hedist := (eVariationOn.eq_zero_iff _).1 h0 u hu a ⟨le_rfl, hab.le⟩
    exact hne (hΨinj (hγK n ⟨ha.1.trans hu.1, hu.2.trans hb.2⟩) (hγK n ha)
      (edist_eq_zero.1 hedist))
  choose σ hσmono hσ0 hσ1 hσspeed using fun n ↦
    exists_strictMono_eVariationOn_eq (hΨc.comp (hγc n)).continuousOn (hbv n) (hpause n)
  set ℓ : ℕ → ℝ := fun n ↦ (eVariationOn (Ψ ∘ γ n) (Icc 0 1)).toReal
  have hℓL : ∀ n, ℓ n ≤ max Lb 0 := fun n ↦
    ENNReal.toReal_le_of_le_ofReal (le_max_right _ _) (hvarL n)
  set L : ℝ≥0 := ⟨max Lb 0, le_max_right _ _⟩
  -- the reparametrized curves, read through `Ψ`
  set G : ℕ → C(unitInterval, lp (fun _ : t ↦ E × ℝ) ⊤) := fun n ↦
    (⟨Ψ, hΨc⟩ : C(M, lp (fun _ : t ↦ E × ℝ) ⊤)).comp ((c n).comp (σ n))
  have hdist : ∀ n (a b : unitInterval), a ≤ b → dist (G n a) (G n b) ≤ ℓ n * (b - a) := by
    intro n a b hab
    have hab' : 0 ≤ (b : ℝ) - a := sub_nonneg.2 (Subtype.coe_le_coe.2 hab)
    have h := eVariationOn.edist_le (Ψ ∘ γ n) (s := Icc (σ n a : ℝ) (σ n b))
      (left_mem_Icc.2 ((hσmono n).monotone hab)) (right_mem_Icc.2 ((hσmono n).monotone hab))
    rw [hσspeed n a b hab, edist_dist, Function.comp_apply, Function.comp_apply, hγval, hγval,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg hab')] at h
    exact h
  have hGS : ∀ n, G n ∈ {g : C(unitInterval, lp (fun _ : t ↦ E × ℝ) ⊤) |
      LipschitzWith L g ∧ ∀ x, g x ∈ Ψ '' K} := by
    intro n
    refine ⟨LipschitzWith.of_dist_le_mul fun a b ↦ ?_, fun x ↦ ⟨_, hcK n _, rfl⟩⟩
    have hL : ∀ a b : unitInterval, a ≤ b → dist (G n a) (G n b) ≤ L * dist a b := by
      intro a b hab
      have hab' : 0 ≤ (b : ℝ) - a := sub_nonneg.2 (Subtype.coe_le_coe.2 hab)
      rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg hab']
      exact (hdist n a b hab).trans (mul_le_mul_of_nonneg_right (hℓL n) hab')
    rcases le_total a b with hab | hba
    · exact hL a b hab
    · rw [dist_comm, dist_comm a]
      exact hL b a hba
  obtain ⟨Glim, hGlimS, φ, hφ, hlim⟩ :=
    (ContinuousMap.isCompact_setOf_lipschitzWith L fun _ ↦ hK.image hΨc).tendsto_subseq hGS
  -- the limit curve, through the embedding of `K`
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  set ΨK : C(K, lp (fun _ : t ↦ E × ℝ) ⊤) := ⟨fun x ↦ Ψ x, hΨc.comp continuous_subtype_val⟩
  have : Nonempty K := ⟨⟨p, hpK⟩⟩
  have hemb : Topology.IsClosedEmbedding ΨK :=
    ΨK.continuous.isClosedEmbedding fun a b h ↦ Subtype.ext (hΨinj a.2 b.2 h)
  set Γ₀ : unitInterval → K := fun x ↦ Function.invFun ΨK (Glim x)
  have hΓ₀ : ∀ x, ΨK (Γ₀ x) = Glim x := fun x ↦ Function.invFun_eq (by
    obtain ⟨y, hy, hxy⟩ := hGlimS.2 x
    exact ⟨⟨y, hy⟩, hxy⟩)
  have hcomp : ⇑ΨK ∘ Γ₀ = ⇑Glim := funext hΓ₀
  have hΓ₀c : Continuous Γ₀ := hemb.isInducing.continuous_iff.2 (hcomp ▸ Glim.continuous)
  set Γ₀' : C(unitInterval, K) := ⟨Γ₀, hΓ₀c⟩
  set Γ : C(unitInterval, M) := (⟨Subtype.val, continuous_subtype_val⟩ : C(K, M)).comp Γ₀'
  set D : ℕ → C(unitInterval, K) := fun n ↦ ⟨fun x ↦ ⟨c (φ n) (σ (φ n) x), hcK _ _⟩,
    ((c (φ n)).continuous.comp (σ (φ n)).continuous).subtype_mk _⟩
  have hD : Tendsto D atTop (𝓝 Γ₀') := by
    rw [(ContinuousMap.isInducing_postcomp ΨK hemb.isInducing).tendsto_nhds_iff]
    have hfun : ΨK.comp ∘ D = G ∘ φ := funext fun n ↦ ContinuousMap.ext fun x ↦ rfl
    have hΓG : ΨK.comp Γ₀' = Glim := ContinuousMap.ext hΓ₀
    rw [hfun, hΓG]
    exact hlim
  have hconv : Tendsto (fun n ↦ (c (φ n)).comp (σ (φ n))) atTop (𝓝 Γ) :=
    ((ContinuousMap.continuous_postcomp (⟨Subtype.val, continuous_subtype_val⟩ : C(K, M))).tendsto
      Γ₀').comp hD
  have heval : ∀ x : unitInterval, Tendsto (fun n ↦ c (φ n) (σ (φ n) x)) atTop (𝓝 (Γ x)) :=
    fun x ↦ ((continuous_eval_const x).tendsto Γ).comp hconv
  have heval0 : Tendsto (fun n ↦ c (φ n) 0) atTop (𝓝 (Γ 0)) := by simpa [hσ0] using heval 0
  have heval1 : Tendsto (fun n ↦ c (φ n) 1) atTop (𝓝 (Γ 1)) := by simpa [hσ1] using heval 1
  have hΓp : Γ 0 = p := tendsto_nhds_unique heval0 (hp.comp hφ.tendsto_atTop)
  have hΓq : Γ 1 = q := tendsto_nhds_unique heval1 (hq.comp hφ.tendsto_atTop)
  refine ⟨φ, fun n ↦ σ (φ n), Γ, hφ, fun n ↦ ⟨hσmono _, hσ0 _, hσ1 _⟩, ?_, hΓp, hΓq, hconv⟩
  -- the limit is causal
  have hΨΓ : ∀ x : unitInterval, Ψ (Γ x) = Glim x := hΓ₀
  have hκpos : 0 < dist (Ψ p) (Ψ q) := dist_pos.2 fun h ↦ hpq (hΨinj hpK hqK h)
  have hℓlow : ∀ n, dist (Ψ (c n 0)) (Ψ (c n 1)) ≤ ℓ n := by
    intro n
    have h := ENNReal.toReal_mono (hbv n) (eVariationOn.edist_le (Ψ ∘ γ n)
      (left_mem_Icc.2 (zero_le_one' ℝ)) (right_mem_Icc.2 (zero_le_one' ℝ)))
    rwa [edist_dist, ENNReal.toReal_ofReal dist_nonneg, Function.comp_apply,
      Function.comp_apply, hγ0, hγ1] at h
  have hev : ∀ᶠ n in atTop, dist (Ψ p) (Ψ q) / 2 ≤ ℓ (φ n) := by
    have hlimd : Tendsto (fun n ↦ dist (Ψ (c n 0)) (Ψ (c n 1))) atTop (𝓝 (dist (Ψ p) (Ψ q))) :=
      ((hΨc.tendsto p).comp hp).dist ((hΨc.tendsto q).comp hq)
    filter_upwards [hφ.tendsto_atTop.eventually
      (hlimd.eventually (lt_mem_nhds (half_lt_self hκpos)))] with n hn
    exact hn.le.trans (hℓlow _)
  set σ' : ℕ → ℝ → ℝ := fun n r ↦ (σ (φ n) (projIcc 0 1 zero_le_one r) : ℝ)
  have hσ'val : ∀ n r (hr : r ∈ Icc (0 : ℝ) 1), γ (φ n) (σ' n r) = c (φ n) (σ (φ n) ⟨r, hr⟩) :=
    fun n r hr ↦ by simp only [σ', projIcc_of_mem _ hr, hγval]
  refine hC.isCausalCurveOn_of_tendsto (γ := fun n ↦ γ (φ n)) (σ := σ')
    (Γ := IccExtend zero_le_one Γ) (fs.exists_dist_lpEmbedding_le w)
    (fun x hx ↦ fs.exists_dist_extChartAt_le w hw hx) ordConnected_Icc (fun n ↦ hc (φ n))
    (fun n a _ b _ hab ↦ Subtype.coe_le_coe.2 ((hσmono (φ n)).monotone
      (monotone_projIcc (h := zero_le_one) hab)))
    (fun n ↦ (continuous_subtype_val.comp ((σ (φ n)).continuous.comp
      continuous_projIcc)).continuousOn) (fun n r _ ↦ (σ (φ n) _).2)
    (continuous_IccExtend_iff.2 Γ.continuous).continuousOn (fun r _ ↦ (Γ₀ _).2) (L := L)
    ?_ (half_pos hκpos) ?_ ?_ ?_
  · intro a ha b hb
    have h := hGlimS.1.dist_le_mul ⟨a, ha⟩ ⟨b, hb⟩
    rw [← hΨΓ, ← hΨΓ] at h
    simpa only [IccExtend_of_mem _ _ ha, IccExtend_of_mem _ _ hb, Subtype.dist_eq] using h
  · filter_upwards [hev] with n hn a ha b hb hab
    have hab' : (⟨a, ha⟩ : unitInterval) ≤ ⟨b, hb⟩ := hab
    have h := hσspeed (φ n) ⟨a, ha⟩ ⟨b, hb⟩ hab'
    simp only [σ', projIcc_of_mem _ ha, projIcc_of_mem _ hb]
    rw [h]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hn (sub_nonneg.2 hab))
  · intro r hr
    simp only [hσ'val _ _ hr, IccExtend_of_mem _ _ hr]
    exact heval ⟨r, hr⟩
  · intro a b hsub W hW hmaps
    have hQ : IsCompact {x : unitInterval | (x : ℝ) ∈ Icc a b} :=
      (isClosed_Icc.preimage continuous_subtype_val).isCompact
    have hopen := ContinuousMap.isOpen_setOfPred_mapsTo hQ hW
    have hΓmem : MapsTo Γ {x : unitInterval | (x : ℝ) ∈ Icc a b} W := fun x hx ↦ by
      have h := hmaps hx
      rwa [IccExtend_val] at h
    filter_upwards [hconv (hopen.mem_nhds hΓmem)] with n hn r hr
    simp only [hσ'val n r (hsub hr)]
    exact hn (x := ⟨r, hsub hr⟩) hr

variable (C) in
/-- **Limit curve theorem for future inextendible causal curves** (Minguzzi, Lemma 2.1, p. 28, for
the future half). In a closed cone structure on a `σ`-compact manifold, future inextendible causal
rays from points converging to `p` have a subsequence that, after increasing homeomorphic
reparametrizations `σ n` of `[0, ∞)`, converges locally uniformly to a future inextendible causal
ray from `p`.

Minguzzi assumes a complete Riemannian metric `h` and `h`-arc-length parametrizations in the
statement; here the convergence is in `C(Ici 0, M)` with the compact-open topology, and a proper
bump-covering embedding in `ℓ^∞` replaces `h` in the proof. -/
theorem exists_tendsto_isFutureInextendible [T2Space M] [SigmaCompactSpace M] (hC : C.IsClosed)
    {c : ℕ → C(Ici (0 : ℝ), M)} (hc : ∀ n, C.IsCausalCurveOn (IciExtend (c n)) (Ici 0))
    (hinext : ∀ n, IsFutureInextendibleOn (IciExtend (c n)) (Ici 0)) {p : M}
    (hp : Tendsto (fun n ↦ c n ⟨0, mem_Ici.2 le_rfl⟩) atTop (𝓝 p)) :
    ∃ (φ : ℕ → ℕ) (σ : ℕ → C(Ici (0 : ℝ), Ici (0 : ℝ))) (Γ : C(Ici (0 : ℝ), M)),
      StrictMono φ ∧
      (∀ n, StrictMono (σ n) ∧ Function.Surjective (σ n) ∧
        σ n ⟨0, mem_Ici.2 le_rfl⟩ = ⟨0, mem_Ici.2 le_rfl⟩) ∧
      C.IsCausalCurveOn (IciExtend Γ) (Ici 0) ∧ IsFutureInextendibleOn (IciExtend Γ) (Ici 0) ∧
      Γ ⟨0, mem_Ici.2 le_rfl⟩ = p ∧ Tendsto (fun n ↦ (c (φ n)).comp (σ n)) atTop (𝓝 Γ) := by
  classical
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have : LocallyCompactSpace (Ici (0 : ℝ)) := isClosed_Ici.locallyCompactSpace
  -- a proper bump-covering embedding of `M`
  obtain ⟨ι, fs, -⟩ := SmoothBumpCovering.exists_isSubordinate (M := M) I isClosed_univ
    (U := fun _ ↦ univ) fun _ _ ↦ univ_mem
  obtain ⟨w, hw1, hwf⟩ := fs.exists_weight
  have hw : ∀ i, w i ≠ 0 := fun i ↦ (zero_lt_one.trans_le (hw1 i)).ne'
  set Ψ := fs.lpEmbedding w
  have hΨc : Continuous Ψ := fs.continuous_lpEmbedding w
  have hΨinj : Function.Injective Ψ := fs.injective_lpEmbedding w hw
  have hΨemb : Topology.IsClosedEmbedding Ψ :=
    .of_continuous_injective_isClosedMap hΨc hΨinj (fs.isProperMap_lpEmbedding w hwf).isClosedMap
  have hΨU := fs.exists_dist_lpEmbedding_le w
  have h0 : (0 : ℝ) ∈ Ici (0 : ℝ) := mem_Ici.2 le_rfl
  -- the curves on `ℝ`
  set γ : ℕ → ℝ → M := fun n ↦ IciExtend (c n)
  have hγc : ∀ n, Continuous (γ n) := fun n ↦ continuous_IciExtend_iff.2 (c n).continuous
  have hγval : ∀ n (x : Ici (0 : ℝ)), γ n x = c n x := fun n x ↦ IciExtend_of_mem _ x.2
  have hbv : ∀ n, LocallyBoundedVariationOn (Ψ ∘ γ n) (Ici 0) := by
    intro n a b ha hb
    obtain ⟨K, hK⟩ := (((hc n).isLocallyLipschitzCurveOn.locallyLipschitzOn_comp hΨU).mono
      inter_subset_left).exists_lipschitzOnWith_of_compact (isCompact_Icc.inter_left isClosed_Ici)
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ?_)
      (hK.comp_eVariationOn_le (g := id) (mapsTo_id _))
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((eVariationOn.mono id inter_subset_right).trans_eq (eVariationOn_id_Icc a b))
  have hpause : ∀ n, ∀ a ∈ Ici (0 : ℝ), ∀ b ∈ Ici (0 : ℝ), a < b →
      eVariationOn (Ψ ∘ γ n) (Icc a b) ≠ 0 := by
    intro n a ha b hb hab h0'
    obtain ⟨u, hu, hne⟩ := ((hc n).mono (Icc_subset_Ici_iff hab.le |>.2 ha)
      ordConnected_Icc).exists_ne hab
    exact hne (hΨinj (edist_eq_zero.1 ((eVariationOn.eq_zero_iff _).1 h0' u hu a
      ⟨le_rfl, hab.le⟩)))
  have htop : ∀ n, eVariationOn (Ψ ∘ γ n) (Ici 0) = ⊤ := by
    intro n
    by_contra hfin
    obtain ⟨l, hl⟩ := BoundedVariationOn.exists_tendsto_atTop (f := Ψ ∘ γ n) hfin
    rw [inf_eq_right.2 (le_principal_iff.2 (Ici_mem_atTop 0))] at hl
    have hl' : Tendsto (fun t : Ici (0 : ℝ) ↦ Ψ (γ n t)) atTop (𝓝 l) :=
      tendsto_comp_val_Ici_atTop.2 hl
    obtain ⟨x, rfl⟩ := hΨemb.isClosed_range.mem_of_tendsto hl'
      (Eventually.of_forall fun t ↦ mem_range_self _)
    exact hinext n x (mem_univ x)
      ((hΨemb.isInducing.tendsto_nhds_iff (f := fun t : Ici (0 : ℝ) ↦ γ n t)).2 hl')
  choose σ hσmono hσsurj hσ0 hσspeed using fun n ↦ exists_strictMono_eVariationOn_eq_Ici
    (hΨc.comp (hγc n)).continuousOn (hbv n) (htop n) (hpause n)
  -- the reparametrized curves, read through `Ψ`
  set G : ℕ → C(Ici (0 : ℝ), lp (fun _ : ι ↦ E × ℝ) ⊤) := fun n ↦
    (⟨Ψ, hΨc⟩ : C(M, lp (fun _ : ι ↦ E × ℝ) ⊤)).comp ((c n).comp (σ n))
  have hdist : ∀ n (a b : Ici (0 : ℝ)), a ≤ b → dist (G n a) (G n b) ≤ b - a := by
    intro n a b hab
    have hab' : 0 ≤ (b : ℝ) - a := sub_nonneg.2 (Subtype.coe_le_coe.2 hab)
    have h := eVariationOn.edist_le (Ψ ∘ γ n) (s := Icc (σ n a : ℝ) (σ n b))
      (left_mem_Icc.2 ((hσmono n).monotone hab)) (right_mem_Icc.2 ((hσmono n).monotone hab))
    rw [hσspeed n a b hab, edist_dist, Function.comp_apply, Function.comp_apply, hγval, hγval,
      ENNReal.ofReal_le_ofReal_iff hab'] at h
    exact h
  have hlip : ∀ n, LipschitzWith 1 (G n) := by
    intro n
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    have hL : ∀ a b : Ici (0 : ℝ), a ≤ b → dist (G n a) (G n b) ≤ (1 : ℝ≥0) * dist a b := by
      intro a b hab
      rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 (Subtype.coe_le_coe.2 hab)), NNReal.coe_one, one_mul]
      exact hdist n a b hab
    rcases le_total a b with hab | hba
    · exact hL a b hab
    · rw [dist_comm, dist_comm a]
      exact hL b a hba
  set Q : Ici (0 : ℝ) → Set (lp (fun _ : ι ↦ E × ℝ) ⊤) := fun x ↦
    Ψ '' (Ψ ⁻¹' Metric.closedBall (Ψ p) ((x : ℝ) + 1))
  have hQ : ∀ x, IsCompact (Q x) := fun x ↦
    (fs.isCompact_preimage_closedBall w hwf _ _).image hΨc
  have hGQ : ∀ᶠ n in atTop, G n ∈ {g : C(Ici (0 : ℝ), lp (fun _ : ι ↦ E × ℝ) ⊤) |
      LipschitzWith 1 g ∧ ∀ x, g x ∈ Q x} := by
    filter_upwards [((hΨc.tendsto p).comp hp).eventually (Metric.ball_mem_nhds (Ψ p) one_pos)]
      with n hn
    refine ⟨hlip n, fun x ↦ ⟨c n (σ n x), ?_, rfl⟩⟩
    have h1 : dist (G n ⟨0, h0⟩) (G n x) ≤ (x : ℝ) := by
      simpa using hdist n ⟨0, h0⟩ x (Subtype.coe_le_coe.1 x.2)
    have h2 : G n ⟨0, h0⟩ = Ψ (c n ⟨0, h0⟩) := by
      simp only [G, ContinuousMap.comp_apply, ContinuousMap.coe_mk, hσ0]
    rw [h2] at h1
    have h3 : dist (Ψ (c n ⟨0, h0⟩)) (Ψ p) < 1 := hn
    rw [mem_preimage, Metric.mem_closedBall]
    calc dist (Ψ (c n (σ n x))) (Ψ p) ≤ dist (G n x) (Ψ (c n ⟨0, h0⟩)) +
          dist (Ψ (c n ⟨0, h0⟩)) (Ψ p) := dist_triangle _ _ _
      _ ≤ (x : ℝ) + 1 := by rw [dist_comm] at h1; linarith
  obtain ⟨Glim, hGlimS, φ, hφ, hlim⟩ :=
    (ContinuousMap.isCompact_setOf_lipschitzWith 1 hQ).tendsto_subseq' hGQ.frequently
  -- the limit curve
  have : Nonempty M := ⟨p⟩
  set Γ₀ : Ici (0 : ℝ) → M := fun x ↦ Function.invFun Ψ (Glim x)
  have hΓ₀ : ∀ x, Ψ (Γ₀ x) = Glim x := fun x ↦ Function.invFun_eq (by
    obtain ⟨y, -, hxy⟩ := hGlimS.2 x
    exact ⟨y, hxy⟩)
  have hcomp : Ψ ∘ Γ₀ = ⇑Glim := funext hΓ₀
  have hΓ₀c : Continuous Γ₀ := hΨemb.isInducing.continuous_iff.2 (hcomp ▸ Glim.continuous)
  set Γ : C(Ici (0 : ℝ), M) := ⟨Γ₀, hΓ₀c⟩
  have hconv : Tendsto (fun n ↦ (c (φ n)).comp (σ (φ n))) atTop (𝓝 Γ) := by
    rw [(ContinuousMap.isInducing_postcomp ⟨Ψ, hΨc⟩ hΨemb.isInducing).tendsto_nhds_iff]
    have hfun : (ContinuousMap.comp ⟨Ψ, hΨc⟩ ∘ fun n ↦ (c (φ n)).comp (σ (φ n))) = G ∘ φ :=
      funext fun n ↦ ContinuousMap.ext fun x ↦ rfl
    have hΓG : (⟨Ψ, hΨc⟩ : C(M, lp (fun _ : ι ↦ E × ℝ) ⊤)).comp Γ = Glim := ContinuousMap.ext hΓ₀
    rw [hfun, hΓG]
    exact hlim
  have heval : ∀ x : Ici (0 : ℝ), Tendsto (fun n ↦ c (φ n) (σ (φ n) x)) atTop (𝓝 (Γ x)) :=
    fun x ↦ ((continuous_eval_const x).tendsto Γ).comp hconv
  have heval0 : Tendsto (fun n ↦ c (φ n) ⟨0, h0⟩) atTop (𝓝 (Γ ⟨0, h0⟩)) := by
    simpa [hσ0] using heval ⟨0, h0⟩
  have hΓp : Γ ⟨0, h0⟩ = p := tendsto_nhds_unique heval0 (hp.comp hφ.tendsto_atTop)
  set σ' : ℕ → ℝ → ℝ := fun n r ↦ (σ (φ n) (projIci 0 r) : ℝ)
  have hσ'val : ∀ n r (hr : r ∈ Ici (0 : ℝ)), γ (φ n) (σ' n r) = c (φ n) (σ (φ n) ⟨r, hr⟩) :=
    fun n r hr ↦ by simp only [σ', projIci_of_mem hr, hγval]
  have hloc : ∀ a b, Icc a b ⊆ Ici (0 : ℝ) → ∀ W, IsOpen W → MapsTo (IciExtend Γ) (Icc a b) W →
      ∀ᶠ n in atTop, MapsTo (fun t ↦ γ (φ n) (σ' n t)) (Icc a b) W := by
    intro a b hsub W hW hmaps
    have hQ' : IsCompact {x : Ici (0 : ℝ) | (x : ℝ) ∈ Icc a b} :=
      isClosed_Ici.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_Icc
    have hopen := ContinuousMap.isOpen_setOfPred_mapsTo hQ' hW
    have hΓmem : MapsTo Γ {x : Ici (0 : ℝ) | (x : ℝ) ∈ Icc a b} W := fun x hx ↦ by
      have h := hmaps hx
      rwa [IciExtend_of_mem _ x.2] at h
    filter_upwards [hconv (hopen.mem_nhds hΓmem)] with n hn r hr
    simp only [hσ'val n r (hsub hr)]
    exact hn (x := ⟨r, hsub hr⟩) hr
  refine ⟨φ, fun n ↦ σ (φ n), Γ, hφ, fun n ↦ ⟨hσmono _, hσsurj _, hσ0 _⟩, ?_, ?_, hΓp, hconv⟩
  · -- the limit is causal
    refine hC.isCausalCurveOn_of_tendsto (γ := fun n ↦ γ (φ n)) (σ := σ') (Γ := IciExtend Γ)
      (K := univ) hΨU (fun x _ ↦ fs.exists_dist_extChartAt_le w hw (mem_univ x)) ordConnected_Ici
      (fun n ↦ hc (φ n))
      (fun n a _ b _ hab ↦ Subtype.coe_le_coe.2 ((hσmono (φ n)).monotone (monotone_projIci hab)))
      (fun n ↦ (continuous_subtype_val.comp ((σ (φ n)).continuous.comp
        continuous_projIci)).continuousOn) (fun n r _ ↦ (σ (φ n) _).2)
      (continuous_IciExtend_iff.2 Γ.continuous).continuousOn (mapsTo_univ _ _) (L := 1)
      ?_ one_pos ?_ ?_ hloc
    · intro a ha b hb
      have hΨΓ : ∀ x, Ψ (Γ x) = Glim x := hΓ₀
      have h := (hGlimS.1).dist_le_mul ⟨a, ha⟩ ⟨b, hb⟩
      rw [← hΨΓ, ← hΨΓ] at h
      simpa only [IciExtend_of_mem _ ha, IciExtend_of_mem _ hb, Subtype.dist_eq] using h
    · refine Eventually.of_forall fun n a ha b hb hab ↦ ?_
      have hab' : (⟨a, ha⟩ : Ici (0 : ℝ)) ≤ ⟨b, hb⟩ := hab
      simp only [σ', projIci_of_mem ha, projIci_of_mem hb]
      rw [one_mul, hσspeed (φ n) ⟨a, ha⟩ ⟨b, hb⟩ hab']
    · intro r hr
      simp only [hσ'val _ _ hr, IciExtend_of_mem _ hr]
      exact heval ⟨r, hr⟩
  · -- the limit is future inextendible
    intro x _ htend
    obtain ⟨ω, hω⟩ := (C.cone x).exists_pos (E := E) (C.blunt x) (hC.isClosed_insert_zero_cone x)
    obtain ⟨c₀, hc₀, hev⟩ := hC.exists_eventually_mul_norm_le hω
    obtain ⟨N, hN, A, hA⟩ := hΨU x
    have hN' : ∀ᶠ y in 𝓝 x, y ∈ N := hN
    have hsrc : ∀ᶠ y in 𝓝 x, y ∈ (chartAt H x).source := chart_source_mem_nhds H x
    have hωc : ∀ᶠ y in 𝓝 x, dist (ω (extChartAt I x y)) (ω (extChartAt I x x)) < 1 :=
      Metric.tendsto_nhds.1 (ω.continuous.continuousAt.comp (continuousAt_extChartAt x)) 1 one_pos
    obtain ⟨W, hWP, hWo, hxW⟩ := eventually_nhds_iff.1 (((hsrc.and hev).and hN').and hωc)
    obtain ⟨T, hT⟩ := eventually_atTop.1 (htend (hWo.mem_nhds hxW))
    set b : ℝ := T + 2 * ((A : ℝ) + 1) / c₀ + 1
    have hTb : (T : ℝ) ≤ b := by
      have : 0 ≤ 2 * ((A : ℝ) + 1) / c₀ := by positivity
      linarith
    have hb0 : b ∈ Ici (0 : ℝ) := le_trans T.2 hTb
    have hsub : Icc (T : ℝ) b ⊆ Ici (0 : ℝ) := fun r hr ↦ le_trans T.2 hr.1
    have hmapsΓ : MapsTo (IciExtend Γ) (Icc (T : ℝ) b) W := fun r hr ↦ by
      exact hT ⟨r, hsub hr⟩ (Subtype.coe_le_coe.1 hr.1)
    obtain ⟨n, hn⟩ := (hloc T b hsub W hWo hmapsΓ).exists
    -- the approximant on `[σ T, σ b]` is a causal curve in `W`
    have hle : σ' n T ≤ σ' n b :=
      Subtype.coe_le_coe.2 ((hσmono (φ n)).monotone (monotone_projIci hTb))
    have hcaus : C.IsCausalCurveOn (γ (φ n)) (Icc (σ' n T) (σ' n b)) :=
      (hc (φ n)).mono (Icc_subset_Ici_iff hle |>.2 (σ (φ n) _).2) ordConnected_Icc
    have hmaps : MapsTo (γ (φ n)) (Icc (σ' n T) (σ' n b)) W := by
      intro r hr
      have hσc : ContinuousOn (σ' n) (Icc (T : ℝ) b) := (continuous_subtype_val.comp
        ((σ (φ n)).continuous.comp continuous_projIci)).continuousOn
      obtain ⟨r', hr', rfl⟩ := intermediate_value_Icc hTb hσc hr
      exact hn hr'
    have hvarφ := hcaus.eVariationOn_le hc₀ (fun y hy ↦ (hWP y hy).1.1.1)
      (fun y hy ↦ (hWP y hy).1.1.2) hle hmaps
    have hvarΨ : eVariationOn (Ψ ∘ γ (φ n)) (Icc (σ' n T) (σ' n b)) ≤
        ENNReal.ofReal ((A : ℝ) + 1) *
          eVariationOn (extChartAt I x ∘ γ (φ n)) (Icc (σ' n T) (σ' n b)) := by
      refine eVariationOn.le_mul_of_edist_le fun y hy z hz ↦ ?_
      simp only [Function.comp_apply]
      rw [edist_dist, edist_dist, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ((hA _ (hWP _ (hmaps hy)).1.2 _
        (hWP _ (hmaps hz)).1.2).trans ?_)
      gcongr
      linarith
    have hspeedn : eVariationOn (Ψ ∘ γ (φ n)) (Icc (σ' n T) (σ' n b)) =
        ENNReal.ofReal (b - T) := by
      have hTb' : T ≤ (⟨b, hb0⟩ : Ici (0 : ℝ)) := Subtype.coe_le_coe.1 hTb
      simp only [σ', projIci_of_mem T.2, projIci_of_mem hb0]
      exact hσspeed (φ n) T ⟨b, hb0⟩ hTb'
    have hω1 := (hWP _ (hmaps (right_mem_Icc.2 hle))).2
    have hω2 := (hWP _ (hmaps (left_mem_Icc.2 hle))).2
    rw [Real.dist_eq, abs_lt] at hω1 hω2
    have hchain : ENNReal.ofReal (b - T) ≤ ENNReal.ofReal (((A : ℝ) + 1) * (2 / c₀)) := by
      calc ENNReal.ofReal (b - T) = eVariationOn (Ψ ∘ γ (φ n)) (Icc (σ' n T) (σ' n b)) :=
            hspeedn.symm
        _ ≤ ENNReal.ofReal ((A : ℝ) + 1) *
            eVariationOn (extChartAt I x ∘ γ (φ n)) (Icc (σ' n T) (σ' n b)) := hvarΨ
        _ ≤ ENNReal.ofReal ((A : ℝ) + 1) * ENNReal.ofReal (2 / c₀) := by
          gcongr
          refine hvarφ.trans (ENNReal.ofReal_le_ofReal ?_)
          gcongr
          linarith
        _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hchain
    have : (b : ℝ) - T = 2 * ((A : ℝ) + 1) / c₀ + 1 := by simp only [b]; ring
    rw [this] at hchain
    have h2 : ((A : ℝ) + 1) * (2 / c₀) = 2 * ((A : ℝ) + 1) / c₀ := by ring
    linarith

end Limit

end Manifold.ConeStructure
