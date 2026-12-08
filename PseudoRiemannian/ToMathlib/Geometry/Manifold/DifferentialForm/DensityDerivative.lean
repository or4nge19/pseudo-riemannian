/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.DifferentialForm.DensityPositivity
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.DifferentialForm.VolumeDensity

/-!
# Differentiating the density integral under a parameter

The density integral `Manifold.densityIntegral` (Bourbaki, *Variétés* 10.1–10.4) is linear and has
dominated convergence (`Manifold.densityIntegrable_and_tendsto_densityIntegral`). This file
differentiates it along a real parameter, from that dominated convergence theorem. Proved in
DeSitterObservers for the first variation of the Einstein–Hilbert integral (gate 21d V4) and moved
here, its host.

* `Manifold.DensityIntegrable.const_smul`, `Manifold.densityIntegral_const_smul`: homogeneity.
* `Manifold.apply_eq_abs_det_smul_apply_finBasis`,
  `Manifold.exists_forall_apply_eq_smul_chartDensity`: a density with the `|det|` law is read on
  any frame `b` from the model basis `e`, `ρ x b = |det L| • ρ x e` with `L e = b`, and from the
  chart frame at `x` in any chart, with a factor independent of the density; so bounds and
  derivatives need only be checked on one frame.
* `Manifold.continuousWithinAt_chartDensity_mul_volumeDensity`,
  `Manifold.densityIntegrable_mul_volumeDensity`: a continuous function of compact support
  against the volume density of a continuous field of forms is integrable.
* `Manifold.DensityIntegrable.of_norm_le`: a density measurable in every chart and dominated by
  an integrable one is integrable.
* `Manifold.densityIntegrable_and_hasDerivAt_densityIntegral`: **differentiation under the density
  integral**. For densities `ρ s` with the `|det|` law, integrable for `s` near `s₀`, with
  `‖ρ s - ρ s₀‖ ≤ C |s - s₀| ‖ρ₀‖` for one integrable `ρ₀`, and pointwise derivative `ρ'` at
  `s₀` off a chart-null set, `ρ'` is integrable and `d/ds ∫ ρ s = ∫ ρ'` at `s₀`; along a sequence,
  `Manifold.densityIntegrable_and_tendsto_slope_densityIntegral`. The measurability form
  `Manifold.densityIntegrable_and_hasDerivAt_densityIntegral_of_aestronglyMeasurable` asks, instead
  of integrability near `s₀`, measurability in every chart near `s₀` and integrability at `s₀`
  (Mathlib's `hasDerivAt_integral_of_dominated_loc_of_lip`,
  `Mathlib/Analysis/Calculus/ParametricIntegral.lean`).

**Hypotheses** of the derivative theorems (the measurability form was compiled once with each of
`hm`, `hi₀` deleted; the proof fails without either).
* The `|det|` laws: ROUTE (they make the integral of a difference the difference of integrals).
* Integrability of `ρ s` near `s₀`: ROUTE, the input of the tree's dominated convergence theorem
  `Manifold.densityIntegrable_and_tendsto_densityIntegral` (`Density.lean`); the measurability
  form replaces it by the two items below.
* Measurability in every chart near `s₀`: FORCED (on `ℝ`, `ρ s = s • 1_V dx` with `V ⊆ [0, 1]`
  not measurable: the domination holds with `ρ₀ = 1_{[0, 1]} dx`, `ρ 0 = 0` is integrable, every
  `∫ ρ s` is the junk `0`, and the pointwise derivative `1_V dx` is not integrable).
* Integrability at `s₀` (measurability form): FORCED (argued: `ρ s = f dx + s g dx` with `f`
  measurable and not integrable, `g` integrable with `∫ g ≠ 0`, `ρ₀ = g dx`: every `∫ ρ s` is the
  junk `0`, while `∫ ρ' = ∫ g`).
* The domination `‖ρ s - ρ s₀‖ ≤ C |s - s₀| ‖ρ₀‖`: FORCED (on `ℝ`, `ρ s = s⁻¹ 1_{[0, s]} dx` for
  `s > 0` and `0` for `s ≤ 0`: all integrable, pointwise derivative `0` at `s₀ = 0` off `x = 0`,
  and `∫ ρ s` jumps from `0` to `1`). It is asked at every point and frame; asking it off the
  chart-null set `N`, as Mathlib does almost everywhere, is owed (with the same change in the
  dominated convergence theorem).
* The pointwise derivative off a chart-null set: the definition of `ρ'`.

**Hypotheses** of the supporting lemmas (argued, not compiled).
* `Manifold.densityIntegral_const_smul`: the `|det|` law, ROUTE (`densityIntegral_eq_tsum`).
* `Manifold.densityIntegrable_mul_volumeDensity`: `T2Space M`, ROUTE (inherited from
  `Manifold.densityIntegrable_of_continuousWithinAt`, which closes the compact `K`); `K` compact
  and `f = 0` off `K`, FORCED (`f = 1` on `ℝ` against `dx`); continuity of `f` and of the field
  on `K`, FORCED (`f = |x|⁻¹` on `K = [-1, 1]`, `f 0 = 0`, against `dx`, is not integrable; the
  same with the field).
* `Manifold.DensityIntegrable.of_norm_le`: chart measurability, FORCED (the `1_V` density above,
  dominated by `1_{[0, 1]} dx`); the domination and the integrability of `ρ₀`, FORCED (`ρ = dx`
  on `ℝ`, with `ρ₀ = 0`, resp. `ρ₀ = ρ`).
-/

open Set MeasureTheory Module Function Filter
open scoped Manifold Topology

public section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ} [Fact (finrank ℝ E = n)]

/-! ### Homogeneity -/

/-- A scalar multiple of an integrable density is integrable: the same chart partition serves. -/
theorem Manifold.DensityIntegrable.const_smul {ρ : Π x : M, (Fin n → TangentSpace I x) → W}
    (hi : Manifold.DensityIntegrable I ρ) (c : ℝ) : Manifold.DensityIntegrable I (c • ρ) := by
  obtain ⟨⟨s, P⟩, hP, hint, hsum⟩ := hi
  refine ⟨(s, P), hP.mono I (N := ∅) (fun x hx ↦ Or.inl fun h ↦ hx (by simp [h]))
      (fun _ ↦ by simp), fun x hx ↦ (hint x hx).smul c, ?_⟩
  refine (hsum.mul_left ‖c‖).congr fun x ↦ ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun y ↦ (norm_smul c (Manifold.chartDensity I ρ x y)).symm)

/-- **Homogeneity of the density integral**: `∫ c • ρ = c • ∫ ρ` for a density with the `|det|`
law. Off integrability both sides vanish (for `c ≠ 0`, `c • ρ` is integrable exactly when `ρ`
is). -/
theorem Manifold.densityIntegral_const_smul {ρ : Π x : M, (Fin n → TangentSpace I x) → W}
    (hρ : ∀ x (L : E →L[ℝ] E) b, ρ x (⇑L ∘ b) = |L.det| • ρ x b) (c : ℝ) :
    Manifold.densityIntegral I (c • ρ) = c • Manifold.densityIntegral I ρ := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, zero_smul, Manifold.densityIntegral_zero]
  by_cases hi : Manifold.DensityIntegrable I ρ
  · obtain ⟨⟨s, P⟩, hP, -, -⟩ := id hi
    have hcρ : ∀ x (L : E →L[ℝ] E) b, (c • ρ) x (⇑L ∘ b) = |L.det| • (c • ρ) x b :=
      fun x L b ↦ (congrArg (c • ·) (hρ x L b)).trans (smul_comm c |L.det| (ρ x b))
    have hPc : Manifold.IsChartPartition I s P {x | (c • ρ) x ≠ 0} :=
      hP.mono I (N := ∅) (fun x hx ↦ Or.inl fun h ↦ hx (by simp [h])) (fun _ ↦ by simp)
    rw [Manifold.densityIntegral_eq_tsum I hcρ (hi.const_smul I c) hPc,
      Manifold.densityIntegral_eq_tsum I hρ hi hP, ← tsum_const_smul'']
    refine tsum_congr fun x ↦ ?_
    rw [← integral_smul]
    rfl
  · have hci : ¬Manifold.DensityIntegrable I (c • ρ) := fun h ↦ hi (by
      simpa [smul_smul, inv_mul_cancel₀ hc] using h.const_smul I c⁻¹)
    rw [Manifold.densityIntegral, Manifold.densityIntegral, dite_eq_right hi, dite_eq_right hci,
      smul_zero]

/-! ### Reading a density on the model basis -/

omit [MeasurableSpace E] [BorelSpace E] [IsManifold I 1 M] in
/-- **A density is read on the model basis**: with the `|det|` law, `ρ x b = |det L| • ρ x e` for
the linear map `L` sending the model basis `e = finBasisOfFinrankEq` to the frame `b`. -/
theorem Manifold.apply_eq_abs_det_smul_apply_finBasis
    {ρ : Π x : M, (Fin n → TangentSpace I x) → W}
    (hρ : ∀ x (L : E →L[ℝ] E) b, ρ x (⇑L ∘ b) = |L.det| • ρ x b) (x : M)
    (b : Fin n → E) :
    ρ x b = |(LinearMap.toContinuousLinearMap
        ((finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).constr ℝ b)).det| •
      ρ x (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)) := by
  have hb : ⇑(LinearMap.toContinuousLinearMap
      ((finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).constr ℝ b)) ∘
        ⇑(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)) = b :=
    funext fun i ↦ by simp
  exact (congrArg (ρ x) hb).symm.trans (hρ x _ _)

omit [MeasurableSpace E] [BorelSpace E] in
/-- **A density is read on a chart frame**: at a point `x` of the chart at `x₀`, every frame `b`
is `L ∘ c` for the chart frame `c = T ∘ e` (`T` the tangent coordinate change, invertible on the
chart domain), so `ρ x b = |det L| • chartDensity ρ x₀ (φ x)` for every density with the `|det|`
law, with `L` depending only on `x` and `b`. -/
theorem Manifold.exists_forall_apply_eq_smul_chartDensity {x₀ x : M}
    (hx : x ∈ (extChartAt I x₀).source) (b : Fin n → E) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ ρ : Π x : M, (Fin n → TangentSpace I x) → W,
      (∀ x (L : E →L[ℝ] E) b, ρ x (⇑L ∘ b) = |L.det| • ρ x b) →
        ρ x b = r • Manifold.chartDensity I ρ x₀ (extChartAt I x₀ x) := by
  set e := finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)
  set T := tangentCoordChange I x₀ x x
  set T' := tangentCoordChange I x x₀ x
  set B : E →L[ℝ] E := LinearMap.toContinuousLinearMap (e.constr ℝ b)
  have hTT : ∀ v, T' (T v) = v := fun v ↦
    (tangentCoordChange_comp ⟨⟨hx, mem_extChartAt_source x⟩, hx⟩).trans
      (tangentCoordChange_self hx)
  have hb : ⇑(B.comp T') ∘ (⇑T ∘ ⇑e) = b := funext fun i ↦ by
    simp [B, hTT]
  refine ⟨|(B.comp T').det|, abs_nonneg _, fun ρ hρ ↦ ?_⟩
  have h1 : ρ x b = |(B.comp T').det| • ρ x (⇑T ∘ ⇑e) :=
    (congrArg (ρ x) hb).symm.trans (hρ x _ _)
  rw [h1]
  unfold Manifold.chartDensity
  rw [(extChartAt I x₀).left_inv hx]

/-! ### Continuous functions against a volume density -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- A function continuous at `x` against the volume density of a field of forms continuous at
`x` has chart density continuous at the centre of the chart at `x`. -/
theorem Manifold.continuousWithinAt_chartDensity_mul_volumeDensity {f : M → ℝ}
    {g : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hf : ContinuousAt f x)
    (hg : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0
      (fun y ↦ Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) y (g y)) x) :
    ContinuousWithinAt (Manifold.chartDensity I
      (fun y b ↦ f y * Manifold.volumeDensity (n := n) I g y b) x) (range I)
      (extChartAt I x x) := by
  have hs : ContinuousWithinAt (extChartAt I x).symm (range I) (extChartAt I x x) :=
    ((continuousOn_extChartAt_symm x).continuousWithinAt (mem_extChartAt_target x)
      ).mono_of_mem_nhdsWithin (extChartAt_target_mem_nhdsWithin x)
  have hf' : ContinuousWithinAt (f ∘ (extChartAt I x).symm) (range I) (extChartAt I x x) :=
    ContinuousAt.comp_continuousWithinAt (by rwa [extChartAt_to_inv]) hs
  exact hf'.mul (Manifold.continuousWithinAt_chartDensity_volumeDensity I hg)

/-- **Continuous functions of compact support are integrable against a volume density**: `f`
vanishing off a compact `K` and continuous at its points, against the volume density of a
continuous field of forms. -/
theorem Manifold.densityIntegrable_mul_volumeDensity [T2Space M] {f : M → ℝ}
    {g : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {K : Set M} (hK : IsCompact K) (hfK : ∀ x ∉ K, f x = 0) (hf : ∀ x ∈ K, ContinuousAt f x)
    (hg : ∀ x ∈ K, ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0
      (fun y ↦ Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) y (g y)) x) :
    Manifold.DensityIntegrable I (fun y b ↦ f y * Manifold.volumeDensity (n := n) I g y b) :=
  Manifold.densityIntegrable_of_continuousWithinAt I
    (fun x L b ↦ by rw [Manifold.volumeDensity_comp, smul_eq_mul, smul_eq_mul, mul_left_comm])
    hK (fun x hx ↦ funext fun b ↦ by rw [hfK x hx, zero_mul]; rfl)
    fun x hx ↦ Manifold.continuousWithinAt_chartDensity_mul_volumeDensity I (hf x hx) (hg x hx)

/-! ### Integrability under domination -/

omit [NormedSpace ℝ W] in
/-- **A density measurable in every chart and dominated by an integrable one is integrable**, on
the dominating density's chart partition. -/
theorem Manifold.DensityIntegrable.of_norm_le {ρ ρ₀ : Π x : M, (Fin n → TangentSpace I x) → W}
    (hρ₀ : Manifold.DensityIntegrable I ρ₀)
    (hm : ∀ x₀, AEStronglyMeasurable (Manifold.chartDensity I ρ x₀)
      ((finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar.restrict
        (extChartAt I x₀).target))
    {C : ℝ} (hdom : ∀ x b, ‖ρ x b‖ ≤ C * ‖ρ₀ x b‖) : Manifold.DensityIntegrable I ρ := by
  obtain ⟨⟨s, P⟩, hP, hint, hsum⟩ := hρ₀
  have hz : ∀ x, ρ₀ x = 0 → ∀ b, ρ x b = 0 := fun x hx b ↦
    norm_le_zero_iff.1 ((hdom x b).trans (by rw [hx]; simp))
  have hint' : ∀ x ∈ s, IntegrableOn (Manifold.chartDensity I ρ x)
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' P x)
      (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar := fun x hx ↦
    Integrable.mono' ((hint x hx).norm.const_mul C)
      ((hm x).mono_measure (Measure.restrict_mono inter_subset_left le_rfl))
      (Eventually.of_forall fun _ ↦ hdom _ _)
  refine ⟨(s, P), hP.mono I (fun x hx ↦ Or.inl fun h0 ↦ hx (funext (hz x h0))) (N := ∅)
    (fun _ ↦ by simp), hint', Summable.of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun x ↦ ?_) (hsum.mul_left C)⟩
  rw [← integral_const_mul]
  exact integral_mono_ae (hint' x x.2).norm ((hint x x.2).norm.const_mul C)
    (Eventually.of_forall fun _ ↦ hdom _ _)

/-! ### Differentiation under the integral -/

/-- **Differentiation under the density integral, along a sequence**: under the hypotheses of
`Manifold.densityIntegrable_and_hasDerivAt_densityIntegral`, `ρ'` is integrable and, along every
sequence tending to `s₀` from either side, the slopes of `∫ ρ s` tend to `∫ ρ'`. The slopes are
densities dominated by `C ‖ρ₀‖` and converge to `ρ'`; dominated convergence. -/
theorem Manifold.densityIntegrable_and_tendsto_slope_densityIntegral
    {ρ : ℝ → Π x : M, (Fin n → TangentSpace I x) → W}
    {ρ' ρ₀ : Π x : M, (Fin n → TangentSpace I x) → W} {s₀ : ℝ}
    (hρ : ∀ s x (L : E →L[ℝ] E) b, ρ s x (⇑L ∘ b) = |L.det| • ρ s x b)
    (hρ' : ∀ x (L : E →L[ℝ] E) b, ρ' x (⇑L ∘ b) = |L.det| • ρ' x b)
    (hi : ∀ᶠ s in 𝓝 s₀, Manifold.DensityIntegrable I (ρ s))
    (hρ₀ : Manifold.DensityIntegrable I ρ₀) {C : ℝ}
    (hdom : ∀ᶠ s in 𝓝 s₀, ∀ x b, ‖ρ s x b - ρ s₀ x b‖ ≤ C * |s - s₀| * ‖ρ₀ x b‖)
    {N : Set M}
    (hN : ∀ x₀, Measure.addHaar ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' N) = 0)
    (hderiv : ∀ x ∉ N, ∀ b, HasDerivAt (fun s ↦ ρ s x b) (ρ' x b) s₀)
    {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝[≠] s₀)) :
    Manifold.DensityIntegrable I ρ' ∧
      Tendsto (fun m ↦ slope (fun s ↦ Manifold.densityIntegral I (ρ s)) s₀ (u m)) atTop
        (𝓝 (Manifold.densityIntegral I ρ')) := by
  set q : ℝ → Π x : M, (Fin n → TangentSpace I x) → W := fun s ↦ (s - s₀)⁻¹ • (ρ s - ρ s₀)
  have hlaw : ∀ s x (L : E →L[ℝ] E) b, (ρ s - ρ s₀) x (⇑L ∘ b) = |L.det| • (ρ s - ρ s₀) x b :=
    fun s x L b ↦ (congrArg₂ (· - ·) (hρ s x L b) (hρ s₀ x L b)).trans (smul_sub _ _ _).symm
  have hq : ∀ s x (L : E →L[ℝ] E) b, q s x (⇑L ∘ b) = |L.det| • q s x b :=
    fun s x L b ↦ (congrArg ((s - s₀)⁻¹ • ·) (hlaw s x L b)).trans (smul_comm _ _ _)
  have hi₀ : Manifold.DensityIntegrable I (ρ s₀) := hi.self_of_nhds
  -- On the good set: the slope of the integral is the integral of the slope density.
  set S : Set ℝ := {s | Manifold.DensityIntegrable I (ρ s) ∧
    ∀ x b, ‖ρ s x b - ρ s₀ x b‖ ≤ C * |s - s₀| * ‖ρ₀ x b‖} ∩ {s₀}ᶜ
  have hS : S ∈ 𝓝[≠] s₀ := by
    simp only [S]
    rw [inter_comm]
    exact inter_mem_nhdsWithin _ (hi.and hdom)
  have hqi : ∀ s ∈ S, Manifold.DensityIntegrable I (q s) := fun s hs ↦
    ((Manifold.densityIntegrable_sub_and_densityIntegral_sub I (hρ s) (hρ s₀) hs.1.1 hi₀).1
      ).const_smul I _
  have hqint : ∀ s ∈ S, Manifold.densityIntegral I (q s) =
      slope (fun s ↦ Manifold.densityIntegral I (ρ s)) s₀ s := fun s hs ↦ by
    rw [slope_def_module, Manifold.densityIntegral_const_smul I (hlaw s),
      (Manifold.densityIntegrable_sub_and_densityIntegral_sub I (hρ s) (hρ s₀) hs.1.1 hi₀).2]
  have hqb : ∀ s ∈ S, ∀ x b, ‖q s x b‖ ≤ C * ‖ρ₀ x b‖ := fun s hs x b ↦ by
    simp only [q, Pi.smul_apply, Pi.sub_apply, norm_smul, norm_inv, Real.norm_eq_abs]
    rw [inv_mul_le_iff₀ (abs_pos.2 (sub_ne_zero.2 hs.2))]
    linarith [hs.1.2 x b, mul_comm C |s - s₀|, mul_assoc (|s - s₀|) C ‖ρ₀ x b‖,
      mul_assoc C |s - s₀| ‖ρ₀ x b‖]
  -- Along the sequence, from the index where it enters the good set.
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 (hu.eventually hS)
  set v : ℕ → ℝ := fun m ↦ u (m + m₀)
  have hv : ∀ m, v m ∈ S := fun m ↦ hm₀ _ (Nat.le_add_left _ _)
  have hvt : Tendsto v atTop (𝓝[≠] s₀) := (tendsto_add_atTop_iff_nat m₀).2 hu
  obtain ⟨hint, hlim⟩ := Manifold.densityIntegrable_and_tendsto_densityIntegral I
    (ρ := fun m ↦ q (v m)) (fun m ↦ hq (v m)) hρ' (fun m ↦ hqi _ (hv m)) hρ₀
    (fun m ↦ hqb _ (hv m)) hN fun x hx b ↦
      ((hasDerivAt_iff_tendsto_slope.1 (hderiv x hx b)).comp hvt).congr fun m ↦ by
        simp [q, slope_def_module]
  exact ⟨hint, (tendsto_add_atTop_iff_nat m₀).1 (hlim.congr fun m ↦ hqint _ (hv m))⟩

/-- **Differentiation under the density integral** (through noether's dominated convergence,
`Manifold.densityIntegrable_and_tendsto_densityIntegral`): densities `ρ s` with the `|det|` law,
integrable for `s` near `s₀`, whose increments are dominated, `‖ρ s - ρ s₀‖ ≤ C |s - s₀| ‖ρ₀‖`
with `ρ₀` integrable, and which have pointwise derivative `ρ'` at `s₀` off a chart-null set,
have an integrable derivative density, and `d/ds ∫ ρ s = ∫ ρ'` at `s₀`. The slopes are densities
dominated by `C ‖ρ₀‖` and converge to `ρ'`; dominated convergence along every sequence
(`Manifold.densityIntegrable_and_tendsto_slope_densityIntegral`). -/
theorem Manifold.densityIntegrable_and_hasDerivAt_densityIntegral
    {ρ : ℝ → Π x : M, (Fin n → TangentSpace I x) → W}
    {ρ' ρ₀ : Π x : M, (Fin n → TangentSpace I x) → W} {s₀ : ℝ}
    (hρ : ∀ s x (L : E →L[ℝ] E) b, ρ s x (⇑L ∘ b) = |L.det| • ρ s x b)
    (hρ' : ∀ x (L : E →L[ℝ] E) b, ρ' x (⇑L ∘ b) = |L.det| • ρ' x b)
    (hi : ∀ᶠ s in 𝓝 s₀, Manifold.DensityIntegrable I (ρ s))
    (hρ₀ : Manifold.DensityIntegrable I ρ₀) {C : ℝ}
    (hdom : ∀ᶠ s in 𝓝 s₀, ∀ x b, ‖ρ s x b - ρ s₀ x b‖ ≤ C * |s - s₀| * ‖ρ₀ x b‖)
    {N : Set M}
    (hN : ∀ x₀, Measure.addHaar ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' N) = 0)
    (hderiv : ∀ x ∉ N, ∀ b, HasDerivAt (fun s ↦ ρ s x b) (ρ' x b) s₀) :
    Manifold.DensityIntegrable I ρ' ∧
      HasDerivAt (fun s ↦ Manifold.densityIntegral I (ρ s))
        (Manifold.densityIntegral I ρ') s₀ := by
  obtain ⟨u, hu⟩ := exists_seq_tendsto (𝓝[≠] s₀)
  exact ⟨(Manifold.densityIntegrable_and_tendsto_slope_densityIntegral I hρ hρ' hi hρ₀ hdom hN
    hderiv hu).1, hasDerivAt_iff_tendsto_slope.2 (tendsto_iff_seq_tendsto.2 fun _ hu ↦
      (Manifold.densityIntegrable_and_tendsto_slope_densityIntegral I hρ hρ' hi hρ₀ hdom hN
        hderiv hu).2)⟩

/-- **Differentiation under the density integral, measurability form**: as
`Manifold.densityIntegrable_and_hasDerivAt_densityIntegral`, with integrability of `ρ s` near `s₀`
weakened to measurability in every chart near `s₀` and integrability at `s₀`, the hypotheses of
Mathlib's `hasDerivAt_integral_of_dominated_loc_of_lip`: the domination makes `ρ s - ρ s₀`
integrable (`Manifold.DensityIntegrable.of_norm_le`). -/
theorem Manifold.densityIntegrable_and_hasDerivAt_densityIntegral_of_aestronglyMeasurable
    {ρ : ℝ → Π x : M, (Fin n → TangentSpace I x) → W}
    {ρ' ρ₀ : Π x : M, (Fin n → TangentSpace I x) → W} {s₀ : ℝ}
    (hρ : ∀ s x (L : E →L[ℝ] E) b, ρ s x (⇑L ∘ b) = |L.det| • ρ s x b)
    (hρ' : ∀ x (L : E →L[ℝ] E) b, ρ' x (⇑L ∘ b) = |L.det| • ρ' x b)
    (hm : ∀ᶠ s in 𝓝 s₀, ∀ x₀, AEStronglyMeasurable (Manifold.chartDensity I (ρ s) x₀)
      ((finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar.restrict
        (extChartAt I x₀).target))
    (hi₀ : Manifold.DensityIntegrable I (ρ s₀)) (hρ₀ : Manifold.DensityIntegrable I ρ₀) {C : ℝ}
    (hdom : ∀ᶠ s in 𝓝 s₀, ∀ x b, ‖ρ s x b - ρ s₀ x b‖ ≤ C * |s - s₀| * ‖ρ₀ x b‖)
    {N : Set M}
    (hN : ∀ x₀, Measure.addHaar ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' N) = 0)
    (hderiv : ∀ x ∉ N, ∀ b, HasDerivAt (fun s ↦ ρ s x b) (ρ' x b) s₀) :
    Manifold.DensityIntegrable I ρ' ∧
      HasDerivAt (fun s ↦ Manifold.densityIntegral I (ρ s))
        (Manifold.densityIntegral I ρ') s₀ :=
  Manifold.densityIntegrable_and_hasDerivAt_densityIntegral I hρ hρ'
    ((hm.and hdom).mono fun s hs ↦ by
      rw [← sub_add_cancel (ρ s) (ρ s₀)]
      exact (Manifold.densityIntegrable_add_and_densityIntegral_add I
        (fun x L b ↦ (congrArg₂ (· - ·) (hρ s x L b) (hρ s₀ x L b)).trans (smul_sub _ _ _).symm)
        (hρ s₀) (hρ₀.of_norm_le I (ρ := ρ s - ρ s₀) (fun x₀ ↦ (hs.1 x₀).sub (hm.self_of_nhds x₀))
          hs.2) hi₀).1)
    hρ₀ hdom hN hderiv
