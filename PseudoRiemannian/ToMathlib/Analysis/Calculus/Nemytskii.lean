/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# The Nemytskii (superposition) operator on spaces of continuous maps

For a compact topological space `K` and a map `f : E → F`, the *Nemytskii operator* (also called
the *superposition* or *composition operator*) sends `γ : C(K, E)` to the pointwise composition
`f ∘ γ : C(K, F)`.  This file develops its differential calculus on the open set
`{γ : C(K, E) | range γ ⊆ U}` of curves with values in an open set `U` on which `f` is regular.
This operator is the fundamental nonlinearity of ODE/PDE solution operators: smoothness of
`γ ↦ f ∘ γ` is the key step in proving smooth dependence of ODE solutions on initial conditions
via the implicit function theorem.

## Main results

* `ContinuousMap.nemytskii`: the operator itself, sending `γ` to `f ∘ γ` bundled as a continuous
  map whenever `f ∘ γ` is continuous (and to the junk value `0` otherwise).
* `IsCompact.exists_forall_dist_lt_of_continuousAt`: uniform continuity *near* a compact set: a
  map continuous at every point of a compact set `s` admits, for every `ε > 0`, a single `δ > 0`
  such that `dist (f x) (f y) < ε` whenever `x ∈ s` and `dist x y < δ` (note `y` need not lie
  in `s`).
* `ContinuousMap.continuousOn_nemytskii`: if `f` is continuous on an open `U`, then `nemytskii f`
  is continuous on `{γ | range γ ⊆ U}`; this set is open in `C(K, E)` by the (preexisting)
  `ContinuousMap.isOpen_setOfPred_range_subset`.
* `ContinuousMap.clmApplyL`: pointwise application
  `C(K, E →L[𝕜] F) →L[𝕜] C(K, E) →L[𝕜] C(K, F)`, `(clmApplyL g) h = fun t => g t (h t)`.
* `ContDiffOn.exists_forall_norm_sub_fderiv_le`: **uniform first-order Taylor estimate** on a
  compact subset of an open set on which `f` is `C¹`.
* `ContinuousMap.hasFDerivAt_nemytskii`: if `f` is `C¹` on `U`, then `nemytskii f` is Fréchet
  differentiable at every `γ₀` with `range γ₀ ⊆ U`, with derivative the pointwise application of
  `fderiv 𝕜 f` along `γ₀`; see `ContinuousMap.fderiv_nemytskii_apply` for the readout
  `fderiv 𝕜 (nemytskii f) γ₀ h t = fderiv 𝕜 f (γ₀ t) (h t)`.
* `ContinuousMap.contDiffOn_nemytskii`, `ContinuousMap.contDiffAt_nemytskii`: for every
  smoothness exponent `n ≠ ω`, if `f` is `C^n` on `U` then the Nemytskii operator of `f` is
  `C^n` on the open set `{γ | range γ ⊆ U}`; the derivative of `nemytskii f` is
  `clmApplyL ∘ nemytskii (fderiv 𝕜 f)`, and the proof is an induction along this identity
  (`ContinuousMap.contDiffOn_succ_nemytskii`).

## Implementation notes

The scalar field is any `[NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]` (so `ℝ` or `ℂ`
after unfolding), with `[NormedSpace ℝ E]` used for the segments along which the mean value
inequality is applied; this matches the hypotheses of
`Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le`.

Since `f` is only assumed regular on `U`, the composition `f ∘ γ` need not be continuous for
every `γ`, so `nemytskii f γ` is defined by cases with junk value `0`; all lemmas are stated on
the open set where the honest value is taken.  The infinite-dimensional subtlety in the proofs is
that the `δ`-tube around the compact range of a curve is *not* compact; uniform estimates are
instead obtained from `IsCompact.uniformContinuousAt_of_continuousAt`.

## Tags

Nemytskii operator, superposition operator, composition operator

## Provenance

Ported from AutoFormalizer (`Axiomatic_AI`, Apache 2.0),
`Noether/Mathlib/Analysis/Calculus/Nemytskii.lean` at commit `e6a5f970` (Lean v4.33.0, Mathlib
`c92631ba`). Pin adaptations: module system (`public import`, `@[expose] public section`);
`ContinuousMap.isOpen_setOf_range_subset` renamed `isOpen_setOfPred_range_subset` at this pin;
`nemytskii_apply` closes by `simp` (`dif_pos` is deprecated). Statements unchanged.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ContDiff

section UniformContinuity

variable {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]

/-- **Uniform continuity near a compact set**, metric version: if `f` is continuous at every
point of a compact set `s`, then for every `ε > 0` there is a single `δ > 0` such that
`dist (f x) (f y) < ε` whenever `x ∈ s` and `dist x y < δ`.  The point `y` is *not* assumed to
lie in `s`, so this is stronger than uniform continuity on `s`. -/
theorem IsCompact.exists_forall_dist_lt_of_continuousAt {s : Set α} (hs : IsCompact s)
    {f : α → β} (hf : ∀ a ∈ s, ContinuousAt f a) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ s, ∀ y, dist x y < δ → dist (f x) (f y) < ε := by
  obtain ⟨δ, hδ, H⟩ := mem_uniformity_dist.1
    (hs.uniformContinuousAt_of_continuousAt f hf (dist_mem_uniformity hε))
  exact ⟨δ, hδ, fun x hx y hxy => H hxy hx⟩

end UniformContinuity

section UniformTaylor

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Uniform first-order Taylor estimate on compact sets.**  If `f` is `C¹` on an open set `U`
and `s ⊆ U` is compact, then for every `ε > 0` there is `δ > 0` such that for all `x ∈ s` and all
increments `v` with `‖v‖ < δ` the point `x + v` stays in `U` and
`‖f (x + v) - f x - fderiv 𝕜 f x v‖ ≤ ε * ‖v‖`.

The proof runs the mean value inequality for `w ↦ f w - fderiv 𝕜 f x w` along the segment from
`x` to `x + v`, which lies in a `cthickening` of `s` inside `U`; the uniform bound on
`‖fderiv 𝕜 f z - fderiv 𝕜 f x‖` comes from `IsCompact.exists_forall_dist_lt_of_continuousAt`
(the tube around `s` is not compact in infinite dimension, so Heine–Cantor does not apply
directly). -/
theorem ContDiffOn.exists_forall_norm_sub_fderiv_le {f : E → F} {U : Set E}
    (hf : ContDiffOn 𝕜 1 f U) (hU : IsOpen U) {s : Set E} (hs : IsCompact s) (hsU : s ⊆ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ s, ∀ v : E, ‖v‖ < δ →
      x + v ∈ U ∧ ‖f (x + v) - f x - fderiv 𝕜 f x v‖ ≤ ε * ‖v‖ := by
  have hf' : ContinuousOn (fderiv 𝕜 f) U := hf.continuousOn_fderiv_of_isOpen hU le_rfl
  have hdiff : ∀ z ∈ U, DifferentiableAt 𝕜 f z := fun z hz =>
    hf.differentiableOn_one.differentiableAt (hU.mem_nhds hz)
  obtain ⟨δ₁, hδ₁, hδ₁U⟩ := hs.exists_cthickening_subset_open hU hsU
  obtain ⟨δ₂, hδ₂, hkey⟩ := hs.exists_forall_dist_lt_of_continuousAt
    (fun x hx => hf'.continuousAt (hU.mem_nhds (hsU hx))) hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx v hv => ?_⟩
  have hv₁ : ‖v‖ ≤ δ₁ := (hv.trans_le (min_le_left _ _)).le
  have hv₂ : ‖v‖ < δ₂ := hv.trans_le (min_le_right _ _)
  have hballU : closedBall x ‖v‖ ⊆ U :=
    ((closedBall_subset_cthickening hx ‖v‖).trans (cthickening_mono hv₁ s)).trans hδ₁U
  have hseg : segment ℝ x (x + v) ⊆ closedBall x ‖v‖ :=
    (convex_closedBall x ‖v‖).segment_subset (mem_closedBall_self (norm_nonneg v))
      (by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left])
  have hsegU : segment ℝ x (x + v) ⊆ U := hseg.trans hballU
  refine ⟨hsegU (right_mem_segment ℝ x (x + v)), ?_⟩
  have hder : ∀ z ∈ segment ℝ x (x + v),
      HasFDerivWithinAt (fun w => f w - fderiv 𝕜 f x w) (fderiv 𝕜 f z - fderiv 𝕜 f x)
        (segment ℝ x (x + v)) z := fun z hz =>
    (((hdiff z (hsegU hz)).hasFDerivAt).sub (fderiv 𝕜 f x).hasFDerivAt).hasFDerivWithinAt
  have hbound : ∀ z ∈ segment ℝ x (x + v), ‖fderiv 𝕜 f z - fderiv 𝕜 f x‖ ≤ ε := by
    intro z hz
    have hz' := hseg hz
    rw [mem_closedBall] at hz'
    have hzx : dist x z < δ₂ := by
      calc dist x z = dist z x := dist_comm _ _
        _ ≤ ‖v‖ := hz'
        _ < δ₂ := hv₂
    have h := hkey x hx z hzx
    rw [dist_eq_norm, norm_sub_rev] at h
    exact h.le
  have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hder hbound
    (convex_segment x (x + v)) (left_mem_segment ℝ x (x + v)) (right_mem_segment ℝ x (x + v))
  have hxv : f (x + v) - f x - fderiv 𝕜 f x v =
      f (x + v) - fderiv 𝕜 f x (x + v) - (f x - fderiv 𝕜 f x x) := by
    rw [map_add]; abel
  rw [hxv]
  calc ‖f (x + v) - fderiv 𝕜 f x (x + v) - (f x - fderiv 𝕜 f x x)‖
      ≤ ε * ‖x + v - x‖ := by simpa using hmvt
    _ = ε * ‖v‖ := by rw [add_sub_cancel_left]

end UniformTaylor

namespace ContinuousMap

variable {K : Type*} [TopologicalSpace K]

section Operator

variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] [Zero F]

open scoped Classical in
/-- The Nemytskii (superposition) operator: postcomposition of continuous maps `γ : C(K, E)` by a
(possibly only partially regular) map `f : E → F`.  When `f ∘ γ` is continuous — for instance
when `f` is continuous on a set containing the range of `γ` — the value is `f ∘ γ` bundled as a
continuous map; otherwise the junk value `0` is returned.  For globally continuous `f` this is
`ContinuousMap.comp`; see `ContinuousMap.nemytskii_eq_comp`. -/
noncomputable def nemytskii (f : E → F) (γ : C(K, E)) : C(K, F) :=
  if h : Continuous (f ∘ γ) then ⟨f ∘ γ, h⟩ else 0

theorem nemytskii_apply {f : E → F} {γ : C(K, E)} (h : Continuous (f ∘ γ)) (t : K) :
    nemytskii f γ t = f (γ t) := by
  simp [nemytskii, h]

theorem nemytskii_apply_of_range_subset {f : E → F} {U : Set E} (hf : ContinuousOn f U)
    {γ : C(K, E)} (hγ : range γ ⊆ U) (t : K) : nemytskii f γ t = f (γ t) :=
  nemytskii_apply (hf.comp_continuous γ.continuous fun t => hγ (mem_range_self t)) t

/-- For a globally continuous `f`, the Nemytskii operator is plain postcomposition. -/
theorem nemytskii_eq_comp {f : E → F} (hf : Continuous f) (γ : C(K, E)) :
    nemytskii f γ = (⟨f, hf⟩ : C(E, F)).comp γ :=
  ext fun t => by rw [nemytskii_apply (hf.comp γ.continuous) t]; rfl

end Operator

section Continuity

variable [CompactSpace K] {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F] [Zero F]

/-- **Continuity of the Nemytskii operator.**  If `f` is continuous on an open set `U`, then the
Nemytskii operator is continuous on the set of continuous maps with range inside `U` (an open
subset of `C(K, E)` by `ContinuousMap.isOpen_setOfPred_range_subset`). -/
theorem continuousOn_nemytskii {f : E → F} {U : Set E} (hU : IsOpen U) (hf : ContinuousOn f U) :
    ContinuousOn (nemytskii f) {γ : C(K, E) | range γ ⊆ U} := by
  rw [Metric.continuousOn_iff]
  intro γ₀ hγ₀ ε hε
  obtain ⟨δ, hδ, hkey⟩ := (isCompact_range γ₀.continuous).exists_forall_dist_lt_of_continuousAt
    (fun x hx => hf.continuousAt (hU.mem_nhds (hγ₀ hx))) (half_pos hε)
  refine ⟨δ, hδ, fun γ hγ hd => lt_of_le_of_lt ((dist_le (half_pos hε).le).2 fun t => ?_)
    (half_lt_self hε)⟩
  rw [nemytskii_apply_of_range_subset hf hγ t, nemytskii_apply_of_range_subset hf hγ₀ t]
  have h1 : dist (γ₀ t) (γ t) < δ := by
    rw [dist_comm]
    exact lt_of_le_of_lt (dist_apply_le_dist t) hd
  have h2 := hkey (γ₀ t) (mem_range_self t) (γ t) h1
  rw [dist_comm] at h2
  exact h2.le

end Continuity

section PointwiseApplication

variable [CompactSpace K] {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Pointwise application of a continuous family of continuous linear maps, as a continuous
bilinear map: `clmApplyL g h = fun t => g t (h t)` with `‖clmApplyL g h‖ ≤ ‖g‖ * ‖h‖`.
The derivative of the Nemytskii operator of `f` at `γ₀` is `clmApplyL` applied to the Nemytskii
operator of `fderiv 𝕜 f` at `γ₀`; see `ContinuousMap.hasFDerivAt_nemytskii`. -/
noncomputable def clmApplyL : C(K, E →L[𝕜] F) →L[𝕜] C(K, E) →L[𝕜] C(K, F) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ 𝕜
      (fun (g : C(K, E →L[𝕜] F)) (h : C(K, E)) =>
        (⟨fun t => g t (h t), g.continuous.clm_apply h.continuous⟩ : C(K, F)))
      (fun g₁ g₂ h => by ext t; simp) (fun c g h => by ext t; simp)
      (fun g h₁ h₂ => by ext t; simp) (fun c g h => by ext t; simp)) 1 fun g h => by
    simp only [one_mul, LinearMap.mk₂_apply]
    refine (norm_le _ (mul_nonneg (norm_nonneg g) (norm_nonneg h))).2 fun t => ?_
    simp only [coe_mk]
    exact ((g t).le_opNorm (h t)).trans (mul_le_mul (g.norm_coe_le_norm t)
      (h.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg _))

@[simp]
theorem clmApplyL_apply (g : C(K, E →L[𝕜] F)) (h : C(K, E)) (t : K) :
    (clmApplyL g h : C(K, F)) t = g t (h t) :=
  rfl

end PointwiseApplication

universe uE uF

section Calculus

variable [CompactSpace K] {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  {F : Type uF} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {U : Set E} {γ₀ : C(K, E)}

/-- **Differentiability of the Nemytskii operator.**  If `f` is `C¹` on an open set `U`, then the
Nemytskii operator of `f` is Fréchet differentiable at every `γ₀` with range inside `U`, with
derivative the pointwise application of `fderiv 𝕜 f` along `γ₀`:
`(fderiv 𝕜 (nemytskii f) γ₀ h) t = fderiv 𝕜 f (γ₀ t) (h t)`. -/
theorem hasFDerivAt_nemytskii (hU : IsOpen U) (hf : ContDiffOn 𝕜 1 f U)
    (hγ₀ : range γ₀ ⊆ U) :
    HasFDerivAt (nemytskii f) (clmApplyL (nemytskii (fderiv 𝕜 f) γ₀)) γ₀ := by
  have hf' : ContinuousOn (fderiv 𝕜 f) U := hf.continuousOn_fderiv_of_isOpen hU le_rfl
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hkey⟩ := hf.exists_forall_norm_sub_fderiv_le hU
    (isCompact_range γ₀.continuous) hγ₀ hε
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun h hh => ?_⟩
  rw [dist_zero_right] at hh
  have hmem : range (γ₀ + h) ⊆ U := by
    rintro _ ⟨t, rfl⟩
    rw [add_apply]
    exact (hkey (γ₀ t) (mem_range_self t) (h t) ((h.norm_coe_le_norm t).trans_lt hh)).1
  show ‖nemytskii f (γ₀ + h) - nemytskii f γ₀ - clmApplyL (nemytskii (fderiv 𝕜 f) γ₀) h‖ ≤
    ε * ‖h‖
  refine (norm_le _ (mul_nonneg hε.le (norm_nonneg h))).2 fun t => ?_
  have e1 : nemytskii f (γ₀ + h) t = f (γ₀ t + h t) := by
    rw [nemytskii_apply_of_range_subset hf.continuousOn hmem t, add_apply]
  have e2 : nemytskii f γ₀ t = f (γ₀ t) :=
    nemytskii_apply_of_range_subset hf.continuousOn hγ₀ t
  have e3 : clmApplyL (nemytskii (fderiv 𝕜 f) γ₀) h t = fderiv 𝕜 f (γ₀ t) (h t) := by
    rw [clmApplyL_apply, nemytskii_apply_of_range_subset hf' hγ₀ t]
  rw [sub_apply, sub_apply, e1, e2, e3]
  exact ((hkey (γ₀ t) (mem_range_self t) (h t) ((h.norm_coe_le_norm t).trans_lt hh)).2).trans
    (mul_le_mul_of_nonneg_left (h.norm_coe_le_norm t) hε.le)

/-- The Fréchet derivative of the Nemytskii operator is the Nemytskii operator of the derivative,
applied pointwise. -/
theorem fderiv_nemytskii (hU : IsOpen U) (hf : ContDiffOn 𝕜 1 f U) (hγ₀ : range γ₀ ⊆ U) :
    fderiv 𝕜 (nemytskii f) γ₀ = clmApplyL (nemytskii (fderiv 𝕜 f) γ₀) :=
  (hasFDerivAt_nemytskii hU hf hγ₀).fderiv

/-- Pointwise readout of `ContinuousMap.fderiv_nemytskii`:
`fderiv 𝕜 (nemytskii f) γ₀ h t = fderiv 𝕜 f (γ₀ t) (h t)`. -/
theorem fderiv_nemytskii_apply (hU : IsOpen U) (hf : ContDiffOn 𝕜 1 f U)
    (hγ₀ : range γ₀ ⊆ U) (h : C(K, E)) (t : K) :
    fderiv 𝕜 (nemytskii f) γ₀ h t = fderiv 𝕜 f (γ₀ t) (h t) := by
  rw [fderiv_nemytskii hU hf hγ₀, clmApplyL_apply,
    nemytskii_apply_of_range_subset (hf.continuousOn_fderiv_of_isOpen hU le_rfl) hγ₀ t]

/-- Auxiliary induction step for `ContinuousMap.contDiffOn_nemytskii`: the Nemytskii operator of
a `C^(n+1)` map is `C^(n+1)` as soon as the Nemytskii operator of its derivative is `C^n`,
since `fderiv 𝕜 (nemytskii f) = clmApplyL ∘ nemytskii (fderiv 𝕜 f)` on the open domain. -/
theorem contDiffOn_succ_nemytskii {n : ℕ} (hU : IsOpen U) (hf : ContDiffOn 𝕜 (n + 1) f U)
    (ih : ContDiffOn 𝕜 n (nemytskii (fderiv 𝕜 f)) {γ : C(K, E) | range γ ⊆ U}) :
    ContDiffOn 𝕜 (n + 1) (nemytskii f) {γ : C(K, E) | range γ ⊆ U} := by
  have h1 : (1 : ℕ∞ω) ≤ (n : ℕ∞ω) + 1 := le_add_self
  rw [contDiffOn_succ_iff_fderiv_of_isOpen (isOpen_setOfPred_range_subset hU)]
  refine ⟨fun γ hγ =>
    (hasFDerivAt_nemytskii hU (hf.of_le h1) hγ).differentiableAt.differentiableWithinAt,
    fun hω => absurd hω (by simp), ?_⟩
  have hcomp := ih.continuousLinearMap_comp (clmApplyL (K := K) (𝕜 := 𝕜) (E := E) (F := F))
  exact hcomp.congr fun γ hγ => (hasFDerivAt_nemytskii hU (hf.of_le h1) hγ).fderiv

/-- Universe-monomorphic auxiliary version of `ContinuousMap.contDiffOn_nemytskii_nat`.  The
induction on `n` replaces `f : E → F'` by `fderiv 𝕜 f : E → (E →L[𝕜] F')`, whose target lives in
`Type (max uE uF)`; since `max uE (max uE uF) = max uE uF`, targets in `Type (max uE uF)` are
stable under this replacement and the induction goes through with a fixed universe. -/
theorem contDiffOn_nemytskii_aux (hU : IsOpen U) (n : ℕ) :
    ∀ {F' : Type (max uE uF)} [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] {f : E → F'},
      ContDiffOn 𝕜 n f U → ContDiffOn 𝕜 n (nemytskii f) {γ : C(K, E) | range γ ⊆ U} := by
  induction n with
  | zero =>
    intro F' _ _ f hf
    rw [Nat.cast_zero, contDiffOn_zero]
    exact continuousOn_nemytskii hU hf.continuousOn
  | succ n ih =>
    intro F' _ _ f hf
    have hf' : ContDiffOn 𝕜 ((n : ℕ∞ω) + 1) f U := by exact_mod_cast hf
    exact_mod_cast contDiffOn_succ_nemytskii hU hf'
      (ih (hf'.fderiv_of_isOpen hU le_rfl))

/-- **`C^n` smoothness of the Nemytskii operator**, finite order: if `f` is `C^n` on an open set
`U`, then the Nemytskii operator of `f` is `C^n` on `{γ | range γ ⊆ U}`. -/
theorem contDiffOn_nemytskii_nat {n : ℕ} (hU : IsOpen U) (hf : ContDiffOn 𝕜 n f U) :
    ContDiffOn 𝕜 n (nemytskii f) {γ : C(K, E) | range γ ⊆ U} := by
  cases n with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact continuousOn_nemytskii hU hf.continuousOn
  | succ n =>
    have hf' : ContDiffOn 𝕜 ((n : ℕ∞ω) + 1) f U := by exact_mod_cast hf
    exact_mod_cast contDiffOn_succ_nemytskii hU hf'
      (contDiffOn_nemytskii_aux hU n (hf'.fderiv_of_isOpen hU le_rfl))

/-- **`C^∞` smoothness of the Nemytskii operator**: if `f` is `C^∞` on an open set `U`, then the
Nemytskii operator of `f` is `C^∞` on `{γ | range γ ⊆ U}`. -/
theorem contDiffOn_nemytskii_infty (hU : IsOpen U) (hf : ContDiffOn 𝕜 ∞ f U) :
    ContDiffOn 𝕜 ∞ (nemytskii f) {γ : C(K, E) | range γ ⊆ U} :=
  contDiffOn_infty.2 fun n =>
    contDiffOn_nemytskii_nat hU (hf.of_le (by exact_mod_cast le_top))

/-- **`C^n` smoothness of the Nemytskii operator** for any non-analytic smoothness exponent:
if `f` is `C^n` on an open set `U` with `n ≠ ω`, then the Nemytskii operator of `f` is `C^n` on
the open set `{γ | range γ ⊆ U}` of continuous maps with range inside `U`. -/
theorem contDiffOn_nemytskii {n : ℕ∞ω} (hn : n ≠ ω) (hU : IsOpen U)
    (hf : ContDiffOn 𝕜 n f U) :
    ContDiffOn 𝕜 n (nemytskii f) {γ : C(K, E) | range γ ⊆ U} := by
  lift n to ℕ∞ using hn
  induction n using ENat.recTopCoe with
  | top => exact contDiffOn_nemytskii_infty hU hf
  | coe m => exact_mod_cast contDiffOn_nemytskii_nat hU (by exact_mod_cast hf)

/-- Pointed version of `ContinuousMap.contDiffOn_nemytskii`: if `f` is `C^n` on an open set `U`
with `n ≠ ω`, then the Nemytskii operator of `f` is `C^n` at every `γ₀` with range inside `U`. -/
theorem contDiffAt_nemytskii {n : ℕ∞ω} (hn : n ≠ ω) (hU : IsOpen U)
    (hf : ContDiffOn 𝕜 n f U) (hγ₀ : range γ₀ ⊆ U) : ContDiffAt 𝕜 n (nemytskii f) γ₀ :=
  (contDiffOn_nemytskii hn hU hf).contDiffAt
    ((isOpen_setOfPred_range_subset hU).mem_nhds hγ₀)

end Calculus

end ContinuousMap
