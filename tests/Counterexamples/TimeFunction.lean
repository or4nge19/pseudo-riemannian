/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.TimeBounds
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Temporal
public import tests.Counterexamples.Cauchy
public import tests.Counterexamples.CurveLength
public import tests.Counterexamples.Projection
public import tests.TimeOrientation
meta import Lean.Util.CollectAxioms
meta import Lean.Elab.Command

/-!
# Time, temporality, steepness and properness are distinct

The Minkowski examples use the constant future timecone on Minkowski space with arbitrary
finite-dimensional spatial factor. Arctangent uses the future half-ray on the time line.

## Main statements

* `cauchy_levels_not_cauchy_time` separates causal crossing from timelike crossing.
* `steep_independent` separates both steepness conditions in all finite dimensions.
* `half_time` has positive differential but fails the unit bound.
* `steep_not_unitSteep` separates the two bounds for the reflected metric in dimension one.
* `cubic_time` is a smooth strict time function with zero differential on a whole slice.
* `arctan_time` is proper into its image but fails properness into the real line.
* `arctan_not_cauchy` and `arctan_incomplete` isolate steepness and completeness separately.
-/

@[expose] public section

open Set Manifold PseudoInnerProductSpace PseudoRiemannian
open scoped Manifold ContDiff

namespace Counterexample.TimeFunction

open Bundle in
/-- The upper estimate holds on all nearby pairs, with no hypothesis on the cone bundle. -/
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] {C : ConeStructure I M} {T : M → ℝ}
    (h : C.IsTemporalFunction T) : LocallyLipschitz T :=
  h.1.locallyLipschitz_of_normedSpace le_rfl

section Minkowski

open TimeOrientationTest

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

attribute [local instance] PseudoInnerProductSpace.prodDiff tangentPseudoInnerProductSpace
  isLorentzian_prodDiff

/-- The positive-time convention gives the positive coordinate vector as gradient. -/
theorem gradient_fst (x : ℝ × F) :
    gradient 𝓘(ℝ, ℝ × F) Prod.fst x = ((1, 0) : ℝ × F) := by
  apply gradient_eq_iff.mpr
  intro w
  rw [mvfderiv_eq_fderiv, fderiv_fst, ContinuousLinearMap.comp_apply]
  have h (v : ℝ × F) : pseudoInner ℝ ((1, 0) : ℝ × F) v = v.1 := by
    simp [prodDiff_pseudoInner]
  exact h w

/-- Minkowski coordinate time is temporal. -/
theorem temporal_fst :
    (timeOrientation F one_ne_zero).coneStructure.IsTemporalFunction Prod.fst := by
  refine (TimeOrientation.isTemporalFunction_iff _).mpr ⟨contDiff_fst.contMDiff, fun x ↦ ?_⟩
  rw [gradient_fst]
  exact (isTimelike_const F one_ne_zero x).isFutureTimelike_self

/-- In `TimeOrientation.isUnitSteep_iff`, the temporal clock `t/2` fails just the lower
bound on proper-time speed. Its gradient square is one quarter everywhere. -/
theorem half_time :
    (timeOrientation F one_ne_zero).coneStructure.IsTemporalFunction (fun x ↦ x.1 / 2) ∧
      (∀ x : ℝ × F, pseudoInner ℝ (gradient 𝓘(ℝ, ℝ × F) (fun y : ℝ × F ↦ y.1 / 2) x)
        (gradient 𝓘(ℝ, ℝ × F) (fun y : ℝ × F ↦ y.1 / 2) x) = 1 / 4) ∧
      ¬ (timeOrientation F one_ne_zero).IsUnitSteep (fun x ↦ x.1 / 2) := by
  have hg (x : ℝ × F) : gradient 𝓘(ℝ, ℝ × F) (fun y : ℝ × F ↦ y.1 / 2) x =
      (1 / 2 : ℝ) • gradient 𝓘(ℝ, ℝ × F) Prod.fst x := by
    have he : (fun y : ℝ × F ↦ y.1 / 2) = (1 / 2 : ℝ) • (Prod.fst : ℝ × F → ℝ) := by
      funext y
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [he, gradient_smul]
  have hsq (x : ℝ × F) : pseudoInner ℝ (gradient 𝓘(ℝ, ℝ × F) (fun y : ℝ × F ↦ y.1 / 2) x)
      (gradient 𝓘(ℝ, ℝ × F) (fun y : ℝ × F ↦ y.1 / 2) x) = 1 / 4 := by
    rw [hg, pseudoInner_smul_self, gradient_fst]
    norm_num [inner_tangentSpace_vectorSpace, prodDiff_pseudoInner]
  refine ⟨(TimeOrientation.isTemporalFunction_iff _).mpr
    ⟨(contDiff_fst.div_const 2).contMDiff, fun x ↦ ?_⟩, hsq, fun hu ↦ ?_⟩
  · rw [hg, gradient_fst]
    exact (isTimelike_const F one_ne_zero x).isFutureTimelike_self.smul (by norm_num)
  · have h := hu.2 0
    rw [hsq] at h
    norm_num at h

/-- In `TimeOrientation.isTemporalFunction_iff`, strict time increase and even smoothness
of `t³` leave exactly the future timelike gradient condition unsatisfied. -/
theorem cubic_time :
    (timeOrientation F one_ne_zero).coneStructure.IsTimeFunction (fun x : ℝ × F ↦ x.1 ^ 3) ∧
      ContMDiff 𝓘(ℝ, ℝ × F) 𝓘(ℝ) ∞ (fun x : ℝ × F ↦ x.1 ^ 3) ∧
      (∀ z : F, mvfderiv 𝓘(ℝ, ℝ × F) (fun y : ℝ × F ↦ y.1 ^ 3) (0, z) = 0) ∧
      ¬ (timeOrientation F one_ne_zero).coneStructure.IsTemporalFunction
        (fun x : ℝ × F ↦ x.1 ^ 3) := by
  have hg (z : F) : gradient 𝓘(ℝ, ℝ × F) (fun y : ℝ × F ↦ y.1 ^ 3) (0, z) = 0 := by
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ 3) 0 0 := by
      simpa using hasDerivAt_pow 3 (0 : ℝ)
    exact (gradient_comp (f := Prod.fst) (x := ((0, z) : ℝ × F)) hd
      differentiableAt_fst.mdifferentiableAt).trans (zero_smul _ _)
  have hm : StrictMono (fun t : ℝ ↦ t ^ 3) := Odd.strictMono_pow (n := 3) ⟨1, rfl⟩
  refine ⟨(temporal_fst F).isTimeFunction.comp (continuous_id.pow 3) hm,
    (contDiff_fst.pow 3).contMDiff, fun z ↦ gradient_eq_zero_iff.mp (hg z), fun h ↦ ?_⟩
  have ht := ((timeOrientation F one_ne_zero).isTemporalFunction_iff.mp h).2 (0, 0)
  exact ((timeOrientation F one_ne_zero).isTimelike_of_mem_timecone ht).ne_zero (hg 0)

open Bundle in
/-- In dimension one, `T = 3t/4` is steep for half the reflected metric, yet its
gradient square is only `9/16`. This is the exceptional dimension in
`TimeOrientation.isUnitSteep_iff_isSteep`. -/
theorem steep_not_unitSteep [Subsingleton F] :
    let I := 𝓘(ℝ, ℝ × F)
    let o := timeOrientation F one_ne_zero
    let T := (3 / 4 : ℝ) • (Prod.fst : ℝ × F → ℝ)
    ¬ o.IsUnitSteep T ∧
      ∃ g : ContMDiffRiemannianMetric I 0 (ℝ × F) (TangentSpace I : ℝ × F → Type _),
        letI : RiemannianBundle (TangentSpace I : ℝ × F → Type _) := ⟨g.toRiemannianMetric⟩
        o.coneStructure.IsSteep T ∧
          ∀ x (v : TangentSpace I x), inner ℝ v v =
            (2 * pseudoInner ℝ (gradient I T x) (gradient I T x))⁻¹ *
              wickForm (mvfderiv I T x) v v := by
  intro I o T
  have hd : ContMDiff I 𝓘(ℝ) 1 T := (contDiff_fst.const_smul (3 / 4 : ℝ)).contMDiff
  have hg (x : ℝ × F) : gradient I T x = (3 / 4 : ℝ) • ((1, 0) : ℝ × F) := by
    unfold I T
    rw [gradient_smul, gradient_fst]
    rfl
  have hs (x : ℝ × F) : pseudoInner ℝ (gradient I T x) (gradient I T x) = 9 / 16 := by
    unfold I T
    rw [gradient_smul, pseudoInner_smul_self, gradient_fst]
    norm_num [inner_tangentSpace_vectorSpace, prodDiff_pseudoInner]
  have ht : o.coneStructure.IsTemporalFunction T := by
    refine o.isTemporalFunction_iff.mpr ⟨hd, fun x ↦ ?_⟩
    rw [hg]
    exact (isTimelike_const F one_ne_zero x).isFutureTimelike_self.smul (by norm_num)
  refine ⟨fun hu ↦ ?_, ?_⟩
  · have h := hu.2 0
    rw [hs] at h
    norm_num at h
  · obtain ⟨g₀, h⟩ := o.exists_wickMetric (n := 0) ht (by simpa using hd)
    let g := g₀.rescale (c := fun _ ↦ 8 / 9) contMDiff_const (fun _ ↦ by norm_num)
    refine ⟨g, ?_⟩
    let : RiemannianBundle (TangentSpace I : ℝ × F → Type _) := ⟨g.toRiemannianMetric⟩
    have he (x : ℝ × F) (v : TangentSpace I x) :
        inner ℝ v v = 8 / 9 * wickForm (mvfderiv I T x) v v :=
      congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ 8 / 9 * L v v) (h x)
    refine ⟨(o.isSteep_iff_of_wickForm ht (c := fun _ ↦ 8 / 9) he).mpr ?_, fun x v ↦ ?_⟩
    · intro x
      norm_num [Module.finrank_prod, Module.finrank_zero_of_subsingleton]
    · rw [he, hs]
      norm_num

open Bundle in
/-- In every finite spatial dimension both failures occur. Coordinate time has
unit Lorentzian gradient but fails steepness for twice its Wick metric. Half-speed
time is steep for a suitable auxiliary metric and fails the Lorentzian bound. -/
theorem steep_independent :
    let I := 𝓘(ℝ, ℝ × F)
    let o := timeOrientation F one_ne_zero
    let T := fun x : ℝ × F ↦ x.1 / 2
    o.IsUnitSteep Prod.fst ∧ ¬ o.IsUnitSteep T ∧
    (∃ g : ContMDiffRiemannianMetric I 0 (ℝ × F) (TangentSpace I : ℝ × F → Type _),
      letI : RiemannianBundle (TangentSpace I : ℝ × F → Type _) := ⟨g.toRiemannianMetric⟩
      ¬ o.coneStructure.IsSteep Prod.fst) ∧
    ∃ g : ContMDiffRiemannianMetric I 0 (ℝ × F) (TangentSpace I : ℝ × F → Type _),
      letI : RiemannianBundle (TangentSpace I : ℝ × F → Type _) := ⟨g.toRiemannianMetric⟩
      o.coneStructure.IsSteep T := by
  intro I o T
  have ht := temporal_fst F
  obtain ⟨hh, -, hn⟩ := half_time F
  refine ⟨⟨ht, fun x ↦ ?_⟩, hn, ?_, o.exists_isSteep hh (by simpa using hh.1)⟩
  · rw [gradient_fst]
    norm_num [inner_tangentSpace_vectorSpace, prodDiff_pseudoInner]
  · obtain ⟨g₀, hg⟩ := o.exists_wickMetric (n := 0) ht (by simpa using ht.1)
    let g := g₀.rescale (c := fun _ ↦ 2) contMDiff_const (fun _ ↦ two_pos)
    refine ⟨g, ?_⟩
    let : RiemannianBundle (TangentSpace I : ℝ × F → Type _) := ⟨g.toRiemannianMetric⟩
    have he (x : ℝ × F) (v : TangentSpace I x) :
        inner ℝ v v = 2 * wickForm (mvfderiv I Prod.fst x) v v :=
      congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ 2 * L v v) (hg x)
    intro hs
    have h := (o.isSteep_iff_of_wickForm ht (c := fun _ ↦ 2) he).mp hs 0
    split at h <;> norm_num at h

end Minkowski

section CausalCrossing

open Counterexample.Cauchy Real

/-- On the square-root plane the time coordinate plus a bounded spatial correction
has positive differential even along the horizontal causal ray. -/
theorem temporal_sqrtPlane :
    sqrtPlane.IsTemporalFunction (fun p ↦ p.1 + arctan p.2) := by
  refine ⟨contMDiff_iff_contDiff.mpr (contDiff_fst.add
    (contDiff_arctan.comp contDiff_snd)), fun p v hv ↦ ?_⟩
  let w : ℝ × ℝ := v
  have hw : w ∈ sqrtCone p.1 := hv
  obtain ⟨hx, ht, hne⟩ := mem_sqrtCone.mp hw
  have ht' := (mul_nonneg (sqrt_nonneg _) hx).trans ht
  have hd : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 + arctan q.2) _ p :=
    (hasFDerivAt_fst).add ((hasDerivAt_arctan p.2).hasFDerivAt.comp p hasFDerivAt_snd)
  rw [mvfderiv_eq_fderiv, hd.fderiv]
  suffices 0 < w.1 + w.2 * (1 / (1 + p.2 ^ 2)) from this
  rcases hx.eq_or_lt with h | h
  · rw [← h, zero_mul, add_zero]
    exact ht'.lt_of_ne fun he ↦ hne (Prod.ext he.symm h.symm)
  exact add_pos_of_nonneg_of_pos ht' (mul_pos h (by positivity))

/-- The spatial correction stays bounded, so every timelike curve inextendible
in both directions traverses every real level. -/
theorem cauchy_slices_sqrtPlane (r : ℝ) :
    sqrtPlane.IsCauchyHypersurface ((fun p : ℝ × ℝ ↦ p.1 + arctan p.2) ⁻¹' {r}) := by
  have ht := temporal_sqrtPlane.isTimeFunction
  refine (ht.forall_isCauchyHypersurface_iff.mpr ?_) r
  intro γ s hγ hp hf c _
  obtain ⟨a, ha, hac⟩ := exists_fst_lt hγ hp (c - π / 2)
  obtain ⟨b, hb, hcb⟩ := exists_lt_fst hγ hf (c + π / 2)
  have hs : s.OrdConnected := IsPiecewiseConeCurveOn.ordConnected hγ
  have hab : a ≤ b := by
    by_contra! h
    linarith [fst_lt hγ hb ha h, Real.pi_pos]
  have hc : c ∈ Icc ((γ a).1 + arctan (γ a).2) ((γ b).1 + arctan (γ b).2) :=
    ⟨by linarith [arctan_lt_pi_div_two (γ a).2],
      by linarith [neg_pi_div_two_lt_arctan (γ b).2]⟩
  obtain ⟨t, hts, he⟩ := intermediate_value_Icc hab
    (ht.1.comp_continuousOn (hγ.continuousOn.mono (hs.out ha hb))) hc
  exact ⟨t, hs.out ha hb hts, he⟩

/-- Causal plainness cannot be dropped from the level criterion. All levels are
Cauchy and time is temporal and onto. Along the inextendible horizontal causal
line time remains below π / 2. -/
theorem cauchy_levels_not_cauchy_time :
    let T := fun p : ℝ × ℝ ↦ p.1 + arctan p.2
    sqrtPlane.IsContinuous ∧ ¬ sqrtPlane.IsCausallyPlain ∧
    (∀ p, (sqrtPlane.chronoPast {p}).Nonempty ∧ (sqrtPlane.chronoFuture {p}).Nonempty) ∧
    sqrtPlane.IsTemporalFunction T ∧ Function.Surjective T ∧ sqrtPlane.HasCauchyLevels T ∧
    ¬ sqrtPlane.IsCauchyTimeFunction T := by
  refine ⟨sqrtPlane_isContinuous, not_isCausallyPlain, chronoPast_chronoFuture_nonempty,
    temporal_sqrtPlane, fun r ↦ ⟨(r, 0), by simp⟩, fun r _ ↦ cauchy_slices_sqrtPlane r, ?_⟩
  intro h
  obtain ⟨u, ⟨-, hu⟩, -⟩ := h.existsUnique isCausalCurveOn_line
    isPastInextendibleOn_line isFutureInextendibleOn_line (π / 2)
  exact (arctan_lt_pi_div_two u).ne (by simpa [line] using hu)

/-- Without a single inextendible causal curve the crossing test is vacuous.
The constant clock on the empty cone structure illustrates the need for surjectivity. -/
theorem vacuous_crossing :
    let C : ConeStructure 𝓘(ℝ) ℝ := ⊥
    let T := fun _ : ℝ ↦ (0 : ℝ)
    C.IsTimeFunction T ∧
    (∀ γ : ℝ → ℝ, ∀ s, C.IsCausalCurveOn γ s → IsPastInextendibleOn γ s →
      IsFutureInextendibleOn γ s → SurjOn (T ∘ γ) s univ) ∧ ¬ C.IsCauchyTimeFunction T := by
  refine ⟨⟨continuous_const, fun _ _ h ↦ (ConeStructure.not_causalPrec_bot h).elim⟩,
    fun γ s hγ _ hf ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨a, ha⟩ := hf.nonempty ⟨γ 0, trivial⟩
    obtain ⟨b, hb, hab⟩ := hf.exists_gt ha trivial
    exact (ConeStructure.not_causalPrec_bot (hγ.causalPrec_of_lt ha hb hab)).elim
  · obtain ⟨x, hx⟩ := h.2.1 1
    exact zero_ne_one hx

end CausalCrossing

open Counterexample.Projection Real Bundle

section Euclidean

attribute [local instance] Counterexample.CurveLength.continuous_real

open scoped Topology in
/-- A unit upward jump preserves the lower bound but destroys continuity. -/
theorem jump :
    let T := fun t : ℝ ↦ if t < 0 then t else t + 1
    timeLine.IsLocallyAntiLipschitz T ∧ ¬ Continuous T ∧ ¬ timeLine.IsTimeFunction T := by
  intro T
  have hn : ¬ Continuous T := by
    intro h
    have hneg : ∀ᶠ t : ℝ in 𝓝[<] 0, T t ≤ 0 :=
      (Filter.eventually_mem_set.mpr self_mem_nhdsWithin).mono fun t ht ↦ by
        have hlt : t < 0 := ht
        simpa [T, hlt] using hlt.le
    have h₀ := le_of_tendsto (h.continuousWithinAt (x := 0) (s := Iio 0)) hneg
    norm_num [T] at h₀
  refine ⟨fun _ ↦ ⟨univ, Filter.univ_mem, 1, one_pos, fun x _ y _ hxy ↦ ?_⟩, hn, fun h ↦ hn h.1⟩
  rw [ENNReal.ofReal_one, one_mul, edist_dist, Real.dist_eq, abs_of_nonpos
    (sub_nonpos.mpr (le_of_causalLE hxy)), neg_sub]
  apply ENNReal.ofReal_le_ofReal
  have := le_of_causalLE hxy
  unfold T
  split_ifs <;> linarith

/-- The identity on the future time line is steep for its Euclidean metric. -/
theorem steep_id : timeLine.IsSteep id := by
  refine ⟨contMDiff_id, fun x v hv ↦ ?_⟩
  have hp : (0 : ℝ) < v := hv
  rw [norm_tangentSpace_vectorSpace, mvfderiv_eq_fderiv, fderiv_id,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, Real.norm_eq_abs]
  exact (abs_of_pos hp).le

/-- On the time line strict positivity holds for arctangent at every point. -/
theorem temporal_arctan : timeLine.IsTemporalFunction arctan := by
  refine ⟨contDiff_arctan.contMDiff, fun x v hv ↦ ?_⟩
  rw [mvfderiv_eq_fderiv, (hasDerivAt_arctan x).hasFDerivAt.fderiv]
  exact mul_pos (hv : (0 : ℝ) < v) (by positivity : 0 < 1 / (1 + x ^ 2))

/-- Arctangent keeps all attained levels Cauchy. Its range omits
`π / 2` even on the whole time line. -/
theorem arctan_levels :
    timeLine.HasCauchyLevels arctan ∧ ¬ timeLine.IsCauchyTimeFunction arctan := by
  constructor
  · rintro _ ⟨x, rfl⟩
    have he : arctan ⁻¹' {arctan x} = id ⁻¹' {x} := by
      ext t
      simp only [mem_preimage, mem_singleton_iff, arctan_inj, id_eq]
    rw [he]
    exact steep_id.isCauchyHypersurface x
  · intro h
    obtain ⟨x, hx⟩ := h.2.1 (π / 2)
    exact (arctan_lt_pi_div_two x).ne hx

/-- On the complete Euclidean line, arctangent isolates the steepness hypothesis in
`IsSteep.isCauchyHypersurface`. Its missing upper endpoint gives an empty level. -/
theorem arctan_not_cauchy :
    timeLine.IsTemporalFunction arctan ∧ ¬ timeLine.IsSteep arctan ∧
      ¬ timeLine.IsCauchyHypersurface (arctan ⁻¹' {π / 2}) := by
  have hn : ¬ timeLine.IsCauchyHypersurface (arctan ⁻¹' {π / 2}) := by
    obtain ⟨γ, -, hγ, hp, hf⟩ := timeLine.exists_isTimelikeCurveOn_univ (fun x ↦
      ⟨⟨x - 1, timeLine.mem_chronoPast_singleton.mpr (chronoLT_of_lt (by linarith))⟩,
       ⟨x + 1, timeLine.mem_chronoFuture_singleton.mpr (chronoLT_of_lt (by linarith))⟩⟩) 0
    intro hs
    obtain ⟨t, ⟨-, ht⟩, -⟩ := hs γ univ hγ hp hf
    exact (arctan_lt_pi_div_two (γ t)).ne ht
  exact ⟨temporal_arctan, fun h ↦ hn (h.isCauchyHypersurface _), hn⟩

/-- Closed image is the only missing hypothesis for real-valued properness in
`IsProperTimeFunction.isProperMap_iff`. All slabs between attained values are compact. -/
theorem arctan_time :
    timeLine.IsProperTimeFunction arctan ∧
      (∀ a ∈ range arctan, ∀ b ∈ range arctan, IsCompact (arctan ⁻¹' Icc a b)) ∧
      ¬ IsProperMap arctan := by
  have ht := temporal_arctan.isTimeFunction
  have hk : ∀ a ∈ range arctan, ∀ b ∈ range arctan, IsCompact (arctan ⁻¹' Icc a b) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    have he : arctan ⁻¹' Icc (arctan a) (arctan b) = Icc a b := by
      ext t
      simp only [mem_preimage, mem_Icc, arctan_le_arctan_iff]
    rw [he]
    exact isCompact_Icc
  have hp := ht.isProperTimeFunction hk
  refine ⟨hp, hk, fun h ↦ ?_⟩
  have hc := hp.isProperMap_iff.mp h
  have he : π / 2 ∈ closure (range arctan) := by
    rw [range_arctan, closure_Ioo (by linarith [Real.pi_pos] : -(π / 2) ≠ π / 2)]
    exact right_mem_Icc.mpr (by linarith [Real.pi_pos])
  rw [hc.closure_eq, range_arctan] at he
  exact lt_irrefl _ he.2

/-- The nondecreasing function `max t 0` is bounded below and constant on a
half-line. Future divergence still makes every truncated causal future compact. -/
theorem plateau :
    ¬ timeLine.IsTimeFunction (fun t ↦ max t 0) ∧
      (∀ t : ℝ, 0 ≤ max t 0) ∧
      ∀ K : Set ℝ, IsCompact K → ∀ r : ℝ,
        IsCompact (timeLine.causalFuture K ∩ (fun t ↦ max t 0) ⁻¹' Iic r) := by
  have hc : timeLine.IsClosedConeBundle := Counterexample.CurveLength.collapse.2.1
  refine ⟨fun h ↦ ?_, fun t ↦ le_max_right t 0, ?_⟩
  · have hlt := h.lt_of_chronoLT (chronoLT_of_lt (by norm_num : (-1 : ℝ) < 0))
    norm_num at hlt
  · refine ((hc.tendsto_atTop_iff_isCompact_causalFuture_inter
      (continuous_id.max (continuous_const (y := (0 : ℝ))))
      (fun _ _ hpq ↦ max_le_max (le_of_causalLE hpq) le_rfl)).mp ?_).2
    exact fun γ hγ hi ↦ Filter.tendsto_atTop_mono (fun t ↦ le_max_left (γ t) 0)
      (steep_id.tendsto_atTop hγ hi)

/-- Even a smooth temporal function with Cauchy levels at every attained value
can have a noncompact causal future below an unattained upper endpoint. -/
theorem arctan_unbounded_future :
    timeLine.IsGloballyHyperbolic ∧ timeLine.IsTemporalFunction arctan ∧
    timeLine.HasCauchyLevels arctan ∧
    ¬ IsCompact (timeLine.causalFuture {0} ∩ arctan ⁻¹' Iic (π / 2)) := by
  refine ⟨steep_id.isGloballyHyperbolic Counterexample.CurveLength.collapse.2.1,
    temporal_arctan, arctan_levels.1, fun h ↦ ?_⟩
  obtain ⟨b, hb⟩ := h.bddAbove
  obtain ⟨x, hx⟩ := exists_gt (max b 0)
  have hc := (chronoLT_of_lt ((le_max_right b 0).trans_lt hx)).causalLE
  exact ((le_max_left b 0).trans_lt hx).not_ge
    (hb ⟨timeLine.mem_causalFuture_singleton.mpr hc, (arctan_lt_pi_div_two x).le⟩)

end Euclidean

/-- On the line, the square of the arctangent differential defines a continuous
Riemannian metric with unit speed in the arctangent coordinate. -/
theorem exists_arctan_metric :
    ∃ g : ContMDiffRiemannianMetric 𝓘(ℝ) 0 ℝ (TangentSpace 𝓘(ℝ) : ℝ → Type),
      ∀ x v, g.inner x v v = (mvfderiv 𝓘(ℝ) arctan x v) ^ 2 := by
  let α := mvfderiv 𝓘(ℝ) arctan
  have hd : ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) 0
      (fun x ↦ TotalSpace.mk' (ℝ →L[ℝ] ℝ) (E := fun y ↦ TangentSpace 𝓘(ℝ) y →L[ℝ] ℝ)
        x (α x)) :=
    fun x ↦ CovariantDerivative.contMDiffAt_trivial (n := 0)
      ((contDiff_arctan (n := 0 + 1)).contMDiff x)
  have hp (x : ℝ) (v : TangentSpace 𝓘(ℝ) x) (hv : v ≠ 0) :
      0 < (α x).smulRight (α x) v v := by
    refine mul_self_pos.mpr fun hz ↦ ?_
    rcases lt_or_gt_of_ne (α := ℝ) hv with hn | hn
    · have h : 0 < α x (-v) := temporal_arctan.2 x _ (neg_pos.mpr hn)
      rw [map_neg] at h
      exact (neg_pos.mp h).ne hz
    · exact (temporal_arctan.2 x v hn).ne' hz
  refine ⟨{
    inner := fun x ↦ (α x).smulRight (α x)
    symm := fun x v w ↦ mul_comm (α x v) (α x w)
    pos := hp
    isVonNBounded := fun x ↦ ContinuousLinearMap.isVonNBounded_of_pos _
      (NormedSpace.fromTangentSpace x).symm (hp x)
    contMDiff := fun x ↦ (hd x).smulRight_bundle (hd x) }, fun x v ↦ ?_⟩
  exact (sq (α x v)).symm

/-- Changing only the auxiliary metric makes arctangent steep. The missing level
isolates completeness in `IsSteep.isCauchyHypersurface`. -/
theorem arctan_incomplete :
    ∃ g : ContMDiffRiemannianMetric 𝓘(ℝ) 0 ℝ (TangentSpace 𝓘(ℝ) : ℝ → Type),
      letI : RiemannianBundle (TangentSpace 𝓘(ℝ) : ℝ → Type) :=
        ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
      letI d : EMetricSpace ℝ := .ofRiemannianMetric 𝓘(ℝ) ℝ
      letI : PseudoEMetricSpace ℝ := d.toPseudoEMetricSpace
      letI : UniformSpace ℝ := d.toUniformSpace
      timeLine.IsSteep arctan ∧ ¬ CompleteSpace ℝ ∧
        ¬ timeLine.IsCauchyHypersurface (arctan ⁻¹' {π / 2}) := by
  obtain ⟨g, hg⟩ := exists_arctan_metric
  refine ⟨g, ?_⟩
  let : RiemannianBundle (TangentSpace 𝓘(ℝ) : ℝ → Type) :=
    ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
  let d : EMetricSpace ℝ := .ofRiemannianMetric 𝓘(ℝ) ℝ
  let : PseudoEMetricSpace ℝ := d.toPseudoEMetricSpace
  let : UniformSpace ℝ := d.toUniformSpace
  have hs : timeLine.IsSteep arctan :=
    temporal_arctan.isSteep_iff.mpr fun x v _ ↦ (hg x v).le
  have hn := arctan_not_cauchy.2.2
  exact ⟨hs, fun hc ↦ hn (hs.isCauchyHypersurface _), hn⟩

end Counterexample.TimeFunction

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[
    ``PseudoInnerProductSpace.mul_wickForm_le_sq_iff,
    ``PseudoRiemannian.TimeOrientation.isSteep_iff_of_wickForm,
    ``PseudoRiemannian.TimeOrientation.isUnitSteep_iff_isSteep,
    ``Bundle.ContMDiffRiemannianMetric.rescale,
    ``PseudoRiemannian.TimeOrientation.exists_isSteep,
    ``Counterexample.TimeFunction.steep_not_unitSteep] do
    let extra := (← collectAxioms name).filter fun ax ↦ !allowed.contains ax
    unless extra.isEmpty do
      throwError "{name} uses additional axioms {extra}"
