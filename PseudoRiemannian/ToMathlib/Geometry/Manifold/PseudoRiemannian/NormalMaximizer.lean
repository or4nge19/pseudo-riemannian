/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.HypersurfaceSeparation
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Variation.ProperTime
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.TimelikeIndex

/-!
# Normal maximizers and the index inequality

A stationary reparametrization of an endpoint curve tests normality using
only second variation. A transverse field with positive submanifold index
would then increase proper time while keeping the initial point on the source.
-/

public section

open Bundle Filter Set PseudoRiemannian PseudoInnerProductSpace CovariantDerivative
open scoped Manifold Topology ContDiff ENNReal

open Module MeasureTheory

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [IsLorentzian I M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
  {ι : N → M} {o : TimeOrientation I M} {p : N} {k : TangentSpace I (ι p)}
  {γ : ℝ → M} {b : ℝ}
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]

local notation "S" => Icc 0 b
local notation "C" => TimeOrientation.coneStructure o
local notation "T" => fun t ↦ TotalSpace.snd (velocityWithin I γ S t)

omit [FiniteDimensional ℝ E] [T2Space M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)] in
/-- A longer causal curve from the same set contradicts attainment. -/
theorem TimeOrientation.lorentzianLength_le_of_eq_timeSeparationFrom
    {P : Set M} {q : M} {d : ℝ} (hd : 0 ≤ d)
    (hm : ENNReal.ofReal d = o.timeSeparationFrom P q)
    (hb : 0 ≤ b) (hγ : (C).IsCausalCurveOn γ S) (hp : γ 0 ∈ P) (hq : γ b = q) :
    lorentzianLength I γ 0 b ≤ d := by
  apply (ENNReal.ofReal_le_ofReal_iff hd).mp
  rw [hm, ← hq]
  exact (o.lorentzianLength_le_timeSeparation hb hγ).trans
    (o.timeSeparation_le_timeSeparationFrom hp)

/-- Endpoint inequality for a geodesic maximizing from an arbitrary set.
The endpoint curve need only visit the set along a right sequence. -/
theorem inner_velocity_nonneg_of_eq_timeSeparationFrom
    (hcov : cov.IsPseudoLeviCivitaConnection)
    (hint : ∀ t ∈ S, I.IsInteriorPoint (γ t))
    (hg : cov.IsGeodesicOn γ S)
    {P : Set M}
    {c : ℝ → M} (hc : ContMDiffAt 𝓘(ℝ) I 2 c 0)
    (hP : ∃ᶠ r in 𝓝[>] (0 : ℝ), c r ∈ P)
    {w : TangentSpace I (c 0)} (hw : w ∈ (C).cone (c 0))
    (h0 : velocityWithin I γ S 0 = ⟨c 0, w⟩)
    (hmax : ENNReal.ofReal (b * √(pseudoInner ℝ w w)) = o.timeSeparationFrom P (γ b)) :
    0 ≤ pseudoInner ℝ (velocity I c 0).2 w := by
  by_contra! hlt
  have hw' : w ≠ 0 := by
    rintro rfl
    exact (C).blunt _ hw
  have hb := lt_of_velocityWithin_Icc_eq h0 hw'
  let φ : ℝ → ℝ := fun r ↦ r ^ 2 / 2
  have hφ : ContDiff ℝ 2 φ := by unfold φ; fun_prop
  have he : φ 0 = 0 := by norm_num [φ]
  have hd : deriv φ = id := by
    funext r
    refine (((hasDerivAt_id' r).pow 2).div_const 2).deriv.trans ?_
    simp
  have hd0 : deriv φ 0 = 0 := by rw [hd]; rfl
  have hd2 : deriv (deriv φ) 0 = 1 := by rw [hd, deriv_id]
  have hc' : ContMDiffAt 𝓘(ℝ) I 2 c (φ 0) := he.symm ▸ hc
  let L := c ∘ φ
  have hL : ContMDiffAt 𝓘(ℝ) I 2 L 0 := hc'.comp 0 (hφ.contMDiff 0)
  have heL : L 0 = c 0 := congrArg c he
  have hvel : velocity I L 0 = ⟨γ 0, 0⟩ := by
    have hu := velocity_comp (hc'.mdifferentiableAt two_ne_zero)
      (hφ.differentiable two_ne_zero 0)
    rw [hd0, zero_smul] at hu
    exact (TotalSpace.mk_inj.mpr hu).trans
      (congrArg (fun y : M ↦ (⟨y, 0⟩ : TangentBundle I M))
        (heL.trans (congrArg TotalSpace.proj h0).symm))
  have hacc : (⟨L 0, cov.accelerationWithin L univ 0⟩ : TangentBundle I M) = velocity I c 0 := by
    unfold L
    rw [accelerationWithin_univ, cov.acceleration_comp_of_eventually_differentiableAt hc'
      (Eventually.of_forall (hφ.differentiable two_ne_zero))
      (by rw [hd]; exact differentiableAt_id),
      hd0, zero_pow two_ne_zero, zero_smul, zero_add, hd2]
    let v : TangentSpace I (c (φ 0)) := (velocity I c (φ 0)).2
    exact (congrArg (TotalSpace.mk (F := E) (c (φ 0))) (one_smul ℝ v)).trans
      (congrArg (velocity I c) he)
  obtain ⟨w', he'⟩ : ∃ w' : TangentSpace I (L 0),
      (⟨L 0, w'⟩ : TangentBundle I M) = ⟨c 0, w⟩ :=
    ⟨_, TotalSpace.mk_cast heL.symm _⟩
  have hwL := (congrArg (fun z : TangentBundle I M ↦ z.2 ∈ (C).cone z.proj) he').mpr hw
  have hV : ContMDiffOn 𝓘(ℝ) I.tangent 1
      (fun t ↦ (⟨γ t, 0⟩ : TangentBundle I M)) S :=
    (contMDiff_zeroSection ℝ (TangentSpace I : M → Type _)).comp_contMDiffOn
      (hg.contMDiffOn_one (uniqueDiffOn_Icc hb))
  have hidx : cov.indexForm γ 0 b 0 0 = 0 := by
    simp [indexForm, indexFormIntegrand]
  have hpos : pseudoInner ℝ (cov.accelerationWithin L univ 0) w' < cov.indexForm γ 0 b 0 0 :=
    (pseudoInner_eq_of_tangentBundle_eq hacc he').trans_lt (hlt.trans_eq hidx.symm)
  obtain ⟨X, -, hX⟩ := exists_longer_variation_of_inner_acceleration_lt_indexForm
    (o := o) hcov hint hg hL hwL (h0.trans he'.symm) 0 hV.isPiecewiseContMDiffOn
    hvel rfl (fun _ _ ↦ pseudoInner_zero_left _) hpos
  let ψ := fun s : ℝ ↦ Real.sqrt (2 * s)
  have ht : Tendsto ψ (𝓝[>] 0) (𝓝[≠] 0) := by
    have ht : Tendsto ψ (𝓝[>] 0) (𝓝 (ψ 0)) :=
      (by unfold ψ; fun_prop : Continuous ψ).continuousAt.continuousWithinAt
    have hz : ψ 0 = 0 := by simp [ψ]
    rw [hz] at ht
    refine tendsto_nhdsWithin_iff.mpr ⟨ht, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (Real.sqrt_pos.mpr (mul_pos zero_lt_two hs)).ne'
  obtain ⟨s, hs, ⟨hl, hr, htim, hlt'⟩, hs0⟩ := (hP.and_eventually
    ((ht.eventually hX).and self_mem_nhdsWithin)).exists
  have hy : φ (ψ s) = s := by
    unfold φ ψ
    rw [Real.sq_sqrt (mul_pos zero_lt_two hs0).le]
    ring
  have heX := hl.trans (congrArg c hy)
  rw [pseudoInner_eq_of_tangentBundle_eq he' he'] at hlt'
  exact hlt'.not_ge (TimeOrientation.lorentzianLength_le_of_eq_timeSeparationFrom
    (mul_nonneg hb.le (Real.sqrt_nonneg _)) hmax hb.le htim.isCausalCurveOn (heX.symm ▸ hs) hr)

omit [FiniteDimensional ℝ F] in
/-- A maximizing causal geodesic is normal to every twice differentiable source
parametrization at an interior initial preimage. -/
theorem inner_mfderiv_eq_zero_of_eq_timeSeparationFrom
    (hcov : cov.IsPseudoLeviCivitaConnection) (hi : ContMDiffAt J I 2 ι p)
    (hp : J.IsInteriorPoint p) (hint : ∀ t ∈ S, I.IsInteriorPoint (γ t))
    (hg : cov.IsGeodesicOn γ S) (hk : k ∈ (C).cone (ι p))
    (h0 : velocityWithin I γ S 0 = ⟨ι p, k⟩)
    (hmax : ENNReal.ofReal (b * √(pseudoInner ℝ k k)) = o.timeSeparationFrom (range ι) (γ b))
    (u : TangentSpace J p) :
    pseudoInner ℝ k (mfderiv J I ι p u) = 0 := by
  have hnonneg (v : TangentSpace J p) : 0 ≤ pseudoInner ℝ k (mfderiv J I ι p v) := by
    obtain ⟨c, hc, hv⟩ := hp.exists_curve_velocity one_le_two v
    have hc0 : c 0 = p := congrArg TotalSpace.proj hv
    subst p
    have hu : (velocity J c 0).2 = v := TotalSpace.mk_inj.mp hv
    have h := inner_velocity_nonneg_of_eq_timeSeparationFrom hcov hint hg (hi.comp 0 hc)
      (Frequently.of_forall fun t ↦ mem_range_self (c t)) hk h0 hmax
    rw [velocity_comp_left (hi.mdifferentiableAt two_ne_zero)
      (hc.mdifferentiableAt two_ne_zero), hu] at h
    exact h.trans_eq (real_pseudoInner_comm _ _)
  have hneg := hnonneg (-u)
  rw [map_neg, pseudoInner_neg_right, neg_nonneg] at hneg
  exact le_antisymm hneg (hnonneg u)

section
variable [∀ x : N, PseudoInnerProductSpace ℝ (TangentSpace J x)]
  (h : IsIsometricImmersion J I 2 ι) (hcov : cov.IsPseudoLeviCivitaConnection)
include hcov
local notation "θ" => IsIsometricImmersion.nullExpansion h cov p k
local notation "d" => finrank ℝ F
local notation "R" => fun t ↦ CovariantDerivative.ricci cov (γ t) (T t) (T t)

/-- The submanifold index form is nonpositive on transverse fields of a
maximizer from an immersed submanifold. Piecewise regular fields are allowed. -/
theorem submanifoldIndexForm_nonpos_of_eq_timeSeparationFrom
    (hp : J.IsInteriorPoint p)
    (hint : ∀ t ∈ S, I.IsInteriorPoint (γ t))
    (hg : cov.IsGeodesicOn γ S)
    (hk : k ∈ (C).cone (ι p))
    (h0 : velocityWithin I γ S 0 = ⟨ι p, k⟩)
    (V : ∀ t, TangentSpace I (γ t))
    (u : TangentSpace J p)
    (hV : IsPiecewiseContMDiffOn I.tangent 1
      (fun t ↦ (⟨γ t, V t⟩ : TangentBundle I M)) 0 b)
    (hv0 : (⟨γ 0, V 0⟩ : TangentBundle I M) =
      ⟨ι p, mfderiv J I ι p u⟩)
    (hvb : V b = 0)
    (hperp : ∀ t ∈ S, pseudoInner ℝ (V t) (T t) = 0)
    (hq : ENNReal.ofReal (b * √(pseudoInner ℝ k k)) = o.timeSeparationFrom (range ι) (γ b)) :
    h.submanifoldIndexForm cov p k γ 0 b u u V V ≤ 0 := by
  have hk' : k ≠ 0 := fun he ↦ (C).blunt _ (he ▸ hk)
  have hb := lt_of_velocityWithin_Icc_eq h0 hk'
  have hn := inner_mfderiv_eq_zero_of_eq_timeSeparationFrom hcov (h.contMDiff p)
    hp hint hg hk h0 hq
  by_contra! hpos
  obtain ⟨c, B, hc, hc0, hvel, hacc, hB⟩ :=
    h.exists_curve_inner_acceleration_eq_secondFundamentalFormAt cov hp u
      hn
  have he : c 0 = p := congrArg TotalSpace.proj hc0
  subst p
  have hlt : pseudoInner ℝ (cov.accelerationWithin (ι ∘ c) univ 0) k <
      cov.indexForm γ 0 b V V := by
    rw [TotalSpace.mk_inj.mp hacc, hB]
    exact sub_pos.mp hpos
  obtain ⟨X, -, he'⟩ := exists_longer_variation_of_inner_acceleration_lt_indexForm
    hcov hint hg ((h.contMDiff (c 0)).comp 0 hc) hk h0
    V hV (hvel.trans hv0.symm) hvb hperp hlt
  obtain ⟨r, hr, hr', ht, hl⟩ := he'.exists
  exact hl.not_ge (TimeOrientation.lorentzianLength_le_of_eq_timeSeparationFrom
    (mul_nonneg hb.le (Real.sqrt_nonneg _)) hq hb.le ht.isCausalCurveOn ⟨c r, hr.symm⟩ hr')

/-- The full weighted Ricci inequality on a maximizing timelike normal.
No curvature bound or causal assumption on the ambient manifold enters. -/
theorem integral_ricci_le_of_eq_timeSeparationFrom
    (hp : J.IsInteriorPoint p) (hint : ∀ t ∈ S, I.IsInteriorPoint (γ t))
    (hg : cov.IsGeodesicOn γ S) (hk : k ∈ o.timecone (ι p))
    (h0 : velocityWithin I γ S 0 = ⟨ι p, k⟩)
    (hd : finrank ℝ E = finrank ℝ F + 1)
    (hneg : ∀ u : TangentSpace J p, u ≠ 0 → pseudoInner ℝ u u < 0)
    (hq : ENNReal.ofReal (b * √(pseudoInner ℝ k k)) = o.timeSeparationFrom (range ι) (γ b))
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f S) (hfb : f b = 0) :
    (∫ t in (0 : ℝ)..b, f t ^ 2 * R t) ≤ f 0 ^ 2 * θ +
      d * (∫ t in (0 : ℝ)..b, derivWithin f S t ^ 2) := by
  have ht := o.isTimelike_of_mem_timecone hk
  have hb := lt_of_velocityWithin_Icc_eq h0 ht.ne_zero
  have hc := o.timecone_subset_coneStructure_cone _ hk
  have hn := inner_mfderiv_eq_zero_of_eq_timeSeparationFrom hcov (h.contMDiff p)
    hp hint hg hc h0 hq
  by_contra! hlt
  obtain ⟨V, u, hV, hv0, hvb, hperp, hpos⟩ :=
    h.exists_submanifoldIndexForm_pos_of_nonnull hcov.isPseudoMetricCompatible hb hg
      h0 (ne_of_gt ht) hn hd hneg hf hfb hlt
  exact hpos.not_ge (submanifoldIndexForm_nonpos_of_eq_timeSeparationFrom h hcov hp hint hg
    hc h0 V u hV.isPiecewiseContMDiffOn hv0 hvb hperp hq)

end
end PseudoRiemannian
