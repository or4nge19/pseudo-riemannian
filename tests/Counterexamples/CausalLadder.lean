/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.Ladder
public import tests.Counterexamples.LimitCurve

/-!
# Witnesses for the causal ladder

Compiled witnesses for the hypotheses of `Causality/Ladder.lean`, on cone structures of the plane
(time first), of `ℂ` and of the circle. Each `not_forall_*` statement drops one hypothesis of the
theorem it names, or the pair the witness removes together, as said there.

**The ray.** The ray `x = 0`, `t > 0` of `CausalEngineTest.ray` has no timelike vector. Its `J` is
`q ∈ p + [0, ∞) × {0}`: closed, with compact emeralds, and strongly causal. So it is globally
hyperbolic, hence distinguishing, while every chronological future is empty: the accumulation
hypothesis of `IsFutureDistinguishing.injective_chronoFuture` and of
`IsCausallySimple.injective_chronoFuture` is forced.

**The blocked ray.** The ray off the axis `x = 0` and the empty cone on the axis. A causal curve
from a point of the axis would stay on it, where its velocity cannot lie in the empty cone; off
the axis `J` is that of the ray. So `(0, 1 / (n + 1)) ≤ (1, 1 / (n + 1))` and `(0, 0) ≰ (1, 0)`:
`J` is not closed, while the cone structure is strongly causal with compact diamonds. It is not
globally hyperbolic. The chronological hypotheses of `isClosed_causalLE_of_isCompact_diamond`
(O'Neill, Lemma 14.22) and of `isGloballyHyperbolic_iff_compactIccSpace` (Minguzzi, Proposition
2.21) are forced; the blocked ray drops both of them.

**Rotation.** On `ℂ`, the ray of `i z` at `z ≠ 0` and the empty cone at `0`. Causal curves turn
around the circles `|z| = r` (`|z|²` is a first integral), and every two points of a circle are
related along an arc, so `J` is `|p| = |q|`: closed, with compact emeralds. A circle is a closed
causal curve and no vector is timelike. So the cone structure is chronological and not causal, and
causality is forced in the definitions of global hyperbolicity and causal simplicity.

**A strip.** The cone `|v.2| ≤ (1 + x²) v.1` at `(t, x)` is Minkowski's cone on the strip
`|θ| < π / 2` through `θ = arctan x`. The functions `t ± arctan x` do not decrease along causal
curves, and curves `u ↦ (p.1 + u Δt, tan (arctan p.2 + u Δθ))` join every pair with
`|Δθ| ≤ Δt`, so `J` is `|arctan q.2 - arctan p.2| ≤ q.1 - p.1`: closed and antisymmetric. The
diamond of `(0, 0)` and `(4, 0)` contains the line `t = 2`. It is causally simple and not globally
hyperbolic.

**Minkowski space** (`CausalEngineTest.minkowski`) has `J = {|Δx| ≤ Δt}`: causally simple,
globally hyperbolic, and causally continuous.

**A bubbling triangle.** Minkowski's cone, widened along the open edges `(1, 0) → (1 / 2, 1)` and
`(1 / 2, 1) → (0, 0)` by their directions. The triangle `(0, 0) → (1, 0) → (1 / 2, 1) → (0, 0)`
is a closed causal curve, while the cones change only on two lines, so the timelike vectors, `I`,
and `I^±(p)` are Minkowski's. Its chronological futures and pasts separate points, and it is
chronological and not causal: push-up in `isCausal_of_injective_chronoFuture` is forced, and the
triangle is not causally plain.

**Lemma 14.10.** The empty cone structures of `[0, 1]` and of the circle are chronological on
compact manifolds: the nonempty chronological pasts of `not_isChronological_of_compactSpace` and
the timelike vectors of `not_isChronological_of_boundaryless` are forced.

**The domain of the ladder.** The empty cone structure of the circle is globally hyperbolic and
causally continuous, and not stably causal: a wider continuous cone structure would be proper on a
compact manifold without boundary. Minguzzi's ladder above global hyperbolicity needs his
nonempty cones.

## Main statements

* `Counterexample.CausalLadder.ray_isGloballyHyperbolic`, `ray_isDistinguishing`,
  `ray_not_injective_chronoFuture`, `not_forall_isFutureDistinguishing_injective_chronoFuture`,
  `not_forall_isGloballyHyperbolic_injective_chronoFuture`.
* `Counterexample.CausalLadder.blockedRay_compactIccSpace`, `blockedRay_not_isClosed_causalLE`,
  `blockedRay_not_isGloballyHyperbolic`, `not_forall_isCompact_diamond_isClosed_causalLE`,
  `not_forall_compactIccSpace_isGloballyHyperbolic`.
* `Counterexample.CausalLadder.rotation_isChronological`, `rotation_not_isCausal`,
  `rotation_isClosed_causalLE`, `rotation_isCompact_causalFuture_inter_causalPast`,
  `rotation_not_isGloballyHyperbolic`, `rotation_not_isCausallySimple`.
* `Counterexample.CausalLadder.strip_causalLE_iff`, `strip_isCausallySimple`,
  `strip_not_isCompact_diamond`, `isCausallySimple_not_isGloballyHyperbolic`.
* `Counterexample.CausalLadder.minkowski_causalLE_iff`, `minkowski_isCausallySimple`,
  `minkowski_isGloballyHyperbolic`, `minkowski_isCausallyContinuous`.
* `Counterexample.CausalLadder.triangle_injective_chronoFuture`, `triangle_isChronological`,
  `triangle_not_isCausal`, `not_forall_injective_chronoFuture_isCausal`,
  `triangle_not_isCausallyPlain`.
* `Counterexample.CausalLadder.icc_isChronological`, `circle_isChronological`.
* `Counterexample.CausalLadder.circle_isGloballyHyperbolic`, `circle_not_isStablyCausal`,
  `not_forall_isGloballyHyperbolic_isStablyCausal`.
-/

@[expose] public section

open Set Filter MeasureTheory Manifold Manifold.ConeStructure CausalEngineTest
open scoped Manifold Topology ComplexConjugate

noncomputable section

namespace Counterexample.CausalLadder

/-! ### Model-space derivatives -/

section ModelSpace

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- On a normed space, `mvfderiv` is the Fréchet derivative. -/
theorem mvfderiv_apply_of_hasFDerivAt {f : F → G} {f' : F →L[ℝ] G} {x : F}
    (hf : HasFDerivAt f f' x) (v : TangentSpace 𝓘(ℝ, F) x) : mvfderiv 𝓘(ℝ, F) f x v = f' v := by
  rw [mvfderiv_eq_fderiv, hf.fderiv]
  rfl

end ModelSpace

/-! ### The ray -/

/-- The causal relation of the ray: `q` lies on the ray from `p`. -/
theorem ray_causalLE_iff {p q : ℝ × ℝ} : ray.CausalLE p q ↔ q.2 = p.2 ∧ p.1 ≤ q.1 := by
  constructor
  · intro h
    rcases ray.causalLE_iff.1 h with rfl | h
    · exact ⟨rfl, le_rfl⟩
    have hcl : closure (rayCone : Set (ℝ × ℝ)) ⊆ {v | v.2 = 0 ∧ 0 ≤ v.1} :=
      closure_minimal (fun v hv ↦ ⟨hv.1, hv.2.le⟩)
        ((isClosed_eq continuous_snd continuous_const).inter
          (isClosed_le continuous_const continuous_fst))
    obtain ⟨h2, h1⟩ := hcl (const_sub_mem_closure_of_causalPrec _ h)
    rw [Prod.snd_sub, sub_eq_zero] at h2
    rw [Prod.fst_sub, sub_nonneg] at h1
    exact ⟨h2, h1⟩
  · rintro ⟨h2, h1⟩
    rcases h1.eq_or_lt with h1 | h1
    · obtain rfl : p = q := Prod.ext h1 h2.symm
      exact ray.causalLE_refl p
    · have hm : q - p ∈ rayCone :=
        ⟨by rw [Prod.snd_sub, h2, sub_self], by rw [Prod.fst_sub]; linarith⟩
      exact (const_causalPrec rayCone_blunt hm).causalLE

/-- The ray is strongly causal: its cone lies in Minkowski's. -/
theorem ray_isStronglyCausalOn : ray.IsStronglyCausalOn univ := fun p _ ↦
  LimitCurve.isStronglyCausalAt rayCone_blunt (fun v hv ↦ by rw [hv.1, abs_zero]; exact hv.2.le) p

theorem ray_isCausal : ray.IsCausal :=
  ray_isStronglyCausalOn.isCausal

/-- The ray has no chronological future. -/
theorem ray_chronoFuture (p : ℝ × ℝ) : ray.chronoFuture {p} = ∅ :=
  eq_empty_iff_forall_notMem.2 fun q hq ↦ ray_not_chronoLT p q (ray.mem_chronoFuture_singleton.1 hq)

/-- The ray is distinguishing: it is strongly causal. -/
theorem ray_isDistinguishing : ray.IsDistinguishing :=
  ray_isStronglyCausalOn.isDistinguishing

/-- The chronological futures of the ray do not separate points: they are all empty. -/
theorem ray_not_injective_chronoFuture : ¬ Function.Injective fun p ↦ ray.chronoFuture {p} :=
  fun h ↦ by
    have h' : ((0, 0) : ℝ × ℝ) = (1, 0) := h ((ray_chronoFuture _).trans (ray_chronoFuture _).symm)
    simp at h'

theorem ray_isClosed_causalLE : IsClosed {x : (ℝ × ℝ) × (ℝ × ℝ) | ray.CausalLE x.1 x.2} := by
  have h : {x : (ℝ × ℝ) × (ℝ × ℝ) | ray.CausalLE x.1 x.2} =
      {x | x.2.2 = x.1.2} ∩ {x | x.1.1 ≤ x.2.1} := by
    ext x
    exact ray_causalLE_iff
  rw [h]
  exact (isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))

theorem ray_isCausallySimple : ray.IsCausallySimple :=
  ray.isCausallySimple_iff.2 ⟨ray_isCausal, ray_isClosed_causalLE⟩

/-- The diamonds of the ray are segments. -/
theorem ray_isCompact_diamond (p q : ℝ × ℝ) : IsCompact (ray.diamond p q) := by
  have hsub : ray.diamond p q ⊆ Icc p.1 q.1 ×ˢ {p.2} := fun x hx ↦ by
    obtain ⟨h1, h2⟩ := ray.mem_diamond.1 hx
    rw [ray_causalLE_iff] at h1 h2
    exact ⟨⟨h1.2, h2.2⟩, h1.1⟩
  exact (isCompact_Icc.prod isCompact_singleton).of_isClosed_subset
    ((ray_isCausallySimple.isClosed_causalFuture isCompact_singleton).inter
      (ray_isCausallySimple.isClosed_causalPast isCompact_singleton)) hsub

/-- The ray is globally hyperbolic: an emerald is closed, and its points lie on rays from `K₁` to
`K₂`, in a box. -/
theorem ray_isGloballyHyperbolic : ray.IsGloballyHyperbolic where
  isCausal := ray_isCausal
  isCompact_causalFuture_inter_causalPast K₁ K₂ h₁ h₂ := by
    obtain ⟨R, hR⟩ := (h₁.union h₂).isBounded.subset_closedBall 0
    refine Metric.isCompact_of_isClosed_isBounded ((ray_isCausallySimple.isClosed_causalFuture
      h₁).inter (ray_isCausallySimple.isClosed_causalPast h₂))
      ((Metric.isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := R)).subset fun x ⟨hx₁, hx₂⟩ ↦ ?_)
    obtain ⟨a, ha, hax⟩ := ray.mem_causalFuture.1 hx₁
    obtain ⟨b, hb, hxb⟩ := ray.mem_causalPast.1 hx₂
    rw [ray_causalLE_iff] at hax hxb
    have ha' := norm_prod_le_iff.1 (mem_closedBall_zero_iff.1 (hR (Or.inl ha)))
    have hb' := norm_prod_le_iff.1 (mem_closedBall_zero_iff.1 (hR (Or.inr hb)))
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at ha' hb'
    refine mem_closedBall_zero_iff.2 (norm_prod_le_iff.2 ⟨?_, ?_⟩)
    · rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(abs_le.1 ha'.1).1, (abs_le.1 hb'.1).2, hax.2, hxb.2]
    · rw [Real.norm_eq_abs, hax.1]
      exact ha'.2

/-- **Distinction does not make `p ↦ I⁺(p)` injective**: the ray is distinguishing, and its
chronological futures, all empty, do not separate points
(`IsFutureDistinguishing.injective_chronoFuture_iff`). -/
theorem not_forall_isFutureDistinguishing_injective_chronoFuture :
    ¬ ∀ C : ConeStructure 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ),
      C.IsFutureDistinguishing → Function.Injective fun p ↦ C.chronoFuture {p} :=
  fun h ↦ ray_not_injective_chronoFuture (h ray ray_isDistinguishing.isFutureDistinguishing)

/-- **Global hyperbolicity does not make `p ↦ I⁺(p)` injective**
(`IsCausallySimple.injective_chronoFuture_iff`). -/
theorem not_forall_isGloballyHyperbolic_injective_chronoFuture :
    ¬ ∀ C : ConeStructure 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ),
      C.IsGloballyHyperbolic → Function.Injective fun p ↦ C.chronoFuture {p} :=
  fun h ↦ ray_not_injective_chronoFuture (h ray ray_isGloballyHyperbolic)

/-! ### The blocked ray -/

open scoped Classical in
/-- The ray off the axis `x = 0`, and the empty cone on it. -/
def blockedRayCones (x : ℝ × ℝ) : ConvexCone ℝ (ℝ × ℝ) :=
  if x.2 = 0 then ⊥ else rayCone

theorem blockedRayCones_blunt (x : ℝ × ℝ) : (blockedRayCones x).Blunt := by
  by_cases h : x.2 = 0
  · rw [blockedRayCones, ite_eq_left h]
    exact ConvexCone.notMem_bot
  · rw [blockedRayCones, ite_eq_right h]
    exact rayCone_blunt

/-- The ray off the axis `x = 0`, and the empty cone on it. -/
def blockedRay : ConeStructure 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) where
  cone := blockedRayCones
  blunt := blockedRayCones_blunt

theorem blockedRay_cone_of_eq {x : ℝ × ℝ} (h : x.2 = 0) : blockedRay.cone x = ⊥ :=
  ite_eq_left h

theorem blockedRay_cone_of_ne {x : ℝ × ℝ} (h : x.2 ≠ 0) : blockedRay.cone x = rayCone :=
  ite_eq_right h

theorem blockedRay_le_ray : blockedRay ≤ ray := fun x ↦ by
  by_cases h : x.2 = 0
  · rw [blockedRay_cone_of_eq h]
    exact bot_le
  · rw [blockedRay_cone_of_ne h]
    exact le_rfl

/-- The causal relation of the blocked ray: equality, or the ray off the axis. -/
theorem blockedRay_causalLE_iff {p q : ℝ × ℝ} :
    blockedRay.CausalLE p q ↔ p = q ∨ (p.2 ≠ 0 ∧ q.2 = p.2 ∧ p.1 ≤ q.1) := by
  constructor
  · intro h
    rcases blockedRay.causalLE_iff.1 h with rfl | ⟨γ, hγ, rfl, rfl⟩
    · exact Or.inl rfl
    have hJ : ∀ t ∈ Icc (0 : ℝ) 1, (γ t).2 = (γ 0).2 ∧ (γ 0).1 ≤ (γ t).1 := fun t ht ↦
      ray_causalLE_iff.1 ((hγ.causalLE_of_mem ht).1.mono_cone blockedRay_le_ray)
    refine Or.inr ⟨fun h0 ↦ ?_, hJ 1 ⟨zero_le_one, le_rfl⟩⟩
    have hne : (ae (volume.restrict (Icc (0 : ℝ) 1))).NeBot := ae_restrict_neBot.2 (by simp)
    obtain ⟨t, ⟨-, hv⟩, ht⟩ := (hγ.ae_mem_cone.and (ae_restrict_mem measurableSet_Icc)).exists
    rw [blockedRay_cone_of_eq ((hJ t ht).1.trans h0)] at hv
    exact hv
  · rintro (rfl | ⟨h0, h2, h1⟩)
    · exact blockedRay.causalLE_refl _
    rcases h1.eq_or_lt with h1 | h1
    · obtain rfl : p = q := Prod.ext h1 h2.symm
      exact blockedRay.causalLE_refl p
    have hs : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) 1 fun t : ℝ ↦ p + t • (q - p) :=
      (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff
    have h := blockedRay.causalPrec_of_contMDiff zero_lt_one hs fun t _ ↦ by
      have h2' : (p + t • (q - p)).2 ≠ 0 := by
        rw [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, h2, sub_self, smul_zero, add_zero]
        exact h0
      have hm : q - p ∈ rayCone :=
        ⟨by rw [Prod.snd_sub, h2, sub_self], by rw [Prod.fst_sub]; linarith⟩
      simp only [blockedRay_cone_of_ne h2']
      rw [velocity_model_space, (hasDerivAt_add_smul_sub p q t).deriv]
      exact hm
    simpa using h.causalLE

theorem blockedRay_isStronglyCausalOn : blockedRay.IsStronglyCausalOn univ :=
  ray_isStronglyCausalOn.mono_cone blockedRay_le_ray

theorem blockedRay_isCausal : blockedRay.IsCausal :=
  ray_isCausal.mono_cone blockedRay_le_ray

/-- The diamonds of the blocked ray are compact: points on the axis, segments off it. -/
theorem blockedRay_isCompact_diamond (p q : ℝ × ℝ) : IsCompact (blockedRay.diamond p q) := by
  by_cases h0 : p.2 = 0
  · refine Set.Subsingleton.isCompact (Set.subsingleton_singleton (a := p) |>.anti fun x hx ↦ ?_)
    rcases blockedRay_causalLE_iff.1 (blockedRay.mem_diamond.1 hx).1 with h | h
    · exact h.symm
    · exact (h.1 h0).elim
  · have heq : blockedRay.diamond p q = ray.diamond p q := by
      refine Subset.antisymm (diamond_mono_cone (C := blockedRay) blockedRay_le_ray)
        fun x hx ↦ ?_
      obtain ⟨h1, h2⟩ := ray.mem_diamond.1 hx
      rw [ray_causalLE_iff] at h1 h2
      exact blockedRay.mem_diamond.2 ⟨blockedRay_causalLE_iff.2 (Or.inr ⟨h0, h1⟩),
        blockedRay_causalLE_iff.2 (Or.inr ⟨h1.1 ▸ h0, h2⟩)⟩
    rw [heq]
    exact ray_isCompact_diamond p q

theorem blockedRay_compactIccSpace : CompactIccSpace blockedRay.CausalOrder :=
  blockedRay.compactIccSpace_iff.2 blockedRay_isCompact_diamond

/-- `J` of the blocked ray is not closed: `(0, 1 / (n + 1)) ≤ (1, 1 / (n + 1))` and
`(0, 0) ≰ (1, 0)`. -/
theorem blockedRay_not_isClosed_causalLE :
    ¬ IsClosed {x : (ℝ × ℝ) × (ℝ × ℝ) | blockedRay.CausalLE x.1 x.2} := by
  intro h
  have ht : Tendsto (fun n : ℕ ↦ (((0 : ℝ), 1 / ((n : ℝ) + 1)), ((1 : ℝ), 1 / ((n : ℝ) + 1))))
      atTop (𝓝 (((0 : ℝ), (0 : ℝ)), ((1 : ℝ), (0 : ℝ)))) :=
    (tendsto_const_nhds.prodMk_nhds tendsto_one_div_add_atTop_nhds_zero_nat).prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds tendsto_one_div_add_atTop_nhds_zero_nat)
  have hmem := h.mem_of_tendsto ht (Eventually.of_forall fun n ↦
    blockedRay_causalLE_iff.2 (Or.inr ⟨by positivity, rfl, zero_le_one⟩))
  rcases blockedRay_causalLE_iff.1 hmem with h' | h'
  · simp at h'
  · exact h'.1 rfl

theorem blockedRay_not_isCausallySimple : ¬ blockedRay.IsCausallySimple :=
  fun h ↦ blockedRay_not_isClosed_causalLE h.isClosed_causalLE

/-- The blocked ray is not globally hyperbolic, although its diamonds are compact: compact
emeralds would close `J`. -/
theorem blockedRay_not_isGloballyHyperbolic : ¬ blockedRay.IsGloballyHyperbolic :=
  fun h ↦ blockedRay_not_isClosed_causalLE h.isClosed_causalLE

/-- **The chronological hypotheses of O'Neill's Lemma 14.22 are forced**
(`isClosed_causalLE_of_isCompact_diamond`): the blocked ray is strongly causal with compact
diamonds, and `J` is not closed. -/
theorem not_forall_isCompact_diamond_isClosed_causalLE :
    ¬ ∀ C : ConeStructure 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ), C.IsStronglyCausalOn univ →
      (∀ p q, IsCompact (C.diamond p q)) →
        IsClosed {x : (ℝ × ℝ) × (ℝ × ℝ) | C.CausalLE x.1 x.2} :=
  fun h ↦ blockedRay_not_isClosed_causalLE
    (h blockedRay blockedRay_isStronglyCausalOn blockedRay_isCompact_diamond)

/-- **The chronological hypotheses of `isGloballyHyperbolic_iff_compactIccSpace` are forced**
(Minguzzi, Proposition 2.21): the blocked ray is causal with compact diamonds, and not globally
hyperbolic. -/
theorem not_forall_compactIccSpace_isGloballyHyperbolic :
    ¬ ∀ C : ConeStructure 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ), C.IsCausal →
      CompactIccSpace C.CausalOrder → C.IsGloballyHyperbolic :=
  fun h ↦ blockedRay_not_isGloballyHyperbolic
    (h blockedRay blockedRay_isCausal blockedRay_compactIccSpace)

/-! ### Rotation -/

/-- The open ray of `i z` at `z ≠ 0`, empty at `0`. -/
def rotationCone (z : ℂ) : ConvexCone ℝ ℂ where
  carrier := {w | z ≠ 0 ∧ ∃ a : ℝ, 0 < a ∧ w = a • (Complex.I * z)}
  smul_mem' c hc w := by
    rintro ⟨hz, a, ha, rfl⟩
    exact ⟨hz, c * a, mul_pos hc ha, smul_smul c a _⟩
  add_mem' w hw w' hw' := by
    obtain ⟨hz, a, ha, rfl⟩ := hw
    obtain ⟨-, b, hb, rfl⟩ := hw'
    exact ⟨hz, a + b, add_pos ha hb, (add_smul a b _).symm⟩

theorem mem_rotationCone {z w : ℂ} :
    w ∈ rotationCone z ↔ z ≠ 0 ∧ ∃ a : ℝ, 0 < a ∧ w = a • (Complex.I * z) :=
  Iff.rfl

/-- Rotation about the origin of `ℂ`. -/
def rotation : ConeStructure 𝓘(ℝ, ℂ) ℂ where
  cone := rotationCone
  blunt z := by
    rintro ⟨hz, a, ha, h⟩
    have h' : (a : ℂ) * (Complex.I * z) = 0 := by
      rw [← Complex.real_smul]
      exact h.symm
    simp [ha.ne', Complex.I_ne_zero, hz] at h'

/-- `i z` is orthogonal to `z`. -/
theorem inner_I_mul_self (z : ℂ) : inner ℝ z (Complex.I * z) = 0 := by
  rw [Complex.inner]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.mul_im, Complex.conj_re,
    Complex.conj_im]
  ring

/-- `|z|²` does not decrease along a cone structure of `ℂ` whose cones are orthogonal to `z`. -/
theorem norm_sq_le_of_causalLE {C : ConeStructure 𝓘(ℝ, ℂ) ℂ}
    (hC : ∀ z, ∀ v ∈ C.cone z, inner ℝ z v = 0) {p q : ℂ} (h : C.CausalLE p q) :
    ‖p‖ ^ 2 ≤ ‖q‖ ^ 2 := by
  have hzero : ∀ z w : ℂ, inner ℝ z w = 0 → (2 • innerSL ℝ z) w = 0 :=
    fun z w hw ↦ by simp [hw]
  have key := h.le_of_mvfderiv_nonneg (contDiff_norm_sq ℝ).contMDiff (ContinuousLinearMap.id ℝ ℝ)
    fun z v hv ↦ le_of_eq ((hzero z v (hC z v hv)).symm.trans
      ((mvfderiv_apply_of_hasFDerivAt (hasStrictFDerivAt_norm_sq z).hasFDerivAt v).symm.trans
        (ContinuousLinearMap.id_apply _).symm))
  simp only [ContinuousLinearMap.id_apply] at key
  exact key

theorem inner_eq_zero_of_mem_rotation_cone {z : ℂ} {v : ℂ} (hv : v ∈ rotationCone z) :
    inner ℝ z v = 0 := by
  obtain ⟨-, a, -, ha⟩ := hv
  rw [ha, real_inner_smul_right, inner_I_mul_self, mul_zero]

/-- Along the rotation `|z|` is constant: `p ≤ q` gives `|p| = |q|`. -/
theorem norm_eq_of_causalLE {p q : ℂ} (h : rotation.CausalLE p q) : ‖p‖ = ‖q‖ := by
  have h₁ := norm_sq_le_of_causalLE (fun z v hv ↦ inner_eq_zero_of_mem_rotation_cone hv) h
  have hneg : ∀ z w : ℂ, inner ℝ z (-w) = 0 → inner ℝ z w = 0 :=
    fun z w hw ↦ by rwa [inner_neg_right, neg_eq_zero] at hw
  have h₂ := norm_sq_le_of_causalLE (C := rotation.reverse) (fun z v hv ↦
    hneg z v (inner_eq_zero_of_mem_rotation_cone (rotation.mem_reverse_cone.1 hv)))
    (rotation.reverse_causalLE_iff.2 h)
  exact (pow_left_inj₀ (norm_nonneg p) (norm_nonneg q) two_ne_zero).1 (le_antisymm h₁ h₂)

/-- The arc of the circle through `p`, turning by `β > 0`, is a causal curve. -/
theorem rotation_causalPrec_arc {p : ℂ} (hp : p ≠ 0) {β : ℝ} (hβ : 0 < β) :
    rotation.CausalPrec p (p * Complex.exp (β * Complex.I)) := by
  have hd : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ ↦ p * Complex.exp (θ * Complex.I))
      (Complex.I * (p * Complex.exp (θ * Complex.I))) θ := fun θ ↦
    ((((hasDerivAt_id' θ).ofReal_comp.mul_const Complex.I).cexp).const_mul p).congr_deriv
      (by rw [Complex.ofReal_one, one_mul]; ring)
  have hdiff : Differentiable ℝ fun θ : ℝ ↦ p * Complex.exp (θ * Complex.I) :=
    fun θ ↦ (hd θ).differentiableAt
  have hderiv : deriv (fun θ : ℝ ↦ p * Complex.exp (θ * Complex.I)) =
      fun θ : ℝ ↦ Complex.I * (p * Complex.exp (θ * Complex.I)) :=
    funext fun θ ↦ (hd θ).deriv
  have hs : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ ↦ p * Complex.exp (θ * Complex.I) := by
    refine (contDiff_one_iff_deriv.2 ⟨hdiff, ?_⟩).contMDiff
    rw [hderiv]
    exact continuous_const.mul hdiff.continuous
  have h := rotation.causalPrec_of_contMDiff hβ hs fun θ _ ↦ by
    have hm : Complex.I * (p * Complex.exp (θ * Complex.I)) ∈
        rotationCone (p * Complex.exp (θ * Complex.I)) :=
      mem_rotationCone.2 ⟨mul_ne_zero hp (Complex.exp_ne_zero _), 1, one_pos, (one_smul ℝ _).symm⟩
    rw [velocity_model_space, (hd θ).deriv]
    exact hm
  simpa using h

/-- The causal relation of the rotation: `|p| = |q|`. -/
theorem rotation_causalLE_iff {p q : ℂ} : rotation.CausalLE p q ↔ ‖p‖ = ‖q‖ := by
  refine ⟨norm_eq_of_causalLE, fun h ↦ ?_⟩
  rcases eq_or_ne p 0 with rfl | hp
  · rw [norm_zero, eq_comm, norm_eq_zero] at h
    subst h
    exact rotation.causalLE_refl 0
  have hq : ‖q / p‖ = 1 := by rw [norm_div, ← h, div_self (norm_ne_zero_iff.2 hp)]
  have harg : Complex.exp (Complex.arg (q / p) * Complex.I) = q / p := by
    have h' := Complex.norm_mul_exp_arg_mul_I (q / p)
    rwa [hq, Complex.ofReal_one, one_mul] at h'
  have h2 : ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I := by
    push_cast
    ring
  have hexp : Complex.exp (((Complex.arg (q / p) + 2 * Real.pi : ℝ) : ℂ) * Complex.I) = q / p := by
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, harg, h2, Complex.exp_two_pi_mul_I, mul_one]
  have h' := rotation_causalPrec_arc hp (β := Complex.arg (q / p) + 2 * Real.pi)
    (by linarith [Complex.neg_pi_lt_arg (q / p), Real.pi_pos])
  rw [hexp, mul_div_cancel₀ q hp] at h'
  exact h'.causalLE

/-- The rotation has a closed causal curve, the unit circle. -/
theorem rotation_not_isCausal : ¬ rotation.IsCausal := fun h ↦ by
  have h' := rotation_causalPrec_arc one_ne_zero (β := 2 * Real.pi) (by positivity)
  have h2 : ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I := by
    push_cast
    ring
  rw [one_mul, h2, Complex.exp_two_pi_mul_I] at h'
  exact h 1 h'

/-- The rays of `ℂ` have empty interior, so no vector is timelike for the rotation. -/
theorem interior_rotationCone (z : ℂ) : interior (rotationCone z : Set ℂ) = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun v hv ↦ ?_
  obtain ⟨hz, a, -, rfl⟩ := interior_subset hv
  have h1 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) • z) atTop (𝓝 ((0 : ℝ) • z)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.smul_const z
  have ht : Tendsto (fun n : ℕ ↦ a • (Complex.I * z) + (1 / ((n : ℝ) + 1)) • z) atTop
      (𝓝 (a • (Complex.I * z))) := by
    simpa using (tendsto_const_nhds (x := a • (Complex.I * z))).add h1
  obtain ⟨n, -, b, -, hb⟩ := (ht.eventually (mem_interior_iff_mem_nhds.1 hv)).exists
  have h' : ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * z = ((b - a : ℝ) : ℂ) * Complex.I * z := by
    simp only [Complex.real_smul] at hb
    push_cast at hb ⊢
    linear_combination hb
  have h'' : 1 / ((n : ℝ) + 1) = (b - a) * 0 - 0 * 1 := by
    have h3 := congrArg Complex.re (mul_right_cancel₀ hz h')
    rwa [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im] at h3
  have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

/-- No point of the rotation is chronologically related to another. -/
theorem rotation_not_chronoLT (p q : ℂ) : ¬ rotation.ChronoLT p q := fun h ↦ by
  obtain ⟨v, hv⟩ := h.nonempty_timelike_cone_right
  have := rotation.timelike_cone_subset_interior q hv
  have h0 : interior (rotation.cone q : Set (TangentSpace 𝓘(ℝ, ℂ) q)) = ∅ :=
    interior_rotationCone q
  rw [h0] at this
  exact this

theorem rotation_isChronological : rotation.IsChronological :=
  fun p ↦ rotation_not_chronoLT p p

/-- **Chronological ⊋ causal.** -/
theorem isChronological_not_isCausal : rotation.IsChronological ∧ ¬ rotation.IsCausal :=
  ⟨rotation_isChronological, rotation_not_isCausal⟩

theorem rotation_isClosed_causalLE : IsClosed {x : ℂ × ℂ | rotation.CausalLE x.1 x.2} := by
  have h : {x : ℂ × ℂ | rotation.CausalLE x.1 x.2} = {x | ‖x.1‖ = ‖x.2‖} := by
    ext x
    exact rotation_causalLE_iff
  rw [h]
  exact isClosed_eq (by fun_prop) (by fun_prop)

/-- The diamonds of the rotation are circles, or empty. -/
theorem rotation_isCompact_diamond (p q : ℂ) : IsCompact (rotation.diamond p q) := by
  have hsub : rotation.diamond p q ⊆ Metric.sphere 0 ‖p‖ := fun x hx ↦ by
    rw [mem_sphere_zero_iff_norm]
    exact (rotation_causalLE_iff.1 (rotation.mem_diamond.1 hx).1).symm
  have heq : rotation.diamond p q = {x | ‖p‖ = ‖x‖} ∩ {x | ‖x‖ = ‖q‖} := by
    ext x
    rw [rotation.mem_diamond, rotation_causalLE_iff, rotation_causalLE_iff]
    rfl
  have hcl : IsClosed (rotation.diamond p q) := by
    rw [heq]
    exact (isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop))
  exact (isCompact_sphere 0 ‖p‖).of_isClosed_subset hcl hsub

/-- The emeralds of the rotation are compact: `J` is closed, and an emerald lies in the disc
bounding `K₁`. -/
theorem rotation_isCompact_causalFuture_inter_causalPast {K₁ K₂ : Set ℂ} (h₁ : IsCompact K₁)
    (h₂ : IsCompact K₂) : IsCompact (rotation.causalFuture K₁ ∩ rotation.causalPast K₂) := by
  obtain ⟨R, hR⟩ := h₁.isBounded.subset_closedBall 0
  refine Metric.isCompact_of_isClosed_isBounded
    ((rotation.isClosed_causalFuture_of_isClosed rotation_isClosed_causalLE h₁).inter
      (rotation.isClosed_causalPast_of_isClosed rotation_isClosed_causalLE h₂))
    ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R)).subset fun z hz ↦ ?_)
  obtain ⟨a, ha, haz⟩ := rotation.mem_causalFuture.1 hz.1
  rw [mem_closedBall_zero_iff, ← norm_eq_of_causalLE haz]
  exact mem_closedBall_zero_iff.1 (hR ha)

/-- **Causality is forced in global hyperbolicity**: the rotation has compact emeralds and is not
causal. -/
theorem rotation_not_isGloballyHyperbolic : ¬ rotation.IsGloballyHyperbolic :=
  fun h ↦ rotation_not_isCausal h.isCausal

/-- **Causality is forced in causal simplicity**: the rotation has `J` closed and is not causal. -/
theorem rotation_not_isCausallySimple : ¬ rotation.IsCausallySimple :=
  fun h ↦ rotation_not_isCausal h.isCausal

/-! ### A causally simple strip -/

/-- At `(t, x)`, the cone `|v.2| ≤ (1 + x²) v.1`, `v.1 > 0`: through `θ = arctan x`, Minkowski's
cone on the strip `|θ| < π / 2`. -/
def stripCone (x : ℝ) : ConvexCone ℝ (ℝ × ℝ) where
  carrier := {v | |v.2| ≤ (1 + x ^ 2) * v.1 ∧ 0 < v.1}
  smul_mem' c hc v hv := by
    refine ⟨?_, by simpa using mul_pos hc hv.2⟩
    simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul, abs_mul, abs_of_pos hc]
    calc c * |v.2| ≤ c * ((1 + x ^ 2) * v.1) := mul_le_mul_of_nonneg_left hv.1 hc.le
      _ = (1 + x ^ 2) * (c * v.1) := by ring
  add_mem' v hv w hw := by
    refine ⟨?_, by simpa using add_pos hv.2 hw.2⟩
    simp only [Prod.snd_add, Prod.fst_add]
    calc |v.2 + w.2| ≤ |v.2| + |w.2| := abs_add_le _ _
      _ ≤ (1 + x ^ 2) * v.1 + (1 + x ^ 2) * w.1 := add_le_add hv.1 hw.1
      _ = (1 + x ^ 2) * (v.1 + w.1) := by ring

/-- The strip, on the plane. -/
def strip : ConeStructure 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) where
  cone y := stripCone y.2
  blunt _ h := lt_irrefl (0 : ℝ) h.2

/-- `t + s arctan x`, `|s| ≤ 1`, does not decrease along the strip's causal curves. -/
theorem strip_le_of_causalLE {s : ℝ} (hs : |s| ≤ 1) {p q : ℝ × ℝ} (h : strip.CausalLE p q) :
    p.1 + s * Real.arctan p.2 ≤ q.1 + s * Real.arctan q.2 := by
  have hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) 1 fun y : ℝ × ℝ ↦ y.1 + s * Real.arctan y.2 :=
    (contDiff_fst.add (contDiff_const.mul (Real.contDiff_arctan.comp contDiff_snd))).contMDiff
  have key := h.le_of_mvfderiv_nonneg hf (ContinuousLinearMap.id ℝ ℝ) fun y v hv ↦ by
    have hd : HasFDerivAt (fun y : ℝ × ℝ ↦ y.1 + s * Real.arctan y.2)
        (ContinuousLinearMap.fst ℝ ℝ ℝ +
          (s * (1 / (1 + y.2 ^ 2))) • ContinuousLinearMap.snd ℝ ℝ ℝ) y :=
      hasFDerivAt_fst.add
        (((Real.hasDerivAt_arctan y.2).const_mul s).comp_hasFDerivAt y hasFDerivAt_snd)
    have hpos : 0 < 1 + y.2 ^ 2 := by positivity
    have hne : 1 + y.2 ^ 2 ≠ 0 := hpos.ne'
    have hw : ∀ w : ℝ × ℝ, |w.2| ≤ (1 + y.2 ^ 2) * w.1 → 0 ≤ (ContinuousLinearMap.fst ℝ ℝ ℝ +
        (s * (1 / (1 + y.2 ^ 2))) • ContinuousLinearMap.snd ℝ ℝ ℝ) w := fun w hw1 ↦ by
      have hb : |s * (1 / (1 + y.2 ^ 2)) * w.2| ≤ w.1 := by
        rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.2 hpos)]
        calc |s| * (1 / (1 + y.2 ^ 2)) * |w.2|
            ≤ 1 * (1 / (1 + y.2 ^ 2)) * ((1 + y.2 ^ 2) * w.1) := by gcongr
          _ = w.1 := by field_simp
      simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
        Pi.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
      linarith [neg_abs_le (s * (1 / (1 + y.2 ^ 2)) * w.2)]
    exact (hw v hv.1).trans_eq ((mvfderiv_apply_of_hasFDerivAt hd v).symm.trans
      (ContinuousLinearMap.id_apply _).symm)
  simpa using key

/-- The causal relation of the strip: `|arctan q.2 - arctan p.2| ≤ q.1 - p.1`. -/
theorem strip_causalLE_iff {p q : ℝ × ℝ} :
    strip.CausalLE p q ↔ |Real.arctan q.2 - Real.arctan p.2| ≤ q.1 - p.1 := by
  constructor
  · intro h
    have h₁ := strip_le_of_causalLE (s := 1) (by simp) h
    have h₂ := strip_le_of_causalLE (s := -1) (by simp) h
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  intro h
  rcases (abs_nonneg _).trans h |>.eq_or_lt with ht | ht
  · have hθ : Real.arctan q.2 = Real.arctan p.2 := by
      have := abs_nonpos_iff.1 (by linarith : |Real.arctan q.2 - Real.arctan p.2| ≤ 0)
      linarith
    have hpq : p = q := Prod.ext (by linarith) (Real.arctan_injective hθ).symm
    rw [hpq]
    exact strip.causalLE_refl q
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, Real.arctan p.2 + (Real.arctan q.2 - Real.arctan p.2) * u ∈
      Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    intro u hu
    obtain ⟨hu0, hu1⟩ := hu
    have k1 := mul_nonneg (sub_nonneg.2 hu1)
      (sub_nonneg.2 (min_le_left (Real.arctan p.2) (Real.arctan q.2)))
    have k2 := mul_nonneg hu0 (sub_nonneg.2 (min_le_right (Real.arctan p.2) (Real.arctan q.2)))
    have k3 := mul_nonneg (sub_nonneg.2 hu1)
      (sub_nonneg.2 (le_max_left (Real.arctan p.2) (Real.arctan q.2)))
    have k4 := mul_nonneg hu0 (sub_nonneg.2 (le_max_right (Real.arctan p.2) (Real.arctan q.2)))
    have k5 := lt_min (Real.neg_pi_div_two_lt_arctan p.2) (Real.neg_pi_div_two_lt_arctan q.2)
    have k6 := max_lt (Real.arctan_lt_pi_div_two p.2) (Real.arctan_lt_pi_div_two q.2)
    constructor <;> nlinarith
  have hcos : ∀ u ∈ Icc (0 : ℝ) 1,
      Real.cos (Real.arctan p.2 + (Real.arctan q.2 - Real.arctan p.2) * u) ≠ 0 :=
    fun u hu ↦ (Real.cos_pos_of_mem_Ioo (hmem u hu)).ne'
  have hd : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt (fun u : ℝ ↦ (p.1 + (q.1 - p.1) * u,
      Real.tan (Real.arctan p.2 + (Real.arctan q.2 - Real.arctan p.2) * u)))
      ((q.1 - p.1) * 1, 1 / Real.cos (Real.arctan p.2 +
        (Real.arctan q.2 - Real.arctan p.2) * u) ^ 2 * ((Real.arctan q.2 - Real.arctan p.2) * 1))
      u := fun u hu ↦ by
    have h1 := ((hasDerivAt_id' u).const_mul (q.1 - p.1)).const_add p.1
    have h2 := (Real.hasDerivAt_tan (hcos u hu)).comp u
      (((hasDerivAt_id' u).const_mul (Real.arctan q.2 - Real.arctan p.2)).const_add
        (Real.arctan p.2))
    exact h1.prodMk h2
  have hs : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) 1 (fun u : ℝ ↦ (p.1 + (q.1 - p.1) * u,
      Real.tan (Real.arctan p.2 + (Real.arctan q.2 - Real.arctan p.2) * u))) (Icc 0 1) := by
    refine ContDiffOn.contMDiffOn fun u hu ↦ ?_
    exact ((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).prodMk
      ((Real.contDiffAt_tan.2 (hcos u hu)).comp u
        (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)))).contDiffWithinAt
  have hc := strip.causalPrec_of_contMDiffOn zero_lt_one hs fun u hu ↦ by
    have hinv : 1 / Real.cos (Real.arctan p.2 + (Real.arctan q.2 - Real.arctan p.2) * u) ^ 2 =
        1 + Real.tan (Real.arctan p.2 + (Real.arctan q.2 - Real.arctan p.2) * u) ^ 2 := by
      rw [← Real.inv_one_add_tan_sq (hcos u hu), one_div, inv_inv]
    have hpos : (0 : ℝ) <
        1 + Real.tan (Real.arctan p.2 + (Real.arctan q.2 - Real.arctan p.2) * u) ^ 2 := by
      positivity
    have key₁ : |1 / Real.cos (Real.arctan p.2 + (Real.arctan q.2 - Real.arctan p.2) * u) ^ 2 *
        ((Real.arctan q.2 - Real.arctan p.2) * 1)| ≤
        (1 + Real.tan (Real.arctan p.2 + (Real.arctan q.2 - Real.arctan p.2) * u) ^ 2) *
          ((q.1 - p.1) * 1) := by
      rw [hinv, mul_one, mul_one, abs_mul, abs_of_pos hpos]
      exact mul_le_mul_of_nonneg_left h hpos.le
    have key₂ : (0 : ℝ) < (q.1 - p.1) * 1 := by linarith
    have hmem : ((q.1 - p.1) * 1, 1 / Real.cos (Real.arctan p.2 +
        (Real.arctan q.2 - Real.arctan p.2) * u) ^ 2 * ((Real.arctan q.2 - Real.arctan p.2) * 1)) ∈
        stripCone (Real.tan (Real.arctan p.2 + (Real.arctan q.2 - Real.arctan p.2) * u)) :=
      ⟨key₁, key₂⟩
    rw [velocityWithin_model_space, ((hd u hu).hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc zero_lt_one u hu)]
    exact hmem
  simpa [Real.tan_arctan] using hc.causalLE

theorem strip_isCausal : strip.IsCausal := by
  refine strip.isCausal_iff_antisymm.2 fun p q hpq hqp ↦ ?_
  rw [strip_causalLE_iff] at hpq hqp
  rw [abs_sub_comm] at hqp
  have ht : q.1 = p.1 := by linarith [abs_nonneg (Real.arctan q.2 - Real.arctan p.2)]
  have hθ : Real.arctan q.2 = Real.arctan p.2 := by
    have := abs_nonpos_iff.1 (by linarith : |Real.arctan q.2 - Real.arctan p.2| ≤ 0)
    linarith
  exact Prod.ext ht.symm (Real.arctan_injective hθ).symm

theorem strip_isClosed_causalLE : IsClosed {x : (ℝ × ℝ) × (ℝ × ℝ) | strip.CausalLE x.1 x.2} := by
  have h : {x : (ℝ × ℝ) × (ℝ × ℝ) | strip.CausalLE x.1 x.2} =
      {x | |Real.arctan x.2.2 - Real.arctan x.1.2| ≤ x.2.1 - x.1.1} := by
    ext x
    exact strip_causalLE_iff
  rw [h]
  exact isClosed_le (((Real.continuous_arctan.comp (continuous_snd.comp continuous_snd)).sub
    (Real.continuous_arctan.comp (continuous_snd.comp continuous_fst))).abs)
    ((continuous_fst.comp continuous_snd).sub (continuous_fst.comp continuous_fst))

theorem strip_isCausallySimple : strip.IsCausallySimple :=
  strip.isCausallySimple_iff.2 ⟨strip_isCausal, strip_isClosed_causalLE⟩

/-- The diamond of `(0, 0)` and `(4, 0)` contains the whole line `t = 2`. -/
theorem strip_not_isCompact_diamond : ¬ IsCompact (strip.diamond (0, 0) (4, 0)) := fun hK ↦ by
  obtain ⟨b, hb⟩ := (hK.image continuous_snd).bddAbove
  have hpi : Real.pi / 2 ≤ 2 := by linarith [Real.pi_le_four]
  have h1 := Real.neg_pi_div_two_lt_arctan (b + 1)
  have h2 := Real.arctan_lt_pi_div_two (b + 1)
  have hx : ((2 : ℝ), b + 1) ∈ strip.diamond (0, 0) (4, 0) := by
    refine strip.mem_diamond.2 ⟨strip_causalLE_iff.2 ?_, strip_causalLE_iff.2 ?_⟩
    · rw [Real.arctan_zero, sub_zero, abs_le]
      constructor <;> linarith
    · rw [Real.arctan_zero, zero_sub, abs_neg, abs_le]
      constructor <;> linarith
  linarith [hb (mem_image_of_mem Prod.snd hx)]

/-- **Causally simple ⊋ globally hyperbolic.** -/
theorem isCausallySimple_not_isGloballyHyperbolic :
    strip.IsCausallySimple ∧ ¬ strip.IsGloballyHyperbolic :=
  ⟨strip_isCausallySimple, fun h ↦ strip_not_isCompact_diamond (h.isCompact_diamond _ _)⟩

/-! ### Minkowski space -/

/-- The causal relation of two-dimensional Minkowski space. -/
theorem minkowski_causalLE_iff {p q : ℝ × ℝ} :
    minkowski.CausalLE p q ↔ |q.2 - p.2| ≤ q.1 - p.1 := by
  constructor
  · intro h
    rcases minkowski.causalLE_iff.1 h with rfl | h
    · simp
    have hcl : closure (minkowskiCone : Set (ℝ × ℝ)) ⊆ {v | |v.2| ≤ v.1} :=
      closure_minimal (fun _ hv ↦ hv.1)
        (isClosed_le (continuous_abs.comp continuous_snd) continuous_fst)
    have h' : |(q - p).2| ≤ (q - p).1 := hcl (const_sub_mem_closure_of_causalPrec _ h)
    rwa [Prod.snd_sub, Prod.fst_sub] at h'
  · intro h
    rcases ((abs_nonneg _).trans h).eq_or_lt with ht | ht
    · have hx : q.2 - p.2 = 0 := abs_nonpos_iff.1 (by linarith)
      obtain rfl : p = q := Prod.ext (by linarith) (by linarith)
      exact minkowski.causalLE_refl p
    · have hm : q - p ∈ minkowskiCone :=
        ⟨by rw [Prod.snd_sub, Prod.fst_sub]; exact h, by rw [Prod.fst_sub]; linarith⟩
      exact (const_causalPrec minkowskiCone_blunt hm).causalLE

theorem minkowski_isCausal : minkowski.IsCausal := by
  refine minkowski.isCausal_iff_antisymm.2 fun p q hpq hqp ↦ ?_
  rw [minkowski_causalLE_iff] at hpq hqp
  rw [abs_sub_comm] at hqp
  have ht : q.1 = p.1 := by linarith [abs_nonneg (q.2 - p.2)]
  have hx : q.2 - p.2 = 0 := abs_nonpos_iff.1 (by linarith)
  exact Prod.ext ht.symm (by linarith)

theorem minkowski_isClosed_causalLE :
    IsClosed {x : (ℝ × ℝ) × (ℝ × ℝ) | minkowski.CausalLE x.1 x.2} := by
  have h : {x : (ℝ × ℝ) × (ℝ × ℝ) | minkowski.CausalLE x.1 x.2} =
      {x | |x.2.2 - x.1.2| ≤ x.2.1 - x.1.1} := by
    ext x
    exact minkowski_causalLE_iff
  rw [h]
  exact isClosed_le (by fun_prop) (by fun_prop)

theorem minkowski_isCausallySimple : minkowski.IsCausallySimple :=
  minkowski.isCausallySimple_iff.2 ⟨minkowski_isCausal, minkowski_isClosed_causalLE⟩

/-- The diamonds of Minkowski space are closed and lie in boxes. -/
theorem minkowski_isCompact_diamond (p q : ℝ × ℝ) : IsCompact (minkowski.diamond p q) := by
  have hsub : minkowski.diamond p q ⊆ Icc p.1 q.1 ×ˢ Icc (p.2 - (q.1 - p.1)) (p.2 + (q.1 - p.1)) :=
    fun x hx ↦ by
      obtain ⟨h1, h2⟩ := minkowski.mem_diamond.1 hx
      rw [minkowski_causalLE_iff] at h1 h2
      have := abs_le.1 h1
      exact ⟨⟨by linarith [abs_nonneg (x.2 - p.2)], by linarith [abs_nonneg (q.2 - x.2)]⟩,
        by linarith [abs_nonneg (q.2 - x.2)], by linarith [abs_nonneg (q.2 - x.2)]⟩
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    ((minkowski_isCausallySimple.isClosed_causalFuture isCompact_singleton).inter
      (minkowski_isCausallySimple.isClosed_causalPast isCompact_singleton)) hsub

/-- **Minkowski space is globally hyperbolic**: it is proper, causal, with compact diamonds. -/
theorem minkowski_isGloballyHyperbolic : minkowski.IsGloballyHyperbolic :=
  (minkowski_isContinuous.toIsProper.isGloballyHyperbolic_iff_compactIccSpace).2
    ⟨minkowski_isCausal, minkowski.compactIccSpace_iff.2 minkowski_isCompact_diamond⟩

theorem minkowski_isCausallyContinuous : minkowski.IsCausallyContinuous :=
  minkowski_isGloballyHyperbolic.isCausallyContinuous

theorem minkowski_injective_chronoFuture :
    Function.Injective fun p ↦ minkowski.chronoFuture {p} :=
  minkowski_isCausallySimple.injective_chronoFuture_iff.2 fun p hp _ _ ↦ ((closure_nonempty_iff.1
    ⟨p, minkowski_isContinuous.toIsProper.mem_closure_chronoFuture p⟩).ne_empty hp).elim

theorem minkowski_injective_chronoPast : Function.Injective fun p ↦ minkowski.chronoPast {p} :=
  minkowski_isCausallySimple.injective_chronoPast_iff.2 fun p hp _ _ ↦ ((closure_nonempty_iff.1
    ⟨p, minkowski_isContinuous.toIsProper.mem_closure_chronoPast p⟩).ne_empty hp).elim

/-! ### A bubbling triangle -/

/-- A causal curve along a segment whose direction lies in the cones at its interior points. -/
theorem causalPrec_of_forall_Ioo {C : ConeStructure 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)} {p q : ℝ × ℝ}
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, q - p ∈ C.cone (p + t • (q - p))) : C.CausalPrec p q := by
  have hL : LipschitzWith ‖q - p‖₊ fun t : ℝ ↦ p + t • (q - p) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
        Real.norm_eq_abs, coe_nnNorm, mul_comm]
  have hae : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), t ∈ Ioo (0 : ℝ) 1 := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  refine ⟨fun t ↦ p + t • (q - p), C.isCausalCurveOn_iff.2 ⟨ordConnected_Icc,
    isLocallyLipschitzCurveOn_iff_locallyLipschitzOn.2 hL.locallyLipschitz.locallyLipschitzOn,
    hae.mono fun t ht ↦ ⟨(hasDerivAt_add_smul_sub p q t).differentiableAt.mdifferentiableAt, ?_⟩⟩,
    by simp, by simp⟩
  rw [velocity_model_space, (hasDerivAt_add_smul_sub p q t).deriv]
  exact h t ht

/-- The cone spanned by Minkowski's and `(-1, 2)`. -/
def coneBC : ConvexCone ℝ (ℝ × ℝ) where
  carrier := {v | 0 ≤ v.1 + v.2 ∧ 0 ≤ 2 * v.1 + v.2 ∧ v ≠ 0}
  smul_mem' c hc v hv := by
    refine ⟨?_, ?_, smul_ne_zero hc.ne' hv.2.2⟩
    · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linarith [mul_nonneg hc.le hv.1]
    · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linarith [mul_nonneg hc.le hv.2.1]
  add_mem' v hv w hw := by
    refine ⟨?_, ?_, fun h0 ↦ hv.2.2 ?_⟩
    · simp only [Prod.fst_add, Prod.snd_add]
      linarith [hv.1, hw.1]
    · simp only [Prod.fst_add, Prod.snd_add]
      linarith [hv.2.1, hw.2.1]
    · have h1 := congrArg Prod.fst h0
      have h2 := congrArg Prod.snd h0
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at h1 h2
      refine Prod.ext_iff.2 ⟨?_, ?_⟩
      · rw [Prod.fst_zero]
        linarith [hv.1, hw.1, hv.2.1, hw.2.1]
      · rw [Prod.snd_zero]
        linarith [hv.1, hw.1, hv.2.1, hw.2.1]

/-- The cone spanned by Minkowski's and `(-1, -2)`. -/
def coneCA : ConvexCone ℝ (ℝ × ℝ) where
  carrier := {v | 0 ≤ v.1 - v.2 ∧ 0 ≤ 2 * v.1 - v.2 ∧ v ≠ 0}
  smul_mem' c hc v hv := by
    refine ⟨?_, ?_, smul_ne_zero hc.ne' hv.2.2⟩
    · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linarith [mul_nonneg hc.le hv.1]
    · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linarith [mul_nonneg hc.le hv.2.1]
  add_mem' v hv w hw := by
    refine ⟨?_, ?_, fun h0 ↦ hv.2.2 ?_⟩
    · simp only [Prod.fst_add, Prod.snd_add]
      linarith [hv.1, hw.1]
    · simp only [Prod.fst_add, Prod.snd_add]
      linarith [hv.2.1, hw.2.1]
    · have h1 := congrArg Prod.fst h0
      have h2 := congrArg Prod.snd h0
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at h1 h2
      refine Prod.ext_iff.2 ⟨?_, ?_⟩
      · rw [Prod.fst_zero]
        linarith [hv.1, hw.1, hv.2.1, hw.2.1]
      · rw [Prod.snd_zero]
        linarith [hv.1, hw.1, hv.2.1, hw.2.1]

theorem minkowskiCone_le_coneBC : minkowskiCone ≤ coneBC := fun v hv ↦
  ⟨by linarith [neg_abs_le v.2, hv.1], by linarith [neg_abs_le v.2, hv.1, hv.2],
    fun h ↦ (lt_irrefl (0 : ℝ)) (by simpa [h] using hv.2)⟩

theorem minkowskiCone_le_coneCA : minkowskiCone ≤ coneCA := fun v hv ↦
  ⟨by linarith [le_abs_self v.2, hv.1], by linarith [le_abs_self v.2, hv.1, hv.2],
    fun h ↦ (lt_irrefl (0 : ℝ)) (by simpa [h] using hv.2)⟩

/-- The open edge from `(1, 0)` to `(1 / 2, 1)`. -/
def edgeBC : Set (ℝ × ℝ) := {y | y.1 = 1 - y.2 / 2 ∧ 0 < y.2 ∧ y.2 < 1}

/-- The open edge from `(1 / 2, 1)` to `(0, 0)`. -/
def edgeCA : Set (ℝ × ℝ) := {y | y.1 = y.2 / 2 ∧ 0 < y.2 ∧ y.2 < 1}

open scoped Classical in
/-- Minkowski's cone, widened along two edges of the triangle `(0, 0)`, `(1, 0)`, `(1 / 2, 1)`. -/
def triangleCones (y : ℝ × ℝ) : ConvexCone ℝ (ℝ × ℝ) :=
  if y ∈ edgeBC then coneBC else if y ∈ edgeCA then coneCA else minkowskiCone

theorem triangleCones_blunt (y : ℝ × ℝ) : (triangleCones y).Blunt := by
  by_cases h₁ : y ∈ edgeBC
  · rw [triangleCones, ite_eq_left h₁]
    exact fun h ↦ h.2.2 rfl
  by_cases h₂ : y ∈ edgeCA
  · rw [triangleCones, ite_eq_right h₁, ite_eq_left h₂]
    exact fun h ↦ h.2.2 rfl
  · rw [triangleCones, ite_eq_right h₁, ite_eq_right h₂]
    exact minkowskiCone_blunt

/-- Minkowski's cone, widened along two edges of the triangle `(0, 0)`, `(1, 0)`, `(1 / 2, 1)` so
that the triangle is a closed causal curve. -/
def triangle : ConeStructure 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) where
  cone := triangleCones
  blunt := triangleCones_blunt

theorem triangle_cone_of_mem_edgeBC {y : ℝ × ℝ} (h : y ∈ edgeBC) : triangle.cone y = coneBC :=
  ite_eq_left h

theorem triangle_cone_of_mem_edgeCA {y : ℝ × ℝ} (h₁ : y ∉ edgeBC) (h₂ : y ∈ edgeCA) :
    triangle.cone y = coneCA :=
  (ite_eq_right h₁).trans (ite_eq_left h₂)

theorem triangle_cone_of_notMem {y : ℝ × ℝ} (h₁ : y ∉ edgeBC) (h₂ : y ∉ edgeCA) :
    triangle.cone y = minkowskiCone :=
  (ite_eq_right h₁).trans (ite_eq_right h₂)

theorem minkowski_le_triangle : minkowski ≤ triangle := fun y ↦ by
  by_cases h₁ : y ∈ edgeBC
  · rw [triangle_cone_of_mem_edgeBC h₁]
    exact minkowskiCone_le_coneBC
  by_cases h₂ : y ∈ edgeCA
  · rw [triangle_cone_of_mem_edgeCA h₁ h₂]
    exact minkowskiCone_le_coneCA
  · rw [triangle_cone_of_notMem h₁ h₂]
    exact le_rfl

/-- A line `x = a t + b` has empty interior in the plane. -/
theorem interior_line (a b : ℝ) : interior {y : ℝ × ℝ | y.1 = a * y.2 + b} = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun y hy ↦ ?_
  have ht : Tendsto (fun n : ℕ ↦ y + ((1 / ((n : ℝ) + 1)), 0)) atTop (𝓝 y) := by
    have h := (tendsto_const_nhds (x := y)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat.prodMk_nhds (tendsto_const_nhds (x := (0 : ℝ))))
    rwa [Prod.mk_zero_zero, add_zero] at h
  obtain ⟨n, hn⟩ := (ht.eventually (mem_interior_iff_mem_nhds.1 hy)).exists
  have h0 : y.1 = a * y.2 + b := interior_subset hy
  have h1 : y.1 + 1 / ((n : ℝ) + 1) = a * y.2 + b := by simpa using hn
  have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

/-- The interior of the closed Minkowski cone is the open one. -/
theorem lt_of_mem_interior {w : ℝ × ℝ} (hw : w ∈ interior {v : ℝ × ℝ | |v.2| ≤ v.1}) :
    |w.2| < w.1 := by
  have ht : Tendsto (fun n : ℕ ↦ w - ((1 / ((n : ℝ) + 1)), 0)) atTop (𝓝 w) := by
    have h := (tendsto_const_nhds (x := w)).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat.prodMk_nhds (tendsto_const_nhds (x := (0 : ℝ))))
    rwa [Prod.mk_zero_zero, sub_zero] at h
  obtain ⟨n, hn⟩ := (ht.eventually (mem_interior_iff_mem_nhds.1 hw)).exists
  have h1 : |w.2| ≤ w.1 - 1 / ((n : ℝ) + 1) := by simpa using hn
  have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

/-- The timelike vectors of the triangle are those of Minkowski space: the cones change only along
two lines. -/
theorem triangle_timelike_le : triangle.timelike ≤ minkowski.timelike := fun y v hv ↦ by
  have hsub : triangle.totalSet ⊆ tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ) ⁻¹'
      ((univ ×ˢ {v : ℝ × ℝ | |v.2| ≤ v.1}) ∪
        (({y : ℝ × ℝ | y.1 = (-1 / 2) * y.2 + 1} ∪ {y : ℝ × ℝ | y.1 = (1 / 2) * y.2 + 0}) ×ˢ
          univ)) := fun w hw ↦ by
    by_cases hL : w.1 ∈ {y : ℝ × ℝ | y.1 = (-1 / 2) * y.2 + 1} ∪
        {y : ℝ × ℝ | y.1 = (1 / 2) * y.2 + 0}
    · exact Or.inr ⟨hL, trivial⟩
    · refine Or.inl ⟨trivial, ?_⟩
      have hBC : w.1 ∉ edgeBC := fun h ↦ hL (Or.inl (by
        have e : w.1.1 = (-1 / 2) * w.1.2 + 1 := by rw [h.1]; ring
        exact e))
      have hCA : w.1 ∉ edgeCA := fun h ↦ hL (Or.inr (by
        have e : w.1.1 = (1 / 2) * w.1.2 + 0 := by rw [h.1]; ring
        exact e))
      have hw' := triangle.mem_totalSet.1 hw
      rw [triangle_cone_of_notMem hBC hCA] at hw'
      exact hw'.1
  have hLi : interior ({y : ℝ × ℝ | y.1 = (-1 / 2) * y.2 + 1} ∪
      {y : ℝ × ℝ | y.1 = (1 / 2) * y.2 + 0}) = ∅ := by
    rw [interior_union_isClosed_of_interior_empty (isClosed_eq (by fun_prop) (by fun_prop))
      (interior_line _ _), interior_line]
  have hint : interior ((univ ×ˢ {v : ℝ × ℝ | |v.2| ≤ v.1}) ∪
      (({y : ℝ × ℝ | y.1 = (-1 / 2) * y.2 + 1} ∪ {y : ℝ × ℝ | y.1 = (1 / 2) * y.2 + 0}) ×ˢ
        univ)) = univ ×ˢ interior {v : ℝ × ℝ | |v.2| ≤ v.1} := by
    rw [interior_union_isClosed_of_interior_empty
      (isClosed_univ.prod (isClosed_le (by fun_prop) (by fun_prop)))
      (by rw [interior_prod_eq, hLi, empty_prod]), interior_prod_eq, interior_univ]
  have hmem := (Homeomorph.preimage_interior _ _).ge
    (interior_mono hsub (triangle.mem_timelike_cone.1 hv))
  rw [mem_preimage, hint] at hmem
  have h := mem_interior_minkowskiCone (lt_of_mem_interior hmem.2)
  rw [← coe_const_timelike_cone minkowskiCone_blunt y] at h
  exact h

/-- The chronological relation of the triangle is Minkowski's. -/
theorem triangle_chronoLT_iff {p q : ℝ × ℝ} : triangle.ChronoLT p q ↔ minkowski.ChronoLT p q :=
  ⟨fun h ↦ h.imp fun _ hγ ↦ ⟨IsPiecewiseConeCurveOn.mono_set hγ.1 fun x ↦
      SetLike.coe_subset_coe.2 (triangle_timelike_le x), hγ.2⟩,
    fun h ↦ h.mono_cone minkowski_le_triangle⟩

theorem triangle_chronoFuture (p : ℝ × ℝ) :
    triangle.chronoFuture {p} = minkowski.chronoFuture {p} := by
  ext q
  rw [triangle.mem_chronoFuture_singleton, minkowski.mem_chronoFuture_singleton,
    triangle_chronoLT_iff]

theorem triangle_chronoPast (q : ℝ × ℝ) : triangle.chronoPast {q} = minkowski.chronoPast {q} := by
  ext p
  rw [triangle.mem_chronoPast_singleton, minkowski.mem_chronoPast_singleton,
    triangle_chronoLT_iff]

/-- The chronological futures of the triangle separate points: they are Minkowski's. -/
theorem triangle_injective_chronoFuture : Function.Injective fun p ↦ triangle.chronoFuture {p} :=
  fun p q h ↦ minkowski_injective_chronoFuture
    ((triangle_chronoFuture p).symm.trans (h.trans (triangle_chronoFuture q)))

/-- The chronological pasts of the triangle separate points: they are Minkowski's. -/
theorem triangle_injective_chronoPast : Function.Injective fun p ↦ triangle.chronoPast {p} :=
  fun p q h ↦ minkowski_injective_chronoPast
    ((triangle_chronoPast p).symm.trans (h.trans (triangle_chronoPast q)))

theorem triangle_isChronological : triangle.IsChronological :=
  fun p h ↦ minkowski_isCausal.isChronological p (triangle_chronoLT_iff.1 h)

/-- The triangle `(0, 0) → (1, 0) → (1 / 2, 1) → (0, 0)` is a closed causal curve. -/
theorem triangle_not_isCausal : ¬ triangle.IsCausal := fun h ↦ by
  have hAB : triangle.CausalPrec (0, 0) (1, 0) :=
    minkowski_chronoLT.causalPrec.mono_cone minkowski_le_triangle
  have hBC : triangle.CausalPrec (1, 0) (1 / 2, 1) := causalPrec_of_forall_Ioo fun t ht ↦ by
    have e : ((1, 0) : ℝ × ℝ) + t • (((1 / 2, 1) : ℝ × ℝ) - (1, 0)) = (1 - t / 2, t) := by
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
        Prod.snd_sub, smul_eq_mul] <;> ring
    have hm : ((1 - t / 2, t) : ℝ × ℝ) ∈ edgeBC := ⟨rfl, ht.1, ht.2⟩
    have hv : ((1 / 2, 1) : ℝ × ℝ) - (1, 0) ∈ coneBC :=
      ⟨by norm_num, by norm_num, by norm_num [Prod.ext_iff]⟩
    rw [e, triangle_cone_of_mem_edgeBC hm]
    exact hv
  have hCA : triangle.CausalPrec (1 / 2, 1) (0, 0) := causalPrec_of_forall_Ioo fun t ht ↦ by
    have e : (((1 / 2, 1) : ℝ × ℝ) + t • (((0, 0) : ℝ × ℝ) - (1 / 2, 1))) =
        (1 / 2 - t / 2, 1 - t) := by
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
        Prod.snd_sub, smul_eq_mul] <;> ring
    have hm : ((1 / 2 - t / 2, 1 - t) : ℝ × ℝ) ∈ edgeCA :=
      ⟨by dsimp only; ring, by dsimp only; linarith [ht.2], by dsimp only; linarith [ht.1]⟩
    have hn : ((1 / 2 - t / 2, 1 - t) : ℝ × ℝ) ∉ edgeBC := fun h' ↦ by
      have h1 := h'.1
      dsimp only at h1
      linarith [ht.1]
    have hv : ((0, 0) : ℝ × ℝ) - (1 / 2, 1) ∈ coneCA :=
      ⟨by norm_num, by norm_num, by norm_num [Prod.ext_iff]⟩
    rw [e, triangle_cone_of_mem_edgeCA hn hm]
    exact hv
  exact h (0, 0) (hAB.trans (hBC.trans hCA))

/-- **Push-up is forced in `isCausal_of_injective_chronoFuture`**: the triangle is chronological
with Minkowski's chronological futures and pasts, which separate points, and is not causal. The
smooth-spacetime form of distinction does not give causality. -/
theorem not_forall_injective_chronoFuture_isCausal :
    ¬ ∀ C : ConeStructure 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ),
      (Function.Injective fun p ↦ C.chronoFuture {p}) → C.IsCausal :=
  fun h ↦ triangle_not_isCausal (h triangle triangle_injective_chronoFuture)

/-- **Push-up is forced in `isCausal_of_injective_chronoPast`.** -/
theorem not_forall_injective_chronoPast_isCausal :
    ¬ ∀ C : ConeStructure 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ),
      (Function.Injective fun p ↦ C.chronoPast {p}) → C.IsCausal :=
  fun h ↦ triangle_not_isCausal (h triangle triangle_injective_chronoPast)

/-- The triangle bubbles: it is not causally plain. -/
theorem triangle_not_isCausallyPlain : ¬ triangle.IsCausallyPlain :=
  fun hP ↦ triangle_not_isCausal (isCausal_of_injective_chronoFuture
    (fun _ _ _ ↦ CausalLE.trans_chronoLT hP) triangle_injective_chronoFuture)

/-- The triangle is not distinguishing: it is not causal. -/
theorem triangle_not_isDistinguishing : ¬ triangle.IsDistinguishing :=
  fun h ↦ triangle_not_isCausal h.isCausal

/-! ### O'Neill's Lemma 14.10 -/

local instance : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-- On the compact manifold with boundary `[0, 1]` the empty cone structure is chronological: the
nonempty chronological pasts of `not_isChronological_of_compactSpace` are forced. -/
theorem icc_isChronological :
    (⊥ : ConeStructure (𝓡∂ 1) (Icc (0 : ℝ) 1)).IsChronological :=
  isChronological_bot

theorem not_forall_compactSpace_not_isChronological :
    ¬ ∀ C : ConeStructure (𝓡∂ 1) (Icc (0 : ℝ) 1), ¬ C.IsChronological :=
  fun h ↦ h ⊥ icc_isChronological

/-- On the circle the empty cone structure is chronological: the timelike vectors of
`not_isChronological_of_boundaryless` are forced. -/
theorem circle_isChronological : (⊥ : ConeStructure (𝓡 1) Circle).IsChronological :=
  isChronological_bot

theorem not_forall_boundaryless_not_isChronological :
    ¬ ∀ C : ConeStructure (𝓡 1) Circle, ¬ C.IsChronological :=
  fun h ↦ h ⊥ circle_isChronological

/-! ### The empty cone structure: the domain of the ladder -/

/-- The empty cone structure of the circle is globally hyperbolic. -/
theorem circle_isGloballyHyperbolic : (⊥ : ConeStructure (𝓡 1) Circle).IsGloballyHyperbolic :=
  isGloballyHyperbolic_bot

/-- The empty cone structure of the circle is causally continuous. -/
theorem circle_isCausallyContinuous : (⊥ : ConeStructure (𝓡 1) Circle).IsCausallyContinuous :=
  circle_isGloballyHyperbolic.isCausallyContinuous

/-- The empty cone structure of the circle is not stably causal: a wider continuous cone structure
is proper, hence has a closed timelike curve (O'Neill, Lemma 14.10). -/
theorem circle_not_isStablyCausal : ¬ (⊥ : ConeStructure (𝓡 1) Circle).IsStablyCausal :=
  fun ⟨_, _, hC, hcaus⟩ ↦ hC.toIsProper.not_isChronological hcaus.isChronological

/-- **The ladder above global hyperbolicity needs Minguzzi's nonempty cones** (Definition 2.2):
globally hyperbolic does not imply stably causal for every cone structure. -/
theorem not_forall_isGloballyHyperbolic_isStablyCausal :
    ¬ ∀ C : ConeStructure (𝓡 1) Circle, C.IsGloballyHyperbolic → C.IsStablyCausal :=
  fun h ↦ circle_not_isStablyCausal (h ⊥ circle_isGloballyHyperbolic)

end Counterexample.CausalLadder
