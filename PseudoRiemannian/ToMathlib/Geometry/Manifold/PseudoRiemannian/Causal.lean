/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo.Causal
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.LorentzianLength

/-!
# Causal curves and the causal relations

The relations take a vector field `T` as data: a tangent vector `v` at `x` is future-directed
causal when it is causal with `0 < ⟪v, T x⟫` (`PseudoInnerProductSpace.IsFutureCausal`), the
causal cone of `T x` (O'Neill, chapter 5, p. 146). A future-directed causal curve on `[a, b]` is
a `C¹` curve `γ : ℝ → M`, `a < b`, with future-directed causal velocity on `[a, b]`; timelike
curves likewise. The causal relation `p ≤ q` (`PseudoRiemannian.CausalRel`) holds if `q = p` or a
finite chain of future causal segments runs from `p` to `q`, and the chronological relation
`p ≪ q` (`PseudoRiemannian.ChronoRel`) if a finite chain of future timelike segments does; both
are transitive by construction. The causal and chronological futures and pasts `J^±(p)`, `I^±(p)`
are their sections.

These are O'Neill's relations (chapter 14, p. 402), with chains of `C¹` segments in place of
piecewise smooth curves, only when `T` is timelike: nothing in the definitions asks it, and for
`T = 0` the relation `≪` is empty and `≤` is equality on every manifold (`not_chronoRel_zero`,
`causalRel_zero_iff`). A time orientation of a Lorentzian manifold
(`PseudoRiemannian.TimeOrientation`) is a continuous timelike vector field `τ`; its relations
`TimeOrientation.CausalRel` and `TimeOrientation.ChronoRel` are those of `T = τ`, and they depend
only on the timecones of `τ` (`TimeOrientation.causalRel_iff_of_isFutureTimelike`).

Along future causal curves, a function whose differential is non-negative (positive) on future
causal vectors is non-decreasing (increasing): a time function bounds `J⁺`. For an isometric
immersion `ι` into a Lorentz vector space `W` with `⟪dι v, t⟫ = ⟪v, T x⟫`, `q ∈ J⁺(p)` implies
that `ι q - ι p` is future causal or zero. With `ι = id`, and straight segments for the converse,
the causal future of a point of a Lorentz vector space is the point together with its future
causal cone, and its chronological future is its open future timecone (O'Neill, p. 402).

## Main definitions

* `PseudoRiemannian.IsFutureCausalCurve I T γ a b`, `IsFutureTimelikeCurve I T γ a b`.
* `PseudoRiemannian.CausalRel I T p q` (`p ≤ q`), `ChronoRel I T p q` (`p ≪ q`).
* `PseudoRiemannian.causalFuture`, `causalPast`, `chronologicalFuture`, `chronologicalPast`:
  `J^±(p)` and `I^±(p)`.
* `PseudoRiemannian.TimeOrientation I M`: a continuous timelike vector field of a Lorentzian
  metric; `IsTimeOrientable I M`; the relations `TimeOrientation.CausalRel`,
  `TimeOrientation.ChronoRel`.

## Main statements

* `CausalRel.trans`, `ChronoRel.trans`, `ChronoRel.causalRel`,
  `chronologicalFuture_subset_causalFuture`: the relations are transitive, and `≪` implies `≤`.
* `not_chronoRel_zero`, `causalRel_zero_iff`: for the zero field `≪` is empty and `≤` is
  equality.
* `causalRel_congr`, `chronoRel_congr`: on a Lorentzian manifold, two timelike fields in the same
  timecones give the same relations (for `≪` the first may be causal);
  `TimeOrientation.causalRel_iff_of_isFutureTimelike`, `TimeOrientation.causalRel_congr`: the
  relations of a time orientation depend only on its cones.
* `CausalRel.le_of_mvfderiv_nonneg`, `CausalRel.eq_or_lt_of_mvfderiv_pos`: time functions.
* `IsFutureCausalCurve.lorentzianLength_eq_integral_sqrt_abs`,
  `IsFutureTimelikeCurve.lorentzianLength_pos`: the Lorentzian length of causal curves.
* `CausalRel.eq_or_isFutureCausal_sub`: the causal future lies in the ambient future cone of an
  isometric immersion into a Lorentz vector space; `isFutureCausalCurve_of_hasDerivAt`: curves with
  future causal ambient derivative are future causal.
* `causalRel_vectorSpace_iff`, `chronoRel_vectorSpace_iff`: causality of a Lorentz vector
  space (O'Neill, p. 402); `ChronoRel.isFutureTimelike_sub`: the chronological future lies in the
  ambient open future timecone.
* `CausalRel.map`, `ChronoRel.map`, `CausalRel.of_map`, `ChronoRel.of_map`: causal maps preserve
  and reflect the relations; `isFutureCausal_mfderiv_iff`, `causalRel_iff_of_isometry`,
  `image_causalFuture_of_isometry`: the causal relations and `J^±`, `I^±` are invariant under
  time-orientation-preserving isometries.

## Conventions

O'Neill uses the signature `(-, +, …, +)`; his statements transfer to these by `g ↦ -g`.

## Implementation notes

A chain of `C¹` segments is a piecewise `C¹` curve whose pieces are all future-directed for the
same `T`, so O'Neill's condition that the velocity not switch cones at a break (O'Neill, chapter 5,
before Lemma 5.33) holds automatically. `C¹` is the regularity in which the Lorentzian length is
computed (`PseudoRiemannian.lorentzianLength`). O'Neill's time orientations are smooth
(Lemma 5.32 characterizes them by a smooth timelike field); here `τ` is only continuous, which is
what makes the cones vary continuously. Time orientations are defined for `IsLorentzian` only: in
coindex `≥ 2` a timelike field in the timecones of another can have other causal curves
(`TimeOrientationTest.isFutureTimelikeCurve_and_not_isFutureCausalCurve`, on `ℂ × ℝ`).

## TODO

* The relations of O'Neill's piecewise smooth causal and timelike curves, and their equality with
  `CausalRel` and `ChronoRel` for a timelike `T`.
* Reflexivity, transitivity and the sets `J^±`, `I^±` for `TimeOrientation.CausalRel` and
  `TimeOrientation.ChronoRel`.
* A continuous time orientation has a smooth one with the same timecones, so that
  `IsTimeOrientable` agrees with O'Neill's time-orientability.
* A Lorentzian manifold that is not time-orientable, such as a Lorentzian Möbius band.

## References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), chapter 5 (Lemma 5.32 and the causal curves before Lemma 5.33) and chapter 14.
-/

open Set Function PseudoInnerProductSpace
open scoped Manifold ContDiff Topology

/-! ### Velocities and the chain rule -/

section ChainRule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

public section

/-- The chain rule along a curve: `(f ∘ γ)'(s) = df (γ'(s))` for a vector-valued `f`. -/
theorem hasDerivAt_comp_velocity {f : M → F} {γ : ℝ → M} {s : ℝ}
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f (γ s)) (hγ : MDifferentiableAt 𝓘(ℝ) I γ s) :
    HasDerivAt (f ∘ γ) (mvfderiv I f (γ s) (velocity I γ s).2) s := by
  have hd : DifferentiableAt ℝ (f ∘ γ) s :=
    mdifferentiableAt_iff_differentiableAt.mp (hf.comp s hγ)
  have h := mvfderiv_comp_apply s hf hγ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) s).symm 1)
  rw [mvfderiv_eq_fderiv] at h
  have e : deriv (f ∘ γ) s = mvfderiv I f (γ s) (velocity I γ s).2 := h
  exact e ▸ hd.hasDerivAt

end

end ChainRule

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]

@[expose] public section

/-- A _future-directed causal curve_ on `[a, b]` relative to the vector field `T`: a `C¹` curve
`γ : ℝ → M` with `a < b` whose velocity on `[a, b]` is causal with `0 < ⟪γ', T⟫`. -/
def IsFutureCausalCurve (T : Π x : M, TangentSpace I x) (γ : ℝ → M) (a b : ℝ) : Prop :=
  a < b ∧ ContMDiff 𝓘(ℝ) I 1 γ ∧
    ∀ s ∈ Icc a b, IsFutureCausal (T (γ s)) (velocity I γ s).2

/-- A _future-directed timelike curve_ on `[a, b]` relative to `T`: a `C¹` curve with `a < b`
whose velocity on `[a, b]` is timelike with `0 < ⟪γ', T⟫`. -/
def IsFutureTimelikeCurve (T : Π x : M, TangentSpace I x) (γ : ℝ → M) (a b : ℝ) : Prop :=
  a < b ∧ ContMDiff 𝓘(ℝ) I 1 γ ∧
    ∀ s ∈ Icc a b, IsFutureTimelike (T (γ s)) (velocity I γ s).2

/-- The _causal relation_ `p ≤ q` relative to `T`: `q = p`, or a finite chain of future-directed
causal segments runs from `p` to `q`. For a timelike `T` this is O'Neill's relation (p. 402) with
chains of `C¹` segments in place of piecewise smooth curves; for other `T` it is a junk value, for
instance equality when `T = 0` (`causalRel_zero_iff`). -/
def CausalRel (T : Π x : M, TangentSpace I x) (p q : M) : Prop :=
  Relation.ReflTransGen (fun x y ↦ ∃ γ a b, IsFutureCausalCurve I T γ a b ∧ γ a = x ∧ γ b = y) p q

/-- The _chronological relation_ `p ≪ q` relative to `T`: a finite chain of future-directed
timelike segments runs from `p` to `q`. For a timelike `T` this is O'Neill's relation (p. 402)
with chains of `C¹` segments in place of piecewise smooth curves; for other `T` it is a junk
value, for instance empty when `T = 0` (`not_chronoRel_zero`). -/
def ChronoRel (T : Π x : M, TangentSpace I x) (p q : M) : Prop :=
  Relation.TransGen (fun x y ↦ ∃ γ a b, IsFutureTimelikeCurve I T γ a b ∧ γ a = x ∧ γ b = y) p q

/-- The causal future `J⁺(p) = {q | p ≤ q}`. -/
def causalFuture (T : Π x : M, TangentSpace I x) (p : M) : Set M := {q | CausalRel I T p q}

/-- The causal past `J⁻(p) = {q | q ≤ p}`. -/
def causalPast (T : Π x : M, TangentSpace I x) (p : M) : Set M := {q | CausalRel I T q p}

/-- The chronological future `I⁺(p) = {q | p ≪ q}`. -/
def chronologicalFuture (T : Π x : M, TangentSpace I x) (p : M) : Set M := {q | ChronoRel I T p q}

/-- The chronological past `I⁻(p) = {q | q ≪ p}`. -/
def chronologicalPast (T : Π x : M, TangentSpace I x) (p : M) : Set M := {q | ChronoRel I T q p}

end

variable {I} {T : Π x : M, TangentSpace I x} {γ : ℝ → M} {a b : ℝ} {p q r : M}

public section

/-! ### The relations -/

theorem IsFutureTimelikeCurve.isFutureCausalCurve (h : IsFutureTimelikeCurve I T γ a b) :
    IsFutureCausalCurve I T γ a b :=
  ⟨h.1, h.2.1, fun s hs ↦ (h.2.2 s hs).isFutureCausal⟩

theorem IsFutureCausalCurve.causalRel (h : IsFutureCausalCurve I T γ a b) :
    CausalRel I T (γ a) (γ b) :=
  .single ⟨γ, a, b, h, rfl, rfl⟩

theorem IsFutureTimelikeCurve.chronoRel (h : IsFutureTimelikeCurve I T γ a b) :
    ChronoRel I T (γ a) (γ b) :=
  .single ⟨γ, a, b, h, rfl, rfl⟩

@[refl]
theorem CausalRel.refl (p : M) : CausalRel I T p p := Relation.ReflTransGen.refl

theorem CausalRel.trans (hpq : CausalRel I T p q) (hqr : CausalRel I T q r) :
    CausalRel I T p r :=
  Relation.ReflTransGen.trans hpq hqr

theorem ChronoRel.trans (hpq : ChronoRel I T p q) (hqr : ChronoRel I T q r) :
    ChronoRel I T p r :=
  Relation.TransGen.trans hpq hqr

/-- `p ≪ q` implies `p ≤ q`. -/
theorem ChronoRel.causalRel (h : ChronoRel I T p q) : CausalRel I T p q := by
  induction h with
  | single h =>
    obtain ⟨γ, a, b, hγ, rfl, rfl⟩ := h
    exact hγ.isFutureCausalCurve.causalRel
  | tail _ h ih =>
    obtain ⟨γ, a, b, hγ, rfl, rfl⟩ := h
    exact ih.trans hγ.isFutureCausalCurve.causalRel

theorem mem_causalFuture_self (p : M) : p ∈ causalFuture I T p := CausalRel.refl p

theorem mem_causalPast_iff : q ∈ causalPast I T p ↔ p ∈ causalFuture I T q := Iff.rfl

theorem mem_chronologicalPast_iff : q ∈ chronologicalPast I T p ↔ p ∈ chronologicalFuture I T q :=
  Iff.rfl

/-- `I⁺(p) ⊆ J⁺(p)`. -/
theorem chronologicalFuture_subset_causalFuture (p : M) :
    chronologicalFuture I T p ⊆ causalFuture I T p :=
  fun _ h ↦ ChronoRel.causalRel h

/-! ### The zero field

The relations take `T` as data, and nothing forces it to be timelike. For `T = 0` no vector has
`0 < ⟪v, T⟫`: there are no future causal curves, `≪` is empty and `≤` is equality, on every
manifold, Minkowski space included. The relations are O'Neill's for a timelike `T`. -/

/-- No curve is future causal for the zero field. -/
theorem not_isFutureCausalCurve_zero : ¬ IsFutureCausalCurve I 0 γ a b := fun ⟨hab, _, hγ⟩ ↦
  (hγ a ⟨le_rfl, hab.le⟩).2.ne' (pseudoInner_zero_right _)

/-- For the zero field, `≪` is empty, on every manifold. -/
theorem not_chronoRel_zero : ¬ ChronoRel I (0 : Π x : M, TangentSpace I x) p q := fun h ↦ by
  obtain ⟨_, ⟨_, _, _, hγ, -⟩, -⟩ := Relation.TransGen.head'_iff.mp h
  exact not_isFutureCausalCurve_zero hγ.isFutureCausalCurve

/-- For the zero field, `≤` is equality, on every manifold. -/
theorem causalRel_zero_iff : CausalRel I (0 : Π x : M, TangentSpace I x) p q ↔ p = q := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ CausalRel.refl p⟩
  obtain rfl | ⟨_, ⟨_, _, _, hγ, -⟩, -⟩ := Relation.ReflTransGen.cases_head_iff.mp h
  · rfl
  · exact absurd hγ not_isFutureCausalCurve_zero

/-! ### Time functions -/

/-- Along a future causal segment, a `C¹` function with non-negative (positive) differential on
future causal vectors is non-decreasing (increasing). -/
theorem IsFutureCausalCurve.le_of_mvfderiv {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f)
    (h : IsFutureCausalCurve I T γ a b) :
    ((∀ x (v : TangentSpace I x), IsFutureCausal (T x) v → 0 ≤ mvfderiv I f x v) →
      f (γ a) ≤ f (γ b)) ∧
    ((∀ x (v : TangentSpace I x), IsFutureCausal (T x) v → 0 < mvfderiv I f x v) →
      f (γ a) < f (γ b)) := by
  have hd (s : ℝ) : HasDerivAt (f ∘ γ) (mvfderiv I f (γ s) (velocity I γ s).2) s :=
    hasDerivAt_comp_velocity ((hf (γ s)).mdifferentiableAt one_ne_zero)
      ((h.2.1 s).mdifferentiableAt one_ne_zero)
  have hc : ContinuousOn (f ∘ γ) (Icc a b) := fun s _ ↦ (hd s).continuousAt.continuousWithinAt
  have hderiv (s : ℝ) : deriv (f ∘ γ) s = mvfderiv I f (γ s) (velocity I γ s).2 := (hd s).deriv
  refine ⟨fun hdf ↦ ?_, fun hdf ↦ ?_⟩
  · refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hc
      (fun s _ ↦ (hd s).differentiableAt.differentiableWithinAt) (fun s hs ↦ ?_)
      (left_mem_Icc.2 h.1.le) (right_mem_Icc.2 h.1.le) h.1.le
    rw [interior_Icc] at hs
    rw [hderiv]
    exact hdf _ _ (h.2.2 s (Ioo_subset_Icc_self hs))
  · refine strictMonoOn_of_deriv_pos (convex_Icc a b) hc (fun s hs ↦ ?_)
      (left_mem_Icc.2 h.1.le) (right_mem_Icc.2 h.1.le) h.1
    rw [interior_Icc] at hs
    rw [hderiv]
    exact hdf _ _ (h.2.2 s (Ioo_subset_Icc_self hs))

/-- Time functions are non-decreasing along `J⁺`: if `df ≥ 0` on future causal vectors, then
`p ≤ q` implies `f p ≤ f q`. -/
theorem CausalRel.le_of_mvfderiv_nonneg {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f)
    (hdf : ∀ x (v : TangentSpace I x), IsFutureCausal (T x) v → 0 ≤ mvfderiv I f x v)
    (h : CausalRel I T p q) : f p ≤ f q := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih =>
    obtain ⟨γ, a, b, hγ, rfl, rfl⟩ := h
    exact ih.trans ((hγ.le_of_mvfderiv hf).1 hdf)

/-- Time functions increase along `J⁺`: if `df > 0` on future causal vectors, then `p ≤ q`
implies `q = p` or `f p < f q`. In particular there is no closed causal chain. -/
theorem CausalRel.eq_or_lt_of_mvfderiv_pos {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f)
    (hdf : ∀ x (v : TangentSpace I x), IsFutureCausal (T x) v → 0 < mvfderiv I f x v)
    (h : CausalRel I T p q) : q = p ∨ f p < f q := by
  induction h with
  | refl => exact .inl rfl
  | tail _ h ih =>
    obtain ⟨γ, a, b, hγ, rfl, rfl⟩ := h
    have hlt := (hγ.le_of_mvfderiv hf).2 hdf
    rcases ih with h | h
    · exact .inr (h ▸ hlt)
    · exact .inr (h.trans hlt)

/-! ### Lorentzian length -/

/-- The Lorentzian length of a future causal curve is O'Neill's arc length. -/
theorem IsFutureCausalCurve.lorentzianLength_eq_integral_sqrt_abs
    (h : IsFutureCausalCurve I T γ a b) :
    lorentzianLength I γ a b =
      ∫ t in a..b, √|pseudoInner ℝ (velocity I γ t).2 (velocity I γ t).2| :=
  PseudoRiemannian.lorentzianLength_eq_integral_sqrt_abs fun t ht ↦
    (h.2.2 t (by rwa [uIcc_of_le h.1.le] at ht)).1.1

/-- A future timelike curve has positive Lorentzian length. -/
theorem IsFutureTimelikeCurve.lorentzianLength_pos [IsManifold I 1 M]
    [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)]
    (h : IsFutureTimelikeCurve I T γ a b) : 0 < lorentzianLength I γ a b :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    ((continuous_sqrt_inner_velocity h.2.1).intervalIntegrable _ _)
    (fun t ht ↦ Real.sqrt_pos.mpr (h.2.2 t (Ioo_subset_Icc_self ht)).1) h.1

end

/-! ### Change of time orientation

On a Lorentzian manifold a timelike `T` and a timelike `T'` in its timecones (`0 < ⟪T', T⟫`)
select the same future cones (`PseudoInnerProductSpace.isFutureCausal_congr`), hence the same
causal curves and relations. For the timelike curves and `≪` a causal `T` suffices
(`PseudoInnerProductSpace.isFutureTimelike_congr`). Coindex `1` is used: in coindex `≥ 2` a
timelike field in the timecones of another can have other causal curves
(`TimeOrientationTest.isFutureTimelikeCurve_and_not_isFutureCausalCurve`, on `ℂ × ℝ`). -/

section Congr

variable [IsLorentzian I M] {T' : Π x : M, TangentSpace I x}

public section

/-- Two timelike fields in the same timecones have the same future causal curves. -/
theorem isFutureCausalCurve_congr (hT : ∀ x, IsTimelike (T x))
    (hTT' : ∀ x, IsFutureTimelike (T x) (T' x)) :
    IsFutureCausalCurve I T γ a b ↔ IsFutureCausalCurve I T' γ a b :=
  and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun s _ ↦
    isFutureCausal_congr (coindex_eq_one (γ s)) (hT _) (hTT' _)

/-- Two fields in the same timecones, the first causal, have the same future timelike curves. -/
theorem isFutureTimelikeCurve_congr (hT : ∀ x, IsCausal (T x))
    (hTT' : ∀ x, IsFutureTimelike (T x) (T' x)) :
    IsFutureTimelikeCurve I T γ a b ↔ IsFutureTimelikeCurve I T' γ a b :=
  and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun s _ ↦
    isFutureTimelike_congr (coindex_eq_one (γ s)) (hT _) (hTT' _)

/-- The causal relation depends only on the timecones of a timelike field. -/
theorem causalRel_congr (hT : ∀ x, IsTimelike (T x))
    (hTT' : ∀ x, IsFutureTimelike (T x) (T' x)) : CausalRel I T p q ↔ CausalRel I T' p q := by
  simp_rw [CausalRel, isFutureCausalCurve_congr hT hTT']

/-- The chronological relation depends only on the timecones of a causal field. -/
theorem chronoRel_congr (hT : ∀ x, IsCausal (T x))
    (hTT' : ∀ x, IsFutureTimelike (T x) (T' x)) : ChronoRel I T p q ↔ ChronoRel I T' p q := by
  simp_rw [ChronoRel, isFutureTimelikeCurve_congr hT hTT']

end

end Congr

/-! ### Time orientations -/

section Orientations

variable [IsManifold I 1 M]

public section

variable (I M) in
/-- A _time orientation_ of a Lorentzian manifold: a continuous timelike vector field `τ`, which
selects at each point `x` the timecone of `τ x`. A causal vector `v` at `x` is future-directed
when `0 < ⟪v, τ x⟫`. The relations of this file take any field `T`, and for `T = 0` the
chronological relation is empty on every manifold (`not_chronoRel_zero`): this structure is the
data for which they are O'Neill's (`TimeOrientation.CausalRel`, `TimeOrientation.ChronoRel`), and
they depend only on its cones (`TimeOrientation.causalRel_iff_of_isFutureTimelike`).

O'Neill (Lemma 5.32) characterizes time-orientability by a smooth timelike field; here the field
is only continuous. Continuity is the content: a timelike vector exists at every point of a
Lorentzian manifold (`TimeOrientationTest.exists_isTimelike`), so without it every Lorentzian
manifold would be time-orientable. Coindex `1` is a parameter (`IsLorentzian`): in coindex `≥ 2`
a timelike field in the timecones of another can have other causal curves
(`TimeOrientationTest.isFutureTimelikeCurve_and_not_isFutureCausalCurve`, on `ℂ × ℝ`). -/
structure TimeOrientation [IsLorentzian I M] extends
    Cₛ^0⟮I; E, (TangentSpace I : M → Type _)⟯ where
  /-- The field is timelike at every point. -/
  isTimelike_toFun : ∀ x, IsTimelike (toFun x)

end

variable [IsLorentzian I M]

@[expose] public section

variable (I M) in
/-- A Lorentzian manifold is _time-orientable_ if it has a time orientation, a continuous
timelike vector field (O'Neill, Lemma 5.32, asks a smooth one). -/
def IsTimeOrientable : Prop := Nonempty (TimeOrientation I M)

namespace TimeOrientation

/-- A time orientation is a vector field: its value at `x` is a tangent vector at `x`. -/
instance : DFunLike (TimeOrientation I M) M (TangentSpace I : M → Type _) where
  coe τ := τ.toContMDiffSection
  coe_injective τ τ' h := by
    cases τ
    cases τ'
    congr
    exact DFunLike.coe_injective h

variable (τ : TimeOrientation I M)

/-- The causal relation `p ≤ q` of a time orientation (O'Neill, p. 402, for `C¹` chains): the
relation `PseudoRiemannian.CausalRel` of its field. Its reflexivity and transitivity are those of
`PseudoRiemannian.CausalRel` (`PseudoRiemannian.CausalRel.refl`,
`PseudoRiemannian.CausalRel.trans`) after unfolding; they are not restated for it. -/
def CausalRel (p q : M) : Prop := PseudoRiemannian.CausalRel I τ p q

/-- The chronological relation `p ≪ q` of a time orientation (O'Neill, p. 402, for `C¹`
chains): the relation `PseudoRiemannian.ChronoRel` of its field. Its transitivity is that of
`PseudoRiemannian.ChronoRel` (`PseudoRiemannian.ChronoRel.trans`) after unfolding; it is not
restated for it. -/
def ChronoRel (p q : M) : Prop := PseudoRiemannian.ChronoRel I τ p q

end TimeOrientation

end

public section

namespace TimeOrientation

variable {τ τ' : TimeOrientation I M}

@[simp]
theorem coe_mk (s : Cₛ^0⟮I; E, (TangentSpace I : M → Type _)⟯) (h : ∀ x, IsTimelike (s x)) :
    ⇑(⟨s, h⟩ : TimeOrientation I M) = ⇑s :=
  rfl

variable (τ) in
/-- A time orientation is timelike at every point. -/
theorem isTimelike (x : M) : IsTimelike (τ x) := τ.isTimelike_toFun x

variable (τ) in
/-- A time orientation is a continuous section of the tangent bundle. -/
theorem contMDiff : CMDiff 0 (T% fun x ↦ τ x) := ContMDiffSection.contMDiff τ.toContMDiffSection

/-- The causal relation of a time orientation is that of every timelike field in its cones;
for `T = τ` it is the definition. -/
theorem causalRel_iff_of_isFutureTimelike (hT : ∀ x, IsFutureTimelike (τ x) (T x)) :
    PseudoRiemannian.CausalRel I T p q ↔ τ.CausalRel p q :=
  (PseudoRiemannian.causalRel_congr τ.isTimelike hT).symm

/-- The chronological relation of a time orientation is that of every timelike field in its
cones; for `T = τ` it is the definition. -/
theorem chronoRel_iff_of_isFutureTimelike (hT : ∀ x, IsFutureTimelike (τ x) (T x)) :
    PseudoRiemannian.ChronoRel I T p q ↔ τ.ChronoRel p q :=
  (PseudoRiemannian.chronoRel_congr (fun x ↦ (τ.isTimelike x).isCausal) hT).symm

/-- Time orientations with the same cones have the same causal relation: `0 < ⟪τ' x, τ x⟫`
says that `τ' x` lies in the timecone of `τ x`. -/
theorem causalRel_congr (h : ∀ x, 0 < pseudoInner ℝ (τ' x) (τ x)) :
    τ.CausalRel p q ↔ τ'.CausalRel p q :=
  (causalRel_iff_of_isFutureTimelike fun x ↦ ⟨τ'.isTimelike x, h x⟩).symm

/-- Time orientations with the same cones have the same chronological relation. -/
theorem chronoRel_congr (h : ∀ x, 0 < pseudoInner ℝ (τ' x) (τ x)) :
    τ.ChronoRel p q ↔ τ'.ChronoRel p q :=
  (chronoRel_iff_of_isFutureTimelike fun x ↦ ⟨τ'.isTimelike x, h x⟩).symm

end TimeOrientation

end

end Orientations

/-! ### Causal maps and isometries -/

section Maps

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [∀ y : M', PseudoInnerProductSpace ℝ (TangentSpace I' y)]
  {T' : Π y : M', TangentSpace I' y} {φ : M → M'}

public section

/-- Causal maps carry future causal curves to future causal curves: if `dφ` maps future causal
vectors (relative to `T`) to future causal vectors (relative to `T'`). -/
theorem IsFutureCausalCurve.comp (hφ : ContMDiff I I' 1 φ)
    (hφT : ∀ x (v : TangentSpace I x), IsFutureCausal (T x) v →
      IsFutureCausal (T' (φ x)) (mfderiv I I' φ x v))
    (h : IsFutureCausalCurve I T γ a b) : IsFutureCausalCurve I' T' (φ ∘ γ) a b := by
  refine ⟨h.1, hφ.comp h.2.1, fun s hs ↦ ?_⟩
  rw [velocity_comp_left ((hφ (γ s)).mdifferentiableAt one_ne_zero)
    ((h.2.1 s).mdifferentiableAt one_ne_zero)]
  exact hφT _ _ (h.2.2 s hs)

/-- Causal maps carry future timelike curves to future timelike curves. -/
theorem IsFutureTimelikeCurve.comp (hφ : ContMDiff I I' 1 φ)
    (hφT : ∀ x (v : TangentSpace I x), IsFutureTimelike (T x) v →
      IsFutureTimelike (T' (φ x)) (mfderiv I I' φ x v))
    (h : IsFutureTimelikeCurve I T γ a b) : IsFutureTimelikeCurve I' T' (φ ∘ γ) a b := by
  refine ⟨h.1, hφ.comp h.2.1, fun s hs ↦ ?_⟩
  rw [velocity_comp_left ((hφ (γ s)).mdifferentiableAt one_ne_zero)
    ((h.2.1 s).mdifferentiableAt one_ne_zero)]
  exact hφT _ _ (h.2.2 s hs)

/-- Pulling back future causal curves: if `dφ v` future causal implies `v` future causal, a
`C¹` curve `γ` with `φ ∘ γ` future causal is future causal. -/
theorem IsFutureCausalCurve.of_comp (hφ : ContMDiff I I' 1 φ) (hγ : ContMDiff 𝓘(ℝ) I 1 γ)
    (hφT : ∀ x (v : TangentSpace I x), IsFutureCausal (T' (φ x)) (mfderiv I I' φ x v) →
      IsFutureCausal (T x) v)
    (h : IsFutureCausalCurve I' T' (φ ∘ γ) a b) : IsFutureCausalCurve I T γ a b := by
  refine ⟨h.1, hγ, fun s hs ↦ hφT _ _ ?_⟩
  rw [← velocity_comp_left ((hφ (γ s)).mdifferentiableAt one_ne_zero)
    ((hγ s).mdifferentiableAt one_ne_zero)]
  exact h.2.2 s hs

/-- Pulling back future timelike curves. -/
theorem IsFutureTimelikeCurve.of_comp (hφ : ContMDiff I I' 1 φ) (hγ : ContMDiff 𝓘(ℝ) I 1 γ)
    (hφT : ∀ x (v : TangentSpace I x), IsFutureTimelike (T' (φ x)) (mfderiv I I' φ x v) →
      IsFutureTimelike (T x) v)
    (h : IsFutureTimelikeCurve I' T' (φ ∘ γ) a b) : IsFutureTimelikeCurve I T γ a b := by
  refine ⟨h.1, hγ, fun s hs ↦ hφT _ _ ?_⟩
  rw [← velocity_comp_left ((hφ (γ s)).mdifferentiableAt one_ne_zero)
    ((hγ s).mdifferentiableAt one_ne_zero)]
  exact h.2.2 s hs

/-- Causal maps preserve the causal relation: `p ≤ q` implies `φ p ≤′ φ q`. -/
theorem CausalRel.map (hφ : ContMDiff I I' 1 φ)
    (hφT : ∀ x (v : TangentSpace I x), IsFutureCausal (T x) v →
      IsFutureCausal (T' (φ x)) (mfderiv I I' φ x v))
    (h : CausalRel I T p q) : CausalRel I' T' (φ p) (φ q) := by
  induction h with
  | refl => exact CausalRel.refl _
  | tail _ h ih =>
    obtain ⟨γ, a, b, hγ, rfl, rfl⟩ := h
    exact ih.trans (hγ.comp hφ hφT).causalRel

/-- Causal maps preserve the chronological relation. -/
theorem ChronoRel.map (hφ : ContMDiff I I' 1 φ)
    (hφT : ∀ x (v : TangentSpace I x), IsFutureTimelike (T x) v →
      IsFutureTimelike (T' (φ x)) (mfderiv I I' φ x v))
    (h : ChronoRel I T p q) : ChronoRel I' T' (φ p) (φ q) := by
  induction h with
  | single h =>
    obtain ⟨γ, a, b, hγ, rfl, rfl⟩ := h
    exact (hγ.comp hφ hφT).chronoRel
  | tail _ h ih =>
    obtain ⟨γ, a, b, hγ, rfl, rfl⟩ := h
    exact ih.trans (hγ.comp hφ hφT).chronoRel

/-- Reflecting the causal relation through a `C¹` inverse: if `ψ` is a `C¹` right inverse of
`φ` and `dφ` reflects future causal vectors, then `y ≤′ y'` implies `ψ y ≤ ψ y'`. -/
theorem CausalRel.of_map {ψ : M' → M} (hφ : ContMDiff I I' 1 φ) (hψ : ContMDiff I' I 1 ψ)
    (hφψ : ∀ y, φ (ψ y) = y)
    (hφT : ∀ x (v : TangentSpace I x), IsFutureCausal (T' (φ x)) (mfderiv I I' φ x v) →
      IsFutureCausal (T x) v)
    {y y' : M'} (h : CausalRel I' T' y y') : CausalRel I T (ψ y) (ψ y') := by
  induction h with
  | refl => exact CausalRel.refl _
  | tail _ h ih =>
    obtain ⟨δ, a, b, hδ, rfl, rfl⟩ := h
    have hcomp : φ ∘ (ψ ∘ δ) = δ := funext fun s ↦ hφψ (δ s)
    have hδ' : IsFutureCausalCurve I' T' (φ ∘ (ψ ∘ δ)) a b := by rwa [hcomp]
    exact ih.trans (hδ'.of_comp hφ (hψ.comp hδ.2.1) hφT).causalRel

/-- Reflecting the chronological relation through a `C¹` inverse. -/
theorem ChronoRel.of_map {ψ : M' → M} (hφ : ContMDiff I I' 1 φ) (hψ : ContMDiff I' I 1 ψ)
    (hφψ : ∀ y, φ (ψ y) = y)
    (hφT : ∀ x (v : TangentSpace I x), IsFutureTimelike (T' (φ x)) (mfderiv I I' φ x v) →
      IsFutureTimelike (T x) v)
    {y y' : M'} (h : ChronoRel I' T' y y') : ChronoRel I T (ψ y) (ψ y') := by
  induction h with
  | single h =>
    obtain ⟨δ, a, b, hδ, rfl, rfl⟩ := h
    have hcomp : φ ∘ (ψ ∘ δ) = δ := funext fun s ↦ hφψ (δ s)
    have hδ' : IsFutureTimelikeCurve I' T' (φ ∘ (ψ ∘ δ)) a b := by rwa [hcomp]
    exact (hδ'.of_comp hφ (hψ.comp hδ.2.1) hφT).chronoRel
  | tail _ h ih =>
    obtain ⟨δ, a, b, hδ, rfl, rfl⟩ := h
    have hcomp : φ ∘ (ψ ∘ δ) = δ := funext fun s ↦ hφψ (δ s)
    have hδ' : IsFutureTimelikeCurve I' T' (φ ∘ (ψ ∘ δ)) a b := by rwa [hcomp]
    exact ih.trans (hδ'.of_comp hφ (hψ.comp hδ.2.1) hφT).chronoRel

/-- A time-orientation-preserving isometry carries future causal vectors exactly onto future
causal vectors: for an isometric immersion `φ` into a Lorentzian manifold with `T'` timelike,
`T` timelike and `dφ(T)` future-directed relative to `T'`, `dφ v` is future causal relative to
`T'` iff `v` is future causal relative to `T` (and likewise for future timelike vectors). The time
orientations of `T'` and `dφ(T)` agree (`PseudoInnerProductSpace.isFutureCausal_congr`). -/
theorem isFutureCausal_mfderiv_iff {ι : C^1⟮I, M; I', M'⟯} (hι : IsIsometricImmersion ι)
    (hidx : ∀ y : M', PseudoInnerProductSpace.coindex (TangentSpace I' y) = 1)
    (hT' : ∀ y, IsTimelike (T' y)) (hT : ∀ x, IsTimelike (T x))
    (horient : ∀ x, 0 < pseudoInner ℝ (mfderiv I I' ι x (T x)) (T' (ι x))) (x : M)
    (v : TangentSpace I x) :
    (IsFutureCausal (T' (ι x)) (mfderiv I I' ι x v) ↔ IsFutureCausal (T x) v) ∧
      (IsFutureTimelike (T' (ι x)) (mfderiv I I' ι x v) ↔ IsFutureTimelike (T x) v) := by
  have htt : IsFutureTimelike (T' (ι x)) (mfderiv I I' ι x (T x)) := by
    refine ⟨?_, horient x⟩
    change 0 < pseudoInner ℝ _ _
    rw [hι.inner_mfderiv]
    exact hT x
  have hcongr := isFutureCausal_congr (v := mfderiv I I' ι x v) (hidx (ι x)) (hT' (ι x)) htt
  have hne : mfderiv I I' ι x v ≠ 0 ↔ v ≠ 0 :=
    ⟨fun h hv ↦ h (by rw [hv, map_zero]), fun h hv ↦ h (hι.injective x (by rw [hv, map_zero]))⟩
  have hvv := hι.inner_mfderiv x v v
  have hvT := hι.inner_mfderiv x v (T x)
  refine ⟨?_, ?_⟩
  · rw [hcongr]
    simp only [IsFutureCausal, IsCausal, hvv, hvT, hne]
  · constructor
    · intro h
      have h' := (hcongr.mp h.isFutureCausal).2
      refine ⟨?_, ?_⟩
      · have := h.1
        change 0 < pseudoInner ℝ _ _ at this
        rwa [hvv] at this
      · rwa [hvT] at h'
    · intro h
      refine ⟨?_, ?_⟩
      · change 0 < pseudoInner ℝ _ _
        rw [hvv]
        exact h.1
      · have : IsFutureCausal (mfderiv I I' ι x (T x)) (mfderiv I I' ι x v) := by
          refine ⟨⟨?_, hne.mpr h.1.ne_zero⟩, ?_⟩
          · rw [hvv]; exact h.1.le
          · rw [hvT]; exact h.2
        exact (hcongr.mpr this).2

/-- Causal relations are invariant under time-orientation-preserving isometries: for an
isometric immersion `φ` with a `C¹` two-sided inverse, `T`, `T'` timelike, `M'` Lorentzian and
`dφ(T)` future-directed relative to `T'`, `φ p ≤′ φ q ↔ p ≤ q` and `φ p ≪′ φ q ↔ p ≪ q`. -/
theorem causalRel_iff_of_isometry {ι : C^1⟮I, M; I', M'⟯} (hι : IsIsometricImmersion ι)
    {ψ : M' → M} (hψ : ContMDiff I' I 1 ψ) (hιψ : ∀ y, ι (ψ y) = y) (hψι : ∀ x, ψ (ι x) = x)
    (hidx : ∀ y : M', PseudoInnerProductSpace.coindex (TangentSpace I' y) = 1)
    (hT' : ∀ y, IsTimelike (T' y)) (hT : ∀ x, IsTimelike (T x))
    (horient : ∀ x, 0 < pseudoInner ℝ (mfderiv I I' ι x (T x)) (T' (ι x))) {p q : M} :
    (CausalRel I' T' (ι p) (ι q) ↔ CausalRel I T p q) ∧
      (ChronoRel I' T' (ι p) (ι q) ↔ ChronoRel I T p q) := by
  have hiff := isFutureCausal_mfderiv_iff hι hidx hT' hT horient
  have hι1 : ContMDiff I I' 1 ι := ι.contMDiff
  refine ⟨⟨fun h ↦ ?_, fun h ↦ h.map hι1 fun x v ↦ (hiff x v).1.mpr⟩,
    ⟨fun h ↦ ?_, fun h ↦ h.map hι1 fun x v ↦ (hiff x v).2.mpr⟩⟩
  · have := h.of_map hι1 hψ hιψ fun x v ↦ (hiff x v).1.mp
    rwa [hψι, hψι] at this
  · have := h.of_map hι1 hψ hιψ fun x v ↦ (hiff x v).2.mp
    rwa [hψι, hψι] at this

/-- `J^±` and `I^±` are transported by time-orientation-preserving isometries:
`ι '' J^±(p) = J^±(ι p)` and `ι '' I^±(p) = I^±(ι p)`. -/
theorem image_causalFuture_of_isometry {ι : C^1⟮I, M; I', M'⟯} (hι : IsIsometricImmersion ι)
    {ψ : M' → M} (hψ : ContMDiff I' I 1 ψ) (hιψ : ∀ y, ι (ψ y) = y) (hψι : ∀ x, ψ (ι x) = x)
    (hidx : ∀ y : M', PseudoInnerProductSpace.coindex (TangentSpace I' y) = 1)
    (hT' : ∀ y, IsTimelike (T' y)) (hT : ∀ x, IsTimelike (T x))
    (horient : ∀ x, 0 < pseudoInner ℝ (mfderiv I I' ι x (T x)) (T' (ι x))) (p : M) :
    ι '' causalFuture I T p = causalFuture I' T' (ι p) ∧
      ι '' causalPast I T p = causalPast I' T' (ι p) ∧
      ι '' chronologicalFuture I T p = chronologicalFuture I' T' (ι p) ∧
      ι '' chronologicalPast I T p = chronologicalPast I' T' (ι p) := by
  have key (q : M) := causalRel_iff_of_isometry hι hψ hιψ hψι hidx hT' hT horient (p := p) (q := q)
  have key' (q : M) := causalRel_iff_of_isometry hι hψ hιψ hψι hidx hT' hT horient (p := q) (q := p)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext y <;> constructor
  · rintro ⟨q, hq, rfl⟩; exact (key q).1.mpr hq
  · intro hy; exact ⟨ψ y, (key (ψ y)).1.mp (by rwa [hιψ]), hιψ y⟩
  · rintro ⟨q, hq, rfl⟩; exact (key' q).1.mpr hq
  · intro hy; exact ⟨ψ y, (key' (ψ y)).1.mp (by rwa [hιψ]), hιψ y⟩
  · rintro ⟨q, hq, rfl⟩; exact (key q).2.mpr hq
  · intro hy; exact ⟨ψ y, (key (ψ y)).2.mp (by rwa [hιψ]), hιψ y⟩
  · rintro ⟨q, hq, rfl⟩; exact (key' q).2.mpr hq
  · intro hy; exact ⟨ψ y, (key' (ψ y)).2.mp (by rwa [hιψ]), hιψ y⟩

end

end Maps

/-! ### Isometric immersions into a Lorentz vector space -/

section VectorSpace

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [PseudoInnerProductSpace ℝ W]
  {t : W}

attribute [local instance] tangentPseudoInnerProductSpace

public section

/-- Along a future causal segment of an isometrically immersed manifold, with
`⟪dι v, t⟫ = ⟪v, T x⟫`, the ambient vector `ι γ(b) - ι γ(a)` is future causal relative to `t`. -/
theorem IsFutureCausalCurve.isFutureCausal_sub (hW : PseudoInnerProductSpace.coindex W = 1)
    (ht : IsTimelike t)
    {ι : C^1⟮I, M; 𝓘(ℝ, W), W⟯} (hι : IsIsometricImmersion ι)
    (hT : ∀ x (v : TangentSpace I x), pseudoInner ℝ (mvfderiv I ι x v) t = pseudoInner ℝ v (T x))
    (h : IsFutureCausalCurve I T γ a b) : IsFutureCausal t (ι (γ b) - ι (γ a)) := by
  let u : ℝ → W := fun s ↦ mvfderiv I ι (γ s) (velocity I γ s).2
  have hu (s : ℝ) (hs : s ∈ Icc a b) : IsFutureCausal t (u s) := by
    have hv := h.2.2 s hs
    have hut : 0 < pseudoInner ℝ (u s) t := hv.2.trans_eq (hT (γ s) _).symm
    refine ⟨⟨?_, fun h0 ↦ ?_⟩, hut⟩
    · exact hv.1.1.trans_eq (hι.inner_mvfderiv (γ s) _ _).symm
    · rw [h0, pseudoInner_zero_left] at hut
      exact lt_irrefl _ hut
  have hd (s : ℝ) : HasDerivAt (ι ∘ γ) (u s) s :=
    hasDerivAt_comp_velocity ((hι.contMDiffAt (γ s) (n := 1) (by simp)).mdifferentiableAt
      one_ne_zero)
      ((h.2.1 s).mdifferentiableAt one_ne_zero)
  -- the pairing with a fixed `w` has derivative `⟪w, u s⟫`
  have hpair (w : W) (s : ℝ) :
      HasDerivAt (fun s ↦ pseudoInnerSL (𝕜 := ℝ) w (ι (γ s))) (pseudoInner ℝ w (u s)) s := by
    have := (pseudoInnerSL (𝕜 := ℝ) w).hasFDerivAt.comp_hasDerivAt s (hd s)
    rwa [PseudoInnerProductSpace.pseudoInnerSL_apply] at this
  have hcont (w : W) : ContinuousOn (fun s ↦ pseudoInnerSL (𝕜 := ℝ) w (ι (γ s))) (Icc a b) :=
    fun s _ ↦ (hpair w s).continuousAt.continuousWithinAt
  have hab : a ∈ Icc a b := left_mem_Icc.2 h.1.le
  have hba : b ∈ Icc a b := right_mem_Icc.2 h.1.le
  have hΔ (w : W) : pseudoInner ℝ w (ι (γ b) - ι (γ a)) =
      pseudoInnerSL (𝕜 := ℝ) w (ι (γ b)) - pseudoInnerSL (𝕜 := ℝ) w (ι (γ a)) := by
    rw [pseudoInner_sub_right, PseudoInnerProductSpace.pseudoInnerSL_apply,
      PseudoInnerProductSpace.pseudoInnerSL_apply]
  -- `0 ≤ ⟪Δ, w⟫` for every future causal `w`
  have hle (w : W) (hw : IsFutureCausal t w) : 0 ≤ pseudoInner ℝ (ι (γ b) - ι (γ a)) w := by
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc a b) (hcont w)
      (fun s _ ↦ (hpair w s).differentiableAt.differentiableWithinAt) (fun s hs ↦ by
        rw [interior_Icc] at hs
        rw [(hpair w s).deriv, real_pseudoInner_comm]
        exact (hu s (Ioo_subset_Icc_self hs)).inner_nonneg hW ht hw) hab hba h.1.le
    rw [real_pseudoInner_comm, hΔ]
    linarith
  -- `0 < ⟪Δ, t⟫`
  have hlt : 0 < pseudoInner ℝ (ι (γ b) - ι (γ a)) t := by
    have hmono := strictMonoOn_of_deriv_pos (convex_Icc a b) (hcont t) (fun s hs ↦ by
        rw [interior_Icc] at hs
        rw [(hpair t s).deriv, real_pseudoInner_comm]
        exact (hu s (Ioo_subset_Icc_self hs)).2) hab hba h.1
    rw [real_pseudoInner_comm, hΔ]
    linarith
  refine ⟨⟨inner_self_nonneg_of_forall_inner_nonneg ht hle, fun h0 ↦ ?_⟩, hlt⟩
  rw [h0, pseudoInner_zero_left] at hlt
  exact lt_irrefl _ hlt

/-- Along a future timelike segment of an isometrically immersed manifold, with
`⟪dι v, t⟫ = ⟪v, T x⟫`, the ambient vector `Δ = ι γ(b) - ι γ(a)` is future timelike relative to
`t`: it is future causal, and `⟪Δ, ι ∘ γ⟫` increases strictly, the velocity being timelike. -/
theorem IsFutureTimelikeCurve.isFutureTimelike_sub (hW : PseudoInnerProductSpace.coindex W = 1)
    (ht : IsTimelike t) {ι : C^1⟮I, M; 𝓘(ℝ, W), W⟯} (hι : IsIsometricImmersion ι)
    (hT : ∀ x (v : TangentSpace I x), pseudoInner ℝ (mvfderiv I ι x v) t = pseudoInner ℝ v (T x))
    (h : IsFutureTimelikeCurve I T γ a b) : IsFutureTimelike t (ι (γ b) - ι (γ a)) := by
  have hΔ := h.isFutureCausalCurve.isFutureCausal_sub hW ht hι hT
  have hd (s : ℝ) := (pseudoInnerSL (𝕜 := ℝ) (ι (γ b) - ι (γ a))).hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_comp_velocity ((hι.contMDiffAt (γ s) (n := 1) (by simp)).mdifferentiableAt
      one_ne_zero) ((h.2.1 s).mdifferentiableAt one_ne_zero))
  have hu (s : ℝ) (hs : s ∈ Icc a b) :
      IsFutureTimelike t (mvfderiv I ι (γ s) (velocity I γ s).2) :=
    ⟨(h.2.2 s hs).1.trans_eq (hι.inner_mvfderiv (γ s) _ _).symm,
      (h.2.2 s hs).2.trans_eq (hT (γ s) _).symm⟩
  have hmono := strictMonoOn_of_deriv_pos (convex_Icc a b)
    (fun s _ ↦ (hd s).continuousAt.continuousWithinAt) fun s hs ↦ by
      rw [interior_Icc] at hs
      rw [(hd s).deriv, PseudoInnerProductSpace.pseudoInnerSL_apply, real_pseudoInner_comm]
      exact (hu s (Ioo_subset_Icc_self hs)).isFutureCausal.inner_pos_of_isTimelike hW ht
        (hu s (Ioo_subset_Icc_self hs)).1 hΔ
  have hlt := hmono (left_mem_Icc.2 h.1.le) (right_mem_Icc.2 h.1.le) h.1
  simp only [Function.comp_apply, PseudoInnerProductSpace.pseudoInnerSL_apply] at hlt
  refine ⟨?_, hΔ.2⟩
  rw [IsTimelike, pseudoInner_sub_right]
  linarith

/-- Conversely, a curve whose ambient derivative is future causal is a future causal curve:
for an isometric immersion `ι` with `⟪dι v, t⟫ = ⟪v, T x⟫`, a `C¹` curve `γ` such that `ι ∘ γ` has
future causal derivative on `[a, b]`. -/
theorem isFutureCausalCurve_of_hasDerivAt {ι : C^1⟮I, M; 𝓘(ℝ, W), W⟯}
    (hι : IsIsometricImmersion ι)
    (hT : ∀ x (v : TangentSpace I x), pseudoInner ℝ (mvfderiv I ι x v) t = pseudoInner ℝ v (T x))
    (hab : a < b) (hγ : ContMDiff 𝓘(ℝ) I 1 γ) {u : ℝ → W}
    (hd : ∀ s ∈ Icc a b, HasDerivAt (fun s ↦ ι (γ s)) (u s) s)
    (hu : ∀ s ∈ Icc a b, IsFutureCausal t (u s)) : IsFutureCausalCurve I T γ a b := by
  refine ⟨hab, hγ, fun s hs ↦ ?_⟩
  have e : mvfderiv I ι (γ s) (velocity I γ s).2 = u s :=
    (hasDerivAt_comp_velocity ((hι.contMDiffAt (γ s) (n := 1) (by simp)).mdifferentiableAt
      one_ne_zero) ((hγ s).mdifferentiableAt one_ne_zero)).unique (hd s hs)
  have hT' : 0 < pseudoInner ℝ (velocity I γ s).2 (T (γ s)) := by
    have h1 := hT (γ s) (velocity I γ s).2
    rw [e] at h1
    exact h1 ▸ (hu s hs).2
  refine ⟨⟨?_, fun h0 ↦ ?_⟩, hT'⟩
  · have h1 := hι.inner_mvfderiv (γ s) (velocity I γ s).2 (velocity I γ s).2
    rw [e] at h1
    exact h1 ▸ (hu s hs).1.1
  · have h1 := congrArg (mvfderiv I ι (γ s)) h0
    rw [e, map_zero] at h1
    exact (hu s hs).ne_zero h1

/-- The causal future lies in the ambient future cone: for an isometric immersion `ι` into a
Lorentz vector space with `⟪dι v, t⟫ = ⟪v, T x⟫`, `p ≤ q` implies that `ι q - ι p` is future causal
or zero. -/
theorem CausalRel.eq_or_isFutureCausal_sub (hW : PseudoInnerProductSpace.coindex W = 1)
    (ht : IsTimelike t)
    {ι : C^1⟮I, M; 𝓘(ℝ, W), W⟯} (hι : IsIsometricImmersion ι)
    (hT : ∀ x (v : TangentSpace I x), pseudoInner ℝ (mvfderiv I ι x v) t = pseudoInner ℝ v (T x))
    (h : CausalRel I T p q) : ι q = ι p ∨ IsFutureCausal t (ι q - ι p) := by
  induction h with
  | refl => exact .inl rfl
  | tail _ h ih =>
    obtain ⟨γ, a, b, hγ, rfl, rfl⟩ := h
    have hs := hγ.isFutureCausal_sub hW ht hι hT
    rcases ih with h | h
    · exact .inr (by rwa [← h])
    · have := h.add hW ht hs
      exact .inr (by rwa [sub_add_sub_cancel'] at this)

/-- The chronological future lies in the ambient open future timecone: for an isometric
immersion `ι` into a Lorentz vector space with `⟪dι v, t⟫ = ⟪v, T x⟫`, `p ≪ q` implies that
`ι q - ι p` is future timelike. -/
theorem ChronoRel.isFutureTimelike_sub (hW : PseudoInnerProductSpace.coindex W = 1)
    (ht : IsTimelike t) {ι : C^1⟮I, M; 𝓘(ℝ, W), W⟯} (hι : IsIsometricImmersion ι)
    (hT : ∀ x (v : TangentSpace I x), pseudoInner ℝ (mvfderiv I ι x v) t = pseudoInner ℝ v (T x))
    (h : ChronoRel I T p q) : IsFutureTimelike t (ι q - ι p) := by
  induction h with
  | single h =>
    obtain ⟨γ, a, b, hγ, rfl, rfl⟩ := h
    exact hγ.isFutureTimelike_sub hW ht hι hT
  | tail _ h ih =>
    obtain ⟨γ, a, b, hγ, rfl, rfl⟩ := h
    have := ih.add hW ht (hγ.isFutureTimelike_sub hW ht hι hT)
    rwa [sub_add_sub_cancel'] at this

/-- The constant metric of `W` on its tangent spaces is the form of `W`. -/
theorem inner_tangentSpace_vectorSpace (x u v : W) :
    pseudoInner ℝ (E := TangentSpace 𝓘(ℝ, W) x) u v = pseudoInner ℝ u v :=
  rfl

theorem isFutureCausal_tangentSpace_iff (x u v : W) :
    @IsFutureCausal (TangentSpace 𝓘(ℝ, W) x) _ _ _ _ u v ↔ IsFutureCausal u v := by
  simp only [IsFutureCausal, IsCausal, inner_tangentSpace_vectorSpace]
  rfl

theorem isFutureTimelike_tangentSpace_iff (x u v : W) :
    @IsFutureTimelike (TangentSpace 𝓘(ℝ, W) x) _ _ _ _ u v ↔ IsFutureTimelike u v := by
  simp only [IsFutureTimelike, IsTimelike, inner_tangentSpace_vectorSpace]

/-- The identity of `W` pairs with `t` as the constant field `t` does. -/
theorem inner_mvfderiv_id_tangentSpace (x v t : W) :
    pseudoInner ℝ (mvfderiv 𝓘(ℝ, W) (ContinuousLinearMap.id ℝ W) x v) t =
      pseudoInner ℝ (E := TangentSpace 𝓘(ℝ, W) x) v t := by
  rw [mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
  exact (inner_tangentSpace_vectorSpace x v t).symm

/-- A straight segment along a future causal vector of a vector space is a future causal curve. -/
theorem isFutureCausalCurve_lineMap {p v : W} (hv : IsFutureCausal t v) :
    IsFutureCausalCurve 𝓘(ℝ, W) (fun _ ↦ t) (fun s : ℝ ↦ p + s • v) 0 1 := by
  refine ⟨zero_lt_one, (by fun_prop : ContDiff ℝ 1 fun s : ℝ ↦ p + s • v).contMDiff,
    fun s _ ↦ ?_⟩
  have hd : HasDerivAt (fun s : ℝ ↦ p + s • v) v s := by
    simpa using ((hasDerivAt_id s).smul_const v).const_add p
  rw [velocity_model_space, hd.deriv]
  exact (isFutureCausal_tangentSpace_iff (p + s • v) t v).2 hv

/-- A straight segment along a future timelike vector of a vector space is a future timelike
curve. -/
theorem isFutureTimelikeCurve_lineMap {p v : W} (hv : IsFutureTimelike t v) :
    IsFutureTimelikeCurve 𝓘(ℝ, W) (fun _ ↦ t) (fun s : ℝ ↦ p + s • v) 0 1 := by
  refine ⟨zero_lt_one, (by fun_prop : ContDiff ℝ 1 fun s : ℝ ↦ p + s • v).contMDiff,
    fun s _ ↦ ?_⟩
  have hd : HasDerivAt (fun s : ℝ ↦ p + s • v) v s := by
    simpa using ((hasDerivAt_id s).smul_const v).const_add p
  rw [velocity_model_space, hd.deriv]
  exact (isFutureTimelike_tangentSpace_iff (p + s • v) t v).2 hv

/-- Causality of a Lorentz vector space (O'Neill, p. 402): `p ≤ q` exactly when `q = p` or `q - p`
is future causal. -/
theorem causalRel_vectorSpace_iff (hW : PseudoInnerProductSpace.coindex W = 1) (ht : IsTimelike t)
    {p q : W} :
    CausalRel 𝓘(ℝ, W) (fun _ ↦ t) p q ↔ q = p ∨ IsFutureCausal t (q - p) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hι := isIsometricImmersion_continuousLinearMap (W := W)
      (f := ContinuousLinearMap.id ℝ W) fun u v ↦ rfl
    exact h.eq_or_isFutureCausal_sub hW ht hι fun x v ↦ by
      change pseudoInner ℝ (mvfderiv 𝓘(ℝ, W) (ContinuousLinearMap.id ℝ W) x v) t = _
      rw [mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
      exact (inner_tangentSpace_vectorSpace x v t).symm
  · rcases h with rfl | h
    · exact CausalRel.refl _
    · have := (isFutureCausalCurve_lineMap (p := p) h).causalRel
      simpa using this

/-- The chronological future of a point of a Lorentz vector space is its open future timecone
(O'Neill, p. 402): `p ≪ q` exactly when `q - p` is future timelike. -/
theorem chronoRel_vectorSpace_iff (hW : PseudoInnerProductSpace.coindex W = 1) (ht : IsTimelike t)
    {p q : W} : ChronoRel 𝓘(ℝ, W) (fun _ ↦ t) p q ↔ IsFutureTimelike t (q - p) :=
  ⟨fun h ↦ h.isFutureTimelike_sub hW ht (isIsometricImmersion_continuousLinearMap (W := W)
      (f := ContinuousLinearMap.id ℝ W) fun _ _ ↦ rfl) fun x v ↦
        inner_mvfderiv_id_tangentSpace x v t,
    fun h ↦ by simpa using (isFutureTimelikeCurve_lineMap (p := p) h).chronoRel⟩

end

end VectorSpace

end PseudoRiemannian
