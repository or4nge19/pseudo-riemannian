/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Causal
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Gradient

/-!
# Lorentzian length comparisons

On a manifold of index one, a function `f` with `⟪grad f, grad f⟫ ≤ -1` bounds the Lorentzian
length of every `C¹` curve along which it does not decrease: `L(γ; a, b) ≤ f (γ b) - f (γ a)`.
Only differentiability along the open segment and continuity at its endpoints are asked of `f`,
so a radial function may be singular at the initial point.

In a Lorentz vector space a future causal curve is no longer than the straight segment between
its endpoints, whose length is `√(-⟪q - p, q - p⟫)`, null displacements included. The same bound
holds through an isometric immersion into a Lorentz vector space that maps future causal vectors
to future causal vectors.

## Main statements

* `PseudoRiemannian.lorentzianLength_le_sub_of_gradient`: a steep time function bounds the
  Lorentzian length.
* `PseudoRiemannian.IsFutureCausalCurve.lorentzianLength_le_sqrt_neg_inner_sub`: the ambient
  proper time bounds the length.
* `PseudoRiemannian.lorentzianLength_lineMap`: the straight segment along `v` has length
  `√(-⟪v, v⟫)`.
* `PseudoRiemannian.IsFutureCausalCurve.lorentzianLength_le_lineMap`: straight causal segments
  are the longest causal curves of a Lorentz vector space (the inequality of O'Neill's remark
  after Proposition 5.34).

## References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), chapter 5 (Proposition 5.34 and the remark after it).
-/

open Set Function PseudoInnerProductSpace intervalIntegral
open scoped Manifold ContDiff Topology

public section

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]

/-- A steep time function bounds proper time: if `⟪grad f, grad f⟫ ≤ -1` and `df (γ') ≥ 0` at the
points of `γ` on `(a, b)`, all of index one, then `L(γ; a, b) ≤ f (γ b) - f (γ a)`. The gradient
condition is needed only on the open segment; continuity of `f ∘ γ` suffices at the endpoints. -/
theorem lorentzianLength_le_sub_of_gradient [FiniteDimensional ℝ E] [IsManifold I 1 M]
    [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)]
    {γ : ℝ → M} {a b : ℝ} {f : M → ℝ} (hab : a ≤ b)
    (hγ : ContMDiff 𝓘(ℝ) I 1 γ) (hf : ContinuousOn (f ∘ γ) (Icc a b))
    (hfd : ∀ s ∈ Ioo a b, MDifferentiableAt I 𝓘(ℝ) f (γ s))
    (hidx : ∀ s ∈ Ioo a b, PseudoInnerProductSpace.index (TangentSpace I (γ s)) = 1)
    (hgrad : ∀ s ∈ Ioo a b, pseudoInner ℝ (gradient I f (γ s)) (gradient I f (γ s)) ≤ -1)
    (hdir : ∀ s ∈ Ioo a b, 0 ≤ mvfderiv I f (γ s) (velocity I γ s).2) :
    lorentzianLength I γ a b ≤ f (γ b) - f (γ a) := by
  refine integral_le_sub_of_hasDeriv_right_of_le hab hf
    (fun s hs ↦ (hasDerivAt_comp_velocity (hfd s hs)
      ((hγ s).mdifferentiableAt one_ne_zero)).hasDerivWithinAt)
    ((continuous_sqrt_neg_inner_velocity hγ).continuousOn.integrableOn_Icc) ?_
  intro s hs
  have hg := hgrad s hs
  have hcs := inner_self_mul_inner_self_le (hidx s hs)
    (show IsTimelike (gradient I f (γ s)) from lt_of_le_of_lt hg (by norm_num))
    (velocity I γ s).2
  rw [inner_gradient_left f (γ s) (velocity I γ s).2] at hcs
  apply Real.sqrt_le_iff.mpr
  refine ⟨hdir s hs, ?_⟩
  by_cases hv : pseudoInner ℝ (velocity I γ s).2 (velocity I γ s).2 ≤ 0
  · calc
      _ = (-1) * pseudoInner ℝ (velocity I γ s).2 (velocity I γ s).2 := by ring
      _ ≤ pseudoInner ℝ (gradient I f (γ s)) (gradient I f (γ s)) *
          pseudoInner ℝ (velocity I γ s).2 (velocity I γ s).2 :=
        mul_le_mul_of_nonpos_right hg hv
      _ ≤ _ := hcs
  · linarith [sq_nonneg (mvfderiv I f (γ s) (velocity I γ s).2)]

section VectorSpace

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [PseudoInnerProductSpace ℝ W]
  {T : Π x : M, TangentSpace I x} {t : W} {γ : ℝ → M} {a b : ℝ}

attribute [local instance] tangentPseudoInnerProductSpace

/-- The ambient proper time bounds the length: for an isometric immersion `ι` into a Lorentz
vector space whose differential maps future causal vectors (for `T`) to future causal vectors
(for `t`), a future causal curve has `L(γ; a, b) ≤ √(-⟪ι (γ b) - ι (γ a), ι (γ b) - ι (γ a)⟫)`.
Testing against timelike covectors also covers null endpoint displacements. -/
theorem IsFutureCausalCurve.lorentzianLength_le_sqrt_neg_inner_sub
    (hW : PseudoInnerProductSpace.index W = 1) (ht : IsTimelike t)
    {ι : C^1⟮I, M; 𝓘(ℝ, W), W⟯} (hι : IsIsometricImmersion ι)
    (hT : ∀ x (v : TangentSpace I x), IsFutureCausal (T x) v →
      IsFutureCausal t (mvfderiv I ι x v))
    (h : IsFutureCausalCurve I T γ a b) :
    lorentzianLength I γ a b ≤
      √(-pseudoInner ℝ (ι (γ b) - ι (γ a)) (ι (γ b) - ι (γ a))) := by
  let V : ℝ → W := fun s ↦ mvfderiv I ι (γ s) (velocity I γ s).2
  have hV (s : ℝ) (hs : s ∈ Icc a b) : IsFutureCausal t (V s) :=
    hT _ _ (h.2.2 s hs)
  have hd (s : ℝ) : HasDerivAt (ι ∘ γ) (V s) s :=
    hasDerivAt_comp_velocity ((hι.contMDiffAt (γ s) (n := 1) (by simp)).mdifferentiableAt
      one_ne_zero) ((h.2.1 s).mdifferentiableAt one_ne_zero)
  have hid := isIsometricImmersion_continuousLinearMap (W := W)
    (f := ContinuousLinearMap.id ℝ W) fun u v ↦ rfl
  have htid (x : W) (v : TangentSpace 𝓘(ℝ, W) x) :
      pseudoInner ℝ (mvfderiv 𝓘(ℝ, W) (ContinuousLinearMap.id ℝ W) x v) t = pseudoInner ℝ v t := by
    rw [mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    exact (inner_tangentSpace_vectorSpace x v t).symm
  have himage : IsFutureCausalCurve 𝓘(ℝ, W) (fun _ ↦ t) (ι ∘ γ) a b :=
    isFutureCausalCurve_of_hasDerivAt hid htid h.1 (ι.contMDiff.comp h.2.1)
      (fun s _ ↦ hd s) hV
  have hΔ := himage.isFutureCausal_sub hW ht hid htid
  change IsFutureCausal t (ι (γ b) - ι (γ a)) at hΔ
  apply hΔ.le_sqrt_neg_inner_of_forall ht
  intro u hu
  have hp (s : ℝ) : HasDerivAt (fun s ↦ -pseudoInner ℝ u (ι (γ s))) (-pseudoInner ℝ u (V s)) s := by
    have hp' : HasDerivAt (fun s ↦ pseudoInnerSL (𝕜 := ℝ) u (ι (γ s))) (pseudoInner ℝ u (V s)) s :=
      by
      have := (pseudoInnerSL (𝕜 := ℝ) u).hasFDerivAt.comp_hasDerivAt s (hd s)
      rwa [PseudoInnerProductSpace.pseudoInnerSL_apply] at this
    simpa only [PseudoInnerProductSpace.pseudoInnerSL_apply, neg_one_mul] using hp'.const_mul (-1)
  have hc : Continuous (fun s ↦ √(-pseudoInner ℝ (velocity I γ s).2 (velocity I γ s).2)) := by
    have hcomp := continuous_sqrt_neg_inner_velocity (ι.contMDiff.comp h.2.1)
    convert hcomp using 1
    ext s
    exact (congrArg (fun r : ℝ ↦ √(-r))
      (hι.inner_mfderiv (γ s) (velocity I γ s).2 (velocity I γ s).2).symm).trans
      (congrArg (fun v : TangentSpace 𝓘(ℝ, W) (ι (γ s)) ↦ √(-pseudoInner ℝ v v))
        (velocity_comp_left ((ι.contMDiff (γ s)).mdifferentiableAt one_ne_zero)
          ((h.2.1 s).mdifferentiableAt one_ne_zero)).symm)
  have hi := integral_le_sub_of_hasDeriv_right_of_le h.1.le
    (fun s _ ↦ (hp s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hp s).hasDerivWithinAt)
    ((hc.mul_const (√(-pseudoInner ℝ u u))).continuousOn.integrableOn_Icc) (fun s hs ↦ ?_)
  · rw [integral_mul_const] at hi
    change (∫ s in a..b, √(-pseudoInner ℝ (velocity I γ s).2 (velocity I γ s).2)) *
      √(-pseudoInner ℝ u u) ≤ _
    refine hi.trans_eq ?_
    rw [real_pseudoInner_comm u (ι (γ b) - ι (γ a)),
      pseudoInner_sub_right]
    ring
  · have hc := (hV s (Ioo_subset_Icc_self hs)).sqrt_mul_sqrt_le_neg_inner hW ht
      hu.isFutureCausal
    have he : pseudoInner ℝ (V s) (V s) =
        pseudoInner ℝ (velocity I γ s).2 (velocity I γ s).2 := hι.inner_mvfderiv _ _ _
    rw [he] at hc
    simpa only [real_pseudoInner_comm u (V s)] using hc

/-- A straight segment realizes the proper time of its displacement. This identity does
not require a signature or causality assumption. -/
theorem lorentzianLength_lineMap (p v : W) :
    lorentzianLength 𝓘(ℝ, W) (fun s : ℝ ↦ p + s • v) 0 1 = √(-pseudoInner ℝ v v) := by
  rw [lorentzianLength_vectorSpace]
  have hd (s : ℝ) : deriv (fun s : ℝ ↦ p + s • v) s = v := by
    simpa using (((hasDerivAt_id s).smul_const v).const_add p).deriv
  simp only [hd]
  simp

/-- Straight causal segments maximize proper time in a Lorentz vector space, including
null separation. The comparison curve may have any increasing parameter interval. -/
theorem IsFutureCausalCurve.lorentzianLength_le_lineMap (hW : PseudoInnerProductSpace.index W = 1)
    (ht : IsTimelike t) {δ : ℝ → W}
    (h : IsFutureCausalCurve 𝓘(ℝ, W) (fun _ ↦ t) δ a b) :
    lorentzianLength 𝓘(ℝ, W) δ a b ≤
      lorentzianLength 𝓘(ℝ, W) (fun s : ℝ ↦ δ a + s • (δ b - δ a)) 0 1 := by
  rw [lorentzianLength_lineMap]
  have hι := isIsometricImmersion_continuousLinearMap (W := W)
    (f := ContinuousLinearMap.id ℝ W) fun u v ↦ rfl
  exact h.lorentzianLength_le_sqrt_neg_inner_sub hW ht hι fun x v hv ↦ by
    change IsFutureCausal t (mvfderiv 𝓘(ℝ, W) (ContinuousLinearMap.id ℝ W) x v)
    rw [mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    exact (isFutureCausal_tangentSpace_iff x t v).mp hv

end VectorSpace

end PseudoRiemannian
