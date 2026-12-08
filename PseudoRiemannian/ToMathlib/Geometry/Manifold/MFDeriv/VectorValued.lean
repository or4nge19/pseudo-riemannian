/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo

/-!
# Calculus rules for derivatives of vector-valued maps on manifolds

For a map `f : M → F` into a normed space, `mvfderiv I f x : TangentSpace I x →L F` reads the
manifold derivative directly in `F`. These are additions to
`Mathlib/Geometry/Manifold/MFDeriv/NormedSpace.lean`, whose staged copy in this repository holds
only the owner fork's `clm_inverse` delta: locality, the derivative of a pair, the product rule
for a field of continuous linear maps applied to a field of vectors (the manifold form of
`fderiv_clm_apply`), the product rule for a pseudo-inner product, and the chain rule through a
scalar function.

## Main statements

* `Filter.EventuallyEq.mvfderiv_eq`: derivatives of maps into normed spaces are local.
* `mvfderiv_prodMk_apply`: the derivative of a pair is the pair of derivatives.
* `mvfderiv_clm_apply`: `d (L f) = (dL) f + L (df)`; at a constant vector,
  `mvfderiv_clm_apply_const`: `d (L f₀) = (dL) f₀`.
* `PseudoInnerProductSpace.mvfderiv_inner_apply`: `d ⟪f, g⟫ = ⟪df, g⟫ + ⟪f, dg⟫`, in every
  signature.
* `mvfderiv_comp_apply_eq_deriv_mul`: `d (g ∘ f) = g'(f) df` for a scalar `g`.
-/

public section

open NormedSpace
open scoped Manifold ContDiff Topology

section Calculus

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  {x : M}

/-- Maps into a normed space that agree near a point have the same derivative there. -/
theorem Filter.EventuallyEq.mvfderiv_eq {f g : M → F₁} (h : f =ᶠ[𝓝 x] g) :
    mvfderiv I f x = mvfderiv I g x := by
  ext v
  change fromTangentSpace (f x) (mfderiv I 𝓘(𝕜, F₁) f x v) =
    fromTangentSpace (g x) (mfderiv I 𝓘(𝕜, F₁) g x v)
  rw [h.mfderiv_eq]
  rfl

/-- The derivative of a pair of maps into normed spaces is the pair of derivatives. -/
theorem mvfderiv_prodMk_apply {f : M → F₁} {g : M → F₂} (hf : MDiffAt f x) (hg : MDiffAt g x)
    (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ (f y, g y)) x u = (mvfderiv I f x u, mvfderiv I g x u) := by
  have hp := hf.prodMk_space hg
  have h1 := mvfderiv_comp_apply (g := Prod.fst) (f := fun y ↦ (f y, g y)) x
    differentiableAt_fst.mdifferentiableAt hp u
  have h2 := mvfderiv_comp_apply (g := Prod.snd) (f := fun y ↦ (f y, g y)) x
    differentiableAt_snd.mdifferentiableAt hp u
  simp only [mvfderiv_eq_fderiv, fderiv_fst, fderiv_snd] at h1 h2
  exact Prod.ext h1.symm h2.symm

/-- **Product rule** for a field of continuous linear maps applied to a field of vectors, the
manifold form of `fderiv_clm_apply`. -/
theorem mvfderiv_clm_apply {L : M → F₁ →L[𝕜] F₂} {f : M → F₁} (hL : MDiffAt L x)
    (hf : MDiffAt f x) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ L y (f y)) x u = mvfderiv I L x u (f x) + L x (mvfderiv I f x u) := by
  have hp := hL.prodMk_space hf
  have hΦ := (hasFDerivAt_fst (𝕜 := 𝕜) (p := (L x, f x))).clm_apply
    (hasFDerivAt_snd (𝕜 := 𝕜) (p := (L x, f x)))
  have h := mvfderiv_comp_apply (g := fun q : (F₁ →L[𝕜] F₂) × F₁ ↦ q.1 q.2)
    (f := fun y ↦ (L y, f y)) x hΦ.differentiableAt.mdifferentiableAt hp u
  rw [mvfderiv_eq_fderiv, hΦ.fderiv] at h
  rw [show (fun y ↦ L y (f y)) = (fun q : (F₁ →L[𝕜] F₂) × F₁ ↦ q.1 q.2) ∘ (fun y ↦ (L y, f y))
    from rfl, h, add_comm]
  change _ = (mvfderiv I L x u, mvfderiv I f x u).1 (f x) +
    L x (mvfderiv I L x u, mvfderiv I f x u).2
  rw [← mvfderiv_prodMk_apply hL hf u]
  rfl

/-- **Differentiating a field of linear maps at a fixed vector**: `d (L · f₀) = (dL) f₀`. -/
theorem mvfderiv_clm_apply_const {L : M → F₁ →L[𝕜] F₂} (hL : MDiffAt L x) (f₀ : F₁)
    (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ L y f₀) x u = mvfderiv I L x u f₀ := by
  have h := mvfderiv_clm_apply hL (mdifferentiableAt_const (c := f₀)) u
  rw [mvfderiv_const] at h
  exact h.trans (by simp)

/-- **The chain rule for a scalar function of a scalar-valued function**: `d(g ∘ f) = g'(f) df`. -/
theorem mvfderiv_comp_apply_eq_deriv_mul {g : 𝕜 → 𝕜} {f : M → 𝕜}
    (hg : DifferentiableAt 𝕜 g (f x)) (hf : MDiffAt f x) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ g (f y)) x v = deriv g (f x) * mvfderiv I f x v := by
  have h : mvfderiv I (fun y ↦ g (f y)) x v = fderiv 𝕜 g (f x) (mvfderiv I f x v) := by
    rw [← mvfderiv_eq_fderiv]
    exact mvfderiv_comp_apply x hg.mdifferentiableAt hf v
  rw [h, fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]

end Calculus

section Inner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [PseudoInnerProductSpace ℝ W] {x : M}

/-- **Product rule for the pairing** of two maps into a pseudo-inner product space. -/
theorem PseudoInnerProductSpace.mvfderiv_inner_apply {f g : M → W} (hf : MDiffAt f x)
    (hg : MDiffAt g x) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ inner ℝ (f y) (g y)) x u =
      inner ℝ (mvfderiv I f x u) (g x) + inner ℝ (f x) (mvfderiv I g x u) := by
  let B : W →L[ℝ] W →L[ℝ] ℝ := innerSL (𝕜 := ℝ) (E := W)
  have hBf : MDiffAt (fun y ↦ B (f y)) x := B.differentiableAt.comp_mdifferentiableAt hf
  have hB : mvfderiv I (fun y ↦ B (f y)) x u = B (mvfderiv I f x u) := by
    have h := mvfderiv_comp_apply (g := B) (f := f) x B.differentiableAt.mdifferentiableAt hf u
    rw [mvfderiv_eq_fderiv, B.fderiv] at h
    exact h
  simp only [← PseudoInnerProductSpace.innerSL_apply (𝕜 := ℝ)]
  change mvfderiv I (fun y ↦ B (f y) (g y)) x u =
    B (mvfderiv I f x u) (g x) + B (f x) (mvfderiv I g x u)
  rw [mvfderiv_clm_apply hBf hg u, hB]

end Inner
