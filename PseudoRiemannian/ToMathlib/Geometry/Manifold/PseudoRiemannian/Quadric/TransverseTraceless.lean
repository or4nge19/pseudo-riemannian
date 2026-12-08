/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Quadric.Bilinear
public import PseudoRiemannian.ToMathlib.LinearAlgebra.BilinearForm.Trace
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-!
# Transverse-traceless tensors of axial type on a quadric

A symmetric field `h` of bilinear forms is **transverse-traceless** (TT) for a metric with
connection `∇` when it is trace-free and divergence-free, `tr_g h = 0` and `div h = 0`
(`CovariantDerivative.IsTransverseTraceless`). On a quadric `⟪ι, ι⟫ = c ≠ 0` of a pseudo-inner
product space `W`, isometrically immersed with its Levi-Civita connection, this file writes down
TT tensors of axial (odd-parity, vector) type that are supported in any prescribed band of a
height function, the closed-form construction behind compactly supported TT data on the round
three-sphere.

**Data.** An axis `e ∈ W`, with height `u = ⟪e, ι⟫`, and a linear family `𝒜 : W → so(W)` of
infinitesimal isometries which is traceless in its first slot, `tr (Z ↦ 𝒜 Z w) = 0`, and
annihilates the axis, `𝒜 e = 0 = 𝒜 Z e` (`PseudoRiemannian.IsAxialFamily`). The ambient field
`ξ(p) = 𝒜 p p` is orthogonal to `p` and to `e` (`IsAxialFamily.inner_apply_self`,
`IsAxialFamily.inner_apply_axis`). The wedge families `𝒜 Z = (a Z) ∧ b` are examples
(`PseudoRiemannian.isAxialFamily_axialWedge`); for `a = e₁ ⊗ e₁ - e₂ ⊗ e₂`, `b = e₃` and
`x = (p₁, p₂, p₃)`, `ξ = (p₁² - p₂²) e₃ - p₃ (p₁ e₁ - p₂ e₂) = x × ∇(x₁ x₂)`, which on the unit
`S²` is the `ℓ = 2` vector harmonic `ε_A^B D_B Y` of `Y = x₁ x₂`.

**The tensor.** For functions `F`, `Φ` of the height,
`T(p)(V, V') = F(u) (⟪e, V⟫ ⟪ξ, V'⟫ + ⟪ξ, V⟫ ⟪e, V'⟫) + Φ(u) (⟪𝒜 V p, V'⟫ + ⟪𝒜 V' p, V⟫)`
(`PseudoRiemannian.axialForm`), restricted to the quadric (`PseudoRiemannian.pullbackBilin`). On
tangent vectors the first bracket is `du ⊙ ξ♭`; by skewness the second is the symmetrized
ambient derivative `⟪dξ V, V'⟫ + ⟪V, dξ V'⟫`, that is, the Lie derivative of the metric along the
tangential part of `ξ` (this reading is not used). The restriction is trace-free for every `F`,
`Φ`, and its divergence is `div T = c⁻¹ ((cε - u²) F' - (n + 3) u F - u Φ' - (n + 2) Φ) ⟪ξ, dι ·⟫`,
`ε = ⟪e, e⟫`, in dimension `n` (`IsQuadricImmersion.divergenceBilin_pullbackBilin_axialForm`).
The computation is the Gauss formula for bilinear forms
(`IsQuadricImmersion.divergenceBilin_pullbackBilin`) and two traces over `W`: the traceless and
skew hypotheses kill every term except `ε F' ⟪ξ, ·⟫` and the normal terms.

**The seed.** For `ε ≠ 0` and any function `ψ`, the choice `F = c ψ + u (s ψ' - (n + 3) u ψ) /
((n + 1) ε)`, `Φ = s (s ψ' - (n + 3) u ψ) / ((n + 1) ε)`, `s = cε - u²`, makes the bracket vanish
identically (`PseudoRiemannian.axialRadial`, `axialAngular`, `axialRadial_bracket`): the tensor
is TT for every `C²` seed, and vanishes wherever `ψ` and `ψ'` do, so a bump `ψ` gives a TT tensor
supported in a band of heights. On the tangential part `e^⊤ = e - (u / c) ι` of the axis, the
gradient of the height, `T(e^⊤, e^⊤) = 0` and `T(e^⊤, w) = s ψ ⟪ξ, dι w⟫`
(`IsAxialFamily.axialForm_apply_tangential_tangential`, `IsAxialFamily.axialForm_apply_tangential`,
`axialRadial_sub_axialAngular`). On the round three-sphere `dχ² + sin²χ q` with `u = cos χ` these
are the components `T_χχ = 0` and `T_χA = f X_A` of an axial TT tensor in polar coordinates, with
`T_AB = h X_AB` forced by the divergence.

## Main definitions

* `CovariantDerivative.IsTransverseTraceless cov h`: `h` is symmetric, trace-free and
  divergence-free.
* `PseudoRiemannian.IsAxialFamily e 𝒜`: the hypotheses on `𝒜`.
* `PseudoRiemannian.axialForm e 𝒜 F Φ`: the ambient symmetric form.
* `PseudoRiemannian.axialWedge a b`: the wedge family `(a Z) ∧ b`.
* `PseudoRiemannian.axialRadial`, `axialAngular`: the coefficients `F`, `Φ` of a seed.

## Main statements

* `PseudoRiemannian.isAxialFamily_axialWedge`: wedge families are axial.
* `PseudoRiemannian.IsAxialFamily.axialForm_apply_tangential`,
  `IsAxialFamily.axialForm_apply_tangential_tangential`: the components on the tangential axis.
* `PseudoRiemannian.contDiff_axialForm`, `fderiv_axialForm_apply`: regularity and derivative.
* `PseudoRiemannian.IsAxialFamily.metricTrace_axialForm`,
  `IsAxialFamily.metricTrace_fderiv_axialForm`: the two ambient traces.
* `PseudoRiemannian.IsQuadricImmersion.metricTrace_pullbackBilin_axialForm`: **trace-free**.
* `PseudoRiemannian.IsQuadricImmersion.divergenceBilin_pullbackBilin_axialForm`: **the
  divergence**.
* `PseudoRiemannian.axialRadial_bracket`: the seed solves the TT equation identically.
* `PseudoRiemannian.IsQuadricImmersion.isTransverseTraceless_axialForm`: **for every `C²` seed
  the restricted tensor is TT**.
* `PseudoRiemannian.pullbackBilin_axialForm_eq_zero`, `contMDiff_pullbackBilin_axialForm`,
  `IsQuadricImmersion.pullbackBilin_axialForm_ne_zero`: support in the band of the seed,
  smoothness, and nonvanishing where the seed, `s` and `ξ` are nonzero.

## References

* James W. York, Jr., *Covariant decompositions of symmetric tensors in the theory of
  gravitation*, Ann. Inst. H. Poincaré A 21 (1974) 319.
* Hideo Kodama and Akihiro Ishibashi, *A master equation for gravitational perturbations of
  maximally symmetric black holes in higher dimensions*, Prog. Theor. Phys. 110 (2003) 701
  (vector-type harmonics and perturbations).
-/

open Bundle NormedSpace PseudoInnerProductSpace CovariantDerivative
open scoped Manifold ContDiff Topology

/-! ### Transverse-traceless fields -/

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]

@[expose] public section

/-- **A transverse-traceless field** of bilinear forms for the metric and the connection `cov`:
symmetric, trace-free and divergence-free (York's TT tensors). -/
structure IsTransverseTraceless (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : Prop where
  /-- The field is symmetric. -/
  symm : ∀ x u v, h x u v = h x v u
  /-- The field is trace-free, `tr_g h = 0`. -/
  metricTrace_eq_zero : ∀ x, metricTrace (h x) = 0
  /-- The field is divergence-free, `div h = 0`. -/
  divergenceBilin_eq_zero : ∀ x, cov.divergenceBilin h x = 0

end

end CovariantDerivative

namespace PseudoRiemannian

/-! ### The ambient form -/

section Ambient

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [PseudoInnerProductSpace ℝ W]

@[expose] public section

/-- **A linear family of infinitesimal isometries adapted to an axis** `e`: each `𝒜 Z` is
skew-adjoint, the contraction `Z ↦ 𝒜 Z w` is traceless, and `e` is annihilated in both slots.
The ambient field `ξ(p) = 𝒜 p p` is then orthogonal to `p` and to `e`. -/
structure IsAxialFamily (e : W) (𝒜 : W →L[ℝ] W →L[ℝ] W) : Prop where
  /-- Each `𝒜 Z` is skew-adjoint. -/
  inner_apply_left : ∀ Z V V', inner ℝ (𝒜 Z V) V' = -inner ℝ V (𝒜 Z V')
  /-- The contraction of the first slot with the output is zero. -/
  trace_flip : ∀ w, LinearMap.trace ℝ W (𝒜.flip w : W →ₗ[ℝ] W) = 0
  /-- The axis generates nothing. -/
  apply_axis : 𝒜 e = 0
  /-- Every generator fixes the axis. -/
  apply_apply_axis : ∀ Z, 𝒜 Z e = 0

/-- **The axial form** of an axis `e`, a family `𝒜` and two functions `F`, `Φ` of the height
`⟪e, p⟫`: `F (e♭ ⊙ ξ♭) + Φ (⟪𝒜 · p, ·⟫ + ⟪𝒜 · p, ·⟫ᵀ)`, with `ξ = 𝒜 p p`
(`axialForm_apply`). -/
noncomputable def axialForm (e : W) (𝒜 : W →L[ℝ] W →L[ℝ] W) (F Φ : ℝ → ℝ) (p : W) :
    W →L[ℝ] W →L[ℝ] ℝ :=
  F (inner ℝ e p) • ((innerSL (𝕜 := ℝ) e).smulRight (innerSL (𝕜 := ℝ) (𝒜 p p)) +
      (innerSL (𝕜 := ℝ) (𝒜 p p)).smulRight (innerSL (𝕜 := ℝ) e)) +
    Φ (inner ℝ e p) • ((innerSL : W →L[ℝ] W →L[ℝ] ℝ) ∘L 𝒜.flip p +
      ((innerSL : W →L[ℝ] W →L[ℝ] ℝ) ∘L 𝒜.flip p).flip)

/-- **Rotation generators in planes `(a Z) ∧ b`**: `𝒜 Z V = ⟪a Z, V⟫ b - ⟪b, V⟫ a Z`, an axial
family when `a b = 0`, `tr a = 0` and `a`, `b` avoid the axis (`isAxialFamily_axialWedge`). For
`a = e₁ ⊗ e₁ - e₂ ⊗ e₂` and `b = e₃` the field `ξ(p) = 𝒜 p p` is `x × ∇(x₁ x₂)`. -/
noncomputable def axialWedge (a : W →L[ℝ] W) (b : W) : W →L[ℝ] W →L[ℝ] W :=
  (ContinuousLinearMap.smulRightL ℝ W W).flip b ∘L (innerSL : W →L[ℝ] W →L[ℝ] ℝ) ∘L a -
    ContinuousLinearMap.smulRightL ℝ W W (innerSL (𝕜 := ℝ) b) ∘L a

/-- **The radial coefficient of a seed** `ψ`: `F = c ψ + u (s ψ' - (n + 3) u ψ) / ((n + 1) ε)`
with `s = cε - u²`, on a quadric `⟪ι, ι⟫ = c` of dimension `n` with `⟪e, e⟫ = ε`. -/
noncomputable def axialRadial (c ε : ℝ) (n : ℕ) (ψ : ℝ → ℝ) (u : ℝ) : ℝ :=
  c * ψ u + u * ((c * ε - u ^ 2) * deriv ψ u - (n + 3) * u * ψ u) / ((n + 1) * ε)

/-- **The angular coefficient of a seed** `ψ`: `Φ = s (s ψ' - (n + 3) u ψ) / ((n + 1) ε)` with
`s = cε - u²`. -/
noncomputable def axialAngular (c ε : ℝ) (n : ℕ) (ψ : ℝ → ℝ) (u : ℝ) : ℝ :=
  (c * ε - u ^ 2) * ((c * ε - u ^ 2) * deriv ψ u - (n + 3) * u * ψ u) / ((n + 1) * ε)

end

public section

variable {e : W} {𝒜 : W →L[ℝ] W →L[ℝ] W} {F Φ : ℝ → ℝ}

@[simp]
theorem axialForm_apply (e : W) (𝒜 : W →L[ℝ] W →L[ℝ] W) (F Φ : ℝ → ℝ) (p V V' : W) :
    axialForm e 𝒜 F Φ p V V' =
      F (inner ℝ e p) * (inner ℝ e V * inner ℝ (𝒜 p p) V' + inner ℝ (𝒜 p p) V * inner ℝ e V') +
        Φ (inner ℝ e p) * (inner ℝ (𝒜 V p) V' + inner ℝ (𝒜 V' p) V) := by
  have hip (a b : W) : (innerSL : W →L[ℝ] W →L[ℝ] ℝ) a b = inner ℝ a b := innerSL_apply a b
  simp only [axialForm, add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, smul_eq_mul, hip]

/-- The axial form is symmetric. -/
theorem axialForm_comm (e : W) (𝒜 : W →L[ℝ] W →L[ℝ] W) (F Φ : ℝ → ℝ) (p V V' : W) :
    axialForm e 𝒜 F Φ p V V' = axialForm e 𝒜 F Φ p V' V := by
  simp only [axialForm_apply]
  ring

/-- **The axial form vanishes where both coefficients do.** -/
theorem axialForm_eq_zero {p : W} (hF : F (inner ℝ e p) = 0) (hΦ : Φ (inner ℝ e p) = 0) :
    axialForm e 𝒜 F Φ p = 0 := by
  ext V V'
  simp [hF, hΦ]

namespace IsAxialFamily

variable (h : IsAxialFamily e 𝒜)
include h

theorem inner_apply_self (Z V : W) : inner ℝ (𝒜 Z V) V = 0 := by
  have h1 := h.inner_apply_left Z V V
  rw [PseudoInnerProductSpace.inner_comm V] at h1
  linarith

/-- `ξ` and every `𝒜 Z V` are orthogonal to the axis. -/
theorem inner_apply_axis (Z V : W) : inner ℝ (𝒜 Z V) e = 0 := by
  rw [h.inner_apply_left, h.apply_apply_axis, PseudoInnerProductSpace.inner_zero_right, neg_zero]

theorem inner_axis_apply (Z V : W) : inner ℝ e (𝒜 Z V) = 0 := by
  rw [PseudoInnerProductSpace.inner_comm, h.inner_apply_axis]

/-- Each generator is traceless, being skew-adjoint. -/
theorem trace_apply [FiniteDimensional ℝ W] (Z : W) :
    LinearMap.trace ℝ W (𝒜 Z : W →ₗ[ℝ] W) = 0 :=
  LinearMap.IsSkewAdjoint.trace_eq_zero
    (isSkewAdjoint_toBilinForm_iff.mpr fun V V' ↦ h.inner_apply_left Z V V')
    toBilinForm_nondegenerate (by norm_num)

end IsAxialFamily

/-! ### Wedge families -/

theorem axialWedge_apply (a : W →L[ℝ] W) (b Z V : W) :
    axialWedge a b Z V = inner ℝ (a Z) V • b - inner ℝ b V • a Z := by
  have hip (x y : W) : (innerSL : W →L[ℝ] W →L[ℝ] ℝ) x y = inner ℝ x y := innerSL_apply x y
  simp [axialWedge, hip]

/-- **Wedge families are axial**: `(a Z) ∧ b` is skew-adjoint, its contraction has trace
`⟪w, a b⟫ - ⟪b, w⟫ tr a = 0`, and it annihilates an axis `e` with `a e = 0`, `a Z ⊥ e`, `b ⊥ e`. -/
theorem isAxialFamily_axialWedge [FiniteDimensional ℝ W] {a : W →L[ℝ] W} {b e : W}
    (hab : a b = 0) (htr : LinearMap.trace ℝ W (a : W →ₗ[ℝ] W) = 0) (hae : a e = 0)
    (hea : ∀ Z, inner ℝ (a Z) e = 0) (hbe : inner ℝ b e = 0) :
    IsAxialFamily e (axialWedge a b) where
  inner_apply_left Z V V' := by
    simp only [axialWedge_apply, PseudoInnerProductSpace.inner_sub_left,
      PseudoInnerProductSpace.inner_sub_right, PseudoInnerProductSpace.real_inner_smul_left,
      PseudoInnerProductSpace.inner_smul_right]
    rw [PseudoInnerProductSpace.inner_comm V b, PseudoInnerProductSpace.inner_comm V (a Z)]
    ring
  trace_flip w := by
    have hL : ((axialWedge a b).flip w : W →ₗ[ℝ] W) =
        ((innerSL (𝕜 := ℝ) w).toLinearMap ∘ₗ (a : W →ₗ[ℝ] W)).smulRight b -
          inner ℝ b w • (a : W →ₗ[ℝ] W) := by
      ext Z
      simp [axialWedge_apply, PseudoInnerProductSpace.inner_comm w]
    rw [hL, map_sub, map_smul, LinearMap.trace_smulRight, htr]
    simp [hab]
  apply_axis := by
    ext V
    simp [axialWedge_apply, hae]
  apply_apply_axis Z := by
    simp [axialWedge_apply, hea, hbe]

/-! ### Components on the tangential axis -/

/-- The `T(e^⊤, ·)` coefficient of a seed: `(s F - u Φ) / c = s ψ`. -/
theorem axialRadial_sub_axialAngular {c ε : ℝ} (hε : ε ≠ 0) (n : ℕ) (ψ : ℝ → ℝ) (u : ℝ) :
    (c * ε - u ^ 2) * axialRadial c ε n ψ u - u * axialAngular c ε n ψ u =
      c * ((c * ε - u ^ 2) * ψ u) := by
  have hN : ((n : ℝ) + 1) * ε ≠ 0 := mul_ne_zero (by positivity) hε
  simp only [axialRadial, axialAngular]
  field_simp
  ring

/-- **The axial form on the tangential axis** `e^⊤ = e - (u / c) p`: `T(e^⊤, w)` is
`((cε - u²) F - u Φ) / c · ⟪ξ, w⟫`, the polar components `T_χA` (`e^⊤` is the gradient of the
height on the quadric `⟪p, p⟫ = c`). -/
theorem IsAxialFamily.axialForm_apply_tangential (hA : IsAxialFamily e 𝒜) {c : ℝ} (hc : c ≠ 0)
    (p w : W) :
    axialForm e 𝒜 F Φ p (e - (inner ℝ e p / c) • p) w =
      ((c * inner ℝ e e - inner ℝ e p ^ 2) * F (inner ℝ e p) - inner ℝ e p * Φ (inner ℝ e p)) /
        c * inner ℝ (𝒜 p p) w := by
  simp only [axialForm_apply, map_sub, map_smul, sub_apply, smul_apply, hA.apply_axis,
    zero_apply, PseudoInnerProductSpace.inner_zero_left, hA.inner_apply_axis, hA.inner_apply_self,
    smul_eq_mul]
  field_simp
  ring

/-- **The axial form vanishes on the tangential axis twice**, `T(e^⊤, e^⊤) = 0`: the
polar component `T_χχ = 0`. -/
theorem IsAxialFamily.axialForm_apply_tangential_tangential (hA : IsAxialFamily e 𝒜) {c : ℝ}
    (hc : c ≠ 0) (p : W) :
    axialForm e 𝒜 F Φ p (e - (inner ℝ e p / c) • p) (e - (inner ℝ e p / c) • p) = 0 := by
  rw [hA.axialForm_apply_tangential hc, PseudoInnerProductSpace.inner_sub_right,
    PseudoInnerProductSpace.inner_smul_right, hA.inner_apply_axis, hA.inner_apply_self]
  ring


/-! ### Regularity and derivative -/

variable [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ W] in
/-- `⟪f, g⟫` is `C^k` for `C^k` maps into `W`. -/
theorem contDiff_inner_comp {k : ℕ∞ω} {f g : W → W} (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g) :
    ContDiff ℝ k (fun q ↦ inner ℝ (f q) (g q)) := by
  have hip (a b : W) : (innerSL : W →L[ℝ] W →L[ℝ] ℝ) a b = inner ℝ a b := innerSL_apply a b
  have := (((innerSL : W →L[ℝ] W →L[ℝ] ℝ).contDiff.comp hf).clm_apply hg)
  simpa only [Function.comp_def, hip] using this

/-- **The axial form is `C^k`** for `C^k` coefficients. -/
theorem contDiff_axialForm {k : ℕ∞ω} (hF : ContDiff ℝ k F) (hΦ : ContDiff ℝ k Φ) :
    ContDiff ℝ k (axialForm e 𝒜 F Φ) := by
  refine contDiff_clm_apply_iff.mpr fun V ↦ contDiff_clm_apply_iff.mpr fun V' ↦ ?_
  simp only [axialForm_apply]
  have hu : ContDiff ℝ k (fun q ↦ inner ℝ e q) := contDiff_inner_comp contDiff_const contDiff_id
  have hQ : ContDiff ℝ k (fun q ↦ 𝒜 q q) := 𝒜.contDiff.clm_apply contDiff_id
  have hL (Y : W) : ContDiff ℝ k (fun q ↦ 𝒜 Y q) := (𝒜 Y).contDiff
  exact ((hF.comp hu).mul ((contDiff_const.mul (contDiff_inner_comp hQ contDiff_const)).add
    ((contDiff_inner_comp hQ contDiff_const).mul contDiff_const))).add
    ((hΦ.comp hu).mul ((contDiff_inner_comp (hL V) contDiff_const).add
      (contDiff_inner_comp (hL V') contDiff_const)))

/-- **The derivative of the axial form**, evaluated: with `u = ⟪e, p⟫` and
`dξ(Z) = 𝒜 Z p + 𝒜 p Z`, `DT(Z)(V, V')` is `F'(u) ⟪e, Z⟫ (e ⊙ ξ)(V, V') + F(u) (e ⊙ dξ(Z))(V, V')`
plus `Φ'(u) ⟪e, Z⟫ (⟪𝒜 V p, V'⟫ + ⟪𝒜 V' p, V⟫) + Φ(u) (⟪𝒜 V Z, V'⟫ + ⟪𝒜 V' Z, V⟫)`. -/
theorem fderiv_axialForm_apply (hF : ContDiff ℝ 1 F) (hΦ : ContDiff ℝ 1 Φ) (p Z V V' : W) :
    fderiv ℝ (axialForm e 𝒜 F Φ) p Z V V' =
      deriv F (inner ℝ e p) * inner ℝ e Z *
          (inner ℝ e V * inner ℝ (𝒜 p p) V' + inner ℝ (𝒜 p p) V * inner ℝ e V') +
        F (inner ℝ e p) * (inner ℝ e V * inner ℝ (𝒜 Z p + 𝒜 p Z) V' +
          inner ℝ (𝒜 Z p + 𝒜 p Z) V * inner ℝ e V') +
        deriv Φ (inner ℝ e p) * inner ℝ e Z * (inner ℝ (𝒜 V p) V' + inner ℝ (𝒜 V' p) V) +
        Φ (inner ℝ e p) * (inner ℝ (𝒜 V Z) V' + inner ℝ (𝒜 V' Z) V) := by
  have hd : DifferentiableAt ℝ (axialForm e 𝒜 F Φ) p :=
    (contDiff_axialForm hF hΦ).differentiable one_ne_zero p
  have hev : fderiv ℝ (axialForm e 𝒜 F Φ) p Z V V' =
      fderiv ℝ (fun q ↦ axialForm e 𝒜 F Φ q V V') p Z := by
    have h1 := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const V p)).clm_apply
      (hasFDerivAt_const V' p)
    rw [h1.fderiv]
    simp
  rw [hev]
  set ip : W →L[ℝ] W →L[ℝ] ℝ := innerSL
  have hip (a b : W) : ip a b = inner ℝ a b := innerSL_apply (𝕜 := ℝ) a b
  have hℓ : HasFDerivAt (fun q ↦ inner ℝ e q) (ip e) p := by
    have h1 : (fun q ↦ inner ℝ e q) = ⇑(ip e) := funext fun q ↦ (hip e q).symm
    rw [h1]
    exact (ip e).hasFDerivAt
  have hFu : HasFDerivAt (fun q ↦ F (inner ℝ e q)) (deriv F (inner ℝ e p) • ip e) p :=
    ((hF.differentiable one_ne_zero _).hasDerivAt).comp_hasFDerivAt p hℓ
  have hΦu : HasFDerivAt (fun q ↦ Φ (inner ℝ e q)) (deriv Φ (inner ℝ e p) • ip e) p :=
    ((hΦ.differentiable one_ne_zero _).hasDerivAt).comp_hasFDerivAt p hℓ
  have hQ : HasFDerivAt (fun q ↦ 𝒜 q q)
      (𝒜.precompR W p (ContinuousLinearMap.id ℝ W) +
        𝒜.precompL W (ContinuousLinearMap.id ℝ W) p) p :=
    𝒜.hasFDerivAt_of_bilinear (hasFDerivAt_id p) (hasFDerivAt_id p)
  have hQY (Y : W) : HasFDerivAt (fun q ↦ inner ℝ (𝒜 q q) Y)
      ((ip.flip Y).comp (𝒜.precompR W p (ContinuousLinearMap.id ℝ W) +
        𝒜.precompL W (ContinuousLinearMap.id ℝ W) p)) p := by
    have h1 : (fun q ↦ inner ℝ (𝒜 q q) Y) = (ip.flip Y) ∘ (fun q ↦ 𝒜 q q) :=
      funext fun q ↦ (hip _ Y).symm
    rw [h1]
    exact (ip.flip Y).hasFDerivAt.comp p hQ
  have hAY (X Y : W) : HasFDerivAt (fun q ↦ inner ℝ (𝒜 X q) Y) ((ip.flip Y).comp (𝒜 X)) p := by
    have h1 : (fun q ↦ inner ℝ (𝒜 X q) Y) = ⇑((ip.flip Y).comp (𝒜 X)) :=
      funext fun q ↦ (hip _ Y).symm
    rw [h1]
    exact ((ip.flip Y).comp (𝒜 X)).hasFDerivAt
  have H : HasFDerivAt (fun q ↦ F (inner ℝ e q) *
      (inner ℝ e V * inner ℝ (𝒜 q q) V' + inner ℝ (𝒜 q q) V * inner ℝ e V') +
        Φ (inner ℝ e q) * (inner ℝ (𝒜 V q) V' + inner ℝ (𝒜 V' q) V)) _ p :=
    (hFu.mul (((hQY V').const_mul (inner ℝ e V)).add
      ((hQY V).mul_const (inner ℝ e V')))).add (hΦu.mul ((hAY V V').add (hAY V' V)))
  have hfun : (fun q ↦ axialForm e 𝒜 F Φ q V V') = fun q ↦
      F (inner ℝ e q) * (inner ℝ e V * inner ℝ (𝒜 q q) V' + inner ℝ (𝒜 q q) V * inner ℝ e V') +
        Φ (inner ℝ e q) * (inner ℝ (𝒜 V q) V' + inner ℝ (𝒜 V' q) V) :=
    funext fun q ↦ axialForm_apply e 𝒜 F Φ q V V'
  rw [hfun, H.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.precompR_apply,
    ContinuousLinearMap.precompL_apply, ContinuousLinearMap.id_apply, hip,
    PseudoInnerProductSpace.inner_add_left, Pi.add_apply, ContinuousLinearMap.compL_apply]
  ring

namespace IsAxialFamily

variable (h : IsAxialFamily e 𝒜)
include h

/-- **The axial form is trace-free in `W`**: the first part pairs `e` with `ξ ⊥ e`, the second is
twice the trace of `Z ↦ 𝒜 Z p`. -/
theorem metricTrace_axialForm (p : W) : metricTrace (axialForm e 𝒜 F Φ p) = 0 := by
  set ip : W →L[ℝ] W →L[ℝ] ℝ := innerSL
  have hip (a b : W) : ip a b = inner ℝ a b := innerSL_apply (𝕜 := ℝ) a b
  have hsharp (a : W) : sharpL W (ip a) = a := sharpL_innerSL a
  have hflip : metricTrace (ip ∘L 𝒜.flip p).flip = metricTrace (ip ∘L 𝒜.flip p) :=
    metricTrace_eq_of_apply_eq fun _ _ ↦ rfl
  have h1 : axialForm e 𝒜 F Φ p = F (inner ℝ e p) • ((ip e).smulRight (ip (𝒜 p p)) +
      (ip (𝒜 p p)).smulRight (ip e)) + Φ (inner ℝ e p) • (ip ∘L 𝒜.flip p + (ip ∘L 𝒜.flip p).flip) :=
    rfl
  rw [h1, metricTrace_add, metricTrace_smul, metricTrace_smul, metricTrace_add, metricTrace_add,
    metricTrace_smulRight, metricTrace_smulRight, hflip, metricTrace_innerSL_comp, h.trace_flip,
    hsharp, hsharp, hip, hip, h.inner_axis_apply, h.inner_apply_axis]
  ring

/-- **The trace of the derivative of the axial form**, contracting the derivative slot with the
last slot: `tr (Z, Z' ↦ DT(Z)(V, Z')) = F'(u) ε ⟪ξ, V⟫`. The skew and traceless hypotheses kill the
other terms; the transpose `(Z, Z') ↦ ⟪𝒜 Z' Z, V⟫` traces to `-tr (Z ↦ 𝒜 Z V) = 0`. -/
theorem metricTrace_fderiv_axialForm (hF : ContDiff ℝ 1 F) (hΦ : ContDiff ℝ 1 Φ) (p V : W)
    {k : W →L[ℝ] W →L[ℝ] ℝ} (hk : ∀ Z Z', k Z Z' = fderiv ℝ (axialForm e 𝒜 F Φ) p Z V Z') :
    metricTrace k = deriv F (inner ℝ e p) * inner ℝ e e * inner ℝ (𝒜 p p) V := by
  set ip : W →L[ℝ] W →L[ℝ] ℝ := innerSL
  have hip (a b : W) : ip a b = inner ℝ a b := innerSL_apply (𝕜 := ℝ) a b
  have hsharp (a : W) : sharpL W (ip a) = a := sharpL_innerSL a
  set u := inner ℝ e p
  set DQ : W →L[ℝ] W := 𝒜.flip p + 𝒜 p
  set K : W →L[ℝ] W →L[ℝ] ℝ := ((ContinuousLinearMap.compL ℝ W W ℝ (ip V)) ∘L 𝒜).flip
  have hK : metricTrace K = 0 := by
    have h1 : metricTrace K = metricTrace ((ContinuousLinearMap.compL ℝ W W ℝ (ip V)) ∘L 𝒜) :=
      metricTrace_eq_of_apply_eq fun _ _ ↦ rfl
    have h2 : (ContinuousLinearMap.compL ℝ W W ℝ (ip V)) ∘L 𝒜 = (-1 : ℝ) • (ip ∘L 𝒜.flip V) := by
      ext Z' Z
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply, smul_apply,
        ContinuousLinearMap.flip_apply, hip, smul_eq_mul]
      rw [h.inner_apply_left]
      ring
    rw [h1, h2, metricTrace_smul, metricTrace_innerSL_comp, h.trace_flip, mul_zero]
  have hkeq : k = deriv F u • (ip e).smulRight
        (inner ℝ e V • ip (𝒜 p p) + inner ℝ (𝒜 p p) V • ip e) +
      F u • (inner ℝ e V • (ip ∘L DQ) + (ip V ∘L DQ).smulRight (ip e)) +
      deriv Φ u • (ip e).smulRight (ip (𝒜 V p) + ip V ∘L 𝒜.flip p) +
      Φ u • (ip ∘L 𝒜 V + K) := by
    ext Z Z'
    rw [hk, fderiv_axialForm_apply hF hΦ]
    simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply, hip, DQ, K, u,
      PseudoInnerProductSpace.inner_add_left, PseudoInnerProductSpace.inner_add_right]
    rw [PseudoInnerProductSpace.inner_comm V (𝒜 Z p), PseudoInnerProductSpace.inner_comm V (𝒜 p Z),
      PseudoInnerProductSpace.inner_comm V (𝒜 Z' p), PseudoInnerProductSpace.inner_comm V (𝒜 Z' Z)]
    ring
  rw [hkeq, metricTrace_add, metricTrace_add, metricTrace_add, metricTrace_smul, metricTrace_smul,
    metricTrace_smul, metricTrace_smul, metricTrace_smulRight, metricTrace_smulRight,
    metricTrace_add, metricTrace_smul, metricTrace_smulRight, metricTrace_innerSL_comp,
    metricTrace_add, metricTrace_innerSL_comp, hK]
  simp only [DQ, ContinuousLinearMap.toLinearMap_add, h.trace_flip, h.trace_apply,
    map_add, map_smul, hsharp, hip, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, h.apply_axis, h.apply_apply_axis, zero_apply,
    PseudoInnerProductSpace.inner_zero_right, PseudoInnerProductSpace.inner_smul_right,
    PseudoInnerProductSpace.inner_add_right, inner_sharpL_right, add_apply]
  rw [h.inner_axis_apply, h.inner_axis_apply]
  ring

end IsAxialFamily


/-! ### The seed -/

/-- **The seed solves the TT equation identically**:
`(cε - u²) F' - (n + 3) u F - u Φ' - (n + 2) Φ = 0` for `F = axialRadial`, `Φ = axialAngular`
and any `C²` seed, when `ε ≠ 0`. Writing `P = (s F - u Φ) / c = s ψ`, the equation reads
`s P' - (n + 1) u P = (n + 1) ε Φ`, which defines `Φ`. -/
theorem axialRadial_bracket {c ε : ℝ} (hε : ε ≠ 0) (n : ℕ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (u : ℝ) :
    (c * ε - u ^ 2) * deriv (axialRadial c ε n ψ) u - (n + 3) * u * axialRadial c ε n ψ u -
      u * deriv (axialAngular c ε n ψ) u - (n + 2) * axialAngular c ε n ψ u = 0 := by
  have h1 : ∀ t, HasDerivAt ψ (deriv ψ t) t :=
    fun t ↦ ((hψ.differentiable (by norm_num)) t).hasDerivAt
  have hd : ContDiff ℝ 1 (deriv ψ) := (contDiff_succ_iff_deriv.mp hψ).2.2
  have h2 : ∀ t, HasDerivAt (deriv ψ) (deriv (deriv ψ) t) t :=
    fun t ↦ ((hd.differentiable one_ne_zero) t).hasDerivAt
  have hN : ((n : ℝ) + 1) * ε ≠ 0 := mul_ne_zero (by positivity) hε
  have hs : HasDerivAt (fun t ↦ c * ε - t ^ 2) (-(2 * u)) u := by
    simpa using ((hasDerivAt_pow 2 u).const_sub (c * ε))
  have ht : HasDerivAt (fun t ↦ ((n : ℝ) + 3) * t) ((n : ℝ) + 3) u := by
    simpa using (hasDerivAt_id u).const_mul ((n : ℝ) + 3)
  have hX : HasDerivAt (fun t ↦ (c * ε - t ^ 2) * deriv ψ t - (n + 3) * t * ψ t)
      ((-(2 * u)) * deriv ψ u + (c * ε - u ^ 2) * deriv (deriv ψ) u -
        (((n : ℝ) + 3) * ψ u + (n + 3) * u * deriv ψ u)) u := by
    convert (hs.mul (h2 u)).sub (ht.mul (h1 u)) using 1
  have hF := ((h1 u).const_mul c).add (((hasDerivAt_id u).mul hX).div_const ((n + 1) * ε))
  have hΦ := (hs.mul hX).div_const (((n : ℝ) + 1) * ε)
  have eF : deriv (axialRadial c ε n ψ) u = _ := hF.deriv
  have eΦ : deriv (axialAngular c ε n ψ) u = _ := hΦ.deriv
  rw [eF, eΦ]
  simp only [axialRadial, axialAngular, id]
  field_simp
  ring

omit [FiniteDimensional ℝ W] in
/-- **The axial form of a seed vanishes where the seed and its derivative do.** -/
theorem axialForm_eq_zero_of_seed {c ε : ℝ} {n : ℕ} {ψ : ℝ → ℝ} {p : W}
    (hψ : ψ (inner ℝ e p) = 0) (hψ' : deriv ψ (inner ℝ e p) = 0) :
    axialForm e 𝒜 (axialRadial c ε n ψ) (axialAngular c ε n ψ) p = 0 :=
  axialForm_eq_zero (by simp [axialRadial, hψ, hψ']) (by simp [axialAngular, hψ, hψ'])

/-- **The seed coefficients are `C^k`** for a `C^(k+1)` seed. -/
theorem contDiff_axialRadial {c ε : ℝ} {n : ℕ} {k : ℕ∞ω} {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ (k + 1) ψ) : ContDiff ℝ k (axialRadial c ε n ψ) := by
  have hd : ContDiff ℝ k (deriv ψ) := hψ.deriv'
  have h0 : ContDiff ℝ k ψ := hψ.of_le le_self_add
  unfold axialRadial
  fun_prop

theorem contDiff_axialAngular {c ε : ℝ} {n : ℕ} {k : ℕ∞ω} {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ (k + 1) ψ) : ContDiff ℝ k (axialAngular c ε n ψ) := by
  have hd : ContDiff ℝ k (deriv ψ) := hψ.deriv'
  have h0 : ContDiff ℝ k ψ := hψ.of_le le_self_add
  unfold axialAngular
  fun_prop

end

end Ambient

/-! ### Restrictions along any map -/

section Restriction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [PseudoInnerProductSpace ℝ W]
  {ι : M → W} {e : W} {𝒜 : W →L[ℝ] W →L[ℝ] W} {c ε : ℝ} {m : ℕ} {ψ : ℝ → ℝ}

public section

/-- **The restricted tensor of a seed vanishes where the seed and its derivative do.** -/
theorem pullbackBilin_axialForm_eq_zero {x : M} (hψ : ψ (inner ℝ e (ι x)) = 0)
    (hψ' : deriv ψ (inner ℝ e (ι x)) = 0) :
    pullbackBilin I ι (axialForm e 𝒜 (axialRadial c ε m ψ) (axialAngular c ε m ψ) ∘ ι) x = 0 := by
  ext u v
  simp [Function.comp_apply, axialForm_eq_zero_of_seed (𝒜 := 𝒜) (c := c) (ε := ε) (n := m) hψ hψ']

/-- **The restricted tensor of a smooth seed along a smooth map is smooth.** -/
theorem contMDiff_pullbackBilin_axialForm [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]
    [IsManifold I ∞ M] (hι : ContMDiff I 𝓘(ℝ, W) ∞ ι) (hψ : ContDiff ℝ ∞ ψ) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x
        (pullbackBilin I ι
          (axialForm e 𝒜 (axialRadial c ε m ψ) (axialAngular c ε m ψ) ∘ ι) x)) := by
  have hψ' : ContDiff ℝ (∞ + 1) ψ := by simpa using hψ
  have hT := contDiff_axialForm (e := e) (𝒜 := 𝒜)
    (contDiff_axialRadial (c := c) (ε := ε) (n := m) hψ')
    (contDiff_axialAngular (c := c) (ε := ε) (n := m) hψ')
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  exact contMDiff_pullbackBilin (hι.of_le (by simp)) (hT.comp_contMDiff (hι.of_le (by simp)))

end

end Restriction

/-! ### The restriction to a quadric -/

namespace IsQuadricImmersion

attribute [local instance] tangentPseudoInnerProductSpace

public section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [PseudoInnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] {n : ℕ∞ω} {c : ℝ} [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  {ι : C^1⟮I, M; 𝓘(ℝ, W), W⟯} {e : W} {𝒜 : W →L[ℝ] W →L[ℝ] W} {F Φ : ℝ → ℝ}

/-- **The restricted axial form is trace-free**, for every `F` and `Φ`: the ambient trace vanishes
(`IsAxialFamily.metricTrace_axialForm`) and so does the normal term `T(ι, ι)`. -/
theorem metricTrace_pullbackBilin_axialForm (hι : IsIsometricImmersion ι)
    (h : IsQuadricImmersion I n ι c) (hA : IsAxialFamily e 𝒜) (x : M) :
    metricTrace (pullbackBilin I ι (axialForm e 𝒜 F Φ ∘ ι) x) = 0 := by
  rw [h.metricTrace_pullbackBilin hι, Function.comp_apply, hA.metricTrace_axialForm,
    axialForm_apply, hA.inner_apply_self]
  ring

omit [FiniteDimensional ℝ W] [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)] in
/-- **The restricted tensor of a seed is nonzero** where the seed is, away from the poles
`s = cε - u² = 0` of the height and from the zeros of `ξ`: on the tangential axis `e^⊤` and on
`ξ` itself it takes the value `s ψ(u) ⟪ξ, ξ⟫`. -/
theorem pullbackBilin_axialForm_ne_zero (h : IsQuadricImmersion I n ι c) (hA : IsAxialFamily e 𝒜)
    (hε : inner ℝ e e ≠ 0) {m : ℕ} {ψ : ℝ → ℝ} {x : M} (hψ : ψ (inner ℝ e (ι x)) ≠ 0)
    (hs : c * inner ℝ e e - inner ℝ e (ι x) ^ 2 ≠ 0)
    (hξ : inner ℝ (𝒜 (ι x) (ι x)) (𝒜 (ι x) (ι x)) ≠ 0) :
    pullbackBilin I ι (axialForm e 𝒜 (axialRadial c (inner ℝ e e) m ψ)
      (axialAngular c (inner ℝ e e) m ψ) ∘ ι) x ≠ 0 := by
  have hc := h.ne_zero
  obtain ⟨a, ha⟩ := h.exists_mvfderiv_eq (x := x) (w := e - (inner ℝ e (ι x) / c) • ι x) (by
    rw [PseudoInnerProductSpace.inner_sub_right, PseudoInnerProductSpace.inner_smul_right,
      h.inner_self, PseudoInnerProductSpace.inner_comm]
    field_simp
    ring)
  obtain ⟨b, hb⟩ := h.exists_mvfderiv_eq (x := x) (w := 𝒜 (ι x) (ι x)) (by
    rw [PseudoInnerProductSpace.inner_comm, hA.inner_apply_self])
  intro hzero
  have h1 := congrArg (fun L ↦ L a b) hzero
  simp only [pullbackBilin_apply, Function.comp_apply, ha, hb, zero_apply] at h1
  rw [hA.axialForm_apply_tangential hc, axialRadial_sub_axialAngular hε] at h1
  field_simp at h1
  rcases mul_eq_zero.mp h1 with h2 | h2
  · rcases mul_eq_zero.mp h2 with h3 | h3
    · exact hs h3
    · exact hψ h3
  · exact hξ h2

variable [IsManifold I 2 M] [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

/-- **The divergence of the restricted axial form**:
`div T = c⁻¹ ((cε - u²) F' - (n + 3) u F - u Φ' - (n + 2) Φ) ⟪ξ, dι ·⟫` in dimension `n`, with
`u = ⟪e, ι⟫` and `ε = ⟪e, e⟫`. By the Gauss formula for bilinear forms
(`IsQuadricImmersion.divergenceBilin_pullbackBilin`) it is the trace over `W` of `DT(·)(V, ·)`
(`IsAxialFamily.metricTrace_fderiv_axialForm`, `F'(u) ε ⟪ξ, V⟫`) minus the normal terms
`DT(ι)(V, ι) = (F' u² + 2uF + uΦ' + Φ) ⟪ξ, V⟫` and `T(ι, V) = T(V, ι) = (uF + Φ) ⟪ξ, V⟫`. -/
theorem divergenceBilin_pullbackBilin_axialForm (hι : IsIsometricImmersion ι)
    (h : IsQuadricImmersion I n ι c) (hcov : cov.IsLeviCivitaConnection) (hA : IsAxialFamily e 𝒜)
    (hF : ContDiff ℝ 1 F) (hΦ : ContDiff ℝ 1 Φ) (x : M) (v : TangentSpace I x) :
    cov.divergenceBilin (pullbackBilin I ι (axialForm e 𝒜 F Φ ∘ ι)) x v =
      ((c * inner ℝ e e - inner ℝ e (ι x) ^ 2) * deriv F (inner ℝ e (ι x)) -
          (Module.finrank ℝ E + 3) * inner ℝ e (ι x) * F (inner ℝ e (ι x)) -
          inner ℝ e (ι x) * deriv Φ (inner ℝ e (ι x)) -
          (Module.finrank ℝ E + 2) * Φ (inner ℝ e (ι x))) / c *
        inner ℝ (𝒜 (ι x) (ι x)) (mvfderiv I ι x v) := by
  set T := axialForm e 𝒜 F Φ
  set p := ι x
  set V := mvfderiv I ι x v
  have hT : ContDiff ℝ 1 T := contDiff_axialForm hF hΦ
  have hB : ContMDiff I 𝓘(ℝ, W →L[ℝ] W →L[ℝ] ℝ) 1 (T ∘ ι) :=
    hT.comp_contMDiff (hι.contMDiff.of_le (by simp))
  set Bv : W →L[ℝ] W →L[ℝ] ℝ := (fderiv ℝ T p).flip V
  set D : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
    ContinuousLinearMap.precomp ℝ (mvfderiv I ι x) ∘L (Bv ∘L mvfderiv I ι x)
  have hD (z w : TangentSpace I x) :
      D z w = mvfderiv I (T ∘ ι) x z (mvfderiv I ι x v) (mvfderiv I ι x w) := by
    have hTd : MDifferentiableAt 𝓘(ℝ, W) 𝓘(ℝ, W →L[ℝ] W →L[ℝ] ℝ) T (ι x) :=
      (hT.contMDiff (ι x)).mdifferentiableAt one_ne_zero
    have hιd : MDifferentiableAt I 𝓘(ℝ, W) ι x :=
      hι.contMDiffAt x (n := 1) (by simp) |>.mdifferentiableAt one_ne_zero
    have hc := mvfderiv_comp_apply (g := T) (f := (ι : M → W)) x hTd hιd z
    rw [hc, mvfderiv_eq_fderiv]
    rfl
  rw [h.divergenceBilin_pullbackBilin hι hcov hB v hD]
  have hTr : metricTrace D = metricTrace Bv - Bv p p / c := by
    have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
    rw [metricTrace_eq_sub_of_isometry (hι.inner_mvfderiv x) (h.inner_mvfderiv x)
      (h.inner_self_ne_zero x) h.finrank_eq (h := Bv) (fun u w ↦ rfl), h.inner_self]
  have hBv : metricTrace Bv = deriv F (inner ℝ e p) * inner ℝ e e * inner ℝ (𝒜 p p) V :=
    hA.metricTrace_fderiv_axialForm hF hΦ p V fun _ _ ↦ rfl
  have hBpp : Bv p p = (deriv F (inner ℝ e p) * inner ℝ e p ^ 2 +
      2 * inner ℝ e p * F (inner ℝ e p) +
      inner ℝ e p * deriv Φ (inner ℝ e p) + Φ (inner ℝ e p)) * inner ℝ (𝒜 p p) V := by
    change fderiv ℝ T p p V p = _
    rw [fderiv_axialForm_apply hF hΦ]
    simp only [PseudoInnerProductSpace.inner_add_left, hA.inner_apply_self]
    ring
  have hTpV : T p p V = (inner ℝ e p * F (inner ℝ e p) + Φ (inner ℝ e p)) * inner ℝ (𝒜 p p) V := by
    simp only [T, axialForm_apply, hA.inner_apply_self]
    ring
  have hTVp : T p V p = (inner ℝ e p * F (inner ℝ e p) + Φ (inner ℝ e p)) * inner ℝ (𝒜 p p) V := by
    rw [axialForm_comm]; exact hTpV
  simp only [Function.comp_apply]
  rw [hTr, hBv, hBpp, hTpV, hTVp]
  field_simp [h.ne_zero]
  ring

/-- **Axial TT tensors on a quadric**: for every `C²` seed `ψ` and `⟪e, e⟫ ≠ 0`, the restriction
of the axial form with coefficients `axialRadial`, `axialAngular` is transverse-traceless for every
Levi-Civita connection: trace-free by **`metricTrace_pullbackBilin_axialForm`**, divergence-free
by **`divergenceBilin_pullbackBilin_axialForm`** and **`axialRadial_bracket`**. -/
theorem isTransverseTraceless_axialForm (hι : IsIsometricImmersion ι)
    (h : IsQuadricImmersion I n ι c) (hcov : cov.IsLeviCivitaConnection) (hA : IsAxialFamily e 𝒜)
    (hε : inner ℝ e e ≠ 0) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) :
    cov.IsTransverseTraceless (pullbackBilin I ι
      (axialForm e 𝒜 (axialRadial c (inner ℝ e e) (Module.finrank ℝ E) ψ)
        (axialAngular c (inner ℝ e e) (Module.finrank ℝ E) ψ) ∘ ι)) := by
  have hψ' : ContDiff ℝ (1 + 1) ψ := hψ.of_le (by norm_num)
  refine ⟨fun x u v ↦ ?_, fun x ↦ h.metricTrace_pullbackBilin_axialForm hι hA x, fun x ↦ ?_⟩
  · simp only [pullbackBilin_apply, Function.comp_apply]
    exact axialForm_comm _ _ _ _ _ _ _
  · ext v
    rw [h.divergenceBilin_pullbackBilin_axialForm hι hcov hA (contDiff_axialRadial hψ')
      (contDiff_axialAngular hψ') x v, axialRadial_bracket hε _ hψ, zero_div, zero_mul]
    rfl

end

end IsQuadricImmersion

end PseudoRiemannian
