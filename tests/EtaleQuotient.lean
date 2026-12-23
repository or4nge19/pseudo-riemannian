/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

import PseudoRiemannian.ToMathlib.Geometry.Manifold.ContMDiffTransitions.LocalDiffeomorph
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Étale quotients: the forced hypotheses

* `C^n` transitions: the fold `foldCube : ℝ ⊕ ℝ → ℝ`, the identity on one copy and the cube on the
  other, is a surjective local homeomorphism without `C¹` transitions, so it is a `C¹` local
  diffeomorphism for no structure on the line, the pushed-forward one included.
* surjectivity: the empty map is a local diffeomorphism through which `|·|` is smooth.
* `m ≤ n`: the cube root is a `C⁰` local diffeomorphism, `id ∘ ∛` is not `C¹`.
* `n ≠ 0`, for the transport of orientations along a local diffeomorphism: the cube is a `C⁰`
  local diffeomorphism with a non-invertible differential.
-/

open Set Filter Bundle Module
open scoped Manifold Topology ContDiff

namespace EtaleQuotientTest

/-! ### The cube, a homeomorphism of the line with a critical point -/

theorem cube_surjective : Function.Surjective fun x : ℝ ↦ x ^ 3 := by
  refine (continuous_pow 3).surjective (tendsto_pow_atTop three_ne_zero) ?_
  have h : (fun x : ℝ ↦ x ^ 3) = fun x ↦ -(-x) ^ 3 := funext fun x ↦ by ring
  rw [h]
  exact tendsto_neg_atTop_atBot.comp
    ((tendsto_pow_atTop three_ne_zero).comp tendsto_neg_atBot_atTop)

/-- The cube, a homeomorphism of the line. -/
noncomputable def cube : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective (fun x : ℝ ↦ x ^ 3) (Odd.strictMono_pow (by decide))
    cube_surjective).toHomeomorph

theorem cube_apply (x : ℝ) : cube x = x ^ 3 :=
  rfl

theorem cube_symm_zero : cube.symm 0 = 0 :=
  cube.symm_apply_eq.2 (by rw [cube_apply]; norm_num)

/-- The cube root is not differentiable at `0`: the cube has derivative `0` there. -/
theorem not_differentiableAt_cube_symm : ¬ DifferentiableAt ℝ cube.symm 0 := fun h ↦ by
  have hfun : (⇑cube.symm ^ 3 : ℝ → ℝ) = id := funext fun x ↦ cube.apply_symm_apply x
  have hd := h.hasDerivAt.pow 3
  rw [hfun, cube_symm_zero] at hd
  have h1 := (hasDerivAt_id (0 : ℝ)).unique hd
  norm_num at h1

/-- The cube root, a `C⁰` diffeomorphism of the line. -/
noncomputable def cubeRoot : ℝ ≃ₘ^0⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ where
  toEquiv := cube.symm.toEquiv
  contMDiff_toFun := contMDiff_zero_iff.2 cube.symm.continuous
  contMDiff_invFun := contMDiff_zero_iff.2 cube.continuous

/-! ### `C^n` transitions are forced -/

/-- The identity on the first copy of the line, the cube on the second. -/
def foldCube : ℝ ⊕ ℝ → ℝ :=
  Sum.elim id (· ^ 3)

theorem isLocalHomeomorph_foldCube : IsLocalHomeomorph foldCube := by
  refine IsLocalHomeomorph.mk _ fun x ↦ ?_
  cases x with
  | inl a =>
    refine ⟨chartAt ℝ (Sum.inl a : ℝ ⊕ ℝ), mem_chart_source _ _, fun y hy ↦ ?_⟩
    rw [ChartedSpace.sum_chartAt_inl, OpenPartialHomeomorph.lift_openEmbedding_source] at hy
    obtain ⟨t, -, rfl⟩ := hy
    simp [foldCube]
  | inr a =>
    refine ⟨(chartAt ℝ (Sum.inr a : ℝ ⊕ ℝ)).trans cube.toOpenPartialHomeomorph,
      ⟨mem_chart_source _ _, by simp⟩, fun y hy ↦ ?_⟩
    have hy' : y ∈ (chartAt ℝ (Sum.inr a : ℝ ⊕ ℝ)).source := hy.1
    rw [ChartedSpace.sum_chartAt_inr, OpenPartialHomeomorph.lift_openEmbedding_source] at hy'
    obtain ⟨t, -, rfl⟩ := hy'
    simp [foldCube, cube_apply]

/-- `foldCube` has no `C¹` transition from `inl 0` to `inr 0`: it would be a cube root. -/
theorem not_contMDiffTransitions_foldCube : ¬ ContMDiffTransitions 𝓘(ℝ, ℝ) 1 foldCube := by
  intro h
  obtain ⟨σ, hσ0, hσ, hfσ⟩ := h (x := Sum.inl 0) (y := Sum.inr 0) (by simp [foldCube])
  have hproj : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (Sum.elim (fun _ ↦ (0 : ℝ)) id : ℝ ⊕ ℝ → ℝ) :=
    contMDiff_const.sumElim contMDiff_id
  have hs : DifferentiableAt ℝ (fun t ↦ Sum.elim (fun _ ↦ (0 : ℝ)) id (σ (Sum.inl t))) 0 :=
    (contMDiffAt_iff_contDiffAt.1 (hproj.contMDiffAt.comp (0 : ℝ)
      (hσ.comp (0 : ℝ) (ContMDiff.inl (n := 1) 0)))).differentiableAt one_ne_zero
  have hc : ContinuousAt (σ ∘ Sum.inl) (0 : ℝ) := hσ.continuousAt.comp continuous_inl.continuousAt
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), σ (Sum.inl t) ∈ range Sum.inr :=
    hc.preimage_mem_nhds (isOpen_range_inr.mem_nhds ⟨0, hσ0.symm⟩)
  have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), foldCube (σ (Sum.inl t)) = t :=
    continuous_inl.continuousAt.eventually hfσ
  have hev : (fun t ↦ Sum.elim (fun _ ↦ (0 : ℝ)) id (σ (Sum.inl t))) ^ 3 =ᶠ[𝓝 0] id := by
    filter_upwards [h1, h2] with t ⟨u, hu⟩ ht
    simp only [Pi.pow_apply, id]
    rw [← hu] at ht ⊢
    exact ht
  have hd := hs.hasDerivAt.pow 3
  rw [hσ0] at hd
  have h3 := ((hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq hev).unique hd
  norm_num at h3

/-- **`C^n` transitions are forced** in `IsLocalHomeomorph.isLocalDiffeomorph_of_rightInverse`:
for the right inverse `Sum.inl` of `foldCube`, the pushed-forward structure does not make
`foldCube` a `C¹` local diffeomorphism (a local diffeomorphism has `C^n` transitions). -/
theorem not_isLocalDiffeomorph_foldCube :
    letI : ChartedSpace ℝ (ℝ ⊕ ℝ) := inferInstance
    letI := isLocalHomeomorph_foldCube.chartedSpaceOfRightInverse (H := ℝ) (g := Sum.inl)
      fun _ ↦ rfl
    ¬ IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 foldCube := by
  let : ChartedSpace ℝ (ℝ ⊕ ℝ) := inferInstance
  let : ChartedSpace ℝ ℝ := isLocalHomeomorph_foldCube.chartedSpaceOfRightInverse (H := ℝ)
    (g := Sum.inl) fun _ ↦ rfl
  intro h
  exact not_contMDiffTransitions_foldCube h.contMDiffTransitions

/-! ### Surjectivity, `m ≤ n` and `n ≠ 0` are forced -/

/-- The empty manifold, charted over the line. -/
instance : ChartedSpace ℝ Empty :=
  ChartedSpace.empty ℝ Empty

/-- **Surjectivity is forced** in `IsLocalDiffeomorph.contMDiff_comp_iff`: the empty map is a
local diffeomorphism, `|·|` composed with it is smooth, and `|·|` is not `C¹`. -/
theorem surjective_forced :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ω (Empty.elim : Empty → ℝ) ∧
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ω ((fun x : ℝ ↦ |x|) ∘ (Empty.elim : Empty → ℝ)) ∧
      ¬ ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 fun x : ℝ ↦ |x| :=
  ⟨fun x ↦ x.elim, fun x ↦ x.elim, fun h ↦ not_differentiableAt_abs_zero
    ((contMDiff_iff_contDiff.1 h).differentiable one_ne_zero 0)⟩

/-- **`m ≤ n` is forced** in `IsLocalDiffeomorph.contMDiff_comp_iff`: through the `C⁰` local
diffeomorphism `∛`, `id` is `C¹` and `id ∘ ∛` is not. -/
theorem le_forced :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 0 cube.symm ∧ Function.Surjective cube.symm ∧
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (id : ℝ → ℝ) ∧
      ¬ ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (id ∘ cube.symm) :=
  ⟨cubeRoot.isLocalDiffeomorph, cube.symm.surjective, contMDiff_id, fun h ↦
    not_differentiableAt_cube_symm ((contMDiff_iff_contDiff.1 h).differentiable one_ne_zero 0)⟩

/-- **`n ≠ 0` is forced** in `VectorBundleOrientation.comap`: the cube is a `C⁰` local
diffeomorphism whose differential at `0` is not invertible. -/
theorem ne_zero_forced :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 0 cube ∧
      ¬ (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) cube 0).IsInvertible := by
  refine ⟨cubeRoot.symm.isLocalDiffeomorph, fun ⟨e, he⟩ ↦ ?_⟩
  have hc : (⇑cube : ℝ → ℝ) = fun x ↦ x ^ 3 := funext cube_apply
  have hd : fderiv ℝ (⇑cube) 0 (1 : ℝ) = 0 := by
    rw [hc, (hasDerivAt_pow 3 (0 : ℝ)).hasFDerivAt.fderiv]
    simp
  have h1 : e (1 : ℝ) = 0 := (DFunLike.congr_fun he (1 : ℝ)).trans
    ((DFunLike.congr_fun (mfderiv_eq_fderiv (f := ⇑cube) (x := 0)) (1 : ℝ)).trans hd)
  exact (one_ne_zero : (1 : ℝ) ≠ 0) (e.injective (h1.trans e.map_zero.symm))

end EtaleQuotientTest
