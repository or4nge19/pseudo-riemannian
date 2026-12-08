/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial

/-!
# Metric compatibility and the dual connection

Raising an index commutes with a metric-compatible covariant derivative. The dual connection
is the native Hom connection into the trivial real line. Metric compatibility supplies the
pairing Leibniz identity, and nondegeneracy identifies the resulting fibre vectors.

## Main statements

In `CovariantDerivative.IsMetricCompatible`, for a metric connection on any pseudo-Riemannian
bundle:
* `inner_cov_sharpL`, `cov_sharpL_apply`, `cov_sharpL`: `∇(η♯) = (∇η)♯`.
* `homBundle_flat`: `∇(σ♭) = (∇σ)♭`.
* `inner_cov_self_eq_zero`: a section of locally constant length is orthogonal to its
  derivatives.
-/

public section

open Bundle FiberBundle
open scoped Manifold ContDiff Topology

namespace CovariantDerivative.IsMetricCompatible

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, PseudoInnerProductSpace ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle 1 F V I] [IsContMDiffPseudoRiemannianBundle I 1 F V]
  {cov : CovariantDerivative I F V} (hcov : cov.IsMetricCompatible)

variable [∀ x, T2Space (V x)] [∀ x, FiniteDimensional ℝ (V x)]

include hcov

local notation "Tη% " η =>
  fun y ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] ℝ) y (η y)

/-- The covariant derivative of a raised covector is paired by the dual connection. -/
theorem inner_cov_sharpL {η : (x : M) → V x →L[ℝ] ℝ} {x : M}
    (hη : MDiffAt (Tη% η) x) (u : TangentSpace I x) (v : V x) :
    inner ℝ (cov (fun y ↦ PseudoInnerProductSpace.sharpL (V y) (η y)) x u) v =
      cov.homBundle (trivial I M ℝ) η x u v := by
  have hsharp := hη.sharpL_bundle
  have hv := mdifferentiableAt_extend I F v
  have h := hcov.mvfderiv_inner_eq (fun _ ↦ u) hsharp hv
  rw [homBundle_apply_eq_extend cov (trivial I M ℝ) hη u, trivial_apply]
  simp only [PseudoInnerProductSpace.inner_sharpL_left, extend_apply_self] at h
  linarith

/-- A metric-compatible connection commutes with raising an index, pointwise. -/
theorem cov_sharpL_apply {η : (x : M) → V x →L[ℝ] ℝ} {x : M}
    (hη : MDiffAt (Tη% η) x) (u : TangentSpace I x) :
    cov (fun y ↦ PseudoInnerProductSpace.sharpL (V y) (η y)) x u =
      PseudoInnerProductSpace.sharpL (V x) (cov.homBundle (trivial I M ℝ) η x u) := by
  apply (PseudoInnerProductSpace.flatEquiv (V x)).injective
  ext v
  simp only [PseudoInnerProductSpace.flatEquiv_apply,
    PseudoInnerProductSpace.inner_sharpL_left]
  exact hcov.inner_cov_sharpL hη u v

/-- Raising an index intertwines the original and dual connection as continuous linear maps. -/
theorem cov_sharpL {η : (x : M) → V x →L[ℝ] ℝ} {x : M}
    (hη : MDiffAt (Tη% η) x) :
    cov (fun y ↦ PseudoInnerProductSpace.sharpL (V y) (η y)) x =
      (PseudoInnerProductSpace.sharpL (V x)).comp
        (cov.homBundle (trivial I M ℝ) η x) := by
  ext u
  exact hcov.cov_sharpL_apply hη u

/-- **Lowering an index commutes with a metric connection**: `∇_z σ♭ = (∇_z σ)♭`. -/
theorem homBundle_flat {σ : (x : M) → V x} {x : M} (hσ : MDiffAt (T% σ) x)
    (z : TangentSpace I x) :
    cov.homBundle (trivial I M ℝ) (fun y ↦ PseudoInnerProductSpace.innerSL (𝕜 := ℝ) (σ y)) x z =
      PseudoInnerProductSpace.innerSL (𝕜 := ℝ) (cov σ x z) := by
  have h := hcov.cov_sharpL_apply hσ.innerSL_bundle z
  have hfun : (fun y ↦ PseudoInnerProductSpace.sharpL (V y)
      (PseudoInnerProductSpace.innerSL (𝕜 := ℝ) (σ y))) = σ :=
    funext fun y ↦ PseudoInnerProductSpace.sharpL_innerSL _
  rw [hfun] at h
  rw [h, PseudoInnerProductSpace.innerSL_sharpL]

omit [∀ x, T2Space (V x)] [∀ x, FiniteDimensional ℝ (V x)] in
/-- **A section of constant length is orthogonal to its derivatives** for a metric connection:
`⟪∇_z σ, σ⟫ = 0` where `⟪σ, σ⟫` is locally constant. -/
theorem inner_cov_self_eq_zero {σ : (x : M) → V x} {x : M} (hσ : MDiffAt (T% σ) x) {c : ℝ}
    (hσσ : ∀ᶠ y in 𝓝 x, inner ℝ (σ y) (σ y) = c) (z : TangentSpace I x) :
    inner ℝ (cov σ x z) (σ x) = 0 := by
  have h := hcov.mvfderiv_inner_eq (fun _ ↦ z) hσ hσ
  have h0 : mvfderiv I (fun y ↦ inner ℝ (σ y) (σ y)) x z = 0 := by
    change mfderiv I 𝓘(ℝ) (fun y ↦ inner ℝ (σ y) (σ y)) x z = 0
    rw [Filter.EventuallyEq.mfderiv_eq hσσ, mfderiv_const]
    rfl
  rw [h0] at h
  beta_reduce at h
  rw [PseudoInnerProductSpace.inner_comm (σ x)] at h
  linarith

end CovariantDerivative.IsMetricCompatible
