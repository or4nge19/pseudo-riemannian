/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.WaveEnergy.Slab
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Flat
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.VectorSpace
public import tests.Killing
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Group.Integral

/-!
# Travelling waves on the Minkowski plane

An arbitrary twice continuously differentiable profile of the null coordinate solves the
homogeneous equation. Time translations conserve its slice integral. The affine profile
also detects the multiplier and support hypotheses.
-/

public noncomputable section

open Bundle CovariantDerivative NormedSpace PseudoRiemannian PseudoInnerProductSpace
open KillingRegression MeasureTheory Module
open scoped Manifold ContDiff

namespace WaveEnergyTest

local notation "P" => ℝ × ℝ
local notation "I" => 𝓘(ℝ, P)
local notation "T" => translation (1, 0)
local notation "Z" => translation (0, 1)
local notation "u" => (fun x : P ↦ Prod.fst x + Prod.snd x)

attribute [local instance] PseudoInnerProductSpace.prodDiff tangentPseudoInnerProductSpace

/-- The null coordinate has constant past-spatial component and positive time component. -/
theorem gradient_null : gradient I u = translation (1, -1) := by
  funext x
  apply gradient_eq_iff.mpr
  intro v
  obtain ⟨w, rfl⟩ := (fromTangentSpace (𝕜 := ℝ) x).symm.surjective v
  have hd : HasFDerivAt u (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) x :=
    hasFDerivAt_fst.add hasFDerivAt_snd
  rw [translation, inner_model, mvfderiv_eq_fderiv, hd.fderiv]
  simp

/-- The wave operator annihilates the null coordinate. -/
theorem laplacian_null : laplacian I u = 0 := by
  funext x
  have hc : ContMDiff I 𝓘(ℝ) 2 u := contMDiff_iff_contDiff.mpr (by fun_prop)
  rw [← isPseudoLeviCivitaConnection_trivialTangent.divergence_gradient_eq_laplacian
    (hc x).mdifferentiableAt_gradient, gradient_null]
  exact congrFun ((translation_isKilling (1, -1)).divergence_eq_zero
    isPseudoMetricCompatible_trivialTangent torsion_trivialTangent_eq_zero) x

/-- Every travelling profile solves the wave equation, with no support restriction. -/
theorem laplacian_profile {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) : laplacian I (h ∘ u) = 0 := by
  funext x
  have hc : ContMDiff I 𝓘(ℝ) 2 u := contMDiff_iff_contDiff.mpr (by fun_prop)
  have he := congrFun laplacian_null x
  unfold laplacian at he ⊢
  rw [CovariantDerivative.divergence_gradient_comp _ hh.contDiffAt (hc x), he, gradient_null,
    translation, inner_model]
  norm_num

/-- A nonzero travelling solution with compact data on every spatial slice. -/
theorem exists_travelling_wave :
    ∃ h : ℝ → ℝ, ContDiff ℝ 2 h ∧ h 0 = 1 ∧ laplacian I (h ∘ u) = 0 ∧
      ∀ t : ℝ, HasCompactSupport (fun z : ℝ ↦ h (t + z)) := by
  let h : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  exact ⟨h, h.contDiff, h.one_of_mem_closedBall (Metric.mem_closedBall_self h.rIn_pos.le),
    laplacian_profile h.contDiff, fun t ↦ h.hasCompactSupport.comp_homeomorph
      (Homeomorph.addLeft t)⟩

/-- The normal energy density is the square of the translated profile derivative. -/
theorem stress_profile {h : ℝ → ℝ} (hh : Differentiable ℝ h) (x : P) :
    scalarFieldStress I (h ∘ u) 0 x (T x) (T x) = deriv h (Prod.fst x + Prod.snd x) ^ 2 := by
  have hc : ContMDiff I 𝓘(ℝ) 2 u := contMDiff_iff_contDiff.mpr (by fun_prop)
  rw [scalarFieldStress_apply, ← inner_gradient_left, gradient_comp (hh _).hasDerivAt
    ((hc x).mdifferentiableAt two_ne_zero), gradient_null]
  simp only [translation, real_pseudoInner_smul_left, pseudoInner_smul_right, inner_model,
    Pi.zero_apply]
  ring

/-- Dimension of a spatial slice. -/
local instance : Fact (finrank ℝ ℝ = 1) := ⟨by simp⟩

/-- The flat unit time translation conserves the energy of every compactly supported profile.
The slice density is the Euclidean line element. -/
theorem energy_profile {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (hc : HasCompactSupport h) :
    IsKilling I T ∧ laplacian I (h ∘ u) = 0 ∧ ∀ t : ℝ,
      HasCompactSupport (fun z : ℝ ↦ h (t + z)) ∧
      waveEnergy I 𝓘(ℝ) (h ∘ u) 0 T (fun z : ℝ ↦ (t, z)) (fun z ↦ T (t, z))
        (Manifold.volumeDensity (n := 1) 𝓘(ℝ) fun _ : ℝ ↦ ContinuousLinearMap.mul ℝ ℝ) =
      waveEnergy I 𝓘(ℝ) (h ∘ u) 0 T (fun z : ℝ ↦ (0, z)) (fun z ↦ T ((0 : ℝ), z))
        (Manifold.volumeDensity (n := 1) 𝓘(ℝ) fun _ : ℝ ↦ ContinuousLinearMap.mul ℝ ℝ) := by
  refine ⟨translation_isKilling _, laplacian_profile hh, fun t ↦
    ⟨hc.comp_homeomorph (Homeomorph.addLeft t), ?_⟩⟩
  rw [waveEnergy, waveEnergy, Manifold.densityIntegral_modelSpace,
    Manifold.densityIntegral_modelSpace]
  simp only [waveEnergyDensity, stress_profile (hh.differentiable (by norm_num)), zero_add]
  let e := finBasisOfFinrankEq ℝ ℝ (Fact.out : finrank ℝ ℝ = 1)
  exact integral_add_left_eq_self (μ := e.addHaar) (fun z ↦
    (deriv h z ^ 2 • Manifold.volumeDensity (n := 1) 𝓘(ℝ)
      (fun _ : ℝ ↦ ContinuousLinearMap.mul ℝ ℝ) z) e) t

/-- Dropping only causality of the multiplier in `scalarFieldStress_nonneg` fails.
Its time component is still positive, and the second vector is future unit timelike. -/
theorem spacelike_multiplier (x : P) :
    IsTimelike (T x) ∧ IsSpacelike (translation (1, -2) x) ∧
    0 < pseudoInner ℝ (translation (1, -2) x) (T x) ∧
    scalarFieldStress I u 0 x (translation (1, -2) x) (T x) = -1 := by
  rw [scalarFieldStress_apply, ← inner_gradient_left, ← inner_gradient_left,
    gradient_null, isTimelike_def, isSpacelike_def]
  simp only [translation, inner_model, Pi.zero_apply]
  norm_num

/-- Dropping only `V (φ x) ≤ 0` in `scalarFieldStress_nonneg` fails already for the
constant Klein-Gordon solution and two equal future unit timelike vectors. -/
theorem positive_potential_parameter (x : P) :
    IsTimelike (T x) ∧ scalarFieldStress I (fun _ : P ↦ 0) (fun _ ↦ 1) x (T x) (T x) = -1 := by
  rw [isTimelike_def, scalarFieldStress_apply]
  rw [translation, inner_model]
  norm_num [gradient_const, mvfderiv_const]

/-- Dropping only compactness of the spatial set in
`eventually_integral_scalarFieldStress_eq_zero` fails with the whole real line. The support
condition off this set still holds. The affine null solution has a Killing multiplier. -/
theorem flux_at_infinity :
    IsKilling I T ∧ laplacian I u = 0 ∧
    ¬ HasCompactSupport (fun z : ℝ ↦ mvfderiv I u ((0 : ℝ), z) (T ((0 : ℝ), z))) ∧
    ∀ R : ℝ, (∫ t in (0 : ℝ)..1, scalarFieldStress I u 0 (t, R) (T (t, R)) (Z (t, R))) = 1 := by
  refine ⟨translation_isKilling _, laplacian_null, ?_, fun R ↦ ?_⟩
  · have he (z : ℝ) : mvfderiv I u ((0 : ℝ), z) (T ((0 : ℝ), z)) = 1 := by
      rw [← inner_gradient_left, gradient_null, translation, translation, inner_model]
      norm_num
    intro h
    obtain ⟨c, hc⟩ := h.isCompact.bddAbove
    have hm : c + 1 ∈ tsupport (fun z : ℝ ↦ mvfderiv I u ((0 : ℝ), z) (T ((0 : ℝ), z))) :=
      subset_tsupport _ (by rw [Function.mem_support]; exact (he _).trans_ne one_ne_zero)
    exact (lt_add_one c).not_ge (hc hm)
  · have he (x : P) : scalarFieldStress I u 0 x (T x) (Z x) = 1 := by
      rw [scalarFieldStress_apply, ← inner_gradient_left, ← inner_gradient_left, gradient_null]
      simp only [translation, inner_model, Pi.zero_apply]
      norm_num
    simp [he]

end WaveEnergyTest
