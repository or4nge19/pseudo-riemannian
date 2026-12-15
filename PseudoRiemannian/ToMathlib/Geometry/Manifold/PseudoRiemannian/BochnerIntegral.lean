/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Bochner
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.DivergenceIntegrals

/-!
# Integrated Bochner identity

The difference between the Hessian and Laplacian squares, corrected by Ricci, is a divergence.
Compact support of the gradient suffices for integrability and vanishing of the integral with
respect to the metric volume density. The argument works without orientation in every signature.
-/

open Bundle Module CovariantDerivative PseudoInnerProductSpace
open scoped Manifold ContDiff

public section

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M] [T2Space M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  {f : M → ℝ}

local notation "D" => pseudoLeviCivitaConnection I M

/-- The Hessian square plus Ricci minus the squared Laplacian is a divergence. -/
theorem bochner_divergence {x : M} (hf : CMDiffAt 3 f x) :
    metricNormSq ((D).hessian (trivial I M ℝ) f x) +
      (D).ricci x (gradient I f x) (gradient I f x) - laplacian I f x ^ 2 =
        (D).divergence ((2 : ℝ)⁻¹ • gradient I
          (fun y ↦ pseudoInner ℝ (gradient I f y) (gradient I f y)) -
            laplacian I f • gradient I f) x := by
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  have : ContMDiffVectorBundle (1 + 1) E (TangentSpace I : M → Type _) I := by
    norm_num
    infer_instance
  have hg := hf.gradient (n := 2)
  have hd := (hg.inner_tangentSpace hg).mdifferentiableAt_gradient
  have hd' : MDiffAt (T% ((2 : ℝ)⁻¹ • gradient I
      (fun y ↦ pseudoInner ℝ (gradient I f y) (gradient I f y)))) x :=
    mdifferentiableAt_const.smul_section hd
  have hdf := hg.mdifferentiableAt two_ne_zero
  have hreg : (1 + 1 : ℕ∞ω) < ∞ := WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 2)
  have hdl : MDiffAt (laplacian I f) x :=
    ((D).contMDiffAt_divergence (n := 1) hg hreg).mdifferentiableAt one_ne_zero
  have hdiv (a : M → ℝ) : (D).divergence (gradient I a) = laplacian I a := rfl
  rw [(D).divergence_sub hd' (hdl.smul_section hdf), (D).divergence_const_smul _ hd,
    smul_eq_mul, (D).divergence_smul hdf hdl, ← inner_gradient_right, hdiv, hdiv, bochner hf]
  ring

/-- The integrated Bochner formula for a function whose gradient vanishes off a compact set.
The density is integrable, including on noncompact manifolds. -/
theorem densityIntegral_bochner [I.Boundaryless] [MeasurableSpace E] [BorelSpace E]
    {k : ℕ} [Fact (finrank ℝ E = k + 1)] {K : Set M} (hK : IsCompact K)
    (hf : ContMDiff I 𝓘(ℝ) 3 f) (hg : ∀ x ∉ K, gradient I f x = 0) :
    let ρ := fun x ↦ (metricNormSq ((D).hessian (trivial I M ℝ) f x) +
      (D).ricci x (gradient I f x) (gradient I f x) - laplacian I f x ^ 2) •
        Manifold.volumeDensity (n := k + 1) I
          (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)) x
    Manifold.DensityIntegrable I ρ ∧ Manifold.densityIntegral I ρ = 0 := by
  let q := fun x ↦ pseudoInner ℝ (gradient I f x) (gradient I f x)
  let X := (2 : ℝ)⁻¹ • gradient I q - laplacian I f • gradient I f
  have hq : ContMDiff I 𝓘(ℝ) 2 q := fun x ↦
    ((hf x).gradient (n := 2)).inner_tangentSpace ((hf x).gradient (n := 2))
  have : IsContMDiffPseudoRiemannianBundle I (1 + 1) E (TangentSpace I : M → Type _) := by
    norm_num
    infer_instance
  have hl : ContMDiff I 𝓘(ℝ) 1 (laplacian I f) := (D).contMDiff_divergence_gradient hf
  have hx : ∀ x ∉ K, X x = 0 := by
    have hqK : ∀ x ∉ K, q x = 0 := fun x h ↦ by
      dsimp only [q]
      rw [hg x h, pseudoInner_zero_left]
    intro x h
    simp only [X, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply', hg x h,
      gradient_eq_zero_of_isClosed hK.isClosed hqK h, smul_zero, sub_zero]
  have hX : ∀ x ∈ K, CMDiffAt 1 (T% X) x := fun x _ ↦
    ((hq x).gradient (n := 1)).const_smul_section.sub_section
      ((hl x).smul_section (((hf x).of_le (by norm_num)).gradient (n := 1)))
  dsimp only
  simp_rw [fun x ↦ bochner_divergence (hf x)]
  have hc := isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection (M := M) I
  exact ⟨hc.densityIntegrable_divergence_mul_volumeDensity (k := k) hK hx hX,
    hc.densityIntegral_divergence_mul_volumeDensity_eq_zero (k := k) hK hx hX⟩

end PseudoRiemannian
