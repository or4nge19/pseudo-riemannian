/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Exponential
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.VectorSpace

/-!
# A variation on a degenerate time interval

At an isolated time every derivative satisfies the spray equation. The base curve can be
constant while its prescribed velocity varies. The two sides of the mixed derivative identity
then evaluate to zero and one.
-/

@[expose] public section

open Set Filter Bundle CovariantDerivative
open scoped Manifold Topology

noncomputable section

namespace Counterexample.GeodesicVariation

local notation "D" => trivialTangent ℝ ℝ

/-- All base points are the origin, with prescribed velocity the transverse parameter. -/
def Φ (s _t : ℝ) : TangentBundle 𝓘(ℝ) ℝ := ⟨0, s⟩

/-- All hypotheses of `covDerivWithin_variation_eq` other than `a < b`, at `s₀ = t = a = b = 0`. -/
theorem hypotheses :
    (D).torsion = 0 ∧ (0 : ℝ) ∈ (univ : Set ℝ) ∧ UniqueDiffWithinAt ℝ univ (0 : ℝ) ∧
    (∀ᶠ s in 𝓝[univ] (0 : ℝ), IsMIntegralCurveOn (Φ s) (D).geodesicSpray (Icc 0 0)) ∧
    (∀ τ ∈ Icc (0 : ℝ) 0,
      MDifferentiableWithinAt 𝓘(ℝ) 𝓘(ℝ).tangent (fun s ↦ Φ s τ) univ 0) ∧
    (0 : ℝ) ∈ Icc (0 : ℝ) 0 := by
  refine ⟨torsion_trivialTangent_eq_zero, trivial, uniqueDiffWithinAt_univ,
    Eventually.of_forall fun s ↦ ?_, fun τ _ ↦ ?_, le_rfl, le_rfl⟩
  · rw [Icc_self]
    exact isMIntegralCurveOn_singleton _ _
  · rw [mdifferentiableWithinAt_totalSpace]
    refine ⟨mdifferentiableWithinAt_const, ?_⟩
    simp only [trivializationAt_model_space_apply]
    exact mdifferentiableWithinAt_id

/-- The nondegenerate interval hypothesis of `covDerivWithin_variation_eq` is necessary.
With `hypotheses` the two covariant derivatives have distinct values. -/
theorem covDerivWithin_variation_ne :
    (D).covDerivWithin (fun τ ↦ (Φ 0 τ).proj) (Icc 0 0)
      (fun τ ↦ mfderivWithin 𝓘(ℝ) 𝓘(ℝ) (fun s ↦ (Φ s τ).proj) univ 0
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1)) 0 = (0 : ℝ) ∧
    (D).covDerivWithin (fun s ↦ (Φ s 0).proj) univ (fun s ↦ (Φ s 0).2) 0 = (1 : ℝ) ∧
    (0 : ℝ) ≠ 1 := by
  refine ⟨(D).covDerivWithin_zero_of_not_accPt (by
    rw [accPt_principal_iff_nhdsWithin, Icc_self, sdiff_self, nhdsWithin_empty]
    exact fun h ↦ h.ne rfl), ?_, zero_ne_one⟩
  have he : (fun s ↦ (Φ s 0).2) = fun s : ℝ ↦ s • (1 : ℝ) := by
    funext s
    exact (mul_one s).symm
  have h := (D).covDerivWithin_smul (γ := fun _ ↦ (0 : ℝ)) (a := id)
    (σ := fun _ ↦ (1 : ℝ)) (t := 0) uniqueDiffWithinAt_univ
    mdifferentiableWithinAt_const differentiableWithinAt_id
  rw [he]
  rw [id_eq, zero_smul, zero_add, derivWithin_univ, deriv_id] at h
  exact h.trans (one_smul ℝ (1 : ℝ))

end Counterexample.GeodesicVariation
