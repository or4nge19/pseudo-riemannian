/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.EinsteinLeviCivita
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.StressEnergy

/-! # Einstein's equation with a scalar source does not imply Klein–Gordon

A pseudo-Euclidean space `V`, with its constant metric and its flat Levi-Civita connection
`trivialTangent`, and the constant field `φ ≡ 0` with potential `V(φ) = φ`: the stress-energy
`T = dφ ⊗ dφ - (½ ⟪∇φ, ∇φ⟫ + V(φ)) g` vanishes, so the flat metric solves Einstein's equation with
this source at every coupling, while `□φ = 0 ≠ 1 = V'(φ)`.

Every hypothesis of `CovariantDerivative.SatisfiesEinstein.kleinGordon_of_scalarFieldStress`
other than `dφ ≠ 0` holds, and its conclusion fails: in particular Einstein's equation does not
imply the Klein–Gordon equation where `dφ = 0`, where conservation, `div T = (□φ - V'(φ)) dφ`, says
nothing of `□φ`. A solution of the coupled Einstein–scalar system states the Klein–Gordon equation
as an equation of its own. The same holds for Einstein's equation of the metric,
`PseudoRiemannian.SatisfiesEinstein`.
-/

public section

open Bundle CovariantDerivative PseudoRiemannian
open scoped Manifold ContDiff

namespace EinsteinScalarTest

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [PseudoInnerProductSpace ℝ V]

attribute [local instance] tangentPseudoInnerProductSpace

/-- The constant field `φ ≡ 0` with potential `V(φ) = φ` has zero stress-energy. -/
theorem scalarFieldStress_zero_id :
    scalarFieldStress 𝓘(ℝ, V) (fun _ : V ↦ (0 : ℝ)) id = 0 := by
  funext x
  ext u v
  rw [scalarFieldStress_apply, gradient_const, Pi.zero_apply,
    PseudoInnerProductSpace.inner_zero_left, mvfderiv_const]
  simp

/-- **Einstein's equation with a scalar source does not imply Klein–Gordon**: the flat connection
of a pseudo-Euclidean space is Levi-Civita and solves `G = κ T` for `φ ≡ 0`, `V(φ) = φ`, at every
coupling `κ`; the field is smooth with `dφ = 0`, the potential is differentiable, and
`□φ ≠ V'(φ)` at every point. -/
theorem satisfiesEinstein_scalarFieldStress_and_not_kleinGordon (κ : ℝ) (x : V) :
    (trivialTangent ℝ V).IsLeviCivitaConnection ∧
      (trivialTangent ℝ V).SatisfiesEinstein 0 κ (scalarFieldStress 𝓘(ℝ, V) (fun _ ↦ 0) id) ∧
      ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ) 2 (fun _ : V ↦ (0 : ℝ)) x ∧
      DifferentiableAt ℝ (id : ℝ → ℝ) ((fun _ : V ↦ (0 : ℝ)) x) ∧
      mvfderiv 𝓘(ℝ, V) (fun _ : V ↦ (0 : ℝ)) x = 0 ∧
      (trivialTangent ℝ V).laplacian (fun _ ↦ (0 : ℝ)) x ≠ deriv id ((fun _ : V ↦ (0 : ℝ)) x) := by
  refine ⟨isLeviCivitaConnection_trivialTangent, ?_, contMDiffAt_const, differentiableAt_id,
    mvfderiv_const 0, by simp⟩
  rw [scalarFieldStress_zero_id, ← isEinsteinVacuum_iff_satisfiesEinstein_zero 0 κ]
  exact isEinsteinVacuum_trivialTangent

/-- **Einstein's equation of the metric with a scalar source does not imply Klein–Gordon**: the
flat metric solves `G = κ T` for `φ ≡ 0`, `V(φ) = φ`, at every coupling, and `□φ ≠ V'(φ)` for its
Levi-Civita connection at every point. -/
theorem satisfiesEinstein_metric_scalarFieldStress_and_not_kleinGordon (κ : ℝ) (x : V) :
    SatisfiesEinstein 𝓘(ℝ, V) V 0 κ (scalarFieldStress 𝓘(ℝ, V) (fun _ ↦ 0) id) ∧
      (leviCivitaConnection 𝓘(ℝ, V) V).laplacian (fun _ ↦ (0 : ℝ)) x ≠
        deriv id ((fun _ : V ↦ (0 : ℝ)) x) :=
  ⟨isLeviCivitaConnection_trivialTangent.satisfiesEinstein_iff.1
    (satisfiesEinstein_scalarFieldStress_and_not_kleinGordon κ x).2.1, by simp⟩

end EinsteinScalarTest
