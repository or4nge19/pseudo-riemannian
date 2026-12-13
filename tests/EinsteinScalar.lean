/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.EinsteinLeviCivita
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.StressEnergy
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.EinsteinScalar
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.EinsteinScalarAction
public import PseudoRiemannian.DeSitterSpace

/-! # Einstein's equation with a scalar source does not imply Klein–Gordon

A pseudo-Euclidean space `V`, with its constant metric and its flat Levi-Civita connection
`trivialTangent`, and the constant field `φ ≡ 0` with potential `V(φ) = φ`: the stress-energy
`T = dφ ⊗ dφ - (½ ⟪∇φ, ∇φ⟫ + V(φ)) g` vanishes, so the flat metric solves Einstein's equation with
this source at every coupling, while `□φ = 0 ≠ 1 = V'(φ)`.

Every hypothesis of `PseudoRiemannian.SatisfiesEinstein.kleinGordon_of_scalarFieldStress`
other than `dφ ≠ 0` holds, and its conclusion fails: in particular Einstein's equation does not
imply the Klein–Gordon equation where `dφ = 0`, where conservation, `div T = (□φ - V'(φ)) dφ`, says
nothing of `□φ`. A solution of the coupled Einstein–scalar system states the Klein–Gordon equation
as an equation of its own. The same holds for Einstein's equation of the metric,
`PseudoRiemannian.SatisfiesEinstein`, so the coupled system
`PseudoRiemannian.IsEinsteinScalarSolution` is strictly stronger than Einstein's equation with a
scalar source (`satisfiesEinstein_and_not_isEinsteinScalarSolution`).

The coupled system asks for classical solutions: a `C²` field and a true derivative of the
potential. The equations read with Mathlib's junk derivatives are satisfied by the discontinuous
step field `1_{x > 0}` with `V = 0` and by `φ ≡ 0` at the kink of `V = |·|`, neither a solution
(`step_not_isEinsteinScalarSolution`, `abs_not_isEinsteinScalarSolution`).

The action principle `IsPseudoLeviCivitaConnection.action_stationary_einsteinScalar_iff` needs
`κ ≠ 0`: at `κ = 0` the action does not see the field
(`action_stationary_einsteinScalar_zero_coupling`). A non-constant solution: the coordinate
`φ(x) = x` of the flat line with `V = 0`, `Λ = κ / 2`, at every coupling, `T = ½ g`
(`isEinsteinScalarSolution_id_line`); the action is stationary in the field there
(`hasDerivAt_scalarFieldAction_id_line`). In dimension one the Einstein tensor vanishes, so
Einstein's equation reads `Λ g = κ T`.

Two forced hypotheses of the field variation, compiled on the line: Green's identity without the
compact support of `ψ` is false (`green_deleted_false`), and so is the Klein–Gordon readout at
`r = ω`, where compactly supported analytic test fields vanish (`kleinGordon_readout_omega_false`).

Non-vacuity of the coupled system: de Sitter space of radius `ℓ` with the constant field `φ ≡ 0`
and the potential `V(φ) = 1 + φ²` solves it at `Λ = 0`, `κ = 3 / ℓ²`, the potential energy `V(0)`
supplying the curvature (`isEinsteinScalarSolution_deSitter_four`).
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
    pseudoInner_zero_left, mvfderiv_const]
  simp

/-- **Einstein's equation with a scalar source does not imply Klein–Gordon**: the flat connection
of a pseudo-Euclidean space is Levi-Civita and solves `G = κ T` for `φ ≡ 0`, `V(φ) = φ`, at every
coupling `κ`; the field is smooth with `dφ = 0`, the potential is differentiable, and
`□φ ≠ V'(φ)` at every point. -/
theorem satisfiesEinstein_scalarFieldStress_and_not_kleinGordon (κ : ℝ) (x : V) :
    (trivialTangent ℝ V).IsPseudoLeviCivitaConnection ∧
      (∀ y, (trivialTangent ℝ V).einsteinTensor y =
        κ • scalarFieldStress 𝓘(ℝ, V) (fun _ ↦ 0) id y) ∧
      ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ) 2 (fun _ : V ↦ (0 : ℝ)) x ∧
      DifferentiableAt ℝ (id : ℝ → ℝ) ((fun _ : V ↦ (0 : ℝ)) x) ∧
      mvfderiv 𝓘(ℝ, V) (fun _ : V ↦ (0 : ℝ)) x = 0 ∧
      (trivialTangent ℝ V).laplacian (fun _ ↦ (0 : ℝ)) x ≠ deriv id ((fun _ : V ↦ (0 : ℝ)) x) := by
  refine ⟨isPseudoLeviCivitaConnection_trivialTangent, ?_, contMDiffAt_const, differentiableAt_id,
    mvfderiv_const 0, by simp⟩
  intro y
  rw [scalarFieldStress_zero_id, einsteinTensor_eq_zero_of_curvatureTensor_eq_zero
    (CovariantDerivative.curvatureTensor_trivialTangent y)]
  ext u v
  simp

/-- **Einstein's equation of the metric with a scalar source does not imply Klein–Gordon**: the
flat metric solves `G = κ T` for `φ ≡ 0`, `V(φ) = φ`, at every coupling, and `□φ ≠ V'(φ)` for its
Levi-Civita connection at every point. -/
theorem satisfiesEinstein_metric_scalarFieldStress_and_not_kleinGordon (κ : ℝ) (x : V) :
    SatisfiesEinstein 𝓘(ℝ, V) V 0 κ (scalarFieldStress 𝓘(ℝ, V) (fun _ ↦ 0) id) ∧
      (pseudoLeviCivitaConnection 𝓘(ℝ, V) V).laplacian (fun _ ↦ (0 : ℝ)) x ≠
        deriv id ((fun _ : V ↦ (0 : ℝ)) x) :=
  ⟨satisfiesEinstein_iff.2 fun y ↦ by
    rw [← isPseudoLeviCivitaConnection_trivialTangent.einsteinTensor_eq,
      (satisfiesEinstein_scalarFieldStress_and_not_kleinGordon κ x).2.1 y]
    ext u v
    simp, by simp⟩

/-- **The Einstein–scalar system is strictly stronger than Einstein's equation with a scalar
source**: the flat metric with `φ ≡ 0`, `V(φ) = φ` solves the latter at every coupling and is not a
solution of the former, whose Klein–Gordon conjunct fails. -/
theorem satisfiesEinstein_and_not_isEinsteinScalarSolution (κ : ℝ) :
    SatisfiesEinstein 𝓘(ℝ, V) V 0 κ (scalarFieldStress 𝓘(ℝ, V) (fun _ ↦ 0) id) ∧
      ¬ IsEinsteinScalarSolution 𝓘(ℝ, V) V 0 κ (fun _ ↦ 0) id :=
  ⟨(satisfiesEinstein_metric_scalarFieldStress_and_not_kleinGordon κ 0).1,
    fun h ↦ (satisfiesEinstein_metric_scalarFieldStress_and_not_kleinGordon κ 0).2
      ((h.2 0).2.deriv).symm⟩

/-- **The density hypothesis of `isEinsteinScalarSolution_iff_of_dense` is forced**: the flat
metric with the smooth field `φ ≡ 0`, `dφ = 0` everywhere, and the smooth potential `V(φ) = φ`, at
`κ = 1`, solves Einstein's equation with the scalar source and not the Einstein–scalar system. -/
theorem not_isEinsteinScalarSolution_iff_satisfiesEinstein :
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ) 2 (fun _ : V ↦ (0 : ℝ)) ∧ ContDiff ℝ 1 (id : ℝ → ℝ) ∧
      ¬ (IsEinsteinScalarSolution 𝓘(ℝ, V) V 0 1 (fun _ ↦ 0) id ↔
        SatisfiesEinstein 𝓘(ℝ, V) V 0 1 (scalarFieldStress 𝓘(ℝ, V) (fun _ ↦ 0) id)) :=
  ⟨contMDiff_const, contDiff_id, fun h ↦ (satisfiesEinstein_and_not_isEinsteinScalarSolution 1).2
    (h.2 (satisfiesEinstein_and_not_isEinsteinScalarSolution 1).1)⟩

section Junk

open Filter Topology

/-- The step field `1_{x > 0}` on the line. -/
noncomputable def step (x : ℝ) : ℝ := if 0 < x then 1 else 0

theorem not_continuousAt_step : ¬ ContinuousAt step 0 := by
  intro h
  have h1 : Tendsto step (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ by
      simp [step, hx])
  have h0 : Tendsto step (𝓝[>] (0 : ℝ)) (𝓝 (step 0)) := h.tendsto.mono_left nhdsWithin_le_nhds
  have := tendsto_nhds_unique h1 h0
  simp [step] at this

/-- The junk differential of the step field is `0` everywhere, the jump included. -/
theorem mvfderiv_step (x : ℝ) : mvfderiv 𝓘(ℝ, ℝ) step x = 0 := by
  rw [mvfderiv_eq_fderiv]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : step =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [eventually_lt_nhds hx] with y hy
      simp [step, not_lt.2 hy.le]
    rw [hev.fderiv_eq, fderiv_const_apply]
    rfl
  · exact fderiv_zero_of_not_differentiableAt fun h ↦ not_continuousAt_step h.continuousAt
  · have hev : step =ᶠ[𝓝 x] fun _ ↦ 1 := by
      filter_upwards [eventually_gt_nhds hx] with y hy
      simp [step, hy]
    rw [hev.fderiv_eq, fderiv_const_apply]
    rfl

theorem gradient_step : gradient 𝓘(ℝ, ℝ) step = gradient 𝓘(ℝ, ℝ) (fun _ : ℝ ↦ (0 : ℝ)) := by
  funext x
  simp only [gradient, mvfderiv_step, mvfderiv_const]

theorem scalarFieldStress_step :
    scalarFieldStress 𝓘(ℝ, ℝ) step (fun _ ↦ 0) =
      scalarFieldStress 𝓘(ℝ, ℝ) (fun _ : ℝ ↦ (0 : ℝ)) (fun _ ↦ 0) := by
  funext x
  simp only [scalarFieldStress, mvfderiv_step, mvfderiv_const, ← gradient_step]

/-- The flat line solves the vacuum equation. -/
theorem satisfiesEinstein_line : SatisfiesEinstein 𝓘(ℝ, ℝ) ℝ 0 1 0 :=
  satisfiesEinstein_vectorSpace ℝ 1

/-- **The `C²` conjunct of `IsEinsteinScalarSolution` is forced**: on the flat line, the
discontinuous step field `1_{x > 0}` with `V = 0` satisfies Einstein's equation with its stress
tensor and `□φ = V'(φ)`, both read with junk derivatives (`mvfderiv` is `0` at the jump), at every
coupling; it is not a solution. -/
theorem step_not_isEinsteinScalarSolution (κ : ℝ) :
    ¬ ContinuousAt step 0 ∧
      SatisfiesEinstein 𝓘(ℝ, ℝ) ℝ 0 κ (scalarFieldStress 𝓘(ℝ, ℝ) step fun _ ↦ 0) ∧
      (∀ x, (pseudoLeviCivitaConnection 𝓘(ℝ, ℝ) ℝ).laplacian step x =
        deriv (fun _ : ℝ ↦ (0 : ℝ)) (step x)) ∧
      ¬ IsEinsteinScalarSolution 𝓘(ℝ, ℝ) ℝ 0 κ step fun _ ↦ 0 := by
  refine ⟨not_continuousAt_step, ?_, fun x ↦ ?_, fun h ↦
    not_continuousAt_step ((h.2 0).1.continuousAt)⟩
  · rw [scalarFieldStress_step, satisfiesEinstein_scalarFieldStress_const_iff]
    simpa using satisfiesEinstein_line
  · have hl : (pseudoLeviCivitaConnection 𝓘(ℝ, ℝ) ℝ).laplacian step =
        (pseudoLeviCivitaConnection 𝓘(ℝ, ℝ) ℝ).laplacian (fun _ : ℝ ↦ (0 : ℝ)) := by
      simp only [laplacian, gradient_step]
    rw [hl, laplacian_const]
    simp

/-- **The true derivative in `IsEinsteinScalarSolution` is forced**: on the flat line, `φ ≡ 0`
with the potential `V = |·|` satisfies Einstein's equation with its stress tensor and
`□φ = deriv V (φ)`, `deriv V 0` being the junk `0` at the kink, at every coupling; it is not a
solution. -/
theorem abs_not_isEinsteinScalarSolution (κ : ℝ) :
    SatisfiesEinstein 𝓘(ℝ, ℝ) ℝ 0 κ (scalarFieldStress 𝓘(ℝ, ℝ) (fun _ ↦ 0) fun t ↦ |t|) ∧
      (∀ x, (pseudoLeviCivitaConnection 𝓘(ℝ, ℝ) ℝ).laplacian (fun _ : ℝ ↦ (0 : ℝ)) x =
        deriv (fun t : ℝ ↦ |t|) 0) ∧
      ¬ IsEinsteinScalarSolution 𝓘(ℝ, ℝ) ℝ 0 κ (fun _ ↦ 0) fun t ↦ |t| := by
  refine ⟨?_, fun x ↦ by rw [laplacian_const, deriv_abs_zero]; rfl, fun h ↦
    not_differentiableAt_abs_zero (h.2 0).2.differentiableAt⟩
  rw [satisfiesEinstein_scalarFieldStress_const_iff]
  simpa using satisfiesEinstein_line

end Junk

section Action

open Filter Topology Module PseudoInnerProductSpace

/-- **`κ ≠ 0` is forced in `action_stationary_einsteinScalar_iff`**: at `κ = 0` the total action
does not see the field. On a pseudo-Euclidean space, `φ ≡ 0` with `V(φ) = φ` makes the action
stationary in the metric and in the field, while `□φ = 0 ≠ 1 = V'(φ)`. -/
theorem action_stationary_einsteinScalar_zero_coupling [MeasurableSpace V] [BorelSpace V]
    {k : ℕ} [Fact (finrank ℝ V = k + 1)] :
    ((∀ (h : Π x : V, TangentSpace 𝓘(ℝ, V) x →L[ℝ] TangentSpace 𝓘(ℝ, V) x →L[ℝ] ℝ)
      (K : Set V),
      ContMDiff 𝓘(ℝ, V) (𝓘(ℝ, V).prod 𝓘(ℝ, V →L[ℝ] V →L[ℝ] ℝ)) 2
        (fun y ↦ TotalSpace.mk' (V →L[ℝ] V →L[ℝ] ℝ)
          (E := fun y ↦ TangentSpace 𝓘(ℝ, V) y →L[ℝ] TangentSpace 𝓘(ℝ, V) y →L[ℝ] ℝ) y (h y)) →
      (∀ x a b, h x a b = h x b a) → IsCompact K → (∀ x ∉ K, h x = 0) →
      ∀ (gs : ℝ → ContMDiffPseudoRiemannianMetric 𝓘(ℝ, V) 2 V (TangentSpace 𝓘(ℝ, V) : V → Type _))
        (covs : ℝ → CovariantDerivative 𝓘(ℝ, V) V (TangentSpace 𝓘(ℝ, V) : V → Type _))
        [∀ s, ContMDiffCovariantDerivative (covs s) 1],
        (∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, (gs s).pseudoInner x =
          ((PseudoInnerProductSpace.sharpEquiv (TangentSpace 𝓘(ℝ, V) x)).symm :
          TangentSpace 𝓘(ℝ, V) x →L[ℝ] TangentSpace 𝓘(ℝ, V) x →L[ℝ] ℝ) + s • h x) →
        (∀ᶠ s in 𝓝 (0 : ℝ),
          letI := (gs s).toPseudoInnerProductSpace; (covs s).IsPseudoLeviCivitaConnection) →
        HasDerivAt (fun s ↦ Manifold.densityIntegral 𝓘(ℝ, V) (fun x ↦
            ((letI := (gs s).toPseudoInnerProductSpace; (covs s).scalarCurvature x) - 2 * 0) •
                Manifold.volumeDensity (n := k + 1) 𝓘(ℝ, V) (gs s).pseudoInner x -
              ((pseudoLeviCivitaConnection 𝓘(ℝ, V) V).scalarCurvature x - 2 * 0) •
                Manifold.volumeDensity (n := k + 1) 𝓘(ℝ, V)
                  (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace 𝓘(ℝ, V) y)) x) +
            2 * 0 * -Manifold.densityIntegral 𝓘(ℝ, V) (fun x ↦
              (2⁻¹ * mvfderiv 𝓘(ℝ, V) (fun _ ↦ (0 : ℝ)) x (((gs s).pseudoInner x).inverse
                (mvfderiv 𝓘(ℝ, V) (fun _ ↦ (0 : ℝ)) x)) + id (0 : ℝ)) •
                  Manifold.volumeDensity (n := k + 1) 𝓘(ℝ, V) (gs s).pseudoInner x -
                (2⁻¹ * pseudoInner ℝ (gradient 𝓘(ℝ, V) (fun _ ↦ (0 : ℝ)) x)
                  (gradient 𝓘(ℝ, V) (fun _ ↦ (0 : ℝ)) x) + id (0 : ℝ)) •
                  Manifold.volumeDensity (n := k + 1) 𝓘(ℝ, V)
                    (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace 𝓘(ℝ, V) y)) x)) 0 0) ∧
      ∀ (ψ : V → ℝ) (K : Set V), ContMDiff 𝓘(ℝ, V) 𝓘(ℝ) ∞ ψ → IsCompact K →
        (∀ x ∉ K, ψ x = 0) →
        HasDerivAt (fun s : ℝ ↦ Manifold.densityIntegral 𝓘(ℝ, V) (fun x ↦
            ((pseudoLeviCivitaConnection 𝓘(ℝ, V) V).scalarCurvature x - 2 * 0) •
                Manifold.volumeDensity (n := k + 1) 𝓘(ℝ, V) (fun y ↦ (ContinuousLinearEquiv.symm
                  (PseudoInnerProductSpace.sharpEquiv (TangentSpace 𝓘(ℝ, V) y)) : TangentSpace 𝓘(ℝ,
                    V) y →L[ℝ]
                    TangentSpace 𝓘(ℝ, V) y →L[ℝ] ℝ)) x -
              ((pseudoLeviCivitaConnection 𝓘(ℝ, V) V).scalarCurvature x - 2 * 0) •
                Manifold.volumeDensity (n := k + 1) 𝓘(ℝ, V)
                  (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace 𝓘(ℝ, V) y)) x) +
            2 * 0 * -Manifold.densityIntegral 𝓘(ℝ, V) (fun x ↦
              (2⁻¹ * mvfderiv 𝓘(ℝ, V) ((fun _ : V ↦ (0 : ℝ)) + s • ψ : V → ℝ) x
                  ((((PseudoInnerProductSpace.sharpEquiv (TangentSpace 𝓘(ℝ,
                    V) x)).symm : TangentSpace 𝓘(ℝ, V) x →L[ℝ]
                    TangentSpace 𝓘(ℝ, V) x →L[ℝ] ℝ)).inverse
                    (mvfderiv 𝓘(ℝ, V) ((fun _ : V ↦ (0 : ℝ)) + s • ψ : V → ℝ) x)) +
                  id (((fun _ : V ↦ (0 : ℝ)) + s • ψ : V → ℝ) x)) •
                Manifold.volumeDensity (n := k + 1) 𝓘(ℝ, V) (fun y ↦ (ContinuousLinearEquiv.symm
                  (PseudoInnerProductSpace.sharpEquiv (TangentSpace 𝓘(ℝ, V) y)) : TangentSpace 𝓘(ℝ,
                    V) y →L[ℝ]
                    TangentSpace 𝓘(ℝ, V) y →L[ℝ] ℝ)) x -
                (2⁻¹ * pseudoInner ℝ (gradient 𝓘(ℝ, V) (fun _ ↦ (0 : ℝ)) x)
                  (gradient 𝓘(ℝ, V) (fun _ ↦ (0 : ℝ)) x) + id (0 : ℝ)) •
                  Manifold.volumeDensity (n := k + 1) 𝓘(ℝ, V)
                    (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace 𝓘(ℝ, V) y)) x)) 0 0) ∧
      ¬ IsEinsteinScalarSolution 𝓘(ℝ, V) V 0 0 (fun _ ↦ 0) id := by
  refine ⟨⟨(isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection
    𝓘(ℝ, V)).action_stationary_scalarField_iff
    0 0 contMDiff_const continuous_const |>.2 ?_, fun ψ K _ _ _ ↦
      (hasDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by beta_reduce; rw [mul_zero, zero_mul, add_zero])⟩,
    fun h ↦ ?_⟩
  · rw [scalarFieldStress_zero_id]
    exact satisfiesEinstein_vectorSpace V 0
  · simpa using (h.2 0).2.deriv

end Action

section Line

open Module ContinuousLinearMap

/-! A non-constant solution: the coordinate of the flat line. -/

/-- The line is one-dimensional, the degree of its densities. -/
local instance instFactFinrankLine : Fact (finrank ℝ ℝ = 0 + 1) := ⟨by simp⟩

theorem inner_line (x : ℝ) (u v : TangentSpace 𝓘(ℝ, ℝ) x) :
    pseudoInner ℝ u v =
      NormedSpace.fromTangentSpace (𝕜 := ℝ) x u * NormedSpace.fromTangentSpace (𝕜 := ℝ) x v :=
  Real.inner_apply u v

theorem mvfderiv_id_line (x : ℝ) (u : TangentSpace 𝓘(ℝ, ℝ) x) :
    mvfderiv 𝓘(ℝ, ℝ) (id : ℝ → ℝ) x u = NormedSpace.fromTangentSpace (𝕜 := ℝ) x u :=
  (congrArg (fun A : TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] ℝ ↦ A u)
    (mvfderiv_eq_fderiv (𝕜 := ℝ) (f := (id : ℝ → ℝ)) (x := x))).trans
      (by rw [fderiv_id]; rfl)

theorem gradient_id_line (x : ℝ) :
    gradient 𝓘(ℝ, ℝ) (id : ℝ → ℝ) x = (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm 1 :=
  gradient_eq_iff.2 fun w ↦ by
    rw [inner_line, mvfderiv_id_line, ContinuousLinearEquiv.apply_symm_apply, one_mul]

theorem trivialTangent_unit_line (x : ℝ) :
    trivialTangent ℝ ℝ (fun y ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm 1) x = 0 := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [trivialTangent_apply_eq_mvfderiv]
  simp
  rfl

theorem laplacian_id_line (x : ℝ) :
    (pseudoLeviCivitaConnection 𝓘(ℝ, ℝ) ℝ).laplacian (id : ℝ → ℝ) x = 0 := by
  rw [← isPseudoLeviCivitaConnection_trivialTangent.laplacian_eq
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection 𝓘(ℝ, ℝ))
    (((contMDiff_id (I := 𝓘(ℝ, ℝ)) (n := 2)).gradient (n := 1) x).mdifferentiableAt
      one_ne_zero), laplacian_apply, funext gradient_id_line, trivialTangent_unit_line]
  simp

theorem scalarFieldStress_id_line :
    scalarFieldStress 𝓘(ℝ, ℝ) (id : ℝ → ℝ) (fun _ ↦ 0) = fun x ↦
      ((2⁻¹ : ℝ) • PseudoInnerProductSpace.pseudoInnerSL :
        TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] ℝ) := by
  funext x
  refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
  rw [scalarFieldStress_apply, gradient_id_line, inner_line, mvfderiv_id_line, mvfderiv_id_line,
    ContinuousLinearEquiv.apply_symm_apply, smul_apply,
    smul_apply, PseudoInnerProductSpace.pseudoInnerSL_apply, inner_line, smul_eq_mul]
  ring

/-- **A non-constant solution of the Einstein–scalar system**: on the flat line, the coordinate
`φ(x) = x` with `V = 0` and `Λ = κ / 2`, at every coupling: `dφ ≠ 0`, `T = ½ g`, `□φ = 0`. -/
theorem isEinsteinScalarSolution_id_line (κ : ℝ) :
    IsEinsteinScalarSolution 𝓘(ℝ, ℝ) ℝ (κ / 2) κ id (fun _ ↦ 0) := by
  refine ⟨?_, fun x ↦ ⟨contMDiffAt_id, ?_⟩⟩
  · rw [scalarFieldStress_id_line]
    refine (satisfiesEinstein_smul_pseudoInnerSL_iff (κ' := 1)).2 ?_
    rw [mul_comm, ← div_eq_inv_mul, sub_self]
    exact satisfiesEinstein_line
  · rw [laplacian_id_line]
    exact hasDerivAt_const _ _

/-- **The action is stationary in the field at the non-constant solution**: on the flat line,
`S_φ[g; x + s ψ]` with `V = 0` has derivative `0` at `s = 0` for every compactly supported `C¹`
test field, the kinetic term moving with `ψ`
(`IsPseudoLeviCivitaConnection.forall_hasDerivAt_scalarFieldAction_add_smul_iff`, `□φ = 0`). -/
theorem hasDerivAt_scalarFieldAction_id_line {ψ : ℝ → ℝ} (hψ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) 1 ψ)
    {K : Set ℝ}
    (hK : IsCompact K) (hψK : ∀ x ∉ K, ψ x = 0) :
    HasDerivAt (fun s : ℝ ↦ -Manifold.densityIntegral 𝓘(ℝ, ℝ) (fun x ↦
        (2⁻¹ * pseudoInner ℝ (gradient 𝓘(ℝ, ℝ) (id + s • ψ) x) (gradient 𝓘(ℝ, ℝ) (id + s • ψ) x) +
            0) • Manifold.volumeDensity (n := 0 + 1) 𝓘(ℝ, ℝ)
              (fun y ↦ PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ)
                (E := TangentSpace 𝓘(ℝ, ℝ) y)) x -
          (2⁻¹ * pseudoInner ℝ (gradient 𝓘(ℝ, ℝ) id x) (gradient 𝓘(ℝ, ℝ) id x) + 0) •
            Manifold.volumeDensity (n := 0 + 1) 𝓘(ℝ, ℝ)
              (fun y ↦ PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ)
                (E := TangentSpace 𝓘(ℝ, ℝ) y)) x)) 0 0 :=
  ((isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection
    𝓘(ℝ, ℝ)).forall_hasDerivAt_scalarFieldAction_add_smul_iff (k := 0) le_rfl (by norm_num)
      contMDiff_id (contDiff_const (c := (0 : ℝ)))).2
    (fun x ↦ by rw [laplacian_id_line, deriv_const]) ψ K hψ hK hψK

section Falsifiers

open PseudoInnerProductSpace

/-- `⟪∇x, ∇ψ⟫ = ψ'` on the flat line. -/
theorem inner_gradient_id_gradient {ψ : ℝ → ℝ} {x a : ℝ} (hψ : HasDerivAt ψ a x) :
    pseudoInner ℝ (gradient 𝓘(ℝ, ℝ) (id : ℝ → ℝ) x) (gradient 𝓘(ℝ, ℝ) ψ x) = a := by
  rw [real_pseudoInner_comm, inner_gradient_left, gradient_id_line]
  exact (congrArg (fun A : TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] ℝ ↦
    A ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm 1))
      (mvfderiv_eq_fderiv (𝕜 := ℝ) (f := ψ) (x := x))).trans hψ.deriv

/-- **Green's identity without compact support is false** on the flat line with `φ = x`: it would
give `∫ h dvol = 0` for every test function `h` (take `ψ = ∫₀ˣ h`, `⟪∇x, ∇ψ⟫ = h`), and the
fundamental lemma then `1 = 0`. -/
theorem green_without_compact_support_false
    (H : ∀ ψ : ℝ → ℝ, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) 1 ψ →
      Manifold.densityIntegral 𝓘(ℝ, ℝ) (fun x ↦
        (ψ x * (pseudoLeviCivitaConnection 𝓘(ℝ, ℝ) ℝ).laplacian (id : ℝ → ℝ) x) •
          Manifold.volumeDensity (n := 0 + 1) 𝓘(ℝ, ℝ)
            (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace 𝓘(ℝ, ℝ) y)) x) =
        -Manifold.densityIntegral 𝓘(ℝ, ℝ) (fun x ↦
          pseudoInner ℝ (gradient 𝓘(ℝ, ℝ) (id : ℝ → ℝ) x) (gradient 𝓘(ℝ, ℝ) ψ x) •
            Manifold.volumeDensity (n := 0 + 1) 𝓘(ℝ, ℝ)
              (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace 𝓘(ℝ, ℝ) y)) x)) :
    False := by
  refine one_ne_zero (Manifold.eq_zero_of_forall_densityIntegral_volumeDensity_eq_zero
    (n := 0 + 1) 𝓘(ℝ, ℝ) (r := ∞) le_rfl
    (contMDiff_pseudoInnerSL 𝓘(ℝ, ℝ) 0 ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _))
    (f := fun _ : ℝ ↦ (1 : ℝ)) continuous_const (fun h hh _ ↦ ?_) (x := 0)
    fun v hv ↦ PseudoInnerProductSpace.pseudoInner_nondegenerate v hv)
  have hc : Continuous h := hh.continuous
  have hd (x : ℝ) : HasDerivAt (fun u ↦ ∫ t in (0 : ℝ)..u, h t) (h x) x :=
    (hc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have he : deriv (fun u ↦ ∫ t in (0 : ℝ)..u, h t) = h := funext fun x ↦ (hd x).deriv
  have hψ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) 1 (fun u ↦ ∫ t in (0 : ℝ)..u, h t) := by
    rw [contMDiff_iff_contDiff, contDiff_one_iff_deriv, he]
    exact ⟨fun x ↦ (hd x).differentiableAt, hc⟩
  have hz : (fun x : ℝ ↦ (0 : ℝ) • Manifold.volumeDensity (n := 0 + 1) 𝓘(ℝ, ℝ)
      (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace 𝓘(ℝ, ℝ) y)) x) = 0 :=
    funext fun x ↦ Module.Density.ext fun b ↦ zero_mul _
  have h1 : (fun x : ℝ ↦ (h x • Manifold.volumeDensity (n := 0 + 1) 𝓘(ℝ, ℝ)
      (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace 𝓘(ℝ, ℝ) y)) x).smulRight (1 : ℝ)) =
      fun x ↦ h x • Manifold.volumeDensity (n := 0 + 1) 𝓘(ℝ, ℝ)
        (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace 𝓘(ℝ, ℝ) y)) x :=
    funext fun x ↦ Module.Density.ext fun b ↦ mul_one _
  have HH := H _ hψ
  simp only [laplacian_id_line, mul_zero, inner_gradient_id_gradient (hd _)] at HH
  rw [hz, Manifold.densityIntegral_zero] at HH
  rw [h1]
  linarith

/-- **The compact support of `ψ` in Green's identity is forced**
(`IsPseudoLeviCivitaConnection.densityIntegral_mul_laplacian_mul_volumeDensity`):
the statement with it deleted, already for a `C²` field `φ` and a `C¹` field `ψ` on the flat line,
is false. -/
theorem green_deleted_false
    (Hgen : ∀ {cov : CovariantDerivative 𝓘(ℝ, ℝ) ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)},
      cov.IsPseudoLeviCivitaConnection → ∀ {φ ψ : ℝ → ℝ}, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) 2 φ →
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) 1 ψ →
      Manifold.densityIntegral 𝓘(ℝ, ℝ) (fun x ↦ (ψ x * cov.laplacian φ x) •
          Manifold.volumeDensity (n := 0 + 1) 𝓘(ℝ, ℝ)
            (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace 𝓘(ℝ, ℝ) y)) x) =
        -Manifold.densityIntegral 𝓘(ℝ, ℝ) (fun x ↦
          pseudoInner ℝ (gradient 𝓘(ℝ, ℝ) φ x) (gradient 𝓘(ℝ, ℝ) ψ x) •
            Manifold.volumeDensity (n := 0 + 1) 𝓘(ℝ, ℝ)
              (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace 𝓘(ℝ, ℝ) y)) x)) :
    False :=
  green_without_compact_support_false fun _ hψ ↦
    Hgen (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection _) contMDiff_id hψ

/-- A compactly supported analytic function on `ℝ` vanishes. -/
theorem eq_zero_of_contMDiff_omega {ψ : ℝ → ℝ} (hψ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ω ψ) {K : Set ℝ}
    (hK : IsCompact K) (hψK : ∀ x ∉ K, ψ x = 0) : ψ = 0 := by
  obtain ⟨z, hz⟩ := (Set.ne_univ_iff_exists_notMem K).1 hK.ne_univ
  exact funext fun x ↦ ((contMDiff_iff_contDiff.1 hψ).analyticOnNhd (s := Set.univ))
    |>.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ z)
      (Filter.eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hz) hψK) (Set.mem_univ x)

/-- **The bound `r ≤ ∞` of the Klein–Gordon readout is forced**
(`IsPseudoLeviCivitaConnection.forall_hasDerivAt_scalarFieldAction_add_smul_iff`):
at `r = ω` every compactly supported analytic test field on the line vanishes, so `φ ≡ 0` with
`V = id` is stationary, while `□0 = 0 ≠ 1 = V'(0)`. -/
theorem kleinGordon_readout_omega_false
    (H : (∀ (ψ : ℝ → ℝ) (K : Set ℝ), ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ω ψ → IsCompact K →
      (∀ x ∉ K, ψ x = 0) →
      HasDerivAt (fun s : ℝ ↦ -Manifold.densityIntegral 𝓘(ℝ, ℝ) (fun x ↦
        (2⁻¹ * pseudoInner ℝ (gradient 𝓘(ℝ, ℝ) ((fun _ : ℝ ↦ (0 : ℝ)) + s • ψ) x)
            (gradient 𝓘(ℝ, ℝ) ((fun _ : ℝ ↦ (0 : ℝ)) + s • ψ) x) +
            id (((fun _ : ℝ ↦ (0 : ℝ)) + s • ψ : ℝ → ℝ) x)) •
            Manifold.volumeDensity (n := 0 + 1) 𝓘(ℝ, ℝ)
              (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace 𝓘(ℝ, ℝ) y)) x -
          (2⁻¹ * pseudoInner ℝ (gradient 𝓘(ℝ, ℝ) (fun _ : ℝ ↦ (0 : ℝ)) x)
            (gradient 𝓘(ℝ, ℝ) (fun _ : ℝ ↦ (0 : ℝ)) x) + id ((fun _ : ℝ ↦ (0 : ℝ)) x)) •
            Manifold.volumeDensity (n := 0 + 1) 𝓘(ℝ, ℝ)
              (fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace 𝓘(ℝ, ℝ) y)) x)) 0 0) ↔
      ∀ x, (pseudoLeviCivitaConnection 𝓘(ℝ, ℝ) ℝ).laplacian (fun _ : ℝ ↦ (0 : ℝ)) x =
        deriv id ((fun _ : ℝ ↦ (0 : ℝ)) x)) :
    False := by
  have h := H.1 fun ψ K hψ hK hψK ↦ by
    obtain rfl := eq_zero_of_contMDiff_omega hψ hK hψK
    simp only [smul_zero, add_zero, sub_self]
    exact hasDerivAt_const _ _
  simpa using h 0

end Falsifiers

end Line

end EinsteinScalarTest

namespace EinsteinScalarDeSitterTest

open Module

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]

attribute [local instance] PseudoInnerProductSpace.prodDiff

/-- **De Sitter space solves the Einstein–scalar system** with the constant field `φ ≡ 0` and the
potential `V(φ) = 1 + φ²`, at `Λ = 0` and `κ = 3 / ℓ²`: `V'(0) = 0`, and `V(0) = 1` is the vacuum
energy of curvature `3 / ℓ²`. -/
theorem isEinsteinScalarSolution_deSitter_four [Fact (finrank ℝ (F × ℝ) = 4 + 1)] {ℓ : ℝ}
    [NeZero ℓ] :
    IsEinsteinScalarSolution (𝓡 4) (pseudosphere (F × ℝ) (ℓ ^ 2)) 0 (3 / ℓ ^ 2) (fun _ ↦ 0)
      (fun t ↦ 1 + t ^ 2) :=
  isEinsteinScalarSolution_const_deSitter_four F
    (by simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).const_add 1) (by ring)

end EinsteinScalarDeSitterTest
