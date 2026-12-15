/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Conformal.Yamabe
import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.StressEnergy
meta import Lean.Util.CollectAxioms
meta import Lean.Elab.Command
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Hessian
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Minkowski
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita

/-!
# Gradient and metric-dual connection regressions

For the Lorentzian metric `dx² - dt²`, the function `xt` has gradient `(t, -x)`,
with negative squared length at `(1, 0)`. The constant Lorentzian connection gives
`□(t²) = -2`, also tested through the metric-dual connection formula. The final example
obtains the native Hessian trace identity for the constructed Levi-Civita connection.
-/

public noncomputable section

open Bundle CovariantDerivative NormedSpace PseudoRiemannian
open scoped Manifold ContDiff

namespace MetricOperatorsRegression

section Lorentzian

local notation "P" => ℝ × ℝ
local notation "I" => 𝓘(ℝ, P)
local notation "TM" => (TangentSpace I : P → Type _)

attribute [local instance] PseudoInnerProductSpace.prodDiff tangentPseudoInnerProductSpace

theorem inner_model (x : P) (u v : TM x) : pseudoInner ℝ u v =
    (fromTangentSpace (𝕜 := ℝ) x u).1 * (fromTangentSpace (𝕜 := ℝ) x v).1 -
    (fromTangentSpace (𝕜 := ℝ) x u).2 * (fromTangentSpace (𝕜 := ℝ) x v).2 := by
  change PseudoInnerProductSpace.prodDiffSL ℝ ℝ
    (fromTangentSpace (𝕜 := ℝ) x u) (fromTangentSpace (𝕜 := ℝ) x v) = _
  simp only [PseudoInnerProductSpace.prodDiffSL_apply, Real.inner_apply]

theorem deriv_model (f : P → ℝ) (x : P) (v : TM x) :
    mvfderiv I f x v = fderiv ℝ f x (fromTangentSpace (𝕜 := ℝ) x v) :=
  congrArg (fun A : TM x →L[ℝ] ℝ ↦ A v) (mvfderiv_eq_fderiv (𝕜 := ℝ) (f := f) (x := x))

theorem gradient_product (x : P) :
    gradient I (fun y : P ↦ y.1 * y.2) x =
      (fromTangentSpace (𝕜 := ℝ) x).symm (x.2, -x.1) := by
  apply gradient_eq_iff.mpr
  intro v
  rw [inner_model, deriv_model]
  have hd : fderiv ℝ (fun y : P ↦ y.1 * y.2) x =
      x.1 • ContinuousLinearMap.snd ℝ ℝ ℝ + x.2 • ContinuousLinearMap.fst ℝ ℝ ℝ :=
    (hasFDerivAt_fst.mul hasFDerivAt_snd).fderiv
  rw [hd]
  simp
  ring

example : pseudoInner ℝ (gradient I (fun y : P ↦ y.1 * y.2) (1, 0))
    (gradient I (fun y : P ↦ y.1 * y.2) (1, 0)) = -1 := by
  rw [gradient_product, inner_model]
  simp

-- Analytic regularity is available for a genuinely indefinite metric and a nonconstant function.
example : ContMDiff I (I).tangent ω (T% (gradient I (fun y : P ↦ y.1 * y.2))) := by
  exact (show ContMDiff I 𝓘(ℝ) (ω + 1) (fun y : P ↦ y.1 * y.2) from
    contMDiff_iff_contDiff.mpr (contDiff_fst.mul contDiff_snd)).gradient


@[expose] noncomputable def model (σ : ∀ x : P, TM x) : P → P :=
  fun x ↦ fromTangentSpace (𝕜 := ℝ) x (σ x)

theorem model_mdiff {σ : ∀ x : P, TM x} {x : P}
    (hσ : MDifferentiableAt I (I).tangent (T% σ) x) : DifferentiableAt ℝ (model σ) x := by
  have h := (contMDiff_snd_tangentBundle_modelSpace P I (n := 1)).mdifferentiableAt
    (by simp) |>.comp x hσ
  exact mdifferentiableAt_iff_differentiableAt.mp h

@[expose] noncomputable def flatConnection : CovariantDerivative I P TM where
  toFun σ x := (fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap ∘L
    fderiv ℝ (model σ) x ∘L (fromTangentSpace (𝕜 := ℝ) x).toContinuousLinearMap
  isCovariantDerivativeOnUniv := by
    constructor
    · intro σ τ x hσ hτ _
      have hs := model_mdiff hσ
      have ht := model_mdiff hτ
      have hadd : model (σ + τ) = model σ + model τ := by ext y <;> simp [model]
      rw [hadd, fderiv_add hs ht]
      ext v
      simp
    · intro σ g x hσ hg _
      have hs := model_mdiff hσ
      have hg' := mdifferentiableAt_iff_differentiableAt.mp hg
      have hsmul : model (g • σ) = g • model σ := by ext y <;> simp [model]
      rw [hsmul, fderiv_smul hg' hs]
      ext v
      simp [-mvfderiv_eq_fderiv, model, deriv_model]

theorem flat_metric_compatible : flatConnection.IsPseudoMetricCompatible := by
  rw [isPseudoMetricCompatible_iff]
  intro x X σ τ _ hσ hτ
  have hs := model_mdiff hσ
  have ht := model_mdiff hτ
  have hinner : (fun y ↦ pseudoInner ℝ (σ y) (τ y)) =
      fun y ↦ (model σ y).1 * (model τ y).1 - (model σ y).2 * (model τ y).2 := by
    ext y
    exact inner_model y (σ y) (τ y)
  rw [hinner, deriv_model]
  have hd := ((hs.hasFDerivAt.fst.mul ht.hasFDerivAt.fst).sub
    (hs.hasFDerivAt.snd.mul ht.hasFDerivAt.snd)).fderiv
  erw [hd]
  change _ = PseudoInnerProductSpace.prodDiffSL ℝ ℝ
    (fromTangentSpace (𝕜 := ℝ) x (flatConnection σ x (X x))) (model τ x) +
    PseudoInnerProductSpace.prodDiffSL ℝ ℝ (model σ x)
      (fromTangentSpace (𝕜 := ℝ) x (flatConnection τ x (X x)))
  simp [flatConnection, model, PseudoInnerProductSpace.prodDiffSL_apply]
  ring

theorem gradient_time (x : P) : gradient I (fun y : P ↦ y.2) x =
    (fromTangentSpace (𝕜 := ℝ) x).symm (0, -1) := by
  apply gradient_eq_iff.mpr
  intro v
  rw [inner_model, deriv_model, fderiv_snd]
  simp

theorem wave_time (x : P) : flatConnection.divergence (gradient I (fun y : P ↦ y.2)) x = 0 := by
  rw [divergence_apply]
  have hg : gradient I (fun y : P ↦ y.2) =
      fun y ↦ (fromTangentSpace (𝕜 := ℝ) y).symm (0, -1) := funext gradient_time
  rw [hg]
  have hm : model (fun y ↦ (fromTangentSpace (𝕜 := ℝ) y).symm (0, -1)) =
      fun _ ↦ (0, -1) := by
    funext y
    simp [model]
  have hc : flatConnection (fun y ↦ (fromTangentSpace (𝕜 := ℝ) y).symm (0, -1)) x = 0 := by
    change (fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap ∘L
      fderiv ℝ (model (fun y ↦ (fromTangentSpace (𝕜 := ℝ) y).symm (0, -1))) x ∘L
      (fromTangentSpace (𝕜 := ℝ) x).toContinuousLinearMap = 0
    rw [hm]
    simp
  rw [hc]
  simp

theorem wave_time_square (x : P) :
    flatConnection.divergence (gradient I (fun y : P ↦ y.2 * y.2)) x = -2 := by
  have ht : ContMDiffAt I 𝓘(ℝ) 2 (fun y : P ↦ y.2) x :=
    contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
  suffices flatConnection.divergence (gradient I
      ((fun y : P ↦ y.2) * (fun y : P ↦ y.2))) x = -2 from this
  rw [flatConnection.divergence_gradient_mul ht ht, wave_time, gradient_time, inner_model]
  simp

-- The dual-connection trace agrees with the directly computed negative principal part.
example (x : P) : LinearMap.trace ℝ (TM x)
    ((PseudoInnerProductSpace.sharpL (TM x)).comp
      ((flatConnection.homBundle (trivial I P ℝ))
        (mvfderiv I (fun y : P ↦ y.2 * y.2)) x)).toLinearMap = -2 := by
  have ht : ContMDiffAt I 𝓘(ℝ) 2 (fun y : P ↦ y.2 * y.2) x :=
    contMDiffAt_iff_contDiffAt.mpr (contDiffAt_snd.mul contDiffAt_snd)
  rw [← IsPseudoMetricCompatible.divergence_gradient_eq_trace flatConnection
      flat_metric_compatible ht]
  exact wave_time_square x

end Lorentzian

section LeviCivita

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]

-- Compatibility is supplied by the Levi-Civita construction, with no assumed connection laws.
example {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    laplacian I f x = LinearMap.trace ℝ (TangentSpace I x)
      ((PseudoInnerProductSpace.sharpL (TangentSpace I x)).comp
        ((pseudoLeviCivitaConnection I M).hessian (trivial I M ℝ) f x)).toLinearMap :=
  (isPseudoMetricCompatible_pseudoLeviCivitaConnection I).divergence_gradient_eq_trace_hessian hf

end LeviCivita

end MetricOperatorsRegression

open Lean Elab Command CovariantDerivative in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[
      ``ContMDiffAt.eventually_mdifferentiableAt,
      ``divergence_gradient_add,
      ``divergence_gradient_mul,
      ``divergence_gradient_comp,
      ``divergence_gradient_exp,
      ``IsPseudoLeviCivitaConnection.divergence_gradient_exp_two_mul,
      ``IsPseudoLeviCivitaConnection.yamabeOperator_exp_two_mul,
      ``IsPseudoMetricCompatible.divergenceBilin_scalarFieldStress_sub_torsion,
      ``IsPseudoMetricCompatible.divergenceBilin_scalarFieldStress,
      ``IsPseudoMetricCompatible.divergenceBilin_scalarFieldStress_eq_zero,
      ``IsPseudoMetricCompatible.divergenceBilin_scalarFieldStress_eq_zero_iff,
      ``PseudoRiemannian.SatisfiesEinstein.kleinGordon_of_scalarFieldStress] do
    let extra := (← collectAxioms name).filter fun ax ↦ !allowed.contains ax
    unless extra.isEmpty do
      throwError "{name} uses additional axioms {extra}"
