/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.CurvatureInChart
public import PseudoRiemannian.ToMathlib.Analysis.Calculus.FDeriv.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The static spherically symmetric form in coordinates

In the chart `(t, r, θ, φ)` of spacetime, indexed by `Fin 1 ⊕ Fin 3`, the static spherically
symmetric form is `-f(r) dt² + f(r)⁻¹ dr² + r² dθ² + r² sin² θ dφ²` (`staticSphericalForm`). This
file computes its Christoffel symbols, the derivative of the Christoffel symbols, the components
`R^ρ_{σμν}` of its Riemann tensor and its Ricci tensor, all through the library's coordinate
readouts `christoffel`, `riemannInChartLM` and `ricciInChart`: no second chart calculus is
introduced. The Ricci tensor is `Λ g` exactly when `r f' + f = 1 - Λ r²` and
`r f'' + 2 f' = -2 Λ r` (`ricciInChart_staticSphericalForm_eq_smul_iff`), the vacuum equations
whose solutions are the Kottler lapses `1 - 2m/r - Λ r²/3`.

The point needs `r ≠ 0`, `f(r) ≠ 0` and `sin θ ≠ 0`, where the form is nondegenerate, `f`
differentiable near `r` and `f'` differentiable at `r`. The readout `riemannInChartLM` uses the
Fréchet derivative of the Christoffel map, which exists only when all its components are
differentiable, so `f'` differentiable at `r` enters every component, not only those containing
`f''`.

## Main definitions

* `PseudoRiemannian.SpacetimeChart`: the coordinates `Fin 1 ⊕ Fin 3 → ℝ`, with `t = inl 0`,
  `r = inr 0`, `θ = inr 1`, `φ = inr 2`.
* `PseudoRiemannian.staticSphericalForm f`: the field of forms
  `diag(-f(r), f(r)⁻¹, r², r² sin² θ)`.
* `PseudoRiemannian.riemannComponent g z ρ σ μ ν`: the component
  `R^ρ_{σμν} = dx^ρ (R(∂_μ, ∂_ν) ∂_σ)` of `riemannInChartLM g z`.

## Main statements

* `PseudoRiemannian.christoffel_staticSphericalForm`: the Christoffel symbols.
* `PseudoRiemannian.fderiv_christoffel_staticSphericalForm`: their derivative.
* `PseudoRiemannian.riemannComponent_ttrtr`, `riemannComponent_rttr`,
  `riemannComponent_rthetathetar`, `riemannComponent_rphiphir`, `riemannComponent_thetattheta`,
  `riemannComponent_phittphi`, `riemannComponent_thetaphithetaphi`: seven components of the
  Riemann tensor.
* `PseudoRiemannian.ricciInChart_staticSphericalForm`: the Ricci tensor,
  `R_tt = (f/2)(f'' + 2f'/r)`, `R_rr = -(f'' + 2f'/r)/(2f)`, `R_θθ = 1 - f - r f'` and
  `R_φφ = sin² θ R_θθ`, the rest zero.
* `PseudoRiemannian.ricciInChart_staticSphericalForm_eq_smul_iff`: **the vacuum equations with a
  cosmological constant**: `Ric = Λ g` iff `r f' + f = 1 - Λ r²` and `r f'' + 2 f' = -2Λ r`.

## References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Lemma 3.38 (curvature in coordinates) and Chapter 13 (the static spherical
  form, there with `Λ = 0`).
-/

open Filter
open scoped Topology

namespace PseudoRiemannian

@[expose] public section

/-- The spacetime chart `(t, r, θ, φ)`, indexed by `Fin 1 ⊕ Fin 3`: `t = inl 0`, `r = inr 0`,
`θ = inr 1`, `φ = inr 2`. -/
abbrev SpacetimeChart : Type := Fin 1 ⊕ Fin 3 → ℝ

/-- The static spherically symmetric form `-f(r) dt² + f(r)⁻¹ dr² + r² dθ² + r² sin² θ dφ²`,
a field of continuous bilinear forms on the spacetime chart. -/
noncomputable def staticSphericalForm (f : ℝ → ℝ) (z : SpacetimeChart) :
    SpacetimeChart →L[ℝ] SpacetimeChart →L[ℝ] ℝ :=
  let P (i : Fin 1 ⊕ Fin 3) : SpacetimeChart →L[ℝ] ℝ := ContinuousLinearMap.proj i
  (-f (z (.inr 0))) • (P (.inl 0)).smulRight (P (.inl 0)) +
    (f (z (.inr 0)))⁻¹ • (P (.inr 0)).smulRight (P (.inr 0)) +
    (z (.inr 0) ^ 2) • (P (.inr 1)).smulRight (P (.inr 1)) +
    (z (.inr 0) ^ 2 * Real.sin (z (.inr 1)) ^ 2) • (P (.inr 2)).smulRight (P (.inr 2))

/-- The component `R^ρ_{σμν} = dx^ρ (R(∂_μ, ∂_ν) ∂_σ)` of the coordinate Riemann tensor of a field
of forms, in the index order of Misner–Thorne–Wheeler. -/
noncomputable def riemannComponent
    (g : SpacetimeChart → SpacetimeChart →L[ℝ] SpacetimeChart →L[ℝ] ℝ) (z : SpacetimeChart)
    (ρ σ μ ν : Fin 1 ⊕ Fin 3) : ℝ :=
  riemannInChartLM g z (Pi.single ν 1) (Pi.single σ 1) (Pi.single μ 1) ρ

end

public section

local notation "𝐭" => (Sum.inl 0 : Fin 1 ⊕ Fin 3)
local notation "𝐫" => (Sum.inr 0 : Fin 1 ⊕ Fin 3)
local notation "𝛉" => (Sum.inr 1 : Fin 1 ⊕ Fin 3)
local notation "𝛗" => (Sum.inr 2 : Fin 1 ⊕ Fin 3)

section Form

variable (f : ℝ → ℝ)

theorem staticSphericalForm_apply (z u v : SpacetimeChart) :
    staticSphericalForm f z u v = -f (z 𝐫) * (u 𝐭 * v 𝐭) + (f (z 𝐫))⁻¹ * (u 𝐫 * v 𝐫) +
      z 𝐫 ^ 2 * (u 𝛉 * v 𝛉) + z 𝐫 ^ 2 * Real.sin (z 𝛉) ^ 2 * (u 𝛗 * v 𝛗) := by
  simp [staticSphericalForm]

/-- The static spherical form is nondegenerate where `r ≠ 0`, `f(r) ≠ 0` and `sin θ ≠ 0`. -/
theorem isInvertible_staticSphericalForm {z : SpacetimeChart} (hr : z 𝐫 ≠ 0)
    (hf : f (z 𝐫) ≠ 0) (hθ : Real.sin (z 𝛉) ≠ 0) : (staticSphericalForm f z).IsInvertible := by
  refine isInvertible_of_nondegenerate fun v hv ↦ ?_
  have ht := hv (Pi.single 𝐭 1)
  have hr' := hv (Pi.single 𝐫 1)
  have hθ' := hv (Pi.single 𝛉 1)
  have hφ := hv (Pi.single 𝛗 1)
  simp [staticSphericalForm_apply, hr, hf, hθ] at ht hr' hθ' hφ
  funext i
  rcases i with i | i <;> fin_cases i <;> simp_all

/-- The derivative of the static spherical form, where `f` is differentiable and nonzero. -/
theorem fderiv_staticSphericalForm_apply {y : SpacetimeChart} (hfd : DifferentiableAt ℝ f (y 𝐫))
    (hf : f (y 𝐫) ≠ 0) (h u v : SpacetimeChart) :
    fderiv ℝ (staticSphericalForm f) y h u v =
      h 𝐫 * (-(deriv f (y 𝐫) * (u 𝐭 * v 𝐭)) - deriv f (y 𝐫) / f (y 𝐫) ^ 2 * (u 𝐫 * v 𝐫) +
        2 * y 𝐫 * (u 𝛉 * v 𝛉) + 2 * y 𝐫 * Real.sin (y 𝛉) ^ 2 * (u 𝛗 * v 𝛗)) +
      h 𝛉 * (2 * y 𝐫 ^ 2 * Real.sin (y 𝛉) * Real.cos (y 𝛉) * (u 𝛗 * v 𝛗)) := by
  have hd : DifferentiableAt ℝ (staticSphericalForm f) y := by
    refine differentiableAt_clm_apply_iff.mpr fun u ↦ differentiableAt_clm_apply_iff.mpr
      fun v ↦ ?_
    simp only [staticSphericalForm_apply]
    fun_prop (disch := assumption)
  have pr := hasFDerivAt_apply (𝕜 := ℝ) 𝐫 y
  have pθ := hasFDerivAt_apply (𝕜 := ℝ) 𝛉 y
  have hF := ((((hfd.hasDerivAt.comp_hasFDerivAt y pr).neg.mul_const (u 𝐭 * v 𝐭)).add
    (((hfd.hasDerivAt.inv hf).comp_hasFDerivAt y pr).mul_const (u 𝐫 * v 𝐫))).add
    (((hasDerivAt_pow 2 (y 𝐫)).comp_hasFDerivAt y pr).mul_const (u 𝛉 * v 𝛉))).add
    ((((hasDerivAt_pow 2 (y 𝐫)).comp_hasFDerivAt y pr).mul
      (((Real.hasDerivAt_sin (y 𝛉)).pow 2).comp_hasFDerivAt y pθ)).mul_const (u 𝛗 * v 𝛗))
  have he : (fun y ↦ staticSphericalForm f y u v) = fun y : SpacetimeChart ↦
      -f (y 𝐫) * (u 𝐭 * v 𝐭) + (f (y 𝐫))⁻¹ * (u 𝐫 * v 𝐫) + y 𝐫 ^ 2 * (u 𝛉 * v 𝛉) +
        y 𝐫 ^ 2 * Real.sin (y 𝛉) ^ 2 * (u 𝛗 * v 𝛗) :=
    funext fun y ↦ staticSphericalForm_apply f y u v
  rw [fderiv_apply₂ hd, he, HasFDerivAt.fderiv (f := fun y : SpacetimeChart ↦
    -f (y 𝐫) * (u 𝐭 * v 𝐭) + (f (y 𝐫))⁻¹ * (u 𝐫 * v 𝐫) + y 𝐫 ^ 2 * (u 𝛉 * v 𝛉) +
      y 𝐫 ^ 2 * Real.sin (y 𝛉) ^ 2 * (u 𝛗 * v 𝛗)) hF]
  simp
  field_simp
  ring

/-- The Christoffel symbols of the static spherical form where it is nondegenerate and `f` is
differentiable: `Γ^t_{tr} = f'/2f`, `Γ^r_{tt} = f f'/2`, `Γ^r_{rr} = -f'/2f`, `Γ^r_{θθ} = -r f`,
`Γ^r_{φφ} = -r f sin² θ`, `Γ^θ_{rθ} = Γ^φ_{rφ} = 1/r`, `Γ^θ_{φφ} = -sin θ cos θ`,
`Γ^φ_{θφ} = cos θ / sin θ`. -/
theorem christoffel_staticSphericalForm {y : SpacetimeChart} (hr : y 𝐫 ≠ 0) (hf : f (y 𝐫) ≠ 0)
    (hθ : Real.sin (y 𝛉) ≠ 0) (hfd : DifferentiableAt ℝ f (y 𝐫)) (u v : SpacetimeChart) :
    christoffel (staticSphericalForm f) y u v = Sum.elim
      (fun _ ↦ deriv f (y 𝐫) / (2 * f (y 𝐫)) * (u 𝐭 * v 𝐫 + u 𝐫 * v 𝐭))
      ![f (y 𝐫) * deriv f (y 𝐫) / 2 * (u 𝐭 * v 𝐭) - deriv f (y 𝐫) / (2 * f (y 𝐫)) * (u 𝐫 * v 𝐫) -
          y 𝐫 * f (y 𝐫) * (u 𝛉 * v 𝛉) - y 𝐫 * f (y 𝐫) * Real.sin (y 𝛉) ^ 2 * (u 𝛗 * v 𝛗),
        (u 𝐫 * v 𝛉 + u 𝛉 * v 𝐫) / y 𝐫 - Real.sin (y 𝛉) * Real.cos (y 𝛉) * (u 𝛗 * v 𝛗),
        (u 𝐫 * v 𝛗 + u 𝛗 * v 𝐫) / y 𝐫 +
          Real.cos (y 𝛉) / Real.sin (y 𝛉) * (u 𝛉 * v 𝛗 + u 𝛗 * v 𝛉)] := by
  have hinv := isInvertible_staticSphericalForm f hr hf hθ
  refine hinv.injective (ContinuousLinearMap.ext fun w ↦ ?_)
  rw [apply_christoffel hinv, fderiv_staticSphericalForm_apply f hfd hf,
    fderiv_staticSphericalForm_apply f hfd hf, fderiv_staticSphericalForm_apply f hfd hf,
    staticSphericalForm_apply]
  simp
  field_simp
  ring

end Form

section Point

variable {f : ℝ → ℝ} {z : SpacetimeChart} (hr : z 𝐫 ≠ 0) (hf : f (z 𝐫) ≠ 0)
  (hθ : Real.sin (z 𝛉) ≠ 0) (hd : ∀ᶠ s in 𝓝 (z 𝐫), DifferentiableAt ℝ f s)
include hr hf hθ hd

/-- Near a point where the static spherical form is nondegenerate and `f` is differentiable
nearby, the Christoffel symbols are those of `christoffel_staticSphericalForm`. -/
theorem eventually_christoffel_staticSphericalForm (u v : SpacetimeChart) :
    (fun y ↦ christoffel (staticSphericalForm f) y u v) =ᶠ[𝓝 z] fun y ↦ Sum.elim
      (fun _ ↦ deriv f (y 𝐫) / (2 * f (y 𝐫)) * (u 𝐭 * v 𝐫 + u 𝐫 * v 𝐭))
      ![f (y 𝐫) * deriv f (y 𝐫) / 2 * (u 𝐭 * v 𝐭) - deriv f (y 𝐫) / (2 * f (y 𝐫)) * (u 𝐫 * v 𝐫) -
          y 𝐫 * f (y 𝐫) * (u 𝛉 * v 𝛉) - y 𝐫 * f (y 𝐫) * Real.sin (y 𝛉) ^ 2 * (u 𝛗 * v 𝛗),
        (u 𝐫 * v 𝛉 + u 𝛉 * v 𝐫) / y 𝐫 - Real.sin (y 𝛉) * Real.cos (y 𝛉) * (u 𝛗 * v 𝛗),
        (u 𝐫 * v 𝛗 + u 𝛗 * v 𝐫) / y 𝐫 +
          Real.cos (y 𝛉) / Real.sin (y 𝛉) * (u 𝛉 * v 𝛗 + u 𝛗 * v 𝛉)] := by
  have hcr : ContinuousAt (fun y : SpacetimeChart ↦ y 𝐫) z := (continuous_apply _).continuousAt
  have hcθ : ContinuousAt (fun y : SpacetimeChart ↦ y 𝛉) z := (continuous_apply _).continuousAt
  filter_upwards [hcr.eventually_ne hr,
    (ContinuousAt.comp (f := fun y : SpacetimeChart ↦ y 𝐫) hd.self_of_nhds.continuousAt
      hcr).eventually_ne hf,
    (Real.continuous_sin.continuousAt.comp hcθ).eventually_ne hθ, hcr.tendsto.eventually hd]
    with y h1 h2 h3 h4
  exact christoffel_staticSphericalForm f h1 h2 h3 h4 u v

variable (hf' : DifferentiableAt ℝ (deriv f) (z 𝐫))
include hf'

/-- The Christoffel map of the static spherical form is differentiable at `z`. -/
theorem differentiableAt_christoffel_staticSphericalForm :
    DifferentiableAt ℝ (christoffel (staticSphericalForm f)) z := by
  have hfd : DifferentiableAt ℝ f (z 𝐫) := hd.self_of_nhds
  have h2f : 2 * f (z 𝐫) ≠ 0 := mul_ne_zero two_ne_zero hf
  refine differentiableAt_clm_apply_iff.mpr fun u ↦ differentiableAt_clm_apply_iff.mpr fun v ↦ ?_
  refine DifferentiableAt.congr_of_eventuallyEq ?_
    (eventually_christoffel_staticSphericalForm hr hf hθ hd u v)
  refine differentiableAt_pi.mpr fun i ↦ ?_
  rcases i with i | i <;> fin_cases i <;> simp <;> fun_prop (disch := assumption)

/-- The derivative of the Christoffel symbols of the static spherical form at `z`. -/
theorem fderiv_christoffel_staticSphericalForm (h u v : SpacetimeChart) :
    fderiv ℝ (christoffel (staticSphericalForm f)) z h u v = Sum.elim
      (fun _ ↦ h 𝐫 * ((deriv (deriv f) (z 𝐫) * f (z 𝐫) - deriv f (z 𝐫) ^ 2) /
        (2 * f (z 𝐫) ^ 2)) * (u 𝐭 * v 𝐫 + u 𝐫 * v 𝐭))
      ![h 𝐫 * ((deriv f (z 𝐫) ^ 2 + f (z 𝐫) * deriv (deriv f) (z 𝐫)) / 2 * (u 𝐭 * v 𝐭) -
            (deriv (deriv f) (z 𝐫) * f (z 𝐫) - deriv f (z 𝐫) ^ 2) / (2 * f (z 𝐫) ^ 2) *
              (u 𝐫 * v 𝐫) -
            (f (z 𝐫) + z 𝐫 * deriv f (z 𝐫)) * (u 𝛉 * v 𝛉) -
            (f (z 𝐫) + z 𝐫 * deriv f (z 𝐫)) * Real.sin (z 𝛉) ^ 2 * (u 𝛗 * v 𝛗)) -
          h 𝛉 * (2 * z 𝐫 * f (z 𝐫) * Real.sin (z 𝛉) * Real.cos (z 𝛉) * (u 𝛗 * v 𝛗)),
        -(h 𝐫 * ((u 𝐫 * v 𝛉 + u 𝛉 * v 𝐫) / z 𝐫 ^ 2)) -
          h 𝛉 * ((Real.cos (z 𝛉) ^ 2 - Real.sin (z 𝛉) ^ 2) * (u 𝛗 * v 𝛗)),
        -(h 𝐫 * ((u 𝐫 * v 𝛗 + u 𝛗 * v 𝐫) / z 𝐫 ^ 2)) -
          h 𝛉 * ((u 𝛉 * v 𝛗 + u 𝛗 * v 𝛉) / Real.sin (z 𝛉) ^ 2)] := by
  have hfd : DifferentiableAt ℝ f (z 𝐫) := hd.self_of_nhds
  have h2f : 2 * f (z 𝐫) ≠ 0 := mul_ne_zero two_ne_zero hf
  have pr := hasFDerivAt_apply (𝕜 := ℝ) 𝐫 z
  have pθ := hasFDerivAt_apply (𝕜 := ℝ) 𝛉 z
  have hA : HasDerivAt (fun x : ℝ ↦ deriv f x / (2 * f x))
      ((deriv (deriv f) (z 𝐫) * (2 * f (z 𝐫)) - deriv f (z 𝐫) * (2 * deriv f (z 𝐫))) /
        (2 * f (z 𝐫)) ^ 2) (z 𝐫) :=
    hf'.hasDerivAt.div (hfd.hasDerivAt.const_mul 2) h2f
  rw [fderiv_apply₂ (differentiableAt_christoffel_staticSphericalForm hr hf hθ hd hf'),
    (eventually_christoffel_staticSphericalForm hr hf hθ hd u v).fderiv_eq, fderiv_pi]
  swap
  · intro i
    rcases i with i | i <;> fin_cases i <;> simp <;> fun_prop (disch := assumption)
  funext i
  rw [ContinuousLinearMap.pi_apply]
  rcases i with i | i <;> fin_cases i <;>
    simp only [Fin.zero_eta, Fin.isValue, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Fin.mk_one, Fin.reduceFinMk]
  · rw [HasFDerivAt.fderiv (f := fun y : SpacetimeChart ↦
      deriv f (y 𝐫) / (2 * f (y 𝐫)) * (u 𝐭 * v 𝐫 + u 𝐫 * v 𝐭))
      ((hA.comp_hasFDerivAt z pr).mul_const _)]
    simp
    field_simp
  · rw [HasFDerivAt.fderiv (f := fun y : SpacetimeChart ↦
      f (y 𝐫) * deriv f (y 𝐫) / 2 * (u 𝐭 * v 𝐭) - deriv f (y 𝐫) / (2 * f (y 𝐫)) * (u 𝐫 * v 𝐫) -
        y 𝐫 * f (y 𝐫) * (u 𝛉 * v 𝛉) - y 𝐫 * f (y 𝐫) * Real.sin (y 𝛉) ^ 2 * (u 𝛗 * v 𝛗))
      ((((((hfd.hasDerivAt.mul hf'.hasDerivAt).div_const 2).comp_hasFDerivAt z pr).mul_const _).sub
        ((hA.comp_hasFDerivAt z pr).mul_const _)).sub
        ((((hasDerivAt_id (z 𝐫)).mul hfd.hasDerivAt).comp_hasFDerivAt z pr).mul_const _) |>.sub
        (((((hasDerivAt_id (z 𝐫)).mul hfd.hasDerivAt).comp_hasFDerivAt z pr).mul
          (((Real.hasDerivAt_sin (z 𝛉)).pow 2).comp_hasFDerivAt z pθ)).mul_const _))]
    simp
    field_simp
    ring
  · have hF := (((hasDerivAt_const (z 𝐫) (u 𝐫 * v 𝛉 + u 𝛉 * v 𝐫)).div (hasDerivAt_id (z 𝐫))
      hr).comp_hasFDerivAt z pr).sub
      ((((Real.hasDerivAt_sin (z 𝛉)).mul (Real.hasDerivAt_cos (z 𝛉))).comp_hasFDerivAt z
        pθ).mul_const (u 𝛗 * v 𝛗))
    rw [HasFDerivAt.fderiv (f := fun y : SpacetimeChart ↦
      (u 𝐫 * v 𝛉 + u 𝛉 * v 𝐫) / y 𝐫 - Real.sin (y 𝛉) * Real.cos (y 𝛉) * (u 𝛗 * v 𝛗)) hF]
    simp
    field_simp
    ring
  · have hF := (((hasDerivAt_const (z 𝐫) (u 𝐫 * v 𝛗 + u 𝛗 * v 𝐫)).div (hasDerivAt_id (z 𝐫))
      hr).comp_hasFDerivAt z pr).add
      ((((Real.hasDerivAt_cos (z 𝛉)).div (Real.hasDerivAt_sin (z 𝛉)) hθ).comp_hasFDerivAt z
        pθ).mul_const (u 𝛉 * v 𝛗 + u 𝛗 * v 𝛉))
    rw [HasFDerivAt.fderiv (f := fun y : SpacetimeChart ↦
      (u 𝐫 * v 𝛗 + u 𝛗 * v 𝐫) / y 𝐫 +
        Real.cos (y 𝛉) / Real.sin (y 𝛉) * (u 𝛉 * v 𝛗 + u 𝛗 * v 𝛉)) hF]
    simp
    field_simp
    ring_nf
    simp only [Real.cos_sq']
    ring

end Point

section Table

variable {f : ℝ → ℝ} {z : SpacetimeChart} (hr : z 𝐫 ≠ 0) (hf : f (z 𝐫) ≠ 0)
  (hθ : Real.sin (z 𝛉) ≠ 0) (hd : ∀ᶠ s in 𝓝 (z 𝐫), DifferentiableAt ℝ f s)
  (hf' : DifferentiableAt ℝ (deriv f) (z 𝐫))
include hr hf hθ hd hf'

/-- `R^t_{rtr} = -f''/(2f)`. -/
theorem riemannComponent_ttrtr :
    riemannComponent (staticSphericalForm f) z 𝐭 𝐫 𝐭 𝐫 =
      -deriv (deriv f) (z 𝐫) / (2 * f (z 𝐫)) := by
  simp only [riemannComponent, riemannInChartLM, LinearMap.coe_mk, AddHom.coe_mk,
    fderiv_christoffel_staticSphericalForm hr hf hθ hd hf',
    christoffel_staticSphericalForm f hr hf hθ hd.self_of_nhds]
  simp
  field_simp
  ring

/-- `R^r_{ttr} = -f f''/2`. -/
theorem riemannComponent_rttr :
    riemannComponent (staticSphericalForm f) z 𝐫 𝐭 𝐭 𝐫 =
      -(f (z 𝐫) * deriv (deriv f) (z 𝐫)) / 2 := by
  simp only [riemannComponent, riemannInChartLM, LinearMap.coe_mk, AddHom.coe_mk,
    fderiv_christoffel_staticSphericalForm hr hf hθ hd hf',
    christoffel_staticSphericalForm f hr hf hθ hd.self_of_nhds]
  simp
  field_simp
  ring

/-- `R^r_{θθr} = r f'/2`. -/
theorem riemannComponent_rthetathetar :
    riemannComponent (staticSphericalForm f) z 𝐫 𝛉 𝛉 𝐫 = z 𝐫 * deriv f (z 𝐫) / 2 := by
  simp only [riemannComponent, riemannInChartLM, LinearMap.coe_mk, AddHom.coe_mk,
    fderiv_christoffel_staticSphericalForm hr hf hθ hd hf',
    christoffel_staticSphericalForm f hr hf hθ hd.self_of_nhds]
  simp
  field_simp
  ring

/-- `R^r_{φφr} = r f' sin² θ/2`. -/
theorem riemannComponent_rphiphir :
    riemannComponent (staticSphericalForm f) z 𝐫 𝛗 𝛗 𝐫 =
      z 𝐫 * deriv f (z 𝐫) * Real.sin (z 𝛉) ^ 2 / 2 := by
  simp only [riemannComponent, riemannInChartLM, LinearMap.coe_mk, AddHom.coe_mk,
    fderiv_christoffel_staticSphericalForm hr hf hθ hd hf',
    christoffel_staticSphericalForm f hr hf hθ hd.self_of_nhds]
  simp
  field_simp
  ring

/-- `R^θ_{ttθ} = -f f'/(2r)`. -/
theorem riemannComponent_thetattheta :
    riemannComponent (staticSphericalForm f) z 𝛉 𝐭 𝐭 𝛉 =
      -(f (z 𝐫) * deriv f (z 𝐫)) / (2 * z 𝐫) := by
  simp only [riemannComponent, riemannInChartLM, LinearMap.coe_mk, AddHom.coe_mk,
    fderiv_christoffel_staticSphericalForm hr hf hθ hd hf',
    christoffel_staticSphericalForm f hr hf hθ hd.self_of_nhds]
  simp
  field_simp

/-- `R^φ_{ttφ} = -f f'/(2r)`. -/
theorem riemannComponent_phittphi :
    riemannComponent (staticSphericalForm f) z 𝛗 𝐭 𝐭 𝛗 =
      -(f (z 𝐫) * deriv f (z 𝐫)) / (2 * z 𝐫) := by
  simp only [riemannComponent, riemannInChartLM, LinearMap.coe_mk, AddHom.coe_mk,
    fderiv_christoffel_staticSphericalForm hr hf hθ hd hf',
    christoffel_staticSphericalForm f hr hf hθ hd.self_of_nhds]
  simp
  field_simp

/-- `R^θ_{φθφ} = (1 - f) sin² θ`. -/
theorem riemannComponent_thetaphithetaphi :
    riemannComponent (staticSphericalForm f) z 𝛉 𝛗 𝛉 𝛗 =
      (1 - f (z 𝐫)) * Real.sin (z 𝛉) ^ 2 := by
  simp only [riemannComponent, riemannInChartLM, LinearMap.coe_mk, AddHom.coe_mk,
    fderiv_christoffel_staticSphericalForm hr hf hθ hd hf',
    christoffel_staticSphericalForm f hr hf hθ hd.self_of_nhds]
  simp
  field_simp
  ring

/-- The Ricci tensor of the static spherical form: `R_tt = (f/2)(f'' + 2f'/r)`,
`R_rr = -(f'' + 2f'/r)/(2f)`, `R_θθ = 1 - f - r f'`, `R_φφ = sin² θ R_θθ`, and the off-diagonal
components vanish. -/
theorem ricciInChart_staticSphericalForm (v w : SpacetimeChart) :
    ricciInChart (staticSphericalForm f) z v w =
      f (z 𝐫) / 2 * (deriv (deriv f) (z 𝐫) + 2 * deriv f (z 𝐫) / z 𝐫) * (v 𝐭 * w 𝐭) -
        (deriv (deriv f) (z 𝐫) + 2 * deriv f (z 𝐫) / z 𝐫) / (2 * f (z 𝐫)) * (v 𝐫 * w 𝐫) +
        (1 - f (z 𝐫) - z 𝐫 * deriv f (z 𝐫)) *
          (v 𝛉 * w 𝛉 + Real.sin (z 𝛉) ^ 2 * (v 𝛗 * w 𝛗)) := by
  rw [ricciInChart_apply, LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin 1 ⊕ Fin 3)),
    Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr,
    Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three, riemannInChartLM,
    LinearMap.coe_mk, AddHom.coe_mk, fderiv_christoffel_staticSphericalForm hr hf hθ hd hf',
    christoffel_staticSphericalForm f hr hf hθ hd.self_of_nhds]
  simp
  field_simp
  ring_nf
  simp only [Real.cos_sq']
  ring

/-- **The vacuum equations with a cosmological constant.** The static spherical form has
`Ric = Λ g` at a regular point exactly when `r f' + f = 1 - Λ r²` and `r f'' + 2 f' = -2Λ r`.
Beyond O'Neill's derivation of Schwarzschild (Chapter 13, `Λ = 0`, a smooth `f`): an equivalence,
pointwise, with `Λ`, for `f` differentiable near `r` with `f'` differentiable at `r`. -/
theorem ricciInChart_staticSphericalForm_eq_smul_iff (Λ : ℝ) :
    ricciInChart (staticSphericalForm f) z = Λ • staticSphericalForm f z ↔
      z 𝐫 * deriv f (z 𝐫) + f (z 𝐫) = 1 - Λ * z 𝐫 ^ 2 ∧
        z 𝐫 * deriv (deriv f) (z 𝐫) + 2 * deriv f (z 𝐫) = -(2 * Λ * z 𝐫) := by
  have hR := ricciInChart_staticSphericalForm hr hf hθ hd hf'
  have hrX : z 𝐫 * (deriv (deriv f) (z 𝐫) + 2 * deriv f (z 𝐫) / z 𝐫) =
      z 𝐫 * deriv (deriv f) (z 𝐫) + 2 * deriv f (z 𝐫) := by
    field_simp
  constructor
  · intro h
    have h1 := congrArg (fun B : SpacetimeChart →L[ℝ] SpacetimeChart →L[ℝ] ℝ ↦
      B (Pi.single 𝛉 1) (Pi.single 𝛉 1)) h
    have h2 := congrArg (fun B : SpacetimeChart →L[ℝ] SpacetimeChart →L[ℝ] ℝ ↦
      B (Pi.single 𝐭 1) (Pi.single 𝐭 1)) h
    simp only [hR, smul_apply, staticSphericalForm_apply] at h1 h2
    simp at h1 h2
    have hX : deriv (deriv f) (z 𝐫) + 2 * deriv f (z 𝐫) / z 𝐫 = -(2 * Λ) :=
      mul_left_cancel₀ hf (by linarith)
    refine ⟨by linarith, ?_⟩
    rw [← hrX, hX]
    ring
  · rintro ⟨h1, h2⟩
    have hX : deriv (deriv f) (z 𝐫) + 2 * deriv f (z 𝐫) / z 𝐫 = -(2 * Λ) := by
      refine mul_left_cancel₀ hr ?_
      rw [hrX, h2]
      ring
    have hY : 1 - f (z 𝐫) - z 𝐫 * deriv f (z 𝐫) = Λ * z 𝐫 ^ 2 := by linarith
    ext v w
    rw [hR, hX, hY, smul_apply, smul_apply,
      staticSphericalForm_apply, smul_eq_mul]
    field_simp
    ring

end Table

end

end PseudoRiemannian
