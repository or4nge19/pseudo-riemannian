/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.CurvatureInChart.StaticSpherical
public import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Differentiability of `f'` is forced in every component of the static spherical table

The Riemann components of `PseudoRiemannian.staticSphericalForm f` assume `f'` differentiable at
the radius, also those in which `f''` does not appear, such as `R^r_{θθr} = r f'/2`
(`PseudoRiemannian.riemannComponent_rthetathetar`). The readout `riemannInChartLM` uses the
Fréchet derivative of the whole Christoffel map, which exists only when every Christoffel symbol
is differentiable, `Γ^t_{tr} = f'/2f` among them.

The datum is `f(s) = 1 + (s - 1)|s - 1|`, of class `C¹` with `f'(s) = 2|s - 1|`
(`hasDerivAt_f`), whose derivative is not differentiable at `1` (`not_differentiableAt_deriv_f`),
at the point `z` with `r = 1`, `θ = π/2`. Every other hypothesis holds: `r ≠ 0`, `f(r) = 1`,
`sin θ = 1`, and `f` is differentiable everywhere. The Christoffel map is not differentiable at
`z` (`not_differentiableAt_christoffel`), so `R^r_{θθr} = -1` (`riemannComponent_rthetathetar_eq`)
while `r f'(r)/2 = 0`: the conclusion fails (`riemannComponent_rthetathetar_ne`).

On the polar axis `sin θ = 0` the form is degenerate (`not_isInvertible_z₀`): its Christoffel
symbols take the junk value `0` (`christoffel_z₀`) while `Γ^θ_{rθ} = 1/r` off the axis, so the
Christoffel map is not differentiable there (`not_differentiableAt_christoffel_z₀`) and the
readout of the curvature vanishes. For the de Sitter lapse `1 - r²` at `r = 1/2`, every other
hypothesis holds (`hypotheses_z₀`) and `R^t_{rtr} = 0 ≠ -f''/(2f) = 4/3`
(`riemannComponent_ttrtr_z₀_ne`): `sin θ ≠ 0` is forced.
-/

@[expose] public section

open PseudoRiemannian Filter
open scoped Topology

namespace StaticSphericalWitness

local notation "𝐭" => (Sum.inl 0 : Fin 1 ⊕ Fin 3)
local notation "𝐫" => (Sum.inr 0 : Fin 1 ⊕ Fin 3)
local notation "𝛉" => (Sum.inr 1 : Fin 1 ⊕ Fin 3)
local notation "𝛗" => (Sum.inr 2 : Fin 1 ⊕ Fin 3)

/-- `x ↦ x |x|` has derivative `2 |x|` everywhere. -/
theorem hasDerivAt_mul_abs (x : ℝ) : HasDerivAt (fun x : ℝ ↦ x * |x|) (2 * |x|) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have he : (fun y : ℝ ↦ y * |y|) =ᶠ[𝓝 x] fun y ↦ -(y ^ 2) := by
      filter_upwards [eventually_lt_nhds hx] with y hy
      rw [abs_of_neg hy]
      ring
    refine (((hasDerivAt_pow 2 x).neg).congr_deriv ?_).congr_of_eventuallyEq he
    rw [abs_of_neg hx]
    push_cast
    ring
  · rw [abs_zero, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, abs_zero, mul_zero, sub_zero, smul_zero]
    have h1 : (fun h : ℝ ↦ |h|) =o[𝓝 0] fun _ ↦ (1 : ℝ) :=
      (Asymptotics.isLittleO_one_iff ℝ).mpr (by
        simpa using (continuous_abs (G := ℝ)).tendsto 0)
    simpa using (Asymptotics.isBigO_refl (fun h : ℝ ↦ h) (𝓝 0)).mul_isLittleO h1
  · have he : (fun y : ℝ ↦ y * |y|) =ᶠ[𝓝 x] fun y ↦ y ^ 2 := by
      filter_upwards [eventually_gt_nhds hx] with y hy
      rw [abs_of_pos hy]
      ring
    refine ((hasDerivAt_pow 2 x).congr_deriv ?_).congr_of_eventuallyEq he
    rw [abs_of_pos hx]
    push_cast
    ring

/-- The lapse `f(s) = 1 + (s - 1)|s - 1|`: of class `C¹`, not `C²` at `1`. -/
noncomputable def f (s : ℝ) : ℝ := 1 + (s - 1) * |s - 1|

theorem hasDerivAt_f (s : ℝ) : HasDerivAt f (2 * |s - 1|) s := by
  have h := ((hasDerivAt_mul_abs (s - 1)).comp s ((hasDerivAt_id s).sub_const 1)).const_add 1
  rw [mul_one] at h
  exact h

theorem deriv_f : deriv f = fun s ↦ 2 * |s - 1| :=
  funext fun s ↦ (hasDerivAt_f s).deriv

theorem not_differentiableAt_deriv_f : ¬ DifferentiableAt ℝ (deriv f) 1 := fun h ↦ by
  rw [deriv_f] at h
  have hg : DifferentiableAt ℝ (fun x : ℝ ↦ x + 1) 0 := by fun_prop
  have h1 : DifferentiableAt ℝ (fun s : ℝ ↦ 2 * |s - 1|) (0 + 1) := by
    rwa [zero_add]
  refine not_differentiableAt_abs_zero (((h1.comp 0 hg).const_mul (2⁻¹ : ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ ?_))
  simp

/-- The point `r = 1`, `θ = π/2`. -/
noncomputable def z : SpacetimeChart := Pi.single 𝐫 1 + Pi.single 𝛉 (Real.pi / 2)

theorem z_r : z 𝐫 = 1 := by simp [z]

theorem z_θ : z 𝛉 = Real.pi / 2 := by simp [z]

theorem hr : z 𝐫 ≠ 0 := by simp [z_r]

theorem hf : f (z 𝐫) ≠ 0 := by simp [z_r, f]

theorem hθ : Real.sin (z 𝛉) ≠ 0 := by simp [z_θ]

theorem hd : ∀ᶠ s in 𝓝 (z 𝐫), DifferentiableAt ℝ f s :=
  Eventually.of_forall fun s ↦ (hasDerivAt_f s).differentiableAt

/-- The Christoffel map is not differentiable at `z`: along the radial line its symbol `Γ^t_{tr}`
is `f'/2f`, and `f' = 2f · Γ^t_{tr}` would be differentiable at `1`. -/
theorem not_differentiableAt_christoffel :
    ¬ DifferentiableAt ℝ (christoffel (staticSphericalForm f)) z := fun h ↦ by
  let γ : ℝ → SpacetimeChart := fun s ↦ z + (s - 1) • Pi.single 𝐫 1
  have hγ1 : γ 1 = z := by simp [γ]
  have hγr (s : ℝ) : γ s 𝐫 = s := by simp [γ, z_r]
  have hγd : DifferentiableAt ℝ γ 1 := by fun_prop
  have hc : DifferentiableAt ℝ (fun s ↦ christoffel (staticSphericalForm f) (γ s)) 1 :=
    DifferentiableAt.comp (g := christoffel (staticSphericalForm f)) 1 (by rw [hγ1]; exact h) hγd
  have h0 : DifferentiableAt ℝ (fun s ↦ christoffel (staticSphericalForm f) (γ s)
      (Pi.single 𝐭 1) (Pi.single 𝐫 1)) 1 :=
    (hc.clm_apply (differentiableAt_const _)).clm_apply (differentiableAt_const _)
  have h1 := differentiableAt_pi.mp h0 𝐭
  have he := (eventually_christoffel_staticSphericalForm hr hf hθ hd (Pi.single 𝐭 1)
    (Pi.single 𝐫 1))
  have hγt : Tendsto γ (𝓝 1) (𝓝 z) := hγ1 ▸ hγd.continuousAt.tendsto
  have h2 : DifferentiableAt ℝ (fun s ↦ deriv f s / (2 * f s)) 1 := by
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hγt.eventually he] with s hs
    rw [hs]
    simp [hγr]
  have hf1 : DifferentiableAt ℝ (fun s ↦ 2 * f s) 1 :=
    ((hasDerivAt_f 1).differentiableAt).const_mul 2
  have hne : ∀ᶠ s in 𝓝 (1 : ℝ), 2 * f s ≠ 0 :=
    hf1.continuousAt.eventually_ne (by simp [f])
  refine not_differentiableAt_deriv_f ((hf1.mul h2).congr_of_eventuallyEq ?_)
  filter_upwards [hne] with s hs
  have hs' : f s ≠ 0 := right_ne_zero_of_mul hs
  rw [Pi.mul_apply]
  field_simp

/-- With the Christoffel map not differentiable, the readout sees only the quadratic terms:
`R^r_{θθr} = Γ^r(∂_θ, Γ(∂_r, ∂_θ)) - Γ^r(∂_r, Γ(∂_θ, ∂_θ)) = -f(1) = -1`. -/
theorem riemannComponent_rthetathetar_eq :
    riemannComponent (staticSphericalForm f) z 𝐫 𝛉 𝛉 𝐫 = -1 := by
  simp only [riemannComponent, riemannInChartLM, LinearMap.coe_mk, AddHom.coe_mk,
    fderiv_zero_of_not_differentiableAt not_differentiableAt_christoffel,
    christoffel_staticSphericalForm f hr hf hθ hd.self_of_nhds]
  simp [z_r, z_θ, f, deriv_f]

/-- `riemannComponent_rthetathetar` fails at `z` for this `f`: `f'` differentiable at `r` is
forced, although `f''` does not appear in `R^r_{θθr} = r f'/2`. -/
theorem riemannComponent_rthetathetar_ne :
    riemannComponent (staticSphericalForm f) z 𝐫 𝛉 𝛉 𝐫 ≠ z 𝐫 * deriv f (z 𝐫) / 2 := by
  rw [riemannComponent_rthetathetar_eq, z_r, deriv_f]
  norm_num

/-! ### `sin θ ≠ 0` is forced -/

section Axis

/-- The de Sitter lapse `1 - s²`, smooth. -/
noncomputable def dS (s : ℝ) : ℝ := 1 - s ^ 2

theorem hasDerivAt_dS (s : ℝ) : HasDerivAt dS (-(2 * s)) s :=
  ((hasDerivAt_pow 2 s).const_sub 1).congr_deriv (by norm_num)

theorem deriv_dS : deriv dS = fun s ↦ -(2 * s) :=
  funext fun s ↦ (hasDerivAt_dS s).deriv

theorem deriv_deriv_dS (s : ℝ) : deriv (deriv dS) s = -2 := by
  rw [deriv_dS]
  simp

/-- The point `r = 1/2` on the polar axis `θ = 0`. -/
noncomputable def z₀ : SpacetimeChart := Pi.single 𝐫 (1 / 2)

theorem z₀_r : z₀ 𝐫 = 1 / 2 := by simp [z₀]

theorem z₀_θ : z₀ 𝛉 = 0 := by simp [z₀]

/-- Every hypothesis of `riemannComponent_ttrtr` but `sin θ ≠ 0` holds at `z₀`. -/
theorem hypotheses_z₀ : z₀ 𝐫 ≠ 0 ∧ dS (z₀ 𝐫) ≠ 0 ∧
    (∀ᶠ s in 𝓝 (z₀ 𝐫), DifferentiableAt ℝ dS s) ∧ DifferentiableAt ℝ (deriv dS) (z₀ 𝐫) := by
  refine ⟨by simp [z₀_r], by norm_num [z₀_r, dS],
    Eventually.of_forall fun s ↦ (hasDerivAt_dS s).differentiableAt, ?_⟩
  rw [deriv_dS]
  fun_prop

/-- On the polar axis the static spherical form is degenerate: `∂_φ` pairs to zero. -/
theorem not_isInvertible_z₀ : ¬ (staticSphericalForm dS z₀).IsInvertible := fun h ↦ by
  have h0 : staticSphericalForm dS z₀ (Pi.single 𝛗 1) = staticSphericalForm dS z₀ 0 := by
    ext w
    simp [staticSphericalForm_apply, z₀_θ]
  have h1 := congrFun (h.injective h0) 𝛗
  simp at h1

/-- The Christoffel symbols at a degenerate point are the junk value `0`. -/
theorem christoffel_z₀ : christoffel (staticSphericalForm dS) z₀ = 0 :=
  ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ by
    rw [christoffel_apply, ContinuousLinearMap.inverse_of_not_isInvertible not_isInvertible_z₀]
    simp

/-- The Christoffel map is not continuous, hence not differentiable, at `z₀`: off the axis
`Γ^θ_{rθ} = 1/r = 2`, while at `z₀` it is `0`. -/
theorem not_differentiableAt_christoffel_z₀ :
    ¬ DifferentiableAt ℝ (christoffel (staticSphericalForm dS)) z₀ := fun h ↦ by
  let γ : ℝ → SpacetimeChart := fun s ↦ z₀ + s • Pi.single 𝛉 1
  have hγ0 : γ 0 = z₀ := by simp [γ]
  have hγr (s : ℝ) : γ s 𝐫 = 1 / 2 := by simp [γ, z₀_r]
  have hγθ (s : ℝ) : γ s 𝛉 = s := by simp [γ, z₀_θ]
  have hγc : ContinuousAt γ 0 := by fun_prop
  have h' : ContinuousAt (christoffel (staticSphericalForm dS)) (γ 0) := by
    rw [hγ0]
    exact h.continuousAt
  have hc : ContinuousAt (fun s ↦ christoffel (staticSphericalForm dS) (γ s) (Pi.single 𝐫 1)
      (Pi.single 𝛉 1) 𝛉) 0 :=
    (continuous_apply 𝛉).continuousAt.comp
      (((h'.comp hγc).clm_apply continuousAt_const).clm_apply continuousAt_const)
  have hlim := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  simp only [hγ0, christoffel_z₀, zero_apply, Pi.zero_apply] at hlim
  have hev : ∀ᶠ s in 𝓝[≠] (0 : ℝ), christoffel (staticSphericalForm dS) (γ s) (Pi.single 𝐫 1)
      (Pi.single 𝛉 1) 𝛉 = 2 := by
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.2 Real.pi_pos) Real.pi_pos),
      self_mem_nhdsWithin] with s hs hs0
    have hsin : Real.sin (γ s 𝛉) ≠ 0 := by
      rw [hγθ, Ne, Real.sin_eq_zero_iff_of_lt_of_lt hs.1 hs.2]
      exact hs0
    rw [christoffel_staticSphericalForm dS (by simp [hγr]) (by norm_num [hγr, dS]) hsin
      (hasDerivAt_dS _).differentiableAt]
    simp [hγr]
  have h2 := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (EventuallyEq.symm hev))
  norm_num at h2

/-- At `z₀` the readout of the curvature is `0`: its Christoffel symbols are `0` and its
Christoffel map is not differentiable. -/
theorem riemannComponent_ttrtr_z₀ : riemannComponent (staticSphericalForm dS) z₀ 𝐭 𝐫 𝐭 𝐫 = 0 := by
  simp [riemannComponent, riemannInChartLM,
    fderiv_zero_of_not_differentiableAt not_differentiableAt_christoffel_z₀, christoffel_z₀]

/-- `riemannComponent_ttrtr` fails at `z₀` for the de Sitter lapse: `sin θ ≠ 0` is forced. -/
theorem riemannComponent_ttrtr_z₀_ne :
    riemannComponent (staticSphericalForm dS) z₀ 𝐭 𝐫 𝐭 𝐫 ≠
      -deriv (deriv dS) (z₀ 𝐫) / (2 * dS (z₀ 𝐫)) := by
  rw [riemannComponent_ttrtr_z₀, deriv_deriv_dS, z₀_r]
  norm_num [dS]

end Axis

end StaticSphericalWitness
