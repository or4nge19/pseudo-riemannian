/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.SdS.StaticSphericalChart
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Topology.Instances.Irrational

/-!
# The hypotheses of the static spherical curvature table

The components `riemannComponent_*` of `PseudoRiemannian.staticSphericalForm f` are read through
`riemannInChartLM`, which uses the Christoffel symbols and their Fréchet derivative. At a degenerate
point (`r = 0`, `f(r) = 0` or `sin θ = 0`), or where `f` is not differentiable, the symbols are the
junk value `0`, and then so is their derivative and every component
(`PseudoRiemannian.riemannComponent_staticSphericalForm_eq_zero`). A regular-point hypothesis is
therefore needed exactly when the formula does not vanish there; each one that is needed fails
here, on a datum meeting the theorem's other hypotheses. The ones that are not needed are not
asked by the library.

* `r ≠ 0`, at `r = 0`, `θ = π/2` with `f(s) = 2 - s²`: `R^t_{rtr}`, `R^r_{ttr}`, `R^θ_{φθφ}`
  (`riemannComponent_ttrtr_origin_ne`, `riemannComponent_rttr_origin_ne`,
  `riemannComponent_thetaphithetaphi_origin_ne`).
* `f(r) ≠ 0`, at the horizon `r = 1` of `f(s) = s - 1`: `R^r_{θθr}`, `R^r_{φφr}`, `R^θ_{φθφ}`
  (`riemannComponent_rthetathetar_horizon_ne`, `riemannComponent_rphiphir_horizon_ne`,
  `riemannComponent_thetaphithetaphi_horizon_ne`).
* `sin θ ≠ 0`, on the polar axis at `r = 1/2` for the de Sitter lapse `1 - s²`: `R^t_{rtr}`,
  `R^r_{ttr}`, `R^r_{θθr}`, `R^θ_{ttθ}`, `R^φ_{ttφ}` (`riemannComponent_ttrtr_z₀_ne`, …).
* `f` differentiable near `r`: for `R^t_{rtr}`, `R^r_{ttr}` and `R^θ_{φθφ}`, the lapse `fj` with a
  removable jump at `r = 1`, whose derivative `s - 1` is smooth (`riemannComponent_ttrtr_jump_ne`,
  …); for `R^r_{θθr}` and `R^r_{φφr}`, the lapse `fq = 1 + (s - 1)²` on the rationals and `1`
  elsewhere, differentiable only at `1`, with `fq' = 0` (`riemannComponent_rthetathetar_rat_ne`,
  `riemannComponent_rphiphir_rat_ne`). There the Christoffel map is not continuous at the point,
  so the curvature keeps only its quadratic terms.
* `f'` differentiable at `r`: the `C¹` lapses `f = 1 + (s - 1)|s - 1|` (`R^r_{θθr}`, `R^r_{φφr}`,
  `R^θ_{φθφ}`) and `fk = s + (s - 1)|s - 1|` (`R^t_{rtr}`, `R^r_{ttr}`), at `r = 1`, `θ = π/2`: the
  Christoffel map is not differentiable
  (`not_differentiableAt_christoffel_of_not_differentiableAt_deriv`), and again only the quadratic
  terms remain (`riemannComponent_rthetathetar_ne`, `riemannComponent_ttrtr_kink_ne`, …).

The Schwarzschild–de Sitter corollary `PseudoRiemannian.SdS.ricciInChart_staticSphericalForm_lapse`
asks `r ≠ 0`, `F(r) ≠ 0` and `sin θ ≠ 0`; for the de Sitter lapse `SdS.lapse 0 3 = 1 - r²` the Ricci
readout is `0` at a degenerate point while `Λ g` is not (`ricciInChart_lapse_origin_ne`,
`ricciInChart_lapse_horizon_ne`, `ricciInChart_lapse_axis_ne`).
-/

@[expose] public section

open PseudoRiemannian Filter Set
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

/-- At a regular point where `f` is differentiable nearby but `f'` is not differentiable at `r`,
the Christoffel map is not differentiable: along the radial line, `f' = 2f Γ^t_{tr}`. -/
theorem not_differentiableAt_christoffel_of_not_differentiableAt_deriv {g : ℝ → ℝ}
    {y : SpacetimeChart} (hr : y 𝐫 ≠ 0) (hg : g (y 𝐫) ≠ 0) (hθ : Real.sin (y 𝛉) ≠ 0)
    (hd : ∀ᶠ s in 𝓝 (y 𝐫), DifferentiableAt ℝ g s) (hg' : ¬ DifferentiableAt ℝ (deriv g) (y 𝐫)) :
    ¬ DifferentiableAt ℝ (christoffel (staticSphericalForm g)) y := fun h ↦ by
  let γ : ℝ → SpacetimeChart := fun s ↦ y + (s - y 𝐫) • Pi.single 𝐫 1
  have hγ1 : γ (y 𝐫) = y := by simp [γ]
  have hγr (s : ℝ) : γ s 𝐫 = s := by simp [γ]
  have hγd : DifferentiableAt ℝ γ (y 𝐫) := by fun_prop
  have hc : DifferentiableAt ℝ (fun s ↦ christoffel (staticSphericalForm g) (γ s)) (y 𝐫) :=
    DifferentiableAt.comp (g := christoffel (staticSphericalForm g)) (y 𝐫) (by rw [hγ1]; exact h)
      hγd
  have h0 : DifferentiableAt ℝ (fun s ↦ christoffel (staticSphericalForm g) (γ s)
      (Pi.single 𝐭 1) (Pi.single 𝐫 1)) (y 𝐫) :=
    (hc.clm_apply (differentiableAt_const _)).clm_apply (differentiableAt_const _)
  have h1 := differentiableAt_pi.mp h0 𝐭
  have he := eventually_christoffel_staticSphericalForm hr hg hθ hd (Pi.single 𝐭 1)
    (Pi.single 𝐫 1)
  have hγt : Tendsto γ (𝓝 (y 𝐫)) (𝓝 y) := by simpa only [hγ1] using hγd.continuousAt.tendsto
  have h2 : DifferentiableAt ℝ (fun s ↦ deriv g s / (2 * g s)) (y 𝐫) := by
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hγt.eventually he] with s hs
    rw [hs]
    simp [hγr]
  have hg1 : DifferentiableAt ℝ (fun s ↦ 2 * g s) (y 𝐫) := hd.self_of_nhds.const_mul 2
  have hne : ∀ᶠ s in 𝓝 (y 𝐫), 2 * g s ≠ 0 :=
    hg1.continuousAt.eventually_ne (mul_ne_zero two_ne_zero hg)
  refine hg' ((hg1.mul h2).congr_of_eventuallyEq ?_)
  filter_upwards [hne] with s hs
  have hs' : g s ≠ 0 := right_ne_zero_of_mul hs
  rw [Pi.mul_apply]
  field_simp

/-- The Christoffel map is not differentiable at `z`: `f' = 2|s - 1|` is not differentiable at
`1`. -/
theorem not_differentiableAt_christoffel :
    ¬ DifferentiableAt ℝ (christoffel (staticSphericalForm f)) z :=
  not_differentiableAt_christoffel_of_not_differentiableAt_deriv hr hf hθ hd
    (z_r ▸ not_differentiableAt_deriv_f)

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

/-- Only the quadratic terms: `R^r_{φφr} = -f sin² θ - r f' sin² θ/2 = -1`. -/
theorem riemannComponent_rphiphir_eq :
    riemannComponent (staticSphericalForm f) z 𝐫 𝛗 𝛗 𝐫 = -1 := by
  simp only [riemannComponent, riemannInChartLM, LinearMap.coe_mk, AddHom.coe_mk,
    fderiv_zero_of_not_differentiableAt not_differentiableAt_christoffel,
    christoffel_staticSphericalForm f hr hf hθ hd.self_of_nhds]
  simp [z_r, z_θ, f, deriv_f]

/-- `riemannComponent_rphiphir` fails at `z` for this `f`: `f'` differentiable at `r` is forced. -/
theorem riemannComponent_rphiphir_ne :
    riemannComponent (staticSphericalForm f) z 𝐫 𝛗 𝛗 𝐫 ≠
      z 𝐫 * deriv f (z 𝐫) * Real.sin (z 𝛉) ^ 2 / 2 := by
  rw [riemannComponent_rphiphir_eq, z_r, deriv_f]
  norm_num

/-- Only the quadratic terms: `R^θ_{φθφ} = cos² θ - f sin² θ = -1`. -/
theorem riemannComponent_thetaphithetaphi_eq :
    riemannComponent (staticSphericalForm f) z 𝛉 𝛗 𝛉 𝛗 = -1 := by
  simp only [riemannComponent, riemannInChartLM, LinearMap.coe_mk, AddHom.coe_mk,
    fderiv_zero_of_not_differentiableAt not_differentiableAt_christoffel,
    christoffel_staticSphericalForm f hr hf hθ hd.self_of_nhds]
  simp [z_r, z_θ, f, deriv_f]

/-- `riemannComponent_thetaphithetaphi` fails at `z` for this `f`: `f'` differentiable at `r` is
forced. -/
theorem riemannComponent_thetaphithetaphi_ne :
    riemannComponent (staticSphericalForm f) z 𝛉 𝛗 𝛉 𝛗 ≠
      (1 - f (z 𝐫)) * Real.sin (z 𝛉) ^ 2 := by
  rw [riemannComponent_thetaphithetaphi_eq, z_r]
  norm_num [f]

/-! ### `f'` differentiable at `r` in `R^t_{rtr}` and `R^r_{ttr}` -/

section Kink

/-- The lapse `fk(s) = s + (s - 1)|s - 1|`: of class `C¹` with `fk'(1) = 1`, not `C²` at `1`. -/
noncomputable def fk (s : ℝ) : ℝ := s + (s - 1) * |s - 1|

theorem hasDerivAt_fk (s : ℝ) : HasDerivAt fk (1 + 2 * |s - 1|) s := by
  have h := (hasDerivAt_id s).add
    ((hasDerivAt_mul_abs (s - 1)).comp s ((hasDerivAt_id s).sub_const 1))
  rw [mul_one] at h
  exact h

theorem deriv_fk : deriv fk = fun s ↦ 1 + 2 * |s - 1| :=
  funext fun s ↦ (hasDerivAt_fk s).deriv

theorem not_differentiableAt_deriv_fk : ¬ DifferentiableAt ℝ (deriv fk) 1 := fun h ↦ by
  rw [deriv_fk] at h
  refine not_differentiableAt_deriv_f ?_
  rw [deriv_f]
  exact (h.sub (differentiableAt_const 1)).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ by simp)

/-- Every hypothesis of `riemannComponent_ttrtr` and `riemannComponent_rttr` but `fk'`
differentiable at `r` holds at `z`. -/
theorem hypotheses_kink : z 𝐫 ≠ 0 ∧ Real.sin (z 𝛉) ≠ 0 ∧
    ∀ᶠ s in 𝓝 (z 𝐫), DifferentiableAt ℝ fk s :=
  ⟨hr, hθ, Eventually.of_forall fun s ↦ (hasDerivAt_fk s).differentiableAt⟩

theorem not_differentiableAt_christoffel_fk :
    ¬ DifferentiableAt ℝ (christoffel (staticSphericalForm fk)) z :=
  not_differentiableAt_christoffel_of_not_differentiableAt_deriv hr (by simp [z_r, fk]) hθ
    hypotheses_kink.2.2 (z_r ▸ not_differentiableAt_deriv_fk)

theorem deriv_deriv_fk : deriv (deriv fk) (z 𝐫) = 0 := by
  rw [z_r]
  exact deriv_zero_of_not_differentiableAt not_differentiableAt_deriv_fk

/-- Only the quadratic terms: `R^t_{rtr} = -f'²/(2f²) = -1/2`. -/
theorem riemannComponent_ttrtr_kink_eq :
    riemannComponent (staticSphericalForm fk) z 𝐭 𝐫 𝐭 𝐫 = -1 / 2 := by
  simp only [riemannComponent, riemannInChartLM, LinearMap.coe_mk, AddHom.coe_mk,
    fderiv_zero_of_not_differentiableAt not_differentiableAt_christoffel_fk,
    christoffel_staticSphericalForm fk hr (by simp [z_r, fk]) hθ
      hypotheses_kink.2.2.self_of_nhds]
  simp [z_r, fk, deriv_fk]
  norm_num

/-- `riemannComponent_ttrtr` fails at `z` for `fk`: `f'` differentiable at `r` is forced. -/
theorem riemannComponent_ttrtr_kink_ne :
    riemannComponent (staticSphericalForm fk) z 𝐭 𝐫 𝐭 𝐫 ≠
      -deriv (deriv fk) (z 𝐫) / (2 * fk (z 𝐫)) := by
  rw [riemannComponent_ttrtr_kink_eq, deriv_deriv_fk]
  norm_num

/-- Only the quadratic terms: `R^r_{ttr} = f'²/2 = 1/2`. -/
theorem riemannComponent_rttr_kink_eq :
    riemannComponent (staticSphericalForm fk) z 𝐫 𝐭 𝐭 𝐫 = 1 / 2 := by
  simp only [riemannComponent, riemannInChartLM, LinearMap.coe_mk, AddHom.coe_mk,
    fderiv_zero_of_not_differentiableAt not_differentiableAt_christoffel_fk,
    christoffel_staticSphericalForm fk hr (by simp [z_r, fk]) hθ
      hypotheses_kink.2.2.self_of_nhds]
  simp [z_r, fk, deriv_fk]
  norm_num

/-- `riemannComponent_rttr` fails at `z` for `fk`: `f'` differentiable at `r` is forced. -/
theorem riemannComponent_rttr_kink_ne :
    riemannComponent (staticSphericalForm fk) z 𝐫 𝐭 𝐭 𝐫 ≠
      -(fk (z 𝐫) * deriv (deriv fk) (z 𝐫)) / 2 := by
  rw [riemannComponent_rttr_kink_eq, deriv_deriv_fk]
  norm_num

end Kink

/-! ### `r ≠ 0` -/

section Origin

/-- The lapse `2 - s²`. -/
noncomputable def fo (s : ℝ) : ℝ := 2 - s ^ 2

theorem hasDerivAt_fo (s : ℝ) : HasDerivAt fo (-(2 * s)) s :=
  ((hasDerivAt_pow 2 s).const_sub 2).congr_deriv (by norm_num)

theorem deriv_fo : deriv fo = fun s ↦ -(2 * s) :=
  funext fun s ↦ (hasDerivAt_fo s).deriv

theorem deriv_deriv_fo (s : ℝ) : deriv (deriv fo) s = -2 := by
  rw [deriv_fo]
  simp

/-- The point `r = 0`, `θ = π/2`. -/
noncomputable def zo : SpacetimeChart := Pi.single 𝛉 (Real.pi / 2)

theorem zo_r : zo 𝐫 = 0 := by simp [zo]

theorem zo_θ : zo 𝛉 = Real.pi / 2 := by simp [zo]

/-- Every hypothesis of `riemannComponent_ttrtr`, `riemannComponent_rttr` and
`riemannComponent_thetaphithetaphi` but `r ≠ 0` holds at `zo`. -/
theorem hypotheses_origin : fo (zo 𝐫) ≠ 0 ∧ Real.sin (zo 𝛉) ≠ 0 ∧
    (∀ᶠ s in 𝓝 (zo 𝐫), DifferentiableAt ℝ fo s) ∧ DifferentiableAt ℝ (deriv fo) (zo 𝐫) := by
  refine ⟨by norm_num [zo_r, fo], by simp [zo_θ],
    Eventually.of_forall fun s ↦ (hasDerivAt_fo s).differentiableAt, ?_⟩
  rw [deriv_fo]
  fun_prop

theorem christoffel_zo : christoffel (staticSphericalForm fo) zo = 0 :=
  christoffel_staticSphericalForm_eq_zero fo (.inl zo_r)

/-- `riemannComponent_ttrtr` fails at `r = 0`: `R^t_{rtr} = 0 ≠ 1/2`. -/
theorem riemannComponent_ttrtr_origin_ne :
    riemannComponent (staticSphericalForm fo) zo 𝐭 𝐫 𝐭 𝐫 ≠
      -deriv (deriv fo) (zo 𝐫) / (2 * fo (zo 𝐫)) := by
  rw [riemannComponent_staticSphericalForm_eq_zero fo christoffel_zo, deriv_deriv_fo, zo_r]
  norm_num [fo]

/-- `riemannComponent_rttr` fails at `r = 0`: `R^r_{ttr} = 0 ≠ 2`. -/
theorem riemannComponent_rttr_origin_ne :
    riemannComponent (staticSphericalForm fo) zo 𝐫 𝐭 𝐭 𝐫 ≠
      -(fo (zo 𝐫) * deriv (deriv fo) (zo 𝐫)) / 2 := by
  rw [riemannComponent_staticSphericalForm_eq_zero fo christoffel_zo, deriv_deriv_fo, zo_r]
  norm_num [fo]

/-- `riemannComponent_thetaphithetaphi` fails at `r = 0`: `R^θ_{φθφ} = 0 ≠ -1`. -/
theorem riemannComponent_thetaphithetaphi_origin_ne :
    riemannComponent (staticSphericalForm fo) zo 𝛉 𝛗 𝛉 𝛗 ≠
      (1 - fo (zo 𝐫)) * Real.sin (zo 𝛉) ^ 2 := by
  rw [riemannComponent_staticSphericalForm_eq_zero fo christoffel_zo, zo_r, zo_θ]
  norm_num [fo]

end Origin

/-! ### `f(r) ≠ 0` -/

section Horizon

/-- The lapse `s - 1`, with a horizon at `1`. -/
noncomputable def fh (s : ℝ) : ℝ := s - 1

theorem hasDerivAt_fh (s : ℝ) : HasDerivAt fh 1 s :=
  (hasDerivAt_id s).sub_const 1

theorem deriv_fh : deriv fh = fun _ ↦ 1 :=
  funext fun s ↦ (hasDerivAt_fh s).deriv

/-- Every hypothesis of `riemannComponent_rthetathetar`, `riemannComponent_rphiphir` and
`riemannComponent_thetaphithetaphi` but `f(r) ≠ 0` holds at `z`. -/
theorem hypotheses_horizon : z 𝐫 ≠ 0 ∧ Real.sin (z 𝛉) ≠ 0 ∧
    (∀ᶠ s in 𝓝 (z 𝐫), DifferentiableAt ℝ fh s) ∧ DifferentiableAt ℝ (deriv fh) (z 𝐫) := by
  refine ⟨hr, hθ, Eventually.of_forall fun s ↦ (hasDerivAt_fh s).differentiableAt, ?_⟩
  rw [deriv_fh]
  fun_prop

theorem christoffel_horizon : christoffel (staticSphericalForm fh) z = 0 :=
  christoffel_staticSphericalForm_eq_zero fh (.inr (.inl (by simp [fh, z_r])))

/-- `riemannComponent_rthetathetar` fails on the horizon: `R^r_{θθr} = 0 ≠ 1/2`. -/
theorem riemannComponent_rthetathetar_horizon_ne :
    riemannComponent (staticSphericalForm fh) z 𝐫 𝛉 𝛉 𝐫 ≠ z 𝐫 * deriv fh (z 𝐫) / 2 := by
  rw [riemannComponent_staticSphericalForm_eq_zero fh christoffel_horizon, deriv_fh, z_r]
  norm_num

/-- `riemannComponent_rphiphir` fails on the horizon: `R^r_{φφr} = 0 ≠ 1/2`. -/
theorem riemannComponent_rphiphir_horizon_ne :
    riemannComponent (staticSphericalForm fh) z 𝐫 𝛗 𝛗 𝐫 ≠
      z 𝐫 * deriv fh (z 𝐫) * Real.sin (z 𝛉) ^ 2 / 2 := by
  rw [riemannComponent_staticSphericalForm_eq_zero fh christoffel_horizon, deriv_fh, z_r, z_θ]
  norm_num

/-- `riemannComponent_thetaphithetaphi` fails on the horizon: `R^θ_{φθφ} = 0 ≠ 1`. -/
theorem riemannComponent_thetaphithetaphi_horizon_ne :
    riemannComponent (staticSphericalForm fh) z 𝛉 𝛗 𝛉 𝛗 ≠
      (1 - fh (z 𝐫)) * Real.sin (z 𝛉) ^ 2 := by
  rw [riemannComponent_staticSphericalForm_eq_zero fh christoffel_horizon, z_r, z_θ]
  norm_num [fh]

end Horizon

/-! ### `f` differentiable near `r`: a removable jump -/

section Jump

/-- The lapse `1 + (s - 1)²/2` with the value `2` at `1`: not continuous at `1`, while its
derivative is `s - 1` everywhere, the junk value `0` at `1` included. -/
noncomputable def fj (s : ℝ) : ℝ := if s = 1 then 2 else 1 + (s - 1) ^ 2 / 2

theorem fj_one : fj 1 = 2 := ite_eq_left rfl

theorem not_differentiableAt_fj : ¬ DifferentiableAt ℝ fj 1 := fun h ↦ by
  have hc : Tendsto fj (𝓝[≠] 1) (𝓝 2) := fj_one ▸ h.continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds
  have hl : Tendsto fj (𝓝[≠] 1) (𝓝 1) := by
    have h1 : Tendsto (fun s : ℝ ↦ 1 + (s - 1) ^ 2 / 2) (𝓝[≠] 1) (𝓝 1) := by
      have h2 : Continuous (fun s : ℝ ↦ 1 + (s - 1) ^ 2 / 2) := by fun_prop
      simpa using h2.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := (1 : ℝ)))
    exact h1.congr' (eventually_nhdsWithin_of_forall fun s hs ↦
      (ite_eq_right (mem_compl_singleton_iff.1 hs)).symm)
  have h3 := tendsto_nhds_unique hc hl
  norm_num at h3

theorem hasDerivAt_fj {s : ℝ} (hs : s ≠ 1) : HasDerivAt fj (s - 1) s := by
  have he : fj =ᶠ[𝓝 s] fun t ↦ 1 + (t - 1) ^ 2 / 2 := by
    filter_upwards [eventually_ne_nhds hs] with t ht
    exact ite_eq_right ht
  have h := ((((hasDerivAt_id' s).sub_const 1).pow 2).div_const 2).const_add 1
  exact (h.congr_deriv (by norm_num)).congr_of_eventuallyEq he

theorem deriv_fj : deriv fj = fun s ↦ s - 1 := by
  funext s
  by_cases hs : s = 1
  · rw [hs, deriv_zero_of_not_differentiableAt not_differentiableAt_fj, sub_self]
  · exact (hasDerivAt_fj hs).deriv

/-- Every hypothesis of `riemannComponent_ttrtr`, `riemannComponent_rttr` and
`riemannComponent_thetaphithetaphi` but `f` differentiable near `r` holds at `z`. -/
theorem hypotheses_jump : z 𝐫 ≠ 0 ∧ fj (z 𝐫) ≠ 0 ∧ Real.sin (z 𝛉) ≠ 0 ∧
    DifferentiableAt ℝ (deriv fj) (z 𝐫) := by
  refine ⟨hr, by norm_num [z_r, fj_one], hθ, ?_⟩
  rw [deriv_fj]
  fun_prop

theorem christoffel_jump : christoffel (staticSphericalForm fj) z = 0 :=
  christoffel_staticSphericalForm_eq_zero fj (.inr (.inr (.inr (z_r ▸ not_differentiableAt_fj))))

theorem deriv_deriv_fj : deriv (deriv fj) (z 𝐫) = 1 := by
  rw [deriv_fj]
  simp

/-- `riemannComponent_ttrtr` fails for `fj`: `R^t_{rtr} = 0 ≠ -1/4`. -/
theorem riemannComponent_ttrtr_jump_ne :
    riemannComponent (staticSphericalForm fj) z 𝐭 𝐫 𝐭 𝐫 ≠
      -deriv (deriv fj) (z 𝐫) / (2 * fj (z 𝐫)) := by
  rw [riemannComponent_staticSphericalForm_eq_zero fj christoffel_jump, deriv_deriv_fj, z_r,
    fj_one]
  norm_num

/-- `riemannComponent_rttr` fails for `fj`: `R^r_{ttr} = 0 ≠ -1`. -/
theorem riemannComponent_rttr_jump_ne :
    riemannComponent (staticSphericalForm fj) z 𝐫 𝐭 𝐭 𝐫 ≠
      -(fj (z 𝐫) * deriv (deriv fj) (z 𝐫)) / 2 := by
  rw [riemannComponent_staticSphericalForm_eq_zero fj christoffel_jump, deriv_deriv_fj, z_r,
    fj_one]
  norm_num

/-- `riemannComponent_thetaphithetaphi` fails for `fj`: `R^θ_{φθφ} = 0 ≠ -1`. -/
theorem riemannComponent_thetaphithetaphi_jump_ne :
    riemannComponent (staticSphericalForm fj) z 𝛉 𝛗 𝛉 𝛗 ≠
      (1 - fj (z 𝐫)) * Real.sin (z 𝛉) ^ 2 := by
  rw [riemannComponent_staticSphericalForm_eq_zero fj christoffel_jump, z_r, z_θ, fj_one]
  norm_num

end Jump

/-! ### `f` differentiable near `r`: a lapse differentiable only at `r` -/

section Rational

/-- The lapse `1 + (s - 1)²` at rational `s` and `1` elsewhere: differentiable at `1` only, with
derivative `0` there and the junk value `0` elsewhere. -/
noncomputable def fq (s : ℝ) : ℝ := 1 + {x : ℝ | ¬ Irrational x}.indicator (fun x ↦ (x - 1) ^ 2) s

theorem fq_one : fq 1 = 1 := by simp [fq]

theorem fq_of_irrational {x : ℝ} (hx : Irrational x) : fq x = 1 := by simp [fq, hx]

theorem fq_ratCast (q : ℚ) : fq q = 1 + ((q : ℝ) - 1) ^ 2 := by simp [fq, Rat.not_irrational]

theorem hasDerivAt_fq : HasDerivAt fq 0 1 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun h ↦ ?_)).trans_isLittleO
    (Asymptotics.isLittleO_pow_id (𝕜 := ℝ) one_lt_two)
  rw [fq_one, smul_zero, sub_zero, one_mul, fq, add_sub_cancel_left]
  exact le_of_le_of_eq (norm_indicator_le_norm_self _ _) (by simp)

/-- Off `1`, `fq` is not continuous: it is `1` on the irrationals and `1 + (s - 1)²` on the
rationals, both dense. -/
theorem not_continuousAt_fq {s : ℝ} (hs : s ≠ 1) : ¬ ContinuousAt fq s := fun h ↦ by
  have h1 : fq s ∈ closure (fq '' {x | Irrational x}) :=
    mem_closure_image h (by rw [dense_irrational.closure_eq]; exact mem_univ s)
  have hg : ContinuousAt (fun x ↦ fq x - (x - 1) ^ 2) s := h.sub (by fun_prop)
  have h3 : fq s - (s - 1) ^ 2 ∈
      closure ((fun x ↦ fq x - (x - 1) ^ 2) '' range ((↑) : ℚ → ℝ)) :=
    mem_closure_image hg (by rw [Rat.denseRange_cast.closure_range]; exact mem_univ s)
  have e1 := closure_minimal (t := {1}) (by
    rintro _ ⟨x, hx, rfl⟩
    exact fq_of_irrational hx) isClosed_singleton h1
  have e2 := closure_minimal (t := {1}) (by
    rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
    simp [fq_ratCast]) isClosed_singleton h3
  rw [mem_singleton_iff] at e1 e2
  have h4 : (s - 1) ^ 2 = 0 := by linarith
  exact hs (sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h4))

theorem deriv_fq : deriv fq = fun _ ↦ 0 := by
  funext s
  by_cases hs : s = 1
  · rw [hs]
    exact hasDerivAt_fq.deriv
  · exact deriv_zero_of_not_differentiableAt fun h ↦ not_continuousAt_fq hs h.continuousAt

/-- Every hypothesis of `riemannComponent_rthetathetar` and `riemannComponent_rphiphir` but `f`
differentiable near `r` holds at `z`. -/
theorem hypotheses_rat : fq (z 𝐫) ≠ 0 ∧ Real.sin (z 𝛉) ≠ 0 ∧
    DifferentiableAt ℝ (deriv fq) (z 𝐫) := by
  refine ⟨by simp [z_r, fq_one], hθ, ?_⟩
  rw [deriv_fq]
  fun_prop

theorem differentiableAt_fq : DifferentiableAt ℝ fq (z 𝐫) := by
  rw [z_r]
  exact hasDerivAt_fq.differentiableAt

/-- The Christoffel map is not continuous at `z`: there it is the regular one, while on the radial
line off `z`, where `fq` is not differentiable, it is `0`. -/
theorem not_differentiableAt_christoffel_fq :
    ¬ DifferentiableAt ℝ (christoffel (staticSphericalForm fq)) z := fun h ↦ by
  let γ : ℝ → SpacetimeChart := fun s ↦ z + (s - 1) • Pi.single 𝐫 1
  have hγ1 : γ 1 = z := by simp [γ]
  have hγr (s : ℝ) : γ s 𝐫 = s := by simp [γ, z_r]
  have hc : ContinuousAt (fun s ↦ christoffel (staticSphericalForm fq) (γ s)) 1 :=
    ContinuousAt.comp (g := christoffel (staticSphericalForm fq))
      (by rw [hγ1]; exact h.continuousAt) (by fun_prop)
  have h1 : Tendsto (fun s ↦ christoffel (staticSphericalForm fq) (γ s)) (𝓝[≠] 1)
      (𝓝 (christoffel (staticSphericalForm fq) z)) := by
    simpa only [hγ1] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have h0 : Tendsto (fun s ↦ christoffel (staticSphericalForm fq) (γ s)) (𝓝[≠] 1) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs ↦
      (christoffel_staticSphericalForm_eq_zero fq (.inr (.inr (.inr (by
        rw [hγr]
        exact fun hd ↦ not_continuousAt_fq (mem_compl_singleton_iff.1 hs) hd.continuousAt))))).symm)
  exact (christoffel_staticSphericalForm_ne_zero_iff fq).2
    ⟨hr, hypotheses_rat.1, hθ, differentiableAt_fq⟩ (tendsto_nhds_unique h1 h0)

/-- Only the quadratic terms: `R^r_{θθr} = -f(1) = -1`. -/
theorem riemannComponent_rthetathetar_rat_eq :
    riemannComponent (staticSphericalForm fq) z 𝐫 𝛉 𝛉 𝐫 = -1 := by
  simp only [riemannComponent, riemannInChartLM, LinearMap.coe_mk, AddHom.coe_mk,
    fderiv_zero_of_not_differentiableAt not_differentiableAt_christoffel_fq,
    christoffel_staticSphericalForm fq hr hypotheses_rat.1 hθ differentiableAt_fq]
  simp [z_r, z_θ, fq_one, deriv_fq]

/-- `riemannComponent_rthetathetar` fails for `fq`: `f` differentiable near `r` is forced, although
`f` is differentiable at `r` and `f'` is differentiable at `r`. -/
theorem riemannComponent_rthetathetar_rat_ne :
    riemannComponent (staticSphericalForm fq) z 𝐫 𝛉 𝛉 𝐫 ≠ z 𝐫 * deriv fq (z 𝐫) / 2 := by
  rw [riemannComponent_rthetathetar_rat_eq, deriv_fq]
  norm_num

/-- Only the quadratic terms: `R^r_{φφr} = -f(1) sin² θ = -1`. -/
theorem riemannComponent_rphiphir_rat_eq :
    riemannComponent (staticSphericalForm fq) z 𝐫 𝛗 𝛗 𝐫 = -1 := by
  simp only [riemannComponent, riemannInChartLM, LinearMap.coe_mk, AddHom.coe_mk,
    fderiv_zero_of_not_differentiableAt not_differentiableAt_christoffel_fq,
    christoffel_staticSphericalForm fq hr hypotheses_rat.1 hθ differentiableAt_fq]
  simp [z_r, z_θ, fq_one, deriv_fq]

/-- `riemannComponent_rphiphir` fails for `fq`: `f` differentiable near `r` is forced. -/
theorem riemannComponent_rphiphir_rat_ne :
    riemannComponent (staticSphericalForm fq) z 𝐫 𝛗 𝛗 𝐫 ≠
      z 𝐫 * deriv fq (z 𝐫) * Real.sin (z 𝛉) ^ 2 / 2 := by
  rw [riemannComponent_rphiphir_rat_eq, deriv_fq]
  norm_num

end Rational

/-! ### `sin θ ≠ 0` -/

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

/-- `riemannComponent_rttr` fails at `z₀`: `R^r_{ttr} = 0 ≠ 3/4`. -/
theorem riemannComponent_rttr_z₀_ne :
    riemannComponent (staticSphericalForm dS) z₀ 𝐫 𝐭 𝐭 𝐫 ≠
      -(dS (z₀ 𝐫) * deriv (deriv dS) (z₀ 𝐫)) / 2 := by
  rw [riemannComponent_staticSphericalForm_eq_zero dS christoffel_z₀, deriv_deriv_dS, z₀_r]
  norm_num [dS]

/-- `riemannComponent_rthetathetar` fails at `z₀`: `R^r_{θθr} = 0 ≠ -1/4`. -/
theorem riemannComponent_rthetathetar_z₀_ne :
    riemannComponent (staticSphericalForm dS) z₀ 𝐫 𝛉 𝛉 𝐫 ≠ z₀ 𝐫 * deriv dS (z₀ 𝐫) / 2 := by
  rw [riemannComponent_staticSphericalForm_eq_zero dS christoffel_z₀, deriv_dS, z₀_r]
  norm_num

/-- `riemannComponent_thetattheta` fails at `z₀`: `R^θ_{ttθ} = 0 ≠ 3/4`. -/
theorem riemannComponent_thetattheta_z₀_ne :
    riemannComponent (staticSphericalForm dS) z₀ 𝛉 𝐭 𝐭 𝛉 ≠
      -(dS (z₀ 𝐫) * deriv dS (z₀ 𝐫)) / (2 * z₀ 𝐫) := by
  rw [riemannComponent_staticSphericalForm_eq_zero dS christoffel_z₀, deriv_dS, z₀_r]
  norm_num [dS]

/-- `riemannComponent_phittphi` fails at `z₀`: `R^φ_{ttφ} = 0 ≠ 3/4`. -/
theorem riemannComponent_phittphi_z₀_ne :
    riemannComponent (staticSphericalForm dS) z₀ 𝛗 𝐭 𝐭 𝛗 ≠
      -(dS (z₀ 𝐫) * deriv dS (z₀ 𝐫)) / (2 * z₀ 𝐫) := by
  rw [riemannComponent_staticSphericalForm_eq_zero dS christoffel_z₀, deriv_dS, z₀_r]
  norm_num [dS]

end Axis

/-! ### The Schwarzschild–de Sitter corollary -/

section Lapse

/-- The de Sitter lapse as a Schwarzschild–de Sitter lapse, `m = 0`, `Λ = 3`: `1 - r²`. -/
theorem lapse_zero_three (s : ℝ) : SdS.lapse 0 3 s = 1 - s ^ 2 := by
  simp [SdS.lapse]

/-- `SdS.ricciInChart_staticSphericalForm_lapse` fails at `r = 0` (`θ = π/2`, `F(0) = 1`): the
readout of `Ric` is `0`, while `Λ g(∂_t, ∂_t) = -3`. -/
theorem ricciInChart_lapse_origin_ne :
    ricciInChart (staticSphericalForm (SdS.lapse 0 3)) zo ≠
      (3 : ℝ) • staticSphericalForm (SdS.lapse 0 3) zo := fun h ↦ by
  have h1 := congrArg (fun B : SpacetimeChart →L[ℝ] SpacetimeChart →L[ℝ] ℝ ↦
    B (Pi.single 𝐭 1) (Pi.single 𝐭 1)) h
  simp only [ricciInChart_staticSphericalForm_eq_zero _
    (christoffel_staticSphericalForm_eq_zero _ (.inl zo_r))] at h1
  norm_num [staticSphericalForm_apply, zo_r, lapse_zero_three] at h1

/-- `SdS.ricciInChart_staticSphericalForm_lapse` fails on the horizon `r = 1` (`θ = π/2`): the
readout of `Ric` is `0`, while `Λ g(∂_θ, ∂_θ) = 3`. -/
theorem ricciInChart_lapse_horizon_ne :
    ricciInChart (staticSphericalForm (SdS.lapse 0 3)) z ≠
      (3 : ℝ) • staticSphericalForm (SdS.lapse 0 3) z := fun h ↦ by
  have h1 := congrArg (fun B : SpacetimeChart →L[ℝ] SpacetimeChart →L[ℝ] ℝ ↦
    B (Pi.single 𝛉 1) (Pi.single 𝛉 1)) h
  have hc : christoffel (staticSphericalForm (SdS.lapse 0 3)) z = 0 :=
    christoffel_staticSphericalForm_eq_zero _ (.inr (.inl (by simp [z_r, lapse_zero_three])))
  simp only [ricciInChart_staticSphericalForm_eq_zero _ hc] at h1
  norm_num [staticSphericalForm_apply, z_r] at h1

/-- `SdS.ricciInChart_staticSphericalForm_lapse` fails on the polar axis (`r = 1/2`): the readout
of `Ric` is `0`, while `Λ g(∂_θ, ∂_θ) = 3/4`. -/
theorem ricciInChart_lapse_axis_ne :
    ricciInChart (staticSphericalForm (SdS.lapse 0 3)) z₀ ≠
      (3 : ℝ) • staticSphericalForm (SdS.lapse 0 3) z₀ := fun h ↦ by
  have h1 := congrArg (fun B : SpacetimeChart →L[ℝ] SpacetimeChart →L[ℝ] ℝ ↦
    B (Pi.single 𝛉 1) (Pi.single 𝛉 1)) h
  have hc : christoffel (staticSphericalForm (SdS.lapse 0 3)) z₀ = 0 :=
    christoffel_staticSphericalForm_eq_zero _ (.inr (.inr (.inl (by simp [z₀_θ]))))
  simp only [ricciInChart_staticSphericalForm_eq_zero _ hc] at h1
  norm_num [staticSphericalForm_apply, z₀_r] at h1

/-- The other hypotheses of `SdS.ricciInChart_staticSphericalForm_lapse` hold at the three
points. -/
theorem hypotheses_lapse :
    (SdS.lapse 0 3 (zo 𝐫) ≠ 0 ∧ Real.sin (zo 𝛉) ≠ 0) ∧ (z 𝐫 ≠ 0 ∧ Real.sin (z 𝛉) ≠ 0) ∧
      (z₀ 𝐫 ≠ 0 ∧ SdS.lapse 0 3 (z₀ 𝐫) ≠ 0) := by
  refine ⟨⟨by simp [zo_r, lapse_zero_three], by simp [zo_θ]⟩, ⟨hr, hθ⟩, ⟨by simp [z₀_r], ?_⟩⟩
  norm_num [z₀_r, lapse_zero_three]

end Lapse

end StaticSphericalWitness
