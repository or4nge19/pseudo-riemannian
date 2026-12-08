/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.FLRW.DeformedData
public import PseudoRiemannian.ToMathlib.Analysis.Calculus.DifferentialForm.Basic
public import PseudoRiemannian.ToMathlib.Analysis.Calculus.FDeriv.Pi
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.WeightedEinsteinHilbert
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.DivergenceIntegrals
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Pseudosphere.SphericalHarmonics

/-!
# The gravitational symplectic form on the deformed closed-FLRW data

The third step of II.prop:hidden: the gravitational symplectic form has nonzero pullback to the
deformed family of `FLRW/DeformedData.lean`, and the metric tangent of the family is not a spatial
diffeomorphism. On the round three-sphere with seeds `ψ₁, …, ψ_k`, deformations `Uᵢ = axialTT a ψᵢ`
and parameters `(q, p)`, the family is `γ(q) = γ̄ + Σ qᵢ Uᵢ` and `K(q, p) = (K₀/3) γ(q) + S(q, p)`,
`K₀ = -3H₀`, `S(q, p) = TF_{γ(q)} (Σ pᵢ Uᵢ)`; for `k = 1` this is the manuscript's
`γ(q) = γ̄ + q U`, `K = K₀ γ(q)/3 + p S(q)`, `S(q) = TF_{γ(q)} U`.

**Conventions.** The ADM symplectic potential of data `(γ, K)` on a variation `δγ` is
`Θ_g(δγ) = (16πG)⁻¹ ∫ ⟨K - (tr_γ K) γ, δγ⟩_γ dvol_γ` (`admPotential`), the manuscript's
`(16πG)⁻¹ ∫ √γ (K^{ij} - K γ^{ij}) δγ_ij`: `⟨·, ·⟩_γ = metricInner` (`h_{ij} k^{ij}` on symmetric
forms), `tr_γ = metricTrace`, `dvol_γ` noether's volume density (`Manifold.volumeDensity`, no
orientation) and `∫` noether's density integral. The family's tangent is `δγ = Uᵢ dqᵢ`
(`hasDerivAt_deformedMetric`; `γ(q)` does not depend on `p`), so the pullback of `Θ_g` to the
parameters is `Σᵢ Θᵢ(q, p) dqᵢ`, `Θᵢ(q, p) = admPotential γ(q) G K(q, p) Uᵢ`, and its `dpᵢ`
coefficients are `admPotential γ(q) G K(q, p) 0 = 0` (`admPotential_zero`). `K` is O'Neill's
second fundamental form, as in `Constraints.lean`; the constraint data of the family are
`satisfiesConstraints_deformed` with the same `K`, whose readout `(-H₀) • innerSL` under
`γ(q)` is `(-H₀) • γ(q).metric`.

**The evaluation** (the manuscript's `Θ_g = -(K₀/12πG) d Vol(γ) + p C(q) dq`). Pointwise,
`⟨K - (tr K) γ, Uᵢ⟩_γ = -(2K₀/3) tr_γ Uᵢ + pᵢ |Sᵢ|²_γ` with `Sᵢ(q) = TF_{γ(q)} Uᵢ`
(`metricInner_sub_metricTrace_smul_deformed`): `tr K = K₀` since `S` is trace-free, the trace part
pairs with `Uᵢ` to its trace, and the shear part to `|Sᵢ|²` where the other deformations vanish.
The trace term is the variation of the volume, `∂ᵢ Vol(γ(q)) = ½ ∫ tr_γ Uᵢ dvol_γ`
(`hasDerivAt_densityIntegral_volumeDensity_deformedMetric`, from the first variation of the weighted
volume `PseudoRiemannian.hasDerivAt_densityIntegral_mul_volumeDensity_add_smul`: Jacobi's formula
`d/ds √|det (g + s h)| = ½ tr_g h √|det g|` under noether's integral). Hence
`Θᵢ = -(K₀/12πG) ∂ᵢ Vol + pᵢ C_i(q)`, `C_i(q) = (16πG)⁻¹ ∫ |Sᵢ(q)|²_γ dvol_γ`
(`admPotential_deformed`).

**The two-form.** `Θᵢ` is affine in `p`, so the `dpⱼ ∧ dqᵢ` component of `dΘ_g`,
`∂_{pⱼ} Θᵢ - ∂_{qᵢ} 0`, is `δᵢⱼ C_i(q)` (`hasDerivAt_admPotential_deformed`): for `k = 1`,
`dΘ_g = C(q) dp ∧ dq`. The coefficient is positive
(`densityIntegral_metricNormSq_deformedShear_pos`): `γ(q)` is Riemannian, so `|Sᵢ|² ≥ 0`
(`PseudoInnerProductSpace.metricNormSq_nonneg`), and `Sᵢ(q) ≠ 0` wherever `Uᵢ ≠ 0`, since
`Uᵢ = c (γ̄ + qᵢ Uᵢ)` forces `c = 0` by `tr_γ̄ Uᵢ = 0` (`eq_zero_of_axialTT_eq_smul`); at `q = 0`,
`S(0) = U`.

**Not a coordinate artefact.** No `C¹` field `ξ` has `U = 𝓛_ξ γ̄`
(`not_exists_lieDerivativeMetric_eq_axialTT`): `U` is transverse-traceless, and on the closed
Riemannian `S³` a divergence-free Lie derivative of the metric vanishes
(`CovariantDerivative.IsLeviCivitaConnection.eq_zero_of_eq_lieDerivativeMetric`, the manuscript's
`‖U‖² = 2 ∫ U^{ij} ∇̄_i ξ_j = -2 ∫ (∇̄_i U^{ij}) ξ_j = 0` through the divergence theorem T3).
`eventually_hasDerivAt_admPotential_deformed` collects step 3 for `(q, p)` near `0`;
`exists_deformedData_annulus_admPotential` is II.prop:hidden, steps 1 to 3.

**Independent blocks.** With disjoint supports each `Θᵢ` depends on `(qᵢ, pᵢ)` only
(`admPotential_deformed_congr`: its integrand lives on `supp Uᵢ`, where `γ(q) = γ̄ + qᵢ Uᵢ`), so the
`dqⱼ ∧ dqᵢ` components of `dΘ_g` vanish (`hasDerivAt_admPotential_deformed_of_ne`) and
`dΘ_g = Σᵢ C_i(q) dpᵢ ∧ dqᵢ`, the manuscript's sum of independent blocks.

**As a two-form.** `admPotentialForm` is the pulled-back potential `ω = Σᵢ Θᵢ dqᵢ`, a Mathlib
one-form on `(Fin k → ℝ) × (Fin k → ℝ)` (`dqᵢ` through `ContinuousAlternatingMap.ofSubsingleton`).
On the domain of the family `t ↦ ∫ ½ tr_{γ(q + t eᵢ)} Uᵢ dvol` and `t ↦ ∫ |Sᵢ(q + t eᵢ)|² dvol`
are differentiable (`differentiableAt_densityIntegral_metricTrace_deformed`,
`differentiableAt_densityIntegral_metricNormSq_deformedShear`: in a chart `γ(q + t eᵢ)` reads
`G + t H` and the integrands are smooth functions of `(G + t H, H)` times `√|det (G + t H)|`,
`PseudoRiemannian.densityIntegrable_and_hasDerivAt_densityIntegral_of_contDiffAt_chartDensity`),
and they depend on `qᵢ` only (`densityIntegral_deformed_congr`), so `Θᵢ` is Fréchet differentiable
with derivative `Dᵢ dqᵢ + C_i(q) dpᵢ` (`hasFDerivAt_admPotential_deformed`). Hence `ω` is
differentiable and `extDeriv ω = Σᵢ C_i(q) dpᵢ ∧ dqᵢ` (`extDeriv_admPotentialForm`, through
`ContinuousAlternatingMap.extDeriv_sum_smul_ofSubsingleton`; the wedge is noether's `wedgeCLM`),
nondegenerate for `G ≠ 0` (`extDeriv_admPotentialForm_nondegenerate`).

**Not formalized here.** Step 4's uniqueness half, as in `FLRW/DeformedData.lean`; the value of
`Dᵢ = ∂_{qᵢ} Θᵢ` (it multiplies `dqᵢ ∧ dqᵢ = 0`).

## Main definitions

* `PseudoRiemannian.FLRW.admPotential g G K δγ`: the ADM symplectic potential
  `(16πG)⁻¹ ∫ ⟨K - (tr_g K) g, δγ⟩_g dvol_g` on the closed slice.
* `PseudoRiemannian.FLRW.admPotentialForm ha hψ G H₀`: its pullback `Σᵢ Θᵢ dqᵢ` to the
  parameters, a one-form on `(Fin k → ℝ) × (Fin k → ℝ)`.

## Main statements

* `PseudoRiemannian.FLRW.hasDerivAt_deformedMetric`: `∂γ/∂qᵢ = Uᵢ`.
* `PseudoRiemannian.FLRW.hasDerivAt_densityIntegral_volumeDensity_deformedMetric`:
  `∂ᵢ Vol(γ(q)) = ½ ∫ tr_γ Uᵢ dvol_γ`.
* `PseudoRiemannian.FLRW.metricInner_sub_metricTrace_smul_deformed`: the integrand.
* `PseudoRiemannian.FLRW.admPotential_deformed`: **`Θᵢ = -(K₀/12πG) ∂ᵢ Vol + pᵢ C_i(q)`**.
* `PseudoRiemannian.FLRW.hasDerivAt_admPotential_deformed`: **`∂_{pⱼ} Θᵢ = δᵢⱼ C_i(q)`**.
* `PseudoRiemannian.FLRW.admPotential_deformed_congr`,
  `hasDerivAt_admPotential_deformed_of_ne`: **`Θᵢ` depends on `(qᵢ, pᵢ)` only**, so
  `∂_{qⱼ} Θᵢ = 0` for `j ≠ i`.
* `PseudoRiemannian.FLRW.densityIntegral_metricNormSq_deformedShear_pos`: **`C_i(q) > 0`**.
* `PseudoRiemannian.FLRW.not_exists_lieDerivativeMetric_eq_axialTT`: **`U ≠ 𝓛_ξ γ̄`**.
* `PseudoRiemannian.FLRW.exists_deformedData_annulus_admPotential`: **II.prop:hidden, steps 1 to
  3**.
* `PseudoRiemannian.FLRW.differentiableAt_densityIntegral_metricTrace_deformed`,
  `differentiableAt_densityIntegral_metricNormSq_deformedShear`: the coefficients are
  differentiable along the parameters; `hasFDerivAt_admPotential_deformed`: `Θᵢ` is Fréchet
  differentiable.
* `PseudoRiemannian.FLRW.extDeriv_admPotentialForm`: **`extDeriv ω = Σᵢ C_i(q) dpᵢ ∧ dqᵢ`** as
  two-forms; `extDeriv_admPotentialForm_nondegenerate`: **nondegenerate**;
  `eventually_extDeriv_admPotentialForm`: both near `(q, p) = 0`.

**Hypotheses.**
* `∀ᶠ q' in 𝓝 q, IsDeformationPos ha ψ q'`: the domain of the family, ROUTE (there
  `γ(q') = γ̄ + Σ q'ᵢ Uᵢ`; off it `deformedMetric` is the junk value `γ̄`, and at the edge of the
  domain `q ↦ Vol(γ(q))` jumps).
* Disjoint supports: FORCED (two equal seeds: `Θ₁ = A + (p₁ + p₂) C₁`, so `∂_{p₂} Θ₁ = C₁ ≠ 0`).
* `Uᵢ ≠ 0` somewhere: FORCED (a zero seed has `C_i = 0` and `U = 𝓛_0 γ̄`).
* `0 < G` for `C_i > 0`: FORCED (`G < 0` reverses the sign, `G = 0` gives the junk `0`).
* `G ≠ 0` for the nondegeneracy of `dΘ_g`: FORCED (`G = 0` gives the junk `C_i = 0`, so
  `dΘ_g = 0`).
* Smooth seeds: ROUTE (`contMDiff_axialTT`; the TT property needs `C²`, the volume variation
  `C¹`).
-/

open Bundle Set Filter Module PseudoRiemannian PseudoInnerProductSpace ContinuousLinearMap
open scoped Manifold ContDiff Topology Real

public section

namespace PseudoRiemannian.FLRW

local notation "ℝ⁴" => EuclideanSpace ℝ (Fin 4)
local notation "S³" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

@[expose] public section

/-- **The gravitational ADM symplectic potential** of initial data `(γ, K)` on the closed slice,
on a variation `δγ` of the metric: `Θ_g(δγ) = (16πG)⁻¹ ∫ ⟨K - (tr_γ K) γ, δγ⟩_γ dvol_γ`, the
manuscript's `(16πG)⁻¹ ∫ √γ (K^{ij} - K γ^{ij}) δγ_ij`. -/
noncomputable def admPotential (g : PseudoRiemannianMetric (𝓡 3) ∞ S³) (G : ℝ)
    (K δγ : Π x : S³, TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x →L[ℝ] ℝ) : ℝ :=
  letI := g.toPseudoInnerProductSpace
  (16 * π * G)⁻¹ * Manifold.densityIntegral (𝓡 3) fun x b ↦
    metricInner (K x - metricTrace (K x) • g.metric x) (δγ x) *
      Manifold.volumeDensity (n := 3) (𝓡 3) g.metric x b

end

/-- The potential vanishes on the zero variation: the `dp` components of its pullback to the
deformed family vanish, since `γ(q)` does not depend on `p`. -/
theorem admPotential_zero (g : PseudoRiemannianMetric (𝓡 3) ∞ S³) (G : ℝ)
    (K : Π x : S³, TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x →L[ℝ] ℝ) :
    admPotential g G K 0 = 0 := by
  let _ := g.toPseudoInnerProductSpace
  have h0 : (fun (x : S³) (b : Fin 3 → TangentSpace (𝓡 3) x) ↦
      metricInner (K x - metricTrace (K x) • g.metric x)
        ((0 : Π x : S³, TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x →L[ℝ] ℝ) x) *
        Manifold.volumeDensity (n := 3) (𝓡 3) g.metric x b) = 0 := by
    funext x b
    simp [metricInner]
  simp only [admPotential, h0, Manifold.densityIntegral_zero, mul_zero]

variable {k : ℕ} {a : ℝ}

/-- The deformation of the `i`-th unit parameter is the `i`-th deformation. -/
theorem axialSum_single (ψ : Fin k → ℝ → ℝ) (i : Fin k) (x : S³) :
    axialSum a ψ (Pi.single i 1) x = axialTT a (ψ i) x := by
  ext v w
  rw [axialSum_apply]
  simp [Pi.single_apply]

/-- The deformation is affine along the `i`-th parameter. -/
theorem axialSum_add_smul_single (ψ : Fin k → ℝ → ℝ) (q : Fin k → ℝ) (i : Fin k) (t : ℝ)
    (x : S³) :
    axialSum a ψ (q + t • Pi.single i 1) x = axialSum a ψ q x + t • axialTT a (ψ i) x := by
  ext v w
  simp only [axialSum_apply, add_apply, smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    add_mul, Finset.sum_add_distrib]
  congr 1
  simp [Pi.single_apply]

/-- Where only the `i`-th deformation can be nonzero, `Σ qⱼ Uⱼ = qᵢ Uᵢ`. -/
theorem axialSum_eq_smul (ψ : Fin k → ℝ → ℝ) (q : Fin k → ℝ) {i : Fin k} {x : S³}
    (hx : ∀ j, j ≠ i → axialTT a (ψ j) x = 0) : axialSum a ψ q x = q i • axialTT a (ψ i) x := by
  ext v w
  rw [axialSum_apply, Finset.sum_eq_single i (fun j _ hj ↦ by rw [hx j hj, zero_apply,
    zero_apply, mul_zero]) (by simp)]
  rfl

variable (ha : a ≠ 0) {ψ : Fin k → ℝ → ℝ} (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))

/-- The parameter line `t ↦ q + t eᵢ` stays in the domain of the family near `t = 0`. -/
theorem eventually_isDeformationPos_add_smul_single {q : Fin k → ℝ}
    (hq : ∀ᶠ q' in 𝓝 q, IsDeformationPos ha ψ q') (i : Fin k) :
    ∀ᶠ t in 𝓝 (0 : ℝ), IsDeformationPos ha ψ (q + t • Pi.single i 1) :=
  ((Continuous.tendsto' (by fun_prop) 0 q (by simp)).eventually hq)

/-- **The deformed metrics are affine in each parameter**: `γ(q + t eᵢ) = γ(q) + t Uᵢ` where both
are deformations. -/
theorem deformedMetric_metric_add_smul_single {q : Fin k → ℝ} (hq : IsDeformationPos ha ψ q)
    (i : Fin k) {t : ℝ} (ht : IsDeformationPos ha ψ (q + t • Pi.single i 1)) (x : S³) :
    (deformedMetric ha hψ (q + t • Pi.single i 1)).metric x =
      (deformedMetric ha hψ q).metric x + t • axialTT a (ψ i) x := by
  ext v w
  rw [deformedMetric_metric ha hψ ht, deformedMetric_metric ha hψ hq, axialSum_add_smul_single]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- **The tangent of the family along `qᵢ` is `Uᵢ`**: `∂γ/∂qᵢ = Uᵢ`, the manuscript's
`δγ = U dq`; `γ(q)` does not depend on `p`. -/
theorem hasDerivAt_deformedMetric {q : Fin k → ℝ} (hq : ∀ᶠ q' in 𝓝 q, IsDeformationPos ha ψ q')
    (i : Fin k) (x : S³) (v w : TangentSpace (𝓡 3) x) :
    HasDerivAt (fun t : ℝ ↦ (deformedMetric ha hψ (q + t • Pi.single i 1)).metric x v w)
      (axialTT a (ψ i) x v w) 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).mul_const (axialTT a (ψ i) x v w)).const_add
    ((deformedMetric ha hψ q).metric x v w)
  rw [one_mul] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [eventually_isDeformationPos_add_smul_single ha hq i] with t ht
  rw [deformedMetric_metric_add_smul_single ha hψ hq.self_of_nhds i ht]
  simp only [add_apply, smul_apply, smul_eq_mul, id]

/-- **The first variation of the volume along the family**: `∂ᵢ Vol(γ(q)) = ½ ∫ tr_γ Uᵢ dvol_γ`,
`γ = γ(q)` (`PseudoRiemannian.hasDerivAt_densityIntegral_mul_volumeDensity_add_smul`, Jacobi's
formula under noether's integral, on the compact `S³`). -/
theorem hasDerivAt_densityIntegral_volumeDensity_deformedMetric {q : Fin k → ℝ}
    (hq : ∀ᶠ q' in 𝓝 q, IsDeformationPos ha ψ q') (i : Fin k) :
    HasDerivAt (fun t : ℝ ↦ Manifold.densityIntegral (𝓡 3) (Manifold.volumeDensity (n := 3) (𝓡 3)
        (deformedMetric ha hψ (q + t • Pi.single i 1)).metric))
      (Manifold.densityIntegral (𝓡 3) fun x b ↦ 2⁻¹ *
        (letI := (deformedMetric ha hψ q).toPseudoInnerProductSpace;
          metricTrace (axialTT a (ψ i) x)) *
        Manifold.volumeDensity (n := 3) (𝓡 3) (deformedMetric ha hψ q).metric x b) 0 := by
  let _ := (deformedMetric ha hψ q).toPseudoInnerProductSpace
  have hint : Manifold.DensityIntegrable (𝓡 3) (fun x b ↦ (fun _ : S³ ↦ (1 : ℝ)) x *
      Manifold.volumeDensity (n := 2 + 1) (𝓡 3)
        (fun y ↦ innerSL (𝕜 := ℝ) (E := TangentSpace (𝓡 3) y)) x b) :=
    Manifold.densityIntegrable_mul_volumeDensity (𝓡 3) isCompact_univ (by simp)
      (fun _ _ ↦ continuousAt_const)
      fun _ _ ↦ (contMDiff_innerSL (𝓡 3) 0 _ (TangentSpace (𝓡 3) : S³ → Type _)).contMDiffAt
  have H := hasDerivAt_densityIntegral_mul_volumeDensity_add_smul (h := axialTT a (ψ i))
    ((contMDiff_axialTT a (hψ i)).of_le (by simp)) isCompact_univ
    (fun x hx ↦ (hx (mem_univ x)).elim) continuous_const hint
  refine (H.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [eventually_isDeformationPos_add_smul_single ha hq i] with t ht
    congr 1
    funext x b
    rw [one_mul, funext (deformedMetric_metric_add_smul_single ha hψ hq.self_of_nhds i ht)]
    simp only [coe_flatEquiv]
    rfl
  · congr 1
    funext x b
    rw [mul_one]
    rfl

/-- **The shear of the `i`-th unit parameter is the trace-free part of `Uᵢ`**, so it pairs with
`Uᵢ` to its square: `⟨Sᵢ, Uᵢ⟩_γ = |Sᵢ|²_γ` with `Sᵢ = TF_{γ(q)} Uᵢ`. -/
theorem metricInner_deformedShear_single (q : Fin k → ℝ) (i : Fin k) (x : S³) :
    letI := (deformedMetric ha hψ q).toPseudoInnerProductSpace
    metricInner (deformedShear ha hψ q (Pi.single i 1) x) (axialTT a (ψ i) x) =
      metricNormSq (deformedShear ha hψ q (Pi.single i 1) x) := by
  let _ := (deformedMetric ha hψ q).toPseudoInnerProductSpace
  set S := deformedShear ha hψ q (Pi.single i 1) x with hS
  have hU : axialTT a (ψ i) x = S + ((metricTrace (axialTT a (ψ i) x) / 3) •
      PseudoInnerProductSpace.innerSL :
        TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x →L[ℝ] ℝ) := by
    ext v w
    simp only [hS, deformedShear, axialSum_single, add_apply, sub_apply, smul_apply, smul_eq_mul]
    ring
  rw [hU, metricInner_add_right, metricInner_smul_right, metricInner_innerSL, hS,
    metricTrace_deformedShear, mul_zero, add_zero, metricNormSq]

/-- **One deformation at a point**: where every other deformation vanishes,
`S(q, p) = pᵢ Sᵢ(q)`. -/
theorem deformedShear_eq_smul (q p : Fin k → ℝ) {i : Fin k} {x : S³}
    (hx : ∀ j, j ≠ i → axialTT a (ψ j) x = 0) :
    deformedShear ha hψ q p x = p i • deformedShear ha hψ q (Pi.single i 1) x := by
  let _ := (deformedMetric ha hψ q).toPseudoInnerProductSpace
  simp only [deformedShear]
  rw [axialSum_eq_smul ψ p hx, axialSum_single, metricTrace_smul]
  ext v w
  simp only [sub_apply, smul_apply, smul_eq_mul]
  ring

/-- **The ADM integrand on the family** (II.prop:hidden, step 3): with `K = (K₀/3) γ + S(q, p)`,
`K₀ = -3H₀`, and the variation `δγ = Uᵢ`, where the other deformations vanish,
`⟨K - (tr K) γ, Uᵢ⟩_γ = -(2K₀/3) tr_γ Uᵢ + pᵢ |Sᵢ|²_γ`: `tr K = K₀` since `S` is trace-free,
the trace part pairs with `Uᵢ` to its trace, and the shear to its square. -/
theorem metricInner_sub_metricTrace_smul_deformed (H₀ : ℝ) (q p : Fin k → ℝ) (i : Fin k) (x : S³)
    (hx : ∀ j, j ≠ i → axialTT a (ψ i) x = 0 ∨ axialTT a (ψ j) x = 0) :
    letI := (deformedMetric ha hψ q).toPseudoInnerProductSpace
    metricInner ((-H₀) • (deformedMetric ha hψ q).metric x + deformedShear ha hψ q p x -
        metricTrace ((-H₀) • (deformedMetric ha hψ q).metric x + deformedShear ha hψ q p x) •
          (deformedMetric ha hψ q).metric x) (axialTT a (ψ i) x) =
      -(2 * (-3 * H₀) / 3) * metricTrace (axialTT a (ψ i) x) +
        p i * metricNormSq (deformedShear ha hψ q (Pi.single i 1) x) := by
  let _ := (deformedMetric ha hψ q).toPseudoInnerProductSpace
  have hg (c : ℝ) : c • (deformedMetric ha hψ q).metric x = (c • PseudoInnerProductSpace.innerSL :
      TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x →L[ℝ] ℝ) := rfl
  have h3 : (Module.finrank ℝ (TangentSpace (𝓡 3) x) : ℝ) = 3 := by
    rw [show Module.finrank ℝ (TangentSpace (𝓡 3) x) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) from rfl, finrank_euclideanSpace_fin]
    norm_num
  have htr : metricTrace ((-H₀) • (deformedMetric ha hψ q).metric x +
      deformedShear ha hψ q p x) = -3 * H₀ := by
    rw [metricTrace_add, hg, metricTrace_smul_innerSL, h3, metricTrace_deformedShear]
    ring
  have hS : metricInner (deformedShear ha hψ q p x) (axialTT a (ψ i) x) =
      p i * metricNormSq (deformedShear ha hψ q (Pi.single i 1) x) := by
    by_cases hU : axialTT a (ψ i) x = 0
    · have h0 : deformedShear ha hψ q (Pi.single i 1) x = 0 :=
        deformedShear_of_axialSum_eq_zero ha hψ q (by rw [axialSum_single, hU])
      rw [hU, h0]
      simp [metricNormSq, metricInner]
    · rw [deformedShear_eq_smul ha hψ q p fun j hj ↦ (hx j hj).resolve_left hU,
        metricInner_comm, metricInner_smul_right, metricInner_comm,
        metricInner_deformedShear_single]
  have hK : (-H₀) • (deformedMetric ha hψ q).metric x + deformedShear ha hψ q p x -
      (-3 * H₀) • (deformedMetric ha hψ q).metric x =
      (2 * H₀) • (deformedMetric ha hψ q).metric x + deformedShear ha hψ q p x := by
    ext v w
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
    ring
  rw [htr, hK, metricInner_comm, metricInner_add_right, hg, metricInner_smul_right,
    metricInner_innerSL, metricInner_comm, hS]
  ring

/-- The integrands of the family are continuous: `tr_γ Uᵢ` and `|Sᵢ|²_γ` at `γ = γ(q)` near which
the family is affine (`PseudoRiemannian.continuousAt_perturbation`). -/
theorem continuous_metricTrace_and_metricNormSq_deformed {q : Fin k → ℝ}
    (hq : ∀ᶠ q' in 𝓝 q, IsDeformationPos ha ψ q') (i : Fin k) :
    (Continuous fun x ↦ letI := (deformedMetric ha hψ q).toPseudoInnerProductSpace
      metricTrace (axialTT a (ψ i) x)) ∧
    Continuous fun x ↦ letI := (deformedMetric ha hψ q).toPseudoInnerProductSpace
      metricNormSq (deformedShear ha hψ q (Pi.single i 1) x) := by
  constructor
  · let _ := (deformedMetric ha hψ q).toPseudoInnerProductSpace
    exact (contMDiffOn_univ.1 (CovariantDerivative.contMDiffOn_metricTrace (n := ∞) isOpen_univ
      (contMDiff_axialTT a (hψ i)).contMDiffOn)).continuous
  · have hg : ∀ᶠ q' in 𝓝 q, ∀ x, (deformedMetric ha hψ q').metric x =
        (roundMetric ha).metric x + ∑ j, q' j • axialTT a (ψ j) x :=
      hq.mono fun q' hq' x ↦ deformedMetric_metric ha hψ hq' x
    refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
    have h := (continuousAt_perturbation (roundMetric ha) (fun j ↦ axialTT a (ψ j))
      (fun j ↦ contMDiff_axialTT a (hψ j)) (deformedMetric ha hψ) hg
      (fun qp ↦ deformedShear ha hψ qp.1 qp.2) 3 (fun _ _ ↦ rfl)
      (fun qp x ↦ (contMDiff_deformedShear ha hψ qp.1 qp.2 x).mdifferentiableAt (by simp))
      (Pi.single i 1) x₀).2.1
    exact h.comp (f := fun x ↦ ((q, Pi.single i 1), x))
      (continuousAt_const.prodMk continuousAt_id)

/-- **The ADM symplectic potential on the deformed family, evaluated** (II.prop:hidden, step 3):
with seeds of disjoint supports, the `dqᵢ` coefficient of the pulled-back potential is
`Θᵢ(q, p) = -(K₀ / 12πG) · ½ ∫ tr_γ Uᵢ dvol_γ + pᵢ C_i(q)`, `K₀ = -3H₀`,
`C_i(q) = (16πG)⁻¹ ∫ |Sᵢ(q)|²_γ dvol_γ`: the integrand is
`metricInner_sub_metricTrace_smul_deformed`, and both terms are continuous on the compact `S³`. -/
theorem admPotential_deformed_eq (G H₀ : ℝ) {q : Fin k → ℝ}
    (hq : ∀ᶠ q' in 𝓝 q, IsDeformationPos ha ψ q')
    (hdisj : ∀ i j (x : S³), i ≠ j → axialTT a (ψ i) x = 0 ∨ axialTT a (ψ j) x = 0)
    (p : Fin k → ℝ) (i : Fin k) :
    admPotential (deformedMetric ha hψ q) G
        (fun x ↦ (-H₀) • (deformedMetric ha hψ q).metric x + deformedShear ha hψ q p x)
        (axialTT a (ψ i)) =
      -((-3 * H₀) / (12 * π * G)) * Manifold.densityIntegral (𝓡 3) (fun x b ↦ 2⁻¹ *
          (letI := (deformedMetric ha hψ q).toPseudoInnerProductSpace;
            metricTrace (axialTT a (ψ i) x)) *
          Manifold.volumeDensity (n := 3) (𝓡 3) (deformedMetric ha hψ q).metric x b) +
        p i * ((16 * π * G)⁻¹ * Manifold.densityIntegral (𝓡 3) (fun x b ↦
          (letI := (deformedMetric ha hψ q).toPseudoInnerProductSpace;
            metricNormSq (deformedShear ha hψ q (Pi.single i 1) x)) *
          Manifold.volumeDensity (n := 3) (𝓡 3) (deformedMetric ha hψ q).metric x b)) := by
  let _ := (deformedMetric ha hψ q).toPseudoInnerProductSpace
  set vol := Manifold.volumeDensity (n := 3) (𝓡 3) (deformedMetric ha hψ q).metric with hvol
  set T : S³ → ℝ := fun x ↦ metricTrace (axialTT a (ψ i) x) with hT
  set N : S³ → ℝ := fun x ↦ metricNormSq (deformedShear ha hψ q (Pi.single i 1) x) with hN
  have hlaw (c : S³ → ℝ) : ∀ x (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) b,
      c x * vol x (⇑L ∘ b) = |L.det| • (c x * vol x b) :=
    fun x L b ↦ by rw [hvol, Manifold.volumeDensity_comp, smul_eq_mul, smul_eq_mul, mul_left_comm]
  have hint (c : S³ → ℝ) (hc : Continuous c) :
      Manifold.DensityIntegrable (𝓡 3) (fun x b ↦ c x * vol x b) :=
    Manifold.densityIntegrable_mul_volumeDensity (𝓡 3) isCompact_univ (by simp)
      (fun _ _ ↦ hc.continuousAt)
      fun _ _ ↦ (contMDiff_innerSL (𝓡 3) 0 _ (TangentSpace (𝓡 3) : S³ → Type _)).contMDiffAt
  obtain ⟨hTc, hNc⟩ := continuous_metricTrace_and_metricNormSq_deformed ha hψ hq i
  have hsplit := Manifold.densityIntegrable_add_and_densityIntegral_add (𝓡 3)
    (fun x L b ↦ by
      change (-(2 * (-3 * H₀) / 3)) • (T x * vol x (⇑L ∘ b)) = |L.det| • ((-(2 * (-3 * H₀) / 3)) •
        (T x * vol x b))
      rw [hlaw T, smul_comm])
    (fun x L b ↦ by
      change p i • (N x * vol x (⇑L ∘ b)) = |L.det| • (p i • (N x * vol x b))
      rw [hlaw N, smul_comm])
    ((hint T hTc).const_smul (𝓡 3) (-(2 * (-3 * H₀) / 3)))
    ((hint N hNc).const_smul (𝓡 3) (p i))
  have hρ : (fun x b ↦ metricInner ((-H₀) • (deformedMetric ha hψ q).metric x +
      deformedShear ha hψ q p x - metricTrace ((-H₀) • (deformedMetric ha hψ q).metric x +
        deformedShear ha hψ q p x) • (deformedMetric ha hψ q).metric x) (axialTT a (ψ i) x) *
      vol x b) = (-(2 * (-3 * H₀) / 3)) • (fun x b ↦ T x * vol x b) +
        p i • (fun x b ↦ N x * vol x b) := by
    funext x b
    rw [metricInner_sub_metricTrace_smul_deformed ha hψ H₀ q p i x fun j hj ↦
      hdisj i j x (Ne.symm hj)]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hT, hN]
    ring
  have h2 : (fun x b ↦ 2⁻¹ * T x * vol x b) = (2⁻¹ : ℝ) • (fun x b ↦ T x * vol x b) := by
    funext x b
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  simp only [admPotential]
  rw [hρ, hsplit.2, Manifold.densityIntegral_const_smul (𝓡 3) (hlaw T),
    Manifold.densityIntegral_const_smul (𝓡 3) (hlaw N)]
  change _ = -((-3 * H₀) / (12 * π * G)) * Manifold.densityIntegral (𝓡 3)
      (fun x b ↦ 2⁻¹ * T x * vol x b) + _
  rw [h2, Manifold.densityIntegral_const_smul (𝓡 3) (hlaw T)]
  simp only [smul_eq_mul]
  ring

/-- **II.prop:hidden, step 3: the potential** `Θ_g = -(K₀ / 12πG) d Vol(γ) + p C(q) dq`: with seeds
of disjoint supports, near every `q` in the domain of the family the `dqᵢ` coefficient of the
gravitational ADM symplectic potential is `-(K₀ / 12πG) ∂ᵢ Vol(γ(q)) + pᵢ C_i(q)`, `K₀ = -3H₀`,
`Vol(γ) = ∫ dvol_γ` and `C_i(q) = (16πG)⁻¹ ∫ |Sᵢ(q)|²_γ dvol_γ`; its `dpᵢ` coefficients vanish
(`admPotential_zero`, `γ(q)` does not depend on `p`). -/
theorem admPotential_deformed (G H₀ : ℝ) {q : Fin k → ℝ}
    (hq : ∀ᶠ q' in 𝓝 q, IsDeformationPos ha ψ q')
    (hdisj : ∀ i j (x : S³), i ≠ j → axialTT a (ψ i) x = 0 ∨ axialTT a (ψ j) x = 0)
    (p : Fin k → ℝ) (i : Fin k) :
    ∃ D : ℝ, HasDerivAt (fun t : ℝ ↦ Manifold.densityIntegral (𝓡 3)
        (Manifold.volumeDensity (n := 3) (𝓡 3)
          (deformedMetric ha hψ (q + t • Pi.single i 1)).metric)) D 0 ∧
      admPotential (deformedMetric ha hψ q) G
          (fun x ↦ (-H₀) • (deformedMetric ha hψ q).metric x + deformedShear ha hψ q p x)
          (axialTT a (ψ i)) =
        -((-3 * H₀) / (12 * π * G)) * D +
          p i * ((16 * π * G)⁻¹ * Manifold.densityIntegral (𝓡 3) (fun x b ↦
            (letI := (deformedMetric ha hψ q).toPseudoInnerProductSpace;
              metricNormSq (deformedShear ha hψ q (Pi.single i 1) x)) *
            Manifold.volumeDensity (n := 3) (𝓡 3) (deformedMetric ha hψ q).metric x b)) :=
  ⟨_, hasDerivAt_densityIntegral_volumeDensity_deformedMetric ha hψ hq i,
    admPotential_deformed_eq ha hψ G H₀ hq hdisj p i⟩

/-- **II.prop:hidden, step 3: the two-form** `dΘ_g = Σᵢ C_i(q) dpᵢ ∧ dqᵢ`: the `dpⱼ ∧ dqᵢ`
component, `∂_{pⱼ} Θᵢ - ∂_{qᵢ} Θ^{pⱼ}`, is `∂_{pⱼ} Θᵢ` since the `dp` coefficients `Θ^{pⱼ}` of the
potential vanish identically (`admPotential_zero`), and by `admPotential_deformed_eq` the
coefficient `Θᵢ` is affine in `p` with slope `C_i(q)` along `pᵢ` and `0` along `pⱼ`, `j ≠ i`. -/
theorem hasDerivAt_admPotential_deformed (G H₀ : ℝ) {q : Fin k → ℝ}
    (hq : ∀ᶠ q' in 𝓝 q, IsDeformationPos ha ψ q')
    (hdisj : ∀ i j (x : S³), i ≠ j → axialTT a (ψ i) x = 0 ∨ axialTT a (ψ j) x = 0)
    (p : Fin k → ℝ) (i j : Fin k) :
    HasDerivAt (fun t : ℝ ↦ admPotential (deformedMetric ha hψ q) G
        (fun x ↦ (-H₀) • (deformedMetric ha hψ q).metric x +
          deformedShear ha hψ q (p + t • Pi.single j 1) x) (axialTT a (ψ i)))
      (if i = j then (16 * π * G)⁻¹ * Manifold.densityIntegral (𝓡 3) (fun x b ↦
          (letI := (deformedMetric ha hψ q).toPseudoInnerProductSpace;
            metricNormSq (deformedShear ha hψ q (Pi.single i 1) x)) *
          Manifold.volumeDensity (n := 3) (𝓡 3) (deformedMetric ha hψ q).metric x b) else 0) 0 := by
  simp only [admPotential_deformed_eq ha hψ G H₀ hq hdisj _ i, Pi.add_apply, Pi.smul_apply,
    Pi.single_apply, smul_eq_mul]
  set A := -((-3 * H₀) / (12 * π * G)) * Manifold.densityIntegral (𝓡 3) (fun x b ↦ 2⁻¹ *
    (letI := (deformedMetric ha hψ q).toPseudoInnerProductSpace;
      metricTrace (axialTT a (ψ i) x)) *
    Manifold.volumeDensity (n := 3) (𝓡 3) (deformedMetric ha hψ q).metric x b)
  set C := (16 * π * G)⁻¹ * Manifold.densityIntegral (𝓡 3) (fun x b ↦
    (letI := (deformedMetric ha hψ q).toPseudoInnerProductSpace;
      metricNormSq (deformedShear ha hψ q (Pi.single i 1) x)) *
    Manifold.volumeDensity (n := 3) (𝓡 3) (deformedMetric ha hψ q).metric x b)
  have h := ((((hasDerivAt_id (0 : ℝ)).mul_const (if i = j then (1 : ℝ) else 0)).const_add
    (p i)).mul_const C).const_add A
  convert h using 1
  all_goals split_ifs <;> simp

/-- **A TT deformation is no multiple of `γ̄ + t U`**: if `U = c (γ̄ + t U)` at a point, the
`γ̄`-traces give `0 = 3c` (`tr_γ̄ U = 0`, `isTransverseTraceless_axialTT`), so `c = 0`. -/
theorem eq_zero_of_axialTT_eq_smul {ψ₁ : ℝ → ℝ} (hψ₁ : ContDiff ℝ 2 ψ₁) {x : S³}
    {c t : ℝ} (h : axialTT a ψ₁ x = c • ((roundMetric ha).metric x + t • axialTT a ψ₁ x)) :
    c = 0 := by
  let _ := (roundMetric ha).toPseudoInnerProductSpace
  have hTT := isTransverseTraceless_axialTT ha hψ₁
    (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (𝓡 3))
  have h3 : (Module.finrank ℝ (TangentSpace (𝓡 3) x) : ℝ) = 3 := by
    rw [show Module.finrank ℝ (TangentSpace (𝓡 3) x) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) from rfl, finrank_euclideanSpace_fin]
    norm_num
  have htr := congrArg metricTrace h
  rw [hTT.metricTrace_eq_zero x, metricTrace_smul, metricTrace_add,
    show metricTrace ((roundMetric ha).metric x) = Module.finrank ℝ (TangentSpace (𝓡 3) x) from
      metricTrace_innerSL, metricTrace_smul, hTT.metricTrace_eq_zero x, h3] at htr
  linarith

/-- **The symplectic coefficients are positive**, `∫ |Sᵢ(q)|²_γ dvol_γ > 0`, for every `q` in the
domain of the family and seeds of disjoint supports with `Uᵢ ≠ 0`: `γ(q)` is Riemannian and
`Sᵢ(q) = TF_{γ(q)} Uᵢ` is symmetric, so `|Sᵢ|² ≥ 0` (`metricNormSq_nonneg`), and `Sᵢ ≠ 0` where
`Uᵢ ≠ 0`, since `Uᵢ = c γ(q) = c (γ̄ + qᵢ Uᵢ)` there forces `c = 0` (`eq_zero_of_axialTT_eq_smul`).
At `q = 0`, `S(0) = U` (U is `γ̄`-traceless). -/
theorem densityIntegral_metricNormSq_deformedShear_pos {q : Fin k → ℝ}
    (hq : ∀ᶠ q' in 𝓝 q, IsDeformationPos ha ψ q')
    (hdisj : ∀ i j (x : S³), i ≠ j → axialTT a (ψ i) x = 0 ∨ axialTT a (ψ j) x = 0)
    {i : Fin k} (hne : ∃ x, axialTT a (ψ i) x ≠ 0) :
    0 < Manifold.densityIntegral (𝓡 3) (fun x b ↦
      (letI := (deformedMetric ha hψ q).toPseudoInnerProductSpace;
        metricNormSq (deformedShear ha hψ q (Pi.single i 1) x)) *
      Manifold.volumeDensity (n := 3) (𝓡 3) (deformedMetric ha hψ q).metric x b) := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hq0 := hq.self_of_nhds
  have hNc := (continuous_metricTrace_and_metricNormSq_deformed ha hψ hq i).2
  let _ := (deformedMetric ha hψ q).toPseudoInnerProductSpace
  have hpos (x : S³) (v : TangentSpace (𝓡 3) x) (hv : v ≠ 0) : 0 < inner ℝ v v := by
    have h := hq0 x v hv
    change 0 < (deformedMetric ha hψ q).metric x v v
    rw [deformedMetric_metric ha hψ hq0]
    exact h
  have hsymm (x : S³) (u v : TangentSpace (𝓡 3) x) : deformedShear ha hψ q (Pi.single i 1) x u v =
      deformedShear ha hψ q (Pi.single i 1) x v u := by
    simp only [deformedShear, axialSum_single, sub_apply, smul_apply, smul_eq_mul,
      axialTT_comm a (ψ i) x u v]
    rw [PseudoInnerProductSpace.real_innerSL_apply, PseudoInnerProductSpace.real_innerSL_apply,
      PseudoInnerProductSpace.inner_comm]
  have hS0 : deformedShear ha hψ q (Pi.single i 1) x₀ ≠ 0 := by
    intro h0
    have hothers (j : Fin k) (hj : j ≠ i) : axialTT a (ψ j) x₀ = 0 :=
      (hdisj i j x₀ (Ne.symm hj)).resolve_left hx₀
    set c := metricTrace (axialTT a (ψ i) x₀) / 3 with hc
    have h1 : axialTT a (ψ i) x₀ = c • (deformedMetric ha hψ q).metric x₀ := by
      ext v w
      have h2 := DFunLike.congr_fun (DFunLike.congr_fun h0 v) w
      simp only [deformedShear, axialSum_single, sub_apply, smul_apply, zero_apply,
        smul_eq_mul] at h2 ⊢
      rw [sub_eq_zero] at h2
      exact h2
    rw [deformedMetric_metric ha hψ hq0, axialSum_eq_smul ψ q hothers] at h1
    have hc0 := eq_zero_of_axialTT_eq_smul ha ((hψ i).of_le (by simp)) h1
    refine hx₀ ?_
    rw [h1, hc0]
    ext v w
    simp only [smul_apply, zero_apply, smul_eq_mul, zero_mul]
  have hlaw : ∀ x (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) b,
      metricNormSq (deformedShear ha hψ q (Pi.single i 1) x) *
        Manifold.volumeDensity (n := 3) (𝓡 3) (deformedMetric ha hψ q).metric x (⇑L ∘ b) =
      |L.det| • (metricNormSq (deformedShear ha hψ q (Pi.single i 1) x) *
        Manifold.volumeDensity (n := 3) (𝓡 3) (deformedMetric ha hψ q).metric x b) :=
    fun x L b ↦ by rw [Manifold.volumeDensity_comp, smul_eq_mul, smul_eq_mul, mul_left_comm]
  have hg0 : ∀ x : S³, ContMDiffAt (𝓡 3) ((𝓡 3).prod
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) 0
      (fun y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
        (E := fun y : S³ ↦ TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y →L[ℝ] ℝ) y
        ((deformedMetric ha hψ q).metric y)) x :=
    fun x ↦ (contMDiff_innerSL (𝓡 3) 0 _ (TangentSpace (𝓡 3) : S³ → Type _)).contMDiffAt
  have hi := Manifold.densityIntegrable_mul_volumeDensity (𝓡 3) (n := 3) isCompact_univ
    (by simp) (fun _ _ ↦ hNc.continuousAt) fun x _ ↦ hg0 x
  have hne0 : (fun b ↦ metricNormSq (deformedShear ha hψ q (Pi.single i 1) x₀) *
      Manifold.volumeDensity (n := 3) (𝓡 3) (deformedMetric ha hψ q).metric x₀ b) ≠ 0 := by
    intro h0
    have e := finBasisOfFinrankEq ℝ (EuclideanSpace ℝ (Fin 3))
      (Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3)
    have h1 := congrFun h0 e
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact (metricNormSq_pos (hpos x₀) (hsymm x₀) hS0).ne' h2
    · exact (Manifold.volumeDensity_ne_zero_iff (𝓡 3) _ x₀ _).2
        ⟨e.linearIndependent, (deformedMetric ha hψ q).nondegenerate x₀⟩ h2
  exact Manifold.densityIntegral_pos (𝓡 3) hlaw hi
    (fun x b ↦ mul_nonneg (metricNormSq_nonneg (hpos x) (hsymm x))
      (Manifold.volumeDensity_nonneg (𝓡 3) _ x b)) hne0
    (Manifold.continuousWithinAt_chartDensity_mul_volumeDensity (𝓡 3) hNc.continuousAt (hg0 x₀))

/-- **II.prop:hidden, step 3: the metric tangent is not a spatial diffeomorphism**: a nonzero
deformation `U` is no Lie derivative `𝓛_ξ γ̄` along a `C¹` field `ξ` of `S³`. It is
transverse-traceless (`isTransverseTraceless_axialTT`), and on the closed Riemannian `S³` a
divergence-free Lie derivative of the metric vanishes
(`IsLeviCivitaConnection.eq_zero_of_eq_lieDerivativeMetric`: the manuscript's
`‖U‖² = 2 ∫ U^{ij} ∇̄_i ξ_j = -2 ∫ (∇̄_i U^{ij}) ξ_j = 0`). -/
theorem not_exists_lieDerivativeMetric_eq_axialTT {ψ₁ : ℝ → ℝ} (hψ₁ : ContDiff ℝ ∞ ψ₁)
    (hne : ∃ x, axialTT a ψ₁ x ≠ 0) :
    letI := (roundMetric ha).toPseudoInnerProductSpace
    ¬∃ ξ : Π x : S³, TangentSpace (𝓡 3) x, ContMDiff (𝓡 3) (𝓡 3).tangent 1 (T% ξ) ∧
      ∀ x, axialTT a ψ₁ x = lieDerivativeMetric (𝓡 3) ξ x := by
  let _ := (roundMetric ha).toPseudoInnerProductSpace
  rintro ⟨ξ, hξ, hU⟩
  have hcov := CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (𝓡 3) (M := S³)
  have hTT := isTransverseTraceless_axialTT ha (hψ₁.of_le (by simp)) hcov
  have h0 := hcov.eq_zero_of_eq_lieDerivativeMetric (fun x v hv ↦ roundMetric_pos ha x hv)
    ((contMDiff_axialTT a hψ₁).of_le (by simp)) hTT.divergenceBilin_eq_zero hξ hU
  obtain ⟨x, hx⟩ := hne
  exact hx (congrFun h0 x)

/-! ### Locality: the blocks are independent -/

/-- Two deformed metrics agree at a point where only the `i`-th deformation can be nonzero and the
`i`-th parameters agree. -/
theorem deformedMetric_metric_eq_of_apply_eq {q q' : Fin k → ℝ} (hq : IsDeformationPos ha ψ q)
    (hq' : IsDeformationPos ha ψ q') {i : Fin k} (hqi : q i = q' i) {x : S³}
    (hx : ∀ j, j ≠ i → axialTT a (ψ j) x = 0) :
    (deformedMetric ha hψ q).metric x = (deformedMetric ha hψ q').metric x := by
  rw [deformedMetric_metric ha hψ hq, deformedMetric_metric ha hψ hq', axialSum_eq_smul ψ q hx,
    axialSum_eq_smul ψ q' hx, hqi]

/-- **Locality of the potential**: with seeds of disjoint supports, `Θᵢ(q, p)` depends on
`(qᵢ, pᵢ)` only on the domain of the family. Its integrand vanishes off `supp Uᵢ`, and on it
`γ(q) = γ̄ + qᵢ Uᵢ` (`deformedMetric_metric_eq_of_apply_eq`) and the integrand is
`-(2K₀/3) tr_γ Uᵢ + pᵢ |Sᵢ|²_γ` (`metricInner_sub_metricTrace_smul_deformed`), read at `x` in
`γ(q)` alone. -/
theorem admPotential_deformed_congr (G H₀ : ℝ) {q q' : Fin k → ℝ} (hq : IsDeformationPos ha ψ q)
    (hq' : IsDeformationPos ha ψ q')
    (hdisj : ∀ i j (x : S³), i ≠ j → axialTT a (ψ i) x = 0 ∨ axialTT a (ψ j) x = 0)
    (p p' : Fin k → ℝ) {i : Fin k} (hqi : q i = q' i) (hpi : p i = p' i) :
    admPotential (deformedMetric ha hψ q) G
        (fun x ↦ (-H₀) • (deformedMetric ha hψ q).metric x + deformedShear ha hψ q p x)
        (axialTT a (ψ i)) =
      admPotential (deformedMetric ha hψ q') G
        (fun x ↦ (-H₀) • (deformedMetric ha hψ q').metric x + deformedShear ha hψ q' p' x)
        (axialTT a (ψ i)) := by
  simp only [admPotential]
  congr 2
  funext x b
  by_cases hU : axialTT a (ψ i) x = 0
  · rw [hU]
    simp only [metricInner, ContinuousLinearMap.comp_zero, ContinuousLinearMap.toLinearMap_zero,
      map_zero, zero_mul]
  have hx (j : Fin k) (hj : j ≠ i) : axialTT a (ψ j) x = 0 :=
    (hdisj i j x (Ne.symm hj)).resolve_left hU
  have hmet := deformedMetric_metric_eq_of_apply_eq ha hψ hq hq' hqi hx
  have hinst : (deformedMetric ha hψ q).toPseudoInnerProductSpace x =
      (deformedMetric ha hψ q').toPseudoInnerProductSpace x := by
    simp only [ContMDiffPseudoRiemannianMetric.toPseudoInnerProductSpace, hmet]
  have e := metricInner_sub_metricTrace_smul_deformed ha hψ H₀ q p i x fun j hj ↦ Or.inr (hx j hj)
  have e' := metricInner_sub_metricTrace_smul_deformed ha hψ H₀ q' p' i x
    fun j hj ↦ Or.inr (hx j hj)
  rw [e, e', hpi]
  simp only [deformedShear, Manifold.volumeDensity, hmet]
  rw [hinst]

/-- **The `dqⱼ ∧ dqᵢ` components of `dΘ_g` vanish** (`i ≠ j`): with seeds of disjoint supports,
`∂_{qⱼ} Θᵢ = 0` on the domain of the family, since `Θᵢ` depends on `(qᵢ, pᵢ)` only
(`admPotential_deformed_congr`); so `∂_{qⱼ} Θᵢ - ∂_{qᵢ} Θⱼ = 0` and the pullback of the ADM
two-form is the sum of the independent blocks `C_i(q) dpᵢ ∧ dqᵢ`. -/
theorem hasDerivAt_admPotential_deformed_of_ne (G H₀ : ℝ) {q : Fin k → ℝ}
    (hq : ∀ᶠ q' in 𝓝 q, IsDeformationPos ha ψ q')
    (hdisj : ∀ i j (x : S³), i ≠ j → axialTT a (ψ i) x = 0 ∨ axialTT a (ψ j) x = 0)
    (p : Fin k → ℝ) {i j : Fin k} (hij : i ≠ j) :
    HasDerivAt (fun t : ℝ ↦ admPotential (deformedMetric ha hψ (q + t • Pi.single j 1)) G
        (fun x ↦ (-H₀) • (deformedMetric ha hψ (q + t • Pi.single j 1)).metric x +
          deformedShear ha hψ (q + t • Pi.single j 1) p x) (axialTT a (ψ i))) 0 0 := by
  refine (hasDerivAt_const (0 : ℝ) (admPotential (deformedMetric ha hψ q) G
    (fun x ↦ (-H₀) • (deformedMetric ha hψ q).metric x + deformedShear ha hψ q p x)
    (axialTT a (ψ i)))).congr_of_eventuallyEq ?_
  filter_upwards [eventually_isDeformationPos_add_smul_single ha hq j] with t ht
  exact admPotential_deformed_congr ha hψ G H₀ ht hq.self_of_nhds hdisj p p
    (by simp [hij]) rfl

/-! ### II.prop:hidden, step 3 -/

/-- **II.prop:hidden, step 3**: for smooth seeds whose deformations are nonzero with disjoint
supports, near `(q, p) = 0` the gravitational ADM two-form pulled back to the parameters is
`dΘ_g = Σᵢ C_i(q) dpᵢ ∧ dqᵢ` (its `dpⱼ ∧ dqᵢ` component is `δᵢⱼ C_i(q)`,
`hasDerivAt_admPotential_deformed`, the `dp` coefficients of `Θ_g` being `0`; its `dqⱼ ∧ dqᵢ`
components vanish, `hasDerivAt_admPotential_deformed_of_ne`), with every
`C_i(q) = (16πG)⁻¹ ∫ |Sᵢ(q)|²_γ dvol_γ > 0` for `G > 0`; and no deformation is a Lie derivative
`𝓛_ξ γ̄` along a `C¹` field. So the pullback is nonzero and the deformation is no coordinate
artefact. -/
theorem eventually_hasDerivAt_admPotential_deformed {G : ℝ} (hG : 0 < G) (H₀ : ℝ)
    (hne : ∀ i, ∃ x, axialTT a (ψ i) x ≠ 0)
    (hdisj : ∀ i j (x : S³), i ≠ j → axialTT a (ψ i) x = 0 ∨ axialTT a (ψ j) x = 0) :
    (∀ᶠ qp : (Fin k → ℝ) × (Fin k → ℝ) in 𝓝 0, ∀ i j,
      HasDerivAt (fun t : ℝ ↦ admPotential (deformedMetric ha hψ qp.1) G
          (fun x ↦ (-H₀) • (deformedMetric ha hψ qp.1).metric x +
            deformedShear ha hψ qp.1 (qp.2 + t • Pi.single j 1) x) (axialTT a (ψ i)))
        (if i = j then (16 * π * G)⁻¹ * Manifold.densityIntegral (𝓡 3) (fun x b ↦
            (letI := (deformedMetric ha hψ qp.1).toPseudoInnerProductSpace;
              metricNormSq (deformedShear ha hψ qp.1 (Pi.single i 1) x)) *
            Manifold.volumeDensity (n := 3) (𝓡 3) (deformedMetric ha hψ qp.1).metric x b)
          else 0) 0 ∧
      (i ≠ j → HasDerivAt (fun t : ℝ ↦
        admPotential (deformedMetric ha hψ (qp.1 + t • Pi.single j 1)) G
          (fun x ↦ (-H₀) • (deformedMetric ha hψ (qp.1 + t • Pi.single j 1)).metric x +
            deformedShear ha hψ (qp.1 + t • Pi.single j 1) qp.2 x) (axialTT a (ψ i))) 0 0) ∧
      0 < (16 * π * G)⁻¹ * Manifold.densityIntegral (𝓡 3) (fun x b ↦
        (letI := (deformedMetric ha hψ qp.1).toPseudoInnerProductSpace;
          metricNormSq (deformedShear ha hψ qp.1 (Pi.single i 1) x)) *
        Manifold.volumeDensity (n := 3) (𝓡 3) (deformedMetric ha hψ qp.1).metric x b)) ∧
    (letI := (roundMetric ha).toPseudoInnerProductSpace
      ∀ i, ¬∃ ξ : Π x : S³, TangentSpace (𝓡 3) x, ContMDiff (𝓡 3) (𝓡 3).tangent 1 (T% ξ) ∧
        ∀ x, axialTT a (ψ i) x = lieDerivativeMetric (𝓡 3) ξ x) := by
  have hq : ∀ᶠ q in 𝓝 (0 : Fin k → ℝ), ∀ᶠ q' in 𝓝 q, IsDeformationPos ha ψ q' :=
    (eventually_isDeformationPos ha fun i ↦ (hψ i).of_le (by simp)).eventually_nhds
  refine ⟨?_, fun i ↦ not_exists_lieDerivativeMetric_eq_axialTT ha (hψ i) (hne i)⟩
  filter_upwards [continuousAt_fst.eventually hq] with qp hqp i j
  exact ⟨hasDerivAt_admPotential_deformed ha hψ G H₀ hqp hdisj qp.2 i j,
    fun hij ↦ hasDerivAt_admPotential_deformed_of_ne ha hψ G H₀ hqp hdisj qp.2 hij,
    mul_pos (inv_pos.2 (by positivity))
      (densityIntegral_metricNormSq_deformedShear_pos ha hψ hqp hdisj (hne i))⟩

/-- **II.prop:hidden, steps 1 to 3**: the statement of `exists_deformedData_annulus` (for `G > 0`)
together with step 3 for the same seeds: near `(q, p) = 0` the gravitational ADM two-form pulled
back to the parameters is `dΘ_g = Σᵢ C_i(q) dpᵢ ∧ dqᵢ` (`dpⱼ ∧ dqᵢ` components `δᵢⱼ C_i(q)`,
`dqⱼ ∧ dqᵢ` components `0`) with every `C_i(q) > 0`, so it has nonzero pullback, and no
deformation is a Lie derivative `𝓛_ξ γ̄` along a `C¹` field
(`eventually_hasDerivAt_admPotential_deformed`). For `k = 1` this is the two-parameter family of the
proposition, `dΘ_g = C(q) dp ∧ dq`. -/
theorem exists_deformedData_annulus_admPotential {a : ℝ} (ha : 0 < a) {χ₀ χ₁ : ℝ} (h₀ : 0 ≤ χ₀)
    (h₀₁ : χ₀ < χ₁) (h₁ : χ₁ ≤ π) {Λ G H₀ ρ₀ : ℝ} (hG : 0 < G) (hρ₀ : 0 < ρ₀)
    (hH₀ : H₀ ^ 2 = Λ / 3 - (a ^ 2)⁻¹ + 8 * π * G * ρ₀ / 3) (k : ℕ) :
    ∃ ψ : Fin k → ℝ → ℝ, ∃ hψ : ∀ i, ContDiff ℝ ∞ (ψ i),
      (∀ i, ∃ p : S³, axialTT a (ψ i) p ≠ 0) ∧
      (letI := (roundMetric ha.ne').toPseudoInnerProductSpace
        ∀ i, (CovariantDerivative.leviCivitaConnection (𝓡 3) S³).IsTransverseTraceless
          (axialTT a (ψ i))) ∧
      (∀ i j (p : S³), i ≠ j → axialTT a (ψ i) p = 0 ∨ axialTT a (ψ j) p = 0) ∧
      (∀ᶠ qp : (Fin k → ℝ) × (Fin k → ℝ) in 𝓝 0,
        letI := (deformedMetric ha.ne' hψ qp.1).toPseudoInnerProductSpace
        (∀ x, (deformedMetric ha.ne' hψ qp.1).metric x =
          (roundMetric ha.ne').metric x + axialSum a ψ qp.1 x) ∧
        (CovariantDerivative.leviCivitaConnection (𝓡 3) S³).SatisfiesConstraints
          (fun x ↦ ((-H₀) • PseudoInnerProductSpace.innerSL :
            TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x →L[ℝ] ℝ) +
              deformedShear ha.ne' hψ qp.1 qp.2 x)
          Λ (8 * π * G) (deformedDensity ha.ne' hψ Λ G H₀ qp.1 qp.2)
          (deformedCurrent ha.ne' hψ G qp.1 qp.2) ∧
        ∀ x : S³, 0 < deformedDensity ha.ne' hψ Λ G H₀ qp.1 qp.2 x ∧
          inner ℝ (PseudoInnerProductSpace.sharpL (TangentSpace (𝓡 3) x)
              (deformedCurrent ha.ne' hψ G qp.1 qp.2 x))
            (PseudoInnerProductSpace.sharpL (TangentSpace (𝓡 3) x)
              (deformedCurrent ha.ne' hψ G qp.1 qp.2 x)) <
            deformedDensity ha.ne' hψ Λ G H₀ qp.1 qp.2 x ^ 2) ∧
      (∀ (q p : Fin k → ℝ) (x : S³),
        ¬(χ₀ < Real.arccos ((x : ℝ⁴) 0) ∧ Real.arccos ((x : ℝ⁴) 0) < χ₁) →
        (deformedMetric ha.ne' hψ q).metric x = (roundMetric ha.ne').metric x ∧
          deformedShear ha.ne' hψ q p x = 0 ∧ deformedDensity ha.ne' hψ Λ G H₀ q p x = ρ₀ ∧
          deformedCurrent ha.ne' hψ G q p x = 0) ∧
      (∀ᶠ qp : (Fin k → ℝ) × (Fin k → ℝ) in 𝓝 0, ∀ i j,
        HasDerivAt (fun t : ℝ ↦ admPotential (deformedMetric ha.ne' hψ qp.1) G
            (fun x ↦ (-H₀) • (deformedMetric ha.ne' hψ qp.1).metric x +
              deformedShear ha.ne' hψ qp.1 (qp.2 + t • Pi.single j 1) x) (axialTT a (ψ i)))
          (if i = j then (16 * π * G)⁻¹ * Manifold.densityIntegral (𝓡 3) (fun x b ↦
              (letI := (deformedMetric ha.ne' hψ qp.1).toPseudoInnerProductSpace;
                metricNormSq (deformedShear ha.ne' hψ qp.1 (Pi.single i 1) x)) *
              Manifold.volumeDensity (n := 3) (𝓡 3) (deformedMetric ha.ne' hψ qp.1).metric x b)
            else 0) 0 ∧
        (i ≠ j → HasDerivAt (fun t : ℝ ↦
          admPotential (deformedMetric ha.ne' hψ (qp.1 + t • Pi.single j 1)) G
            (fun x ↦ (-H₀) • (deformedMetric ha.ne' hψ (qp.1 + t • Pi.single j 1)).metric x +
              deformedShear ha.ne' hψ (qp.1 + t • Pi.single j 1) qp.2 x) (axialTT a (ψ i))) 0 0) ∧
        0 < (16 * π * G)⁻¹ * Manifold.densityIntegral (𝓡 3) (fun x b ↦
          (letI := (deformedMetric ha.ne' hψ qp.1).toPseudoInnerProductSpace;
            metricNormSq (deformedShear ha.ne' hψ qp.1 (Pi.single i 1) x)) *
          Manifold.volumeDensity (n := 3) (𝓡 3) (deformedMetric ha.ne' hψ qp.1).metric x b)) ∧
      (letI := (roundMetric ha.ne').toPseudoInnerProductSpace
        ∀ i, ¬∃ ξ : Π x : S³, TangentSpace (𝓡 3) x, ContMDiff (𝓡 3) (𝓡 3).tangent 1 (T% ξ) ∧
          ∀ x, axialTT a (ψ i) x = lieDerivativeMetric (𝓡 3) ξ x) := by
  obtain ⟨ψ, hψ, hne, hTT, hdisj, hdata, hoff⟩ :=
    exists_deformedData_annulus ha h₀ h₀₁ h₁ hG.ne' hρ₀ hH₀ k
  obtain ⟨h3, h4⟩ := eventually_hasDerivAt_admPotential_deformed ha.ne' hψ hG H₀ hne hdisj
  exact ⟨ψ, hψ, hne, hTT, hdisj, hdata, hoff, h3, h4⟩


/-! ### Differentiability along the parameters -/

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The parameter line `t ↦ q + t eᵢ` stays in the interior of the domain near `t = 0`. -/
theorem eventually_eventually_isDeformationPos_add_smul_single {q : Fin k → ℝ}
    (hq : ∀ᶠ q' in 𝓝 q, IsDeformationPos ha ψ q') (i : Fin k) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ᶠ q' in 𝓝 (q + t • Pi.single i 1), IsDeformationPos ha ψ q' :=
  (Continuous.tendsto' (by fun_prop) 0 q (by simp)).eventually hq.eventually_nhds

/-- **The deformed metrics in a chart**: near `(0, φ x₀)`, `γ(q + t eᵢ)` reads
`γ(q)_c + t (Uᵢ)_c` in the chart at `x₀` (`deformedMetric_metric_add_smul_single`). -/
theorem eventually_formInChart_deformedMetric_add_smul_single {q : Fin k → ℝ}
    (hq : ∀ᶠ q' in 𝓝 q, IsDeformationPos ha ψ q') (i : Fin k) (x₀ : S³) :
    ∀ᶠ y : ℝ × ℝ³ in 𝓝 (0, extChartAt (𝓡 3) x₀ x₀),
      formInChart x₀ (deformedMetric ha hψ (q + y.1 • Pi.single i 1)).metric y.2 =
        formInChart x₀ (deformedMetric ha hψ q).metric y.2 +
          y.1 • formInChart x₀ (axialTT a (ψ i)) y.2 := by
  filter_upwards [continuousAt_fst.eventually
    (eventually_isDeformationPos_add_smul_single ha hq i)] with y hy
  rw [funext (deformedMetric_metric_add_smul_single ha hψ hq.self_of_nhds i hy), formInChart_add,
    formInChart_smul (fun _ ↦ y.1)]

/-- The chart readout `γ(q)_c + t (Uᵢ)_c` of the deformed metrics is smooth in `(t, z)` and
invertible at `(0, φ x₀)`, where it is the metric of `γ(q)` in the chart. -/
theorem contDiffAt_formInChart_add_smul_axialTT (q : Fin k → ℝ) (i : Fin k) (x₀ : S³) :
    ContDiffAt ℝ ∞ (fun y : ℝ × ℝ³ ↦ formInChart x₀ (deformedMetric ha hψ q).metric y.2 +
      y.1 • formInChart x₀ (axialTT a (ψ i)) y.2) (0, extChartAt (𝓡 3) x₀ x₀) ∧
    (formInChart x₀ (deformedMetric ha hψ q).metric (extChartAt (𝓡 3) x₀ x₀) +
      (0 : ℝ) • formInChart x₀ (axialTT a (ψ i)) (extChartAt (𝓡 3) x₀ x₀)).IsInvertible := by
  have : IsManifold (𝓡 3) (∞ + 1) S³ := by
    rw [show (∞ : ℕ∞ω) + 1 = ∞ by simp]
    infer_instance
  have hz := (isOpen_extChartAt_target x₀).mem_nhds (mem_extChartAt_target (I := 𝓡 3) x₀)
  refine ⟨contDiffAt_add_smul_family
    ((contDiffOn_formInChart (deformedMetric ha hψ q).contMDiff.contMDiffOn).contDiffAt hz)
    ((contDiffOn_formInChart (contMDiff_axialTT a (hψ i)).contMDiffOn).contDiffAt hz), ?_⟩
  let _ := (deformedMetric ha hψ q).toPseudoInnerProductSpace
  have h : (formInChart x₀ (deformedMetric ha hψ q).metric (extChartAt (𝓡 3) x₀ x₀)).IsInvertible :=
    isInvertible_metricInChart (I := 𝓡 3) (mem_extChartAt_target x₀)
  have h0 : formInChart x₀ (deformedMetric ha hψ q).metric (extChartAt (𝓡 3) x₀ x₀) +
      (0 : ℝ) • formInChart x₀ (axialTT a (ψ i)) (extChartAt (𝓡 3) x₀ x₀) =
      formInChart x₀ (deformedMetric ha hψ q).metric (extChartAt (𝓡 3) x₀ x₀) := by
    ext v w
    simp only [add_apply, smul_apply, zero_smul, add_zero]
  rw [h0]
  exact h

/-- **Weighted volumes along a parameter line are differentiable**: for weights `f t` continuous
for `t` near `0` whose readouts in every chart are `C¹` in `(t, z)`,
`t ↦ ∫ f t dvol_{γ(q + t eᵢ)}` is differentiable at `0`
(`PseudoRiemannian.densityIntegrable_and_hasDerivAt_densityIntegral_of_contDiffAt_chartDensity`,
with the readout `F √|det (γ(q)_c + t (Uᵢ)_c)|` of
`contDiffAt_chartDensity_mul_volumeDensity_family`). -/
theorem differentiableAt_densityIntegral_mul_volumeDensity_deformed {q : Fin k → ℝ}
    (hq : ∀ᶠ q' in 𝓝 q, IsDeformationPos ha ψ q') (i : Fin k) (f : ℝ → S³ → ℝ)
    (hf : ∀ᶠ t in 𝓝 (0 : ℝ), Continuous (f t))
    (hF : ∀ x₀ : S³, ∃ F : ℝ × ℝ³ → ℝ, ContDiffAt ℝ 1 F (0, extChartAt (𝓡 3) x₀ x₀) ∧
      ∀ᶠ y in 𝓝 (0, extChartAt (𝓡 3) x₀ x₀), f y.1 ((extChartAt (𝓡 3) x₀).symm y.2) = F y) :
    DifferentiableAt ℝ (fun t : ℝ ↦ Manifold.densityIntegral (𝓡 3) fun x b ↦
      f t x * Manifold.volumeDensity (n := 3) (𝓡 3)
        (deformedMetric ha hψ (q + t • Pi.single i 1)).metric x b) 0 := by
  let _ := (deformedMetric ha hψ q).toPseudoInnerProductSpace
  have hmet (q' : Fin k → ℝ) (x : S³) : ContMDiffAt (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ))
      0 (fun y ↦ TotalSpace.mk' (ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ)
        (E := fun y : S³ ↦ TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y →L[ℝ] ℝ) y
        ((deformedMetric ha hψ q').metric y)) x :=
    ((deformedMetric ha hψ q').contMDiff.of_le (by simp)).contMDiffAt
  -- The family of metrics is abstracted, so that unification never unfolds `deformedMetric`.
  obtain ⟨γt, hγt⟩ : ∃ γt : ℝ → Π x : S³, TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x →L[ℝ] ℝ,
      ∀ t, γt t = (deformedMetric ha hψ (q + t • Pi.single i 1)).metric := ⟨_, fun _ ↦ rfl⟩
  have hgG (x₀ : S³) : ∀ᶠ y : ℝ × ℝ³ in 𝓝 ((0 : ℝ), extChartAt (𝓡 3) x₀ x₀),
      formInChart x₀ (γt y.1) y.2 = formInChart x₀ (deformedMetric ha hψ q).metric y.2 +
        y.1 • formInChart x₀ (axialTT a (ψ i)) y.2 := by
    simp only [hγt]
    exact eventually_formInChart_deformedMetric_add_smul_single ha hψ hq i x₀
  have hmet' (t : ℝ) (x : S³) : ContMDiffAt (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ))
      0 (fun y ↦ TotalSpace.mk' (ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ)
        (E := fun y : S³ ↦ TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y →L[ℝ] ℝ) y
        (γt t y)) x := by
    rw [hγt]
    exact hmet _ x
  simp only [← hγt]
  exact (densityIntegrable_and_hasDerivAt_densityIntegral_of_contDiffAt_chartDensity
    (I := 𝓡 3) (n := 3) (K := univ)
    (ρ := fun t x b ↦ f t x * Manifold.volumeDensity (n := 3) (𝓡 3) (γt t) x b)
    (hρ := fun t x L b ↦ by
      rw [Manifold.volumeDensity_comp, smul_eq_mul, smul_eq_mul, mul_left_comm])
    (hK := isCompact_univ) (hoff := fun _ x hx ↦ (hx (mem_univ x)).elim)
    (hi := Manifold.densityIntegrable_mul_volumeDensity (𝓡 3) isCompact_univ (by simp)
      (fun _ _ ↦ hf.self_of_nhds.continuousAt) fun x _ ↦ hmet' _ x)
    (hc := hf.mono fun t ht x _ ↦ Manifold.continuousWithinAt_chartDensity_mul_volumeDensity
      (𝓡 3) ht.continuousAt (hmet' _ x))
    (hC := fun x₀ _ ↦ by
      obtain ⟨F, hF1, hFe⟩ := hF x₀
      obtain ⟨hG, hinv⟩ := contDiffAt_formInChart_add_smul_axialTT ha hψ q i x₀
      have h1 : (1 : ℕ∞ω) ≤ ∞ := by simp
      exact contDiffAt_chartDensity_mul_volumeDensity_family (I := 𝓡 3) (n := 3) (P := ℝ) γt f
        (m := 1) (G := fun y : ℝ × ℝ³ ↦ formInChart x₀ (deformedMetric ha hψ q).metric y.2 +
          y.1 • formInChart x₀ (axialTT a (ψ i)) y.2) (p₀ := 0) (x₀ := x₀) (hG.of_le h1) hinv
        hF1 ((hgG x₀).mono fun y hy ↦ by rw [hy]) hFe)).2.differentiableAt

/-- **The volume term is differentiable along each parameter**:
`t ↦ ∫ ½ tr_{γ(q + t eᵢ)} Uᵢ dvol_{γ(q + t eᵢ)}` is differentiable at `0` for `q` in the domain of
the family. In the chart its integrand reads `½ tr ((G + t H)⁻¹ H) √|det (G + t H)|`
(`metricTrace_eq_trace_inChart`), smooth in `(t, z)` (`contDiffAt_trace_inverse_comp_family`). -/
theorem differentiableAt_densityIntegral_metricTrace_deformed {q : Fin k → ℝ}
    (hq : ∀ᶠ q' in 𝓝 q, IsDeformationPos ha ψ q') (i : Fin k) :
    DifferentiableAt ℝ (fun t : ℝ ↦ Manifold.densityIntegral (𝓡 3) fun x b ↦ 2⁻¹ *
      (letI := (deformedMetric ha hψ (q + t • Pi.single i 1)).toPseudoInnerProductSpace;
        metricTrace (axialTT a (ψ i) x)) *
      Manifold.volumeDensity (n := 3) (𝓡 3)
        (deformedMetric ha hψ (q + t • Pi.single i 1)).metric x b) 0 := by
  refine differentiableAt_densityIntegral_mul_volumeDensity_deformed ha hψ hq i
    (fun t x ↦ 2⁻¹ *
      (letI := (deformedMetric ha hψ (q + t • Pi.single i 1)).toPseudoInnerProductSpace;
        metricTrace (axialTT a (ψ i) x))) ?_ fun x₀ ↦ ?_
  · filter_upwards [eventually_eventually_isDeformationPos_add_smul_single ha hq i] with t ht
    exact continuous_const.mul (continuous_metricTrace_and_metricNormSq_deformed ha hψ ht i).1
  obtain ⟨hG, hinv⟩ := contDiffAt_formInChart_add_smul_axialTT ha hψ q i x₀
  have hz := (isOpen_extChartAt_target x₀).mem_nhds (mem_extChartAt_target (I := 𝓡 3) x₀)
  have : IsManifold (𝓡 3) (∞ + 1) S³ := by
    rw [show (∞ : ℕ∞ω) + 1 = ∞ by simp]
    infer_instance
  have hA : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ³ ↦ formInChart x₀ (axialTT a (ψ i)) y.2)
      (0, extChartAt (𝓡 3) x₀ x₀) :=
    ((contDiffOn_formInChart (contMDiff_axialTT a (hψ i)).contMDiffOn).contDiffAt hz).comp
      (f := Prod.snd) (0, extChartAt (𝓡 3) x₀ x₀) contDiffAt_snd
  refine ⟨_, ((contDiffAt_const (c := (2⁻¹ : ℝ))).mul
    (contDiffAt_trace_inverse_comp_family hG hA hinv).1).of_le (by simp), ?_⟩
  filter_upwards [continuousAt_snd.preimage_mem_nhds hz,
    eventually_formInChart_deformedMetric_add_smul_single ha hψ hq i x₀] with y hy hyG
  let _ := (deformedMetric ha hψ (q + y.1 • Pi.single i 1)).toPseudoInnerProductSpace
  have hx : (extChartAt (𝓡 3) x₀).symm y.2 ∈ (chartAt ℝ³ x₀).source := by
    simpa using (extChartAt (𝓡 3) x₀).map_target hy
  have htr := metricTrace_eq_trace_inChart (h := axialTT a (ψ i)) hx
  rw [(extChartAt (𝓡 3) x₀).right_inv hy] at htr
  have e1 : metricInChart (𝓡 3) x₀ y.2 = formInChart x₀ (deformedMetric ha hψ q).metric y.2 +
      y.1 • formInChart x₀ (axialTT a (ψ i)) y.2 := hyG
  try dsimp only
  rw [htr, e1]

/-- **The shear term is differentiable along each parameter**:
`t ↦ ∫ |Sᵢ(q + t eᵢ)|²_{γ(q + t eᵢ)} dvol_{γ(q + t eᵢ)}` is differentiable at `0` for `q` in the
domain of the family. In the chart `Sᵢ = TF Uᵢ` reads `H - (tr ((G + t H)⁻¹ H) / 3) (G + t H)`
and its square `tr ((G + t H)⁻¹ Sᵢ (G + t H)⁻¹ Sᵢ)` (`metricNormSq_eq_trace_inChart`). -/
theorem differentiableAt_densityIntegral_metricNormSq_deformedShear {q : Fin k → ℝ}
    (hq : ∀ᶠ q' in 𝓝 q, IsDeformationPos ha ψ q') (i : Fin k) :
    DifferentiableAt ℝ (fun t : ℝ ↦ Manifold.densityIntegral (𝓡 3) fun x b ↦
      (letI := (deformedMetric ha hψ (q + t • Pi.single i 1)).toPseudoInnerProductSpace;
        metricNormSq (deformedShear ha hψ (q + t • Pi.single i 1) (Pi.single i 1) x)) *
      Manifold.volumeDensity (n := 3) (𝓡 3)
        (deformedMetric ha hψ (q + t • Pi.single i 1)).metric x b) 0 := by
  refine differentiableAt_densityIntegral_mul_volumeDensity_deformed ha hψ hq i
    (fun t x ↦
      (letI := (deformedMetric ha hψ (q + t • Pi.single i 1)).toPseudoInnerProductSpace;
        metricNormSq (deformedShear ha hψ (q + t • Pi.single i 1) (Pi.single i 1) x))) ?_
    fun x₀ ↦ ?_
  · filter_upwards [eventually_eventually_isDeformationPos_add_smul_single ha hq i] with t ht
    exact (continuous_metricTrace_and_metricNormSq_deformed ha hψ ht i).2
  obtain ⟨hG, hinv⟩ := contDiffAt_formInChart_add_smul_axialTT ha hψ q i x₀
  have hz := (isOpen_extChartAt_target x₀).mem_nhds (mem_extChartAt_target (I := 𝓡 3) x₀)
  have : IsManifold (𝓡 3) (∞ + 1) S³ := by
    rw [show (∞ : ℕ∞ω) + 1 = ∞ by simp]
    infer_instance
  have hA : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ³ ↦ formInChart x₀ (axialTT a (ψ i)) y.2)
      (0, extChartAt (𝓡 3) x₀ x₀) :=
    ((contDiffOn_formInChart (contMDiff_axialTT a (hψ i)).contMDiffOn).contDiffAt hz).comp
      (f := Prod.snd) (0, extChartAt (𝓡 3) x₀ x₀) contDiffAt_snd
  have hS := contDiffAt_sub_trace_smul_family hG hA hinv 3
  refine ⟨_, ((contDiffAt_trace_inverse_comp_family hG hS hinv).2).of_le (by simp), ?_⟩
  filter_upwards [continuousAt_snd.preimage_mem_nhds hz,
    eventually_formInChart_deformedMetric_add_smul_single ha hψ hq i x₀] with y hy hyG
  let _ := (deformedMetric ha hψ (q + y.1 • Pi.single i 1)).toPseudoInnerProductSpace
  have hx : (extChartAt (𝓡 3) x₀).symm y.2 ∈ (chartAt ℝ³ x₀).source := by
    simpa using (extChartAt (𝓡 3) x₀).map_target hy
  have htr := metricTrace_eq_trace_inChart (h := axialTT a (ψ i)) hx
  have hn := metricNormSq_eq_trace_inChart
    (h := deformedShear ha hψ (q + y.1 • Pi.single i 1) (Pi.single i 1)) hx
  rw [(extChartAt (𝓡 3) x₀).right_inv hy] at htr hn
  have e1 : metricInChart (𝓡 3) x₀ y.2 = formInChart x₀ (deformedMetric ha hψ q).metric y.2 +
      y.1 • formInChart x₀ (axialTT a (ψ i)) y.2 := hyG
  have hSfun : deformedShear ha hψ (q + y.1 • Pi.single i 1) (Pi.single i 1) = fun x ↦
      letI := (deformedMetric ha hψ (q + y.1 • Pi.single i 1)).toPseudoInnerProductSpace
      axialTT a (ψ i) x - ((metricTrace (axialTT a (ψ i) x) / 3) •
        PseudoInnerProductSpace.innerSL :
          TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x →L[ℝ] ℝ) :=
    funext fun x ↦ by simp only [deformedShear, axialSum_single]
  have hSc : formInChart x₀ (deformedShear ha hψ (q + y.1 • Pi.single i 1) (Pi.single i 1)) y.2 =
      formInChart x₀ (axialTT a (ψ i)) y.2 - (LinearMap.trace ℝ ℝ³
        (((metricInChart (𝓡 3) x₀ y.2).inverse).comp
          (formInChart x₀ (axialTT a (ψ i)) y.2)).toLinearMap / 3) •
        metricInChart (𝓡 3) x₀ y.2 := by
    rw [hSfun, formInChart_sub, formInChart_smul (fun x ↦ metricTrace (axialTT a (ψ i) x) / 3),
      ← metricInChart_eq_formInChart, htr]
  try dsimp only
  rw [hn, hSc, e1]

/-! ### Locality of the coefficients -/

/-- **Locality of the coefficients**: with seeds of disjoint supports, on the domain of the
family `∫ ½ tr_γ Uᵢ dvol_γ` and `∫ |Sᵢ|²_γ dvol_γ` at `γ = γ(q)` depend on `qᵢ` only: off
`supp Uᵢ` both integrands vanish, and on it `γ(q) = γ̄ + qᵢ Uᵢ`
(`deformedMetric_metric_eq_of_apply_eq`). -/
theorem densityIntegral_deformed_congr {q q' : Fin k → ℝ} (hq : IsDeformationPos ha ψ q)
    (hq' : IsDeformationPos ha ψ q')
    (hdisj : ∀ i j (x : S³), i ≠ j → axialTT a (ψ i) x = 0 ∨ axialTT a (ψ j) x = 0)
    {i : Fin k} (hqi : q i = q' i) :
    Manifold.densityIntegral (𝓡 3) (fun x b ↦ 2⁻¹ *
        (letI := (deformedMetric ha hψ q).toPseudoInnerProductSpace;
          metricTrace (axialTT a (ψ i) x)) *
        Manifold.volumeDensity (n := 3) (𝓡 3) (deformedMetric ha hψ q).metric x b) =
      Manifold.densityIntegral (𝓡 3) (fun x b ↦ 2⁻¹ *
        (letI := (deformedMetric ha hψ q').toPseudoInnerProductSpace;
          metricTrace (axialTT a (ψ i) x)) *
        Manifold.volumeDensity (n := 3) (𝓡 3) (deformedMetric ha hψ q').metric x b) ∧
    Manifold.densityIntegral (𝓡 3) (fun x b ↦
        (letI := (deformedMetric ha hψ q).toPseudoInnerProductSpace;
          metricNormSq (deformedShear ha hψ q (Pi.single i 1) x)) *
        Manifold.volumeDensity (n := 3) (𝓡 3) (deformedMetric ha hψ q).metric x b) =
      Manifold.densityIntegral (𝓡 3) (fun x b ↦
        (letI := (deformedMetric ha hψ q').toPseudoInnerProductSpace;
          metricNormSq (deformedShear ha hψ q' (Pi.single i 1) x)) *
        Manifold.volumeDensity (n := 3) (𝓡 3) (deformedMetric ha hψ q').metric x b) := by
  have hloc (x : S³) (hU : axialTT a (ψ i) x ≠ 0) :
      (deformedMetric ha hψ q).metric x = (deformedMetric ha hψ q').metric x ∧
        (deformedMetric ha hψ q).toPseudoInnerProductSpace x =
          (deformedMetric ha hψ q').toPseudoInnerProductSpace x := by
    have hx (j : Fin k) (hj : j ≠ i) : axialTT a (ψ j) x = 0 :=
      (hdisj i j x (Ne.symm hj)).resolve_left hU
    have hmet := deformedMetric_metric_eq_of_apply_eq ha hψ hq hq' hqi hx
    exact ⟨hmet, by simp only [ContMDiffPseudoRiemannianMetric.toPseudoInnerProductSpace, hmet]⟩
  have hS0 (q'' : Fin k → ℝ) (x : S³) (hU : axialTT a (ψ i) x = 0) :
      deformedShear ha hψ q'' (Pi.single i 1) x = 0 :=
    deformedShear_of_axialSum_eq_zero ha hψ q'' (by rw [axialSum_single, hU])
  constructor
  · congr 1
    funext x b
    by_cases hU : axialTT a (ψ i) x = 0
    · rw [hU]
      simp only [metricTrace, ContinuousLinearMap.comp_zero, ContinuousLinearMap.toLinearMap_zero,
        map_zero, mul_zero, zero_mul]
    · obtain ⟨hmet, hinst⟩ := hloc x hU
      simp only [Manifold.volumeDensity, hmet]
      rw [hinst]
  · congr 1
    funext x b
    by_cases hU : axialTT a (ψ i) x = 0
    · rw [hS0 q x hU, hS0 q' x hU]
      simp [metricNormSq, metricInner]
    · obtain ⟨hmet, hinst⟩ := hloc x hU
      simp only [deformedShear, Manifold.volumeDensity, hmet]
      rw [hinst]

/-! ### The pulled-back potential as a one-form, and its exterior derivative -/

@[expose] public section

/-- **The pulled-back ADM potential** on the parameters `(q, p)`: the one-form
`ω(q, p) = Σᵢ Θᵢ(q, p) dqᵢ` on `(Fin k → ℝ) × (Fin k → ℝ)`, `Θᵢ(q, p) = Θ_g(Uᵢ)` at the data
`(γ(q), K(q, p))`, `K = (K₀/3) γ(q) + S(q, p)`. It is the pullback of `Θ_g` along the family: the
tangent map sends `∂_{qᵢ}` to `Uᵢ` (`hasDerivAt_deformedMetric`) and `∂_{pᵢ}` to `0` (`γ(q)` does
not depend on `p`; `admPotential_zero`). -/
noncomputable def admPotentialForm (G H₀ : ℝ) (qp : (Fin k → ℝ) × (Fin k → ℝ)) :
    ((Fin k → ℝ) × (Fin k → ℝ)) [⋀^Fin 1]→L[ℝ] ℝ :=
  ∑ i, admPotential (deformedMetric ha hψ qp.1) G
      (fun x ↦ (-H₀) • (deformedMetric ha hψ qp.1).metric x + deformedShear ha hψ qp.1 qp.2 x)
      (axialTT a (ψ i)) •
    ContinuousAlternatingMap.ofSubsingleton ℝ ((Fin k → ℝ) × (Fin k → ℝ)) ℝ (0 : Fin 1)
      ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin k → ℝ) (Fin k → ℝ)))

end

/-- **The coefficients of the pulled-back potential are Fréchet differentiable** on the domain of
the family, with seeds of disjoint supports: `Θᵢ` has derivative `Dᵢ dqᵢ + C_i(q) dpᵢ` for some
`Dᵢ`. Indeed `Θᵢ(q, p) = -(K₀/12πG) Vᵢ(q) + pᵢ C_i(q)` (`admPotential_deformed_eq`) with
`Vᵢ = ∫ ½ tr_γ Uᵢ dvol_γ` and `C_i` functions of `qᵢ` alone (`densityIntegral_deformed_congr`),
differentiable along `qᵢ` (`differentiableAt_densityIntegral_metricTrace_deformed`,
`differentiableAt_densityIntegral_metricNormSq_deformedShear`), hence Fréchet differentiable
(`hasFDerivAt_of_eventually_eq_add_smul_single`). -/
theorem hasFDerivAt_admPotential_deformed (G H₀ : ℝ) {qp : (Fin k → ℝ) × (Fin k → ℝ)}
    (hq : ∀ᶠ q' in 𝓝 qp.1, IsDeformationPos ha ψ q')
    (hdisj : ∀ i j (x : S³), i ≠ j → axialTT a (ψ i) x = 0 ∨ axialTT a (ψ j) x = 0)
    (i : Fin k) :
    ∃ D : ℝ, HasFDerivAt (fun qp : (Fin k → ℝ) × (Fin k → ℝ) ↦
        admPotential (deformedMetric ha hψ qp.1) G
          (fun x ↦ (-H₀) • (deformedMetric ha hψ qp.1).metric x + deformedShear ha hψ qp.1 qp.2 x)
          (axialTT a (ψ i)))
      (D • (ContinuousLinearMap.proj i).comp
          (ContinuousLinearMap.fst ℝ (Fin k → ℝ) (Fin k → ℝ)) +
        ((16 * π * G)⁻¹ * Manifold.densityIntegral (𝓡 3) (fun x b ↦
          (letI := (deformedMetric ha hψ qp.1).toPseudoInnerProductSpace;
            metricNormSq (deformedShear ha hψ qp.1 (Pi.single i 1) x)) *
          Manifold.volumeDensity (n := 3) (𝓡 3) (deformedMetric ha hψ qp.1).metric x b)) •
        (ContinuousLinearMap.proj i).comp
          (ContinuousLinearMap.snd ℝ (Fin k → ℝ) (Fin k → ℝ))) qp := by
  have hline : ∀ᶠ y in 𝓝 qp.1, IsDeformationPos ha ψ y ∧
      IsDeformationPos ha ψ (qp.1 + (y i - qp.1 i) • Pi.single i 1) :=
    hq.and ((Continuous.tendsto'
      (f := fun y : Fin k → ℝ ↦ qp.1 + (y i - qp.1 i) • Pi.single i 1)
      (by fun_prop) qp.1 qp.1 (by simp)).eventually hq)
  have hcoord (y : Fin k → ℝ) :
      y i = (qp.1 + (y i - qp.1 i) • Pi.single i 1 : Fin k → ℝ) i := by simp
  obtain ⟨dT, hdT⟩ : ∃ d, HasDerivAt _ d (0 : ℝ) :=
    ⟨_, (differentiableAt_densityIntegral_metricTrace_deformed ha hψ hq i).hasDerivAt⟩
  obtain ⟨dN, hdN⟩ : ∃ d, HasDerivAt _ d (0 : ℝ) :=
    ⟨_, (differentiableAt_densityIntegral_metricNormSq_deformedShear ha hψ hq i).hasDerivAt⟩
  have hTd := hasFDerivAt_of_eventually_eq_add_smul_single (f := fun q : Fin k → ℝ ↦
      Manifold.densityIntegral (𝓡 3) (fun x b ↦ 2⁻¹ *
        (letI := (deformedMetric ha hψ q).toPseudoInnerProductSpace;
          metricTrace (axialTT a (ψ i) x)) *
        Manifold.volumeDensity (n := 3) (𝓡 3) (deformedMetric ha hψ q).metric x b))
    (hline.mono fun y hy ↦ (densityIntegral_deformed_congr ha hψ hy.1 hy.2 hdisj (hcoord y)).1)
    hdT
  have hNd := hasFDerivAt_of_eventually_eq_add_smul_single (f := fun q : Fin k → ℝ ↦
      Manifold.densityIntegral (𝓡 3) (fun x b ↦
        (letI := (deformedMetric ha hψ q).toPseudoInnerProductSpace;
          metricNormSq (deformedShear ha hψ q (Pi.single i 1) x)) *
        Manifold.volumeDensity (n := 3) (𝓡 3) (deformedMetric ha hψ q).metric x b))
    (hline.mono fun y hy ↦ (densityIntegral_deformed_congr ha hψ hy.1 hy.2 hdisj (hcoord y)).2)
    hdN
  have h1 := ((hTd.comp qp hasFDerivAt_fst).const_mul (-((-3 * H₀) / (12 * π * G)))).add
    (((hasFDerivAt_apply i qp.2).comp qp hasFDerivAt_snd).mul
      ((hNd.comp qp hasFDerivAt_fst).const_mul (16 * π * G)⁻¹))
  refine ⟨-((-3 * H₀) / (12 * π * G)) * dT + qp.2 i * ((16 * π * G)⁻¹ * dN),
    (h1.congr_of_eventuallyEq ((continuousAt_fst.eventually hq.eventually_nhds).mono
      fun qp' hqp' ↦ admPotential_deformed_eq ha hψ G H₀ hqp' hdisj qp'.2 i)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)⟩
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, Function.comp_apply]
  ring

/-- **II.prop:hidden, step 3: `dΘ_g` as a two-form.** With seeds of disjoint supports, at every
`(q, p)` in the domain of the family the pulled-back potential `ω = Σᵢ Θᵢ dqᵢ`
(`admPotentialForm`) is differentiable and its exterior derivative (Mathlib's `extDeriv`) is
`dω = Σᵢ C_i(q) dpᵢ ∧ dqᵢ`, `C_i(q) = (16πG)⁻¹ ∫ |Sᵢ(q)|²_γ dvol_γ`, the wedge noether's
`wedgeCLM` with the scalar pairing (`(α ∧ β)(v, w) = α v β w - α w β v`). The `dqⱼ ∧ dqᵢ` terms
cancel: `Θᵢ` depends on `(qᵢ, pᵢ)` only, and `dqᵢ ∧ dqᵢ = 0`. -/
theorem extDeriv_admPotentialForm (G H₀ : ℝ) {qp : (Fin k → ℝ) × (Fin k → ℝ)}
    (hq : ∀ᶠ q' in 𝓝 qp.1, IsDeformationPos ha ψ q')
    (hdisj : ∀ i j (x : S³), i ≠ j → axialTT a (ψ i) x = 0 ∨ axialTT a (ψ j) x = 0) :
    DifferentiableAt ℝ (admPotentialForm ha hψ G H₀) qp ∧
      extDeriv (admPotentialForm ha hψ G H₀) qp = ∑ i,
        ((16 * π * G)⁻¹ * Manifold.densityIntegral (𝓡 3) (fun x b ↦
          (letI := (deformedMetric ha hψ qp.1).toPseudoInnerProductSpace;
            metricNormSq (deformedShear ha hψ qp.1 (Pi.single i 1) x)) *
          Manifold.volumeDensity (n := 3) (𝓡 3) (deformedMetric ha hψ qp.1).metric x b)) •
        ContinuousAlternatingMap.wedgeCLM ((Fin k → ℝ) × (Fin k → ℝ)) 1 1
          (ContinuousLinearMap.lsmul ℝ ℝ)
          (ContinuousAlternatingMap.ofSubsingleton ℝ ((Fin k → ℝ) × (Fin k → ℝ)) ℝ (0 : Fin 1)
            ((ContinuousLinearMap.proj i).comp
              (ContinuousLinearMap.snd ℝ (Fin k → ℝ) (Fin k → ℝ))))
          (ContinuousAlternatingMap.ofSubsingleton ℝ ((Fin k → ℝ) × (Fin k → ℝ)) ℝ (0 : Fin 1)
            ((ContinuousLinearMap.proj i).comp
              (ContinuousLinearMap.fst ℝ (Fin k → ℝ) (Fin k → ℝ)))) := by
  choose D hD using hasFDerivAt_admPotential_deformed ha hψ G H₀ hq hdisj
  obtain ⟨hdiff, hext⟩ := ContinuousAlternatingMap.extDeriv_sum_smul_ofSubsingleton
    (fun i ↦ (ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.fst ℝ (Fin k → ℝ) (Fin k → ℝ))) hD
  refine ⟨hdiff, hext.trans (Finset.sum_congr rfl fun i _ ↦ ?_)⟩
  ext v
  rw [ContinuousAlternatingMap.wedgeCLM_ofSubsingleton_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.wedgeCLM_ofSubsingleton_apply]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

/-- `dΘ_g` on a pair of parameter vectors: `Σᵢ C_i(q) (v₀^{pᵢ} v₁^{qᵢ} - v₁^{pᵢ} v₀^{qᵢ})`. -/
theorem extDeriv_admPotentialForm_apply (G H₀ : ℝ) {qp : (Fin k → ℝ) × (Fin k → ℝ)}
    (hq : ∀ᶠ q' in 𝓝 qp.1, IsDeformationPos ha ψ q')
    (hdisj : ∀ i j (x : S³), i ≠ j → axialTT a (ψ i) x = 0 ∨ axialTT a (ψ j) x = 0)
    (v : Fin 2 → (Fin k → ℝ) × (Fin k → ℝ)) :
    extDeriv (admPotentialForm ha hψ G H₀) qp v = ∑ i,
      (16 * π * G)⁻¹ * Manifold.densityIntegral (𝓡 3) (fun x b ↦
          (letI := (deformedMetric ha hψ qp.1).toPseudoInnerProductSpace;
            metricNormSq (deformedShear ha hψ qp.1 (Pi.single i 1) x)) *
          Manifold.volumeDensity (n := 3) (𝓡 3) (deformedMetric ha hψ qp.1).metric x b) *
        ((v 0).2 i * (v 1).1 i - (v 1).2 i * (v 0).1 i) := by
  rw [(extDeriv_admPotentialForm ha hψ G H₀ hq hdisj).2, ContinuousAlternatingMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.wedgeCLM_ofSubsingleton_apply]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]

/-- **II.prop:hidden, step 3: `dΘ_g` is nondegenerate** on the domain of the family, for `G ≠ 0`
and nonzero seeds of disjoint supports: every `C_i(q) ≠ 0`
(`densityIntegral_metricNormSq_deformedShear_pos`), so a vector `v` with `dΘ_g(v, ·) = 0` has
`C_j v^{pⱼ} = dΘ_g(v, ∂_{qⱼ}) = 0` and `-C_j v^{qⱼ} = dΘ_g(v, ∂_{pⱼ}) = 0` (McDuff–Salamon 2.1, the
fibre condition of noether's `DifferentialForm.IsNondegenerate`). -/
theorem extDeriv_admPotentialForm_nondegenerate {G : ℝ} (hG : G ≠ 0) (H₀ : ℝ)
    {qp : (Fin k → ℝ) × (Fin k → ℝ)} (hq : ∀ᶠ q' in 𝓝 qp.1, IsDeformationPos ha ψ q')
    (hne : ∀ i, ∃ x, axialTT a (ψ i) x ≠ 0)
    (hdisj : ∀ i j (x : S³), i ≠ j → axialTT a (ψ i) x = 0 ∨ axialTT a (ψ j) x = 0)
    (v : (Fin k → ℝ) × (Fin k → ℝ))
    (hv : ∀ w, extDeriv (admPotentialForm ha hψ G H₀) qp ![v, w] = 0) : v = 0 := by
  have hC (j : Fin k) : (16 * π * G)⁻¹ * Manifold.densityIntegral (𝓡 3) (fun x b ↦
      (letI := (deformedMetric ha hψ qp.1).toPseudoInnerProductSpace;
        metricNormSq (deformedShear ha hψ qp.1 (Pi.single j 1) x)) *
      Manifold.volumeDensity (n := 3) (𝓡 3) (deformedMetric ha hψ qp.1).metric x b) ≠ 0 :=
    mul_ne_zero (inv_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hG))
      (densityIntegral_metricNormSq_deformedShear_pos ha hψ hq hdisj (hne j)).ne'
  refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
  · have h := hv (0, Pi.single j 1)
    rw [extDeriv_admPotentialForm_apply ha hψ G H₀ hq hdisj] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, mul_zero, zero_sub,
      Pi.single_apply, ite_mul, one_mul, zero_mul, mul_neg, mul_ite, Finset.sum_neg_distrib,
      neg_eq_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    exact (mul_eq_zero.1 h).resolve_left (hC j)
  · have h := hv (Pi.single j 1, 0)
    rw [extDeriv_admPotentialForm_apply ha hψ G H₀ hq hdisj] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, zero_mul, sub_zero,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at h
    exact (mul_eq_zero.1 h).resolve_left (hC j)

/-- **II.prop:hidden, step 3, as a two-form, near `(q, p) = 0`**: for smooth nonzero seeds of
disjoint supports and `G ≠ 0`, near `0` the pulled-back potential is differentiable, its exterior
derivative is `Σᵢ C_i(q) dpᵢ ∧ dqᵢ`, and it is nondegenerate. -/
theorem eventually_extDeriv_admPotentialForm {G : ℝ} (hG : G ≠ 0) (H₀ : ℝ)
    (hne : ∀ i, ∃ x, axialTT a (ψ i) x ≠ 0)
    (hdisj : ∀ i j (x : S³), i ≠ j → axialTT a (ψ i) x = 0 ∨ axialTT a (ψ j) x = 0) :
    ∀ᶠ qp : (Fin k → ℝ) × (Fin k → ℝ) in 𝓝 0,
      DifferentiableAt ℝ (admPotentialForm ha hψ G H₀) qp ∧
      extDeriv (admPotentialForm ha hψ G H₀) qp = ∑ i,
        ((16 * π * G)⁻¹ * Manifold.densityIntegral (𝓡 3) (fun x b ↦
          (letI := (deformedMetric ha hψ qp.1).toPseudoInnerProductSpace;
            metricNormSq (deformedShear ha hψ qp.1 (Pi.single i 1) x)) *
          Manifold.volumeDensity (n := 3) (𝓡 3) (deformedMetric ha hψ qp.1).metric x b)) •
        ContinuousAlternatingMap.wedgeCLM ((Fin k → ℝ) × (Fin k → ℝ)) 1 1
          (ContinuousLinearMap.lsmul ℝ ℝ)
          (ContinuousAlternatingMap.ofSubsingleton ℝ ((Fin k → ℝ) × (Fin k → ℝ)) ℝ (0 : Fin 1)
            ((ContinuousLinearMap.proj i).comp
              (ContinuousLinearMap.snd ℝ (Fin k → ℝ) (Fin k → ℝ))))
          (ContinuousAlternatingMap.ofSubsingleton ℝ ((Fin k → ℝ) × (Fin k → ℝ)) ℝ (0 : Fin 1)
            ((ContinuousLinearMap.proj i).comp
              (ContinuousLinearMap.fst ℝ (Fin k → ℝ) (Fin k → ℝ)))) ∧
      ∀ v, (∀ w, extDeriv (admPotentialForm ha hψ G H₀) qp ![v, w] = 0) → v = 0 := by
  have hq : ∀ᶠ q in 𝓝 (0 : Fin k → ℝ), ∀ᶠ q' in 𝓝 q, IsDeformationPos ha ψ q' :=
    (eventually_isDeformationPos ha fun i ↦ (hψ i).of_le (by simp)).eventually_nhds
  filter_upwards [continuousAt_fst.eventually hq] with qp hqp
  exact ⟨(extDeriv_admPotentialForm ha hψ G H₀ hqp hdisj).1,
    (extDeriv_admPotentialForm ha hψ G H₀ hqp hdisj).2,
    extDeriv_admPotentialForm_nondegenerate ha hψ hG H₀ hqp hne hdisj⟩

end PseudoRiemannian.FLRW
