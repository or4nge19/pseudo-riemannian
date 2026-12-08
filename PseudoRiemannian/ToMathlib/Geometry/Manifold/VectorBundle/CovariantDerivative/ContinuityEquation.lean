/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Analysis.ODE.IntegratingFactor
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.IntegralCurve.Basic
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Divergence

/-!
# The continuity equation along integral curves

The trace of a connection determines the expansion of a velocity field. A conserved current
has density multiplied by the exponential of minus the accumulated expansion. This needs
only integrability of expansion along the trajectory and applies in vacuum. It is the
continuity-equation step in Choquet-Bruhat and Friedrich, *Motion of Isolated bodies*, §2.3.
<https://arxiv.org/pdf/gr-qc/0605096#page=7>

## Hypotheses

* `0 < ρ (γ a)` in `IsMIntegralCurveOn.tendsto_density_atTop_iff` is **forced**: for `ρ = 0`
  the current vanishes, `ρ ∘ γ` never tends to `+∞`, while for `U = -x ∂ₓ` on flat `ℝ`,
  `γ t = e^{-t}` and `l = atTop` the accumulated expansion `-(t - a)` tends to `-∞`. For
  `ρ (γ a) < 0` the density tends to `-∞` instead.
* Integrability of the expansion along `γ` is **forced**, through the junk value of the interval
  integral: on flat `ℝ²` let `U = (1, -2y/x)`, `γ t = (t, 0)` and `ρ = g(x)` with `g = x²` for
  `x ≤ 0` and `g = 2x²` for `x > 0`. Then `ρ` is differentiable, `ρ • U` is divergence-free
  along `γ` off `t = 0`, the expansion `-2/t` is not integrable on `[-1, 1]`, and
  `ρ (γ 1) = 2 ≠ 1 = ρ (γ (-1))`, while the formula with `∫ = 0` would give equality.
* Differentiability of `ρ` at every interior point of the curve is the **route**: it makes
  `ρ ∘ γ` absolutely continuous through `eq_exp_neg_integral_smul_of_differentiableOn_of_ae`.
  Owed (`docs/FidelityAudit.md`, "Weak evolution", census): the same statements with `hc` and
  `hρ` replaced by absolute continuity of `ρ ∘ γ` and differentiability of `ρ` at almost every
  `γ t`.
-/

public section

open Bundle Filter MeasureTheory NormedSpace Set
open scoped Manifold Topology Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {U : Π x : M, TangentSpace I x} {γ : ℝ → M} {ρ : M → ℝ} {a b : ℝ}

/-- Along the velocity field the derivative of density is the divergence of the current
minus density times expansion. -/
theorem IsMIntegralCurveAt.hasDerivAt_comp_divergence_smul {t : ℝ}
    (hγ : IsMIntegralCurveAt γ U t) (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hρ : MDiffAt ρ (γ t)) (hU : MDiffAt (T% U) (γ t)) :
    HasDerivAt (ρ ∘ γ) (D.divergence (ρ • U) (γ t) - ρ (γ t) * D.divergence U (γ t)) t := by
  have hd := hγ.hasMFDerivAt.mdifferentiableAt
  have he := mvfderiv_comp_apply t hρ hd ((fromTangentSpace (𝕜 := ℝ) t).symm 1)
  rw [mvfderiv_eq_fderiv] at he
  change deriv (ρ ∘ γ) t = mvfderiv I ρ (γ t) _ at he
  have hv : mfderiv 𝓘(ℝ) I γ t ((fromTangentSpace (𝕜 := ℝ) t).symm 1) = U (γ t) :=
    hγ.mfderiv.self_of_nhds
  rw [hv] at he
  rw [D.divergence_smul hU hρ, add_sub_cancel_left, ← he]
  exact (mdifferentiableAt_iff_differentiableAt.mp (hρ.comp t hd)).hasDerivAt

/-- The exact density multiplier for a conserved current on an oriented segment of a
worldline. Expansion may be unbounded, and the density may have either sign. -/
theorem IsMIntegralCurveOn.eq_exp_neg_integral_divergence_mul
    (hγ : IsMIntegralCurveOn γ U (uIcc a b))
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hc : ContinuousOn (ρ ∘ γ) (uIcc a b))
    (hρ : ∀ t ∈ uIoo a b, MDiffAt ρ (γ t))
    (hU : ∀ᵐ t, t ∈ uIoo a b → MDiffAt (T% U) (γ t))
    (hm : ∀ᵐ t, t ∈ uIoo a b → D.divergence (ρ • U) (γ t) = 0)
    (hθ : IntervalIntegrable (D.divergence U ∘ γ) volume a b) :
    ρ (γ b) = Real.exp (-(∫ t in a..b, D.divergence U (γ t))) * ρ (γ a) := by
  have hg (t : ℝ) (ht : t ∈ uIoo a b) :=
    hγ.isMIntegralCurveAt (mem_of_superset (isOpen_Ioo.mem_nhds ht) uIoo_subset_uIcc_self)
  refine eq_exp_neg_integral_smul_of_differentiableOn_of_ae (f := ρ ∘ γ) hc ?_ hθ ?_
  · intro t ht
    exact (mdifferentiableAt_iff_differentiableAt.mp
      ((hρ t ht).comp t (hg t ht).hasMFDerivAt.mdifferentiableAt)).differentiableWithinAt
  · filter_upwards [hm, hU, volume.ae_ne (min a b), volume.ae_ne (max a b)] with t htM htU h₁ h₂ ht
    have ht' : t ∈ uIoo a b := ⟨lt_of_le_of_ne ht.1 h₁.symm, lt_of_le_of_ne ht.2 h₂⟩
    simpa only [htM ht', zero_sub, Function.comp_apply, smul_eq_mul, neg_mul, mul_neg, mul_comm]
      using (hg t ht').hasDerivAt_comp_divergence_smul D (hρ t ht') (htU ht')

/-- Positive density diverges precisely when the accumulated expansion tends to minus
infinity. The filter can approach a finite endpoint or an infinite end of the worldline. -/
theorem IsMIntegralCurveOn.tendsto_density_atTop_iff
    {s : Set ℝ} {l : Filter ℝ} (hγ : IsMIntegralCurveOn γ U s) (hs : IsPreconnected s)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _)) (ha : a ∈ s)
    (hpos : 0 < ρ (γ a)) (hl : s ∈ l) (hc : ContinuousOn (ρ ∘ γ) s)
    (hρ : ∀ t ∈ interior s, MDiffAt ρ (γ t))
    (hU : ∀ᵐ t, t ∈ interior s → MDiffAt (T% U) (γ t))
    (hm : ∀ᵐ t, t ∈ interior s → D.divergence (ρ • U) (γ t) = 0)
    (hθ : LocallyIntegrableOn (D.divergence U ∘ γ) s volume) :
    Tendsto (ρ ∘ γ) l atTop ↔ Tendsto (fun t ↦ ∫ u in a..t, D.divergence U (γ u)) l atBot := by
  have he : (ρ ∘ γ) =ᶠ[l] fun t ↦ Real.exp (-(∫ u in a..t, D.divergence U (γ u))) * ρ (γ a) := by
    filter_upwards [hl] with t ht
    have hJ := hs.ordConnected.uIcc_subset ha ht
    have ho : uIoo a t ⊆ interior s := interior_maximal (uIoo_subset_uIcc_self.trans hJ) isOpen_Ioo
    exact (hγ.mono hJ).eq_exp_neg_integral_divergence_mul D (hc.mono hJ)
      (fun x hx ↦ hρ x (ho hx)) (hU.mono fun x h hx ↦ h (ho hx))
      (hm.mono fun x h hx ↦ h (ho hx))
      ((intervalIntegrable_iff' (by finiteness)).mpr
        (hθ.integrableOn_compact_subset hJ isCompact_uIcc))
  rw [tendsto_congr' he, tendsto_mul_const_atTop_of_pos hpos, Real.tendsto_exp_comp_atTop,
    tendsto_neg_atTop_iff]
