/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.NullScreen
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.StressEnergy
public import PseudoRiemannian.ToMathlib.LinearAlgebra.BilinearForm.TraceInequality

/-!
# Null focusing in Einstein spacetimes

Contracting Einstein's equation with a null vector eliminates both the scalar-curvature
and cosmological terms. For a perfect fluid the only contribution is the enthalpy density
times the square of the measured frequency. Thus the Raychaudhuri source can be read
directly from the matter model, including dust.
-/

public section

open Bundle FiberBundle Filter Module PseudoRiemannian
open scoped Manifold ContDiff Topology

namespace PseudoInnerProductSpace

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [PseudoInnerProductSpace ℝ V]

/-- Nonnegativity of a covariant two-tensor on the metric null cone. Applied to stress-energy
this is the null energy condition. Applied to Ricci this is the null convergence condition. -/
@[expose] def NonnegOnNullCone (B : V →L[ℝ] V →L[ℝ] ℝ) : Prop :=
  ∀ v : V, inner ℝ v v = 0 → 0 ≤ B v v

/-- Adding an arbitrary metric term preserves null nonnegativity in either direction. -/
theorem nonnegOnNullCone_add_smul_metric_iff [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (c : ℝ) :
    let g : V →L[ℝ] V →L[ℝ] ℝ := innerSL (𝕜 := ℝ)
    NonnegOnNullCone (B + c • g) ↔ NonnegOnNullCone B := by
  have eval (v : V) (hv : inner ℝ v v = 0) :
      (B v v + c * (innerSL (𝕜 := ℝ) v v)) = B v v := by
    rw [(innerSL_apply v v).trans hv, mul_zero, add_zero]
  exact ⟨fun h v hv ↦ (h v hv).trans_eq (eval v hv),
    fun h v hv ↦ (h v hv).trans_eq (eval v hv).symm⟩

end PseudoInnerProductSpace

namespace PseudoRiemannian

open PseudoInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)] {x : M}

/-- The exact perfect-fluid null energy criterion, including signatures without nonzero null
vectors and velocities orthogonal to the entire null cone. -/
theorem nonnegOnNullCone_perfectFluid_iff {ρ p : M → ℝ} {U : Π x : M, TangentSpace I x} :
    NonnegOnNullCone (perfectFluid ρ p U x) ↔
      0 ≤ ρ x + p x ∨ ∀ v : TangentSpace I x, inner ℝ v v = 0 → inner ℝ (U x) v = 0 := by
  constructor
  · intro h
    by_cases hp : 0 ≤ ρ x + p x
    · exact Or.inl hp
    · refine Or.inr fun v hv ↦ ?_
      have ht := h v hv
      rw [perfectFluid_apply, hv, mul_zero, add_zero] at ht
      by_contra hn
      exact (mul_neg_of_neg_of_pos (lt_of_not_ge hp) (mul_self_pos.mpr hn)).not_ge ht
  · rintro (hp | ho) v hv
    · simpa only [perfectFluid_apply, hv, mul_zero, add_zero] using
        (mul_nonneg hp (mul_self_nonneg (inner ℝ (U x) v)))
    · simp [perfectFluid_apply, hv, ho v hv]

/-- For timelike flow in index one, any nonzero null direction detects the sign of the
enthalpy density. -/
theorem nonnegOnNullCone_perfectFluid_iff_of_timelike {ρ p : M → ℝ} {U : Π x : M, TangentSpace I x}
    [FiniteDimensional ℝ E] (hind : index (TangentSpace I x) = 1) (hU : IsTimelike (U x))
    {l : TangentSpace I x} (hl : IsNull l) :
    NonnegOnNullCone (perfectFluid ρ p U x) ↔ 0 ≤ ρ x + p x := by
  rw [nonnegOnNullCone_perfectFluid_iff, or_iff_left]
  exact fun h ↦ IsTimelike.inner_ne_zero hind hU ⟨hl.1.le, hl.2⟩ (h l hl.1)

/-- A minimally coupled real scalar field obeys the null energy condition for every potential. -/
theorem nonnegOnNullCone_scalarFieldStress [FiniteDimensional ℝ E] (φ : M → ℝ) (V : ℝ → ℝ) :
    NonnegOnNullCone (scalarFieldStress I φ V x) := by
  intro v hv
  rw [scalarFieldStress_apply, hv, mul_zero, sub_zero]
  exact mul_self_nonneg _

end PseudoRiemannian

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1] {Λ κ : ℝ} {x : M}

/-- On the positive Lorentzian screen a twist-free geodesic congruence obeys the
Raychaudhuri differential inequality. Equality at a point detects isotropic deformation
and vanishing null Ricci curvature there. At screen dimension `d = 0` both `θ² / d` and `θ / d`
are Lean's junk value `x / 0 = 0`; the statement then holds because `θ = 0`. -/
theorem raychaudhuri_nullScreen_le [IsContMDiffPseudoRiemannianBundle I 1 E
    (TangentSpace I : M → Type _)]
    {X : Π y : M, TangentSpace I y} (hm : cov.IsMetricCompatible) (ht : cov.torsion x = 0)
    (hX : CMDiffAt 2 (T% X) x) (hg : ∀ᶠ y in 𝓝 x, cov X y (X y) = 0)
    (hn : ∀ᶠ y in 𝓝 x, inner ℝ (X y) (X y) = 0) (hx : X x ≠ 0)
    (hind : PseudoInnerProductSpace.index (TangentSpace I x) = 1)
    (hRic : 0 ≤ cov.ricci x (X x) (X x)) :
    let B := opticalEndomorphism hm (hX.mdifferentiableAt two_ne_zero) hn
      (hg.self_of_nhds ▸ Submodule.zero_mem _)
    let d : ℝ := Module.finrank ℝ (PseudoInnerProductSpace.NullScreen (X x))
    let θ := cov.divergence X x
    let θ' := mvfderiv I (cov.divergence X) x (X x)
    (PseudoInnerProductSpace.screenMetric (X x)).IsSelfAdjoint B →
      θ' ≤ -(θ ^ 2 / d) ∧
      (θ' = -(θ ^ 2 / d) ↔ B = (θ / d) • 1 ∧ cov.ricci x (X x) (X x) = 0) := by
  intro B d θ θ' hb
  have h := raychaudhuri_nullScreen hm ht hX hg hn
  have hp := PseudoInnerProductSpace.posDef_screenMetric hind ⟨hn.self_of_nhds, hx⟩
  have hs := PseudoInnerProductSpace.toBilinForm_isSymm.orthogonalQuotient (ℝ ∙ X x)
  have hh := LinearMap.BilinForm.trace_sq_div_le_trace_pow_two hs hp hb
  change θ = LinearMap.trace ℝ _ B ∧ θ' = -LinearMap.trace ℝ _ (B ^ 2) - _ at h
  change (LinearMap.trace ℝ _ B) ^ 2 / d ≤ _ ∧
    ((LinearMap.trace ℝ _ B) ^ 2 / d = _ ↔ _) at hh
  rw [← h.1] at hh
  refine ⟨by linarith only [h.2, hh.1, hRic], ?_⟩
  rw [← hh.2]
  constructor
  · intro he
    exact ⟨by linarith only [h.2, he, hRic, hh.1], by linarith only [h.2, he, hh.1, hRic]⟩
  · rintro ⟨he, hr⟩
    linarith only [h.2, he, hr]

/-- Einstein's equation evaluated twice on a null direction. -/
theorem SatisfiesEinstein.ricci_null
    {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (he : cov.SatisfiesEinstein Λ κ T) {v : TangentSpace I x} (hn : inner ℝ v v = 0) :
    cov.ricci x v v = κ * T x v v := by
  have h := congrArg (fun B : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ B v v) (he x)
  have hflat : PseudoInnerProductSpace.innerSL (𝕜 := ℝ) v v = 0 :=
    (PseudoInnerProductSpace.innerSL_apply v v).trans hn
  simpa [einsteinTensor_apply, hflat, hn] using h

/-- Nonnegative coupling carries the null energy condition to null convergence. -/
theorem SatisfiesEinstein.nullConvergence_of_nullEnergy
    {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (he : cov.SatisfiesEinstein Λ κ T) (hκ : 0 ≤ κ)
        (hT : PseudoInnerProductSpace.NonnegOnNullCone (T x)) :
    PseudoInnerProductSpace.NonnegOnNullCone (cov.ricci x) := by
  intro v hv
  rw [he.ricci_null hv]
  exact mul_nonneg hκ (hT v hv)

/-- With positive gravitational coupling, null energy and null convergence are equivalent,
with unrestricted cosmological constant and spacetime dimension. -/
theorem SatisfiesEinstein.nullConvergence_iff_nullEnergy
    {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (he : cov.SatisfiesEinstein Λ κ T) (hκ : 0 < κ) :
    PseudoInnerProductSpace.NonnegOnNullCone (cov.ricci x) ↔
      PseudoInnerProductSpace.NonnegOnNullCone (T x) := by
  constructor
  · intro h v hv
    exact nonneg_of_mul_nonneg_right ((he.ricci_null hv) ▸ h v hv) hκ
  · exact he.nullConvergence_of_nullEnergy hκ.le

/-- Null Ricci curvature of a perfect fluid. Pressure zero gives the dust law. -/
theorem SatisfiesEinstein.ricci_null_perfectFluid {ρ p : M → ℝ} {U : Π x : M, TangentSpace I x}
    (he : cov.SatisfiesEinstein Λ κ (perfectFluid ρ p U))
    {v : TangentSpace I x} (hn : inner ℝ v v = 0) :
    cov.ricci x v v = κ * (ρ x + p x) * inner ℝ (U x) v ^ 2 := by
  rw [he.ricci_null hn, perfectFluid_apply, hn]
  ring

/-- The null optical equation with a perfect-fluid source on the intrinsic quotient. -/
theorem SatisfiesEinstein.raychaudhuri_perfectFluid
    [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
    {ρ p : M → ℝ} {U X : Π x : M, TangentSpace I x}
    (he : cov.SatisfiesEinstein Λ κ (perfectFluid ρ p U))
    (hm : cov.IsMetricCompatible) (ht : cov.torsion x = 0) (hX : CMDiffAt 2 (T% X) x)
    (hg : ∀ᶠ y in 𝓝 x, cov X y (X y) = 0) (hn : ∀ᶠ y in 𝓝 x, inner ℝ (X y) (X y) = 0) :
    let B := opticalEndomorphism hm (hX.mdifferentiableAt two_ne_zero) hn
      (hg.self_of_nhds ▸ Submodule.zero_mem _)
    mvfderiv I (cov.divergence X) x (X x) = -LinearMap.trace ℝ _ (B ^ 2) -
      κ * (ρ x + p x) * inner ℝ (U x) (X x) ^ 2 := by
  rw [← he.ricci_null_perfectFluid hn.self_of_nhds]
  exact (raychaudhuri_nullScreen hm ht hX hg hn).2

end CovariantDerivative
