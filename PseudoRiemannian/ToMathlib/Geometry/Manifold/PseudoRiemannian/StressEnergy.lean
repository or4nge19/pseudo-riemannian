/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Einstein
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Hessian
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Hessian.Function
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.MFDeriv.VectorValued

/-!
# Stress-energy tensors of perfect fluids, dust and scalar fields

The matter side of Einstein's equation `G + Λ g = κ T`. A stress-energy tensor is a field of
continuous bilinear forms, of the same type as `ricci` and `einsteinTensor`, so
`CovariantDerivative.SatisfiesEinstein Λ κ T` applies to it directly:
* a perfect fluid `T = (ρ + p) U♭ ⊗ U♭ + p g`, with energy density `ρ`, pressure `p`, velocity
  `U` and `U♭ = ⟪U, ·⟫`;
* dust, the pressureless fluid `T = ρ U♭ ⊗ U♭`;
* a scalar field `T = dφ ⊗ dφ - (½ ⟪∇φ, ∇φ⟫ + V(φ)) g` with potential `V`.

**Sign convention.** The formulas are those of the mostly-plus signature `(-, +, …, +)`
(`PseudoRiemannian.IsLorentzian`, index one), with unit timelike velocity `⟪U, U⟫ = -1`, so that
the comoving observer measures `T(U, U) = ρ`. No statement assumes the index: every identity
below holds for any nondegenerate metric and any field `U` with `⟪U, U⟫ = -1`.

Conservation is computed, never assumed. `CovariantDerivative.divergenceBilin` contracts the
derivative with the second slot. For a metric connection `div (X♭ ⊗ Y♭) = ⟪∇_Y X, ·⟫ + (div Y) X♭`
(`IsMetricCompatible.divergenceBilin_flat_smulRight_flat`) and `div (f g) = df`; hence
* for a perfect fluid `div T = ((ρ + p) ∇_U U + grad p + U(p) U)♭ + (U(ρ) + (ρ + p) div U) U♭`.
  Contracting with `U` and projecting orthogonally to `U` splits `div T = 0` into the energy
  equation `U(ρ) + (ρ + p) div U = 0` and the relativistic Euler equation
  `(ρ + p) ∇_U U = -(grad p + U(p) U)`;
* dust is conserved iff `div (ρ U) = 0` and `ρ ∇_U U = 0`, so it moves on geodesics where
  `ρ ≠ 0`;
* for a torsion-free metric connection `div T = (□φ - V'(φ)) dφ` for a scalar field, with
  `□ = CovariantDerivative.laplacian` the Laplacian of a Lorentzian metric: the Klein–Gordon
  equation `□φ = V'(φ)` conserves `T`, and conservation is Klein–Gordon where `dφ ≠ 0`.

Every solution of Einstein's equation with `κ ≠ 0` has divergence-free `T`
(`CovariantDerivative.SatisfiesEinstein.divergenceBilin_eq_zero`), so these equations of motion are
theorems about its solutions. They are all that Einstein's equation imposes on the matter: where
`dφ = 0` it imposes no Klein–Gordon equation (the constant field with `V(φ) = φ` on flat space,
`tests/EinsteinScalar.lean`), so a coupled Einstein–scalar solution states it separately. Only
differentiability at the point is assumed of `ρ`, `p`, `U` and of `V` at `φ x`, and `C²` of `φ`
at the point.

## Main definitions

* `PseudoRiemannian.perfectFluid`: `T = (ρ + p) U♭ ⊗ U♭ + p g` (O'Neill, Definition 12.4).
* `PseudoRiemannian.dust`: `T = ρ U♭ ⊗ U♭`.
* `PseudoRiemannian.scalarFieldStress`: `T = dφ ⊗ dφ - (½ ⟪∇φ, ∇φ⟫ + V(φ)) g`.

## Main statements

* `PseudoRiemannian.perfectFluid_apply_self`, `perfectFluid_apply_of_inner_eq_zero`,
  `metricTrace_perfectFluid`, `metricTrace_scalarFieldStress`: `T(U, U) = ρ`, isotropic pressure,
  `tr_g T = (n - 1) p - ρ` and `(1 - n / 2) ⟪∇φ, ∇φ⟫ - n V(φ)`.
* `CovariantDerivative.IsMetricCompatible.divergenceBilin_perfectFluid`,
  `divergenceBilin_perfectFluid_eq_zero_iff`: **the energy and relativistic Euler equations**
  (O'Neill, Proposition 12.5).
* `CovariantDerivative.IsMetricCompatible.divergenceBilin_dust_eq_zero_iff`,
  `cov_self_eq_zero_of_divergenceBilin_dust_eq_zero`: **dust moves on geodesics**.
* `CovariantDerivative.IsMetricCompatible.divergenceBilin_scalarFieldStress`,
  `divergenceBilin_scalarFieldStress_eq_zero`, `divergenceBilin_scalarFieldStress_eq_zero_iff`:
  **`div T = (□φ - V'(φ)) dφ`, the Klein–Gordon equation**.
* `CovariantDerivative.SatisfiesEinstein.energy_and_euler_of_perfectFluid`,
  `continuity_and_geodesic_of_dust`, `cov_self_eq_zero_of_dust`,
  `kleinGordon_of_scalarFieldStress`: **the equations of motion of Einstein's equation**.

## References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Chapter 12 (perfect fluids, the energy and Euler equations).
* Robert M. Wald, *General Relativity*, University of Chicago Press (1984), Chapter 4.
* Stephen W. Hawking and George F. R. Ellis, *The Large Scale Structure of Space-Time*,
  Cambridge University Press (1973), Chapter 3.
-/

public section

open Bundle FiberBundle Filter
open scoped Manifold ContDiff Topology

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]

@[expose] public section

/-- **The stress-energy tensor of a perfect fluid** `T = (ρ + p) U♭ ⊗ U♭ + p g` (O'Neill,
Definition 12.4), with energy density `ρ`, pressure `p` and velocity `U`, where `U♭ = ⟪U, ·⟫`. For
a unit timelike `U` (`⟪U, U⟫ = -1`) it gives `T(U, U) = ρ`. -/
noncomputable def perfectFluid (ρ p : M → ℝ) (U : Π x : M, TangentSpace I x) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (ρ x + p x) • (PseudoInnerProductSpace.innerSL (𝕜 := ℝ) (U x)).smulRight
      (PseudoInnerProductSpace.innerSL (𝕜 := ℝ) (U x)) +
    (p x • PseudoInnerProductSpace.innerSL : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)

/-- **Dust**: the pressureless perfect fluid `T = ρ U♭ ⊗ U♭`. -/
noncomputable def dust (ρ : M → ℝ) (U : Π x : M, TangentSpace I x) :
    Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  perfectFluid ρ 0 U

variable [FiniteDimensional ℝ E] (I) in
/-- **The stress-energy tensor of a scalar field** `φ` with potential `V`:
`T = dφ ⊗ dφ - (½ ⟪∇φ, ∇φ⟫ + V(φ)) g`. -/
noncomputable def scalarFieldStress (φ : M → ℝ) (V : ℝ → ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (mvfderiv I φ x).smulRight (mvfderiv I φ x) -
    ((inner ℝ (gradient I φ x) (gradient I φ x) / 2 + V (φ x)) •
      PseudoInnerProductSpace.innerSL : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)

end

section PerfectFluid

variable {ρ p : M → ℝ} {U : Π x : M, TangentSpace I x} {x : M}

/-- Evaluation: `T(u, v) = (ρ + p) ⟪U, u⟫ ⟪U, v⟫ + p ⟪u, v⟫`. -/
@[simp]
theorem perfectFluid_apply (u v : TangentSpace I x) :
    perfectFluid ρ p U x u v =
      (ρ x + p x) * (inner ℝ (U x) u * inner ℝ (U x) v) + p x * inner ℝ u v := by
  have h := PseudoInnerProductSpace.innerSL_apply (𝕜 := ℝ) u v
  simp only [perfectFluid, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul, PseudoInnerProductSpace.innerSL_apply]
  rw [← h]

/-- A perfect fluid is a symmetric bilinear form. -/
theorem perfectFluid_apply_comm (u v : TangentSpace I x) :
    perfectFluid ρ p U x u v = perfectFluid ρ p U x v u := by
  rw [perfectFluid_apply, perfectFluid_apply, PseudoInnerProductSpace.inner_comm u v]
  ring

/-- **The comoving observer measures the energy density**: `T(U, U) = ρ` for unit timelike
`U`. -/
theorem perfectFluid_apply_self (hU : inner ℝ (U x) (U x) = -1) :
    perfectFluid ρ p U x (U x) (U x) = ρ x := by
  rw [perfectFluid_apply, hU]
  ring

/-- **The pressure is isotropic in the rest frame**: `T(u, ·) = p ⟪u, ·⟫` for `u ⟂ U`. -/
theorem perfectFluid_apply_of_inner_eq_zero {u : TangentSpace I x} (hu : inner ℝ (U x) u = 0)
    (v : TangentSpace I x) : perfectFluid ρ p U x u v = p x * inner ℝ u v := by
  rw [perfectFluid_apply, hu]
  ring

/-- The trace of a perfect fluid with unit timelike velocity is `(n - 1) p - ρ`; in
dimension four, `3p - ρ`. -/
theorem metricTrace_perfectFluid [FiniteDimensional ℝ E] (hU : inner ℝ (U x) (U x) = -1) :
    PseudoInnerProductSpace.metricTrace (perfectFluid ρ p U x) =
      ((Module.finrank ℝ E : ℝ) - 1) * p x - ρ x := by
  rw [perfectFluid, PseudoInnerProductSpace.metricTrace_add,
    PseudoInnerProductSpace.metricTrace_smul, PseudoInnerProductSpace.metricTrace_smul,
    PseudoInnerProductSpace.metricTrace_innerSL, PseudoInnerProductSpace.metricTrace_smulRight,
    PseudoInnerProductSpace.sharpL_innerSL, PseudoInnerProductSpace.innerSL_apply, hU]
  change _ + _ * (Module.finrank ℝ E : ℝ) = _
  ring

/-- Evaluation: `T(u, v) = ρ ⟪U, u⟫ ⟪U, v⟫`. -/
@[simp]
theorem dust_apply (u v : TangentSpace I x) :
    dust ρ U x u v = ρ x * (inner ℝ (U x) u * inner ℝ (U x) v) := by
  rw [dust, perfectFluid_apply]
  simp

end PerfectFluid

section ScalarField

variable [FiniteDimensional ℝ E] {φ : M → ℝ} {V : ℝ → ℝ} {x : M}

/-- Evaluation: `T(u, v) = dφ(u) dφ(v) - (½ ⟪∇φ, ∇φ⟫ + V(φ)) ⟪u, v⟫`. -/
@[simp]
theorem scalarFieldStress_apply (u v : TangentSpace I x) :
    scalarFieldStress I φ V x u v = mvfderiv I φ x u * mvfderiv I φ x v -
      (inner ℝ (gradient I φ x) (gradient I φ x) / 2 + V (φ x)) * inner ℝ u v := by
  have h := PseudoInnerProductSpace.innerSL_apply (𝕜 := ℝ) u v
  simp only [scalarFieldStress, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul]
  rw [← h]

/-- A scalar-field stress-energy tensor is a symmetric bilinear form. -/
theorem scalarFieldStress_apply_comm (u v : TangentSpace I x) :
    scalarFieldStress I φ V x u v = scalarFieldStress I φ V x v u := by
  rw [scalarFieldStress_apply, scalarFieldStress_apply, PseudoInnerProductSpace.inner_comm u v]
  ring

/-- The trace of a scalar-field stress-energy tensor is `(1 - n / 2) ⟪∇φ, ∇φ⟫ - n V(φ)`. -/
theorem metricTrace_scalarFieldStress :
    PseudoInnerProductSpace.metricTrace (scalarFieldStress I φ V x) =
      (1 - (Module.finrank ℝ E : ℝ) / 2) * inner ℝ (gradient I φ x) (gradient I φ x) -
        (Module.finrank ℝ E : ℝ) * V (φ x) := by
  rw [scalarFieldStress, PseudoInnerProductSpace.metricTrace_sub,
    PseudoInnerProductSpace.metricTrace_smul, PseudoInnerProductSpace.metricTrace_innerSL,
    PseudoInnerProductSpace.metricTrace_smulRight, ← gradient, inner_gradient_left]
  change _ - _ * (Module.finrank ℝ E : ℝ) = _
  ring

end ScalarField

end PseudoRiemannian

namespace CovariantDerivative

open PseudoRiemannian

section Conservation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

section PerfectFluid

variable {ρ p : M → ℝ} {U : Π x : M, TangentSpace I x} {x : M}

/-- **The divergence of a perfect fluid**, for a metric connection in every signature:
`div T = ((ρ + p) ∇_U U + grad p + U(p) U)♭ + (U(ρ) + (ρ + p) div U) U♭`. No normalization of
`U` is used; for unit timelike `U` the two terms are the components along `U^⟂` and `U`. -/
theorem IsMetricCompatible.divergenceBilin_perfectFluid (hcov : cov.IsMetricCompatible)
    (hρ : MDiffAt ρ x) (hp : MDiffAt p x) (hU : MDiffAt (T% U) x) :
    cov.divergenceBilin (perfectFluid ρ p U) x =
      PseudoInnerProductSpace.innerSL (𝕜 := ℝ)
          ((ρ x + p x) • cov U x (U x) + gradient I p x + mvfderiv I p x (U x) • U x) +
        (mvfderiv I ρ x (U x) + (ρ x + p x) * cov.divergence U x) •
          PseudoInnerProductSpace.innerSL (𝕜 := ℝ) (U x) := by
  have hK := hU.innerSL_bundle.smulRight_bundle hU.innerSL_bundle
  have hρp : MDiffAt (ρ + p) x := hρ.add hp
  have hT : perfectFluid ρ p U = (ρ + p) • (fun y ↦
      (PseudoInnerProductSpace.innerSL (𝕜 := ℝ) (U y)).smulRight
        (PseudoInnerProductSpace.innerSL (𝕜 := ℝ) (U y))) +
      p • fun y ↦ (PseudoInnerProductSpace.innerSL :
        TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) := rfl
  rw [hT, divergenceBilin_add (hρp.smul_section hK)
    (hp.smul_section (mdifferentiableAt_innerSL x))]
  ext v
  have hg := hcov.divergenceBilin_smul_innerSL hp
  have hpg : (fun y ↦ p y • PseudoInnerProductSpace.innerSL (𝕜 := ℝ) (E := TangentSpace I y)) =
      p • fun y ↦ (PseudoInnerProductSpace.innerSL :
        TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) := rfl
  rw [hpg] at hg
  rw [add_apply, divergenceBilin_smul hρp hK, hcov.divergenceBilin_flat_smulRight_flat hU hU, hg]
  simp only [Pi.add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    add_apply, PseudoInnerProductSpace.innerSL_apply, inner_gradient_right, mvfderiv_add hρ hp,
    PseudoInnerProductSpace.inner_add_left, PseudoInnerProductSpace.real_inner_smul_left,
    inner_gradient_left]
  ring

/-- **Conservation of a perfect fluid is the energy equation and the relativistic Euler
equation** (O'Neill, Proposition 12.5): for unit timelike `U`, `div T = 0` if and only if
`U(ρ) + (ρ + p) div U = 0` and `(ρ + p) ∇_U U = -(grad p + U(p) U)`, the pressure gradient
projected orthogonally to `U`. -/
theorem IsMetricCompatible.divergenceBilin_perfectFluid_eq_zero_iff
    (hcov : cov.IsMetricCompatible) (hρ : MDiffAt ρ x) (hp : MDiffAt p x)
    (hU : MDiffAt (T% U) x) (hUU : ∀ᶠ y in 𝓝 x, inner ℝ (U y) (U y) = -1) :
    cov.divergenceBilin (perfectFluid ρ p U) x = 0 ↔
      mvfderiv I ρ x (U x) + (ρ x + p x) * cov.divergence U x = 0 ∧
        (ρ x + p x) • cov U x (U x) = -(gradient I p x + mvfderiv I p x (U x) • U x) := by
  have hU1 : inner ℝ (U x) (U x) = -1 := hUU.self_of_nhds
  have hacc := hcov.inner_cov_self_eq_zero hU hUU (U x)
  have hAU : inner ℝ ((ρ x + p x) • cov U x (U x) + gradient I p x +
      mvfderiv I p x (U x) • U x) (U x) = 0 := by
    simp only [PseudoInnerProductSpace.inner_add_left,
      PseudoInnerProductSpace.real_inner_smul_left, hacc, inner_gradient_left, hU1]
    ring
  rw [hcov.divergenceBilin_perfectFluid hρ hp hU]
  constructor
  · intro h
    have h1 := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (U x)) h
    simp only [add_apply, smul_apply, smul_eq_mul, PseudoInnerProductSpace.innerSL_apply, hAU,
      hU1, zero_apply] at h1
    have he : mvfderiv I ρ x (U x) + (ρ x + p x) * cov.divergence U x = 0 := by linarith
    refine ⟨he, ?_⟩
    rw [he, zero_smul, add_zero] at h
    have hA : (ρ x + p x) • cov U x (U x) + gradient I p x + mvfderiv I p x (U x) • U x = 0 :=
      PseudoInnerProductSpace.eq_zero_of_inner_eq_zero (𝕜 := ℝ) fun w ↦ by
        simpa only [PseudoInnerProductSpace.innerSL_apply, zero_apply] using
          congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L w) h
    rw [eq_neg_iff_add_eq_zero, ← add_assoc]
    exact hA
  · rintro ⟨he, hE⟩
    rw [he, zero_smul, add_zero, add_assoc, hE, neg_add_cancel, map_zero]

/-- **Conservation of dust is conservation of mass and geodesic flow**: for unit timelike `U`,
`div T = 0` if and only if `div (ρ U) = 0` and `ρ ∇_U U = 0`. -/
theorem IsMetricCompatible.divergenceBilin_dust_eq_zero_iff (hcov : cov.IsMetricCompatible)
    (hρ : MDiffAt ρ x) (hU : MDiffAt (T% U) x) (hUU : ∀ᶠ y in 𝓝 x, inner ℝ (U y) (U y) = -1) :
    cov.divergenceBilin (dust ρ U) x = 0 ↔
      cov.divergence (ρ • U) x = 0 ∧ ρ x • cov U x (U x) = 0 := by
  rw [dust,
    hcov.divergenceBilin_perfectFluid_eq_zero_iff (p := 0) hρ mdifferentiableAt_const hU hUU,
    cov.divergence_smul hU hρ]
  simp only [Pi.zero_apply, add_zero, gradient_zero, mvfderiv_zero, zero_apply, zero_smul,
    neg_zero]
  rw [add_comm (mvfderiv I ρ x (U x))]

/-- **Dust moves on geodesics where it has mass**: a conserved dust has `∇_U U = 0` wherever
`ρ ≠ 0`. -/
theorem IsMetricCompatible.cov_self_eq_zero_of_divergenceBilin_dust_eq_zero
    (hcov : cov.IsMetricCompatible) (hρ : MDiffAt ρ x) (hU : MDiffAt (T% U) x)
    (hUU : ∀ᶠ y in 𝓝 x, inner ℝ (U y) (U y) = -1)
    (h : cov.divergenceBilin (dust ρ U) x = 0) (hρ0 : ρ x ≠ 0) : cov U x (U x) = 0 :=
  (smul_eq_zero.1 ((hcov.divergenceBilin_dust_eq_zero_iff hρ hU hUU).1 h).2).resolve_left hρ0

end PerfectFluid

section ScalarField

variable [IsManifold I 2 M] {φ : M → ℝ} {V : ℝ → ℝ} {x : M}

/-- **The divergence of a scalar field** is `div T = (□φ - V'(φ)) dφ`, for a torsion-free
metric connection in every signature: `div (dφ ⊗ dφ) = Hess φ(∇φ, ·) + (□φ) dφ`, and
`d(½ ⟪∇φ, ∇φ⟫) = Hess φ(·, ∇φ)` cancels the Hessian term by its symmetry. -/
theorem IsMetricCompatible.divergenceBilin_scalarFieldStress (hcov : cov.IsMetricCompatible)
    (ht : cov.torsion = 0) (hφ : ContMDiffAt I 𝓘(ℝ) 2 φ x) (hV : DifferentiableAt ℝ V (φ x)) :
    cov.divergenceBilin (scalarFieldStress I φ V) x =
      (cov.laplacian φ x - deriv V (φ x)) • mvfderiv I φ x := by
  have hgrad := hφ.mdifferentiableAt_gradient
  have hdφ : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun y ↦ TangentSpace I y →L[ℝ] ℝ) y (mvfderiv I φ y)) x :=
    (contMDiffAt_trivial (n := 1) hφ).mdifferentiableAt one_ne_zero
  have hK := hdφ.smulRight_bundle hdφ
  have hφ1 : MDiffAt φ x := hφ.mdifferentiableAt two_ne_zero
  have ha : MDiffAt (fun y ↦ inner ℝ (gradient I φ y) (gradient I φ y)) x :=
    hgrad.inner_bundle hgrad
  have hhalf : DifferentiableAt ℝ (fun t : ℝ ↦ t / 2)
      (inner ℝ (gradient I φ x) (gradient I φ x)) :=
    differentiableAt_id.div_const 2
  have ha2 : MDiffAt (fun y ↦ inner ℝ (gradient I φ y) (gradient I φ y) / 2) x :=
    DifferentiableAt.comp_mdifferentiableAt
      (f := fun y ↦ inner ℝ (gradient I φ y) (gradient I φ y)) hhalf ha
  have hVφ : MDiffAt (fun y ↦ V (φ y)) x := hV.comp_mdifferentiableAt hφ1
  set f : M → ℝ := fun y ↦ inner ℝ (gradient I φ y) (gradient I φ y) / 2 + V (φ y) with hfdef
  have hf : MDiffAt f x := ha2.add hVφ
  have hT : scalarFieldStress I φ V = (fun y ↦ (mvfderiv I φ y).smulRight (mvfderiv I φ y)) -
      f • fun y ↦ (PseudoInnerProductSpace.innerSL :
        TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) := rfl
  have hdiv := hcov.divergenceBilin_smul_innerSL hf
  have hfg : (fun y ↦ f y • PseudoInnerProductSpace.innerSL (𝕜 := ℝ) (E := TangentSpace I y)) =
      f • fun y ↦ (PseudoInnerProductSpace.innerSL :
        TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) := rfl
  rw [hfg] at hdiv
  have hflat : (fun y ↦ (mvfderiv I φ y).smulRight (mvfderiv I φ y)) = fun y ↦
      (PseudoInnerProductSpace.innerSL (𝕜 := ℝ) (gradient I φ y)).smulRight
        (PseudoInnerProductSpace.innerSL (𝕜 := ℝ) (gradient I φ y)) := by
    funext y
    rw [innerSL_gradient]
  rw [hT, divergenceBilin_sub hK (hf.smul_section (mdifferentiableAt_innerSL x)), hdiv]
  ext v
  rw [sub_apply, hflat, hcov.divergenceBilin_flat_smulRight_flat hgrad hgrad]
  have hsymm : inner ℝ (cov (gradient I φ) x v) (gradient I φ x) =
      inner ℝ (cov (gradient I φ) x (gradient I φ x)) v := by
    rw [← hcov.hessian_eq_inner_cov_gradient hφ, ← hcov.hessian_eq_inner_cov_gradient hφ,
      cov.hessian_trivial_symm ht hφ]
  have hda := hcov.mvfderiv_inner_eq (fun _ ↦ v) hgrad hgrad
  beta_reduce at hda
  have h2 := mvfderiv_comp_apply_eq_deriv_mul (g := fun t : ℝ ↦ t / 2)
    (f := fun y ↦ inner ℝ (gradient I φ y) (gradient I φ y)) hhalf ha v
  beta_reduce at h2
  have hV2 := mvfderiv_comp_apply_eq_deriv_mul hV hφ1 v
  have hdf : mvfderiv I f x v =
      mvfderiv I (fun y ↦ inner ℝ (gradient I φ y) (gradient I φ y) / 2) x v +
      mvfderiv I (fun y ↦ V (φ y)) x v := by
    rw [hfdef, mvfderiv_fun_add ha2 hVφ, add_apply]
  have hd2 : deriv (fun t : ℝ ↦ t / 2) (inner ℝ (gradient I φ x) (gradient I φ x)) = 1 / 2 := by
    simp
  rw [hdf, h2, hV2, hda, hd2,
    PseudoInnerProductSpace.inner_comm (gradient I φ x) (cov (gradient I φ) x v), hsymm,
    inner_gradient_left, smul_apply, smul_eq_mul,
    show cov.divergence (gradient I φ) x = cov.laplacian φ x from rfl]
  ring

/-- **The Klein–Gordon equation conserves a scalar field**: `□φ = V'(φ)` gives `div T = 0`. -/
theorem IsMetricCompatible.divergenceBilin_scalarFieldStress_eq_zero
    (hcov : cov.IsMetricCompatible) (ht : cov.torsion = 0) (hφ : ContMDiffAt I 𝓘(ℝ) 2 φ x)
    (hV : DifferentiableAt ℝ V (φ x)) (hKG : cov.laplacian φ x = deriv V (φ x)) :
    cov.divergenceBilin (scalarFieldStress I φ V) x = 0 := by
  rw [hcov.divergenceBilin_scalarFieldStress ht hφ hV, hKG, sub_self, zero_smul]

/-- **Conservation of a scalar field is the Klein–Gordon equation** `□φ = V'(φ)` where
`dφ ≠ 0`. That hypothesis is needed: `φ ≡ 0` with `V(φ) = φ` has `T = 0` and `□φ ≠ V'(φ)`
(`EinsteinScalarTest.satisfiesEinstein_scalarFieldStress_and_not_kleinGordon`). -/
theorem IsMetricCompatible.divergenceBilin_scalarFieldStress_eq_zero_iff
    (hcov : cov.IsMetricCompatible) (ht : cov.torsion = 0) (hφ : ContMDiffAt I 𝓘(ℝ) 2 φ x)
    (hV : DifferentiableAt ℝ V (φ x)) (hdφ : mvfderiv I φ x ≠ 0) :
    cov.divergenceBilin (scalarFieldStress I φ V) x = 0 ↔
      cov.laplacian φ x = deriv V (φ x) := by
  rw [hcov.divergenceBilin_scalarFieldStress ht hφ hV, smul_eq_zero, sub_eq_zero,
    or_iff_left hdφ]

end ScalarField

end Conservation

section Einstein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 4 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 2]
  {Λ κ : ℝ} {x : M}

/-- **Einstein's equation moves a perfect fluid by the relativistic Euler equations**: a solution
with a perfect-fluid source and `κ ≠ 0` obeys the energy equation `U(ρ) + (ρ + p) div U = 0` and
the Euler equation `(ρ + p) ∇_U U = -(grad p + U(p) U)`. -/
theorem SatisfiesEinstein.energy_and_euler_of_perfectFluid (hcov : cov.IsMetricCompatible)
    (ht : cov.torsion = 0) {ρ p : M → ℝ} {U : Π x : M, TangentSpace I x}
    (h : cov.SatisfiesEinstein Λ κ (perfectFluid ρ p U)) (hκ : κ ≠ 0) (hρ : MDiffAt ρ x)
    (hp : MDiffAt p x) (hU : MDiffAt (T% U) x) (hUU : ∀ᶠ y in 𝓝 x, inner ℝ (U y) (U y) = -1) :
    mvfderiv I ρ x (U x) + (ρ x + p x) * cov.divergence U x = 0 ∧
      (ρ x + p x) • cov U x (U x) = -(gradient I p x + mvfderiv I p x (U x) • U x) :=
  (hcov.divergenceBilin_perfectFluid_eq_zero_iff hρ hp hU hUU).1
    (SatisfiesEinstein.divergenceBilin_eq_zero hcov ht h hκ x)

/-- **Einstein's equation conserves dust mass and moves dust on geodesics**: a solution with a
dust source and `κ ≠ 0` has `div (ρ U) = 0` and `ρ ∇_U U = 0`. -/
theorem SatisfiesEinstein.continuity_and_geodesic_of_dust (hcov : cov.IsMetricCompatible)
    (ht : cov.torsion = 0) {ρ : M → ℝ} {U : Π x : M, TangentSpace I x}
    (h : cov.SatisfiesEinstein Λ κ (dust ρ U)) (hκ : κ ≠ 0) (hρ : MDiffAt ρ x)
    (hU : MDiffAt (T% U) x) (hUU : ∀ᶠ y in 𝓝 x, inner ℝ (U y) (U y) = -1) :
    cov.divergence (ρ • U) x = 0 ∧ ρ x • cov U x (U x) = 0 :=
  (hcov.divergenceBilin_dust_eq_zero_iff hρ hU hUU).1
    (SatisfiesEinstein.divergenceBilin_eq_zero hcov ht h hκ x)

/-- **Einstein's equation moves dust on geodesics where it has mass**: `∇_U U = 0` where
`ρ ≠ 0`. -/
theorem SatisfiesEinstein.cov_self_eq_zero_of_dust (hcov : cov.IsMetricCompatible)
    (ht : cov.torsion = 0) {ρ : M → ℝ} {U : Π x : M, TangentSpace I x}
    (h : cov.SatisfiesEinstein Λ κ (dust ρ U)) (hκ : κ ≠ 0) (hρ : MDiffAt ρ x)
    (hU : MDiffAt (T% U) x) (hUU : ∀ᶠ y in 𝓝 x, inner ℝ (U y) (U y) = -1) (hρ0 : ρ x ≠ 0) :
    cov U x (U x) = 0 :=
  hcov.cov_self_eq_zero_of_divergenceBilin_dust_eq_zero hρ hU hUU
    (SatisfiesEinstein.divergenceBilin_eq_zero hcov ht h hκ x) hρ0

/-- **Einstein's equation imposes the Klein–Gordon equation** `□φ = V'(φ)` on a scalar-field
source, wherever `dφ ≠ 0`. That hypothesis is forced: flat space with `φ ≡ 0`, `V(φ) = φ`
satisfies every other hypothesis, at every coupling, and `□φ = 0 ≠ 1 = V'(φ)`
(`EinsteinScalarTest.satisfiesEinstein_scalarFieldStress_and_not_kleinGordon`,
`tests/EinsteinScalar.lean`). -/
theorem SatisfiesEinstein.kleinGordon_of_scalarFieldStress (hcov : cov.IsMetricCompatible)
    (ht : cov.torsion = 0) {φ : M → ℝ} {V : ℝ → ℝ}
    (h : cov.SatisfiesEinstein Λ κ (scalarFieldStress I φ V)) (hκ : κ ≠ 0)
    (hφ : ContMDiffAt I 𝓘(ℝ) 2 φ x) (hV : DifferentiableAt ℝ V (φ x))
    (hdφ : mvfderiv I φ x ≠ 0) : cov.laplacian φ x = deriv V (φ x) :=
  (hcov.divergenceBilin_scalarFieldStress_eq_zero_iff ht hφ hV hdφ).1
    (SatisfiesEinstein.divergenceBilin_eq_zero hcov ht h hκ x)

end Einstein

end CovariantDerivative
