/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.LieDerivative
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Hessian
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Hessian.Function
public import PseudoRiemannian.ToMathlib.LinearAlgebra.BilinearForm.Trace
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.MetricDivergence

/-!
# Killing fields in arbitrary signature

A Killing field is a differentiable native tangent section whose intrinsic metric Lie derivative
vanishes. Differentiability is part of the predicate, so the total derivative's zero convention
at singular points cannot certify a nondifferentiable field. No connection enters the definition.

For a torsion-free metric connection, we prove the usual skew-adjoint characterization and zero
divergence. A gradient is Killing exactly when its covariant Hessian vanishes. A Killing field `X`
turns a symmetric tensor `T` into the current `(T(X, ·))♯`, whose divergence is `(div T)(X)`, so a
conserved `T` gives a conserved current (Noether's theorem for symmetric tensors; with
`T` the stress-energy tensor and `X = ∂_t`, energy conservation).

## Main definitions

* `PseudoRiemannian.IsKilling I X`: `X` is a differentiable Killing field.

## Main statements

* `PseudoRiemannian.isKilling_iff_cov`: `∇X` is skew-adjoint (O'Neill, Proposition 9.25).
* `PseudoRiemannian.IsKilling.divergence_eq_zero`: Killing fields are divergence-free.
* `PseudoRiemannian.IsKilling.divergence_sharpL`, `divergence_sharpL_eq_zero`: **the conserved
  current of a Killing field**.
* `PseudoRiemannian.divergence_sharpL_eq_add_metricInner_lieDerivativeMetric`: for any field `X`
  and symmetric `T`, `div ((T(X, ·))♯) = (div T)(X) + ½ ⟨T, 𝓛_X g⟩`.
* `PseudoRiemannian.lieDerivativeMetric_gradient`, `isKilling_gradient_iff`: gradients.

## References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Chapter 9 (Killing vector fields).
-/

public section

open Bundle NormedSpace
open scoped Manifold ContDiff

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {X Y : ∀ x : M, TangentSpace I x}

/-- A differentiable tangent field with vanishing intrinsic metric Lie derivative. -/
@[expose] def IsKilling (I : ModelWithCorners ℝ E H)
    [IsManifold I 2 M] [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
    [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
    (X : ∀ x : M, TangentSpace I x) : Prop :=
  MDifferentiable I I.tangent (T% X) ∧ lieDerivativeMetric I X = 0

theorem IsKilling.mdifferentiable (hX : IsKilling I X) :
    MDifferentiable I I.tangent (T% X) := hX.1

theorem IsKilling.lieDerivativeMetric_eq_zero (hX : IsKilling I X) :
    lieDerivativeMetric I X = 0 := hX.2

@[simp] theorem isKilling_zero : IsKilling I (0 : ∀ x : M, TangentSpace I x) :=
  ⟨mdifferentiable_zeroSection ℝ (TangentSpace I), lieDerivativeMetric_zero⟩

theorem IsKilling.add (hX : IsKilling I X) (hY : IsKilling I Y) :
    IsKilling I (X + Y) := by
  refine ⟨fun x ↦ mdifferentiableAt_add_section (hX.1 x) (hY.1 x), funext fun x ↦ ?_⟩
  rw [lieDerivativeMetric_add (hX.1 x) (hY.1 x), hX.2, hY.2]
  ext u v
  simp

theorem IsKilling.const_smul (hX : IsKilling I X) (c : ℝ) : IsKilling I (c • X) := by
  refine ⟨fun x ↦ mdifferentiableAt_const.smul_section (hX.1 x), funext fun x ↦ ?_⟩
  rw [lieDerivativeMetric_const_smul c (hX.1 x), hX.2]
  ext u v
  simp

variable {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

/-- The Killing equation is the skew-adjointness of the covariant derivative for any
torsion-free metric connection (O'Neill, Proposition 9.25). -/
theorem isKilling_iff_cov (hcov : cov.IsMetricCompatible) (hT : cov.torsion = 0) :
    IsKilling I X ↔ MDifferentiable I I.tangent (T% X) ∧
      ∀ x (u v : TangentSpace I x),
        inner ℝ (cov X x u) v + inner ℝ u (cov X x v) = 0 := by
  constructor
  · intro hX
    refine ⟨hX.1, fun x u v ↦ ?_⟩
    rw [← lieDerivativeMetric_eq_cov hcov hT (hX.1 x), hX.2]
    rfl
  · rintro ⟨hX, h⟩
    refine ⟨hX, ?_⟩
    ext x u v
    rw [lieDerivativeMetric_eq_cov hcov hT (hX x)]
    exact h x u v

/-- Killing fields have zero divergence for a torsion-free metric connection in every signature. -/
theorem IsKilling.divergence_eq_zero (hX : IsKilling I X)
    (hcov : cov.IsMetricCompatible) (hT : cov.torsion = 0) : cov.divergence X = 0 := by
  funext x
  have h := ((isKilling_iff_cov hcov hT).mp hX).2 x
  have hskew :
      (PseudoInnerProductSpace.innerSL (𝕜 := ℝ) (E := TangentSpace I x)).toBilinForm.IsSkewAdjoint
        (cov X x).toLinearMap := by
    intro u v
    change PseudoInnerProductSpace.innerSL (𝕜 := ℝ) (cov X x u) v =
      PseudoInnerProductSpace.innerSL (𝕜 := ℝ) u (-cov X x v)
    rw [map_neg, PseudoInnerProductSpace.innerSL_apply, PseudoInnerProductSpace.innerSL_apply]
    exact eq_neg_of_add_eq_zero_left (h u v)
  exact hskew.trace_eq_zero PseudoInnerProductSpace.toBilinForm_nondegenerate (by norm_num)

/-- **The conserved current of a Killing field**: for a symmetric field `T` of bilinear forms and
a Killing field `X`, `div ((T(X, ·))♯) = (div T)(X)` for a torsion-free metric connection, in every
signature; the term `⟨T, ∇X♭⟩` of `IsMetricCompatible.divergence_sharpL` pairs a symmetric with
an antisymmetric form. -/
theorem IsKilling.divergence_sharpL (hX : IsKilling I X) (hcov : cov.IsMetricCompatible)
    (hT : cov.torsion = 0) {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hsymm : ∀ x u v, T x u v = T x v u) {x : M}
    (hTd : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (T y)) x) :
    cov.divergence (fun y ↦ PseudoInnerProductSpace.sharpL (TangentSpace I y) (T y (X y))) x =
      cov.divergenceBilin T x (X x) := by
  rw [hcov.divergence_sharpL hTd (hX.1 x),
    PseudoInnerProductSpace.metricInner_eq_zero_of_symm_of_antisymm (hsymm x) fun u w ↦ ?_,
    add_zero]
  have h := ((isKilling_iff_cov hcov hT).mp hX).2 x u w
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    PseudoInnerProductSpace.innerSL_apply, PseudoInnerProductSpace.innerSL_apply,
    PseudoInnerProductSpace.inner_comm u (cov X x w)] at *
  linarith

/-- **A Killing field makes a conserved symmetric tensor into a conserved current**:
`div T = 0` gives `div ((T(X, ·))♯) = 0`. With `T` a divergence-free stress-energy tensor, for
instance of any solution of Einstein's equation, and `X` a Killing field, this is the conservation
of the corresponding energy or momentum. -/
theorem IsKilling.divergence_sharpL_eq_zero (hX : IsKilling I X) (hcov : cov.IsMetricCompatible)
    (hT : cov.torsion = 0) {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hsymm : ∀ x u v, T x u v = T x v u) {x : M}
    (hTd : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (T y)) x)
    (hdiv : cov.divergenceBilin T x = 0) :
    cov.divergence (fun y ↦ PseudoInnerProductSpace.sharpL (TangentSpace I y) (T y (X y))) x =
      0 := by
  rw [hX.divergence_sharpL hcov hT hsymm hTd, hdiv, zero_apply]

/-- **The divergence of the current of a symmetric tensor along any field**: for a symmetric field
`T` of bilinear forms and a field `X`, both differentiable at `x`,
`div ((T(X, ·))♯) = (div T)(X) + ½ ⟨T, 𝓛_X g⟩` for a torsion-free metric connection, in every
signature. The term `⟨T, ∇X♭⟩` of `IsMetricCompatible.divergence_sharpL` sees only the symmetric
part `½ 𝓛_X g` of `∇X♭` (`lieDerivativeMetric_eq_cov`). For a Killing field it vanishes
(`IsKilling.divergence_sharpL`); for `T = 𝓛_X g` it is `½ |T|²`. -/
theorem divergence_sharpL_eq_add_metricInner_lieDerivativeMetric
    (hcov : cov.IsMetricCompatible) (hT : cov.torsion = 0)
    {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hsymm : ∀ x u v, T x u v = T x v u) {x : M}
    (hTd : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (T y)) x)
    (hX : MDiffAt (T% X) x) :
    cov.divergence (fun y ↦ PseudoInnerProductSpace.sharpL (TangentSpace I y) (T y (X y))) x =
      cov.divergenceBilin T x (X x) +
        2⁻¹ * PseudoInnerProductSpace.metricInner (T x) (lieDerivativeMetric I X x) := by
  set A : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
    (PseudoInnerProductSpace.innerSL : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) ∘L
      cov X x with hA
  have hL : PseudoInnerProductSpace.metricInner (T x) (lieDerivativeMetric I X x) =
      2 * PseudoInnerProductSpace.metricInner (T x) A := by
    have h0 := PseudoInnerProductSpace.metricInner_eq_zero_of_symm_of_antisymm (hsymm x)
      (k := (2 : ℝ) • A - lieDerivativeMetric I X x) fun u w ↦ by
        rw [sub_apply, sub_apply, sub_apply, sub_apply, smul_apply, smul_apply, smul_apply,
          smul_apply, lieDerivativeMetric_eq_cov hcov hT hX, lieDerivativeMetric_eq_cov hcov hT hX, hA,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          PseudoInnerProductSpace.innerSL_apply, PseudoInnerProductSpace.innerSL_apply,
          smul_eq_mul, smul_eq_mul, PseudoInnerProductSpace.inner_comm u (cov X x w),
          PseudoInnerProductSpace.inner_comm w (cov X x u)]
        ring
    rw [PseudoInnerProductSpace.metricInner_sub_right,
      PseudoInnerProductSpace.metricInner_smul_right] at h0
    linarith
  rw [hcov.divergence_sharpL hTd hX, hL]
  ring

/-- The metric Lie derivative along a gradient is twice its Hessian for a torsion-free metric
connection. This uses symmetry of the actual covariant Hessian, not a separate Hessian carrier. -/
theorem lieDerivativeMetric_gradient (hcov : cov.IsMetricCompatible) (hT : cov.torsion = 0)
    {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (u v : TangentSpace I x) :
    lieDerivativeMetric I (gradient I f) x u v =
      2 * cov.hessian (CovariantDerivative.trivial I M ℝ) f x u v := by
  rw [lieDerivativeMetric_eq_cov hcov hT hf.mdifferentiableAt_gradient,
    PseudoInnerProductSpace.inner_comm u,
    ← hcov.hessian_eq_inner_cov_gradient hf u v,
    ← hcov.hessian_eq_inner_cov_gradient hf v u,
    cov.hessian_trivial_symm hT hf v u]
  ring

/-- A gradient is Killing precisely when its covariant Hessian vanishes. -/
theorem isKilling_gradient_iff (hcov : cov.IsMetricCompatible) (hT : cov.torsion = 0)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) :
    IsKilling I (gradient I f) ↔ cov.hessian (CovariantDerivative.trivial I M ℝ) f = 0 := by
  constructor
  · intro h
    ext x u v
    have hz := congrArg (fun A ↦ A x u v) h.2
    rw [lieDerivativeMetric_gradient hcov hT (hf x)] at hz
    change 2 * cov.hessian (CovariantDerivative.trivial I M ℝ) f x u v = 0 at hz
    change cov.hessian (CovariantDerivative.trivial I M ℝ) f x u v = 0
    linarith
  · intro h
    refine ⟨hf.mdifferentiable_gradient, ?_⟩
    ext x u v
    rw [lieDerivativeMetric_gradient hcov hT (hf x), h]
    simp

end PseudoRiemannian
