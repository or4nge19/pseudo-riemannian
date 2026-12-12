/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion

/-!
# The Lie derivative of a pseudo-Riemannian metric

The Lie derivative of the metric along a vector field `X` is
`(𝓛_X g)(U, V) = X ⟪U, V⟫ - ⟪[X, U], V⟫ - ⟪U, [X, V]⟫` (O'Neill, Definition 2.16 and the proof of
Proposition 9.21). This expression is tensorial in `U` and `V`, so it defines a continuous
bilinear form on each tangent space (`TensorialAt.mkHom₂`); no connection enters. For a
metric-compatible connection `∇` it is `⟪∇_U X, V⟫ + ⟪U, ∇_V X⟫` plus two torsion terms, and the
torsion terms vanish for the Levi-Civita connection. No positive definiteness and no norm on the
tangent fibres is used.

## Main definitions

* `PseudoRiemannian.lieDerivativeMetric I X x`: the Lie derivative of the metric along `X`, at
  `x`.

## Main statements

* `PseudoRiemannian.lieDerivativeMetric_apply`: its value on differentiable fields.
* `PseudoRiemannian.lieDerivativeMetric_symm`: it is symmetric.
* `PseudoRiemannian.lieDerivativeMetric_eq_cov_add_torsion`, `lieDerivativeMetric_eq_cov`: the
  formula through a metric-compatible connection, with its torsion terms, and through a
  torsion-free one.

## References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Definition 2.16, Propositions 9.21 and 9.25.
-/

public section

open Bundle FiberBundle
open scoped Manifold ContDiff

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [CompleteSpace E]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {X U V : ∀ x : M, TangentSpace I x} {x : M}

/-- The intrinsic metric Lie derivative, before tensorial factorization. -/
@[expose] noncomputable def lieDerivativeMetricAux
    (X U V : ∀ x : M, TangentSpace I x) (x : M) : ℝ :=
  d% (fun y ↦ inner ℝ (U y) (V y)) x (X x) -
    inner ℝ (VectorField.mlieBracket I X U x) (V x) -
    inner ℝ (U x) (VectorField.mlieBracket I X V x)

theorem tensorial_lieDerivativeMetricAux₁ (X V : ∀ x : M, TangentSpace I x)
    (hV : MDiffAt (T% V) x) :
    TensorialAt I E (lieDerivativeMetricAux X · V x) x where
  smul hf hU := by
    simp [lieDerivativeMetricAux, mvfderiv_fun_mul hf (hU.pseudoInner_bundle hV),
      VectorField.mlieBracket_smul_right hf hU, PseudoInnerProductSpace.inner_add_left]
    ring
  add hU hU' := by
    simp [lieDerivativeMetricAux,
      mvfderiv_fun_add (hU.pseudoInner_bundle hV) (hU'.pseudoInner_bundle hV),
      VectorField.mlieBracket_add_right hU hU', PseudoInnerProductSpace.inner_add_left]
    abel

theorem tensorial_lieDerivativeMetricAux₂ (X U : ∀ x : M, TangentSpace I x)
    (hU : MDiffAt (T% U) x) :
    TensorialAt I E (lieDerivativeMetricAux X U · x) x where
  smul hf hV := by
    simp [lieDerivativeMetricAux, mvfderiv_fun_mul hf (hU.pseudoInner_bundle hV),
      VectorField.mlieBracket_smul_right hf hV, PseudoInnerProductSpace.inner_add_right,
      PseudoInnerProductSpace.inner_smul_right]
    ring
  add hV hV' := by
    simp [lieDerivativeMetricAux,
      mvfderiv_fun_add (hU.pseudoInner_bundle hV) (hU.pseudoInner_bundle hV'),
      VectorField.mlieBracket_add_right hV hV', PseudoInnerProductSpace.inner_add_right]
    abel

variable [FiniteDimensional ℝ E]

/-- The Lie derivative of the metric along `X`, as a continuous bilinear form on each tangent
space. Its evaluation formula holds on differentiable test fields; `X` need not be regular. -/
@[expose] noncomputable def lieDerivativeMetric (I : ModelWithCorners ℝ E H)
    [IsManifold I 2 M] [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
    [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
    (X : ∀ x : M, TangentSpace I x) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  TensorialAt.mkHom₂ (lieDerivativeMetricAux X · · x) x
    (tensorial_lieDerivativeMetricAux₁ X) (tensorial_lieDerivativeMetricAux₂ X)

theorem lieDerivativeMetric_apply (hU : MDiffAt (T% U) x) (hV : MDiffAt (T% V) x) :
    lieDerivativeMetric I X x (U x) (V x) =
      d% (fun y ↦ inner ℝ (U y) (V y)) x (X x) -
        inner ℝ (VectorField.mlieBracket I X U x) (V x) -
        inner ℝ (U x) (VectorField.mlieBracket I X V x) :=
  TensorialAt.mkHom₂_apply _ _ hU hV

theorem lieDerivativeMetric_apply_eq_extend (u v : TangentSpace I x) :
    lieDerivativeMetric I X x u v =
      lieDerivativeMetricAux X (extend E u) (extend E v) x := rfl

theorem lieDerivativeMetric_symm (u v : TangentSpace I x) :
    lieDerivativeMetric I X x u v = lieDerivativeMetric I X x v u := by
  simp only [lieDerivativeMetric_apply_eq_extend, lieDerivativeMetricAux]
  rw [show (fun y ↦ inner ℝ (extend E u y) (extend E v y)) =
      (fun y ↦ inner ℝ (extend E v y) (extend E u y)) from
    funext fun y ↦ PseudoInnerProductSpace.inner_comm _ _]
  rw [PseudoInnerProductSpace.inner_comm (VectorField.mlieBracket I X (extend E u) x),
    PseudoInnerProductSpace.inner_comm (VectorField.mlieBracket I X (extend E v) x)]
  ring

@[simp] theorem lieDerivativeMetric_zero :
    lieDerivativeMetric I (0 : ∀ x : M, TangentSpace I x) = 0 := by
  ext x u v
  simp [lieDerivativeMetric_apply_eq_extend, lieDerivativeMetricAux]

theorem lieDerivativeMetric_add {Y : ∀ x : M, TangentSpace I x}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    lieDerivativeMetric I (X + Y) x =
      lieDerivativeMetric I X x + lieDerivativeMetric I Y x := by
  ext u v
  simp [lieDerivativeMetric_apply_eq_extend, lieDerivativeMetricAux,
    VectorField.mlieBracket_add_left hX hY, PseudoInnerProductSpace.inner_add_left,
    PseudoInnerProductSpace.inner_add_right]
  ring

theorem lieDerivativeMetric_const_smul (c : ℝ) (hX : MDiffAt (T% X) x) :
    lieDerivativeMetric I (c • X) x = c • lieDerivativeMetric I X x := by
  ext u v
  simp [lieDerivativeMetric_apply_eq_extend, lieDerivativeMetricAux,
    VectorField.mlieBracket_const_smul_left hX, PseudoInnerProductSpace.inner_smul_right]
  ring

variable {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

/-- Metric compatibility expresses the intrinsic Lie derivative through the connection and its
torsion, with one torsion term in each slot. -/
theorem lieDerivativeMetric_eq_cov_add_torsion (hcov : cov.IsPseudoMetricCompatible)
    (hX : MDiffAt (T% X) x) (u v : TangentSpace I x) :
    lieDerivativeMetric I X x u v =
      inner ℝ (cov X x u) v + inner ℝ u (cov X x v) +
        inner ℝ (cov.torsion x (X x) u) v + inner ℝ u (cov.torsion x (X x) v) := by
  let U := extend E u
  let V := extend E v
  have hU : MDiffAt (T% U) x := mdifferentiableAt_extend ..
  have hV : MDiffAt (T% V) x := mdifferentiableAt_extend ..
  have h := lieDerivativeMetric_apply (X := X) hU hV
  rw [hcov.mvfderiv_inner_eq X hU hV] at h
  have hTU := cov.torsion_apply hX hU
  have hTV := cov.torsion_apply hX hV
  have hbU : VectorField.mlieBracket I X U x =
      cov U x (X x) - cov X x (U x) - cov.torsion x (X x) (U x) := by
    rw [hTU]
    abel
  have hbV : VectorField.mlieBracket I X V x =
      cov V x (X x) - cov X x (V x) - cov.torsion x (X x) (V x) := by
    rw [hTV]
    abel
  rw [hbU, hbV] at h
  simp only [U, V, FiberBundle.extend_apply_self,
    PseudoInnerProductSpace.inner_sub_left, PseudoInnerProductSpace.inner_sub_right] at h
  rw [h]
  ring

/-- For a torsion-free metric connection, the metric Lie derivative is the symmetrized
covariant derivative of the field, in every signature. -/
theorem lieDerivativeMetric_eq_cov (hcov : cov.IsPseudoMetricCompatible) (hT : cov.torsion = 0)
    (hX : MDiffAt (T% X) x) (u v : TangentSpace I x) :
    lieDerivativeMetric I X x u v = inner ℝ (cov X x u) v + inner ℝ u (cov X x v) := by
  simpa [hT] using lieDerivativeMetric_eq_cov_add_torsion hcov hX u v

end PseudoRiemannian
