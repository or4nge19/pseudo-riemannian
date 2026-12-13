/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ContractedBianchi
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.MFDeriv.LocallyConstant

/-!
# Schur's lemma

If the Ricci curvature of a torsion-free metric connection is a pointwise multiple of the metric,
`Ric = f g` for some function `f`, then `(n - 2) df = 0`. Tracing gives `scal = n f`, and the
contracted Bianchi identity `d scal = 2 div Ric = 2 df` then reads `n df = 2 df`. Outside
dimension two `f` is therefore locally constant, and constant on a preconnected manifold: the
connection is Einstein with a constant factor. No regularity of `f` is assumed: it is forced.

In dimension two the identity is empty: every torsion-free metric connection on a surface has
`Ric = (scal / 2) g`, whatever `scal` is
(`CovariantDerivative.IsPseudoMetricCompatible.ricci_eq_smul_of_finrank_eq_two`). Constancy, as opposed to local constancy, needs preconnectedness.

## Main statements

* `CovariantDerivative.IsPseudoMetricCompatible.sub_two_smul_mvfderiv_eq_zero_of_ricci_eq`:
  `Ric = f g` gives `(n - 2) df = 0`.
* `CovariantDerivative.IsPseudoMetricCompatible.isLocallyConstant_of_ricci_eq`: in dimension
  `n ≠ 2`, `f` is locally constant.
* `CovariantDerivative.IsPseudoMetricCompatible.apply_eq_of_ricci_eq`: on a preconnected manifold
  of dimension `n ≠ 2`, `f` is constant.

## Implementation notes

The setting is that of the contracted Bianchi identity: a torsion-free metric connection of class
`C²` on a `C⁴` manifold with corners, with a `C²` metric of any signature. This beats the smooth
Riemannian and Lorentzian statements by assuming neither smoothness, nor a signature, nor a
regularity of `f`, nor the Levi-Civita connection of the metric.

## References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press
  (1983), Exercise 3.21.
* Arthur L. Besse, *Einstein Manifolds*, Springer (1987), Theorem 1.97.
-/

public section

open Bundle Module Set
open scoped Manifold ContDiff Topology

namespace CovariantDerivative.IsPseudoMetricCompatible

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 4 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 2] (hcov : cov.IsPseudoMetricCompatible)
  (ht : cov.torsion = 0) {f : M → ℝ}
  (hf : ∀ y, cov.ricci y = f y • PseudoInnerProductSpace.pseudoInnerSL)

include hf

omit [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)] in
/-- In positive dimension `Ric = f g` forces `f = scal / n`, hence `f` is differentiable. -/
theorem eq_inv_smul_scalarCurvature_of_ricci_eq (hn : finrank ℝ E ≠ 0) :
    f = (finrank ℝ E : ℝ)⁻¹ • cov.scalarCurvature := by
  funext y
  rw [Pi.smul_apply, smul_eq_mul, cov.scalarCurvature_eq_mul_finrank (hf y), mul_comm,
    mul_inv_cancel_right₀ (Nat.cast_ne_zero.mpr hn)]

include hcov ht

/-- **Schur's lemma**: if `Ric = f g` for a torsion-free metric connection, then
`(n - 2) df = 0`, in every signature and with no regularity assumed of `f`. -/
theorem sub_two_smul_mvfderiv_eq_zero_of_ricci_eq (x : M) :
    ((finrank ℝ E : ℝ) - 2) • mvfderiv I f x = 0 := by
  rcases eq_or_ne (finrank ℝ E) 0 with h0 | h0
  · have : Subsingleton E := Module.finrank_zero_iff.mp h0
    have : Subsingleton (TangentSpace I x) := inferInstanceAs (Subsingleton E)
    ext v
    rw [Subsingleton.elim v 0, map_zero, zero_apply]
  have hf' := eq_inv_smul_scalarCurvature_of_ricci_eq hf h0
  have hfd : MDifferentiableAt I 𝓘(ℝ) f x := by
    rw [hf']
    exact (cov.mdifferentiableAt_scalarCurvature x).const_smul _
  have hric : cov.ricci = fun y ↦ f y • PseudoInnerProductSpace.pseudoInnerSL := funext hf
  have hdiv : cov.divergenceBilin cov.ricci x = mvfderiv I f x := by
    rw [hric]
    exact hcov.divergenceBilin_smul_pseudoInnerSL hfd
  have hscal : cov.scalarCurvature = (finrank ℝ E : ℝ) • f := by
    funext y
    rw [cov.scalarCurvature_eq_mul_finrank (hf y), Pi.smul_apply, smul_eq_mul, mul_comm]
  have hd : mvfderiv I cov.scalarCurvature x = (finrank ℝ E : ℝ) • mvfderiv I f x := by
    rw [hscal]
    exact const_smul_mfderiv hfd _
  have hmain := hcov.mvfderiv_scalarCurvature ht x
  rw [hd, hdiv] at hmain
  rw [sub_smul, hmain, sub_self]

/-- **Schur's lemma**: in every dimension other than two, `Ric = f g` for a torsion-free metric
connection makes `f` locally constant. -/
theorem isLocallyConstant_of_ricci_eq (hn : finrank ℝ E ≠ 2) : IsLocallyConstant f := by
  rcases eq_or_ne (finrank ℝ E) 0 with h0 | h0
  · have : Subsingleton E := Module.finrank_zero_iff.mp h0
    have : Subsingleton H := ⟨fun a b ↦ I.injective (Subsingleton.elim _ _)⟩
    have : DiscreteTopology M := discreteTopology_iff_isOpen_singleton.mpr fun x ↦ by
      rw [← Set.eq_singleton_iff_unique_mem.mpr ⟨mem_chart_source H x, fun y hy ↦
        (chartAt H x).injOn hy (mem_chart_source H x) (Subsingleton.elim _ _)⟩]
      exact (chartAt H x).open_source
    exact IsLocallyConstant.of_discrete f
  have hf' := eq_inv_smul_scalarCurvature_of_ricci_eq hf h0
  have hfd : MDifferentiable I 𝓘(ℝ) f := by
    rw [hf']
    exact fun y ↦ (cov.mdifferentiableAt_scalarCurvature y).const_smul _
  refine isLocallyConstant_of_mfderiv_eq_zero hfd fun x ↦ mvfderiv_eq_zero_iff.mp ?_
  have hn' : (finrank ℝ E : ℝ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn)
  exact (smul_eq_zero.mp (hcov.sub_two_smul_mvfderiv_eq_zero_of_ricci_eq ht hf x)).resolve_left hn'

/-- **Schur's lemma**: on a preconnected manifold of dimension other than two, `Ric = f g` for a
torsion-free metric connection makes `f` constant. -/
theorem apply_eq_of_ricci_eq [PreconnectedSpace M] (hn : finrank ℝ E ≠ 2) (x y : M) :
    f x = f y :=
  (hcov.isLocallyConstant_of_ricci_eq ht hf hn).apply_eq_of_preconnectedSpace x y

end CovariantDerivative.IsPseudoMetricCompatible
