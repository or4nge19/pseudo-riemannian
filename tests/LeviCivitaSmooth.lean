/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivitaSmooth
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Minkowski

/-! # Regularity checks for positive and indefinite constant metrics -/

public section

open Bundle CovariantDerivative PseudoRiemannian
open scoped Manifold ContDiff Bundle

section ConstantMetric

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [PseudoInnerProductSpace ℝ V]

attribute [local instance] tangentPseudoInnerProductSpace

-- The connection produced by Koszul is analytic, smooth, and continuous in degree zero.
example : ContMDiffCovariantDerivative (pseudoLeviCivitaConnection 𝓘(ℝ, V) V) ω :=
  contMDiffCovariantDerivative_pseudoLeviCivitaConnection_analytic 𝓘(ℝ, V) V

example : ContMDiffCovariantDerivative (pseudoLeviCivitaConnection 𝓘(ℝ, V) V) ∞ :=
  contMDiffCovariantDerivative_pseudoLeviCivitaConnection_infty 𝓘(ℝ, V) V

example : ContMDiffCovariantDerivative (pseudoLeviCivitaConnection 𝓘(ℝ, V) V) 0 :=
  contMDiffCovariantDerivative_pseudoLeviCivitaConnection 𝓘(ℝ, V) V

end ConstantMetric

section Minkowski

-- One positive and one negative direction: positivity cannot discharge this test.
attribute [local instance] PseudoInnerProductSpace.prodDiff tangentPseudoInnerProductSpace

example : pseudoInner ℝ ((0, 1) : ℝ × ℝ) ((0, 1) : ℝ × ℝ) = -1 := by
  norm_num [PseudoInnerProductSpace.prodDiff]

example : IsLorentzian 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) := isLorentzian_prodDiff ℝ

example : ContMDiffCovariantDerivative (pseudoLeviCivitaConnection 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) ω :=
  contMDiffCovariantDerivative_pseudoLeviCivitaConnection_analytic 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)

end Minkowski

section Positive

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

attribute [local instance] tangentPseudoInnerProductSpace

example : ContMDiffCovariantDerivative (pseudoLeviCivitaConnection 𝓘(ℝ, V) V) ω :=
  contMDiffCovariantDerivative_pseudoLeviCivitaConnection_analytic 𝓘(ℝ, V) V

end Positive

section RiemannianBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffPseudoRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

-- A Riemannian bundle supplies the existing inner product without an extra adapter.
example : ContMDiffCovariantDerivative (pseudoLeviCivitaConnection I M) ∞ :=
  contMDiffCovariantDerivative_pseudoLeviCivitaConnection_infty I M

end RiemannianBundle
