/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Einstein
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.EinsteinLeviCivita

/-!
# The contracted Bianchi identity and conservation at finite regularity

For a `C³` metric on a `C⁴` manifold with corners the Levi-Civita connection is `C²` by instance
(`CovariantDerivative.instContMDiffCovariantDerivativePseudoLeviCivitaConnectionTwo`), so
`d scal = 2 div Ric`, `div G = 0` and the conservation `div T = 0` of a solution of Einstein's
equation with `κ ≠ 0` apply with exactly these binders and no smoothness.
-/

public section

open CovariantDerivative PseudoRiemannian
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 4 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 3 E (TangentSpace I : M → Type _)]

example (x : M) :
    mvfderiv I (pseudoLeviCivitaConnection I M).scalarCurvature x =
      (2 : ℝ) • (pseudoLeviCivitaConnection I M).divergenceBilin
        (pseudoLeviCivitaConnection I M).ricci x :=
  mvfderiv_scalarCurvature_pseudoLeviCivitaConnection x

example (x : M) :
    (pseudoLeviCivitaConnection I M).divergenceBilin
      (pseudoLeviCivitaConnection I M).einsteinTensor x = 0 :=
  divergenceBilin_einsteinTensor_pseudoLeviCivitaConnection x

example {Λ κ : ℝ} {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (h : SatisfiesEinstein I M Λ κ T) (hκ : κ ≠ 0) (x : M) :
    (pseudoLeviCivitaConnection I M).divergenceBilin T x = 0 :=
  h.divergenceBilin_eq_zero hκ x
