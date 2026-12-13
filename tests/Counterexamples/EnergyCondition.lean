/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.EnergyCondition
public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo.Minkowski

/-!
# Null nonnegativity does not give timelike nonnegativity

On the Minkowski plane `ℝ^{1, 1}` the form `-g` vanishes on the null cone and is negative on the
timelike `e₀`. So `PseudoInnerProductSpace.NonnegOnTimelikeCone.nonnegOnNullCone` has no
converse: the null convergence condition is strictly weaker than the timelike one, and the null
energy condition than the weak one.

## Main statements

* `Counterexample.EnergyCondition.nonnegOnNullCone_neg`: `-g` is nonnegative on the null cone.
* `Counterexample.EnergyCondition.not_nonnegOnTimelikeCone_neg`: `-g` is negative on `e₀`.
-/

@[expose] public section

open PseudoInnerProductSpace

namespace Counterexample.EnergyCondition

attribute [local instance] ofIndefiniteDiagonal

/-- `-g` is nonnegative on the null cone of `ℝ^{1, 1}`. -/
theorem nonnegOnNullCone_neg :
    NonnegOnNullCone (-pseudoInnerSL : (Fin 1 ⊕ Fin 1 → ℝ) →L[ℝ] (Fin 1 ⊕ Fin 1 → ℝ) →L[ℝ] ℝ) := by
  intro v hv
  rw [neg_apply, neg_apply, pseudoInnerSL_apply, hv,
    neg_zero]

/-- `-g` is negative on the timelike vector `e₀` of `ℝ^{1, 1}`. -/
theorem not_nonnegOnTimelikeCone_neg :
    ¬NonnegOnTimelikeCone
      (-pseudoInnerSL : (Fin 1 ⊕ Fin 1 → ℝ) →L[ℝ] (Fin 1 ⊕ Fin 1 → ℝ) →L[ℝ] ℝ) := fun h ↦ by
  have h₀ := h _ isTimelike_single
  have ht : 0 < pseudoInner ℝ (Pi.single (Sum.inl 0) 1 : Fin 1 ⊕ Fin 1 → ℝ)
      (Pi.single (Sum.inl 0) 1) := isTimelike_single
  rw [neg_apply, neg_apply, pseudoInnerSL_apply] at h₀
  linarith

end Counterexample.EnergyCondition
