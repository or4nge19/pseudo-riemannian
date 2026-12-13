/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.EnergyCondition
public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo.Minkowski
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.EinsteinLeviCivita
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Pseudosphere
public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo.IndefiniteDiagonal

/-!
# Countermodels for the energy conditions

On the Minkowski plane `ℝ^{1, 1}` the form `-g` vanishes on the null cone and is negative on the
timelike `e₀`. So `PseudoInnerProductSpace.NonnegOnTimelikeCone.nonnegOnNullCone` has no
converse: the null convergence condition is strictly weaker than the timelike one, and the null
energy condition than the weak one.

At zero coupling Einstein's equation does not see the source: on the flat Minkowski plane every
field `T` satisfies `G + 0 g = 0 T`, null convergence holds, and `T(u, v) = -u₁ v₁` violates the
null energy condition. So the positive coupling of
`PseudoRiemannian.nullConvergence_iff_nullEnergyCondition` is forced.

In dimension two the trace reversal fails: the hyperbolic plane, the pseudosphere of `-1` in
`ℝ^{2, 1}`, has vanishing Einstein tensor and `Ric = -g`, so with `T = 0` it satisfies Einstein's
equation and the strong energy condition and violates timelike convergence. So the dimension
hypothesis of `PseudoRiemannian.timelikeConvergence_iff_strongEnergyCondition` is forced.

## Main statements

* `Counterexample.EnergyCondition.nonnegOnNullCone_neg`: `-g` is nonnegative on the null cone.
* `Counterexample.EnergyCondition.not_nonnegOnTimelikeCone_neg`: `-g` is negative on `e₀`.
* `Counterexample.EnergyCondition.exists_satisfiesEinstein_zero_not_nullEnergyCondition`: zero
  coupling, null convergence, and a source violating the null energy condition.
* `Counterexample.EnergyCondition.not_timelikeConvergence_of_finrank_eq_two`: dimension two.
-/

@[expose] public section

open PseudoInnerProductSpace
open scoped Manifold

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

section ZeroCoupling

open CovariantDerivative

attribute [local instance] prodDiff PseudoRiemannian.tangentPseudoInnerProductSpace

/-- **At zero coupling Einstein's equation does not see the source**: on the flat Minkowski plane
`ℝ × ℝ`, `⟪u, v⟫ = u₁ v₁ - u₂ v₂`, the field `T(u, v) = -u₁ v₁` satisfies `G + 0 g = 0 T`, null
convergence holds, and `T` violates the null energy condition at `(1, 1)`. -/
theorem exists_satisfiesEinstein_zero_not_nullEnergyCondition :
    ∃ T : Π x : ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℝ × ℝ) x →L[ℝ] ℝ,
      PseudoRiemannian.SatisfiesEinstein 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) 0 0 T ∧
        PseudoRiemannian.NullConvergence 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ∧
          ¬PseudoRiemannian.NullEnergyCondition T := by
  have hC := (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection 𝓘(ℝ, ℝ × ℝ)
    (M := ℝ × ℝ)).curvatureTensor_eq PseudoRiemannian.isPseudoLeviCivitaConnection_trivialTangent
  have hR (x : ℝ × ℝ) : (pseudoLeviCivitaConnection 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)).ricci x = 0 :=
    ricci_eq_zero_of_curvatureTensor_eq_zero _
      ((congrFun hC x).trans (curvatureTensor_trivialTangent x))
  obtain ⟨B, hB⟩ : ∃ B : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ, ∀ u v, B u v = -(u.1 * v.1) :=
    ⟨-(ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ),
      fun u v ↦ by simp⟩
  have h0 (u v : ℝ × ℝ) : ((0 : ℝ) • B) u v = 0 := by simp
  refine ⟨fun _ ↦ B, fun x ↦ ?_, fun x v _ ↦ by rw [hR x]; rfl, fun h ↦ ?_⟩
  · ext u v
    have h := congrArg (fun L ↦ L u v) (PseudoRiemannian.satisfiesEinstein_vectorSpace (ℝ × ℝ) x)
    simp only [add_apply, smul_apply, zero_apply, smul_eq_mul, zero_mul, add_zero, mul_zero,
      Pi.zero_apply] at h ⊢
    exact h.trans (h0 u v).symm
  · have hk : pseudoInner ℝ ((1, 1) : TangentSpace 𝓘(ℝ, ℝ × ℝ) (0 : ℝ × ℝ)) (1, 1) = 0 :=
      (prodDiff_pseudoInner ℝ ℝ (1, 1) (1, 1)).trans (sub_self _)
    have hv : 0 ≤ B (1, 1) (1, 1) := h 0 _ hk
    rw [hB] at hv
    norm_num at hv

end ZeroCoupling

section DimensionTwo

open CovariantDerivative

local notation "W" => Fin 2 ⊕ Unit → ℝ

local instance : Fact (Module.finrank ℝ W = 2 + 1) := ⟨by simp⟩

local instance : NeZero (-1 : ℝ) := ⟨by norm_num⟩

/-- **Trace reversal fails in dimension two**: the hyperbolic plane, the pseudosphere of `-1` in
`ℝ^{2, 1}`, satisfies Einstein's equation with `T = 0`, `Λ = 0`, `κ = 1` and the strong energy
condition, and violates timelike convergence (`Ric = -g`). -/
theorem not_timelikeConvergence_of_finrank_eq_two :
    PseudoRiemannian.SatisfiesEinstein (𝓡 2) (pseudosphere W (-1)) 0 1 0 ∧
      PseudoRiemannian.StrongEnergyCondition
        (0 : Π x : pseudosphere W (-1), TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ) ∧
      ¬PseudoRiemannian.TimelikeConvergence (𝓡 2) (pseudosphere W (-1)) := by
  have hG (x : pseudosphere W (-1)) :
      (pseudoLeviCivitaConnection (𝓡 2) (pseudosphere W (-1))).einsteinTensor x = 0 := by
    rw [PseudoRiemannian.einsteinTensor_pseudoLeviCivitaConnection_pseudosphere]
    ext u v
    simp
  refine ⟨fun x ↦ ?_, fun x v _ ↦ by simp, fun h ↦ ?_⟩
  · rw [hG x]
    ext u v
    simp
  let p : pseudosphere W (-1) := ⟨Pi.single (.inr ()) 1, by
    simp [ofIndefiniteDiagonal_inner, LieAlgebra.Orthogonal.indefiniteDiagonal,
      -pseudoInner_ofBilinForm]⟩
  have hco : coindex (TangentSpace (𝓡 2) p) ≠ 0 := by
    have := PseudoRiemannian.coindex_coe_pseudosphere (V := W) (c := -1) (n := 2) p
    rw [coindex_ofIndefiniteDiagonal] at this
    norm_num at this
    intro h0
    have h20 : (2 : ℕ) = 0 := this.symm.trans h0
    omega
  obtain ⟨v, hv⟩ := exists_isTimelike_of_coindex_ne_zero hco
  have hR := h p v hv
  rw [PseudoRiemannian.isEinstein_pseudoLeviCivitaConnection_pseudosphere p] at hR
  simp only [smul_apply, smul_eq_mul, pseudoInnerSL_apply (𝕜 := ℝ)] at hR
  norm_num at hR
  exact (not_le.mpr hv) hR

end DimensionTwo

end Counterexample.EnergyCondition
