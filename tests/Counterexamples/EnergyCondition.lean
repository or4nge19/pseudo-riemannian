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

A negative cosmological constant breaks timelike convergence in vacuum: de Sitter space in this
convention, the pseudosphere of `-1` in `ℝ^{1, 3}`, has `Λ = -1` and `Ric = -2 g`. So the sign
hypothesis on `Λ` in `PseudoRiemannian.StrongEnergyCondition.timelikeConvergence` is forced.

The perfect-fluid criteria need each hypothesis: in `ℝ^{1, 0}` there is no null direction; in the
positive definite plane every nonzero vector is timelike; and a zero velocity makes the form zero.

## Main statements

* `Counterexample.EnergyCondition.nonnegOnNullCone_neg`: `-g` is nonnegative on the null cone.
* `Counterexample.EnergyCondition.not_nonnegOnTimelikeCone_neg`: `-g` is negative on `e₀`.
* `Counterexample.EnergyCondition.nonnegOnNullCone_smulRight_sub_of_finrank_eq_one`,
  `not_nonnegOnTimelikeCone_smulRight_sub_of_coindex_eq_two`,
  `nonnegOnTimelikeCone_smulRight_sub_zero`: dimension, coindex and normalization.
* `Counterexample.EnergyCondition.exists_satisfiesEinstein_zero_not_nullEnergyCondition`: zero
  coupling, null convergence, and a source violating the null energy condition.
* `Counterexample.EnergyCondition.not_timelikeConvergence_of_finrank_eq_two`: dimension two.
* `Counterexample.EnergyCondition.not_timelikeConvergence_of_neg_cosmologicalConstant`: `Λ < 0`.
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

section PerfectFluid

/-- **The dimension hypothesis of the perfect-fluid criteria is forced**: `ℝ^{1, 0}` has no null
direction, so the fluid at rest with `ρ = 0`, `p = -1` satisfies the null energy condition while
`ρ + p < 0`. -/
theorem nonnegOnNullCone_smulRight_sub_of_finrank_eq_one :
    NonnegOnNullCone (((0 : ℝ) + -1) •
        (pseudoInnerSL (𝕜 := ℝ) (Pi.single (Sum.inl 0) 1 : Fin 1 ⊕ Fin 0 → ℝ)).smulRight
          (pseudoInnerSL (𝕜 := ℝ) (Pi.single (Sum.inl 0) 1 : Fin 1 ⊕ Fin 0 → ℝ)) -
      ((-1 : ℝ) • pseudoInnerSL : (Fin 1 ⊕ Fin 0 → ℝ) →L[ℝ] (Fin 1 ⊕ Fin 0 → ℝ) →L[ℝ] ℝ)) ∧
      ¬(0 : ℝ) ≤ 0 + -1 := by
  refine ⟨fun v hv ↦ ?_, by norm_num⟩
  have h0 : v (Sum.inl 0) = 0 := by
    rw [pseudoInner_self_fin_one_sum] at hv
    simpa using hv
  have hU : pseudoInner ℝ (Pi.single (Sum.inl 0) 1 : Fin 1 ⊕ Fin 0 → ℝ) v = 0 := by
    rw [real_pseudoInner_comm, pseudoInner_single_right, h0]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    pseudoInnerSL_apply (𝕜 := ℝ), hU, hv]
  norm_num

/-- **The coindex hypothesis of the perfect-fluid criteria is forced**: in the positive definite
plane every nonzero vector is timelike, and the fluid with `ρ = p = 1` and unit velocity `e₀`
meets the weak criterion `ρ ≥ 0`, `ρ + p ≥ 0` while `T(e₁, e₁) = -1`. -/
theorem not_nonnegOnTimelikeCone_smulRight_sub_of_coindex_eq_two :
    pseudoInner ℝ (Pi.single (Sum.inl 0) 1 : Fin 2 ⊕ Fin 0 → ℝ) (Pi.single (Sum.inl 0) 1) = 1 ∧
      2 ≤ Module.finrank ℝ (Fin 2 ⊕ Fin 0 → ℝ) ∧ ((0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 1 + 1) ∧
      ¬NonnegOnTimelikeCone (((1 : ℝ) + 1) •
          (pseudoInnerSL (𝕜 := ℝ) (Pi.single (Sum.inl 0) 1 : Fin 2 ⊕ Fin 0 → ℝ)).smulRight
            (pseudoInnerSL (𝕜 := ℝ) (Pi.single (Sum.inl 0) 1 : Fin 2 ⊕ Fin 0 → ℝ)) -
        ((1 : ℝ) • pseudoInnerSL : (Fin 2 ⊕ Fin 0 → ℝ) →L[ℝ] (Fin 2 ⊕ Fin 0 → ℝ) →L[ℝ] ℝ)) := by
  have hi (i j : Fin 2) : pseudoInner ℝ (Pi.single (Sum.inl i) 1 : Fin 2 ⊕ Fin 0 → ℝ)
      (Pi.single (Sum.inl j) 1) = if i = j then 1 else 0 := by
    rw [ofIndefiniteDiagonal_inner, LieAlgebra.Orthogonal.indefiniteDiagonal]
    fin_cases i <;> fin_cases j <;>
      simp [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply]
  refine ⟨by simpa using hi 0 0, by simp, by norm_num, fun h ↦ ?_⟩
  have h' := h (Pi.single (Sum.inl 1) 1) (by rw [IsTimelike, hi]; norm_num)
  simp only [sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    pseudoInnerSL_apply (𝕜 := ℝ), hi] at h'
  norm_num at h'

/-- **The normalization of the velocity is forced**: with `U = 0`, `ρ = -1`, `p = 0` the form
vanishes, so it is nonnegative on the timelike cone of `ℝ^{1, 1}` while `ρ < 0`. -/
theorem nonnegOnTimelikeCone_smulRight_sub_zero :
    NonnegOnTimelikeCone (((-1 : ℝ) + 0) •
        (pseudoInnerSL (𝕜 := ℝ) (0 : Fin 1 ⊕ Fin 1 → ℝ)).smulRight
          (pseudoInnerSL (𝕜 := ℝ) (0 : Fin 1 ⊕ Fin 1 → ℝ)) -
      ((0 : ℝ) • pseudoInnerSL : (Fin 1 ⊕ Fin 1 → ℝ) →L[ℝ] (Fin 1 ⊕ Fin 1 → ℝ) →L[ℝ] ℝ)) ∧
      ¬((0 : ℝ) ≤ -1 ∧ (0 : ℝ) ≤ -1 + 0) :=
  ⟨fun v _ ↦ by
    simp only [sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
      pseudoInnerSL_apply (𝕜 := ℝ), pseudoInner_zero_left]
    norm_num, by norm_num⟩

end PerfectFluid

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
    have h := congrArg (fun L ↦ L u v) (PseudoRiemannian.satisfiesEinstein_vectorSpace (ℝ × ℝ) 1 x)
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
  rw [PseudoRiemannian.isEinstein_pseudosphere p] at hR
  simp only [smul_apply, smul_eq_mul, pseudoInnerSL_apply (𝕜 := ℝ)] at hR
  norm_num at hR
  exact (not_le.mpr hv) hR

end DimensionTwo

section NegativeCosmologicalConstant

open CovariantDerivative

local notation "V₄" => Fin 1 ⊕ Fin 3 → ℝ

local instance : Fact (Module.finrank ℝ V₄ = 3 + 1) := ⟨by simp⟩

local instance : NeZero (-1 : ℝ) := ⟨by norm_num⟩

/-- **A negative cosmological constant breaks timelike convergence in vacuum**: de Sitter space
in this convention, the pseudosphere of `-1` in `ℝ^{1, 3}`, is Lorentzian and satisfies
`G + Λ g = 0` with `Λ = -1`, so `T = 0` satisfies the strong energy condition, and `Ric = -2 g`
violates timelike convergence. -/
theorem not_timelikeConvergence_of_neg_cosmologicalConstant :
    PseudoRiemannian.IsLorentzian (𝓡 3) (pseudosphere V₄ (-1)) ∧
      PseudoRiemannian.SatisfiesEinstein (𝓡 3) (pseudosphere V₄ (-1)) (-1) 1 0 ∧
      PseudoRiemannian.StrongEnergyCondition
        (0 : Π x : pseudosphere V₄ (-1), TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x →L[ℝ] ℝ) ∧
      ¬PseudoRiemannian.TimelikeConvergence (𝓡 3) (pseudosphere V₄ (-1)) := by
  have hE := PseudoRiemannian.satisfiesEinstein_pseudosphere (V := V₄) (c := -1) (n := 3) 1
  norm_num at hE
  refine ⟨PseudoRiemannian.isLorentzian_coe_pseudosphere_of_neg (by norm_num)
    (by rw [coindex_ofIndefiniteDiagonal]; rfl), hE, fun x v _ ↦ by simp, fun h ↦ ?_⟩
  let p : pseudosphere V₄ (-1) := ⟨Pi.single (.inr 0) 1, by
    simp [ofIndefiniteDiagonal_inner, LieAlgebra.Orthogonal.indefiniteDiagonal,
      -pseudoInner_ofBilinForm]⟩
  have hco : coindex (TangentSpace (𝓡 3) p) ≠ 0 := by
    have := PseudoRiemannian.coindex_coe_pseudosphere (V := V₄) (c := -1) (n := 3) p
    rw [coindex_ofIndefiniteDiagonal] at this
    norm_num at this
    intro h0
    have h10 : (1 : ℕ) = 0 := this.symm.trans h0
    omega
  obtain ⟨v, hv⟩ := exists_isTimelike_of_coindex_ne_zero hco
  have hv' : 0 < pseudoInner ℝ v v := hv
  have hR := h p v hv
  rw [PseudoRiemannian.isEinstein_pseudosphere p] at hR
  simp only [smul_apply, smul_eq_mul, pseudoInnerSL_apply (𝕜 := ℝ)] at hR
  generalize pseudoInner ℝ v v = s at hR hv'
  norm_num at hR
  linarith

end NegativeCosmologicalConstant

end Counterexample.EnergyCondition
