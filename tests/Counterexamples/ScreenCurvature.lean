/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo.IndefiniteDiagonal
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.EnergyCondition
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Pseudosphere
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.ScreenCurvature

/-!
# A timelike direction in the null screen trace formula

On the three-dimensional pseudosphere of curvature `-1` in `ℝ^{1,3}`, a unit timelike direction
has Ricci curvature `-2`. One unit spacelike vector perpendicular to it contributes only `-1`.
The orthogonal hyperplane of the timelike direction has two independent spacelike directions.

## Main statements

* `Counterexample.ScreenCurvature.ricci_ne_neg_sum_screen` isolates the nullness assumption.
-/

public section

open CovariantDerivative Module PseudoInnerProductSpace
open scoped Manifold

namespace Counterexample.ScreenCurvature

attribute [local instance] ofIndefiniteDiagonal

local notation "V₄" => Fin 1 ⊕ Fin 3 → ℝ

/-- The ambient space has one more dimension than the pseudosphere. -/
local instance : Fact (finrank ℝ V₄ = 3 + 1) := ⟨by simp⟩

/-- The level of the quadric is nonzero. -/
local instance : NeZero (-1 : ℝ) := ⟨by norm_num⟩

/-- Dropping only `hk : pseudoInner ℝ k k = 0` from
`CovariantDerivative.ricci_eq_neg_sum_screen` fails for a unit timelike `k`. The Levi-Civita
connection is metric and the family has the required size, Gram matrix and orthogonality. -/
theorem ricci_ne_neg_sum_screen :
    let D := pseudoLeviCivitaConnection (𝓡 3) (pseudosphere V₄ (-1))
    D.IsPseudoMetricCompatible ∧ finrank ℝ (EuclideanSpace ℝ (Fin 3)) = Fintype.card (Fin 1) + 2 ∧
      ∃ (x : pseudosphere V₄ (-1)) (k : TangentSpace (𝓡 3) x) (e : Fin 1 → TangentSpace (𝓡 3) x),
        pseudoInner ℝ k k = 1 ∧
        (∀ i j, pseudoInner ℝ (e i) (e j) = if i = j then -1 else 0) ∧
        (∀ i, pseudoInner ℝ k (e i) = 0) ∧
        D.ricci x k k = -2 ∧ (-∑ i, pseudoInner ℝ (D.curvatureTensor x (e i) k k) (e i)) = -1 ∧
        D.ricci x k k ≠ -∑ i, pseudoInner ℝ (D.curvatureTensor x (e i) k k) (e i) := by
  intro D
  have hD : D.IsPseudoLeviCivitaConnection :=
    isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection _
  have hK : D.HasConstantCurvature (-1) := by
    simpa using PseudoRiemannian.hasConstantCurvature_pseudoLeviCivitaConnection_pseudosphere
      (V := V₄) (c := -1) (n := 3)
  let x : pseudosphere V₄ (-1) := ⟨Pi.single (.inr 0) 1, by
    simp [ofIndefiniteDiagonal_inner, LieAlgebra.Orthogonal.indefiniteDiagonal,
      -pseudoInner_ofBilinForm]⟩
  have hco : coindex (TangentSpace (𝓡 3) x) = 1 :=
    (PseudoRiemannian.isLorentzian_coe_pseudosphere_of_neg (V := V₄) (c := -1) (n := 3)
      (by norm_num)
      (by rw [coindex_ofIndefiniteDiagonal]; rfl)).coindex_eq_one x
  obtain ⟨v, hv⟩ := exists_isTimelike_of_coindex_ne_zero (hco.trans_ne one_ne_zero)
  let k := (√(pseudoInner ℝ v v))⁻¹ • v
  have hk : pseudoInner ℝ k k = 1 := by
    rw [real_pseudoInner_smul_left, pseudoInner_smul_right, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt (le_of_lt hv), inv_mul_cancel₀ (ne_of_gt hv)]
  have hd : finrank ℝ (TangentSpace (𝓡 3) x) = 3 :=
    finrank_euclideanSpace_fin
  obtain ⟨u, hku, hu⟩ := exists_inner_eq_zero_inner_self_eq_neg_one hco hk
    (by rw [hd]; decide)
  have hR : D.ricci x k k = -2 := by
    rw [hD.isPseudoMetricCompatible.ricci_eq_of_hasConstantCurvatureAt hD.torsion (hK x)]
    norm_num [smul_apply, pseudoInnerSL_apply (𝕜 := ℝ), hk]
  have hS : (-∑ _ : Fin 1, pseudoInner ℝ (D.curvatureTensor x u k k) u) = -1 := by
    have huk := (real_pseudoInner_comm k u).trans hku
    simp [hD.isPseudoMetricCompatible.curvatureTensor_eq_of_hasConstantCurvatureAt
      hD.torsion (hK x), hk, huk, pseudoInner_neg_left, hu]
  refine ⟨hD.isPseudoMetricCompatible, by simp, x, k, fun _ ↦ u, hk, fun i j ↦ ?_,
    fun _ ↦ hku, hR, hS, ?_⟩
  · rw [ite_eq_left (Subsingleton.elim i j)]
    exact hu
  · rw [hR, hS]
    norm_num

end Counterexample.ScreenCurvature
