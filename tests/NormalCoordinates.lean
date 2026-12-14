/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.NormalCoordinates
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.VectorSpace
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivitaSmooth

/-!
# Normal coordinates in Minkowski signature

The normal neighbourhood constructed for the native Levi-Civita exponential contains nonzero
null points where the signed squared radius vanishes but its gradient does not. The absolute
radius has squared gradient `1` on the timelike axis and `-1` on the spacelike axis.
-/

open Set Metric Bundle CovariantDerivative PseudoRiemannian NormedSpace
open scoped Manifold ContDiff

public noncomputable section

namespace NormalCoordinatesTest

local notation "P" => ℝ × ℝ
local notation "I" => 𝓘(ℝ, P)

attribute [local instance] PseudoInnerProductSpace.prodDiff tangentPseudoInnerProductSpace

/-- The null cone away from the centre is not a critical level of the signed squared radius. -/
example (n : ℕ∞) (hn : 1 ≤ n) (p : P) :
    ∃ r > (0 : ℝ), ∃ Φ : PartialDiffeomorph I I P P n,
      Φ.source = ball 0 r ∧
      (Φ : P → P) = (fun v ↦ (pseudoLeviCivitaConnection I P).exp ⟨p, v⟩) ∧
      let Q : P → ℝ := fun q ↦
        pseudoInner ℝ (show TangentSpace I p from Φ.symm q) (show TangentSpace I p from Φ.symm q)
      ∃ q ∈ Φ.target, Q q = 0 ∧ gradient I Q q ≠ 0 ∧
        pseudoInner ℝ (gradient I Q q) (gradient I Q q) = 0 := by
  have := contMDiffCovariantDerivative_pseudoLeviCivitaConnection I P (n := n)
  obtain ⟨r, hr, Φ, hΦs, hΦ, -, hg⟩ :=
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection (M := P) I)
      |>.exists_partialDiffeomorph_exp_gradient hn p
  let Q : P → ℝ := fun q ↦
    pseudoInner ℝ (show TangentSpace I p from Φ.symm q) (show TangentSpace I p from Φ.symm q)
  let v : P := (r / 2, r / 2)
  have hv : v ∈ Φ.source := by
    rw [hΦs, mem_ball_zero_iff]
    simp only [v, Prod.norm_def, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < r / 2),
      max_self]
    linarith
  have hv0 : v ≠ 0 := by
    intro h
    have he := congrArg Prod.fst h
    change r / 2 = 0 at he
    linarith
  have hQv : Q (Φ v) = 0 := by
    change (Φ.symm (Φ v)).1 * (Φ.symm (Φ v)).1 -
      (Φ.symm (Φ v)).2 * (Φ.symm (Φ v)).2 = 0
    rw [show Φ.symm (Φ v) = v from Φ.left_inv hv]
    simp [v]
  refine ⟨r, hr, Φ, hΦs, hΦ, Φ v, Φ.map_source hv, hQv, ?_, ?_⟩
  · exact fun h ↦ hv0 ((hg v hv).2.2.mp h)
  · exact (hg v hv).2.1.trans (by change 4 * Q (Φ v) = 0; rw [hQv]; ring)

/-- Both signs of the radial eikonal equation occur in each normal neighbourhood. -/
example (n : ℕ∞) (hn : 1 ≤ n) (p : P) :
    ∃ r > (0 : ℝ), ∃ Φ : PartialDiffeomorph I I P P n,
      Φ.source = ball 0 r ∧
      (Φ : P → P) = (fun v ↦ (pseudoLeviCivitaConnection I P).exp ⟨p, v⟩) ∧
      let Q : P → ℝ := fun q ↦
        pseudoInner ℝ (show TangentSpace I p from Φ.symm q) (show TangentSpace I p from Φ.symm q)
      let ρ : P → ℝ := fun q ↦ √|Q q|
      (∃ q ∈ Φ.target, pseudoInner ℝ (gradient I ρ q) (gradient I ρ q) = 1) ∧
      (∃ q ∈ Φ.target, pseudoInner ℝ (gradient I ρ q) (gradient I ρ q) = -1) := by
  have := contMDiffCovariantDerivative_pseudoLeviCivitaConnection I P (n := n)
  obtain ⟨r, hr, Φ, hΦs, hΦ, -, hg⟩ :=
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection (M := P) I)
      |>.exists_partialDiffeomorph_exp_radius hn p
  let Q : P → ℝ := fun q ↦
    pseudoInner ℝ (show TangentSpace I p from Φ.symm q) (show TangentSpace I p from Φ.symm q)
  have hv (v : P) (hv : ‖v‖ < r) : v ∈ Φ.source := by
    rwa [hΦs, mem_ball_zero_iff]
  have hhalf : 0 < r / 2 := by linarith
  have hpos : (r / 2) ^ 2 > 0 := sq_pos_of_pos hhalf
  have hvTime : (r / 2, 0) ∈ Φ.source := by
    apply hv
    simp only [Prod.norm_def, norm_zero, Real.norm_eq_abs, abs_of_pos hhalf,
      max_eq_left hhalf.le]
    linarith
  have hvSpace : (0, r / 2) ∈ Φ.source := by
    apply hv
    simp only [Prod.norm_def, norm_zero, Real.norm_eq_abs, abs_of_pos hhalf,
      max_eq_right hhalf.le]
    linarith
  have hQTime : Q (Φ (r / 2, 0)) = (r / 2) ^ 2 := by
    change (Φ.symm (Φ (r / 2, 0))).1 * (Φ.symm (Φ (r / 2, 0))).1 -
      (Φ.symm (Φ (r / 2, 0))).2 * (Φ.symm (Φ (r / 2, 0))).2 = _
    have hinv : Φ.symm (Φ (r / 2, 0)) = (r / 2, 0) := Φ.left_inv hvTime
    rw [hinv]
    simp [pow_two]
  have hQSpace : Q (Φ (0, r / 2)) = -((r / 2) ^ 2) := by
    change (Φ.symm (Φ (0, r / 2))).1 * (Φ.symm (Φ (0, r / 2))).1 -
      (Φ.symm (Φ (0, r / 2))).2 * (Φ.symm (Φ (0, r / 2))).2 = _
    have hinv : Φ.symm (Φ (0, r / 2)) = (0, r / 2) := Φ.left_inv hvSpace
    rw [hinv]
    simp [pow_two]
  have hs : 0 < Q (Φ (r / 2, 0)) := hQTime ▸ hpos
  have ht : Q (Φ (0, r / 2)) < 0 := by rw [hQSpace]; linarith
  refine ⟨r, hr, Φ, hΦs, hΦ, ?_, ?_⟩
  · refine ⟨Φ (r / 2, 0), Φ.map_source hvTime, (hg _ hvTime hs.ne').2.trans ?_⟩
    change (SignType.sign (Q (Φ (r / 2, 0))) : ℝ) = 1
    simp [hs]
  · refine ⟨Φ (0, r / 2), Φ.map_source hvSpace, (hg _ hvSpace ht.ne).2.trans ?_⟩
    change (SignType.sign (Q (Φ (0, r / 2))) : ℝ) = -1
    simp [ht]

end NormalCoordinatesTest
