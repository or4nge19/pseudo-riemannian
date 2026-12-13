/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.Separation

/-!
# Coordinate Minkowski space is a Lorentz vector space

This file restates, verbatim, the coordinate objects of Minkowski space `ℝ^{1+d}`: the space
`Spacetime d = Fin 1 ⊕ Fin d → ℝ`, its product `minkowskiProduct`, the open and closed forward
cones and spacelike separation of sets. Each is identified with the library's object in one line:
the form of signature `(1, d)`, the cones `futureTimelikeCone` and `closedFutureCone` of `e₀`, the
causal complement and causal separation in the Minkowski cone structure. The library's theorems
then give self-duality of the closed cone, causal completeness of double cones, transitivity
on the mass shells, and the symmetry and heredity of causal separation that a causal orthogonality
relation on regions asks for.
-/

@[expose] public section

open PseudoInnerProductSpace Manifold Module Set

namespace MinkowskiIdentificationTest

/-- Minkowski space `ℝ^{1+d}`, time coordinate `Sum.inl 0`. -/
abbrev Spacetime (d : ℕ) : Type := Fin 1 ⊕ Fin d → ℝ

variable {d : ℕ}

/-- The Minkowski product `x · y = x⁰ y⁰ - x⃗ · y⃗`. -/
def minkowskiProduct (x y : Spacetime d) : ℝ :=
  x (Sum.inl 0) * y (Sum.inl 0) - ∑ i, x (Sum.inr i) * y (Sum.inr i)

/-- The open forward cone `y⁰ > |y⃗|`. -/
def openForwardCone (d : ℕ) : Set (Spacetime d) :=
  {y | √(∑ i, y (Sum.inr i) ^ 2) < y (Sum.inl 0)}

/-- The closed forward cone `p⁰ ≥ |p⃗|`. -/
def closedForwardCone (d : ℕ) : Set (Spacetime d) :=
  {p | √(∑ i, p (Sum.inr i) ^ 2) ≤ p (Sum.inl 0)}

/-- Spacelike separation of two sets: `(x⁰ - y⁰)² < |x⃗ - y⃗|²`. -/
def AreSpacelikeSeparated (s t : Set (Spacetime d)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ t, (x (Sum.inl 0) - y (Sum.inl 0)) ^ 2 < ∑ i, (x (Sum.inr i) - y (Sum.inr i)) ^ 2

attribute [local instance] ofIndefiniteDiagonal

theorem minkowskiProduct_eq (x y : Spacetime d) : minkowskiProduct x y = pseudoInner ℝ x y :=
  (pseudoInner_fin_one_sum x y).symm

theorem openForwardCone_eq :
    openForwardCone d =
      (futureTimelikeCone (coindex_fin_one_sum (q := Fin d)) isTimelike_single : Set _) :=
  Set.ext fun y ↦ (mem_futureTimelikeCone_fin_one_sum_iff y).symm

theorem closedForwardCone_eq :
    closedForwardCone d =
      (closedFutureCone (coindex_fin_one_sum (q := Fin d)) isTimelike_single : Set _) :=
  Set.ext fun y ↦ (mem_closedFutureCone_fin_one_sum_iff y).symm

theorem areSpacelikeSeparated_iff {s t : Set (Spacetime d)} :
    AreSpacelikeSeparated s t ↔ s ⊆ causalComplement t :=
  subset_causalComplement_fin_one_sum_iff.symm

theorem areSpacelikeSeparated_iff_areCausallySeparated {s t : Set (Spacetime d)} :
    AreSpacelikeSeparated s t ↔ (ConeStructure.const (E := Spacetime d)
      (futureCausalCone coindex_fin_one_sum isTimelike_single)
      (blunt_futureCausalCone _ _)).AreCausallySeparated s t :=
  ConeStructure.areCausallySeparated_fin_one_sum_iff.symm

/-- Self-duality of the closed forward cone for Mathlib's topological dual. -/
example : ProperCone.dual (pseudoInnerSL (𝕜 := ℝ) (E := Spacetime d)).toBilinForm
    (closedFutureCone (coindex_fin_one_sum (q := Fin d)) isTimelike_single : Set (Spacetime d)) =
      closedFutureCone coindex_fin_one_sum isTimelike_single :=
  ProperCone.dual_closedFutureCone _ _

theorem finrank_spacetime : finrank ℝ (Spacetime d) = 1 + d := by
  simp

/-- Causal completeness of the double cones of `ℝ^{1+d}`, `d ≥ 1`. -/
example (hd : 1 ≤ d) (x y : Spacetime d) :
    causalComplement (causalComplement (doubleCone (Pi.single (Sum.inl 0) 1) x y)) =
      doubleCone (Pi.single (Sum.inl 0) 1) x y :=
  causalComplement_causalComplement_doubleCone coindex_fin_one_sum isTimelike_single
    (by rw [finrank_spacetime]; omega) x y

/-- Transitivity of the restricted Lorentz group on the mass hyperboloids of `ℝ^{1+d}`. -/
example {m : ℝ} (hm : m ≠ 0) {p q : Spacetime d} (hp : p ∈ massShell (Pi.single (Sum.inl 0) 1) m)
    (hq : q ∈ massShell (Pi.single (Sum.inl 0) 1) m) :
    ∃ f ∈ properOrthochronousGroup (Pi.single (Sum.inl 0) 1 : Spacetime d), f p = q :=
  exists_mem_properOrthochronousGroup_apply_eq coindex_fin_one_sum isTimelike_single hm hp hq

/-- The two fields of a causal orthogonality relation on the regions of any cone structure. -/
example {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    (C : ConeStructure I M) :
    (∀ ⦃s t : Set M⦄, C.AreCausallySeparated s t → C.AreCausallySeparated t s) ∧
      ∀ ⦃s₀ s₁ t : Set M⦄, s₀ ≤ s₁ → C.AreCausallySeparated s₁ t →
        C.AreCausallySeparated s₀ t :=
  ⟨fun _ _ h ↦ h.symm, fun _ _ _ h₀ h ↦ h.mono_left h₀⟩

end MinkowskiIdentificationTest
