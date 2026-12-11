/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Basic

/-!
# Lorentzian manifolds

A Lorentzian metric is a pseudo-Riemannian metric of index `1`. The index is locally constant, so
on a connected manifold the condition need only be checked at one point, and index `1` forces the
model space to be finite-dimensional.

A Lorentzian manifold is a pseudo-Riemannian manifold with one more binder:
```
variable [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I n E (TangentSpace I : M → Type _)] [IsLorentzian I M]
```

## Main definitions

* `PseudoRiemannian.IsLorentzian I M`: the index is `1` at every point.

## Main statements

* `PseudoRiemannian.isLorentzian_of_index_eq_one`: on a connected manifold, index `1` at one point
  suffices.
* `PseudoRiemannian.coindex_eq_of_isLorentzian`: in dimension `n` a Lorentzian metric has coindex
  `n - 1`.
* `PseudoRiemannian.finiteDimensional_of_isLorentzian`: index `1` forces the model to be
  finite-dimensional, so the class needs no such hypothesis.

Minkowski spacetime is Lorentzian (`PseudoRiemannian.isLorentzian_prodDiff`), so the class is
inhabited.

## Conventions

The index counts negative directions, so a Lorentzian metric has signature `(-, +, …, +)` ("mostly
plus"). The "mostly minus" convention `(+, -, …, -)` is the coindex-`1` condition on the same
metric, locally constant by `PseudoRiemannian.isLocallyConstant_coindex`; negating the metric
exchanges the two (`PseudoRiemannian.isLorentzian_negMetric_iff`). O'Neill also asks a Lorentz
manifold to have dimension at least `2`; `IsLorentzian` does not.

## References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Chapter 3, after Definition 3.2.

## Tags

Lorentzian, pseudo-Riemannian, index, signature, spacetime
-/

@[expose] public section

open Bundle
open scoped Manifold Bundle ContDiff

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]

variable (I M) in
/-- The metric is Lorentzian: its index is `1` at every point, i.e. its signature is
`(-, +, …, +)`. -/
class IsLorentzian : Prop where
  /-- A Lorentzian metric has index `1` at every point. -/
  index_eq_one : ∀ x : M, index I x = 1

@[simp]
lemma index_eq_one [IsLorentzian I M] (x : M) : index I x = 1 :=
  IsLorentzian.index_eq_one x

/-- A Lorentzian metric forces a finite-dimensional model, since a positive index does
(`PseudoInnerProductSpace.finiteDimensional_of_index_pos`): the class needs no such hypothesis. -/
lemma finiteDimensional_of_isLorentzian [IsLorentzian I M] (x : M) :
    FiniteDimensional ℝ (TangentSpace I x) := by
  refine PseudoInnerProductSpace.finiteDimensional_of_index_pos ?_
  rw [show PseudoInnerProductSpace.index (TangentSpace I x) = index I x from rfl, index_eq_one]
  norm_num

variable [IsManifold I 1 M] [FiniteDimensional ℝ E]

omit [IsManifold I 1 M] in
/-- A Lorentzian metric has `dim M - 1` positive directions: this is the same condition read in the
"mostly minus" convention `(+, -, …, -)`, which is how particle physics states it. -/
lemma coindex_eq_of_isLorentzian [IsLorentzian I M] (x : M) :
    coindex I x + 1 = Module.finrank ℝ E := by
  have h := coindex_add_index_eq_finrank (I := I) x
  rwa [index_eq_one] at h

/-- On a connected manifold, being Lorentzian can be checked at a single point. -/
lemma isLorentzian_of_index_eq_one (n : ℕ∞ω) [PreconnectedSpace M]
    [IsContMDiffPseudoRiemannianBundle I n E (TangentSpace I : M → Type _)] {x₀ : M}
    (h : index I x₀ = 1) : IsLorentzian I M :=
  ⟨fun x ↦ (index_eq_of_preconnectedSpace n x x₀).trans h⟩

end PseudoRiemannian
