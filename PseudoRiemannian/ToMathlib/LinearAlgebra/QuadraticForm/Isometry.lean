/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv

/-!
# Isometries of quadratic maps preserve the polar form

An isometry `f : Q₁ →qᵢ Q₂` is additive and satisfies `Q₂ (f x) = Q₁ x`, so it preserves
`polar Q x y = Q (x + y) - Q x - Q y`, hence also `associatedHom S Q = ⅟2 • polar Q`. Mathlib
states the composition forms `QuadraticMap.polarBilin_comp` and `QuadraticMap.associated_comp` for
`Q.comp f`; this file gives the pointwise forms along an isometry and along an isometry
equivalence. The latter need their own `simp` lemmas: `simp` does not see `⇑f` for
`f : Q₁.IsometryEquiv Q₂` as the coercion of `f.toIsometry`.

The polar lemmas need only a commutative semiring `R`, with the additive groups `M₁`, `M₂`, `N`
that `polar` requires. The bilinear lemmas are stated, as Mathlib asks, for `associatedHom S`
over any scalar tower `S → R → N`, with `R` a commutative ring and `⅟2` on `N`; they cover
`associated` (`S = R`) and the `ℤ`-linear `associated'` (`S = ℤ`).

This file owns polar-form invariance and its consequence for the sections
`{x | Q x = c ∧ associated Q y x = d}` of a level set of `Q` by a level set of the linear
functional `associated Q y`. An isometry pulls the section cut by `f y` back to the section
cut by `y`, and an isometry equivalence maps the latter onto the former.

For the Lorentzian form `η` on `ℝ³` and `Λ ∈ O(η)` this is `φ_{ΛY} (ΛX) = φ_Y X` for the linear
dilaton `φ_Y = η (Y, ·)`: the coefficient `Y` of II.eq:phiout "transforms as a vector", the
invariance of its norm II.eq:C is Mathlib's `QuadraticMap.IsometryEquiv.map_app`, and the proof
of II.thm:causal moves the zero set `{η X = 1} ∩ Y^⊥` along `Λ` to rotate `Y` into a normal form.

## Main statements

* `QuadraticMap.Isometry.polar_map_map`, `QuadraticMap.IsometryEquiv.polar_map_map`:
  `polar Q₂ (f x) (f y) = polar Q₁ x y`.
* `QuadraticMap.Isometry.associated_map_map`, `QuadraticMap.IsometryEquiv.associated_map_map`:
  `associatedHom S Q₂ (f x) (f y) = associatedHom S Q₁ x y`.
* `QuadraticMap.Isometry.preimage_setOf_eq_and_associated_eq`: an isometry pulls the section
  cut by `f y` back to the section cut by `y`.
* `QuadraticMap.IsometryEquiv.image_setOf_eq_and_associated_eq`: an isometry equivalence maps
  the section cut by `y` onto the section cut by `f y`.
-/

public section

namespace QuadraticMap

section CommSemiring

variable {R M₁ M₂ N : Type*} [CommSemiring R] [AddCommGroup M₁] [AddCommGroup M₂]
  [AddCommGroup N] [Module R M₁] [Module R M₂] [Module R N]
  {Q₁ : QuadraticMap R M₁ N} {Q₂ : QuadraticMap R M₂ N}

/-- **Polar-form invariance.** An isometry preserves the polar form: `polar` is built from
values of `Q` at `x`, `y` and `x + y`, and `f` is additive and preserves `Q`. -/
@[simp]
theorem Isometry.polar_map_map (f : Q₁ →qᵢ Q₂) (x y : M₁) :
    polar Q₂ (f x) (f y) = polar Q₁ x y := by
  simp only [polar, ← map_add, f.map_app]

/-- **Polar-form invariance** for an isometry equivalence, via its underlying isometry. -/
@[simp]
theorem IsometryEquiv.polar_map_map (f : Q₁.IsometryEquiv Q₂) (x y : M₁) :
    polar Q₂ (f x) (f y) = polar Q₁ x y :=
  f.toIsometry.polar_map_map x y

end CommSemiring

section CommRing

variable {R M₁ M₂ N : Type*} [CommRing R] [AddCommGroup M₁] [AddCommGroup M₂]
  [AddCommGroup N] [Module R M₁] [Module R M₂] [Module R N]
  {Q₁ : QuadraticMap R M₁ N} {Q₂ : QuadraticMap R M₂ N} [Invertible (2 : Module.End R N)]
  (S : Type*) [CommSemiring S] [Algebra S R] [Module S N] [IsScalarTower S R N]

/-- An isometry preserves the associated bilinear map, which is `⅟2 • polar`. Stated for
`associatedHom S`, so it also rewrites `associated` and `associated'`. -/
@[simp]
theorem Isometry.associated_map_map (f : Q₁ →qᵢ Q₂) (x y : M₁) :
    associatedHom S Q₂ (f x) (f y) = associatedHom S Q₁ x y := by
  simp only [associated_apply, ← map_add, f.map_app]

/-- An isometry equivalence preserves the associated bilinear map, via its underlying
isometry. -/
@[simp]
theorem IsometryEquiv.associated_map_map (f : Q₁.IsometryEquiv Q₂) (x y : M₁) :
    associatedHom S Q₂ (f x) (f y) = associatedHom S Q₁ x y :=
  f.toIsometry.associated_map_map S x y

/-- Sections of a level set of `Q` by a level set of the functional `associated Q y` are
equivariant: an isometry `f` pulls the section cut by `f y` back to the section cut by `y`.
No surjectivity is needed, so this covers isometric embeddings. -/
theorem Isometry.preimage_setOf_eq_and_associated_eq (f : Q₁ →qᵢ Q₂) (y : M₁) (c d : N) :
    f ⁻¹' {x | Q₂ x = c ∧ associated Q₂ (f y) x = d} =
      {x | Q₁ x = c ∧ associated Q₁ y x = d} := by
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, f.map_app, f.associated_map_map R]

/-- Sections of a level set of `Q` by a level set of the functional `associated Q y` are
equivariant: an isometry equivalence `f` maps the section cut by `y` onto the section cut by
`f y`. This is `Isometry.preimage_setOf_eq_and_associated_eq` plus surjectivity of `f`. -/
theorem IsometryEquiv.image_setOf_eq_and_associated_eq (f : Q₁.IsometryEquiv Q₂) (y : M₁)
    (c d : N) :
    f '' {x | Q₁ x = c ∧ associated Q₁ y x = d} =
      {x | Q₂ x = c ∧ associated Q₂ (f y) x = d} := by
  rw [← f.toIsometry.preimage_setOf_eq_and_associated_eq]
  exact Set.image_preimage_eq _ (EquivLike.surjective f)

end CommRing

end QuadraticMap
