/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Pseudosphere
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Killing.Submanifold
public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo.IndefiniteDiagonal

/-!
# Isometries and Killing fields of pseudospheres

A linear isometry `f` of a pseudo-inner product space `V` maps each pseudosphere
`pseudosphere V c = {⟪x, x⟫ = c}` to itself and restricts to an analytic diffeomorphism of it
(`pseudosphere.diffeomorphOfIsOrthogonal`), which is an isometry of the induced metric: the
inclusion composed with the restriction is `f` composed with the inclusion, an isometric immersion
(`PseudoRiemannian.IsIsometricImmersion.of_comp`). A skew-adjoint `A ∈ so(V)` is tangent to every
pseudosphere, and its restriction `pseudosphere.skewField n A` is a Killing field: the linear
field `y ↦ A y` of `V` is Killing (O'Neill, Example 9.29(2)) and a tangent Killing field restricts
to a Killing field (O'Neill, Exercise 9.7(a)). Nothing depends on the signature or on the sign of
`c`.

In coordinates, if `B = ⟪·, ·⟫` has Gram matrix `η` in a basis `b`
(`LinearMap.toMatrix₂ b b B = η`), then a linear map whose matrix lies in
`Matrix.indefiniteOrthogonalGroup p q ℝ` restricts to an isometry, and one whose matrix lies in
`LieAlgebra.Orthogonal.so' p q ℝ` restricts to a Killing field. On the model space `p ⊕ q → ℝ`
with `PseudoInnerProductSpace.ofIndefiniteDiagonal p q`, `O(p, q)` acts by matrix
multiplication.

## Main statements

* `PseudoRiemannian.isIsometricImmersion_diffeomorphOfIsOrthogonal`: linear isometries of `V`
  restrict to isometries of each pseudosphere, the restriction step in the proof of O'Neill,
  Proposition 4.30.
* `PseudoRiemannian.isKilling_skewField`: `so(V)` acts by Killing fields.
* `PseudoRiemannian.isIsometricImmersion_of_toMatrix_mem_indefiniteOrthogonalGroup`,
  `PseudoRiemannian.isKilling_skewField_of_toMatrix_mem_so'`: the same in a basis with Gram matrix
  `η`, through `O(p, q)` and `so' p q`.
* `Matrix.IndefiniteOrthogonalGroup.smul_mem_pseudosphere`,
  `PseudoRiemannian.isIsometricImmersion_indefiniteOrthogonalGroup`,
  `PseudoRiemannian.isKilling_skewField_of_mem_so'`: on the model space `p ⊕ q → ℝ`.

## TODO

* O'Neill, Proposition 4.30: for frames at points `p` and `q` of a pseudosphere, a unique linear
  isometry of `V` maps `p` to `q` and the first frame to the second.

## References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Proposition 4.30, Example 9.29 and Exercise 9.7.
-/

public section

open Module Function Set
open scoped Manifold ContDiff

namespace PseudoRiemannian

section General

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [PseudoInnerProductSpace ℝ V]
  {c : ℝ} [NeZero c] {n : ℕ} [Fact (finrank ℝ V = n + 1)]

attribute [local instance] tangentPseudoInnerProductSpace

/-- Linear isometries restrict to isometries of pseudospheres, the restriction step in the proof
of O'Neill, Proposition 4.30: for `f` preserving the form, the restriction of `f` to
`pseudosphere V c` preserves the induced metric. Through the inclusion `ι` it reads
`ι ∘ f|_S = f ∘ ι`, a composition of isometric immersions. -/
theorem isIsometricImmersion_diffeomorphOfIsOrthogonal (f : V →L[ℝ] V)
    (hf : (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := V)).toBilinForm.IsOrthogonal f) :
    IsIsometricImmersion (⟨pseudosphere.diffeomorphOfIsOrthogonal (c := c) n f hf,
      (pseudosphere.diffeomorphOfIsOrthogonal n f hf).contMDiff.of_le le_top⟩ :
        C^1⟮(𝓡 n), pseudosphere V c; (𝓡 n), pseudosphere V c⟯) := by
  refine .of_comp isIsometricImmersion_coe_pseudosphere ?_
    ((pseudosphere.diffeomorphOfIsOrthogonal n f hf).contMDiff.of_le le_top)
  have heq : ContMDiffMap.comp (⟨(↑), contMDiff_coe_pseudosphere⟩ :
        C^1⟮(𝓡 n), pseudosphere V c; 𝓘(ℝ, V), V⟯)
        ⟨pseudosphere.diffeomorphOfIsOrthogonal (c := c) n f hf,
          (pseudosphere.diffeomorphOfIsOrthogonal n f hf).contMDiff.of_le le_top⟩ =
      ContMDiffMap.comp (⟨f, f.contMDiff⟩ : C^1⟮𝓘(ℝ, V), V; 𝓘(ℝ, V), V⟯)
        ⟨(↑), contMDiff_coe_pseudosphere⟩ :=
    ContMDiffMap.ext fun _ ↦ rfl
  rw [heq]
  exact (isIsometricImmersion_continuousLinearMap hf).comp isIsometricImmersion_coe_pseudosphere

/-- `so(V)` acts on pseudospheres by Killing fields (O'Neill, Example 9.29(2) and
Exercise 9.7(a)): for skew-adjoint `A`, the restriction `skewField n A` of the linear field
`y ↦ A y` to `pseudosphere V c` is Killing for its induced metric, in every signature and for every
`c ≠ 0`. -/
theorem isKilling_skewField {A : V →L[ℝ] V}
    (hA : LinearMap.IsSkewAdjoint (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E :=
      V)).toBilinForm
      A) :
    IsKilling (𝓡 n) (pseudosphere.skewField (c := c) n A) :=
  haveI : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ n
  IsKilling.of_isIsometricImmersion isIsometricImmersion_coe_pseudosphere
    (isKilling_of_isSkewAdjoint hA) (fun x ↦ pseudosphere.mvfderiv_coe_skewField hA x)
    ((pseudosphere.contMDiff_skewField A).mdifferentiable one_ne_zero)

end General

/-! ### The indefinite orthogonal group -/

section Basis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [PseudoInnerProductSpace ℝ V]
  {c : ℝ} [NeZero c] {n : ℕ} [Fact (finrank ℝ V = n + 1)]
  {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
  (b : Basis (p ⊕ q) ℝ V)

attribute [local instance] tangentPseudoInnerProductSpace

/-- `O(p, q)` acts on pseudospheres by isometries: in a basis `b` in which the form has Gram
matrix `η`, a linear map whose matrix lies in `O(p, q)` preserves the form
(`LinearMap.toMatrix_mem_indefiniteOrthogonalGroup_iff`), hence restricts to an isometry of each
pseudosphere. -/
theorem isIsometricImmersion_of_toMatrix_mem_indefiniteOrthogonalGroup
    (hb : LinearMap.toMatrix₂ b b (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E :=
      V)).toBilinForm =
      LieAlgebra.Orthogonal.indefiniteDiagonal p q ℝ)
    {f : V →L[ℝ] V} (hf : LinearMap.toMatrix b b f ∈ Matrix.indefiniteOrthogonalGroup p q ℝ) :
    IsIsometricImmersion (⟨pseudosphere.diffeomorphOfIsOrthogonal (c := c) n f
        ((LinearMap.toMatrix_mem_indefiniteOrthogonalGroup_iff b hb f).mp hf),
      (pseudosphere.diffeomorphOfIsOrthogonal n f _).contMDiff.of_le le_top⟩ :
        C^1⟮(𝓡 n), pseudosphere V c; (𝓡 n), pseudosphere V c⟯) :=
  isIsometricImmersion_diffeomorphOfIsOrthogonal f _

/-- `so' p q` acts on pseudospheres by Killing fields: in a basis `b` in which the form has Gram
matrix `η`, a linear map whose matrix lies in `so' p q` is skew-adjoint
(`LinearMap.toMatrix_mem_so'_iff`), hence restricts to a Killing field of each pseudosphere. -/
theorem isKilling_skewField_of_toMatrix_mem_so'
    (hb : LinearMap.toMatrix₂ b b (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E :=
      V)).toBilinForm =
      LieAlgebra.Orthogonal.indefiniteDiagonal p q ℝ)
    {A : V →L[ℝ] V} (hA : LinearMap.toMatrix b b A ∈ LieAlgebra.Orthogonal.so' p q ℝ) :
    IsKilling (𝓡 n) (pseudosphere.skewField (c := c) n A) :=
  isKilling_skewField ((LinearMap.toMatrix_mem_so'_iff b hb A).mp hA)

end Basis

section Model

variable {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
  {c : ℝ} [NeZero c] {n : ℕ} [Fact (finrank ℝ (p ⊕ q → ℝ) = n + 1)]

attribute [local instance] PseudoInnerProductSpace.ofIndefiniteDiagonal
  tangentPseudoInnerProductSpace

/-- `O(p, q)` acts on `p ⊕ q → ℝ` by linear isometries of the form of signature `(p, q)`. -/
theorem _root_.Matrix.IndefiniteOrthogonalGroup.isOrthogonal_toContinuousLinearMap
    (A : Matrix.indefiniteOrthogonalGroup p q ℝ) :
    (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := p ⊕ q → ℝ)).toBilinForm.IsOrthogonal
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (A : Matrix (p ⊕ q) (p ⊕ q) ℝ))) := by
  have h := Matrix.mem_indefiniteOrthogonalGroup_iff_isOrthogonal.mp A.2
  intro x y
  simpa [Matrix.toLin'_apply] using h x y

omit [NeZero c] in
/-- `O(p, q)` acts on the pseudospheres of signature `(p, q)`. -/
theorem _root_.Matrix.IndefiniteOrthogonalGroup.smul_mem_pseudosphere
    (A : Matrix.indefiniteOrthogonalGroup p q ℝ) {v : p ⊕ q → ℝ}
    (hv : v ∈ pseudosphere (p ⊕ q → ℝ) c) : A • v ∈ pseudosphere (p ⊕ q → ℝ) c := by
  have h := pseudosphere.mapsTo_of_isOrthogonal (c := c)
    (Matrix.IndefiniteOrthogonalGroup.isOrthogonal_toContinuousLinearMap A) hv
  simpa [Matrix.toLin'_apply, Matrix.IndefiniteOrthogonalGroup.smul_def] using h

/-- `O(p, q)` acts on the pseudospheres of signature `(p, q)` by isometries: the restriction
of `x ↦ A x` is an isometry of the induced metric. For `q = Unit` and `c > 0`, or `p = Unit` and
`c < 0`, this is the Lorentz group acting on de Sitter space. -/
theorem isIsometricImmersion_indefiniteOrthogonalGroup
    (A : Matrix.indefiniteOrthogonalGroup p q ℝ) :
    IsIsometricImmersion (⟨pseudosphere.diffeomorphOfIsOrthogonal (c := c) n
        (LinearMap.toContinuousLinearMap (Matrix.toLin' (A : Matrix (p ⊕ q) (p ⊕ q) ℝ)))
        (Matrix.IndefiniteOrthogonalGroup.isOrthogonal_toContinuousLinearMap A),
      (pseudosphere.diffeomorphOfIsOrthogonal n _ _).contMDiff.of_le le_top⟩ :
        C^1⟮(𝓡 n), pseudosphere (p ⊕ q → ℝ) c; (𝓡 n), pseudosphere (p ⊕ q → ℝ) c⟯) :=
  isIsometricImmersion_diffeomorphOfIsOrthogonal _ _

/-- `so' p q` acts on the pseudospheres of signature `(p, q)` by Killing fields: the
restriction of `x ↦ X x` is Killing, for every `X ∈ so' p q ℝ`. -/
theorem isKilling_skewField_of_mem_so' {X : Matrix (p ⊕ q) (p ⊕ q) ℝ}
    (hX : X ∈ LieAlgebra.Orthogonal.so' p q ℝ) :
    IsKilling (𝓡 n)
      (pseudosphere.skewField (c := c) n (LinearMap.toContinuousLinearMap (Matrix.toLin' X))) :=
  isKilling_skewField fun x y ↦ by
    simpa [Matrix.toLin'_apply] using Matrix.mem_so'_iff_isSkewAdjoint.mp hX x y

end Model

end PseudoRiemannian
