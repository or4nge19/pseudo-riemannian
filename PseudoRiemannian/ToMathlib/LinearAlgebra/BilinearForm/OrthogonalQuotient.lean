/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.LinearAlgebra.Quotient.Bilinear

/-!
# The form induced on an orthogonal quotient

For a nondegenerate reflexive form the radical of the restriction to `Lᗮ` is `L ∩ Lᗮ`.
The quotient therefore carries a canonical nondegenerate form. For a null line this is
the screen metric. The same construction works for totally isotropic subspaces and for
alternating forms.
-/

public section

open LinearMap Submodule
open LinearMap (BilinForm)

namespace LinearMap.BilinForm

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  (B : BilinForm K V) (L : Submodule K V)

/-- Restrict to the orthogonal complement of `L` and descend modulo `L ∩ Lᗮ`. -/
@[expose] noncomputable def orthogonalQuotient (h : B.IsRefl) :
    BilinForm K (B.orthogonal L ⧸ L.comap (B.orthogonal L).subtype) :=
  LinearMap.liftQ₂ _ _ (B.restrict (B.orthogonal L))
    (fun x hx ↦ LinearMap.ext fun y ↦ y.property x hx)
    (fun x hx ↦ LinearMap.ext fun y ↦ h x y (y.property x hx))

@[simp] theorem orthogonalQuotient_mk (h : B.IsRefl) (x y : B.orthogonal L) :
    B.orthogonalQuotient L h (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = B x y :=
  rfl

/-- The quotient of an orthogonal complement by its intersection with `L` has no radical. -/
theorem nondegenerate_orthogonalQuotient [FiniteDimensional K V] (hB : B.Nondegenerate)
    (h : B.IsRefl) : (B.orthogonalQuotient L h).Nondegenerate := by
  have kill (x : B.orthogonal L) (hx : ∀ y : B.orthogonal L, B y x = 0) :
      (Submodule.Quotient.mk x : B.orthogonal L ⧸ L.comap (B.orthogonal L).subtype) = 0 := by
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change (x : V) ∈ L
    exact (B.orthogonal_orthogonal hB h L).le (show (x : V) ∈ B.orthogonal (B.orthogonal L)
      from fun y hy ↦ hx ⟨y, hy⟩)
  constructor <;> intro x <;> induction x using Submodule.Quotient.induction_on with
  | _ x =>
    intro hx
    apply kill x
    intro y
    first | exact h x y (hx (Submodule.Quotient.mk y)) | exact hx (Submodule.Quotient.mk y)

/-- Symmetry is preserved by orthogonal reduction. -/
theorem IsSymm.orthogonalQuotient {B : BilinForm K V} (h : B.IsSymm) :
    (B.orthogonalQuotient L h.isRefl).IsSymm := by
  constructor
  intro x y
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    induction y using Submodule.Quotient.induction_on with
    | _ y => exact h.eq x y

/-- A nondegenerate symmetric form over an ordered field that is nonnegative on the diagonal is
positive
definite. If a vector has square zero, polarization against `(B(y,y)+1)x - 2B(x,y)y`
forces all its pairings to vanish. -/
theorem IsSymm.posDef_of_nondegenerate_of_nonneg [LinearOrder K] [IsStrictOrderedRing K]
    {W : Type*} [AddCommGroup W] [Module K W]
    {A : BilinForm K W} (hs : A.IsSymm) (hd : A.Nondegenerate) (hn : ∀ x, 0 ≤ A x x) :
    A.toQuadraticMap.PosDef := by
  intro x hx
  exact lt_of_le_of_ne (hn x) fun h ↦ hx (hd.1 x fun y ↦ by
    change 0 = A x x at h
    have hh := hn ((A y y + 1) • x - (2 * A x y) • y)
    simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      ← hs.eq x y, ← h] at hh
    nlinarith [sq_nonneg (A x y)])

end LinearMap.BilinForm
