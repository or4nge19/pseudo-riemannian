/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Expansion of an alternating map in the exterior-power basis

`AlternatingMap.apply_eq_sum_det_smul`: an alternating map of `n` arguments is determined by its
values on increasing basis tuples, with the minors of the coordinate matrix as coefficients. It
is the general-degree companion of `AlternatingMap.eq_smul_basis_det`. It lives here, not under
`LinearAlgebra/Alternating/`, because its proof is the coordinate expansion of `ιMulti v` in
`Module.Basis.exteriorPower`, which `LinearAlgebra/Alternating/` cannot import.
-/

@[expose] public section

variable {R M N I : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [LinearOrder I] [Fintype I] {n : ℕ}

open exteriorPower Set.powersetCard in
/-- An alternating map is determined by its values on increasing basis tuples, with the
determinants of the coordinate minors as coefficients: these are the coordinates of `ιMulti v` in
the basis `b.exteriorPower n`. -/
theorem AlternatingMap.apply_eq_sum_det_smul (b : Module.Basis I R M)
    (f : M [⋀^Fin n]→ₗ[R] N) (v : Fin n → M) :
    f v = ∑ s : Set.powersetCard I n,
      (Matrix.of fun i j ↦ b.coord (ofFinEmbEquiv.symm s j) (v i)).det •
        f (b ∘ ofFinEmbEquiv.symm s) := by
  rw [← alternatingMapLinearEquiv_apply_ιMulti f v,
    ← (b.exteriorPower n).sum_repr (ιMulti R n v), map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_smul, basis_repr_apply, ιMultiDual_apply_ιMulti, basis_apply, ιMulti_family,
    alternatingMapLinearEquiv_apply_ιMulti]
