/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.BilinForm
public import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing

/-!
# Exterior powers of a linear map: induced forms, alternating maps and the wedge

For a linear map `S : M →ₗ[R] N` of modules over a commutative ring, `⋀ⁿ S` (`exteriorPower.map`)
transports the three structures on exterior powers that a metric Hodge star is built from. If
`B (S v) (T w) = B₀ v w`, then `B^{⋀ⁿ}(⋀ⁿ S u, ⋀ⁿ T y) = B₀^{⋀ⁿ}(u, y)`
(`LinearMap.BilinForm.exteriorPower_map_apply_map`); an alternating map `f` on `N`, read on `⋀ⁿ`,
reads `f ∘ S` after `⋀ⁿ S` (`exteriorPower.alternatingMapLinearEquiv_compLinearMap`); and `⋀ S`
is multiplicative on the graded pieces (`exteriorPower.map_wedge`). Scaling the map by `c` scales
`⋀ⁿ` by `cⁿ` (`exteriorPower.map_smul_eq_pow_smul`), so `(c • B)^{⋀ⁿ} = cⁿ B^{⋀ⁿ}`
(`LinearMap.BilinForm.exteriorPower_smul`).

The isometry case of a metric (`S = T`), the comparison of two forms on one module (`T = id`) and
the rescaling `S = c • id` are the three uses.
-/

@[expose] public section

noncomputable section

namespace exteriorPower

variable {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [AddCommGroup P] [Module R P]

/-- Reading `f ∘ S` on `⋀ⁿ M` is reading `f` on `⋀ⁿ N` after `⋀ⁿ S`. -/
theorem alternatingMapLinearEquiv_compLinearMap {n : ℕ} (f : N [⋀^Fin n]→ₗ[R] P)
    (S : M →ₗ[R] N) (u : ⋀[R]^n M) :
    alternatingMapLinearEquiv (f.compLinearMap S) u =
      alternatingMapLinearEquiv f (exteriorPower.map n S u) := by
  have h : alternatingMapLinearEquiv (f.compLinearMap S) =
      alternatingMapLinearEquiv f ∘ₗ exteriorPower.map n S := by
    refine linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
    rw [LinearMap.compAlternatingMap_apply, LinearMap.compAlternatingMap_apply,
      alternatingMapLinearEquiv_apply_ιMulti, LinearMap.comp_apply, map_apply_ιMulti,
      alternatingMapLinearEquiv_apply_ιMulti]
    rfl
  exact LinearMap.congr_fun h u

/-- `⋀ S` is multiplicative on the graded pieces: `⋀^{k+l} S (x ∧ y) = ⋀ᵏ S x ∧ ⋀ˡ S y`. -/
theorem map_wedge {k l : ℕ} (S : M →ₗ[R] N) (x : ⋀[R]^k M) (y : ⋀[R]^l M) :
    exteriorPower.map (k + l) S (wedge R M k l x y) =
      wedge R N k l (exteriorPower.map k S x) (exteriorPower.map l S y) := by
  apply Subtype.ext
  simp [coe_map, DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul, map_mul]

/-- `⋀ⁿ (c • S) = cⁿ ⋀ⁿ S`. -/
theorem map_smul_eq_pow_smul (n : ℕ) (c : R) (S : M →ₗ[R] N) :
    exteriorPower.map n (c • S) = c ^ n • exteriorPower.map n S := by
  refine linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
  rw [LinearMap.compAlternatingMap_apply, LinearMap.compAlternatingMap_apply, map_apply_ιMulti,
    LinearMap.smul_apply, map_apply_ιMulti]
  exact ((ιMulti R n).map_smul_univ (fun _ ↦ c) (S ∘ v)).trans (by simp)

/-- A multivector of degree `n` is a multivector of degree `m = n` in the exterior algebra, read
on the reindexed tuple. -/
theorem coe_ιMulti_cast {n m : ℕ} (h : n = m) (v : Fin n → M) :
    (ιMulti R n v : ExteriorAlgebra R M) = ιMulti R m (v ∘ Fin.cast h.symm) := by
  subst h
  rfl

end exteriorPower

namespace LinearMap.BilinForm

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N]

/-- **Induced forms along a linear map**: if `B (S v) (T w) = B₀ v w`, then
`B^{⋀ⁿ}(⋀ⁿ S u, ⋀ⁿ T y) = B₀^{⋀ⁿ}(u, y)`. -/
theorem exteriorPower_map_apply_map {B : LinearMap.BilinForm R N} {B₀ : LinearMap.BilinForm R M}
    {S T : M →ₗ[R] N} (h : ∀ v w, B (S v) (T w) = B₀ v w) (n : ℕ) (u y : ⋀[R]^n M) :
    B.exteriorPower n (exteriorPower.map n S u) (exteriorPower.map n T y) =
      B₀.exteriorPower n u y := by
  have hS : (B.exteriorPower n).compl₁₂ (exteriorPower.map n S) (exteriorPower.map n T) =
      B₀.exteriorPower n := by
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun w ↦ ?_)
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.compl₁₂_apply,
      exteriorPower.map_apply_ιMulti, bilinForm_ιMulti_ιMulti, Function.comp_apply, h]
  exact LinearMap.congr_fun₂ hS u y

/-- The form `c • B` induces `cⁿ` times the form that `B` induces on `⋀ⁿ M`. -/
theorem exteriorPower_smul (B : LinearMap.BilinForm R M) (c : R) (n : ℕ) :
    (c • B).exteriorPower n = c ^ n • B.exteriorPower n := by
  refine LinearMap.ext₂ fun u y ↦ ?_
  have h (v w : M) :
      B ((c • LinearMap.id : M →ₗ[R] M) v) ((LinearMap.id : M →ₗ[R] M) w) = (c • B) v w := by
    rw [LinearMap.smul_apply, LinearMap.id_apply, LinearMap.id_apply, map_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply]
  rw [← exteriorPower_map_apply_map h n, exteriorPower.map_smul_eq_pow_smul,
    exteriorPower.map_id, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.id_apply, map_smul,
    LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply]

end LinearMap.BilinForm
