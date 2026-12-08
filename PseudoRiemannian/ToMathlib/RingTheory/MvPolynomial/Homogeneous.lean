/-
Copyright (c) 2026 OpenAI, Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Matteo Cipollina
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv

/-!
# Dimension and scaling of homogeneous polynomials

This file owns two facts about the space `Pₙ = homogeneousSubmodule σ R n` of homogeneous
polynomials of degree `n` in `d = card σ` variables that pinned Mathlib lacks: its dimension is
the number `C(d + n − 1, n)` of monomials of degree `n`, and a homogeneous polynomial of degree
`n` scales by `rⁿ` under `x ↦ r • x`.

## Main statements

* `MvPolynomial.instFiniteHomogeneousSubmodule`: `Pₙ` is a finite module for finite `σ`.
* `MvPolynomial.finrank_homogeneousSubmodule`: `dim Pₙ = C(d + n − 1, n)`.
* `MvPolynomial.IsHomogeneous.eval_smul`: `p (r • x) = rⁿ p x` for `p ∈ Pₙ`.

## Implementation notes

`finrank_homogeneousSubmodule` is ported from openai/math,
`lean/OAI/Geometry/HarmonicGrowth/Angular.lean` (`homogeneous_finrank`) at commit `fd4aeeb2`
(Apache 2.0). The origin states it for `MvPolynomial (Fin n) ℝ`; here `σ` is any `Fintype` and
the coefficients any commutative semiring with the strong rank condition (every nontrivial
commutative ring). The proof is the origin's: `Pₙ` is the span of the monomials of degree `n`
(`homogeneousSubmodule_eq_finsupp_supported`), which `Finset.finsuppAntidiag` counts. The
instance and `IsHomogeneous.eval_smul` are new.
-/

public section

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R]

/-- `Pₙ` is spanned by the finitely many monomials of degree `n` (`homogeneousSubmodule_fg`). -/
instance instFiniteHomogeneousSubmodule [Finite σ] (n : ℕ) :
    Module.Finite R (homogeneousSubmodule σ R n) :=
  Module.Finite.iff_fg.2 (homogeneousSubmodule_fg σ R n)

/-- A homogeneous polynomial of degree `n` scales by `rⁿ`: each monomial `∏ xᵢ ^ dᵢ` of degree
`∑ dᵢ = n` picks up `∏ r ^ dᵢ = rⁿ`. -/
theorem IsHomogeneous.eval_smul {p : MvPolynomial σ R} {n : ℕ} (hp : p.IsHomogeneous n)
    (r : R) (x : σ → R) : eval (r • x) p = r ^ n * eval x p := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : d.degree = n := by
    rw [Finsupp.degree_eq_weight_one]
    exact hp (mem_support_iff.1 hd)
  have hr : (d.prod fun _ k => r ^ k) = r ^ n := by
    rw [← hdeg, Finsupp.degree, Finsupp.prod, Finset.prod_pow_eq_pow_sum]
    rfl
  simp only [eval_monomial, Pi.smul_apply, smul_eq_mul, mul_pow, Finsupp.prod_mul, hr]
  ring

/-- **Dimension of `Pₙ`**: `C(d + n − 1, n)` with `d = card σ`, the number of exponent vectors
`σ →₀ ℕ` of total degree `n` (stars and bars). With `d = 0` it is `1` at `n = 0` (the
constants) and `0` otherwise. -/
theorem finrank_homogeneousSubmodule [Fintype σ] [StrongRankCondition R] (n : ℕ) :
    Module.finrank R (homogeneousSubmodule σ R n) = (Fintype.card σ + n - 1).choose n := by
  classical
  rw [homogeneousSubmodule_eq_finsupp_supported]
  have he : {d : σ →₀ ℕ | d.degree = n} =
      (↑((Finset.univ : Finset σ).finsuppAntidiag n) : Set (σ →₀ ℕ)) := by
    ext d
    simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  rw [he, (AddMonoidAlgebra.supportedEquivFinsupp (R := R) (S := R)
    (↑((Finset.univ : Finset σ).finsuppAntidiag n) : Set (σ →₀ ℕ))).finrank_eq,
    Module.finrank_finsupp_self]
  simp only [Finset.coe_sort_coe, Fintype.card_coe, Finset.card_finsuppAntidiag_nat_eq_choose,
    Finset.card_univ]

end MvPolynomial

end
