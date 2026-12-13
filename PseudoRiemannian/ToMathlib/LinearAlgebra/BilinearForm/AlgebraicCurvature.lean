/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.LinearAlgebra.BilinearForm.Contraction
public import PseudoRiemannian.ToMathlib.LinearAlgebra.BilinearForm.Curvature
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

/-!
# Algebraic curvature tensors and the Weyl decomposition

The curvature of a connection is a `(1, 3)`-tensor `T : V → V → V → V`, `T x y z = R(x, y)z`.
Its Ricci form `Ric(T)(y, z) = tr (x ↦ T x y z)` needs no metric (`LinearMap.ricci`). Relative to a
bilinear form `B`, `T` is an *algebraic curvature tensor* when it is alternating in its first two
slots, `B (T x y z) w` is symmetric under interchange of the pairs, and the first Bianchi identity
holds (`LinearMap.BilinForm.IsAlgebraicCurvature`); the curvature of a torsion-free metric
connection is one. These need only a commutative ring.

Over a field, a nondegenerate `B` raises the last index of the *Kulkarni–Nomizu product* of two
bilinear forms, `B ((h ⊙ k) x y z) w = h(x, w) k(y, z) + h(y, z) k(x, w) - h(x, z) k(y, w) -
h(y, w) k(x, z)` (`LinearMap.BilinForm.kulkarniNomizu`), bilinear in `h` and `k`. For symmetric `B`
of dimension `n` the central identity is `Ric(B ⊙ h) = (n - 2) h + tr_B(h) B` for every bilinear
form `h` (`LinearMap.BilinForm.ricci_kulkarniNomizu`). When `n - 2` and `2 (n - 1)` are invertible
it inverts: the *Schouten form* `P = (Ric - scal / (2 (n - 1)) B) / (n - 2)` is the unique `h` with
`Ric(T - B ⊙ h) = 0`, and `T = W + B ⊙ P` with Ricci-flat *Weyl part* `W`
(`LinearMap.BilinForm.eq_add_kulkarniNomizu_and_ricci_eq_zero_iff`). Both hypotheses are forced,
in dimensions two and one. In dimension three the Weyl part of an algebraic curvature tensor
vanishes, and in dimension two an algebraic curvature tensor is `(scal / 4) B ⊙ B`, once `2 ≠ 0`.

## Main definitions

* `LinearMap.ricci`: `Ric(T)(y, z) = tr (x ↦ T x y z)`.
* `LinearMap.BilinForm.IsAlgebraicCurvature`, `LinearMap.BilinForm.algebraicCurvature`: algebraic
  curvature tensors for `B`, as a predicate and as a submodule.
* `LinearMap.BilinForm.kulkarniNomizu`: the Kulkarni–Nomizu product, last index raised by `B`.
* `LinearMap.BilinForm.scalarCurvature`: `tr_B Ric(T)`.
* `LinearMap.BilinForm.traceFree`: the trace-free part `h - (tr_B h / n) B` of a bilinear form.
* `LinearMap.BilinForm.schouten`, `LinearMap.BilinForm.weyl`: the Schouten form and the Weyl part.

## Main statements

* `LinearMap.BilinForm.apply_kulkarniNomizu_apply`: the lowered Kulkarni–Nomizu product.
* `LinearMap.BilinForm.isAlgebraicCurvature_kulkarniNomizu`: `h ⊙ k` is an algebraic curvature
  tensor for symmetric `B`, `h`, `k`.
* `LinearMap.BilinForm.ricci_kulkarniNomizu`: `Ric(B ⊙ h) = (n - 2) h + tr_B(h) B`.
* `LinearMap.BilinForm.ricci_weyl`: the Weyl part of every `(1, 3)`-tensor is Ricci-flat when
  `n - 2 ≠ 0` and `2 (n - 1) ≠ 0`.
* `LinearMap.BilinForm.eq_add_kulkarniNomizu_and_ricci_eq_zero_iff`: the decomposition
  `T = W + B ⊙ h` with `Ric W = 0` is unique: `W` is the Weyl part and `h` the Schouten form.
* `LinearMap.BilinForm.IsAlgebraicCurvature.weyl`: the Weyl part of an algebraic curvature
  tensor is one.
* `LinearMap.BilinForm.IsAlgebraicCurvature.eq_kulkarniNomizu_schouten_of_finrank_eq_three`: in
  dimension three `T = B ⊙ P`.
* `LinearMap.BilinForm.eq_smul_kulkarniNomizu_self_of_finrank_eq_two`: in dimension two
  `T = (scal / 4) B ⊙ B`.

## Implementation notes

The carrier is the curried `(1, 3)`-tensor `V →ₗ V →ₗ V →ₗ V` of
`LinearMap.BilinForm.exists_eq_constant_curvature_of_finrank_eq_two` and of the curvature tensor
of a connection: no new encoding, and the Ricci form is a trace without a metric. The metric is any
nondegenerate symmetric bilinear form over any field; no signature, positivity or characteristic
zero is assumed, and the characteristic enters only through `n - 2`, `2 (n - 1)` and `2`. This
beats the real, definite or Lorentzian developments of the decomposition by holding over every
field and in every signature, each scalar hypothesis forced
(`tests/Counterexamples/WeylDecomposition.lean`).

## References

* Arthur L. Besse, *Einstein Manifolds*, Springer (1987), Chapter 1, §G.
* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press
  (1983), Proposition 3.36 and Definition 3.51.
-/

@[expose] public section

open Module

namespace LinearMap

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The *Ricci form* `Ric(T)(y, z) = tr (x ↦ T x y z)` of a `(1, 3)`-tensor; for the curvature
`T x y z = R(x, y)z` of a connection it is O'Neill's Definition 3.51. No metric enters. -/
noncomputable def ricci : (M →ₗ[R] M →ₗ[R] M →ₗ[R] M) →ₗ[R] LinearMap.BilinForm R M where
  toFun T := LinearMap.mk₂ R (fun y z ↦ LinearMap.trace R M ((T.flip y).flip z))
    (fun _ _ _ ↦ by rw [← map_add]; congr 1; ext; simp)
    (fun _ _ _ ↦ by rw [← map_smul]; congr 1; ext; simp)
    (fun _ _ _ ↦ by rw [← map_add]; congr 1; ext; simp)
    (fun _ _ _ ↦ by rw [← map_smul]; congr 1; ext; simp)
  map_add' _ _ := by
    ext y z
    simp only [mk₂_apply, LinearMap.add_apply]
    rw [← map_add]
    congr 1
  map_smul' _ _ := by
    ext y z
    simp only [mk₂_apply, LinearMap.smul_apply, RingHom.id_apply]
    rw [← map_smul]
    congr 1

theorem ricci_apply (T : M →ₗ[R] M →ₗ[R] M →ₗ[R] M) (y z : M) :
    ricci T y z = LinearMap.trace R M ((T.flip y).flip z) :=
  rfl

/-- `map_sub` for the Ricci form, stated so that it rewrites without elaborating the additive
group of `(1, 3)`-tensors. -/
theorem ricci_sub (T T' : M →ₗ[R] M →ₗ[R] M →ₗ[R] M) : ricci (T - T') = ricci T - ricci T' := by
  ext y z
  simp only [ricci_apply, LinearMap.sub_apply]
  rw [← map_sub]
  congr 1

namespace BilinForm

/-- An *algebraic curvature tensor* for `B`: a `(1, 3)`-tensor alternating in its first two
slots, with `B (T x y z) w` symmetric under interchange of the pairs, satisfying the first Bianchi
identity (O'Neill, Proposition 3.36). -/
structure IsAlgebraicCurvature (B : LinearMap.BilinForm R M) (T : M →ₗ[R] M →ₗ[R] M →ₗ[R] M) :
    Prop where
  apply_self (x : M) : T x x = 0
  pair_swap (x y z w : M) : B (T x y z) w = B (T z w x) y
  bianchi (x y z : M) : T x y z + T y z x + T z x y = 0

variable {B : LinearMap.BilinForm R M} {T T' : M →ₗ[R] M →ₗ[R] M →ₗ[R] M}

theorem isAlgebraicCurvature_iff : B.IsAlgebraicCurvature T ↔ (∀ x, T x x = 0) ∧
    (∀ x y z w, B (T x y z) w = B (T z w x) y) ∧ ∀ x y z, T x y z + T y z x + T z x y = 0 :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

namespace IsAlgebraicCurvature

theorem apply_swap (hT : B.IsAlgebraicCurvature T) (x y : M) : T y x = -T x y := by
  have h := hT.apply_self (x + y)
  simp only [map_add, LinearMap.add_apply, hT.apply_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- The lowered tensor is alternating in its last two slots. -/
theorem apply_apply_swap (hT : B.IsAlgebraicCurvature T) (x y z w : M) :
    B (T x y w) z = -B (T x y z) w := by
  rw [hT.pair_swap, hT.apply_swap, LinearMap.neg_apply, map_neg, LinearMap.neg_apply,
    hT.pair_swap z w]

theorem apply_apply_self (hT : B.IsAlgebraicCurvature T) (x y z : M) : B (T x y z) z = 0 := by
  rw [hT.pair_swap, hT.apply_self, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]

protected theorem zero : B.IsAlgebraicCurvature 0 :=
  ⟨fun _ ↦ rfl, fun _ _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

protected theorem add (hT : B.IsAlgebraicCurvature T) (hT' : B.IsAlgebraicCurvature T') :
    B.IsAlgebraicCurvature (T + T') :=
  ⟨fun x ↦ by simp [hT.apply_self, hT'.apply_self],
    fun x y z w ↦ by simp [hT.pair_swap x y z w, hT'.pair_swap x y z w],
    fun x y z ↦ by
      simp only [LinearMap.add_apply]
      linear_combination (norm := module) hT.bianchi x y z + hT'.bianchi x y z⟩

protected theorem smul (hT : B.IsAlgebraicCurvature T) (c : R) :
    B.IsAlgebraicCurvature (c • T) :=
  ⟨fun x ↦ by simp [hT.apply_self], fun x y z w ↦ by simp [hT.pair_swap x y z w],
    fun x y z ↦ by simp only [LinearMap.smul_apply, ← smul_add, hT.bianchi, smul_zero]⟩

protected theorem neg (hT : B.IsAlgebraicCurvature T) : B.IsAlgebraicCurvature (-T) := by
  rw [← neg_one_smul R T]
  exact hT.smul (-1)

protected theorem sub (hT : B.IsAlgebraicCurvature T) (hT' : B.IsAlgebraicCurvature T') :
    B.IsAlgebraicCurvature (T - T') :=
  ⟨fun x ↦ by simp [hT.apply_self, hT'.apply_self],
    fun x y z w ↦ by simp [hT.pair_swap x y z w, hT'.pair_swap x y z w],
    fun x y z ↦ by
      simp only [LinearMap.sub_apply]
      linear_combination (norm := module) hT.bianchi x y z - hT'.bianchi x y z⟩

end IsAlgebraicCurvature

variable (B) in
/-- The submodule of algebraic curvature tensors for `B`. -/
def algebraicCurvature : Submodule R (M →ₗ[R] M →ₗ[R] M →ₗ[R] M) where
  carrier := {T | B.IsAlgebraicCurvature T}
  add_mem' := IsAlgebraicCurvature.add
  zero_mem' := IsAlgebraicCurvature.zero
  smul_mem' c _ hT := IsAlgebraicCurvature.smul hT c

@[simp]
theorem mem_algebraicCurvature : T ∈ B.algebraicCurvature ↔ B.IsAlgebraicCurvature T :=
  Iff.rfl

end BilinForm

end CommRing

namespace BilinForm

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)

/-- The *Kulkarni–Nomizu product* of two bilinear forms with its last index raised by `B`:
`(h ⊙ k) x y z = k(y, z) h♯x + h(y, z) k♯x - k(x, z) h♯y - h(x, z) k♯y`, `h♯` being `h` raised
by `B` (`symmCompOfNondegenerate`). It is bilinear in `h` and `k`; lowered, it is the
Kulkarni–Nomizu product (`apply_kulkarniNomizu_apply`). -/
noncomputable def kulkarniNomizu :
    LinearMap.BilinForm K V →ₗ[K] LinearMap.BilinForm K V →ₗ[K] V →ₗ[K] V →ₗ[K] V →ₗ[K] V :=
  LinearMap.mk₂ K (fun h k ↦ LinearMap.mk₂ K (fun x y ↦
      (k y).smulRight (h.symmCompOfNondegenerate B hB x) +
        (h y).smulRight (k.symmCompOfNondegenerate B hB x) -
        (k x).smulRight (h.symmCompOfNondegenerate B hB y) -
        (h x).smulRight (k.symmCompOfNondegenerate B hB y))
      (fun _ _ _ ↦ by ext; simp; module) (fun _ _ _ ↦ by ext; simp; module)
      (fun _ _ _ ↦ by ext; simp; module) (fun _ _ _ ↦ by ext; simp; module))
    (fun _ _ _ ↦ by ext; simp [symmCompOfNondegenerate]; module)
    (fun _ _ _ ↦ by ext; simp [symmCompOfNondegenerate]; module)
    (fun _ _ _ ↦ by ext; simp [symmCompOfNondegenerate]; module)
    (fun _ _ _ ↦ by ext; simp [symmCompOfNondegenerate]; module)

theorem kulkarniNomizu_apply (h k : LinearMap.BilinForm K V) (x y z : V) :
    B.kulkarniNomizu hB h k x y z =
      k y z • h.symmCompOfNondegenerate B hB x + h y z • k.symmCompOfNondegenerate B hB x -
        k x z • h.symmCompOfNondegenerate B hB y - h x z • k.symmCompOfNondegenerate B hB y :=
  rfl

/-- **The lowered Kulkarni–Nomizu product**: `B ((h ⊙ k) x y z) w =
h(x, w) k(y, z) + h(y, z) k(x, w) - h(x, z) k(y, w) - h(y, w) k(x, z)`. -/
@[simp]
theorem apply_kulkarniNomizu_apply (h k : LinearMap.BilinForm K V) (x y z w : V) :
    B (B.kulkarniNomizu hB h k x y z) w =
      h x w * k y z + h y z * k x w - h x z * k y w - h y w * k x z := by
  simp only [kulkarniNomizu_apply, map_sub, map_add, map_smul, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.smul_apply, symmCompOfNondegenerate_left_apply, smul_eq_mul]
  ring

theorem kulkarniNomizu_comm (h k : LinearMap.BilinForm K V) :
    B.kulkarniNomizu hB h k = B.kulkarniNomizu hB k h := by
  ext x y z
  simp only [kulkarniNomizu_apply]
  abel

/-- `B` raised by itself is the identity. -/
@[simp]
theorem symmCompOfNondegenerate_self_apply (v : V) : B.symmCompOfNondegenerate B hB v = v :=
  sub_eq_zero.mp (hB.1 _ fun w ↦ by
    rw [map_sub, LinearMap.sub_apply, symmCompOfNondegenerate_left_apply, sub_self])

/-- `(B ⊙ h) x y z = h(y, z) x + B(y, z) h♯x - h(x, z) y - B(x, z) h♯y`. -/
theorem kulkarniNomizu_self_left_apply (h : LinearMap.BilinForm K V) (x y z : V) :
    B.kulkarniNomizu hB B h x y z = h y z • x + B y z • h.symmCompOfNondegenerate B hB x -
      h x z • y - B x z • h.symmCompOfNondegenerate B hB y := by
  rw [kulkarniNomizu_apply, symmCompOfNondegenerate_self_apply,
    symmCompOfNondegenerate_self_apply]

/-- `(B ⊙ B) x y z = 2 (B(y, z) x - B(x, z) y)`: constant curvature `κ` is `(κ / 2) B ⊙ B`. -/
theorem kulkarniNomizu_self_self_apply (x y z : V) :
    B.kulkarniNomizu hB B B x y z = (2 : K) • (B y z • x - B x z • y) := by
  rw [kulkarniNomizu_self_left_apply, symmCompOfNondegenerate_self_apply,
    symmCompOfNondegenerate_self_apply]
  module

variable {B}

/-- The Kulkarni–Nomizu product of two symmetric forms is an algebraic curvature tensor; `B` need
not be symmetric. -/
theorem isAlgebraicCurvature_kulkarniNomizu {h k : LinearMap.BilinForm K V}
    (hh : h.IsSymm) (hk : k.IsSymm) : B.IsAlgebraicCurvature (B.kulkarniNomizu hB h k) where
  apply_self x := by ext; simp [kulkarniNomizu_apply]
  pair_swap x y z w := by
    rw [apply_kulkarniNomizu_apply, apply_kulkarniNomizu_apply, hh.eq z y, hk.eq w x, hh.eq w x,
      hk.eq z y, hh.eq z x, hk.eq w y, hh.eq w y, hk.eq z x]
    ring
  bianchi x y z := hB.1 _ fun w ↦ by
    simp only [map_add, LinearMap.add_apply, apply_kulkarniNomizu_apply]
    rw [hh.eq z y, hk.eq z y, hh.eq z x, hk.eq z x, hh.eq y x, hk.eq y x]
    ring

omit [FiniteDimensional K V] in
/-- `∑ᵢ B bᵢ z · h(y, bⁱ) = h(y, z)` for symmetric `B`. -/
theorem sum_apply_mul_apply_dualBasis (hs : B.IsSymm) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι K V) (h : LinearMap.BilinForm K V) (y z : V) :
    ∑ i, B (b i) z * h y (B.dualBasis hB b i) = h y z := by
  conv_rhs => rw [← B.sum_apply_smul_dualBasis hB b z]
  simp [map_sum, hs.eq z]

omit [FiniteDimensional K V] in
/-- `∑ᵢ B y bⁱ · h(bᵢ, z) = h(y, z)` for symmetric `B`. -/
theorem sum_apply_dualBasis_mul_apply (hs : B.IsSymm) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι K V) (h : LinearMap.BilinForm K V) (y z : V) :
    ∑ i, B y (B.dualBasis hB b i) * h (b i) z = h y z := by
  conv_rhs => rw [← B.sum_dualBasis_apply_smul hB b y]
  simp [map_sum, hs.eq y]

/-- For symmetric `B`, the Ricci form in a basis `bᵢ` and its `B`-dual basis `bⁱ`:
`Ric(T)(y, z) = ∑ᵢ B (T bᵢ y z) bⁱ`. -/
theorem ricci_apply_eq_sum (hs : B.IsSymm) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι K V) (T : V →ₗ[K] V →ₗ[K] V →ₗ[K] V) (y z : V) :
    ricci T y z = ∑ i, B (T (b i) y z) (B.dualBasis hB b i) := by
  rw [ricci_apply, trace_eq_contraction_of_isSymm hB hs, B.contraction_eq_sum hB b]
  rfl

/-- **The Ricci form of a Kulkarni–Nomizu product with the metric**,
`Ric(B ⊙ h) = (n - 2) h + tr_B(h) B`, for every bilinear form `h` (Besse, 1.116). -/
theorem ricci_kulkarniNomizu (hs : B.IsSymm) (h : LinearMap.BilinForm K V) :
    ricci (B.kulkarniNomizu hB B h) = ((finrank K V : K) - 2) • h + B.contraction hB h • B := by
  let b := Module.finBasis K V
  ext y z
  have hn : ∑ i, B (b i) (B.dualBasis hB b i) = finrank K V := by
    simpa [B.contraction_eq_sum hB b] using contraction_self hB hs
  have htr := B.contraction_eq_sum hB b h
  rw [ricci_apply_eq_sum hB hs b]
  simp only [apply_kulkarniNomizu_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, hn, ← htr, sum_apply_mul_apply_dualBasis hB hs,
    sum_apply_dualBasis_mul_apply hB hs, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

variable (B)

/-- The *scalar curvature* `tr_B Ric(T)` of a `(1, 3)`-tensor. -/
noncomputable def scalarCurvature : (V →ₗ[K] V →ₗ[K] V →ₗ[K] V) →ₗ[K] K :=
  B.contraction hB ∘ₗ ricci

@[simp]
theorem scalarCurvature_apply (T : V →ₗ[K] V →ₗ[K] V →ₗ[K] V) :
    B.scalarCurvature hB T = B.contraction hB (ricci T) :=
  rfl

/-- The *trace-free part* `h - (tr_B h / n) B` of a bilinear form. -/
noncomputable def traceFree : LinearMap.BilinForm K V →ₗ[K] LinearMap.BilinForm K V where
  toFun h := h - (B.contraction hB h / finrank K V) • B
  map_add' h h' := by ext; simp [add_div]; ring
  map_smul' c h := by ext; simp [mul_div_assoc]; ring

@[simp]
theorem traceFree_apply (h : LinearMap.BilinForm K V) :
    B.traceFree hB h = h - (B.contraction hB h / finrank K V) • B :=
  rfl

/-- The *Schouten form* `P = (Ric - scal / (2 (n - 1)) B) / (n - 2)` of a `(1, 3)`-tensor. -/
noncomputable def schouten : (V →ₗ[K] V →ₗ[K] V →ₗ[K] V) →ₗ[K] LinearMap.BilinForm K V where
  toFun T := ((finrank K V : K) - 2)⁻¹ •
    (ricci T - (B.scalarCurvature hB T / (2 * ((finrank K V : K) - 1))) • B)
  map_add' T T' := by ext; simp [add_div]; ring
  map_smul' c T := by ext; simp [mul_div_assoc]; ring

@[simp]
theorem schouten_apply (T : V →ₗ[K] V →ₗ[K] V →ₗ[K] V) :
    B.schouten hB T = ((finrank K V : K) - 2)⁻¹ •
      (ricci T - (B.scalarCurvature hB T / (2 * ((finrank K V : K) - 1))) • B) :=
  rfl

/-- The *Weyl part* `T - B ⊙ P(T)` of a `(1, 3)`-tensor. -/
noncomputable def weyl : (V →ₗ[K] V →ₗ[K] V →ₗ[K] V) →ₗ[K] V →ₗ[K] V →ₗ[K] V →ₗ[K] V where
  toFun T := T - B.kulkarniNomizu hB B (B.schouten hB T)
  map_add' T T' := by simp only [map_add]; abel
  map_smul' c T := by ext; simp [smul_sub]

@[simp]
theorem weyl_apply (T : V →ₗ[K] V →ₗ[K] V →ₗ[K] V) :
    B.weyl hB T = T - B.kulkarniNomizu hB B (B.schouten hB T) :=
  rfl

/-- Every `(1, 3)`-tensor is its Weyl part plus `B ⊙ P`. -/
theorem weyl_add_kulkarniNomizu_schouten (T : V →ₗ[K] V →ₗ[K] V →ₗ[K] V) :
    B.weyl hB T + B.kulkarniNomizu hB B (B.schouten hB T) = T := by
  ext
  simp [weyl_apply]

variable {B}

/-- The scalar curvature of `B ⊙ h` is `2 (n - 1) tr_B h`. -/
theorem scalarCurvature_kulkarniNomizu (hs : B.IsSymm) (h : LinearMap.BilinForm K V) :
    B.scalarCurvature hB (B.kulkarniNomizu hB B h) =
      2 * ((finrank K V : K) - 1) * B.contraction hB h := by
  rw [scalarCurvature_apply, ricci_kulkarniNomizu hB hs, map_add, map_smul, map_smul,
    contraction_self hB hs, smul_eq_mul, smul_eq_mul]
  ring

/-- The trace-free part has zero trace when `n` is invertible. -/
theorem contraction_traceFree (hs : B.IsSymm) (hn : (finrank K V : K) ≠ 0)
    (h : LinearMap.BilinForm K V) : B.contraction hB (B.traceFree hB h) = 0 := by
  rw [traceFree_apply]
  refine (map_sub (B.contraction (N := K) hB) _ _).trans ?_
  rw [map_smul, contraction_self hB hs, smul_eq_mul, div_mul_cancel₀ _ hn, sub_self]

/-- The trace of the Schouten form is `scal / (2 (n - 1))`. -/
theorem contraction_schouten (hs : B.IsSymm) (h2 : (finrank K V : K) - 2 ≠ 0)
    (h1 : 2 * ((finrank K V : K) - 1) ≠ 0) (T : V →ₗ[K] V →ₗ[K] V →ₗ[K] V) :
    B.contraction hB (B.schouten hB T) =
      B.scalarCurvature hB T / (2 * ((finrank K V : K) - 1)) := by
  have e : B.contraction hB
      (ricci T - (B.scalarCurvature hB T / (2 * ((finrank K V : K) - 1))) • B) =
      B.scalarCurvature hB T -
        B.scalarCurvature hB T / (2 * ((finrank K V : K) - 1)) * finrank K V :=
    by
      refine (map_sub (B.contraction (N := K) hB) _ _).trans ?_
      rw [map_smul, contraction_self hB hs, smul_eq_mul, scalarCurvature_apply]
  have h1' : (finrank K V : K) - 1 ≠ 0 := right_ne_zero_of_mul h1
  have h2' : (2 : K) ≠ 0 := left_ne_zero_of_mul h1
  rw [schouten_apply, map_smul, e, smul_eq_mul]
  field_simp
  ring

/-- **The Weyl part is Ricci-flat**, for every `(1, 3)`-tensor, when `n - 2` and `2 (n - 1)` are
invertible; both hypotheses are forced (`WeylDecompositionTest`). -/
theorem ricci_weyl (hs : B.IsSymm) (h2 : (finrank K V : K) - 2 ≠ 0)
    (h1 : 2 * ((finrank K V : K) - 1) ≠ 0) (T : V →ₗ[K] V →ₗ[K] V →ₗ[K] V) :
    ricci (B.weyl hB T) = 0 := by
  rw [weyl_apply, ricci_sub, ricci_kulkarniNomizu hB hs, contraction_schouten hB hs h2 h1,
    schouten_apply, smul_smul,
    mul_inv_cancel₀ h2, one_smul]
  ext y z
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    LinearMap.zero_apply]
  ring

/-- **Uniqueness of the Weyl decomposition**: `T = W + B ⊙ h` with Ricci-flat `W` holds exactly
when `W` is the Weyl part and `h` the Schouten form, for every `(1, 3)`-tensor `T` and bilinear
form `h`, when `n - 2` and `2 (n - 1)` are invertible. -/
theorem eq_add_kulkarniNomizu_and_ricci_eq_zero_iff (hs : B.IsSymm)
    (h2 : (finrank K V : K) - 2 ≠ 0) (h1 : 2 * ((finrank K V : K) - 1) ≠ 0)
    {T W : V →ₗ[K] V →ₗ[K] V →ₗ[K] V} {h : LinearMap.BilinForm K V} :
    (T = W + B.kulkarniNomizu hB B h ∧ ricci W = 0) ↔
      (W = B.weyl hB T ∧ h = B.schouten hB T) := by
  constructor
  · rintro ⟨rfl, hW⟩
    have hric : ricci (W + B.kulkarniNomizu hB B h) =
        ((finrank K V : K) - 2) • h + B.contraction hB h • B := by
      rw [map_add, hW, zero_add, ricci_kulkarniNomizu hB hs]
    have hscal : B.scalarCurvature hB (W + B.kulkarniNomizu hB B h) =
        2 * ((finrank K V : K) - 1) * B.contraction hB h := by
      rw [scalarCurvature_apply, hric, map_add, map_smul, map_smul, contraction_self hB hs,
        smul_eq_mul, smul_eq_mul]
      ring
    have hP : B.schouten hB (W + B.kulkarniNomizu hB B h) = h := by
      rw [schouten_apply, hric, hscal, mul_div_cancel_left₀ _ h1]
      ext y z
      simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply, smul_eq_mul]
      field_simp
      ring
    refine ⟨?_, hP.symm⟩
    rw [weyl_apply, hP]
    exact (add_sub_cancel_right W _).symm
  · rintro ⟨rfl, rfl⟩
    exact ⟨(weyl_add_kulkarniNomizu_schouten B hB T).symm, ricci_weyl hB hs h2 h1 T⟩

namespace IsAlgebraicCurvature

variable (hs : B.IsSymm) {T : V →ₗ[K] V →ₗ[K] V →ₗ[K] V}
include hB hs

/-- The Ricci form of an algebraic curvature tensor is symmetric. -/
theorem ricci_isSymm (hT : B.IsAlgebraicCurvature T) : (ricci T).IsSymm := by
  refine ⟨fun y z ↦ ?_⟩
  let b := Module.finBasis K V
  rw [ricci_apply_eq_sum hB hs b, ricci_apply, trace_eq_contraction_of_isSymm hB hs,
    contraction_eq_sum_dualBasis_left hB hs b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hT.pair_swap, LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.flip_apply,
    hT.apply_swap, LinearMap.neg_apply, map_neg, LinearMap.neg_apply, hT.apply_apply_swap, neg_neg]

/-- The Schouten form of an algebraic curvature tensor is symmetric. -/
theorem schouten_isSymm (hT : B.IsAlgebraicCurvature T) : (B.schouten hB T).IsSymm := by
  refine ⟨fun y z ↦ ?_⟩
  simp only [schouten_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    (hT.ricci_isSymm hB hs).eq y z, hs.eq y z]

/-- The Weyl part of an algebraic curvature tensor is an algebraic curvature tensor. -/
theorem weyl (hT : B.IsAlgebraicCurvature T) : B.IsAlgebraicCurvature (B.weyl hB T) :=
  hT.sub (isAlgebraicCurvature_kulkarniNomizu hB hs (hT.schouten_isSymm hB hs))

omit hB hs in
/-- In dimension at most one an algebraic curvature tensor vanishes: it is alternating. -/
theorem eq_zero_of_finrank_le_one (hT : B.IsAlgebraicCurvature T) (hn : finrank K V ≤ 1) :
    T = 0 := by
  obtain ⟨v, hv⟩ := finrank_le_one_iff.mp hn
  ext x y
  obtain ⟨a, rfl⟩ := hv x
  obtain ⟨c, rfl⟩ := hv y
  simp [hT.apply_self]

/-- **In dimension three a Ricci-flat algebraic curvature tensor vanishes**, once `2 ≠ 0`; in
characteristic two the constant-curvature tensor is a nonzero counterexample. -/
theorem eq_zero_of_ricci_eq_zero_of_finrank_eq_three (h2 : (2 : K) ≠ 0)
    (hn : finrank K V = 3) (hT : B.IsAlgebraicCurvature T) (hric : ricci T = 0) : T = 0 := by
  have : Invertible (2 : K) := invertibleOfNonzero h2
  obtain ⟨e, he⟩ : ∃ e : Basis (Fin 3) K V, B.IsOrthoᵢ e := by
    have hh := exists_orthogonal_basis (isSymm_iff.mp hs)
    rw [hn] at hh
    exact hh
  have hε (i : Fin 3) : B (e i) (e i) ≠ 0 := he.not_isOrtho_basis_self_of_separatingLeft hB.1 i
  have hd : B.dualBasis hB e = fun i ↦ (B (e i) (e i))⁻¹ • e i := by
    rw [dualBasis_eq_iff]
    intro i j
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    split_ifs with hij
    · rw [hij, inv_mul_cancel₀ (hε i)]
    · rw [he (Ne.symm hij), mul_zero]
  have hr (a c : Fin 3) : ∑ i, (B (e i) (e i))⁻¹ * B (T (e i) (e a) (e c)) (e i) = 0 := by
    simpa [ricci_apply_eq_sum hB hs e, hd] using
      congrArg (fun F : LinearMap.BilinForm K V ↦ F (e a) (e c)) hric
  have s1 (i j k l : Fin 3) : B (T (e j) (e i) (e k)) (e l) = -B (T (e i) (e j) (e k)) (e l) := by
    rw [hT.apply_swap, LinearMap.neg_apply, map_neg, LinearMap.neg_apply]
  have s2 (i j k l : Fin 3) : B (T (e i) (e j) (e l)) (e k) = -B (T (e i) (e j) (e k)) (e l) :=
    hT.apply_apply_swap _ _ _ _
  have p (i j k l : Fin 3) : B (T (e i) (e j) (e k)) (e l) = B (T (e k) (e l) (e i)) (e j) :=
    hT.pair_swap _ _ _ _
  have inv0 {a : K} (i : Fin 3) (h : (B (e i) (e i))⁻¹ * a = 0) : a = 0 :=
    (mul_eq_zero.mp h).resolve_left (inv_ne_zero (hε i))
  have c1 := inv0 0 (by simpa [Fin.sum_univ_three, hT.apply_self, hT.apply_apply_self] using hr 1 2)
  have c2 := inv0 1 (by simpa [Fin.sum_univ_three, hT.apply_self, hT.apply_apply_self] using hr 0 2)
  have c3 := inv0 2 (by simpa [Fin.sum_univ_three, hT.apply_self, hT.apply_apply_self] using hr 0 1)
  have d0 := hr 0 0
  have d1 := hr 1 1
  have d2 := hr 2 2
  simp only [Fin.sum_univ_three, hT.apply_self, LinearMap.zero_apply, map_zero, mul_zero,
    zero_add, add_zero] at d0 d1 d2
  rw [p 1 0 0 1] at d0
  rw [p 2 0 0 2] at d0
  rw [p 2 1 1 2] at d1
  have ha : B (T (e 0) (e 1) (e 1)) (e 0) = 0 := by
    have h := (inv_ne_zero (hε 0))
    have h' := (inv_ne_zero (hε 1))
    have hz : 2 * ((B (e 0) (e 0))⁻¹ * (B (e 1) (e 1))⁻¹) * B (T (e 0) (e 1) (e 1)) (e 0) = 0 := by
      linear_combination (B (e 0) (e 0))⁻¹ * d0 + (B (e 1) (e 1))⁻¹ * d1 -
        (B (e 2) (e 2))⁻¹ * d2
    simpa [h2, h, h'] using hz
  have hb : B (T (e 0) (e 2) (e 2)) (e 0) = 0 := inv0 2 (by simpa [ha] using d0)
  have hc : B (T (e 1) (e 2) (e 2)) (e 1) = 0 := inv0 2 (by simpa [ha] using d1)
  have n1 : B (T (e 0) (e 1) (e 0)) (e 1) = 0 := by rw [s2, ha, neg_zero]
  have n2 : B (T (e 0) (e 1) (e 0)) (e 2) = 0 := by rw [s2, c1, neg_zero]
  have n3 : B (T (e 0) (e 1) (e 1)) (e 2) = 0 := by
    rw [s2, ← neg_neg (B _ _), ← s1, c2, neg_zero, neg_zero]
  have n4 : B (T (e 0) (e 2) (e 0)) (e 2) = 0 := by rw [s2, hb, neg_zero]
  have n5 : B (T (e 0) (e 2) (e 1)) (e 2) = 0 := by rw [← neg_neg (B _ _), ← s1, c3, neg_zero]
  have n6 : B (T (e 1) (e 2) (e 1)) (e 2) = 0 := by rw [s2, hc, neg_zero]
  have hall (i j k l : Fin 3) : B (T (e i) (e j) (e k)) (e l) = 0 := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [s1 0 1, s1 0 2, s1 1 2, s2 _ _ 0 1, s2 _ _ 0 2, s2 _ _ 1 2, p 0 2 0 1, p 1 2 0 1,
        p 1 2 0 2, n1, n2, n3, n4, n5, n6, hT.apply_self, hT.apply_apply_self]
  have hT0 (i j k : Fin 3) : T (e i) (e j) (e k) = 0 :=
    hB.1 _ fun w ↦ by
      rw [← e.sum_repr w]
      simp only [map_sum, map_smul, hall, smul_zero, Finset.sum_const_zero]
  refine e.ext fun i ↦ e.ext fun j ↦ e.ext fun k ↦ ?_
  simpa using hT0 i j k

/-- **In dimension three the Weyl part vanishes**: an algebraic curvature tensor is `B ⊙ P`, the
Kulkarni–Nomizu product with its Schouten form, once `2 ≠ 0`. -/
theorem eq_kulkarniNomizu_schouten_of_finrank_eq_three (h2 : (2 : K) ≠ 0)
    (hn : finrank K V = 3) (hT : B.IsAlgebraicCurvature T) :
    T = B.kulkarniNomizu hB B (B.schouten hB T) := by
  have hn2 : (finrank K V : K) - 2 ≠ 0 := by rw [hn]; norm_num
  have h31 : (3 : K) - 1 = 2 := by norm_num
  have hn1 : 2 * ((finrank K V : K) - 1) ≠ 0 := by
    rw [hn, Nat.cast_ofNat, h31]
    exact mul_ne_zero h2 h2
  have hW := (hT.weyl hB hs).eq_zero_of_ricci_eq_zero_of_finrank_eq_three hB hs h2 hn
    (ricci_weyl hB hs hn2 hn1 T)
  conv_lhs => rw [← weyl_add_kulkarniNomizu_schouten B hB T, hW, zero_add]


end IsAlgebraicCurvature

/-- **In dimension two a curvature tensor is `(scal / 4) B ⊙ B`**, for a symmetric nondegenerate
`B` and `2 ≠ 0`: only alternation and skewness of each `T x y` are used. -/
theorem eq_smul_kulkarniNomizu_self_of_finrank_eq_two (hs : B.IsSymm) (h2 : (2 : K) ≠ 0)
    (hn : finrank K V = 2) {T : V →ₗ[K] V →ₗ[K] V →ₗ[K] V} (hself : ∀ x, T x x = 0)
    (hskew : ∀ x y z w, B (T x y z) w = -B z (T x y w)) :
    T = (B.scalarCurvature hB T / 4) • B.kulkarniNomizu hB B B := by
  have : Invertible (2 : K) := invertibleOfNonzero h2
  obtain ⟨κ, hκ⟩ := exists_eq_constant_curvature_of_finrank_eq_two B hs hB hn T hself hskew
  have hT : T = (κ / 2) • B.kulkarniNomizu hB B B := by
    ext x y z
    rw [hκ, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      kulkarniNomizu_self_self_apply, smul_smul, div_mul_cancel₀ _ h2]
  have hscal : B.scalarCurvature hB T = 2 * κ := by
    rw [hT, map_smul, scalarCurvature_kulkarniNomizu hB hs, contraction_self hB hs, hn,
      smul_eq_mul, Nat.cast_ofNat, div_mul_eq_mul_div, div_eq_iff h2]
    ring
  have h4 : (4 : K) = 2 * 2 := by norm_num
  rw [hscal, h4, mul_div_mul_left _ _ h2]
  exact hT

end BilinForm

end LinearMap
