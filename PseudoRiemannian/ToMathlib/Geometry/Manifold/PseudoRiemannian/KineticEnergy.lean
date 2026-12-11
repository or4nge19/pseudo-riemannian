/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.FiberDerivative

/-!
# Fibre derivative of kinetic energy

On a real vector bundle with a pseudo-inner product on each fibre, the fibre derivative of the
kinetic energy `v ↦ ⟪v, v⟫ / 2` is the covector `⟪v, ·⟫`. The pseudo-inner products may vary
arbitrarily with the base point, since the derivative is taken in one fibre.

## Main statements

* `PseudoInnerProductSpace.hasFDerivAt_inner_self_div_two`: in a pseudo-inner product space, the
  derivative of `w ↦ ⟪w, w⟫ / 2` at `v` is `⟪v, ·⟫`.
* `Bundle.fiberDeriv_inner_self_div_two`: the fibre derivative of `v ↦ ⟪v, v⟫ / 2` is `⟪v, ·⟫`.
-/

public section

namespace PseudoInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [PseudoInnerProductSpace ℝ V]

/-- The derivative of kinetic energy in a real pseudo-inner product space is its metric covector. -/
theorem hasFDerivAt_inner_self_div_two (v : V) :
    HasFDerivAt (fun w : V ↦ inner ℝ w w / 2) (innerSL (𝕜 := ℝ) v) v := by
  let B : V →L[ℝ] V →L[ℝ] ℝ := innerSL (𝕜 := ℝ)
  have hd := (((2 : ℝ)⁻¹ • B).hasFDerivAt_apply_self v)
  have he : (((2 : ℝ)⁻¹ • B) v + ((2 : ℝ)⁻¹ • B).flip v) = innerSL (𝕜 := ℝ) v := by
    ext w
    change (2 : ℝ)⁻¹ * innerSL v w + (2 : ℝ)⁻¹ * innerSL w v = innerSL v w
    simp only [innerSL_apply, inner_comm w v]
    ring
  refine (hd.congr_fderiv he).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
  change inner ℝ w w / 2 = (2 : ℝ)⁻¹ * innerSL w w
  rw [innerSL_apply, div_eq_inv_mul]

end PseudoInnerProductSpace

open Bundle PseudoInnerProductSpace
open scoped Bundle

/-- The fibre derivative of kinetic energy is the metric covector on each fibre. -/
theorem Bundle.fiberDeriv_inner_self_div_two {B F : Type*} {V : B → Type*}
    [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] [∀ x, PseudoInnerProductSpace ℝ (V x)]
    (v : TotalSpace F V) :
    fiberDeriv (fun w : TotalSpace F V ↦ inner ℝ w.2 w.2 / 2) v = innerSL (𝕜 := ℝ) v.2 := by
  let Q (x : B) : V x →L[ℝ] V x →L[ℝ] ℝ := (2 : ℝ)⁻¹ • (innerSL (𝕜 := ℝ) (E := V x))
  have h (w : TotalSpace F V) : inner ℝ w.2 w.2 / 2 = Q w.proj w.2 w.2 := by
    change inner ℝ w.2 w.2 / 2 = (2 : ℝ)⁻¹ * PseudoInnerProductSpace.innerSL w.2 w.2
    rw [PseudoInnerProductSpace.innerSL_apply, div_eq_inv_mul]
  ext u
  rw [funext h, fiberDeriv_quadratic_apply]
  change (2 : ℝ)⁻¹ * PseudoInnerProductSpace.innerSL v.2 u +
    (2 : ℝ)⁻¹ * PseudoInnerProductSpace.innerSL u v.2 = PseudoInnerProductSpace.innerSL v.2 u
  simp only [PseudoInnerProductSpace.innerSL_apply, PseudoInnerProductSpace.inner_comm u v.2]
  ring
