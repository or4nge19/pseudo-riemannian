/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Tensoriality
public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable

/-!
# Pointwise tensoriality without bundle smoothness

The preferred trivialization is a differentiable coordinate system at its centre even on a
continuous vector bundle. Expanding in its frame proves pointwise dependence without a
smoothness hypothesis on the bundle or a finite-dimensionality hypothesis on the base.

Extracted from `noether@ab084e0d12e8c6be0377295f61d60416e26bc43a`,
`Noether/FromMathlib/Geometry/Manifold/VectorBundle/Tensoriality.lean`.
Pin adaptations: public modules; only the finite-dimensional-fibre branch is extracted;
its pointwise corollary is named separately from the source's two-branch criterion.
-/

public section

open Bundle Set Module
open scoped Manifold ContDiff Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  {A : Type*} [AddCommGroup A] [Module 𝕜 A]

namespace TensorialAt

/-- **Tensoriality over a finite-dimensional fibre**, in the preferred trivialization at `x`: an
operation tensorial at `x` vanishes on a section differentiable at `x` that vanishes at `x`, with
no smoothness of the bundle. -/
theorem eq_zero_of_finiteDimensional_fibre [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]
    {Φ : (Π x : M, V x) → A} {x : M} (hΦ : TensorialAt I F Φ x) {τ : Π x : M, V x}
    (hτ : MDiffAt (T% τ) x) (hτx : τ x = 0) : Φ τ = 0 := by
  have hx := FiberBundle.mem_baseSet_trivializationAt F V x
  have ha (i : Fin (finrank 𝕜 F)) : MDiffAt (fun y => (finBasis 𝕜 F).equivFun
      ((trivializationAt F V x) ⟨y, τ y⟩).2 i) x :=
    (ContinuousLinearMap.proj i ∘L
      (finBasis 𝕜 F).equivFun.toContinuousLinearEquiv.toContinuousLinearMap).mdifferentiableAt.comp
      x ((mdifferentiableAt_section I τ).1 hτ)
  have hs (i : Fin (finrank 𝕜 F)) :
      MDiffAt (T% fun y => (trivializationAt F V x).symmL 𝕜 y (finBasis 𝕜 F i)) x := by
    refine (mdifferentiableAt_section _ _).2 ((mdifferentiableAt_const :
      MDifferentiableAt I 𝓘(𝕜, F) (fun _ : M => finBasis 𝕜 F i) x).congr_of_eventuallyEq ?_)
    filter_upwards [(trivializationAt F V x).open_baseSet.mem_nhds hx] with y hy
    rw [(trivializationAt F V x).symmL_apply hy, (trivializationAt F V x).apply_mk_symm hy]
  refine (hΦ.local hτ (MDifferentiableAt.sum_section (s := Finset.univ) fun i _ =>
    (ha i).smul_section (hs i)) ?_).trans ((hΦ.sum _ fun i _ => (ha i).smul_section (hs i)).trans
      (Finset.sum_eq_zero fun i _ => (hΦ.smul (ha i) (hs i)).trans ?_))
  · filter_upwards [(trivializationAt F V x).open_baseSet.mem_nhds hx] with y hy
    calc τ y = (trivializationAt F V x).symmL 𝕜 y ((trivializationAt F V x) ⟨y, τ y⟩).2 := by
          rw [(trivializationAt F V x).symmL_apply hy,
            (trivializationAt F V x).symm_apply_apply_mk hy]
      _ = _ := by
          conv_lhs => rw [← (finBasis 𝕜 F).sum_equivFun ((trivializationAt F V x) ⟨y, τ y⟩).2]
          simp only [map_sum, map_smul, Pi.smul_apply']
  · rw [hτx, ((trivializationAt F V x).linear 𝕜 hx).map_zero, map_zero, Pi.zero_apply, zero_smul]

/-- A tensorial operation on a finite-rank continuous bundle depends only on the value of a
section differentiable at the point. No smooth bundle atlas is required. -/
theorem pointwise_of_finiteDimensional_fibre [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]
    {Φ : (Π x : M, V x) → A} {x : M} (hΦ : TensorialAt I F Φ x) {σ σ' : Π x : M, V x}
    (hσ : MDiffAt (T% σ) x) (hσ' : MDiffAt (T% σ') x) (hσσ' : σ x = σ' x) :
    Φ σ = Φ σ' := by
  rw [← add_sub_cancel σ' σ, hΦ.add hσ' (mdifferentiableAt_sub_section hσ hσ'),
    hΦ.eq_zero_of_finiteDimensional_fibre (mdifferentiableAt_sub_section hσ hσ')
      (by rw [Pi.sub_apply, hσσ', sub_self]), add_zero]

end TensorialAt
