/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.BumpFunction
public import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Smooth bumps on segments and finite partitions of unity on compact sets

A smooth bump function equal to one on `[u, v]` and supported in an open convex `J ⊆ ℝ` turns
the identity of `[u, v]` into a global smooth path with values in `J`
(`TopologicalSpace.Opens.exists_contDiff_eqOn_Icc`). On a finite-dimensional Hausdorff `C^n`
manifold, `n ≤ ∞`, finitely many `C^n` bumps subordinate to given neighbourhoods of the points of
a compact set sum to `1` on it (`Manifold.exists_finset_contMDiff_sum_eq_one`).

## Implementation notes

`Manifold.exists_finset_contMDiff_sum_eq_one` needs neither σ-compactness nor a partition of unity
of the whole manifold: the bumps `b x` of a finite subcover are made to sum to `1` by the
products `b x * ∏ (1 - b j)` over the earlier points `j`.
-/

public section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace TopologicalSpace.Opens

/-- On an open convex time axis, the identity on a nondegenerate compact segment extends
to a global smooth path with values in the axis and unit velocity on the closed segment. -/
theorem exists_contDiff_eqOn_Icc {J : Opens ℝ} (hJ : Convex ℝ (J : Set ℝ))
    {u v : J} (huv : (u : ℝ) < v) :
    ∃ b : ℝ → J, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℝ) ∞ b ∧
      EqOn (fun t ↦ (b t : ℝ)) id (Icc (u : ℝ) v) ∧
      ∀ t ∈ Icc (u : ℝ) v, HasDerivAt (fun t ↦ (b t : ℝ)) 1 t := by
  obtain ⟨c, hc, hcr, hcs, hc1⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    J.isOpen isClosed_Icc (hJ.ordConnected.out u.2 v.2)
  let b (t : ℝ) := c t * t + (1 - c t) * (u : ℝ)
  have hmem (t) : b t ∈ J := by
    by_cases ht : t ∈ J
    · have hct := hcr (Set.mem_range_self t)
      exact hJ ht u.2 hct.1 (sub_nonneg.mpr hct.2) (by ring)
    · have hz : c t = 0 := Function.notMem_support.mp (hcs ▸ ht)
      simp [b, hz, u.2]
  have hb : ContDiff ℝ ∞ b := (hc.mul contDiff_id).add ((contDiff_const.sub hc).mul contDiff_const)
  have heq : EqOn b id (Icc (u : ℝ) v) := fun t ht ↦ by simp [b, (hc1 t).mp ht]
  refine ⟨fun t ↦ ⟨b t, hmem t⟩, (ContMDiff.subtypeVal_comp_iff _ _).mp hb.contMDiff, heq, ?_⟩
  intro t ht
  have h₁ := (hb.differentiable (by simp) t).hasDerivAt
  have h₂ := (hasDerivAt_id t).hasDerivWithinAt.congr_of_mem heq ht
  have hud := uniqueDiffOn_Icc huv t ht
  exact (h₁.hasDerivWithinAt.derivWithin hud).symm.trans (h₂.derivWithin hud) ▸ h₁

end TopologicalSpace.Opens

open Set Filter
open scoped Topology Manifold ContDiff

/-- Finitely many `C^n` bumps, `n ≤ ∞`, summing to `1` on a compact set. -/
theorem Manifold.exists_finset_contMDiff_sum_eq_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
    [IsManifold I n M] [T2Space M] (hn : n ≤ ∞) {K : Set M} (hK : IsCompact K) (U : M → Set M)
    (hU : ∀ x ∈ K, U x ∈ 𝓝 x) :
    ∃ (s : Finset M) (ψ : M → M → ℝ), (∀ x ∈ s, ContMDiff I 𝓘(ℝ) n (ψ x) ∧
      HasCompactSupport (ψ x) ∧ tsupport (ψ x) ⊆ U x) ∧ ∀ y ∈ K, ∑ x ∈ s, ψ x y = 1 := by
  classical
  let : LinearOrder M := linearOrderOfSTO WellOrderingRel
  choose b hb using (fun x ↦ (em (x ∈ K)).elim
    (fun hx ↦ ((SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1 (hU x hx)).imp
      fun _ h _ ↦ h.2)
    fun hx ↦ ⟨Classical.arbitrary _, fun h ↦ absurd h hx⟩ :
      ∀ x, ∃ f : SmoothBumpFunction I x, x ∈ K → tsupport f ⊆ U x)
  obtain ⟨s, hsK, hs⟩ := hK.elim_nhds_subcover (fun x ↦ {y | b x y = 1})
    fun x _ ↦ (b x).eventuallyEq_one
  refine ⟨s, fun x y ↦ b x y * ∏ j ∈ s with j < x, (1 - b j y), fun x hx ↦
    ⟨((b x).contMDiff_of_le (n := n) hn).mul
      (contMDiff_finsetProd fun j _ ↦ contMDiff_const.sub
        ((b j).contMDiff_of_le (n := n) hn)),
    (b x).hasCompactSupport.mul_right, tsupport_mul_subset_left.trans (hb x (hsK x hx))⟩,
    fun y hy ↦ ?_⟩
  obtain ⟨x, hx, hxy : b x y = 1⟩ := mem_iUnion₂.1 (hs hy)
  rw [← sub_sub_cancel 1 (∑ x ∈ s, _), ← Finset.prod_one_sub_ordered,
    Finset.prod_eq_zero hx (sub_eq_zero.2 hxy.symm), sub_zero]
