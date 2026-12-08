/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.Algebra.Module.Equiv

/-!
# Invertibility of a lower-triangular continuous linear map

A continuous linear map `D : E × F →L[R] E × F'` whose base block is the identity,
`(D p).1 = p.1`, and whose vertical block `v ↦ (D (0, v)).2` is a continuous linear equivalence
`e` is invertible: it is `ContinuousLinearEquiv.skewProd (ContinuousLinearEquiv.refl R E) e C`
with `C = snd ∘ D ∘ inl` the cross block, and `skewProd` already carries the inverse. Only
`IsTopologicalAddGroup F'` enters, through `skewProd`: no norm, no completeness, no hypothesis on
`E` or `F` beyond the module structure. This is the derivative-level content of the inverse
function theorem for a bundle map over the identity of the base; the criterion is
AutoFormalizer's `Topology/Algebra/Module/Equiv/Triangular.lean:68`, whose `prodTriangular` is
`skewProd`.

## Main results

* `ContinuousLinearMap.isInvertible_of_fst_eq_fst` — the triangular invertibility criterion.
-/

@[expose] public section

namespace ContinuousLinearMap

variable {R : Type*} [Semiring R] {E F F' : Type*}
  [AddCommGroup E] [Module R E] [TopologicalSpace E]
  [AddCommGroup F] [Module R F] [TopologicalSpace F]
  [AddCommGroup F'] [Module R F'] [TopologicalSpace F'] [IsTopologicalAddGroup F']

/-- **The triangular invertibility criterion**: a continuous linear map on a product whose first
component is the first projection and whose vertical block is a continuous linear equivalence is
invertible; the inverse is `ContinuousLinearEquiv.skewProd` of the identity, the vertical block
and the cross block. -/
theorem isInvertible_of_fst_eq_fst {D : (E × F) →L[R] E × F'} (e : F ≃L[R] F')
    (h1 : ∀ p : E × F, (D p).1 = p.1) (h2 : ∀ v : F, (D (0, v)).2 = e v) : D.IsInvertible := by
  refine ⟨(ContinuousLinearEquiv.refl R E).skewProd e ((snd R E F').comp (D.comp (inl R E F))), ?_⟩
  refine ContinuousLinearMap.ext fun p ↦ ?_
  have hsplit : D p = D (p.1, 0) + D (0, p.2) := by
    rw [← map_add]
    congr 1
    ext <;> simp
  refine Prod.ext ?_ ?_
  · rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.skewProd_apply]
    exact (h1 p).symm
  · rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.skewProd_apply, hsplit, Prod.snd_add,
      h2]
    exact add_comm _ _

end ContinuousLinearMap
