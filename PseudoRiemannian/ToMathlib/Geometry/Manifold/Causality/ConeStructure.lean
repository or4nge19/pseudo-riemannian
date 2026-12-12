/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Convex.Cone.Closure
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.Defs

/-!
# Cone structures

Basic API for `Manifold.ConeStructure`: the cones and their interiors are stable under positive
scaling, time reversal is an involution that negates the cones and their interiors, and the closed
cones of a closed cone structure are salient.

## Main statements

* `ConvexCone.smul_mem_interior`: the interior of a convex cone is stable under positive scaling.
* `ConeStructure.reverse_reverse`, `ConeStructure.mem_interior_reverse_cone`: reversal is an
  involution, and the open cones of `C.reverse` are the negated open cones of `C`.
* `ConeStructure.IsClosed.salient_closure`: in a closed cone structure the closure of every cone is
  salient, so the sharpness in Minguzzi's notion of a proper cone structure is automatic.
* `ConeStructure.const_isContinuous`: a constant cone structure whose closed cone is `K ∪ {0}`, with
  nonempty interior, is continuous.

## References

* E. Minguzzi, *Causality theory for closed cone structures with applications*, Rev. Math. Phys.
  31 (2019).
-/

@[expose] public section

open Set
open scoped Topology Manifold Pointwise

/-- The interior of a convex cone is stable under positive scaling. -/
theorem ConvexCone.smul_mem_interior {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [ContinuousConstSMul ℝ F] (K : ConvexCone ℝ F) {c : ℝ} (hc : 0 < c) {v : F}
    (hv : v ∈ interior (K : Set F)) : c • v ∈ interior (K : Set F) := by
  obtain ⟨U, hUK, hU, hvU⟩ := mem_interior.1 hv
  refine mem_interior.2 ⟨c • U, ?_, hU.smul₀ hc.ne', smul_mem_smul_set hvU⟩
  rintro _ ⟨u, hu, rfl⟩
  exact K.smul_mem hc (hUK hu)

namespace Manifold.ConeStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] (C : ConeStructure I M)

/-- A vector lies in a cone of the reversed structure iff its negative lies in the cone. -/
@[simp]
theorem mem_reverse_cone {x : M} {v : TangentSpace I x} : v ∈ C.reverse.cone x ↔ -v ∈ C.cone x :=
  Iff.rfl

/-- Time reversal is an involution. -/
@[simp]
theorem reverse_reverse : C.reverse.reverse = C := by
  ext x v
  simp

/-- The open cones of the reversed structure are the negated open cones. -/
theorem mem_interior_reverse_cone {x : M} {v : TangentSpace I x} :
    v ∈ interior (C.reverse.cone x : Set (TangentSpace I x)) ↔
      -v ∈ interior (C.cone x : Set (TangentSpace I x)) := by
  have h : (C.reverse.cone x : Set (TangentSpace I x)) =
      Homeomorph.neg (TangentSpace I x) ⁻¹' (C.cone x : Set (TangentSpace I x)) := rfl
  rw [h, ← Homeomorph.preimage_interior]
  rfl

/-- The open cones are stable under positive scaling. -/
theorem smul_mem_interior_cone {x : M} {c : ℝ} (hc : 0 < c) {v : TangentSpace I x}
    (hv : v ∈ interior (C.cone x : Set (TangentSpace I x))) :
    c • v ∈ interior (C.cone x : Set (TangentSpace I x)) :=
  (C.cone x).smul_mem_interior hc hv

/-- Strictly wider cones are wider. -/
theorem Narrower.le {C' : ConeStructure I M} (h : C.Narrower C') (x : M) : C.cone x ≤ C'.cone x :=
  fun _ hv ↦ interior_subset (h x hv)

/-- The cones of the restriction to an open subset are the cones of the structure. -/
@[simp]
theorem restrict_cone (U : TopologicalSpace.Opens M) (x : U) :
    (C.restrict U).cone x = C.cone x :=
  rfl

/-- In a closed cone structure the closure of every cone is salient: closedness puts it inside the
cone together with `0`, and a blunt convex cone is salient. -/
theorem IsClosed.salient_closure [IsManifold I 1 M] (hC : C.IsClosed) (x : M) :
    (C.cone x).closure.Salient := by
  have hcl : closure (C.cone x : Set (TangentSpace I x)) ⊆ insert 0 (C.cone x) := by
    refine closure_minimal (fun v hv ↦ Or.inr hv) ?_
    have hpre := hC.preimage (FiberBundle.continuous_totalSpaceMk E (TangentSpace I) x)
    convert hpre using 1
    ext v
    simp [totalSet, or_comm]
  intro v hv hv0 hnv
  rw [ConvexCone.mem_closure] at hv hnv
  rcases hcl hv with h | h
  · exact hv0 h
  rcases hcl hnv with h' | h'
  · exact hv0 (neg_eq_zero.1 h')
  exact (C.blunt x).salient v h hv0 h'

section Const

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : ConvexCone ℝ F}

/-- A constant cone structure is continuous when the cone with `0` is closed and has nonempty
interior. -/
theorem const_isContinuous (hK : K.Blunt) (hcl : _root_.IsClosed (insert 0 (K : Set F)))
    (hint : (interior (K : Set F)).Nonempty) : (const K hK).IsContinuous where
  isClosed := by
    have h : (const K hK).totalSet ∪ {v : TangentBundle 𝓘(ℝ, F) F | v.2 = 0} =
        tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F) ⁻¹' (univ ×ˢ insert 0 (K : Set F)) := by
      ext v
      exact ⟨fun h ↦ ⟨trivial, h.symm⟩, fun h ↦ h.2.symm⟩
    rw [ConeStructure.IsClosed, h]
    exact (isClosed_univ.prod hcl).preimage (tangentBundleModelSpaceHomeomorph _).continuous
  nonempty_interior _ := hint
  isOpen_interiorTotalSet := by
    have h : (const K hK).interiorTotalSet =
        tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F) ⁻¹' (univ ×ˢ interior (K : Set F)) := by
      ext v
      exact ⟨fun h ↦ ⟨trivial, h⟩, fun h ↦ h.2⟩
    rw [h]
    exact (isOpen_univ.prod isOpen_interior).preimage
      (tangentBundleModelSpaceHomeomorph _).continuous

end Const

end Manifold.ConeStructure
