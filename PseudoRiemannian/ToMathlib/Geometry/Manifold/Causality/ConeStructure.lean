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

Basic API for `Manifold.ConeStructure`: cone structures are ordered by inclusion of their cones,
with the empty cones at the bottom and conewise intersection as infimum; the cones and their
interiors are stable under positive scaling, time reversal is an order-preserving involution that
negates the cones and their interiors, `Narrower` is transitive and compatible with the order,
reversal and restriction, and the closed cones of a closed cone structure are salient.

## Main statements

* `ConeStructure.instSemilatticeInf`, `ConeStructure.instOrderBot`: `C ≤ C'` when every cone of
  `C` lies in the cone of `C'` at the same point; `⊥` has empty cones and no causal curves.
* `ConvexCone.smul_mem_interior`: the interior of a convex cone is stable under positive scaling.
* `ConeStructure.reverse_reverse`, `ConeStructure.mem_interior_reverse_cone`: reversal is an
  involution, and the open cones of `C.reverse` are the negated open cones of `C`.
* `ConeStructure.Narrower.trans`, `ConeStructure.Narrower.mono_left`,
  `ConeStructure.Narrower.mono_right`: Minguzzi's `C < C'` is transitive and absorbs `≤`.
* `ConeStructure.IsClosedConeBundle.salient_closure`: in a closed cone structure the closure of
  every cone is salient, so the sharpness in Minguzzi's notion of a proper cone structure is
  automatic.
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

/-! ### Order -/

/-- A cone structure is determined by its cones. -/
theorem cone_injective : Function.Injective (cone : ConeStructure I M → _) :=
  fun _ _ ↦ ConeStructure.ext

/-- `C ≤ C'` when the cone of `C` at every point lies in the cone of `C'` at that point. -/
instance instLE : LE (ConeStructure I M) where
  le C C' := ∀ x, C.cone x ≤ C'.cone x

/-- `C < C'` when `C ≤ C'` and not `C' ≤ C`. -/
instance instLT : LT (ConeStructure I M) where
  lt C C' := C ≤ C' ∧ ¬ C' ≤ C

/-- The conewise intersection of two cone structures. -/
noncomputable instance instMin : Min (ConeStructure I M) where
  min C C' := ⟨fun x ↦ C.cone x ⊓ C'.cone x, fun x ↦ (C.blunt x).anti inf_le_left⟩

/-- Cone structures are ordered by inclusion of their cones at every point; the infimum takes the
intersection of the cones. -/
noncomputable instance instSemilatticeInf : SemilatticeInf (ConeStructure I M) :=
  cone_injective.semilatticeInf _ Iff.rfl Iff.rfl fun _ _ ↦ rfl

/-- The cone structure with empty cones: it has no causal curves. -/
noncomputable instance instOrderBot : OrderBot (ConeStructure I M) where
  bot := ⟨fun _ ↦ ⊥, fun _ ↦ ConvexCone.notMem_bot⟩
  bot_le _ _ := bot_le

variable {C} {C' : ConeStructure I M}

theorem le_def : C ≤ C' ↔ ∀ x, C.cone x ≤ C'.cone x :=
  Iff.rfl

@[simp]
theorem inf_cone (x : M) : (C ⊓ C').cone x = C.cone x ⊓ C'.cone x :=
  rfl

@[simp]
theorem bot_cone (x : M) : (⊥ : ConeStructure I M).cone x = ⊥ :=
  rfl

variable (C)

/-! ### The cone bundle -/

@[simp]
theorem mem_totalSet {v : TangentBundle I M} : v ∈ C.totalSet ↔ v.2 ∈ C.cone v.1 :=
  Iff.rfl

@[simp]
theorem mem_interiorTotalSet {v : TangentBundle I M} :
    v ∈ C.interiorTotalSet ↔ v.2 ∈ interior (C.cone v.1 : Set (TangentSpace I v.1)) :=
  Iff.rfl

theorem interiorTotalSet_subset_totalSet : C.interiorTotalSet ⊆ C.totalSet :=
  fun _ hv ↦ C.mem_totalSet.2 (interior_subset (C.mem_interiorTotalSet.1 hv))

theorem totalSet_mono {C' : ConeStructure I M} (h : C ≤ C') : C.totalSet ⊆ C'.totalSet :=
  fun v hv ↦ C'.mem_totalSet.2 (h v.1 (C.mem_totalSet.1 hv))

theorem interiorTotalSet_mono {C' : ConeStructure I M} (h : C ≤ C') :
    C.interiorTotalSet ⊆ C'.interiorTotalSet :=
  fun v hv ↦ C'.mem_interiorTotalSet.2
    (interior_mono (SetLike.coe_subset_coe.2 (h v.1)) (C.mem_interiorTotalSet.1 hv))

@[simp]
theorem totalSet_bot : (⊥ : ConeStructure I M).totalSet = ∅ :=
  eq_empty_of_forall_notMem fun _ h ↦
    ConvexCone.notMem_bot ((⊥ : ConeStructure I M).mem_totalSet.1 h)

@[simp]
theorem interiorTotalSet_bot : (⊥ : ConeStructure I M).interiorTotalSet = ∅ :=
  eq_empty_of_forall_notMem fun _ h ↦
    ConvexCone.notMem_bot (interior_subset ((⊥ : ConeStructure I M).mem_interiorTotalSet.1 h))

/-! ### Reversal -/

/-- A vector lies in a cone of the reversed structure iff its negative lies in the cone. -/
@[simp]
theorem mem_reverse_cone {x : M} {v : TangentSpace I x} : v ∈ C.reverse.cone x ↔ -v ∈ C.cone x :=
  Iff.rfl

/-- Time reversal is an involution. -/
@[simp]
theorem reverse_reverse : C.reverse.reverse = C := by
  ext x v
  simp

theorem reverse_involutive : Function.Involutive (reverse : ConeStructure I M → _) :=
  reverse_reverse

theorem reverse_injective : Function.Injective (reverse : ConeStructure I M → _) :=
  reverse_involutive.injective

@[simp]
theorem reverse_inj {C' : ConeStructure I M} : C.reverse = C'.reverse ↔ C = C' :=
  reverse_injective.eq_iff

/-- Reversal preserves the order. -/
@[simp]
theorem reverse_le_reverse {C' : ConeStructure I M} : C.reverse ≤ C'.reverse ↔ C ≤ C' := by
  refine ⟨fun h x v hv ↦ ?_, fun h x _ hv ↦ h x hv⟩
  have hv' := h x ((by rwa [mem_reverse_cone, neg_neg]) : -v ∈ C.reverse.cone x)
  rwa [mem_reverse_cone, neg_neg] at hv'

/-- Time reversal as negation: `-C` has the cones `-C x`. -/
noncomputable instance instInvolutiveNeg : InvolutiveNeg (ConeStructure I M) where
  neg := reverse
  neg_neg := reverse_reverse

/-- The simp normal form of `-C` is `C.reverse`. -/
@[simp]
theorem neg_eq_reverse : -C = C.reverse :=
  rfl

@[simp]
theorem reverse_bot : (⊥ : ConeStructure I M).reverse = ⊥ := by
  ext x v
  simp

@[simp]
theorem reverse_inf {C' : ConeStructure I M} : (C ⊓ C').reverse = C.reverse ⊓ C'.reverse := by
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

/-! ### Strictly wider cones -/

section Narrower

variable {C} {C' C'' : ConeStructure I M}

theorem narrower_iff : C.Narrower C' ↔
    ∀ x, (C.cone x : Set (TangentSpace I x)) ⊆ interior (C'.cone x : Set (TangentSpace I x)) :=
  Iff.rfl

/-- Strictly wider cones are wider. -/
theorem Narrower.le (h : C.Narrower C') : C ≤ C' :=
  fun x _ hv ↦ interior_subset (h x hv)

theorem Narrower.mono_left {C₀ : ConeStructure I M} (h : C₀ ≤ C) (hC : C.Narrower C') :
    C₀.Narrower C' :=
  fun x _ hv ↦ hC x (h x hv)

theorem Narrower.mono_right (hC : C.Narrower C') (h : C' ≤ C'') : C.Narrower C'' :=
  fun x _ hv ↦ interior_mono (SetLike.coe_subset_coe.2 (h x)) (hC x hv)

theorem Narrower.trans (h : C.Narrower C') (h' : C'.Narrower C'') : C.Narrower C'' :=
  h.mono_right h'.le

theorem bot_narrower : (⊥ : ConeStructure I M).Narrower C :=
  fun _ _ hv ↦ (ConvexCone.notMem_bot hv).elim

/-- `Narrower` is invariant under time reversal. -/
@[simp]
theorem narrower_reverse_iff : C.reverse.Narrower C'.reverse ↔ C.Narrower C' := by
  refine ⟨fun h x v hv ↦ ?_, fun h x v hv ↦ ?_⟩
  · have hv' := h x ((by rwa [SetLike.mem_coe, mem_reverse_cone, neg_neg]) :
      -v ∈ (C.reverse.cone x : Set (TangentSpace I x)))
    rwa [mem_interior_reverse_cone, neg_neg] at hv'
  · have hv' : -v ∈ (C.cone x : Set (TangentSpace I x)) := hv
    exact C'.mem_interior_reverse_cone.2 (h x hv')

theorem Narrower.reverse (h : C.Narrower C') : C.reverse.Narrower C'.reverse :=
  narrower_reverse_iff.2 h

end Narrower

/-! ### Restriction to open subsets -/

/-- The cones of the restriction to an open subset are the cones of the structure. -/
@[simp]
theorem restrict_cone (U : TopologicalSpace.Opens M) (x : U) :
    (C.restrict U).cone x = C.cone x :=
  rfl

theorem restrict_mono {C' : ConeStructure I M} (h : C ≤ C') (U : TopologicalSpace.Opens M) :
    C.restrict U ≤ C'.restrict U :=
  fun x ↦ h x

@[simp]
theorem reverse_restrict (U : TopologicalSpace.Opens M) :
    (C.restrict U).reverse = C.reverse.restrict U :=
  rfl

@[simp]
theorem restrict_bot (U : TopologicalSpace.Opens M) :
    (⊥ : ConeStructure I M).restrict U = ⊥ :=
  rfl

theorem Narrower.restrict {C' : ConeStructure I M} (h : C.Narrower C')
    (U : TopologicalSpace.Opens M) : (C.restrict U).Narrower (C'.restrict U) :=
  fun x ↦ h x

/-- In a closed cone structure the closure of every cone is salient: closedness puts it inside the
cone together with `0`, and a blunt convex cone is salient. -/
theorem IsClosedConeBundle.salient_closure [IsManifold I 1 M] (hC : C.IsClosedConeBundle)
    (x : M) :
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

@[simp]
theorem const_cone (hK : K.Blunt) (x : F) : (const K hK).cone x = K :=
  rfl

theorem const_mono {K' : ConvexCone ℝ F} (hK : K.Blunt) (hK' : K'.Blunt) (h : K ≤ K') :
    const K hK ≤ const K' hK' :=
  fun _ ↦ h

@[simp]
theorem const_le_const_iff {K' : ConvexCone ℝ F} (hK : K.Blunt) (hK' : K'.Blunt) :
    const K hK ≤ const K' hK' ↔ K ≤ K' :=
  ⟨fun h ↦ h 0, const_mono hK hK'⟩

@[simp]
theorem const_bot : const (⊥ : ConvexCone ℝ F) ConvexCone.notMem_bot = ⊥ :=
  rfl

theorem const_narrower_const_iff {K' : ConvexCone ℝ F} (hK : K.Blunt) (hK' : K'.Blunt) :
    (const K hK).Narrower (const K' hK') ↔ (K : Set F) ⊆ interior (K' : Set F) :=
  ⟨fun h ↦ h 0, fun h _ ↦ h⟩

/-- A constant cone structure is continuous when the cone with `0` is closed and has nonempty
interior. -/
theorem const_isContinuous (hK : K.Blunt) (hcl : IsClosed (insert 0 (K : Set F)))
    (hint : (interior (K : Set F)).Nonempty) : (const K hK).IsContinuous where
  isClosedConeBundle := by
    have h : (const K hK).totalSet ∪ {v : TangentBundle 𝓘(ℝ, F) F | v.2 = 0} =
        tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F) ⁻¹' (univ ×ˢ insert 0 (K : Set F)) := by
      ext v
      exact ⟨fun h ↦ ⟨trivial, h.symm⟩, fun h ↦ h.2.symm⟩
    rw [IsClosedConeBundle, h]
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
