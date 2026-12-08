/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Copyright (c) 2023 Floris van Doorn, Heather Macbeth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Floris van Doorn, Heather Macbeth
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import PseudoRiemannian.ToMathlib.Topology.VectorBundle.Constructions

/-!
# Regularity and differentiation of sections of a pullback bundle

A section of the native pullback `f *ᵖ V` is regular precisely when its lift into `V` is
regular, provided the base map is regular at the point. This gives composition of sections
and the chain rule for their preferred coordinate readouts. The base map need only be
continuous globally; differentiability hypotheses are local.

The `contMDiffAt_section_pullback_iff` and `ContMDiffSection.pullback` declarations are extracted
from `Noether/FromMathlib/Geometry/Manifold/VectorBundle/Pullback.lean` at
`noether@ab084e0d12e8c6be0377295f61d60416e26bc43a`, retaining their names. Pin adaptations:
public modules, local prerequisite imports and explicit exposure of the section constructor.
The within-set and differentiability variants and coordinate chain rule extend this API.

`ContMDiffVectorBundle.pullback_of_contMDiff` generalizes the instance proof in Mathlib
`d13f23b7`, `Mathlib/Geometry/Manifold/VectorBundle/Pullback.lean`: the base map may belong to
any continuous map class, with regularity supplied explicitly instead of its bundled degree.
It uses the existing pullback topology and atlas without constructing another map.
-/

public section

open Bundle
open scoped Manifold ContDiff

section PullbackRegularity

variable {𝕜 B B' : Type*} {F : Type*} {V : B → Type*} {n : ℕ∞ω}
  [NontriviallyNormedField 𝕜] [∀ x, AddCommMonoid (V x)] [∀ x, Module 𝕜 (V x)]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B]
  [ChartedSpace HB B] {EB' : Type*} [NormedAddCommGroup EB'] [NormedSpace 𝕜 EB']
  {HB' : Type*} [TopologicalSpace HB'] {IB' : ModelWithCorners 𝕜 EB' HB'}
  [TopologicalSpace B'] [ChartedSpace HB' B'] [FiberBundle F V]
  [VectorBundle 𝕜 F V] [ContMDiffVectorBundle n F V IB]
  {K : Type*} [FunLike K B' B] [ContinuousMapClass K B' B] {f : K}

/-- **Pullback regularity depends on the map's actual regularity**, independently of the
regularity degree carried by its bundled type. -/
theorem ContMDiffVectorBundle.pullback_of_contMDiff (hf : ContMDiff IB' IB n f) :
    ContMDiffVectorBundle n F ((f : B' → B) *ᵖ V) IB' where
  contMDiffOn_coordChangeL := by
    rintro _ _ ⟨e, he, rfl⟩ ⟨e', he', rfl⟩
    refine ((contMDiffOn_coordChangeL e e').comp hf.contMDiffOn fun b hb ↦ hb).congr ?_
    rintro b (hb : f b ∈ e.baseSet ∩ e'.baseSet)
    ext v
    change ((e.pullback f).coordChangeL 𝕜 (e'.pullback f) b) v =
      (e.coordChangeL 𝕜 e' (f b)) v
    rw [e.coordChangeL_apply e' hb, (e.pullback f).coordChangeL_apply' _]
    exacts [rfl, hb]

end PullbackRegularity

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M' → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ y : M', TopologicalSpace (V y)] [∀ y : M', Nonempty (V y)] [FiberBundle F V]
  {K : Type*} [FunLike K M M'] [ContinuousMapClass K M M']
  {n : ℕ∞ω} {f : K} {s : Set M} {x : M}

/-- A pullback section is regular within a set iff its lift into the original bundle is. -/
theorem contMDiffWithinAt_section_pullback_iff
    {σ : Π y : M, ((f : M → M') *ᵖ V) y} (hf : ContMDiffWithinAt I I' n f s x) :
    ContMDiffWithinAt I (I.prod 𝓘(𝕜, F)) n
      (fun y ↦ TotalSpace.mk' F y (σ y)) s x ↔
    ContMDiffWithinAt I (I'.prod 𝓘(𝕜, F)) n
      (fun y ↦ (⟨f y, σ y⟩ : TotalSpace F V)) s x := by
  rw [Bundle.contMDiffWithinAt_section, Bundle.contMDiffWithinAt_totalSpace]
  exact ⟨fun h ↦ ⟨hf, h⟩, fun h ↦ h.2⟩

/-- A pullback section is regular at a point iff its lift into the original bundle is. -/
theorem contMDiffAt_section_pullback_iff
    {σ : Π y : M, ((f : M → M') *ᵖ V) y} (hf : ContMDiffAt I I' n f x) :
    ContMDiffAt I (I.prod 𝓘(𝕜, F)) n (fun y ↦ TotalSpace.mk' F y (σ y)) x ↔
      ContMDiffAt I (I'.prod 𝓘(𝕜, F)) n
        (fun y ↦ (⟨f y, σ y⟩ : TotalSpace F V)) x := by
  rw [Bundle.contMDiffAt_section, Bundle.contMDiffAt_totalSpace]
  exact ⟨fun h ↦ ⟨hf, h⟩, fun h ↦ h.2⟩

/-- Differentiability within a set can be read in the original bundle, including boundary points. -/
theorem mdifferentiableWithinAt_section_pullback_iff
    {σ : Π y : M, ((f : M → M') *ᵖ V) y} (hf : MDifferentiableWithinAt I I' f s x) :
    MDifferentiableWithinAt I (I.prod 𝓘(𝕜, F))
      (fun y ↦ TotalSpace.mk' F y (σ y)) s x ↔
    MDifferentiableWithinAt I (I'.prod 𝓘(𝕜, F))
      (fun y ↦ (⟨f y, σ y⟩ : TotalSpace F V)) s x := by
  rw [mdifferentiableWithinAt_section, mdifferentiableWithinAt_totalSpace]
  exact ⟨fun h ↦ ⟨hf, h⟩, fun h ↦ h.2⟩

/-- Differentiability of a pullback section equals differentiability of its lift. -/
theorem mdifferentiableAt_section_pullback_iff
    {σ : Π y : M, ((f : M → M') *ᵖ V) y} (hf : MDifferentiableAt I I' f x) :
    MDifferentiableAt I (I.prod 𝓘(𝕜, F)) (fun y ↦ TotalSpace.mk' F y (σ y)) x ↔
      MDifferentiableAt I (I'.prod 𝓘(𝕜, F))
        (fun y ↦ (⟨f y, σ y⟩ : TotalSpace F V)) x := by
  rw [mdifferentiableAt_section, mdifferentiableAt_totalSpace]
  exact ⟨fun h ↦ ⟨hf, h⟩, fun h ↦ h.2⟩

/-- Composition with the base map gives a regular section of the native pullback bundle. -/
theorem ContMDiffAt.pullback_section {σ : Π y : M', V y}
    (hσ : ContMDiffAt I' (I'.prod 𝓘(𝕜, F)) n
      (fun y ↦ TotalSpace.mk' F y (σ y)) (f x)) (hf : ContMDiffAt I I' n f x) :
    ContMDiffAt I (I.prod 𝓘(𝕜, F)) n
      (fun y ↦ (⟨y, σ (f y)⟩ : TotalSpace F ((f : M → M') *ᵖ V))) x :=
  (contMDiffAt_section_pullback_iff hf).mpr (hσ.comp x hf)

/-- Composition with the base map gives a differentiable section of its pullback bundle. -/
theorem MDifferentiableAt.pullback_section {σ : Π y : M', V y}
    (hσ : MDifferentiableAt I' (I'.prod 𝓘(𝕜, F))
      (fun y ↦ TotalSpace.mk' F y (σ y)) (f x)) (hf : MDifferentiableAt I I' f x) :
    MDifferentiableAt I (I.prod 𝓘(𝕜, F))
      (fun y ↦ (⟨y, σ (f y)⟩ : TotalSpace F ((f : M → M') *ᵖ V))) x :=
  (mdifferentiableAt_section_pullback_iff hf).mpr (hσ.comp x hf)

namespace ContMDiffSection

/-- A regular section composed with the base map, as a section of its native pullback bundle. -/
@[expose] noncomputable def pullback {p : ℕ∞ω} (hnp : n ≤ p)
    (f : C^p⟮I, M; I', M'⟯) (σ : Cₛ^n⟮I'; F, V⟯) :
    Cₛ^n⟮I; F, (f : M → M') *ᵖ V⟯ where
  toFun x := σ (f x)
  contMDiff_toFun x := (σ.contMDiff (f x)).pullback_section ((f.contMDiff x).of_le hnp)

@[simp] theorem pullback_apply {p : ℕ∞ω} (hnp : n ≤ p) (f : C^p⟮I, M; I', M'⟯)
    (σ : Cₛ^n⟮I'; F, V⟯) (x : M) : pullback hnp f σ x = σ (f x) := rfl

end ContMDiffSection

/-- **The pullback chain rule in preferred bundle coordinates.** The coordinate derivative
is composed with the actual manifold derivative of the base map. -/
theorem mvfderiv_pullback_section_trivializationAt {σ : Π y : M', V y}
    (hσ : MDifferentiableAt I' (I'.prod 𝓘(𝕜, F))
      (fun y ↦ TotalSpace.mk' F y (σ y)) (f x)) (hf : MDifferentiableAt I I' f x) :
    mvfderiv I (fun y ↦ (trivializationAt F ((f : M → M') *ᵖ V) x
      ⟨y, σ (f y)⟩).2) x =
    (mvfderiv I' (fun y ↦ (trivializationAt F V (f x) ⟨y, σ y⟩).2) (f x)).comp
      (mfderiv I I' f x) :=
  mvfderiv_comp x ((mdifferentiableAt_section I' σ).mp hσ) hf
