/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Topology.VectorBundle.Constructions
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Regularity lowering and trivial-bundle sections

Generic constructions on Mathlib's `ContMDiffSection` that the jet surface uses:

* regularity lowering on smooth sections,
* bundling `ContMDiff` maps as sections of trivial bundles.

`Mathlib.Geometry.Manifold.VectorBundle.SmoothSection` was deprecated on 2026-05-12 in favour of
`ContMDiffSection`.
-/

@[expose] public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

/-- A `C^n` map `f : M → F`, as a `C^n` section of the trivial bundle `M × F`. -/
noncomputable def trivialContMDiffSection
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {n : ℕ∞ω} (f : M → F) (hf : ContMDiff I 𝓘(𝕜, F) n f) :
    ContMDiffSection I F n (Bundle.Trivial M F) := by
  exact ⟨f, by
    intro x
    rw [(trivializationAt F (Bundle.Trivial M F) x).contMDiffAt_section_iff
      (IB := I) (n := n) (s := fun y ↦ (f y : Bundle.Trivial M F y))
      (x₀ := x) (mem_baseSet_trivializationAt F (Bundle.Trivial M F) x)]
    simpa using hf x⟩

@[simp] theorem trivialContMDiffSection_apply
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {n : ℕ∞ω} (f : M → F) (hf : ContMDiff I 𝓘(𝕜, F) n f) (x : M) :
    trivialContMDiffSection f hf x = f x :=
  rfl

/-- A smooth section of a trivial bundle is just a `ContMDiff` map to the fiber. -/
theorem ContMDiffSection.contMDiff_trivial
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {n : ℕ∞ω}
    (σ : ContMDiffSection I F n (Bundle.Trivial M F)) :
    ContMDiff I 𝓘(𝕜, F) n (fun x => (σ x : F)) := by
  intro x
  simpa using ((trivializationAt F (Bundle.Trivial M F) x).contMDiffAt_section_iff
    (IB := I) (n := n) (s := fun y ↦ (σ y : Bundle.Trivial M F y))
    (x₀ := x) (mem_baseSet_trivializationAt F (Bundle.Trivial M F) x)).mp (σ.contMDiff x)

/--
Precompose a smooth section of a trivial bundle by a smooth map on the base.
-/
noncomputable def trivialContMDiffSectionPrecomp
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners 𝕜 E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {n : ℕ∞ω} (f : M → M') (hf : ContMDiff I I' n f)
    (σ : ContMDiffSection I' F n (Bundle.Trivial M' F)) :
    ContMDiffSection I F n (Bundle.Trivial M F) :=
  trivialContMDiffSection
    (fun x : M => σ (f x))
    ((ContMDiffSection.contMDiff_trivial
      (𝕜 := 𝕜) (E := E') (H := H') (I := I') (M := M') (F := F) σ).comp hf)

@[simp] theorem trivialContMDiffSectionPrecomp_apply
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners 𝕜 E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {n : ℕ∞ω} (f : M → M') (hf : ContMDiff I I' n f)
    (σ : ContMDiffSection I' F n (Bundle.Trivial M' F)) (x : M) :
    trivialContMDiffSectionPrecomp
        (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
        (E' := E') (H' := H') (I' := I') (M' := M') f hf σ x =
      σ (f x) :=
  rfl

/--
Precomposition by a smooth map on the base, as a linear map on smooth sections of trivial bundles.
-/
noncomputable def trivialContMDiffSectionPrecompLinearMap
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners 𝕜 E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {n : ℕ∞ω} (f : M → M') (hf : ContMDiff I I' n f) :
    ContMDiffSection I' F n (Bundle.Trivial M' F) →ₗ[𝕜]
      ContMDiffSection I F n (Bundle.Trivial M F) where
  toFun := trivialContMDiffSectionPrecomp
    (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
    (E' := E') (H' := H') (I' := I') (M' := M') f hf
  map_add' := by
    intro σ τ
    ext x
    simp [trivialContMDiffSectionPrecomp]
  map_smul' := by
    intro c σ
    ext x
    simp [trivialContMDiffSectionPrecomp]

@[simp] theorem trivialContMDiffSectionPrecompLinearMap_apply
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners 𝕜 E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {n : ℕ∞ω} (f : M → M') (hf : ContMDiff I I' n f)
    (σ : ContMDiffSection I' F n (Bundle.Trivial M' F)) (x : M) :
    trivialContMDiffSectionPrecompLinearMap
        (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
        (E' := E') (H' := H') (I' := I') (M' := M') f hf σ x =
      σ (f x) :=
  rfl

/--
Postcompose a smooth section of a trivial bundle by a continuous linear map between the fibers.
-/
noncomputable def trivialContMDiffSectionPostcomp
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {n : ℕ∞ω} (L : F →L[𝕜] G)
    (σ : ContMDiffSection I F n (Bundle.Trivial M F)) :
    ContMDiffSection I G n (Bundle.Trivial M G) :=
  trivialContMDiffSection
    (fun x : M => L (σ x))
    (L.contMDiff.comp
      (ContMDiffSection.contMDiff_trivial
        (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) (F := F) σ))

@[simp] theorem trivialContMDiffSectionPostcomp_apply
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {n : ℕ∞ω} (L : F →L[𝕜] G)
    (σ : ContMDiffSection I F n (Bundle.Trivial M F)) (x : M) :
    trivialContMDiffSectionPostcomp
        (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) (L := L) σ x =
      L (σ x) :=
  rfl

/--
Postcomposition by a continuous linear map, as a linear map on smooth sections of trivial bundles.
-/
noncomputable def trivialContMDiffSectionPostcompLinearMap
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {n : ℕ∞ω} (L : F →L[𝕜] G) :
    ContMDiffSection I F n (Bundle.Trivial M F) →ₗ[𝕜]
      ContMDiffSection I G n (Bundle.Trivial M G) where
  toFun := trivialContMDiffSectionPostcomp
    (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) L
  map_add' := by
    intro σ τ
    ext x
    simp [trivialContMDiffSectionPostcomp]
  map_smul' := by
    intro c σ
    ext x
    simp [trivialContMDiffSectionPostcomp]

@[simp] theorem trivialContMDiffSectionPostcompLinearMap_apply
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {n : ℕ∞ω} (L : F →L[𝕜] G)
    (σ : ContMDiffSection I F n (Bundle.Trivial M F)) (x : M) :
    trivialContMDiffSectionPostcompLinearMap
        (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M) (L := L) σ x =
      L (σ x) :=
  rfl

