/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Topology.VectorBundle.ContinuousAlternatingMap
public import PseudoRiemannian.ToMathlib.Analysis.Normed.Module.Alternating.DomCoprod
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.HomSection
public import PseudoRiemannian.ToMathlib.Topology.VectorBundle.Bilinear

/-!
# Exterior products and values in bundles of alternating maps

Let `E₀, E₁, E₂, E₃` be vector bundles over `X`. A pairing `E₁ ×_X E₂ → E₃` gives, at each point,
the exterior product `Alt^a(E₀; E₁) × Alt^c(E₀; E₂) → Alt^(a+c)(E₀; E₃)` of Bourbaki, *Variétés*
7.8.2, and a morphism `E₁ → E₂` acts on `Alt^ι(E₀; ·)` by post-composition (7.8.1). This file
proves that both are smooth: read in the trivializations at a point, the exterior product is the
continuous trilinear `ContinuousAlternatingMap.wedgeCLM` of the coordinates, and the action on
values is `ContinuousLinearMap.compContinuousAlternatingMapCLM` of the coordinates.

## Main definitions

* `ContMDiffSection.compContinuousAlternatingMapCLM`: a `C^n` morphism `E₁ → E₂`, acting on
  `Alt^ι(E₀; E₁)` by post-composition, as a `C^n` section of `Hom(Alt^ι(E₀; E₁), Alt^ι(E₀; E₂))`.

## Main statements

* `ContinuousAlternatingMap.inCoordinates_wedge`: the exterior product in coordinates.
* `ContMDiffWithinAt.wedge_bundle`, `ContMDiffAt.wedge_bundle`: the exterior product of `C^n`
  families of alternating maps through a `C^n` family of pairings, along any `C^n` map to the
  base, is `C^n`.
* `ContMDiffWithinAt.wedgeCLM_apply`, `ContMDiffAt.wedgeCLM_apply`: the same on normed spaces.
* `ContinuousLinearMap.inCoordinates_compContinuousAlternatingMapCLM`: the action on values in
  coordinates.
* `ContMDiffSection.compContinuousAlternatingMapCLM_clmId`,
  `ContMDiffSection.compContinuousAlternatingMapCLM_clmComp`: the action on values is functorial.

## Implementation notes

The continuous trilinear map `wedgeCLM` takes values in a two-level operator space of alternating
maps. Instance search at Lean's default `maxSynthPendingDepth` does not find its norm, so
`ContMDiffWithinAt.wedgeCLM_apply` names it. Nothing here assumes a characteristic, a finite rank
or completeness, and the bundles need not be `C^n`: smoothness is read in the trivializations at
one point, which only the proofs use.

## References

* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 7.8.1–7.8.2.
-/

@[expose] public section

section WedgeBundle

open Bundle ContinuousAlternatingMap
open scoped Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} {X : Type*} [TopologicalSpace X] [ChartedSpace HB X]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners 𝕜 EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {n : ℕ∞ω} {a c : ℕ}
  {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace 𝕜 F₀]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  {F₃ : Type*} [NormedAddCommGroup F₃] [NormedSpace 𝕜 F₃]

/-- **The exterior product of `C^n` maps into alternating maps through a `C^n` pairing is `C^n`**,
on normed spaces. The norm of the two-level operator space is named. -/
theorem ContMDiffWithinAt.wedgeCLM_apply {f : M → F₁ →L[𝕜] F₂ →L[𝕜] F₃}
    {g : M → F₀ [⋀^Fin a]→L[𝕜] F₁} {h : M → F₀ [⋀^Fin c]→L[𝕜] F₂} {s : Set M} {m₀ : M}
    (hf : ContMDiffWithinAt IM 𝓘(𝕜, F₁ →L[𝕜] F₂ →L[𝕜] F₃) n f s m₀)
    (hg : ContMDiffWithinAt IM 𝓘(𝕜, F₀ [⋀^Fin a]→L[𝕜] F₁) n g s m₀)
    (hh : ContMDiffWithinAt IM 𝓘(𝕜, F₀ [⋀^Fin c]→L[𝕜] F₂) n h s m₀) :
    ContMDiffWithinAt IM 𝓘(𝕜, F₀ [⋀^Fin (a + c)]→L[𝕜] F₃) n
      (fun m => wedgeCLM F₀ a c (f m) (g m) (h m)) s m₀ :=
  letI : NormedAddCommGroup
      (F₀ [⋀^Fin a]→L[𝕜] F₁ →L[𝕜] F₀ [⋀^Fin c]→L[𝕜] F₂ →L[𝕜] F₀ [⋀^Fin (a + c)]→L[𝕜] F₃) :=
    ContinuousLinearMap.toNormedAddCommGroup (𝕜 := 𝕜) (𝕜₂ := 𝕜) (σ₁₂ := RingHom.id 𝕜)
      (E := F₀ [⋀^Fin a]→L[𝕜] F₁)
      (F := F₀ [⋀^Fin c]→L[𝕜] F₂ →L[𝕜] F₀ [⋀^Fin (a + c)]→L[𝕜] F₃)
  letI : NormedSpace 𝕜
      (F₀ [⋀^Fin a]→L[𝕜] F₁ →L[𝕜] F₀ [⋀^Fin c]→L[𝕜] F₂ →L[𝕜] F₀ [⋀^Fin (a + c)]→L[𝕜] F₃) :=
    ContinuousLinearMap.toNormedSpace (𝕜 := 𝕜) (𝕜₂ := 𝕜) (σ₁₂ := RingHom.id 𝕜) (𝕜' := 𝕜)
      (E := F₀ [⋀^Fin a]→L[𝕜] F₁)
      (F := F₀ [⋀^Fin c]→L[𝕜] F₂ →L[𝕜] F₀ [⋀^Fin (a + c)]→L[𝕜] F₃)
  (((contMDiffWithinAt_const
    (c := wedgeCLM (𝕜 := 𝕜) (F := F₁) (G := F₂) (W := F₃) F₀ a c)).clm_apply hf).clm_apply
      hg).clm_apply hh

/-- The exterior product of `C^n` maps into alternating maps through a `C^n` pairing is `C^n`. -/
theorem ContMDiffAt.wedgeCLM_apply {f : M → F₁ →L[𝕜] F₂ →L[𝕜] F₃}
    {g : M → F₀ [⋀^Fin a]→L[𝕜] F₁} {h : M → F₀ [⋀^Fin c]→L[𝕜] F₂} {m₀ : M}
    (hf : ContMDiffAt IM 𝓘(𝕜, F₁ →L[𝕜] F₂ →L[𝕜] F₃) n f m₀)
    (hg : ContMDiffAt IM 𝓘(𝕜, F₀ [⋀^Fin a]→L[𝕜] F₁) n g m₀)
    (hh : ContMDiffAt IM 𝓘(𝕜, F₀ [⋀^Fin c]→L[𝕜] F₂) n h m₀) :
    ContMDiffAt IM 𝓘(𝕜, F₀ [⋀^Fin (a + c)]→L[𝕜] F₃) n
      (fun m => wedgeCLM F₀ a c (f m) (g m) (h m)) m₀ :=
  ContMDiffWithinAt.wedgeCLM_apply hf hg hh

variable {E₀ : X → Type*} [TopologicalSpace (TotalSpace F₀ E₀)] [∀ x, AddCommGroup (E₀ x)]
  [∀ x, Module 𝕜 (E₀ x)] [∀ x, TopologicalSpace (E₀ x)] [FiberBundle F₀ E₀]
  [VectorBundle 𝕜 F₀ E₀]
  {E₁ : X → Type*} [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, AddCommGroup (E₁ x)]
  [∀ x, Module 𝕜 (E₁ x)] [∀ x, TopologicalSpace (E₁ x)] [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
  {E₂ : X → Type*} [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, AddCommGroup (E₂ x)]
  [∀ x, Module 𝕜 (E₂ x)] [∀ x, TopologicalSpace (E₂ x)] [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
  {E₃ : X → Type*} [TopologicalSpace (TotalSpace F₃ E₃)] [∀ x, AddCommGroup (E₃ x)]
  [∀ x, Module 𝕜 (E₃ x)] [∀ x, TopologicalSpace (E₃ x)] [∀ x, IsTopologicalAddGroup (E₃ x)]
  [∀ x, ContinuousSMul 𝕜 (E₃ x)] [FiberBundle F₃ E₃] [VectorBundle 𝕜 F₃ E₃]

/-- **The exterior product in coordinates**: read in the trivializations at `x₀`, the exterior
product through a fibre pairing `b` is `wedgeCLM` of the coordinates of `b` and of the two
factors. -/
theorem ContinuousAlternatingMap.inCoordinates_wedge {x₀ x : X}
    (h₁ : x ∈ (trivializationAt F₁ E₁ x₀).baseSet) (h₂ : x ∈ (trivializationAt F₂ E₂ x₀).baseSet)
    (h₃ : x ∈ (trivializationAt F₃ E₃ x₀).baseSet) (b : E₁ x →L[𝕜] E₂ x →L[𝕜] E₃ x)
    (α : E₀ x [⋀^Fin a]→L[𝕜] E₁ x) (β : E₀ x [⋀^Fin c]→L[𝕜] E₂ x) :
    inCoordinates F₀ F₃ x₀ x x₀ x
        (wedge b.toLinearMap₁₂ (VectorBundle.continuous_toLinearMap₁₂ F₁ F₂ F₃ b) α β) =
      wedgeCLM F₀ a c (ContinuousLinearMap.inCoordinates F₁ E₁ (F₂ →L[𝕜] F₃)
          (fun x => E₂ x →L[𝕜] E₃ x) x₀ x x₀ x b)
        (inCoordinates F₀ F₁ x₀ x x₀ x α) (inCoordinates F₀ F₂ x₀ x x₀ x β) := by
  have hpair (v : E₁ x) (w : E₂ x) :
      ContinuousLinearMap.inCoordinates F₁ E₁ (F₂ →L[𝕜] F₃) (fun x => E₂ x →L[𝕜] E₃ x) x₀ x
          x₀ x b ((trivializationAt F₁ E₁ x₀).continuousLinearMapAt 𝕜 x v)
          ((trivializationAt F₂ E₂ x₀).continuousLinearMapAt 𝕜 x w) =
        (trivializationAt F₃ E₃ x₀).continuousLinearMapAt 𝕜 x (b v w) := by
    rw [inCoordinates_apply_eq₂ h₁ h₂ h₃,
      ← Trivialization.symmL_apply (R := 𝕜) _ h₁, ← Trivialization.symmL_apply (R := 𝕜) _ h₂,
      Trivialization.symmL_continuousLinearMapAt (R := 𝕜) _ h₁,
      Trivialization.symmL_continuousLinearMapAt (R := 𝕜) _ h₂]
    rfl
  rw [wedgeCLM_apply_eq_wedge, inCoordinates, inCoordinates, inCoordinates,
    wedge_compContinuousLinearMap,
    wedge_compContinuousAlternatingMap b.toLinearMap₁₂
      (VectorBundle.continuous_toLinearMap₁₂ F₁ F₂ F₃ b) _ _
      hpair]

variable [∀ x, IsTopologicalAddGroup (E₁ x)] [∀ x, ContinuousSMul 𝕜 (E₁ x)]
  [∀ x, IsTopologicalAddGroup (E₂ x)] [∀ x, ContinuousSMul 𝕜 (E₂ x)]

/-- **The exterior product of bundle-valued alternating maps is `C^n`** (Bourbaki, *Variétés*
7.8.2): along a map `y` to the base, if the pairings `b m` and the factors `α m`, `β m` are `C^n`
into their bundles, so is `α m ∧_{b m} β m`. -/
theorem ContMDiffWithinAt.wedge_bundle {y : M → X}
    {b : ∀ m, E₁ (y m) →L[𝕜] E₂ (y m) →L[𝕜] E₃ (y m)}
    {α : ∀ m, E₀ (y m) [⋀^Fin a]→L[𝕜] E₁ (y m)} {β : ∀ m, E₀ (y m) [⋀^Fin c]→L[𝕜] E₂ (y m)}
    {s : Set M} {m₀ : M}
    (hb : ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂ →L[𝕜] F₃)) n (fun m => TotalSpace.mk'
      (F₁ →L[𝕜] F₂ →L[𝕜] F₃) (E := fun x => E₁ x →L[𝕜] E₂ x →L[𝕜] E₃ x) (y m) (b m)) s m₀)
    (hα : ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F₀ [⋀^Fin a]→L[𝕜] F₁)) n (fun m => TotalSpace.mk'
      (F₀ [⋀^Fin a]→L[𝕜] F₁) (E := fun x => E₀ x [⋀^Fin a]→L[𝕜] E₁ x) (y m) (α m)) s m₀)
    (hβ : ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F₀ [⋀^Fin c]→L[𝕜] F₂)) n (fun m => TotalSpace.mk'
      (F₀ [⋀^Fin c]→L[𝕜] F₂) (E := fun x => E₀ x [⋀^Fin c]→L[𝕜] E₂ x) (y m) (β m)) s m₀) :
    ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F₀ [⋀^Fin (a + c)]→L[𝕜] F₃)) n (fun m => TotalSpace.mk'
      (F₀ [⋀^Fin (a + c)]→L[𝕜] F₃) (E := fun x => E₀ x [⋀^Fin (a + c)]→L[𝕜] E₃ x) (y m)
      (wedge (b m).toLinearMap₁₂ (VectorBundle.continuous_toLinearMap₁₂ F₁ F₂ F₃ (b m)) (α m)
        (β m))) s m₀ := by
  rw [contMDiffWithinAt_totalSpace_iff] at hα hβ ⊢
  rw [contMDiffWithinAt_hom_bundle] at hb
  simp only [FiberBundle.trivializationAt_continuousAlternatingMap_apply] at hα hβ ⊢
  refine ⟨hα.1, ?_⟩
  have hy : ContinuousWithinAt y s m₀ := hα.1.continuousWithinAt
  refine (hb.2.wedgeCLM_apply hα.2 hβ.2).congr_of_eventuallyEq ?_
    (inCoordinates_wedge (FiberBundle.mem_baseSet_trivializationAt F₁ E₁ (y m₀))
      (FiberBundle.mem_baseSet_trivializationAt F₂ E₂ (y m₀))
      (FiberBundle.mem_baseSet_trivializationAt F₃ E₃ (y m₀)) (b m₀) (α m₀) (β m₀))
  filter_upwards [hy.preimage_mem_nhdsWithin ((trivializationAt F₁ E₁ (y m₀)).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt F₁ E₁ (y m₀))),
    hy.preimage_mem_nhdsWithin ((trivializationAt F₂ E₂ (y m₀)).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt F₂ E₂ (y m₀))),
    hy.preimage_mem_nhdsWithin ((trivializationAt F₃ E₃ (y m₀)).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt F₃ E₃ (y m₀)))] with m h₁ h₂ h₃
  exact inCoordinates_wedge h₁ h₂ h₃ (b m) (α m) (β m)

/-- The exterior product of `C^n` families of bundle-valued alternating maps through a `C^n` family
of pairings is `C^n`. -/
theorem ContMDiffAt.wedge_bundle {y : M → X}
    {b : ∀ m, E₁ (y m) →L[𝕜] E₂ (y m) →L[𝕜] E₃ (y m)}
    {α : ∀ m, E₀ (y m) [⋀^Fin a]→L[𝕜] E₁ (y m)} {β : ∀ m, E₀ (y m) [⋀^Fin c]→L[𝕜] E₂ (y m)}
    {m₀ : M}
    (hb : ContMDiffAt IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂ →L[𝕜] F₃)) n (fun m => TotalSpace.mk'
      (F₁ →L[𝕜] F₂ →L[𝕜] F₃) (E := fun x => E₁ x →L[𝕜] E₂ x →L[𝕜] E₃ x) (y m) (b m)) m₀)
    (hα : ContMDiffAt IM (IB.prod 𝓘(𝕜, F₀ [⋀^Fin a]→L[𝕜] F₁)) n (fun m => TotalSpace.mk'
      (F₀ [⋀^Fin a]→L[𝕜] F₁) (E := fun x => E₀ x [⋀^Fin a]→L[𝕜] E₁ x) (y m) (α m)) m₀)
    (hβ : ContMDiffAt IM (IB.prod 𝓘(𝕜, F₀ [⋀^Fin c]→L[𝕜] F₂)) n (fun m => TotalSpace.mk'
      (F₀ [⋀^Fin c]→L[𝕜] F₂) (E := fun x => E₀ x [⋀^Fin c]→L[𝕜] E₂ x) (y m) (β m)) m₀) :
    ContMDiffAt IM (IB.prod 𝓘(𝕜, F₀ [⋀^Fin (a + c)]→L[𝕜] F₃)) n (fun m => TotalSpace.mk'
      (F₀ [⋀^Fin (a + c)]→L[𝕜] F₃) (E := fun x => E₀ x [⋀^Fin (a + c)]→L[𝕜] E₃ x) (y m)
      (wedge (b m).toLinearMap₁₂ (VectorBundle.continuous_toLinearMap₁₂ F₁ F₂ F₃ (b m)) (α m)
        (β m))) m₀ :=
  ContMDiffWithinAt.wedge_bundle hb hα hβ

/-! ### The action on values -/

variable {ι : Type*} [Fintype ι]

/-- The coordinates of post-composition by `φ` are post-composition by the coordinates of `φ`. -/
theorem ContinuousLinearMap.inCoordinates_compContinuousAlternatingMapCLM {x₀ x : X}
    (h₀ : x ∈ (trivializationAt F₀ E₀ x₀).baseSet) (h₁ : x ∈ (trivializationAt F₁ E₁ x₀).baseSet)
    (h₂ : x ∈ (trivializationAt F₂ E₂ x₀).baseSet) (φ : E₁ x →L[𝕜] E₂ x) :
    ContinuousLinearMap.inCoordinates (F₀ [⋀^ι]→L[𝕜] F₁) (fun x => E₀ x [⋀^ι]→L[𝕜] E₁ x)
        (F₀ [⋀^ι]→L[𝕜] F₂) (fun x => E₀ x [⋀^ι]→L[𝕜] E₂ x) x₀ x x₀ x
        (ContinuousLinearMap.compContinuousAlternatingMapCLM 𝕜 (E₀ x) (E₁ x) (E₂ x) ι φ) =
      ContinuousLinearMap.compContinuousAlternatingMapCLM 𝕜 F₀ F₁ F₂ ι
        (ContinuousLinearMap.inCoordinates F₁ E₁ F₂ E₂ x₀ x x₀ x φ) := by
  have hx : x ∈ (trivializationAt (F₀ [⋀^ι]→L[𝕜] F₁) (fun x => E₀ x [⋀^ι]→L[𝕜] E₁ x)
      x₀).baseSet := ⟨h₀, h₁⟩
  have hy : x ∈ (trivializationAt (F₀ [⋀^ι]→L[𝕜] F₂) (fun x => E₀ x [⋀^ι]→L[𝕜] E₂ x)
      x₀).baseSet := ⟨h₀, h₂⟩
  rw [ContinuousLinearMap.inCoordinates_eq hx hy, ContinuousLinearMap.inCoordinates_eq h₁ h₂]
  refine ContinuousLinearMap.ext fun z => ?_
  obtain ⟨ψ, rfl⟩ := ((trivializationAt (F₀ [⋀^ι]→L[𝕜] F₁) (fun x => E₀ x [⋀^ι]→L[𝕜] E₁ x)
    x₀).continuousLinearEquivAt 𝕜 x hx).surjective z
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp only [Trivialization.continuousLinearEquivAt_apply,
    FiberBundle.trivializationAt_continuousAlternatingMap_apply,
    ContinuousAlternatingMap.inCoordinates,
    ContinuousLinearMap.compContinuousAlternatingMapCLM_apply_apply,
    ContinuousLinearMap.compContinuousAlternatingMap_coe,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_apply,
    ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe]
  rw [← Trivialization.coe_continuousLinearEquivAt_eq _ h₁, ContinuousLinearEquiv.symm_apply_apply]
  exact (congrFun (Trivialization.coe_continuousLinearEquivAt_eq (R := 𝕜) _ h₂) _).symm

variable (F₀ E₀ ι) in
/-- A `C^n` morphism `φ : E₁ → E₂` acting on `Alt^ι(E₀; E₁)` by post-composition (Bourbaki,
*Variétés* 7.8.1), as a `C^n` section of `Hom(Alt^ι(E₀; E₁), Alt^ι(E₀; E₂))`. On differential
forms (`E₀ = TangentSpace I`) it is the action on values, `α ↦ φ ∘ α`. -/
noncomputable def ContMDiffSection.compContinuousAlternatingMapCLM
    (φ : Cₛ^n⟮IB; F₁ →L[𝕜] F₂, fun x => E₁ x →L[𝕜] E₂ x⟯) :
    Cₛ^n⟮IB; (F₀ [⋀^ι]→L[𝕜] F₁) →L[𝕜] (F₀ [⋀^ι]→L[𝕜] F₂), fun x : X =>
      (E₀ x [⋀^ι]→L[𝕜] E₁ x) →L[𝕜] (E₀ x [⋀^ι]→L[𝕜] E₂ x)⟯ :=
  ⟨fun x => ContinuousLinearMap.compContinuousAlternatingMapCLM 𝕜 (E₀ x) (E₁ x) (E₂ x) ι (φ x),
    fun x₀ => by
    have hφ := (contMDiffAt_hom_bundle _).1 (φ.contMDiff x₀)
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id, ?_⟩
    have hc0 : ContMDiff 𝓘(𝕜, F₁ →L[𝕜] F₂)
        𝓘(𝕜, (F₀ [⋀^ι]→L[𝕜] F₁) →L[𝕜] (F₀ [⋀^ι]→L[𝕜] F₂)) n
        (ContinuousLinearMap.compContinuousAlternatingMapCLM 𝕜 F₀ F₁ F₂ ι) :=
      (ContinuousLinearMap.contDiff (𝕜 := 𝕜) (E := F₁ →L[𝕜] F₂)
        (F := (F₀ [⋀^ι]→L[𝕜] F₁) →L[𝕜] (F₀ [⋀^ι]→L[𝕜] F₂))
        (ContinuousLinearMap.compContinuousAlternatingMapCLM 𝕜 F₀ F₁ F₂ ι)).contMDiff
    refine (hc0.contMDiffAt.comp x₀ hφ.2).congr_of_eventuallyEq ?_
    filter_upwards [(trivializationAt F₀ E₀ x₀).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt F₀ E₀ x₀),
      (trivializationAt F₁ E₁ x₀).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt F₁ E₁ x₀),
      (trivializationAt F₂ E₂ x₀).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt F₂ E₂ x₀)] with x h₀ h₁ h₂
    exact ContinuousLinearMap.inCoordinates_compContinuousAlternatingMapCLM h₀ h₁ h₂ (φ x)⟩

@[simp] theorem ContMDiffSection.compContinuousAlternatingMapCLM_apply
    (φ : Cₛ^n⟮IB; F₁ →L[𝕜] F₂, fun x => E₁ x →L[𝕜] E₂ x⟯) (x : X) :
    ContMDiffSection.compContinuousAlternatingMapCLM F₀ E₀ ι φ x =
      ContinuousLinearMap.compContinuousAlternatingMapCLM 𝕜 (E₀ x) (E₁ x) (E₂ x) ι (φ x) :=
  rfl

/-- The identity morphism acts on values by the identity. -/
@[simp] theorem ContMDiffSection.compContinuousAlternatingMapCLM_clmId :
    ContMDiffSection.compContinuousAlternatingMapCLM F₀ E₀ ι
        (ContMDiffSection.clmId (I := IB) (F := F₁) (V := E₁) (n := n)) =
      ContMDiffSection.clmId :=
  ContMDiffSection.ext fun _ => ContinuousLinearMap.ext fun _ => ContinuousAlternatingMap.ext
    fun _ => rfl

/-- A composite of morphisms acts on values as the composite of the actions. -/
theorem ContMDiffSection.compContinuousAlternatingMapCLM_clmComp
    (ψ : Cₛ^n⟮IB; F₂ →L[𝕜] F₃, fun x => E₂ x →L[𝕜] E₃ x⟯)
    (φ : Cₛ^n⟮IB; F₁ →L[𝕜] F₂, fun x => E₁ x →L[𝕜] E₂ x⟯) :
    ContMDiffSection.compContinuousAlternatingMapCLM F₀ E₀ ι (ContMDiffSection.clmComp ψ φ) =
      ContMDiffSection.clmComp (ContMDiffSection.compContinuousAlternatingMapCLM F₀ E₀ ι ψ)
        (ContMDiffSection.compContinuousAlternatingMapCLM F₀ E₀ ι φ) :=
  ContMDiffSection.ext fun _ => ContinuousLinearMap.ext fun _ => ContinuousAlternatingMap.ext
    fun _ => rfl

end WedgeBundle
