/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Analysis.Normed.Operator.Banach
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.ContMDiffSection.Module
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.Hom
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.HomInverse

/-!
# Operations on sections of homomorphism bundles

Evaluation, identities and composition of smooth bundle morphisms are smooth, and evaluation on
sections takes the identity to the identity and composites to composites. Evaluation also acts on
the total space of the source bundle.

Evaluation is bilinear over the `C^n` functions (Bourbaki, *Variétés* 7.4.2). A morphism
invertible on every fibre is an isomorphism (Bourbaki, *Variétés* 7.2.3): its fibrewise inverse is
again a `C^n` morphism, and it acts on sections as a linear equivalence over the functions (Lang,
*Differential and Riemannian Manifolds*, V, Proposition 6.1). On Banach fibres, bijective on every
fibre is enough.

## Main definitions

* `ContMDiffSection.clmApplyₗ`: `(A, σ) ↦ (x ↦ A x (σ x))`, bilinear over the functions.
* `ContMDiffSection.clmInverse`: the inverse morphism `x ↦ (A x)⁻¹`.
* `ContMDiffSection.clmApplyEquiv`: `Cₛ^n⟮I; F, V⟯ ≃ₗ[C^n⟮I, M; 𝕜⟯] Cₛ^n⟮I; F', W⟯` for such `A`.

## Main statements

* `ContMDiffSection.self_clmComp_clmInverse`, `ContMDiffSection.clmInverse_clmComp_self`,
  `ContMDiffSection.clmInverse_clmInverse`: the inverse morphism is a two-sided inverse.
* `ContMDiffSection.clmApplyEquiv_clmId`, `ContMDiffSection.clmApplyEquiv_clmComp`,
  `ContMDiffSection.clmApplyEquiv_symm`: identity, composition and inverse laws.
* `VectorBundle.isInvertible_of_bijective`: on Banach fibres a bijective fibre map is
  invertible (Banach's open mapping theorem).
-/

@[expose] public section

open Bundle
open scoped Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : ℕ∞ω}
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x : M, TopologicalSpace (V x)] [FiberBundle F V]

namespace ContMDiffSection

section Hom

variable {F' F'' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  [NormedAddCommGroup F''] [NormedSpace 𝕜 F'']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)] [∀ x, TopologicalSpace (W x)]
  {U : M → Type*} [TopologicalSpace (TotalSpace F'' U)] [∀ x, TopologicalSpace (U x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V]
  [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)] [FiberBundle F' W] [VectorBundle 𝕜 F' W]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul 𝕜 (W x)]
  [∀ x, AddCommGroup (U x)] [∀ x, Module 𝕜 (U x)] [FiberBundle F'' U] [VectorBundle 𝕜 F'' U]
  [∀ x, IsTopologicalAddGroup (U x)] [∀ x, ContinuousSMul 𝕜 (U x)]

/-- A `C^n` bundle morphism `A : V → W` over `id_M` applied to a `C^n` section of `V`:
`x ↦ A x (σ x)`. -/
noncomputable def clmApply (A : Cₛ^n⟮I; F →L[𝕜] F', fun x => V x →L[𝕜] W x⟯) (σ : Cₛ^n⟮I; F, V⟯) :
    Cₛ^n⟮I; F', W⟯ :=
  ⟨fun x => A x (σ x), fun x => (A.contMDiff x).clm_bundle_apply (σ.contMDiff x)⟩

/-- Evaluation of a bundle morphism on a section is fibrewise. -/
@[simp] theorem clmApply_apply (A : Cₛ^n⟮I; F →L[𝕜] F', fun x => V x →L[𝕜] W x⟯)
    (σ : Cₛ^n⟮I; F, V⟯) (x : M) : clmApply A σ x = A x (σ x) :=
  rfl

/-- **A `C^n` bundle morphism over `id_M` is a `C^n` map of total spaces**, `v ↦ A v`. -/
theorem contMDiff_totalSpace_apply (A : Cₛ^n⟮I; F →L[𝕜] F', fun x => V x →L[𝕜] W x⟯) :
    ContMDiff (I.prod 𝓘(𝕜, F)) (I.prod 𝓘(𝕜, F')) n
      (fun v : TotalSpace F V ↦ TotalSpace.mk' F' v.proj (A v.proj v.2)) := fun v ↦
  ((A.contMDiff v.proj).comp v (contMDiff_proj V v)).clm_bundle_apply contMDiffAt_id

section Id

variable [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]

/-- The identity bundle morphism `V → V`, as a `C^n` section of the hom-bundle: read in the frame
at `x₀` it is the identity near `x₀`. -/
noncomputable def clmId : Cₛ^n⟮I; F →L[𝕜] F, fun x => V x →L[𝕜] V x⟯ :=
  ⟨fun x => ContinuousLinearMap.id 𝕜 (V x), fun x₀ => by
    refine (contMDiffAt_hom_bundle _).2 ⟨contMDiffAt_id, ?_⟩
    refine (contMDiffAt_const (c := ContinuousLinearMap.id 𝕜 F)).congr_of_eventuallyEq ?_
    filter_upwards [(trivializationAt F V x₀).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F V x₀)] with x hx
    exact ContinuousLinearMap.ext fun v =>
      (trivializationAt F V x₀).continuousLinearMapAt_symmL hx v⟩

/-- The identity section acts by the identity on each fibre. -/
@[simp] theorem clmId_apply (x : M) :
    (clmId (I := I) (F := F) (V := V) (n := n)) x = ContinuousLinearMap.id 𝕜 (V x) :=
  rfl

/-- The identity section acts by the identity on sections. -/
@[simp] theorem clmApply_clmId (σ : Cₛ^n⟮I; F, V⟯) : clmApply clmId σ = σ :=
  ContMDiffSection.ext fun _ => rfl

end Id

/-- Composition of `C^n` bundle morphisms over `id_M`: `x ↦ A x ∘L B x`, of class `C^n` by
`ContMDiffAt.clm_comp_bundle`. -/
noncomputable def clmComp (A : Cₛ^n⟮I; F' →L[𝕜] F'', fun x => W x →L[𝕜] U x⟯)
    (B : Cₛ^n⟮I; F →L[𝕜] F', fun x => V x →L[𝕜] W x⟯) :
    Cₛ^n⟮I; F →L[𝕜] F'', fun x => V x →L[𝕜] U x⟯ :=
  ⟨fun x => (A x).comp (B x), fun x₀ => (A.contMDiff x₀).clm_comp_bundle (B.contMDiff x₀)⟩

/-- Composition of sections of homomorphism bundles is fibrewise. -/
@[simp] theorem clmComp_apply (A : Cₛ^n⟮I; F' →L[𝕜] F'', fun x => W x →L[𝕜] U x⟯)
    (B : Cₛ^n⟮I; F →L[𝕜] F', fun x => V x →L[𝕜] W x⟯) (x : M) :
    clmComp A B x = (A x).comp (B x) :=
  rfl

/-- A composite of bundle morphisms acts on sections as the composite of the actions. -/
@[simp] theorem clmApply_clmComp (A : Cₛ^n⟮I; F' →L[𝕜] F'', fun x => W x →L[𝕜] U x⟯)
    (B : Cₛ^n⟮I; F →L[𝕜] F', fun x => V x →L[𝕜] W x⟯) (σ : Cₛ^n⟮I; F, V⟯) :
    clmApply (clmComp A B) σ = clmApply A (clmApply B σ) :=
  ContMDiffSection.ext fun _ => rfl

/-- Evaluation of bundle morphisms on sections, bilinear over the `C^n` functions (Bourbaki,
*Variétés* 7.4.2). -/
noncomputable def clmApplyₗ :
    Cₛ^n⟮I; F →L[𝕜] F', fun x => V x →L[𝕜] W x⟯ →ₗ[C^n⟮I, M; 𝕜⟯]
      Cₛ^n⟮I; F, V⟯ →ₗ[C^n⟮I, M; 𝕜⟯] Cₛ^n⟮I; F', W⟯ :=
  LinearMap.mk₂ C^n⟮I, M; 𝕜⟯ clmApply (fun _ _ _ ↦ ext fun _ ↦ rfl) (fun _ _ _ ↦ ext fun _ ↦ rfl)
    (fun A _ _ ↦ ext fun x ↦ map_add (A x) _ _) (fun f A σ ↦ ext fun x ↦ map_smul (A x) (f x) (σ x))

@[simp] theorem clmApplyₗ_apply (A : Cₛ^n⟮I; F →L[𝕜] F', fun x => V x →L[𝕜] W x⟯)
    (σ : Cₛ^n⟮I; F, V⟯) : clmApplyₗ A σ = clmApply A σ :=
  rfl

theorem clmApplyₗ_clmComp (A : Cₛ^n⟮I; F' →L[𝕜] F'', fun x => W x →L[𝕜] U x⟯)
    (B : Cₛ^n⟮I; F →L[𝕜] F', fun x => V x →L[𝕜] W x⟯) :
    clmApplyₗ (clmComp A B) = clmApplyₗ A ∘ₗ clmApplyₗ B :=
  LinearMap.ext (clmApply_clmComp A B)

omit [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul 𝕜 (W x)] in
/-- On Banach fibres a bijective fibre map is invertible, by Banach's open mapping theorem: the
hypothesis of Bourbaki, *Variétés* 7.2.3. -/
theorem _root_.VectorBundle.isInvertible_of_bijective [CompleteSpace F] [CompleteSpace F']
    {x y : M} {ϕ : V x →L[𝕜] W y} (h : Function.Bijective ϕ) : ϕ.IsInvertible := by
  set e₁ := VectorBundle.continuousLinearEquivAt 𝕜 F V x
  set e₂ := VectorBundle.continuousLinearEquivAt 𝕜 F' W y
  have hb : Function.Bijective ((e₂ : W y →L[𝕜] F') ∘L ϕ ∘L (e₁.symm : F →L[𝕜] V x)) :=
    (e₂.bijective.comp h).comp e₁.symm.bijective
  rw [← ContinuousLinearMap.isInvertible_equiv_comp (e := e₂),
    ← ContinuousLinearMap.isInvertible_comp_equiv (e := e₁.symm), ContinuousLinearMap.comp_assoc]
  exact ⟨.ofBijective ((e₂ : W y →L[𝕜] F') ∘L ϕ ∘L (e₁.symm : F →L[𝕜] V x))
    (LinearMap.ker_eq_bot.2 hb.1) (LinearMap.range_eq_top.2 hb.2),
    ContinuousLinearEquiv.coe_ofBijective _ _ _⟩

section Inverse

variable [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]

@[simp] theorem clmApplyₗ_clmId : clmApplyₗ (clmId (I := I) (F := F) (V := V) (n := n)) = .id :=
  LinearMap.ext clmApply_clmId

variable [CompleteSpace F]

/-- The inverse of a bundle morphism invertible on every fibre, `x ↦ (A x)⁻¹`, again a `C^n`
morphism (Bourbaki, *Variétés* 7.2.3). -/
noncomputable def clmInverse (A : Cₛ^n⟮I; F →L[𝕜] F', fun x => V x →L[𝕜] W x⟯)
    (hA : ∀ x, (A x).IsInvertible) : Cₛ^n⟮I; F' →L[𝕜] F, fun x => W x →L[𝕜] V x⟯ :=
  ⟨fun x ↦ (A x).inverse, ContMDiff.clm_bundle_inverse (b := fun x ↦ x) A.contMDiff hA⟩

variable {A : Cₛ^n⟮I; F →L[𝕜] F', fun x => V x →L[𝕜] W x⟯} (hA : ∀ x, (A x).IsInvertible)

@[simp] theorem clmInverse_apply (x : M) : clmInverse A hA x = (A x).inverse :=
  rfl

@[simp] theorem self_clmComp_clmInverse : clmComp A (clmInverse A hA) = clmId :=
  ext fun x ↦ (hA x).self_comp_inverse

@[simp] theorem clmInverse_clmComp_self : clmComp (clmInverse A hA) A = clmId :=
  ext fun x ↦ (hA x).inverse_comp_self

@[simp] theorem clmInverse_clmInverse [CompleteSpace F'] :
    clmInverse (clmInverse A hA) (fun x ↦ (hA x).inverse) = A :=
  ext fun x ↦ (hA x).inverse_inverse

variable (A) in
/-- **An invertible bundle morphism is an isomorphism**: it acts on sections as a linear
equivalence over the `C^n` functions, with inverse the action of `clmInverse` (Bourbaki,
*Variétés* 7.2.3 and 7.4.2; Lang, *Differential and Riemannian Manifolds*, V, Proposition 6.1). -/
noncomputable def clmApplyEquiv : Cₛ^n⟮I; F, V⟯ ≃ₗ[C^n⟮I, M; 𝕜⟯] Cₛ^n⟮I; F', W⟯ where
  toLinearMap := clmApplyₗ A
  invFun := clmApply (clmInverse A hA)
  left_inv σ := ext fun x ↦ (hA x).inverse_apply_self (σ x)
  right_inv τ := ext fun x ↦ (hA x).self_apply_inverse (τ x)

@[simp] theorem clmApplyEquiv_apply (σ : Cₛ^n⟮I; F, V⟯) : clmApplyEquiv A hA σ = clmApply A σ :=
  rfl

@[simp] theorem clmApplyEquiv_symm_apply (τ : Cₛ^n⟮I; F', W⟯) :
    (clmApplyEquiv A hA).symm τ = clmApply (clmInverse A hA) τ :=
  rfl

theorem clmApplyEquiv_symm [CompleteSpace F'] :
    (clmApplyEquiv A hA).symm = clmApplyEquiv (clmInverse A hA) (fun x ↦ (hA x).inverse) :=
  LinearEquiv.ext fun _ ↦ rfl

@[simp] theorem clmApplyEquiv_clmId
    (h : ∀ x, (clmId (I := I) (F := F) (V := V) (n := n) x).IsInvertible) :
    clmApplyEquiv clmId h = LinearEquiv.refl C^n⟮I, M; 𝕜⟯ Cₛ^n⟮I; F, V⟯ :=
  LinearEquiv.ext clmApply_clmId

theorem clmApplyEquiv_clmComp [CompleteSpace F'] {B : Cₛ^n⟮I; F' →L[𝕜] F'', fun x => W x →L[𝕜] U x⟯}
    (hB : ∀ x, (B x).IsInvertible) (hBA : ∀ x, (clmComp B A x).IsInvertible) :
    clmApplyEquiv (clmComp B A) hBA = (clmApplyEquiv A hA).trans (clmApplyEquiv B hB) :=
  LinearEquiv.ext (clmApply_clmComp B A)

end Inverse

end Hom

end ContMDiffSection

section ContinuousLinearMapAt

variable [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']

/-- **A frame followed by a fixed functional is a `C^n` dual section**: for a trivialization `e` in
the atlas and `L : F →L[𝕜] F'`, the section `m ↦ L ∘ e_m` of `Hom(V, F')` is `C^n` on `e.baseSet`.
In the frame at `x` it is `L` after a coordinate change. This is the dual of Mathlib's
`Bundle.Trivialization.contMDiffAt_symmL`. -/
theorem Bundle.Trivialization.contMDiffAt_comp_continuousLinearMapAt
    [ContMDiffVectorBundle n F V I] (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
    [MemTrivializationAtlas e] (L : F →L[𝕜] F') {x : M} (hx : x ∈ e.baseSet) :
    ContMDiffAt I (I.prod 𝓘(𝕜, F →L[𝕜] F')) n
      (fun m ↦ TotalSpace.mk' (F →L[𝕜] F') (E := fun m ↦ V m →L[𝕜] Trivial M F' m) m
        (L.comp (e.continuousLinearMapAt 𝕜 m))) x := by
  have hx' : x ∈ (trivializationAt F V x).baseSet := mem_baseSet_trivializationAt F V x
  refine (contMDiffAt_hom_bundle _).2 ⟨contMDiffAt_id, ?_⟩
  refine ((contMDiffAt_const (c := L)).clm_comp
    (contMDiffAt_coordChangeL (IB := I) (n := n) hx' hx)).congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds hx,
    (trivializationAt F V x).open_baseSet.mem_nhds hx'] with m hm hm'
  ext v
  simp [ContinuousLinearMap.inCoordinates, coordChangeL_apply' _ e ⟨hm', hm⟩,
    coe_linearMapAt_of_mem _ hm, (trivializationAt F V x).symmL_apply hm',
    (trivializationAt F V x).mk_symm hm']

end ContinuousLinearMapAt
