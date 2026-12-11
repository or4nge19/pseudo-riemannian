/-
Copyright (c) 2020 Sébastien Gouëzel. All rights reserved.
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel, Floris van Doorn, Michael Rothgang, Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Smooth directional derivatives

If `f` is `C^n` at a point and `m + 1 ≤ n`, its tangent map is `C^m` at every tangent vector over
that point, within sets with unique derivatives as well. Composed with a vector field `X`, this
makes the directional derivative `x ↦ df_x (X x)` of a `C^n` map into a normed space `C^m` when
`X` is `C^m`. Along a differentiable field, or a differentiable family of tangent vectors, the
directional derivative of a `C²` function is differentiable.

## Main statements

* `ContMDiffWithinAt.contMDiffWithinAt_tangentMapWithin`, `ContMDiffAt.contMDiffAt_tangentMap`:
  the tangent map of a `C^n` map is `C^m`, `m + 1 ≤ n`, at a point.
* `ContMDiffWithinAt.mvfderivWithin`, `ContMDiffAt.mvfderiv`, `ContMDiffOn.mvfderivWithin`,
  `ContMDiff.mvfderiv`: a directional derivative loses one derivative.
* `ContMDiffAt.mdifferentiableAt_mvfderiv`, `ContMDiffAt.mdifferentiableAt_mvfderiv_comp`: the
  directional derivative of a `C²` function along a differentiable field is differentiable.
-/

public section
open Set Function Filter ChartedSpace IsManifold Bundle
open scoped Topology Manifold Bundle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {m n : WithTop ℕ∞}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

section tangentMap
variable [IsManifold I 1 M] [IsManifold I' 1 M'] {f : M → M'} {s : Set M}

/-- If a function is `C^n` at `x` within a set with unique derivatives,
its bundled derivative is `C^m` at each tangent vector in `TangentSpace I x`, when `m+1 ≤ n`. -/
theorem ContMDiffWithinAt.contMDiffWithinAt_tangentMapWithin
    {x₀ : TangentBundle I M} (hx₀ : x₀ ∈ TotalSpace.proj ⁻¹' s)
    (hf : CMDiffAt[s] n f x₀.1) (hmn : m + 1 ≤ n) (hs : UniqueMDiff[s]) :
    CMDiffAt[(π E (TangentSpace I) ⁻¹' s)] m (tangentMap[s] f) x₀ := by
  let s' : Set (TangentBundle I M) := (π E (TangentSpace I) ⁻¹' s)
  let b₁ : TangentBundle I M → M := fun p ↦ p.1
  let v : Π (y : TangentBundle I M), TangentSpace% (b₁ y) := fun y ↦ y.2
  have hv : CMDiffAt[s'] m (fun y ↦ (v y : TangentBundle I M)) x₀ := contMDiffWithinAt_id
  let b₂ : TangentBundle I M → M' := f ∘ b₁
  have hb₂ : CMDiffAt[s'] m b₂ x₀ :=
    (hf.of_le (le_self_add.trans hmn)).comp _
      (contMDiffWithinAt_proj (TangentSpace I)) (fun x h ↦ h)
  let ϕ : Π (y : TangentBundle I M), TangentSpace% (b₁ y) →L[𝕜] TangentSpace% (b₂ y) :=
    fun y ↦ mfderiv[s] f (b₁ y)
  have hϕ : CMDiffAt[s'] m (fun y ↦ ContinuousLinearMap.inCoordinates E (TangentSpace I (M := M)) E'
      (TangentSpace I' (M := M')) (b₁ x₀) (b₁ y) (b₂ x₀) (b₂ y) (ϕ y)) x₀ := by
    have A : CMDiffAt[s] m (fun y ↦ ContinuousLinearMap.inCoordinates E (TangentSpace I (M := M)) E'
        (TangentSpace I' (M := M')) (b₁ x₀) y (b₂ x₀) (f y) (mfderiv[s] f y)) (b₁ x₀) :=
      .mfderivWithin_const hf hmn hx₀ hs
    exact A.comp _ (contMDiffWithinAt_proj (TangentSpace I)) (fun x h ↦ h)
  exact ContMDiffWithinAt.clm_apply_of_inCoordinates hϕ hv hb₂

/-- If a function is `C^n` at `x` on a domain with unique derivatives, with `1 ≤ n`,
its bundled derivative is continuous there. -/
theorem ContMDiffWithinAt.continuousWithinAt_tangentMapWithin
    {x₀ : TangentBundle I M} (hx₀ : x₀ ∈ TotalSpace.proj ⁻¹' s)
    (hf : CMDiffAt[s] n f x₀.1) (hn : 1 ≤ n) (hs : UniqueMDiff[s]) :
    ContinuousWithinAt (tangentMap[s] f) ((π E (TangentSpace I) ⁻¹' s)) x₀ := by
  have : CMDiffAt[π E (TangentSpace I) ⁻¹' s] 0 (tangentMap[s] f) x₀ :=
    hf.contMDiffWithinAt_tangentMapWithin hx₀ hn hs
  exact this.continuousWithinAt

/-- If a function is `C^n` at `x`, then its bundled derivative is `C^m` at each tangent vector in
`TangentSpace I x`, when `m+1 ≤ n`. -/
theorem ContMDiffAt.contMDiffAt_tangentMap
    {X : TangentBundle I M} (hf : CMDiffAt n f X.1) (hmn : m + 1 ≤ n) :
    CMDiffAt m (tangentMap% f) X := by
  rw [← contMDiffWithinAt_univ] at hf ⊢
  rw [← tangentMapWithin_univ]
  convert hf.contMDiffWithinAt_tangentMapWithin (by simp) hmn uniqueMDiffOn_univ
  simp

/-- If a function is `C^n` at `x`, with `1 ≤ n`, its bundled derivative is continuous there. -/
theorem ContMDiffAt.continuousAt_tangentMap
    {x₀ : TangentBundle I M} (hf : CMDiffAt n f x₀.1) (hn : 1 ≤ n) :
    ContinuousAt (tangentMap% f) x₀ := by
  rw [← contMDiffWithinAt_univ] at hf
  rw [← continuousWithinAt_univ, ← tangentMapWithin_univ]
  exact hf.continuousWithinAt_tangentMapWithin (by simp) hn uniqueMDiffOn_univ

end tangentMap

section

open scoped ContDiff

variable {f : M → F} {s : Set M} {x : M} {X : Π x : M, TangentSpace% x} [IsManifold I 1 M]

/-- Differentiating along a vector field loses one degree of regularity, within a set
with unique manifold derivatives. -/
lemma ContMDiffWithinAt.mvfderivWithin
    (hf : CMDiffAt[s] n f x) (hX : CMDiffAt[s] m (T% X) x) (hmn : m + 1 ≤ n)
    (hs : UniqueMDiff[s]) (hx : x ∈ s) :
    CMDiffAt[s] m (fun (x : M) ↦ d[s] f x (X x)) x := by
  let b₁ : TangentBundle I M → M := fun p ↦ p.1
  replace hf' : CMDiffAt[s] n f (b₁ (X x)) := hf
  have aux := hf'.contMDiffWithinAt_tangentMapWithin hx hmn hs
  -- Compose the tangent map with the section and take its fibre component.
  -- Specifying the section fixes the intermediate bundle in the composition.
  obtain ⟨_, aux2'⟩ :=
    Bundle.contMDiffWithinAt_totalSpace.mp (aux.comp _ hX (f := (T% X)) (by intro; simp))
  convert aux2'
  simp
  rfl

/-- A directional derivative loses one degree of regularity at a point. -/
lemma ContMDiffAt.mvfderiv (hf : CMDiffAt n f x) (hX : CMDiffAt m (T% X) x) (hmn : m + 1 ≤ n) :
    CMDiffAt m (fun (x : M) ↦ d% f x (X x)) x := by
  rw [← contMDiffWithinAt_univ] at hf hX ⊢
  rw [← mvfderivWithin_univ]
  exact hf.mvfderivWithin hX hmn uniqueMDiffOn_univ (by simp)

/-- Smoothness of directional derivatives on a set with unique manifold derivatives. -/
lemma ContMDiffOn.mvfderivWithin
    (hf : CMDiff[s] n f) (hX : CMDiff[s] m (T% X)) (hmn : m + 1 ≤ n) (hs : UniqueMDiff[s]) :
    CMDiff[s] m (fun (x : M) ↦ d[s] f x (X x)) :=
  fun x hx ↦ ContMDiffWithinAt.mvfderivWithin (hf x hx) (hX x hx) hmn hs hx

/-- Smoothness of directional derivatives, including the analytic exponent. -/
lemma ContMDiff.mvfderiv (hf : CMDiff n f) (hX : CMDiff m (T% X)) (hmn : m + 1 ≤ n) :
    CMDiff m (fun (x : M) ↦ d% f x (X x)) :=
  fun x ↦ (hf x).mvfderiv (hX x) hmn

end

section DirectionalDerivative

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {f : M → F} {X : Π x : M, TangentSpace I x} {x : M}

/-- A directional derivative of a `C²` function is differentiable along a differentiable field. -/
theorem ContMDiffAt.mdifferentiableAt_mvfderiv (hf : CMDiffAt 2 f x)
    (hX : MDiffAt (T% X) x) : MDiffAt (fun y ↦ d% f y (X y)) x := by
  have hf' : CMDiffAt 2 f (X x : TangentBundle I M).proj := hf
  have hT := (hf'.contMDiffAt_tangentMap (m := 1) (by norm_num)).mdifferentiableAt
    one_ne_zero
  obtain ⟨_, h⟩ := (mdifferentiableAt_totalSpace _ _).mp (hT.comp x hX)
  convert h using 1
  simp
  rfl

/-- A directional derivative of a `C²` function along a differentiable family `g` of tangent
vectors, for instance a vector field along a curve, is differentiable: the tangent map of a `C²`
function is `C¹`. -/
theorem ContMDiffAt.mdifferentiableAt_mvfderiv_comp {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {g : N → TangentBundle I M} {z : N}
    (hf : CMDiffAt 2 f (g z).proj) (hg : MDifferentiableAt J I.tangent g z) :
    MDifferentiableAt J 𝓘(𝕜, F) (fun y ↦ d% f (g y).proj (g y).2) z := by
  have hT := (hf.contMDiffAt_tangentMap (m := 1) (by norm_num)).mdifferentiableAt
    one_ne_zero
  obtain ⟨_, h⟩ := (mdifferentiableAt_totalSpace _ _).mp (hT.comp z hg)
  convert h using 1
  simp
  rfl

end DirectionalDerivative
