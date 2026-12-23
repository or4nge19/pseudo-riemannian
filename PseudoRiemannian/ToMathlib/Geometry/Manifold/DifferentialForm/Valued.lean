/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.DifferentialForm.Defs
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap.Wedge
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.Pairing

/-!
# The exterior product of forms with values in vector bundles

A `C^n` differential `k`-form with values in a vector bundle `𝒱`,
`DifferentialForm.Valued I V 𝒱 k n` (Bourbaki, *Variétés* 8.3.1), is a `C^n` section of
`x ↦ TangentSpace I x [⋀^Fin k]→L[𝕜] 𝒱 x`;
the `F`-valued forms `DifferentialForm I F k n` are its case at the trivial bundle. A pairing
`b : 𝒱 ×_M 𝒲 → 𝒰` gives the exterior product `α ∧_b β` of an `a`-form with values in `𝒱` and a
`c`-form with values in `𝒲`, an `(a + c)`-form with values in `𝒰` (8.3.2): the pointwise
`ContinuousAlternatingMap.wedge` through `b x`. It is `C^n` by `ContMDiffAt.wedge_bundle`.

## Main definitions

* `DifferentialForm.Valued.wedge`: the exterior product of bundle-valued forms through a pairing.

## Main statements

* `DifferentialForm.Valued.wedge_add_left`, `DifferentialForm.Valued.wedge_add_right`,
  `DifferentialForm.Valued.wedge_smul_left`, `DifferentialForm.Valued.wedge_smul_right`: the
  product is bilinear.
* `DifferentialForm.Valued.wedge_const_apply`: for forms with values in normed spaces and a
  constant pairing, the product is the continuous trilinear `ContinuousAlternatingMap.wedgeCLM`
  at each point.

## Implementation notes

A bundle morphism `κ : Hom(Alt^p(TM; 𝒱), Alt^q(TM; 𝒲))` acts on valued forms by
`ContMDiffSection.clmApply`, with `ContMDiffSection.clmApply_clmId` and
`ContMDiffSection.clmApply_clmComp`; a morphism `φ : 𝒱 → 𝒲` acts on values through
`ContMDiffSection.compContinuousAlternatingMapCLM`. The exterior derivative does not extend to
bundle values: Bourbaki defines it for values in a Banach space (8.3.5), and on a vector bundle it
needs a connection.

## References

* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 7.3.1, 7.8.2,
  8.3.1, 8.3.2 and 8.3.5.
* S. Kobayashi, K. Nomizu, *Foundations of Differential Geometry* I, II §5, Example 5.2.
-/

@[expose] public section

open Bundle
open scoped Manifold ContDiff

namespace DifferentialForm.Valued

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {n : ℕ∞ω} {a c : ℕ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V] {𝒱 : M → Type*}
  [TopologicalSpace (TotalSpace V 𝒱)] [∀ x, AddCommGroup (𝒱 x)] [∀ x, Module 𝕜 (𝒱 x)]
  [∀ x, TopologicalSpace (𝒱 x)] [∀ x, IsTopologicalAddGroup (𝒱 x)]
  [∀ x, ContinuousSMul 𝕜 (𝒱 x)] [FiberBundle V 𝒱] [VectorBundle 𝕜 V 𝒱]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W] {𝒲 : M → Type*}
  [TopologicalSpace (TotalSpace W 𝒲)] [∀ x, AddCommGroup (𝒲 x)] [∀ x, Module 𝕜 (𝒲 x)]
  [∀ x, TopologicalSpace (𝒲 x)] [∀ x, IsTopologicalAddGroup (𝒲 x)]
  [∀ x, ContinuousSMul 𝕜 (𝒲 x)] [FiberBundle W 𝒲] [VectorBundle 𝕜 W 𝒲]
  {U : Type*} [NormedAddCommGroup U] [NormedSpace 𝕜 U] {𝒰 : M → Type*}
  [TopologicalSpace (TotalSpace U 𝒰)] [∀ x, AddCommGroup (𝒰 x)] [∀ x, Module 𝕜 (𝒰 x)]
  [∀ x, TopologicalSpace (𝒰 x)] [∀ x, IsTopologicalAddGroup (𝒰 x)]
  [∀ x, ContinuousSMul 𝕜 (𝒰 x)] [FiberBundle U 𝒰] [VectorBundle 𝕜 U 𝒰]

/-- The *exterior product* `α ∧_b β` of an `a`-form with values in `𝒱` and a `c`-form with values
in `𝒲` through a pairing `b : 𝒱 ×_M 𝒲 → 𝒰` (Bourbaki, *Variétés* 8.3.2): at each point, the
exterior product of `α x` and `β x` through `b x`. -/
noncomputable def wedge (b : Pairing I V W U 𝒱 𝒲 𝒰 n) (α : DifferentialForm.Valued I V 𝒱 a n)
    (β : DifferentialForm.Valued I W 𝒲 c n) : DifferentialForm.Valued I U 𝒰 (a + c) n :=
  ⟨fun x => ContinuousAlternatingMap.wedge (b x).toLinearMap₁₂
      (VectorBundle.continuous_toLinearMap₁₂ V W U (b x)) (α x) (β x),
    fun x => ContMDiffAt.wedge_bundle (b.contMDiff x) (α.contMDiff x) (β.contMDiff x)⟩

theorem wedge_apply (b : Pairing I V W U 𝒱 𝒲 𝒰 n) (α : DifferentialForm.Valued I V 𝒱 a n)
    (β : DifferentialForm.Valued I W 𝒲 c n) (x : M) :
    wedge b α β x =
      ContinuousAlternatingMap.wedge (b x).toLinearMap₁₂
        (VectorBundle.continuous_toLinearMap₁₂ V W U (b x)) (α x) (β x) :=
  rfl

@[simp] theorem wedge_add_left (b : Pairing I V W U 𝒱 𝒲 𝒰 n)
    (α₁ α₂ : DifferentialForm.Valued I V 𝒱 a n) (β : DifferentialForm.Valued I W 𝒲 c n) :
    wedge b (α₁ + α₂) β = wedge b α₁ β + wedge b α₂ β :=
  ContMDiffSection.ext fun _ => ContinuousAlternatingMap.wedge_add_left _ _ _ _ _

@[simp] theorem wedge_add_right (b : Pairing I V W U 𝒱 𝒲 𝒰 n)
    (α : DifferentialForm.Valued I V 𝒱 a n) (β₁ β₂ : DifferentialForm.Valued I W 𝒲 c n) :
    wedge b α (β₁ + β₂) = wedge b α β₁ + wedge b α β₂ :=
  ContMDiffSection.ext fun _ => ContinuousAlternatingMap.wedge_add_right _ _ _ _ _

@[simp] theorem wedge_smul_left (b : Pairing I V W U 𝒱 𝒲 𝒰 n) (t : 𝕜)
    (α : DifferentialForm.Valued I V 𝒱 a n) (β : DifferentialForm.Valued I W 𝒲 c n) :
    wedge b (t • α) β = t • wedge b α β :=
  ContMDiffSection.ext fun _ => ContinuousAlternatingMap.wedge_smul_left _ _ _ _ _

@[simp] theorem wedge_smul_right (b : Pairing I V W U 𝒱 𝒲 𝒰 n) (t : 𝕜)
    (α : DifferentialForm.Valued I V 𝒱 a n) (β : DifferentialForm.Valued I W 𝒲 c n) :
    wedge b α (t • β) = t • wedge b α β :=
  ContMDiffSection.ext fun _ => ContinuousAlternatingMap.wedge_smul_right _ _ _ _ _

/-- For forms with values in normed spaces and a constant pairing `B`, the exterior product is
`ContinuousAlternatingMap.wedgeCLM` of the model at each point. -/
theorem wedge_const_apply {F G Z : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (B : F →L[𝕜] G →L[𝕜] Z) (σ : DifferentialForm I F a n) (τ : DifferentialForm I G c n)
    (x : M) :
    wedge (Pairing.const B) σ τ x = ContinuousAlternatingMap.wedgeCLM E a c B (σ x) (τ x) :=
  rfl

end DifferentialForm.Valued
