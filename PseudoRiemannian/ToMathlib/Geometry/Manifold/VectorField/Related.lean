/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Noether.FromMathlib.Geometry.Manifold.VectorField.Related
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorField.Pullback

/-!
# Related brackets from native differentiability

A vector field `V` on `M` is *`f`-related* to `V'` on `M'` when `T f (V y) = V' (f y)`
(Bourbaki, *Variétés* 8.2.6). Related fields have related brackets (Bourbaki 8.5.6):
`T_x f [V, W] = [V', W'] (f x)`. noether's
`Noether/FromMathlib/Geometry/Manifold/VectorField/Related.lean` proves this with the
differentiability of the chart representatives as hypotheses
(`VectorField.mfderiv_apply_mlieBracket_of_related`, its kernel form
`VectorField.mfderiv_apply_mlieBracket_eq_zero`, and the chart-centre identities); it is consumed.
This file restates both with native differentiability of the tangent-bundle sections, through the
existing tangent-bundle API (`MDifferentiableAt.differentiableWithinAt_mpullbackWithin_vectorField`).

The chart-centre identities and the bracket theorems were ported here from noether at
`0c6658be97fefc99e8fadcb08239fe88eb287601`; they are now consumed from the noether dependency, under
the same names.

Upstream target: `Mathlib/Geometry/Manifold/VectorField/LieBracket.lean`.
-/

public section

open Bundle Set Filter
open scoped ContDiff Manifold Topology

namespace VectorField

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- Related brackets from native differentiability of the four tangent-bundle sections. -/
theorem mfderiv_apply_mlieBracket_of_related_of_mdifferentiableAt
    {n : ℕ∞ω} {f : M → M'} {x : M}
    (hf : ContMDiffAt I I' n f x) (hn : minSmoothness 𝕜 2 ≤ n)
    {V W : Π p : M, TangentSpace I p} {V' W' : Π p : M', TangentSpace I' p}
    (hV : MDiffAt (T% V) x) (hW : MDiffAt (T% W) x)
    (hV' : MDiffAt (T% V') (f x)) (hW' : MDiffAt (T% W') (f x))
    (hVV' : ∀ᶠ y in 𝓝 x, mfderiv I I' f y (V y) = V' (f y))
    (hWW' : ∀ᶠ y in 𝓝 x, mfderiv I I' f y (W y) = W' (f y)) :
    mfderiv I I' f x (mlieBracket I V W x) = mlieBracket I' V' W' (f x) :=
  mfderiv_apply_mlieBracket_of_related hf hn
    (hV.differentiableWithinAt_mpullbackWithin_vectorField I)
    (hW.differentiableWithinAt_mpullbackWithin_vectorField I)
    (hV'.differentiableWithinAt_mpullbackWithin_vectorField I')
    (hW'.differentiableWithinAt_mpullbackWithin_vectorField I') hVV' hWW'

/-- Native differentiable sections tangent to the fibres have a vertical bracket. -/
theorem mfderiv_apply_mlieBracket_eq_zero_of_mdifferentiableAt
    {n : ℕ∞ω} {f : M → M'} {x : M}
    (hf : ContMDiffAt I I' n f x) (hn : minSmoothness 𝕜 2 ≤ n)
    {V W : Π p : M, TangentSpace I p}
    (hV : MDiffAt (T% V) x) (hW : MDiffAt (T% W) x)
    (hVf : ∀ᶠ y in 𝓝 x, mfderiv I I' f y (V y) = 0)
    (hWf : ∀ᶠ y in 𝓝 x, mfderiv I I' f y (W y) = 0) :
    mfderiv I I' f x (mlieBracket I V W x) = 0 :=
  mfderiv_apply_mlieBracket_eq_zero hf hn
    (hV.differentiableWithinAt_mpullbackWithin_vectorField I)
    (hW.differentiableWithinAt_mpullbackWithin_vectorField I) hVf hWf

end VectorField
