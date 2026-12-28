/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.DifferentialForm.VolumeDensity

/-!
# The volume measure of a metric

The volume measure of a field `g` of bilinear forms of any signature is the measure of its volume
density, `Manifold.densityMeasure I (Manifold.volumeDensity I g)`; no further name is given to
it. This file proves that isometries preserve it.

## Main statements

* `Manifold.map_restrict_densityMeasure_volumeDensity`: a partial diffeomorphism of class
  `m ≠ 0` carrying `g` to `g'` on its source carries the volume measure of `g` on the source to
  that of `g'` on the target, in any signature, with no separation or countability of the
  manifolds.
-/

@[expose] public section

open Set MeasureTheory Module
open scoped Manifold

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  [MeasurableSpace N] [BorelSpace N] {n : ℕ} [Fact (finrank ℝ E' = n)]

/-- **Isometries preserve the volume measure**, in any signature: a partial diffeomorphism of
class `m ≠ 0` carrying `g` to `g'` on its source carries the measure of the volume density of `g`
on the source to that of `g'` on the target. -/
theorem map_restrict_densityMeasure_volumeDensity {m : WithTop ℕ∞} (hm : m ≠ 0)
    (Φ : PartialDiffeomorph I J M N m)
    {g : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {g' : Π y : N, TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ}
    (hΦ : ∀ x ∈ Φ.source, ∀ u w : TangentSpace I x,
      g' (Φ x) (mfderiv I J Φ x u) (mfderiv I J Φ x w) = g x u w) :
    ((densityMeasure I (volumeDensity (n := n) I g)).restrict Φ.source).map Φ =
      (densityMeasure J (volumeDensity (n := n) J g')).restrict Φ.target := by
  rw [← map_restrict_densityMeasure hm Φ (volumeDensity J g'),
    restrict_densityMeasure_congr Φ.open_source.measurableSet fun x hx ↦
      (volumeDensity_pullback I J g' (mfderiv I J Φ) g (hΦ x hx)).symm]

end Manifold
