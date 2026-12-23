/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.HodgeStar

/-!
# The Hodge star of a smooth metric, from a user's side

The model-fibre statements at `ω`; the tangent theorem at the star's own index
`Fin (finrank ℝ E)`, where the reindexing of the orientation is removed by
`Orientation.reindex_finCongr_self`; the star as a section of the hom bundle on the tangent bundle
with values in a trivial bundle; and the star of a time-dependent metric, a metric on the pullback
of `TX` along the projection `ℝ × X → X`, as an instance of the bundle section.
-/

open Module Bundle Filter ContinuousAlternatingMap PseudoInnerProductSpace
open scoped Manifold ContDiff

noncomputable section

namespace HodgeStarSmoothTest

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] {n : ℕ∞ω} {k l : ℕ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The volume form of an analytic family of metrics is analytic. -/
example {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {g : P → PseudoInnerProductSpace ℝ E}
    (hg : ContDiff ℝ ω (fun q ↦ (letI := g q; (pseudoInnerSL : E →L[ℝ] E →L[ℝ] ℝ))))
    (o : Orientation ℝ E (Fin (finrank ℝ E))) :
    ContDiff ℝ ω (fun q ↦ letI := g q; volumeForm o) :=
  contDiff_volumeForm hg o

/-- The star of an analytic family of metrics is analytic, for forms with values in `V`. -/
example {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {g : P → PseudoInnerProductSpace ℝ E}
    (hg : ContDiff ℝ ω (fun q ↦ (letI := g q; (pseudoInnerSL : E →L[ℝ] E →L[ℝ] ℝ))))
    (o : Orientation ℝ E (Fin (finrank ℝ E))) (hkl : l + k = finrank ℝ E) :
    ContDiff ℝ ω (fun q ↦ letI := g q;
      (hodgeStar o hkl : (E [⋀^Fin k]→L[ℝ] V) →L[ℝ] E [⋀^Fin l]→L[ℝ] V)) :=
  contDiff_hodgeStar hg o hkl

variable [IsManifold I 1 X]

/-- At the index `Fin (finrank ℝ E)` the oriented tangent theorem reads with the orientation
itself: one `simpa` removes the reindexing. -/
example (g : PseudoRiemannianMetric I n X)
    (o : VectorBundleOrientation E (TangentSpace I : X → Type _) (Fin (finrank ℝ E)))
    (hkl : l + k = finrank ℝ E) :
    ContMDiff I (I.prod 𝓘(ℝ, (E [⋀^Fin k]→L[ℝ] V) →L[ℝ] (E [⋀^Fin l]→L[ℝ] V))) n (fun y ↦
      TotalSpace.mk' ((E [⋀^Fin k]→L[ℝ] V) →L[ℝ] (E [⋀^Fin l]→L[ℝ] V))
        (E := fun y ↦ (TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial X V y) →L[ℝ]
          (TangentSpace I y [⋀^Fin l]→L[ℝ] Trivial X V y)) y
        (letI := g.toPseudoInnerProductSpace y; hodgeStar (o y) hkl)) := by
  have : Fact (finrank ℝ E = finrank ℝ E) := ⟨rfl⟩
  simpa only [Orientation.reindex_finCongr_self] using
    PseudoRiemannian.contMDiff_hodgeStar (𝒱 := Trivial X V) g o hkl

/-- At the index `Fin (finrank ℝ E)` the twisted tangent theorem reads with the transported
orientation itself. -/
example (g : PseudoRiemannianMetric I n X) (x : X) (o : Orientation ℝ E (Fin (finrank ℝ E)))
    (hkl : l + k = finrank ℝ E) :
    ContMDiffAt I (I.prod 𝓘(ℝ, (E [⋀^Fin k]→L[ℝ] V) →L[ℝ] (E [⋀^Fin l]→L[ℝ] V))) n (fun y ↦
      TotalSpace.mk' ((E [⋀^Fin k]→L[ℝ] V) →L[ℝ] (E [⋀^Fin l]→L[ℝ] V))
        (E := fun y ↦ (TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial X V y) →L[ℝ]
          (TangentSpace I y [⋀^Fin l]→L[ℝ] Trivial X V y)) y
        (letI := g.toPseudoInnerProductSpace y; hodgeStar (E := TangentSpace I y)
          (if 0 < (tangentCoordChange I x y y).det then o else -o) hkl)) x :=
  have : Fact (finrank ℝ E = finrank ℝ E) := ⟨rfl⟩
  (PseudoRiemannian.contMDiffAt_hodgeStar_twisted (𝒱 := Trivial X V) g x o
    hkl).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ congrArg (fun ξ ↦ TotalSpace.mk'
      ((E [⋀^Fin k]→L[ℝ] V) →L[ℝ] (E [⋀^Fin l]→L[ℝ] V))
        (E := fun y ↦ (TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial X V y) →L[ℝ]
          (TangentSpace I y [⋀^Fin l]→L[ℝ] Trivial X V y)) y
        (letI := g.toPseudoInnerProductSpace y; hodgeStar (E := TangentSpace I y) ξ hkl))
      (Orientation.reindex_finCongr_self _ _).symm)

/-- The star of a metric and an orientation of `X` is a `C^n` section of the hom bundle between
the bundles of `V`-valued forms. -/
example (g : PseudoRiemannianMetric I n X)
    (o : VectorBundleOrientation E (TangentSpace I : X → Type _) (Fin (finrank ℝ E)))
    (hkl : l + k = finrank ℝ E) :
    ContMDiffSection I ((E [⋀^Fin k]→L[ℝ] V) →L[ℝ] (E [⋀^Fin l]→L[ℝ] V)) n
      (fun y ↦ (TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial X V y) →L[ℝ]
        (TangentSpace I y [⋀^Fin l]→L[ℝ] Trivial X V y)) :=
  g.hodgeStar o hkl

/-- **A time-dependent metric**: a metric on the pullback of `TX` along `ℝ × X → X`, with an
orientation of `X` pulled back, has a `C^n` star on `ℝ × X`, in `t` and `x` together. -/
example (g : ContMDiffPseudoRiemannianMetric (𝓘(ℝ, ℝ).prod I) n E
      ((⇑(ContinuousMap.snd : C(ℝ × X, X))) *ᵖ (TangentSpace I : X → Type _)))
    (o : VectorBundleOrientation E (TangentSpace I : X → Type _) (Fin (finrank ℝ E)))
    (hkl : l + k = finrank ℝ E) :
    ContMDiffSection (𝓘(ℝ, ℝ).prod I) ((E [⋀^Fin k]→L[ℝ] V) →L[ℝ] (E [⋀^Fin l]→L[ℝ] V)) n
      (fun b ↦ ((((⇑(ContinuousMap.snd : C(ℝ × X, X))) *ᵖ (TangentSpace I : X → Type _)) b)
          [⋀^Fin k]→L[ℝ] Trivial (ℝ × X) V b) →L[ℝ]
        ((((⇑(ContinuousMap.snd : C(ℝ × X, X))) *ᵖ (TangentSpace I : X → Type _)) b)
          [⋀^Fin l]→L[ℝ] Trivial (ℝ × X) V b)) :=
  g.hodgeStar (o.pullback ContinuousMap.snd) hkl

end HodgeStarSmoothTest
