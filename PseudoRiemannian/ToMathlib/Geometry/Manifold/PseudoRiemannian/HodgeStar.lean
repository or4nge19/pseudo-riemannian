/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.DifferentialForm.Divergence
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.DifferentialForm.OrientationOn
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.DifferentialForm.VolumeDensity
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Metric
public import
  PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap.Wedge
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.HodgeStar

/-!
# The Hodge star of a `C^n` metric on a manifold, twisted and oriented

For a `C^n` pseudo-Riemannian metric `g` on `X`, the Hodge star of forms with values in any vector
bundle `𝒱` is `C^n` as a twisted form (Bourbaki 10.3.3), in the convention of
`DifferentialForm.twistedExtDeriv`: against an orientation `o` of the model carried along the
charts from `x` by the sign of the transition (`PseudoRiemannian.contMDiffAt_hodgeStar_twisted`).
After a `C^n` map of the values `q : 𝒱 → 𝒲` the composite `⋆ ∘ q_*` is `C^n` as well
(`PseudoRiemannian.contMDiffAt_hodgeStar_twisted_comp`). An orientation of `X` gives a `C^n` star
everywhere (`PseudoRiemannian.contMDiff_hodgeStar`). Both
are the tangent case of `Bundle.contMDiffWithinAt_hodgeStar`, since the transported orientation is
constant in the trivialization at `x` (`TangentBundle.mapOrientation_ite`). The orientations are
indexed by `Fin m` with `finrank ℝ E = m`, the index of twisted forms; `m = finrank ℝ E` is the
star's own.

The metric volume form is the twisted top form of the metric volume density
(`PseudoRiemannian.ofDensity_volumeDensity`), so its smoothness is
`DifferentialForm.contMDiffAt_ofDensity` (`PseudoRiemannian.contMDiffAt_volumeForm_twisted`).
The twisted star of a form `F` is the named twisted form `PseudoRiemannian.twistedHodgeStar g hkl F`
(the excitation of Bourbaki 10.3.3): odd in the orientation, `C^n` in the form twisted Stokes asks,
`⋆⋆ = (-1)^(k l + s)`, and the oriented star at an orientation of `X`. Gauss's law holds with no
orientation of `X`: the twisted derivative of `⋆F` integrates to `0` for a compactly supported
`C¹` one-form `F` (`PseudoRiemannian.densityIntegral_twistedExtDeriv_hodgeStar`), the twisted Stokes
formula applied to the twisted star. An orientation of `X` turns the metric volume density into
the metric volume form, a `C^n` top form (`PseudoRiemannian.volumeForm`).

The star theorems ask only `IsManifold I 1 X`, as the metric itself does, and allow corners.
Gauss's law asks what the Stokes formula asks: a Hausdorff manifold of class `C²` without
boundary.

## Implementation notes

`ContMDiffAt.clm_comp_bundle` composes along any base map `b`. Once the first factor fixes
`b = fun y ↦ y`, the source family of the second appears as `E₁ ((fun y ↦ y) m)`, which is no
pattern, and the unifier cannot solve it against `TangentSpace I m [⋀^Fin k]→L[ℝ] 𝒱 m`: name `E₁`,
as `PseudoRiemannian.contMDiffAt_hodgeStar_twisted_comp` does.

A star or a volume on `TangentSpace I y` takes its instances from the expected type, as inside
`TotalSpace.mk'` or under an ascription, or from an orientation indexed by
`Fin (finrank ℝ (TangentSpace I y))`. An orientation typed `Orientation ℝ E (Fin m)` passed first
assigns the instances of the model `E`, and `ContinuousSMul ℝ (TangentSpace I y)` or
`FiniteDimensional ℝ (TangentSpace I y)` then fails; the statements here name the space,
`hodgeStar (E := TangentSpace I y)`, and `Orientation.reindex_finCongr_self` removes the casts of
the index.

## References

* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 10.2.3–10.2.4
  (orientations), 10.3.1–10.3.4 (twisted forms) and 11.3 (Stokes).
* S. Lang, *Fundamentals of Differential Geometry*, Chapter X, §1 and §4, and Chapter XIII, §4.
-/

@[expose] public section

noncomputable section

open Bundle Filter Module Set ContinuousAlternatingMap PseudoInnerProductSpace
open scoped Manifold Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] {n : ℕ∞ω}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {𝒱 : X → Type*} [TopologicalSpace (TotalSpace V 𝒱)] [∀ x, TopologicalSpace (𝒱 x)]
  [∀ x, AddCommGroup (𝒱 x)] [∀ x, Module ℝ (𝒱 x)] [∀ x, IsTopologicalAddGroup (𝒱 x)]
  [∀ x, ContinuousSMul ℝ (𝒱 x)] [FiberBundle V 𝒱] [VectorBundle ℝ V 𝒱] {k l : ℕ}

section Tangent

variable [IsManifold I 1 X] {m : ℕ} [Fact (finrank ℝ E = m)]

/-- **The twisted Hodge star of a `C^n` metric is `C^n`** (Bourbaki 10.3.3), for forms with values
in any vector bundle `𝒱`, in the convention of twisted forms: against an orientation `o` of the
model carried along the charts from `x` by the sign of the transition. -/
theorem PseudoRiemannian.contMDiffAt_hodgeStar_twisted (g : PseudoRiemannianMetric I n X)
    (x : X) (o : Orientation ℝ E (Fin m)) (hkl : l + k = finrank ℝ E) :
    ContMDiffAt I (I.prod 𝓘(ℝ, (E [⋀^Fin k]→L[ℝ] V) →L[ℝ] (E [⋀^Fin l]→L[ℝ] V))) n (fun y ↦
      TotalSpace.mk' ((E [⋀^Fin k]→L[ℝ] V) →L[ℝ] (E [⋀^Fin l]→L[ℝ] V))
        (E := fun y ↦ (TangentSpace I y [⋀^Fin k]→L[ℝ] 𝒱 y) →L[ℝ]
          (TangentSpace I y [⋀^Fin l]→L[ℝ] 𝒱 y)) y
        (letI := g.toPseudoInnerProductSpace y;
          hodgeStar (E := TangentSpace I y) (Orientation.reindex ℝ E
            (finCongr (Fact.out : finrank ℝ E = m).symm)
            (if 0 < (tangentCoordChange I x y y).det then o else -o)) hkl)) x :=
  let _ : ∀ y, PseudoInnerProductSpace ℝ (TangentSpace I y) := g.toPseudoInnerProductSpace
  (Bundle.contMDiffAt_hodgeStar (F := E) (E := TangentSpace I) (V := V) (𝒱 := 𝒱) (n := n)
    (fun y ↦ Orientation.reindex ℝ E (finCongr (Fact.out : finrank ℝ E = m).symm)
      (if 0 < (tangentCoordChange I x y y).det then o else -o)) (x₀ := x)
    (Eventually.of_forall fun _ hy ↦
      ((Trivialization.mapOrientation_reindex _ hy _ _).trans (congrArg _
        (TangentBundle.mapOrientation_ite I hy o))).trans
      ((Trivialization.mapOrientation_reindex _ _ _ _).trans (congrArg _
        (TangentBundle.mapOrientation_ite I _ o))).symm) hkl).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ congrArg (fun ξ ↦ TotalSpace.mk'
      ((E [⋀^Fin k]→L[ℝ] V) →L[ℝ] (E [⋀^Fin l]→L[ℝ] V))
        (E := fun y ↦ (TangentSpace I y [⋀^Fin k]→L[ℝ] 𝒱 y) →L[ℝ]
          (TangentSpace I y [⋀^Fin l]→L[ℝ] 𝒱 y)) y
        (letI := g.toPseudoInnerProductSpace y; hodgeStar (E := TangentSpace I y) ξ hkl))
      (Orientation.reindex_finCongr_self _ _).symm)

/-- **The twisted star after a map of the values is `C^n`**: for a `C^n` bundle map `q : 𝒱 → 𝒲`,
the composite `⋆ ∘ q_*` from `𝒱`-valued `k`-forms to `𝒲`-valued `l`-forms, in the convention of
twisted forms. -/
theorem PseudoRiemannian.contMDiffAt_hodgeStar_twisted_comp {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {𝒲 : X → Type*} [TopologicalSpace (TotalSpace W 𝒲)]
    [∀ x, TopologicalSpace (𝒲 x)] [∀ x, AddCommGroup (𝒲 x)] [∀ x, Module ℝ (𝒲 x)]
    [∀ x, IsTopologicalAddGroup (𝒲 x)] [∀ x, ContinuousSMul ℝ (𝒲 x)] [FiberBundle W 𝒲]
    [VectorBundle ℝ W 𝒲] (g : PseudoRiemannianMetric I n X) (x : X) (o : Orientation ℝ E (Fin m))
    (hkl : l + k = finrank ℝ E) (q : Cₛ^n⟮I; V →L[ℝ] W, fun x : X => 𝒱 x →L[ℝ] 𝒲 x⟯) :
    ContMDiffAt I (I.prod 𝓘(ℝ, (E [⋀^Fin k]→L[ℝ] V) →L[ℝ] (E [⋀^Fin l]→L[ℝ] W))) n (fun y ↦
      TotalSpace.mk' ((E [⋀^Fin k]→L[ℝ] V) →L[ℝ] (E [⋀^Fin l]→L[ℝ] W))
        (E := fun y ↦ (TangentSpace I y [⋀^Fin k]→L[ℝ] 𝒱 y) →L[ℝ]
          (TangentSpace I y [⋀^Fin l]→L[ℝ] 𝒲 y)) y
        ((letI := g.toPseudoInnerProductSpace y;
          (hodgeStar (E := TangentSpace I y) (Orientation.reindex ℝ E
            (finCongr (Fact.out : finrank ℝ E = m).symm)
            (if 0 < (tangentCoordChange I x y y).det then o else -o)) hkl :
              (TangentSpace I y [⋀^Fin k]→L[ℝ] 𝒲 y) →L[ℝ]
                TangentSpace I y [⋀^Fin l]→L[ℝ] 𝒲 y)).comp
          (ContMDiffSection.compContinuousAlternatingMapCLM E (TangentSpace I) (Fin k) q y))) x :=
  (PseudoRiemannian.contMDiffAt_hodgeStar_twisted (𝒱 := 𝒲) (V := W) g x o hkl).clm_comp_bundle
    (E₁ := fun y : X ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] 𝒱 y)
    ((ContMDiffSection.compContinuousAlternatingMapCLM E (TangentSpace I) (Fin k) q).contMDiff x)

/-- **The Hodge star of a `C^n` metric and an orientation of the manifold is `C^n`.** -/
theorem PseudoRiemannian.contMDiff_hodgeStar (g : PseudoRiemannianMetric I n X)
    (o : VectorBundleOrientation E (TangentSpace I : X → Type _) (Fin m))
    (hkl : l + k = finrank ℝ E) :
    ContMDiff I (I.prod 𝓘(ℝ, (E [⋀^Fin k]→L[ℝ] V) →L[ℝ] (E [⋀^Fin l]→L[ℝ] V))) n (fun y ↦
      TotalSpace.mk' ((E [⋀^Fin k]→L[ℝ] V) →L[ℝ] (E [⋀^Fin l]→L[ℝ] V))
        (E := fun y ↦ (TangentSpace I y [⋀^Fin k]→L[ℝ] 𝒱 y) →L[ℝ]
          (TangentSpace I y [⋀^Fin l]→L[ℝ] 𝒱 y)) y
        (letI := g.toPseudoInnerProductSpace y;
          hodgeStar (E := TangentSpace I y) (Orientation.reindex ℝ (TangentSpace I y)
            (finCongr (Fact.out : finrank ℝ E = m).symm) (o y)) hkl)) :=
  let _ : ∀ y, PseudoInnerProductSpace ℝ (TangentSpace I y) := g.toPseudoInnerProductSpace
  fun x ↦ (Bundle.contMDiff_hodgeStar (V := V) (𝒱 := 𝒱) (n := n)
    (VectorBundleOrientation.reindex (finCongr (Fact.out : finrank ℝ E = m).symm) o) hkl
      x).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ congrArg (fun ξ ↦ TotalSpace.mk'
        ((E [⋀^Fin k]→L[ℝ] V) →L[ℝ] (E [⋀^Fin l]→L[ℝ] V))
          (E := fun y ↦ (TangentSpace I y [⋀^Fin k]→L[ℝ] 𝒱 y) →L[ℝ]
            (TangentSpace I y [⋀^Fin l]→L[ℝ] 𝒱 y)) y
          (letI := g.toPseudoInnerProductSpace y; hodgeStar (E := TangentSpace I y) ξ hkl))
        (Orientation.reindex_finCongr_self _ _).symm)

/-- **The metric volume form is the twisted top form of the metric volume density**: at `y` and
against `ξ`, `DifferentialForm.ofDensity` of `Manifold.volumeDensity` is the metric volume form of
`ξ`, reindexed to `Fin m`. -/
theorem PseudoRiemannian.ofDensity_volumeDensity (g : PseudoRiemannianMetric I n X) (y : X)
    (ξ : Orientation ℝ E (Fin m)) :
    DifferentialForm.ofDensity I (Manifold.volumeDensity I g.pseudoInner) y ξ =
      (letI := g.toPseudoInnerProductSpace y;
        (volumeForm (Orientation.reindex ℝ E (finCongr (Fact.out : finrank ℝ E = m).symm) ξ) :
          TangentSpace I y [⋀^Fin (finrank ℝ (TangentSpace I y))]→L[ℝ] ℝ)).domDomCongr
            (finCongr (Fact.out : finrank ℝ E = m)) := by
  have h : finrank ℝ E = m := Fact.out
  subst h
  have h1 : DifferentialForm.ofDensity I (Manifold.volumeDensity I g.pseudoInner) y ξ =
      (letI := g.toPseudoInnerProductSpace y;
        (volumeForm ξ : TangentSpace I y [⋀^Fin (finrank ℝ (TangentSpace I y))]→L[ℝ] ℝ)) :=
    ContinuousAlternatingMap.toAlternatingMap_injective
      (DifferentialForm.toAlternatingMap_ofDensity I _ y ξ)
  exact h1.trans (ContinuousAlternatingMap.ext fun v ↦ (congrArg (fun ζ ↦
    (letI := g.toPseudoInnerProductSpace y;
      (volumeForm ζ : TangentSpace I y [⋀^Fin (finrank ℝ (TangentSpace I y))]→L[ℝ] ℝ)) v)
      (Orientation.reindex_finCongr_self _ ξ).symm))

/-- **The metric volume form of a `C^n` metric is `C^n`** as a twisted form, against an
orientation of the model carried along the charts from `x`: a corollary of
`DifferentialForm.contMDiffAt_ofDensity`. -/
theorem PseudoRiemannian.contMDiffAt_volumeForm_twisted (g : PseudoRiemannianMetric I n X)
    (x : X) (o : Orientation ℝ E (Fin m)) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) n (fun y ↦
      TotalSpace.mk' (E [⋀^Fin m]→L[ℝ] ℝ)
        (E := fun y ↦ TangentSpace I y [⋀^Fin m]→L[ℝ] Trivial X ℝ y) y
        ((letI := g.toPseudoInnerProductSpace y;
          (volumeForm (Orientation.reindex ℝ E (finCongr (Fact.out : finrank ℝ E = m).symm)
            (if 0 < (tangentCoordChange I x y y).det then o else -o)) :
              TangentSpace I y [⋀^Fin (finrank ℝ (TangentSpace I y))]→L[ℝ] ℝ)).domDomCongr
                (finCongr (Fact.out : finrank ℝ E = m)))) x :=
  (DifferentialForm.contMDiffAt_ofDensity I (Manifold.contDiffWithinAt_chartDensity_volumeDensity
    I (g.contMDiff x) (g.nondegenerate x)) o).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ congrArg (TotalSpace.mk' (E [⋀^Fin m]→L[ℝ] ℝ)
        (E := fun y ↦ TangentSpace I y [⋀^Fin m]→L[ℝ] Trivial X ℝ y) y)
          (PseudoRiemannian.ofDensity_volumeDensity g y _).symm)

/-- **The metric volume form of an orientation of `X`**, a `C^n` top form: the twisted top form of
the metric volume density at the orientation (Bourbaki, *Variétés* 10.3.3). At each point it is the
metric volume form of the tangent space (`PseudoRiemannian.ofDensity_volumeDensity`). -/
def PseudoRiemannian.volumeForm (g : PseudoRiemannianMetric I n X)
    (o : VectorBundleOrientation E (TangentSpace I : X → Type _) (Fin m)) :
    DifferentialForm (M := X) I ℝ m n where
  toFun y := DifferentialForm.ofDensity I (Manifold.volumeDensity I g.pseudoInner) y (o y)
  contMDiff_toFun x :=
    (DifferentialForm.contMDiffAt_ofDensity I (Manifold.contDiffWithinAt_chartDensity_volumeDensity
      I (g.contMDiff x) (g.nondegenerate x)) (o x)).congr_of_eventuallyEq
        (((o.isOrientationOn_univ I).eventually_eq I isOpen_univ (mem_univ x)).mono
          fun y hy ↦ congrArg (fun ξ ↦ TotalSpace.mk' (E [⋀^Fin m]→L[ℝ] ℝ)
            (E := fun y ↦ TangentSpace I y [⋀^Fin m]→L[ℝ] Trivial X ℝ y) y
              (DifferentialForm.ofDensity I (Manifold.volumeDensity I g.pseudoInner) y ξ)) hy.symm)

@[simp]
theorem PseudoRiemannian.volumeForm_apply (g : PseudoRiemannianMetric I n X)
    (o : VectorBundleOrientation E (TangentSpace I : X → Type _) (Fin m)) (y : X) :
    PseudoRiemannian.volumeForm g o y =
      DifferentialForm.ofDensity I (Manifold.volumeDensity I g.pseudoInner) y (o y) :=
  rfl

/-- **The twisted Hodge star** of a form `F` with values in `𝒱` (Bourbaki, *Variétés* 10.3.3; the
excitation of a field strength): against an orientation `ξ` of the model, the star of the metric
and `ξ`. It is odd in `ξ` (`PseudoRiemannian.twistedHodgeStar_neg`), a twisted form in the
convention of `DifferentialForm.twistedExtDeriv`, and its value at an orientation of `X` is the
oriented star (`PseudoRiemannian.twistedHodgeStar_orientation`). -/
def PseudoRiemannian.twistedHodgeStar (g : PseudoRiemannianMetric I n X)
    (hkl : l + k = finrank ℝ E) (F : Π x : X, TangentSpace I x [⋀^Fin k]→L[ℝ] 𝒱 x) (x : X)
    (ξ : Orientation ℝ E (Fin m)) : TangentSpace I x [⋀^Fin l]→L[ℝ] 𝒱 x :=
  letI := g.toPseudoInnerProductSpace x
  (hodgeStar (E := TangentSpace I x)
    (Orientation.reindex ℝ E (finCongr (Fact.out : finrank ℝ E = m).symm) ξ) hkl :
      (TangentSpace I x [⋀^Fin k]→L[ℝ] 𝒱 x) →L[ℝ] TangentSpace I x [⋀^Fin l]→L[ℝ] 𝒱 x) (F x)

/-- The twisted star is odd in the orientation. -/
theorem PseudoRiemannian.twistedHodgeStar_neg (g : PseudoRiemannianMetric I n X)
    (hkl : l + k = finrank ℝ E) (F : Π x : X, TangentSpace I x [⋀^Fin k]→L[ℝ] 𝒱 x) (x : X)
    (ξ : Orientation ℝ E (Fin m)) :
    PseudoRiemannian.twistedHodgeStar g hkl F x (-ξ) =
      -PseudoRiemannian.twistedHodgeStar g hkl F x ξ := by
  rw [PseudoRiemannian.twistedHodgeStar, PseudoRiemannian.twistedHodgeStar,
    Orientation.reindex_neg]
  exact congrArg (· (F x)) (letI := g.toPseudoInnerProductSpace x; hodgeStar_neg_orientation _ _)

/-- **`⋆⋆ = (-1)^(k l + s)`** for the twisted star, `s` the index of the metric at `x`: the two
signs of the orientation cancel. -/
theorem PseudoRiemannian.twistedHodgeStar_twistedHodgeStar (g : PseudoRiemannianMetric I n X)
    (hkl : l + k = finrank ℝ E) (hlk : k + l = finrank ℝ E)
    (F : Π x : X, TangentSpace I x [⋀^Fin k]→L[ℝ] 𝒱 x) (x : X) (ξ : Orientation ℝ E (Fin m)) :
    PseudoRiemannian.twistedHodgeStar g hlk
        (fun y ↦ PseudoRiemannian.twistedHodgeStar g hkl F y ξ) x ξ =
      ((-1 : ℝ) ^ (k * l + (letI := g.toPseudoInnerProductSpace x;
        PseudoInnerProductSpace.index (TangentSpace I x)))) • F x := by
  unfold PseudoRiemannian.twistedHodgeStar
  exact (letI := g.toPseudoInnerProductSpace x; hodgeStar_hodgeStar (E := TangentSpace I x)
    (Orientation.reindex ℝ (TangentSpace I x) (finCongr (Fact.out : finrank ℝ E = m).symm) ξ)
      hkl (F x))

/-- **The twisted star of a `C^p` form is `C^p`**, `p ≤ n`, in the form the twisted Stokes formula
asks: against an orientation of the model carried along the charts from `x`. -/
theorem PseudoRiemannian.contMDiffAt_twistedHodgeStar {p : ℕ∞ω} (hp : p ≤ n)
    (g : PseudoRiemannianMetric I n X) (hkl : l + k = finrank ℝ E)
    {F : Π x : X, TangentSpace I x [⋀^Fin k]→L[ℝ] 𝒱 x} {x : X}
    (hF : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] V)) p
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] V) y (F y)) x) (o : Orientation ℝ E (Fin m)) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin l]→L[ℝ] V)) p (fun y ↦
      TotalSpace.mk' (E [⋀^Fin l]→L[ℝ] V) y (PseudoRiemannian.twistedHodgeStar g hkl F y
        (if 0 < (tangentCoordChange I x y y).det then o else -o))) x :=
  ((PseudoRiemannian.contMDiffAt_hodgeStar_twisted (V := V) (𝒱 := 𝒱) g x o hkl).of_le
    hp).clm_bundle_apply hF

end Tangent

/-- **The value of the twisted star at an orientation of `X`** is the oriented star section. -/
theorem PseudoRiemannian.twistedHodgeStar_orientation [IsManifold I 1 X]
    (g : PseudoRiemannianMetric I n X)
    (o : VectorBundleOrientation E (TangentSpace I : X → Type _) (Fin (finrank ℝ E)))
    (hkl : l + k = finrank ℝ E) (F : Π x : X, TangentSpace I x [⋀^Fin k]→L[ℝ] 𝒱 x) (x : X) :
    letI : Fact (finrank ℝ E = finrank ℝ E) := ⟨rfl⟩
    PseudoRiemannian.twistedHodgeStar g hkl F x (o x) =
      g.hodgeStar (V := V) (𝒱 := 𝒱) o hkl x (F x) :=
  rfl

/-- **Gauss's law with no orientation**: for a `C^1` metric and a one-form `F` vanishing off a
compact set and `C^1` on it, on a manifold without boundary, the twisted derivative of the twisted
star of `F` integrates to `0`. -/
theorem PseudoRiemannian.densityIntegral_twistedExtDeriv_hodgeStar [MeasurableSpace E]
    [BorelSpace E] [IsManifold I 2 X] [T2Space X] [BoundarylessManifold I X] {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [Fact (finrank ℝ E = k + 1)] (hn : 1 ≤ n)
    (g : PseudoRiemannianMetric I n X)
    (F : Π x : X, TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial X W x) {K : Set X} (hK : IsCompact K)
    (hFK : ∀ x ∉ K, F x = 0)
    (hF : ∀ x ∈ K, ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] W)) 1
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] W) y (F y)) x)
    (o : X → Orientation ℝ E (Fin (k + 1))) :
    Manifold.densityIntegral I (DifferentialForm.orientedDensity I o fun x ↦
      DifferentialForm.twistedExtDeriv I (PseudoRiemannian.twistedHodgeStar g
        (Fact.out : finrank ℝ E = k + 1).symm F) x (o x)) = 0 :=
  DifferentialForm.densityIntegral_twistedExtDeriv_eq_zero I
    (PseudoRiemannian.twistedHodgeStar_neg g _ F) hK
    (fun x hx ↦ funext fun ξ ↦ by
      rw [PseudoRiemannian.twistedHodgeStar, hFK x hx, _root_.map_zero]
      rfl)
    (fun x hx ↦ ⟨o x, PseudoRiemannian.contMDiffAt_twistedHodgeStar hn g _ (hF x hx) (o x)⟩) o
