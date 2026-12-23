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
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.HodgeStar

/-!
# The Hodge star of a `C^n` metric on a manifold, twisted and oriented

For a `C^n` pseudo-Riemannian metric `g` on `X`, the Hodge star of forms with values in any vector
bundle `𝒱` is `C^n` as a twisted form (Bourbaki 10.3.3), in the convention of
`DifferentialForm.twistedExtDeriv`: against an orientation `o` of the model carried along the
charts from `x` by the sign of the transition (`PseudoRiemannian.contMDiffAt_hodgeStar_twisted`).
An orientation of `X` gives a `C^n` star everywhere (`PseudoRiemannian.contMDiff_hodgeStar`). Both
are the tangent case of `Bundle.contMDiffWithinAt_hodgeStar`, since the transported orientation is
constant in the trivialization at `x` (`TangentBundle.mapOrientation_ite`). The orientations are
indexed by `Fin m` with `finrank ℝ E = m`, the index of twisted forms; `m = finrank ℝ E` is the
star's own.

The metric volume form is the twisted top form of the metric volume density
(`PseudoRiemannian.ofDensity_volumeDensity`), so its smoothness is
`DifferentialForm.contMDiffAt_ofDensity` (`PseudoRiemannian.contMDiffAt_volumeForm_twisted`).
Gauss's law holds with no orientation of `X`: the twisted derivative of `⋆F` integrates to `0`
for a compactly supported `C¹` form `F`
(`PseudoRiemannian.densityIntegral_twistedExtDeriv_hodgeStar`), the twisted Stokes formula applied
to the twisted star. Only `IsManifold I 1 X` is asked, as by the
metric itself; the manifold may have corners.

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

/-- Reindexing an orientation along `finCongr` of an equation between two spellings of one number
is the identity; on a tangent space it removes `VectorBundle.finrank_eq`. -/
theorem Orientation.reindex_finCongr_self {R M : Type*} [CommSemiring R] [PartialOrder R]
    [IsStrictOrderedRing R] [AddCommMonoid M] [Module R M] {d : ℕ} (h : d = d)
    (o : Orientation R M (Fin d)) : Orientation.reindex R M (finCongr h) o = o := by
  rw [finCongr_refl, Orientation.reindex_refl, Equiv.refl_apply]

section Tangent

variable [IsManifold I 1 X] {m : ℕ} [Fact (finrank ℝ E = m)]

/-- **The orientation carried from `x` reads as itself** in the tangent trivialization at `x`. -/
theorem TangentBundle.mapOrientation_ite {x y : X}
    (hy : y ∈ (trivializationAt E (TangentSpace I) x).baseSet) (o : Orientation ℝ E (Fin m)) :
    (trivializationAt E (TangentSpace I) x).mapOrientation (Fin m) hy
      (if 0 < (tangentCoordChange I x y y).det then o else -o) = o := by
  have hmem : y ∈ (extChartAt I x).source ∩ (extChartAt I y).source :=
    ⟨by rw [extChartAt_source]; exact hy, mem_extChartAt_source y⟩
  have hsame : 0 < (tangentCoordChange I x y y).det ↔ 0 < (tangentCoordChange I y x y).det := by
    rw [← sign_eq_one_iff, ← sign_eq_one_iff, Manifold.sign_det_tangentCoordChange_comm I hmem]
  have hmap (ξ : Orientation ℝ E (Fin m)) :
      (trivializationAt E (TangentSpace I) x).mapOrientation (Fin m) hy ξ =
        if 0 < (tangentCoordChange I y x y).det then ξ else -ξ :=
    (Orientation.map_eq_ite (M := E) ξ ((trivializationAt E (TangentSpace I) x).linearEquivAt ℝ y
      hy : E ≃ₗ[ℝ] E) ((Fintype.card_fin m).trans (Fact.out : finrank ℝ E = m).symm)).trans
        (if_congr (iff_of_eq (congrArg (0 < ·) (congrArg LinearMap.det (LinearMap.ext fun v ↦
          congrFun (TangentBundle.coe_linearEquivAt_trivializationAt I hy) v)))) rfl rfl)
  refine (hmap _).trans ?_
  by_cases h : 0 < (tangentCoordChange I x y y).det
  · exact (ite_eq_left (hsame.1 h)).trans (ite_eq_left h)
  · exact (ite_eq_right (mt hsame.2 h)).trans ((congrArg Neg.neg (ite_eq_right h)).trans
      (neg_neg o))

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
        (TangentBundle.mapOrientation_ite hy o))).trans
      ((Trivialization.mapOrientation_reindex _ _ _ _).trans (congrArg _
        (TangentBundle.mapOrientation_ite _ o))).symm) hkl).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ congrArg (fun ξ ↦ TotalSpace.mk'
      ((E [⋀^Fin k]→L[ℝ] V) →L[ℝ] (E [⋀^Fin l]→L[ℝ] V))
        (E := fun y ↦ (TangentSpace I y [⋀^Fin k]→L[ℝ] 𝒱 y) →L[ℝ]
          (TangentSpace I y [⋀^Fin l]→L[ℝ] 𝒱 y)) y
        (letI := g.toPseudoInnerProductSpace y; hodgeStar (E := TangentSpace I y) ξ hkl))
      (Orientation.reindex_finCongr_self _ _).symm)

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

end Tangent

/-- **Gauss's law with no orientation**: for a `C^1` metric and a form `F` vanishing off a compact
set and `C^1` on it, on a manifold without boundary, the twisted derivative of the twisted form
`ξ ↦ ⋆_ξ F` integrates to `0`. -/
theorem PseudoRiemannian.densityIntegral_twistedExtDeriv_hodgeStar [MeasurableSpace E]
    [BorelSpace E] [IsManifold I 2 X] [T2Space X] [BoundarylessManifold I X] {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {j : ℕ} [Fact (finrank ℝ E = k + 1)] (hn : 1 ≤ n)
    (g : PseudoRiemannianMetric I n X) (hkj : k + j = finrank ℝ E)
    (F : Π x : X, TangentSpace I x [⋀^Fin j]→L[ℝ] Trivial X W x) {K : Set X} (hK : IsCompact K)
    (hFK : ∀ x ∉ K, F x = 0)
    (hF : ∀ x ∈ K, ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin j]→L[ℝ] W)) 1
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin j]→L[ℝ] W) y (F y)) x)
    (o : X → Orientation ℝ E (Fin (k + 1))) :
    Manifold.densityIntegral I (DifferentialForm.orientedDensity I o fun x ↦
      DifferentialForm.twistedExtDeriv I (fun y ξ ↦ (letI := g.toPseudoInnerProductSpace y;
        (hodgeStar (Orientation.reindex ℝ E (finCongr (Fact.out : finrank ℝ E = k + 1).symm) ξ)
          hkj : (TangentSpace I y [⋀^Fin j]→L[ℝ] Trivial X W y) →L[ℝ]
            TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial X W y)) (F y)) x (o x)) = 0 := by
  refine DifferentialForm.densityIntegral_twistedExtDeriv_eq_zero I (fun y ξ ↦ ?_) hK
    (fun x hx ↦ funext fun ξ ↦ (congrArg _ (hFK x hx)).trans (map_zero _))
    (fun x hx ↦ ⟨o x, ((PseudoRiemannian.contMDiffAt_hodgeStar_twisted (𝒱 := Trivial X W)
      (V := W) g x (o x) hkj).of_le hn).clm_bundle_apply (hF x hx)⟩) o
  have h : (letI := g.toPseudoInnerProductSpace y;
      (hodgeStar (Orientation.reindex ℝ E (finCongr (Fact.out : finrank ℝ E = k + 1).symm) (-ξ))
        hkj : (TangentSpace I y [⋀^Fin j]→L[ℝ] Trivial X W y) →L[ℝ]
          TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial X W y)) =
      -(letI := g.toPseudoInnerProductSpace y;
        (hodgeStar (Orientation.reindex ℝ E (finCongr (Fact.out : finrank ℝ E = k + 1).symm) ξ)
          hkj : (TangentSpace I y [⋀^Fin j]→L[ℝ] Trivial X W y) →L[ℝ]
            TangentSpace I y [⋀^Fin k]→L[ℝ] Trivial X W y)) := by
    rw [Orientation.reindex_neg]
    exact (letI := g.toPseudoInnerProductSpace y; hodgeStar_neg_orientation _ _)
  exact congrArg (· (F y)) h
