/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.LeviCivitaVariation
public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo.Perturbation
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Hessian
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.MFDeriv.VectorValued
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.HomInverse
public import PseudoRiemannian.ToMathlib.Topology.VectorBundle.Hom

/-!
# First variation of the Levi-Civita connection, curvature and scalar curvature

Let `∇` be the Levi-Civita connection of the metric `g`, of any signature and dimension, and `h` a
symmetric field of bilinear forms. For `s` near `0` the form `g + s h` is nondegenerate at each
point (`PseudoInnerProductSpace.eventually_isInvertible_flatEquiv_add_smul`). Let `∇ˢ` be
connections that are Levi-Civita for `g + s h` near a point `x`, for `s` near `0`: torsion-free with
`∇ˢ (g + s h) = 0` there. With `Dˢ = ∇ˢ - ∇` (`CovariantDerivative.difference`) and
`δΓ = cov.leviCivitaVariation h`, the Koszul identity `(1 + s ♯h) Dˢ = s δΓ` holds exactly, so
`d/ds Dˢ(X, Y) = δΓ(X, Y)` at `s = 0` (Besse 1.174(a)). From it follow the first variations of
the curvature tensor, of Ricci (the Palatini identity), of its metric trace, and of the scalar
curvature `tr ((g + s h)⁻¹ ∘ Ricˢ)` of `g + s h`; all are `HasDerivAt` in `s` at `s = 0`, at a
fixed point and for fixed tangent vectors.

Conversely, a symmetric `D` with `(1 + s ♯h) D = s δΓ` makes `∇ + D` Levi-Civita for `g + s h`,
and `leviCivitaDifference h s = s (1 + s ♯h)⁻¹ δΓ` cut off by a bump function gives such a family
for every `h` that is `C²` and symmetric near `x`, so the family hypothesis is never vacuous.

## Main definitions

* `CovariantDerivative.leviCivitaDifference`: `Dˢ = s (1 + s ♯h)⁻¹ δΓ`.
* `CovariantDerivative.leviCivitaFamily`: a family of Levi-Civita connections of `g + s h` near
  `x`, chosen by `Classical.choose`; the constant family `∇` when no such family exists.

## Main statements

* `CovariantDerivative.IsPseudoMetricCompatible.homBundle_flatEquiv_add_smul`: `∇(g + s h) = s ∇h`.
* `CovariantDerivative.IsPseudoMetricCompatible.difference_add_smul_sharpL_eq`: the exact
  **Koszul identity** `(1 + s ♯h) Dˢ = s δΓ`, and its converse
  `IsPseudoMetricCompatible.homBundle_flatEquiv_add_smul_eq_zero`.
* `CovariantDerivative.IsPseudoLeviCivitaConnection.exists_leviCivita_family`: the Levi-Civita
  connections of `g + s h` exist near `x`.
* `CovariantDerivative.IsPseudoLeviCivitaConnection.hasDerivAt_difference`: the first variation of
  the Levi-Civita connection; `hasDerivAt_curvatureTensor`, `hasDerivAt_ricci` (the **Palatini
  identity**), `hasDerivAt_metricTrace_ricci` and `hasDerivAt_scalarCurvature` for curvature,
  along any family satisfying the hypothesis above.
* `CovariantDerivative.IsPseudoLeviCivitaConnection.hasDerivAt_difference_add_smul`,
  `hasDerivAt_curvatureTensor_add_smul`, `hasDerivAt_ricci_add_smul`,
  `hasDerivAt_metricTrace_ricci_add_smul`, `hasDerivAt_scalarCurvature_add_smul`: the same along
  `leviCivitaFamily`, for every `h` that is `C²` and symmetric near `x`.

## Implementation notes

`hasDerivAt_scalarCurvature` differentiates `s ↦ tr ((g + s h)⁻¹ ∘ Ricˢ_x)`, since `g + s h` is a
field of forms, not the metric of the bundle; it is the scalar curvature of `g + s h` once that
form is installed as the metric
(`Bundle.ContMDiffPseudoRiemannianMetric.scalarCurvature_eq_trace_inverse_comp_ricci`). The
derivatives are proved by exact first-order expansions with continuous remainders
(Carathéodory's criterion, `hasDerivAt_of_eventuallyEq_add_sub_smul`); no volume or integral is
involved.

## References

* Arthur L. Besse, *Einstein Manifolds*, Springer (1987), 1.174.
* Peter Topping, *Lectures on the Ricci flow*, LMS Lecture Note Series 325 (2006).
* Shlomo Sternberg, *Semi-Riemann Geometry and General Relativity*, lecture notes (2003).

## Tags

first variation, Levi-Civita connection, Palatini identity, scalar curvature
-/

public section

open Bundle FiberBundle Filter Set PseudoInnerProductSpace
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov cov' : CovariantDerivative I E (TangentSpace I : M → Type _)}
  {h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}

/-- Local notation for a field of bilinear forms, seen as a section of `Hom(TM, Hom(TM, ℝ))`. -/
local notation "TB% " h => fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
  (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (h y)

omit [IsManifold I 2 M] [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)] in
/-- The metric, read as the field of real bilinear maps `♭`, is the field `pseudoInnerSL`. -/
theorem flatEquiv_section_eq_pseudoInnerSL :
    (fun z : M ↦ ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I z)).symm :
      TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)) =
      fun z ↦ (pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I z)) :=
  funext fun _ ↦ coe_flatEquiv

omit [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
/-- The metric, read as the field of real bilinear maps `♭`, is a differentiable section. -/
theorem mdifferentiableAt_flatEquiv (y : M) :
    MDiffAt (fun z : M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) z
      ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I z)).symm : TangentSpace I z →L[ℝ]
        TangentSpace I z →L[ℝ] ℝ)) y := by
  simp_rw [coe_flatEquiv]
  exact mdifferentiableAt_pseudoInnerSL y

/-- The derivative of a perturbed metric for a metric connection: `∇(g + s h) = s ∇h` at a
point where `h` is differentiable. -/
theorem IsPseudoMetricCompatible.homBundle_flatEquiv_add_smul
    (hcov : cov.IsPseudoMetricCompatible) {y : M}
    (hh : MDiffAt (TB% h) y) (s : ℝ) :
    cov.homBundle (cov.homBundle (trivial I M ℝ))
        (fun z ↦ ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I z)).symm :
          TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) + s • h z) y =
      s • cov.homBundle (cov.homBundle (trivial I M ℝ)) h y := by
  have hg := mdifferentiableAt_flatEquiv (I := I) y
  have hsh : MDiffAt (TB% (s • h)) y := mdifferentiableAt_const.smul_section hh
  have hadd := (cov.homBundle (cov.homBundle (trivial I M ℝ))).isCovariantDerivativeOnUniv.add
    hg hsh
  have hsmul :=
    (cov.homBundle (cov.homBundle (trivial I M ℝ))).isCovariantDerivativeOnUniv.smul_const s hh
  have hpar := hcov.homBundle_pseudoInnerSL y
  rw [← flatEquiv_section_eq_pseudoInnerSL] at hpar
  change cov.homBundle (cov.homBundle (trivial I M ℝ))
    ((fun z ↦ ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I z)).symm :
      TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)) + s • h) y = _
  rw [hadd, hsmul, hpar, zero_add]

/-- The Koszul identity for a perturbed metric: if `∇` is a metric connection, torsion-free at
`y`, and `∇'` is torsion-free at `y` and makes `g + s h` parallel at `y`, then the difference
`D = ∇' - ∇` satisfies `D(X, Y) + s ♯h(D(X, Y), ·) = s δΓ(X, Y)` exactly, i.e.
`(1 + s ♯h) D = s δΓ`, in every signature. -/
theorem IsPseudoMetricCompatible.difference_add_smul_sharpL_eq
    (hcov : cov.IsPseudoMetricCompatible) {y : M}
    (hT : cov.torsion y = 0) (hT' : cov'.torsion y = 0) {s : ℝ}
    (hpar : cov'.homBundle (cov'.homBundle (trivial I M ℝ))
      (fun z ↦ ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I z)).symm :
        TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) + s • h z) y = 0)
    (hh : MDiffAt (TB% h) y) (hsymm : ∀ a b, h y a b = h y b a) (X Y : TangentSpace I y) :
    cov'.difference cov y Y X + s • sharpL (TangentSpace I y) (h y (cov'.difference cov y Y X)) =
      s • cov.leviCivitaVariation h y Y X := by
  have hg := mdifferentiableAt_flatEquiv (I := I) y
  have hsh : MDiffAt (TB% (s • h)) y := mdifferentiableAt_const.smul_section hh
  have hB := mdifferentiableAt_add_section hg hsh
  have hBsymm : ∀ a b, (((PseudoInnerProductSpace.sharpEquiv (TangentSpace I y)).symm :
      TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) + s • h y) a b =
      (((PseudoInnerProductSpace.sharpEquiv (TangentSpace I y)).symm :
        TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) + s • h y) b a := fun a b ↦ by
    simp [real_pseudoInner_comm b a, hsymm a b]
  have hK := cov.apply_difference_eq_koszul cov' (B :=
    fun z ↦ ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I z)).symm :
    TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) + s • h z) hB hBsymm hpar
    (by rw [hT, hT']) X Y
  rw [hcov.homBundle_flatEquiv_add_smul hh] at hK
  refine sub_eq_zero.mp (eq_zero_of_pseudoInner_eq_zero (𝕜 := ℝ) fun w ↦ ?_)
  have hδ := inner_leviCivitaVariation (cov := cov) h y X Y w
  simp only [smul_apply, smul_eq_mul, add_apply, coe_flatEquiv_apply] at hK
  rw [pseudoInner_sub_left, pseudoInner_add_left,
    real_pseudoInner_smul_left, real_pseudoInner_smul_left,
    pseudoInner_sharpL_left, hδ]
  linear_combination hK w

/-- The converse of the Koszul identity for a perturbed metric: if `∇` is a metric connection,
`h` is symmetric near `y` and differentiable at `y`, and the difference `D = ∇' - ∇` satisfies
`(1 + s ♯h) D = s δΓ` at `y`, then `∇'` makes `g + s h` parallel at `y`, in every signature
(`homBundle_bilin_eq_zero_of_koszul`). -/
theorem IsPseudoMetricCompatible.homBundle_flatEquiv_add_smul_eq_zero
    (hcov : cov.IsPseudoMetricCompatible)
    {y : M} {s : ℝ} (hh : MDiffAt (TB% h) y) (hsymm : ∀ᶠ z in 𝓝 y, ∀ a b, h z a b = h z b a)
    (hD : ∀ X Y : TangentSpace I y, cov'.difference cov y Y X +
      s • sharpL (TangentSpace I y) (h y (cov'.difference cov y Y X)) =
        s • cov.leviCivitaVariation h y Y X) :
    cov'.homBundle (cov'.homBundle (trivial I M ℝ))
      (fun z ↦ ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I z)).symm :
        TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) + s • h z) y = 0 := by
  have hg := mdifferentiableAt_flatEquiv (I := I) y
  have hsh : MDiffAt (TB% (s • h)) y := mdifferentiableAt_const.smul_section hh
  refine cov.homBundle_bilin_eq_zero_of_koszul cov' (mdifferentiableAt_add_section hg hsh) ?_
    fun u v w ↦ ?_
  · filter_upwards [hsymm] with z hz a b
    simp [real_pseudoInner_comm b a, hz a b]
  · rw [hcov.homBundle_flatEquiv_add_smul hh]
    have hδ := inner_leviCivitaVariation (cov := cov) h y u v w
    have hDw := congrArg (fun z ↦ pseudoInner ℝ z w) (hD u v)
    simp only [pseudoInner_add_left, real_pseudoInner_smul_left,
      pseudoInner_sharpL_left, hδ] at hDw
    simp only [smul_apply, smul_eq_mul, add_apply, coe_flatEquiv_apply]
    linear_combination hDw

@[expose] public section

variable (cov) in
/-- The _difference of the Levi-Civita connections of `g + s h` and `g`_:
`Dˢ = s (1 + s ♯h)⁻¹ δΓ`, in the slot order of `CovariantDerivative.difference`. Where
`1 + s ♯h` is invertible it solves the Koszul identity `(1 + s ♯h) Dˢ = s δΓ`
(`leviCivitaDifference_add_smul_sharpL`), which every connection Levi-Civita for `g + s h` satisfies
(`IsPseudoMetricCompatible.difference_add_smul_sharpL_eq`), and `∇ + Dˢ` is Levi-Civita for
`g + s h` (`IsPseudoLeviCivitaConnection.leviCivita_of_difference_eq`). -/
noncomputable def leviCivitaDifference
    (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (s : ℝ) (y : M) :
    TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y :=
  (ContinuousLinearMap.postcomp (TangentSpace I y)
    (s • (ContinuousLinearMap.id ℝ (TangentSpace I y) +
      s • (sharpL (TangentSpace I y)).comp (h y)).inverse)).comp (cov.leviCivitaVariation h y)

end

omit [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)] in
/-- `Dˢ(X, Y) = s (1 + s ♯h)⁻¹ δΓ(X, Y)`. -/
theorem leviCivitaDifference_apply (s : ℝ) (y : M) (X Y : TangentSpace I y) :
    cov.leviCivitaDifference h s y Y X = s • (ContinuousLinearMap.id ℝ (TangentSpace I y) +
      s • (sharpL (TangentSpace I y)).comp (h y)).inverse (cov.leviCivitaVariation h y Y X) :=
  rfl

omit [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)] in
/-- `Dˢ` solves the Koszul identity `(1 + s ♯h) Dˢ = s δΓ` where `1 + s ♯h` is invertible. -/
theorem leviCivitaDifference_add_smul_sharpL {s : ℝ} {y : M}
    (hinv : (ContinuousLinearMap.id ℝ (TangentSpace I y) +
      s • (sharpL (TangentSpace I y)).comp (h y)).IsInvertible) (X Y : TangentSpace I y) :
    cov.leviCivitaDifference h s y Y X +
        s • sharpL (TangentSpace I y) (h y (cov.leviCivitaDifference h s y Y X)) =
      s • cov.leviCivitaVariation h y Y X := by
  have hP := hinv.self_apply_inverse (cov.leviCivitaVariation h y Y X)
  simp only [add_apply, ContinuousLinearMap.id_apply, smul_apply,
    ContinuousLinearMap.comp_apply] at hP
  simp only [leviCivitaDifference_apply, map_smul]
  linear_combination (norm := module) s • hP

omit [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)] in
/-- `Dˢ` is symmetric when `h` is symmetric near the point, since `δΓ` is. -/
theorem leviCivitaDifference_comm {y : M} (hh : MDiffAt (TB% h) y)
    (hsymm : ∀ᶠ z in 𝓝 y, ∀ a b, h z a b = h z b a) (s : ℝ) (X Y : TangentSpace I y) :
    cov.leviCivitaDifference h s y Y X = cov.leviCivitaDifference h s y X Y := by
  rw [leviCivitaDifference_apply, leviCivitaDifference_apply, leviCivitaVariation_comm hh hsymm]

/-- `1 + s ♯h` is a `C¹` field of endomorphisms where `h` is `C¹`. -/
theorem contMDiffOn_id_add_smul_sharpL_comp (s : ℝ) {U : Set M} (hU : IsOpen U)
    (hh : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1 (TB% h) U) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1 (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y) y
      (ContinuousLinearMap.id ℝ (TangentSpace I y) +
        s • (sharpL (TangentSpace I y)).comp (h y))) U := by
  refine contMDiffOn_hom_section_of_apply (m := 1) hU fun s' hs' _ σ hσ ↦ ?_
  have hhσ := (hh.mono hs').clm_bundle_apply hσ
  exact (hσ.add_section (hhσ.sharpL_bundle.const_smul_section (a := s))).congr fun y _ ↦ rfl

/-- `1 + s ♯h`, invertible at `x` and with `h` `C¹` near `x`, is invertible near `x`. -/
theorem eventually_isInvertible_id_add_smul_sharpL_comp {s : ℝ} {x : M}
    (hh : ∀ᶠ y in 𝓝 x, ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1 (TB% h) y)
    (hinv : (ContinuousLinearMap.id ℝ (TangentSpace I x) +
      s • (sharpL (TangentSpace I x)).comp (h x)).IsInvertible) :
    ∀ᶠ y in 𝓝 x, (ContinuousLinearMap.id ℝ (TangentSpace I y) +
      s • (sharpL (TangentSpace I y)).comp (h y)).IsInvertible := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨U, hUp, hU, hxU⟩ := eventually_nhds_iff.mp hh
  exact (((contMDiffOn_id_add_smul_sharpL_comp s hU fun y hy ↦ (hUp y hy).contMDiffWithinAt) x
    hxU).contMDiffAt (hU.mem_nhds hxU)).continuousAt.eventually_isInvertible_clm_bundle hinv

/-- The Levi-Civita hypothesis on a family of connections, at a point, gives the Koszul identity
`Dˢ = s (1 + s ♯h)⁻¹ δΓ` for `s` near `0`, with `(1 + s ♯h)⁻¹` continuous at `0`. -/
theorem IsPseudoLeviCivitaConnection.eventually_difference_eq_smul
    (hcov : cov.IsPseudoLeviCivitaConnection)
    {covs : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)} {x : M}
    (hh : MDiffAt (TB% h) x) (hsymm : ∀ a b, h x a b = h x b a)
    (hcovs : ∀ᶠ s in 𝓝 (0 : ℝ), (covs s).torsion x = 0 ∧
      (covs s).homBundle ((covs s).homBundle (trivial I M ℝ))
        (fun z ↦ ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I z)).symm :
          TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) + s • h z) x = 0) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ X Y : TangentSpace I x, (covs s).difference cov x Y X =
      s • (ContinuousLinearMap.id ℝ (TangentSpace I x) +
        s • (sharpL (TangentSpace I x)).comp (h x)).inverse (cov.leviCivitaVariation h x Y X) := by
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  let P : ℝ → TangentSpace I x →L[ℝ] TangentSpace I x := fun s ↦
    ContinuousLinearMap.id ℝ (TangentSpace I x) + s • (sharpL (TangentSpace I x)).comp (h x)
  have hP : Continuous P := continuous_const.add (continuous_id.smul continuous_const)
  have hP0 : (P 0).IsInvertible := by
    simp only [P, zero_smul, add_zero]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  filter_upwards [hcovs, hP.continuousAt.eventually hP0.eventually_nhds_of_finiteDimensional]
    with s hs hinv X Y
  have hK := hcov.isPseudoMetricCompatible.difference_add_smul_sharpL_eq
    (congrFun hcov.torsion x) hs.1
    hs.2 hh hsymm X Y
  have hPD : P s ((covs s).difference cov x Y X) = s • cov.leviCivitaVariation h x Y X := by
    simpa [P] using hK
  rw [← map_smul, ← hPD, hinv.inverse_apply_self]

/-- The first variation of the Levi-Civita connection (Besse 1.174(a)): if `∇` is a Levi-Civita
connection of `g`, `h` is symmetric at `x` and differentiable there, and `∇ˢ` is torsion-free and
makes `g + s h` parallel at `x` for `s` near `0`, then
`d/ds (∇ˢ_X Y - ∇_X Y) = δΓ(X, Y) = ½ ♯((∇_X h)(Y, ·) + (∇_Y h)(X, ·) - (∇_· h)(X, Y))` at
`s = 0`, in every signature. Such a family exists for every `h` that is `C²` and symmetric near `x`
(`IsPseudoLeviCivitaConnection.exists_leviCivita_family`); `hasDerivAt_difference_add_smul` is the
form along `leviCivitaFamily`. -/
theorem IsPseudoLeviCivitaConnection.hasDerivAt_difference (hcov : cov.IsPseudoLeviCivitaConnection)
    {covs : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)} {x : M}
    (hh : MDiffAt (TB% h) x) (hsymm : ∀ a b, h x a b = h x b a)
    (hcovs : ∀ᶠ s in 𝓝 (0 : ℝ), (covs s).torsion x = 0 ∧
      (covs s).homBundle ((covs s).homBundle (trivial I M ℝ))
        (fun z ↦ ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I z)).symm :
          TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) + s • h z) x = 0)
    (X Y : TangentSpace I x) :
    HasDerivAt (fun s ↦ (covs s).difference cov x Y X) (cov.leviCivitaVariation h x Y X) 0 := by
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  let P : ℝ → TangentSpace I x →L[ℝ] TangentSpace I x := fun s ↦
    ContinuousLinearMap.id ℝ (TangentSpace I x) + s • (sharpL (TangentSpace I x)).comp (h x)
  have hP : Continuous P := continuous_const.add (continuous_id.smul continuous_const)
  have hP0 : (P 0).IsInvertible := by
    simp only [P, zero_smul, add_zero]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  let φ : ℝ → TangentSpace I x := fun s ↦ (P s).inverse (cov.leviCivitaVariation h x Y X)
  have hφ : ContinuousAt φ 0 :=
    (hP.continuousAt.inverse_of_finiteDimensional hP0).clm_apply_of_finiteDimensional
      continuousAt_const
  have hφ0 : φ 0 = cov.leviCivitaVariation h x Y X := by
    simp [φ, P]
  rw [← hφ0]
  refine hasDerivAt_of_eventuallyEq_add_sub_smul hφ ?_
  have hD := hcov.eventually_difference_eq_smul hh hsymm hcovs
  have hD0 := hD.self_of_nhds X Y
  rw [zero_smul] at hD0
  filter_upwards [hD] with s hs
  rw [hs X Y, hD0, zero_add, sub_zero]

section Curvature

variable [T2Space M] [IsManifold I 3 M] [ContMDiffCovariantDerivative cov 1]
  {covs : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  [∀ s, ContMDiffCovariantDerivative (covs s) 1] {x : M}

/-- The Koszul identity differentiated: with the hypotheses of the first variation holding on a
neighbourhood of `x`, `(1 + s ♯h)(∇_u Dˢ)(v, w) = s ((∇_u δΓ)(v, w) - ♯((∇_u h)(Dˢ(v, w), ·)))` at
`x` for `s` near `0`; so `∇Dˢ = s (1 + s ♯h)⁻¹ (∇δΓ - ♯ ∇h(Dˢ, ·))`. -/
theorem IsPseudoLeviCivitaConnection.eventually_homBundle_difference_eq_smul
    (hcov : cov.IsPseudoLeviCivitaConnection)
    (hh : ∀ᶠ y in 𝓝 x, ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h) y)
    (hsymm : ∀ᶠ y in 𝓝 x, ∀ a b, h y a b = h y b a)
    (hcovs : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ᶠ y in 𝓝 x, (covs s).torsion y = 0 ∧
      (covs s).homBundle ((covs s).homBundle (trivial I M ℝ))
        (fun z ↦ ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I z)).symm :
          TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) + s • h z) y = 0) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ u v w : TangentSpace I x,
      cov.homBundle (cov.homBundle cov) ((covs s).difference cov) x u w v =
        s • (ContinuousLinearMap.id ℝ (TangentSpace I x) +
          s • (sharpL (TangentSpace I x)).comp (h x)).inverse
          (cov.homBundle (cov.homBundle cov) (cov.leviCivitaVariation h) x u w v -
            sharpL (TangentSpace I x) (cov.homBundle (cov.homBundle (trivial I M ℝ)) h x u
              ((covs s).difference cov x w v))) := by
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  let P : ℝ → TangentSpace I x →L[ℝ] TangentSpace I x := fun s ↦
    ContinuousLinearMap.id ℝ (TangentSpace I x) + s • (sharpL (TangentSpace I x)).comp (h x)
  have hP : Continuous P := continuous_const.add (continuous_id.smul continuous_const)
  have hP0 : (P 0).IsInvertible := by
    simp only [P, zero_smul, add_zero]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  have hhx : MDiffAt (TB% h) x := hh.self_of_nhds.mdifferentiableAt (by norm_num)
  have hδ : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E)
      (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y) y
      (cov.leviCivitaVariation h y)) x :=
    (cov.contMDiffAt_leviCivitaVariation hh hsymm).mdifferentiableAt one_ne_zero
  filter_upwards [hcovs, hP.continuousAt.eventually hP0.eventually_nhds_of_finiteDimensional]
    with s hs hinv u v w
  set D := (covs s).difference cov
  have hD : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E)
      (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y) y (D y)) x :=
    (covs s).mdifferentiableAt_difference cov x
  have hv := mdifferentiableAt_extend I E v
  have hw := mdifferentiableAt_extend I E w
  set W : Π y : M, TangentSpace I y := fun y ↦ D y (extend E w y) (extend E v y)
  set Z : Π y : M, TangentSpace I y := fun y ↦ cov.leviCivitaVariation h y (extend E w y)
    (extend E v y)
  have hW : MDiffAt (T% W) x := hD.clm_bundle_apply₂ hw hv
  have hZ : MDiffAt (T% Z) x := hδ.clm_bundle_apply₂ hw hv
  have hhW : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun y ↦ TangentSpace I y →L[ℝ] ℝ) y (h y (W y))) x := hhx.clm_bundle_apply hW
  have hsW : MDiffAt (T% fun y ↦ sharpL (TangentSpace I y) (h y (W y))) x := hhW.sharpL_bundle
  have hsW' : MDiffAt (T% (s • fun y ↦ sharpL (TangentSpace I y) (h y (W y)))) x :=
    mdifferentiableAt_const.smul_section hsW
  have hLHS := mdifferentiableAt_add_section hW hsW'
  have hsZ : MDiffAt (T% (s • Z)) x := mdifferentiableAt_const.smul_section hZ
  -- The Koszul identity holds near `x`; differentiate it along `u`.
  have hnear : cov (W + s • fun y ↦ sharpL (TangentSpace I y) (h y (W y))) x =
      cov (s • Z) x := by
    apply cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hLHS hsZ univ_mem
    filter_upwards [hs, hh, hsymm] with y hy hhy hsy
    exact hcov.isPseudoMetricCompatible.difference_add_smul_sharpL_eq (congrFun hcov.torsion y) hy.1
      hy.2 (hhy.mdifferentiableAt (by norm_num)) hsy _ _
  have hu := congrArg (fun L ↦ L u) hnear
  rw [cov.isCovariantDerivativeOnUniv.add hW hsW', cov.isCovariantDerivativeOnUniv.smul_const s hsW,
    cov.isCovariantDerivativeOnUniv.smul_const s hZ, add_apply, smul_apply, smul_apply,
    hcov.isPseudoMetricCompatible.cov_sharpL_apply hhW u] at hu
  have e1 := cov.homBundle_apply (cov.homBundle (trivial I M ℝ)) hhx hW u
  have e2 := cov.homBundle_homBundle_apply cov cov hD hw hv u
  have e3 := cov.homBundle_homBundle_apply cov cov hδ hw hv u
  simp only [extend_apply_self] at e1 e2 e3
  -- The pointwise Koszul identity at `x` absorbs the lower-order terms.
  have k1 := hcov.isPseudoMetricCompatible.difference_add_smul_sharpL_eq (congrFun hcov.torsion x)
    hs.self_of_nhds.1 hs.self_of_nhds.2 hhx hsymm.self_of_nhds v (cov (extend E w) x u)
  have k2 := hcov.isPseudoMetricCompatible.difference_add_smul_sharpL_eq (congrFun hcov.torsion x)
    hs.self_of_nhds.1 hs.self_of_nhds.2 hhx hsymm.self_of_nhds (cov (extend E v) x u) w
  have hWx : W x = D x w v := by simp [W]
  have hPA : P s (cov.homBundle (cov.homBundle cov) D x u w v) =
      s • (cov.homBundle (cov.homBundle cov) (cov.leviCivitaVariation h) x u w v -
        sharpL (TangentSpace I x) (cov.homBundle (cov.homBundle (trivial I M ℝ)) h x u
          (D x w v))) := by
    have hcovW : cov W x u = cov.homBundle (cov.homBundle cov) D x u w v +
        D x (cov (extend E w) x u) v + D x w (cov (extend E v) x u) := by
      rw [e2]; abel
    have hcovZ : cov Z x u = cov.homBundle (cov.homBundle cov) (cov.leviCivitaVariation h) x u w v +
        cov.leviCivitaVariation h x (cov (extend E w) x u) v +
        cov.leviCivitaVariation h x w (cov (extend E v) x u) := by
      rw [e3]; abel
    have hhom : cov.homBundle (trivial I M ℝ) (fun y ↦ h y (W y)) x u =
        cov.homBundle (cov.homBundle (trivial I M ℝ)) h x u (W x) + h x (cov W x u) := by
      rw [e1]; abel
    rw [hhom, hcovW, hcovZ, hWx] at hu
    simp only [P, add_apply, ContinuousLinearMap.id_apply, smul_apply,
      ContinuousLinearMap.comp_apply, map_add] at hu ⊢
    linear_combination (norm := module) hu - k1 - k2
  rw [← map_smul, ← hPA, hinv.inverse_apply_self]

/-- The first variation of the derivative of the difference tensor:
`d/ds (∇_u Dˢ)(v, w) = (∇_u δΓ)(v, w)` at `s = 0`, under the hypotheses of the first variation on a
neighbourhood of `x`, with `h` `C²` there. -/
theorem IsPseudoLeviCivitaConnection.hasDerivAt_homBundle_difference
    (hcov : cov.IsPseudoLeviCivitaConnection)
    (hh : ∀ᶠ y in 𝓝 x, ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h) y)
    (hsymm : ∀ᶠ y in 𝓝 x, ∀ a b, h y a b = h y b a)
    (hcovs : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ᶠ y in 𝓝 x, (covs s).torsion y = 0 ∧
      (covs s).homBundle ((covs s).homBundle (trivial I M ℝ))
        (fun z ↦ ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I z)).symm :
          TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) + s • h z) y = 0)
    (u v w : TangentSpace I x) :
    HasDerivAt (fun s ↦ cov.homBundle (cov.homBundle cov) ((covs s).difference cov) x u w v)
      (cov.homBundle (cov.homBundle cov) (cov.leviCivitaVariation h) x u w v) 0 := by
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  let P : ℝ → TangentSpace I x →L[ℝ] TangentSpace I x := fun s ↦
    ContinuousLinearMap.id ℝ (TangentSpace I x) + s • (sharpL (TangentSpace I x)).comp (h x)
  have hP : Continuous P := continuous_const.add (continuous_id.smul continuous_const)
  have hP0 : (P 0).IsInvertible := by
    simp only [P, zero_smul, add_zero]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  have hQ : ContinuousAt (fun s ↦ (P s).inverse) 0 :=
    hP.continuousAt.inverse_of_finiteDimensional hP0
  set A₀ := cov.homBundle (cov.homBundle cov) (cov.leviCivitaVariation h) x u w v
  set Dh := cov.homBundle (cov.homBundle (trivial I M ℝ)) h x u
  let φ : ℝ → TangentSpace I x := fun s ↦ (P s).inverse
    (A₀ - sharpL (TangentSpace I x) (Dh (s • (P s).inverse (cov.leviCivitaVariation h x w v))))
  have hφ : ContinuousAt φ 0 := by
    refine hQ.clm_apply_of_finiteDimensional (continuousAt_const.sub ?_)
    exact ((sharpL (TangentSpace I x)).comp Dh).continuous.continuousAt.comp
      (continuousAt_id.smul (hQ.clm_apply_of_finiteDimensional continuousAt_const))
  have hφ0 : φ 0 = A₀ := by simp [φ, P]
  rw [← hφ0]
  refine hasDerivAt_of_eventuallyEq_add_sub_smul hφ ?_
  have hD := hcov.eventually_difference_eq_smul (hh.self_of_nhds.mdifferentiableAt (by norm_num))
    hsymm.self_of_nhds (hcovs.mono fun s hs ↦ hs.self_of_nhds)
  have hDD := hcov.eventually_homBundle_difference_eq_smul hh hsymm hcovs
  have h0 := hDD.self_of_nhds u v w
  rw [zero_smul] at h0
  filter_upwards [hD, hDD] with s hs hs'
  rw [hs' u v w, h0, zero_add, sub_zero, hs v w]

/-- The first variation of the curvature tensor (Besse 1.174(b)):
`d/ds Rˢ(u, v)w = (∇_u δΓ)(v, w) - (∇_v δΓ)(u, w)` at `s = 0`, with the library's sign
`R(u, v) = ∇_u ∇_v - ∇_v ∇_u - ∇_[u, v]` (O'Neill's `R_{uv}` is its negative). The family exists
(`IsPseudoLeviCivitaConnection.exists_leviCivita_family`); `hasDerivAt_curvatureTensor_add_smul` is
the form along `leviCivitaFamily`. -/
theorem IsPseudoLeviCivitaConnection.hasDerivAt_curvatureTensor
    (hcov : cov.IsPseudoLeviCivitaConnection)
    (hh : ∀ᶠ y in 𝓝 x, ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h) y)
    (hsymm : ∀ᶠ y in 𝓝 x, ∀ a b, h y a b = h y b a)
    (hcovs : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ᶠ y in 𝓝 x, (covs s).torsion y = 0 ∧
      (covs s).homBundle ((covs s).homBundle (trivial I M ℝ))
        (fun z ↦ ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I z)).symm :
          TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) + s • h z) y = 0)
    (u v w : TangentSpace I x) :
    HasDerivAt (fun s ↦ (covs s).curvatureTensor x u v w)
      (cov.homBundle (cov.homBundle cov) (cov.leviCivitaVariation h) x u w v -
        cov.homBundle (cov.homBundle cov) (cov.leviCivitaVariation h) x v w u) 0 := by
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  let P : ℝ → TangentSpace I x →L[ℝ] TangentSpace I x := fun s ↦
    ContinuousLinearMap.id ℝ (TangentSpace I x) + s • (sharpL (TangentSpace I x)).comp (h x)
  have hP : Continuous P := continuous_const.add (continuous_id.smul continuous_const)
  have hP0 : (P 0).IsInvertible := by
    simp only [P, zero_smul, add_zero]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  have hQ : ContinuousAt (fun s ↦ (P s).inverse) 0 :=
    hP.continuousAt.inverse_of_finiteDimensional hP0
  set δΓ := cov.leviCivitaVariation h x
  -- The derivative terms, in Carathéodory form.
  let ψ (a b : TangentSpace I x) : ℝ → TangentSpace I x := fun s ↦ (P s).inverse
    (cov.homBundle (cov.homBundle cov) (cov.leviCivitaVariation h) x a w b -
      sharpL (TangentSpace I x) (cov.homBundle (cov.homBundle (trivial I M ℝ)) h x a
        (s • (P s).inverse (δΓ w b))))
  have hψ (a b : TangentSpace I x) : ContinuousAt (ψ a b) 0 := by
    refine hQ.clm_apply_of_finiteDimensional (continuousAt_const.sub ?_)
    exact ((sharpL (TangentSpace I x)).comp
      (cov.homBundle (cov.homBundle (trivial I M ℝ)) h x a)).continuous.continuousAt.comp
      (continuousAt_id.smul (hQ.clm_apply_of_finiteDimensional continuousAt_const))
  -- The quadratic terms.
  let χ (a b : TangentSpace I x) : ℝ → TangentSpace I x := fun s ↦
    s • (P s).inverse (δΓ ((P s).inverse (δΓ w b)) a)
  have hχ (a b : TangentSpace I x) : ContinuousAt (χ a b) 0 := by
    have h1 : ContinuousAt (fun s ↦ δΓ ((P s).inverse (δΓ w b)) a) 0 :=
      (δΓ.continuous.continuousAt.comp (hQ.clm_apply_of_finiteDimensional
        continuousAt_const)).clm_apply_of_finiteDimensional continuousAt_const
    exact continuousAt_id.smul (hQ.clm_apply_of_finiteDimensional h1)
  let Φ : ℝ → TangentSpace I x := fun s ↦ (ψ u v s - ψ v u s) + (χ u v s - χ v u s)
  have hΦ : ContinuousAt Φ 0 := ((hψ u v).sub (hψ v u)).add ((hχ u v).sub (hχ v u))
  have hΦ0 : Φ 0 = cov.homBundle (cov.homBundle cov) (cov.leviCivitaVariation h) x u w v -
      cov.homBundle (cov.homBundle cov) (cov.leviCivitaVariation h) x v w u := by
    simp [Φ, ψ, χ, P]
  rw [← hΦ0]
  refine hasDerivAt_of_eventuallyEq_add_sub_smul hΦ ?_
  have hD := hcov.eventually_difference_eq_smul (hh.self_of_nhds.mdifferentiableAt (by norm_num))
    hsymm.self_of_nhds (hcovs.mono fun s hs ↦ hs.self_of_nhds)
  have hDD := hcov.eventually_homBundle_difference_eq_smul hh hsymm hcovs
  have hR0 := hD.self_of_nhds
  filter_upwards [hD, hDD] with s hs hs'
  have hR (s' : ℝ) := cov.curvatureTensor_eq_add_difference_of_torsion_eq_zero (covs s')
    hcov.torsion x u v w
  rw [hR s, hR 0]
  simp only [hs' u v w, hs' v u w, hs, hR0, zero_smul, add_zero, sub_self, map_zero, sub_zero,
    zero_apply]
  have hDD0 := hDD.self_of_nhds
  simp only [zero_smul] at hDD0
  rw [hDD0 u v w, hDD0 v u w, sub_self, add_zero]
  simp only [Φ, ψ, χ, map_smul, smul_apply]
  module

/-- **The Palatini identity** (compare Besse 1.174(d)): the first variation of the Ricci tensor is
`d/ds Ricˢ(v, w) = tr (u ↦ (∇_u δΓ)(v, w)) - tr (u ↦ (∇_v δΓ)(u, w))` at `s = 0`, the divergence of
`δΓ` minus the derivative of its trace, in the contraction `Ric(v, w) = tr (u ↦ R(u, v)w)` of the
library. The family exists (`IsPseudoLeviCivitaConnection.exists_leviCivita_family`);
`hasDerivAt_ricci_add_smul` is the form along `leviCivitaFamily`. -/
theorem IsPseudoLeviCivitaConnection.hasDerivAt_ricci (hcov : cov.IsPseudoLeviCivitaConnection)
    (hh : ∀ᶠ y in 𝓝 x, ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h) y)
    (hsymm : ∀ᶠ y in 𝓝 x, ∀ a b, h y a b = h y b a)
    (hcovs : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ᶠ y in 𝓝 x, (covs s).torsion y = 0 ∧
      (covs s).homBundle ((covs s).homBundle (trivial I M ℝ))
        (fun z ↦ ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I z)).symm :
          TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) + s • h z) y = 0)
    (v w : TangentSpace I x) :
    HasDerivAt (fun s ↦ (covs s).ricci x v w)
      (LinearMap.trace ℝ (TangentSpace I x)
        ({ toFun := fun u ↦
              cov.homBundle (cov.homBundle cov) (cov.leviCivitaVariation h) x u w v -
                cov.homBundle (cov.homBundle cov) (cov.leviCivitaVariation h) x v w u
           map_add' := fun a b ↦ by simp only [map_add, add_apply]; abel
           map_smul' := fun c a ↦ by simp [smul_sub] } : TangentSpace I x →ₗ[ℝ] _)) 0 := by
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  let b := Module.finBasis ℝ (TangentSpace I x)
  let c : Fin (Module.finrank ℝ (TangentSpace I x)) → TangentSpace I x := fun i ↦
    sharpL (TangentSpace I x) (LinearMap.toContinuousLinearMap (b.coord i))
  have hfun : (fun s ↦ (covs s).ricci x v w) =
      fun s ↦ ∑ i, pseudoInnerSL (𝕜 := ℝ) (c i) ((covs s).curvatureTensor x (b i) v w) := by
    funext s
    rw [ricci_apply, trace_eq_sum_inner b]
    simp only [pseudoInnerSL_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rfl
  rw [hfun, trace_eq_sum_inner b]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, ← pseudoInnerSL_apply (𝕜 := ℝ)]
  exact HasDerivAt.fun_sum fun i _ ↦ (pseudoInnerSL (𝕜 := ℝ) (c i)).comp_hasDerivAt
    (hcov.hasDerivAt_curvatureTensor hh hsymm hcovs (b i) v w)

end Curvature

/-! ### Existence of the Levi-Civita connections of `g + s h` near a point -/

section Family

variable [T2Space M] [IsManifold I 3 M] [ContMDiffCovariantDerivative cov 1] {x : M}

/-- `Dˢ` is a `C¹` tensor field on an open set where `h` is `C²` and symmetric and `1 + s ♯h`
is invertible, for a `C¹` connection and metric. -/
theorem contMDiffOn_leviCivitaDifference {s : ℝ} {W : Set M} (hW : IsOpen W)
    (hh : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h) W)
    (hsymm : ∀ y ∈ W, ∀ a b, h y a b = h y b a)
    (hinv : ∀ y ∈ W, (ContinuousLinearMap.id ℝ (TangentSpace I y) +
      s • (sharpL (TangentSpace I y)).comp (h y)).IsInvertible) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) 1
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E)
        (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y) y
        (cov.leviCivitaDifference h s y)) W := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hδ := cov.contMDiffOn_leviCivitaVariation hW hh hsymm
  have hQ := (contMDiffOn_id_add_smul_sharpL_comp s hW (hh.of_le one_le_two)).clm_bundle_inverse
    hinv
  refine contMDiffOn_hom_hom_section_of_apply (m := 1) hW fun s' hs' _ a ha b hb ↦ ?_
  exact (((hQ.mono hs').clm_bundle_apply ((hδ.mono hs').clm_bundle_apply₂ ha hb)).const_smul_section
    (a := s)).congr fun y _ ↦ rfl

/-- A global `C¹` tensor field equal to `Dˢ` near `x`, for `h` `C²` and symmetric near `x` and
`1 + s ♯h` invertible at `x`: `Dˢ` is `C¹` near `x`, where `1 + s ♯h` stays invertible, and a bump
function cuts it off (`ContMDiffOn.exists_contMDiff_section_eq_nhds`). -/
theorem exists_contMDiff_eventuallyEq_leviCivitaDifference {s : ℝ}
    (hh : ∀ᶠ y in 𝓝 x, ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h) y)
    (hsymm : ∀ᶠ y in 𝓝 x, ∀ a b, h y a b = h y b a)
    (hinv : (ContinuousLinearMap.id ℝ (TangentSpace I x) +
      s • (sharpL (TangentSpace I x)).comp (h x)).IsInvertible) :
    ∃ A : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y,
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) 1
        (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E)
          (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y) y (A y)) ∧
      ∀ᶠ y in 𝓝 x, A y = cov.leviCivitaDifference h s y := by
  have hinvU := eventually_isInvertible_id_add_smul_sharpL_comp
    (hh.mono fun y hy ↦ hy.of_le one_le_two) hinv
  obtain ⟨W, hWp, hW, hxW⟩ := eventually_nhds_iff.mp ((hh.and hsymm).and hinvU)
  have hD := cov.contMDiffOn_leviCivitaDifference hW
    (fun y hy ↦ (hWp y hy).1.1.contMDiffWithinAt) (fun y hy ↦ (hWp y hy).1.2)
    fun y hy ↦ (hWp y hy).2
  -- The fibrewise instance, so that the `∀ y` instance problems of the cutoff resolve at once.
  have (y : M) : ContinuousAdd (TangentSpace I y →L[ℝ] TangentSpace I y) := inferInstance
  obtain ⟨A, hA, -, hAeq⟩ := hD.exists_contMDiff_section_eq_nhds hW hxW (by simp)
  exact ⟨A, hA, hAeq⟩

omit [T2Space M] [IsManifold I 3 M] [ContMDiffCovariantDerivative cov 1] in
/-- A connection whose difference from `∇` is `Dˢ` at `y` is Levi-Civita for `g + s h` at `y`:
torsion-free since `Dˢ` is symmetric (`torsion_sub_torsion`), and making `g + s h` parallel by the
converse of the Koszul identity (`IsPseudoMetricCompatible.homBundle_flatEquiv_add_smul_eq_zero`).
-/
theorem IsPseudoLeviCivitaConnection.leviCivita_of_difference_eq
    (hcov : cov.IsPseudoLeviCivitaConnection)
    {s : ℝ} {y : M} (hh : MDiffAt (TB% h) y) (hsymm : ∀ᶠ z in 𝓝 y, ∀ a b, h z a b = h z b a)
    (hinv : (ContinuousLinearMap.id ℝ (TangentSpace I y) +
      s • (sharpL (TangentSpace I y)).comp (h y)).IsInvertible)
    (hD : cov'.difference cov y = cov.leviCivitaDifference h s y) :
    cov'.torsion y = 0 ∧ cov'.homBundle (cov'.homBundle (trivial I M ℝ))
      (fun z ↦ ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I z)).symm :
        TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) + s • h z) y = 0 := by
  refine ⟨?_, hcov.isPseudoMetricCompatible.homBundle_flatEquiv_add_smul_eq_zero hh hsymm
    fun X Y ↦ ?_⟩
  · ext u v
    have h1 := cov.torsion_sub_torsion cov' y u v
    rw [hD, leviCivitaDifference_comm hh hsymm s v u, sub_self, hcov.torsion] at h1
    simpa using h1
  · rw [hD]
    exact leviCivitaDifference_add_smul_sharpL hinv X Y

/-- The Levi-Civita connections of `g + s h` exist near `x`: for `∇` Levi-Civita and `h` `C²`
and symmetric near `x`, there are `C¹` connections `∇ˢ = ∇ + χˢ Dˢ`, with `χˢ` a bump function
equal to `1` near `x`, which for `s` near `0` are Levi-Civita for `g + s h` near `x`, with
difference `Dˢ = s (1 + s ♯h)⁻¹ δΓ` from `∇` there. So the family hypothesis of the first
variations is never vacuous. -/
theorem IsPseudoLeviCivitaConnection.exists_leviCivita_family
    (hcov : cov.IsPseudoLeviCivitaConnection)
    (hh : ∀ᶠ y in 𝓝 x, ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h) y)
    (hsymm : ∀ᶠ y in 𝓝 x, ∀ a b, h y a b = h y b a) :
    ∃ covs : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _),
      (∀ s, ContMDiffCovariantDerivative (covs s) 1) ∧
      ∀ᶠ s in 𝓝 (0 : ℝ), ∀ᶠ y in 𝓝 x,
        (covs s).difference cov y = cov.leviCivitaDifference h s y ∧ (covs s).torsion y = 0 ∧
        (covs s).homBundle ((covs s).homBundle (trivial I M ℝ))
          (fun z ↦ ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I z)).symm :
            TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) + s • h z) y = 0 := by
  have key (s : ℝ) : ∃ c : CovariantDerivative I E (TangentSpace I : M → Type _),
      ContMDiffCovariantDerivative c 1 ∧ ((ContinuousLinearMap.id ℝ (TangentSpace I x) +
        s • (sharpL (TangentSpace I x)).comp (h x)).IsInvertible →
          ∀ᶠ y in 𝓝 x, c.difference cov y = cov.leviCivitaDifference h s y) := by
    by_cases hs : (ContinuousLinearMap.id ℝ (TangentSpace I x) +
        s • (sharpL (TangentSpace I x)).comp (h x)).IsInvertible
    · obtain ⟨A, hA, hAeq⟩ := cov.exists_contMDiff_eventuallyEq_leviCivitaDifference hh hsymm hs
      refine ⟨cov.addOneForm A, ContMDiffCovariantDerivative.addOneForm cov hA, fun _ ↦ ?_⟩
      filter_upwards [hAeq] with y hy
      rw [difference_addOneForm, hy]
    · exact ⟨cov, inferInstance, fun h' ↦ absurd h' hs⟩
  choose covs hC hD using key
  refine ⟨covs, hC, ?_⟩
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  let P : ℝ → TangentSpace I x →L[ℝ] TangentSpace I x := fun s ↦
    ContinuousLinearMap.id ℝ (TangentSpace I x) + s • (sharpL (TangentSpace I x)).comp (h x)
  have hP : Continuous P := continuous_const.add (continuous_id.smul continuous_const)
  have hP0 : (P 0).IsInvertible := by
    simp only [P, zero_smul, add_zero]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  filter_upwards [hP.continuousAt.eventually hP0.eventually_nhds_of_finiteDimensional] with s hs
  filter_upwards [hD s hs, eventually_isInvertible_id_add_smul_sharpL_comp
    (hh.mono fun y hy ↦ hy.of_le one_le_two) hs, hh, eventually_eventually_nhds.mpr hsymm]
    with y hy hinv hhy hsy
  exact ⟨hy, hcov.leviCivita_of_difference_eq (hhy.mdifferentiableAt (by norm_num)) hsy hinv hy⟩

open Classical in
variable (cov) in
/-- The _Levi-Civita connections of `g + s h` near `x`_: a family of `C¹` connections chosen by
`Classical.choose` among those that, for `s` near `0`, are Levi-Civita for `g + s h` near `x` with
difference `leviCivitaDifference h s` from `∇`. Such a family exists when `∇` is Levi-Civita and
`h` is `C²` and symmetric near `x` (`IsPseudoLeviCivitaConnection.exists_leviCivita_family`); when
none exists, the value is the constant family `fun _ ↦ ∇`. Away from `x` and from `s = 0` the chosen
connections are arbitrary. -/
noncomputable def leviCivitaFamily
    (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M) :
    ℝ → CovariantDerivative I E (TangentSpace I : M → Type _) :=
  if H : ∃ covs : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _),
      (∀ s, ContMDiffCovariantDerivative (covs s) 1) ∧
      ∀ᶠ s in 𝓝 (0 : ℝ), ∀ᶠ y in 𝓝 x,
        (covs s).difference cov y = cov.leviCivitaDifference h s y ∧ (covs s).torsion y = 0 ∧
        (covs s).homBundle ((covs s).homBundle (trivial I M ℝ))
          (fun z ↦ ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I z)).symm :
            TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) + s • h z) y = 0
  then H.choose else fun _ ↦ cov

/-- `leviCivitaFamily` is a family of `C¹` connections, whether or not its hypotheses hold. -/
instance instContMDiffCovariantDerivativeLeviCivitaFamily (s : ℝ) :
    ContMDiffCovariantDerivative (cov.leviCivitaFamily h x s) 1 := by
  by_cases H : ∃ covs : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _),
      (∀ s, ContMDiffCovariantDerivative (covs s) 1) ∧
      ∀ᶠ s in 𝓝 (0 : ℝ), ∀ᶠ y in 𝓝 x,
        (covs s).difference cov y = cov.leviCivitaDifference h s y ∧ (covs s).torsion y = 0 ∧
        (covs s).homBundle ((covs s).homBundle (trivial I M ℝ))
          (fun z ↦ ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I z)).symm :
            TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) + s • h z) y = 0
  · rw [leviCivitaFamily, dite_eq_left H]
    exact H.choose_spec.1 s
  · rw [leviCivitaFamily, dite_eq_right H]
    infer_instance

/-- `leviCivitaFamily` has difference `Dˢ` from `∇` near `x` for `s` near `0`, and is Levi-Civita
for `g + s h` there. -/
theorem IsPseudoLeviCivitaConnection.eventually_leviCivitaFamily
    (hcov : cov.IsPseudoLeviCivitaConnection)
    (hh : ∀ᶠ y in 𝓝 x, ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h) y)
    (hsymm : ∀ᶠ y in 𝓝 x, ∀ a b, h y a b = h y b a) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ᶠ y in 𝓝 x,
      (cov.leviCivitaFamily h x s).difference cov y = cov.leviCivitaDifference h s y ∧
      (cov.leviCivitaFamily h x s).torsion y = 0 ∧
      (cov.leviCivitaFamily h x s).homBundle ((cov.leviCivitaFamily h x s).homBundle
        (trivial I M ℝ)) (fun z ↦ ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I z)).symm :
          TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) + s • h z) y = 0 := by
  have H := hcov.exists_leviCivita_family hh hsymm
  rw [leviCivitaFamily, dite_eq_left H]
  exact H.choose_spec.2

/-- `leviCivitaFamily` satisfies the family hypothesis of the first variations. -/
theorem IsPseudoLeviCivitaConnection.eventually_leviCivita_leviCivitaFamily
    (hcov : cov.IsPseudoLeviCivitaConnection)
    (hh : ∀ᶠ y in 𝓝 x, ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h) y)
    (hsymm : ∀ᶠ y in 𝓝 x, ∀ a b, h y a b = h y b a) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ᶠ y in 𝓝 x, (cov.leviCivitaFamily h x s).torsion y = 0 ∧
      (cov.leviCivitaFamily h x s).homBundle ((cov.leviCivitaFamily h x s).homBundle
        (trivial I M ℝ)) (fun z ↦ ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I z)).symm :
          TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) + s • h z) y = 0 :=
  (hcov.eventually_leviCivitaFamily hh hsymm).mono fun _ hs ↦ hs.mono fun _ hy ↦ hy.2

/-- The first variation of the Levi-Civita connection along `leviCivitaFamily` (Besse 1.174(a)):
for `h` `C²` and symmetric near `x`, the Levi-Civita connections `∇ˢ` of `g + s h` near `x`
(`leviCivitaFamily`) satisfy `d/ds (∇ˢ_X Y - ∇_X Y) = δΓ(X, Y)` at `s = 0`. -/
theorem IsPseudoLeviCivitaConnection.hasDerivAt_difference_add_smul
    (hcov : cov.IsPseudoLeviCivitaConnection)
    (hh : ∀ᶠ y in 𝓝 x, ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h) y)
    (hsymm : ∀ᶠ y in 𝓝 x, ∀ a b, h y a b = h y b a) (X Y : TangentSpace I x) :
    HasDerivAt (fun s ↦ (cov.leviCivitaFamily h x s).difference cov x Y X)
      (cov.leviCivitaVariation h x Y X) 0 :=
  hcov.hasDerivAt_difference (hh.self_of_nhds.mdifferentiableAt (by norm_num)) hsymm.self_of_nhds
    ((hcov.eventually_leviCivita_leviCivitaFamily hh hsymm).mono fun _ hs ↦ hs.self_of_nhds) X Y

/-- The first variation of the curvature tensor along `leviCivitaFamily` (Besse 1.174(b)): for `h`
`C²` and symmetric near `x`, `d/ds Rˢ(u, v)w = (∇_u δΓ)(v, w) - (∇_v δΓ)(u, w)` at `s = 0` for the
Levi-Civita connections of `g + s h` near `x` (`leviCivitaFamily`). -/
theorem IsPseudoLeviCivitaConnection.hasDerivAt_curvatureTensor_add_smul
    (hcov : cov.IsPseudoLeviCivitaConnection)
    (hh : ∀ᶠ y in 𝓝 x, ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h) y)
    (hsymm : ∀ᶠ y in 𝓝 x, ∀ a b, h y a b = h y b a) (u v w : TangentSpace I x) :
    HasDerivAt (fun s ↦ (cov.leviCivitaFamily h x s).curvatureTensor x u v w)
      (cov.homBundle (cov.homBundle cov) (cov.leviCivitaVariation h) x u w v -
        cov.homBundle (cov.homBundle cov) (cov.leviCivitaVariation h) x v w u) 0 :=
  hcov.hasDerivAt_curvatureTensor hh hsymm (hcov.eventually_leviCivita_leviCivitaFamily hh hsymm)
    u v w

/-- **The Palatini identity** (compare Besse 1.174(d)): for `h` `C²` and symmetric near `x`,
`d/ds Ricˢ(v, w) = tr (u ↦ (∇_u δΓ)(v, w) - (∇_v δΓ)(u, w))` at `s = 0` for the Levi-Civita
connections of `g + s h` near `x` (`leviCivitaFamily`). -/
theorem IsPseudoLeviCivitaConnection.hasDerivAt_ricci_add_smul
    (hcov : cov.IsPseudoLeviCivitaConnection)
    (hh : ∀ᶠ y in 𝓝 x, ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h) y)
    (hsymm : ∀ᶠ y in 𝓝 x, ∀ a b, h y a b = h y b a) (v w : TangentSpace I x) :
    HasDerivAt (fun s ↦ (cov.leviCivitaFamily h x s).ricci x v w)
      (LinearMap.trace ℝ (TangentSpace I x)
        ({ toFun := fun u ↦
              cov.homBundle (cov.homBundle cov) (cov.leviCivitaVariation h) x u w v -
                cov.homBundle (cov.homBundle cov) (cov.leviCivitaVariation h) x v w u
           map_add' := fun a b ↦ by simp only [map_add, add_apply]; abel
           map_smul' := fun c a ↦ by simp [smul_sub] } : TangentSpace I x →ₗ[ℝ] _)) 0 :=
  hcov.hasDerivAt_ricci hh hsymm (hcov.eventually_leviCivita_leviCivitaFamily hh hsymm) v w

end Family

section Contraction

/-- Local notation for a covector field, seen as a section of `Hom(TM, ℝ)`. -/
local notation "Tη% " η => fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
  (E := fun y ↦ TangentSpace I y →L[ℝ] ℝ) y (η y)

/-- The metric trace of the Koszul tensor is a divergence: paired with `Z`, the metric trace of
`δΓ` is `(div h)(Z) - ½ d(tr_g h)(Z)`, for a metric connection and `h` symmetric near the point. In
coordinates, `g^{ab} δΓ^c_{ab} = (div h)^c - ½ ∇^c (tr_g h)`. -/
theorem IsPseudoMetricCompatible.metricTrace_leviCivitaVariation
    (hcov : cov.IsPseudoMetricCompatible)
    {y : M} (hh : MDiffAt (TB% h) y) (hsymm : ∀ᶠ z in 𝓝 y, ∀ a b, h z a b = h z b a)
    (Z : TangentSpace I y) :
    metricTrace ((ContinuousLinearMap.postcomp (TangentSpace I y)
        (pseudoInnerSL (𝕜 := ℝ) Z)).comp (cov.leviCivitaVariation h y)) =
      cov.divergenceBilin h y Z - 2⁻¹ * mvfderiv I (fun z ↦ metricTrace (h z)) y Z := by
  have : FiniteDimensional ℝ (TangentSpace I y) := inferInstanceAs (FiniteDimensional ℝ E)
  set Dh := cov.homBundle (cov.homBundle (trivial I M ℝ)) h y with hDh
  let b := Module.finBasis ℝ (TangentSpace I y)
  let c : Fin (Module.finrank ℝ (TangentSpace I y)) → TangentSpace I y := fun i ↦
    sharpL (TangentSpace I y) (LinearMap.toContinuousLinearMap (b.coord i))
  have hcomm := cov.homBundle_bilin_comm hh hsymm
  -- The three Koszul terms, traced.
  have hdiv : cov.divergenceBilin h y Z = ∑ j, Dh (b j) (c j) Z := by
    rw [divergenceBilin_apply, trace_eq_sum_inner b]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, pseudoInner_sharpL_right]
    exact hcomm _ _ _
  have hswap : ∑ j, Dh (c j) (b j) Z = ∑ j, Dh (b j) (c j) Z := by
    let T : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun a ↦ LinearMap.toContinuousLinearMap
            { toFun := fun d ↦ Dh a d Z
              map_add' := fun _ _ ↦ by simp
              map_smul' := fun _ _ ↦ by simp }
          map_add' := fun _ _ ↦ by ext; simp
          map_smul' := fun _ _ ↦ by ext; simp }
    let T' : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun a ↦ LinearMap.toContinuousLinearMap
            { toFun := fun d ↦ Dh d a Z
              map_add' := fun _ _ ↦ by simp
              map_smul' := fun _ _ ↦ by simp }
          map_add' := fun _ _ ↦ by ext; simp
          map_smul' := fun _ _ ↦ by ext; simp }
    have hT : metricTrace T' = metricTrace T :=
      metricTrace_eq_of_apply_eq fun a d ↦ rfl
    rw [metricTrace_eq_sum b, metricTrace_eq_sum b] at hT
    simpa only [T, T', LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk] using hT
  have htr : mvfderiv I (fun z ↦ metricTrace (h z)) y Z = ∑ j, Dh Z (c j) (b j) := by
    rw [hcov.mvfderiv_metricTrace hh Z, metricTrace_eq_sum b]
    exact Finset.sum_congr rfl fun j _ ↦ hcomm _ _ _
  rw [metricTrace_eq_sum b, hdiv, htr]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.postcomp_apply,
    pseudoInnerSL_apply,
    real_pseudoInner_comm _ Z, inner_leviCivitaVariation, ← hDh]
  change ∑ j, (Dh (c j) (b j) Z + Dh (b j) (c j) Z - Dh Z (c j) (b j)) / 2 = _
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, hswap]
  ring

variable [T2Space M] [IsManifold I 3 M] [ContMDiffCovariantDerivative cov 1]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)] {x : M}

/-- The second Palatini term is a Hessian: `tr (u ↦ (∇_v δΓ)(u, w)) = ½ Hess(tr_g h)(v, w)`, the
derivative of `tr δΓ = ½ d(tr_g h)` (`IsPseudoMetricCompatible.trace_leviCivitaVariation`), for a
metric connection and `h` symmetric and `C²` near the point. -/
theorem IsPseudoMetricCompatible.trace_homBundle_leviCivitaVariation
    (hcov : cov.IsPseudoMetricCompatible)
    (hh : ∀ᶠ y in 𝓝 x, ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h) y)
    (hsymm : ∀ᶠ y in 𝓝 x, ∀ a b, h y a b = h y b a) (v w : TangentSpace I x) :
    LinearMap.trace ℝ (TangentSpace I x)
        (cov.homBundle (cov.homBundle cov) (cov.leviCivitaVariation h) x v w).toLinearMap =
      2⁻¹ * cov.hessian (trivial I M ℝ) (fun y ↦ metricTrace (h y)) x v w := by
  set f : M → ℝ := fun y ↦ metricTrace (h y) with hf
  -- `f` is `C²` near `x`, so `df` is differentiable at `x`.
  obtain ⟨U, hUp, hU, hxU⟩ := eventually_nhds_iff.mp hh
  have hfU : ContMDiffOn I 𝓘(ℝ) 2 f U :=
    contMDiffOn_metricTrace hU fun y hy ↦ (hUp y hy).contMDiffWithinAt
  have hf2 : ContMDiffAt I 𝓘(ℝ) 2 f x := (hfU x hxU).contMDiffAt (hU.mem_nhds hxU)
  have hdf : MDiffAt (Tη% fun y ↦ mvfderiv I f y) x := by
    have : IsManifold I (1 + 1) M := by norm_num; infer_instance
    have hf2' : ContMDiffAt I 𝓘(ℝ) (1 + 1) f x := by rw [one_add_one_eq_two]; exact hf2
    exact (contMDiffAt_trivial (n := 1) hf2').mdifferentiableAt one_ne_zero
  have hδ : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E)
      (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y) y
      (cov.leviCivitaVariation h y)) x :=
    (cov.contMDiffAt_leviCivitaVariation hh hsymm).mdifferentiableAt one_ne_zero
  have hw := mdifferentiableAt_extend I E w
  have hA := hδ.clm_bundle_apply hw
  have hhx : MDiffAt (TB% h) x := hh.self_of_nhds.mdifferentiableAt (by norm_num)
  -- `tr (δΓ(·, w)) = ½ df(w)` near `x`.
  have hnear : (fun y ↦ LinearMap.trace ℝ (TangentSpace I y)
      (cov.leviCivitaVariation h y (extend E w y)).toLinearMap) =ᶠ[𝓝 x]
      fun y ↦ 2⁻¹ * mvfderiv I f y (extend E w y) := by
    filter_upwards [hh, eventually_eventually_nhds.mpr hsymm] with y hhy hsy
    exact hcov.trace_leviCivitaVariation (hhy.mdifferentiableAt (by norm_num)) hsy _
  have hg : MDiffAt (fun y ↦ mvfderiv I f y (extend E w y)) x :=
    (mdifferentiableAt_section I _).1 (hdf.clm_bundle_apply hw)
  have e1 := cov.homBundle_apply (cov.homBundle cov) hδ hw v
  have e2 := cov.homBundle_apply (trivial I M ℝ) hdf hw v
  have e3 := cov.mvfderiv_trace hA v
  simp only [extend_apply_self] at e1 e2
  have hx0 := hcov.trace_leviCivitaVariation hhx hsymm (cov (extend E w) x v)
  rw [e1, ContinuousLinearMap.toLinearMap_sub, map_sub, ← e3, hx0]
  have hder : mvfderiv I (fun y ↦ LinearMap.trace ℝ (TangentSpace I y)
      (cov.leviCivitaVariation h y (extend E w y)).toLinearMap) x v =
      2⁻¹ * mvfderiv I (fun y ↦ mvfderiv I f y (extend E w y)) x v := by
    have hm := mvfderiv_fun_mul (x := x) (mdifferentiableAt_const (c := (2⁻¹ : ℝ))) hg
    simp only [mvfderiv_const, smul_zero, add_zero] at hm
    simp only [mvfderiv] at hm ⊢
    rw [hnear.mfderiv_eq]
    exact congrArg (fun L ↦ L v) hm
  have e2' : cov.homBundle (trivial I M ℝ) (trivial I M ℝ f) x v w =
      mvfderiv I (fun y ↦ mvfderiv I f y (extend E w y)) x v -
        mvfderiv I f x (cov (extend E w) x v) := e2
  rw [hder, hessian, e2']
  ring

/-- The metric trace of `∇δΓ` is the derivative of the trace vector of `δΓ`: with
`V = ♯(div h) - ½ grad (tr_g h)`, whose pairing with `Z` is the metric trace of `δΓ`
(`IsPseudoMetricCompatible.metricTrace_leviCivitaVariation`), the metric trace of `∇_u δΓ` paired
with `Z` is `⟪Z, ∇_u V⟫`: contraction commutes with a metric connection. -/
theorem IsPseudoMetricCompatible.metricTrace_homBundle_leviCivitaVariation
    (hcov : cov.IsPseudoMetricCompatible)
    (hh : ∀ᶠ y in 𝓝 x, ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h) y)
    (hsymm : ∀ᶠ y in 𝓝 x, ∀ a b, h y a b = h y b a) (u Z : TangentSpace I x) :
    metricTrace ((ContinuousLinearMap.postcomp (TangentSpace I x) (pseudoInnerSL (𝕜 := ℝ) Z)).comp
        (cov.homBundle (cov.homBundle cov) (cov.leviCivitaVariation h) x u)) =
      pseudoInner ℝ Z (cov ((fun y ↦ sharpL (TangentSpace I y) (cov.divergenceBilin h y)) -
        (2 : ℝ)⁻¹ • PseudoRiemannian.gradient I (fun y ↦ metricTrace (h y))) x u) := by
  set f : M → ℝ := fun y ↦ metricTrace (h y) with hf
  set V : Π y : M, TangentSpace I y := (fun y ↦ sharpL (TangentSpace I y)
    (cov.divergenceBilin h y)) - (2 : ℝ)⁻¹ • PseudoRiemannian.gradient I f with hV
  obtain ⟨U, hUp, hU, hxU⟩ := eventually_nhds_iff.mp (hh.and hsymm)
  have hhU : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h) U :=
    fun y hy ↦ (hUp y hy).1.contMDiffWithinAt
  have hδU := cov.contMDiffOn_leviCivitaVariation hU hhU fun y hy ↦ (hUp y hy).2
  have hhx : MDiffAt (TB% h) x := hh.self_of_nhds.mdifferentiableAt (by norm_num)
  have hδ : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E)
      (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y) y
      (cov.leviCivitaVariation h y)) x :=
    ((hδU x hxU).contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt one_ne_zero
  -- `V` is differentiable at `x`.
  have hf2 : ContMDiffAt I 𝓘(ℝ) 2 f x :=
    ((contMDiffOn_metricTrace hU hhU) x hxU).contMDiffAt (hU.mem_nhds hxU)
  have hdiv : MDiffAt (T% fun y ↦ sharpL (TangentSpace I y) (cov.divergenceBilin h y)) x :=
    (((hcov.contMDiffOn_divergenceBilin hU hhU) x hxU).contMDiffAt
      (hU.mem_nhds hxU)).mdifferentiableAt one_ne_zero |>.sharpL_bundle
  have hgrad : MDiffAt (T% ((2 : ℝ)⁻¹ • PseudoRiemannian.gradient I f)) x :=
    mdifferentiableAt_const.smul_section hf2.mdifferentiableAt_gradient
  have hVd : MDiffAt (T% V) x := mdifferentiableAt_sub_section hdiv hgrad
  -- The pairing `⟪Z̃, V⟫` is the metric trace of `L = ⟪Z̃, δΓ(·, ·)⟫` near `x`.
  obtain ⟨W₀, hW₀, hZW₀⟩ := FiberBundle.exists_contMDiffOn_extend (k := 2) I E Z
  set Z' := extend E Z
  have hZ : MDiffAt (T% Z') x := mdifferentiableAt_extend I E Z
  let L : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ := fun y ↦
    (ContinuousLinearMap.postcomp (TangentSpace I y) (pseudoInnerSL (𝕜 := ℝ) (Z' y))).comp
      (cov.leviCivitaVariation h y)
  have hL : MDiffAt (TB% L) x := by
    let W := U ∩ interior W₀
    have hW : IsOpen W := hU.inter isOpen_interior
    have hxW : x ∈ W := ⟨hxU, mem_interior_iff_mem_nhds.mpr hW₀⟩
    have hLW : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1 (TB% L) W := by
      refine contMDiffOn_hom_hom_section_of_apply (m := 2) hW fun s' hs' _ a ha b hb ↦ ?_
      have hZs : ContMDiffOn I (I.prod 𝓘(ℝ, E)) 1 (T% Z') s' :=
        (hZW₀.mono (hs'.trans (inter_subset_right.trans interior_subset))).of_le (by norm_num)
      have hδs := (hδU.mono (hs'.trans inter_subset_left)).clm_bundle_apply₂
        (ha.of_le (by norm_num)) (hb.of_le (by norm_num))
      exact (hZs.pseudoInnerSL_bundle.clm_bundle_apply hδs).congr fun y _ ↦ rfl
    exact ((hLW x hxW).contMDiffAt (hW.mem_nhds hxW)).mdifferentiableAt one_ne_zero
  have hnear : (fun y ↦ pseudoInner ℝ (Z' y) (V y)) =ᶠ[𝓝 x] fun y ↦ metricTrace (L y) := by
    filter_upwards [hh, eventually_eventually_nhds.mpr hsymm] with y hhy hsy
    rw [hcov.metricTrace_leviCivitaVariation (hhy.mdifferentiableAt (by norm_num)) hsy]
    simp [hV, pseudoInner_sub_right, pseudoInner_sharpL_right,
      PseudoRiemannian.inner_gradient_right, hf]
  -- Differentiate both sides along `u`.
  have hd1 := hcov.mvfderiv_inner_eq (fun _ ↦ u) hZ hVd
  have hd2 := hcov.mvfderiv_metricTrace hL u
  have hd : mvfderiv I (fun y ↦ pseudoInner ℝ (Z' y) (V y)) x u =
      mvfderiv I (fun y ↦ metricTrace (L y)) x u := by
    rw [hnear.mvfderiv_eq]
  rw [hd, hd2] at hd1
  -- The derivative of `L`.
  have hLder : cov.homBundle (cov.homBundle (trivial I M ℝ)) L x u =
      (ContinuousLinearMap.postcomp (TangentSpace I x) (pseudoInnerSL (𝕜 := ℝ) (cov Z' x u))).comp
        (cov.leviCivitaVariation h x) +
      (ContinuousLinearMap.postcomp (TangentSpace I x) (pseudoInnerSL (𝕜 := ℝ) Z)).comp
        (cov.homBundle (cov.homBundle cov) (cov.leviCivitaVariation h) x u) := by
    ext a c
    have ha := mdifferentiableAt_extend I E a
    have hc := mdifferentiableAt_extend I E c
    have e1 := cov.homBundle_homBundle_apply cov (trivial I M ℝ) hL ha hc u
    have e2 := cov.homBundle_homBundle_apply cov cov hδ ha hc u
    have e3 := hcov.mvfderiv_inner_eq (fun _ ↦ u) hZ (hδ.clm_bundle_apply₂ ha hc)
    simp only [extend_apply_self] at e1 e2 e3
    rw [e1, trivial_apply]
    simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.postcomp_apply,
      pseudoInnerSL_apply, add_apply] at e3 ⊢
    have hZx : Z' x = Z := extend_apply_self _ _
    rw [e3, e2, hZx]
    simp only [pseudoInner_sub_right]
    ring
  rw [hLder, metricTrace_add, hcov.metricTrace_leviCivitaVariation hhx hsymm] at hd1
  have hVx : pseudoInner ℝ (cov Z' x u) (V x) = cov.divergenceBilin h x (cov Z' x u) -
      2⁻¹ * mvfderiv I f x (cov Z' x u) := by
    simp [hV, pseudoInner_sub_right, pseudoInner_sharpL_right,
      PseudoRiemannian.inner_gradient_right]
  simp only [Z', extend_apply_self] at hd1 hVx
  linarith [hVx]

/-- **The contracted Palatini identity**: the metric trace, for the fixed metric `g`, of the first
variation of the Ricci tensor is `tr_g δRic = div div h - Δ (tr_g h)`, where
`div div h = div ((div h)♯)` and `Δ f = div (grad f)` is the library's Laplacian (O'Neill,
Definition 3.50: the trace of the Hessian, `Σ ∂²f/∂xᵢ²` on Euclidean space). The family exists
(`IsPseudoLeviCivitaConnection.exists_leviCivita_family`); `hasDerivAt_metricTrace_ricci_add_smul`
is the form along `leviCivitaFamily`. -/
theorem IsPseudoLeviCivitaConnection.hasDerivAt_metricTrace_ricci
    (hcov : cov.IsPseudoLeviCivitaConnection)
    {covs : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
    [∀ s, ContMDiffCovariantDerivative (covs s) 1]
    (hh : ∀ᶠ y in 𝓝 x, ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h) y)
    (hsymm : ∀ᶠ y in 𝓝 x, ∀ a b, h y a b = h y b a)
    (hcovs : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ᶠ y in 𝓝 x, (covs s).torsion y = 0 ∧
      (covs s).homBundle ((covs s).homBundle (trivial I M ℝ))
        (fun z ↦ ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I z)).symm :
          TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) + s • h z) y = 0) :
    HasDerivAt (fun s ↦ metricTrace ((covs s).ricci x))
      (cov.divergence (fun y ↦ sharpL (TangentSpace I y) (cov.divergenceBilin h y)) x -
        cov.laplacian (fun y ↦ metricTrace (h y)) x) 0 := by
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  set f : M → ℝ := fun y ↦ metricTrace (h y) with hf
  let b := Module.finBasis ℝ (TangentSpace I x)
  let c : Fin (Module.finrank ℝ (TangentSpace I x)) → TangentSpace I x := fun i ↦
    sharpL (TangentSpace I x) (LinearMap.toContinuousLinearMap (b.coord i))
  set DδΓ := cov.homBundle (cov.homBundle cov) (cov.leviCivitaVariation h) x with hDδΓ
  -- Regularity at `x`.
  obtain ⟨U, hUp, hU, hxU⟩ := eventually_nhds_iff.mp hh
  have hhU : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h) U :=
    fun y hy ↦ (hUp y hy).contMDiffWithinAt
  have hf2 : ContMDiffAt I 𝓘(ℝ) 2 f x :=
    ((contMDiffOn_metricTrace hU hhU) x hxU).contMDiffAt (hU.mem_nhds hxU)
  have hdiv : MDiffAt (T% fun y ↦ sharpL (TangentSpace I y) (cov.divergenceBilin h y)) x :=
    (((hcov.isPseudoMetricCompatible.contMDiffOn_divergenceBilin hU hhU) x hxU).contMDiffAt
      (hU.mem_nhds hxU)).mdifferentiableAt one_ne_zero |>.sharpL_bundle
  have hgrad := hf2.mdifferentiableAt_gradient (I := I)
  -- Trace the Palatini identity in the basis `b` and its metric dual basis `c`.
  have hfun : (fun s ↦ metricTrace ((covs s).ricci x)) =
      fun s ↦ ∑ j, (covs s).ricci x (b j) (c j) := funext fun s ↦ metricTrace_eq_sum b _
  rw [hfun]
  refine (HasDerivAt.fun_sum fun j _ ↦ hcov.hasDerivAt_ricci hh hsymm hcovs (b j) (c j)).congr_deriv
    ?_
  let L₁ (j : Fin (Module.finrank ℝ (TangentSpace I x))) :
      TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
    { toFun := fun u ↦ DδΓ u (c j) (b j)
      map_add' := fun a a' ↦ by simp
      map_smul' := fun r a ↦ by simp }
  have hsplit (j : Fin (Module.finrank ℝ (TangentSpace I x))) :
      LinearMap.trace ℝ (TangentSpace I x)
        ({ toFun := fun u ↦ DδΓ u (c j) (b j) - DδΓ (b j) (c j) u
           map_add' := fun a b ↦ by simp only [map_add, add_apply]; abel
           map_smul' := fun r a ↦ by simp [smul_sub] } : TangentSpace I x →ₗ[ℝ] _) =
        LinearMap.trace ℝ (TangentSpace I x) (L₁ j) -
          LinearMap.trace ℝ (TangentSpace I x) (DδΓ (b j) (c j)).toLinearMap := by
    rw [← map_sub]
    rfl
  simp only [← hDδΓ]
  simp only [hsplit, Finset.sum_sub_distrib]
  -- The Hessian term.
  have hB : ∑ j, LinearMap.trace ℝ (TangentSpace I x) (DδΓ (b j) (c j)).toLinearMap =
      2⁻¹ * cov.laplacian f x := by
    simp only [hDδΓ, hcov.isPseudoMetricCompatible.trace_homBundle_leviCivitaVariation hh hsymm,
      ← Finset.mul_sum]
    rw [hcov.isPseudoMetricCompatible.laplacian_eq_trace_hessian hf2, ← metricTrace_eq_sum b]
    rfl
  -- The divergence term, through the trace vector `V` of `δΓ`.
  set V : Π y : M, TangentSpace I y := (fun y ↦ sharpL (TangentSpace I y)
    (cov.divergenceBilin h y)) - (2 : ℝ)⁻¹ • PseudoRiemannian.gradient I f with hV
  have hA : ∑ j, LinearMap.trace ℝ (TangentSpace I x) (L₁ j) = cov.divergence V x := by
    have h1 (j : Fin (Module.finrank ℝ (TangentSpace I x))) :
        LinearMap.trace ℝ (TangentSpace I x) (L₁ j) =
          ∑ i, pseudoInner ℝ (c i) (DδΓ (b i) (c j) (b j)) := by
      rw [trace_eq_sum_inner b]
      rfl
    have h2 (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
        ∑ j, pseudoInner ℝ (c i) (DδΓ (b i) (c j) (b j)) = pseudoInner ℝ (c i) (cov V x (b i)) := by
      rw [← hcov.isPseudoMetricCompatible.metricTrace_homBundle_leviCivitaVariation hh hsymm,
        metricTrace_eq_sum_swap b]
      simp [c, hDδΓ]
    simp only [h1]
    rw [Finset.sum_comm]
    simp only [h2]
    rw [divergence_apply, trace_eq_sum_inner b]
    rfl
  have hgrad' : MDiffAt (T% ((2 : ℝ)⁻¹ • PseudoRiemannian.gradient I f)) x :=
    mdifferentiableAt_const.smul_section hgrad
  rw [hA, hB, hV, cov.divergence_sub hdiv hgrad', cov.divergence_const_smul _ hgrad, laplacian,
    smul_eq_mul]
  ring

/-- The first variation of scalar curvature (Besse 1.174(e)): for any connections `∇ˢ` that are
Levi-Civita for `g + s h` near `x` for `s` near `0`, `s ↦ tr ((g + s h)⁻¹ ∘ Ricˢ)` at `x` has
derivative `-⟨h, Ric⟩_g + div div h - Δ (tr_g h)` at `s = 0`, in every signature and dimension.
This trace is the scalar curvature of `g + s h` once that form is installed as the metric
(`Bundle.ContMDiffPseudoRiemannianMetric.scalarCurvature_eq_trace_inverse_comp_ricci`). Here
`⟨h, Ric⟩_g = h_{ab} Ric^{ab}` (`metricInner`), `div div h = div ((div h)♯)` with `divergenceBilin`,
and `Δ = div ∘ grad` is the library's Laplacian (O'Neill, Definition 3.50; `Σ ∂²/∂xᵢ²` on Euclidean
space). At `s = 0` the trace is the library's `scalarCurvature`
(`PseudoInnerProductSpace.inverse_flatEquiv`). The family exists
(`IsPseudoLeviCivitaConnection.exists_leviCivita_family`); `hasDerivAt_scalarCurvature_add_smul` is
the form along `leviCivitaFamily`. -/
theorem IsPseudoLeviCivitaConnection.hasDerivAt_scalarCurvature
    (hcov : cov.IsPseudoLeviCivitaConnection)
    {covs : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
    [∀ s, ContMDiffCovariantDerivative (covs s) 1]
    (hh : ∀ᶠ y in 𝓝 x, ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h) y)
    (hsymm : ∀ᶠ y in 𝓝 x, ∀ a b, h y a b = h y b a)
    (hcovs : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ᶠ y in 𝓝 x, (covs s).torsion y = 0 ∧
      (covs s).homBundle ((covs s).homBundle (trivial I M ℝ))
        (fun z ↦ ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I z)).symm :
          TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) + s • h z) y = 0) :
    HasDerivAt (fun s ↦ LinearMap.trace ℝ (TangentSpace I x)
        (((((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm :
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) + s • h x).inverse) ∘L
            (covs s).ricci x).toLinearMap)
      (-metricInner (h x) (cov.ricci x) +
        (cov.divergence (fun y ↦ sharpL (TangentSpace I y) (cov.divergenceBilin h y)) x -
          cov.laplacian (fun y ↦ metricTrace (h y)) x)) 0 := by
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  -- At `s = 0` the curvature is that of `∇`.
  have hD0 := (hcov.eventually_difference_eq_smul (hh.self_of_nhds.mdifferentiableAt (by norm_num))
    hsymm.self_of_nhds (hcovs.mono fun s hs ↦ hs.self_of_nhds)).self_of_nhds
  have hDD0 := (hcov.eventually_homBundle_difference_eq_smul hh hsymm hcovs).self_of_nhds
  simp only [zero_smul] at hD0 hDD0
  have hR0 : (covs 0).ricci x = cov.ricci x := by
    ext v w
    rw [ricci_apply, ricci_apply]
    congr 1
    ext u
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [cov.curvatureTensor_eq_add_difference_of_torsion_eq_zero (covs 0) hcov.torsion x u v w]
    simp [hD0, hDD0]
  have hk (v w : TangentSpace I x) : ContinuousAt (fun s ↦ (covs s).ricci x v w) 0 :=
    (hcov.hasDerivAt_ricci hh hsymm hcovs v w).continuousAt
  have h := hasDerivAt_trace_inverse_flatEquiv_add_smul_comp_of_hasDerivAt (h x) hk
    (hcov.hasDerivAt_metricTrace_ricci hh hsymm hcovs)
  rwa [hR0, ← metricInner_eq_trace_sharpL_of_symm_left ⟨hsymm.self_of_nhds⟩] at h

/-- The contracted **Palatini identity** along `leviCivitaFamily`: for `h` `C²` and symmetric
near `x`, `tr_g δRic = div div h - Δ (tr_g h)` for the Levi-Civita connections of `g + s h` near
`x` (`leviCivitaFamily`). -/
theorem IsPseudoLeviCivitaConnection.hasDerivAt_metricTrace_ricci_add_smul
    (hcov : cov.IsPseudoLeviCivitaConnection)
    (hh : ∀ᶠ y in 𝓝 x, ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h) y)
    (hsymm : ∀ᶠ y in 𝓝 x, ∀ a b, h y a b = h y b a) :
    HasDerivAt (fun s ↦ metricTrace ((cov.leviCivitaFamily h x s).ricci x))
      (cov.divergence (fun y ↦ sharpL (TangentSpace I y) (cov.divergenceBilin h y)) x -
        cov.laplacian (fun y ↦ metricTrace (h y)) x) 0 :=
  hcov.hasDerivAt_metricTrace_ricci hh hsymm (hcov.eventually_leviCivita_leviCivitaFamily hh hsymm)

/-- The first variation of scalar curvature along `leviCivitaFamily` (Besse 1.174(e)): for every
`h` that is `C²` and symmetric near `x`, the scalar curvature `tr ((g + s h)⁻¹ ∘ Ricˢ)` at `x` of
the Levi-Civita connections `∇ˢ` of `g + s h` near `x` (`leviCivitaFamily`) has derivative
`-⟨h, Ric⟩_g + div div h - Δ (tr_g h)` at `s = 0`, in every signature and dimension. -/
theorem IsPseudoLeviCivitaConnection.hasDerivAt_scalarCurvature_add_smul
    (hcov : cov.IsPseudoLeviCivitaConnection)
    (hh : ∀ᶠ y in 𝓝 x, ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h) y)
    (hsymm : ∀ᶠ y in 𝓝 x, ∀ a b, h y a b = h y b a) :
    HasDerivAt (fun s ↦ LinearMap.trace ℝ (TangentSpace I x)
        (((((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm :
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) + s • h x).inverse) ∘L
            (cov.leviCivitaFamily h x s).ricci x).toLinearMap)
      (-metricInner (h x) (cov.ricci x) +
        (cov.divergence (fun y ↦ sharpL (TangentSpace I y) (cov.divergenceBilin h y)) x -
          cov.laplacian (fun y ↦ metricTrace (h y)) x)) 0 :=
  hcov.hasDerivAt_scalarCurvature hh hsymm (hcov.eventually_leviCivita_leviCivitaFamily hh hsymm)

end Contraction

end CovariantDerivative
