/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.VectorSpace
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.MFDeriv.Opens

/-!
# Levi-Civita connection and curvature on an open subset of a vector space

An open subset `U : Opens V` of a finite-dimensional vector space is a manifold through Mathlib's
`TopologicalSpace.Opens.instChartedSpace`; all of its charts restrict the identity, so the chart
frame of the tangent bundle of `U` reads a vector `v` at `x` as `tangentSpaceCastModel 𝓘(ℝ, V) x v`
(`Opens.continuousLinearMapAt_trivializationAt`). A metric on `U` is read in these charts through
a field of forms `g : V → (V →L[ℝ] V →L[ℝ] ℝ)`: the defining hypothesis is `⟪u, v⟫ = g x u v` at
every `x : U` on readouts, and `g` is arbitrary off `U`. Then `metricInChart 𝓘(ℝ, V) x₀ = g` on
`U` for every chart (`Opens.metricInChart_eq_of_inner_eq`). This is the coordinate patch of
Schwarzschild–de Sitter and of FLRW on a time interval, where the metric degenerates or is
undefined outside the patch.

The library's Levi-Civita connection, curvature tensor, Ricci and scalar curvature on `U` are
computed by the Christoffel symbols `christoffel g`: these are the chart theorems of
`Mathlib/Geometry/Manifold/PseudoRiemannian/Coordinates.lean` (O'Neill, Proposition 3.13 and
Lemma 3.38, the latter with the sign `R = -R^{O'Neill}` of `CovariantDerivative.curvature`) read in
the inclusion chart. They are theorems about the existing objects; no second connection is
defined.

The static form `-f(r) dt² + dr² / f(r)`, wherever `f` is `C²` and nonvanishing, closes the file:
it is the `(t, r)` base of every static spherically, planarly or hyperbolically symmetric
spacetime (Schwarzschild, Reissner–Nordström, Kottler, BTZ), the base of their warped products
with a surface. Its Christoffel symbols are `Γ^t_{tr} = f' / 2f`, `Γ^r_{tt} = f f' / 2`,
`Γ^r_{rr} = -f' / 2f`, and it has constant curvature `K = -f'' / 2` at each point, so
`Ric = -(f'' / 2) g` and `scal = -f''`. The two-dimensional flat FLRW form `-dt² + a(t)² dx²`, a
special case of the warped products of `PseudoRiemannian/WarpedProduct`, is checked in
`tests/OpenSubset.lean`.

## Main definitions

* `TopologicalSpace.Opens.metricOfContDiffOn U g symm nondegenerate hg`: the metric on `U`
  given by a field of forms that is `C^n`, symmetric and nondegenerate on `U`.

## Main statements

* `TopologicalSpace.Opens.extChartAt_eq_coe`, `extChartAt_symm_apply`, `mem_extChartAt_target`,
  `continuousLinearMapAt_trivializationAt`, `symmL_trivializationAt`, `mvfderiv_comp_val`: every
  chart of `U` is the inclusion (with `mfderiv_val` from `MFDeriv/Opens.lean`).
* `TopologicalSpace.Opens.contMDiffAt_bilinearForm_iff`: a field of bilinear forms on `U` is
  `C^n` exactly when its coordinate map is; `isContMDiffPseudoRiemannianBundle_iff_contDiffOn`
  is the metric version and `inner_metricOfContDiffOn` reads the constructed metric.
* `TopologicalSpace.Opens.metricInChart_eq_of_inner_eq`, `christoffel_metricInChart_eventuallyEq`:
  the metric of `U` in its charts.
* `CovariantDerivative.IsLeviCivitaConnection.curvatureTensor_opens`: **the curvature tensor on
  `U` in coordinates** (O'Neill, Lemma 3.38); `ricci_eq_trace_opens` and
  `PseudoRiemannian.scalarCurvature_eq_trace_opens` are the contractions.
* `CovariantDerivative.IsLeviCivitaConnection.hessian_coord_opens`:
  `Hess φ (u, w) = D²φ(u, w) - Dφ(Γ(u, w))`.
* The static form `-f(r) dt² + dr² / f(r)`: `PseudoRiemannian.contDiffOn_of_static`,
  `isInvertible_of_static`, `christoffel_of_static`, `fderiv_christoffel_of_static`,
  `curvature_christoffel_of_static`, `ne_zero_of_static_opens`, and on `U`
  `CovariantDerivative.IsLeviCivitaConnection.hasConstantCurvatureAt_of_static_opens`,
  `curvatureTensor_of_static_opens`, `ricci_of_static_opens`, `scalarCurvature_of_static_opens`:
  **constant curvature `-f'' / 2`**.

## Implementation notes

The readout `tangentSpaceCastModel 𝓘(ℝ, V) x` is the chart frame of `U` at every point; the
hypothesis on `g` is stated with it so that the metrics built by `Opens.metricOfContDiffOn`
satisfy it by `rfl` (`inner_metricOfContDiffOn`). The earlier coordinate map `Opens.coord` of a
vector field, extended by `0`, is deprecated: the chart theorems read fields through the chart
frame instead.

`Bundle` is not opened: its instances slow down elaboration here.

## References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), chapter 3.
-/

open NormedSpace PseudoInnerProductSpace ContinuousLinearMap CovariantDerivative PseudoRiemannian
  TopologicalSpace
open scoped Manifold ContDiff Topology

/-! ### The chart of an open subset -/

namespace TopologicalSpace.Opens

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (U : Opens V)

public section

omit [NormedSpace ℝ V] in
/-- Every chart of `U` is defined on all of `U`. -/
theorem mem_chartAt_source (x₀ x : U) : x ∈ (chartAt V x₀).source := by
  simp [TopologicalSpace.Opens.chartAt_eq, chartAt_self_eq]

/-- **Every chart of `U` is the inclusion.** -/
@[simp]
theorem extChartAt_eq_coe (x₀ x : U) : extChartAt 𝓘(ℝ, V) x₀ x = x := by
  simp [TopologicalSpace.Opens.chartAt_eq, chartAt_self_eq]

theorem mem_extChartAt_target (x₀ : U) {y : V} (hy : y ∈ U) :
    y ∈ (extChartAt 𝓘(ℝ, V) x₀).target := by
  have h := (extChartAt 𝓘(ℝ, V) x₀).map_source (x := ⟨y, hy⟩)
    (by rw [extChartAt_source]; exact U.mem_chartAt_source x₀ _)
  rwa [extChartAt_eq_coe] at h

theorem extChartAt_symm_apply (x₀ : U) {y : V} (hy : y ∈ U) :
    (extChartAt 𝓘(ℝ, V) x₀).symm y = ⟨y, hy⟩ := by
  have h := (extChartAt 𝓘(ℝ, V) x₀).left_inv (x := ⟨y, hy⟩)
    (by rw [extChartAt_source]; exact U.mem_chartAt_source x₀ _)
  rwa [extChartAt_eq_coe] at h

/-- The preferred trivialization of the tangent bundle of `U` reads vectors through the identity:
all charts of `U` restrict the identity of `V`. -/
theorem trivializationAt_snd (x₀ x : U) (v : TangentSpace 𝓘(ℝ, V) x) :
    (trivializationAt V (TangentSpace 𝓘(ℝ, V)) x₀ ⟨x, v⟩).2 =
      tangentSpaceCastModel 𝓘(ℝ, V) x v := by
  rw [TangentBundle.trivializationAt_apply]
  change tangentCoordChange 𝓘(ℝ, V) x x x v = v
  exact tangentCoordChange_self (mem_extChartAt_source x)

/-- The inverse of the preferred trivialization of the tangent bundle of `U` is the identity on
fibres. -/
theorem trivializationAt_symm (x₀ x : U) (v : V) :
    (trivializationAt V (TangentSpace 𝓘(ℝ, V)) x₀).symm x v = v := by
  rw [← Bundle.Trivialization.symmL_apply (R := ℝ) _ (mem_chart_source V x),
    TangentBundle.symmL_trivializationAt_eq_core (b₀ := x₀) (b := x) (mem_chart_source V x)]
  exact (tangentBundleCore 𝓘(ℝ, V) U).coordChange_self _ _ (mem_chart_source V x) v

/-- **The chart frame of `U` is the canonical identification**: every chart restricts the
identity of `V`. -/
theorem continuousLinearMapAt_trivializationAt (x₀ x : U) (v : TangentSpace 𝓘(ℝ, V) x) :
    (trivializationAt V (TangentSpace 𝓘(ℝ, V)) x₀).continuousLinearMapAt ℝ x v =
      tangentSpaceCastModel 𝓘(ℝ, V) x v := by
  have hx : x ∈ (trivializationAt V (TangentSpace 𝓘(ℝ, V)) x₀).baseSet := by
    simpa using U.mem_chartAt_source x₀ x
  rw [← U.trivializationAt_snd x₀ x v]
  exact (trivializationAt V (TangentSpace 𝓘(ℝ, V)) x₀).continuousLinearMapAt_apply_of_mem ℝ hx v

/-- The inverse chart frame of `U` is the canonical identification. -/
theorem symmL_trivializationAt (x₀ x : U) (v : V) :
    (trivializationAt V (TangentSpace 𝓘(ℝ, V)) x₀).symmL ℝ x v =
      (tangentSpaceCastModel 𝓘(ℝ, V) x).symm v := by
  have hx : x ∈ (trivializationAt V (TangentSpace 𝓘(ℝ, V)) x₀).baseSet := by
    simpa using U.mem_chartAt_source x₀ x
  rw [Bundle.Trivialization.symmL_apply _ hx, U.trivializationAt_symm x₀ x v]
  rfl

variable {U}

theorem mdifferentiableAt_comp_val_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : V → F} {x : U} :
    MDiffAt (φ ∘ (Subtype.val : U → V)) x ↔ DifferentiableAt ℝ φ x :=
  ((differentiableWithinAt_localInvariantProp).liftPropAt_iff_comp_subtype_val φ x).symm.trans
    mdifferentiableAt_iff_differentiableAt

/-- The manifold derivative of a function on `U` is the derivative of the function on `V` it
restricts; no differentiability is needed, both sides being `0` otherwise. -/
theorem mvfderiv_comp_val {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : V → F)
    (x : U) (v : TangentSpace 𝓘(ℝ, V) x) :
    mvfderiv 𝓘(ℝ, V) (φ ∘ (Subtype.val : U → V)) x v =
      fderiv ℝ φ x (tangentSpaceCastModel 𝓘(ℝ, V) x v) := by
  by_cases hφ : DifferentiableAt ℝ φ x
  · rw [mvfderiv_comp x (mdifferentiableAt_iff_differentiableAt.mpr hφ)
      ((contMDiff_subtype_val (n := 1) x).mdifferentiableAt one_ne_zero), mvfderiv_eq_fderiv]
    change fderiv ℝ φ x (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (Subtype.val : U → V) x v) = _
    rw [mfderiv_val]
    rfl
  · have h : ¬ MDiffAt (φ ∘ (Subtype.val : U → V)) x := mt mdifferentiableAt_comp_val_iff.mp hφ
    simp [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt h,
      fderiv_zero_of_not_differentiableAt hφ]

/-- **Bilinear forms on the tangent bundle of `U` are read through the identity chart.** The
regularity of a field of bilinear forms as a section is the regularity of its coordinate map. -/
theorem contMDiffAt_bilinearForm_iff {n : ℕ∞ω} {g : V → V →L[ℝ] V →L[ℝ] ℝ} {x₀ : U} :
    ContMDiffAt 𝓘(ℝ, V) (𝓘(ℝ, V).prod 𝓘(ℝ, V →L[ℝ] V →L[ℝ] ℝ)) n
      (fun x : U ↦ Bundle.TotalSpace.mk' (V →L[ℝ] V →L[ℝ] ℝ)
        (E := fun x : U ↦ TangentSpace 𝓘(ℝ, V) x →L[ℝ] TangentSpace 𝓘(ℝ, V) x →L[ℝ] ℝ) x
          (g x)) x₀ ↔
      ContDiffAt ℝ n g x₀ := by
  have hread (x : U)
      (ϕ : TangentSpace 𝓘(ℝ, V) x →L[ℝ] TangentSpace 𝓘(ℝ, V) x →L[ℝ] ℝ) :
      inCoordinates V (TangentSpace 𝓘(ℝ, V)) (V →L[ℝ] ℝ)
        (fun b ↦ TangentSpace 𝓘(ℝ, V) b →L[ℝ] ℝ) x₀ x x₀ x ϕ = ϕ := by
    ext v w
    rw [inCoordinates_apply_eq₂ (mem_chart_source V x) (mem_chart_source V x) (by trivial)]
    simp [trivializationAt_symm]
    rfl
  refine (contMDiffAt_hom_bundle _).trans ((and_iff_right contMDiffAt_id).trans ?_)
  rw [Iff.of_eq (congrArg (ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V →L[ℝ] V →L[ℝ] ℝ) n · x₀)
    (funext fun x ↦ hread x (g x)))]
  exact contMDiffAt_subtype_iff.trans contMDiffAt_iff_contDiffAt

end

@[expose] public section

/-- **The metric on `U` given by a field of forms** `g : V → (V →L[ℝ] V →L[ℝ] ℝ)`, `C^n`,
symmetric and nondegenerate on `U` and arbitrary elsewhere; `g x` acts on the tangent space at
`x`. -/
noncomputable def metricOfContDiffOn {n : ℕ∞ω} (g : V → V →L[ℝ] V →L[ℝ] ℝ)
    (symm : ∀ (x : U) (v w : V), g x v w = g x w v)
    (nondegenerate : ∀ (x : U) (v : V), (∀ w, g x v w = 0) → v = 0)
    (hg : ContDiffOn ℝ n g U) : PseudoRiemannianMetric 𝓘(ℝ, V) n U where
  metric x := g x
  symm x := symm x
  nondegenerate x := nondegenerate x
  contMDiff x := contMDiffAt_bilinearForm_iff.mpr (hg.contDiffAt (U.isOpen.mem_nhds x.2))

end

public section

/-- The constructed metric pairs tangent vectors by its data: it satisfies the defining hypothesis
of this file. -/
theorem inner_metricOfContDiffOn {n : ℕ∞ω} (g : V → V →L[ℝ] V →L[ℝ] ℝ)
    (symm : ∀ (x : U) (v w : V), g x v w = g x w v)
    (nondegenerate : ∀ (x : U) (v : V), (∀ w, g x v w = 0) → v = 0)
    (hg : ContDiffOn ℝ n g U) :
    letI := (U.metricOfContDiffOn g symm nondegenerate hg).toPseudoInnerProductSpace
    ∀ (x : U) (u v : TangentSpace 𝓘(ℝ, V) x), inner ℝ u v =
      g x (tangentSpaceCastModel 𝓘(ℝ, V) x u) (tangentSpaceCastModel 𝓘(ℝ, V) x v) :=
  fun _ _ _ ↦ rfl

end

variable {U}

/-! ### Metrics read by a field of forms -/

section Metric

variable [∀ x : U, PseudoInnerProductSpace ℝ (TangentSpace 𝓘(ℝ, V) x)]
  {g : V → V →L[ℝ] V →L[ℝ] ℝ}
  (hg : ∀ (x : U) (u v : TangentSpace 𝓘(ℝ, V) x),
    inner ℝ u v = g x (tangentSpaceCastModel 𝓘(ℝ, V) x u) (tangentSpaceCastModel 𝓘(ℝ, V) x v))

include hg

public section

/-- Nondegeneracy in coordinates: `g x` is an isomorphism from `V` onto its dual. -/
theorem isInvertible_of_inner_eq [FiniteDimensional ℝ V] (x : U) : (g x).IsInvertible :=
  ⟨flatEquiv (TangentSpace 𝓘(ℝ, V) x), by
    ext u v
    exact (flatEquiv_apply (E := TangentSpace 𝓘(ℝ, V) x) u v).trans (hg x u v)⟩

theorem symm_of_inner_eq (x : U) (u v : V) : g x u v = g x v u := by
  have h := hg x ((tangentSpaceCastModel 𝓘(ℝ, V) x).symm u)
    ((tangentSpaceCastModel 𝓘(ℝ, V) x).symm v)
  have h' := hg x ((tangentSpaceCastModel 𝓘(ℝ, V) x).symm v)
    ((tangentSpaceCastModel 𝓘(ℝ, V) x).symm u)
  simp only [ContinuousLinearEquiv.apply_symm_apply] at h h'
  rw [← h, ← h', inner_comm]

theorem eventually_symm_of_inner_eq (x : U) :
    ∀ᶠ y in 𝓝 (x : V), ∀ u v, g y u v = g y v u := by
  filter_upwards [U.isOpen.mem_nhds x.2] with y hy using symm_of_inner_eq hg ⟨y, hy⟩

/-- **Metric regularity on `U` is coordinate regularity on `U`.** -/
theorem isContMDiffPseudoRiemannianBundle_iff_contDiffOn {n : ℕ∞ω} :
    IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, V) n V (TangentSpace 𝓘(ℝ, V) : U → Type _) ↔
      ContDiffOn ℝ n g U := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨g', hg', heq⟩ := h.exists_contMDiff
    have he : (fun y : U ↦ Bundle.TotalSpace.mk' (V →L[ℝ] V →L[ℝ] ℝ)
          (E := fun y : U ↦ TangentSpace 𝓘(ℝ, V) y →L[ℝ] TangentSpace 𝓘(ℝ, V) y →L[ℝ] ℝ) y
            (g' y)) =
        fun y : U ↦ Bundle.TotalSpace.mk' (V →L[ℝ] V →L[ℝ] ℝ)
          (E := fun y : U ↦ TangentSpace 𝓘(ℝ, V) y →L[ℝ] TangentSpace 𝓘(ℝ, V) y →L[ℝ] ℝ) y
            (g y) := by
      funext y
      congr 1
      ext u v
      exact (heq y u v).symm.trans (hg y u v)
    have h' := hg' ⟨x, hx⟩
    rw [he] at h'
    exact (contMDiffAt_bilinearForm_iff.mp h').contDiffWithinAt
  · exact ⟨fun x ↦ g x,
      fun x ↦ contMDiffAt_bilinearForm_iff.mpr (h.contDiffAt (U.isOpen.mem_nhds x.2)), hg⟩

/-- Raising an index on `U` is the inverse of the coordinate form. -/
theorem tangentSpaceCastModel_sharpL [FiniteDimensional ℝ V] (x : U)
    (η : TangentSpace 𝓘(ℝ, V) x →L[ℝ] ℝ) :
    tangentSpaceCastModel 𝓘(ℝ, V) x (sharpL (TangentSpace 𝓘(ℝ, V) x) η) =
      (g x).inverse (η ∘L ((tangentSpaceCastModel 𝓘(ℝ, V) x).symm :
        V →L[ℝ] TangentSpace 𝓘(ℝ, V) x)) := by
  symm
  rw [(isInvertible_of_inner_eq hg x).inverse_apply_eq]
  ext w
  rw [comp_apply, ContinuousLinearEquiv.coe_coe,
    ← inner_sharpL_left (E := TangentSpace 𝓘(ℝ, V) x), hg x,
    ContinuousLinearEquiv.apply_symm_apply]

/-- **The metric of `U` in its charts**: every chart of `U` restricts the identity of `V`, so on
`U` the metric components in the chart at any `x₀ : U` are the field of forms reading the metric. -/
theorem metricInChart_eq_of_inner_eq (x₀ : U) {y : V} (hy : y ∈ U) :
    metricInChart 𝓘(ℝ, V) x₀ y = g y := by
  ext v w
  rw [metricInChart_apply_of_mem_target (U.mem_extChartAt_target x₀ hy),
    U.extChartAt_symm_apply x₀ hy, U.symmL_trivializationAt, U.symmL_trivializationAt,
    hg ⟨y, hy⟩, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- Near every point of `U`, the metric components in the chart at any `x₀ : U` are `g`. -/
theorem metricInChart_eventuallyEq (x₀ x : U) :
    metricInChart 𝓘(ℝ, V) x₀ =ᶠ[𝓝 (x : V)] g := by
  filter_upwards [U.isOpen.mem_nhds x.2] with y hy using metricInChart_eq_of_inner_eq hg x₀ hy

/-- Near every point of `U`, the Christoffel symbols of the metric in any chart of `U` are those
of `g`. -/
theorem christoffel_metricInChart_eventuallyEq (x₀ x : U) :
    christoffel (metricInChart 𝓘(ℝ, V) x₀) =ᶠ[𝓝 (x : V)] christoffel g := by
  filter_upwards [U.isOpen.mem_nhds x.2] with y hy
  exact (metricInChart_eventuallyEq hg x₀ ⟨y, hy⟩).christoffel_eq

end

end Metric

end TopologicalSpace.Opens


/-! ### The Levi-Civita connection and its curvature on `U` -/

section Opens

open TopologicalSpace.Opens

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {U : Opens V} [∀ x : U, PseudoInnerProductSpace ℝ (TangentSpace 𝓘(ℝ, V) x)]
  {g : V → V →L[ℝ] V →L[ℝ] ℝ}
  (hg : ∀ (x : U) (u v : TangentSpace 𝓘(ℝ, V) x),
    inner ℝ u v = g x (tangentSpaceCastModel 𝓘(ℝ, V) x u) (tangentSpaceCastModel 𝓘(ℝ, V) x v))

include hg

namespace PseudoRiemannian

public section

/-- **Scalar curvature on `U` in coordinates** is the trace of `g⁻¹ Ric`. Neither torsion-freeness
nor metric compatibility is used. -/
theorem scalarCurvature_eq_trace_opens
    {cov : CovariantDerivative 𝓘(ℝ, V) V (TangentSpace 𝓘(ℝ, V) : U → Type _)}
    [ContMDiffCovariantDerivative cov 1] (x : U) :
    cov.scalarCurvature x =
      LinearMap.trace ℝ V ((g x).inverse ∘L cov.ricci x).toLinearMap := by
  rw [scalarCurvature, ← LinearMap.trace_conj' _ (tangentSpaceCastModel 𝓘(ℝ, V) x).toLinearEquiv]
  congr 1
  ext w
  change tangentSpaceCastModel 𝓘(ℝ, V) x (sharpL (TangentSpace 𝓘(ℝ, V) x)
    (cov.ricci x ((tangentSpaceCastModel 𝓘(ℝ, V) x).symm w))) = _
  rw [tangentSpaceCastModel_sharpL hg]
  rfl

end

end PseudoRiemannian

namespace CovariantDerivative.IsLeviCivitaConnection

variable [IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, V) 1 V (TangentSpace 𝓘(ℝ, V) : U → Type _)]
  {cov : CovariantDerivative 𝓘(ℝ, V) V (TangentSpace 𝓘(ℝ, V) : U → Type _)}

public section

/-- **The Hessian of a function on `U` in coordinates**,
`Hess φ (u, w) = D²φ(u, w) - Dφ(Γ(u, w))`. -/
theorem hessian_coord_opens (hcov : cov.IsLeviCivitaConnection) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : V → F} {x : U} (hφ : ContDiffAt ℝ 2 φ x)
    (u w : V) :
    cov.hessian (trivial 𝓘(ℝ, V) U F) (φ ∘ Subtype.val) x
        ((tangentSpaceCastModel 𝓘(ℝ, V) x).symm u) ((tangentSpaceCastModel 𝓘(ℝ, V) x).symm w) =
      fderiv ℝ (fderiv ℝ φ) x u w - fderiv ℝ φ x (christoffel g x u w) := by
  set eT := trivializationAt V (TangentSpace 𝓘(ℝ, V)) x
  have hcw : (fun y : U ↦ (tangentSpaceCastModel 𝓘(ℝ, V) y).symm w) =
      fun y ↦ eT.symmL ℝ y w := funext fun y ↦ (U.symmL_trivializationAt x y w).symm
  have hcd : MDiffAt (T% (fun y : U ↦ (tangentSpaceCastModel 𝓘(ℝ, V) y).symm w)) x :=
    ((((eT.contMDiffOn_symmL_const (n := 1) w).congr fun y _ ↦ by
      rw [U.symmL_trivializationAt])).contMDiffAt (eT.open_baseSet.mem_nhds
        (by simp [eT]))).mdifferentiableAt one_ne_zero
  have hf : CMDiffAt 2 (φ ∘ (Subtype.val : U → V)) x :=
    contMDiffAt_subtype_iff.mpr (contMDiffAt_iff_contDiffAt.mpr hφ)
  have h := cov.hessian_trivial_apply hf hcd ((tangentSpaceCastModel 𝓘(ℝ, V) x).symm u)
  have h1 : (fun y : U ↦ mvfderiv 𝓘(ℝ, V) (φ ∘ Subtype.val) y
      ((tangentSpaceCastModel 𝓘(ℝ, V) y).symm w)) = (fun z ↦ fderiv ℝ φ z w) ∘ Subtype.val := by
    funext y
    rw [mvfderiv_comp_val, ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have hdφ : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by rw [one_add_one_eq_two])).differentiableAt one_ne_zero
  have hΓ : tangentSpaceCastModel 𝓘(ℝ, V) x
      (cov (fun y : U ↦ (tangentSpaceCastModel 𝓘(ℝ, V) y).symm w) x
        ((tangentSpaceCastModel 𝓘(ℝ, V) x).symm u)) = christoffel g x u w := by
    rw [← U.continuousLinearMapAt_trivializationAt x x, hcw,
      hcov.continuousLinearMapAt_apply_symmL (U.mem_chartAt_source x x),
      U.continuousLinearMapAt_trivializationAt, ContinuousLinearEquiv.apply_symm_apply,
      extChartAt_eq_coe, (christoffel_metricInChart_eventuallyEq hg x x).eq_of_nhds]
  rw [h, h1, mvfderiv_comp_val, mvfderiv_comp_val, hΓ,
    fderiv_clm_apply hdφ (differentiableAt_const w)]
  simp

section Riemann

variable [ContMDiffCovariantDerivative cov 1]

/-- **The curvature tensor on `U` in coordinates**,
`R(u, v)w = ∂_u Γ(v, w) - ∂_v Γ(u, w) + Γ(u, Γ(v, w)) - Γ(v, Γ(u, w))`, with the library's sign
convention `R(X, Y) = ∇_X ∇_Y - ∇_Y ∇_X - ∇_[X, Y]`: the chart formula
`IsLeviCivitaConnection.continuousLinearMapAt_curvatureTensor` in the inclusion chart. -/
theorem curvatureTensor_opens (hcov : cov.IsLeviCivitaConnection) (x : U) (u v w : V) :
    tangentSpaceCastModel 𝓘(ℝ, V) x (cov.curvatureTensor x
      ((tangentSpaceCastModel 𝓘(ℝ, V) x).symm u) ((tangentSpaceCastModel 𝓘(ℝ, V) x).symm v)
        ((tangentSpaceCastModel 𝓘(ℝ, V) x).symm w)) =
      fderiv ℝ (christoffel g) x u v w - fderiv ℝ (christoffel g) x v u w +
        christoffel g x u (christoffel g x v w) -
        christoffel g x v (christoffel g x u w) := by
  have h := hcov.continuousLinearMapAt_curvatureTensor (U.mem_chartAt_source x x) u v w
  have hev := christoffel_metricInChart_eventuallyEq hg x x
  rw [U.symmL_trivializationAt, U.symmL_trivializationAt, U.symmL_trivializationAt,
    U.continuousLinearMapAt_trivializationAt, extChartAt_eq_coe, hev.fderiv_eq,
    hev.eq_of_nhds] at h
  exact h

/-- **Ricci curvature on `U` in coordinates**, the trace of `w ↦ R(w, u)v`:
`Ric(u, v) = ∂_k Γ^k_{uv} - ∂_u Γ^k_{kv} + Γ^k_{kl} Γ^l_{uv} - Γ^k_{ul} Γ^l_{kv}`. -/
theorem ricci_eq_trace_opens (hcov : cov.IsLeviCivitaConnection) (x : U) (u v : V) :
    cov.ricci x ((tangentSpaceCastModel 𝓘(ℝ, V) x).symm u)
        ((tangentSpaceCastModel 𝓘(ℝ, V) x).symm v) =
      LinearMap.trace ℝ V (((fderiv ℝ (christoffel g) x).flip u).flip v).toLinearMap -
        LinearMap.trace ℝ V ((fderiv ℝ (christoffel g) x u).flip v).toLinearMap +
        LinearMap.trace ℝ V ((christoffel g x).flip (christoffel g x u v)).toLinearMap -
        LinearMap.trace ℝ V
          ((christoffel g x u).comp ((christoffel g x).flip v)).toLinearMap := by
  rw [ricci_apply,
    ← LinearMap.trace_conj' _ (tangentSpaceCastModel 𝓘(ℝ, V) x).toLinearEquiv,
    ← map_sub, ← map_add, ← map_sub]
  congr 1
  ext w
  change tangentSpaceCastModel 𝓘(ℝ, V) x (cov.curvatureTensor x
    ((tangentSpaceCastModel 𝓘(ℝ, V) x).symm w) ((tangentSpaceCastModel 𝓘(ℝ, V) x).symm u)
      ((tangentSpaceCastModel 𝓘(ℝ, V) x).symm v)) = _
  rw [hcov.curvatureTensor_opens hg]
  simp

end Riemann

end

end CovariantDerivative.IsLeviCivitaConnection

end Opens

/-! ### The static form `-f(r) dt² + dr² / f(r)` -/

section StaticForm

variable {s : Set (ℝ × ℝ)} {f : ℝ → ℝ} {g : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ}
  (hgs : ∀ p ∈ s, ∀ u v : ℝ × ℝ, g p u v = -(f p.2 * (u.1 * v.1)) + u.2 * v.2 / f p.2)

include hgs

namespace PseudoRiemannian

public section

/-- The static form `-f(r) dt² + dr² / f(r)` is `C²` where `f` is `C²` and nonvanishing. -/
theorem contDiffOn_of_static (hf : ∀ p ∈ s, ContDiffAt ℝ 2 f p.2) (h0 : ∀ p ∈ s, f p.2 ≠ 0) :
    ContDiffOn ℝ 2 g s := by
  rw [contDiffOn_clm_apply]
  intro u
  rw [contDiffOn_clm_apply]
  intro v
  refine ContDiffOn.congr (fun p hp ↦ ?_) fun p hp ↦ hgs p hp u v
  have hfp := (hf p hp).comp p contDiffAt_snd
  exact ((hfp.mul contDiffAt_const).neg.add
    (contDiffAt_const.div hfp (h0 p hp))).contDiffWithinAt

/-- Where `f ≠ 0` the static form is nondegenerate, hence invertible. -/
theorem isInvertible_of_static {p : ℝ × ℝ} (hp : p ∈ s) (h0 : f p.2 ≠ 0) :
    (g p).IsInvertible := by
  refine isInvertible_of_nondegenerate fun v hv ↦ ?_
  have h1 := hv (1, 0)
  have h2 := hv (0, 1)
  rw [hgs p hp] at h1 h2
  simp only [mul_one, mul_zero, add_zero, neg_zero, zero_add, zero_div, neg_eq_zero] at h1 h2
  exact Prod.ext ((mul_eq_zero.mp h1).resolve_left h0) ((div_eq_zero_iff.mp h2).resolve_right h0)

/-- **The Christoffel symbols of `-f(r) dt² + dr² / f(r)`** on an open set where `f` is `C²` and
nonvanishing: `Γ^t_{tr} = Γ^t_{rt} = f' / 2f`, `Γ^r_{tt} = f f' / 2`, `Γ^r_{rr} = -f' / 2f`. -/
theorem christoffel_of_static (hs : IsOpen s) (hf : ∀ p ∈ s, ContDiffAt ℝ 2 f p.2)
    (h0 : ∀ p ∈ s, f p.2 ≠ 0) {p : ℝ × ℝ} (hp : p ∈ s) (u v : ℝ × ℝ) :
    christoffel g p u v = (deriv f p.2 / (2 * f p.2) * (u.1 * v.2 + u.2 * v.1),
      f p.2 * deriv f p.2 / 2 * (u.1 * v.1) - deriv f p.2 / (2 * f p.2) * (u.2 * v.2)) := by
  have hd : DifferentiableAt ℝ g p :=
    ((contDiffOn_of_static hgs hf h0).differentiableOn (by norm_num)).differentiableAt
      (hs.mem_nhds hp)
  have h0' := h0 p hp
  have hfd : HasDerivAt f (deriv f p.2) p.2 :=
    ((hf p hp).differentiableAt (by norm_num)).hasDerivAt
  have hD (h u v : ℝ × ℝ) : fderiv ℝ g p h u v =
      h.2 * (-(deriv f p.2 * (u.1 * v.1)) - deriv f p.2 / f p.2 ^ 2 * (u.2 * v.2)) := by
    have he : (fun y ↦ g y u v) =ᶠ[𝓝 p]
        fun y ↦ -(f y.2 * (u.1 * v.1)) + u.2 * v.2 / f y.2 := by
      filter_upwards [hs.mem_nhds hp] with y hy using hgs y hy u v
    have hF := (((hfd.mul_const (u.1 * v.1)).neg.add
      ((hasDerivAt_const p.2 (u.2 * v.2)).div hfd h0')).comp_hasFDerivAt p
        (hasFDerivAt_snd (𝕜 := ℝ) (p := p)))
    rw [fderiv_apply₂ hd, he.fderiv_eq,
      HasFDerivAt.fderiv (f := fun y : ℝ × ℝ ↦ -(f y.2 * (u.1 * v.1)) + u.2 * v.2 / f y.2) hF]
    simp
    field_simp
    ring
  have hinv := isInvertible_of_static hgs hp h0'
  refine hinv.injective (ext fun w ↦ ?_)
  rw [apply_christoffel hinv, hD, hD, hD, hgs p hp]
  field_simp
  ring

/-- The derivative of the Christoffel symbols of `-f(r) dt² + dr² / f(r)`. -/
theorem fderiv_christoffel_of_static (hs : IsOpen s) (hf : ∀ p ∈ s, ContDiffAt ℝ 2 f p.2)
    (h0 : ∀ p ∈ s, f p.2 ≠ 0) {p : ℝ × ℝ} (hp : p ∈ s) (h u v : ℝ × ℝ) :
    fderiv ℝ (christoffel g) p h u v =
      ((deriv (deriv f) p.2 * f p.2 - deriv f p.2 ^ 2) / (2 * f p.2 ^ 2) * h.2 *
          (u.1 * v.2 + u.2 * v.1),
        ((deriv f p.2 ^ 2 + f p.2 * deriv (deriv f) p.2) / 2 * (u.1 * v.1) -
          (deriv (deriv f) p.2 * f p.2 - deriv f p.2 ^ 2) / (2 * f p.2 ^ 2) * (u.2 * v.2)) *
          h.2) := by
  have hΓ : DifferentiableAt ℝ (christoffel g) p :=
    ((contDiffOn_christoffel (n := 1) hs
      (by rw [one_add_one_eq_two]; exact contDiffOn_of_static hgs hf h0)
      fun q hq ↦ isInvertible_of_static hgs hq (h0 q hq)).differentiableOn
        one_ne_zero).differentiableAt (hs.mem_nhds hp)
  have he : (fun y ↦ christoffel g y u v) =ᶠ[𝓝 p] fun y ↦
      (deriv f y.2 / (2 * f y.2) * (u.1 * v.2 + u.2 * v.1),
        f y.2 * deriv f y.2 / 2 * (u.1 * v.1) - deriv f y.2 / (2 * f y.2) * (u.2 * v.2)) := by
    filter_upwards [hs.mem_nhds hp] with y hy using christoffel_of_static hgs hs hf h0 hy u v
  have h0' := h0 p hp
  have hfd : HasDerivAt f (deriv f p.2) p.2 :=
    ((hf p hp).differentiableAt (by norm_num)).hasDerivAt
  have hdd : HasDerivAt (deriv f) (deriv (deriv f) p.2) p.2 :=
    (((hf p hp).derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hA := (hdd.div (hfd.const_mul 2) (mul_ne_zero two_ne_zero h0')).comp_hasFDerivAt p
    (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  have hB := ((hfd.mul hdd).div_const 2).comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  have hF := (hA.mul_const (u.1 * v.2 + u.2 * v.1)).prodMk
    ((hB.mul_const (u.1 * v.1)).sub (hA.mul_const (u.2 * v.2)))
  rw [fderiv_apply₂ hΓ, he.fderiv_eq, HasFDerivAt.fderiv (f := fun y : ℝ × ℝ ↦
    (deriv f y.2 / (2 * f y.2) * (u.1 * v.2 + u.2 * v.1),
      f y.2 * deriv f y.2 / 2 * (u.1 * v.1) - deriv f y.2 / (2 * f y.2) * (u.2 * v.2))) hF]
  simp
  constructor <;> field_simp

/-- **The coordinate curvature of `-f(r) dt² + dr² / f(r)`** has the constant-curvature form, with
the point-dependent coefficient `K = -f'' / 2`. -/
theorem curvature_christoffel_of_static (hs : IsOpen s) (hf : ∀ p ∈ s, ContDiffAt ℝ 2 f p.2)
    (h0 : ∀ p ∈ s, f p.2 ≠ 0) {p : ℝ × ℝ} (hp : p ∈ s) (u v w : ℝ × ℝ) :
    fderiv ℝ (christoffel g) p u v w - fderiv ℝ (christoffel g) p v u w +
        christoffel g p u (christoffel g p v w) -
        christoffel g p v (christoffel g p u w) =
      (-(deriv (deriv f) p.2 / 2)) • (g p v w • u - g p u w • v) := by
  rw [fderiv_christoffel_of_static hgs hs hf h0 hp,
    fderiv_christoffel_of_static hgs hs hf h0 hp, christoffel_of_static hgs hs hf h0 hp,
    christoffel_of_static hgs hs hf h0 hp, christoffel_of_static hgs hs hf h0 hp,
    christoffel_of_static hgs hs hf h0 hp, hgs p hp, hgs p hp]
  have h0' := h0 p hp
  ext <;> simp <;> field_simp <;> ring

@[deprecated (since := "2026-10-14")] alias christoffelOf_of_static := christoffel_of_static
@[deprecated (since := "2026-10-14")] alias fderiv_christoffelOf_of_static :=
  fderiv_christoffel_of_static
@[deprecated (since := "2026-10-14")] alias curvature_christoffelOf_of_static :=
  curvature_christoffel_of_static

end

end PseudoRiemannian

end StaticForm

/-! ### The static metric `-f(r) dt² + dr² / f(r)` on an open subset of `ℝ × ℝ` -/

section StaticOpens

open TopologicalSpace.Opens

variable {U : Opens (ℝ × ℝ)} [∀ p : U, PseudoInnerProductSpace ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) p)]
  {g : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ} {f : ℝ → ℝ}
  (hg : ∀ (p : U) (u v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p), inner ℝ u v =
    g p (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p u) (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p v))
  (hgs : ∀ p ∈ U, ∀ u v : ℝ × ℝ, g p u v = -(f p.2 * (u.1 * v.1)) + u.2 * v.2 / f p.2)

include hg hgs

namespace PseudoRiemannian

public section

/-- On `U`, the lapse of `-f(r) dt² + dr² / f(r)` vanishes nowhere: at a zero of `f`, the form
would vanish identically. -/
theorem ne_zero_of_static_opens (p : U) : f p.1.2 ≠ 0 := by
  intro h0
  have h : ((1, 0) : ℝ × ℝ) = 0 :=
    (Opens.isInvertible_of_inner_eq hg p).injective (ext fun w ↦ by simp [hgs p p.2, h0])
  simp at h

end

end PseudoRiemannian

variable (hf : ∀ p ∈ U, ContDiffAt ℝ 2 f p.2)

include hf

namespace CovariantDerivative.IsLeviCivitaConnection

variable [IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, ℝ × ℝ) 1 (ℝ × ℝ)
    (TangentSpace 𝓘(ℝ, ℝ × ℝ) : U → Type _)]
  {cov : CovariantDerivative 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ) : U → Type _)}
  [ContMDiffCovariantDerivative cov 1]

public section

/-- **The curvature of `-f(r) dt² + dr² / f(r)` on `U`** is that of constant curvature
`K = -f'' / 2` at each point. On `{r > 0, f(r) ≠ 0}` with `f` the Schwarzschild–de Sitter lapse,
this is the `(t, r)` base of the static patch. -/
theorem hasConstantCurvatureAt_of_static_opens (hcov : cov.IsLeviCivitaConnection) (p : U) :
    cov.HasConstantCurvatureAt (-(deriv (deriv f) p.1.2 / 2)) p := by
  have h0 (q : ℝ × ℝ) (hq : q ∈ U) : f q.2 ≠ 0 := ne_zero_of_static_opens hg hgs ⟨q, hq⟩
  intro u v w
  apply (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p).injective
  have h := hcov.curvatureTensor_opens hg p (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p u)
    (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p v) (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p w)
  simp only [ContinuousLinearEquiv.symm_apply_apply] at h
  rw [h, curvature_christoffel_of_static hgs U.isOpen hf h0 p.2, map_smul, map_sub, map_smul,
    map_smul, hg, hg]

/-- The curvature formula of `-f(r) dt² + dr² / f(r)` on `U`, with `K = -f'' / 2`. -/
theorem curvatureTensor_of_static_opens (hcov : cov.IsLeviCivitaConnection) (p : U)
    (u v w : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    cov.curvatureTensor p u v w =
      (-(deriv (deriv f) p.1.2 / 2)) • (inner ℝ v w • u - inner ℝ u w • v) :=
  hcov.hasConstantCurvatureAt_of_static_opens hg hgs hf p u v w

/-- **The Ricci curvature of `-f(r) dt² + dr² / f(r)` on `U`** is `-(f'' / 2) g`. -/
theorem ricci_of_static_opens (hcov : cov.IsLeviCivitaConnection) (p : U) :
    cov.ricci p = (-(deriv (deriv f) p.1.2 / 2)) • PseudoInnerProductSpace.innerSL := by
  rw [(hcov.hasConstantCurvatureAt_of_static_opens hg hgs hf p).ricci_eq]
  norm_num [Module.finrank_prod]

/-- **The scalar curvature of `-f(r) dt² + dr² / f(r)` on `U`** is `-f''`. -/
theorem scalarCurvature_of_static_opens (hcov : cov.IsLeviCivitaConnection) (p : U) :
    cov.scalarCurvature p = -deriv (deriv f) p.1.2 := by
  rw [(hcov.hasConstantCurvatureAt_of_static_opens hg hgs hf p).scalarCurvature_eq]
  norm_num [Module.finrank_prod]

end

end CovariantDerivative.IsLeviCivitaConnection

end StaticOpens

/-! ### Deprecated: coordinate maps of vector fields on `U` -/

namespace TopologicalSpace.Opens

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (U : Opens V)

@[expose] public section

/-- The coordinate map of a vector field on `U`, extended by `0` off `U`. -/
@[deprecated "read fields in the chart frame `trivializationAt V (TangentSpace 𝓘(ℝ, V)) x₀`"
  (since := "2026-10-15")]
noncomputable def coord (Y : ∀ y : U, TangentSpace 𝓘(ℝ, V) y) : V → V :=
  Function.extend Subtype.val (fun y : U ↦ tangentSpaceCastModel 𝓘(ℝ, V) y (Y y)) 0

end

public section

@[deprecated "read fields in the chart frame" (since := "2026-10-15")]
theorem coord_coe (Y : ∀ y : U, TangentSpace 𝓘(ℝ, V) y) (y : U) :
    U.coord Y y = tangentSpaceCastModel 𝓘(ℝ, V) y (Y y) :=
  Subtype.val_injective.extend_apply _ _ y

@[deprecated "read fields in the chart frame" (since := "2026-10-15")]
theorem coord_comp_val (Y : ∀ y : U, TangentSpace 𝓘(ℝ, V) y) :
    U.coord Y ∘ Subtype.val = fun y ↦ tangentSpaceCastModel 𝓘(ℝ, V) y (Y y) :=
  funext (U.coord_coe Y)

@[deprecated "read fields in the chart frame" (since := "2026-10-15")]
theorem coord_symm_eventuallyEq (f : V → V) (x : U) :
    U.coord (fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, V) y).symm (f y)) =ᶠ[𝓝 (x : V)] f := by
  filter_upwards [U.isOpen.mem_nhds x.2] with y hy
  rw [U.coord_coe _ ⟨y, hy⟩, ContinuousLinearEquiv.apply_symm_apply]

@[deprecated "`FiberBundle.extend` is the frame section of `symmL_trivializationAt`"
  (since := "2026-10-15")]
theorem extend_eq_const (x : U) (u : TangentSpace 𝓘(ℝ, V) x) :
    FiberBundle.extend V u =
      fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, V) y).symm (tangentSpaceCastModel 𝓘(ℝ, V) x u) := by
  funext y
  simp only [FiberBundle.extend]
  rw [trivializationAt_snd]
  exact U.trivializationAt_symm x y _

variable {U}

@[deprecated mdifferentiableAt_section (since := "2026-10-15")]
theorem mdifferentiableAt_section_iff {Y : ∀ y : U, TangentSpace 𝓘(ℝ, V) y} {x : U} :
    MDiffAt (T% Y) x ↔ DifferentiableAt ℝ (U.coord Y) x := by
  rw [mdifferentiableAt_section, ← mdifferentiableAt_comp_val_iff, coord_comp_val]
  simp only [trivializationAt_snd]

@[deprecated "read fields in the chart frame" (since := "2026-10-15")]
theorem coord_const_eventuallyEq (a : V) (x : U) :
    U.coord (fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, V) y).symm a) =ᶠ[𝓝 (x : V)] fun _ ↦ a :=
  U.coord_symm_eventuallyEq (fun _ ↦ a) x

@[deprecated "read fields in the chart frame" (since := "2026-10-15")]
theorem differentiableAt_coord_const (a : V) (x : U) :
    DifferentiableAt ℝ (U.coord (fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, V) y).symm a)) x :=
  (coord_const_eventuallyEq a x).differentiableAt_iff.mpr (differentiableAt_const a)

@[deprecated "read fields in the chart frame" (since := "2026-10-15")]
theorem fderiv_coord_const (a : V) (x : U) :
    fderiv ℝ (U.coord (fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, V) y).symm a)) x = 0 := by
  rw [(coord_const_eventuallyEq a x).fderiv_eq]
  exact fderiv_const_apply a

@[deprecated Bundle.Trivialization.contMDiffOn_symmL_const (since := "2026-10-15")]
theorem mdifferentiableAt_section_const (a : V) (x : U) :
    MDiffAt (T% (fun y : U ↦ (tangentSpaceCastModel 𝓘(ℝ, V) y).symm a)) x :=
  mdifferentiableAt_section_iff.mpr (differentiableAt_coord_const a x)

/-- **The Lie bracket on `U` in coordinates**, by naturality under the inclusion `U → V`. -/
@[deprecated "read fields in the chart frame (`Bundle.Trivialization.flatCovariantDerivative_sub`)"
  (since := "2026-10-15")]
theorem tangentSpaceCastModel_mlieBracket [CompleteSpace V]
    {X Y : ∀ y : U, TangentSpace 𝓘(ℝ, V) y} {x : U} (hX : MDiffAt (T% X) x)
    (hY : MDiffAt (T% Y) x) :
    tangentSpaceCastModel 𝓘(ℝ, V) x (VectorField.mlieBracket 𝓘(ℝ, V) X Y x) =
      fderiv ℝ (U.coord Y) x (tangentSpaceCastModel 𝓘(ℝ, V) x (X x)) -
        fderiv ℝ (U.coord X) x (tangentSpaceCastModel 𝓘(ℝ, V) x (Y x)) := by
  let X' : ∀ z : V, TangentSpace 𝓘(ℝ, V) z := fun z ↦ (fromTangentSpace z).symm (U.coord X z)
  let Y' : ∀ z : V, TangentSpace 𝓘(ℝ, V) z := fun z ↦ (fromTangentSpace z).symm (U.coord Y z)
  have hpull (Z : ∀ y : U, TangentSpace 𝓘(ℝ, V) y) :
      VectorField.mpullback 𝓘(ℝ, V) 𝓘(ℝ, V) Subtype.val
        (fun z : V ↦ (fromTangentSpace z).symm (U.coord Z z)) = Z := by
    funext y
    rw [VectorField.mpullback_apply, mfderiv_val, ContinuousLinearMap.inverse_equiv]
    simp [coord_coe]
  have hd (Z : ∀ y : U, TangentSpace 𝓘(ℝ, V) y) (hZ : MDiffAt (T% Z) x) :
      MDiffAt (T% (fun z : V ↦ (fromTangentSpace (𝕜 := ℝ) z).symm (U.coord Z z))) (x : V) :=
    TangentBundle.mdifferentiableAt_section_model_space_iff.mpr
      (by simpa using mdifferentiableAt_section_iff.mp hZ)
  have h := VectorField.mpullback_mlieBracket (I := 𝓘(ℝ, V)) (hd X hX) (hd Y hY)
    (contMDiff_subtype_val (n := ω) x) le_top
  rw [hpull, hpull] at h
  have hb : VectorField.mlieBracket 𝓘(ℝ, V) X' Y' (x : V) =
      VectorField.lieBracket ℝ (U.coord X) (U.coord Y) x := by
    rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
    exact congrFun (VectorField.lieBracketWithin_univ (V := U.coord X) (W := U.coord Y)) _
  rw [← h, VectorField.mpullback_apply, mfderiv_val, ContinuousLinearMap.inverse_equiv, hb]
  simp [VectorField.lieBracket_eq, coord_coe]
  rfl

@[deprecated (since := "2026-10-14")] alias mlieBracket_eq := tangentSpaceCastModel_mlieBracket

end

section Metric

variable {U} [∀ x : U, PseudoInnerProductSpace ℝ (TangentSpace 𝓘(ℝ, V) x)]
  {g : V → V →L[ℝ] V →L[ℝ] ℝ}
  (hg : ∀ (x : U) (u v : TangentSpace 𝓘(ℝ, V) x),
    inner ℝ u v = g x (tangentSpaceCastModel 𝓘(ℝ, V) x u) (tangentSpaceCastModel 𝓘(ℝ, V) x v))

include hg

public section

/-- **The derivative of a pairing in coordinates**:
`∂_v g(A, B) = (∂_v g)(A, B) + g(D_v A, B) + g(A, D_v B)`. -/
@[deprecated "read fields in the chart frame" (since := "2026-10-15")]
theorem mvfderiv_inner {A B : ∀ y : U, TangentSpace 𝓘(ℝ, V) y} {x : U}
    (hgd : DifferentiableAt ℝ g x) (hA : DifferentiableAt ℝ (U.coord A) x)
    (hB : DifferentiableAt ℝ (U.coord B) x) (v : TangentSpace 𝓘(ℝ, V) x) :
    mvfderiv 𝓘(ℝ, V) (fun y ↦ inner ℝ (A y) (B y)) x v =
      fderiv ℝ g x (tangentSpaceCastModel 𝓘(ℝ, V) x v) (tangentSpaceCastModel 𝓘(ℝ, V) x (A x))
          (tangentSpaceCastModel 𝓘(ℝ, V) x (B x)) +
        g x (fderiv ℝ (U.coord A) x (tangentSpaceCastModel 𝓘(ℝ, V) x v))
          (tangentSpaceCastModel 𝓘(ℝ, V) x (B x)) +
        g x (tangentSpaceCastModel 𝓘(ℝ, V) x (A x))
          (fderiv ℝ (U.coord B) x (tangentSpaceCastModel 𝓘(ℝ, V) x v)) := by
  have hfun : (fun y ↦ inner ℝ (A y) (B y)) =
      (fun z ↦ g z (U.coord A z) (U.coord B z)) ∘ (Subtype.val : U → V) := by
    funext y
    rw [hg y, Function.comp_apply, coord_coe, coord_coe]
  rw [hfun, mvfderiv_comp_val,
    ((hgd.hasFDerivAt.clm_apply hA.hasFDerivAt).clm_apply hB.hasFDerivAt).fderiv]
  simp only [add_apply, comp_apply, flip_apply, coord_coe]
  ring

end

end Metric

end TopologicalSpace.Opens

section Opens

open TopologicalSpace.Opens

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {U : Opens V} [∀ x : U, PseudoInnerProductSpace ℝ (TangentSpace 𝓘(ℝ, V) x)]
  {g : V → V →L[ℝ] V →L[ℝ] ℝ}
  (hg : ∀ (x : U) (u v : TangentSpace 𝓘(ℝ, V) x),
    inner ℝ u v = g x (tangentSpaceCastModel 𝓘(ℝ, V) x u) (tangentSpaceCastModel 𝓘(ℝ, V) x v))

include hg

namespace CovariantDerivative.IsLeviCivitaConnection

public section

/-- **The Levi-Civita connection on `U` in coordinates**: `∇_u Y = DY(u) + Γ(u, Y)`, with `Γ` the
Christoffel symbols of the coordinate form `g`. -/
@[deprecated continuousLinearMapAt_apply (since := "2026-10-15")]
theorem coord_apply
    [IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, V) 1 V (TangentSpace 𝓘(ℝ, V) : U → Type _)]
    {cov : CovariantDerivative 𝓘(ℝ, V) V (TangentSpace 𝓘(ℝ, V) : U → Type _)}
    (hcov : cov.IsLeviCivitaConnection) {Y : ∀ y : U, TangentSpace 𝓘(ℝ, V) y} {x : U}
    (hY : MDiffAt (T% Y) x) (u : TangentSpace 𝓘(ℝ, V) x) :
    tangentSpaceCastModel 𝓘(ℝ, V) x (cov Y x u) =
      fderiv ℝ (U.coord Y) x (tangentSpaceCastModel 𝓘(ℝ, V) x u) +
        christoffel g x (tangentSpaceCastModel 𝓘(ℝ, V) x u)
          (tangentSpaceCastModel 𝓘(ℝ, V) x (Y x)) := by
  have hgd : DifferentiableAt ℝ g x :=
    (((isContMDiffPseudoRiemannianBundle_iff_contDiffOn hg).mp inferInstance).differentiableOn
      one_ne_zero).differentiableAt (U.isOpen.mem_nhds x.2)
  have hYd := mdifferentiableAt_section_iff.mp hY
  have hinv := isInvertible_of_inner_eq hg x
  refine hinv.injective (ext fun w ↦ ?_)
  -- the Koszul formula against the constant field `w`, in the direction of the constant field `u`
  have key := hcov.apply_eq_extend 𝓘(ℝ, V) u hY (mdifferentiableAt_section_const w x)
  rw [U.extend_eq_const x u, mvfderiv_inner hg hgd hYd (differentiableAt_coord_const _ x),
    mvfderiv_inner hg hgd (differentiableAt_coord_const _ x) (differentiableAt_coord_const _ x),
    mvfderiv_inner hg hgd (differentiableAt_coord_const _ x) hYd] at key
  simp only [hg x] at key
  rw [tangentSpaceCastModel_mlieBracket (mdifferentiableAt_section_const _ x)
      (mdifferentiableAt_section_const _ x),
    tangentSpaceCastModel_mlieBracket hY (mdifferentiableAt_section_const _ x),
    tangentSpaceCastModel_mlieBracket (mdifferentiableAt_section_const _ x) hY] at key
  simp only [fderiv_coord_const, ContinuousLinearEquiv.apply_symm_apply, zero_apply, sub_zero,
    zero_sub, map_zero, map_neg, add_zero] at key
  rw [map_add, add_apply, apply_christoffel hinv,
    fderiv_comm_of_eventually_symm (eventually_symm_of_inner_eq hg x)
      (tangentSpaceCastModel 𝓘(ℝ, V) x (Y x)) (tangentSpaceCastModel 𝓘(ℝ, V) x u) w]
  linarith [symm_of_inner_eq hg x w (fderiv ℝ (U.coord Y) x (tangentSpaceCastModel 𝓘(ℝ, V) x u))]

end

end CovariantDerivative.IsLeviCivitaConnection

end Opens
