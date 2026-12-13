/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.CurvatureInChart
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Exponential
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.IndexForm

/-!
# Second variation of signed squared speed

Fix a curve parameter and vary the point `X` and velocity `Y` with respect to `r`. Metric
compatibility gives the first derivative of `g(X)(Y,Y)` as twice the pairing of `DᵣY` with `Y`.
When these data come from a variation, commuting its derivatives gives a curvature term
and the covariant derivative along the curve of the variation acceleration.

## Main statements

* `PseudoRiemannian.hasDerivAt_deriv_sq_speed` computes this derivative for a strong metric
  on a real normed space. The mixed derivatives enter as the two derivatives of `Y`.
* `CovariantDerivative.IsPseudoLeviCivitaConnection.indexFormIntegrand_eq_metricInChart`
  identifies the first two terms of the half second derivative at interior chart points.
  The sign follows from the skew symmetry of curvature in the metric pairing.
-/

public section

open Bundle ContinuousLinearMap Filter Set NormedSpace
open scoped Topology ContDiff Manifold

namespace PseudoRiemannian

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {g : V → V →L[ℝ] V →L[ℝ] ℝ} {x : V}

/-- The derivative of the Christoffel symbols of a form symmetric near `x` is symmetric in its
last two arguments. -/
theorem fderiv_christoffel_comm (hs : ∀ᶠ y in 𝓝 x, ∀ u v, g y u v = g y v u) (h u v : V) :
    fderiv ℝ (christoffel g) x h u v = fderiv ℝ (christoffel g) x h v u := by
  by_cases hd : DifferentiableAt ℝ (christoffel g) x
  · have he : (fun y ↦ christoffel g y u v) =ᶠ[𝓝 x] fun y ↦ christoffel g y v u := by
      filter_upwards [hs.eventually_nhds] with y hy using christoffel_comm hy u v
    rw [fderiv_apply₂ hd, fderiv_apply₂ hd, he.fderiv_eq]
  · simp [fderiv_zero_of_not_differentiableAt hd]

/-- **The second variation in coordinates, the curvature step.** With `Γ = christoffel g x` and
`Γ₁ = fderiv (christoffel g) x`, the coordinate form `a' + Γ₁(v)(v, T) + Γ(a, T) + Γ(v, v') +
Γ(v, v' + Γ(v, T))` of `D_r D_r ∂_t x` exceeds the coordinate covariant derivative
`a' + Γ₁(T)(v, v) + Γ(v', v) + Γ(v, v') + Γ(T, a + Γ(v, v))` of the acceleration along `T` by the
curvature `R(v, T) v` in coordinates, where `g` is symmetric near `x`. -/
theorem christoffel_secondVariation_eq (hs : ∀ᶠ y in 𝓝 x, ∀ u v, g y u v = g y v u)
    (T v v' a a' : V) :
    a' + fderiv ℝ (christoffel g) x v v T + christoffel g x a T + christoffel g x v v' +
        christoffel g x v (v' + christoffel g x v T) =
      (fderiv ℝ (christoffel g) x v T v - fderiv ℝ (christoffel g) x T v v +
          christoffel g x v (christoffel g x T v) - christoffel g x T (christoffel g x v v)) +
        (a' + fderiv ℝ (christoffel g) x T v v + christoffel g x v' v + christoffel g x v v' +
          christoffel g x T (a + christoffel g x v v)) := by
  have hΓ := christoffel_comm hs
  simp only [map_add, hΓ a T, hΓ v' v, hΓ T v, fderiv_christoffel_comm hs v v T]
  abel

section Variation

variable {X Y : ℝ → V} {v y : V} {r : ℝ}

/-- First variation of signed squared speed. Here `X` records the point and `Y` the velocity
as functions of the variation parameter, with the curve parameter fixed. -/
theorem hasDerivAt_sq_speed (hs : ∀ᶠ p in 𝓝 (X r), ∀ u v, g p u v = g p v u)
    (hx : (g (X r)).IsInvertible) (hg : DifferentiableAt ℝ g (X r))
    (hX : HasDerivAt X v r) (hY : HasDerivAt Y y r) :
    HasDerivAt (fun s ↦ g (X s) (Y s) (Y s))
      (2 * g (X r) (y + christoffel g (X r) v (Y r)) (Y r)) r := by
  have h := hasDerivAt_apply_apply_christoffel hg hs hx hX hY hY
  rw [hs.self_of_nhds (Y r) (y + christoffel g (X r) v (Y r)), ← two_mul] at h
  exact h

/-- Pointwise second variation of the signed squared speed. The curve velocity `Y` and the
point `X` need only have second derivatives in the variation parameter. When the derivatives
of `Y` are the corresponding mixed derivatives, the last term pairs the covariant derivative
of the variation acceleration with the velocity. -/
theorem hasDerivAt_deriv_sq_speed {X₁ Y₁ : ℝ → V} {a a' : V}
    (hs : ∀ᶠ p in 𝓝 (X r), ∀ u v, g p u v = g p v u)
    (hx : (g (X r)).IsInvertible) (hg : ContDiffAt ℝ 2 g (X r))
    (hX : ∀ᶠ s in 𝓝 r, HasDerivAt X (X₁ s) s) (hY : ∀ᶠ s in 𝓝 r, HasDerivAt Y (Y₁ s) s)
    (hX₁ : HasDerivAt X₁ a r) (hY₁ : HasDerivAt Y₁ a' r) :
    let x := X r
    let T := Y r
    let v := X₁ r
    let w := Y₁ r
    let Γ := christoffel g x
    let D := w + Γ T v
    let A := a + Γ v v
    let A' := a' + fderiv ℝ (christoffel g) x T v v + Γ w v + Γ v w
    HasDerivAt (deriv (fun s ↦ g (X s) (Y s) (Y s)))
      (2 * (g x D D + g x (riemannInChartLM g x T v v) T + g x (A' + Γ T A) T)) r := by
  have : CompleteSpace V :=
    (completeSpace_congr (e := hx.choose.toLinearEquiv.toEquiv)
      hx.choose.isUniformEmbedding).mpr inferInstance
  let : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) := toNormedAddCommGroup
  let : NormedSpace ℝ (V →L[ℝ] V →L[ℝ] ℝ) := toNormedSpace
  let : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] V) := toNormedAddCommGroup
  let : NormedSpace ℝ (V →L[ℝ] V →L[ℝ] V) := toNormedSpace
  have hXr : HasDerivAt X (X₁ r) r := hX.self_of_nhds
  have hYr : HasDerivAt Y (Y₁ r) r := hY.self_of_nhds
  have hG := hg.differentiableAt two_ne_zero
  have hΓ : DifferentiableAt ℝ (christoffel g) (X r) :=
    (ContDiffAt.christoffel (n := 1) (hg.of_le (by norm_num)) hx).differentiableAt one_ne_zero
  let W := fun s ↦ Y₁ s + christoffel g (X s) (X₁ s) (Y s)
  have he : deriv (fun s ↦ g (X s) (Y s) (Y s)) =ᶠ[𝓝 r]
      fun s ↦ 2 * g (X s) (W s) (Y s) := by
    have hi : ∀ᶠ p in 𝓝 (X r), (g p).IsInvertible :=
      hG.continuousAt.eventually hx.eventually_nhds
    filter_upwards [hX, hY, hXr.continuousAt.eventually hs.eventually_nhds,
      hXr.continuousAt.eventually hi, hXr.continuousAt.eventually (hg.eventually (by simp))]
      with s hsX hsY hsym hinv hgs
    exact (hasDerivAt_sq_speed hsym hinv (hgs.differentiableAt two_ne_zero) hsX hsY).deriv
  have hΓ' : HasDerivAt (fun s ↦ christoffel g (X s))
      (fderiv ℝ (christoffel g) (X r) (X₁ r)) r := hΓ.hasFDerivAt.comp_hasDerivAt r hXr
  have hW := hY₁.add ((hΓ'.clm_apply hX₁).clm_apply hYr)
  rw [add_apply, ← add_assoc, ← add_assoc] at hW
  have h := (hasDerivAt_apply_apply_christoffel hG hs hx hXr hW hYr).const_mul 2
  refine HasDerivAt.congr_of_eventuallyEq ?_ he
  refine h.congr_deriv ?_
  rw [Pi.add_apply, christoffel_secondVariation_eq hs]
  simp only [riemannInChartLM, LinearMap.coe_mk, AddHom.coe_mk, map_add, add_apply,
    map_sub, sub_apply, christoffel_comm hs (X₁ r) (Y r)]
  ring

end Variation

end PseudoRiemannian

namespace CovariantDerivative.IsPseudoLeviCivitaConnection

open PseudoRiemannian PseudoInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1] {x₀ x : M}

/-- The coordinate Riemann tensor at an interior chart point. Only this point must be
interior, even when the model has corners. -/
theorem continuousLinearMapAt_curvatureTensor_of_mem_interior
    [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
    (hcov : cov.IsPseudoLeviCivitaConnection) (hx : x ∈ (chartAt H x₀).source)
    (hz : extChartAt I x₀ x ∈ interior (extChartAt I x₀).target) (u v w : E) :
    let e := trivializationAt E (TangentSpace I) x₀
    e.continuousLinearMapAt ℝ x
      (cov.curvatureTensor x (e.symmL ℝ x u) (e.symmL ℝ x v) (e.symmL ℝ x w)) =
        riemannInChartLM (metricInChart I x₀) (extChartAt I x₀ x) v w u := by
  have he : cov.connectionCoeff x₀ =ᶠ[𝓝 (extChartAt I x₀ x)]
      christoffel (metricInChart I x₀) := by
    filter_upwards [isOpen_interior.mem_nhds hz] with y hy using
      hcov.connectionCoeff_eq_christoffel_of_mem_interior hy
  have hi := (extChartAt I x₀).left_inv (x := x) (by rwa [extChartAt_source])
  have h := cov.continuousLinearMapAt_curvatureTensor_fderivWithin (interior_subset hz)
    (by rw [hi]; simpa using hx) u v w
  rw [hi, fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hz),
    he.fderiv_eq, he.self_of_nhds] at h
  exact h

/-- The curvature contribution to the second variation in a chart is minus the tidal
pairing. This fixes the sign independently of the metric signature. -/
theorem metricInChart_riemannInChartLM_eq_neg_inner_tidalMap
    [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
    (hcov : cov.IsPseudoLeviCivitaConnection) (hx : x ∈ (chartAt H x₀).source)
    (hz : extChartAt I x₀ x ∈ interior (extChartAt I x₀).target) (T V : TangentSpace I x) :
    let g := metricInChart I x₀
    let z := extChartAt I x₀ x
    let e := (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x
    g z (riemannInChartLM g z (e T) (e V) (e V)) (e T) =
      -pseudoInner ℝ (cov.tidalMap x T V) V := by
  have hxT : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by simpa using hx
  dsimp only
  rw [← hcov.continuousLinearMapAt_curvatureTensor_of_mem_interior hx hz,
    Trivialization.symmL_continuousLinearMapAt _ hxT,
    Trivialization.symmL_continuousLinearMapAt _ hxT, ← inner_eq_metricInChart hx,
    hcov.isPseudoMetricCompatible.inner_curvatureTensor, real_pseudoInner_comm V]
  rfl

section Index

variable {γ : ℝ → M} {s : Set ℝ} {t : ℝ} {V : ∀ u, TangentSpace I (γ u)}

omit [T2Space M] [ContMDiffCovariantDerivative cov 1]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I] in
/-- Read the covariant derivative along a curve within an arbitrary parameter set.
In particular the formula uses the one-sided derivative at either endpoint. -/
theorem continuousLinearMapAt_covDerivWithin_eq_christoffel
    [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
    (hcov : cov.IsPseudoLeviCivitaConnection) (hx : γ t ∈ (chartAt H x₀).source)
    (hz : extChartAt I x₀ (γ t) ∈ interior (extChartAt I x₀).target)
    (hu : UniqueDiffWithinAt ℝ s t)
    (hV : MDifferentiableWithinAt 𝓘(ℝ) I.tangent
      (fun u ↦ (⟨γ u, V u⟩ : TangentBundle I M)) s t) :
    let e := trivializationAt E (TangentSpace I) x₀
    let T := e.continuousLinearMapAt ℝ (γ t) (velocityWithin I γ s t).2
    let v := fun u ↦ e.continuousLinearMapAt ℝ (γ u) (V u)
    e.continuousLinearMapAt ℝ (γ t) (cov.covDerivWithin γ s V t) =
      derivWithin v s t + christoffel (metricInChart I x₀) (extChartAt I x₀ (γ t)) T (v t) := by
  have hxT : γ t ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by simpa using hx
  have h := cov.continuousLinearMapAt_pullbackWithin_eq_connectionCoeff hx hxT
    hu.uniqueMDiffWithinAt hV ((fromTangentSpace (𝕜 := ℝ) t).symm 1)
  rw [← covDerivWithin_def, mvfderivWithin_eq_fderivWithin, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
    hcov.connectionCoeff_eq_christoffel_of_mem_interior hz] at h
  exact h

/-- Coordinate expression of the diagonal index density along any differentiable field.
The curvature term uses the library's Riemann tensor with the last two slots interchanged
inside the metric pairing. -/
theorem indexFormIntegrand_eq_metricInChart
    [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
    (hcov : cov.IsPseudoLeviCivitaConnection) (hx : γ t ∈ (chartAt H x₀).source)
    (hz : extChartAt I x₀ (γ t) ∈ interior (extChartAt I x₀).target)
    (hu : UniqueDiffWithinAt ℝ s t)
    (hV : MDifferentiableWithinAt 𝓘(ℝ) I.tangent
      (fun u ↦ (⟨γ u, V u⟩ : TangentBundle I M)) s t) :
    let g := metricInChart I x₀
    let z := extChartAt I x₀ (γ t)
    let e := trivializationAt E (TangentSpace I) x₀
    let T := e.continuousLinearMapAt ℝ (γ t) (velocityWithin I γ s t).2
    let v := fun u ↦ e.continuousLinearMapAt ℝ (γ u) (V u)
    let D := derivWithin v s t + christoffel g z T (v t)
    cov.indexFormIntegrand γ s V V t =
      g z D D + g z (riemannInChartLM g z T (v t) (v t)) T := by
  dsimp only [indexFormIntegrand]
  rw [inner_eq_metricInChart hx, hcov.continuousLinearMapAt_covDerivWithin_eq_christoffel
    hx hz hu hV, sub_eq_add_neg]
  exact congrArg (_ + ·) (hcov.metricInChart_riemannInChartLM_eq_neg_inner_tidalMap hx hz
    (velocityWithin I γ s t).2 (V t)).symm

end Index

end CovariantDerivative.IsPseudoLeviCivitaConnection
