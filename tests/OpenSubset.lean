/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.OpenSubset
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivitaSmooth

/-! # Metrics in coordinates, end to end

The coordinate layer of `PseudoRiemannian/{Christoffel,Coordinates,VectorSpace,OpenSubset}.lean` is
checked on flat FLRW `-dt² + a(t)² dx²` in `1 + 1` dimensions, wherever `a` is `C²`, read in the
identity chart of `ℝ × ℝ`: `Γ^t_{xx} = a ȧ`, `Γ^x_{tx} = ȧ / a`, and constant curvature `ä / a` at
each point, so `R_tt = -ä / a`, `R_xx = a ä` and `scal = 2 ä / a`; on all of `ℝ × ℝ` through a
field of forms reading the metric in every chart (`metricInChart_eq_of_inner_eq`), and on an open
set `U` through `Opens`. The static form `-f(r) dt² + dr² / f(r)` is the host's
(`PseudoRiemannian.christoffel_of_static`).

The metrics are then built with `Opens.metricOfContDiffOn` and the curvature of the library's
`pseudoLeviCivitaConnection` is evaluated: flat FLRW on a slab `I × ℝ` has scalar curvature
`2 ä / a`, and the static de Sitter base `-(1 - r²) dt² + dr² / (1 - r²)` on `|r| < 1` has scalar
curvature `2`.
-/

public section

open NormedSpace PseudoInnerProductSpace ContinuousLinearMap CovariantDerivative PseudoRiemannian
  TopologicalSpace TopologicalSpace.Opens
open scoped Manifold ContDiff Topology

namespace OpenSubsetTest

/-! ### The form `-dt² + a(t)² dx²` on an open subset of `ℝ × ℝ` -/

section WarpedForm

variable {s : Set (ℝ × ℝ)} {a : ℝ → ℝ} {g : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ}
  (hgw : ∀ p ∈ s, ∀ u v : ℝ × ℝ, g p u v = -(u.1 * v.1) + a p.1 ^ 2 * (u.2 * v.2))

include hgw

/-- The form `-dt² + a(t)² dx²` is `C²` where `a` is. -/
theorem contDiffOn_of_warped (ha : ∀ p ∈ s, ContDiffAt ℝ 2 a p.1) : ContDiffOn ℝ 2 g s := by
  rw [contDiffOn_clm_apply]
  intro u
  rw [contDiffOn_clm_apply]
  intro v
  refine ContDiffOn.congr (fun p hp ↦ ?_) fun p hp ↦ hgw p hp u v
  exact (contDiffAt_const.add ((((ha p hp).comp p contDiffAt_fst).pow 2).mul
    contDiffAt_const)).contDiffWithinAt

/-- Where `a ≠ 0` the form `-dt² + a(t)² dx²` is nondegenerate, hence invertible. -/
theorem isInvertible_of_warped {p : ℝ × ℝ} (hp : p ∈ s) (h0 : a p.1 ≠ 0) :
    (g p).IsInvertible := by
  refine isInvertible_of_nondegenerate fun v hv ↦ ?_
  have h1 := hv (1, 0)
  have h2 := hv (0, 1)
  rw [hgw p hp] at h1 h2
  simp only [mul_one, mul_zero, add_zero, neg_zero, zero_add] at h1 h2
  exact Prod.ext (neg_eq_zero.mp h1) ((mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 h0))

/-- **The Christoffel symbols of `-dt² + a(t)² dx²`** on an open set where `a` is `C²` and
nonvanishing: `Γ^t_{xx} = a ȧ` and `Γ^x_{tx} = Γ^x_{xt} = ȧ / a`. -/
theorem christoffel_of_warped (hs : IsOpen s) (ha : ∀ p ∈ s, ContDiffAt ℝ 2 a p.1)
    (h0 : ∀ p ∈ s, a p.1 ≠ 0) {p : ℝ × ℝ} (hp : p ∈ s) (u v : ℝ × ℝ) :
    christoffel g p u v = (a p.1 * deriv a p.1 * (u.2 * v.2),
      deriv a p.1 / a p.1 * (u.1 * v.2 + u.2 * v.1)) := by
  have hd : DifferentiableAt ℝ g p :=
    ((contDiffOn_of_warped hgw ha).differentiableOn (by norm_num)).differentiableAt
      (hs.mem_nhds hp)
  have had : HasDerivAt a (deriv a p.1) p.1 :=
    ((ha p hp).differentiableAt (by norm_num)).hasDerivAt
  have hD (h u v : ℝ × ℝ) :
      fderiv ℝ g p h u v = 2 * a p.1 * deriv a p.1 * h.1 * (u.2 * v.2) := by
    have he : (fun y ↦ g y u v) =ᶠ[𝓝 p] fun y ↦ -(u.1 * v.1) + a y.1 ^ 2 * (u.2 * v.2) := by
      filter_upwards [hs.mem_nhds hp] with y hy using hgw y hy u v
    have hf := (((had.pow 2).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))).mul_const
      (u.2 * v.2)).const_add (-(u.1 * v.1))
    rw [fderiv_apply₂ hd, he.fderiv_eq,
      HasFDerivAt.fderiv (f := fun y : ℝ × ℝ ↦ -(u.1 * v.1) + a y.1 ^ 2 * (u.2 * v.2)) hf]
    simp
    ring
  have hinv := isInvertible_of_warped hgw hp (h0 p hp)
  have h0' := h0 p hp
  refine hinv.injective (ext fun w ↦ ?_)
  rw [apply_christoffel hinv, hD, hD, hD, hgw p hp]
  field_simp
  ring

/-- The derivative of the Christoffel symbols of `-dt² + a(t)² dx²`. -/
theorem fderiv_christoffel_of_warped (hs : IsOpen s) (ha : ∀ p ∈ s, ContDiffAt ℝ 2 a p.1)
    (h0 : ∀ p ∈ s, a p.1 ≠ 0) {p : ℝ × ℝ} (hp : p ∈ s) (h u v : ℝ × ℝ) :
    fderiv ℝ (christoffel g) p h u v =
      ((deriv a p.1 ^ 2 + a p.1 * deriv (deriv a) p.1) * h.1 * (u.2 * v.2),
        (deriv (deriv a) p.1 * a p.1 - deriv a p.1 ^ 2) / a p.1 ^ 2 * h.1 *
          (u.1 * v.2 + u.2 * v.1)) := by
  have hΓ : DifferentiableAt ℝ (christoffel g) p :=
    ((contDiffOn_christoffel (n := 1) hs
      (by rw [one_add_one_eq_two]; exact contDiffOn_of_warped hgw ha)
      fun q hq ↦ isInvertible_of_warped hgw hq (h0 q hq)).differentiableOn
        one_ne_zero).differentiableAt (hs.mem_nhds hp)
  have he : (fun y ↦ christoffel g y u v) =ᶠ[𝓝 p] fun y ↦ (a y.1 * deriv a y.1 * (u.2 * v.2),
      deriv a y.1 / a y.1 * (u.1 * v.2 + u.2 * v.1)) := by
    filter_upwards [hs.mem_nhds hp] with y hy using christoffel_of_warped hgw hs ha h0 hy u v
  have had : HasDerivAt a (deriv a p.1) p.1 :=
    ((ha p hp).differentiableAt (by norm_num)).hasDerivAt
  have hdd : HasDerivAt (deriv a) (deriv (deriv a) p.1) p.1 :=
    (((ha p hp).derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hA := (had.mul hdd).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
  have hB := (hdd.div had (h0 p hp)).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
  have hf := (hA.mul_const (u.2 * v.2)).prodMk (hB.mul_const (u.1 * v.2 + u.2 * v.1))
  rw [fderiv_apply₂ hΓ, he.fderiv_eq, HasFDerivAt.fderiv (f := fun y : ℝ × ℝ ↦
    (a y.1 * deriv a y.1 * (u.2 * v.2), deriv a y.1 / a y.1 * (u.1 * v.2 + u.2 * v.1))) hf]
  simp
  constructor <;> ring

/-- **The coordinate curvature of `-dt² + a(t)² dx²`** has the constant-curvature form, with the
point-dependent coefficient `K = ä / a`. -/
theorem curvature_christoffel_of_warped (hs : IsOpen s) (ha : ∀ p ∈ s, ContDiffAt ℝ 2 a p.1)
    (h0 : ∀ p ∈ s, a p.1 ≠ 0) {p : ℝ × ℝ} (hp : p ∈ s) (u v w : ℝ × ℝ) :
    fderiv ℝ (christoffel g) p u v w - fderiv ℝ (christoffel g) p v u w +
        christoffel g p u (christoffel g p v w) -
        christoffel g p v (christoffel g p u w) =
      (deriv (deriv a) p.1 / a p.1) • (g p v w • u - g p u w • v) := by
  rw [fderiv_christoffel_of_warped hgw hs ha h0 hp,
    fderiv_christoffel_of_warped hgw hs ha h0 hp, christoffel_of_warped hgw hs ha h0 hp,
    christoffel_of_warped hgw hs ha h0 hp, christoffel_of_warped hgw hs ha h0 hp,
    christoffel_of_warped hgw hs ha h0 hp, hgw p hp, hgw p hp]
  have h0' := h0 p hp
  ext <;> simp <;> field_simp <;> ring

end WarpedForm

/-! ### The metric `-dt² + a(t)² dx²` on `ℝ × ℝ` -/

section Warped

variable {ip : ∀ p : ℝ × ℝ, PseudoInnerProductSpace ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) p)} {a : ℝ → ℝ}
  {g : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ}
  (hg : ∀ (p : ℝ × ℝ) (u v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p),
    pseudoInner ℝ u v = g p (fromTangentSpace p u) (fromTangentSpace p v))
  (hgw : ∀ p u v : ℝ × ℝ, g p u v = -(u.1 * v.1) + a p.1 ^ 2 * (u.2 * v.2))

include hg hgw

/-- The warping function of `-dt² + a(t)² dx²` vanishes nowhere: at a zero of `a`, the vector
`∂_x` would pair to zero with every vector. -/
theorem ne_zero_of_warped (t : ℝ) : a t ≠ 0 := by
  intro h0
  have h : ((0, 1) : ℝ × ℝ) = 0 :=
    (PseudoRiemannian.isInvertible_of_inner_eq hg ((t, 0) : ℝ × ℝ)).injective
      (ext fun w ↦ by simp [hgw, h0])
  simp at h

omit hgw in
/-- **The metric of `ℝ × ℝ` in every chart is the warped form.** -/
theorem metricInChart_of_warped (x₀ : ℝ × ℝ) : metricInChart 𝓘(ℝ, ℝ × ℝ) x₀ = g :=
  metricInChart_eq_of_inner_eq hg x₀

omit hg in
/-- A `C²` warping function gives a `C²` metric. -/
theorem contDiff_of_warped (ha : ContDiff ℝ 2 a) : ContDiff ℝ 2 g := by
  rw [contDiff_clm_apply_iff]
  intro u
  rw [contDiff_clm_apply_iff]
  intro v
  simp_rw [hgw]
  exact contDiff_const.add (((ha.comp contDiff_fst).pow 2).mul contDiff_const)

/-- **The Christoffel symbols of the metric `-dt² + a(t)² dx²`**: `Γ^t_{xx} = a ȧ` and
`Γ^x_{tx} = Γ^x_{xt} = ȧ / a`. -/
theorem christoffel_eq_of_warped (ha : ContDiff ℝ 2 a) (p u v : ℝ × ℝ) :
    christoffel g p u v = (a p.1 * deriv a p.1 * (u.2 * v.2),
      deriv a p.1 / a p.1 * (u.1 * v.2 + u.2 * v.1)) :=
  christoffel_of_warped (fun q _ ↦ hgw q) isOpen_univ (fun _ _ ↦ ha.contDiffAt)
    (fun q _ ↦ ne_zero_of_warped hg hgw q.1) (Set.mem_univ p) u v

variable [IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, ℝ × ℝ) 1 (ℝ × ℝ)
    (TangentSpace 𝓘(ℝ, ℝ × ℝ) : ℝ × ℝ → Type _)]
  {cov : CovariantDerivative 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ) : ℝ × ℝ → Type _)}
  [ContMDiffCovariantDerivative cov 1]

/-- **The curvature of `-dt² + a(t)² dx²`** is `R(u, v)w = (ä / a)(⟪v, w⟫ u - ⟪u, w⟫ v)` at each
point, computed from the coordinate formula. -/
theorem curvatureTensor_of_warped (ha : ContDiff ℝ 2 a)
    (hcov : cov.IsPseudoLeviCivitaConnection) (p : ℝ × ℝ) (u v w : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    cov.curvatureTensor p u v w =
      (deriv (deriv a) p.1 / a p.1) • (pseudoInner ℝ v w • u - pseudoInner ℝ u w • v) := by
  apply (fromTangentSpace p).injective
  have h := hcov.fromTangentSpace_curvatureTensor hg p (fromTangentSpace p u)
    (fromTangentSpace p v) (fromTangentSpace p w)
  simp only [ContinuousLinearEquiv.symm_apply_apply] at h
  rw [h, curvature_christoffel_of_warped (fun q _ ↦ hgw q) isOpen_univ
    (fun _ _ ↦ ha.contDiffAt) (fun q _ ↦ ne_zero_of_warped hg hgw q.1) (Set.mem_univ p),
    map_smul, map_sub, map_smul, map_smul, hg, hg]

/-- **The metric `-dt² + a(t)² dx²`** has constant curvature `ä / a` at each point. -/
theorem hasConstantCurvatureAt_of_warped (ha : ContDiff ℝ 2 a)
    (hcov : cov.IsPseudoLeviCivitaConnection) (p : ℝ × ℝ) :
    cov.HasConstantCurvatureAt (deriv (deriv a) p.1 / a p.1) p :=
  hasConstantCurvatureAt_of_curvatureTensor_eq (curvatureTensor_of_warped hg hgw ha hcov p)

/-- **The Ricci curvature of `-dt² + a(t)² dx²`** is `(ä / a) g`. -/
theorem ricci_of_warped (ha : ContDiff ℝ 2 a) (hcov : cov.IsPseudoLeviCivitaConnection)
    (p : ℝ × ℝ) :
    cov.ricci p = (deriv (deriv a) p.1 / a p.1) • PseudoInnerProductSpace.pseudoInnerSL := by
  rw [ricci_eq_of_curvatureTensor_eq (curvatureTensor_of_warped hg hgw ha hcov p)]
  norm_num [Module.finrank_prod]

/-- The Ricci components of `-dt² + a(t)² dx²`: `R_tt = -ä / a` and `R_xx = a ä`. -/
theorem ricci_apply_of_warped (ha : ContDiff ℝ 2 a) (hcov : cov.IsPseudoLeviCivitaConnection)
    (p u v : ℝ × ℝ) :
    cov.ricci p ((fromTangentSpace p).symm u) ((fromTangentSpace p).symm v) =
      deriv (deriv a) p.1 / a p.1 * (-(u.1 * v.1) + a p.1 ^ 2 * (u.2 * v.2)) := by
  rw [ricci_of_warped hg hgw ha hcov, smul_apply, smul_apply, pseudoInnerSL_apply, hg,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply, hgw,
    smul_eq_mul]

/-- **The scalar curvature of `-dt² + a(t)² dx²`** is `2 ä / a`. -/
theorem scalarCurvature_of_warped (ha : ContDiff ℝ 2 a) (hcov : cov.IsPseudoLeviCivitaConnection)
    (p : ℝ × ℝ) : cov.scalarCurvature p = 2 * (deriv (deriv a) p.1 / a p.1) := by
  rw [scalarCurvature_eq_of_curvatureTensor_eq (curvatureTensor_of_warped hg hgw ha hcov p)]
  norm_num [Module.finrank_prod]
  ring

/-- The coordinate values satisfy the surface identity `Ric = (scal / 2) g` of
`IsPseudoMetricCompatible.ricci_eq_smul_of_finrank_eq_two`. -/
theorem ricci_eq_scalarCurvature_div_two_smul_of_warped (ha : ContDiff ℝ 2 a)
    (hcov : cov.IsPseudoLeviCivitaConnection) (p : ℝ × ℝ) :
    cov.ricci p = (cov.scalarCurvature p / 2) • PseudoInnerProductSpace.pseudoInnerSL := by
  rw [ricci_of_warped hg hgw ha hcov, scalarCurvature_of_warped hg hgw ha hcov]
  congr 1
  ring

end Warped

/-! ### The metric `-dt² + a(t)² dx²` on an open subset of `ℝ × ℝ` -/

section WarpedOpens

variable {U : Opens (ℝ × ℝ)} [∀ p : U, PseudoInnerProductSpace ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) p)]
  {g : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ} {a : ℝ → ℝ}
  (hg : ∀ (p : U) (u v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p), pseudoInner ℝ u v =
    g p (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p u) (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p v))
  (hgw : ∀ p ∈ U, ∀ u v : ℝ × ℝ, g p u v = -(u.1 * v.1) + a p.1 ^ 2 * (u.2 * v.2))

include hg hgw

/-- On `U`, the warping function of `-dt² + a(t)² dx²` vanishes nowhere: at a zero of `a`, the
vector `∂_x` would pair to zero with every vector. -/
theorem ne_zero_of_warped_opens (p : U) : a p.1.1 ≠ 0 := by
  intro h0
  have h : ((0, 1) : ℝ × ℝ) = 0 :=
    (Opens.isInvertible_of_inner_eq hg p).injective (ext fun w ↦ by simp [hgw p p.2, h0])
  simp at h

variable [IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, ℝ × ℝ) 1 (ℝ × ℝ)
    (TangentSpace 𝓘(ℝ, ℝ × ℝ) : U → Type _)]
  {cov : CovariantDerivative 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ) : U → Type _)}
  [ContMDiffCovariantDerivative cov 1]

/-- **The curvature of `-dt² + a(t)² dx²` on `U`** is `R(u, v)w = (ä / a)(⟪v, w⟫ u - ⟪u, w⟫ v)`
at each point. On `U = I × ℝ` this is flat FLRW in `1 + 1` dimensions on a time interval `I`. -/
theorem curvatureTensor_of_warped_opens (ha : ∀ p ∈ U, ContDiffAt ℝ 2 a p.1)
    (hcov : cov.IsPseudoLeviCivitaConnection) (p : U) (u v w : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    cov.curvatureTensor p u v w =
      (deriv (deriv a) p.1.1 / a p.1.1) • (pseudoInner ℝ v w • u - pseudoInner ℝ u w • v) := by
  have : IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, ℝ × ℝ) 2 (ℝ × ℝ)
      (TangentSpace 𝓘(ℝ, ℝ × ℝ) : U → Type _) :=
    (isContMDiffPseudoRiemannianBundle_iff_contDiffOn hg).mpr (contDiffOn_of_warped hgw ha)
  apply (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p).injective
  have h := hcov.curvatureTensor_opens hg p (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p u)
    (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p v) (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p w)
  simp only [ContinuousLinearEquiv.symm_apply_apply] at h
  rw [h, curvature_christoffel_of_warped hgw U.isOpen ha
    (fun q hq ↦ ne_zero_of_warped_opens hg hgw ⟨q, hq⟩) p.2, map_smul, map_sub, map_smul,
    map_smul, hg, hg]

/-- **The metric `-dt² + a(t)² dx²` on `U`** has constant curvature `ä / a` at each point. -/
theorem hasConstantCurvatureAt_of_warped_opens (ha : ∀ p ∈ U, ContDiffAt ℝ 2 a p.1)
    (hcov : cov.IsPseudoLeviCivitaConnection) (p : U) :
    cov.HasConstantCurvatureAt (deriv (deriv a) p.1.1 / a p.1.1) p :=
  hasConstantCurvatureAt_of_curvatureTensor_eq (curvatureTensor_of_warped_opens hg hgw ha hcov p)

/-- **The Ricci curvature of `-dt² + a(t)² dx²` on `U`** is `(ä / a) g`. -/
theorem ricci_of_warped_opens (ha : ∀ p ∈ U, ContDiffAt ℝ 2 a p.1)
    (hcov : cov.IsPseudoLeviCivitaConnection) (p : U) :
    cov.ricci p = (deriv (deriv a) p.1.1 / a p.1.1) • PseudoInnerProductSpace.pseudoInnerSL := by
  rw [ricci_eq_of_curvatureTensor_eq (curvatureTensor_of_warped_opens hg hgw ha hcov p)]
  norm_num [Module.finrank_prod]

/-- **The scalar curvature of `-dt² + a(t)² dx²` on `U`** is `2 ä / a`. -/
theorem scalarCurvature_of_warped_opens (ha : ∀ p ∈ U, ContDiffAt ℝ 2 a p.1)
    (hcov : cov.IsPseudoLeviCivitaConnection) (p : U) :
    cov.scalarCurvature p = 2 * (deriv (deriv a) p.1.1 / a p.1.1) := by
  rw [scalarCurvature_eq_of_curvatureTensor_eq
    (curvatureTensor_of_warped_opens hg hgw ha hcov p)]
  norm_num [Module.finrank_prod]
  ring

end WarpedOpens

/-! ### Flat FLRW on a slab, end to end -/

section Slab

@[expose] noncomputable def warpedForm (a : ℝ → ℝ) (p : ℝ × ℝ) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
  -((ContinuousLinearMap.mul ℝ ℝ).bilinearComp (ContinuousLinearMap.fst ℝ ℝ ℝ)
      (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
    (a p.1 ^ 2) • (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (ContinuousLinearMap.snd ℝ ℝ ℝ)
      (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem warpedForm_apply (a : ℝ → ℝ) (p u v : ℝ × ℝ) :
    warpedForm a p u v = -(u.1 * v.1) + a p.1 ^ 2 * (u.2 * v.2) := by
  simp [warpedForm]

@[expose] def slab {I : Set ℝ} (hI : IsOpen I) : Opens (ℝ × ℝ) :=
  ⟨I ×ˢ Set.univ, hI.prod isOpen_univ⟩

variable {I : Set ℝ} (hI : IsOpen I) {a : ℝ → ℝ} (ha : ∀ t ∈ I, ContDiffAt ℝ 2 a t)
  (h0 : ∀ t ∈ I, a t ≠ 0)

@[expose] noncomputable def flrw : PseudoRiemannianMetric 𝓘(ℝ, ℝ × ℝ) 2 (slab hI) :=
  (slab hI).metricOfContDiffOn (warpedForm a)
    (fun _ v w ↦ by rw [warpedForm_apply, warpedForm_apply]; ring)
    (fun x v hv ↦ (isInvertible_of_warped (s := slab hI) (fun p _ ↦ warpedForm_apply a p) x.2
      (h0 _ x.2.1)).injective (ext fun w ↦ by simpa using hv w))
    (contDiffOn_of_warped (s := slab hI) (fun p _ ↦ warpedForm_apply a p)
      fun p hp ↦ ha p.1 hp.1)

example (p : slab hI) :
    letI := (flrw hI ha h0).toPseudoInnerProductSpace
    letI : IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, ℝ × ℝ) (1 + 1) (ℝ × ℝ)
        (TangentSpace 𝓘(ℝ, ℝ × ℝ) : slab hI → Type _) :=
      (flrw hI ha h0).isContMDiffPseudoRiemannianBundle
    letI := contMDiffCovariantDerivative_pseudoLeviCivitaConnection 𝓘(ℝ, ℝ × ℝ) (slab hI) (n := 1)
    (pseudoLeviCivitaConnection 𝓘(ℝ, ℝ × ℝ) (slab hI)).scalarCurvature p =
      2 * (deriv (deriv a) p.1.1 / a p.1.1) := by
  let _ := (flrw hI ha h0).toPseudoInnerProductSpace
  have : IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, ℝ × ℝ) (1 + 1) (ℝ × ℝ)
      (TangentSpace 𝓘(ℝ, ℝ × ℝ) : slab hI → Type _) :=
    (flrw hI ha h0).isContMDiffPseudoRiemannianBundle
  have : IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, ℝ × ℝ) 1 (ℝ × ℝ)
      (TangentSpace 𝓘(ℝ, ℝ × ℝ) : slab hI → Type _) := .of_le (n := 1 + 1) (by norm_num)
  have := contMDiffCovariantDerivative_pseudoLeviCivitaConnection 𝓘(ℝ, ℝ × ℝ) (slab hI) (n := 1)
  exact scalarCurvature_of_warped_opens (cov := pseudoLeviCivitaConnection 𝓘(ℝ, ℝ × ℝ) (slab hI))
    (Opens.inner_metricOfContDiffOn _ _ _ _ _) (fun q _ ↦ warpedForm_apply a q)
    (fun (q : ℝ × ℝ) (hq : q ∈ slab hI) ↦ ha q.1 hq.1)
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection _) p

end Slab

/-! ### The static de Sitter base, end to end -/

section Static

@[expose] noncomputable def staticForm (f : ℝ → ℝ) (p : ℝ × ℝ) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
  -(f p.2 • (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (ContinuousLinearMap.fst ℝ ℝ ℝ)
      (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
    (f p.2)⁻¹ • (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (ContinuousLinearMap.snd ℝ ℝ ℝ)
      (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem staticForm_apply (f : ℝ → ℝ) (p u v : ℝ × ℝ) :
    staticForm f p u v = -(f p.2 * (u.1 * v.1)) + u.2 * v.2 / f p.2 := by
  simp [staticForm, div_eq_inv_mul]

/-- The de Sitter lapse `1 - r²`, in units of the de Sitter radius. -/
@[expose] def lapse (r : ℝ) : ℝ := 1 - r ^ 2

theorem deriv_deriv_lapse (r : ℝ) : deriv (deriv lapse) r = -2 := by
  have h : deriv lapse = fun r ↦ -(2 * r) := funext fun r ↦ by
    rw [show lapse = fun x ↦ 1 - x ^ 2 from rfl, ((hasDerivAt_pow 2 r).const_sub 1).deriv]
    norm_num
  rw [h, (((hasDerivAt_id' r).const_mul 2).fun_neg).deriv]
  norm_num

/-- The static patch `|r| < 1`. -/
@[expose] def staticPatch : Opens (ℝ × ℝ) :=
  ⟨{p | 0 < lapse p.2}, isOpen_lt continuous_const
    ((continuous_const.sub (continuous_snd.pow 2)))⟩

theorem lapse_ne_zero (p : ℝ × ℝ) (hp : p ∈ staticPatch) : lapse p.2 ≠ 0 :=
  (show 0 < lapse p.2 from hp).ne'

theorem contDiffAt_lapse (p : ℝ × ℝ) : ContDiffAt ℝ 2 lapse p.2 :=
  (contDiff_const.sub (contDiff_id.pow 2)).contDiffAt

@[expose] noncomputable def deSitterBase : PseudoRiemannianMetric 𝓘(ℝ, ℝ × ℝ) 2 staticPatch :=
  staticPatch.metricOfContDiffOn (staticForm lapse)
    (fun _ v w ↦ by rw [staticForm_apply, staticForm_apply]; ring)
    (fun x v hv ↦ (isInvertible_of_static (s := staticPatch) (fun p _ ↦ staticForm_apply lapse p)
      x.2 (lapse_ne_zero _ x.2)).injective (ext fun w ↦ by simpa using hv w))
    (contDiffOn_of_static (s := staticPatch) (fun p _ ↦ staticForm_apply lapse p)
      (fun p _ ↦ contDiffAt_lapse p) lapse_ne_zero)

example (p : staticPatch) :
    letI := deSitterBase.toPseudoInnerProductSpace
    letI : IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, ℝ × ℝ) (1 + 1) (ℝ × ℝ)
        (TangentSpace 𝓘(ℝ, ℝ × ℝ) : staticPatch → Type _) :=
      deSitterBase.isContMDiffPseudoRiemannianBundle
    letI := contMDiffCovariantDerivative_pseudoLeviCivitaConnection 𝓘(ℝ, ℝ × ℝ) staticPatch (n := 1)
    (pseudoLeviCivitaConnection 𝓘(ℝ, ℝ × ℝ) staticPatch).scalarCurvature p = 2 := by
  let _ := deSitterBase.toPseudoInnerProductSpace
  have : IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, ℝ × ℝ) (1 + 1) (ℝ × ℝ)
      (TangentSpace 𝓘(ℝ, ℝ × ℝ) : staticPatch → Type _) :=
    deSitterBase.isContMDiffPseudoRiemannianBundle
  have : IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, ℝ × ℝ) 1 (ℝ × ℝ)
      (TangentSpace 𝓘(ℝ, ℝ × ℝ) : staticPatch → Type _) := .of_le (n := 1 + 1) (by norm_num)
  have := contMDiffCovariantDerivative_pseudoLeviCivitaConnection 𝓘(ℝ, ℝ × ℝ) staticPatch (n := 1)
  refine (IsPseudoLeviCivitaConnection.scalarCurvature_of_static_opens
    (cov := pseudoLeviCivitaConnection 𝓘(ℝ, ℝ × ℝ) staticPatch)
    (Opens.inner_metricOfContDiffOn _ _ _ _ _) (fun q _ ↦ staticForm_apply lapse q)
    (fun q _ ↦ contDiffAt_lapse q)
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection _) p).trans ?_
  rw [deriv_deriv_lapse]
  norm_num

end Static

end OpenSubsetTest
