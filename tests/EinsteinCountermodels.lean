/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.EinsteinLeviCivita
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.VectorSpace
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Difference
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Einstein's equation of a metric needs both halves of the Levi-Civita condition

Einstein's equation of a metric, `PseudoRiemannian.SatisfiesEinstein`, is read on its Levi-Civita
connection, and every metric-compatible torsion-free connection has the same curvature
(`IsPseudoLeviCivitaConnection.curvatureTensor_eq`), hence the same Einstein tensor. Neither half
of the hypothesis can be dropped: a connection with only one of them can have `G^∇ = 0` for a
metric that is not vacuum. One carrier shows both: a finite-dimensional real vector space `V`
with the conformally flat metric `g_x = e^{2 a(x)} η`, for a symmetric nondegenerate form `η` of
any signature and a nonzero covector `a`. An affine exponent `a + c` gives the same family, with
`e^{2c} η` in place of `η`. For `η` Minkowski and `a = dt` it is the flat-slicing FLRW metric
`e^{2t} (|dx|² - dt²)`.

* The Christoffel symbols are constant, `Γ(u, v) = a(u) v + a(v) u - η(u, v) a♯` with
  `η(a♯, ·) = a`, and the Ricci form is `(n - 2) (a ⊗ a - |a|² η)` with `|a|² = a(a♯)`. For
  `n ≥ 3` it vanishes at no point, null `a` included, and the metric solves Einstein's vacuum
  equation for no cosmological constant.
* (a) The flat connection `trivialTangent` is torsion-free and flat, so its Einstein tensor
  vanishes. It is not metric-compatible.
* (b) The Weitzenböck connection `d + a ⊗ id` is metric-compatible and flat, so its Einstein
  tensor vanishes too. Its torsion is `a(u) v - a(v) u`.

## Main statements

* `EinsteinCountermodelsTest.ricci_confForm`, `ricci_ne_zero`: the Ricci form of every
  Levi-Civita connection of `e^{2a} η`, nonzero at every point.
* `EinsteinCountermodelsTest.not_satisfiesEinstein`: `e^{2a} η` is not an Einstein metric.
* `EinsteinCountermodelsTest.einsteinTensor_trivialTangent_and_not_satisfiesEinstein`:
  **metric compatibility is forced**.
* `EinsteinCountermodelsTest.einsteinTensor_weitzenboeck_and_not_satisfiesEinstein`:
  **torsion-freeness is forced**.
* `EinsteinCountermodelsTest.countermodels_minkowski`: both hold for the flat-slicing FLRW metric
  on `F × ℝ`, `dim F ≥ 2`.

The general facts used here are library lemmas: the bridge
`CovariantDerivative.IsPseudoLeviCivitaConnection.curvatureTensor_eq`,
`PseudoRiemannian.SatisfiesEinstein.ricci_apply`, the conformal rescaling
`PseudoRiemannian.christoffel_smul`, and for `d + A` the torsion
`CovariantDerivative.torsion_addOneForm`, the curvature
`curvatureTensor_trivialTangent_addOneForm_const` and the regularity
`PseudoRiemannian.contMDiff_tensor_iff_contDiff`.

## Hypotheses

* `hs`, `hnd` (symmetry and nondegeneracy of `η`): what makes `e^{2a} η` a metric. A metric read
  by `e^{2a} η` implies both (`symm_of_inner_eq_confForm`, `nondegenerate_of_inner_eq_confForm`),
  so the statements about an arbitrary such metric do not take them.
* `ha : a ≠ 0`: FORCED. At `a = 0` the metric is the constant `η`, whose flat connection is
  Levi-Civita and vacuum (`satisfiesEinstein_confMetric_zero`).
* `hn : 3 ≤ finrank ℝ V`: FORCED. In dimension two every metric connection has `G = 0`, so the
  metric is vacuum (`satisfiesEinstein_confMetric_of_finrank_eq_two`).
* `hcov`: FORCED. Ricci curvature is that of the metric only for its Levi-Civita connections; the
  flat connection of (a) has `Ric = 0`.
* `[ContMDiffCovariantDerivative cov 1]` and `[IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, V) 1 V _]`:
  ROUTE, the signatures of `ricci` and of `IsPseudoMetricCompatible`. Both follow from the other
  hypotheses here, but a statement needs them to elaborate.
* `[FiniteDimensional ℝ V]`: FORCED through `η.inverse` (a nondegenerate form need not be onto
  the dual), ROUTE elsewhere: smoothness of `e^{2a} η` is read componentwise
  (`contDiff_clm_apply_iff`), since `ContDiff.smul_const` fails to synthesize
  `IsBoundedSMul ℝ (V →L[ℝ] V →L[ℝ] ℝ)` in this tree.
* Not taken: symmetry of `η` by `christoffel_confForm` (the Koszul formula reads the first slot
  only), and any hypothesis on `η` by `exists_apply_mul_sub_ne_zero`.
-/

public section

open Bundle ContinuousLinearMap NormedSpace CovariantDerivative PseudoRiemannian Module
open scoped Manifold ContDiff

namespace EinsteinCountermodelsTest

section Form

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The conformally flat form** `e^{2 a(x)} η` on `V`. -/
@[expose] noncomputable def confForm (η : V →L[ℝ] V →L[ℝ] ℝ) (a : V →L[ℝ] ℝ) (x : V) :
    V →L[ℝ] V →L[ℝ] ℝ :=
  Real.exp (2 * a x) • η

variable (η : V →L[ℝ] V →L[ℝ] ℝ) (a : V →L[ℝ] ℝ)

theorem confForm_apply (x u v : V) : confForm η a x u v = Real.exp (2 * a x) * η u v :=
  rfl

/-- The derivative of a component of `e^{2a} η`. -/
theorem hasFDerivAt_confForm_apply (x u v : V) :
    HasFDerivAt (fun y ↦ confForm η a y u v) (η u v • Real.exp (2 * a x) • (2 : ℝ) • a) x :=
  ((a.hasFDerivAt.const_mul 2).exp).mul_const (η u v)

/-- **The bracket `a ⊗ a - |a|² η` vanishes only for `a = 0`** once `dim V ≥ 2`. The content is for
nondegenerate `η`: for degenerate `η` the junk value `η.inverse = 0` gives `|a|² = 0`, and the
statement is `a ≠ 0`. For null `a` the witness is any `u` with `a u ≠ 0`; otherwise `η` would have
rank one. -/
theorem exists_apply_mul_sub_ne_zero (ha : a ≠ 0) (hn : 2 ≤ finrank ℝ V) :
    ∃ u v, a u * a v - a (η.inverse a) * η u v ≠ 0 := by
  obtain ⟨u, hu⟩ := DFunLike.ne_iff.1 ha
  rcases eq_or_ne (a (η.inverse a)) 0 with hα | hα
  · exact ⟨u, u, by simpa [hα] using hu⟩
  · have hη : η.IsInvertible := not_not.1 fun h ↦ hα (by simp [inverse_of_not_isInvertible h])
    by_contra! h
    refine absurd (finrank_le_one (η.inverse a) fun w ↦ ⟨a w / a (η.inverse a),
      sub_eq_zero.1 (hη.injective (ext fun z ↦ ?_))⟩) (by omega)
    rw [map_sub, map_smul, sub_apply, smul_apply, hη.self_apply_inverse, smul_eq_mul, map_zero,
      zero_apply]
    field_simp
    linear_combination h w z

theorem finrank_sub_two_ne_zero (hn : 3 ≤ finrank ℝ V) : (finrank ℝ V : ℝ) - 2 ≠ 0 :=
  sub_ne_zero.2 (by exact_mod_cast (by omega : finrank ℝ V ≠ 2))

variable [FiniteDimensional ℝ V]

/-- **`e^{2a} η` is analytic.** -/
theorem contDiff_confForm {n : ℕ∞ω} : ContDiff ℝ n (confForm η a) := by
  rw [contDiff_clm_apply_iff]
  intro u
  rw [contDiff_clm_apply_iff]
  intro v
  simp only [confForm_apply]
  exact (Real.contDiff_exp.comp (contDiff_const.mul a.contDiff)).mul contDiff_const

/-- `∂_h (e^{2a} η)(u, v) = 2 a(h) e^{2a} η(u, v)`. -/
theorem fderiv_confForm_apply (x h u v : V) :
    fderiv ℝ (confForm η a) x h u v = 2 * a h * Real.exp (2 * a x) * η u v := by
  rw [fderiv_apply₂ ((contDiff_confForm η a (n := 1)).differentiable one_ne_zero x),
    (hasFDerivAt_confForm_apply η a x u v).fderiv]
  simp only [smul_apply, smul_eq_mul]
  ring

variable {η} (hs : ∀ u v, η u v = η v u) (hnd : ∀ v, (∀ w, η v w = 0) → v = 0)

include hnd in
/-- `a♯ = η.inverse a` raises the index of `a`. -/
theorem apply_inverse_left (w : V) : η (η.inverse a) w = a w := by
  rw [(isInvertible_of_nondegenerate hnd).self_apply_inverse]

include hs hnd in
theorem apply_inverse_right (w : V) : η w (η.inverse a) = a w := by
  rw [hs, apply_inverse_left a hnd]

include hnd in
theorem isInvertible_confForm (x : V) : (confForm η a x).IsInvertible :=
  isInvertible_of_nondegenerate fun v hv ↦ hnd v fun w ↦
    (mul_eq_zero.1 ((confForm_apply η a x v w).symm.trans (hv w))).resolve_left
      (Real.exp_pos _).ne'

include hnd in
/-- **The Christoffel symbols of `e^{2a} η` are constant**:
`Γ(u, v) = a(u) v + a(v) u - η(u, v) a♯`, the conformal change `christoffel_smul` of the constant
form `η`. -/
theorem christoffel_confForm (x u v : V) :
    christoffel (confForm η a) x u v = a u • v + a v • u - η u v • η.inverse a := by
  have h := christoffel_smul (g := fun _ ↦ η) (x := x)
    (a.hasFDerivAt.const_mul 2).exp.differentiableAt (differentiableAt_const η)
    (Real.exp_pos _).ne' (isInvertible_of_nondegenerate hnd) u v
  rw [christoffel_const, ((a.hasFDerivAt.const_mul 2).exp).fderiv] at h
  refine h.trans ?_
  simp only [Pi.zero_apply, zero_apply, zero_add, smul_apply, smul_eq_mul, map_smul]
  match_scalars <;> field_simp

include hnd in
theorem fderiv_christoffel_confForm (x : V) : fderiv ℝ (christoffel (confForm η a)) x = 0 := by
  rw [funext fun y ↦ ext fun u ↦ ext fun v ↦ (christoffel_confForm a hnd y u v).trans
    (christoffel_confForm a hnd 0 u v).symm]
  exact fderiv_const_apply _

include hnd in
theorem toLinearMap_christoffel_flip (x z : V) :
    ((christoffel (confForm η a) x).flip z).toLinearMap =
      a.toLinearMap.smulRight z + a z • LinearMap.id -
        (η.flip z).toLinearMap.smulRight (η.inverse a) :=
  LinearMap.ext fun w ↦ by simp [christoffel_confForm a hnd]

include hnd in
/-- `tr (w ↦ Γ(w, z)) = n a(z)`. -/
theorem trace_christoffel_flip (x z : V) :
    LinearMap.trace ℝ V ((christoffel (confForm η a) x).flip z).toLinearMap =
      finrank ℝ V * a z := by
  rw [toLinearMap_christoffel_flip a hnd]
  simp [apply_inverse_left a hnd]
  ring

include hnd in
theorem toLinearMap_christoffel_comp (x u v : V) :
    ((christoffel (confForm η a) x u).comp ((christoffel (confForm η a) x).flip v)).toLinearMap =
      a.toLinearMap.smulRight (a u • v + (2 * a v) • u - η u v • η.inverse a) +
        (a u * a v) • LinearMap.id +
        (η.flip v).toLinearMap.smulRight
          (-(a u) • η.inverse a - a (η.inverse a) • u + η u (η.inverse a) • η.inverse a) -
        (η u).toLinearMap.smulRight (a v • η.inverse a) :=
  LinearMap.ext fun w ↦ by
    simp [christoffel_confForm a hnd]
    module

include hs hnd in
/-- `tr (w ↦ Γ(u, Γ(w, v))) = (n + 2) a(u) a(v) - 2 |a|² η(u, v)`. -/
theorem trace_christoffel_comp (x u v : V) :
    LinearMap.trace ℝ V ((christoffel (confForm η a) x u).comp
        ((christoffel (confForm η a) x).flip v)).toLinearMap =
      (finrank ℝ V + 2) * a u * a v - 2 * a (η.inverse a) * η u v := by
  rw [toLinearMap_christoffel_comp a hnd]
  simp [apply_inverse_left a hnd, apply_inverse_right a hs hnd]
  ring

end Form

section Metric

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {η : V →L[ℝ] V →L[ℝ] ℝ}
  {a : V →L[ℝ] ℝ} [∀ x : V, PseudoInnerProductSpace ℝ (TangentSpace 𝓘(ℝ, V) x)]
  (hg : ∀ (x : V) (u v : TangentSpace 𝓘(ℝ, V) x),
    pseudoInner ℝ u v = confForm η a x (fromTangentSpace x u) (fromTangentSpace x v))

include hg

/-- A metric read by `e^{2a} η` makes `η` symmetric. -/
theorem symm_of_inner_eq_confForm (u v : V) : η u v = η v u := by
  simpa [confForm_apply] using symm_of_inner_eq hg 0 u v

/-- The derivative of the metric along a field, read by `e^{2a} η`. -/
theorem mvfderiv_inner_apply (σ τ X : Π y : V, TangentSpace 𝓘(ℝ, V) y) (x : V) :
    mvfderiv 𝓘(ℝ, V) (fun y ↦ pseudoInner ℝ (σ y) (τ y)) x (X x) =
      fderiv ℝ (fun y ↦ confForm η a y (fromTangentSpace y (σ y)) (fromTangentSpace y (τ y))) x
        (fromTangentSpace x (X x)) := by
  rw [mvfderiv_eq_fderiv]
  simp only [hg]
  rfl

variable [FiniteDimensional ℝ V]

/-- A metric read by `e^{2a} η` makes `η` nondegenerate. -/
theorem nondegenerate_of_inner_eq_confForm (v : V) (hv : ∀ w, η v w = 0) : v = 0 :=
  (isInvertible_of_inner_eq hg 0).injective (ext fun w ↦ by simp [confForm_apply, hv w])

variable [IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, V) 1 V (TangentSpace 𝓘(ℝ, V) : V → Type _)]
  {cov : CovariantDerivative 𝓘(ℝ, V) V (TangentSpace 𝓘(ℝ, V) : V → Type _)}
  [ContMDiffCovariantDerivative cov 1]

/-- **The Ricci form of `e^{2a} η`** is the constant `(n - 2) (a ⊗ a - |a|² η)`, for every
Levi-Civita connection. -/
theorem ricci_confForm (hcov : cov.IsPseudoLeviCivitaConnection) (x u v : V) :
    cov.ricci x ((fromTangentSpace x).symm u) ((fromTangentSpace x).symm v) =
      ((finrank ℝ V : ℝ) - 2) * (a u * a v - a (η.inverse a) * η u v) := by
  have hs := symm_of_inner_eq_confForm hg
  have hnd := nondegenerate_of_inner_eq_confForm hg
  rw [hcov.ricci_eq_trace hg, fderiv_christoffel_confForm a hnd, trace_christoffel_flip a hnd,
    trace_christoffel_comp a hs hnd, christoffel_confForm a hnd]
  simp
  ring

/-- **`e^{2a} η` is curved at every point** for `n ≥ 3` and `a ≠ 0`, null `a` included. -/
theorem ricci_ne_zero (hcov : cov.IsPseudoLeviCivitaConnection) (ha : a ≠ 0) (hn : 3 ≤ finrank ℝ V)
    (x : V) : cov.ricci x ≠ 0 := fun h ↦ by
  obtain ⟨u, v, huv⟩ := exists_apply_mul_sub_ne_zero η a ha (by omega)
  refine mul_ne_zero (finrank_sub_two_ne_zero hn) huv ?_
  rw [← ricci_confForm hg hcov x, h, zero_apply, zero_apply]

/-- **`e^{2a} η` is not an Einstein metric**: it solves the vacuum equation for no `Λ`. The
Ricci form of its Levi-Civita connection is constant in coordinates while `g` scales by `e^{2a}`,
so `Ric = c g` at two points with different conformal factors forces `Ric = 0`, which fails. -/
theorem not_satisfiesEinstein
    [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection 𝓘(ℝ, V) V) 1] (ha : a ≠ 0)
    (hn : 3 ≤ finrank ℝ V) (Λ κ : ℝ) : ¬ SatisfiesEinstein 𝓘(ℝ, V) V Λ κ 0 := by
  intro h
  have hcov := isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection (M := V) 𝓘(ℝ, V)
  obtain ⟨u, v, huv⟩ := exists_apply_mul_sub_ne_zero η a ha (by omega)
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 ha
  have h0 := h.ricci_apply (by omega) 0 ((fromTangentSpace 0).symm u)
    ((fromTangentSpace 0).symm v)
  have h1 := h.ricci_apply (by omega) x ((fromTangentSpace x).symm u)
    ((fromTangentSpace x).symm v)
  rw [ricci_confForm hg hcov, hg, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply, confForm_apply] at h0 h1
  rw [map_zero, mul_zero, Real.exp_zero, one_mul] at h0
  refine mul_ne_zero (finrank_sub_two_ne_zero hn) huv
    (h0.trans ((mul_eq_zero.1 (by linear_combination h0 - h1 :
      2 * Λ / ((finrank ℝ V : ℝ) - 2) * η u v * (Real.exp (2 * a x) - 1) = 0)).resolve_right
        (sub_ne_zero.2 ?_)))
  rw [Ne, Real.exp_eq_one_iff]
  exact mul_ne_zero two_ne_zero hx

end Metric

section Weitzenboeck

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The Weitzenböck connection** `d + a ⊗ id`, `D_u σ = dσ(u) + a(u) σ`
(`fromTangentSpace_weitzenboeck`). -/
noncomputable abbrev weitzenboeck (a : V →L[ℝ] ℝ) :
    CovariantDerivative 𝓘(ℝ, V) V (TangentSpace 𝓘(ℝ, V) : V → Type _) :=
  (trivialTangent ℝ V).addOneForm fun _ ↦ smulRightL ℝ V V a

variable (a : V →L[ℝ] ℝ)

theorem smulRightL_smulRightL_sub (p q r : V) :
    smulRightL ℝ V V a (smulRightL ℝ V V a r q) p -
      smulRightL ℝ V V a (smulRightL ℝ V V a r p) q = 0 := by
  simp [smul_smul, mul_comm]

/-- The Weitzenböck connection in coordinates. -/
theorem fromTangentSpace_weitzenboeck (σ : Π y : V, TangentSpace 𝓘(ℝ, V) y) (x : V)
    (u : TangentSpace 𝓘(ℝ, V) x) :
    fromTangentSpace x (weitzenboeck a σ x u) =
      fderiv ℝ (fun y ↦ fromTangentSpace y (σ y)) x (fromTangentSpace x u) +
        a (fromTangentSpace x u) • fromTangentSpace x (σ x) := by
  rw [trivialTangent_addOneForm_const_apply, map_add, trivialTangent_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  rfl

variable [FiniteDimensional ℝ V]

/-- **The Weitzenböck connection is flat.** -/
theorem curvatureTensor_weitzenboeck (x : V) : (weitzenboeck a).curvatureTensor x = 0 := by
  ext u v w
  rw [curvatureTensor_trivialTangent_addOneForm_const]
  exact smulRightL_smulRightL_sub a u v w

/-- **The torsion of the Weitzenböck connection** is `a(u) v - a(v) u`. -/
theorem torsion_weitzenboeck (x : V) (u v : TangentSpace 𝓘(ℝ, V) x) :
    (weitzenboeck a).torsion x u v = ((a u • v - a v • u : V) : TangentSpace 𝓘(ℝ, V) x) := by
  refine ((trivialTangent ℝ V).torsion_addOneForm _ x u v).trans ?_
  rw [torsion_trivialTangent_eq_zero, Pi.zero_apply, zero_apply, zero_apply, zero_add]
  rfl

variable {η : V →L[ℝ] V →L[ℝ] ℝ} {a} [∀ x : V, PseudoInnerProductSpace ℝ (TangentSpace 𝓘(ℝ, V) x)]
  [IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, V) 1 V (TangentSpace 𝓘(ℝ, V) : V → Type _)]

/-- **The Weitzenböck connection preserves `e^{2a} η`**: the derivative `2 a(X) e^{2a} η` of the
conformal factor is absorbed by the two terms `a(X) σ`, `a(X) τ`. -/
theorem isPseudoMetricCompatible_weitzenboeck
    (hg : ∀ (x : V) (u v : TangentSpace 𝓘(ℝ, V) x),
      pseudoInner ℝ u v = confForm η a x (fromTangentSpace x u) (fromTangentSpace x v)) :
    (weitzenboeck a).IsPseudoMetricCompatible := by
  rw [isPseudoMetricCompatible_iff]
  intro x X σ τ _ hσ hτ
  beta_reduce
  rw [mvfderiv_inner_apply hg, (((contDiff_confForm η a (n := 1)).differentiable one_ne_zero
    x).hasFDerivAt.clm_apply (TangentBundle.mdifferentiableAt_section_model_space_iff.mp
      hσ).hasFDerivAt |>.clm_apply (TangentBundle.mdifferentiableAt_section_model_space_iff.mp
        hτ).hasFDerivAt).fderiv, hg, hg, fromTangentSpace_weitzenboeck,
    fromTangentSpace_weitzenboeck]
  simp only [add_apply, comp_apply, flip_apply, map_add, map_smul, fderiv_confForm_apply,
    confForm_apply, smul_apply, smul_eq_mul]
  ring

end Weitzenboeck

section Countermodels

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {η : V →L[ℝ] V →L[ℝ] ℝ} (hs : ∀ u v, η u v = η v u) (hnd : ∀ v, (∀ w, η v w = 0) → v = 0)
  (a : V →L[ℝ] ℝ)

/-- **The metric `e^{2 a(x)} η`** on `V`, analytic. -/
@[expose] noncomputable def confMetric : PseudoRiemannianMetric 𝓘(ℝ, V) ω V :=
  .ofContDiff (confForm η a) (fun x u v ↦ by rw [confForm_apply, confForm_apply, hs])
    (fun x v hv ↦ hnd v fun w ↦ (mul_eq_zero.1 ((confForm_apply η a x v w).symm.trans
      (hv w))).resolve_left (Real.exp_pos _).ne')
    (contDiff_confForm η a)

theorem inner_confMetric :
    letI := (confMetric hs hnd a).toPseudoInnerProductSpace
    ∀ (x : V) (u v : TangentSpace 𝓘(ℝ, V) x),
      pseudoInner ℝ u v = confForm η a x (fromTangentSpace x u) (fromTangentSpace x v) :=
  fun _ _ _ ↦ rfl

/-- **`e^{2a} η` solves Einstein's vacuum equation for no `Λ`.** -/
theorem not_satisfiesEinstein_confMetric (ha : a ≠ 0) (hn : 3 ≤ finrank ℝ V) (Λ : ℝ) :
    letI := (confMetric hs hnd a).toPseudoInnerProductSpace
    ¬ PseudoRiemannian.SatisfiesEinstein 𝓘(ℝ, V) V Λ 1 0 := by
  let _ := (confMetric hs hnd a).toPseudoInnerProductSpace
  exact not_satisfiesEinstein (inner_confMetric hs hnd a) ha hn Λ 1

/-- **Countermodel (a): metric compatibility is forced.** For `e^{2a} η`, `n ≥ 3`, `a ≠ 0`, the
flat connection is torsion-free and flat, so its Einstein tensor vanishes, while the metric solves
Einstein's vacuum equation for no `Λ`. So the flat connection does not carry the Einstein tensor
of the metric, and it is not metric-compatible. -/
theorem einsteinTensor_trivialTangent_and_not_satisfiesEinstein (ha : a ≠ 0)
    (hn : 3 ≤ finrank ℝ V) :
    letI := (confMetric hs hnd a).toPseudoInnerProductSpace
    (trivialTangent ℝ V).torsion = 0 ∧ (∀ x, (trivialTangent ℝ V).curvatureTensor x = 0) ∧
      (∀ x, (trivialTangent ℝ V).einsteinTensor x = 0) ∧
      (∀ Λ, ¬ PseudoRiemannian.SatisfiesEinstein 𝓘(ℝ, V) V Λ 1 0) ∧
      ¬ (trivialTangent ℝ V).IsPseudoMetricCompatible := by
  let _ := (confMetric hs hnd a).toPseudoInnerProductSpace
  refine ⟨torsion_trivialTangent_eq_zero, CovariantDerivative.curvatureTensor_trivialTangent,
    fun x ↦ einsteinTensor_eq_zero_of_curvatureTensor_eq_zero
      (CovariantDerivative.curvatureTensor_trivialTangent x),
    not_satisfiesEinstein_confMetric hs hnd a ha hn, fun hm ↦ ?_⟩
  refine not_satisfiesEinstein_confMetric hs hnd a ha hn 0
    (satisfiesEinstein_zero_of_curvatureTensor_eq_zero fun x ↦ ?_)
  rw [← (⟨hm, torsion_trivialTangent_eq_zero⟩ :
      (trivialTangent ℝ V).IsPseudoLeviCivitaConnection).curvatureTensor_eq
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection _)]
  exact CovariantDerivative.curvatureTensor_trivialTangent x

/-- **Countermodel (b): torsion-freeness is forced.** For `e^{2a} η`, `n ≥ 3`, `a ≠ 0`, the
Weitzenböck connection `d + a ⊗ id` is metric-compatible and flat, so its Einstein tensor
vanishes, while the metric solves Einstein's vacuum equation for no `Λ`. So the Weitzenböck
connection does not carry the Einstein tensor of the metric, and it has torsion
(`torsion_weitzenboeck`). -/
theorem einsteinTensor_weitzenboeck_and_not_satisfiesEinstein (ha : a ≠ 0)
    (hn : 3 ≤ finrank ℝ V) :
    letI := (confMetric hs hnd a).toPseudoInnerProductSpace
    (weitzenboeck a).IsPseudoMetricCompatible ∧ (∀ x, (weitzenboeck a).curvatureTensor x = 0) ∧
      (∀ x, (weitzenboeck a).einsteinTensor x = 0) ∧
      (∀ Λ, ¬ PseudoRiemannian.SatisfiesEinstein 𝓘(ℝ, V) V Λ 1 0) ∧
      (weitzenboeck a).torsion ≠ 0 := by
  let _ := (confMetric hs hnd a).toPseudoInnerProductSpace
  have hm := isPseudoMetricCompatible_weitzenboeck (inner_confMetric hs hnd a)
  refine ⟨hm, curvatureTensor_weitzenboeck a,
    fun x ↦ einsteinTensor_eq_zero_of_curvatureTensor_eq_zero (curvatureTensor_weitzenboeck a x),
    not_satisfiesEinstein_confMetric hs hnd a ha hn, fun ht ↦ ?_⟩
  refine not_satisfiesEinstein_confMetric hs hnd a ha hn 0
    (satisfiesEinstein_zero_of_curvatureTensor_eq_zero fun x ↦ ?_)
  rw [← (⟨hm, ht⟩ : (weitzenboeck a).IsPseudoLeviCivitaConnection).curvatureTensor_eq
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection _)]
  exact curvatureTensor_weitzenboeck a x

/-- **`a ≠ 0` is forced**: at `a = 0` the metric is the constant `η`, which is flat and vacuum. -/
theorem satisfiesEinstein_confMetric_zero :
    letI := (confMetric hs hnd 0).toPseudoInnerProductSpace
    PseudoRiemannian.SatisfiesEinstein 𝓘(ℝ, V) V 0 1 0 := by
  let _ := (confMetric hs hnd 0).toPseudoInnerProductSpace
  exact satisfiesEinstein_zero_of_curvatureTensor_eq_zero
    (IsPseudoLeviCivitaConnection.curvatureTensor_eq_zero_of_christoffel_eq_zero
      (inner_confMetric hs hnd 0) (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection 𝓘(ℝ, V))
      (funext fun _ ↦ ext fun _ ↦ ext fun _ ↦ by simp [christoffel_confForm 0 hnd]))

/-- **`3 ≤ n` is forced**: in dimension two `e^{2a} η` solves the vacuum equation, as every metric
does. -/
theorem satisfiesEinstein_confMetric_of_finrank_eq_two (h2 : finrank ℝ V = 2) :
    letI := (confMetric hs hnd a).toPseudoInnerProductSpace
    PseudoRiemannian.SatisfiesEinstein 𝓘(ℝ, V) V 0 1 0 := by
  let _ := (confMetric hs hnd a).toPseudoInnerProductSpace
  exact satisfiesEinstein_zero_of_finrank_eq_two h2 1

end Countermodels

section Minkowski

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Both countermodels on the flat-slicing FLRW metric** `e^{2t} (|dx|² - dt²)` on `F × ℝ`,
`dim F ≥ 2`: Minkowski `η` and `a = dt` satisfy every hypothesis. -/
theorem countermodels_minkowski (hF : 2 ≤ finrank ℝ F) :
    letI := (confMetric (PseudoInnerProductSpace.prodDiffSL_symm F ℝ)
      (PseudoInnerProductSpace.prodDiffSL_nondegenerate F ℝ)
      (snd ℝ F ℝ)).toPseudoInnerProductSpace
    ((∀ x, (trivialTangent ℝ (F × ℝ)).einsteinTensor x = 0) ∧
        ¬ (trivialTangent ℝ (F × ℝ)).IsPseudoMetricCompatible) ∧
      ((∀ x, (weitzenboeck (snd ℝ F ℝ)).einsteinTensor x = 0) ∧
        (weitzenboeck (snd ℝ F ℝ)).IsPseudoMetricCompatible ∧
        (weitzenboeck (snd ℝ F ℝ)).torsion ≠ 0) ∧
      ∀ Λ, ¬ PseudoRiemannian.SatisfiesEinstein 𝓘(ℝ, F × ℝ) (F × ℝ) Λ 1 0 := by
  have ha : snd ℝ F ℝ ≠ 0 := DFunLike.ne_iff.2 ⟨(0, 1), by simp⟩
  have hn : 3 ≤ finrank ℝ (F × ℝ) := by
    rw [finrank_prod, finrank_self]
    omega
  obtain ⟨-, -, hva, hΛ, hma⟩ := einsteinTensor_trivialTangent_and_not_satisfiesEinstein
    (PseudoInnerProductSpace.prodDiffSL_symm F ℝ)
    (PseudoInnerProductSpace.prodDiffSL_nondegenerate F ℝ) _ ha hn
  obtain ⟨hmb, -, hvb, -, htb⟩ := einsteinTensor_weitzenboeck_and_not_satisfiesEinstein
    (PseudoInnerProductSpace.prodDiffSL_symm F ℝ)
    (PseudoInnerProductSpace.prodDiffSL_nondegenerate F ℝ) _ ha hn
  exact ⟨⟨hva, hma⟩, ⟨hvb, hmb, htb⟩, hΛ⟩

end Minkowski

end EinsteinCountermodelsTest
