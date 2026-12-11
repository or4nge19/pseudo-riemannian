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

`IsLeviCivitaConnection.satisfiesEinstein_iff` turns the equation `G^∇ + Λ g = κ T` of a
metric-compatible torsion-free connection into Einstein's equation of the metric,
`PseudoRiemannian.SatisfiesEinstein`. Neither half of the hypothesis can be dropped. One carrier
shows both: a finite-dimensional real vector space `V` with the conformally flat metric
`g_x = e^{2 a(x)} η`, for a symmetric nondegenerate form `η` of any signature and a nonzero
covector `a`. An affine exponent `a + c` gives the same family, with `e^{2c} η` in place of `η`.
For `η` Minkowski and `a = dt` it is the flat-slicing FLRW metric `e^{2t} (|dx|² - dt²)`.

* The Christoffel symbols are constant, `Γ(u, v) = a(u) v + a(v) u - η(u, v) a♯` with
  `η(a♯, ·) = a`, and the Ricci form is `(n - 2) (a ⊗ a - |a|² η)` with `|a|² = a(a♯)`. For
  `n ≥ 3` it vanishes at no point, null `a` included, and the metric solves Einstein's vacuum
  equation for no cosmological constant.
* (a) The flat connection `trivialTangent` is torsion-free and flat, so it solves the vacuum
  equation of a connection with `Λ = 0`. It is not metric-compatible.
* (b) The Weitzenböck connection `d + a ⊗ id` is metric-compatible and flat, so it solves the same
  equation. Its torsion is `a(u) v - a(v) u`.

## Main statements

* `EinsteinCountermodelsTest.ricci_confForm`, `ricci_ne_zero`: the Ricci form of every
  Levi-Civita connection of `e^{2a} η`, nonzero at every point.
* `EinsteinCountermodelsTest.not_isEinsteinVacuum`: `e^{2a} η` is not an Einstein metric.
* `EinsteinCountermodelsTest.isEinsteinVacuum_trivialTangent_and_not_satisfiesEinstein`:
  **metric compatibility is forced**.
* `EinsteinCountermodelsTest.isEinsteinVacuum_weitzenboeck_and_not_satisfiesEinstein`:
  **torsion-freeness is forced**.
* `EinsteinCountermodelsTest.countermodels_minkowski`: both hold for the flat-slicing FLRW metric
  on `F × ℝ`, `dim F ≥ 2`.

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
  ROUTE, the signatures of `ricci` and of `IsMetricCompatible`. Both follow from the other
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

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} [ContMDiffCovariantDerivative cov 1]

/-- **The Ricci form of a vacuum connection** is `(2Λ / (n - 2)) g` outside dimension two. -/
theorem ricci_apply_of_isEinsteinVacuum (hn : finrank ℝ E ≠ 2) {Λ : ℝ}
    (h : cov.IsEinsteinVacuum Λ) (x : M) (u v : TangentSpace I x) :
    cov.ricci x u v = 2 * Λ / ((finrank ℝ E : ℝ) - 2) * inner ℝ u v := by
  rw [(isEinsteinVacuum_iff_isEinstein hn).1 h x, smul_apply, smul_apply, smul_eq_mul,
    PseudoInnerProductSpace.innerSL_apply]

variable [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  [ContMDiffCovariantDerivative (leviCivitaConnection I M) 1]

/-- **A torsion-free connection that solves an equation the metric does not solve is not
metric-compatible**: otherwise it would be Levi-Civita, and the link theorem applies. -/
theorem not_isMetricCompatible_of_satisfiesEinstein (htor : cov.torsion = 0) {Λ κ : ℝ}
    {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (h : cov.SatisfiesEinstein Λ κ T) (hg : ¬ PseudoRiemannian.SatisfiesEinstein I M Λ κ T) :
    ¬ cov.IsMetricCompatible :=
  fun hm ↦ hg ((⟨hm, htor⟩ : cov.IsLeviCivitaConnection).satisfiesEinstein_iff.1 h)

/-- **A metric connection that solves an equation the metric does not solve has torsion.** -/
theorem torsion_ne_zero_of_satisfiesEinstein (hm : cov.IsMetricCompatible) {Λ κ : ℝ}
    {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (h : cov.SatisfiesEinstein Λ κ T) (hg : ¬ PseudoRiemannian.SatisfiesEinstein I M Λ κ T) :
    cov.torsion ≠ 0 :=
  fun ht ↦ hg ((⟨hm, ht⟩ : cov.IsLeviCivitaConnection).satisfiesEinstein_iff.1 h)

end General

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

/-- **The bracket `a ⊗ a - |a|² η` vanishes only for `a = 0`** once `dim V ≥ 2`, for every
form `η`. For null `a` the witness is any `u` with `a u ≠ 0`; otherwise `η` would have rank one. -/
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
`Γ(u, v) = a(u) v + a(v) u - η(u, v) a♯`. -/
theorem christoffel_confForm (x u v : V) :
    christoffel (confForm η a) x u v = a u • v + a v • u - η u v • η.inverse a := by
  refine (isInvertible_confForm a hnd x).injective (ext fun w ↦ ?_)
  rw [apply_christoffel (isInvertible_confForm a hnd x), fderiv_confForm_apply,
    fderiv_confForm_apply, fderiv_confForm_apply]
  simp only [confForm_apply, smul_apply, smul_eq_mul, map_add, map_sub, map_smul, add_apply,
    sub_apply, apply_inverse_left a hnd]
  ring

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
    inner ℝ u v = confForm η a x (fromTangentSpace x u) (fromTangentSpace x v))

include hg

/-- A metric read by `e^{2a} η` makes `η` symmetric. -/
theorem symm_of_inner_eq_confForm (u v : V) : η u v = η v u := by
  simpa [confForm_apply] using symm_of_inner_eq hg 0 u v

/-- The derivative of the metric along a field, read by `e^{2a} η`. -/
theorem mvfderiv_inner_apply (σ τ X : Π y : V, TangentSpace 𝓘(ℝ, V) y) (x : V) :
    mvfderiv 𝓘(ℝ, V) (fun y ↦ inner ℝ (σ y) (τ y)) x (X x) =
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
theorem ricci_confForm (hcov : cov.IsLeviCivitaConnection) (x u v : V) :
    cov.ricci x ((fromTangentSpace x).symm u) ((fromTangentSpace x).symm v) =
      ((finrank ℝ V : ℝ) - 2) * (a u * a v - a (η.inverse a) * η u v) := by
  have hs := symm_of_inner_eq_confForm hg
  have hnd := nondegenerate_of_inner_eq_confForm hg
  rw [hcov.ricci_eq_trace hg, fderiv_christoffel_confForm a hnd, trace_christoffel_flip a hnd,
    trace_christoffel_comp a hs hnd, christoffel_confForm a hnd]
  simp
  ring

/-- **`e^{2a} η` is curved at every point** for `n ≥ 3` and `a ≠ 0`, null `a` included. -/
theorem ricci_ne_zero (hcov : cov.IsLeviCivitaConnection) (ha : a ≠ 0) (hn : 3 ≤ finrank ℝ V)
    (x : V) : cov.ricci x ≠ 0 := fun h ↦ by
  obtain ⟨u, v, huv⟩ := exists_apply_mul_sub_ne_zero η a ha (by omega)
  refine mul_ne_zero (finrank_sub_two_ne_zero hn) huv ?_
  rw [← ricci_confForm hg hcov x, h, zero_apply, zero_apply]

/-- **`e^{2a} η` is not an Einstein metric**: its Levi-Civita connections solve the vacuum
equation for no `Λ`. Their Ricci form is constant in coordinates while `g` scales by `e^{2a}`, so
`Ric = c g` at two points with different conformal factors forces `Ric = 0`, which fails. -/
theorem not_isEinsteinVacuum (hcov : cov.IsLeviCivitaConnection) (ha : a ≠ 0)
    (hn : 3 ≤ finrank ℝ V) (Λ : ℝ) : ¬ cov.IsEinsteinVacuum Λ := by
  intro h
  obtain ⟨u, v, huv⟩ := exists_apply_mul_sub_ne_zero η a ha (by omega)
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 ha
  have h0 := ricci_apply_of_isEinsteinVacuum (by omega) h 0 ((fromTangentSpace 0).symm u)
    ((fromTangentSpace 0).symm v)
  have h1 := ricci_apply_of_isEinsteinVacuum (by omega) h x ((fromTangentSpace x).symm u)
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

section ConstantForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The constant vector field with coordinate value `z`. -/
@[expose] noncomputable def constField (z : V) : Π y : V, TangentSpace 𝓘(ℝ, V) y :=
  fun y ↦ (fromTangentSpace (𝕜 := ℝ) y).symm z

theorem fderiv_constField (z x : V) : fderiv ℝ (constField z : V → V) x = 0 :=
  fderiv_const_apply z

theorem extend_constField (x z : V) :
    FiberBundle.extend V ((fromTangentSpace (𝕜 := ℝ) x).symm z) = constField z :=
  TangentBundle.extend_model_space x z

theorem trivialTangent_constField (z y : V) : trivialTangent ℝ V (constField z) y = 0 := by
  ext u
  rw [trivialTangent_apply]
  simp [constField]

/-- `d + A` for a constant tensor `A`: `(d + A)_u σ = dσ(u) + A(σ, u)`. -/
theorem addOneForm_const_apply (A : V →L[ℝ] V →L[ℝ] V) (σ : Π y : V, TangentSpace 𝓘(ℝ, V) y)
    (y : V) (u : TangentSpace 𝓘(ℝ, V) y) :
    (trivialTangent ℝ V).addOneForm (fun _ ↦ A) σ y u =
      trivialTangent ℝ V σ y u + @id (TangentSpace 𝓘(ℝ, V) y) (A (σ y) u) :=
  rfl

theorem addOneForm_const_constField (A : V →L[ℝ] V →L[ℝ] V) (z y : V)
    (u : TangentSpace 𝓘(ℝ, V) y) :
    (trivialTangent ℝ V).addOneForm (fun _ ↦ A) (constField z) y u = constField (A z u) y := by
  rw [addOneForm_const_apply, trivialTangent_constField, zero_apply, zero_add]
  rfl

theorem addOneForm_const_constField_comp (A : V →L[ℝ] V →L[ℝ] V) (z z' : V) :
    (fun y ↦ (trivialTangent ℝ V).addOneForm (fun _ ↦ A) (constField z) y (constField z' y)) =
      constField (A z z') :=
  funext fun y ↦ addOneForm_const_constField A z y _

/-- A constant field of `(1, 2)`-tensors on `V` is analytic. -/
theorem contMDiff_const_tensor (A : V →L[ℝ] V →L[ℝ] V) {n : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, V) (𝓘(ℝ, V).prod 𝓘(ℝ, V →L[ℝ] V →L[ℝ] V)) n
      (fun x ↦ TotalSpace.mk' (V →L[ℝ] V →L[ℝ] V)
        (E := fun x : V ↦ TangentSpace 𝓘(ℝ, V) x →L[ℝ] TangentSpace 𝓘(ℝ, V) x →L[ℝ]
          TangentSpace 𝓘(ℝ, V) x) x A) := fun x₀ ↦ by
  refine (contMDiffAt_hom_bundle _).2 ⟨contMDiffAt_id,
    (contMDiffAt_const (c := A)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)⟩
  ext v w
  rw [inCoordinates_apply_eq₂ (by trivial) (by trivial) (by trivial)]
  dsimp only
  rw [TangentBundle.trivializationAt_symm_model_space,
    TangentBundle.trivializationAt_symm_model_space, ← Trivialization.continuousLinearMapAt_apply,
    TangentBundle.continuousLinearMapAt_model_space]
  rfl

/-- `d + A` is analytic for a constant `A`. -/
instance (A : V →L[ℝ] V →L[ℝ] V) {n : ℕ∞ω} :
    ContMDiffCovariantDerivative ((trivialTangent ℝ V).addOneForm fun _ ↦ A) n :=
  _root_.ContMDiffCovariantDerivative.addOneForm (trivialTangent ℝ V) (contMDiff_const_tensor A)

variable [FiniteDimensional ℝ V]

/-- Constant fields commute: the flat connection is torsion-free and kills them. -/
theorem mlieBracket_constField (z z' x : V) :
    VectorField.mlieBracket 𝓘(ℝ, V) (constField z) (constField z') x = 0 := by
  have h := (trivialTangent ℝ V).torsion_apply_eq_extend (x := x)
    ((fromTangentSpace (𝕜 := ℝ) x).symm z) ((fromTangentSpace (𝕜 := ℝ) x).symm z')
  rw [torsion_trivialTangent_eq_zero, extend_constField, extend_constField,
    trivialTangent_constField, trivialTangent_constField, Pi.zero_apply, zero_apply, zero_apply,
    zero_apply, zero_apply, sub_self, zero_sub] at h
  exact neg_eq_zero.1 h.symm

/-- **The curvature of `d + A`** for a constant `A` is `A ∧ A`:
`R(u, v) w = A(A(w, v), u) - A(A(w, u), v)`. -/
theorem curvatureTensor_addOneForm_const (A : V →L[ℝ] V →L[ℝ] V) (x : V)
    (u v w : TangentSpace 𝓘(ℝ, V) x) :
    ((trivialTangent ℝ V).addOneForm fun _ ↦ A).curvatureTensor x u v w =
      ((A (A w v) u - A (A w u) v : V) : TangentSpace 𝓘(ℝ, V) x) := by
  obtain ⟨u, rfl⟩ := (fromTangentSpace (𝕜 := ℝ) x).symm.surjective u
  obtain ⟨v, rfl⟩ := (fromTangentSpace (𝕜 := ℝ) x).symm.surjective v
  obtain ⟨w, rfl⟩ := (fromTangentSpace (𝕜 := ℝ) x).symm.surjective w
  rw [curvatureTensor_apply_eq_extend, extend_constField, extend_constField, extend_constField,
    curvature_apply, mlieBracket_constField, map_zero, sub_zero, addOneForm_const_constField_comp,
    addOneForm_const_constField_comp, addOneForm_const_constField, addOneForm_const_constField]
  rfl

/-- **The torsion of `d + A`** for a constant `A` is `A(v, u) - A(u, v)`. -/
theorem torsion_addOneForm_const (A : V →L[ℝ] V →L[ℝ] V) (x : V)
    (u v : TangentSpace 𝓘(ℝ, V) x) :
    ((trivialTangent ℝ V).addOneForm fun _ ↦ A).torsion x u v =
      ((A v u - A u v : V) : TangentSpace 𝓘(ℝ, V) x) := by
  obtain ⟨u, rfl⟩ := (fromTangentSpace (𝕜 := ℝ) x).symm.surjective u
  obtain ⟨v, rfl⟩ := (fromTangentSpace (𝕜 := ℝ) x).symm.surjective v
  rw [torsion_apply_eq_extend, extend_constField, extend_constField, mlieBracket_constField,
    sub_zero, addOneForm_const_constField, addOneForm_const_constField]
  rfl

end ConstantForm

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
  rw [addOneForm_const_apply, map_add, trivialTangent_apply, ContinuousLinearEquiv.apply_symm_apply]
  rfl

variable [FiniteDimensional ℝ V]

/-- **The Weitzenböck connection is flat.** -/
theorem curvatureTensor_weitzenboeck (x : V) : (weitzenboeck a).curvatureTensor x = 0 := by
  ext u v w
  rw [curvatureTensor_addOneForm_const]
  exact smulRightL_smulRightL_sub a u v w

/-- **The torsion of the Weitzenböck connection** is `a(u) v - a(v) u`. -/
theorem torsion_weitzenboeck (x : V) (u v : TangentSpace 𝓘(ℝ, V) x) :
    (weitzenboeck a).torsion x u v = ((a u • v - a v • u : V) : TangentSpace 𝓘(ℝ, V) x) := by
  rw [torsion_addOneForm_const]
  rfl

variable {η : V →L[ℝ] V →L[ℝ] ℝ} {a} [∀ x : V, PseudoInnerProductSpace ℝ (TangentSpace 𝓘(ℝ, V) x)]
  [IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, V) 1 V (TangentSpace 𝓘(ℝ, V) : V → Type _)]

/-- **The Weitzenböck connection preserves `e^{2a} η`**: the derivative `2 a(X) e^{2a} η` of the
conformal factor is absorbed by the two terms `a(X) σ`, `a(X) τ`. -/
theorem isMetricCompatible_weitzenboeck
    (hg : ∀ (x : V) (u v : TangentSpace 𝓘(ℝ, V) x),
      inner ℝ u v = confForm η a x (fromTangentSpace x u) (fromTangentSpace x v)) :
    (weitzenboeck a).IsMetricCompatible := by
  rw [isMetricCompatible_iff]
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
      inner ℝ u v = confForm η a x (fromTangentSpace x u) (fromTangentSpace x v) :=
  fun _ _ _ ↦ rfl

/-- **`e^{2a} η` solves Einstein's vacuum equation for no `Λ`.** -/
theorem not_satisfiesEinstein_confMetric (ha : a ≠ 0) (hn : 3 ≤ finrank ℝ V) (Λ : ℝ) :
    letI := (confMetric hs hnd a).toPseudoInnerProductSpace
    ¬ PseudoRiemannian.SatisfiesEinstein 𝓘(ℝ, V) V Λ 1 0 := by
  let _ := (confMetric hs hnd a).toPseudoInnerProductSpace
  exact not_isEinsteinVacuum (inner_confMetric hs hnd a)
    (isLeviCivitaConnection_leviCivitaConnection 𝓘(ℝ, V)) ha hn Λ

/-- **Countermodel (a): metric compatibility is forced.** For `e^{2a} η`, `n ≥ 3`, `a ≠ 0`, the
flat connection is torsion-free and flat, so it solves the vacuum equation of a connection with
`Λ = 0`, while the metric solves Einstein's vacuum equation for no `Λ`. So
`IsLeviCivitaConnection.satisfiesEinstein_iff` fails for torsion-free connections, and the flat
connection is not metric-compatible. -/
theorem isEinsteinVacuum_trivialTangent_and_not_satisfiesEinstein (ha : a ≠ 0)
    (hn : 3 ≤ finrank ℝ V) :
    letI := (confMetric hs hnd a).toPseudoInnerProductSpace
    (trivialTangent ℝ V).torsion = 0 ∧ (∀ x, (trivialTangent ℝ V).curvatureTensor x = 0) ∧
      (trivialTangent ℝ V).IsEinsteinVacuum 0 ∧
      (∀ Λ, ¬ PseudoRiemannian.SatisfiesEinstein 𝓘(ℝ, V) V Λ 1 0) ∧
      ¬ (trivialTangent ℝ V).IsMetricCompatible := by
  let _ := (confMetric hs hnd a).toPseudoInnerProductSpace
  exact ⟨torsion_trivialTangent_eq_zero, CovariantDerivative.curvatureTensor_trivialTangent,
    isEinsteinVacuum_zero_of_curvatureTensor_eq_zero
      CovariantDerivative.curvatureTensor_trivialTangent,
    not_satisfiesEinstein_confMetric hs hnd a ha hn,
    not_isMetricCompatible_of_satisfiesEinstein torsion_trivialTangent_eq_zero
      (isEinsteinVacuum_zero_of_curvatureTensor_eq_zero
        CovariantDerivative.curvatureTensor_trivialTangent)
      (not_satisfiesEinstein_confMetric hs hnd a ha hn 0)⟩

/-- **Countermodel (b): torsion-freeness is forced.** For `e^{2a} η`, `n ≥ 3`, `a ≠ 0`, the
Weitzenböck connection `d + a ⊗ id` is metric-compatible and flat, so it solves the vacuum
equation of a connection with `Λ = 0`, while the metric solves Einstein's vacuum equation for no
`Λ`. So `IsLeviCivitaConnection.satisfiesEinstein_iff` fails for metric connections, and the
Weitzenböck connection has torsion (`torsion_weitzenboeck`). -/
theorem isEinsteinVacuum_weitzenboeck_and_not_satisfiesEinstein (ha : a ≠ 0)
    (hn : 3 ≤ finrank ℝ V) :
    letI := (confMetric hs hnd a).toPseudoInnerProductSpace
    (weitzenboeck a).IsMetricCompatible ∧ (∀ x, (weitzenboeck a).curvatureTensor x = 0) ∧
      (weitzenboeck a).IsEinsteinVacuum 0 ∧
      (∀ Λ, ¬ PseudoRiemannian.SatisfiesEinstein 𝓘(ℝ, V) V Λ 1 0) ∧
      (weitzenboeck a).torsion ≠ 0 := by
  let _ := (confMetric hs hnd a).toPseudoInnerProductSpace
  exact ⟨isMetricCompatible_weitzenboeck (inner_confMetric hs hnd a),
    curvatureTensor_weitzenboeck a,
    isEinsteinVacuum_zero_of_curvatureTensor_eq_zero (curvatureTensor_weitzenboeck a),
    not_satisfiesEinstein_confMetric hs hnd a ha hn,
    torsion_ne_zero_of_satisfiesEinstein
      (isMetricCompatible_weitzenboeck (inner_confMetric hs hnd a))
      (isEinsteinVacuum_zero_of_curvatureTensor_eq_zero (curvatureTensor_weitzenboeck a))
      (not_satisfiesEinstein_confMetric hs hnd a ha hn 0)⟩

/-- **`a ≠ 0` is forced**: at `a = 0` the metric is the constant `η`, which is flat and vacuum. -/
theorem satisfiesEinstein_confMetric_zero :
    letI := (confMetric hs hnd 0).toPseudoInnerProductSpace
    PseudoRiemannian.SatisfiesEinstein 𝓘(ℝ, V) V 0 1 0 := by
  let _ := (confMetric hs hnd 0).toPseudoInnerProductSpace
  exact isEinsteinVacuum_zero_of_curvatureTensor_eq_zero
    (IsLeviCivitaConnection.curvatureTensor_eq_zero_of_christoffel_eq_zero
      (inner_confMetric hs hnd 0) (isLeviCivitaConnection_leviCivitaConnection 𝓘(ℝ, V))
      (funext fun _ ↦ ext fun _ ↦ ext fun _ ↦ by simp [christoffel_confForm 0 hnd]))

/-- **`3 ≤ n` is forced**: in dimension two `e^{2a} η` solves the vacuum equation, as every metric
does. -/
theorem satisfiesEinstein_confMetric_of_finrank_eq_two (h2 : finrank ℝ V = 2) :
    letI := (confMetric hs hnd a).toPseudoInnerProductSpace
    PseudoRiemannian.SatisfiesEinstein 𝓘(ℝ, V) V 0 1 0 := by
  let _ := (confMetric hs hnd a).toPseudoInnerProductSpace
  exact (isLeviCivitaConnection_leviCivitaConnection 𝓘(ℝ,
    V)).isMetricCompatible.isEinsteinVacuum_zero_of_finrank_eq_two h2

end Countermodels

section Minkowski

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Both countermodels on the flat-slicing FLRW metric** `e^{2t} (|dx|² - dt²)` on `F × ℝ`,
`dim F ≥ 2`: Minkowski `η` and `a = dt` satisfy every hypothesis. -/
theorem countermodels_minkowski (hF : 2 ≤ finrank ℝ F) :
    letI := (confMetric (PseudoInnerProductSpace.prodDiffSL_symm F ℝ)
      (PseudoInnerProductSpace.prodDiffSL_nondegenerate F ℝ)
      (snd ℝ F ℝ)).toPseudoInnerProductSpace
    ((trivialTangent ℝ (F × ℝ)).IsEinsteinVacuum 0 ∧
        ¬ (trivialTangent ℝ (F × ℝ)).IsMetricCompatible) ∧
      ((weitzenboeck (snd ℝ F ℝ)).IsEinsteinVacuum 0 ∧
        (weitzenboeck (snd ℝ F ℝ)).IsMetricCompatible ∧
        (weitzenboeck (snd ℝ F ℝ)).torsion ≠ 0) ∧
      ∀ Λ, ¬ PseudoRiemannian.SatisfiesEinstein 𝓘(ℝ, F × ℝ) (F × ℝ) Λ 1 0 := by
  have ha : snd ℝ F ℝ ≠ 0 := DFunLike.ne_iff.2 ⟨(0, 1), by simp⟩
  have hn : 3 ≤ finrank ℝ (F × ℝ) := by
    rw [finrank_prod, finrank_self]
    omega
  obtain ⟨-, -, hva, hΛ, hma⟩ := isEinsteinVacuum_trivialTangent_and_not_satisfiesEinstein
    (PseudoInnerProductSpace.prodDiffSL_symm F ℝ)
    (PseudoInnerProductSpace.prodDiffSL_nondegenerate F ℝ) _ ha hn
  obtain ⟨hmb, -, hvb, -, htb⟩ := isEinsteinVacuum_weitzenboeck_and_not_satisfiesEinstein
    (PseudoInnerProductSpace.prodDiffSL_symm F ℝ)
    (PseudoInnerProductSpace.prodDiffSL_nondegenerate F ℝ) _ ha hn
  exact ⟨⟨hva, hma⟩, ⟨hvb, hmb, htb⟩, hΛ⟩

end Minkowski

end EinsteinCountermodelsTest
