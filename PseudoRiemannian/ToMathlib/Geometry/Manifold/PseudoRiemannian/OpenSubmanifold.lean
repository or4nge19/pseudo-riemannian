/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.LocalIsometry
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Open submanifolds of a pseudo-Riemannian manifold

An open subset `U : Opens M` of a manifold is a manifold through Mathlib's
`TopologicalSpace.Opens.instChartedSpace`, whose charts restrict those of `M`, and the inclusion
has the identity as differential (noether's `mfderiv_subtype_val`). The fibres of `TU` are those
of `TM`, so the metric of `M` restricts with no new carrier: on `TangentSpace I x`, `x : U`, the
pairing is that of `TangentSpace I (x : M)`, and `⟪u, v⟫_U = ⟪u, v⟫_M` holds by `rfl`. Its
regularity is that of `M`, read through the pullback form of the inclusion
(`PseudoRiemannian.contMDiff_pullbackForm`).

The inclusion is then an isometric immersion of the same dimension
(`TopologicalSpace.Opens.isIsometricImmersion_subtypeVal`), so every Levi-Civita object of `U` is
that of `M`: the connection by its naturality under local isometries
(`IsLeviCivitaConnection.mfderiv_apply_eq_of_related`), the curvature by the Gauss equation with
vanishing shape tensor (`IsIsometricImmersion.inner_curvatureTensor`,
`shapeTensor_eq_zero_of_finrank_eq`), and the Hessian and Laplacian by
`IsIsometricImmersion.hessian_comp_of_finrank_eq` and `laplacian_comp_of_finrank_eq`. These are
theorems about the existing objects of `U` (any Levi-Civita connection of the restricted metric,
for instance `leviCivitaConnection I U`); no restricted connection is defined.

The instances are scoped (`open scoped TopologicalSpace.Opens`): an open subset of a vector space
with its own metric (`PseudoRiemannian/OpenSubset.lean`, the null chart of `dS₂`) keeps its
instance.

**Hypotheses.** `IsManifold I ∞ M`, `T2Space M`, `FiniteDimensional ℝ E`: ROUTE (the Gauss
equation and the Levi-Civita API are stated for smooth finite-dimensional manifolds; the metric
instance needs only `C^(n+1)`, `isContMDiffPseudoRiemannianBundle`). Both connections Levi-Civita:
FORCED (a non-metric connection of `U` need not agree with that of `M`). `φ` of class `C²` at the
point: ROUTE (the classical Hessian; off `C²` both sides are junk values of `hessian`).

## Main definitions

* `TopologicalSpace.Opens.instPseudoInnerProductSpaceTangentSpace` (scoped): the restricted
  metric.
* `TopologicalSpace.Opens.instIsContMDiffPseudoRiemannianBundle` (scoped): it is `C^n` where the
  metric of `M` is, `n ≤ ∞` (`isContMDiffPseudoRiemannianBundle` at every `n`, for a `C^(n+1)`
  atlas).

## Main statements

* `TopologicalSpace.Opens.inner_tangentSpace`, `isIsometricImmersion_subtypeVal`,
  `mpullback_subtypeVal`, `mdifferentiableAt_restrict`: the metric, the inclusion, and restricted
  fields.
* `CovariantDerivative.IsLeviCivitaConnection.apply_restrict`: **the Levi-Civita connection
  restricts**, `∇^U_v (Y|_U) = ∇_v Y`.
* `CovariantDerivative.IsLeviCivitaConnection.curvatureTensor_restrict`, `ricci_restrict`,
  `scalarCurvature_restrict`: **naturality of curvature**.
* `CovariantDerivative.IsLeviCivitaConnection.hessian_restrict`, `laplacian_restrict`:
  **naturality of the Hessian and Laplacian**, `Hess_U (φ|_U) = Hess_M φ` on `U`.

## References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), chapters 3 and 4 (open submanifolds, 3.59 and 4.5).
-/

public section

open Bundle Filter Set PseudoInnerProductSpace Module CovariantDerivative PseudoRiemannian
open scoped Manifold ContDiff Topology

namespace TopologicalSpace.Opens

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] (U : Opens M)
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]

/-! ### The restricted metric -/

/-- **The metric of an open submanifold**: the fibre of `TU` at `x` is the fibre of `TM` at `x`,
with its pairing. -/
noncomputable scoped instance instPseudoInnerProductSpaceTangentSpace (x : U) :
    PseudoInnerProductSpace ℝ (TangentSpace I x) :=
  inferInstanceAs (PseudoInnerProductSpace ℝ (TangentSpace I (x : M)))

/-- The restricted metric is the metric of `M`. -/
theorem inner_tangentSpace (x : U) (u v : TangentSpace I x) :
    inner ℝ u v = inner ℝ (show TangentSpace I (x : M) from u) v :=
  rfl

variable [FiniteDimensional ℝ E]

/-- **The restricted metric is `C^n`** where the metric of `M` is, for a `C^(n+1)` atlas: it is
the pullback form of the inclusion, whose differential is the identity. -/
theorem isContMDiffPseudoRiemannianBundle {n : ℕ∞ω} [IsManifold I 1 M] [IsManifold I (n + 1) M]
    [IsContMDiffPseudoRiemannianBundle I n E (TangentSpace I : M → Type _)] :
    IsContMDiffPseudoRiemannianBundle I n E (TangentSpace I : U → Type _) :=
  ⟨pullbackForm I I (Subtype.val : U → M), contMDiff_pullbackForm contMDiff_subtype_val,
    fun x v w ↦ by rw [pullbackForm_apply, mfderiv_subtype_val]; rfl⟩

/-- The restricted metric of a smooth manifold is `C^n` where the metric of `M` is. -/
scoped instance instIsContMDiffPseudoRiemannianBundle {n : ℕ∞ω} [IsManifold I ∞ M]
    [hn : ENat.LEInfty n] [IsContMDiffPseudoRiemannianBundle I n E (TangentSpace I : M → Type _)] :
    IsContMDiffPseudoRiemannianBundle I n E (TangentSpace I : U → Type _) := by
  have h1 : n + 1 ≤ ∞ := by
    obtain ⟨m, rfl⟩ : ∃ m : ℕ∞, n = m := by
      cases n with
      | top => exact absurd hn.out (by decide)
      | coe m => exact ⟨m, rfl⟩
    rw [show (1 : ℕ∞ω) = ((1 : ℕ∞) : ℕ∞ω) from rfl, ← WithTop.coe_add]
    exact WithTop.coe_le_coe.mpr le_top
  have : IsManifold I (n + 1) M := IsManifold.of_le h1
  exact U.isContMDiffPseudoRiemannianBundle

/-! ### The inclusion -/

omit [FiniteDimensional ℝ E] in
/-- **The inclusion of an open submanifold is an isometric immersion**, of the same dimension. -/
theorem isIsometricImmersion_subtypeVal :
    IsIsometricImmersion (⟨Subtype.val, contMDiff_subtype_val⟩ : C^1⟮I, U; I, M⟯) :=
  ⟨contMDiff_subtype_val, fun x u v ↦ by
    change inner ℝ (mfderiv I I (Subtype.val : U → M) x u) (mfderiv I I (Subtype.val : U → M) x v) =
      _
    rw [mfderiv_subtype_val]
    rfl⟩

variable {U}

omit [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)] [FiniteDimensional ℝ E] in
/-- The differential of the inclusion is invertible. -/
theorem isInvertible_mfderiv_subtypeVal (x : U) :
    (mfderiv I I (Subtype.val : U → M) x).IsInvertible := by
  rw [mfderiv_subtype_val]
  exact ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩

omit [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)] [FiniteDimensional ℝ E] in
/-- **The restriction of a field to `U`** is its pullback along the inclusion,
`(Y|_U)(y) = Y y`. -/
theorem mpullback_subtypeVal_apply (Y : Π y : M, TangentSpace I y) (y : U) :
    VectorField.mpullback I I (Subtype.val : U → M) Y y = Y y := by
  have h1 : mfderiv I I (Subtype.val : U → M) y (Y y) = Y y := by
    rw [mfderiv_subtype_val]
    rfl
  have h2 := (isInvertible_mfderiv_subtypeVal (I := I) y).inverse_apply_self (Y y)
  rw [h1] at h2
  rw [VectorField.mpullback_apply]
  exact h2

omit [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)] in
/-- **A field differentiable at `x` restricts to a field differentiable at `x`.** -/
theorem mdifferentiableAt_mpullback_subtypeVal [IsManifold I 2 M] {Y : Π y : M, TangentSpace I y}
    {x : U} (hY : MDiffAt (T% Y) (x : M)) :
    MDiffAt (T% (VectorField.mpullback I I (Subtype.val : U → M) Y)) x :=
  hY.mpullback_vectorField (n := 2) (contMDiff_subtype_val x) (isInvertible_mfderiv_subtypeVal x)
    le_rfl

end TopologicalSpace.Opens

/-! ### Levi-Civita objects of an open submanifold -/

namespace CovariantDerivative.IsLeviCivitaConnection

open TopologicalSpace TopologicalSpace.Opens FiberBundle
open scoped TopologicalSpace.Opens

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {U : Opens M}
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  {covU : CovariantDerivative I E (TangentSpace I : U → Type _)}

omit [T2Space M] in
/-- **The Levi-Civita connection restricts to an open submanifold**: for Levi-Civita connections
`∇` of `M` and `∇^U` of `U` and a field `Y` differentiable at `x`, `∇^U_v (Y|_U) = ∇_v Y` at `x`,
with `Y|_U = mpullback Subtype.val Y` (`mpullback_subtypeVal_apply`). This is
`mfderiv_apply_eq_of_related` along the inclusion, whose differential is the identity. -/
theorem apply_restrict (hcovU : covU.IsLeviCivitaConnection) (hcov : cov.IsLeviCivitaConnection)
    {Y : Π y : M, TangentSpace I y} {x : U} (hY : MDiffAt (T% Y) (x : M))
    (v : TangentSpace I x) :
    covU (VectorField.mpullback I I (Subtype.val : U → M) Y) x v = cov Y x v := by
  set X' : Π y : M, TangentSpace I y := extend E (show TangentSpace I (x : M) from v) with hX'def
  have hX' : MDiffAt (T% X') (x : M) := mdifferentiableAt_extend I E _
  have hiso : ∀ᶠ y in 𝓝 x, ∀ u w : TangentSpace I y,
      inner ℝ (mfderiv I I (Subtype.val : U → M) y u) (mfderiv I I (Subtype.val : U → M) y w) =
        inner ℝ u w :=
    Eventually.of_forall (isIsometricImmersion_subtypeVal U).inner_mfderiv
  have hrel (Z : Π y : M, TangentSpace I y) : ∀ᶠ y in 𝓝 x,
      mfderiv I I (Subtype.val : U → M) y
        (VectorField.mpullback I I (Subtype.val : U → M) Z y) = Z y :=
    Eventually.of_forall fun y ↦ by
      rw [mpullback_subtypeVal_apply, mfderiv_subtype_val]
      rfl
  have h := mfderiv_apply_eq_of_related (f := (Subtype.val : U → M)) (n := 2) hcovU hcov
    (contMDiff_subtype_val x) le_rfl hiso (Eventually.of_forall isInvertible_mfderiv_subtypeVal)
    (mdifferentiableAt_mpullback_subtypeVal hX') (mdifferentiableAt_mpullback_subtypeVal hY) hX'
    hY (hrel X') (hrel Y)
  rw [mfderiv_subtype_val, mpullback_subtypeVal_apply, hX'def, extend_apply_self] at h
  exact h

variable [ContMDiffCovariantDerivative cov 1] [ContMDiffCovariantDerivative covU 1]

/-- **The curvature of an open submanifold is that of `M`**: the Gauss equation for the inclusion,
whose shape tensor vanishes in equal dimension. -/
theorem curvatureTensor_restrict (hcovU : covU.IsLeviCivitaConnection)
    (hcov : cov.IsLeviCivitaConnection) (x : U) (u v w : TangentSpace I x) :
    covU.curvatureTensor x u v w = cov.curvatureTensor x u v w := by
  have hι := isIsometricImmersion_subtypeVal (I := I) U
  have key (t : TangentSpace I x) : inner ℝ (covU.curvatureTensor x u v w) t =
      inner ℝ (cov.curvatureTensor (x : M) u v w) (show TangentSpace I (x : M) from t) := by
    have h := hι.inner_curvatureTensor hcov hcovU x u v w t
    rw [hι.shapeTensor_eq_zero_of_finrank_eq rfl cov x] at h
    simp only [ContMDiffMap.coeFn_mk, mfderiv_subtype_val, zero_apply,
      PseudoInnerProductSpace.inner_zero_left, add_zero, sub_zero] at h
    exact h
  refine (flatEquiv (TangentSpace I (x : M))).injective (ContinuousLinearMap.ext fun t ↦ ?_)
  exact (flatEquiv_apply (E := TangentSpace I x) _ _).trans
    ((key t).trans (flatEquiv_apply _ _).symm)

/-- **The Ricci tensor of an open submanifold is that of `M`.** -/
theorem ricci_restrict (hcovU : covU.IsLeviCivitaConnection) (hcov : cov.IsLeviCivitaConnection)
    (x : U) (u v : TangentSpace I x) : covU.ricci x u v = cov.ricci x u v := by
  rw [ricci_apply]
  refine Eq.trans ?_ (ricci_apply cov (x : M) u v).symm
  exact congrArg (LinearMap.trace ℝ (TangentSpace I x))
    (LinearMap.ext fun w ↦ curvatureTensor_restrict hcovU hcov x w u v)

/-- **The scalar curvature of an open submanifold is that of `M`.** -/
theorem scalarCurvature_restrict (hcovU : covU.IsLeviCivitaConnection)
    (hcov : cov.IsLeviCivitaConnection) (x : U) :
    covU.scalarCurvature x = cov.scalarCurvature x := by
  have h : covU.ricci x = (cov.ricci (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
    ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ricci_restrict hcovU hcov x u v
  exact congrArg (fun A : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦
    LinearMap.trace ℝ (TangentSpace I x)
      ((PseudoInnerProductSpace.sharpL (TangentSpace I x)) ∘L A).toLinearMap) h

omit [T2Space M] [ContMDiffCovariantDerivative cov 1] [ContMDiffCovariantDerivative covU 1] in
/-- **The Hessian of an open submanifold is that of `M`**: `Hess_U (φ|_U) = Hess_M φ` at points
of `U` where `φ` is `C²` (`IsIsometricImmersion.hessian_comp_of_finrank_eq`). -/
theorem hessian_restrict (hcovU : covU.IsLeviCivitaConnection) (hcov : cov.IsLeviCivitaConnection)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : M → F} {x : U}
    (hφ : ContMDiffAt I 𝓘(ℝ, F) 2 φ x) (a b : TangentSpace I x) :
    covU.hessian (trivial I U F) (φ ∘ Subtype.val) x a b =
      cov.hessian (trivial I M F) φ x a b := by
  have h := (isIsometricImmersion_subtypeVal (I := I) U).hessian_comp_of_finrank_eq rfl hcov hcovU
    hφ a b
  simp only [ContMDiffMap.coeFn_mk, mfderiv_subtype_val] at h
  exact h

omit [T2Space M] [ContMDiffCovariantDerivative cov 1] [ContMDiffCovariantDerivative covU 1] in
/-- **The Laplacian of an open submanifold is that of `M`**: `Δ_U (φ|_U) = Δ_M φ` at points of `U`
where `φ` is `C²`. -/
theorem laplacian_restrict (hcovU : covU.IsLeviCivitaConnection)
    (hcov : cov.IsLeviCivitaConnection) {φ : M → ℝ} {x : U} (hφ : ContMDiffAt I 𝓘(ℝ) 2 φ x) :
    covU.laplacian (φ ∘ Subtype.val) x = cov.laplacian φ x :=
  (isIsometricImmersion_subtypeVal (I := I) U).laplacian_comp_of_finrank_eq rfl hcov hcovU hφ

end CovariantDerivative.IsLeviCivitaConnection
