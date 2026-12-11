/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.LocalIsometry
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.EinsteinLeviCivita

/-!
# General covariance of Einstein's equation

A map `f : M → N` pulls a field `T` of bilinear forms on `N` back to `f^* T`,
`(f^* T)_x (u, v) = T_{f x} (df u, df v)` (`PseudoRiemannian.mpullbackBilin`, the manifold form of
`PseudoRiemannian.pullbackBilin` along a map into a vector space, as Mathlib's
`VectorField.mpullback` is of `VectorField.pullback`). The pullback of the metric is the case
`T = g` (`pullbackForm_eq_mpullbackBilin`); it is nondegenerate where `df` is invertible, so the
pullback metric along a local diffeomorphism needs no further hypothesis
(`pullbackForm_nondegenerate`).

A local isometry is here a map `f`, of class `C³` near `x`, between manifolds of the same
dimension, whose differential preserves the metric near `x`. Its differential is then invertible,
and the Levi-Civita connections are `f`-related: if `df Y = Y' ∘ f` near `x`, then
`df (∇_v Y) = ∇'_{df v} Y'` (O'Neill, Proposition 3.59, local form; numbering as cited in the
repo, not corpus-verified), and `∇Y` is `f`-related to `∇'Y'` near `x`. Applied twice, with the
bracket of related fields (`VectorField.mfderiv_apply_mlieBracket_of_related_of_mdifferentiableAt`),
this relates the curvature commutators of related fields; the test fields are pullbacks
`mpullback f Z'` of fields of `N`, and the differentiated one must be `C²`, which is where `C³`
enters. Contracting with the invertible differential, Ricci, scalar curvature and the Einstein
tensor are natural: `Ric_M = f^* Ric_N`, `scal_M = scal_N ∘ f` and `G_M = f^* G_N`.

Hence Einstein's equation is generally covariant: `G + Λ g = κ f^* T` holds at `x` iff
`G + Λ g = κ T` holds at `f x`. Solutions pull back along every local isometry, and along a
surjective one (a diffeomorphism, or a covering map such as `ℝ → S¹`) the equation for `f^* T` is
equivalent to the equation for `T`. The statements are made for every Levi-Civita connection, and
for the metrics, Einstein's equation `PseudoRiemannian.SatisfiesEinstein` of their Levi-Civita
connections, as `PseudoRiemannian.satisfiesEinstein_mpullbackBilin` and
`satisfiesEinstein_mpullbackBilin_iff`. No Gauss equation is used, so no smoothness: the binders are
those of the Einstein tensor, met by a `C²` metric on a `C³` manifold.

**Hypotheses.** Both connections Levi-Civita: FORCED (take `f = id` on a curved metric: a flat
connection that is not Levi-Civita solves the vacuum equation,
`isEinsteinVacuum_zero_of_curvatureTensor_eq_zero`, and the Levi-Civita connection does not). The
metric is preserved: FORCED (the shear `(x, t) ↦ (x, t + ⟪x, x⟫)` of Minkowski space,
`tests/Covariance.lean`). Equal dimension: FORCED, compiled (the round `S³ ⊂ ℝ⁴`, an isometric
immersion of a curved hypersurface into flat space, `tests/Covariance.lean`); in the equivalence
it follows from surjectivity by Sard's theorem when `M` is second countable (argued), and fails
without it, compiled: `ℝ` with the discrete topology is a `0`-dimensional analytic manifold, and
the identity onto `ℝ` is an analytic surjective isometry
(`CovarianceTest.not_forall_satisfiesEinstein_mpullbackBilin_iff`). Surjectivity in the
equivalence: FORCED, compiled (the inclusion of `V \ {0}` into a pseudo-Euclidean space, with a
source discontinuous at the origin, `tests/Covariance.lean`). The map is `C³`: ROUTE. It is
needed only at corner points, where the transformation law of the Christoffel symbols needs its
`fderivWithin` form, or with a `C¹` metric: at interior points of `C²` metrics on `C³` manifolds a
`C²` map suffices (`contMDiffAt_three_of_isometry` and the `_of_two` forms,
`PseudoRiemannian/IsometryRegularity.lean`). `IsManifold 2`, `ContMDiffVectorBundle 2`,
`T2Space`, a `C¹` metric and `C¹` connections: ROUTE (the signatures of `curvatureTensor` and
`mfderiv_apply_eq_of_related`).

**Owed.** Surjectivity in the equivalence for continuous `T`: `DenseRange f` should suffice, since
both sides are closed conditions; the falsifier's source is discontinuous. `pullbackForm` is
`mpullbackBilin … innerSL` by `rfl` (`pullbackForm_eq_mpullbackBilin`); one of the two is to go.

## Main definitions

* `PseudoRiemannian.mpullbackBilin I J f T`: the pullback `f^* T` of a field of bilinear forms.

## Main statements

* `PseudoRiemannian.pullbackForm_nondegenerate`: the pullback metric along a map with invertible
  differential is nondegenerate.
* `CovariantDerivative.IsLeviCivitaConnection.mfderiv_apply_eq_apply_mfderiv`,
  `eventually_mfderiv_apply_eq_apply_mfderiv`: **Levi-Civita connections of related fields are
  related**, `df (∇_v Y) = ∇'_{df v} Y'`, at `x` and near `x`.
* `CovariantDerivative.IsLeviCivitaConnection.mfderiv_curvature_of_related`,
  `mfderiv_curvatureTensor_of_isometry`: **curvature is natural**,
  `df (R(u, v) w) = R'(df u, df v)(df w)`.
* `CovariantDerivative.IsLeviCivitaConnection.ricci_eq_mpullbackBilin_of_isometry`,
  `scalarCurvature_eq_of_isometry`, `einsteinTensor_eq_mpullbackBilin_of_isometry`:
  `Ric_M = f^* Ric_N`, `scal_M = scal_N ∘ f`, `G_M = f^* G_N`.
* `CovariantDerivative.IsLeviCivitaConnection.einsteinTensor_add_smul_eq_iff_of_isometry`:
  **Einstein's equation holds at `x` for `f^* T` iff it holds at `f x` for `T`**.
* `CovariantDerivative.IsLeviCivitaConnection.satisfiesEinstein_mpullbackBilin`,
  `satisfiesEinstein_mpullbackBilin_iff`, and `PseudoRiemannian.satisfiesEinstein_mpullbackBilin`,
  `satisfiesEinstein_mpullbackBilin_iff` for the metrics (`PseudoRiemannian.SatisfiesEinstein`):
  **general covariance**.

## References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), chapters 3 and 12.
-/

public section

open Bundle FiberBundle Filter Module VectorField
open scoped Manifold ContDiff Topology

/-! ### Pullbacks of bilinear forms -/

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H')
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

@[expose] public section

/-- **The pullback of a field of bilinear forms** along `f`,
`(f^* T)_x (u, v) = T_{f x} (df u, df v)`. -/
noncomputable def mpullbackBilin (f : M → N)
    (T : Π y : N, TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  ContinuousLinearMap.precomp ℝ (mfderiv I J f x) ∘L (T (f x) ∘L mfderiv I J f x)

end

@[simp]
theorem mpullbackBilin_apply (f : M → N)
    (T : Π y : N, TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ) (x : M)
    (u v : TangentSpace I x) :
    mpullbackBilin I J f T x u v = T (f x) (mfderiv I J f x u) (mfderiv I J f x v) :=
  rfl

/-- The pullback of the zero field is zero. -/
@[simp]
theorem mpullbackBilin_zero (f : M → N) : mpullbackBilin I J f 0 = 0 := by
  funext x
  ext u v
  rfl

variable [∀ y : N, PseudoInnerProductSpace ℝ (TangentSpace J y)]

/-- The pullback form of the metric is the pullback of the metric. -/
theorem pullbackForm_eq_mpullbackBilin (f : M → N) :
    pullbackForm I J f = mpullbackBilin I J f fun _ ↦ PseudoInnerProductSpace.innerSL :=
  rfl

variable {I J} in
/-- **The pullback metric along a map with invertible differential is nondegenerate**, so
`Bundle.ContMDiffPseudoRiemannianMetric.pullback` along a local diffeomorphism needs no
nondegeneracy hypothesis. -/
theorem pullbackForm_nondegenerate {f : M → N} {x : M} (h : (mfderiv I J f x).IsInvertible)
    (v : TangentSpace I x) (hv : ∀ w, pullbackForm I J f x v w = 0) : v = 0 := by
  refine h.injective ((PseudoInnerProductSpace.eq_zero_of_inner_eq_zero (𝕜 := ℝ)
    fun w' ↦ ?_).trans (map_zero _).symm)
  obtain ⟨w, rfl⟩ := h.surjective w'
  rw [← pullbackForm_apply]
  exact hv w

end PseudoRiemannian

/-! ### Naturality of the Levi-Civita connection and of its curvature -/

namespace CovariantDerivative.IsLeviCivitaConnection

open PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
  [instM : ∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [instN : ∀ y : N, PseudoInnerProductSpace ℝ (TangentSpace J y)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  [IsContMDiffPseudoRiemannianBundle J 1 E' (TangentSpace J : N → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  {covN : CovariantDerivative J E' (TangentSpace J : N → Type _)}
  {f : M → N} {x : M}

/-- **Levi-Civita connections of related fields are related** (O'Neill, Proposition 3.59, local
form): for a `C²` map `f` whose differential preserves the metric near `x`, between manifolds of
the same dimension, and a field `Y` that is `f`-related to `Y'` near `x`,
`df (∇_v Y) = ∇'_{df v} Y'` for every `v`. The direction is the value of the pullback
`mpullback f X'` of a field extending `df v` (`mfderiv_apply_eq_of_related`). -/
theorem mfderiv_apply_eq_apply_mfderiv (hcov : cov.IsLeviCivitaConnection)
    (hcovN : covN.IsLeviCivitaConnection) (hf : ContMDiffAt I J 2 f x)
    (hdim : finrank ℝ E = finrank ℝ E')
    (hiso : ∀ᶠ y in 𝓝 x, ∀ u w : TangentSpace I y,
      inner ℝ (mfderiv I J f y u) (mfderiv I J f y w) = inner ℝ u w)
    {Y : Π y : M, TangentSpace I y} {Y' : Π z : N, TangentSpace J z}
    (hY : MDiffAt (T% Y) x) (hY' : MDiffAt (T% Y') (f x))
    (hYY' : ∀ᶠ y in 𝓝 x, mfderiv I J f y (Y y) = Y' (f y)) (v : TangentSpace I x) :
    mfderiv I J f x (cov Y x v) = covN Y' (f x) (mfderiv I J f x v) := by
  have hinv := eventually_isInvertible_mfderiv hdim hiso
  set X' : Π z : N, TangentSpace J z :=
    extend E' (mfderiv I J f x v : TangentSpace J (f x)) with hX'def
  have hX' : MDiffAt (T% X') (f x) := mdifferentiableAt_extend J E' _
  have hXX' : ∀ᶠ y in 𝓝 x, mfderiv I J f y (mpullback I J f X' y) = X' (f y) :=
    hinv.mono fun y hy ↦ by rw [mpullback_apply, hy.self_apply_inverse]
  have h := mfderiv_apply_eq_of_related hcov hcovN hf le_rfl hiso hinv
    (hX'.mpullback_vectorField hf hinv.self_of_nhds le_rfl) hY hX' hY' hXX' hYY'
  rwa [mpullback_apply, hX'def, extend_apply_self, hinv.self_of_nhds.inverse_apply_self] at h

/-- **The covariant derivatives of related fields are related near `x`**: if `f` is `C²` and
isometric near `x` and `Y`, `Y'` are related and differentiable near `x` and `f x`, then
`df (∇_v Y) = ∇'_{df v} Y'` at every point near `x`. -/
theorem eventually_mfderiv_apply_eq_apply_mfderiv (hcov : cov.IsLeviCivitaConnection)
    (hcovN : covN.IsLeviCivitaConnection) (hf : ContMDiffAt I J 2 f x)
    (hdim : finrank ℝ E = finrank ℝ E')
    (hiso : ∀ᶠ y in 𝓝 x, ∀ u w : TangentSpace I y,
      inner ℝ (mfderiv I J f y u) (mfderiv I J f y w) = inner ℝ u w)
    {Y : Π y : M, TangentSpace I y} {Y' : Π z : N, TangentSpace J z}
    (hY : ∀ᶠ y in 𝓝 x, MDiffAt (T% Y) y) (hY' : ∀ᶠ z in 𝓝 (f x), MDiffAt (T% Y') z)
    (hYY' : ∀ᶠ y in 𝓝 x, mfderiv I J f y (Y y) = Y' (f y)) :
    ∀ᶠ y in 𝓝 x, ∀ v : TangentSpace I y,
      mfderiv I J f y (cov Y y v) = covN Y' (f y) (mfderiv I J f y v) := by
  filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by norm_num : (2 : ℕ∞ω) ≠ ∞)).mp hf,
    hiso.eventually_nhds, hY, hf.continuousAt.tendsto.eventually hY',
    hYY'.eventually_nhds] with y h1 h2 h3 h4 h5 v
  exact mfderiv_apply_eq_apply_mfderiv hcov hcovN h1 hdim h2 h3 h4 h5 v

section Curvature

variable [T2Space M] [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [T2Space N] [ContMDiffVectorBundle 2 E' (TangentSpace J : N → Type _) J]
  [ContMDiffCovariantDerivative cov 1] [ContMDiffCovariantDerivative covN 1]

/-- **The curvature commutators of related fields are related**: for a `C²` map `f` whose
differential preserves the metric near `x`, between manifolds of the same dimension, and fields
`X`, `Y`, `Z` related near `x` to `X'`, `Y'`, `Z'`, `df (R(X, Y) Z) = R'(X', Y') Z'` at `x`. The
fields `∇_Y Z` and `∇'_{Y'} Z'` are related near `x`
(`eventually_mfderiv_apply_eq_apply_mfderiv`), and so are the brackets. -/
theorem mfderiv_curvature_of_related (hcov : cov.IsLeviCivitaConnection)
    (hcovN : covN.IsLeviCivitaConnection) (hf : ContMDiffAt I J 2 f x)
    (hdim : finrank ℝ E = finrank ℝ E')
    (hiso : ∀ᶠ y in 𝓝 x, ∀ u w : TangentSpace I y,
      inner ℝ (mfderiv I J f y u) (mfderiv I J f y w) = inner ℝ u w)
    {X Y Z : Π y : M, TangentSpace I y} {X' Y' Z' : Π z : N, TangentSpace J z}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hZ : CMDiffAt 2 (T% Z) x)
    (hX' : MDiffAt (T% X') (f x)) (hY' : MDiffAt (T% Y') (f x))
    (hZ' : CMDiffAt 2 (T% Z') (f x))
    (hXX' : ∀ᶠ y in 𝓝 x, mfderiv I J f y (X y) = X' (f y))
    (hYY' : ∀ᶠ y in 𝓝 x, mfderiv I J f y (Y y) = Y' (f y))
    (hZZ' : ∀ᶠ y in 𝓝 x, mfderiv I J f y (Z y) = Z' (f y)) :
    mfderiv I J f x (cov.curvature X Y Z x) = covN.curvature X' Y' Z' (f x) := by
  have h2 : (2 : ℕ∞ω) ≠ ∞ := by norm_num
  have hrel := eventually_mfderiv_apply_eq_apply_mfderiv hcov hcovN hf hdim hiso
    (((contMDiffAt_iff_contMDiffAt_nhds h2).mp hZ).mono fun _ hy ↦
      hy.mdifferentiableAt two_ne_zero)
    (((contMDiffAt_iff_contMDiffAt_nhds h2).mp hZ').mono fun _ hy ↦
      hy.mdifferentiableAt two_ne_zero) hZZ'
  have hW {A : Π y : M, TangentSpace I y} {A' : Π z : N, TangentSpace J z}
      (hA : MDiffAt (T% A) x) (hA' : MDiffAt (T% A') (f x))
      (hAA' : ∀ᶠ y in 𝓝 x, mfderiv I J f y (A y) = A' (f y)) (v : TangentSpace I x) :
      mfderiv I J f x (cov (fun y ↦ cov Z y (A y)) x v) =
        covN (fun z ↦ covN Z' z (A' z)) (f x) (mfderiv I J f x v) :=
    mfderiv_apply_eq_apply_mfderiv hcov hcovN hf hdim hiso (cov.mdifferentiableAt_apply hZ hA)
      (covN.mdifferentiableAt_apply hZ' hA')
      (by filter_upwards [hrel, hAA'] with y h1 h2 using by rw [h1, h2]) v
  rw [curvature_apply, curvature_apply, map_sub, map_sub, hW hY hY' hYY', hW hX hX' hXX',
    mfderiv_apply_eq_apply_mfderiv hcov hcovN hf hdim hiso (hZ.mdifferentiableAt two_ne_zero)
      (hZ'.mdifferentiableAt two_ne_zero) hZZ',
    mfderiv_apply_mlieBracket_of_related_of_mdifferentiableAt hf (by simp) hX hY hX'
      hY' hXX' hYY', hXX'.self_of_nhds, hYY'.self_of_nhds]

/-- **Curvature is natural under local isometries**: for a `C³` map `f` whose differential
preserves the metric near `x`, between manifolds of the same dimension,
`df (R(u, v) w) = R'(df u, df v)(df w)`. The vectors are the values at `x` of the pullbacks of
fields extending `df u`, `df v`, `df w`; the third pullback is `C²` because `f` is `C³`. -/
theorem mfderiv_curvatureTensor_of_isometry (hcov : cov.IsLeviCivitaConnection)
    (hcovN : covN.IsLeviCivitaConnection) (hf : ContMDiffAt I J 3 f x)
    (hdim : finrank ℝ E = finrank ℝ E')
    (hiso : ∀ᶠ y in 𝓝 x, ∀ u w : TangentSpace I y,
      inner ℝ (mfderiv I J f y u) (mfderiv I J f y w) = inner ℝ u w)
    (u v w : TangentSpace I x) :
    mfderiv I J f x (cov.curvatureTensor x u v w) =
      covN.curvatureTensor (f x) (mfderiv I J f x u) (mfderiv I J f x v)
        (mfderiv I J f x w) := by
  have hf2 : ContMDiffAt I J 2 f x := hf.of_le (by norm_num)
  have hinv := eventually_isInvertible_mfderiv hdim hiso
  have hrel (a : TangentSpace I x) : ∀ᶠ y in 𝓝 x,
      mfderiv I J f y (mpullback I J f (extend E' (mfderiv I J f x a : TangentSpace J (f x))) y) =
        extend E' (mfderiv I J f x a : TangentSpace J (f x)) (f y) :=
    hinv.mono fun y hy ↦ by rw [mpullback_apply, hy.self_apply_inverse]
  have hval (a : TangentSpace I x) :
      mpullback I J f (extend E' (mfderiv I J f x a : TangentSpace J (f x))) x = a := by
    rw [mpullback_apply, extend_apply_self, hinv.self_of_nhds.inverse_apply_self]
  have hd (a : TangentSpace I x) :
      MDiffAt (T% (mpullback I J f (extend E' (mfderiv I J f x a : TangentSpace J (f x))))) x :=
    (mdifferentiableAt_extend J E' _).mpullback_vectorField hf2 hinv.self_of_nhds le_rfl
  have hc : CMDiffAt 2
      (T% (mpullback I J f (extend E' (mfderiv I J f x w : TangentSpace J (f x))))) x :=
    (contMDiffAt_extend J E' _).mpullback_vectorField_preimage hf hinv.self_of_nhds (by norm_num)
  have h := mfderiv_curvature_of_related hcov hcovN hf2 hdim hiso (hd u) (hd v) hc
    (mdifferentiableAt_extend J E' _) (mdifferentiableAt_extend J E' _)
    (contMDiffAt_extend J E' _) (hrel u) (hrel v) (hrel w)
  rwa [← cov.curvatureTensor_apply (hd u) (hd v) hc,
    ← covN.curvatureTensor_apply (mdifferentiableAt_extend J E' _)
      (mdifferentiableAt_extend J E' _) (contMDiffAt_extend J E' _),
    hval, hval, hval, extend_apply_self, extend_apply_self, extend_apply_self] at h

/-- **Ricci curvature is natural under local isometries**, `Ric_M = f^* Ric_N`: the traces of
`w ↦ R(w, u) v` and of its conjugate `w' ↦ R'(w', df u)(df v)` by the invertible `df` agree. -/
theorem ricci_eq_mpullbackBilin_of_isometry (hcov : cov.IsLeviCivitaConnection)
    (hcovN : covN.IsLeviCivitaConnection) (hf : ContMDiffAt I J 3 f x)
    (hdim : finrank ℝ E = finrank ℝ E')
    (hiso : ∀ᶠ y in 𝓝 x, ∀ u w : TangentSpace I y,
      inner ℝ (mfderiv I J f y u) (mfderiv I J f y w) = inner ℝ u w) :
    cov.ricci x = mpullbackBilin I J f covN.ricci x := by
  obtain ⟨e, he⟩ := (eventually_isInvertible_mfderiv hdim hiso).self_of_nhds
  have hR := hcov.mfderiv_curvatureTensor_of_isometry hcovN hf hdim hiso
  rw [← he] at hR
  ext u v
  rw [mpullbackBilin_apply, ← he, ricci_apply, ricci_apply,
    ← LinearMap.trace_conj' _ e.symm.toLinearEquiv]
  congr 1
  ext w
  apply e.injective
  simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.conj_apply_apply,
    ContinuousLinearEquiv.toLinearEquiv_symm, LinearEquiv.symm_symm,
    ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearEquiv.coe_symm_toLinearEquiv,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.coe_coe] at hR ⊢
  exact hR w u v

/-- **Scalar curvature is natural under local isometries**, `scal_M = scal_N ∘ f`: metric traces
of forms related by an isometry agree (`PseudoInnerProductSpace.metricTrace_eq_of_isometry`). -/
theorem scalarCurvature_eq_of_isometry (hcov : cov.IsLeviCivitaConnection)
    (hcovN : covN.IsLeviCivitaConnection) (hf : ContMDiffAt I J 3 f x)
    (hdim : finrank ℝ E = finrank ℝ E')
    (hiso : ∀ᶠ y in 𝓝 x, ∀ u w : TangentSpace I y,
      inner ℝ (mfderiv I J f y u) (mfderiv I J f y w) = inner ℝ u w) :
    cov.scalarCurvature x = covN.scalarCurvature (f x) :=
  PseudoInnerProductSpace.metricTrace_eq_of_isometry (mfderiv I J f x).toLinearMap
    hiso.self_of_nhds (eventually_isInvertible_mfderiv hdim hiso).self_of_nhds.surjective
    fun u v ↦ by rw [hcov.ricci_eq_mpullbackBilin_of_isometry hcovN hf hdim hiso]; rfl

/-- **The Einstein tensor is natural under local isometries**, `G_M = f^* G_N`. -/
theorem einsteinTensor_eq_mpullbackBilin_of_isometry (hcov : cov.IsLeviCivitaConnection)
    (hcovN : covN.IsLeviCivitaConnection) (hf : ContMDiffAt I J 3 f x)
    (hdim : finrank ℝ E = finrank ℝ E')
    (hiso : ∀ᶠ y in 𝓝 x, ∀ u w : TangentSpace I y,
      inner ℝ (mfderiv I J f y u) (mfderiv I J f y w) = inner ℝ u w) :
    cov.einsteinTensor x = mpullbackBilin I J f covN.einsteinTensor x := by
  ext u v
  rw [mpullbackBilin_apply, einsteinTensor_apply, einsteinTensor_apply,
    hcov.ricci_eq_mpullbackBilin_of_isometry hcovN hf hdim hiso, mpullbackBilin_apply,
    hcov.scalarCurvature_eq_of_isometry hcovN hf hdim hiso, hiso.self_of_nhds]

/-! ### Einstein's equation -/

/-- **Einstein's equation is covariant at a point**: for a `C³` map `f` whose differential
preserves the metric near `x`, between manifolds of the same dimension,
`G + Λ g = κ f^* T` holds at `x` iff `G + Λ g = κ T` holds at `f x`, for every field `T`. The
pullback by the invertible `df` is injective on bilinear forms. -/
theorem einsteinTensor_add_smul_eq_iff_of_isometry (hcov : cov.IsLeviCivitaConnection)
    (hcovN : covN.IsLeviCivitaConnection) (hf : ContMDiffAt I J 3 f x)
    (hdim : finrank ℝ E = finrank ℝ E')
    (hiso : ∀ᶠ y in 𝓝 x, ∀ u w : TangentSpace I y,
      inner ℝ (mfderiv I J f y u) (mfderiv I J f y w) = inner ℝ u w) {Λ κ : ℝ}
    {T : Π y : N, TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ} :
    cov.einsteinTensor x + (Λ • PseudoInnerProductSpace.innerSL :
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) = κ • mpullbackBilin I J f T x ↔
      covN.einsteinTensor (f x) + (Λ • PseudoInnerProductSpace.innerSL :
        TangentSpace J (f x) →L[ℝ] TangentSpace J (f x) →L[ℝ] ℝ) = κ • T (f x) := by
  have hs := (eventually_isInvertible_mfderiv hdim hiso).self_of_nhds.surjective
  rw [hcov.einsteinTensor_eq_mpullbackBilin_of_isometry hcovN hf hdim hiso]
  constructor
  · intro h
    ext a b
    obtain ⟨u, rfl⟩ := hs a
    obtain ⟨v, rfl⟩ := hs b
    have h' := congr($h u v)
    simp only [add_apply, smul_apply, smul_eq_mul, mpullbackBilin_apply] at h' ⊢
    rw [PseudoInnerProductSpace.innerSL_apply] at h' ⊢
    rwa [hiso.self_of_nhds]
  · intro h
    ext u v
    have h' := congr($h (mfderiv I J f x u) (mfderiv I J f x v))
    simp only [add_apply, smul_apply, smul_eq_mul, mpullbackBilin_apply] at h' ⊢
    rw [PseudoInnerProductSpace.innerSL_apply] at h' ⊢
    rwa [hiso.self_of_nhds] at h'

/-- **Solutions of Einstein's equation pull back along local isometries**: for a `C³` map whose
differential preserves the metric, between manifolds of the same dimension, a solution
`G + Λ g = κ T` on `N` gives the solution `G + Λ g = κ f^* T` on `M`. -/
theorem satisfiesEinstein_mpullbackBilin (hcov : cov.IsLeviCivitaConnection)
    (hcovN : covN.IsLeviCivitaConnection) (hf : ContMDiff I J 3 f)
    (hdim : finrank ℝ E = finrank ℝ E')
    (hiso : ∀ (x : M) (u w : TangentSpace I x),
      inner ℝ (mfderiv I J f x u) (mfderiv I J f x w) = inner ℝ u w) {Λ κ : ℝ}
    {T : Π y : N, TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ}
    (h : covN.SatisfiesEinstein Λ κ T) : cov.SatisfiesEinstein Λ κ (mpullbackBilin I J f T) :=
  fun x ↦ (hcov.einsteinTensor_add_smul_eq_iff_of_isometry hcovN (hf x) hdim
    (.of_forall hiso)).2 (h (f x))

/-- **General covariance of Einstein's equation**: along a surjective local isometry of class
`C³` (a diffeomorphism, or a covering map), `G + Λ g = κ f^* T` holds on `M` iff
`G + Λ g = κ T` holds on `N`. -/
theorem satisfiesEinstein_mpullbackBilin_iff (hcov : cov.IsLeviCivitaConnection)
    (hcovN : covN.IsLeviCivitaConnection) (hf : ContMDiff I J 3 f)
    (hdim : finrank ℝ E = finrank ℝ E')
    (hiso : ∀ (x : M) (u w : TangentSpace I x),
      inner ℝ (mfderiv I J f x u) (mfderiv I J f x w) = inner ℝ u w)
    (hsurj : Function.Surjective f) {Λ κ : ℝ}
    {T : Π y : N, TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ} :
    cov.SatisfiesEinstein Λ κ (mpullbackBilin I J f T) ↔ covN.SatisfiesEinstein Λ κ T := by
  refine ⟨fun h y ↦ ?_, hcov.satisfiesEinstein_mpullbackBilin hcovN hf hdim hiso⟩
  obtain ⟨x, rfl⟩ := hsurj y
  exact (hcov.einsteinTensor_add_smul_eq_iff_of_isometry hcovN (hf x) hdim
    (.of_forall hiso)).1 (h x)

end Curvature

end CovariantDerivative.IsLeviCivitaConnection

/-! ### Einstein's equation of the metric -/

namespace PseudoRiemannian

open CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [instM : ∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  [ContMDiffCovariantDerivative (leviCivitaConnection I M) 1]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [T2Space N] [IsManifold J 2 N]
  [ContMDiffVectorBundle 2 E' (TangentSpace J : N → Type _) J]
  [instN : ∀ y : N, PseudoInnerProductSpace ℝ (TangentSpace J y)]
  [IsContMDiffPseudoRiemannianBundle J 1 E' (TangentSpace J : N → Type _)]
  [ContMDiffCovariantDerivative (leviCivitaConnection J N) 1]
  {f : M → N}

/-- **Solutions of Einstein's equation pull back along local isometries**, for the metrics
(`PseudoRiemannian.SatisfiesEinstein`): `G + Λ g = κ T` on `N` gives `G + Λ g = κ f^* T` on `M`
(`IsLeviCivitaConnection.satisfiesEinstein_mpullbackBilin`). -/
theorem satisfiesEinstein_mpullbackBilin (hf : ContMDiff I J 3 f)
    (hdim : finrank ℝ E = finrank ℝ E')
    (hiso : ∀ (x : M) (u w : TangentSpace I x),
      inner ℝ (mfderiv I J f x u) (mfderiv I J f x w) = inner ℝ u w) {Λ κ : ℝ}
    {T : Π y : N, TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ}
    (h : PseudoRiemannian.SatisfiesEinstein J N Λ κ T) :
    PseudoRiemannian.SatisfiesEinstein I M Λ κ (mpullbackBilin I J f T) :=
  (isLeviCivitaConnection_leviCivitaConnection I).satisfiesEinstein_mpullbackBilin
    (isLeviCivitaConnection_leviCivitaConnection J) hf hdim hiso h

/-- **General covariance of Einstein's equation**, for the metrics
(`PseudoRiemannian.SatisfiesEinstein`): along a surjective local isometry of class `C³`,
`G + Λ g = κ f^* T` holds on `M` iff `G + Λ g = κ T` holds on `N`
(`IsLeviCivitaConnection.satisfiesEinstein_mpullbackBilin_iff`). -/
theorem satisfiesEinstein_mpullbackBilin_iff (hf : ContMDiff I J 3 f)
    (hdim : finrank ℝ E = finrank ℝ E')
    (hiso : ∀ (x : M) (u w : TangentSpace I x),
      inner ℝ (mfderiv I J f x u) (mfderiv I J f x w) = inner ℝ u w)
    (hsurj : Function.Surjective f) {Λ κ : ℝ}
    {T : Π y : N, TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ} :
    PseudoRiemannian.SatisfiesEinstein I M Λ κ (mpullbackBilin I J f T) ↔
      PseudoRiemannian.SatisfiesEinstein J N Λ κ T :=
  (isLeviCivitaConnection_leviCivitaConnection I).satisfiesEinstein_mpullbackBilin_iff
    (isLeviCivitaConnection_leviCivitaConnection J) hf hdim hiso hsurj

end PseudoRiemannian
