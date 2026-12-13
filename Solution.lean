/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.DifferentialForm.StokesHausdorff
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.DifferentialForm.VolumeForm
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Basic
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Einstein
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivitaSmooth

/-!
# Solution file for the pseudo-Riemannian library

`Challenge.lean` states the capstone theorems over verbatim copies of the library's definitions;
this file imports the library, restates each theorem verbatim and proves it by the library theorem:

* `levi_civita`: `CovariantDerivative.isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection`,
  `CovariantDerivative.IsPseudoLeviCivitaConnection.contMDiffCovariantDerivative` and
  `CovariantDerivative.IsPseudoLeviCivitaConnection.uniqueness`;
* `einstein_equation`: `CovariantDerivative.IsPseudoLeviCivitaConnection.einsteinTensor_eq`;
* `stokes`: `DifferentialForm.densityIntegral_extDeriv_eq_densityIntegral_pullback`;
* `orientable_iff_volume_form`: `Manifold.exists_isOrientationOn_univ_iff`;
* `index_locally_constant`: `PseudoRiemannian.isLocallyConstant_index`.
-/

-- BEGIN STATEMENTS
public section Statements

open Bundle CovariantDerivative Filter Function MeasureTheory Module Set
open scoped ContDiff Manifold Topology

/-- **The fundamental theorem of pseudo-Riemannian geometry** (O'Neill, Theorem 3.11). Let `M` be a
`C^{n+2}` manifold with corners, modelled on a finite-dimensional real space, with a `C^{n+1}`
pseudo-Riemannian metric of any signature, `n ∈ ℕ∞ω`. The connection
`pseudoLeviCivitaConnection I M` given by the Koszul formula is torsion-free and metric-compatible;
every torsion-free metric-compatible connection `∇` is `C^n`, and `∇_X Y` is its value at every
point where `Y` is differentiable (a Mathlib connection is unconstrained on fields that are not).
The `C²` manifold and the `C¹` metric are implied by the `C^{n+2}` manifold and the `C^{n+1}`
metric; the definitions need them to be stated. O'Neill takes a smooth metric of constant index on
a manifold without boundary, and does not state the regularity of the connection. -/
theorem levi_civita {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
    [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
    {n : ℕ∞ω} [IsManifold I (n + 2) M]
    [IsContMDiffPseudoRiemannianBundle I (n + 1) E (TangentSpace I : M → Type _)] :
    (pseudoLeviCivitaConnection I M).IsPseudoLeviCivitaConnection ∧
      ∀ cov : CovariantDerivative I E (TangentSpace I : M → Type _),
        cov.IsPseudoLeviCivitaConnection →
          ContMDiffCovariantDerivative cov n ∧
          ∀ (Y : Π x : M, TangentSpace I x) (x : M), MDiffAt (T% Y) x →
            cov Y x = pseudoLeviCivitaConnection I M Y x :=
  -- PROOF
  ⟨isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I, fun _ hcov ↦
    ⟨hcov.contMDiffCovariantDerivative, fun _ _ hY ↦ ContinuousLinearMap.ext
      (hcov.uniqueness I (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I) hY)⟩⟩
  -- END PROOF

/-- **Einstein's equation is an equation on the metric** (O'Neill, 12.1 and 12.3).
`PseudoRiemannian.SatisfiesEinstein I M Λ κ T` is Einstein's equation `G + Λ g = κ T`, with
cosmological constant `Λ`, coupling `κ` and stress-energy `T` any field of bilinear forms, read on
the library's Levi-Civita connection `pseudoLeviCivitaConnection I M`. It is the same equation for
the Einstein tensor `G = Ric - (scal / 2) g` of every `C¹` torsion-free metric-compatible connection
`∇`. The metric is `C¹`, of any signature and dimension, on a Hausdorff `C²` manifold with corners
with a `C²` tangent bundle, and its Levi-Civita connection is `C¹`, the regularity at which its
curvature is defined; `levi_civita` provides this connection for a `C²` metric on a `C³` manifold.
O'Neill states `G = 8πT` on a smooth four-dimensional Lorentzian manifold. -/
theorem einstein_equation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
    [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
    [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
    [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
    [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection I M) 1]
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov 1] (hcov : cov.IsPseudoLeviCivitaConnection)
    (Λ κ : ℝ) (T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    PseudoRiemannian.SatisfiesEinstein I M Λ κ T ↔
      ∀ x : M, cov.einsteinTensor x +
        (Λ • PseudoInnerProductSpace.pseudoInnerSL :
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) = κ • T x := by
  -- PROOF
  rw [hcov.einsteinTensor_eq]
  rfl
  -- END PROOF

open Classical in
/-- **Stokes's formula** (Bourbaki, *Variétés* 11.2.3 (ii) and 11.3.4): `∫_A dσ = ∫_{∂A} σ`.
Here `M` is a `C²` manifold with corners of dimension `k + 1`; `A ⊆ M` is locally polyhedral at
the points of `A ∩ K` off a set `Z` whose chart images are `H^k`-null, `K` is closed and `A ∩ K` is
compact; `σ` is a `k`-form with values in a real normed space `W`, vanishing off `K` and `C¹` at
the points of `A ∩ K`; `o` orients an open Hausdorff `U ⊇ A ∩ K`. The boundary side is read along
an injective map `f : M₀ → M`, `C¹` at the points of `f ⁻¹' K`, onto the regular boundary `∂A`
near `K` up to an `H^k`-null set, with an orientation `o₀` of the `k`-manifold `M₀` that is
outward-first off a null set `N`: `o₀` at `y` is `o` at `f y` with an outward vector put first.
If `f^* σ` is integrable against `o₀`, the integral of `dσ` over `A` against `o` equals it.
Bourbaki asks `M` Hausdorff, oriented and without boundary, `A` locally polyhedral at every point
and `σ` of class `C¹` on all of `M`. -/
theorem stokes {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    [MeasurableSpace E₀] [BorelSpace E₀]
    {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
    {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ 1 M₀]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ}
    [Fact (finrank ℝ E = k + 1)] [Fact (finrank ℝ E₀ = k)]
    {A K Z : Set M} (hK : IsClosed K)
    {σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x} (hσK : ∀ x ∉ K, σ x = 0)
    (hA : ∀ x ∈ A ∩ K, x ∉ Z → Manifold.IsLocallyPolyhedralAt I 1 A x) (hc : IsCompact (A ∩ K))
    (hZ : ∀ x₀ : M, Measure.hausdorffMeasure (k : ℝ)
      (extChartAt I x₀ '' (Z ∩ (extChartAt I x₀).source)) = 0)
    (hσ : ∀ x ∈ A ∩ K, ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) 1
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] W) x (σ x)) x)
    {U : Set M} (hU : IsOpen U) (hUD : A ∩ K ⊆ U) [T2Space U]
    {o : M → Orientation ℝ E (Fin (k + 1))} (ho : Manifold.IsOrientationOn I o U)
    {f : M₀ → M} (hf : ∀ y, f y ∈ K → ContMDiffAt I₀ I 1 f y) (hfi : InjOn f (f ⁻¹' K))
    (hfr : ∀ y, f y ∈ K → f y ∈ Manifold.regularBoundary I 1 A)
    (hcov : ∀ x₀ : M, Measure.hausdorffMeasure (k : ℝ) (extChartAt I x₀ ''
      ((Manifold.regularBoundary I 1 A ∩ K) \ range f ∩ (extChartAt I x₀).source)) = 0)
    {o₀ : M₀ → Orientation ℝ E₀ (Fin k)}
    (hout : ∃ N : Set M₀, (∀ y₀ : M₀, Measure.addHaar
      ((extChartAt I₀ y₀).target ∩ (extChartAt I₀ y₀).symm ⁻¹' N) = 0) ∧
      ∀ y, f y ∈ K → y ∉ N → ∀ (u : E) (w : Fin k → E₀),
        (∀ᶠ v in 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt I (f y) (f y) + t • v ∉
          extChartAt I (f y) '' (A ∩ (extChartAt I (f y)).source)) →
        (o₀ y).frameSign w = (o (f y)).frameSign (Fin.cons u fun l ↦ mfderiv I₀ I f y (w l)))
    (hbi : Manifold.DensityIntegrable I₀
      (DifferentialForm.orientedDensity I₀ o₀ (DifferentialForm.pullback I₀ I f σ))) :
    Manifold.densityIntegral I (DifferentialForm.orientedDensity I o fun x ↦
        if x ∈ A then DifferentialForm.extDeriv I σ x else 0) =
      Manifold.densityIntegral I₀
        (DifferentialForm.orientedDensity I₀ o₀ (DifferentialForm.pullback I₀ I f σ)) :=
  -- PROOF
  DifferentialForm.densityIntegral_extDeriv_eq_densityIntegral_pullback I hK hσK hA hc hZ hσ hU
    hUD ho hf hfi hfr hcov hout hbi
  -- END PROOF

/-- **Orientable iff a volume form exists** (Bourbaki, *Variétés* 10.2.4): a Hausdorff,
`σ`-compact `C^∞` manifold with corners of dimension `n` has an orientation, a pointwise orientation
of its tangent spaces continuous against every chart, exactly when it carries a nowhere-vanishing
`C^∞` `n`-form. -/
theorem orientable_iff_volume_form {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ} [T2Space M] [SigmaCompactSpace M]
    [IsManifold I ∞ M] [Fact (finrank ℝ E = n)] :
    (∃ o : M → Orientation ℝ E (Fin n), Manifold.IsOrientationOn I o univ) ↔
      ∃ μ : DifferentialForm (M := M) I ℝ n ∞, ∀ x, μ x ≠ 0 :=
  -- PROOF
  Manifold.exists_isOrientationOn_univ_iff I
  -- END PROOF

/-- **The index of a pseudo-Riemannian metric is locally constant**: on a `C¹` manifold with
corners, the index of a `C^n` metric at `x`, the largest dimension of a subspace of `T_x M` on which
the metric is negative definite, is locally constant in `x`, for every `n`, `0` included, and every
model space (the index is `0` in infinite dimension). O'Neill (Definition 3.1) assumes a constant
index as part of the definition of a metric tensor. -/
theorem index_locally_constant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)] [IsManifold I 1 M] (n : ℕ∞ω)
    [IsContMDiffPseudoRiemannianBundle I n E (TangentSpace I : M → Type _)] :
    IsLocallyConstant (PseudoRiemannian.index I : M → ℕ) :=
  -- PROOF
  PseudoRiemannian.isLocallyConstant_index n
  -- END PROOF

end Statements
-- END STATEMENTS
