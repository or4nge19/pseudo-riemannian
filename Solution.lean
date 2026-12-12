/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Analysis.Calculus.DifferentialForm.IntegrationByParts
public import PseudoRiemannian.ToMathlib.Analysis.Calculus.DifferentialForm.Polyhedron
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.DifferentialForm.VolumeForm
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.IntegralCurve.LocalFlow
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Basic

/-!
# Solution file for the pseudo-Riemannian library

`Challenge.lean` states five theorems, and this file proves them with the library. The
definitions the Challenge uses (`Orientation.frameSign`, `DifferentialForm`,
`Manifold.IsOrientationOn`, `PseudoInnerProductSpace`, `PseudoRiemannian.index`, …) are verbatim
copies of the library's, which this file gets by importing the library, so the statements below
are the same terms as in the Challenge. Each theorem is a library theorem:

* `stokes_polyhedron` is `setIntegral_interior_extDeriv_eq_sum_sheets`
  (`PseudoRiemannian/ToMathlib/Analysis/Calculus/DifferentialForm/Polyhedron.lean`).
* `stokes_no_boundary` is `integral_extDeriv_apply_eq_zero_of_integrable`
  (`PseudoRiemannian/ToMathlib/Analysis/Calculus/DifferentialForm/IntegrationByParts.lean`).
* `orientable_iff_volume_form` is `Manifold.exists_isOrientationOn_univ_iff`
  (`PseudoRiemannian/ToMathlib/Geometry/Manifold/DifferentialForm/VolumeForm.lean`).
* `index_locally_constant` is `PseudoRiemannian.isLocallyConstant_index`
  (`PseudoRiemannian/ToMathlib/Geometry/Manifold/PseudoRiemannian/Basic.lean`).
* `smooth_local_flow` is `exists_contMDiffOn_isMIntegralCurveOn`
  (`PseudoRiemannian/ToMathlib/Geometry/Manifold/IntegralCurve/LocalFlow.lean`).
-/

open Function MeasureTheory Module Set
open scoped ContDiff Manifold Topology

public section Statements

open Function MeasureTheory Module Set
open scoped ContDiff Manifold Topology

/-- **Stokes's formula on a polyhedron** (Bourbaki, *Variétés* 11.3.4, on the model): let
`dim E = k + 1`, oriented by `o`, and let `P` agree near each point of the compact `K`, off a
compact set `Z` null for `H^k` and for Lebesgue measure, with its interior, its exterior, or one of
the half-spaces `ℓ j ≤ c j`, whose face is parametrized by `w ↦ p j + L j w` and leaves it along
`nv j`. For a `k`-form `σ`, `C¹` on `P` and vanishing off `K`, the integral of `dσ` over the
interior of `P` is the sum over the faces of the integral of `σ`, each face oriented outward-first.
Bourbaki asks `P` to be locally polyhedral at every point and `σ` to be `C¹` everywhere. -/
theorem stokes_polyhedron {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {k : ℕ} [Fact (finrank ℝ E = k + 1)] [Fact (finrank ℝ E₁ = k)]
    (o : Orientation ℝ E (Fin (k + 1))) {P K Z : Set E} (hK : IsCompact K)
    (hPK : IsClosed (P ∩ K)) {σ : E → E [⋀^Fin k]→L[ℝ] W} (hσK : ∀ x ∉ K, σ x = 0)
    (hσ : ContDiffOn ℝ 1 σ P) {N : ℕ} {ℓ : Fin N → E →L[ℝ] ℝ} {c : Fin N → ℝ} {nv : Fin N → E}
    {L : Fin N → E₁ →L[ℝ] E} {p : Fin N → E}
    (hn : ∀ j, ℓ j (nv j) = 1) (hL : ∀ j, Injective (L j)) (hℓL : ∀ j w, ℓ j (L j w) = 0)
    (hp : ∀ j, ℓ j (p j) = c j) (hd : ∀ j j', {y | ℓ j y ≤ c j} = {y | ℓ j' y ≤ c j'} → j = j')
    (hZc : IsCompact Z) (hZH : Measure.hausdorffMeasure (k : ℝ) Z = 0)
    (hZμ : (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1)).addHaar Z = 0)
    (hZ₁ : ∀ j, (finBasisOfFinrankEq ℝ E₁ (Fact.out : finrank ℝ E₁ = k)).addHaar
      {w | p j + L j w ∈ Z} = 0)
    (hcl : ∀ y ∈ K \ Z, ∃ U, IsOpen U ∧ y ∈ U ∧ (U ⊆ interior P ∨ U ∩ interior P = ∅ ∨
      ∃ j, P ∩ U = {x | ℓ j x ≤ c j} ∩ U)) :
    ∫ x in interior P, o.frameSign (finBasisOfFinrankEq ℝ E Fact.out) •
        extDeriv σ x (finBasisOfFinrankEq ℝ E Fact.out)
        ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1)).addHaar =
      ∑ j, ∫ w, {w | P =ᶠ[𝓝 (p j + L j w)] {y | ℓ j y ≤ c j}}.indicator
        (fun w ↦ o.frameSign (Fin.cons (nv j) (⇑(L j) ∘ finBasisOfFinrankEq ℝ E₁ Fact.out)) •
          σ (p j + L j w) (⇑(L j) ∘ finBasisOfFinrankEq ℝ E₁ Fact.out)) w
        ∂(finBasisOfFinrankEq ℝ E₁ (Fact.out : finrank ℝ E₁ = k)).addHaar :=
  setIntegral_interior_extDeriv_eq_sum_sheets o hK hPK hσK hσ hn hL hℓL hp hd hZc hZH hZμ hZ₁ hcl

/-- **Stokes's formula without boundary**: on a finite-dimensional real space with a Haar measure
`μ`, a differentiable form `η` such that `η` and each directional derivative `D_w η` are integrable
has `∫ dη = 0`. Compact support is not assumed. -/
theorem stokes_no_boundary {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    {η : E → E [⋀^Fin n]→L[ℝ] F} (hη : Differentiable ℝ η) (hi : Integrable η μ)
    (hd : ∀ w, Integrable (fun x ↦ fderiv ℝ η x w) μ) (v : Fin (n + 1) → E) :
    ∫ x, extDeriv η x v ∂μ = 0 :=
  integral_extDeriv_apply_eq_zero_of_integrable μ hη hi hd v

/-- **Orientable iff a volume form exists** (Bourbaki, *Variétés* 10.2.4): a Hausdorff,
`σ`-compact `C^∞` manifold with corners has an orientation exactly when it carries a
nowhere-vanishing `C^∞` top-degree form. -/
theorem orientable_iff_volume_form {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ} [T2Space M] [SigmaCompactSpace M]
    [IsManifold I ∞ M] [Fact (finrank ℝ E = n)] :
    (∃ o : M → Orientation ℝ E (Fin n), Manifold.IsOrientationOn I o univ) ↔
      ∃ μ : DifferentialForm (M := M) I ℝ n ∞, ∀ x, μ x ≠ 0 :=
  Manifold.exists_isOrientationOn_univ_iff I

/-- **The index of a pseudo-Riemannian metric is locally constant**: for a `C^n` fibrewise
nondegenerate form on the tangent bundle of a `C¹` manifold, any `n`, the number of negative
directions is locally constant. O'Neill (3.1) assumes a constant index; here it is a theorem. -/
theorem index_locally_constant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
    [IsManifold I 1 M] [FiniteDimensional ℝ E] (n : ℕ∞ω)
    [IsContMDiffPseudoRiemannianBundle I n E (TangentSpace I : M → Type _)] :
    IsLocallyConstant (PseudoRiemannian.index I : M → ℕ) :=
  PseudoRiemannian.isLocallyConstant_index n

/-- **The smooth local flow**: a vector field `v` of class `C^n`, `1 ≤ n ≤ ∞`, near `x₀` on a
boundaryless manifold modelled on a Banach space has a local flow `F`, of class `C^n` jointly in
time and initial point on `(-ε, ε) × U` for an open `U ∋ x₀`, with `F (0, y) = y` and
`t ↦ F (t, y)` an integral curve of `v` for every `y ∈ U`. -/
theorem smooth_local_flow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] {v : (x : M) → TangentSpace I x} [CompleteSpace E]
    [BoundarylessManifold I M] {n : ℕ∞} [IsManifold I n M] (hn : 1 ≤ n) {x₀ : M}
    (hv : ∀ᶠ y in 𝓝 x₀, CMDiffAt n (T% v) y) :
    ∃ ε > (0 : ℝ), ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧ ∃ F : ℝ × M → M,
      ContMDiffOn (𝓘(ℝ).prod I) I n F (Ioo (-ε) ε ×ˢ U) ∧ (∀ y, F (0, y) = y) ∧
      ∀ y ∈ U, IsMIntegralCurveOn (fun t ↦ F (t, y)) v (Ioo (-ε) ε) :=
  exists_contMDiffOn_isMIntegralCurveOn hn hv

end Statements
