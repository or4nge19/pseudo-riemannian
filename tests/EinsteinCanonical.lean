/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.EinsteinLeviCivita
public import PseudoRiemannian.DeSitterSpace
public import tests.Kottler
meta import Lean.Util.CollectAxioms
meta import Lean.Elab.Command

/-! # Einstein's equation of a metric

`PseudoRiemannian.SatisfiesEinstein I M Λ κ T` is the equation `G + Λ g = κ T` of the metric's
Levi-Civita connection. This file checks that it is non-vacuous in both directions.

* It holds for a metric presented at class `C²`: the Schwarzschild–de Sitter metric of
  `tests/Kottler.lean` (analytic, built as a `PseudoRiemannianMetric … 2`), on the lapse region,
  which is nonempty for every `m` and `Λ`. There the `C¹` regularity that names the equation comes
  from the `C²` instance alone.
* Minkowski spacetime and de Sitter space satisfy it, and it reads on any of their Levi-Civita
  connections through `IsPseudoLeviCivitaConnection.einsteinTensor_eq`.
* A nonzero pseudo-Euclidean space does not satisfy it with `Λ ≠ 0`
  (`PseudoRiemannian.not_satisfiesEinstein_vectorSpace`).
* At `κ = 0` every field `T` is a source of a vacuum metric
  (`PseudoRiemannian.satisfiesEinstein_zero_coupling_iff`), so no conservation law follows
  there. `not_conserved_zero_coupling` gives a smooth source with nowhere-zero divergence.
-/

public section

open Bundle CovariantDerivative PseudoRiemannian PseudoInnerProductSpace Module
open scoped Manifold ContDiff

namespace EinsteinCanonicalTest

section C2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsManifold I 3 M] [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]

/-- **A `C²` metric on a `C³` manifold has an Einstein equation**, with no further binder, and
it reads on every Levi-Civita connection of it. -/
theorem satisfiesEinstein_iff_of_C2 {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov 1] (hcov : cov.IsPseudoLeviCivitaConnection) (Λ κ : ℝ)
    (T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    (∀ x, cov.einsteinTensor x +
      (Λ • pseudoInnerSL : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) = κ • T x) ↔
      PseudoRiemannian.SatisfiesEinstein I M Λ κ T := by
  rw [satisfiesEinstein_iff, hcov.einsteinTensor_eq]

end C2

section Kottler

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 2 + 1)]

/-- **A metric presented at class `C²` solves Einstein's equation**: the Schwarzschild–de Sitter
metric of `tests/Kottler.lean` is a `PseudoRiemannianMetric … 2`, and on the lapse region,
nonempty for every `m` and `Λ`, it satisfies `G + Λ g = 0`. -/
theorem satisfiesEinstein_kottler (m Λ : ℝ) :
    (KottlerTest.lapseRegion m Λ : Set (ℝ × ℝ)).Nonempty ∧
      letI := (KottlerTest.metric (le_refl (KottlerTest.lapseRegion m Λ))
        (V := V)).toPseudoInnerProductSpace
      PseudoRiemannian.SatisfiesEinstein (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2))
        (KottlerTest.lapseRegion m Λ × Metric.sphere (0 : V) 1) Λ 1 0 :=
  ⟨KottlerTest.lapseRegion_nonempty, KottlerTest.satisfiesEinstein_metric le_rfl⟩

end Kottler

section VectorSpace

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [PseudoInnerProductSpace ℝ V]

attribute [local instance] tangentPseudoInnerProductSpace

/-- **At `κ = 0` every field is a source of flat space**: Einstein's equation of the metric with
`κ = 0` and `Λ = 0` holds for every `T`, conserved or not. -/
theorem satisfiesEinstein_vectorSpace_zero_coupling
    (T : Π x : V, TangentSpace 𝓘(ℝ, V) x →L[ℝ] TangentSpace 𝓘(ℝ, V) x →L[ℝ] ℝ) :
    PseudoRiemannian.SatisfiesEinstein 𝓘(ℝ, V) V 0 0 T :=
  satisfiesEinstein_zero_coupling_iff.2 (satisfiesEinstein_vectorSpace V 1)

/-- For zero coupling the field `T = ℓ g` solves the equation on flat space while
`div T = ℓ` everywhere. Even the current identity fails at every point. -/
theorem not_conserved_zero_coupling (ℓ : V →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) :
    let T := fun x : V ↦ ℓ x • (pseudoInnerSL :
      TangentSpace 𝓘(ℝ, V) x →L[ℝ] TangentSpace 𝓘(ℝ, V) x →L[ℝ] ℝ)
    let cov := pseudoLeviCivitaConnection 𝓘(ℝ, V) V
    SatisfiesEinstein 𝓘(ℝ, V) V 0 0 T ∧ ∀ x : V,
      cov.divergenceBilin T x = ℓ ∧
        ¬ ∀ X : Π y : V, TangentSpace 𝓘(ℝ, V) y, MDiffAt (T% X) x →
          cov.divergence (fun y ↦ sharpL (TangentSpace 𝓘(ℝ, V) y) (T y (X y))) x =
            metricTrace ((T x).comp (cov X x)) := by
  intro T cov
  refine ⟨satisfiesEinstein_vectorSpace_zero_coupling V T, fun x ↦ ?_⟩
  have hc : cov.IsPseudoMetricCompatible :=
    isPseudoMetricCompatible_pseudoLeviCivitaConnection 𝓘(ℝ, V)
  have hd : MDiffAt ℓ x := ℓ.differentiableAt.mdifferentiableAt
  have he : cov.divergenceBilin T x = ℓ := by
    rw [show cov.divergenceBilin T x = _ from hc.divergenceBilin_smul_pseudoInnerSL hd,
      mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    ext v
    rfl
  refine ⟨he, fun h ↦ ?_⟩
  have ht := hd.smul_section (mdifferentiableAt_pseudoInnerSL (I := 𝓘(ℝ, V)) x)
  exact hℓ (he.symm.trans ((hc.divergenceBilin_eq_zero_iff ht).mpr h))

/-- **A source with `κ ≠ 0`**: flat space solves `G + g = g`, with `T = g` (vacuum energy), read
off from its flat connection. -/
theorem satisfiesEinstein_vectorSpace_pseudoInnerSL :
    PseudoRiemannian.SatisfiesEinstein 𝓘(ℝ, V) V 1 1 fun _ ↦ pseudoInnerSL :=
  satisfiesEinstein_iff.2 fun x ↦ by
    rw [← isPseudoLeviCivitaConnection_trivialTangent.einsteinTensor_eq,
      einsteinTensor_eq_zero_of_curvatureTensor_eq_zero
        (CovariantDerivative.curvatureTensor_trivialTangent x)]
    ext u v
    rw [add_apply, add_apply, zero_apply, zero_apply, zero_add]

/-- **Conservation of matter for the metric applies to smooth data**: every binder of
`PseudoRiemannian.SatisfiesEinstein.divergenceBilin_eq_zero` is found, and its hypotheses hold
with `κ = 1` and `T = g ≠ 0`. -/
theorem divergenceBilin_pseudoInnerSL_eq_zero (x : V) :
    (pseudoLeviCivitaConnection 𝓘(ℝ, V) V).divergenceBilin (fun _ ↦ pseudoInnerSL) x = 0 :=
  (satisfiesEinstein_vectorSpace_pseudoInnerSL V).divergenceBilin_eq_zero one_ne_zero x

end VectorSpace

section Minkowski

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

attribute [local instance] PseudoInnerProductSpace.prodDiff tangentPseudoInnerProductSpace

/-- **Minkowski spacetime solves Einstein's vacuum equation**, read off from its flat connection
through the bridge `IsPseudoLeviCivitaConnection.curvatureTensor_eq`. -/
theorem satisfiesEinstein_minkowski_of_trivialTangent :
    PseudoRiemannian.SatisfiesEinstein 𝓘(ℝ, F × ℝ) (F × ℝ) 0 1 0 :=
  satisfiesEinstein_zero_of_curvatureTensor_eq_zero fun x ↦ by
    rw [← isPseudoLeviCivitaConnection_trivialTangent.curvatureTensor_eq
      (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection _)]
    exact CovariantDerivative.curvatureTensor_trivialTangent x

/-- **Minkowski spacetime has no cosmological constant**: for `Λ ≠ 0` the equation fails. -/
theorem not_satisfiesEinstein_minkowski {Λ : ℝ} (hΛ : Λ ≠ 0) :
    ¬ PseudoRiemannian.SatisfiesEinstein 𝓘(ℝ, F × ℝ) (F × ℝ) Λ 1 0 :=
  not_satisfiesEinstein_vectorSpace (F × ℝ) hΛ

end Minkowski

section DeSitter

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]

attribute [local instance] PseudoInnerProductSpace.prodDiff

/-- **Four-dimensional de Sitter space solves Einstein's vacuum equation with `Λ = 3 / ℓ²`**, read
on any Levi-Civita connection of the induced metric. -/
theorem einsteinTensor_deSitter_of_isPseudoLeviCivitaConnection
    [Fact (finrank ℝ (F × ℝ) = 4 + 1)] {ℓ : ℝ} [NeZero ℓ]
    {cov : CovariantDerivative (𝓡 4) (EuclideanSpace ℝ (Fin 4))
      (TangentSpace (𝓡 4) : pseudosphere (F × ℝ) (ℓ ^ 2) → Type _)}
    [ContMDiffCovariantDerivative cov 1] (hcov : cov.IsPseudoLeviCivitaConnection)
    (x : pseudosphere (F × ℝ) (ℓ ^ 2)) :
    cov.einsteinTensor x + ((3 / ℓ ^ 2) • pseudoInnerSL :
      TangentSpace (𝓡 4) x →L[ℝ] TangentSpace (𝓡 4) x →L[ℝ] ℝ) = 0 := by
  rw [hcov.einsteinTensor_eq]
  exact satisfiesEinstein_zero_iff.1 (satisfiesEinstein_deSitter_four F 1) x

end DeSitter

end EinsteinCanonicalTest

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[
    ``CovariantDerivative.IsPseudoMetricCompatible.divergenceBilin_eq_zero_iff,
    ``EinsteinCanonicalTest.not_conserved_zero_coupling] do
    let extra := (← collectAxioms name).filter fun ax ↦ !allowed.contains ax
    unless extra.isEmpty do
      throwError "{name} uses additional axioms {extra}"
