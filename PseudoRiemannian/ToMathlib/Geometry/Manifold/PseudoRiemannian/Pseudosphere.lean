/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Quadric
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Einstein
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Instances.Pseudosphere
public import Mathlib.Geometry.Manifold.Immersion

/-!
# Pseudospheres: de Sitter, anti-de Sitter and hyperbolic space

The pseudosphere `pseudosphere V c = {v | ⟪v, v⟫ = c}`, `c ≠ 0`, of an `(n + 1)`-dimensional
pseudo-inner product space is a quadric hypersurface, so the induced metric has index
`index V - [c < 0]` and constant curvature `1 / c`. It is therefore an Einstein space:
`G + ((n - 1)(n - 2) / (2c)) g = 0` for its Levi-Civita connection, in every signature.

The spaces of general relativity are instances, with no new carrier. In Minkowski space
`F × ℝ` (`PseudoInnerProductSpace.prodDiff F ℝ`, index one):
* **de Sitter space** is the pseudosphere of `c > 0`; it is Lorentzian, and it solves the vacuum
  equation with `Λ = (n - 1)(n - 2) / (2c)` (in dimension four, `Λ = 3 / ℓ²` for `c = ℓ²`);
* **hyperbolic space** is a sheet `pseudosphere.sheet e` of the pseudosphere of `c < 0`; it is
  Riemannian, with `Λ = (n - 1)(n - 2) / (2c) ≤ 0`.

In `F × G` with `finrank G = 2` (index two), **anti-de Sitter space** is the pseudosphere of
`c < 0`; it is Lorentzian. The **round sphere** of radius `a` in a Euclidean space solves the
vacuum equation with `Λ = (n - 1)(n - 2) / (2a²)`.

The sign of `Λ` is that of `c` because Ricci curvature is `Ric(u, v) = tr (w ↦ R(w, u) v)` with
`R(X, Y) = ∇_X ∇_Y - ∇_Y ∇_X - ∇_[X, Y]`, so that the unit sphere has `Ric = (n - 1) g`, and
`IsEinsteinVacuum Λ` is `Ric - (scal / 2) g + Λ g = 0`, in the `(-, +, …, +)` convention of
`IsLorentzian`. Every vacuum statement below is about the Levi-Civita connections of the induced
metric, so it is Einstein's vacuum equation of the metric, `PseudoRiemannian.SatisfiesEinstein`
(`IsLeviCivitaConnection.isEinsteinVacuum_iff_satisfiesEinstein`).

## Main definitions

* `PseudoRiemannian.pseudosphere.metric`: the metric induced on `pseudosphere V c`, installed as
  a global instance on its tangent spaces, so that `leviCivitaConnection (𝓡 n) (pseudosphere V c)`
  is its Levi-Civita connection. The round unit sphere carries the same instance
  (`PseudoRiemannian.sphere.metric`, `PseudoRiemannian/Quadric.lean`).

## Main statements

In `PseudoRiemannian.IsQuadricImmersion`:
* `restrict`: an open subset of a quadric is a quadric.
* `index_eq_sub`: `index M = index W - [c < 0]`.
* `einsteinTensor_eq`: **`G = -((n - 1)(n - 2) / (2c)) g`**.
* `isEinsteinVacuum`, `isEinstein`: **quadrics are Einstein, `Λ = (n - 1)(n - 2) / (2c)`**.

Pseudospheres, in `PseudoRiemannian`:
* `isQuadricImmersion_coe_pseudosphere`, `isIsometricImmersion_coe_pseudosphere`: the
  pseudosphere of `c` is an analytic quadric, isometrically immersed in `V`.
* `index_coe_pseudosphere`: the metric has index `index V - [c < 0]`.
* `isLorentzian_coe_pseudosphere_of_pos`, `isLorentzian_coe_pseudosphere_of_neg`,
  `index_coe_pseudosphere_eq_zero_of_neg`: the Lorentzian and Riemannian cases.
* `hasConstantCurvature_leviCivitaConnection_pseudosphere`,
  `scalarCurvature_leviCivitaConnection_pseudosphere`,
  `einsteinTensor_leviCivitaConnection_pseudosphere`,
  `isEinstein_leviCivitaConnection_pseudosphere`,
  `isEinsteinVacuum_leviCivitaConnection_pseudosphere`: **constant curvature `1 / c`,
  `scal = n (n - 1) / c` and the Einstein equation**, for the Levi-Civita connection.
* `scalarCurvature_coe_pseudosphere`, `einsteinTensor_coe_pseudosphere`,
  `isEinsteinVacuum_coe_pseudosphere`: the same for every Levi-Civita connection.
* `isLorentzian_deSitter`: de Sitter space is Lorentzian; it solves the vacuum equation by
  `isEinsteinVacuum_leviCivitaConnection_pseudosphere`.
* `isLorentzian_antiDeSitter`: anti-de Sitter space is Lorentzian; it solves the vacuum
  equation with `Λ = (n - 1)(n - 2) / (2c) < 0`.
* `isEinsteinVacuum_pseudosphere_sheet`: a sheet `{x | ⟪x, e⟫ < 0}` of a pseudosphere is
  Einstein, for every `c`; `index_hyperbolic`: in Minkowski space with `c < 0` it is Riemannian,
  hyperbolic space.
* `isEinsteinVacuum_smul_coe_sphere`: the round sphere of radius `a`, `Λ = (n-1)(n-2)/(2a²)`;
  `isEinsteinVacuum_leviCivitaConnection_sphere`: the unit sphere, `Λ = (n - 1)(n - 2) / 2`.

## References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), chapter 4 (hyperquadrics) and chapter 12 (Einstein's equation).
-/

public section

open Bundle Module PseudoInnerProductSpace
open scoped Manifold ContDiff

namespace PseudoRiemannian

namespace IsQuadricImmersion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [PseudoInnerProductSpace ℝ W]
  {n : ℕ∞ω} {c : ℝ}

/-- **An open subset of a quadric is a quadric**: the inclusion of an open subset is an
immersion. -/
theorem restrict [IsManifold I 1 M] {ι : M → W} (h : IsQuadricImmersion I n ι c)
    (U : TopologicalSpace.Opens M) : IsQuadricImmersion I n (fun x : U ↦ ι x) c :=
  .of_injective (h.contMDiff.comp contMDiff_subtype_val) h.ne_zero (fun x ↦ h.inner_self x)
    (fun x ↦ by
      have hval : MDiffAt (Subtype.val : U → M) x :=
        (contMDiff_subtype_val (n := 1) x).mdifferentiableAt one_ne_zero
      change Function.Injective (mvfderiv I (ι ∘ Subtype.val) x)
      rw [mvfderiv_comp x (h.mdifferentiableAt x) hval]
      exact (h.injective x).comp
        ((Manifold.IsImmersion.of_opens (n := 1) U).injective_mfderiv one_ne_zero x))
    h.finrank_eq

attribute [local instance] tangentPseudoInnerProductSpace

variable [FiniteDimensional ℝ E] [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  {ι : C^1⟮I, M; 𝓘(ℝ, W), W⟯}

/-- **The index of a quadric**: `index M = index W - [c < 0]`. -/
theorem index_eq_sub (hι : IsIsometricImmersion ι) (h : IsQuadricImmersion I n ι c) (x : M) :
    index I x = PseudoInnerProductSpace.index W - if c < 0 then 1 else 0 := by
  have := h.index_add_ite hι x
  lia

/-! ### Einstein's equation -/

section Einstein

open CovariantDerivative

variable [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]

/-- **The Einstein tensor of a quadric** of dimension `n` is `-((n - 1)(n - 2) / (2c)) g`, for
every Levi-Civita connection of the induced metric and in every signature. -/
theorem einsteinTensor_eq (hι : IsIsometricImmersion ι) (h : IsQuadricImmersion I n ι c)
    (hcov : cov.IsLeviCivitaConnection) (x : M) :
    cov.einsteinTensor x = (-(((finrank ℝ E : ℝ) - 1) * ((finrank ℝ E : ℝ) - 2) / (2 * c))) •
      PseudoInnerProductSpace.innerSL := by
  rw [einsteinTensor_eq_smul_of_ricci_eq_smul (h.ricci_eq hι hcov x)]
  congr 1
  field_simp
  ring

/-- **A quadric is an Einstein space**, `Ric = ((n - 1) / c) g` (O'Neill, Exercise 3.21). -/
theorem isEinstein (hι : IsIsometricImmersion ι) (h : IsQuadricImmersion I n ι c)
    (hcov : cov.IsLeviCivitaConnection) :
    cov.IsEinstein (c⁻¹ * ((finrank ℝ E : ℝ) - 1)) :=
  (h.hasConstantCurvature hι hcov).isEinstein

/-- **Quadrics solve the vacuum equation**: in dimension `n` every Levi-Civita connection of the
induced metric solves `G + Λ g = 0` with `Λ = (n - 1)(n - 2) / (2c)`, of the sign of `c`. -/
theorem isEinsteinVacuum (hι : IsIsometricImmersion ι) (h : IsQuadricImmersion I n ι c)
    (hcov : cov.IsLeviCivitaConnection) :
    cov.IsEinsteinVacuum (((finrank ℝ E : ℝ) - 1) * ((finrank ℝ E : ℝ) - 2) / (2 * c)) := by
  have key := (h.hasConstantCurvature hι hcov).isEinsteinVacuum
  convert key using 1
  field_simp

end Einstein

end IsQuadricImmersion

/-! ### Pseudospheres -/

section Pseudosphere

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [PseudoInnerProductSpace ℝ V]
  {c : ℝ} [NeZero c] {n : ℕ} [Fact (finrank ℝ V = n + 1)]

/-- **The pseudosphere of `c` is an analytic quadric**, through its inclusion. -/
theorem isQuadricImmersion_coe_pseudosphere :
    IsQuadricImmersion (𝓡 n) ω ((↑) : pseudosphere V c → V) c :=
  .of_injective contMDiff_coe_pseudosphere (NeZero.ne c) inner_coe_pseudosphere
    injective_mvfderiv_subtypeVal_pseudosphere
    (by rw [Fact.out (p := finrank ℝ V = n + 1), finrank_euclideanSpace_fin])

variable (V c n) in
/-- **The metric of the pseudosphere** `⟪v, v⟫ = c`, induced by its inclusion in `V`; it is the
global instance on the tangent spaces of `pseudosphere V c`. -/
@[expose] noncomputable def pseudosphere.metric :
    PseudoRiemannianMetric (𝓡 n) ∞ (pseudosphere V c) :=
  (isQuadricImmersion_coe_pseudosphere.of_le (m := ∞) le_top).metric

noncomputable instance pseudosphere.instPseudoInnerProductSpaceTangentSpace
    (x : pseudosphere V c) : PseudoInnerProductSpace ℝ (TangentSpace (𝓡 n) x) :=
  (pseudosphere.metric V c n).toPseudoInnerProductSpace x

instance pseudosphere.instIsContMDiffPseudoRiemannianBundle :
    IsContMDiffPseudoRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : pseudosphere V c → Type _) :=
  ⟨(pseudosphere.metric V c n).metric, (pseudosphere.metric V c n).contMDiff, fun _ _ _ ↦ rfl⟩

section Isometric

attribute [local instance] tangentPseudoInnerProductSpace

/-- **The inclusion of the pseudosphere is an isometric immersion.** -/
theorem isIsometricImmersion_coe_pseudosphere :
    IsIsometricImmersion (⟨(↑), contMDiff_coe_pseudosphere⟩ :
      C^1⟮(𝓡 n), pseudosphere V c; 𝓘(ℝ, V), V⟯) :=
  (isQuadricImmersion_coe_pseudosphere.of_le (m := ∞) le_top).isIsometricImmersion_metric

end Isometric

/-- **The index of a pseudosphere** is `index V - [c < 0]`. -/
theorem index_coe_pseudosphere (x : pseudosphere V c) :
    index (𝓡 n) x = PseudoInnerProductSpace.index V - if c < 0 then 1 else 0 :=
  isQuadricImmersion_coe_pseudosphere.index_eq_sub isIsometricImmersion_coe_pseudosphere x

/-- **A pseudosphere of `c > 0` in a Lorentzian space is Lorentzian**: de Sitter space. -/
theorem isLorentzian_coe_pseudosphere_of_pos (hc : 0 < c)
    (hV : PseudoInnerProductSpace.index V = 1) : IsLorentzian (𝓡 n) (pseudosphere V c) := by
  refine ⟨fun x ↦ ?_⟩
  rw [index_coe_pseudosphere, hV]
  simp [not_lt.mpr hc.le]

/-- **A pseudosphere of `c < 0` in a space of index two is Lorentzian**: anti-de Sitter space. -/
theorem isLorentzian_coe_pseudosphere_of_neg (hc : c < 0)
    (hV : PseudoInnerProductSpace.index V = 2) : IsLorentzian (𝓡 n) (pseudosphere V c) := by
  refine ⟨fun x ↦ ?_⟩
  rw [index_coe_pseudosphere, hV]
  simp [hc]

/-- **A pseudosphere of `c < 0` in a Lorentzian space is Riemannian**: the two-sheeted
hyperboloid. -/
theorem index_coe_pseudosphere_eq_zero_of_neg (hc : c < 0)
    (hV : PseudoInnerProductSpace.index V = 1) (x : pseudosphere V c) : index (𝓡 n) x = 0 := by
  rw [index_coe_pseudosphere, hV]
  simp [hc]

open CovariantDerivative

section General

variable {cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n))
    (TangentSpace (𝓡 n) : pseudosphere V c → Type _)}
  [ContMDiffCovariantDerivative cov 1]

/-- **Scalar curvature of a pseudosphere**: `scal = n (n - 1) / c`, for every Levi-Civita
connection. -/
theorem scalarCurvature_coe_pseudosphere (hcov : cov.IsLeviCivitaConnection)
    (x : pseudosphere V c) : cov.scalarCurvature x = n * (n - 1) / c := by
  simpa [finrank_euclideanSpace_fin] using isQuadricImmersion_coe_pseudosphere.scalarCurvature_eq
    isIsometricImmersion_coe_pseudosphere hcov x

/-- **The Einstein tensor of a pseudosphere** is `-((n - 1)(n - 2) / (2c)) g`. -/
theorem einsteinTensor_coe_pseudosphere (hcov : cov.IsLeviCivitaConnection)
    (x : pseudosphere V c) : cov.einsteinTensor x =
      (-(((n : ℝ) - 1) * ((n : ℝ) - 2) / (2 * c))) • PseudoInnerProductSpace.innerSL := by
  simpa [finrank_euclideanSpace_fin] using isQuadricImmersion_coe_pseudosphere.einsteinTensor_eq
    isIsometricImmersion_coe_pseudosphere hcov x

/-- **Pseudospheres are Einstein**: the vacuum equation holds with
`Λ = (n - 1)(n - 2) / (2c)`, for every Levi-Civita connection. -/
theorem isEinsteinVacuum_coe_pseudosphere (hcov : cov.IsLeviCivitaConnection) :
    cov.IsEinsteinVacuum (((n : ℝ) - 1) * ((n : ℝ) - 2) / (2 * c)) := by
  simpa [finrank_euclideanSpace_fin] using isQuadricImmersion_coe_pseudosphere.isEinsteinVacuum
    isIsometricImmersion_coe_pseudosphere hcov

end General

/-- **A pseudosphere has constant curvature `1 / c`** (O'Neill, Proposition 4.29). -/
theorem hasConstantCurvature_leviCivitaConnection_pseudosphere :
    (leviCivitaConnection (𝓡 n) (pseudosphere V c)).HasConstantCurvature c⁻¹ :=
  isQuadricImmersion_coe_pseudosphere.hasConstantCurvature isIsometricImmersion_coe_pseudosphere
    (isLeviCivitaConnection_leviCivitaConnection _)

/-- **Scalar curvature of a pseudosphere**: `scal = n (n - 1) / c`. -/
theorem scalarCurvature_leviCivitaConnection_pseudosphere (x : pseudosphere V c) :
    (leviCivitaConnection (𝓡 n) (pseudosphere V c)).scalarCurvature x = n * (n - 1) / c :=
  scalarCurvature_coe_pseudosphere (isLeviCivitaConnection_leviCivitaConnection _) x

/-- **The Einstein tensor of a pseudosphere** is `-((n - 1)(n - 2) / (2c)) g`. -/
theorem einsteinTensor_leviCivitaConnection_pseudosphere (x : pseudosphere V c) :
    (leviCivitaConnection (𝓡 n) (pseudosphere V c)).einsteinTensor x =
      (-(((n : ℝ) - 1) * ((n : ℝ) - 2) / (2 * c))) • PseudoInnerProductSpace.innerSL :=
  einsteinTensor_coe_pseudosphere (isLeviCivitaConnection_leviCivitaConnection _) x

/-- **A pseudosphere is an Einstein space**, `Ric = ((n - 1) / c) g`. -/
theorem isEinstein_leviCivitaConnection_pseudosphere :
    (leviCivitaConnection (𝓡 n) (pseudosphere V c)).IsEinstein (c⁻¹ * ((n : ℝ) - 1)) := by
  simpa [finrank_euclideanSpace_fin] using isQuadricImmersion_coe_pseudosphere.isEinstein
    isIsometricImmersion_coe_pseudosphere (isLeviCivitaConnection_leviCivitaConnection _)

/-- **Pseudospheres solve the vacuum equation** with `Λ = (n - 1)(n - 2) / (2c)`, for the
library's Levi-Civita connection. -/
theorem isEinsteinVacuum_leviCivitaConnection_pseudosphere :
    (leviCivitaConnection (𝓡 n) (pseudosphere V c)).IsEinsteinVacuum
      (((n : ℝ) - 1) * ((n : ℝ) - 2) / (2 * c)) :=
  isEinsteinVacuum_coe_pseudosphere (isLeviCivitaConnection_leviCivitaConnection _)

/-- **A sheet of a pseudosphere is Einstein**: the open half `{x | ⟪x, e⟫ < 0}` of the
pseudosphere of `c` is a quadric (`IsQuadricImmersion.restrict`), so it solves the vacuum equation
with `Λ = (n - 1)(n - 2) / (2c)`, for every Levi-Civita connection, every `c ≠ 0`, every `e`
and every signature. In Minkowski space with `c < 0` the sheet is hyperbolic space
(`index_hyperbolic`). -/
theorem isEinsteinVacuum_pseudosphere_sheet (e : V) :
    letI := (isQuadricImmersion_coe_pseudosphere (V := V) (c := c) (n := n)).restrict
      (pseudosphere.sheet e) |>.of_le (m := ∞) le_top |>.metric |>.toPseudoInnerProductSpace
    ∀ {cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n))
        (TangentSpace (𝓡 n) : pseudosphere.sheet (c := c) e → Type _)}
      [ContMDiffCovariantDerivative cov 1],
      cov.IsLeviCivitaConnection →
        cov.IsEinsteinVacuum (((n : ℝ) - 1) * ((n : ℝ) - 2) / (2 * c)) := by
  let h := (isQuadricImmersion_coe_pseudosphere (V := V) (c := c) (n := n)).restrict
    (pseudosphere.sheet e) |>.of_le (m := ∞) le_top
  let _ := h.metric.toPseudoInnerProductSpace
  intro cov _ hcov
  simpa [finrank_euclideanSpace_fin] using h.isEinsteinVacuum h.isIsometricImmersion_metric hcov

end Pseudosphere

/-! ### de Sitter, anti-de Sitter and hyperbolic space -/

section Spacetimes

open CovariantDerivative

variable (F G : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  {c : ℝ} [NeZero c] {n : ℕ}

attribute [local instance] PseudoInnerProductSpace.prodDiff

/-- **de Sitter space is Lorentzian**: the pseudosphere of `c > 0` in Minkowski space `F × ℝ`. -/
theorem isLorentzian_deSitter [FiniteDimensional ℝ F] [Fact (finrank ℝ (F × ℝ) = n + 1)]
    (hc : 0 < c) : IsLorentzian (𝓡 n) (pseudosphere (F × ℝ) c) :=
  isLorentzian_coe_pseudosphere_of_pos hc (by rw [index_prodDiff, finrank_self])

/-- **Anti-de Sitter space is Lorentzian**: the pseudosphere of `c < 0` in `F × G`, of index
`finrank G = 2`. -/
theorem isLorentzian_antiDeSitter [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    [Fact (finrank ℝ (F × G) = n + 1)] (hG : finrank ℝ G = 2) (hc : c < 0) :
    IsLorentzian (𝓡 n) (pseudosphere (F × G) c) :=
  isLorentzian_coe_pseudosphere_of_neg hc (by rw [index_prodDiff, hG])

variable [Fact (finrank ℝ (F × ℝ) = n + 1)] (e : F × ℝ)

/-- **Hyperbolic space is Riemannian**: a sheet `{x | ⟪x, e⟫ < 0}` of the pseudosphere of `c < 0`
in Minkowski space `F × ℝ`, with the metric induced through `F × ℝ`. -/
theorem index_hyperbolic [FiniteDimensional ℝ F] (hc : c < 0)
    (x : pseudosphere.sheet (c := c) e) :
    letI := (isQuadricImmersion_coe_pseudosphere (V := F × ℝ) (c := c) (n := n)).restrict
      (pseudosphere.sheet e) |>.of_le (m := ∞) le_top |>.metric |>.toPseudoInnerProductSpace
    index (𝓡 n) x = 0 := by
  let h := (isQuadricImmersion_coe_pseudosphere (V := F × ℝ) (c := c) (n := n)).restrict
    (pseudosphere.sheet e) |>.of_le (m := ∞) le_top
  let _ := h.metric.toPseudoInnerProductSpace
  rw [h.index_eq_sub h.isIsometricImmersion_metric x, index_prodDiff, finrank_self]
  simp [hc]

/-- **Hyperbolic space is Einstein**: a sheet of the pseudosphere of `c` in Minkowski space solves
the vacuum equation with `Λ = (n - 1)(n - 2) / (2c)`; for `c < 0` the sheet is hyperbolic space
(`index_hyperbolic`) and `Λ ≤ 0`. The case `V = F × ℝ` of `isEinsteinVacuum_pseudosphere_sheet`.
-/
@[deprecated isEinsteinVacuum_pseudosphere_sheet (since := "2026-10-14")]
theorem isEinsteinVacuum_hyperbolic :
    letI := (isQuadricImmersion_coe_pseudosphere (V := F × ℝ) (c := c) (n := n)).restrict
      (pseudosphere.sheet e) |>.of_le (m := ∞) le_top |>.metric |>.toPseudoInnerProductSpace
    ∀ {cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n))
        (TangentSpace (𝓡 n) : pseudosphere.sheet (c := c) e → Type _)}
      [ContMDiffCovariantDerivative cov 1],
      cov.IsLeviCivitaConnection →
        cov.IsEinsteinVacuum (((n : ℝ) - 1) * ((n : ℝ) - 2) / (2 * c)) :=
  isEinsteinVacuum_pseudosphere_sheet e

end Spacetimes

/-! ### Round spheres -/

section Sphere

open CovariantDerivative

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}
  [Fact (finrank ℝ V = n + 1)]

/-- **The round `n`-sphere of radius `a` is Einstein**: every Levi-Civita connection of its
metric solves the vacuum equation with `Λ = (n - 1)(n - 2) / (2a²)`. -/
theorem isEinsteinVacuum_smul_coe_sphere {a : ℝ} (ha : a ≠ 0) :
    letI := (isQuadricImmersion_smul_coe_sphere (V := V) (n := n) ha).metric
      |>.toPseudoInnerProductSpace
    ∀ {cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n))
        (TangentSpace (𝓡 n) : Metric.sphere (0 : V) 1 → Type _)}
      [ContMDiffCovariantDerivative cov 1],
      cov.IsLeviCivitaConnection →
        cov.IsEinsteinVacuum (((n : ℝ) - 1) * ((n : ℝ) - 2) / (2 * a ^ 2)) := by
  let h := isQuadricImmersion_smul_coe_sphere (V := V) (n := n) ha
  let _ := h.metric.toPseudoInnerProductSpace
  intro cov _ hcov
  simpa [finrank_euclideanSpace_fin] using h.isEinsteinVacuum h.isIsometricImmersion_metric hcov

/-- **The round unit `n`-sphere is an Einstein space**, `Ric = (n - 1) g`. -/
theorem isEinstein_leviCivitaConnection_sphere :
    (leviCivitaConnection (𝓡 n) (Metric.sphere (0 : V) 1)).IsEinstein ((n : ℝ) - 1) := by
  simpa [finrank_euclideanSpace_fin] using isQuadricImmersion_coe_sphere.isEinstein
    isIsometricImmersion_coe_sphere (isLeviCivitaConnection_leviCivitaConnection _)

/-- **The round unit `n`-sphere solves the vacuum equation** with `Λ = (n - 1)(n - 2) / 2`, for
the library's Levi-Civita connection. -/
theorem isEinsteinVacuum_leviCivitaConnection_sphere :
    (leviCivitaConnection (𝓡 n) (Metric.sphere (0 : V) 1)).IsEinsteinVacuum
      (((n : ℝ) - 1) * ((n : ℝ) - 2) / 2) := by
  simpa [finrank_euclideanSpace_fin] using isQuadricImmersion_coe_sphere.isEinsteinVacuum
    isIsometricImmersion_coe_sphere (isLeviCivitaConnection_leviCivitaConnection _)

end Sphere

end PseudoRiemannian
