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
# Pseudospheres

The pseudosphere `pseudosphere V c = {v | ⟪v, v⟫ = c}`, `c ≠ 0`, of an `(n + 1)`-dimensional
pseudo-inner product space `V` is a quadric hypersurface, so its induced metric has index
`index V - [c < 0]`, coindex `coindex V - [0 < c]` and constant curvature `1 / c`. It is therefore
an Einstein space, `Ric = ((n - 1) / c) g`, with Einstein tensor `G = -Λ g`,
`Λ = (n - 1)(n - 2) / (2c)`, in every signature, and so is every open subset of it, such as a
sheet `{x | ⟪x, e⟫ < 0}`.

In Minkowski space `ℝ × F` (`PseudoInnerProductSpace.prodDiff ℝ F`, coindex one), de Sitter
space, the pseudosphere of `c < 0`, is Lorentzian. In `F × G` with `finrank F = 2` (coindex two),
anti-de Sitter space, the pseudosphere of `c > 0`, is Lorentzian. In `F × ℝ` (index one, the
opposite sign), hyperbolic space, a sheet of the pseudosphere of `c < 0`, is Riemannian. The round
sphere of radius `a` in a Euclidean space has `Λ = (n - 1)(n - 2) / (2a²)`. In general relativity,
`G + Λ g = 0` is Einstein's vacuum equation with cosmological constant `Λ`.

## Main definitions

* `PseudoRiemannian.pseudosphere.metric`: the metric induced on `pseudosphere V c`, installed as
  a global instance on its tangent spaces, so that
  `pseudoLeviCivitaConnection (𝓡 n) (pseudosphere V c)` is its Levi-Civita connection. The round
  unit sphere `Metric.sphere (0 : V) 1` carries its own instance, `PseudoRiemannian.sphere.metric`.

## Main statements

In `PseudoRiemannian.IsQuadricImmersion`:
* `restrict`: an open subset of a quadric is a quadric.
* `index_eq_sub`, `coindex_eq_sub`: `index M = index W - [c < 0]` and
  `coindex M = coindex W - [0 < c]`.
* `einsteinTensor_eq`, `isEinstein`, `isEinsteinVacuum`: `G = -Λ g` and `Ric = ((n - 1) / c) g`,
  with `Λ = (n - 1)(n - 2) / (2c)`, for every Levi-Civita connection of the induced metric.

In `PseudoRiemannian`:
* `isQuadricImmersion_coe_pseudosphere`, `isIsometricImmersion_coe_pseudosphere`: the
  pseudosphere of `c` is an analytic quadric, isometrically immersed in `V`.
* `index_coe_pseudosphere`, `coindex_coe_pseudosphere`: the metric has index
  `index V - [c < 0]` and coindex `coindex V - [0 < c]`;
  `isLorentzian_coe_pseudosphere_of_neg`, `isLorentzian_coe_pseudosphere_of_pos`,
  `index_coe_pseudosphere_eq_zero_of_neg`: the Lorentzian and Riemannian cases.
* `hasConstantCurvature_pseudoLeviCivitaConnection_pseudosphere`,
  `scalarCurvature_pseudoLeviCivitaConnection_pseudosphere`,
  `einsteinTensor_pseudoLeviCivitaConnection_pseudosphere`,
  `isEinstein_pseudoLeviCivitaConnection_pseudosphere`,
  `isEinsteinVacuum_pseudoLeviCivitaConnection_pseudosphere`: constant curvature `1 / c`,
  `scal = n (n - 1) / c`, `G = -Λ g` and `Ric = ((n - 1) / c) g`, for
  `CovariantDerivative.pseudoLeviCivitaConnection`.
* `scalarCurvature_coe_pseudosphere`, `einsteinTensor_coe_pseudosphere`,
  `isEinsteinVacuum_coe_pseudosphere`: the same for every Levi-Civita connection;
  `isEinsteinVacuum_pseudosphere_sheet`: the same on a sheet.
* `isLorentzian_deSitter`, `isLorentzian_antiDeSitter`, `index_hyperbolic`: de Sitter and
  anti-de Sitter space are Lorentzian, hyperbolic space is Riemannian.
* `isEinsteinVacuum_smul_coe_sphere`: the round sphere of radius `a`;
  `isEinstein_pseudoLeviCivitaConnection_sphere`,
  `isEinsteinVacuum_pseudoLeviCivitaConnection_sphere`: the unit sphere, `Ric = (n - 1) g` and
  `Λ = (n - 1)(n - 2) / 2`.

## Conventions

The curvature tensor is `R(X, Y) = ∇_X ∇_Y - ∇_Y ∇_X - ∇_[X, Y]`, the negative of O'Neill's
(Lemma 3.35 and Remark 3.55), and `Ric(u, v) = tr (w ↦ R(w, u) v)`, so that the unit sphere has
`Ric = (n - 1) g` and, for `n ≥ 3`, `Λ` has the sign of `c`. The predicate
`CovariantDerivative.IsEinsteinVacuum Λ` is `G + Λ g = 0`, with `G = Ric - (scal / 2) g`; for a
Levi-Civita connection it is the metric-level `PseudoRiemannian.SatisfiesEinstein`
(`CovariantDerivative.IsPseudoLeviCivitaConnection.isEinsteinVacuum_iff_satisfiesEinstein`). A
Lorentzian metric has coindex one, signature `(+, -, …, -)`. O'Neill uses the signature
`(-, +, …, +)`; his statements transfer to these by `g ↦ -g`.

## References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983): Lemma 3.35, Remark 3.55, Exercises 3.5 and 3.21, Proposition 4.29, and
  chapter 12 (Einstein's equation).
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

/-- An open subset of a quadric is a quadric: the inclusion of an open subset is an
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
        ((Manifold.IsImmersion.of_opens (n := 1) U).mfderiv_injective one_ne_zero x))
    h.finrank_eq

attribute [local instance] tangentPseudoInnerProductSpace

variable [FiniteDimensional ℝ E] [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  {ι : C^1⟮I, M; 𝓘(ℝ, W), W⟯}

/-- The index of a quadric: `index M = index W - [c < 0]`. -/
theorem index_eq_sub (hι : IsIsometricImmersion I 𝓘(ℝ, W) ∞ ι) (h : IsQuadricImmersion I n ι c)
    (x : M) :
    index I x = PseudoInnerProductSpace.index W - if c < 0 then 1 else 0 := by
  have := h.index_add_ite hι x
  lia

/-- The coindex of a quadric: `coindex M = coindex W - [0 < c]`. -/
theorem coindex_eq_sub (hι : IsIsometricImmersion I 𝓘(ℝ, W) ∞ ι) (h : IsQuadricImmersion I n ι c)
    (x : M) :
    coindex I x = PseudoInnerProductSpace.coindex W - if 0 < c then 1 else 0 := by
  have := h.coindex_add_ite hι x
  lia

/-! ### Einstein's equation -/

section Einstein

open CovariantDerivative

variable [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]

/-- The Einstein tensor of a quadric of dimension `n` is `-((n - 1)(n - 2) / (2c)) g`, for
every Levi-Civita connection of the induced metric and in every signature. -/
theorem einsteinTensor_eq (hι : IsIsometricImmersion I 𝓘(ℝ, W) ∞ ι) (h : IsQuadricImmersion I n ι c)
    (hcov : cov.IsPseudoLeviCivitaConnection) (x : M) :
    cov.einsteinTensor x = (-(((finrank ℝ E : ℝ) - 1) * ((finrank ℝ E : ℝ) - 2) / (2 * c))) •
      PseudoInnerProductSpace.pseudoInnerSL := by
  rw [einsteinTensor_eq_smul_of_ricci_eq_smul (h.ricci_eq hι hcov x)]
  congr 1
  field_simp
  ring

/-- A quadric is an Einstein space in the sense of O'Neill, Exercise 3.21: constant curvature
`1 / c` gives `Ric = ((n - 1) / c) g` (O'Neill, Exercise 3.5). -/
theorem isEinstein (hι : IsIsometricImmersion I 𝓘(ℝ, W) ∞ ι) (h : IsQuadricImmersion I n ι c)
    (hcov : cov.IsPseudoLeviCivitaConnection) :
    cov.IsEinstein (c⁻¹ * ((finrank ℝ E : ℝ) - 1)) :=
  (h.hasConstantCurvature hι hcov).isEinstein

/-- The Einstein tensor of a quadric: in dimension `n` every Levi-Civita connection of the
induced metric satisfies `G + Λ g = 0` with `Λ = (n - 1)(n - 2) / (2c)`. -/
theorem isEinsteinVacuum (hι : IsIsometricImmersion I 𝓘(ℝ, W) ∞ ι) (h : IsQuadricImmersion I n ι c)
    (hcov : cov.IsPseudoLeviCivitaConnection) :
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

/-- The pseudosphere of `c` is an analytic quadric, through its inclusion. -/
theorem isQuadricImmersion_coe_pseudosphere :
    IsQuadricImmersion (𝓡 n) ω ((↑) : pseudosphere V c → V) c :=
  .of_injective contMDiff_coe_pseudosphere (NeZero.ne c) inner_coe_pseudosphere
    injective_mvfderiv_subtypeVal_pseudosphere
    (by rw [Fact.out (p := finrank ℝ V = n + 1), finrank_euclideanSpace_fin])

variable (V c n) in
/-- The metric of the pseudosphere `⟪v, v⟫ = c`, induced by its inclusion in `V`; it is the
global instance on the tangent spaces of `pseudosphere V c`. -/
@[expose] noncomputable def pseudosphere.metric :
    PseudoRiemannianMetric (𝓡 n) ∞ (pseudosphere V c) :=
  (isQuadricImmersion_coe_pseudosphere.of_le (m := ∞) le_top).metric

/-- The metric `pseudosphere.metric` on each tangent space of `pseudosphere V c`. -/
noncomputable instance pseudosphere.instPseudoInnerProductSpaceTangentSpace
    (x : pseudosphere V c) : PseudoInnerProductSpace ℝ (TangentSpace (𝓡 n) x) :=
  (pseudosphere.metric V c n).toPseudoInnerProductSpace x

/-- The metric of `pseudosphere V c` is smooth. -/
instance pseudosphere.instIsContMDiffPseudoRiemannianBundle :
    IsContMDiffPseudoRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : pseudosphere V c → Type _) :=
  ⟨(pseudosphere.metric V c n).pseudoInner, (pseudosphere.metric V c n).contMDiff, fun _ _ _ ↦ rfl⟩

section Isometric

attribute [local instance] tangentPseudoInnerProductSpace

/-- The inclusion of the pseudosphere is an isometric immersion. -/
theorem isIsometricImmersion_coe_pseudosphere :
    IsIsometricImmersion (𝓡 n) 𝓘(ℝ, V) ∞ ((⟨(↑), contMDiff_coe_pseudosphere⟩ :
      C^1⟮(𝓡 n), pseudosphere V c; 𝓘(ℝ, V), V⟯) : pseudosphere V c → V) :=
  (isQuadricImmersion_coe_pseudosphere.of_le (m := ∞) le_top).isIsometricImmersion_metric

end Isometric

/-- The index of a pseudosphere is `index V - [c < 0]`. -/
theorem index_coe_pseudosphere (x : pseudosphere V c) :
    index (𝓡 n) x = PseudoInnerProductSpace.index V - if c < 0 then 1 else 0 :=
  isQuadricImmersion_coe_pseudosphere.index_eq_sub isIsometricImmersion_coe_pseudosphere x

/-- The coindex of a pseudosphere is `coindex V - [0 < c]`. -/
theorem coindex_coe_pseudosphere (x : pseudosphere V c) :
    coindex (𝓡 n) x = PseudoInnerProductSpace.coindex V - if 0 < c then 1 else 0 :=
  isQuadricImmersion_coe_pseudosphere.coindex_eq_sub isIsometricImmersion_coe_pseudosphere x

/-- A pseudosphere of `c < 0` in a Lorentzian space is Lorentzian: in Minkowski space, de Sitter
space. -/
theorem isLorentzian_coe_pseudosphere_of_neg (hc : c < 0)
    (hV : PseudoInnerProductSpace.coindex V = 1) : IsLorentzian (𝓡 n) (pseudosphere V c) := by
  refine ⟨fun x ↦ ?_⟩
  rw [coindex_coe_pseudosphere, hV]
  simp [not_lt.mpr hc.le]

/-- A pseudosphere of `c > 0` in a space of coindex two is Lorentzian: anti-de Sitter space. -/
theorem isLorentzian_coe_pseudosphere_of_pos (hc : 0 < c)
    (hV : PseudoInnerProductSpace.coindex V = 2) : IsLorentzian (𝓡 n) (pseudosphere V c) := by
  refine ⟨fun x ↦ ?_⟩
  rw [coindex_coe_pseudosphere, hV]
  simp [hc]

/-- A pseudosphere of `c < 0` in a space of index one is Riemannian: the two-sheeted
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

/-- Scalar curvature of a pseudosphere: `scal = n (n - 1) / c`, for every Levi-Civita
connection. -/
theorem scalarCurvature_coe_pseudosphere (hcov : cov.IsPseudoLeviCivitaConnection)
    (x : pseudosphere V c) : cov.scalarCurvature x = n * (n - 1) / c := by
  simpa [finrank_euclideanSpace_fin] using isQuadricImmersion_coe_pseudosphere.scalarCurvature_eq
    isIsometricImmersion_coe_pseudosphere hcov x

/-- The Einstein tensor of a pseudosphere is `-((n - 1)(n - 2) / (2c)) g`. -/
theorem einsteinTensor_coe_pseudosphere (hcov : cov.IsPseudoLeviCivitaConnection)
    (x : pseudosphere V c) : cov.einsteinTensor x =
      (-(((n : ℝ) - 1) * ((n : ℝ) - 2) / (2 * c))) • PseudoInnerProductSpace.pseudoInnerSL := by
  simpa [finrank_euclideanSpace_fin] using isQuadricImmersion_coe_pseudosphere.einsteinTensor_eq
    isIsometricImmersion_coe_pseudosphere hcov x

/-- A pseudosphere satisfies `G + Λ g = 0` with `Λ = (n - 1)(n - 2) / (2c)`, for every
Levi-Civita connection. -/
theorem isEinsteinVacuum_coe_pseudosphere (hcov : cov.IsPseudoLeviCivitaConnection) :
    cov.IsEinsteinVacuum (((n : ℝ) - 1) * ((n : ℝ) - 2) / (2 * c)) := by
  simpa [finrank_euclideanSpace_fin] using isQuadricImmersion_coe_pseudosphere.isEinsteinVacuum
    isIsometricImmersion_coe_pseudosphere hcov

end General

/-- A pseudosphere has constant curvature `1 / c` (O'Neill, Proposition 4.29). -/
theorem hasConstantCurvature_pseudoLeviCivitaConnection_pseudosphere :
    (pseudoLeviCivitaConnection (𝓡 n) (pseudosphere V c)).HasConstantCurvature c⁻¹ :=
  isQuadricImmersion_coe_pseudosphere.hasConstantCurvature isIsometricImmersion_coe_pseudosphere
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection _)

/-- Scalar curvature of a pseudosphere: `scal = n (n - 1) / c`. -/
theorem scalarCurvature_pseudoLeviCivitaConnection_pseudosphere (x : pseudosphere V c) :
    (pseudoLeviCivitaConnection (𝓡 n) (pseudosphere V c)).scalarCurvature x = n * (n - 1) / c :=
  scalarCurvature_coe_pseudosphere (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection _) x

/-- The Einstein tensor of a pseudosphere is `-((n - 1)(n - 2) / (2c)) g`. -/
theorem einsteinTensor_pseudoLeviCivitaConnection_pseudosphere (x : pseudosphere V c) :
    (pseudoLeviCivitaConnection (𝓡 n) (pseudosphere V c)).einsteinTensor x =
      (-(((n : ℝ) - 1) * ((n : ℝ) - 2) / (2 * c))) • PseudoInnerProductSpace.pseudoInnerSL :=
  einsteinTensor_coe_pseudosphere (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection _) x

/-- A pseudosphere is an Einstein space, `Ric = ((n - 1) / c) g`. -/
theorem isEinstein_pseudoLeviCivitaConnection_pseudosphere :
    (pseudoLeviCivitaConnection (𝓡 n) (pseudosphere V c)).IsEinstein (c⁻¹ * ((n : ℝ) - 1)) := by
  simpa [finrank_euclideanSpace_fin] using isQuadricImmersion_coe_pseudosphere.isEinstein
    isIsometricImmersion_coe_pseudosphere
      (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection _)

/-- A pseudosphere satisfies `G + Λ g = 0` with `Λ = (n - 1)(n - 2) / (2c)`, for
`pseudoLeviCivitaConnection`. -/
theorem isEinsteinVacuum_pseudoLeviCivitaConnection_pseudosphere :
    (pseudoLeviCivitaConnection (𝓡 n) (pseudosphere V c)).IsEinsteinVacuum
      (((n : ℝ) - 1) * ((n : ℝ) - 2) / (2 * c)) :=
  isEinsteinVacuum_coe_pseudosphere (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection _)

/-- A sheet of a pseudosphere is Einstein: the open subset `{x | ⟪x, e⟫ < 0}` of the
pseudosphere of `c` is a quadric (`IsQuadricImmersion.restrict`), so it satisfies `G + Λ g = 0`
with `Λ = (n - 1)(n - 2) / (2c)`, for every Levi-Civita connection, every `c ≠ 0`, every `e`
and every signature. In `F × ℝ`, of index one, with `c < 0` the sheet is hyperbolic space
(`index_hyperbolic`). -/
theorem isEinsteinVacuum_pseudosphere_sheet (e : V) :
    letI := (isQuadricImmersion_coe_pseudosphere (V := V) (c := c) (n := n)).restrict
      (pseudosphere.sheet e) |>.of_le (m := ∞) le_top |>.metric |>.toPseudoInnerProductSpace
    ∀ {cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n))
        (TangentSpace (𝓡 n) : pseudosphere.sheet (c := c) e → Type _)}
      [ContMDiffCovariantDerivative cov 1],
      cov.IsPseudoLeviCivitaConnection →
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

/-- de Sitter space is Lorentzian: the pseudosphere of `c < 0` in Minkowski space `ℝ × F`. -/
theorem isLorentzian_deSitter [FiniteDimensional ℝ F] [Fact (finrank ℝ (ℝ × F) = n + 1)]
    (hc : c < 0) : IsLorentzian (𝓡 n) (pseudosphere (ℝ × F) c) :=
  isLorentzian_coe_pseudosphere_of_neg hc (by rw [coindex_prodDiff, finrank_self])

/-- Anti-de Sitter space is Lorentzian: the pseudosphere of `c > 0` in `F × G`, of coindex
`finrank F = 2`. -/
theorem isLorentzian_antiDeSitter [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    [Fact (finrank ℝ (F × G) = n + 1)] (hF : finrank ℝ F = 2) (hc : 0 < c) :
    IsLorentzian (𝓡 n) (pseudosphere (F × G) c) :=
  isLorentzian_coe_pseudosphere_of_pos hc (by rw [coindex_prodDiff, hF])

variable [Fact (finrank ℝ (F × ℝ) = n + 1)] (e : F × ℝ)

/-- Hyperbolic space is Riemannian: a sheet `{x | ⟪x, e⟫ < 0}` of the pseudosphere of `c < 0`
in `F × ℝ`, of index one, with the metric induced through `F × ℝ`. -/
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

end Spacetimes

/-! ### Round spheres -/

section Sphere

open CovariantDerivative

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}
  [Fact (finrank ℝ V = n + 1)]

/-- The round `n`-sphere of radius `a` is Einstein: every Levi-Civita connection of its
metric satisfies `G + Λ g = 0` with `Λ = (n - 1)(n - 2) / (2a²)`. -/
theorem isEinsteinVacuum_smul_coe_sphere {a : ℝ} (ha : a ≠ 0) :
    letI := (isQuadricImmersion_smul_coe_sphere (V := V) (n := n) ha).metric
      |>.toPseudoInnerProductSpace
    ∀ {cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n))
        (TangentSpace (𝓡 n) : Metric.sphere (0 : V) 1 → Type _)}
      [ContMDiffCovariantDerivative cov 1],
      cov.IsPseudoLeviCivitaConnection →
        cov.IsEinsteinVacuum (((n : ℝ) - 1) * ((n : ℝ) - 2) / (2 * a ^ 2)) := by
  let h := isQuadricImmersion_smul_coe_sphere (V := V) (n := n) ha
  let _ := h.metric.toPseudoInnerProductSpace
  intro cov _ hcov
  simpa [finrank_euclideanSpace_fin] using h.isEinsteinVacuum h.isIsometricImmersion_metric hcov

/-- The round unit `n`-sphere is an Einstein space, `Ric = (n - 1) g`. -/
theorem isEinstein_pseudoLeviCivitaConnection_sphere :
    (pseudoLeviCivitaConnection (𝓡 n) (Metric.sphere (0 : V) 1)).IsEinstein ((n : ℝ) - 1) := by
  simpa [finrank_euclideanSpace_fin] using isQuadricImmersion_coe_sphere.isEinstein
    isIsometricImmersion_coe_sphere (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection _)

/-- The round unit `n`-sphere satisfies `G + Λ g = 0` with `Λ = (n - 1)(n - 2) / 2`, for
`pseudoLeviCivitaConnection`. -/
theorem isEinsteinVacuum_pseudoLeviCivitaConnection_sphere :
    (pseudoLeviCivitaConnection (𝓡 n) (Metric.sphere (0 : V) 1)).IsEinsteinVacuum
      (((n : ℝ) - 1) * ((n : ℝ) - 2) / 2) := by
  simpa [finrank_euclideanSpace_fin] using isQuadricImmersion_coe_sphere.isEinsteinVacuum
    isIsometricImmersion_coe_sphere (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection _)

end Sphere

end PseudoRiemannian
