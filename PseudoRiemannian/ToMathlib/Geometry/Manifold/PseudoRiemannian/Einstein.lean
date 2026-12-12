/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ContractedBianchi
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Surface
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.TrivialTangent
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.RicciSymmetry

/-!
# The Einstein tensor and Einstein's equation

The Einstein tensor `G = Ric - (scal / 2) g` of a connection `∇` on the tangent bundle of a
pseudo-Riemannian manifold is a field of bilinear forms of the same type as `ricci`.
`CovariantDerivative.SatisfiesEinstein Λ κ T` is the equation `G^∇ + Λ g = κ T` of the
connection, for a field `T` of bilinear forms, a cosmological constant `Λ` and a coupling `κ`
(`κ = 8πG` in physical units). For a Levi-Civita connection it is Einstein's equation of the
metric (`IsPseudoLeviCivitaConnection.satisfiesEinstein_iff`); for other connections it is not, and
a flat connection solves the vacuum equation with `Λ = 0` whatever the metric
(`isEinsteinVacuum_zero_of_curvatureTensor_eq_zero`).

In every signature, `G` is symmetric and divergence-free for a torsion-free metric connection,
so every solution with `κ ≠ 0` has divergence-free `T`; outside dimension two `G` and `Ric`
determine each other by trace reversal; `G` vanishes in dimension two; and Einstein connections
and connections of constant curvature `K` solve the vacuum equation, the latter with
`Λ = (n - 1)(n - 2)K / 2`.

## Main definitions

* `CovariantDerivative.einsteinTensor`: `G = Ric - (scal / 2) g`.
* `CovariantDerivative.SatisfiesEinstein`: the equation `G^∇ + Λ g = κ T` of a connection.
* `CovariantDerivative.IsEinsteinVacuum`: the vacuum equation `G + Λ g = 0`, the abbreviation
  `SatisfiesEinstein Λ 1 0`.
* `CovariantDerivative.IsEinstein`: the Einstein condition `Ric = c g` (O'Neill, Exercise 3.21).

## Main statements

* `CovariantDerivative.scalarCurvature_eq_metricTrace`, `metricTrace_einsteinTensor`:
  `scal = tr_g Ric` and `tr_g G = (1 - n / 2) scal`.
* `CovariantDerivative.IsPseudoMetricCompatible.einsteinTensor_comm`: `G` is symmetric for a
  torsion-free metric connection (O'Neill, Lemma 12.2(1)).
* `CovariantDerivative.divergenceBilin_einsteinTensor`: `div G = 0`, the twice-contracted
  **Bianchi identity** (O'Neill, Lemma 12.2(1)).
* `CovariantDerivative.SatisfiesEinstein.divergenceBilin_eq_zero`: a solution with `κ ≠ 0` has
  `div T = 0`.
* `CovariantDerivative.ricci_eq_einsteinTensor_sub`: trace reversal,
  `Ric = G - (tr_g G / (n - 2)) g` for `n ≠ 2` (O'Neill, Lemma 12.2(2), for `n = 4`).
* `CovariantDerivative.satisfiesEinstein_iff_ricci_eq`: the trace-reversed field equation.
* `CovariantDerivative.isEinsteinVacuum_iff_isEinstein`: for `n ≠ 2` the vacuum equation is the
  Einstein condition `Ric = (2Λ / (n - 2)) g`.
* `CovariantDerivative.satisfiesEinstein_zero_coupling_iff`: at `κ = 0` the equation is the
  vacuum equation, for every `T`.
* `CovariantDerivative.satisfiesEinstein_smul_innerSL_iff`: a source `c g` shifts `Λ` to
  `Λ - κ c`.
* `CovariantDerivative.satisfiesEinstein_congr`: the equation depends on the connection only
  through its curvature tensor.
* `CovariantDerivative.HasConstantCurvature.isEinsteinVacuum`,
  `HasConstantCurvature.isEinstein`: constant curvature `K` gives
  `G + ((n - 1)(n - 2)K / 2) g = 0` and `Ric = (n - 1) K g`.
* `CovariantDerivative.IsEinstein.isEinsteinVacuum`: Einstein connections solve the vacuum
  equation with `Λ = (n - 2) c / 2`.
* `CovariantDerivative.IsPseudoMetricCompatible.einsteinTensor_eq_zero_of_finrank_eq_two`: `G = 0`
  in dimension two.

## Conventions

The curvature tensor is `R(X, Y) = ∇_X ∇_Y - ∇_Y ∇_X - ∇_[X,Y]`, the negative of O'Neill's
(O'Neill, Lemma 3.35); Ricci and scalar curvature equal O'Neill's (Definitions 3.51 and 3.53,
Remark 3.55). So `G` is O'Neill's Einstein gravitational tensor (Definition 12.1), and `G = κ T`
with `Λ = 0` and `κ = 8π`, in geometrized units, is his Einstein equation (12.3). A Lorentzian
metric has index one, signature `(-, +, …, +)` (`PseudoRiemannian.IsLorentzian`);
`PseudoRiemannian.negMetric` transports the equation to `(+, -, …, -)`
(`CovariantDerivative.satisfiesEinstein_negMetric_iff`).

## Implementation notes

Neither half of the Levi-Civita condition can be dropped from the reading of `SatisfiesEinstein` as
Einstein's equation: for the metric `e^{2a} η` on a vector space of dimension `≥ 3`, `a ≠ 0`,
which solves the vacuum equation for no `Λ`, the flat coordinate connection (torsion-free) and the
flat Weitzenböck connection `d + a ⊗ id` (metric) both solve it with `Λ = 0`
(`EinsteinCountermodelsTest.isEinsteinVacuum_trivialTangent_and_not_satisfiesEinstein`,
`EinsteinCountermodelsTest.isEinsteinVacuum_weitzenboeck_and_not_satisfiesEinstein`).

## References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Chapters 3 and 12.
* Arthur L. Besse, *Einstein Manifolds*, Springer (1987).

## Tags

Einstein tensor, Einstein equation, Einstein manifold, cosmological constant, Bianchi identity
-/

public section

open Bundle FiberBundle Filter Set
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov 1]

@[expose] public section

/-- The _Einstein tensor_ `G = Ric - (scal / 2) g` (O'Neill, Definition 12.1), a field of
bilinear forms of the same type as `ricci`. -/
noncomputable def einsteinTensor (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  cov.ricci x - ((cov.scalarCurvature x / 2) • PseudoInnerProductSpace.innerSL :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)

/-- The equation `G^∇ + Λ g = κ T` of a connection `∇`, for a field `T` of bilinear forms
(the stress-energy tensor), a cosmological constant `Λ` and a coupling `κ` (`κ = 8πG` in physical
units). For a Levi-Civita connection it is _Einstein's equation_ (O'Neill 12.3, with `Λ`), the
metric-level `PseudoRiemannian.SatisfiesEinstein`
(`IsPseudoLeviCivitaConnection.satisfiesEinstein_iff`). For other connections it is an equation on
the connection, which a flat connection satisfies with `Λ = 0` and `T = 0` whatever the metric
(`isEinsteinVacuum_zero_of_curvatureTensor_eq_zero`). -/
def SatisfiesEinstein (Λ κ : ℝ)
    (T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : Prop :=
  ∀ x : M, cov.einsteinTensor x +
    (Λ • PseudoInnerProductSpace.innerSL : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) =
      κ • T x

/-- The _vacuum equation_ `G^∇ + Λ g = 0` of a connection, with cosmological constant `Λ`: the
connection's equation without matter. For the metric this is the case of a Levi-Civita connection
(`IsPseudoLeviCivitaConnection.isEinsteinVacuum_iff_satisfiesEinstein`). It is an abbreviation, so
every theorem about `SatisfiesEinstein` applies to it. The coupling multiplies the zero source and
plays no role (`isEinsteinVacuum_iff_satisfiesEinstein_zero`); the abbreviation fixes `κ = 1`.
Outside dimension two the vacuum equation is the Einstein condition `Ric = (2Λ / (n - 2)) g`
(`isEinsteinVacuum_iff_isEinstein`); in dimension two it forces `Λ = 0` and says nothing about
the metric. -/
abbrev IsEinsteinVacuum (Λ : ℝ) : Prop :=
  cov.SatisfiesEinstein Λ 1 0

/-- An _Einstein connection_ with Einstein constant `c` (O'Neill, Exercise 3.21; Besse,
*Einstein Manifolds*, Definition 1.95): `Ric = c g` everywhere, for a constant `c`. For the
Levi-Civita connection this is an Einstein metric; spaces of constant curvature `K` are Einstein
with `c = (n - 1) K` (`HasConstantCurvature.isEinstein`). It is the geometric reading of the vacuum
equation (`isEinsteinVacuum_iff_isEinstein`), which it implies in every dimension
(`IsEinstein.isEinsteinVacuum`). -/
def IsEinstein (c : ℝ) : Prop :=
  ∀ x : M, cov.ricci x = c • PseudoInnerProductSpace.innerSL

end

variable {cov}

@[simp]
theorem einsteinTensor_apply (x : M) (u v : TangentSpace I x) :
    cov.einsteinTensor x u v = cov.ricci x u v - cov.scalarCurvature x / 2 * inner ℝ u v := by
  have h := PseudoInnerProductSpace.innerSL_apply (𝕜 := ℝ) u v
  simp only [einsteinTensor, sub_apply, smul_apply, smul_eq_mul]
  rw [← h]

/-- Scalar curvature is the metric trace of Ricci. -/
theorem scalarCurvature_eq_metricTrace (x : M) :
    cov.scalarCurvature x = PseudoInnerProductSpace.metricTrace (cov.ricci x) :=
  rfl

/-- The metric trace of the Einstein tensor is `(1 - n / 2) scal`. -/
theorem metricTrace_einsteinTensor (x : M) :
    PseudoInnerProductSpace.metricTrace (cov.einsteinTensor x) =
      (1 - (Module.finrank ℝ E : ℝ) / 2) * cov.scalarCurvature x := by
  rw [einsteinTensor, PseudoInnerProductSpace.metricTrace_sub,
    PseudoInnerProductSpace.metricTrace_smul, PseudoInnerProductSpace.metricTrace_innerSL,
    ← scalarCurvature_eq_metricTrace]
  change _ - _ * (Module.finrank ℝ E : ℝ) = _
  ring

/-- Einstein's equation without matter is `G + Λ g = 0`, for every coupling. -/
theorem satisfiesEinstein_zero_iff {Λ κ : ℝ} :
    cov.SatisfiesEinstein Λ κ 0 ↔ ∀ x : M, cov.einsteinTensor x +
      (Λ • PseudoInnerProductSpace.innerSL : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) =
        0 :=
  forall_congr' fun x ↦ by
    have h0 : (κ • 0 : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) = 0 := by
      ext a b
      simp
    rw [Pi.zero_apply, h0]

/-- The vacuum equation is `G + Λ g = 0`. -/
theorem isEinsteinVacuum_iff {Λ : ℝ} :
    cov.IsEinsteinVacuum Λ ↔ ∀ x : M, cov.einsteinTensor x +
      (Λ • PseudoInnerProductSpace.innerSL : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) =
        0 :=
  satisfiesEinstein_zero_iff

/-- The vacuum equation is Einstein's equation without matter, at every coupling. -/
theorem isEinsteinVacuum_iff_satisfiesEinstein_zero (Λ κ : ℝ) :
    cov.IsEinsteinVacuum Λ ↔ cov.SatisfiesEinstein Λ κ 0 := by
  rw [isEinsteinVacuum_iff, satisfiesEinstein_zero_iff]

/-- At `κ = 0` the equation is the vacuum equation, whatever the field `T`: no conservation
law follows from it (`SatisfiesEinstein.divergenceBilin_eq_zero` takes `κ ≠ 0`). -/
theorem satisfiesEinstein_zero_coupling_iff {Λ : ℝ}
    {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} :
    cov.SatisfiesEinstein Λ 0 T ↔ cov.IsEinsteinVacuum Λ :=
  (forall_congr' fun x ↦ by
    have h0 : ((0 : ℝ) • T x : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) = 0 := by
      ext a b
      simp
    rw [h0]).trans isEinsteinVacuum_iff.symm

/-- A source proportional to the metric shifts `Λ`: `G + Λ g = κ (c g)` is the vacuum equation
`G + (Λ - κ c) g = 0`. With `c = -ρ` this is vacuum energy of density `ρ`. -/
theorem satisfiesEinstein_smul_innerSL_iff {Λ κ c : ℝ} :
    cov.SatisfiesEinstein Λ κ (fun x ↦ (c • PseudoInnerProductSpace.innerSL :
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) ↔
      cov.IsEinsteinVacuum (Λ - κ * c) := by
  rw [isEinsteinVacuum_iff]
  refine forall_congr' fun x ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> ext a b <;>
    have h' := congrArg (fun L ↦ L a b) h <;>
    simp only [add_apply, smul_apply, smul_eq_mul, zero_apply] at h' ⊢ <;>
    linear_combination h'

/-- The Einstein tensor depends on the connection only through its curvature tensor. -/
theorem einsteinTensor_congr {cov' : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov' 1] (hR : cov.curvatureTensor = cov'.curvatureTensor) :
    cov.einsteinTensor = cov'.einsteinTensor := by
  funext x
  rw [einsteinTensor, einsteinTensor, ricci_congr hR, scalarCurvature_congr hR]

/-- The equation `G^∇ + Λ g = κ T` depends on the connection only through its curvature
tensor. -/
theorem satisfiesEinstein_congr {cov' : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov' 1] (hR : cov.curvatureTensor = cov'.curvatureTensor)
    {Λ κ : ℝ} {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} :
    cov.SatisfiesEinstein Λ κ T ↔ cov'.SatisfiesEinstein Λ κ T := by
  unfold SatisfiesEinstein
  rw [einsteinTensor_congr hR]

/-- A metric form of Ricci gives the Einstein tensor pointwise. -/
theorem einsteinTensor_eq_smul_of_ricci_eq_smul {x : M} {c : ℝ}
    (hRic : cov.ricci x = c • PseudoInnerProductSpace.innerSL) :
    cov.einsteinTensor x = ((c - c * Module.finrank ℝ E / 2) • PseudoInnerProductSpace.innerSL :
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) := by
  have hs := cov.scalarCurvature_eq_mul_finrank hRic
  ext u v
  have hr := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ L u v) hRic
  beta_reduce at hr
  rw [einsteinTensor_apply, hr, hs]
  simp only [smul_apply, smul_eq_mul]
  rw [← PseudoInnerProductSpace.innerSL_apply (𝕜 := ℝ) u v]
  ring

/-- Constant curvature gives an Einstein metric: if `R(u, v)w = K (g(v, w)u - g(u, w)v)` at a
point, then `G + ((n - 1)(n - 2)K / 2) g = 0` there, in every signature. -/
theorem HasConstantCurvatureAt.einsteinTensor_add_smul {x : M} {K : ℝ}
    (h : cov.HasConstantCurvatureAt K x) :
    cov.einsteinTensor x + ((((Module.finrank ℝ E : ℝ) - 1) * ((Module.finrank ℝ E : ℝ) - 2) *
      K / 2) • PseudoInnerProductSpace.innerSL :
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) = 0 := by
  rw [einsteinTensor_eq_smul_of_ricci_eq_smul h.ricci_eq]
  ext u v
  simp
  ring

/-- Spaces of constant curvature are Einstein, with cosmological constant
`(n - 1)(n - 2)K / 2`. For a Levi-Civita connection this is the vacuum Einstein equation of the
metric (`IsPseudoLeviCivitaConnection.isEinsteinVacuum_iff_satisfiesEinstein`). -/
theorem HasConstantCurvature.isEinsteinVacuum {K : ℝ} (h : cov.HasConstantCurvature K) :
    cov.IsEinsteinVacuum
      (((Module.finrank ℝ E : ℝ) - 1) * ((Module.finrank ℝ E : ℝ) - 2) * K / 2) :=
  isEinsteinVacuum_iff.2 fun x ↦ (h x).einsteinTensor_add_smul

/-- Spaces of constant curvature `K` are Einstein spaces, `Ric = (n - 1) K g`. -/
theorem HasConstantCurvature.isEinstein {K : ℝ} (h : cov.HasConstantCurvature K) :
    cov.IsEinstein (K * ((Module.finrank ℝ E : ℝ) - 1)) :=
  fun x ↦ (h x).ricci_eq

/-- The Einstein tensor of an Einstein connection is `(1 - n / 2) c g`. -/
theorem IsEinstein.einsteinTensor_eq {c : ℝ} (h : cov.IsEinstein c) (x : M) :
    cov.einsteinTensor x = ((c - c * Module.finrank ℝ E / 2) • PseudoInnerProductSpace.innerSL :
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  einsteinTensor_eq_smul_of_ricci_eq_smul (h x)

/-- The scalar curvature of an Einstein connection is the constant `n c`. -/
theorem IsEinstein.scalarCurvature_eq {c : ℝ} (h : cov.IsEinstein c) (x : M) :
    cov.scalarCurvature x = c * Module.finrank ℝ E :=
  cov.scalarCurvature_eq_mul_finrank (h x)

/-- Einstein connections solve the vacuum equation with `Λ = (n - 2) c / 2`, in every
dimension. -/
theorem IsEinstein.isEinsteinVacuum {c : ℝ} (h : cov.IsEinstein c) :
    cov.IsEinsteinVacuum (((Module.finrank ℝ E : ℝ) - 2) * c / 2) :=
  isEinsteinVacuum_iff.2 fun x ↦ by
    rw [h.einsteinTensor_eq x]
    ext u v
    simp only [add_apply, smul_apply, zero_apply, smul_eq_mul]
    ring

/-- Flat connections have zero Einstein tensor, for every metric. When the flat connection is
Levi-Civita, this is the Einstein tensor of the metric. -/
theorem einsteinTensor_eq_zero_of_curvatureTensor_eq_zero {x : M}
    (hR : cov.curvatureTensor x = 0) : cov.einsteinTensor x = 0 := by
  ext u v
  rw [einsteinTensor_apply, cov.ricci_eq_zero_of_curvatureTensor_eq_zero hR,
    cov.scalarCurvature_eq_zero_of_curvatureTensor_eq_zero hR]
  simp

/-- A flat connection solves the connection-level vacuum equation with `Λ = 0`, for every
metric. When the flat connection is Levi-Civita, this gives the metric's vacuum equation
(pseudo-Euclidean spaces, `isEinsteinVacuum_trivialTangent`). -/
theorem isEinsteinVacuum_zero_of_curvatureTensor_eq_zero
    (hR : ∀ x, cov.curvatureTensor x = 0) : cov.IsEinsteinVacuum 0 :=
  isEinsteinVacuum_iff.2 fun x ↦ by
    rw [einsteinTensor_eq_zero_of_curvatureTensor_eq_zero (hR x)]
    ext u v
    simp

/-- A flat connection solves the vacuum equation only with `Λ = 0`, at any point with a
nonzero tangent vector: its Einstein tensor vanishes there, and `Λ g ≠ 0` for `Λ ≠ 0`. -/
theorem eq_zero_of_isEinsteinVacuum_of_curvatureTensor_eq_zero {Λ : ℝ}
    (h : cov.IsEinsteinVacuum Λ) {x : M} (hR : cov.curvatureTensor x = 0)
    {v : TangentSpace I x} (hv : v ≠ 0) : Λ = 0 := by
  have hG := isEinsteinVacuum_iff.1 h x
  rw [einsteinTensor_eq_zero_of_curvatureTensor_eq_zero hR] at hG
  by_contra hΛ
  refine hv (PseudoInnerProductSpace.eq_zero_of_inner_eq_zero (𝕜 := ℝ) fun w ↦ ?_)
  have hvw := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ L v w) hG
  beta_reduce at hvw
  rw [add_apply, add_apply] at hvw
  simp only [smul_apply, smul_eq_mul, zero_apply] at hvw
  rw [PseudoInnerProductSpace.innerSL_apply, zero_add] at hvw
  exact (mul_eq_zero.1 hvw).resolve_left hΛ

/-- The vacuum equation is the Einstein condition outside dimension two: `G + Λ g = 0` if
and only if `Ric = (2Λ / (n - 2)) g`. -/
theorem isEinsteinVacuum_iff_isEinstein {Λ : ℝ} (hn : Module.finrank ℝ E ≠ 2) :
    cov.IsEinsteinVacuum Λ ↔ cov.IsEinstein (2 * Λ / ((Module.finrank ℝ E : ℝ) - 2)) := by
  have hn' : (Module.finrank ℝ E : ℝ) - 2 ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast hn
  rw [isEinsteinVacuum_iff]
  refine forall_congr' fun x ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hRic : cov.ricci x = (cov.scalarCurvature x / 2 - Λ) •
        (PseudoInnerProductSpace.innerSL : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) := by
      ext u v
      have h' := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ L u v) h
      beta_reduce at h'
      rw [add_apply, add_apply, einsteinTensor_apply] at h'
      simp only [smul_apply, smul_eq_mul, zero_apply] at h' ⊢
      rw [← PseudoInnerProductSpace.innerSL_apply (𝕜 := ℝ) u v] at h'
      linear_combination h'
    have hs := cov.scalarCurvature_eq_mul_finrank hRic
    have hc : cov.scalarCurvature x / 2 - Λ = 2 * Λ / ((Module.finrank ℝ E : ℝ) - 2) := by
      field_simp
      linear_combination (-2 : ℝ) * hs
    rw [hRic, hc]
  · rw [einsteinTensor_eq_smul_of_ricci_eq_smul h]
    ext u v
    simp only [add_apply, smul_apply, smul_eq_mul, zero_apply]
    field_simp
    ring

/-- The Ricci form of an Einstein connection is `c g`, in every dimension. -/
theorem IsEinstein.ricci_apply {c : ℝ} (h : cov.IsEinstein c) (x : M) (u v : TangentSpace I x) :
    cov.ricci x u v = c * inner ℝ u v := by
  rw [h x, smul_apply, smul_apply, smul_eq_mul, PseudoInnerProductSpace.innerSL_apply]

/-- The Ricci form of a vacuum connection is `(2Λ / (n - 2)) g` outside dimension two. -/
theorem IsEinsteinVacuum.ricci_apply {Λ : ℝ} (h : cov.IsEinsteinVacuum Λ)
    (hn : Module.finrank ℝ E ≠ 2) (x : M) (u v : TangentSpace I x) :
    cov.ricci x u v = 2 * Λ / ((Module.finrank ℝ E : ℝ) - 2) * inner ℝ u v :=
  ((isEinsteinVacuum_iff_isEinstein hn).1 h).ricci_apply x u v

/-- Trace reversal (O'Neill, Lemma 12.2(2) for `n = 4`): outside dimension two the Einstein
tensor determines Ricci, `Ric = G - (tr_g G / (n - 2)) g`, since `tr_g G = (1 - n / 2) scal`. -/
theorem ricci_eq_einsteinTensor_sub (hn : Module.finrank ℝ E ≠ 2) (x : M) :
    cov.ricci x = cov.einsteinTensor x -
      ((PseudoInnerProductSpace.metricTrace (cov.einsteinTensor x) /
        ((Module.finrank ℝ E : ℝ) - 2)) • PseudoInnerProductSpace.innerSL :
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) := by
  have hn' : (Module.finrank ℝ E : ℝ) - 2 ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast hn
  rw [metricTrace_einsteinTensor]
  ext u v
  simp only [sub_apply, smul_apply, smul_eq_mul, einsteinTensor_apply]
  rw [← PseudoInnerProductSpace.innerSL_apply (𝕜 := ℝ) u v]
  field_simp
  ring

/-- The trace-reversed field equation: outside dimension two, `G + Λ g = κ T` holds exactly
when `Ric = κ (T - (tr_g T / (n - 2)) g) + (2Λ / (n - 2)) g`; in dimension four,
`Ric = κ (T - (tr_g T / 2) g) + Λ g`. The case `T = 0` is `isEinsteinVacuum_iff_isEinstein`. -/
theorem satisfiesEinstein_iff_ricci_eq {Λ κ : ℝ}
    {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hn : Module.finrank ℝ E ≠ 2) :
    cov.SatisfiesEinstein Λ κ T ↔ ∀ x, cov.ricci x =
      κ • (T x - ((PseudoInnerProductSpace.metricTrace (T x) /
          ((Module.finrank ℝ E : ℝ) - 2)) • PseudoInnerProductSpace.innerSL :
            TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) +
        ((2 * Λ / ((Module.finrank ℝ E : ℝ) - 2)) • PseudoInnerProductSpace.innerSL :
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) := by
  have hn' : (Module.finrank ℝ E : ℝ) - 2 ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast hn
  have hdim (x : M) : (Module.finrank ℝ (TangentSpace I x) : ℝ) = Module.finrank ℝ E := rfl
  refine forall_congr' fun x ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · -- the trace of the equation determines scalar curvature
    have htr := congrArg PseudoInnerProductSpace.metricTrace h
    rw [PseudoInnerProductSpace.metricTrace_add, PseudoInnerProductSpace.metricTrace_smul,
      PseudoInnerProductSpace.metricTrace_smul, PseudoInnerProductSpace.metricTrace_innerSL,
      metricTrace_einsteinTensor, hdim] at htr
    have hS : cov.scalarCurvature x = 2 * (Module.finrank ℝ E * Λ -
        κ * PseudoInnerProductSpace.metricTrace (T x)) / ((Module.finrank ℝ E : ℝ) - 2) := by
      field_simp
      linarith
    ext u v
    have h' := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ L u v) h
    simp only [add_apply, smul_apply, smul_eq_mul, einsteinTensor_apply] at h'
    rw [PseudoInnerProductSpace.innerSL_apply] at h'
    have hR : cov.ricci x u v = κ * T x u v + cov.scalarCurvature x / 2 * inner ℝ u v -
        Λ * inner ℝ u v := by
      linarith
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
    rw [PseudoInnerProductSpace.innerSL_apply, hR, hS]
    field_simp
    ring
  · -- the trace of the trace-reversed equation determines scalar curvature
    have hS : cov.scalarCurvature x = 2 * (Module.finrank ℝ E * Λ -
        κ * PseudoInnerProductSpace.metricTrace (T x)) / ((Module.finrank ℝ E : ℝ) - 2) := by
      rw [scalarCurvature_eq_metricTrace, h, PseudoInnerProductSpace.metricTrace_add,
        PseudoInnerProductSpace.metricTrace_smul, PseudoInnerProductSpace.metricTrace_sub,
        PseudoInnerProductSpace.metricTrace_smul, PseudoInnerProductSpace.metricTrace_smul,
        PseudoInnerProductSpace.metricTrace_innerSL, hdim]
      field_simp
      ring
    ext u v
    have h' := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ L u v) h
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul] at h'
    rw [PseudoInnerProductSpace.innerSL_apply] at h'
    simp only [add_apply, smul_apply, smul_eq_mul, einsteinTensor_apply]
    rw [PseudoInnerProductSpace.innerSL_apply, h', hS]
    field_simp
    ring

end Definitions

section Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]

/-- The Einstein tensor vanishes in dimension two, for every metric connection and every
signature: Ricci is `(scal / 2) g`. -/
theorem IsPseudoMetricCompatible.einsteinTensor_eq_zero_of_finrank_eq_two
    (hcov : cov.IsPseudoMetricCompatible) (hdim : Module.finrank ℝ E = 2) (x : M) :
    cov.einsteinTensor x = 0 := by
  rw [einsteinTensor_eq_smul_of_ricci_eq_smul (hcov.ricci_eq_smul_of_finrank_eq_two hdim x),
    hdim]
  ext u v
  simp

/-- In dimension two every metric connection solves the vacuum equation with `Λ = 0`, and no
other: Einstein's equation carries no dynamics. -/
theorem IsPseudoMetricCompatible.isEinsteinVacuum_zero_of_finrank_eq_two
    (hcov : cov.IsPseudoMetricCompatible) (hdim : Module.finrank ℝ E = 2) :
    cov.IsEinsteinVacuum 0 :=
  isEinsteinVacuum_iff.2 fun x ↦ by
    rw [hcov.einsteinTensor_eq_zero_of_finrank_eq_two hdim x]
    ext u v
    simp

end Surface

section Symmetry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 3 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]

/-- The Einstein tensor is symmetric for a torsion-free metric connection, in every signature
(O'Neill, Lemma 12.2(1)): Ricci and the metric are. -/
theorem IsPseudoMetricCompatible.einsteinTensor_comm (hcov : cov.IsPseudoMetricCompatible)
    (ht : cov.torsion = 0) (x : M) (u v : TangentSpace I x) :
    cov.einsteinTensor x u v = cov.einsteinTensor x v u := by
  rw [einsteinTensor_apply, einsteinTensor_apply, hcov.ricci_symm ht x u v,
    PseudoInnerProductSpace.inner_comm u v]

end Symmetry

section Divergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 4 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 2]

/-- The Einstein tensor is divergence-free for a torsion-free metric connection, in every
signature: the twice-contracted second Bianchi identity. -/
theorem divergenceBilin_einsteinTensor (hcov : cov.IsPseudoMetricCompatible) (ht : cov.torsion = 0)
    (x : M) : cov.divergenceBilin cov.einsteinTensor x = 0 :=
  hcov.divergenceBilin_ricci_sub_scalarCurvature_smul ht x

/-- The Einstein tensor of a `C²` connection is a differentiable field of bilinear forms. -/
theorem mdifferentiableAt_einsteinTensor (x : M) :
    MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y
      (cov.einsteinTensor y)) x := by
  have hRic := (cov.contMDiff_ricci x).mdifferentiableAt one_ne_zero
  have he : (fun y ↦ cov.scalarCurvature y / 2) = (2 : ℝ)⁻¹ • cov.scalarCurvature := by
    funext y
    simp [div_eq_inv_mul]
  have hs : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ cov.scalarCurvature y / 2) x := by
    rw [he]
    exact (cov.mdifferentiableAt_scalarCurvature x).const_smul _
  exact mdifferentiableAt_sub_section hRic (hs.smul_section (mdifferentiableAt_innerSL x))

/-- Matter is conserved: a solution of Einstein's equation with nonzero coupling has a
divergence-free stress-energy tensor. Nothing is assumed of `T`; its regularity is forced by the
equation. -/
theorem SatisfiesEinstein.divergenceBilin_eq_zero (hcov : cov.IsPseudoMetricCompatible)
    (ht : cov.torsion = 0) {Λ κ : ℝ}
    {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (h : cov.SatisfiesEinstein Λ κ T) (hκ : κ ≠ 0) (x : M) :
    cov.divergenceBilin T x = 0 := by
  have hT : T = κ⁻¹ • (cov.einsteinTensor + (fun _ : M ↦ Λ) • fun y ↦
      (PseudoInnerProductSpace.innerSL : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)) := by
    funext y
    rw [Pi.smul_apply, Pi.add_apply, Pi.smul_apply', h y, smul_smul, inv_mul_cancel₀ hκ,
      one_smul]
  have hG := mdifferentiableAt_einsteinTensor (cov := cov) x
  have hg : MDifferentiableAt I 𝓘(ℝ) (fun _ : M ↦ Λ) x := mdifferentiableAt_const
  have hΛ := hg.smul_section (mdifferentiableAt_innerSL (I := I) x)
  have hdg : cov.divergenceBilin ((fun _ : M ↦ Λ) • fun y ↦ (PseudoInnerProductSpace.innerSL :
      TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)) x = 0 := by
    have := hcov.divergenceBilin_smul_innerSL hg
    rw [mvfderiv_const] at this
    exact this
  rw [hT, divergenceBilin_const_smul _ (mdifferentiableAt_add_section hG hΛ),
    divergenceBilin_add hG hΛ, divergenceBilin_einsteinTensor hcov ht, hdg, add_zero, smul_zero]

end Divergence

end CovariantDerivative
