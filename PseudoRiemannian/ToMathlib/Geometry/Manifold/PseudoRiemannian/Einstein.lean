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

The Einstein tensor `G = Ric - (scal / 2) g` of a connection on the tangent bundle of a
pseudo-Riemannian manifold is a field of continuous bilinear forms of the same type as `ricci`.
`CovariantDerivative.SatisfiesEinstein Λ κ T` is the equation `G^∇ + Λ g = κ T` **of the
connection** `∇`, for a field `T` of bilinear forms, cosmological constant `Λ` and coupling `κ`
(`8πG` in physical units); the vacuum equation is the case `T = 0`. It depends on `∇` only through
its curvature tensor (`satisfiesEinstein_congr`). It is Einstein's equation of general relativity
when `∇` is a Levi-Civita connection of `g`: all of them give the same equation
(`IsLeviCivitaConnection.satisfiesEinstein_iff`), the metric-level predicate
`PseudoRiemannian.SatisfiesEinstein`. For other connections it is not Einstein's equation of `g`:
a flat connection satisfies it with `Λ = 0` and `T = 0` whatever the metric
(`isEinsteinVacuum_zero_of_curvatureTensor_eq_zero`). Neither half of the Levi-Civita condition
can be dropped: on a vector space of dimension `≥ 3` with the conformally flat metric `e^{2a} η`,
`a ≠ 0`, which solves the vacuum equation for no `Λ`, the flat torsion-free coordinate connection
and the flat metric Weitzenböck connection `d + a ⊗ id` both solve it with `Λ = 0`
(`EinsteinCountermodelsTest.isEinsteinVacuum_trivialTangent_and_not_satisfiesEinstein`,
`EinsteinCountermodelsTest.isEinsteinVacuum_weitzenboeck_and_not_satisfiesEinstein`,
`tests/EinsteinCountermodels.lean`). Nothing is assumed of `T`. For `κ ≠ 0` its
conservation `div T = 0` is a theorem for torsion-free metric connections
(`SatisfiesEinstein.divergenceBilin_eq_zero`, on a `C⁴` manifold with a `C²` metric and a `C²`
connection); at `κ = 0` every `T` solves the equation of a vacuum connection. In particular it
does not imply the Klein–Gordon equation where `dφ = 0` (`tests/EinsteinScalar.lean`); a coupled
Einstein–scalar solution states it separately.

**Conventions.** Ricci and scalar curvature agree with O'Neill's (Definitions 3.51 and 3.53;
the library's `R` is `-R^{O'Neill}`, and O'Neill's Remark 3.55 notes that `Ric` and `scal` do not
change), so `G` is O'Neill's Einstein gravitational tensor (Definition 12.1) and `G = κ T` with
`Λ = 0`, `κ = 8π` is O'Neill's Einstein equation 12.3. The statements do not assume a signature;
for spacetimes the convention is `(-, +, …, +)` (`PseudoRiemannian.IsLorentzian`), and
`Mathlib/Geometry/Manifold/PseudoRiemannian/Neg.lean` transports everything to `(+, -, …, -)`.

All statements hold in every signature. The contracted Bianchi identity makes `G` divergence-free
for every torsion-free metric connection (O'Neill, Lemma 12.2(1)), so every solution with
`κ ≠ 0` has divergence-free `T`. Outside dimension two, `G` and `Ric` determine each other by
trace reversal, `Ric = G - (tr_g G / (n - 2)) g` (O'Neill, Lemma 12.2(2) for `n = 4`), and
Einstein's equation is `Ric = κ (T - (tr_g T / (n - 2)) g) + (2Λ / (n - 2)) g`. In dimension two
`G` vanishes identically. Flat connections and spaces of constant curvature `K` solve the vacuum
equation with `Λ = 0` and `Λ = (n - 1)(n - 2)K / 2`.

## Main definitions

* `CovariantDerivative.einsteinTensor`: `G = Ric - (scal / 2) g`.
* `CovariantDerivative.SatisfiesEinstein`: the equation `G^∇ + Λ g = κ T` of a connection,
  Einstein's equation for a Levi-Civita connection.
* `CovariantDerivative.IsEinsteinVacuum`: the vacuum equation `G + Λ g = 0`, the abbreviation
  `SatisfiesEinstein Λ 1 0`.
* `CovariantDerivative.IsEinstein`: the Einstein condition `Ric = c g` (O'Neill, Exercise 3.21).

## Main statements

* `CovariantDerivative.einsteinTensor_apply`, `scalarCurvature_eq_metricTrace`,
  `metricTrace_einsteinTensor`: evaluation, `scal = tr_g Ric` and `tr_g G = (1 - n / 2) scal`.
* `CovariantDerivative.IsMetricCompatible.einsteinTensor_comm`: `G` is symmetric for a
  torsion-free metric connection (O'Neill, Lemma 12.2(1)).
* `CovariantDerivative.ricci_eq_einsteinTensor_sub`: **trace reversal** (O'Neill,
  Lemma 12.2(2)).
* `CovariantDerivative.satisfiesEinstein_iff_ricci_eq`: **the trace-reversed field equation**.
* `CovariantDerivative.satisfiesEinstein_zero_iff`, `isEinsteinVacuum_iff`,
  `isEinsteinVacuum_iff_satisfiesEinstein_zero`: vacuum is `T = 0`, at every coupling;
  `satisfiesEinstein_zero_coupling_iff`: at `κ = 0` the equation is vacuum for every `T`.
* `CovariantDerivative.satisfiesEinstein_smul_innerSL_iff`: a source `c g` shifts `Λ` to
  `Λ - κ c`.
* `CovariantDerivative.einsteinTensor_congr`, `satisfiesEinstein_congr`: `G` and the equation
  depend on the connection only through its curvature tensor.
* `CovariantDerivative.einsteinTensor_eq_smul_of_ricci_eq_smul`, `IsEinstein.einsteinTensor_eq`,
  `IsEinstein.scalarCurvature_eq`, `IsEinstein.isEinsteinVacuum`: Einstein metrics.
* `CovariantDerivative.HasConstantCurvatureAt.einsteinTensor_add_smul`,
  `HasConstantCurvature.isEinsteinVacuum`, `HasConstantCurvature.isEinstein`: **constant
  curvature `K` gives `G + ((n - 1)(n - 2)K / 2) g = 0` and `Ric = (n - 1) K g`**.
* `CovariantDerivative.einsteinTensor_eq_zero_of_curvatureTensor_eq_zero`,
  `isEinsteinVacuum_zero_of_curvatureTensor_eq_zero`: flat connections solve the vacuum equation.
* `CovariantDerivative.isEinsteinVacuum_iff_isEinstein`: the vacuum equation is the Einstein
  condition `Ric = (2Λ / (n - 2)) g` for `n ≠ 2`; `IsEinstein.ricci_apply`,
  `IsEinsteinVacuum.ricci_apply` evaluate it.
* `CovariantDerivative.IsMetricCompatible.einsteinTensor_eq_zero_of_finrank_eq_two`,
  `IsMetricCompatible.isEinsteinVacuum_zero_of_finrank_eq_two`: `G = 0` in dimension two.
* `CovariantDerivative.divergenceBilin_einsteinTensor`: **`div G = 0`** (O'Neill,
  Lemma 12.2(1)).
* `CovariantDerivative.mdifferentiableAt_einsteinTensor`: `G` is a differentiable field.
* `CovariantDerivative.SatisfiesEinstein.divergenceBilin_eq_zero`: **every solution has
  divergence-free stress-energy**.

## References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Chapters 3 and 12 (Einstein's equation).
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

/-- **The Einstein tensor** `G = Ric - (scal / 2) g` (O'Neill, Definition 12.1), a field of
bilinear forms of the same type as `ricci`. -/
noncomputable def einsteinTensor (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  cov.ricci x - ((cov.scalarCurvature x / 2) • PseudoInnerProductSpace.innerSL :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)

/-- **The equation `G^∇ + Λ g = κ T` of a connection** `∇`, for a field `T` of bilinear forms
(the stress-energy tensor), cosmological constant `Λ` and coupling `κ` (`8πG` in physical units).
For a Levi-Civita connection it is Einstein's equation (O'Neill 12.3, with `Λ`), the metric-level
`PseudoRiemannian.SatisfiesEinstein` (`IsLeviCivitaConnection.satisfiesEinstein_iff`). For other
connections it is an equation on the connection, which a flat connection satisfies with `Λ = 0`
and `T = 0` whatever the metric (`isEinsteinVacuum_zero_of_curvatureTensor_eq_zero`). -/
def SatisfiesEinstein (Λ κ : ℝ)
    (T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : Prop :=
  ∀ x : M, cov.einsteinTensor x +
    (Λ • PseudoInnerProductSpace.innerSL : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) =
      κ • T x

/-- **The vacuum equation of a connection** `G^∇ + Λ g = 0` with cosmological constant `Λ`: the
connection's equation without matter. For the metric this is the case of a Levi-Civita connection
(`IsLeviCivitaConnection.isEinsteinVacuum_iff_satisfiesEinstein`). It is an abbreviation, not a
second carrier, so every theorem about `SatisfiesEinstein` applies to it. The coupling multiplies
the zero source and plays no role (`isEinsteinVacuum_iff_satisfiesEinstein_zero`); the
abbreviation fixes the geometrized unit `κ = 1`. Outside dimension two the vacuum equation is the
Einstein condition `Ric = (2Λ / (n - 2)) g` (`isEinsteinVacuum_iff_isEinstein`); in dimension two
it forces `Λ = 0` and says nothing about the metric. -/
abbrev IsEinsteinVacuum (Λ : ℝ) : Prop :=
  cov.SatisfiesEinstein Λ 1 0

/-- **An Einstein connection** with Einstein constant `c` (O'Neill, Exercise 3.21; Besse,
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

/-- **Einstein's equation without matter** is `G + Λ g = 0`, for every coupling. -/
theorem satisfiesEinstein_zero_iff {Λ κ : ℝ} :
    cov.SatisfiesEinstein Λ κ 0 ↔ ∀ x : M, cov.einsteinTensor x +
      (Λ • PseudoInnerProductSpace.innerSL : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) =
        0 :=
  forall_congr' fun x ↦ by
    have h0 : (κ • 0 : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) = 0 := by
      ext a b
      simp
    rw [Pi.zero_apply, h0]

/-- **The vacuum equation** is `G + Λ g = 0`. -/
theorem isEinsteinVacuum_iff {Λ : ℝ} :
    cov.IsEinsteinVacuum Λ ↔ ∀ x : M, cov.einsteinTensor x +
      (Λ • PseudoInnerProductSpace.innerSL : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) =
        0 :=
  satisfiesEinstein_zero_iff

/-- The vacuum equation is Einstein's equation without matter, at every coupling. -/
theorem isEinsteinVacuum_iff_satisfiesEinstein_zero (Λ κ : ℝ) :
    cov.IsEinsteinVacuum Λ ↔ cov.SatisfiesEinstein Λ κ 0 := by
  rw [isEinsteinVacuum_iff, satisfiesEinstein_zero_iff]

/-- **At `κ = 0` the equation is the vacuum equation**, whatever the field `T`: no conservation
law follows from it (`SatisfiesEinstein.divergenceBilin_eq_zero` takes `κ ≠ 0`). -/
theorem satisfiesEinstein_zero_coupling_iff {Λ : ℝ}
    {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} :
    cov.SatisfiesEinstein Λ 0 T ↔ cov.IsEinsteinVacuum Λ :=
  (forall_congr' fun x ↦ by
    have h0 : ((0 : ℝ) • T x : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) = 0 := by
      ext a b
      simp
    rw [h0]).trans isEinsteinVacuum_iff.symm

/-- **A source proportional to the metric shifts `Λ`**: `G + Λ g = κ (c g)` is the vacuum equation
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

/-- **Constant curvature gives an Einstein metric**: if `R(u, v)w = K (g(v, w)u - g(u, w)v)` at a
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

/-- **Spaces of constant curvature are Einstein**, with cosmological constant
`(n - 1)(n - 2)K / 2`. For a Levi-Civita connection this is the vacuum Einstein equation of the
metric (`IsLeviCivitaConnection.isEinsteinVacuum_iff_satisfiesEinstein`). -/
theorem HasConstantCurvature.isEinsteinVacuum {K : ℝ} (h : cov.HasConstantCurvature K) :
    cov.IsEinsteinVacuum
      (((Module.finrank ℝ E : ℝ) - 1) * ((Module.finrank ℝ E : ℝ) - 2) * K / 2) :=
  isEinsteinVacuum_iff.2 fun x ↦ (h x).einsteinTensor_add_smul

/-- **Spaces of constant curvature `K` are Einstein spaces**, `Ric = (n - 1) K g`. -/
theorem HasConstantCurvature.isEinstein {K : ℝ} (h : cov.HasConstantCurvature K) :
    cov.IsEinstein (K * ((Module.finrank ℝ E : ℝ) - 1)) :=
  fun x ↦ (h x).ricci_eq

/-- **The Einstein tensor of an Einstein connection** is `(1 - n / 2) c g`. -/
theorem IsEinstein.einsteinTensor_eq {c : ℝ} (h : cov.IsEinstein c) (x : M) :
    cov.einsteinTensor x = ((c - c * Module.finrank ℝ E / 2) • PseudoInnerProductSpace.innerSL :
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  einsteinTensor_eq_smul_of_ricci_eq_smul (h x)

/-- **The scalar curvature of an Einstein connection** is the constant `n c`. -/
theorem IsEinstein.scalarCurvature_eq {c : ℝ} (h : cov.IsEinstein c) (x : M) :
    cov.scalarCurvature x = c * Module.finrank ℝ E :=
  cov.scalarCurvature_eq_mul_finrank (h x)

/-- **Einstein connections solve the vacuum equation** with `Λ = (n - 2) c / 2`, in every
dimension. -/
theorem IsEinstein.isEinsteinVacuum {c : ℝ} (h : cov.IsEinstein c) :
    cov.IsEinsteinVacuum (((Module.finrank ℝ E : ℝ) - 2) * c / 2) :=
  isEinsteinVacuum_iff.2 fun x ↦ by
    rw [h.einsteinTensor_eq x]
    ext u v
    simp only [add_apply, smul_apply, zero_apply, smul_eq_mul]
    ring

/-- **Constant curvature gives an Einstein metric** at a point. -/
@[deprecated HasConstantCurvatureAt.einsteinTensor_add_smul (since := "2026-10-14")]
theorem einsteinTensor_add_smul_of_constant_curvature {x : M} {K : ℝ}
    (hR : ∀ u v w, cov.curvatureTensor x u v w =
      K • (inner ℝ v w • u - inner ℝ u w • v)) :
    cov.einsteinTensor x + ((((Module.finrank ℝ E : ℝ) - 1) * ((Module.finrank ℝ E : ℝ) - 2) *
      K / 2) • PseudoInnerProductSpace.innerSL :
        TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) = 0 :=
  HasConstantCurvatureAt.einsteinTensor_add_smul hR

/-- **Spaces of constant curvature are Einstein**. -/
@[deprecated HasConstantCurvature.isEinsteinVacuum (since := "2026-10-14")]
theorem isEinsteinVacuum_of_constant_curvature {K : ℝ}
    (hR : ∀ x u v w, cov.curvatureTensor x u v w = K • (inner ℝ v w • u - inner ℝ u w • v)) :
    cov.IsEinsteinVacuum
      (((Module.finrank ℝ E : ℝ) - 1) * ((Module.finrank ℝ E : ℝ) - 2) * K / 2) :=
  HasConstantCurvature.isEinsteinVacuum hR

/-- **Flat connections have zero Einstein tensor**, for every metric. When the flat connection is
Levi-Civita, this is the Einstein tensor of the metric. -/
theorem einsteinTensor_eq_zero_of_curvatureTensor_eq_zero {x : M}
    (hR : cov.curvatureTensor x = 0) : cov.einsteinTensor x = 0 := by
  ext u v
  rw [einsteinTensor_apply, cov.ricci_eq_zero_of_curvatureTensor_eq_zero hR,
    cov.scalarCurvature_eq_zero_of_curvatureTensor_eq_zero hR]
  simp

/-- **A flat connection solves the connection-level vacuum equation** with `Λ = 0`, for every
metric. When the flat connection is Levi-Civita, this gives the metric's vacuum equation
(pseudo-Euclidean spaces, `isEinsteinVacuum_trivialTangent`). -/
theorem isEinsteinVacuum_zero_of_curvatureTensor_eq_zero
    (hR : ∀ x, cov.curvatureTensor x = 0) : cov.IsEinsteinVacuum 0 :=
  isEinsteinVacuum_iff.2 fun x ↦ by
    rw [einsteinTensor_eq_zero_of_curvatureTensor_eq_zero (hR x)]
    ext u v
    simp

/-- **A flat connection solves the vacuum equation only with `Λ = 0`**, at any point with a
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

/-- **The vacuum equation is the Einstein condition** outside dimension two: `G + Λ g = 0` if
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

/-- **The Ricci form of an Einstein connection** is `c g`, in every dimension. -/
theorem IsEinstein.ricci_apply {c : ℝ} (h : cov.IsEinstein c) (x : M) (u v : TangentSpace I x) :
    cov.ricci x u v = c * inner ℝ u v := by
  rw [h x, smul_apply, smul_apply, smul_eq_mul, PseudoInnerProductSpace.innerSL_apply]

/-- **The Ricci form of a vacuum connection** is `(2Λ / (n - 2)) g` outside dimension two. -/
theorem IsEinsteinVacuum.ricci_apply {Λ : ℝ} (h : cov.IsEinsteinVacuum Λ)
    (hn : Module.finrank ℝ E ≠ 2) (x : M) (u v : TangentSpace I x) :
    cov.ricci x u v = 2 * Λ / ((Module.finrank ℝ E : ℝ) - 2) * inner ℝ u v :=
  ((isEinsteinVacuum_iff_isEinstein hn).1 h).ricci_apply x u v

/-- **The vacuum equation is an Einstein condition on Ricci** outside dimension two. -/
@[deprecated isEinsteinVacuum_iff_isEinstein (since := "2026-10-15")]
theorem isEinsteinVacuum_iff_ricci_eq {Λ : ℝ} (hn : Module.finrank ℝ E ≠ 2) :
    cov.IsEinsteinVacuum Λ ↔ ∀ x, cov.ricci x =
      (2 * Λ / ((Module.finrank ℝ E : ℝ) - 2)) • PseudoInnerProductSpace.innerSL :=
  isEinsteinVacuum_iff_isEinstein hn

/-- **Trace reversal** (O'Neill, Lemma 12.2(2) for `n = 4`): outside dimension two the Einstein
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

/-- **The trace-reversed field equation**: outside dimension two, `G + Λ g = κ T` holds exactly
when `Ric = κ (T - (tr_g T / (n - 2)) g) + (2Λ / (n - 2)) g`; in dimension four,
`Ric = κ (T - (tr_g T / 2) g) + Λ g`. The case `T = 0` is `isEinsteinVacuum_iff_ricci_eq`. -/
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

/-- **The Einstein tensor vanishes in dimension two**, for every metric connection and every
signature: Ricci is `(scal / 2) g`. -/
theorem IsMetricCompatible.einsteinTensor_eq_zero_of_finrank_eq_two
    (hcov : cov.IsMetricCompatible) (hdim : Module.finrank ℝ E = 2) (x : M) :
    cov.einsteinTensor x = 0 := by
  rw [einsteinTensor_eq_smul_of_ricci_eq_smul (hcov.ricci_eq_smul_of_finrank_eq_two hdim x),
    hdim]
  ext u v
  simp

/-- In dimension two every metric connection solves the vacuum equation with `Λ = 0`, and no
other: Einstein's equation carries no dynamics. -/
theorem IsMetricCompatible.isEinsteinVacuum_zero_of_finrank_eq_two
    (hcov : cov.IsMetricCompatible) (hdim : Module.finrank ℝ E = 2) :
    cov.IsEinsteinVacuum 0 :=
  isEinsteinVacuum_iff.2 fun x ↦ by
    rw [hcov.einsteinTensor_eq_zero_of_finrank_eq_two hdim x]
    ext u v
    simp

@[deprecated (since := "2026-10-14")]
alias IsMetricCompatible.einsteinTensor_eq_zero_of_finrank_two :=
  IsMetricCompatible.einsteinTensor_eq_zero_of_finrank_eq_two
@[deprecated (since := "2026-10-14")]
alias IsMetricCompatible.isEinsteinVacuum_zero_of_finrank_two :=
  IsMetricCompatible.isEinsteinVacuum_zero_of_finrank_eq_two

end Surface

section Symmetry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 3 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]

/-- **The Einstein tensor is symmetric** for a torsion-free metric connection, in every signature
(O'Neill, Lemma 12.2(1)): Ricci and the metric are. -/
theorem IsMetricCompatible.einsteinTensor_comm (hcov : cov.IsMetricCompatible)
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

/-- **The Einstein tensor is divergence-free** for a torsion-free metric connection, in every
signature: the twice-contracted second Bianchi identity. -/
theorem divergenceBilin_einsteinTensor (hcov : cov.IsMetricCompatible) (ht : cov.torsion = 0)
    (x : M) : cov.divergenceBilin cov.einsteinTensor x = 0 :=
  hcov.divergenceBilin_ricci_sub_scalarCurvature_smul ht x

@[deprecated (since := "2026-10-14")] alias divergence_einsteinTensor :=
  divergenceBilin_einsteinTensor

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

/-- **Matter is conserved**: a solution of Einstein's equation with nonzero coupling has a
divergence-free stress-energy tensor. Nothing is assumed of `T`; its regularity is forced by the
equation. -/
theorem SatisfiesEinstein.divergenceBilin_eq_zero (hcov : cov.IsMetricCompatible)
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
