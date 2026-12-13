/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.NullConvergence
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Einstein
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.EinsteinLeviCivita

/-!
# Energy and convergence conditions

A covariant two-tensor `B` is nonnegative on the timelike cone if `B(v, v) ≥ 0` for every timelike
`v` (`0 < ⟪v, v⟫`). Applied to the Ricci curvature of the metric it is the *timelike convergence
condition*, to a stress-energy tensor `T` the *weak energy condition*, and to the trace-adjusted
tensor `T - (tr_g T / (n - 2)) g` the *strong energy condition*. The *null* conditions ask
`B(v, v) ≥ 0` on the null cone, and the *dominant energy condition* asks `T(u, v) ≥ 0` for timelike
`u`, `v` in one time cone (`0 < ⟪u, v⟫`), with no time orientation.

Timelike nonnegativity implies null nonnegativity in every signature: a null `k ≠ 0` has a vector
`w` with `⟪k, w⟫ > 0` by nondegeneracy, and `k + ε w` is timelike for small `ε > 0`. Einstein's
equation `G + Λ g = κ T` with `κ > 0` makes null convergence equivalent to the null energy
condition, for every `Λ` and in every dimension; outside dimension two, with `Λ = 0`, it makes
timelike convergence equivalent to the strong energy condition, and a positive cosmological
constant only helps. The convergence conditions are those of the metric: every Levi-Civita
connection has the Ricci curvature of the chosen one.

## Main definitions

* `PseudoInnerProductSpace.NonnegOnTimelikeCone B`: `B(v, v) ≥ 0` for every timelike `v`.
* `PseudoRiemannian.NullConvergence`, `PseudoRiemannian.TimelikeConvergence`: the convergence
  conditions on the Ricci curvature of the metric.
* `PseudoRiemannian.NullEnergyCondition`, `PseudoRiemannian.WeakEnergyCondition`,
  `PseudoRiemannian.StrongEnergyCondition`, `PseudoRiemannian.DominantEnergyCondition`: the
  energy conditions on a field of bilinear forms.

## Main statements

* `PseudoInnerProductSpace.NonnegOnTimelikeCone.nonnegOnNullCone`: timelike implies null.
* `PseudoInnerProductSpace.nonnegOnTimelikeCone_iff_forall_isCausal`: timelike nonnegativity is
  nonnegativity on the causal vectors.
* `PseudoRiemannian.TimelikeConvergence.nullConvergence`,
  `PseudoRiemannian.timelikeConvergence_iff_forall_isCausal`.
* `PseudoRiemannian.nullConvergence_iff_nullEnergyCondition`: Einstein's equation on the null
  cone.
* `PseudoRiemannian.timelikeConvergence_iff_strongEnergyCondition`,
  `PseudoRiemannian.StrongEnergyCondition.timelikeConvergence`: Einstein's equation on the
  timelike cone, with a cosmological constant.
* `PseudoRiemannian.DominantEnergyCondition.weakEnergyCondition`,
  `PseudoRiemannian.WeakEnergyCondition.nullEnergyCondition`.
* `PseudoRiemannian.nullConvergence_iff_of_isPseudoLeviCivitaConnection`,
  `PseudoRiemannian.timelikeConvergence_iff_of_isPseudoLeviCivitaConnection`: independence of the
  Levi-Civita connection.

## Implementation notes

The predicates beat Hawking–Ellis (§4.3, dimension four, a time-oriented Lorentzian metric, smooth
data) by holding in every dimension and signature, for a `C²` metric, with no time orientation;
the implication from timelike to null nonnegativity needs only nondegeneracy. Each hypothesis is
forced: the form `-g` is nonnegative on the null cone and not on the timelike cone
(`Counterexample.EnergyCondition.not_nonnegOnTimelikeCone_neg`); at `κ = 0`
Einstein's equation says nothing about `T`, and `κ < 0` reverses the sign; in dimension two the
trace reversal divides by zero; and a negative cosmological constant breaks timelike
convergence in vacuum (anti-de Sitter space). Positivity of the coupling, Einstein's equation and
timelike convergence are not hypotheses of Penrose's theorem, which uses null convergence only.
In dimension two `StrongEnergyCondition` reads Lean's `x / 0 = 0` and is the weak energy
condition.

## References

* S. W. Hawking, G. F. R. Ellis, *The Large Scale Structure of Space-Time*, Cambridge University
  Press (1973), §4.3.
* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press
  (1983), Chapter 12.
-/

public section

open Bundle Filter Module
open scoped Manifold ContDiff Topology

namespace PseudoInnerProductSpace

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
  [PseudoInnerProductSpace ℝ W] {B : W →L[ℝ] W →L[ℝ] ℝ}

/-- Nonnegativity of a covariant two-tensor on the timelike cone: `B(v, v) ≥ 0` for every timelike
`v`. Applied to stress-energy this is the weak energy condition, to Ricci curvature the timelike
convergence condition. -/
@[expose] def NonnegOnTimelikeCone (B : W →L[ℝ] W →L[ℝ] ℝ) : Prop :=
  ∀ v : W, IsTimelike v → 0 ≤ B v v

theorem nonnegOnTimelikeCone_iff : NonnegOnTimelikeCone B ↔ ∀ v : W, IsTimelike v → 0 ≤ B v v :=
  Iff.rfl

@[simp]
theorem nonnegOnTimelikeCone_zero : NonnegOnTimelikeCone (0 : W →L[ℝ] W →L[ℝ] ℝ) :=
  fun _ _ ↦ le_rfl

theorem NonnegOnTimelikeCone.add {B' : W →L[ℝ] W →L[ℝ] ℝ} (h : NonnegOnTimelikeCone B)
    (h' : NonnegOnTimelikeCone B') : NonnegOnTimelikeCone (B + B') :=
  fun v hv ↦ add_nonneg (h v hv) (h' v hv)

theorem NonnegOnTimelikeCone.smul (h : NonnegOnTimelikeCone B) {c : ℝ} (hc : 0 ≤ c) :
    NonnegOnTimelikeCone (c • B) :=
  fun v hv ↦ mul_nonneg hc (h v hv)

/-- The metric is nonnegative on the timelike cone. -/
theorem nonnegOnTimelikeCone_pseudoInnerSL :
    NonnegOnTimelikeCone (pseudoInnerSL : W →L[ℝ] W →L[ℝ] ℝ) :=
  fun _ hv ↦ le_of_lt hv

/-- **Timelike nonnegativity implies null nonnegativity**, in every signature: a nonzero null `v`
pairs positively with some `w`, and `v + ε w` is timelike for small `ε > 0`. -/
theorem NonnegOnTimelikeCone.nonnegOnNullCone (h : NonnegOnTimelikeCone B) :
    NonnegOnNullCone B := by
  intro v hv
  by_cases hv0 : v = 0
  · simp [hv0]
  obtain ⟨w, hw⟩ : ∃ w, 0 < pseudoInner ℝ v w := by
    by_contra hcon
    push Not at hcon
    refine hv0 (PseudoInnerProductSpace.pseudoInner_nondegenerate (𝕜 := ℝ) v fun w ↦ ?_)
    rw [pseudoInnerSL_apply]
    have h' := hcon (-w)
    rw [pseudoInner_neg_right, neg_nonpos] at h'
    exact le_antisymm (hcon w) h'
  have hexp (ε : ℝ) : B (v + ε • w) (v + ε • w) =
      B v v + ε * (B v w + B w v) + ε ^ 2 * B w w := by
    simp only [map_add, map_smul, add_apply, smul_apply,
      smul_eq_mul]
    ring
  have hq (ε : ℝ) : pseudoInner ℝ (v + ε • w) (v + ε • w) =
      ε * (2 * pseudoInner ℝ v w + ε * pseudoInner ℝ w w) := by
    simp only [pseudoInner_add_left, pseudoInner_add_right, real_pseudoInner_smul_left,
      pseudoInner_smul_right, hv, real_pseudoInner_comm v w]
    ring
  have hlim : Tendsto (fun ε : ℝ ↦ 2 * pseudoInner ℝ v w + ε * pseudoInner ℝ w w) (𝓝[>] 0)
      (𝓝 (2 * pseudoInner ℝ v w)) :=
    ((by fun_prop : Continuous fun ε : ℝ ↦ 2 * pseudoInner ℝ v w + ε * pseudoInner ℝ w w).tendsto'
      0 _ (by ring)).mono_left nhdsWithin_le_nhds
  have hB : Tendsto (fun ε : ℝ ↦ B v v + ε * (B v w + B w v) + ε ^ 2 * B w w) (𝓝[>] 0)
      (𝓝 (B v v)) :=
    ((by fun_prop : Continuous fun ε : ℝ ↦ B v v + ε * (B v w + B w v) + ε ^ 2 * B w w).tendsto'
      0 _ (by ring)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hB ?_
  filter_upwards [hlim.eventually_const_lt (by linarith : (0 : ℝ) < 2 * pseudoInner ℝ v w),
    self_mem_nhdsWithin] with ε hε hε0
  have ht : 0 < pseudoInner ℝ (v + ε • w) (v + ε • w) := by
    rw [hq]
    exact mul_pos hε0 hε
  rw [← hexp]
  exact h _ ht

/-- Timelike nonnegativity is nonnegativity on every causal vector. -/
theorem nonnegOnTimelikeCone_iff_forall_isCausal :
    NonnegOnTimelikeCone B ↔ ∀ v : W, IsCausal v → 0 ≤ B v v := by
  refine ⟨fun h v hv ↦ ?_, fun h v hv ↦ h v ⟨hv.le, fun h0 ↦ by simp [h0, IsTimelike] at hv⟩⟩
  rcases hv.1.lt_or_eq with hlt | heq
  · exact h v hlt
  · exact h.nonnegOnNullCone v heq.symm

end PseudoInnerProductSpace

namespace PseudoRiemannian

open PseudoInnerProductSpace
open CovariantDerivative (pseudoLeviCivitaConnection ContMDiffCovariantDerivative
  isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]

/-! ### Energy conditions -/

/-- The *null energy condition* on a field `T` of bilinear forms: `T(v, v) ≥ 0` for every null
`v`. -/
@[expose] def NullEnergyCondition
    (T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : Prop :=
  ∀ x, NonnegOnNullCone (T x)

/-- The *weak energy condition*: `T(v, v) ≥ 0` for every timelike `v`. -/
@[expose] def WeakEnergyCondition
    (T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : Prop :=
  ∀ x, NonnegOnTimelikeCone (T x)

/-- The *dominant energy condition*: `T(u, v) ≥ 0` for timelike `u`, `v` in one time cone,
`0 < ⟪u, v⟫`; no time orientation enters. -/
@[expose] def DominantEnergyCondition
    (T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : Prop :=
  ∀ x, ∀ u v : TangentSpace I x, IsTimelike u → IsTimelike v → 0 < pseudoInner ℝ u v →
    0 ≤ T x u v

variable {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}

theorem nullEnergyCondition_iff : NullEnergyCondition T ↔ ∀ x, NonnegOnNullCone (T x) :=
  Iff.rfl

theorem weakEnergyCondition_iff : WeakEnergyCondition T ↔ ∀ x, NonnegOnTimelikeCone (T x) :=
  Iff.rfl

theorem dominantEnergyCondition_iff : DominantEnergyCondition T ↔
    ∀ x, ∀ u v : TangentSpace I x, IsTimelike u → IsTimelike v → 0 < pseudoInner ℝ u v →
      0 ≤ T x u v :=
  Iff.rfl

/-- The weak energy condition implies the null one. -/
theorem WeakEnergyCondition.nullEnergyCondition (h : WeakEnergyCondition T) :
    NullEnergyCondition T :=
  fun x ↦ (h x).nonnegOnNullCone

/-- The dominant energy condition implies the weak one. -/
theorem DominantEnergyCondition.weakEnergyCondition (h : DominantEnergyCondition T) :
    WeakEnergyCondition T :=
  fun x v hv ↦ h x v v hv hv hv

variable [FiniteDimensional ℝ E]

/-- The *strong energy condition*: the trace-adjusted tensor `T - (tr_g T / (n - 2)) g`, which
Einstein's equation makes `Ric / κ` in vacuum of the cosmological term, is nonnegative on every
timelike vector. -/
@[expose] def StrongEnergyCondition
    (T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : Prop :=
  ∀ x, NonnegOnTimelikeCone (T x - ((metricTrace (T x) / ((finrank ℝ E : ℝ) - 2)) •
    pseudoInnerSL : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))

theorem strongEnergyCondition_iff : StrongEnergyCondition T ↔
    ∀ x, NonnegOnTimelikeCone (T x - ((metricTrace (T x) / ((finrank ℝ E : ℝ) - 2)) •
      pseudoInnerSL : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) :=
  Iff.rfl

/-! ### Convergence conditions -/

variable [T2Space M] [IsManifold I 2 M] [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection I M) 1]

variable (I M) in
/-- The *null convergence condition* of the metric: `Ric(v, v) ≥ 0` for every null `v`, Ricci
curvature being that of the Levi-Civita connection. -/
@[expose] def NullConvergence : Prop :=
  ∀ x : M, NonnegOnNullCone ((pseudoLeviCivitaConnection I M).ricci x)

variable (I M) in
/-- The *timelike convergence condition* of the metric: `Ric(v, v) ≥ 0` for every timelike `v`. -/
@[expose] def TimelikeConvergence : Prop :=
  ∀ x : M, NonnegOnTimelikeCone ((pseudoLeviCivitaConnection I M).ricci x)

theorem nullConvergence_iff : NullConvergence I M ↔
    ∀ x : M, NonnegOnNullCone ((pseudoLeviCivitaConnection I M).ricci x) :=
  Iff.rfl

theorem timelikeConvergence_iff : TimelikeConvergence I M ↔
    ∀ x : M, NonnegOnTimelikeCone ((pseudoLeviCivitaConnection I M).ricci x) :=
  Iff.rfl

/-- Under null convergence, `Ric(k, k) ≥ 0` for every null `k`. -/
theorem NullConvergence.ricci_nonneg (h : NullConvergence I M) {x : M}
    {k : TangentSpace I x} (hk : IsNull k) : 0 ≤ (pseudoLeviCivitaConnection I M).ricci x k k :=
  h x k hk.1

/-- Under timelike convergence, `Ric(v, v) ≥ 0` for every timelike `v`. -/
theorem TimelikeConvergence.ricci_nonneg (h : TimelikeConvergence I M) {x : M}
    {v : TangentSpace I x} (hv : IsTimelike v) : 0 ≤ (pseudoLeviCivitaConnection I M).ricci x v v :=
  h x v hv

/-- Timelike convergence implies null convergence, in every signature. -/
theorem TimelikeConvergence.nullConvergence (h : TimelikeConvergence I M) : NullConvergence I M :=
  fun x ↦ (h x).nonnegOnNullCone

/-- Timelike convergence is nonnegativity of Ricci curvature on every causal vector. -/
theorem timelikeConvergence_iff_forall_isCausal : TimelikeConvergence I M ↔
    ∀ x : M, ∀ v : TangentSpace I x, IsCausal v →
      0 ≤ (pseudoLeviCivitaConnection I M).ricci x v v :=
  forall_congr' fun _ ↦ nonnegOnTimelikeCone_iff_forall_isCausal

/-- The null convergence condition is that of every Levi-Civita connection of the metric. -/
theorem nullConvergence_iff_of_isPseudoLeviCivitaConnection
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov 1] (hcov : cov.IsPseudoLeviCivitaConnection) :
    NullConvergence I M ↔ ∀ x : M, NonnegOnNullCone (cov.ricci x) := by
  rw [nullConvergence_iff, CovariantDerivative.ricci_congr
    ((isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I).curvatureTensor_eq hcov)]

/-- The timelike convergence condition is that of every Levi-Civita connection of the metric. -/
theorem timelikeConvergence_iff_of_isPseudoLeviCivitaConnection
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov 1] (hcov : cov.IsPseudoLeviCivitaConnection) :
    TimelikeConvergence I M ↔ ∀ x : M, NonnegOnTimelikeCone (cov.ricci x) := by
  rw [timelikeConvergence_iff, CovariantDerivative.ricci_congr
    ((isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I).curvatureTensor_eq hcov)]

/-! ### Einstein's equation -/

variable {Λ κ : ℝ}

/-- **Null convergence is the null energy condition** for a metric satisfying Einstein's equation
`G + Λ g = κ T` with `κ > 0`, for every cosmological constant and in every dimension. -/
theorem nullConvergence_iff_nullEnergyCondition (he : SatisfiesEinstein I M Λ κ T) (hκ : 0 < κ) :
    NullConvergence I M ↔ NullEnergyCondition T := by
  refine forall_congr' fun x ↦ ⟨fun h v hv ↦ ?_, fun h v hv ↦ ?_⟩
  · exact nonneg_of_mul_nonneg_right ((he.ricci_null hv) ▸ h v hv) hκ
  · rw [he.ricci_null hv]
    exact mul_nonneg hκ.le (h v hv)

/-- Einstein's equation `G + Λ g = κ T`, outside dimension two, on a pair of equal vectors:
`Ric(v, v) = κ (T - (tr_g T / (n - 2)) g)(v, v) + (2Λ / (n - 2)) ⟪v, v⟫`. -/
theorem SatisfiesEinstein.ricci_apply_self (he : SatisfiesEinstein I M Λ κ T)
    (hn : finrank ℝ E ≠ 2) (x : M) (v : TangentSpace I x) :
    (pseudoLeviCivitaConnection I M).ricci x v v =
      κ * (T x - ((metricTrace (T x) / ((finrank ℝ E : ℝ) - 2)) • pseudoInnerSL :
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) v v +
        2 * Λ / ((finrank ℝ E : ℝ) - 2) * pseudoInner ℝ v v := by
  have hn' : (finrank ℝ E : ℝ) - 2 ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast hn
  have hdim : (finrank ℝ (TangentSpace I x) : ℝ) = finrank ℝ E := rfl
  have hex : (pseudoLeviCivitaConnection I M).einsteinTensor x +
      (Λ • pseudoInnerSL : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) = κ • T x := he x
  have hG : (pseudoLeviCivitaConnection I M).einsteinTensor x =
      κ • T x - (Λ • pseudoInnerSL : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) := by
    rw [← hex]
    abel
  have htr := congrArg metricTrace hG
  rw [metricTrace_sub, metricTrace_smul, metricTrace_smul, metricTrace_pseudoInnerSL, hdim] at htr
  rw [CovariantDerivative.ricci_eq_einsteinTensor_sub hn x, htr, hG]
  simp only [sub_apply, smul_apply, smul_eq_mul, pseudoInnerSL_apply (𝕜 := ℝ)]
  field_simp
  ring

/-- **Timelike convergence is the strong energy condition** for a metric satisfying Einstein's
equation `G = κ T` with `κ > 0`, outside dimension two. -/
theorem timelikeConvergence_iff_strongEnergyCondition (he : SatisfiesEinstein I M 0 κ T)
    (hκ : 0 < κ) (hn : finrank ℝ E ≠ 2) :
    TimelikeConvergence I M ↔ StrongEnergyCondition T := by
  refine forall_congr' fun x ↦ forall_congr' fun v ↦ imp_congr_right fun _ ↦ ?_
  rw [he.ricci_apply_self hn x v, mul_zero, zero_div, zero_mul, add_zero]
  exact ⟨fun h ↦ nonneg_of_mul_nonneg_right h hκ, fun h ↦ mul_nonneg hκ.le h⟩

/-- **The strong energy condition gives timelike convergence** under Einstein's equation
`G + Λ g = κ T` with `κ ≥ 0` and a nonnegative cosmological constant, in dimension at least
three. -/
theorem StrongEnergyCondition.timelikeConvergence (h : StrongEnergyCondition T)
    (he : SatisfiesEinstein I M Λ κ T) (hκ : 0 ≤ κ) (hΛ : 0 ≤ Λ) (hn : 2 < finrank ℝ E) :
    TimelikeConvergence I M := by
  intro x v hv
  have hn' : (0 : ℝ) < (finrank ℝ E : ℝ) - 2 := by
    rw [sub_pos]
    exact_mod_cast hn
  rw [he.ricci_apply_self hn.ne' x v]
  exact add_nonneg (mul_nonneg hκ (h x v hv))
    (mul_nonneg (div_nonneg (by linarith) hn'.le) (le_of_lt hv))

end PseudoRiemannian
