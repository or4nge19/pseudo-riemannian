/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Parallel
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.MetricPullbackWithin
public import Mathlib.Topology.VectorBundle.FiniteDimensional

/-!
# Parallel transport along a curve on an interval

Along a curve `γ` that is `C¹` on an interval `s`, for a `C⁰` connection on a finite-rank `C¹`
bundle `V`, parallel transport from `γ a` to `γ b` (`a b ∈ s`) sends `v ∈ V (γ a)` to the value
at `b` of the section parallel within `s` with value `v` at `a`
(`CovariantDerivative.exists_isParallelOn`, `CovariantDerivative.IsParallelOn.eqOn`). It is a
continuous linear equivalence `V (γ a) ≃L[ℝ] V (γ b)`: no norm enters, so a pseudo-Riemannian
metric on `V` needs no compatibility with the norm of the model fibre. It does not depend on the
interval through `a` and `b`, it composes along the curve, and it commutes with reparametrization.
For a metric connection it is an isometry of the fibre metric, in every signature (O'Neill,
Lemma 3.20); a transported frame is the image of a basis, `b.map (P ha hb).toLinearEquiv`, and is
orthonormal with the frame it comes from (O'Neill, Corollary 3.46).

## Main definitions

* `CovariantDerivative.parallelTransportAlong`: parallel transport along `γ` within `s`.

## Main statements

* `CovariantDerivative.parallelTransportAlong_apply`: transport evaluates parallel sections.
* `CovariantDerivative.parallelTransportAlong_self`,
  `CovariantDerivative.parallelTransportAlong_trans`,
  `CovariantDerivative.parallelTransportAlong_symm`: the transports along a curve form a groupoid.
* `CovariantDerivative.parallelTransportAlong_of_subset`: transport along a subinterval.
* `CovariantDerivative.IsParallelOn.comp_right`,
  `CovariantDerivative.parallelTransportAlong_comp_right`: reparametrization.
* `CovariantDerivative.IsPseudoMetricCompatible.inner_eq_of_isParallelOn`: parallel sections of a
  metric connection have constant pairings.
* `CovariantDerivative.IsPseudoMetricCompatible.inner_parallelTransportAlong`: parallel transport
  is an isometry (O'Neill, Lemma 3.20).
* `CovariantDerivative.basis_map_parallelTransportAlong_apply`,
  `CovariantDerivative.IsPseudoMetricCompatible.inner_basis_map_parallelTransportAlong`:
  transported frames (O'Neill, Corollary 3.46).
* `CovariantDerivative.IsGeodesicOn.pseudoInner_velocityWithin_eq`: parallel fields keep their
  pairing with the velocity of a geodesic.

## Implementation notes

The transport beats O'Neill's (smooth curves on open intervals, the Levi-Civita connection of a
semi-Riemannian manifold) by acting along `C¹` curves on intervals of every kind, closed ends
included, for `C⁰` connections on every finite-rank `C¹` bundle over a manifold with corners;
its isometry property needs only metric compatibility, in every signature. Without metric
compatibility the transport is no isometry: on the trivial line bundle over `ℝ` with its
Euclidean metric, the connection `D_t z = z' + z` transports `1` to `e^{-t}`.

## References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press
  (1983), Proposition 3.19, Lemma 3.20 and Corollary 3.46.
-/

public section

open Bundle FiberBundle Filter Set NormedSpace
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V I]
  (D : CovariantDerivative I F V) {γ : ℝ → M} {s : Set ℝ} {a b c : ℝ}
  {X Y : Π t, V (γ t)}

/-! ### Reparametrization of parallel sections -/

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 1 M] [ContMDiffVectorBundle 1 F V I]
  [FiniteDimensional ℝ F] in
variable {D} in
/-- **Reparametrization of parallel sections**: along `γ ∘ φ`, for `φ` differentiable within
`s'` and mapping `s'` into `s`, the section `X ∘ φ` is parallel within `s'` when `X` is parallel
within `s`. No monotonicity or regularity of `φ` beyond differentiability is asked. -/
theorem IsParallelOn.comp_right {φ : ℝ → ℝ} {s' : Set ℝ} (hX : D.IsParallelOn γ s X)
    (hφ : DifferentiableOn ℝ φ s') (hφs : MapsTo φ s' s) :
    D.IsParallelOn (γ ∘ φ) s' (fun u ↦ X (φ u)) := by
  refine ⟨fun t ht ↦ (hX.1 (φ t) (hφs ht)).comp t
    (mdifferentiableWithinAt_iff_differentiableWithinAt.mpr (hφ t ht)) hφs.subset_preimage,
    fun t ht ↦ ?_⟩
  by_cases hacc : AccPt t (𝓟 s')
  · rw [D.covDerivWithin_comp_right hacc.uniqueDiffWithinAt (hφ t ht) hφs (hX.1 (φ t) (hφs ht)),
      hX.2 (φ t) (hφs ht), smul_zero]
  · exact D.covDerivWithin_zero_of_not_accPt hacc

/-! ### The transport -/

/-- **Parallel transport** along `γ` within the interval `s`, from `γ a` to `γ b`: `v` goes to the
value at `b` of the section parallel within `s` with value `v` at `a`, for a curve `C¹` on `s` and
a `C⁰` connection (O'Neill, Proposition 3.19). -/
noncomputable def parallelTransportAlong [ContMDiffCovariantDerivative D 0]
    (hs : s.OrdConnected) (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ s) (ha : a ∈ s) (hb : b ∈ s) :
    V (γ a) ≃L[ℝ] V (γ b) :=
  haveI := VectorBundle.finiteDimensional ℝ F V (γ a)
  haveI := FiberBundle.t2Space F (E := V) (γ a)
  haveI := FiberBundle.t2Space F (E := V) (γ b)
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v ↦ (D.exists_isParallelOn hs hγ ha v).choose b
      invFun := fun w ↦ (D.exists_isParallelOn hs hγ hb w).choose a
      map_add' := fun v w ↦ (D.exists_isParallelOn hs hγ ha (v + w)).choose_spec.1.eqOn
        ((D.exists_isParallelOn hs hγ ha v).choose_spec.1.add
          (D.exists_isParallelOn hs hγ ha w).choose_spec.1) hs hγ ha
        (by rw [(D.exists_isParallelOn hs hγ ha (v + w)).choose_spec.2, Pi.add_apply,
          (D.exists_isParallelOn hs hγ ha v).choose_spec.2,
          (D.exists_isParallelOn hs hγ ha w).choose_spec.2]) b hb
      map_smul' := fun r v ↦ (D.exists_isParallelOn hs hγ ha (r • v)).choose_spec.1.eqOn
        ((D.exists_isParallelOn hs hγ ha v).choose_spec.1.const_smul r) hs hγ ha
        (by rw [(D.exists_isParallelOn hs hγ ha (r • v)).choose_spec.2, Pi.smul_apply,
          (D.exists_isParallelOn hs hγ ha v).choose_spec.2]) b hb
      left_inv := fun v ↦
        ((D.exists_isParallelOn hs hγ hb
          ((D.exists_isParallelOn hs hγ ha v).choose b)).choose_spec.1.eqOn
            (D.exists_isParallelOn hs hγ ha v).choose_spec.1 hs hγ hb
            (D.exists_isParallelOn hs hγ hb _).choose_spec.2 a ha).trans
          (D.exists_isParallelOn hs hγ ha v).choose_spec.2
      right_inv := fun w ↦
        ((D.exists_isParallelOn hs hγ ha
          ((D.exists_isParallelOn hs hγ hb w).choose a)).choose_spec.1.eqOn
            (D.exists_isParallelOn hs hγ hb w).choose_spec.1 hs hγ ha
            (D.exists_isParallelOn hs hγ ha _).choose_spec.2 b hb).trans
          (D.exists_isParallelOn hs hγ hb w).choose_spec.2 }

variable [ContMDiffCovariantDerivative D 0] (hs : s.OrdConnected) (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ s)
include hs hγ

/-- **Parallel transport evaluates parallel sections**: it sends the value at `a` of a section
parallel within `s` to its value at `b`. -/
theorem parallelTransportAlong_apply (ha : a ∈ s) (hb : b ∈ s) (hX : D.IsParallelOn γ s X) :
    D.parallelTransportAlong hs hγ ha hb (X a) = X b :=
  (D.exists_isParallelOn hs hγ ha (X a)).choose_spec.1.eqOn hX hs hγ ha
    (D.exists_isParallelOn hs hγ ha (X a)).choose_spec.2 b hb

/-- Transport from a parameter to itself is the identity. -/
@[simp]
theorem parallelTransportAlong_self (ha : a ∈ s) :
    D.parallelTransportAlong hs hγ ha ha = ContinuousLinearEquiv.refl ℝ (V (γ a)) := by
  ext v
  obtain ⟨X, hX, rfl⟩ := D.exists_isParallelOn hs hγ ha v
  exact D.parallelTransportAlong_apply hs hγ ha ha hX

/-- **Parallel transport composes** along the curve. -/
@[simp]
theorem parallelTransportAlong_trans (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) :
    (D.parallelTransportAlong hs hγ ha hb).trans (D.parallelTransportAlong hs hγ hb hc) =
      D.parallelTransportAlong hs hγ ha hc := by
  ext v
  obtain ⟨X, hX, rfl⟩ := D.exists_isParallelOn hs hγ ha v
  rw [ContinuousLinearEquiv.trans_apply, D.parallelTransportAlong_apply hs hγ ha hb hX,
    D.parallelTransportAlong_apply hs hγ hb hc hX, D.parallelTransportAlong_apply hs hγ ha hc hX]

/-- Transport along a curve composes on vectors. -/
@[simp]
theorem parallelTransportAlong_apply_parallelTransportAlong (ha : a ∈ s) (hb : b ∈ s)
    (hc : c ∈ s) (v : V (γ a)) :
    D.parallelTransportAlong hs hγ hb hc (D.parallelTransportAlong hs hγ ha hb v) =
      D.parallelTransportAlong hs hγ ha hc v :=
  DFunLike.congr_fun (D.parallelTransportAlong_trans hs hγ ha hb hc) v

/-- The inverse of transport from `γ a` to `γ b` is transport from `γ b` to `γ a`. -/
@[simp]
theorem parallelTransportAlong_symm (ha : a ∈ s) (hb : b ∈ s) :
    (D.parallelTransportAlong hs hγ ha hb).symm = D.parallelTransportAlong hs hγ hb ha := by
  ext w
  obtain ⟨X, hX, rfl⟩ := D.exists_isParallelOn hs hγ hb w
  rw [ContinuousLinearEquiv.symm_apply_eq, D.parallelTransportAlong_apply hs hγ hb ha hX,
    D.parallelTransportAlong_apply hs hγ ha hb hX]

/-- A section along `γ` is parallel within `s` iff it is the transport of its value at `a`. -/
theorem isParallelOn_iff_eq_parallelTransportAlong (ha : a ∈ s) :
    D.IsParallelOn γ s X ↔ ∀ t (ht : t ∈ s), X t = D.parallelTransportAlong hs hγ ha ht (X a) := by
  refine ⟨fun hX t ht ↦ (D.parallelTransportAlong_apply hs hγ ha ht hX).symm, fun h ↦ ?_⟩
  obtain ⟨Y, hY, hYa⟩ := D.exists_isParallelOn hs hγ ha (X a)
  refine hY.congr fun t ht ↦ ?_
  rw [h t ht, ← hYa, D.parallelTransportAlong_apply hs hγ ha ht hY]

/-- Parallel transport along an interval `s' ⊆ s` through `a` and `b` is transport along `s`. -/
theorem parallelTransportAlong_of_subset {s' : Set ℝ} (hs' : s'.OrdConnected) (hss' : s' ⊆ s)
    (ha : a ∈ s') (hb : b ∈ s') :
    D.parallelTransportAlong hs' (hγ.mono hss') ha hb =
      D.parallelTransportAlong hs hγ (hss' ha) (hss' hb) := by
  ext v
  obtain ⟨X, hX, rfl⟩ := D.exists_isParallelOn hs hγ (hss' ha) v
  rw [D.parallelTransportAlong_apply hs hγ (hss' ha) (hss' hb) hX,
    D.parallelTransportAlong_apply hs' (hγ.mono hss') ha hb (hX.mono hss')]

/-- **Reparametrization of parallel transport**: transport along `γ ∘ φ` within `s'` is transport
along `γ` within `s` between the image parameters, for `φ` `C¹` on the interval `s'` and mapping
it into `s`. -/
theorem parallelTransportAlong_comp_right {φ : ℝ → ℝ} {s' : Set ℝ} (hs' : s'.OrdConnected)
    (hφ : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) 1 φ s') (hφs : MapsTo φ s' s) {a' b' : ℝ} (ha' : a' ∈ s')
    (hb' : b' ∈ s') :
    D.parallelTransportAlong hs' (hγ.comp hφ hφs) ha' hb' =
      D.parallelTransportAlong hs hγ (hφs ha') (hφs hb') := by
  ext v
  obtain ⟨X, hX, rfl⟩ := D.exists_isParallelOn hs hγ (hφs ha') v
  rw [D.parallelTransportAlong_apply hs hγ (hφs ha') (hφs hb') hX]
  exact D.parallelTransportAlong_apply hs' (hγ.comp hφ hφs) ha' hb'
    (hX.comp_right (contMDiffOn_iff_contDiffOn.mp hφ |>.differentiableOn one_ne_zero) hφs)

/-- **Transported bases**: the image of a basis of `V (γ a)` under transport to `γ b` is the
family of values at `b` of the parallel extensions of the basis. -/
theorem basis_map_parallelTransportAlong_apply (ha : a ∈ s) (hb : b ∈ s) {ι : Type*}
    (e : Module.Basis ι ℝ (V (γ a))) {X : ι → Π t, V (γ t)} (hX : ∀ i, D.IsParallelOn γ s (X i))
    (hXa : ∀ i, X i a = e i) (i : ι) :
    e.map (D.parallelTransportAlong hs hγ ha hb).toLinearEquiv i = X i b := by
  rw [Module.Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv, ← hXa i,
    D.parallelTransportAlong_apply hs hγ ha hb (hX i)]

/-! ### Metric connections -/

section Metric

variable [∀ x, PseudoInnerProductSpace ℝ (V x)] [IsContMDiffPseudoRiemannianBundle I 1 F V]
  {D}

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 1 M]
  [ContMDiffCovariantDerivative D 0] hγ in
/-- **Parallel sections of a metric connection have constant pairings** on an interval, in every
signature (O'Neill, Lemma 3.20). No regularity of the curve beyond that of the sections is
asked. -/
theorem IsPseudoMetricCompatible.inner_eq_of_isParallelOn (hm : D.IsPseudoMetricCompatible)
    (hX : D.IsParallelOn γ s X) (hY : D.IsParallelOn γ s Y) (ha : a ∈ s) (hb : b ∈ s) :
    pseudoInner ℝ (X b) (Y b) = pseudoInner ℝ (X a) (Y a) := by
  rcases s.subsingleton_or_nontrivial with hss | hsn
  · rw [hss hb ha]
  have hu := hs.uniqueDiffOn hsn
  have hdiff : DifferentiableOn ℝ (fun t ↦ pseudoInner ℝ (X t) (Y t)) s := fun t ht ↦
    mdifferentiableWithinAt_iff_differentiableWithinAt.mp
      ((hX.1 t ht).pseudoInner_bundle (hY.1 t ht))
  refine hs.convex.is_const_of_fderivWithin_eq_zero hdiff (fun t ht ↦ ?_) hb ha
  refine ContinuousLinearMap.ext_ring ?_
  rw [fderivWithin_derivWithin, hm.derivWithin_inner_covDerivWithin (hu t ht) (hX.1 t ht)
    (hY.1 t ht), hX.2 t ht, hY.2 t ht, pseudoInner_zero_left, pseudoInner_zero_right, add_zero,
    zero_apply]

/-- **Parallel transport is an isometry** of the fibre metric of a metric connection, in every
signature (O'Neill, Lemma 3.20). -/
theorem IsPseudoMetricCompatible.inner_parallelTransportAlong (hm : D.IsPseudoMetricCompatible)
    (ha : a ∈ s) (hb : b ∈ s) (v w : V (γ a)) :
    pseudoInner ℝ (D.parallelTransportAlong hs hγ ha hb v)
        (D.parallelTransportAlong hs hγ ha hb w) = pseudoInner ℝ v w := by
  obtain ⟨X, hX, rfl⟩ := D.exists_isParallelOn hs hγ ha v
  obtain ⟨Y, hY, rfl⟩ := D.exists_isParallelOn hs hγ ha w
  rw [D.parallelTransportAlong_apply hs hγ ha hb hX, D.parallelTransportAlong_apply hs hγ ha hb hY]
  exact hm.inner_eq_of_isParallelOn hs hX hY ha hb

/-- **Transported frames** (O'Neill, Corollary 3.46): the image of a basis of `V (γ a)` under
parallel transport has the Gram matrix of the basis, so an orthonormal frame transports to an
orthonormal frame. -/
theorem IsPseudoMetricCompatible.inner_basis_map_parallelTransportAlong
    (hm : D.IsPseudoMetricCompatible) (ha : a ∈ s) (hb : b ∈ s) {ι : Type*}
    (e : Module.Basis ι ℝ (V (γ a))) (i j : ι) :
    pseudoInner ℝ (e.map (D.parallelTransportAlong hs hγ ha hb).toLinearEquiv i)
        (e.map (D.parallelTransportAlong hs hγ ha hb).toLinearEquiv j) =
      pseudoInner ℝ (e i) (e j) := by
  simp only [Module.Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv]
  exact hm.inner_parallelTransportAlong hs hγ ha hb (e i) (e j)

end Metric

end CovariantDerivative

namespace CovariantDerivative

section Geodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)] [FiniteDimensional ℝ E]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} {γ : ℝ → M} {s : Set ℝ}
  {a b : ℝ} {X : Π t, TangentSpace I (γ t)}

/-- **A parallel field keeps its pairing with the velocity of a geodesic**, for a metric
connection: in particular a parallel field orthogonal to the velocity at one parameter is
orthogonal to it on the whole interval. -/
theorem IsGeodesicOn.pseudoInner_velocityWithin_eq (hm : cov.IsPseudoMetricCompatible)
    (h : cov.IsGeodesicOn γ s) (hX : cov.IsParallelOn γ s X) (hs : s.OrdConnected) (ha : a ∈ s)
    (hb : b ∈ s) :
    pseudoInner ℝ (X b) (velocityWithin I γ s b).2 =
      pseudoInner ℝ (X a) (velocityWithin I γ s a).2 :=
  hm.inner_eq_of_isParallelOn hs hX h.isParallelOn_velocityWithin ha hb

end Geodesic

end CovariantDerivative
