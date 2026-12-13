/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.NullScreen
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Symmetries

/-!
# The screen curvature of a null direction

For a metric connection, the tidal map `v ↦ R(v, k)k` of a tangent vector `k` takes its values in
the orthogonal hyperplane `kᗮ` (curvature is skew for the metric) and kills the generator line
(`R(k, k) = 0`). It therefore descends to an endomorphism of the null screen `kᗮ / ℝ k`, the
*screen curvature*, by the same quotient construction as the optical endomorphism
(`CovariantDerivative.opticalEndomorphism`). Its trace is the Ricci curvature `Ric(k, k)`, with no
frame, no nullness and no signature hypothesis, and for a torsion-free connection it is
self-adjoint for the screen metric. In a screen frame `e i` with diagonal Gram matrix `ε i` the
trace reads `Ric(k, k) = Σ ⟪R(e i, k)k, e i⟫ / ε i`; for the negative definite screen of a nonzero
null vector in coindex one, `Ric(k, k) = -Σ ⟪R(e i, k)k, e i⟫`, the curvature term of the null
index form.

## Main definitions

* `CovariantDerivative.screenCurvature`: the class of `v ∈ kᗮ` goes to the class of `R(v, k)k`.

## Main statements

* `CovariantDerivative.IsPseudoMetricCompatible.curvatureTensor_mem_orthogonal`: `R(v, k)k ⊥ k`.
* `CovariantDerivative.trace_screenCurvature`: the trace of the screen curvature is `Ric(k, k)`.
* `CovariantDerivative.isSelfAdjoint_screenCurvature`: self-adjointness for a torsion-free
  connection.
* `CovariantDerivative.ricci_eq_sum_screen`, `CovariantDerivative.ricci_eq_neg_sum_screen`:
  `Ric(k, k)` in a screen frame.

## Implementation notes

The trace identity beats the frame computations of O'Neill and of Hawking–Ellis (an adapted null
tetrad in dimension four) by holding on the intrinsic screen, for every metric connection, every
tangent vector and every signature; the frame readout allows any nondegenerate diagonal screen
Gram matrix. Nullness of `k` is forced in the frame readout: for `k` timelike in Minkowski space
the classes of the `dim - 2` screen vectors miss a direction of the `(dim - 1)`-dimensional
screen `kᗮ`.

## References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press
  (1983), Definition 3.51 and Proposition 3.36.
* S. W. Hawking, G. F. R. Ellis, *The Large Scale Structure of Space-Time*, Cambridge University
  Press (1973), §4.2.
-/

public section

open Bundle Module Submodule PseudoInnerProductSpace
open scoped Manifold ContDiff

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]

/-- The tidal vector `R(v, k)k` is orthogonal to `k`, for every `v`, for a metric connection. -/
theorem IsPseudoMetricCompatible.curvatureTensor_mem_orthogonal
    (hm : cov.IsPseudoMetricCompatible) (x : M) (k v : TangentSpace I x) :
    cov.curvatureTensor x v k k ∈ orthogonalHyperplane k := by
  rw [mem_orthogonal_span_singleton]
  have h := hm.inner_curvatureTensor x v k k k
  rw [real_pseudoInner_comm] at h
  linarith

/-- The tidal map `v ↦ R(v, k)k` kills the generator line inside `kᗮ`. -/
theorem screenLine_le_ker_tidal (hm : cov.IsPseudoMetricCompatible) (x : M)
    (k : TangentSpace I x) :
    screenLine k ≤ LinearMap.ker
      (((({ toFun := fun w ↦ cov.curvatureTensor x w k k
            map_add' := fun a b ↦ by simp
            map_smul' := fun a b ↦ by simp } : TangentSpace I x →ₗ[ℝ] TangentSpace I x)).codRestrict
          (orthogonalHyperplane k) (hm.curvatureTensor_mem_orthogonal x k)).comp
        (orthogonalHyperplane k).subtype) := by
  intro v hv
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (Submodule.mem_comap.mp hv)
  have hc' : (v : TangentSpace I x) = c • k := hc.symm
  rw [LinearMap.mem_ker]
  exact Subtype.ext (by simp [hc'])

/-- The *screen curvature* along `k`: the class of `v ∈ kᗮ` goes to the class of `R(v, k)k`, an
endomorphism of the null screen `kᗮ / ℝ k` for a metric connection. -/
@[expose] noncomputable def screenCurvature (hm : cov.IsPseudoMetricCompatible) (x : M)
    (k : TangentSpace I x) : Module.End ℝ (NullScreen k) :=
  (screenLine k).mapQ (screenLine k)
    ((({ toFun := fun w ↦ cov.curvatureTensor x w k k
         map_add' := fun a b ↦ by simp
         map_smul' := fun a b ↦ by simp } : TangentSpace I x →ₗ[ℝ] TangentSpace I x).codRestrict
        (orthogonalHyperplane k) (hm.curvatureTensor_mem_orthogonal x k)).comp
      (orthogonalHyperplane k).subtype)
    fun v hv ↦ by
      rw [Submodule.mem_comap, LinearMap.mem_ker.mp (screenLine_le_ker_tidal hm x k hv)]
      exact Submodule.zero_mem _

/-- The screen curvature on a class: `[v] ↦ [R(v, k)k]`. -/
@[simp]
theorem screenCurvature_mk (hm : cov.IsPseudoMetricCompatible) {x : M} {k : TangentSpace I x}
    (v : orthogonalHyperplane k) :
    screenCurvature hm x k (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (⟨cov.curvatureTensor x v k k,
        hm.curvatureTensor_mem_orthogonal x k v⟩ : orthogonalHyperplane k) :=
  rfl

/-- **The trace of the screen curvature is the Ricci curvature** `Ric(k, k)`, for every metric
connection and every tangent vector `k`, in every signature. -/
theorem trace_screenCurvature (hm : cov.IsPseudoMetricCompatible) (x : M)
    (k : TangentSpace I x) :
    LinearMap.trace ℝ _ (screenCurvature hm x k) = cov.ricci x k k := by
  rw [ricci_apply]
  have h := LinearMap.trace_pow_succ_eq_trace_subquotient (orthogonalHyperplane k)
    (screenLine k) _ (hm.curvatureTensor_mem_orthogonal x k) (screenLine_le_ker_tidal hm x k) 0
  rw [zero_add, pow_one, pow_one] at h
  rw [h]
  congr 1
  ext z
  rfl

/-- **The screen curvature is self-adjoint** for the screen metric when the connection is
torsion-free, by the pair symmetry of the lowered curvature tensor. -/
theorem isSelfAdjoint_screenCurvature [IsManifold I 3 M] (hm : cov.IsPseudoMetricCompatible)
    (ht : cov.torsion = 0) (x : M) (k : TangentSpace I x) :
    (screenMetric k).IsSelfAdjoint (screenCurvature hm x k) := by
  have key (v w : TangentSpace I x) : pseudoInner ℝ (cov.curvatureTensor x v k k) w =
      pseudoInner ℝ v (cov.curvatureTensor x w k k) := by
    rw [hm.inner_curvatureTensor_pair_swap ht x v k k w, hm.inner_curvatureTensor x k w v k,
      cov.curvatureTensor_swap x k w, neg_apply, pseudoInner_neg_right,
      neg_neg]
  intro v w
  induction v using Submodule.Quotient.induction_on with
  | _ v =>
    induction w using Submodule.Quotient.induction_on with
    | _ w => simpa [screenCurvature, screenMetric, pseudoInnerSL_apply (𝕜 := ℝ)] using key v w

/-- **Ricci curvature in a screen frame.** For a nonzero null `k` and vectors `e i` orthogonal to
`k`, with diagonal Gram matrix of nonzero entries `ε i` and as many as the screen has dimensions,
`Ric(k, k) = Σ ⟪R(e i, k)k, e i⟫ / ε i`. -/
theorem ricci_eq_sum_screen (hm : cov.IsPseudoMetricCompatible) {x : M} {k : TangentSpace I x}
    (hk : IsNull k) {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → TangentSpace I x}
    {ε : ι → ℝ} (hd : finrank ℝ E = Fintype.card ι + 2) (hε : ∀ i, ε i ≠ 0)
    (he : ∀ i j, pseudoInner ℝ (e i) (e j) = if i = j then ε i else 0)
    (hperp : ∀ i, pseudoInner ℝ k (e i) = 0) :
    cov.ricci x k k = ∑ i, pseudoInner ℝ (cov.curvatureTensor x (e i) k k) (e i) / ε i := by
  let c : ι → NullScreen k := fun i ↦
    Submodule.Quotient.mk ⟨e i, mem_orthogonal_span_singleton.mpr (hperp i)⟩
  have hc (i j : ι) : screenMetric k (c i) (c j) = if i = j then ε i else 0 := by
    simpa [c, screenMetric, pseudoInnerSL_apply (𝕜 := ℝ)] using he i j
  have hli : LinearIndependent ℝ c :=
    LinearMap.BilinForm.linearIndependent_of_iIsOrtho
      (fun i j hij ↦ (hc i j).trans (ite_eq_right hij)) fun i ↦ by
        rw [hc, ite_eq_left rfl]
        exact hε i
  have hE : finrank ℝ (TangentSpace I x) = finrank ℝ E := rfl
  have hcard : Fintype.card ι = finrank ℝ (NullScreen k) := by
    rw [finrank_nullScreen hk, hE]
    omega
  let b := basisOfLinearIndependentOfCardEqFinrank' c hli hcard
  have hb : ⇑b = c := coe_basisOfLinearIndependentOfCardEqFinrank' c hli hcard
  have hcoord (i : ι) (z : NullScreen k) : b.repr z i = screenMetric k z (c i) / ε i := by
    have hlin : b.coord i = (ε i)⁻¹ • (screenMetric k).flip (c i) := b.ext fun j ↦ by
      rw [Module.Basis.coord_apply, Module.Basis.repr_self, LinearMap.smul_apply,
        LinearMap.BilinForm.flip_apply, hb, hc, Finsupp.single_apply, smul_eq_mul]
      by_cases h : j = i
      · subst h
        rw [ite_eq_left rfl, ite_eq_left rfl, inv_mul_cancel₀ (hε j)]
      · rw [ite_eq_right h, ite_eq_right h, mul_zero]
    have h := LinearMap.congr_fun hlin z
    rw [Module.Basis.coord_apply, LinearMap.smul_apply, LinearMap.BilinForm.flip_apply,
      smul_eq_mul] at h
    rw [h, div_eq_inv_mul]
  rw [← trace_screenCurvature hm x k, LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hcoord, hb]
  rfl

/-- **Ricci curvature in an orthonormal screen frame** of a nonzero null vector: with
`⟪e i, e j⟫ = -δ i j`, `Ric(k, k) = -Σ ⟪R(e i, k)k, e i⟫`. -/
theorem ricci_eq_neg_sum_screen (hm : cov.IsPseudoMetricCompatible) {x : M}
    {k : TangentSpace I x} (hk : IsNull k) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {e : ι → TangentSpace I x} (hd : finrank ℝ E = Fintype.card ι + 2)
    (he : ∀ i j, pseudoInner ℝ (e i) (e j) = if i = j then -1 else 0)
    (hperp : ∀ i, pseudoInner ℝ k (e i) = 0) :
    cov.ricci x k k = -∑ i, pseudoInner ℝ (cov.curvatureTensor x (e i) k k) (e i) := by
  rw [ricci_eq_sum_screen hm hk hd (ε := fun _ ↦ -1) (fun _ ↦ by norm_num) he hperp,
    ← Finset.sum_neg_distrib]
  simp only [div_neg, div_one]

end CovariantDerivative
