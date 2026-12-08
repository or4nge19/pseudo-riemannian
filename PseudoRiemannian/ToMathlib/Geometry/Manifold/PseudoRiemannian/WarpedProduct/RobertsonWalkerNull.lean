/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.WarpedProduct.RobertsonWalker
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.WarpedProduct.NullLift

/-!
# Radial null congruences of generalized Robertson–Walker spacetimes

On the time axis `(J, -dt²)` the unit field `∂_t` is parallel for every metric connection
(`RobertsonWalker.cov_unitTime`): `⟪∇ ∂_t, ∂_t⟫ = 0` and the axis is one-dimensional. The gradient
of a scale factor is `-ȧ ∂_t` (`RobertsonWalker.gradient_comp_val`).

So on every warped product `J ×_a F` over the time axis, with any fibre `F`, the null lift
`k = a⁻¹ ∂̃_t + a⁻² P̃` of a unit field `P` of `F` is null (`RobertsonWalker.inner_nullLift`), and
it is geodesic exactly where `P` is: `∇_k k = a⁻⁴ (∇^F_P P)~`
(`RobertsonWalker.cov_nullLift_self`). Across the fibre its derivative is
`∇_w k = -(a⁻¹ ⟪w, P⟫) (grad a)~ + a⁻² (∇^F_w P + ȧ w)~` (`RobertsonWalker.cov_nullLift_inrT`),
and `a⁻² (∇^F_w P + ȧ w)~` for `w ⊥ P` (`cov_nullLift_inrT_of_inner_eq_zero`).
With `P` the polar field of a round sphere these are the radial light cones of a closed
Robertson–Walker spacetime, parametrized by the affine parameter `dλ = a dt`.

## Main statements

* `PseudoRiemannian.RobertsonWalker.velocity_eq_smul_unitTime`: the velocity of a curve of the
  time axis is its ordinary derivative times `∂_t`.
* `PseudoRiemannian.RobertsonWalker.cov_unitTime`, `gradient_comp_val`.
* `PseudoRiemannian.RobertsonWalker.inner_nullLift`, `cov_nullLift_self`, `cov_nullLift_inrT`,
  `cov_nullLift_inrT_of_inner_eq_zero`.
* `PseudoRiemannian.RobertsonWalker.contDiffOn_two_of_contMDiffCovariantDerivative`: a `C¹`
  metric with a regular Levi-Civita connection has a `C²` scale factor.

## Hypotheses

* `hg`, the base metric is `-dt²`. FORCED for nullity: with `+dt²` the lift of a unit field has
  `⟪k, k⟫ = 2 / a²`.
* `hP : ⟪P, P⟫ = 1`. FORCED: `⟪k, k⟫ = (-1 + ⟪P, P⟫) / a²` (`IsWarpedProduct.inner_nullLift`).
* `hw : ⟪w, P⟫ = 0` in `cov_nullLift_inrT_of_inner_eq_zero`. FORCED where `ȧ ≠ 0`: it removes
  the horizontal term `-(a⁻¹ ⟪w, P⟫) (grad a)~ = (ȧ / a) ⟪w, P⟫ ∂̃_t` of `cov_nullLift_inrT`.
* `ha`, differentiability of the scale factor at the point, and the Levi-Civita hypotheses:
  ROUTE, as in `IsWarpedProduct.cov_nullLift_self`.
* `hp : ⟪V p, V p⟫ ≠ 0` in `contDiffOn_two_of_contMDiffCovariantDerivative`. FORCED: over a
  fibre of dimension `0` every `V` vanishes and the metric is `-dt²` for every positive `a`, so a
  positive `a` that is not `C²` meets the other hypotheses. `hV`, the regularity of `V` at `p`,
  is ROUTE: a vector `v` with `⟪v, v⟫ ≠ 0` extends to a smooth field near `p`, so the statement
  should hold with `hV` deleted; `docs/FidelityAudit.md` records it.
* `[ContMDiffCovariantDerivative cov 1]` there. FORCED: for `a = 1 + t |t|` on `(-1/2, 1/2)` the
  metric is `C¹` (`a²` is) and has a Levi-Civita connection, but `a` is not `C²` at `0`. The
  regularity class is applied to the global smooth section `∂̃_t` itself, so the statement takes
  no Hausdorff or `C²`-bundle hypothesis (the germ form `CovariantDerivative.contMDiffAt` would ask
  `[T2Space F]` and `[ContMDiffVectorBundle 2 …]`).
-/

public section

open NormedSpace ContinuousLinearMap CovariantDerivative PseudoRiemannian TopologicalSpace
open scoped Manifold ContDiff Topology

namespace PseudoRiemannian.RobertsonWalker

/-- **The velocity of a curve of the time axis** is its ordinary derivative times `∂_t`. -/
theorem velocity_eq_smul_unitTime {J : Opens ℝ} {τ : ℝ → J} {t d : ℝ}
    (hτ : HasDerivAt (fun s ↦ (τ s : ℝ)) d t) :
    (velocity 𝓘(ℝ, ℝ) τ t).2 = d • unitTime J (τ t) := by
  apply (tangentSpaceCastModel 𝓘(ℝ, ℝ) (τ t)).injective
  rw [Opens.tangentSpaceCastModel_velocity hτ.differentiableAt, hτ.deriv, map_smul, unitTime,
    ContinuousLinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]

variable {J : Opens ℝ} [∀ b : J, PseudoInnerProductSpace ℝ (TangentSpace 𝓘(ℝ, ℝ) b)]
  (hg : ∀ (b : J) (u v : TangentSpace 𝓘(ℝ, ℝ) b), inner ℝ u v =
    timeForm b (tangentSpaceCastModel 𝓘(ℝ, ℝ) b u) (tangentSpaceCastModel 𝓘(ℝ, ℝ) b v))
include hg

/-- **`∂_t` is parallel** for every metric connection of the time axis: `⟪∇_a ∂_t, ∂_t⟫` is half the
derivative of `⟪∂_t, ∂_t⟫ = -1`, and the axis is one-dimensional. -/
theorem cov_unitTime [IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, ℝ) 1 ℝ
      (TangentSpace 𝓘(ℝ, ℝ) : J → Type _)]
    {cov : CovariantDerivative 𝓘(ℝ, ℝ) ℝ (TangentSpace 𝓘(ℝ, ℝ) : J → Type _)}
    (hcov : cov.IsMetricCompatible) (b : J) : cov (unitTime J) b = 0 := by
  refine ContinuousLinearMap.ext fun a ↦ ?_
  have hU : MDiffAt (T% (unitTime J)) b :=
    ((contMDiff_unitTime J) b).mdifferentiableAt (by simp)
  have h := hcov.mvfderiv_inner_eq (FiberBundle.extend ℝ a) hU hU
  have hc : (fun y : J ↦ inner ℝ (unitTime J y) (unitTime J y)) = fun _ ↦ (-1 : ℝ) :=
    funext (inner_unitTime_self hg)
  change mvfderiv 𝓘(ℝ, ℝ) (fun y : J ↦ inner ℝ (unitTime J y) (unitTime J y)) b _ =
    inner ℝ (cov (unitTime J) b _) (unitTime J b) + inner ℝ (unitTime J b) (cov (unitTime J) b _)
    at h
  rw [hc, mvfderiv_const, zero_apply, FiberBundle.extend_apply_self,
    PseudoInnerProductSpace.inner_comm (cov (unitTime J) b a), inner_unitTime_left hg] at h
  have h0 : tangentSpaceCastModel 𝓘(ℝ, ℝ) b (cov (unitTime J) b a) = 0 := by linarith
  simpa using congrArg (tangentSpaceCastModel 𝓘(ℝ, ℝ) b).symm h0

/-- **The gradient of a scale factor** on the time axis is `-ȧ ∂_t`. -/
theorem gradient_comp_val {a : ℝ → ℝ} {b : J} (hb : DifferentiableAt ℝ a b) :
    gradient 𝓘(ℝ, ℝ) (a ∘ Subtype.val) b = -deriv a b • unitTime J b := by
  refine gradient_eq_iff.mpr fun w ↦ ?_
  rw [PseudoInnerProductSpace.real_inner_smul_left, inner_unitTime_left hg,
    Opens.mvfderiv_comp_val, hb.hasDerivAt.hasFDerivAt.fderiv]
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  ring

variable {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF 2 F]
  [∀ p : F, PseudoInnerProductSpace ℝ (TangentSpace IF p)]
  [∀ x : ↥J × F, PseudoInnerProductSpace ℝ (TangentSpace (𝓘(ℝ, ℝ).prod IF) x)]
  {a : ℝ → ℝ} (hW : IsWarpedProduct 𝓘(ℝ, ℝ) IF F (a ∘ (Subtype.val : J → ℝ)))
  {P : Π p : F, TangentSpace IF p} {x : ↥J × F}
include hW

omit [FiniteDimensional ℝ EF] [IsManifold IF 2 F] in
/-- **The null lift of a unit field is null** in every warped product over the time axis. -/
theorem inner_nullLift (hP : inner ℝ (P x.2) (P x.2) = 1) :
    inner ℝ (nullLift 𝓘(ℝ, ℝ) IF (a ∘ Subtype.val) (unitTime J) P x)
      (nullLift 𝓘(ℝ, ℝ) IF (a ∘ Subtype.val) (unitTime J) P x) = 0 := by
  rw [hW.inner_nullLift, inner_unitTime_self hg, hP]
  simp

variable [IsContMDiffPseudoRiemannianBundle 𝓘(ℝ, ℝ) 1 ℝ (TangentSpace 𝓘(ℝ, ℝ) : J → Type _)]
  [IsContMDiffPseudoRiemannianBundle IF 1 EF (TangentSpace IF : F → Type _)]
  [IsContMDiffPseudoRiemannianBundle (𝓘(ℝ, ℝ).prod IF) 1 (ℝ × EF)
    (TangentSpace (𝓘(ℝ, ℝ).prod IF) : ↥J × F → Type _)]
  {cov : CovariantDerivative (𝓘(ℝ, ℝ).prod IF) (ℝ × EF)
    (TangentSpace (𝓘(ℝ, ℝ).prod IF) : ↥J × F → Type _)}
  {covB : CovariantDerivative 𝓘(ℝ, ℝ) ℝ (TangentSpace 𝓘(ℝ, ℝ) : J → Type _)}
  {covF : CovariantDerivative IF EF (TangentSpace IF : F → Type _)}
  (hcov : cov.IsLeviCivitaConnection) (hcovB : covB.IsLeviCivitaConnection)
  (hcovF : covF.IsLeviCivitaConnection)
include hcov hcovB hcovF

omit hg in
/-- **The scale factor is `C²`** on every warped product `J ×_a F` over the time axis whose metric
is `C¹` and whose Levi-Civita connection is regular (`ContMDiffCovariantDerivative cov 1`), given
one point `p` of the fibre and a `C¹` field `V` of `F` with `⟪V p, V p⟫ ≠ 0`. Along `t ↦ (t, p)`,
`⟪Ṽ, Ṽ⟫ = a² ⟪V p, V p⟫` makes `a` `C¹`, and `⟪∇_Ṽ ∂̃_t, Ṽ⟫ = a ȧ ⟪V p, V p⟫` (O'Neill 7.35,
`IsWarpedProduct.cov_liftB_inrT`, with `∂̃_t` smooth) makes `ȧ` `C¹`. -/
theorem contDiffOn_two_of_contMDiffCovariantDerivative
    [ContMDiffCovariantDerivative cov 1] {V : Π p : F, TangentSpace IF p} {p : F}
    (hV : CMDiffAt 1 (T% V) p) (hp : inner ℝ (V p) (V p) ≠ 0) : ContDiffOn ℝ 2 a J := by
  have hK (b : J) : ContMDiffAt (𝓘(ℝ, ℝ).prod IF) (𝓘(ℝ, ℝ).prod IF).tangent 1
      (T% (liftF 𝓘(ℝ, ℝ) IF V)) ((b, p) : ↥J × F) :=
    contMDiffAt_liftF (x := ((b, p) : ↥J × F)) hV
  have hι (b : J) : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod IF) 1 (fun b' : J ↦ (b', p)) b :=
    contMDiffAt_id.prodMk contMDiffAt_const
  have hpos (s : ℝ) (hs : s ∈ J) : 0 < a s := hW.pos ⟨s, hs⟩
  -- `a` is `C¹`: `⟪Ṽ, Ṽ⟫ = a² ⟪V p, V p⟫` along `t ↦ (t, p)`
  have hC1 (t : ℝ) (ht : t ∈ J) : ContDiffAt ℝ 1 a t := by
    have h1 := ((hK ⟨t, ht⟩).inner_tangentSpace (hK ⟨t, ht⟩)).comp (⟨t, ht⟩ : J) (hι ⟨t, ht⟩)
    have h2 : ((fun y ↦ inner ℝ (liftF 𝓘(ℝ, ℝ) IF V y) (liftF 𝓘(ℝ, ℝ) IF V y)) ∘
        fun b' : J ↦ ((b', p) : ↥J × F)) =
        fun b : J ↦ (fun s ↦ a s ^ 2 * inner ℝ (V p) (V p)) (b : ℝ) := by
      funext b
      simp only [Function.comp_apply, liftF_apply, hW.inner_inrT_inrT]
    rw [h2] at h1
    have h3 : ContDiffAt ℝ 1 (fun s ↦ a s ^ 2 * inner ℝ (V p) (V p)) t :=
      contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_subtype_iff (x := (⟨t, ht⟩ : J))).mp h1)
    refine ((h3.div_const (inner ℝ (V p) (V p))).sqrt (by
      rw [mul_div_cancel_right₀ _ hp]
      exact pow_ne_zero 2 (hpos t ht).ne')).congr_of_eventuallyEq ?_
    filter_upwards [J.isOpen.mem_nhds ht] with s hs
    rw [mul_div_cancel_right₀ _ hp, Real.sqrt_sq (hpos s hs).le]
  -- `ȧ` is `C¹`: `⟪∇_Ṽ ∂̃_t, Ṽ⟫ = a ȧ ⟪V p, V p⟫` along `t ↦ (t, p)`
  have hU : ContMDiff (𝓘(ℝ, ℝ).prod IF) (𝓘(ℝ, ℝ).prod IF).tangent ∞
      (T% (liftB 𝓘(ℝ, ℝ) IF (F := F) (unitTime J))) :=
    contMDiff_liftB (contMDiff_unitTime J)
  have hD (t : ℝ) (ht : t ∈ J) : ContDiffAt ℝ 1 (deriv a) t := by
    -- `∂̃_t` is a global smooth section: the regularity class applies to it directly
    have hcovU := ((ContMDiffCovariantDerivative.contMDiff (cov := cov) (k := 1)).contMDiff
      (hU.of_le (by norm_num)).contMDiffOn).contMDiffAt
      (Filter.univ_mem (f := 𝓝 ((⟨t, ht⟩, p) : ↥J × F)))
    have happ := ContMDiffAt.clm_bundle_apply (b := id) hcovU (hK ⟨t, ht⟩)
    have h1 := (happ.inner_tangentSpace (hK ⟨t, ht⟩)).comp (⟨t, ht⟩ : J) (hι ⟨t, ht⟩)
    have h2 : ((fun y ↦ inner ℝ (cov (liftB 𝓘(ℝ, ℝ) IF (unitTime J)) y
          (liftF 𝓘(ℝ, ℝ) IF V y)) (liftF 𝓘(ℝ, ℝ) IF V y)) ∘
        fun b' : J ↦ ((b', p) : ↥J × F)) =
        fun b : J ↦ (fun s ↦ a s * deriv a s * inner ℝ (V p) (V p)) (b : ℝ) := by
      funext b
      have hf : MDiffAt (a ∘ (Subtype.val : J → ℝ)) b :=
        ((hC1 b b.2).differentiableAt one_ne_zero).mdifferentiableAt.comp b
          ((contMDiff_subtype_val (n := 1) b).mdifferentiableAt one_ne_zero)
      have hY : MDiffAt (T% (unitTime J)) b :=
        ((contMDiff_unitTime J) b).mdifferentiableAt (by simp)
      have h0 := (hpos b b.2).ne'
      simp only [Function.comp_apply, liftF_apply]
      rw [hW.cov_liftB_inrT hcov hcovB hcovF (x := ((b, p) : ↥J × F)) hf hY,
        mvfderiv_unitTime, PseudoInnerProductSpace.real_inner_smul_left, hW.inner_inrT_inrT]
      simp only [Function.comp_apply]
      field_simp
    rw [h2] at h1
    have h3 : ContDiffAt ℝ 1 (fun s ↦ a s * deriv a s * inner ℝ (V p) (V p)) t :=
      contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_subtype_iff (x := (⟨t, ht⟩ : J))).mp h1)
    have h4 : ContDiffAt ℝ 1 (fun s ↦ a s * inner ℝ (V p) (V p)) t :=
      (hC1 t ht).mul contDiffAt_const
    refine (h3.div h4 (mul_ne_zero (hpos t ht).ne' hp)).congr_of_eventuallyEq ?_
    filter_upwards [J.isOpen.mem_nhds ht] with s hs
    have := (hpos s hs).ne'
    simp only [Pi.div_apply]
    field_simp
  show ContDiffOn ℝ (1 + 1) a J
  exact (contDiffOn_succ_iff_deriv_of_isOpen J.isOpen).mpr
    ⟨fun t ht ↦ ((hC1 t ht).differentiableAt one_ne_zero).differentiableWithinAt, by simp,
      fun t ht ↦ (hD t ht).contDiffWithinAt⟩

/-- **The radial null congruence**: `∇_k k = a⁻⁴ (∇^F_P P)~` for the null lift of a unit field `P`,
so `k` is an affinely parametrized null geodesic field where `P` is geodesic. The horizontal terms
cancel because `∂_t` is parallel and `grad a = -ȧ ∂_t`. -/
theorem cov_nullLift_self (ha : DifferentiableAt ℝ a x.1) (hP : MDiffAt (T% P) x.2)
    (hPP : inner ℝ (P x.2) (P x.2) = 1) :
    cov (nullLift 𝓘(ℝ, ℝ) IF (a ∘ Subtype.val) (unitTime J) P) x
        (nullLift 𝓘(ℝ, ℝ) IF (a ∘ Subtype.val) (unitTime J) P x) =
      inrT 𝓘(ℝ, ℝ) IF x ((a x.1 ^ 4)⁻¹ • covF P x.2 (P x.2)) := by
  have hf : MDiffAt (a ∘ (Subtype.val : J → ℝ)) x.1 :=
    ha.mdifferentiableAt.comp x.1 ((contMDiff_subtype_val (n := 1) x.1).mdifferentiableAt
      one_ne_zero)
  have hU : MDiffAt (T% (unitTime J)) x.1 :=
    ((contMDiff_unitTime J) x.1).mdifferentiableAt (by simp)
  rw [hW.cov_nullLift_self hcov hcovB hcovF hf hU hP, cov_unitTime hg hcovB.isMetricCompatible,
    gradient_comp_val hg ha, hPP, Opens.mvfderiv_comp_val, ha.hasDerivAt.hasFDerivAt.fderiv]
  simp only [_root_.zero_apply, unitTime, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul, Function.comp_apply]
  have h0 : (0 : TangentSpace 𝓘(ℝ, ℝ) x.1) - (deriv a x.1 / a x.1) •
      (tangentSpaceCastModel 𝓘(ℝ, ℝ) x.1).symm 1 -
      (1 / a x.1) • -deriv a x.1 • (tangentSpaceCastModel 𝓘(ℝ, ℝ) x.1).symm 1 = 0 := by
    module
  rw [h0, smul_zero, map_zero, zero_add]

omit hg in
/-- **The derivative of the radial null congruence across the fibre**: for every vertical `w`,
`∇_w k = -(a⁻¹ ⟪w, P⟫) (grad a)~ + a⁻² (∇^F_w P + ȧ w)~`, the instance of
`IsWarpedProduct.cov_nullLift_inrT` with `U = ∂_t`. With the base metric `-dt²` the gradient is
`-ȧ ∂_t` (`gradient_comp_val`). -/
theorem cov_nullLift_inrT (ha : DifferentiableAt ℝ a x.1) (hP : MDiffAt (T% P) x.2)
    (w : TangentSpace IF x.2) :
    cov (nullLift 𝓘(ℝ, ℝ) IF (a ∘ Subtype.val) (unitTime J) P) x (inrT 𝓘(ℝ, ℝ) IF x w) =
      inlT 𝓘(ℝ, ℝ) IF x
          (-((a x.1)⁻¹ * inner ℝ w (P x.2)) • gradient 𝓘(ℝ, ℝ) (a ∘ Subtype.val) x.1) +
        inrT 𝓘(ℝ, ℝ) IF x ((a x.1 ^ 2)⁻¹ • (covF P x.2 w + deriv a x.1 • w)) := by
  have hf : MDiffAt (a ∘ (Subtype.val : J → ℝ)) x.1 :=
    ha.mdifferentiableAt.comp x.1 ((contMDiff_subtype_val (n := 1) x.1).mdifferentiableAt
      one_ne_zero)
  have hU : MDiffAt (T% (unitTime J)) x.1 :=
    ((contMDiff_unitTime J) x.1).mdifferentiableAt (by simp)
  rw [hW.cov_nullLift_inrT hcov hcovB hcovF hf hU hP, Opens.mvfderiv_comp_val,
    ha.hasDerivAt.hasFDerivAt.fderiv]
  simp only [unitTime, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul, Function.comp_apply]

omit hg in
/-- **The derivative of the radial null congruence across `P`**: for `w ⊥ P`,
`∇_w k = a⁻² (∇^F_w P + ȧ w)~`. -/
theorem cov_nullLift_inrT_of_inner_eq_zero (ha : DifferentiableAt ℝ a x.1)
    (hP : MDiffAt (T% P) x.2) (w : TangentSpace IF x.2) (hw : inner ℝ w (P x.2) = 0) :
    cov (nullLift 𝓘(ℝ, ℝ) IF (a ∘ Subtype.val) (unitTime J) P) x (inrT 𝓘(ℝ, ℝ) IF x w) =
      inrT 𝓘(ℝ, ℝ) IF x ((a x.1 ^ 2)⁻¹ • (covF P x.2 w + deriv a x.1 • w)) := by
  rw [cov_nullLift_inrT hW hcov hcovB hcovF ha hP w, hw, mul_zero, neg_zero, zero_smul, map_zero,
    zero_add]

end PseudoRiemannian.RobertsonWalker
