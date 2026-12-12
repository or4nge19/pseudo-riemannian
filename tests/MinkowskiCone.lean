/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.NullFocusing
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Flat
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.VectorSpace
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Neg
public meta import Lean.Util.CollectAxioms
public meta import Lean.Elab.Command

/-!
# The converging light cone of Minkowski space

On Minkowski space `ℝ³ × ℝ`, `⟪(x, t), (x', t')⟫ = ⟪x, x'⟫ - t t'`, with its flat connection,
the field `ℓ(x, t) = (-x / ‖x‖, 1)` is a null geodesic congruence converging to the spatial
origin, with expansion `-2 / ‖x‖`. The two rotations moving the generator's direction `e₀` towards
`e₁` and `e₂` commute with `ℓ`, so they are Lie-transported connecting fields; along the
generator `t ↦ ((R - t) e₀, t)` their Gram determinant is `(R - t)⁴`.

Every hypothesis of `CovariantDerivative.hasDerivAt_cutArea`,
`CovariantDerivative.hasDerivAt_arealRadius`, `CovariantDerivative.raychaudhuri_nullScreen_le`,
`CovariantDerivative.affine_duration_lt_of_negative_expansion` and
`CovariantDerivative.clock_comparison_of_null_congruence` holds on this congruence; the two
Lorentzian ones, stated in coindex one, are applied to the metric `-g`
(`PseudoRiemannian.negMetric`), with the same connection. The clock
comparison is saturated by the areal radius `R - t`, so its rigidity clause proves the cone
shear-free; the focusing bound is the arrival time `R - a` at the vertex.
-/

public noncomputable section

open Bundle CovariantDerivative NormedSpace PseudoRiemannian Filter Set Module
open scoped Manifold ContDiff Topology

namespace MinkowskiConeTest

local notation "F" => EuclideanSpace ℝ (Fin 3)
local notation "V" => F × ℝ
local notation "I" => 𝓘(ℝ, V)

attribute [local instance] PseudoInnerProductSpace.prodDiff tangentPseudoInnerProductSpace

instance : IsContMDiffPseudoRiemannianBundle I 1 V (TangentSpace I : V → Type _) :=
  ⟨(pseudoRiemannianMetricVectorSpace V).pseudoInner,
    (pseudoRiemannianMetricVectorSpace V).contMDiff.of_le le_top, fun _ _ _ ↦ rfl⟩

/-- The Minkowski form `⟪(x, t), (x', t')⟫ = ⟪x, x'⟫ - t t'`; the tangent spaces carry it. -/
local notation "g" => PseudoInnerProductSpace.prodDiffSL F ℝ

theorem g_apply (u v : V) : g u v = inner ℝ u.1 v.1 - u.2 * v.2 := by
  simp [PseudoInnerProductSpace.prodDiffSL_apply]
  ring

/-- The direction of the generator. -/
@[expose] def e₀ : F := EuclideanSpace.single 0 1

/-- **The converging null field** `ℓ(x, t) = (-x / ‖x‖, 1)`. -/
@[expose] def ℓ (y : V) : V := (-(‖y.1‖⁻¹ • y.1), 1)

/-- The infinitesimal rotation moving `e₀` towards `e_{i+1}`. -/
@[expose] def rot (i : Fin 2) : F →L[ℝ] F :=
  (EuclideanSpace.proj 0 : F →L[ℝ] ℝ).smulRight (EuclideanSpace.single i.succ 1) -
    (EuclideanSpace.proj i.succ : F →L[ℝ] ℝ).smulRight (EuclideanSpace.single 0 1)

/-- The connecting fields, as continuous linear maps. -/
@[expose] def connL (i : Fin 2) : V →L[ℝ] V :=
  (ContinuousLinearMap.inl ℝ F ℝ).comp ((rot i).comp (ContinuousLinearMap.fst ℝ F ℝ))

/-- The field `ℓ` as a section of the tangent bundle. -/
@[expose] def ℓT (y : V) : TangentSpace I y := ℓ y

/-- The connecting fields: the rotations acting on the spatial factor. -/
@[expose] def conn (i : Fin 2) (y : V) : TangentSpace I y := connL i y

/-- The generator through `(R e₀, 0)`. -/
@[expose] def gen (R t : ℝ) : V := ((R - t) • e₀, t)

/-! ### The field, its derivative and the generator -/

theorem norm_e₀ : ‖e₀‖ = 1 := by simp [e₀]

theorem gen_fst (R t : ℝ) : (gen R t).1 = (R - t) • e₀ := rfl

theorem norm_gen_fst {R t : ℝ} (ht : t < R) : ‖(gen R t).1‖ = R - t := by
  rw [gen_fst, norm_smul, norm_e₀, mul_one, Real.norm_of_nonneg (sub_nonneg.mpr ht.le)]

theorem gen_fst_ne_zero {R t : ℝ} (ht : t < R) : (gen R t).1 ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_gen_fst ht]
  exact (sub_pos.mpr ht).ne'

theorem ℓ_gen {R t : ℝ} (ht : t < R) : ℓ (gen R t) = (-e₀, 1) := by
  have h := (sub_pos.mpr ht).ne'
  rw [ℓ, norm_gen_fst ht, gen_fst, smul_smul, inv_mul_cancel₀ h, one_smul]

/-- The derivative of `ℓ` off the time axis: `v ↦ (-(v₁ / r - ⟪x, v₁⟫ x / r³), 0)`. -/
@[expose] def dℓ (y : V) : V →L[ℝ] V :=
  (ContinuousLinearMap.inl ℝ F ℝ).comp ((-(‖y.1‖⁻¹ • ContinuousLinearMap.id ℝ F -
    (‖y.1‖ ^ 3)⁻¹ • (innerSL ℝ y.1).smulRight y.1)).comp (ContinuousLinearMap.fst ℝ F ℝ))

theorem dℓ_apply (y v : V) :
    dℓ y v = (-(‖y.1‖⁻¹ • v.1 - ((‖y.1‖ ^ 3)⁻¹ * inner ℝ y.1 v.1) • y.1), 0) := by
  simp [dℓ, smul_smul]

theorem hasFDerivAt_ℓ {y : V} (hy : y.1 ≠ 0) : HasFDerivAt ℓ (dℓ y) y := by
  have hr : ‖y.1‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hsq : ‖y.1‖ ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have hn := (((hasFDerivAt_fst (𝕜 := ℝ) (p := y)).norm_sq).sqrt hsq).congr_of_eventuallyEq
    (Eventually.of_forall fun z : V ↦ (Real.sqrt_sq (norm_nonneg z.1)).symm)
  have hi := (hasDerivAt_inv hr).comp_hasFDerivAt y hn
  have hs := (hi.smul (hasFDerivAt_fst (𝕜 := ℝ) (p := y))).neg.prodMk
    (hasFDerivAt_const (1 : ℝ) y)
  have key : HasFDerivAt (fun z : V ↦ (-((‖z.1‖)⁻¹ • z.1), (1 : ℝ))) (dℓ y) y := by
    refine hs.congr_fderiv (ContinuousLinearMap.ext fun v ↦ Prod.ext ?_ ?_)
    · simp only [ContinuousLinearMap.prod_apply, _root_.neg_apply,
        _root_.add_apply, _root_.smul_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', innerSL_apply_apply, Function.comp_apply, dℓ_apply,
        Real.sqrt_sq (norm_nonneg _), smul_eq_mul]
      module
    · simp [dℓ_apply]
  exact key

theorem contDiffAt_ℓ {y : V} (hy : y.1 ≠ 0) {n : ℕ∞ω} : ContDiffAt ℝ n ℓ y :=
  (((contDiffAt_fst.norm ℝ hy).inv (norm_ne_zero_iff.mpr hy)).smul contDiffAt_fst).neg.prodMk
    contDiffAt_const

theorem eventually_fst_ne_zero {y : V} (hy : y.1 ≠ 0) : ∀ᶠ z in 𝓝 y, z.1 ≠ 0 :=
  (isOpen_ne_fun continuous_fst continuous_const).mem_nhds hy

theorem cov_ℓ {y : V} (hy : y.1 ≠ 0) (v : TangentSpace I y) :
    trivialTangent ℝ V ℓT y v = dℓ y v := by
  rw [trivialTangent_apply]
  change fderiv ℝ ℓ y v = _
  rw [(hasFDerivAt_ℓ hy).fderiv]

theorem dℓ_ℓ {y : V} (hy : y.1 ≠ 0) : dℓ y (ℓ y) = 0 := by
  have hr : ‖y.1‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  rw [dℓ_apply, ℓ]
  simp only [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  refine Prod.ext ?_ rfl
  have h : (‖y.1‖ ^ 3)⁻¹ * -(‖y.1‖⁻¹ * ‖y.1‖ ^ 2) = -(‖y.1‖⁻¹ * ‖y.1‖⁻¹) := by
    field_simp
  simp only [Prod.fst_zero]
  rw [h]
  module

theorem g_dℓ_comm (y u w : V) : g u (dℓ y w) = g w (dℓ y u) := by
  rw [g_apply, g_apply, dℓ_apply, dℓ_apply]
  simp only [inner_neg_right, inner_sub_right, real_inner_smul_right, mul_zero, sub_zero]
  rw [real_inner_comm u.1 w.1, real_inner_comm u.1 y.1, real_inner_comm w.1 y.1]
  ring

/-- The rotations are skew: `⟪x, rot i x⟫ = 0`. -/
theorem inner_rot_self (i : Fin 2) (x : F) : inner ℝ x (rot i x) = 0 := by
  simp [rot, inner_sub_right, real_inner_smul_right, EuclideanSpace.inner_single_right,
    mul_comm]

theorem rot_e₀ (i : Fin 2) : rot i e₀ = EuclideanSpace.single i.succ 1 := by
  simp [rot, e₀]

theorem mdifferentiableAt_conn (i : Fin 2) (y : V) :
    MDifferentiableAt I (I).tangent (fun z ↦ (⟨z, conn i z⟩ : TangentBundle I V)) y :=
  (contMDiffAt_vectorSpace_iff_contDiffAt (n := 1)).mpr
    (connL i).contDiff.contDiffAt |>.mdifferentiableAt one_ne_zero

theorem mlieBracket_ℓ_conn {y : V} (hy : y.1 ≠ 0) (i : Fin 2) :
    VectorField.mlieBracket I ℓT (conn i) y = 0 := by
  rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
  change VectorField.lieBracketWithin ℝ ℓ (connL i) univ y = 0
  rw [VectorField.lieBracketWithin_univ, VectorField.lieBracket_eq]
  show fderiv ℝ (connL i) y (ℓ y) - fderiv ℝ ℓ y (connL i y) = 0
  rw [(connL i).fderiv, (hasFDerivAt_ℓ hy).fderiv, dℓ_apply]
  have hrot := inner_rot_self i y.1
  simp only [connL, ℓ, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.inl_apply, map_neg, map_smul, hrot,
    mul_zero, zero_smul, sub_zero]
  simp

/-! ### The cut and its area -/

theorem connL_gen (i : Fin 2) (R t : ℝ) :
    connL i (gen R t) = ((R - t) • EuclideanSpace.single i.succ 1, 0) := by
  simp [connL, gen_fst, rot_e₀]

theorem gram_gen (R t : ℝ) :
    (Matrix.of fun i j ↦ pseudoInner ℝ
        (conn i (gen R t))
        (conn j (gen R t))) = ((R - t) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  change g (connL i (gen R t)) (connL j (gen R t)) = _
  rw [g_apply, connL_gen, connL_gen]
  simp only [real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_left,
    mul_zero, sub_zero, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : i = j
  · subst h
    simp
    ring
  · simp [h]

theorem det_gram_gen (R t : ℝ) : (Matrix.of fun i j ↦ pseudoInner ℝ
    (conn i (gen R t)) (conn j (gen R t))).det = (R - t) ^ 4 := by
  rw [gram_gen, Matrix.det_smul, Matrix.det_one, Fintype.card_fin]
  ring

theorem areaRadius_gen {R t : ℝ} (ht : t ≤ R) : √(√((Matrix.of fun i j ↦ pseudoInner ℝ
    (conn i (gen R t)) (conn j (gen R t))).det)) = R - t := by
  have h := sub_nonneg.mpr ht
  rw [det_gram_gen, show (R - t) ^ 4 = ((R - t) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity),
    Real.sqrt_sq h]

/-! ### Adapted frames along the generator -/

/-- Coordinates adapted to the generator: the generator `(-e₀, 1)`, the transverse null vector
`(e₀, 1) / 2` and the screen vectors `r e₁`, `r e₂`. -/
@[expose] def coords (r : ℝ) (hr : r ≠ 0) : V ≃ₗ[ℝ] (Option (Option (Fin 2)) → ℝ) where
  toFun v o := Option.elim o ((v.2 - v.1 0) / 2) fun o ↦ Option.elim o (v.1 0 + v.2)
    fun i ↦ v.1 i.succ / r
  map_add' v w := by
    funext o
    rcases o with _ | _ | i <;> simp <;> ring
  map_smul' c v := by
    funext o
    rcases o with _ | _ | i <;> simp <;> ring
  invFun c := (WithLp.toLp 2 (Fin.cons (-c none + c (some none) / 2)
    fun j ↦ r * c (some (some j))), c none + c (some none) / 2)
  left_inv v := by
    ext j
    · refine Fin.cases ?_ (fun k ↦ ?_) j
      · simp
        ring
      · simp
        field_simp
    · simp
      ring
  right_inv c := by
    funext o
    rcases o with _ | _ | i
    · simp
    · simp
      ring
    · simp
      field_simp

/-- The adapted frame with screen scale `r`. -/
@[expose] def frame (r : ℝ) (hr : r ≠ 0) : Basis (Option (Option (Fin 2))) ℝ V :=
  Basis.ofEquivFun (coords r hr)

theorem frame_repr (r : ℝ) (hr : r ≠ 0) (v : V) (o : Option (Option (Fin 2))) :
    (frame r hr).repr v o = coords r hr v o :=
  Basis.ofEquivFun_repr_apply _ _ _

theorem frame_none (r : ℝ) (hr : r ≠ 0) : frame r hr none = ((-e₀, 1) : V) := by
  rw [frame, Basis.coe_ofEquivFun]
  ext j
  · refine Fin.cases ?_ (fun k ↦ ?_) j <;> simp [coords, e₀]
  · simp [coords]

theorem frame_screen (r : ℝ) (hr : r ≠ 0) (i : Fin 2) :
    frame r hr (some (some i)) = ((r • EuclideanSpace.single i.succ 1, 0) : V) := by
  rw [frame, Basis.coe_ofEquivFun]
  ext j
  · refine Fin.cases ?_ (fun k ↦ ?_) j
    · simp [coords]
    · by_cases h : k = i
      · subst h
        simp [coords]
      · simp [coords, h]
  · simp [coords]

theorem frame_repr_transverse {R t : ℝ} (ht : t < R) (r : ℝ) (hr : r ≠ 0) (v : V) :
    (frame r hr).repr v (some none) = -g (ℓ (gen R t)) v := by
  rw [frame_repr, g_apply, ℓ_gen ht]
  simp [coords, e₀, EuclideanSpace.inner_single_left]
  ring_nf

theorem frame_one_repr_screen (i : Fin 2) (v : V) :
    (frame 1 one_ne_zero).repr v (some (some i)) = g (frame 1 one_ne_zero (some (some i))) v := by
  rw [frame_repr, g_apply, frame_screen]
  simp [coords, EuclideanSpace.inner_single_left]

/-- The frame of the connecting fields, `r = R - t`, away from the vertex. -/
@[expose] def cutFrame (R t : ℝ) : Basis (Option (Option (Fin 2))) ℝ V :=
  if h : R - t = 0 then frame 1 one_ne_zero else frame (R - t) h

theorem cutFrame_of_lt {R t : ℝ} (ht : t < R) :
    cutFrame R t = frame (R - t) (sub_pos.mpr ht).ne' := by
  simp [cutFrame, (sub_pos.mpr ht).ne']

/-! ### The hypotheses of the optical theorems -/

variable {R a b : ℝ}

theorem deriv_gen (R t : ℝ) : deriv (gen R) t = ((-e₀, 1) : V) := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (R - s) • e₀) ((-1 : ℝ) • e₀) t :=
    ((hasDerivAt_const t R).sub (hasDerivAt_id t)).smul_const e₀ |>.congr_deriv (by simp)
  exact ((h1.prodMk (hasDerivAt_id t)).congr_deriv (by simp)).deriv

theorem mdifferentiableAt_gen (R t : ℝ) : MDifferentiableAt 𝓘(ℝ) I (gen R) t := by
  apply mdifferentiableAt_iff_differentiableAt.mpr
  exact (((differentiableAt_const R).sub differentiableAt_id).smul_const e₀).prodMk
    differentiableAt_id

theorem g_ℓ_self {y : V} (hy : y.1 ≠ 0) : g (ℓ y) (ℓ y) = 0 := by
  have hr : ‖y.1‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  rw [g_apply, ℓ]
  simp only [inner_neg_left, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq, norm_smul,
    norm_inv, norm_norm]
  field_simp
  ring

theorem fields_gen {t : ℝ} (ht : t < R) :
    ContMDiffAt I (I).tangent 2 (fun y ↦ (⟨y, ℓT y⟩ : TangentBundle I V)) (gen R t) ∧
      MDifferentiableAt 𝓘(ℝ) I (gen R) t ∧
      (velocity I (gen R) t).2 = ℓT (gen R t) ∧ (trivialTangent ℝ V).torsion (gen R t) = 0 ∧
      (∀ᶠ y in 𝓝 (gen R t), trivialTangent ℝ V ℓT y (ℓT y) = 0) ∧
      (∀ᶠ y in 𝓝 (gen R t), pseudoInner ℝ (ℓT y) (ℓT y) = 0) := by
  have hy := gen_fst_ne_zero ht
  refine ⟨contMDiffAt_vectorSpace_iff_contDiffAt.mpr (contDiffAt_ℓ hy),
    mdifferentiableAt_gen R t, ?_, ?_, ?_, ?_⟩
  · rw [velocity_model_space]
    change deriv (gen R) t = ℓ (gen R t)
    rw [deriv_gen, ℓ_gen ht]
  · rw [torsion_trivialTangent_eq_zero]
    rfl
  · filter_upwards [eventually_fst_ne_zero hy] with z hz
    exact (cov_ℓ hz _).trans (dℓ_ℓ hz)
  · filter_upwards [eventually_fst_ne_zero hy] with z hz
    exact g_ℓ_self hz

theorem ricci_trivialTangent (y : V) : (trivialTangent ℝ V).ricci y = 0 :=
  (trivialTangent ℝ V).ricci_eq_zero_of_curvatureTensor_eq_zero
    (CovariantDerivative.curvatureTensor_trivialTangent y)

theorem index_tangent (y : V) : PseudoInnerProductSpace.index (TangentSpace I y) = 1 := by
  change PseudoRiemannian.index I y = 1
  rw [index_vectorSpace, PseudoInnerProductSpace.index_prodDiff, Module.finrank_self]

theorem finrank_V : Module.finrank ℝ V = 4 := by
  rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]

theorem trace_dℓ {y : V} (hy : y.1 ≠ 0) : LinearMap.trace ℝ V (dℓ y).toLinearMap = -2 / ‖y.1‖ := by
  have hr : ‖y.1‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  change LinearMap.trace ℝ V ((ContinuousLinearMap.inl ℝ F ℝ).toLinearMap ∘ₗ
    (((-(‖y.1‖⁻¹ • ContinuousLinearMap.id ℝ F - (‖y.1‖ ^ 3)⁻¹ •
      (innerSL ℝ y.1).smulRight y.1)).comp (ContinuousLinearMap.fst ℝ F ℝ)).toLinearMap)) = _
  rw [LinearMap.trace_comp_comm']
  rw [show (((-(‖y.1‖⁻¹ • ContinuousLinearMap.id ℝ F - (‖y.1‖ ^ 3)⁻¹ •
      (innerSL ℝ y.1).smulRight y.1)).comp (ContinuousLinearMap.fst ℝ F ℝ)).toLinearMap ∘ₗ
      (ContinuousLinearMap.inl ℝ F ℝ).toLinearMap) =
      -(‖y.1‖⁻¹ • LinearMap.id - (‖y.1‖ ^ 3)⁻¹ • (innerₛₗ ℝ y.1).smulRight y.1) by
    ext v
    simp]
  rw [map_neg, map_sub, map_smul, map_smul, LinearMap.trace_id, LinearMap.trace_smulRight,
    finrank_euclideanSpace_fin, innerₛₗ_apply_apply, real_inner_self_eq_norm_sq]
  simp only [smul_eq_mul]
  field_simp
  push_cast
  ring

/-- The expansion of the converging cone: `θ = -2 / ‖x‖`. -/
theorem divergence_ℓ {y : V} (hy : y.1 ≠ 0) :
    (trivialTangent ℝ V).divergence ℓT y = -2 / ‖y.1‖ := by
  have hc : (trivialTangent ℝ V ℓT y).toLinearMap = (dℓ y).toLinearMap :=
    LinearMap.ext (cov_ℓ hy)
  rw [divergence_apply, hc]
  exact trace_dℓ hy

theorem inner_cov_comm_gen {t : ℝ} (ht : t < R) (u w : TangentSpace I (gen R t)) :
    pseudoInner ℝ u (trivialTangent ℝ V ℓT (gen R t) w) =
      pseudoInner ℝ w (trivialTangent ℝ V ℓT (gen R t) u) := by
  rw [cov_ℓ (gen_fst_ne_zero ht), cov_ℓ (gen_fst_ne_zero ht)]
  exact g_dℓ_comm _ u w

theorem twist_gen {t : ℝ} (ht : t < R) (v w : TangentSpace I (gen R t)) :
    pseudoInner ℝ (trivialTangent ℝ V ℓT (gen R t) v) w =
      pseudoInner ℝ v (trivialTangent ℝ V ℓT (gen R t) w) := by
  rw [real_pseudoInner_comm]
  exact inner_cov_comm_gen ht w v

theorem ℓT_ne_zero (y : V) : ℓT y ≠ 0 := fun h ↦
  one_ne_zero (congrArg Prod.snd h : (1 : ℝ) = 0)

theorem cut_gen {t : ℝ} (ht : t < R) :
    (cutFrame R t) none = ℓ (gen R t) ∧ (∀ v, (cutFrame R t).repr v (some none) =
        -g (ℓ (gen R t)) v) ∧
      ∀ i, (cutFrame R t) (some (some i)) = connL i (gen R t) ∧
        MDifferentiableAt I (I).tangent (fun z ↦ (⟨z, conn i z⟩ : TangentBundle I V)) (gen R t) ∧
        VectorField.mlieBracket I ℓT (conn i) (gen R t) = 0 := by
  rw [cutFrame_of_lt ht]
  refine ⟨(frame_none _ _).trans (ℓ_gen ht).symm, fun v ↦ frame_repr_transverse ht _ _ v,
    fun i ↦ ⟨(frame_screen _ _ i).trans (connL_gen i R t).symm, mdifferentiableAt_conn i _,
      mlieBracket_ℓ_conn (gen_fst_ne_zero ht) i⟩⟩

theorem det_gram_gen_pos {t : ℝ} (ht : t < R) : 0 < (Matrix.of fun i j ↦ pseudoInner ℝ
    (conn i (gen R t)) (conn j (gen R t))).det := by
  rw [det_gram_gen]
  exact pow_pos (sub_pos.mpr ht) 4

/-! ### The four optical theorems on the cone -/

/-- **Area transport on the cone** (`CovariantDerivative.hasDerivAt_cutArea`). -/
theorem hasDerivAt_cutArea_gen {t : ℝ} (ht : t < R) :
    HasDerivAt (fun s ↦ √((Matrix.of fun i j ↦ pseudoInner ℝ
        (conn i (gen R s)) (conn j (gen R s))).det))
      (√((Matrix.of fun i j ↦ pseudoInner ℝ
          (conn i (gen R t))
          (conn j (gen R t))).det) * (trivialTangent ℝ V).divergence ℓT (gen R t)) t := by
  obtain ⟨hx, hγ, hv, htor, hg, hn⟩ := fields_gen ht
  obtain ⟨hl, hnormal, hE⟩ := cut_gen ht
  exact (trivialTangent ℝ V).hasDerivAt_cutArea isPseudoMetricCompatible_trivialTangent
    htor hx hg hn
    hγ hv conn (fun i ↦ (hE i).2.1) (fun i ↦ (hE i).2.2) (cutFrame R t) hl hnormal
    (fun i ↦ (hE i).1)

/-- **Transport of the areal radius on the cone** (`CovariantDerivative.hasDerivAt_arealRadius`),
with no condition on the Gram determinant: `ρ' = ρ θ / 2`. -/
theorem hasDerivAt_arealRadius_gen {t : ℝ} (ht : t < R) :
    HasDerivAt (fun s ↦ arealRadius conn (gen R s))
      (arealRadius conn (gen R t) * (trivialTangent ℝ V).divergence ℓT (gen R t) / 2) t := by
  have h := (trivialTangent ℝ V).hasDerivAt_arealRadius isPseudoMetricCompatible_trivialTangent conn
    (cutFrame R t) (fields_gen ht) (cut_gen ht)
  rwa [Fintype.card_fin, Nat.cast_ofNat] at h

/-- **Raychaudhuri on the cone** (`CovariantDerivative.raychaudhuri_nullScreen_le`): the
twist-free inequality `θ' ≤ -θ² / 2` on the two-dimensional screen. -/
theorem raychaudhuri_gen {t : ℝ} (ht : t < R) :
    mvfderiv I ((trivialTangent ℝ V).divergence ℓT) (gen R t) (ℓT (gen R t)) ≤
      -((trivialTangent ℝ V).divergence ℓT (gen R t) ^ 2 / 2) := by
  obtain ⟨hx, -, -, htor, hg, hn⟩ := fields_gen ht
  have hm := (isPseudoMetricCompatible_rescaleMetric_iff (trivialTangent ℝ V) (-1)).mpr
    isPseudoMetricCompatible_trivialTangent
  have hn' : ∀ᶠ y in 𝓝 (gen R t), (letI := negMetric I V; pseudoInner ℝ (ℓT y) (ℓT y)) = 0 :=
    hn.mono fun y hy ↦ by rw [PseudoInnerProductSpace.pseudoInner_rescale, hy, mul_zero]
  have hind : (letI := negMetric I V;
      PseudoInnerProductSpace.coindex (TangentSpace I (gen R t))) = 1 :=
    (coindex_negMetric _).trans (index_tangent _)
  have htw (v w : TangentSpace I (gen R t)) := congrArg (fun r : ℝ ↦ -1 * r) (twist_gen ht v w)
  let _ := negMetric I V
  have h := (trivialTangent ℝ V).raychaudhuri_nullScreen_le hm htor hx hg hn' (ℓT_ne_zero _) hind
    (by rw [ricci_trivialTangent]; exact le_rfl)
    (((trivialTangent ℝ V).isSelfAdjoint_opticalEndomorphism_iff hm
      (hx.mdifferentiableAt two_ne_zero) hn' _).mpr fun v w ↦ htw v w)
  have hd : Module.finrank ℝ (PseudoInnerProductSpace.NullScreen (ℓT (gen R t))) = 2 := by
    rw [PseudoInnerProductSpace.finrank_nullScreen ⟨hn'.self_of_nhds, ℓT_ne_zero _⟩]
    show Module.finrank ℝ V - 2 = 2
    rw [finrank_V]
  have h1 := h.1
  rw [hd] at h1
  exact_mod_cast h1

/-- **Focusing on the cone** (`CovariantDerivative.affine_duration_lt_of_negative_expansion`): a
regular segment from `a` lasts less than `-(dim - 2) / θ(a)`, and on the converging cone this
bound is `R - a`, the affine time to the vertex. -/
theorem affine_duration_gen (hab : a ≤ b) (hb : b < R) :
    b - a < -((Module.finrank ℝ V - 2 : ℕ) : ℝ) / (trivialTangent ℝ V).divergence ℓT (gen R a) ∧
      -((Module.finrank ℝ V - 2 : ℕ) : ℝ) / (trivialTangent ℝ V).divergence ℓT (gen R a) =
        R - a := by
  have ha : a < R := hab.trans_lt hb
  have hdiv : ∀ t ∈ Icc a b, ((trivialTangent ℝ V).divergence ℓT ∘ gen R) t = -2 / (R - t) :=
    fun t ht ↦ by
      simp only [Function.comp_apply, divergence_ℓ (gen_fst_ne_zero (ht.2.trans_lt hb)),
        norm_gen_fst (ht.2.trans_lt hb)]
  have hc : ContinuousOn ((trivialTangent ℝ V).divergence ℓT ∘ gen R) (Icc a b) := by
    refine (continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun t ht ↦ ?_).congr
      hdiv
    exact (sub_pos.mpr (ht.2.trans_lt hb)).ne'
  have hθa : (trivialTangent ℝ V).divergence ℓT (gen R a) = -2 / (R - a) :=
    hdiv a (left_mem_Icc.mpr hab)
  have hm := (isPseudoMetricCompatible_rescaleMetric_iff (trivialTangent ℝ V) (-1)).mpr
    isPseudoMetricCompatible_trivialTangent
  have hn' (t : ℝ) (ht : t < R) :
      ∀ᶠ y in 𝓝 (gen R t), (letI := negMetric I V; pseudoInner ℝ (ℓT y) (ℓT y)) = 0 :=
    (fields_gen ht).2.2.2.2.2.mono fun y hy ↦ by
      rw [PseudoInnerProductSpace.pseudoInner_rescale, hy, mul_zero]
  have hind (t : ℝ) : (letI := negMetric I V;
      PseudoInnerProductSpace.coindex (TangentSpace I (gen R t))) = 1 :=
    (coindex_negMetric _).trans (index_tangent _)
  have htw (t : ℝ) (ht : t < R) (v w : TangentSpace I (gen R t)) :=
    congrArg (fun r : ℝ ↦ -1 * r) (twist_gen ht v w)
  let _ := negMetric I V
  refine ⟨affine_duration_lt_of_negative_expansion (cov := trivialTangent ℝ V) (X := ℓT)
    (γ := gen R) (by rw [finrank_V]; norm_num) hm hc
    (by rw [hθa]; exact div_neg_of_neg_of_pos (by norm_num) (sub_pos.mpr ha))
    (fun t ht ↦ by
      obtain ⟨h1, h2, h3, h4, h5, -⟩ := fields_gen (ht.2.trans hb)
      exact ⟨h1, h2, h3, h4, h5, hn' t (ht.2.trans hb), ℓT_ne_zero _⟩)
    (fun t _ ↦ hind t) (fun t _ ↦ by rw [ricci_trivialTangent]; exact le_rfl)
    (fun t ht v w ↦ htw t (ht.2.trans hb) v w), ?_⟩
  rw [hθa, finrank_V]
  have h := (sub_pos.mpr ha).ne'
  field_simp
  norm_num

/-- **The clock comparison on the cone**
(`CovariantDerivative.clock_comparison_of_null_congruence`). The areal radius `R - t` saturates the
comparison, so its rigidity clause proves that the converging cone of Minkowski space is
shear-free in the orthonormal screen frame. -/
theorem shear_eq_zero_gen (hab : a ≤ b) (hb : b < R) :
    ∀ t ∈ Ioo a b, Matrix.traceFreePart (Matrix.screenBlock (LinearMap.toMatrix
      (frame 1 one_ne_zero) (frame 1 one_ne_zero)
        (trivialTangent ℝ V ℓT (gen R t)).toLinearMap)) = 0 := by
  have hρ : EqOn (fun t ↦ √(√((Matrix.of fun i j ↦ pseudoInner ℝ
      (conn i (gen R t)) (conn j (gen R t))).det))) (fun t ↦ R - t) (Icc a b) :=
    fun t ht ↦ areaRadius_gen (ht.2.trans hb.le)
  have hp (t : ℝ) (ht : t ∈ Ioo a b) :
      (fun _ : ℝ ↦ (-1 : ℝ)) t = deriv (fun t ↦ √(√((Matrix.of fun i j ↦ pseudoInner ℝ
          (conn i (gen R t)) (conn j (gen R t))).det))) t := by
    have hev : (fun t ↦ √(√((Matrix.of fun i j ↦ pseudoInner ℝ
        (conn i (gen R t)) (conn j (gen R t))).det))) =ᶠ[𝓝 t] fun s ↦ R - s := by
      filter_upwards [Iio_mem_nhds (ht.2.trans hb)] with s hs using areaRadius_gen hs.le
    rw [hev.deriv_eq]
    simp
  have h := clock_comparison_of_null_congruence (cov := trivialTangent ℝ V) (X := ℓT)
    (γ := gen R) hab isPseudoMetricCompatible_trivialTangent conn (cutFrame R)
    (fun _ ↦ frame 1 one_ne_zero) (fun t ht ↦ fields_gen (ht.2.trans hb))
    (fun t ht ↦ cut_gen (ht.2.trans hb))
    (fun t ht ↦ ⟨(frame_none 1 one_ne_zero).trans (ℓ_gen (ht.2.trans hb)).symm,
      fun v ↦ frame_repr_transverse (ht.2.trans hb) 1 one_ne_zero v,
      fun i v ↦ frame_one_repr_screen i v⟩)
    (fun t ht i j ↦ inner_cov_comm_gen (ht.2.trans hb) _ _)
    (fun t _ ↦ by rw [ricci_trivialTangent]; exact le_rfl)
    (fun _ ↦ -1) ((continuousOn_const.sub continuousOn_id).congr hρ) continuousOn_const hp
  have he : (fun t ↦ √(√((Matrix.of fun i j ↦ pseudoInner ℝ
      (conn i (gen R t)) (conn j (gen R t))).det))) b -
      (fun t ↦ √(√((Matrix.of fun i j ↦ pseudoInner ℝ
          (conn i (gen R t)) (conn j (gen R t))).det))) a = -1 * (b - a) := by
    rw [hρ (right_mem_Icc.mpr hab), hρ (left_mem_Icc.mpr hab)]
    show (R - b) - (R - a) = -1 * (b - a)
    ring
  exact fun t ht ↦ ((h.2.mp he) t ht).1

end MinkowskiConeTest

/-! # Transitive axiom guards -/

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let declarations := #[
    ``MinkowskiConeTest.hasDerivAt_cutArea_gen,
    ``MinkowskiConeTest.hasDerivAt_arealRadius_gen,
    ``MinkowskiConeTest.raychaudhuri_gen,
    ``MinkowskiConeTest.affine_duration_gen,
    ``MinkowskiConeTest.shear_eq_zero_gen]
  for name in declarations do
    let extra := (← collectAxioms name).filter fun ax ↦ !allowed.contains ax
    unless extra.isEmpty do
      throwError "{name} depends on additional axioms {extra}"
