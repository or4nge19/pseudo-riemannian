/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Isometry
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Minkowski

/-!
# Atlas regularity in the local isometry criterion

`IsLocalIsometryAt I J n f x` asks `f` to be `C^n` at `x` only. On a `C¹` manifold that is no
better than `C¹`, Mathlib reads `C^n` at `x` in the chart at `x`, and `f` may fail to be `C²` in
the chart at every other point. The kink `k s = s + s |s|` is a `C¹` homeomorphism of `ℝ` whose
derivative `1 + 2 |s|` is not differentiable at `0`. The kink line is `ℝ` with the identity chart
at the points `y ≤ 0` and the chart `t ↦ k⁻¹ (t - y)` at the points `y > 0`, a `C¹` atlas; the
identity map to `ℝ` reads `id` at `0` and `s ↦ k s + y` at `y > 0`. With the Euclidean metrics it
is a local isometry of class `C^∞` at `0` (`isLocalIsometryAt_toReal`), but no `C²` partial
diffeomorphism agrees with it near `0` (`not_exists_partialDiffeomorph`). Taking `n = 2` isolates
the source atlas assumption in `PseudoRiemannian.IsLocalIsometryAt.exists_partialDiffeomorph`.

## Main statements

* `Counterexample.Kink.isLocalIsometryAt_toReal`: a local isometry of class `C^∞` at `0`.
* `Counterexample.Kink.not_exists_partialDiffeomorph_two`: failure at finite order on a
  `C¹` source atlas with a smooth target.
* `Counterexample.Kink.not_exists_partialDiffeomorph`,
  `Counterexample.Kink.not_exists_partialDiffeomorph_top`: no `C^n` partial diffeomorphism,
  `2 ≤ n`, agrees with it on a neighbourhood of `0`.
-/

@[expose] public section

open Set Filter Function PseudoRiemannian
open scoped Manifold ContDiff Topology

namespace Counterexample.Kink

/-! ### The kink -/

/-- The kink `k s = s + s |s|`, a `C¹` homeomorphism of `ℝ` that is not `C²` at `0`. -/
def kink (s : ℝ) : ℝ := s + s * |s|

theorem hasDerivAt_mul_abs (s : ℝ) : HasDerivAt (fun t : ℝ ↦ t * |t|) (2 * |s|) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have h : HasDerivAt (fun t : ℝ ↦ t * |t|) (1 * |s| + s * -1) s :=
      (hasDerivAt_id s).mul (hasDerivAt_abs_neg hs)
    convert h using 1
    rw [abs_of_neg hs]
    ring
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, abs_zero, mul_zero, sub_zero, smul_eq_mul]
    refine Asymptotics.isLittleO_iff.2 fun ε hε ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    simp only [norm_mul, Real.norm_eq_abs, abs_abs]
    nlinarith [abs_nonneg h]
  · have h : HasDerivAt (fun t : ℝ ↦ t * |t|) (1 * |s| + s * 1) s :=
      (hasDerivAt_id s).mul (hasDerivAt_abs_pos hs)
    convert h using 1
    rw [abs_of_pos hs]
    ring

theorem hasDerivAt_kink (s : ℝ) : HasDerivAt kink (1 + 2 * |s|) s :=
  (hasDerivAt_id s).add (hasDerivAt_mul_abs s)

theorem deriv_kink : deriv kink = fun s ↦ 1 + 2 * |s| :=
  funext fun s ↦ (hasDerivAt_kink s).deriv

theorem contDiff_kink : ContDiff ℝ 1 kink :=
  contDiff_one_iff_deriv.2 ⟨fun s ↦ (hasDerivAt_kink s).differentiableAt, by
    rw [deriv_kink]
    fun_prop⟩

/-- The kink is not `C²` at `0`: its derivative `1 + 2 |s|` is not differentiable there. -/
theorem not_contDiffAt_two_kink : ¬ ContDiffAt ℝ 2 kink 0 := by
  intro h
  have hd : DifferentiableAt ℝ (fun s ↦ fderiv ℝ kink s 1) 0 :=
    ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const 1)
  have he : (fun s ↦ fderiv ℝ kink s 1) = fun s ↦ 1 + 2 * |s| :=
    funext fun s ↦ by simp [(hasDerivAt_kink s).hasFDerivAt.fderiv]
  rw [he] at hd
  refine not_differentiableAt_abs_zero ?_
  have h2 := (hd.sub (differentiableAt_const 1)).const_mul (1 / 2 : ℝ)
  convert h2 using 1
  funext s
  simp only [Pi.sub_apply]
  ring

theorem strictMono_kink : StrictMono kink :=
  strictMono_of_deriv_pos fun s ↦ by
    rw [deriv_kink]
    positivity

theorem surjective_kink : Surjective kink := by
  refine contDiff_kink.continuous.surjective ?_ ?_
  · refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_ge_atTop 0] with s hs
    simp only [id, kink]
    nlinarith [abs_nonneg s]
  · refine tendsto_atBot_mono' atBot ?_ tendsto_id
    filter_upwards [eventually_le_atBot 0] with s hs
    simp only [id, kink, abs_of_nonpos hs]
    nlinarith

/-- The kink as a homeomorphism of `ℝ`. -/
noncomputable def kinkHomeomorph : ℝ ≃ₜ ℝ :=
  (strictMono_kink.orderIsoOfSurjective kink surjective_kink).toHomeomorph

@[simp]
theorem coe_kinkHomeomorph : ⇑kinkHomeomorph = kink :=
  rfl

theorem contDiff_kinkHomeomorph_symm : ContDiff ℝ 1 kinkHomeomorph.symm :=
  kinkHomeomorph.contDiff_symm_deriv (f' := fun s ↦ 1 + 2 * |s|)
    (fun s ↦ by positivity) hasDerivAt_kink contDiff_kink

theorem kink_zero : kink 0 = 0 := by
  simp [kink]

/-! ### The kink line -/

/-- `ℝ`, with the identity chart at `y ≤ 0` and the chart `t ↦ k⁻¹ (t - y)` at `y > 0`. -/
def KinkLine : Type := ℝ

instance : TopologicalSpace KinkLine :=
  inferInstanceAs (TopologicalSpace ℝ)

/-- A point of the kink line as a real number. -/
def toReal : KinkLine → ℝ := id

/-- A real number as a point of the kink line. -/
def ofReal : ℝ → KinkLine := id

@[simp]
theorem toReal_ofReal (s : ℝ) : toReal (ofReal s) = s :=
  rfl

@[simp]
theorem ofReal_toReal (y : KinkLine) : ofReal (toReal y) = y :=
  rfl

theorem continuous_toReal : Continuous toReal :=
  continuous_id

theorem continuous_ofReal : Continuous ofReal :=
  continuous_id

/-- The chart at `y > 0`: `t ↦ k⁻¹ (t - y)`, with inverse `s ↦ k s + y`. -/
noncomputable def kinkShift (y : ℝ) : KinkLine ≃ₜ ℝ where
  toFun t := kinkHomeomorph.symm (toReal t - y)
  invFun s := ofReal (kink s + y)
  left_inv t := by
    have h := kinkHomeomorph.apply_symm_apply (toReal t - y)
    rw [coe_kinkHomeomorph] at h
    simp only [h, sub_add_cancel, ofReal_toReal]
  right_inv s := by
    simp only [toReal_ofReal, add_sub_cancel_right]
    exact kinkHomeomorph.symm_apply_apply s
  continuous_toFun := kinkHomeomorph.symm.continuous.comp (continuous_toReal.sub continuous_const)
  continuous_invFun := continuous_ofReal.comp (contDiff_kink.continuous.add continuous_const)

/-- The identity chart. -/
def idHomeomorph : KinkLine ≃ₜ ℝ where
  toFun := toReal
  invFun := ofReal
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_toReal
  continuous_invFun := continuous_ofReal

@[simp]
theorem kinkShift_symm_apply (y s : ℝ) : (kinkShift y).symm s = ofReal (kink s + y) :=
  rfl

@[simp]
theorem idHomeomorph_symm_apply (s : ℝ) : idHomeomorph.symm s = ofReal s :=
  rfl

/-- The chart at `y > 0`. -/
noncomputable def kinkChart (y : ℝ) : OpenPartialHomeomorph KinkLine ℝ :=
  (kinkShift y).toOpenPartialHomeomorph

/-- The identity chart. -/
noncomputable def idChart : OpenPartialHomeomorph KinkLine ℝ :=
  idHomeomorph.toOpenPartialHomeomorph

noncomputable instance : ChartedSpace ℝ KinkLine where
  atlas := insert idChart (range kinkChart)
  chartAt y := if 0 < toReal y then kinkChart (toReal y) else idChart
  mem_chart_source y := by
    split_ifs <;> simp [kinkChart, idChart]
  chart_mem_atlas y := by
    split_ifs
    · exact mem_insert_of_mem _ ⟨toReal y, rfl⟩
    · exact mem_insert _ _

theorem contDiff_of_mem_atlas {e : OpenPartialHomeomorph KinkLine ℝ} (he : e ∈ atlas ℝ KinkLine) :
    ContDiff ℝ 1 (fun t ↦ e (ofReal t)) ∧ ContDiff ℝ 1 (fun s ↦ toReal (e.symm s)) := by
  rcases he with rfl | ⟨y, rfl⟩
  · exact ⟨contDiff_id, contDiff_id⟩
  · exact ⟨contDiff_kinkHomeomorph_symm.comp (contDiff_id.sub contDiff_const),
      contDiff_kink.add contDiff_const⟩

instance : IsManifold 𝓘(ℝ) 1 KinkLine :=
  isManifold_of_contDiffOn 𝓘(ℝ) 1 KinkLine fun _ _ he he' ↦
    ((contDiff_of_mem_atlas he').1.comp (contDiff_of_mem_atlas he).2).contDiffOn

/-! ### The identity map -/

noncomputable instance (y : KinkLine) : PseudoInnerProductSpace ℝ (TangentSpace 𝓘(ℝ) y) :=
  inferInstanceAs (PseudoInnerProductSpace ℝ ℝ)

attribute [local instance] tangentPseudoInnerProductSpace

theorem chartAt_of_pos {y : KinkLine} (hy : 0 < toReal y) :
    chartAt ℝ y = kinkChart (toReal y) :=
  ite_eq_left_of_eq_true _ _ (eq_true hy)

theorem chartAt_of_nonpos {y : KinkLine} (hy : ¬ 0 < toReal y) : chartAt ℝ y = idChart :=
  ite_eq_right_of_eq_false _ _ (eq_false hy)

theorem kinkShift_apply (y : ℝ) (t : KinkLine) :
    kinkShift y t = kinkHomeomorph.symm (toReal t - y) :=
  rfl

theorem extChartAt_self_of_pos {y : KinkLine} (hy : 0 < toReal y) :
    extChartAt 𝓘(ℝ) y y = 0 := by
  simp [extChartAt, chartAt_of_pos hy, kinkChart, kinkShift_apply, Homeomorph.symm_apply_eq,
    kink_zero]

/-- In the chart at `y > 0`, the identity map reads `s ↦ k s + y`. -/
theorem comp_extChartAt_symm_of_pos {y : KinkLine} (hy : 0 < toReal y) :
    (extChartAt 𝓘(ℝ) (toReal y)) ∘ toReal ∘ (extChartAt 𝓘(ℝ) y).symm =
      fun s ↦ kink s + toReal y := by
  funext s
  simp [extChartAt, chartAt_of_pos hy, kinkChart]

/-- In the chart at `y ≤ 0`, the identity map reads `id`. -/
theorem comp_extChartAt_symm_of_nonpos {y : KinkLine} (hy : ¬ 0 < toReal y) :
    (extChartAt 𝓘(ℝ) (toReal y)) ∘ toReal ∘ (extChartAt 𝓘(ℝ) y).symm = id := by
  funext s
  simp [extChartAt, chartAt_of_nonpos hy, idChart]

/-- The differential of the identity map is the identity, at every point. -/
theorem hasMFDerivAt_toReal (y : KinkLine) :
    HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) toReal y (ContinuousLinearMap.id ℝ ℝ) := by
  refine ⟨continuous_toReal.continuousAt, ?_⟩
  unfold writtenInExtChartAt
  simp only [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ]
  by_cases hy : 0 < toReal y
  · rw [comp_extChartAt_symm_of_pos hy, extChartAt_self_of_pos hy]
    have h := ((hasDerivAt_kink 0).add_const (toReal y)).hasFDerivAt
    convert h using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [abs_zero, mul_zero, add_zero, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      mul_one]
    rfl
  · rw [comp_extChartAt_symm_of_nonpos hy]
    convert hasFDerivAt_id (𝕜 := ℝ) (extChartAt 𝓘(ℝ) y y) using 1
    exact ContinuousLinearMap.ext fun _ ↦ rfl

theorem isIsometricAt_toReal (y : KinkLine) : IsIsometricAt 𝓘(ℝ) 𝓘(ℝ) toReal y := fun u w ↦ by
  rw [(hasMFDerivAt_toReal y).mfderiv]
  rfl

/-- The identity is a local isometry of class `C^∞` at `0`: in the chart at `0` it reads `id`. -/
theorem isLocalIsometryAt_toReal : IsLocalIsometryAt 𝓘(ℝ) 𝓘(ℝ) ∞ toReal (ofReal 0) := by
  have h0 : ¬ 0 < toReal (ofReal 0) := lt_irrefl 0
  refine ⟨?_, .of_forall isIsometricAt_toReal, ?_⟩
  · rw [contMDiffAt_iff]
    refine ⟨continuous_toReal.continuousAt, ?_⟩
    rw [comp_extChartAt_symm_of_nonpos h0]
    exact contDiffWithinAt_id
  · rw [(hasMFDerivAt_toReal _).mfderiv]
    exact ⟨ContinuousLinearEquiv.refl ℝ ℝ, rfl⟩

/-- The identity is not `C²` at any `y > 0`: in the chart at `y` it reads `s ↦ k s + y`. -/
theorem not_contMDiffAt_two_toReal {y : KinkLine} (hy : 0 < toReal y) :
    ¬ ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) 2 toReal y := by
  intro h
  rw [contMDiffAt_iff, comp_extChartAt_symm_of_pos hy, extChartAt_self_of_pos hy] at h
  simp only [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at h
  exact not_contDiffAt_two_kink ((h.2.sub contDiffAt_const).congr_of_eventuallyEq
    (.of_forall fun s ↦ by ring))

/-- **No partial diffeomorphism**: for `2 ≤ n`, no `C^n` partial diffeomorphism agrees with the
identity on a neighbourhood of `0`, which contains points `y > 0`. -/
theorem not_exists_partialDiffeomorph {n : ℕ∞ω} (hn : 2 ≤ n) :
    ¬ ∃ Φ : PartialDiffeomorph 𝓘(ℝ) 𝓘(ℝ) KinkLine ℝ n, ofReal 0 ∈ Φ.source ∧
      EqOn toReal Φ Φ.source := by
  rintro ⟨Φ, h0, hΦ⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (Φ.open_source.preimage continuous_ofReal) 0 h0
  have hy : 0 < toReal (ofReal (ε / 2)) := half_pos hε
  have hmem : (ε / 2 : ℝ) ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have hyΦ : ofReal (ε / 2) ∈ Φ.source := hball hmem
  have hΦy : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) n Φ (ofReal (ε / 2)) :=
    Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hyΦ)
  refine not_contMDiffAt_two_toReal hy ((hΦy.of_le hn).congr_of_eventuallyEq ?_)
  filter_upwards [Φ.open_source.mem_nhds hyΦ] with z hz
  exact hΦ hz

/-- Drop only `[IsManifold I n M]` in `IsLocalIsometryAt.exists_partialDiffeomorph`. At
`n = 2` the point is interior, the model is complete and the target has its standard atlas. -/
theorem not_exists_partialDiffeomorph_two :
    IsManifold 𝓘(ℝ) 1 KinkLine ∧ ¬ IsManifold 𝓘(ℝ) 2 KinkLine ∧
      IsManifold 𝓘(ℝ) 2 ℝ ∧ CompleteSpace ℝ ∧ 𝓘(ℝ).IsInteriorPoint (ofReal 0) ∧
      (2 : ℕ∞ω) ≠ 0 ∧ (2 : ℕ∞ω) ≠ ∞ ∧ IsLocalIsometryAt 𝓘(ℝ) 𝓘(ℝ) 2 toReal (ofReal 0) ∧
      ¬ ∃ Φ : PartialDiffeomorph 𝓘(ℝ) 𝓘(ℝ) KinkLine ℝ 2, ofReal 0 ∈ Φ.source ∧
        EqOn toReal Φ Φ.source := by
  have hi := isLocalIsometryAt_toReal.of_le (m := 2) (by simp)
  have hx : 𝓘(ℝ).IsInteriorPoint (ofReal 0) := BoundarylessManifold.isInteriorPoint
  refine ⟨inferInstance, ?_, inferInstance, inferInstance, hx, two_ne_zero, by norm_num,
    hi, not_exists_partialDiffeomorph le_rfl⟩
  intro h
  obtain ⟨Φ, hΦ, he, -⟩ := hi.exists_partialDiffeomorph hx two_ne_zero (by norm_num)
  exact not_exists_partialDiffeomorph le_rfl ⟨Φ, hΦ, he⟩

/-- At smooth order on the same `C¹` source atlas, the map is still pointwise smooth at zero
and still admits no smooth partial diffeomorphism there. -/
theorem not_exists_partialDiffeomorph_top :
    BoundarylessManifold 𝓘(ℝ) KinkLine ∧ IsLocalIsometryAt 𝓘(ℝ) 𝓘(ℝ) ∞ toReal (ofReal 0) ∧
      ¬ ∃ Φ : PartialDiffeomorph 𝓘(ℝ) 𝓘(ℝ) KinkLine ℝ ∞, ofReal 0 ∈ Φ.source ∧
        EqOn toReal Φ Φ.source :=
  ⟨inferInstance, isLocalIsometryAt_toReal, not_exists_partialDiffeomorph (by simp)⟩

end Counterexample.Kink
