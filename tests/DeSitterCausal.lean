/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.JT.Covariance

/-! # The causal structure of `dS₂`: a curved time orientation

`PseudoRiemannian.JT.ambientTime` is a `PseudoRiemannian.TimeOrientation` of the curved Lorentzian
surface `(dS₂, -g)`, the causal structure of the metric `g` of `dS₂`, of index one, read in the
signature `(+, -)` of `PseudoRiemannian.IsLorentzian`. This file checks that its relations are not
vacuous and that the hypotheses of the causal theorems of `JT/CausalOrder` and `JT/Covariance`
cannot be dropped.

* Along the incoming geodesic `G₀(t) = (sinh t, 0, cosh t)`, `G₀ s ≪ G₀ t` exactly when `s < t`.
* The static Killing vector is future timelike at `(u, v) = (1, -1)` and not at `(1/2, 1/2)`, and
  `X⁰` is stationary along it at `(0, 0)`: the hypotheses `u v < 0` and `v < u` of
  `inner_skewField_killingGen_static_neg` and `mvfderiv_time_skewField_killingGen_static` are
  forced.
* The antipodal map, the restriction of the isometry `-1` of `(ℝ³, η)`, which is not
  orthochronous, reverses `≤`: `causalLE_diffeomorphOfIsOrthogonal_iff` needs orthochronicity.
* The branch `cosh s e₁ - sinh s e₀`, with `b⁰ < 0`, is the branch `cosh s e₁ + sinh s e₀` run
  backwards, and the half-space formula of `exists_causalLE_branch_iff` fails for it: the
  hypothesis `0 < b⁰` is forced.
* The same branch forces `0 < b⁰` in `exists_causalLE_branch_iff'`, the causal future of a branch.
* `killing_fluxes_eq_moments` needs `ρ` interval integrable: for `ρ = 1/s` on `[0, 1]` the flux
  `∫ ρ n` is the junk `0`, while the moment `∫ s ρ` is `1`.
* Beyond `v₋` the conclusion of `not_causalLE_southBoundary_of_le` fails: its `v ≤ v₋` is sharp.
* `Real.tanh_log` fails at `0`.
-/

public section

open QuadraticMap PseudoInnerProductSpace PseudoRiemannian PseudoRiemannian.JT MeasureTheory
open scoped Manifold

namespace DeSitterCausalTest

/-- The incoming geodesic `G₀(t) = X(eᵗ, -e⁻ᵗ) = (sinh t, 0, cosh t)` of `dS₂`. -/
@[expose] noncomputable def incoming (t : ℝ) : dS₂ :=
  ⟨dS2Null (Real.exp t) (-Real.exp (-t)), dS2Null_mem (exp_mul_neg_exp_neg_ne_one t)⟩

theorem coe_incoming (t : ℝ) :
    (incoming t : Fin 3 → ℝ) = ![Real.sinh t, 0, Real.cosh t] :=
  dS2Null_exp_neg_exp t

/-- **The incoming geodesic is a chronological chain**: `G₀ s ≪ G₀ t` iff `s < t`, since
`η (G₀ s, G₀ t) = cosh (t - s)`. -/
theorem chronoLT_incoming_iff (s t : ℝ) :
    (letI := negMetric (𝓡 2) dS₂;
      ambientTime.coneStructure.ChronoLT (incoming s) (incoming t)) ↔ s < t := by
  rw [chronoLT_ambientTime_iff, coe_incoming, coe_incoming, associated_η_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, mul_zero, add_zero]
  have e : -(Real.sinh s * Real.sinh t) + Real.cosh s * Real.cosh t = Real.cosh (t - s) := by
    rw [Real.cosh_sub]
    ring
  rw [e, Real.one_lt_cosh, Real.sinh_lt_sinh, sub_ne_zero]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne', h⟩⟩

/-- **`≪` is not empty on `dS₂`**, unlike the relation of the zero field
(`PseudoRiemannian.not_chronoLT_zero`). -/
theorem chronoLT_incoming_zero_one :
    letI := negMetric (𝓡 2) dS₂
    ambientTime.coneStructure.ChronoLT (incoming 0) (incoming 1) :=
  (chronoLT_incoming_iff 0 1).2 one_pos

theorem mem_nullDomain_one_neg_one : ((1 : ℝ), (-1 : ℝ)) ∈ nullDomain := by
  rw [mem_nullDomain]
  norm_num

theorem mem_nullDomain_half_half : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ nullDomain := by
  rw [mem_nullDomain]
  norm_num

theorem mem_nullDomain_zero_zero : ((0 : ℝ), (0 : ℝ)) ∈ nullDomain := by
  rw [mem_nullDomain]
  norm_num

/-- **The static Killing vector is future timelike in the static patch**, at `(u, v) = (1, -1)`,
and not timelike at `(1/2, 1/2)`, where `u v > 0`. -/
theorem isFutureTimelike_static_and_not_isTimelike :
    letI := negMetric (𝓡 2) dS₂
    IsFutureTimelike (ambientTimeField (nullChart ⟨_, mem_nullDomain_one_neg_one⟩))
        (pseudosphere.skewField 2 (killingGen (-Pi.single 1 1))
          (nullChart ⟨_, mem_nullDomain_one_neg_one⟩)) ∧
      ¬ IsTimelike (pseudosphere.skewField 2 (killingGen (-Pi.single 1 1))
          (nullChart ⟨_, mem_nullDomain_half_half⟩)) := by
  refine ⟨(isFutureTimelike_skewField_killingGen_static_iff _).2 ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [isTimelike_skewField_killingGen_static_iff]
  norm_num

/-- **`X⁰` is stationary along the static Killing vector at the bifurcation point** `(0, 0)`: the
hypothesis `v < u` of `mvfderiv_time_skewField_killingGen_static` is forced. -/
theorem mvfderiv_time_static_zero :
    mvfderiv (𝓡 2) (fun y : dS₂ ↦ (y : Fin 3 → ℝ) 0) (nullChart ⟨_, mem_nullDomain_zero_zero⟩)
      (pseudosphere.skewField 2 (killingGen (-Pi.single 1 1))
        (nullChart ⟨_, mem_nullDomain_zero_zero⟩)) = 0 := by
  rw [mvfderiv_time_skewField_killingGen_static_eq]
  norm_num

/-- The map `-1` of `ℝ³`. -/
@[expose] noncomputable def negId : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  -ContinuousLinearMap.id ℝ (Fin 3 → ℝ)

theorem negId_apply (x : Fin 3 → ℝ) : negId x = -x :=
  rfl

/-- `-1` is an isometry of `(ℝ³, η)`. -/
theorem isOrthogonal_negId :
    (pseudoInnerSL (𝕜 := ℝ) (E := Fin 3 → ℝ)).toBilinForm.IsOrthogonal negId := by
  rw [isOrthogonal_iff_associated]
  intro x y
  simp [negId_apply]

/-- **Orthochronicity is forced in `causalLE_diffeomorphOfIsOrthogonal_iff`**: the isometry `-1`
has `⟪-e₀, e₀⟫ = 1 > 0`, and its restriction, the antipodal map, sends `G₀ 0 ≤ G₀ 1` to a pair
that is not related. -/
theorem antipodal_not_causalLE :
    letI := negMetric (𝓡 2) dS₂
    0 < associated η (negId (Pi.single 0 1)) (Pi.single 0 1) ∧
      ambientTime.coneStructure.CausalLE (incoming 0) (incoming 1) ∧
      ¬ ambientTime.coneStructure.CausalLE
        (pseudosphere.diffeomorphOfIsOrthogonal 2 negId isOrthogonal_negId (incoming 0))
        (pseudosphere.diffeomorphOfIsOrthogonal 2 negId isOrthogonal_negId (incoming 1)) := by
  have hc := (letI := negMetric (𝓡 2) dS₂; chronoLT_incoming_zero_one.causalLE)
  refine ⟨?_, hc, ?_⟩
  · rw [negId_apply, associated_η_apply]
    simp
  · rw [causalLE_ambientTime_iff]
    rintro (h | ⟨-, h⟩)
    · have h0 := congrArg (fun x : dS₂ ↦ (x : Fin 3 → ℝ) 0) h
      simp only [pseudosphere.coe_diffeomorphOfIsOrthogonal_apply, negId_apply, Pi.neg_apply,
        coe_incoming, Matrix.cons_val_zero, Real.sinh_zero, neg_zero, neg_eq_zero] at h0
      exact (Real.sinh_pos_iff.2 one_pos).ne' h0
    · simp only [pseudosphere.coe_diffeomorphOfIsOrthogonal_apply, negId_apply, Pi.neg_apply,
        coe_incoming, Matrix.cons_val_zero, Real.sinh_zero, neg_zero, Left.neg_pos_iff] at h
      exact (Real.sinh_pos_iff.2 one_pos).not_gt h

theorem η_single_one : η (Pi.single 1 1 : Fin 3 → ℝ) = 1 := by
  rw [η_apply]
  simp

theorem η_neg_single_zero : η (-Pi.single 0 1 : Fin 3 → ℝ) = -1 := by
  rw [η_apply]
  simp

theorem associated_η_single_one_neg_single_zero :
    associated η (Pi.single 1 1 : Fin 3 → ℝ) (-Pi.single 0 1) = 0 := by
  rw [associated_η_apply]
  simp

/-- The branch `cosh s e₁ - sinh s e₀` of `dS₂`, past-directed in `s`. -/
@[expose] noncomputable def backward (s : ℝ) : dS₂ :=
  ⟨_, cosh_smul_add_sinh_smul_mem_dS2 η_single_one η_neg_single_zero
    associated_η_single_one_neg_single_zero s⟩

/-- The point `(1, 1, 1)` of `dS₂`. -/
@[expose] noncomputable def X₁ : dS₂ :=
  ⟨![1, 1, 1], mem_dS2_iff.2 (by rw [η_apply]; norm_num)⟩

/-- **The hypothesis `0 < b⁰` of `exists_causalLE_branch_iff` is forced**: for the branch with
`b = -e₀` the half-space formula claims `X₁` in the causal past of the branch, while running the
branch forwards (`b = e₀`) shows it is not. -/
theorem not_exists_causalLE_backward_iff :
    ¬ ((letI := negMetric (𝓡 2) dS₂; ∃ s, ambientTime.coneStructure.CausalLE X₁ (backward s)) ↔
      0 < associated η (X₁ : Fin 3 → ℝ) (Pi.single 1 1 + -Pi.single 0 1)) := by
  intro h
  have hpos : 0 < associated η (X₁ : Fin 3 → ℝ) (Pi.single 1 1 + -Pi.single 0 1) := by
    rw [associated_η_apply]
    norm_num [X₁]
  obtain ⟨s, hs⟩ := h.2 hpos
  have hβ (r : ℝ) : (backward (-r) : Fin 3 → ℝ) =
      Real.cosh r • (Pi.single 1 1 : Fin 3 → ℝ) + Real.sinh r • Pi.single 0 1 := by
    simp [backward, Real.cosh_neg, Real.sinh_neg]
  have hfwd := (exists_causalLE_branch_iff (b := Pi.single 0 1) (by simp)
    (β := fun r ↦ backward (-r)) hβ X₁).1 ⟨-s, by rw [neg_neg]; exact hs⟩
  rw [associated_η_apply] at hfwd
  norm_num [X₁] at hfwd

/-- The point `(-1, 1, 1)` of `dS₂`. -/
@[expose] noncomputable def X₂ : dS₂ :=
  ⟨![-1, 1, 1], mem_dS2_iff.2 (by rw [η_apply]; norm_num)⟩

/-- **The hypothesis `0 < b⁰` of `exists_causalLE_branch_iff'` is forced**: for the branch with
`b = -e₀` the half-space formula claims `X₂` in the causal future of the branch, while running the
branch forwards (`b = e₀`) shows it is not. -/
theorem not_exists_causalLE_backward_iff' :
    ¬ ((letI := negMetric (𝓡 2) dS₂; ∃ s, ambientTime.coneStructure.CausalLE (backward s) X₂) ↔
      0 < associated η (X₂ : Fin 3 → ℝ) (Pi.single 1 1 - -Pi.single 0 1)) := by
  intro h
  have hpos : 0 < associated η (X₂ : Fin 3 → ℝ) (Pi.single 1 1 - -Pi.single 0 1) := by
    rw [associated_η_apply]
    norm_num [X₂]
  obtain ⟨s, hs⟩ := h.2 hpos
  have hβ (r : ℝ) : (backward (-r) : Fin 3 → ℝ) =
      Real.cosh r • (Pi.single 1 1 : Fin 3 → ℝ) + Real.sinh r • Pi.single 0 1 := by
    simp [backward, Real.cosh_neg, Real.sinh_neg]
  have hfwd := (exists_causalLE_branch_iff' (b := Pi.single 0 1) (by simp)
    (β := fun r ↦ backward (-r)) hβ X₂).1 ⟨-s, by rw [neg_neg]; exact hs⟩
  rw [associated_η_apply] at hfwd
  norm_num [X₂] at hfwd

/-- `s ↦ s⁻¹ n(s)` is not interval integrable on `[0, 1]`: its time component is
`(s⁻¹ + s) / 2`. -/
theorem not_intervalIntegrable_inv_smul_nullCharge :
    ¬ IntervalIntegrable (fun s : ℝ ↦ s⁻¹ • nullCharge s) volume 0 1 := by
  intro hv
  have hc : IntervalIntegrable (fun s : ℝ ↦ (s⁻¹ • nullCharge s) 0) volume 0 1 :=
    ⟨(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).integrable_comp hv.1,
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).integrable_comp hv.2⟩
  have h2 : IntervalIntegrable (fun s : ℝ ↦ 2 * (s⁻¹ • nullCharge s) 0 - s) volume 0 1 :=
    (hc.const_mul 2).sub (continuous_id.intervalIntegrable 0 1)
  have e : (fun s : ℝ ↦ 2 * (s⁻¹ • nullCharge s) 0 - s) = fun s ↦ s⁻¹ := funext fun s ↦ by
    rcases eq_or_ne s 0 with rfl | hs
    · simp
    · simp [nullCharge]
      field_simp
      ring
  rw [e, intervalIntegrable_inv_iff] at h2
  norm_num at h2

/-- **The integrability of `ρ` in `killing_fluxes_eq_moments` is forced**: for `ρ = 1/s` on
`[0, 1]` the flux `∫ ρ n` is the junk `0`, so its pairing with `e₁` is `0`, while the moment
`M₁ = ∫ s ρ` is `1`. -/
theorem killing_fluxes_integrable_forced :
    ¬ (associated η (Pi.single 1 1) (∫ s in (0 : ℝ)..1, (fun s : ℝ ↦ s⁻¹) s • nullCharge s) =
      ∫ s in (0 : ℝ)..1, s * (fun s : ℝ ↦ s⁻¹) s) := by
  rw [intervalIntegral.integral_undef not_intervalIntegrable_inv_smul_nullCharge, map_zero]
  have h1 : ∫ s in (0 : ℝ)..1, s * (fun s : ℝ ↦ s⁻¹) s = ∫ s in (0 : ℝ)..1, (1 : ℝ) :=
    intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs ↦
      mul_inv_cancel₀ (ne_of_gt (by simpa using hs.1)))
  rw [h1]
  simp

/-- The vacuum `Y = (1, 2, 0)`, with `η Y = 3`. -/
theorem η_one_two_zero : η (![1, 2, 0] : Fin 3 → ℝ) = 3 := by
  rw [η_apply]
  norm_num

theorem zeroCurveRoot_one_two_zero_lt : zeroCurveRoot ![1, 2, 0] (-1) < 1 / 2 := by
  have h3 : (3 / 2 : ℝ) < √3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  rw [zeroCurveRoot, η_one_two_zero]
  norm_num
  linarith

/-- **`v ≤ v₋` in `not_causalLE_southBoundary_of_le` is sharp**: for `Y = (1, 2, 0)`
(`v₋ = 2 - √3`), `v_e = 0` (`u(v_e) = 2`) and `X(1, 1/2)`, `u ≤ u(v_e)`, `u v < 1` and `v > v₋`,
and a point of the south boundary lies in the causal past of `X`. -/
theorem exists_southBoundary_causalLE_beyond :
    (1 : ℝ) ≤ zeroCurveU ![1, 2, 0] 0 ∧ zeroCurveRoot ![1, 2, 0] (-1) < 1 / 2 ∧
      (letI := negMetric (𝓡 2) dS₂;
        ∃ q ∈ southBoundary ![1, 2, 0] 0, ambientTime.coneStructure.CausalLE q
          ⟨dS2Null 1 (1 / 2), dS2Null_mem (by norm_num)⟩) := by
  have hα : (0 : ℝ) < (![1, 2, 0] : Fin 3 → ℝ) 0 + (![1, 2, 0] : Fin 3 → ℝ) 2 := by norm_num
  have hβ : (0 : ℝ) < (![1, 2, 0] : Fin 3 → ℝ) 0 - (![1, 2, 0] : Fin 3 → ℝ) 2 := by norm_num
  have hA : (0 : ℝ) < (![1, 2, 0] : Fin 3 → ℝ) 1 := by norm_num
  have hY : 0 < η (![1, 2, 0] : Fin 3 → ℝ) := by rw [η_one_two_zero]; norm_num
  have hroot : 0 < zeroCurveRoot ![1, 2, 0] (-1) := (zeroCurveRoot_pos_lt hα hβ hA hY).1
  obtain ⟨a, b, -, -, -, -, hb0, hℓ', he, -, -, -⟩ := exitPoint_spec hα hβ hA hY hroot
  have hne := (nullBranch_root_spec hα hY).1
  have hdata := southBoundary_data hα hβ hA hY hroot
  have key := exists_causalLE_branch_iff' hb0 (β := fun r ↦ ⟨_, nullBranch_mem hne r⟩) he
    ⟨dS2Null 1 (1 / 2), dS2Null_mem (by norm_num)⟩
  set w' := zeroCurveRoot ![1, 2, 0] (-1)
  have hlt := zeroCurveRoot_one_two_zero_lt
  have hμ : -4 / (zeroCurveRoot ![1, 2, 0] 1 - w') ^ 2 < 0 :=
    div_neg_of_neg_of_pos (by norm_num) (pow_pos (sub_pos.mpr hdata.2.1) 2)
  have hpair : associated η (dS2Null 1 (1 / 2)) (a - b) =
      -4 / (zeroCurveRoot ![1, 2, 0] 1 - w') ^ 2 *
        ((w' - 1 / 2) * (1 - w' * 1) / (1 - 1 * (1 / 2))) := by
    rw [hℓ', map_smul, smul_eq_mul, associated_isSymm, associated_η_nullCharge_dS2Null]
    ring
  refine ⟨by rw [zeroCurveU]; norm_num, hlt, ?_⟩
  rw [exists_mem_southBoundary_iff hα hβ hA hY hroot, key, Subtype.coe_mk, hpair]
  refine mul_pos_of_neg_of_neg hμ (div_neg_of_neg_of_pos ?_ (by norm_num))
  exact mul_neg_of_neg_of_pos (by linarith) (by linarith)

/-- **`Real.tanh_log` needs `x ≠ 0`**: `tanh (log 0) = 0` and `(0² - 1)/(0² + 1) = -1`. -/
theorem tanh_log_zero : Real.tanh (Real.log 0) ≠ ((0 : ℝ) ^ 2 - 1) / ((0 : ℝ) ^ 2 + 1) := by
  norm_num

end DeSitterCausalTest
