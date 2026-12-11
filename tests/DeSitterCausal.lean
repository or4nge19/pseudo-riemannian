/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.JT.Covariance

/-! # The causal structure of `dS₂`: a curved time orientation

`PseudoRiemannian.JT.ambientTime` is a `PseudoRiemannian.TimeOrientation` of the curved Lorentzian
surface `dS₂`. This file checks that its relations are not vacuous and that the hypotheses of the
causal theorems of `JT/CausalOrder` and `JT/Covariance` cannot be dropped.

* Along the incoming geodesic `G₀(t) = (sinh t, 0, cosh t)`, `G₀ s ≪ G₀ t` exactly when `s < t`.
* The static Killing vector is future timelike at `(u, v) = (1, -1)` and not at `(1/2, 1/2)`, and
  `X⁰` is stationary along it at `(0, 0)`: the hypotheses `u v < 0` and `v < u` of
  `inner_skewField_killingGen_static_neg` and `mvfderiv_time_skewField_killingGen_static` are
  forced.
* The antipodal map, the restriction of the isometry `-1` of `(ℝ³, η)`, which is not
  orthochronous, reverses `≤`: `causalRel_diffeomorphOfIsOrthogonal_iff` needs orthochronicity.
* The branch `cosh s e₁ - sinh s e₀`, with `b⁰ < 0`, is the branch `cosh s e₁ + sinh s e₀` run
  backwards, and the half-space formula of `exists_causalRel_branch_iff` fails for it: the
  hypothesis `0 < b⁰` is forced.
* `Real.tanh_log` fails at `0`.
-/

public section

open QuadraticMap PseudoInnerProductSpace PseudoRiemannian PseudoRiemannian.JT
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
theorem chronoRel_incoming_iff (s t : ℝ) :
    ambientTime.ChronoRel (incoming s) (incoming t) ↔ s < t := by
  rw [chronoRel_ambientTime_iff, coe_incoming, coe_incoming, associated_η_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, mul_zero, add_zero]
  have e : -(Real.sinh s * Real.sinh t) + Real.cosh s * Real.cosh t = Real.cosh (t - s) := by
    rw [Real.cosh_sub]
    ring
  rw [e, Real.one_lt_cosh, Real.sinh_lt_sinh, sub_ne_zero]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne', h⟩⟩

/-- **`≪` is not empty on `dS₂`**, unlike the relation of the zero field
(`PseudoRiemannian.not_chronoRel_zero`). -/
theorem chronoRel_incoming_zero_one : ambientTime.ChronoRel (incoming 0) (incoming 1) :=
  (chronoRel_incoming_iff 0 1).2 one_pos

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
    IsFutureTimelike (ambientTime (nullChart ⟨_, mem_nullDomain_one_neg_one⟩))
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
    (innerSL (𝕜 := ℝ) (E := Fin 3 → ℝ)).toBilinForm.IsOrthogonal negId := by
  rw [isOrthogonal_iff_associated]
  intro x y
  simp [negId_apply]

/-- **Orthochronicity is forced in `causalRel_diffeomorphOfIsOrthogonal_iff`**: the isometry `-1`
has `⟪-e₀, e₀⟫ = 1 > 0`, and its restriction, the antipodal map, sends `G₀ 0 ≤ G₀ 1` to a pair
that is not related. -/
theorem antipodal_not_causalRel :
    0 < associated η (negId (Pi.single 0 1)) (Pi.single 0 1) ∧
      ambientTime.CausalRel (incoming 0) (incoming 1) ∧
      ¬ ambientTime.CausalRel
        (pseudosphere.diffeomorphOfIsOrthogonal 2 negId isOrthogonal_negId (incoming 0))
        (pseudosphere.diffeomorphOfIsOrthogonal 2 negId isOrthogonal_negId (incoming 1)) := by
  have hc := PseudoRiemannian.ChronoRel.causalRel (I := 𝓡 2) (T := ambientTime)
    chronoRel_incoming_zero_one
  refine ⟨?_, hc, ?_⟩
  · rw [negId_apply, associated_η_apply]
    simp
  · rw [causalRel_ambientTime_iff]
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

/-- **The hypothesis `0 < b⁰` of `exists_causalRel_branch_iff` is forced**: for the branch with
`b = -e₀` the half-space formula claims `X₁` in the causal past of the branch, while running the
branch forwards (`b = e₀`) shows it is not. -/
theorem not_exists_causalRel_backward_iff :
    ¬ ((∃ s, ambientTime.CausalRel X₁ (backward s)) ↔
      0 < associated η (X₁ : Fin 3 → ℝ) (Pi.single 1 1 + -Pi.single 0 1)) := by
  intro h
  have hpos : 0 < associated η (X₁ : Fin 3 → ℝ) (Pi.single 1 1 + -Pi.single 0 1) := by
    rw [associated_η_apply]
    norm_num [X₁]
  obtain ⟨s, hs⟩ := h.2 hpos
  have hβ (r : ℝ) : (backward (-r) : Fin 3 → ℝ) =
      Real.cosh r • (Pi.single 1 1 : Fin 3 → ℝ) + Real.sinh r • Pi.single 0 1 := by
    simp [backward, Real.cosh_neg, Real.sinh_neg]
  have hfwd := (exists_causalRel_branch_iff (b := Pi.single 0 1) (by simp)
    (β := fun r ↦ backward (-r)) hβ X₁).1 ⟨-s, by rw [neg_neg]; exact hs⟩
  rw [associated_η_apply] at hfwd
  norm_num [X₁] at hfwd

/-- **`Real.tanh_log` needs `x ≠ 0`**: `tanh (log 0) = 0` and `(0² - 1)/(0² + 1) = -1`. -/
theorem tanh_log_zero : Real.tanh (Real.log 0) ≠ ((0 : ℝ) ^ 2 - 1) / ((0 : ℝ) ^ 2 + 1) := by
  norm_num

end DeSitterCausalTest
