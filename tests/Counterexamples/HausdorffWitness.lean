/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import tests.Counterexamples.BranchingLine
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.DifferentialForm.StokesHausdorff
public import tests.Counterexamples.StokesWitness
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.DifferentialForm.ZeroForm

/-!
# Hausdorffness is forced in the Stokes formula

The Stokes formula `DifferentialForm.densityIntegral_extDeriv_eq_zero` (`∫_M dσ = 0` on a
manifold without boundary) asks `T2Space U` of an open `U` containing the support of `σ`. This
file shows that this hypothesis cannot be dropped.

The datum is the branching line `X` (`Counterexample.BranchingLine`): a copy of `ℝ` and a copy of
`[0, ∞)` glued along `(-∞, 0)`, a boundaryless `C^∞` manifold modelled on `ℝ` with two charts, both
reading a point by its coordinate `c`. All tangent coordinate changes are the identity, so the
constant orientation is one (`isOrientationOn_univ`). The form is the `0`-form `σ = φ ∘ c`, `φ` a
bump equal to `1` near `0` and supported in `(-2, 2)`. In both charts the density of `dσ` is
`b 0 · φ'`; the first copy contributes `∫ φ' = 0` and the half-line `[0', ∞)` of the second
contributes `∫_{[0, ∞)} φ' = -φ 0`, so `∫_X dσ ≠ 0`.

## Main statements

* `DifferentialForm.HausdorffWitness.densityIntegral_extDeriv_ne_zero`: the conclusion fails.
* `DifferentialForm.HausdorffWitness.densityIntegral_extDeriv_eq_zero_of_t2Space`: every other
  hypothesis holds, so the theorem applies once `T2Space univ` is granted.
* `DifferentialForm.HausdorffWitness.not_t2Space_univ`,
  `DifferentialForm.HausdorffWitness.not_t2Space_of_subset`: no open set containing the support
  is Hausdorff.
-/

@[expose] public section

open Bundle Set Filter MeasureTheory Module Function Topology
open scoped Manifold ContDiff NNReal

noncomputable section

namespace DifferentialForm.HausdorffWitness

open Counterexample.BranchingLine

/-- The bump: `1` on `[-1, 1]`, supported in `(-2, 2)`. -/
def φ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The function `φ ∘ c`. -/
def g : C^∞⟮𝓘(ℝ, ℝ), X; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨fun x => φ (c x), φ.contDiff.contMDiff.comp contMDiff_c⟩

/-- The `0`-form `φ ∘ c`. -/
def σ : DifferentialForm (M := X) 𝓘(ℝ, ℝ) ℝ 0 ∞ :=
  (DifferentialForm.zeroFormEquiv 𝓘(ℝ, ℝ) ℝ).symm g

/-- The support: the coordinates in `[-2, 2]` on the first copy and `[0, 2]` on the second. -/
def K : Set X := X.left '' Icc (-2) 2 ∪ (fun t => q (.inr t)) '' Icc 0 2

theorem isCompact_K : IsCompact K :=
  (isCompact_Icc.image continuous_left).union (isCompact_Icc.image continuous_q_inr)

theorem φ_rOut : φ.rOut = 2 := rfl

theorem σ_of_notMem {x : X} (hx : x ∉ K) : σ x = 0 :=
  ContinuousAlternatingMap.ext fun _ => φ.zero_of_le_dist (not_lt.1 fun h => hx (by
    rw [Real.dist_eq, sub_zero, φ_rOut] at h
    rcases x with t | ⟨t, ht⟩
    · rw [c_left] at h
      exact Or.inl ⟨t, ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩, rfl⟩
    · rw [c_right] at h
      exact Or.inr ⟨t, ⟨ht, by linarith [le_abs_self t]⟩, q_inr_of_nonneg ht⟩))

theorem contMDiffAt_σ (x : X) :
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ [⋀^Fin 0]→L[ℝ] ℝ)) 1
      (fun x ↦ TotalSpace.mk' (ℝ [⋀^Fin 0]→L[ℝ] ℝ) x (σ x)) x :=
  (σ.contMDiff x).of_le (by exact_mod_cast le_top)

local instance : Fact (finrank ℝ ℝ = 0 + 1) := ⟨by simp⟩

/-- The basis of the chart frames. -/
abbrev b : Basis (Fin (0 + 1)) ℝ ℝ := finBasisOfFinrankEq ℝ ℝ (Fact.out : finrank ℝ ℝ = 0 + 1)

/-- The orientation of the model, constant on `X`. -/
abbrev o : Orientation ℝ ℝ (Fin (0 + 1)) := b.orientation

theorem isOrientationOn_univ : Manifold.IsOrientationOn 𝓘(ℝ, ℝ) (fun _ : X ↦ o) univ :=
  fun x₀ => continuousOn_const.congr fun x _ => by rw [tangentCoordChange_eq]

/-- The density `dσ` against `o`. -/
abbrev ρ : Π x : X, Module.AbsDensity ℝ (TangentSpace 𝓘(ℝ, ℝ) x) ℝ (Fin (0 + 1)) :=
  DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ o) (DifferentialForm.extDeriv 𝓘(ℝ, ℝ) σ)

theorem writtenInExtChartAt_comp_c (x : X) (f : ℝ → ℝ) :
    writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) x (fun y => f (c y)) = f :=
  funext fun t => by
    simp [writtenInExtChartAt, c_symm_of_mem_atlas (chart_mem_atlas ℝ x), chartAt_self_eq]

theorem b_eq : ⇑b = ![b 0] := funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl

theorem frameSign_o : o.frameSign ![b 0] = 1 := by
  rw [← b_eq, Module.Basis.frameSign_orientation, Module.Basis.det_self, sign_one,
    SignType.coe_one]

theorem tangentCoordChange_comp_b (x y z : X) :
    ⇑(tangentCoordChange 𝓘(ℝ, ℝ) x y z) ∘ ⇑b = ![b 0] := by
  rw [tangentCoordChange_eq, ContinuousLinearMap.coe_id', Function.id_comp]
  exact b_eq

/-- **`dσ` on the chart frame** is `b 0 · φ'` at the coordinate. -/
theorem ρ_apply (p : X) : ρ p ![b 0] = b 0 * deriv φ (c p) := by
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x => φ (c x)) p :=
    (g.contMDiff p).mdifferentiableAt (by simp)
  have h1 : ρ p ![b 0] = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x => φ (c x)) p (b 0) :=
    (DifferentialForm.orientedDensity_apply _ _ _ _ _).trans
      ((congrArg (· • DifferentialForm.extDeriv 𝓘(ℝ, ℝ) σ p ![b 0]) frameSign_o).trans
        ((one_smul ℝ _).trans (DifferentialForm.extDeriv_zeroForm_apply 𝓘(ℝ, ℝ) ℝ (σ := ⇑σ)
          hmd (b 0))))
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x => φ (c x)) p (b 0) =
      fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) p fun x => φ (c x))
        (range 𝓘(ℝ, ℝ)) (extChartAt 𝓘(ℝ, ℝ) p p) (b 0) := by
    rw [hmd.mfderiv]
    rfl
  rw [h1, h2, writtenInExtChartAt_comp_c, ModelWithCorners.range_eq_univ, fderivWithin_univ,
    coe_extChartAt, fderiv_eq_smul_deriv, smul_eq_mul]

/-- **The density of `dσ` in every chart** is `b 0 · φ'`. -/
theorem chartDensity_eq (x₀ : X) :
    Manifold.chartDensity 𝓘(ℝ, ℝ) ρ x₀ = fun y => b 0 * deriv φ y :=
  funext fun y => (congrArg ⇑(ρ _) (tangentCoordChange_comp_b x₀ _ _)).trans
    ((ρ_apply _).trans (by rw [c_extChartAt_symm]))

open Classical in
/-- The chart centres: one point on each copy. -/
def s : Finset X := {X.left 0, X.right ⟨0, le_rfl⟩}

/-- The pieces: each copy in its own chart. -/
def P : X → Set X
  | .left _ => range X.left
  | .right _ => range X.right

theorem extChartAt_left_symm (a t : ℝ) : (extChartAt 𝓘(ℝ, ℝ) (X.left a)).symm t = X.left t := by
  rw [extChartAt_coe_symm]
  rfl

theorem extChartAt_right_symm (a : Ici (0 : ℝ)) (t : ℝ) :
    (extChartAt 𝓘(ℝ, ℝ) (X.right a)).symm t = q (.inr t) := by
  rw [extChartAt_coe_symm]
  rfl

theorem extChartAt_target_eq (x : X) : (extChartAt 𝓘(ℝ, ℝ) x).target = univ := by
  rw [extChartAt_target, ModelWithCorners.range_eq_univ, inter_univ]
  rcases x with t | t <;> rfl

theorem piece_left : (extChartAt 𝓘(ℝ, ℝ) (X.left 0)).target ∩
    (extChartAt 𝓘(ℝ, ℝ) (X.left 0)).symm ⁻¹' P (X.left 0) = univ := by
  rw [extChartAt_target_eq, univ_inter]
  exact eq_univ_of_forall fun t => ⟨t, (extChartAt_left_symm 0 t).symm⟩

theorem piece_right : (extChartAt 𝓘(ℝ, ℝ) (X.right ⟨0, le_rfl⟩)).target ∩
    (extChartAt 𝓘(ℝ, ℝ) (X.right ⟨0, le_rfl⟩)).symm ⁻¹' P (X.right ⟨0, le_rfl⟩) = Ici 0 := by
  rw [extChartAt_target_eq, univ_inter]
  ext t
  rw [mem_preimage, extChartAt_right_symm]
  rcases lt_or_ge t 0 with h | h
  · rw [q_inr_of_neg h]
    simp [P, not_le.2 h]
  · rw [q_inr_of_nonneg h]
    simp [P, h]

theorem disjoint_range_left_right : Disjoint (range X.left) (range X.right) :=
  Set.disjoint_left.2 fun _ ⟨_, ha⟩ ⟨_, hb⟩ => X.noConfusion (ha.trans hb.symm)

theorem isChartPartition : Manifold.IsChartPartition 𝓘(ℝ, ℝ) (s : Set X) P {x | ρ x ≠ 0} := by
  refine ⟨s.countable_toSet, fun x hx => ?_, fun x hx => ?_, fun x hx y hy hxy => ?_, fun x₀ => ?_⟩
  · simp only [s, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · rw [piece_left]
      exact MeasurableSet.univ
    · rw [piece_right]
      exact measurableSet_Ici
  · simp only [s, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff] at hx
    rw [extChartAt_source]
    rcases hx with rfl | rfl
    · exact subset_rfl
    · exact subset_union_right
  · simp only [s, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact disjoint_range_left_right
    · exact disjoint_range_left_right.symm
    · exact absurd rfl hxy
  · rw [sdiff_eq_empty.2 fun z _ => mem_iUnion₂.2 ?_, preimage_empty, inter_empty, measure_empty]
    rcases z with t | t
    · exact ⟨X.left 0, by simp [s], t, rfl⟩
    · exact ⟨X.right ⟨0, le_rfl⟩, by simp [s], t, rfl⟩

theorem integrable_density :
    Integrable (fun y : ℝ => b 0 * deriv φ y) b.addHaar :=
  ((φ.contDiff.continuous_deriv le_rfl).integrable_of_hasCompactSupport
    φ.hasCompactSupport.deriv).const_mul (b 0)

/-- **`∫_X dσ ≠ 0`**: the first copy contributes `b 0 · ∫ φ' = 0`, the half-line `[0', ∞)` of
the second `b 0 · ∫_{[0, ∞)} φ' = -b 0 · φ 0`, both against `b.addHaar`, a positive multiple of
Lebesgue measure. -/
theorem densityIntegral_extDeriv_ne_zero : Manifold.densityIntegral 𝓘(ℝ, ℝ) ρ ≠ 0 := by
  classical
  have hi : Manifold.DensityIntegrable 𝓘(ℝ, ℝ) ρ :=
    (Manifold.densityIntegrable_iff 𝓘(ℝ, ℝ) isChartPartition).2
      ⟨fun x _ => chartDensity_eq x ▸ integrable_density.integrableOn, Summable.of_finite⟩
  have hμ : (b.addHaar : Measure ℝ) = Measure.addHaarScalarFactor b.addHaar volume • volume :=
    Measure.isAddLeftInvariant_eq_smul _ _
  have hr : (0 : ℝ) < Measure.addHaarScalarFactor b.addHaar volume :=
    Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  rw [Manifold.densityIntegral_eq_tsum 𝓘(ℝ, ℝ) hi isChartPartition,
    Finset.tsum_subtype' s fun x => ∫ y in (extChartAt 𝓘(ℝ, ℝ) x).target ∩
      (extChartAt 𝓘(ℝ, ℝ) x).symm ⁻¹' P x, Manifold.chartDensity 𝓘(ℝ, ℝ) ρ x y ∂b.addHaar,
    s, Finset.sum_pair (by simp), piece_left, piece_right, chartDensity_eq, chartDensity_eq,
    Measure.restrict_univ, hμ, Measure.restrict_smul, integral_smul_nnreal_measure,
    integral_smul_nnreal_measure, integral_const_mul, integral_const_mul,
    integral_eq_zero_of_hasDerivAt_of_integrable
      (fun x => ((φ.contDiff (n := 1)).differentiable one_ne_zero x).hasDerivAt)
      ((φ.contDiff.continuous_deriv le_rfl).integrable_of_hasCompactSupport
        φ.hasCompactSupport.deriv)
      (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport),
    integral_Ici_eq_integral_Ioi, halfLine_integral_deriv φ.contDiff φ.hasCompactSupport,
    φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le), mul_zero, smul_zero,
    zero_add, mul_neg, mul_one, NNReal.smul_def, smul_eq_mul, mul_neg, neg_ne_zero]
  exact mul_ne_zero hr.ne' (b.ne_zero 0)

/-- Isolate `T2Space U` in `DifferentialForm.densityIntegral_extDeriv_eq_zero_of_eqOn`.
The chart criterion gives the bundle orientation on the top open set. -/
theorem densityIntegral_extDeriv_eq_zero_of_t2Space (h : T2Space (univ : Set X)) :
    Manifold.densityIntegral 𝓘(ℝ, ℝ) ρ = 0 := by
  let U : TopologicalSpace.Opens X := ⊤
  have : T2Space U := h
  obtain ⟨u, hu⟩ := (VectorBundleOrientation.exists_iff_isOrientationOn_opens 𝓘(ℝ, ℝ)
    U (fun _ ↦ o)).2 isOrientationOn_univ
  exact DifferentialForm.densityIntegral_extDeriv_eq_zero_of_eqOn 𝓘(ℝ, ℝ) isCompact_K
    (fun _ ↦ σ_of_notMem) (fun x _ ↦ contMDiffAt_σ x) (subset_univ K) u (fun x ↦ (hu x).symm)

/-- **No open neighbourhood of `K` is Hausdorff**: the branch points `0` and `0'` lie in `K`
(`Counterexample.BranchingLine.not_t2Space_of_mem`). -/
theorem not_t2Space_of_subset {U : Set X} (hU : IsOpen U) (hKU : K ⊆ U) : ¬ T2Space U :=
  not_t2Space_of_mem hU (hKU (Or.inl ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩))
    (hKU (Or.inr ⟨0, ⟨le_rfl, by norm_num⟩, q_inr_of_nonneg le_rfl⟩))

/-- Hence `univ` is not Hausdorff, which is all that fails. -/
theorem not_t2Space_univ : ¬ T2Space (univ : Set X) :=
  fun h => densityIntegral_extDeriv_ne_zero (densityIntegral_extDeriv_eq_zero_of_t2Space h)

end DifferentialForm.HausdorffWitness
