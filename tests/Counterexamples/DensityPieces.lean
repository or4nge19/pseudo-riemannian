/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecificLimits.Normed
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.DifferentialForm.DensityLocal

/-!
# Pieces of a density integral: disjoint, countable, absolutely summable

`Manifold.densityIntegrable_iff_and_hasSum_of_mem_maximalAtlas` reads a density through countably
many pieces in charts of the maximal atlas, pairwise meeting in null sets, with summable integrals
of norms. On the real line, read in the identity chart, the three conditions are forced.

## The countermodels

* `ρ₁`, the indicator of `[0, 1]` on the basis `(1)`, read on two copies of the line: every other
  hypothesis holds and the two chart integrals sum to twice its integral
  (`DensityPieces.not_hasSum_of_not_pairwise`).
* `ρ₁` read on the points of the line: the uncountable family has zero chart integrals
  (`DensityPieces.not_hasSum_of_uncountable`).
* `ρ₂`, equal to `(-1) ^ k / (k + 1)` on the basis `(1)` over `[k, k + 1)` and `0` on the negative
  half-line: its pieces are integrable and their integrals form a convergent series, and it is not
  integrable, the integrals of norms being the harmonic series
  (`DensityPieces.not_densityIntegrable_of_tendsto`).
-/

@[expose] public section

open Set Filter Function MeasureTheory Module Manifold
open scoped Manifold Topology

noncomputable section

namespace Counterexample.DensityPieces

instance : Fact (finrank ℝ ℝ = 1) := ⟨finrank_self ℝ⟩

/-- The basis `(1)` of the real line. -/
def e₁ : Basis (Fin 1) ℝ ℝ := Basis.singleton (Fin 1) ℝ

/-- The identity chart of the real line. -/
def c₀ : OpenPartialHomeomorph ℝ ℝ := OpenPartialHomeomorph.refl ℝ

theorem c₀_mem_maximalAtlas : c₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ) 1 ℝ :=
  IsManifold.chart_mem_maximalAtlas (0 : ℝ)

/-- A piece of the line read in the identity chart is itself. -/
theorem reading_piece (P : Set ℝ) :
    (c₀.extend 𝓘(ℝ, ℝ)).target ∩ (c₀.extend 𝓘(ℝ, ℝ)).symm ⁻¹' P = P := by
  simp [c₀]

/-- A density read in the identity chart is its value on the basis `(1)`. -/
theorem reading_apply (ρ : Π x : ℝ, Module.AbsDensity ℝ (TangentSpace 𝓘(ℝ, ℝ) x) ℝ (Fin 1))
    (y : ℝ) : ρ ((c₀.extend 𝓘(ℝ, ℝ)).symm y)
      (⇑(fderivWithin ℝ (extChartAt 𝓘(ℝ, ℝ) ((c₀.extend 𝓘(ℝ, ℝ)).symm y) ∘
        (c₀.extend 𝓘(ℝ, ℝ)).symm) (range 𝓘(ℝ, ℝ)) y) ∘ ⇑e₁) = ρ y e₁ := by
  simp [c₀]
  rfl

theorem measure_Icc_pos : 0 < e₁.addHaar.real (Icc (0 : ℝ) 1) :=
  ENNReal.toReal_pos ((measure_mono Ioo_subset_Icc_self).trans_lt' (isOpen_Ioo.measure_pos _
    (nonempty_Ioo.2 zero_lt_one))).ne' isCompact_Icc.measure_lt_top.ne

/-! ### Two copies of one piece -/

/-- The indicator of `[0, 1]` on the basis `(1)`. -/
def ρ₁ (x : ℝ) : Module.AbsDensity ℝ (TangentSpace 𝓘(ℝ, ℝ) x) ℝ (Fin 1) :=
  Module.Density.ofBasis e₁ ((Icc (0 : ℝ) 1).indicator 1 x)

theorem ρ₁_e₁ (x : ℝ) : ρ₁ x e₁ = (Icc (0 : ℝ) 1).indicator 1 x :=
  Module.Density.ofBasis_apply_self _ _

theorem integrable_ρ₁ : Integrable (fun x ↦ ρ₁ x e₁) e₁.addHaar := by
  simp only [ρ₁_e₁]
  exact (integrable_indicator_iff measurableSet_Icc).2
    (integrableOn_const isCompact_Icc.measure_lt_top.ne)

theorem integral_ρ₁ : ∫ x, ρ₁ x e₁ ∂e₁.addHaar = e₁.addHaar.real (Icc (0 : ℝ) 1) := by
  simp only [ρ₁_e₁]
  exact integral_indicator_one measurableSet_Icc

/-- **Disjointness is forced**: the line read twice in the identity chart meets every other
hypothesis, `ρ₁` is integrable, and its chart integrals over the two pieces do not sum to its
integral. -/
theorem not_hasSum_of_not_pairwise :
    (∀ i : Bool, MeasurableSet ((c₀.extend 𝓘(ℝ, ℝ)).target ∩ (c₀.extend 𝓘(ℝ, ℝ)).symm ⁻¹'
      (fun _ ↦ univ : Bool → Set ℝ) i)) ∧
    (∀ x, Measure.addHaar ((extChartAt 𝓘(ℝ, ℝ) x).target ∩ (extChartAt 𝓘(ℝ, ℝ) x).symm ⁻¹'
      ({x | ρ₁ x ≠ 0} \ ⋃ _ : Bool, univ)) = 0) ∧
    ¬(Pairwise fun i j : Bool ↦ ∀ x, Measure.addHaar ((extChartAt 𝓘(ℝ, ℝ) x).target ∩
      (extChartAt 𝓘(ℝ, ℝ) x).symm ⁻¹' ((fun _ ↦ univ : Bool → Set ℝ) i ∩
        (fun _ ↦ univ : Bool → Set ℝ) j)) = 0) ∧
    Manifold.DensityIntegrable 𝓘(ℝ, ℝ) ρ₁ ∧
    ¬HasSum (fun _ : Bool ↦ ∫ y in (c₀.extend 𝓘(ℝ, ℝ)).target ∩ (c₀.extend 𝓘(ℝ, ℝ)).symm ⁻¹' univ,
      ρ₁ ((c₀.extend 𝓘(ℝ, ℝ)).symm y) (⇑(fderivWithin ℝ (extChartAt 𝓘(ℝ, ℝ)
        ((c₀.extend 𝓘(ℝ, ℝ)).symm y) ∘ (c₀.extend 𝓘(ℝ, ℝ)).symm) (range 𝓘(ℝ, ℝ)) y) ∘ ⇑e₁)
          ∂e₁.addHaar) (Manifold.densityIntegral 𝓘(ℝ, ℝ) ρ₁) := by
  refine ⟨fun _ ↦ by rw [reading_piece]; exact MeasurableSet.univ, fun x ↦ by
      rw [sdiff_eq_empty.2 fun z _ ↦ mem_iUnion.2 ⟨true, mem_univ z⟩]; simp, fun h ↦ ?_,
    (Manifold.densityIntegrable_modelSpace e₁).2 integrable_ρ₁, fun h ↦ ?_⟩
  · refine isOpen_univ.measure_ne_zero (Measure.addHaar : Measure ℝ) univ_nonempty ?_
    simpa [extChartAt_model_space_eq_id] using @h true false (by decide) (0 : ℝ)
  · simp only [reading_piece, reading_apply, setIntegral_univ, integral_ρ₁,
      Manifold.densityIntegral_modelSpace_of_basis e₁] at h
    have h2 := h.unique (hasSum_fintype _)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul,
      Nat.cast_ofNat] at h2
    linarith [measure_Icc_pos]

/-- **Countability is forced**: the points of the line, read in the identity chart, meet every
other hypothesis, and their chart integrals, all `0`, do not sum to the integral of `ρ₁`. -/
theorem not_hasSum_of_uncountable :
    (∀ x : ℝ, MeasurableSet ((c₀.extend 𝓘(ℝ, ℝ)).target ∩ (c₀.extend 𝓘(ℝ, ℝ)).symm ⁻¹' {x})) ∧
    (Pairwise fun x y : ℝ ↦ ∀ z, Measure.addHaar ((extChartAt 𝓘(ℝ, ℝ) z).target ∩
      (extChartAt 𝓘(ℝ, ℝ) z).symm ⁻¹' ({x} ∩ {y})) = 0) ∧
    (∀ z, Measure.addHaar ((extChartAt 𝓘(ℝ, ℝ) z).target ∩ (extChartAt 𝓘(ℝ, ℝ) z).symm ⁻¹'
      ({x | ρ₁ x ≠ 0} \ ⋃ x : ℝ, {x})) = 0) ∧
    ¬HasSum (fun x : ℝ ↦ ∫ y in (c₀.extend 𝓘(ℝ, ℝ)).target ∩ (c₀.extend 𝓘(ℝ, ℝ)).symm ⁻¹' {x},
      ρ₁ ((c₀.extend 𝓘(ℝ, ℝ)).symm y) (⇑(fderivWithin ℝ (extChartAt 𝓘(ℝ, ℝ)
        ((c₀.extend 𝓘(ℝ, ℝ)).symm y) ∘ (c₀.extend 𝓘(ℝ, ℝ)).symm) (range 𝓘(ℝ, ℝ)) y) ∘ ⇑e₁)
          ∂e₁.addHaar) (Manifold.densityIntegral 𝓘(ℝ, ℝ) ρ₁) := by
  refine ⟨fun x ↦ by rw [reading_piece]; exact measurableSet_singleton x,
    fun x y _ z ↦ measure_mono_null (inter_subset_inter_right _ (preimage_mono inter_subset_left))
      (by simp), fun z ↦ by simp [iUnion_of_singleton],
    fun h ↦ measure_Icc_pos.ne' ?_⟩
  rw [← integral_ρ₁, ← Manifold.densityIntegral_modelSpace_of_basis e₁]
  exact h.unique ((congrArg (HasSum · 0) (funext fun x ↦ setIntegral_measure_zero _
    (by rw [reading_piece]; exact measure_singleton x))).mpr hasSum_zero)

/-! ### An alternating series of pieces -/

/-- `(-1) ^ k / (k + 1)`. -/
def a (k : ℕ) : ℝ := (-1) ^ k * (1 / ((k : ℝ) + 1))

/-- `a k` on the basis `(1)` over `[k, k + 1)`, and `0` on the negative half-line. -/
def ρ₂ (x : ℝ) : Module.AbsDensity ℝ (TangentSpace 𝓘(ℝ, ℝ) x) ℝ (Fin 1) :=
  if 0 ≤ x then Module.Density.ofBasis e₁ (a ⌊x⌋₊) else 0

theorem ρ₂_e₁ {k : ℕ} {x : ℝ} (hx : x ∈ Ico (k : ℝ) (k + 1)) : ρ₂ x e₁ = a k :=
  (DFunLike.congr_fun (ite_eq_left ((Nat.cast_nonneg k).trans hx.1)) _).trans
    ((Module.Density.ofBasis_apply_self e₁ _).trans
      (congrArg a ((Nat.floor_eq_iff ((Nat.cast_nonneg k).trans hx.1)).2 hx)))

theorem measure_Ico (k : ℕ) :
    e₁.addHaar (Ico (k : ℝ) (k + 1)) = e₁.addHaar (Ico 0 1) := by
  rw [← measure_preimage_add_right e₁.addHaar (-(k : ℝ)) (Ico 0 1), preimage_add_const_Ico]
  congr 2 <;> ring

theorem setIntegral_ρ₂ (f : ℝ → ℝ) (k : ℕ) :
    ∫ x in Ico (k : ℝ) (k + 1), f (ρ₂ x e₁) ∂e₁.addHaar = e₁.addHaar.real (Ico 0 1) * f (a k) := by
  rw [setIntegral_congr_fun measurableSet_Ico fun x hx ↦ congrArg f (ρ₂_e₁ hx), setIntegral_const,
    measureReal_def, measure_Ico, smul_eq_mul, measureReal_def]

theorem norm_a (k : ℕ) : ‖a k‖ = 1 / ((k : ℝ) + 1) := by
  rw [a, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Real.norm_of_nonneg (by positivity)]

theorem measure_Ico_pos : 0 < e₁.addHaar.real (Ico (0 : ℝ) 1) :=
  ENNReal.toReal_pos ((measure_mono Ioo_subset_Ico_self).trans_lt' (isOpen_Ioo.measure_pos _
    (nonempty_Ioo.2 zero_lt_one))).ne' measure_Ico_lt_top.ne

theorem pairwise_disjoint_Ico : Pairwise (Disjoint on fun k : ℕ ↦ Ico (k : ℝ) (k + 1)) :=
  fun k m hkm ↦ disjoint_left.2 fun _ hk hm ↦ hkm
    (((Nat.floor_eq_iff ((Nat.cast_nonneg k).trans hk.1)).2 hk).symm.trans
      ((Nat.floor_eq_iff ((Nat.cast_nonneg m).trans hm.1)).2 hm))

/-- **Absolute summability is forced**: the pieces `[k, k + 1)` of `ρ₂`, read in the identity
chart, meet every other hypothesis; they are integrable and the series of their integrals
converges, and `ρ₂` is not integrable. -/
theorem not_densityIntegrable_of_tendsto :
    (Pairwise fun k m : ℕ ↦ ∀ x, Measure.addHaar ((extChartAt 𝓘(ℝ, ℝ) x).target ∩
      (extChartAt 𝓘(ℝ, ℝ) x).symm ⁻¹' (Ico (k : ℝ) (k + 1) ∩ Ico (m : ℝ) (m + 1))) = 0) ∧
    (∀ x, Measure.addHaar ((extChartAt 𝓘(ℝ, ℝ) x).target ∩ (extChartAt 𝓘(ℝ, ℝ) x).symm ⁻¹'
      ({x | ρ₂ x ≠ 0} \ ⋃ k : ℕ, Ico (k : ℝ) (k + 1))) = 0) ∧
    (∀ k : ℕ, IntegrableOn (fun x ↦ ρ₂ x e₁) (Ico (k : ℝ) (k + 1)) e₁.addHaar) ∧
    (∃ l, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ∫ x in Ico (k : ℝ) (k + 1), ρ₂ x e₁ ∂e₁.addHaar)
      atTop (𝓝 l)) ∧
    ¬Manifold.DensityIntegrable 𝓘(ℝ, ℝ) ρ₂ := by
  have hd : Pairwise fun k m : ℕ ↦ ∀ x, Measure.addHaar ((extChartAt 𝓘(ℝ, ℝ) x).target ∩
      (extChartAt 𝓘(ℝ, ℝ) x).symm ⁻¹' (Ico (k : ℝ) (k + 1) ∩ Ico (m : ℝ) (m + 1))) = 0 :=
    fun k m hkm x ↦ by simp [(pairwise_disjoint_Ico hkm).inter_eq]
  have hcov : ∀ x, Measure.addHaar ((extChartAt 𝓘(ℝ, ℝ) x).target ∩
      (extChartAt 𝓘(ℝ, ℝ) x).symm ⁻¹' ({x | ρ₂ x ≠ 0} \ ⋃ k : ℕ, Ico (k : ℝ) (k + 1))) = 0 :=
    fun x ↦ by
      have hsub : {x | ρ₂ x ≠ 0} ⊆ ⋃ k : ℕ, Ico (k : ℝ) (k + 1) := fun y hy ↦ mem_iUnion.2
        ⟨⌊y⌋₊, Nat.floor_le (not_lt.1 fun h ↦ hy (by simp [ρ₂, h.not_ge])), Nat.lt_floor_add_one y⟩
      rw [sdiff_eq_empty.2 hsub]
      simp
  have hint : ∀ k : ℕ, IntegrableOn (fun x ↦ ρ₂ x e₁) (Ico (k : ℝ) (k + 1)) e₁.addHaar :=
    fun k ↦ (integrableOn_const (C := a k) measure_Ico_lt_top.ne).congr_fun
      (fun x hx ↦ (ρ₂_e₁ hx).symm) measurableSet_Ico
  refine ⟨hd, hcov, hint, ?_, fun hi ↦ ?_⟩
  · obtain ⟨l, hl⟩ := Antitone.tendsto_alternating_series_of_tendsto_zero
      (f := fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) (fun k m hkm ↦ one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.succ_le_succ hkm))
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine ⟨e₁.addHaar.real (Ico 0 1) * l, (hl.const_mul _).congr fun N ↦ ?_⟩
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (setIntegral_ρ₂ id k).symm
  · have h := ((Manifold.densityIntegrable_iff_and_hasSum_of_mem_maximalAtlas 𝓘(ℝ, ℝ)
      (e := fun _ ↦ c₀) (P := fun k : ℕ ↦ Ico (k : ℝ) (k + 1)) (fun _ ↦ c₀_mem_maximalAtlas)
      (fun _ ↦ subset_univ _) (fun k ↦ by rw [reading_piece]; exact measurableSet_Ico) hd hcov
      e₁).1.1 hi).2
    simp only [reading_piece, reading_apply, setIntegral_ρ₂ norm, norm_a] at h
    refine Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 ?_)
    simpa [measure_Ico_pos.ne'] using h.mul_left (e₁.addHaar.real (Ico 0 1))⁻¹

end Counterexample.DensityPieces
