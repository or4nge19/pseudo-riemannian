/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Instances.RealVectorSpace
public import PseudoRiemannian.ToMathlib.LinearAlgebra.Density.Basic
public import PseudoRiemannian.ToMathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Integrating a density needs a norm compatible with the scalars

`Manifold.DensityIntegrable` asks integrability on the chart frames of every basis of the model.
For a normed space `W` one basis is enough (`Manifold.densityIntegrable_iff_of_basis`,
`Module.Basis.setIntegral_norm_addHaar_eq_of_abs_det`). This file shows that for a normed additive
group with a real module structure it is not, so the definition cannot ask for one basis only.
On `ℝ`, with the norm `‖w‖ = |φ w|` for the `ℚ`-linear automorphism `φ` exchanging `1` and `√2` on
a Hamel basis, `w ↦ √2 • w` is unbounded near `0`, and a density on the real line is integrable on
the basis `(1)` and not on the basis `(√2)`, each against its Haar measure.

## The countermodel

* `DensityBasis.hamel`: a basis of `ℝ` over `ℚ` containing `1` and `√2`; `DensityBasis.φ`
  exchanges them.
* `DensityBasis.Twisted`: `ℝ` with its real module structure and the norm `|φ ·|`.
* `DensityBasis.integrable_not_integrable`: the density `x ↦ u ⌊x⌋₊` on the basis `(1)`, `0` on
  the negative half-line; `DensityBasis.not_summable_basis` reads it on the pieces `[k, k + 1)`.
-/

@[expose] public section

open Set Function MeasureTheory Module Filter Metric

noncomputable section

namespace DensityBasis

theorem linearIndepOn_one_sqrt_two : LinearIndepOn ℚ id ({1, √2} : Set ℝ) := by
  rw [LinearIndepOn.pair_iff _ (by simpa using (irrational_sqrt_two.ne_one).symm)]
  intro s t h
  by_contra hst
  rcases eq_or_ne t 0 with rfl | ht
  · exact hst ⟨by simpa using h, rfl⟩
  · refine irrational_sqrt_two ⟨-s / t, ?_⟩
    simp only [id, Rat.smul_def, mul_one] at h
    push_cast
    field_simp
    linarith

/-- A basis of `ℝ` over `ℚ` through `1` and `√2`. -/
def hamel : Basis (linearIndepOn_one_sqrt_two.extend (subset_univ _)) ℚ ℝ :=
  Basis.extend linearIndepOn_one_sqrt_two

/-- The index of `1` in `hamel`. -/
def i₁ : linearIndepOn_one_sqrt_two.extend (subset_univ _) :=
  ⟨1, Basis.subset_extend _ (mem_insert _ _)⟩

/-- The index of `√2` in `hamel`. -/
def i₂ : linearIndepOn_one_sqrt_two.extend (subset_univ _) :=
  ⟨√2, Basis.subset_extend _ (mem_insert_of_mem _ rfl)⟩

/-- The `ℚ`-linear automorphism of `ℝ` exchanging `1` and `√2`. -/
def φ : ℝ ≃ₗ[ℚ] ℝ := hamel.equiv hamel (Equiv.swap i₁ i₂)

theorem φ_one : φ 1 = √2 := by
  simpa [φ, hamel, i₁, i₂] using hamel.equiv_apply i₁ hamel (Equiv.swap i₁ i₂)

theorem φ_sqrt_two : φ √2 = 1 := by
  simpa [φ, hamel, i₁, i₂] using hamel.equiv_apply i₂ hamel (Equiv.swap i₁ i₂)

theorem φ_symm_one : φ.symm 1 = √2 := by
  rw [LinearEquiv.symm_apply_eq, φ_sqrt_two]

theorem φ_symm_sqrt_two : φ.symm √2 = 1 := by
  rw [LinearEquiv.symm_apply_eq, φ_one]

/-- Multiplication by `√2` read through `φ`: additive, not continuous. -/
def ψ : ℝ →+ ℝ :=
  (φ.toLinearMap.toAddMonoidHom.comp (AddMonoidHom.mulLeft √2)).comp
    φ.symm.toLinearMap.toAddMonoidHom

theorem ψ_apply (t : ℝ) : ψ t = φ (√2 * φ.symm t) := rfl

theorem not_continuous_ψ : ¬Continuous ψ := fun h ↦ by
  have h₁ := map_real_smul ψ h √2 1
  have h₂ : φ 2 = 2 * √2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, map_add, φ_one]
    ring
  rw [smul_eq_mul, mul_one, smul_eq_mul, ψ_apply, ψ_apply, φ_symm_sqrt_two, φ_symm_one, mul_one,
    φ_sqrt_two, Real.mul_self_sqrt zero_le_two, h₂] at h₁
  nlinarith [Real.mul_self_sqrt (zero_le_two : (0 : ℝ) ≤ 2)]

/-- Arbitrarily small points with large image under `ψ`. -/
theorem exists_lt_norm_ψ (k : ℕ) : ∃ t : ℝ, ‖t‖ < (1 / 2) ^ k ∧ 1 < ‖ψ t‖ := by
  by_contra! h
  refine not_continuous_ψ (ψ.continuous_of_isBounded_nhds_zero
    (ball_mem_nhds 0 (pow_pos one_half_pos k)) (isBounded_iff_forall_norm_le.2 ⟨1, ?_⟩))
  rintro _ ⟨t, ht, rfl⟩
  exact h t (mem_ball_zero_iff.1 ht)

/-- `ℝ` with its real module structure and the norm `|φ ·|`, not compatible with the scalars. -/
def Twisted : Type := ℝ

instance : AddCommGroup Twisted := inferInstanceAs (AddCommGroup ℝ)

instance : Module ℝ Twisted := inferInstanceAs (Module ℝ ℝ)

instance : NormedAddCommGroup Twisted :=
  NormedAddCommGroup.induced Twisted ℝ (φ.toLinearMap.toAddMonoidHom : Twisted →+ ℝ) φ.injective

theorem norm_twisted (w : Twisted) : ‖w‖ = ‖φ w‖ := rfl

/-- The values: small, while their multiples by `√2` are not. -/
def u (k : ℕ) : Twisted := φ.symm (exists_lt_norm_ψ k).choose

theorem norm_u_lt (k : ℕ) : ‖u k‖ < (1 / 2) ^ k := by
  rw [norm_twisted, u, LinearEquiv.apply_symm_apply]
  exact (exists_lt_norm_ψ k).choose_spec.1

theorem one_lt_norm_smul_u (k : ℕ) : 1 < ‖(√2 : ℝ) • u k‖ :=
  (exists_lt_norm_ψ k).choose_spec.2

/-- The basis `(1)` of the real line. -/
def e : Basis (Fin 1) ℝ ℝ := Basis.singleton (Fin 1) ℝ

/-- The basis `(√2)` of the real line. -/
def e' : Basis (Fin 1) ℝ ℝ :=
  e.isUnitSMul (w := fun _ ↦ √2) fun _ ↦ (Real.sqrt_pos.2 zero_lt_two).ne'.isUnit

theorem abs_det_e' : |e.det e'| = √2 := by
  rw [Basis.det_apply, Matrix.det_unique]
  simp [e, e', Basis.toMatrix_apply, Basis.isUnitSMul_apply]

/-- The density on the real line equal to `u k` on the basis `(1)` over `[k, k + 1)`, and `0` on
the negative half-line. -/
def ρ (x : ℝ) : Module.AbsDensity ℝ ℝ Twisted (Fin 1) :=
  if 0 ≤ x then Module.Density.ofBasis e (u ⌊x⌋₊) else 0

theorem ρ_e {k : ℕ} {x : ℝ} (hx : x ∈ Ico (k : ℝ) (k + 1)) : ρ x e = u k := by
  simp only [ρ, (Nat.cast_nonneg k).trans hx.1, ↓reduceIte, Module.Density.ofBasis_apply_self]
  exact congrArg u ((Nat.floor_eq_iff ((Nat.cast_nonneg k).trans hx.1)).2 hx)

theorem ρ_of_neg {x : ℝ} (hx : x < 0) : ρ x = 0 := by
  simp [ρ, hx.not_ge]

theorem ρ_e' {k : ℕ} {x : ℝ} (hx : x ∈ Ico (k : ℝ) (k + 1)) : ρ x e' = (√2 : ℝ) • u k := by
  rw [Module.Density.apply_eq_abs_det_smul _ e, abs_det_e', ρ_e hx]

theorem measure_Ico (μ : Measure ℝ) [μ.IsAddHaarMeasure] (k : ℕ) :
    μ (Ico (k : ℝ) (k + 1)) = μ (Ico 0 1) := by
  rw [← measure_preimage_add_right μ (-(k : ℝ)) (Ico 0 1), preimage_add_const_Ico]
  congr 2 <;> ring

theorem integral_norm_ρ (b : Basis (Fin 1) ℝ ℝ) (w : ℕ → Twisted)
    (hw : ∀ (k : ℕ) (x : ℝ), x ∈ Ico (k : ℝ) (k + 1) → ρ x b = w k) (k : ℕ) :
    ∫ x in Ico (k : ℝ) (k + 1), ‖ρ x b‖ ∂b.addHaar = (b.addHaar (Ico 0 1)).toReal * ‖w k‖ := by
  rw [setIntegral_congr_fun measurableSet_Ico fun x hx ↦ congrArg norm (hw k x hx),
    setIntegral_const, measureReal_def, measure_Ico, smul_eq_mul]

/-- **The defect**: on the pieces `[k, k + 1)`, the chart integrals of the norm of `ρ` are
summable against the basis `(1)` and not against the basis `(√2)`. -/
theorem not_summable_basis :
    Summable (fun k : ℕ ↦ ∫ x in Ico (k : ℝ) (k + 1), ‖ρ x e‖ ∂e.addHaar) ∧
      ¬Summable (fun k : ℕ ↦ ∫ x in Ico (k : ℝ) (k + 1), ‖ρ x e'‖ ∂e'.addHaar) := by
  simp only [integral_norm_ρ e u (fun _ _ ↦ ρ_e), integral_norm_ρ e' (fun k ↦ (√2 : ℝ) • u k)
    (fun _ _ ↦ ρ_e')]
  have hpos : 0 < (e'.addHaar (Ico 0 1)).toReal :=
    ENNReal.toReal_pos ((measure_mono Ioo_subset_Ico_self).trans_lt' (isOpen_Ioo.measure_pos _
      (nonempty_Ioo.2 zero_lt_one))).ne' (measure_Ico_lt_top).ne
  refine ⟨(Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ (norm_u_lt k).le)
    summable_geometric_two).mul_left _, fun h ↦ ?_⟩
  have := (h.tendsto_atTop_zero.eventually (gt_mem_nhds hpos)).exists
  obtain ⟨k, hk⟩ := this
  nlinarith [one_lt_norm_smul_u k]

theorem integrableOn_ρ (b : Basis (Fin 1) ℝ ℝ) (w : ℕ → Twisted)
    (hw : ∀ (k : ℕ) (x : ℝ), x ∈ Ico (k : ℝ) (k + 1) → ρ x b = w k) (k : ℕ) :
    IntegrableOn (fun x ↦ ρ x b) (Ico (k : ℝ) (k + 1)) b.addHaar :=
  (integrableOn_const (C := w k) measure_Ico_lt_top.ne).congr_fun (fun x hx ↦ (hw k x hx).symm)
    measurableSet_Ico

theorem pairwise_disjoint_Ico : Pairwise (Disjoint on fun k : ℕ ↦ Ico (k : ℝ) (k + 1)) :=
  fun k m hkm ↦ Set.disjoint_left.2 fun _ hk hm ↦ hkm
    (((Nat.floor_eq_iff ((Nat.cast_nonneg k).trans hk.1)).2 hk).symm.trans
      ((Nat.floor_eq_iff ((Nat.cast_nonneg m).trans hm.1)).2 hm))

/-- **The defect, on the whole line**: `ρ` read on the basis `(1)` is integrable against the Haar
measure of `(1)`, and read on `(√2)` it is not integrable against that of `(√2)`. The integral of
the norm is the sum over any countable partition, so no chart partition rescues the second. -/
theorem integrable_not_integrable :
    Integrable (fun x ↦ ρ x e) e.addHaar ∧ ¬Integrable (fun x ↦ ρ x e') e'.addHaar := by
  refine ⟨(integrableOn_iUnion_of_summable_integral_norm (integrableOn_ρ e u fun _ _ ↦ ρ_e)
    not_summable_basis.1).integrable_of_forall_notMem_eq_zero fun x hx ↦ ?_,
    fun h ↦ not_summable_basis.2 ?_⟩
  · have hx0 : x < 0 := by
      by_contra! h0
      exact hx (mem_iUnion.2 ⟨⌊x⌋₊, Nat.floor_le h0, Nat.lt_floor_add_one x⟩)
    rw [ρ_of_neg hx0, Module.Density.zero_apply]
  · exact (hasSum_integral_iUnion (fun _ ↦ measurableSet_Ico) pairwise_disjoint_Ico
      h.norm.integrableOn).summable

end DensityBasis
