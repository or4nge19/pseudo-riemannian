/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import PseudoRiemannian.ToMathlib.LinearAlgebra.Density.Basic
public import PseudoRiemannian.ToMathlib.Topology.VectorBundle.Orientation

/-!
# The rank and connectedness hypotheses on densities and orientations are forced

The line structure of `Module.Density V W ι` (`Module.Density.unit_eq`,
`Module.Density.unit_smul_norm`, `Module.Density.ratio_smul_self`,
`Module.Density.map_eq_zero_of_not_linearIndependent`) assumes `finrank ℝ V = card ι`, and
`VectorBundleOrientation.eq_or_eq_neg` assumes that the degree is the rank and that the base is
preconnected. This file shows that none of these hypotheses can be dropped, and that
`Module.Density.ofTwisted_eq` needs the twisted form to be odd.

## The countermodels

* On `V = ℝ` with frames of two vectors, `b ↦ (|b 0|, |b 1|) ∈ ℝ × ℝ` is a density
  (`ρ₀`): every frame is degenerate, `ρ₀` vanishes on none of the two coordinate frames, and its
  direction is `(1, 0)` on one and `(0, 1)` on the other. Its two coordinates are real densities
  neither of which is a multiple of the other.
* On the trivial bundle with fibre the real plane `ℂ` over a point, in degree `Fin 1`, the
  orientations given by the real and imaginary parts are neither equal nor opposite.
* On the trivial line bundle over the two-point space `Bool`, the constant orientation and the
  orientation that flips over `false` are neither equal nor opposite.
* A constant, nonzero, non-odd `η` gives `ofTwisted η` different from `ofOrientation o (η o)` for
  one of the two orientations `o` of `ℝ`.
-/

@[expose] public section

open Bundle Module

noncomputable section

namespace Counterexample.DensityOrientation

/-! ### Densities in the wrong rank -/

theorem linearMap_apply_eq (L : ℝ →ₗ[ℝ] ℝ) (x : ℝ) : L x = x * L 1 := by
  rw [← smul_eq_mul, ← L.map_smul, smul_eq_mul, mul_one]

/-- `b ↦ (|b 0|, |b 1|)`, a density on `ℝ` read on frames of two vectors. -/
def ρ₀ : Module.Density ℝ (ℝ × ℝ) (Fin 2) where
  toFun b := (|b 0|, |b 1|)
  map_comp' L b := by
    simp only [Function.comp_apply, LinearMap.det_ring, Prod.smul_mk, smul_eq_mul,
      linearMap_apply_eq L (b 0), linearMap_apply_eq L (b 1), abs_mul, mul_comm]

/-- The first coordinate of `ρ₀`, a real density. -/
def σ₁ : Module.Density ℝ ℝ (Fin 2) where
  toFun b := |b 0|
  map_comp' L b := by
    simp only [Function.comp_apply, LinearMap.det_ring, smul_eq_mul,
      linearMap_apply_eq L (b 0), abs_mul, mul_comm]

/-- The second coordinate of `ρ₀`, a real density. -/
def σ₂ : Module.Density ℝ ℝ (Fin 2) where
  toFun b := |b 1|
  map_comp' L b := by
    simp only [Function.comp_apply, LinearMap.det_ring, smul_eq_mul,
      linearMap_apply_eq L (b 1), abs_mul, mul_comm]

theorem finrank_ne_card : finrank ℝ ℝ ≠ Fintype.card (Fin 2) := by
  simp

theorem ρ₀_apply (b : Fin 2 → ℝ) : ρ₀ b = (|b 0|, |b 1|) :=
  rfl

/-- The direction of `ρ₀` depends on the frame. -/
theorem inv_norm_smul_ne :
    ‖ρ₀ ![1, 0]‖⁻¹ • ρ₀ ![1, 0] ≠ ‖ρ₀ ![0, 1]‖⁻¹ • ρ₀ ![0, 1] := by
  simp [ρ₀_apply]

/-- `Module.Density.unit_eq` is false without `finrank ℝ V = card ι`. -/
theorem not_forall_unit_eq :
    ¬∀ (ρ : Module.Density ℝ (ℝ × ℝ) (Fin 2)) (b : Fin 2 → ℝ), ρ b ≠ 0 →
      ρ.unit = ‖ρ b‖⁻¹ • ρ b := fun h ↦
  inv_norm_smul_ne ((h ρ₀ ![1, 0] (by simp [ρ₀_apply])).symm.trans
    (h ρ₀ ![0, 1] (by simp [ρ₀_apply])))

/-- `Module.Density.unit_smul_norm` is false without `finrank ℝ V = card ι`. -/
theorem not_forall_unit_smul_norm :
    ¬∀ (ρ : Module.Density ℝ (ℝ × ℝ) (Fin 2)) (b : Fin 2 → ℝ), ρ.norm b • ρ.unit = ρ b :=
  fun h ↦ not_forall_unit_eq fun ρ b hb ↦
    calc ρ.unit = (‖ρ b‖⁻¹ * ‖ρ b‖) • ρ.unit := by
          rw [inv_mul_cancel₀ (norm_ne_zero_iff.2 hb), one_smul]
      _ = ‖ρ b‖⁻¹ • ρ b := by
          rw [mul_smul]
          exact congrArg (‖ρ b‖⁻¹ • ·) (h ρ b)

/-- `Module.Density.ratio_smul_self` is false without `finrank ℝ V = card ι`: `σ₁` is not a
multiple of the nonzero `σ₂`. -/
theorem not_forall_ratio_smul_self :
    ¬∀ σ ρ : Module.Density ℝ ℝ (Fin 2), ρ ≠ 0 → σ.ratio ρ • ρ = σ := fun h ↦ by
  have hρ : σ₂ ≠ 0 := fun h0 ↦ by
    simpa [σ₂] using congrArg (fun ρ : Module.Density ℝ ℝ (Fin 2) ↦ ρ ![0, 1]) h0
  have h₁ := congrArg (fun ρ : Module.Density ℝ ℝ (Fin 2) ↦ ρ ![1, 0]) (h σ₁ σ₂ hρ)
  simp [σ₁, σ₂, Module.Density.smul_apply] at h₁

/-- `Module.Density.map_eq_zero_of_not_linearIndependent` is false without
`finrank ℝ V = card ι`: `ρ₀` does not vanish on the degenerate frame `(1, 0)`. -/
theorem not_forall_map_eq_zero_of_not_linearIndependent :
    ¬∀ (ρ : Module.Density ℝ (ℝ × ℝ) (Fin 2)) (b : Fin 2 → ℝ), ¬LinearIndependent ℝ b →
      ρ b = 0 := fun h ↦ by
  have hb : ¬LinearIndependent ℝ ![(1 : ℝ), 0] := fun hli ↦ hli.ne_zero 1 (by simp)
  simpa [ρ₀_apply] using h ρ₀ _ hb

/-- `Module.Density.ratio_smul_self` is false for `ρ = 0`. -/
theorem not_forall_ratio_smul_zero :
    ¬∀ σ : Module.Density ℝ ℝ (Fin 1), σ.ratio 0 • (0 : Module.Density ℝ ℝ (Fin 1)) = σ :=
  fun h ↦ by
    have h₁ := congrArg (fun ρ : Module.Density ℝ ℝ (Fin 1) ↦ ρ ![1])
      (h (Module.Density.ofBasis (Basis.singleton (Fin 1) ℝ) 1))
    simp [Basis.det_apply, Basis.toMatrix_apply] at h₁

/-! ### Twisted forms must be odd -/

/-- The identity of `ℝ` as an alternating map of degree `Fin 1`. -/
def φ₁ : ℝ [⋀^Fin 1]→ₗ[ℝ] ℝ :=
  AlternatingMap.ofSubsingleton ℝ ℝ ℝ 0 LinearMap.id

theorem finrank_real : finrank ℝ ℝ = Fintype.card (Fin 1) := by
  simp

/-- `Module.Density.ofTwisted_eq` is false for a twisted form that is not odd. -/
theorem not_forall_ofTwisted_eq :
    ¬∀ (η : Orientation ℝ ℝ (Fin 1) → ℝ [⋀^Fin 1]→ₗ[ℝ] ℝ) (o : Orientation ℝ ℝ (Fin 1)),
      Module.Density.ofTwisted finrank_real η = Module.Density.ofOrientation finrank_real o (η o) :=
  fun h ↦ by
    set o := (Basis.singleton (Fin 1) ℝ).orientation
    have h₀ : Module.Density.ofOrientation finrank_real o φ₁ =
        -Module.Density.ofOrientation finrank_real o φ₁ := by
      rw [← Module.Density.ofOrientation_neg_left, ← h (fun _ ↦ φ₁) (-o), h (fun _ ↦ φ₁) o]
    have h₁ := congrArg (fun ρ : Module.Density ℝ ℝ (Fin 1) ↦ ρ (Basis.singleton (Fin 1) ℝ)) h₀
    have hφ : φ₁ (Basis.singleton (Fin 1) ℝ) = 1 := by simp [φ₁]
    simp only [Module.Density.neg_apply, Module.Density.ofOrientation_apply] at h₁
    rw [hφ, smul_eq_mul, mul_one] at h₁
    exact o.frameSign_ne_zero (Basis.singleton (Fin 1) ℝ) (by linarith)

/-! ### Orientations of bundles in the wrong degree, or over a disconnected base -/

/-- The real and imaginary parts, as alternating maps of degree `Fin 1` on the real plane `ℂ`. -/
def re₁ : ℂ [⋀^Fin 1]→ₗ[ℝ] ℝ :=
  AlternatingMap.ofSubsingleton ℝ ℂ ℝ 0 Complex.reLm

/-- See `re₁`. -/
def im₁ : ℂ [⋀^Fin 1]→ₗ[ℝ] ℝ :=
  AlternatingMap.ofSubsingleton ℝ ℂ ℝ 0 Complex.imLm

theorem re₁_one : re₁ ![1] = 1 := by
  simp [re₁]

theorem im₁_one : im₁ ![1] = 0 := by
  simp [im₁]

theorem re₁_ne_zero : re₁ ≠ 0 := fun h ↦ by
  simpa [h] using re₁_one

theorem im₁_ne_zero : im₁ ≠ 0 := fun h ↦ by
  simpa [im₁] using congrArg (fun a : ℂ [⋀^Fin 1]→ₗ[ℝ] ℝ ↦ a ![Complex.I]) h

theorem not_sameRay_re₁ {g : ℂ [⋀^Fin 1]→ₗ[ℝ] ℝ} (hg : g ≠ 0) (h₀ : g ![1] = 0) :
    ¬SameRay ℝ re₁ g := fun h ↦ by
  obtain ⟨r₁, r₂, h₁, -, h⟩ := h.exists_pos re₁_ne_zero hg
  have := congrArg (fun a : ℂ [⋀^Fin 1]→ₗ[ℝ] ℝ ↦ a ![1]) h
  simp only [smul_apply, re₁_one, h₀, smul_eq_mul, mul_one, mul_zero] at this
  exact h₁.ne' this

/-- `VectorBundleOrientation.eq_or_eq_neg` is false in a degree below the rank: two orientations of
the real plane over a point, in degree `Fin 1`. -/
theorem not_eq_or_eq_neg_of_degree_lt_rank :
    ¬(VectorBundleOrientation.trivial Unit (rayOfNeZero ℝ re₁ re₁_ne_zero) =
          VectorBundleOrientation.trivial Unit (rayOfNeZero ℝ im₁ im₁_ne_zero) ∨
        VectorBundleOrientation.trivial Unit (rayOfNeZero ℝ re₁ re₁_ne_zero) =
          -VectorBundleOrientation.trivial Unit (rayOfNeZero ℝ im₁ im₁_ne_zero)) := by
  rintro (h | h) <;> have h' := DFunLike.congr_fun h ()
  · exact not_sameRay_re₁ im₁_ne_zero im₁_one ((ray_eq_iff re₁_ne_zero im₁_ne_zero).1 h')
  · rw [VectorBundleOrientation.neg_apply] at h'
    exact not_sameRay_re₁ (neg_ne_zero.2 im₁_ne_zero) (by rw [neg_apply, im₁_one,
      neg_zero]) ((ray_eq_iff re₁_ne_zero (neg_ne_zero.2 im₁_ne_zero)).1
        (h'.trans (neg_rayOfNeZero ℝ im₁ im₁_ne_zero)))

theorem card_ne_finrank_complex : Fintype.card (Fin 1) ≠ finrank ℝ ℂ := by
  rw [Complex.finrank_real_complex]
  simp

/-- The positive orientation of `ℝ` in degree `Fin 1`. -/
def o₁ : Orientation ℝ ℝ (Fin 1) :=
  (Basis.singleton (Fin 1) ℝ).orientation

/-- The orientation of the trivial line bundle over `Bool` that is `o₁` over `true` and `-o₁`
over `false`. -/
def flip : VectorBundleOrientation ℝ (Bundle.Trivial Bool ℝ) (Fin 1) where
  toFun b := if b then o₁ else -o₁
  eventually_mapOrientation_eq' b₀ := by
    rw [nhds_discrete, Filter.eventually_pure]
    exact fun _ ↦ rfl

/-- The constant orientation `o₁` of the trivial line bundle over `Bool`. -/
abbrev same : VectorBundleOrientation ℝ (Bundle.Trivial Bool ℝ) (Fin 1) :=
  VectorBundleOrientation.trivial Bool o₁

/-- `VectorBundleOrientation.eq_or_eq_neg` is false over a disconnected base. -/
theorem not_eq_or_eq_neg_of_not_preconnected : ¬(same = flip ∨ same = -flip) := by
  rintro (h | h)
  · exact Module.Ray.ne_neg_self o₁ (DFunLike.congr_fun h false)
  · exact Module.Ray.ne_neg_self o₁ ((DFunLike.congr_fun h true).trans rfl)

theorem not_preconnectedSpace_bool : ¬PreconnectedSpace Bool := fun _ ↦ by
  rcases (isClopen_iff (α := Bool)).1 (isClopen_discrete {true}) with h | h
  · exact Set.singleton_ne_empty true h
  · have hf := Set.mem_univ false
    rw [← h] at hf
    simp at hf

end Counterexample.DensityOrientation
