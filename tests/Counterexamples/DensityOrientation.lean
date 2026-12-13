/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import PseudoRiemannian.ToMathlib.LinearAlgebra.Density.Basic
public import PseudoRiemannian.ToMathlib.Topology.VectorBundle.Orientation

/-!
# Densities have no junk index; the orientation hypotheses are forced

A density (`Module.Density χ V W ι`) obeys the frame law and vanishes off the bases. This file
shows that the second law is not a consequence of the first, and that it is what removes the junk:
on `V = ℝ` with frames of two vectors, `b ↦ (|b 0|, |b 1|) ∈ ℝ × ℝ` obeys the `|det|` law, does not
vanish on the degenerate frame `(1, 0)`, and its direction depends on the frame; it is not a
density, and the only density in that index type is `0`. It also shows that
`Module.Density.comap_comp` needs a basis of the intermediate space, that
`Module.Density.ofTwisted_eq` needs the twisted form to be odd, and that
`VectorBundleOrientation.eq_or_eq_neg` needs the degree to be the rank and the base to be
preconnected.

## The countermodels

* `ρ₀ b = (|b 0|, |b 1|)` on `ℝ`, frames of two vectors: the frame law without the second law.
* Through `ℝ ⊆ ℝ × ℝ → ℝ`, in degree one, the composite pulls back every density of `ℝ` to itself,
  while the intermediate pullback to `ℝ × ℝ` is `0`.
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

/-! ### The frame law alone admits junk -/

theorem linearMap_apply_eq (L : ℝ →ₗ[ℝ] ℝ) (x : ℝ) : L x = x * L 1 := by
  rw [← smul_eq_mul, ← L.map_smul, smul_eq_mul, mul_one]

/-- `b ↦ (|b 0|, |b 1|)`, a function of frames of two vectors in `ℝ`. -/
def ρ₀ (b : Fin 2 → ℝ) : ℝ × ℝ :=
  (|b 0|, |b 1|)

/-- `ρ₀` obeys the `|det|` frame law. -/
theorem ρ₀_comp (L : ℝ →ₗ[ℝ] ℝ) (b : Fin 2 → ℝ) :
    ρ₀ (⇑L ∘ b) = |LinearMap.det L| • ρ₀ b := by
  simp only [ρ₀, Function.comp_apply, LinearMap.det_ring, Prod.smul_mk, smul_eq_mul,
    linearMap_apply_eq L (b 0), linearMap_apply_eq L (b 1), abs_mul, mul_comm]

/-- `ρ₀` does not vanish on the degenerate frame `(1, 0)`. -/
theorem ρ₀_ne_zero : ρ₀ ![1, 0] ≠ 0 := by
  simp [ρ₀]

/-- The direction of `ρ₀` depends on the frame. -/
theorem inv_norm_smul_ne :
    ‖ρ₀ ![1, 0]‖⁻¹ • ρ₀ ![1, 0] ≠ ‖ρ₀ ![0, 1]‖⁻¹ • ρ₀ ![0, 1] := by
  simp [ρ₀]

instance isEmpty_basis_fin_two : IsEmpty (Basis (Fin 2) ℝ ℝ) :=
  ⟨fun e ↦ by simpa using (finrank_eq_card_basis e).symm⟩

/-- **The second law is forced**: in degree two on `ℝ` every density vanishes, so `ρ₀`, which
obeys the frame law, is not a density. -/
theorem not_exists_density_coe_eq_ρ₀ :
    ¬∃ ρ : Module.AbsDensity ℝ ℝ (ℝ × ℝ) (Fin 2), ⇑ρ = ρ₀ := fun ⟨ρ, h⟩ ↦
  ρ₀_ne_zero (by rw [← h, ρ.apply_eq_zero_of_isEmpty])

/-! ### Pullbacks compose only through a space of the right rank -/

instance isEmpty_basis_fin_one_prod : IsEmpty (Basis (Fin 1) ℝ (ℝ × ℝ)) :=
  ⟨fun e ↦ by simpa using (finrank_eq_card_basis e).symm⟩

/-- The density `|b 0|` on `ℝ`, in degree one. -/
def σ₀ : Module.AbsDensity ℝ ℝ ℝ (Fin 1) :=
  Module.Density.ofBasis (Basis.singleton (Fin 1) ℝ) 1

theorem σ₀_ne_zero : σ₀ ≠ 0 := fun h ↦ by
  have h1 := DFunLike.congr_fun h ⇑(Basis.singleton (Fin 1) ℝ)
  rw [σ₀, Module.Density.ofBasis_apply_self] at h1
  exact one_ne_zero h1

/-- `Module.Density.comap_comp` is false through an intermediate space of the wrong rank: through
`ℝ ⊆ ℝ × ℝ → ℝ` the composite pulls back `σ₀` to itself, the two-step pullback is `0`. -/
theorem comap_comp_ne :
    Module.Density.comap (LinearMap.fst ℝ ℝ ℝ ∘ₗ LinearMap.inl ℝ ℝ ℝ) σ₀ ≠
      Module.Density.comap (LinearMap.inl ℝ ℝ ℝ)
        (Module.Density.comap (LinearMap.fst ℝ ℝ ℝ) σ₀) := by
  rw [Module.Density.comap_of_isEmpty (LinearMap.fst ℝ ℝ ℝ) σ₀, Module.Density.comap_zero,
    LinearMap.fst_comp_inl, Module.Density.comap_id]
  exact σ₀_ne_zero

/-! ### Twisted forms must be odd -/

instance nonempty_basis_fin_one : Nonempty (Basis (Fin 1) ℝ ℝ) :=
  ⟨Basis.singleton (Fin 1) ℝ⟩

/-- The identity of `ℝ` as an alternating map of degree `Fin 1`. -/
def φ₁ : ℝ [⋀^Fin 1]→ₗ[ℝ] ℝ :=
  AlternatingMap.ofSubsingleton ℝ ℝ ℝ 0 LinearMap.id

/-- `Module.Density.ofTwisted_eq` is false for a twisted form that is not odd. -/
theorem not_forall_ofTwisted_eq :
    ¬∀ (η : Orientation ℝ ℝ (Fin 1) → ℝ [⋀^Fin 1]→ₗ[ℝ] ℝ) (o : Orientation ℝ ℝ (Fin 1)),
      Module.Density.ofTwisted η = Module.Density.ofOrientation o (η o) :=
  fun h ↦ by
    set o := (Basis.singleton (Fin 1) ℝ).orientation
    have h₀ : Module.Density.ofOrientation o φ₁ = -Module.Density.ofOrientation o φ₁ := by
      rw [← Module.Density.ofOrientation_neg_left, ← h (fun _ ↦ φ₁) (-o), h (fun _ ↦ φ₁) o]
    have h₁ := DFunLike.congr_fun h₀ ⇑(Basis.singleton (Fin 1) ℝ)
    have hφ : φ₁ (Basis.singleton (Fin 1) ℝ) = 1 := by simp [φ₁]
    rw [Module.Density.neg_apply, Module.Density.ofOrientation_apply, hφ, smul_eq_mul,
      mul_one] at h₁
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

/-- The orientation of the real plane `ℂ` in degree `Fin 1` given by the imaginary part. -/
def oIm : Orientation ℝ ℂ (Fin 1) :=
  rayOfNeZero ℝ im₁ im₁_ne_zero

/-- `VectorBundleOrientation.eq_or_eq_neg` is false in a degree below the rank: two orientations of
the real plane over a point, in degree `Fin 1`. -/
theorem not_eq_or_eq_neg_of_degree_lt_rank :
    ¬(VectorBundleOrientation.trivial Unit (rayOfNeZero ℝ re₁ re₁_ne_zero) =
          VectorBundleOrientation.trivial Unit oIm ∨
        VectorBundleOrientation.trivial Unit (rayOfNeZero ℝ re₁ re₁_ne_zero) =
          -VectorBundleOrientation.trivial Unit oIm) := by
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
