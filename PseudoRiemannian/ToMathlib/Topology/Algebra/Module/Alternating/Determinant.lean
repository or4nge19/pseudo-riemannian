/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.Topology.Algebra.Module.Alternating.Basic
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Instances.Matrix
public import PseudoRiemannian.ToMathlib.LinearAlgebra.Orientation

/-!
# Top-degree continuous alternating maps, determinants, and densities

* `Module.Basis.continuous_det`, `Module.Basis.detCLM`: over any complete nontrivially normed
  field, a basis determinant of a finite-dimensional space is continuous, and is a continuous
  alternating map (`Module.Basis.detCLM_apply`).

On a finite-dimensional real normed space of dimension `n`:

* `ContinuousAlternatingMap.apply_comp_eq_det_smul`: a top-degree continuous alternating map with
  values in any real normed space scales by `det L` under `L` (Hahn–Banach reduces it to the
  scalar case, `AlternatingMap.apply_comp_eq_det_mul`).
* `Orientation.frameSign_comp`: a frame sign transforms by the sign of the determinant;
  `Orientation.frameSign_ite_comp`: transporting `o` by the sign of `det L` and the frame by an
  invertible `L` keeps it; `Orientation.ite_frameSign_eq_frameSign_comp`: `o` transported by the
  sign of `det L` signs a frame as `o` signs its image under `L`.
* `Orientation.frameSign_comp_smul`, `Orientation.exists_eq_frameSign_smul`: an oriented top form
  `b ↦ o.frameSign b • φ b` scales by `|det|`, and every `W`-valued function of frames that does
  is one (Bourbaki, *Variétés* 10.3–10.4, pointwise). A density is a pair `(φ, o)` up to
  `(-φ, -o)`; no density carrier is needed.
* `Orientation.convex_setOf_frameSign_eq`: the continuous top forms whose sign is the frame sign
  of `o` form a convex set (the gluing step of a volume form from a partition of unity).

Upstream target: `Mathlib/Topology/Algebra/Module/Alternating/Basic.lean` for the first two,
`Mathlib/LinearAlgebra/Orientation.lean` (topological section) for the rest.
-/

@[expose] public section

open Module

section Field

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V] {n : ℕ}

/-- A basis determinant is continuous, over any complete nontrivially normed field. -/
theorem Module.Basis.continuous_det (e : Basis (Fin n) 𝕜 V) :
    Continuous (e.det : (Fin n → V) → 𝕜) :=
  (Continuous.matrix_det (continuous_matrix fun i j ↦
    ((LinearMap.continuous_of_finiteDimensional (e.coord i)).comp (continuous_apply j)).congr
      fun v ↦ by rw [Function.comp_apply, e.toMatrix_apply, e.coord_apply])).congr
    fun v ↦ (e.det_apply v).symm

/-- A basis determinant as a continuous alternating map. -/
noncomputable def Module.Basis.detCLM (e : Basis (Fin n) 𝕜 V) : V [⋀^Fin n]→L[𝕜] 𝕜 :=
  { e.det with cont := e.continuous_det }

/-- `detCLM` evaluates as the basis determinant. -/
@[simp] theorem Module.Basis.detCLM_apply (e : Basis (Fin n) 𝕜 V) (v : Fin n → V) :
    e.detCLM v = e.det v :=
  rfl

end Field

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ}

/-- A top-degree continuous alternating map with values in any real normed space scales by
`det L` under `L`: Hahn–Banach separation reduces it to the scalar case. -/
theorem ContinuousAlternatingMap.apply_comp_eq_det_smul [Fact (finrank ℝ E = n)]
    (φ : E [⋀^Fin n]→L[ℝ] W) (L : E →L[ℝ] E) (b : Fin n → E) :
    φ (⇑L ∘ b) = L.det • φ b :=
  (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun g ↦ by
    simpa using AlternatingMap.apply_comp_eq_det_mul
      (g.compContinuousAlternatingMap φ).toAlternatingMap (L : E →ₗ[ℝ] E) b

/-- **An oriented top form is a density**: `b ↦ o.frameSign b • φ b` scales by `|det L|`. -/
theorem Orientation.frameSign_comp_smul [Fact (finrank ℝ E = n)] (o : Orientation ℝ E (Fin n))
    (φ : E [⋀^Fin n]→L[ℝ] W) (b : Fin n → E) (L : E →L[ℝ] E) :
    o.frameSign (⇑L ∘ b) • φ (⇑L ∘ b) = |L.det| • (o.frameSign b • φ b) := by
  have h := AlternatingMap.apply_comp_eq_det_mul (Module.Ray.someVector o) (L : E →ₗ[ℝ] E) b
  simp only [ContinuousLinearMap.coe_coe] at h
  rw [Orientation.frameSign, Orientation.frameSign, h, φ.apply_comp_eq_det_smul, smul_smul,
    smul_smul, sign_mul, SignType.coe_mul, ← sign_mul_self L.det]
  ring_nf

/-- **Every density is an oriented top form** (Bourbaki, *Variétés* 10.3–10.4, pointwise): a
`W`-valued function of frames scaling by `|det|` is `o.frameSign • φ` for a continuous alternating
`φ`, for any orientation `o`. With `frameSign_comp_smul`, densities are exactly the pairs
`(φ, o)` up to `(-φ, -o)`: no density carrier is needed. -/
theorem Orientation.exists_eq_frameSign_smul [Fact (finrank ℝ E = n)]
    (o : Orientation ℝ E (Fin n)) (ρ : (Fin n → E) → W)
    (hρ : ∀ (L : E →L[ℝ] E) b, ρ (⇑L ∘ b) = |L.det| • ρ b) :
    ∃ φ : E [⋀^Fin n]→L[ℝ] W, ∀ b, ρ b = o.frameSign b • φ b := by
  set e := Module.finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)
  refine ⟨o.frameSign e • e.detCLM.smulRight (ρ e), fun b ↦ ?_⟩
  set L : E →L[ℝ] E := LinearMap.toContinuousLinearMap (e.constr ℝ b)
  have hb : ⇑L ∘ e = b := funext fun i ↦ by simp [L]
  have ha : Module.Ray.someVector o (⇑L ∘ e) = L.det * Module.Ray.someVector o e :=
    AlternatingMap.apply_comp_eq_det_mul _ (L : E →ₗ[ℝ] E) e
  have hd : e.detCLM (⇑L ∘ e) = L.det :=
    (e.det_comp (L : E →ₗ[ℝ] E) e).trans (by rw [e.det_self, mul_one])
  have hs : (SignType.sign (Module.Ray.someVector o e) : ℝ) *
      (SignType.sign (Module.Ray.someVector o e) : ℝ) = 1 := by
    rcases (o.someVector_apply_basis_ne_zero e).lt_or_gt with h | h
    · rw [sign_neg h]; norm_num
    · rw [sign_pos h]; norm_num
  calc ρ b = ρ (⇑L ∘ e) := by rw [hb]
    _ = |L.det| • ρ e := hρ L e
    _ = o.frameSign (⇑L ∘ e) • (o.frameSign e • e.detCLM.smulRight (ρ e)) (⇑L ∘ e) := by
      rw [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smulRight_apply, hd,
        Orientation.frameSign, Orientation.frameSign, ha, sign_mul, SignType.coe_mul,
        smul_smul, smul_smul, ← sign_mul_self L.det]
      congr 1
      linear_combination (-((SignType.sign L.det : ℝ) * L.det)) * hs
    _ = _ := by rw [hb]

/-- A frame sign transforms by the sign of the determinant. -/
theorem Orientation.frameSign_comp [Fact (finrank ℝ E = n)] (o : Orientation ℝ E (Fin n))
    (L : E →L[ℝ] E) (b : Fin n → E) :
    o.frameSign (⇑L ∘ b) = (SignType.sign L.det : ℝ) * o.frameSign b := by
  have h := AlternatingMap.apply_comp_eq_det_mul (Module.Ray.someVector o) (L : E →ₗ[ℝ] E) b
  simp only [ContinuousLinearMap.coe_coe] at h
  rw [Orientation.frameSign, Orientation.frameSign, h, sign_mul, SignType.coe_mul]

/-- **Transport keeps the frame sign**: carrying `o` by the sign of `det L` and the frame by `L`,
for `L` invertible, leaves the frame sign unchanged; the transport of an orientation along a
chart transition. -/
theorem Orientation.frameSign_ite_comp [Fact (finrank ℝ E = n)] (o : Orientation ℝ E (Fin n))
    {L : E →L[ℝ] E} (hL : L.det ≠ 0) (b : Fin n → E) :
    (if 0 < L.det then o else -o).frameSign (⇑L ∘ b) = o.frameSign b := by
  rcases hL.lt_or_gt with h | h
  · rw [ite_eq_right (not_lt.2 h.le), Orientation.frameSign_neg, Orientation.frameSign_comp,
      sign_neg h]
    simp
  · rw [ite_eq_left h, Orientation.frameSign_comp, sign_pos h]
    simp

/-- **The orientation carried by an invertible map**: `o` transported by the sign of `det L`
signs a frame as `o` signs its image under `L`. -/
theorem Orientation.ite_frameSign_eq_frameSign_comp [Fact (finrank ℝ E = n)]
    (o : Orientation ℝ E (Fin n)) {L : E →L[ℝ] E} (hL : L.det ≠ 0) (b : Fin n → E) :
    (if 0 < L.det then o else -o).frameSign b = o.frameSign (⇑L ∘ b) := by
  rw [Orientation.frameSign_comp]
  rcases hL.lt_or_gt with h | h
  · rw [ite_eq_right (not_lt.2 h.le), Orientation.frameSign_neg, sign_neg h]
    simp
  · rw [ite_eq_left h, sign_pos h]
    simp

omit [FiniteDimensional ℝ E] in
/-- **The top forms orienting frames as `o` does form a convex set**: positive combinations of
continuous top forms whose sign is the frame sign of `o` on every frame keep that sign. This is
the convexity a partition of unity needs to glue local volume forms of one orientation. -/
theorem Orientation.convex_setOf_frameSign_eq (o : Orientation ℝ E (Fin n)) :
    Convex ℝ {a : E [⋀^Fin n]→L[ℝ] ℝ | ∀ v, o.frameSign v = SignType.sign (a v)} :=
  fun a ha b hb θ φ hθ hφ hθφ v ↦ ((Set.OrdConnected.convex
    (s := {x : ℝ | (SignType.sign x : ℝ) = o.frameSign v}) ⟨fun x hx y hy z ⟨hxz, hzy⟩ ↦ by
      simp only [Set.mem_ofPred_eq] at hx hy ⊢
      rcases lt_trichotomy x 0 with h₁ | rfl | h₁ <;>
        rcases lt_trichotomy y 0 with h₂ | rfl | h₂ <;>
        rcases lt_trichotomy z 0 with h₃ | rfl | h₃ <;> simp_all [sign_pos, sign_neg] <;>
        linarith⟩) (ha v).symm (hb v).symm hθ hφ hθφ).symm
