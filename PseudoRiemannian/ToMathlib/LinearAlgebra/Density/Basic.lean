/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.DifferentialForm.Defs
public import PseudoRiemannian.ToMathlib.LinearAlgebra.Orientation.FrameSign

/-!
# Densities on a real vector space

A `W`-valued density on a real vector space `V` is a function of frames `b : ι → V` that scales by
`|det L|` under every linear endomorphism `L` of `V` (`Module.Density`, defined with the
differential-form definitions; Bourbaki, *Variétés* 10.1.5 and 10.3.3). When `finrank ℝ V = card ι`
the densities form a line: a density is determined by its value on one basis, it vanishes on the
degenerate frames, and it is `ofOrientation o φ` for one top-degree map `φ`, for any orientation
`o`. This file develops that structure, the polar decomposition `ρ b = ρ.norm b • ρ.unit` of a
vector-valued density, the ratio of two real densities, the volume density of a bilinear form, and
pullbacks and products.

## Main definitions

* `Module.Density.evalEquiv`: evaluation at a basis, a linear equivalence onto `W`.
* `Module.Density.orientationEquiv`: top-degree alternating maps are densities, against any
  orientation (Bourbaki, *Variétés* 10.3.3).
* `Module.Density.domDomCongrₗ`: reindexing the frames, as a linear equivalence.

## Main statements

* `Module.Density.apply_eq_abs_det_smul`: `ρ b = |e.det b| • ρ e`, for every frame `b`.
* `Module.Density.map_eq_zero_of_not_linearIndependent`: densities vanish on degenerate frames.
* `Module.Density.ofTwisted_eq`: a twisted form gives the same density against every orientation.
* `Module.Density.unit_eq`, `Module.Density.unit_smul_norm`: the direction of a density does not
  depend on the frame, and `ρ b = ρ.norm b • ρ.unit`.
* `Module.Density.ratio_smul_self`: `σ = (σ / ρ) • ρ` for `ρ ≠ 0`.
* `Module.Density.ofBilin_apply`: the volume density of a bilinear form is
  `b ↦ √|det (g (b i) (b j))|` (O'Neill 7.19), and it vanishes exactly for a degenerate form
  (`Module.Density.ofBilin_eq_zero_iff`).
* `Module.Density.comap_apply`, `Module.Density.prod_apply_sumElim`: pullback and product.

The theorems on the line structure assume `finrank ℝ V = card ι`, and they are false without it:
on `V = ℝ` with frames indexed by `Fin 2`, `b ↦ (|b 0|, |b 1|) ∈ ℝ × ℝ` is a density whose
direction depends on the frame, which does not vanish on the degenerate frame `(1, 0)`, and whose
two coordinates are real densities neither of which is a multiple of the other.

## References

* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 10.1.5, 10.2.6,
  10.3.3, 10.4.2–10.4.4.
* S. Lang, *Differential and Riemannian Manifolds*, X §1, XI §4 and XIII §3.
* B. O'Neill, *Semi-Riemannian Geometry*, 7.18–7.19.
-/

@[expose] public section

open Module

noncomputable section

section FrameSign

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι] [DecidableEq ι]

/-- A frame sign is the sign of the determinant against a basis times the frame sign of that
basis. -/
theorem Orientation.frameSign_eq_sign_det_mul (o : Orientation ℝ E ι) (e : Basis ι ℝ E)
    (v : ι → E) : o.frameSign v = (SignType.sign (e.det v) : ℝ) * o.frameSign e := by
  have hv : Module.Ray.someVector o v = Module.Ray.someVector o e * e.det v :=
    congrArg (fun f : E [⋀^ι]→ₗ[ℝ] ℝ ↦ f v) (AlternatingMap.eq_smul_basis_det e _)
  rw [Orientation.frameSign, Orientation.frameSign, hv, sign_mul, SignType.coe_mul, mul_comm]

end FrameSign

namespace Module.Density

section Group

variable {V W ι : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

@[simp]
theorem toFun_eq_coe (ρ : Module.Density V W ι) : ρ.toFun = ⇑ρ :=
  rfl

@[simp]
theorem coe_mk (f : (ι → V) → W) (h) : ⇑(⟨f, h⟩ : Module.Density V W ι) = f :=
  rfl

@[ext]
theorem ext {ρ σ : Module.Density V W ι} (h : ∀ b, ρ b = σ b) : ρ = σ :=
  DFunLike.ext _ _ h

theorem coe_injective : Function.Injective (DFunLike.coe : Module.Density V W ι → (ι → V) → W) :=
  DFunLike.coe_injective

@[norm_cast]
theorem coe_inj {ρ σ : Module.Density V W ι} : ⇑ρ = ⇑σ ↔ ρ = σ :=
  DFunLike.coe_fn_eq

instance instInhabited : Inhabited (Module.Density V W ι) :=
  ⟨0⟩

@[simp, norm_cast]
theorem coe_zero : ⇑(0 : Module.Density V W ι) = 0 :=
  rfl

theorem zero_apply (b : ι → V) : (0 : Module.Density V W ι) b = 0 :=
  rfl

@[simp, norm_cast]
theorem coe_add (ρ σ : Module.Density V W ι) : ⇑(ρ + σ) = ⇑ρ + ⇑σ :=
  rfl

theorem add_apply (ρ σ : Module.Density V W ι) (b : ι → V) : (ρ + σ) b = ρ b + σ b :=
  rfl

@[simp, norm_cast]
theorem coe_neg (ρ : Module.Density V W ι) : ⇑(-ρ) = -⇑ρ :=
  rfl

theorem neg_apply (ρ : Module.Density V W ι) (b : ι → V) : (-ρ) b = -ρ b :=
  rfl

@[simp, norm_cast]
theorem coe_sub (ρ σ : Module.Density V W ι) : ⇑(ρ - σ) = ⇑ρ - ⇑σ :=
  rfl

theorem sub_apply (ρ σ : Module.Density V W ι) (b : ι → V) : (ρ - σ) b = ρ b - σ b :=
  rfl

@[simp, norm_cast]
theorem coe_smul {S : Type*} [SMul S W] [SMulCommClass S ℝ W] (c : S)
    (ρ : Module.Density V W ι) : ⇑(c • ρ) = c • ⇑ρ :=
  rfl

theorem smul_apply {S : Type*} [SMul S W] [SMulCommClass S ℝ W] (c : S)
    (ρ : Module.Density V W ι) (b : ι → V) : (c • ρ) b = c • ρ b :=
  rfl

@[simp]
theorem domDomCongr_apply {ι' : Type*} (σ : ι ≃ ι') (ρ : Module.Density V W ι) (b : ι' → V) :
    ρ.domDomCongr σ b = ρ (b ∘ ⇑σ) :=
  rfl

@[simp]
theorem domDomCongr_refl (ρ : Module.Density V W ι) : ρ.domDomCongr (Equiv.refl ι) = ρ :=
  rfl

theorem domDomCongr_trans {ι' ι'' : Type*} (σ : ι ≃ ι') (σ' : ι' ≃ ι'')
    (ρ : Module.Density V W ι) : ρ.domDomCongr (σ.trans σ') = (ρ.domDomCongr σ).domDomCongr σ' :=
  rfl

variable (V W) in
/-- Precomposition of frames with an equivalence of index types, as a linear equivalence. -/
def domDomCongrₗ {ι' : Type*} (σ : ι ≃ ι') : Module.Density V W ι ≃ₗ[ℝ] Module.Density V W ι' where
  toFun := domDomCongr σ
  invFun := domDomCongr σ.symm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv ρ := ext fun b ↦ congrArg ρ (funext fun i ↦ congrArg b (σ.symm_apply_apply i))
  right_inv ρ := ext fun b ↦ congrArg ρ (funext fun i ↦ congrArg b (σ.apply_symm_apply i))

@[simp]
theorem domDomCongrₗ_apply {ι' : Type*} (σ : ι ≃ ι') (ρ : Module.Density V W ι) :
    domDomCongrₗ V W σ ρ = ρ.domDomCongr σ :=
  rfl

@[simp]
theorem domDomCongrₗ_symm {ι' : Type*} (σ : ι ≃ ι') :
    (domDomCongrₗ V W σ).symm = domDomCongrₗ V W σ.symm :=
  rfl

theorem exists_apply_ne_zero {ρ : Module.Density V W ι} (hρ : ρ ≠ 0) : ∃ b, ρ b ≠ 0 := by
  by_contra! h
  exact hρ (ext h)

/-- A density is unchanged by the linear automorphisms of determinant `± 1`. -/
theorem map_comp_of_abs_det_eq_one (ρ : Module.Density V W ι) {L : V →ₗ[ℝ] V}
    (hL : |LinearMap.det L| = 1) (b : ι → V) : ρ (⇑L ∘ b) = ρ b := by
  rw [ρ.map_comp, hL, one_smul]

end Group

section Line

variable {V W ι : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  [Fintype ι] [DecidableEq ι]

@[simp]
theorem ofBasis_apply (e : Basis ι ℝ V) (w : W) (b : ι → V) : ofBasis e w b = |e.det b| • w :=
  rfl

theorem ofBasis_apply_self (e : Basis ι ℝ V) (w : W) : ofBasis e w e = w := by
  rw [ofBasis_apply, e.det_self, abs_one, one_smul]

/-- **Densities form a line**: the value of a density on any frame is its value on a basis times
the absolute determinant of the frame against that basis (Bourbaki, *Variétés* 10.3.1). -/
theorem apply_eq_abs_det_smul (ρ : Module.Density V W ι) (e : Basis ι ℝ V) (b : ι → V) :
    ρ b = |e.det b| • ρ e := by
  have hb : ⇑(e.constr ℝ b) ∘ ⇑e = b := funext (e.constr_basis ℝ b)
  calc ρ b = ρ (⇑(e.constr ℝ b) ∘ ⇑e) := by rw [hb]
    _ = |e.det (⇑(e.constr ℝ b) ∘ ⇑e)| • ρ e := by rw [ρ.map_comp, e.det_comp, e.det_self, mul_one]
    _ = |e.det b| • ρ e := by rw [hb]

theorem eq_ofBasis (ρ : Module.Density V W ι) (e : Basis ι ℝ V) : ρ = ofBasis e (ρ e) :=
  ext (ρ.apply_eq_abs_det_smul e)

/-- A density is determined by its value on one basis. -/
theorem ext_basis (e : Basis ι ℝ V) {ρ σ : Module.Density V W ι} (h : ρ e = σ e) : ρ = σ := by
  rw [ρ.eq_ofBasis e, σ.eq_ofBasis e, h]

theorem ext_basis_iff (e : Basis ι ℝ V) {ρ σ : Module.Density V W ι} : ρ = σ ↔ ρ e = σ e :=
  ⟨fun h ↦ h ▸ rfl, ext_basis e⟩

theorem eq_zero_iff_apply_basis_eq_zero (e : Basis ι ℝ V) {ρ : Module.Density V W ι} :
    ρ = 0 ↔ ρ e = 0 :=
  ext_basis_iff e

/-- Evaluation at a basis is a linear equivalence from densities onto `W`: the densities form a
line, the fibre at a point of Bourbaki's bundle of twisted scalars (*Variétés* 10.3.1). -/
def evalEquiv (e : Basis ι ℝ V) : Module.Density V W ι ≃ₗ[ℝ] W where
  toFun ρ := ρ e
  invFun := ofBasis e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv ρ := (ρ.eq_ofBasis e).symm
  right_inv := ofBasis_apply_self e

@[simp]
theorem evalEquiv_apply (e : Basis ι ℝ V) (ρ : Module.Density V W ι) : evalEquiv e ρ = ρ e :=
  rfl

@[simp]
theorem evalEquiv_symm_apply (e : Basis ι ℝ V) (w : W) :
    (evalEquiv (W := W) e).symm w = ofBasis e w :=
  rfl

@[simp]
theorem ofBasis_zero (e : Basis ι ℝ V) : ofBasis e (0 : W) = 0 :=
  (evalEquiv e).symm.map_zero

@[simp]
theorem ofBasis_add (e : Basis ι ℝ V) (w w' : W) :
    ofBasis e (w + w') = ofBasis e w + ofBasis e w' :=
  (evalEquiv e).symm.map_add w w'

@[simp]
theorem ofBasis_smul (e : Basis ι ℝ V) (c : ℝ) (w : W) : ofBasis e (c • w) = c • ofBasis e w :=
  (evalEquiv e).symm.map_smul c w

@[simp]
theorem ofBasis_neg (e : Basis ι ℝ V) (w : W) : ofBasis e (-w) = -ofBasis e w :=
  (evalEquiv e).symm.map_neg w

@[simp]
theorem ofBasis_sub (e : Basis ι ℝ V) (w w' : W) :
    ofBasis e (w - w') = ofBasis e w - ofBasis e w' :=
  (evalEquiv e).symm.map_sub w w'

@[simp]
theorem ofBasis_inj (e : Basis ι ℝ V) {w w' : W} : ofBasis e w = ofBasis e w' ↔ w = w' :=
  (evalEquiv e).symm.injective.eq_iff

/-- Changing the basis of `ofBasis` multiplies the value by the absolute determinant. -/
theorem ofBasis_eq_ofBasis (e e' : Basis ι ℝ V) (w : W) :
    ofBasis e' w = ofBasis e (|e'.det e| • w) :=
  ext_basis e (by rw [ofBasis_apply, ofBasis_apply_self])

end Line

section FiniteDimensional

variable {V W ι : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  [Fintype ι] [FiniteDimensional ℝ V]

/-- **Densities vanish on degenerate frames**, in the dimension of the frames. -/
theorem map_eq_zero_of_not_linearIndependent (h : finrank ℝ V = Fintype.card ι)
    (ρ : Module.Density V W ι) {b : ι → V} (hb : ¬LinearIndependent ℝ b) : ρ b = 0 := by
  classical
  rw [ρ.apply_eq_abs_det_smul ((finBasisOfFinrankEq ℝ V h).reindex (Fintype.equivFin ι).symm) b,
    AlternatingMap.map_linearDependent _ b hb, abs_zero, zero_smul]

/-- A nonzero density vanishes exactly on the degenerate frames. -/
theorem apply_eq_zero_iff (h : finrank ℝ V = Fintype.card ι) {ρ : Module.Density V W ι}
    (hρ : ρ ≠ 0) {b : ι → V} : ρ b = 0 ↔ ¬LinearIndependent ℝ b := by
  classical
  set e := (finBasisOfFinrankEq ℝ V h).reindex (Fintype.equivFin ι).symm
  refine ⟨fun h0 hb ↦ hρ ?_, ρ.map_eq_zero_of_not_linearIndependent h⟩
  rw [ρ.apply_eq_abs_det_smul e, smul_eq_zero, abs_eq_zero] at h0
  refine (eq_zero_iff_apply_basis_eq_zero e).2 (h0.resolve_left fun hd ↦ ?_)
  exact (e.is_basis_iff_det.1 ⟨hb, hb.span_eq_top_of_card_eq_finrank' h.symm⟩).ne_zero hd

@[simp]
theorem ofOrientation_apply (h : finrank ℝ V = Fintype.card ι) (o : Orientation ℝ V ι)
    (φ : V [⋀^ι]→ₗ[ℝ] W) (b : ι → V) : ofOrientation h o φ b = o.frameSign b • φ b :=
  rfl

theorem ofOrientation_neg_left (h : finrank ℝ V = Fintype.card ι) (o : Orientation ℝ V ι)
    (φ : V [⋀^ι]→ₗ[ℝ] W) : ofOrientation h (-o) φ = -ofOrientation h o φ :=
  ext fun b ↦ by rw [neg_apply, ofOrientation_apply, ofOrientation_apply,
    Orientation.frameSign_neg, neg_smul]

theorem ofOrientation_neg_right (h : finrank ℝ V = Fintype.card ι) (o : Orientation ℝ V ι)
    (φ : V [⋀^ι]→ₗ[ℝ] W) : ofOrientation h o (-φ) = -ofOrientation h o φ :=
  ext fun b ↦ by rw [neg_apply, ofOrientation_apply, ofOrientation_apply,
    _root_.neg_apply, smul_neg]

@[simp]
theorem ofOrientation_zero (h : finrank ℝ V = Fintype.card ι) (o : Orientation ℝ V ι) :
    ofOrientation h o (0 : V [⋀^ι]→ₗ[ℝ] W) = 0 :=
  ext fun b ↦ by rw [ofOrientation_apply, _root_.zero_apply, smul_zero, zero_apply]

theorem ofOrientation_add (h : finrank ℝ V = Fintype.card ι) (o : Orientation ℝ V ι)
    (φ ψ : V [⋀^ι]→ₗ[ℝ] W) :
    ofOrientation h o (φ + ψ) = ofOrientation h o φ + ofOrientation h o ψ :=
  ext fun b ↦ by rw [ofOrientation_apply, _root_.add_apply, smul_add, add_apply,
    ofOrientation_apply, ofOrientation_apply]

theorem ofOrientation_smul (h : finrank ℝ V = Fintype.card ι) (o : Orientation ℝ V ι) (c : ℝ)
    (φ : V [⋀^ι]→ₗ[ℝ] W) : ofOrientation h o (c • φ) = c • ofOrientation h o φ :=
  ext fun b ↦ by rw [ofOrientation_apply, _root_.smul_apply, smul_apply,
    ofOrientation_apply, smul_comm]

/-- Bourbaki's identification of twisted forms (*Variétés* 10.3.3): `(o, φ)` and `(-o, -φ)` give
the same density. -/
@[simp]
theorem ofOrientation_neg_neg (h : finrank ℝ V = Fintype.card ι) (o : Orientation ℝ V ι)
    (φ : V [⋀^ι]→ₗ[ℝ] W) : ofOrientation h (-o) (-φ) = ofOrientation h o φ := by
  rw [ofOrientation_neg_left, ofOrientation_neg_right, neg_neg]

variable [DecidableEq ι]

/-- **Top forms are densities** (Bourbaki, *Variétés* 10.3.3): against a fixed orientation,
`φ ↦ ofOrientation o φ` is a linear equivalence from top-degree alternating maps onto densities.
Its inverse reads a density on a reference basis. -/
def orientationEquiv (h : finrank ℝ V = Fintype.card ι) (o : Orientation ℝ V ι) :
    (V [⋀^ι]→ₗ[ℝ] W) ≃ₗ[ℝ] Module.Density V W ι where
  toFun := ofOrientation h o
  invFun ρ := ((finBasisOfFinrankEq ℝ V h).reindex (Fintype.equivFin ι).symm).det.smulRight
    (o.frameSign ((finBasisOfFinrankEq ℝ V h).reindex (Fintype.equivFin ι).symm) •
      ρ ((finBasisOfFinrankEq ℝ V h).reindex (Fintype.equivFin ι).symm))
  map_add' φ ψ := ext fun b ↦ smul_add _ _ _
  map_smul' c φ := ext fun b ↦ smul_comm _ _ _
  left_inv φ := by
    set e := (finBasisOfFinrankEq ℝ V h).reindex (Fintype.equivFin ι).symm
    dsimp only
    rw [ofOrientation_apply, smul_smul, o.frameSign_mul_frameSign_basis e, one_smul,
      ← φ.eq_smulRight_basis_det e]
  right_inv ρ := by
    set e := (finBasisOfFinrankEq ℝ V h).reindex (Fintype.equivFin ι).symm
    refine ext fun b ↦ ?_
    rw [ofOrientation_apply, AlternatingMap.smulRight_apply, smul_smul, smul_smul,
      o.frameSign_eq_sign_det_mul e b, ρ.apply_eq_abs_det_smul e b]
    congr 1
    linear_combination (SignType.sign (e.det b) * e.det b : ℝ) *
      o.frameSign_mul_frameSign_basis e + sign_mul_self (e.det b)

@[simp]
theorem orientationEquiv_apply (h : finrank ℝ V = Fintype.card ι) (o : Orientation ℝ V ι)
    (φ : V [⋀^ι]→ₗ[ℝ] W) : orientationEquiv h o φ = ofOrientation h o φ :=
  rfl

/-- Every density is `ofOrientation o φ`, for any orientation `o`. -/
theorem exists_ofOrientation_eq (h : finrank ℝ V = Fintype.card ι) (o : Orientation ℝ V ι)
    (ρ : Module.Density V W ι) : ∃ φ : V [⋀^ι]→ₗ[ℝ] W, ofOrientation h o φ = ρ :=
  ⟨(orientationEquiv h o).symm ρ, (orientationEquiv h o).apply_symm_apply ρ⟩

theorem ofOrientation_injective (h : finrank ℝ V = Fintype.card ι) (o : Orientation ℝ V ι) :
    Function.Injective (ofOrientation (W := W) h o) :=
  (orientationEquiv h o).injective

/-- **A twisted form is a density** (Bourbaki, *Variétés* 10.3.3): for `η` odd in the orientation,
`ofTwisted η` is `ofOrientation o (η o)` for every orientation `o`. Oddness is forced: a constant
`η ≠ 0` gives opposite densities against opposite orientations. -/
theorem ofTwisted_eq (h : finrank ℝ V = Fintype.card ι) (η : Orientation ℝ V ι → V [⋀^ι]→ₗ[ℝ] W)
    (hη : ∀ o, η (-o) = -η o) (o : Orientation ℝ V ι) :
    ofTwisted h η = ofOrientation h o (η o) := by
  rcases o.eq_or_eq_neg ((finBasisOfFinrankEq ℝ V h).reindex (Fintype.equivFin ι).symm).orientation
    h.symm with ho | ho
  · rw [ho, ofTwisted]
  · rw [ho, hη, ofOrientation_neg_neg, ofTwisted]

theorem ofTwisted_apply (h : finrank ℝ V = Fintype.card ι)
    (η : Orientation ℝ V ι → V [⋀^ι]→ₗ[ℝ] W) (hη : ∀ o, η (-o) = -η o) (o : Orientation ℝ V ι)
    (b : ι → V) : ofTwisted h η b = o.frameSign b • η o b := by
  rw [ofTwisted_eq h η hη o, ofOrientation_apply]

end FiniteDimensional

section Normed

variable {V W ι : Type*} [AddCommGroup V] [Module ℝ V]

@[simp]
theorem norm_apply [SeminormedAddCommGroup W] [NormedSpace ℝ W] (ρ : Module.Density V W ι)
    (b : ι → V) : ρ.norm b = ‖ρ b‖ :=
  rfl

@[simp]
theorem norm_zero [SeminormedAddCommGroup W] [NormedSpace ℝ W] :
    (0 : Module.Density V W ι).norm = 0 :=
  ext fun _ ↦ by rw [norm_apply, zero_apply, _root_.norm_zero, zero_apply]

@[simp]
theorem norm_neg [SeminormedAddCommGroup W] [NormedSpace ℝ W] (ρ : Module.Density V W ι) :
    (-ρ).norm = ρ.norm :=
  ext fun _ ↦ by rw [norm_apply, neg_apply, _root_.norm_neg, norm_apply]

theorem norm_smul [SeminormedAddCommGroup W] [NormedSpace ℝ W] (c : ℝ)
    (ρ : Module.Density V W ι) : (c • ρ).norm = |c| • ρ.norm :=
  ext fun _ ↦ by rw [norm_apply, smul_apply, _root_.norm_smul, Real.norm_eq_abs, smul_apply,
    norm_apply, smul_eq_mul]

@[simp]
theorem norm_norm [SeminormedAddCommGroup W] [NormedSpace ℝ W] (ρ : Module.Density V W ι) :
    ρ.norm.norm = ρ.norm :=
  ext fun _ ↦ by rw [norm_apply, norm_apply, Real.norm_eq_abs, abs_norm]

@[simp]
theorem norm_ofBasis [SeminormedAddCommGroup W] [NormedSpace ℝ W] [Fintype ι] [DecidableEq ι]
    (e : Basis ι ℝ V) (w : W) : (ofBasis e w).norm = ofBasis e ‖w‖ :=
  ext fun _ ↦ by rw [norm_apply, ofBasis_apply, ofBasis_apply, _root_.norm_smul, Real.norm_eq_abs,
    abs_abs, smul_eq_mul]

variable [NormedAddCommGroup W] [NormedSpace ℝ W]

@[simp]
theorem unit_zero : (0 : Module.Density V W ι).unit = 0 :=
  dite_eq_right fun ⟨_, hb⟩ ↦ hb rfl

/-- The direction of a nonzero density is a unit vector. -/
theorem norm_unit {ρ : Module.Density V W ι} (hρ : ρ ≠ 0) : ‖ρ.unit‖ = 1 := by
  rw [unit, dite_eq_left (exists_apply_ne_zero hρ)]
  exact norm_smul_inv_norm (exists_apply_ne_zero hρ).choose_spec

@[simp]
theorem unit_eq_zero_iff {ρ : Module.Density V W ι} : ρ.unit = 0 ↔ ρ = 0 :=
  ⟨fun h ↦ by_contra fun hρ ↦ one_ne_zero (by rw [← norm_unit hρ, h, _root_.norm_zero]),
    fun h ↦ h ▸ unit_zero⟩

variable [Fintype ι] [FiniteDimensional ℝ V]

/-- On two frames where it does not vanish, a density has the same direction. -/
theorem inv_norm_smul_apply_eq (h : finrank ℝ V = Fintype.card ι) (ρ : Module.Density V W ι)
    {b b' : ι → V} (hb : ρ b ≠ 0) (hb' : ρ b' ≠ 0) : ‖ρ b‖⁻¹ • ρ b = ‖ρ b'‖⁻¹ • ρ b' := by
  classical
  set e := (finBasisOfFinrankEq ℝ V h).reindex (Fintype.equivFin ι).symm
  have key : ∀ c, ρ c ≠ 0 → ‖ρ c‖⁻¹ • ρ c = ‖ρ e‖⁻¹ • ρ e := fun c hc ↦ by
    have hd : |e.det c| ≠ 0 := fun hd ↦ hc (by rw [ρ.apply_eq_abs_det_smul e, hd, zero_smul])
    rw [ρ.apply_eq_abs_det_smul e c, _root_.norm_smul, Real.norm_eq_abs, abs_abs, smul_smul,
      mul_inv, mul_right_comm, inv_mul_cancel₀ hd, one_mul]
  rw [key b hb, key b' hb']

/-- **The direction does not depend on the frame**: it is `ρ b / ‖ρ b‖` on any frame where `ρ`
does not vanish. -/
theorem unit_eq (h : finrank ℝ V = Fintype.card ι) (ρ : Module.Density V W ι) {b : ι → V}
    (hb : ρ b ≠ 0) : ρ.unit = ‖ρ b‖⁻¹ • ρ b := by
  have hex : ∃ b, ρ b ≠ 0 := ⟨b, hb⟩
  rw [unit, dite_eq_left hex]
  exact inv_norm_smul_apply_eq h ρ hex.choose_spec hb

/-- **Polar decomposition** (Bourbaki, *Variétés* 10.4.3, pointwise): a vector-valued density is
its pointwise norm `ρ.norm` times its direction `ρ.unit`. -/
theorem unit_smul_norm (h : finrank ℝ V = Fintype.card ι) (ρ : Module.Density V W ι)
    (b : ι → V) : ρ.norm b • ρ.unit = ρ b := by
  by_cases hb : ρ b = 0
  · rw [norm_apply, hb, _root_.norm_zero, zero_smul]
  · rw [unit_eq h ρ hb, norm_apply, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hb), one_smul]

theorem unit_smul_of_pos (h : finrank ℝ V = Fintype.card ι) (ρ : Module.Density V W ι) {c : ℝ}
    (hc : 0 < c) : (c • ρ).unit = ρ.unit := by
  by_cases hρ : ρ = 0
  · rw [hρ, smul_zero]
  obtain ⟨b, hb⟩ := exists_apply_ne_zero hρ
  have hcb : (c • ρ) b ≠ 0 := by rw [smul_apply]; exact smul_ne_zero hc.ne' hb
  rw [unit_eq h _ hcb, unit_eq h ρ hb, smul_apply, _root_.norm_smul, Real.norm_eq_abs,
    abs_of_pos hc, smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ hc.ne', one_mul]

@[simp]
theorem unit_neg (h : finrank ℝ V = Fintype.card ι) (ρ : Module.Density V W ι) :
    (-ρ).unit = -ρ.unit := by
  by_cases hρ : ρ = 0
  · rw [hρ, neg_zero, unit_zero, neg_zero]
  obtain ⟨b, hb⟩ := exists_apply_ne_zero hρ
  rw [unit_eq h _ (by rwa [neg_apply, neg_ne_zero]), unit_eq h ρ hb, neg_apply, _root_.norm_neg,
    smul_neg]

end Normed

section Ratio

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι] [FiniteDimensional ℝ V]

/-- **The ratio does not depend on the frame**: it is `σ b / ρ b` on any frame where `ρ` does
not vanish. -/
theorem ratio_eq (h : finrank ℝ V = Fintype.card ι) (σ ρ : Module.Density V ℝ ι) {b : ι → V}
    (hb : ρ b ≠ 0) : σ.ratio ρ = σ b / ρ b := by
  classical
  set e := (finBasisOfFinrankEq ℝ V h).reindex (Fintype.equivFin ι).symm
  have key : ∀ c, ρ c ≠ 0 → σ c / ρ c = σ e / ρ e := fun c hc ↦ by
    have hd : |e.det c| ≠ 0 := fun hd ↦ hc (by rw [ρ.apply_eq_abs_det_smul e, hd, zero_smul])
    rw [σ.apply_eq_abs_det_smul e c, ρ.apply_eq_abs_det_smul e c, smul_eq_mul, smul_eq_mul,
      mul_div_mul_left _ _ hd]
  have hex : ∃ b, ρ b ≠ 0 := ⟨b, hb⟩
  rw [ratio, dite_eq_left hex, key _ hex.choose_spec, key b hb]

/-- **Every real density is a multiple of a nonzero one**: `σ = (σ / ρ) • ρ`. This is the ratio
that defines a divergence (Lang, XIII §3); beats Lang by asking neither positivity of `ρ` nor an
orientation. -/
theorem ratio_smul_self (h : finrank ℝ V = Fintype.card ι) (σ ρ : Module.Density V ℝ ι)
    (hρ : ρ ≠ 0) : σ.ratio ρ • ρ = σ := by
  obtain ⟨b, hb⟩ := exists_apply_ne_zero hρ
  refine ext fun c ↦ ?_
  rw [smul_apply, ratio_eq h σ ρ hb, smul_eq_mul]
  by_cases hc : ρ c = 0
  · rw [hc, mul_zero, ((apply_eq_zero_iff h hρ).1 hc |> σ.map_eq_zero_of_not_linearIndependent h)]
  · rw [← ratio_eq h σ ρ hb, ratio_eq h σ ρ hc, div_mul_cancel₀ _ hc]

omit [Fintype ι] [FiniteDimensional ℝ V] in
@[simp]
theorem ratio_zero_right (σ : Module.Density V ℝ ι) : σ.ratio 0 = 0 :=
  dite_eq_right fun ⟨_, hb⟩ ↦ hb rfl

omit [Fintype ι] [FiniteDimensional ℝ V] in
@[simp]
theorem ratio_zero_left (ρ : Module.Density V ℝ ι) : (0 : Module.Density V ℝ ι).ratio ρ = 0 := by
  unfold ratio
  split_ifs <;> simp

theorem ratio_self (h : finrank ℝ V = Fintype.card ι) {ρ : Module.Density V ℝ ι} (hρ : ρ ≠ 0) :
    ρ.ratio ρ = 1 := by
  obtain ⟨b, hb⟩ := exists_apply_ne_zero hρ
  rw [ratio_eq h ρ ρ hb, div_self hb]

theorem ratio_add_left (h : finrank ℝ V = Fintype.card ι) (σ τ ρ : Module.Density V ℝ ι) :
    (σ + τ).ratio ρ = σ.ratio ρ + τ.ratio ρ := by
  by_cases hρ : ρ = 0
  · rw [hρ, ratio_zero_right, ratio_zero_right, ratio_zero_right, add_zero]
  obtain ⟨b, hb⟩ := exists_apply_ne_zero hρ
  rw [ratio_eq h _ ρ hb, ratio_eq h σ ρ hb, ratio_eq h τ ρ hb, add_apply, add_div]

theorem ratio_smul_left (h : finrank ℝ V = Fintype.card ι) (c : ℝ) (σ ρ : Module.Density V ℝ ι) :
    (c • σ).ratio ρ = c * σ.ratio ρ := by
  by_cases hρ : ρ = 0
  · rw [hρ, ratio_zero_right, ratio_zero_right, mul_zero]
  obtain ⟨b, hb⟩ := exists_apply_ne_zero hρ
  rw [ratio_eq h _ ρ hb, ratio_eq h σ ρ hb, smul_apply, smul_eq_mul, mul_div_assoc]

omit [Fintype ι] [FiniteDimensional ℝ V] in
/-- The ratio is read on a frame chosen from `ρ` alone, so it is odd in `σ` in every degree. -/
theorem ratio_neg_left (σ ρ : Module.Density V ℝ ι) : (-σ).ratio ρ = -σ.ratio ρ := by
  unfold ratio
  split_ifs <;> simp [neg_div]

omit [Fintype ι] [FiniteDimensional ℝ V] in
/-- The ratio is read on a frame chosen from `ρ` alone, so it is subtractive in `σ` in every
degree. -/
theorem ratio_sub_left (σ τ ρ : Module.Density V ℝ ι) :
    (σ - τ).ratio ρ = σ.ratio ρ - τ.ratio ρ := by
  unfold ratio
  split_ifs <;> simp [sub_div]

end Ratio

section Bilin

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι] [DecidableEq ι]
  [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- The Gram determinant of a frame is the squared determinant of the frame against a basis times
the Gram determinant of the basis. -/
theorem det_gram_eq (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (e : Basis ι ℝ V) (b : ι → V) :
    (Matrix.of fun i j ↦ g (b i) (b j)).det =
      e.det b * (Matrix.of fun i j ↦ g (e i) (e j)).det * e.det b := by
  have hb : ⇑(e.constr ℝ b) ∘ ⇑e = b := funext (e.constr_basis ℝ b)
  have hd : LinearMap.det (e.constr ℝ b) = e.det b := by
    rw [← mul_one (LinearMap.det _), ← e.det_self, ← e.det_comp, hb]
  have hG : (Matrix.of fun i j ↦ g (b i) (b j)) =
      LinearMap.toMatrix₂ e e (g.compl₁₂ (e.constr ℝ b) (e.constr ℝ b)) := by
    ext i j
    rw [LinearMap.toMatrix₂_apply, LinearMap.compl₁₂_apply, e.constr_basis, e.constr_basis,
      Matrix.of_apply]
  have hG₀ : (Matrix.of fun i j ↦ g (e i) (e j)) = LinearMap.toMatrix₂ e e g := by
    ext i j
    rw [LinearMap.toMatrix₂_apply, Matrix.of_apply]
  rw [hG, hG₀, LinearMap.toMatrix₂_compl₁₂ e e, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, LinearMap.det_toMatrix, hd]

/-- **The Gram law** (O'Neill 7.19; Lang X §1): the volume density of a bilinear form, of any
signature, is `b ↦ √|det (g (b i) (b j))|`. It holds for every bilinear form; degenerate ones give
`0` (`Module.Density.ofBilin_eq_zero_iff`). -/
theorem ofBilin_apply (h : finrank ℝ V = Fintype.card ι) (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b : ι → V) :
    ofBilin h g b = √|(Matrix.of fun i j ↦ g (b i) (b j)).det| := by
  rw [ofBilin, ofBasis_apply, det_gram_eq g ((finBasisOfFinrankEq ℝ V h).reindex
    (Fintype.equivFin ι).symm) b, mul_right_comm, abs_mul, abs_mul, Real.sqrt_mul
    (mul_nonneg (abs_nonneg _) (abs_nonneg _)), Real.sqrt_mul_self (abs_nonneg _), smul_eq_mul]

/-- The volume density is `1` on the frames orthonormal for `g`, of any signature (O'Neill 7.19:
a volume element is `± 1` on orthonormal frames). -/
theorem ofBilin_apply_eq_one (h : finrank ℝ V = Fintype.card ι) (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    {b : ι → V} (hb : ∀ i j, i ≠ j → g (b i) (b j) = 0) (hb' : ∀ i, |g (b i) (b i)| = 1) :
    ofBilin h g b = 1 := by
  have hd : (Matrix.of fun i j ↦ g (b i) (b j)) = Matrix.diagonal fun i ↦ g (b i) (b i) := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · rw [Matrix.of_apply, Matrix.diagonal_apply_eq]
    · rw [Matrix.of_apply, Matrix.diagonal_apply_ne _ hij, hb i j hij]
  rw [ofBilin_apply, hd, Matrix.det_diagonal, Finset.abs_prod, Finset.prod_eq_one fun i _ ↦ hb' i,
    Real.sqrt_one]

/-- The volume density of a bilinear form vanishes exactly when the form is degenerate. -/
theorem ofBilin_eq_zero_iff (h : finrank ℝ V = Fintype.card ι) (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    ofBilin h g = 0 ↔ ¬g.Nondegenerate := by
  set e := (finBasisOfFinrankEq ℝ V h).reindex (Fintype.equivFin ι).symm
  have hG : (Matrix.of fun i j ↦ g (e i) (e j)) = LinearMap.BilinForm.toMatrix e g := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, Matrix.of_apply]
  rw [eq_zero_iff_apply_basis_eq_zero e, ofBilin_apply, Real.sqrt_eq_zero (abs_nonneg _),
    abs_eq_zero, hG]
  exact ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (B := g) e).not.trans not_not).symm

theorem ofBilin_ne_zero_iff (h : finrank ℝ V = Fintype.card ι) (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    ofBilin h g ≠ 0 ↔ g.Nondegenerate :=
  (ofBilin_eq_zero_iff h g).not_left

end Bilin

section Comap

variable {V V' W ι : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']
  [AddCommGroup W] [Module ℝ W] [Fintype ι] [DecidableEq ι] [FiniteDimensional ℝ V]
  [FiniteDimensional ℝ V']

/-- **Pullback** along a linear map: `comap f ρ` is `b ↦ ρ (f ∘ b)`, a non-injective `f` giving
`0`. It is the fibrewise linear algebra of Bourbaki's pullback of twisted forms along a morphism
equipped with an orientation (*Variétés* 10.4.2). -/
theorem comap_apply (h : finrank ℝ V = Fintype.card ι) (h' : finrank ℝ V' = Fintype.card ι)
    (f : V' →ₗ[ℝ] V) (ρ : Module.Density V W ι) (b : ι → V') :
    comap h' f ρ b = ρ (⇑f ∘ b) := by
  set e := (finBasisOfFinrankEq ℝ V h).reindex (Fintype.equivFin ι).symm
  set e' := (finBasisOfFinrankEq ℝ V' h').reindex (Fintype.equivFin ι).symm
  set T := e'.equiv e (Equiv.refl ι)
  have hmap : e'.map T = e := Basis.eq_of_apply_eq fun i ↦ by
    rw [Basis.map_apply, Basis.equiv_apply, Equiv.refl_apply]
  have hT : ∀ c : ι → V', e.det (⇑T ∘ c) = e'.det c := fun c ↦ by
    rw [← hmap, Basis.det_map]
    exact congrArg e'.det (funext fun i ↦ T.symm_apply_apply (c i))
  have key : ∀ c : ι → V', ρ (⇑f ∘ c) =
      |LinearMap.det (f ∘ₗ (T.symm : V →ₗ[ℝ] V'))| • |e'.det c| • ρ e := fun c ↦ by
    have hc : ⇑f ∘ c = ⇑(f ∘ₗ (T.symm : V →ₗ[ℝ] V')) ∘ (⇑T ∘ c) :=
      funext fun i ↦ by simp
    rw [hc, ρ.map_comp, ρ.apply_eq_abs_det_smul e, hT]
  rw [comap, ofBasis_apply, key, key, e'.det_self, abs_one, one_smul, smul_comm]

omit [FiniteDimensional ℝ V] in
@[simp]
theorem comap_zero (h' : finrank ℝ V' = Fintype.card ι) (f : V' →ₗ[ℝ] V) :
    comap h' f (0 : Module.Density V W ι) = 0 := by
  rw [comap, zero_apply, ofBasis_zero]

omit [FiniteDimensional ℝ V] in
theorem comap_add (h' : finrank ℝ V' = Fintype.card ι) (f : V' →ₗ[ℝ] V)
    (ρ σ : Module.Density V W ι) : comap h' f (ρ + σ) = comap h' f ρ + comap h' f σ := by
  rw [comap, comap, comap, add_apply, ofBasis_add]

omit [FiniteDimensional ℝ V] in
theorem comap_smul (h' : finrank ℝ V' = Fintype.card ι) (f : V' →ₗ[ℝ] V) (c : ℝ)
    (ρ : Module.Density V W ι) : comap h' f (c • ρ) = c • comap h' f ρ := by
  rw [comap, comap, smul_apply, ofBasis_smul]

@[simp]
theorem comap_id (h : finrank ℝ V = Fintype.card ι) (ρ : Module.Density V W ι) :
    comap h LinearMap.id ρ = ρ :=
  ext fun b ↦ comap_apply h h _ ρ b

theorem comap_comp {V'' : Type*} [AddCommGroup V''] [Module ℝ V''] [FiniteDimensional ℝ V'']
    (h : finrank ℝ V = Fintype.card ι) (h' : finrank ℝ V' = Fintype.card ι)
    (h'' : finrank ℝ V'' = Fintype.card ι) (f : V' →ₗ[ℝ] V) (f' : V'' →ₗ[ℝ] V')
    (ρ : Module.Density V W ι) : comap h'' (f ∘ₗ f') ρ = comap h'' f' (comap h' f ρ) :=
  ext fun b ↦ by rw [comap_apply h h'', comap_apply h' h'', comap_apply h h']; rfl

/-- The volume density is natural: the density of the pulled-back form is the pulled-back
density. -/
theorem ofBilin_compl₁₂ (h : finrank ℝ V = Fintype.card ι) (h' : finrank ℝ V' = Fintype.card ι)
    (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (f : V' →ₗ[ℝ] V) :
    ofBilin h' (g.compl₁₂ f f) = comap h' f (ofBilin h g) :=
  ext fun b ↦ by rw [comap_apply h h', ofBilin_apply, ofBilin_apply]; rfl

end Comap

section Prod

variable {V V' W ι ι' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']
  [AddCommGroup W] [Module ℝ W] [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ V']

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ V'] in
/-- The determinant of a product frame against a product basis is the product of the
determinants. -/
theorem _root_.Module.Basis.det_prod_sumElim (e : Basis ι ℝ V) (e' : Basis ι' ℝ V') (b : ι → V)
    (b' : ι' → V') :
    (e.prod e').det (Sum.elim (fun i ↦ (b i, 0)) fun j ↦ (0, b' j)) = e.det b * e'.det b' := by
  rw [Basis.det_apply, Basis.det_apply, Basis.det_apply, ← Matrix.det_fromBlocks_zero₂₁
    (e.toMatrix b) 0 (e'.toMatrix b')]
  congr 1
  ext (i | i) (j | j) <;> simp [Basis.toMatrix_apply, Basis.prod_repr_inl, Basis.prod_repr_inr]

/-- **Products of densities** (Bourbaki, *Variétés* 10.2.6): on a product frame, the product
density is the product of the values, with a vector-valued second factor. -/
theorem prod_apply_sumElim (h : finrank ℝ V = Fintype.card ι)
    (h' : finrank ℝ V' = Fintype.card ι') (ρ : Module.Density V ℝ ι) (σ : Module.Density V' W ι')
    (b : ι → V) (b' : ι' → V') :
    prod h h' ρ σ (Sum.elim (fun i ↦ (b i, 0)) fun j ↦ (0, b' j)) = ρ b • σ b' := by
  rw [prod, ofBasis_apply, Basis.det_prod_sumElim, ρ.apply_eq_abs_det_smul
    ((finBasisOfFinrankEq ℝ V h).reindex (Fintype.equivFin ι).symm) b,
    σ.apply_eq_abs_det_smul ((finBasisOfFinrankEq ℝ V' h').reindex (Fintype.equivFin ι').symm) b',
    abs_mul, smul_eq_mul, smul_smul, smul_smul, mul_right_comm]

end Prod

end Module.Density
