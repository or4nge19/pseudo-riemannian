/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

import PseudoRiemannian.ToMathlib.Geometry.Manifold.DifferentialForm.OrientationQuotient
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Orientations along local diffeomorphisms: the forced hypotheses

* preconnectedness of the cover, for one reversing deck transformation: on the two sheets of
  `ℝ ⊕ ℝ` over the line the swap reverses an orientation, yet the line is orientable.
* the degree of the rank: in degree `1` on the plane, the transport of an orientation along the
  inverse derivatives of a shear is not locally constant.
-/

open Set Filter Bundle Module
open scoped Manifold Topology ContDiff

namespace OrientationQuotientTest

/-! ### Preconnectedness is forced -/

/-- The diffeomorphism `x ↦ -x` of the line. -/
noncomputable def negDiffeo : ℝ ≃ₘ^ω⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ where
  toEquiv := Equiv.neg ℝ
  contMDiff_toFun := contDiff_neg.contMDiff
  contMDiff_invFun := contDiff_neg.contMDiff

/-- `Sum.elim f g` on the first sheet, as a partial diffeomorphism. -/
noncomputable def sheetInl (f g : ℝ ≃ₘ^ω⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ) :
    PartialDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (ℝ ⊕ ℝ) ℝ ω where
  toFun := Sum.elim f g
  invFun := Sum.inl ∘ f.symm
  source := range Sum.inl
  target := univ
  map_source' _ _ := mem_univ _
  map_target' _ _ := mem_range_self _
  left_inv' := by
    rintro _ ⟨t, rfl⟩
    simp
  right_inv' _ _ := by simp
  open_source := isOpen_range_inl
  open_target := isOpen_univ
  contMDiffOn_toFun := (f.contMDiff.sumElim g.contMDiff).contMDiffOn
  contMDiffOn_invFun := (ContMDiff.inl.comp f.symm.contMDiff).contMDiffOn

/-- `Sum.elim f g` on the second sheet, as a partial diffeomorphism. -/
noncomputable def sheetInr (f g : ℝ ≃ₘ^ω⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ) :
    PartialDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (ℝ ⊕ ℝ) ℝ ω where
  toFun := Sum.elim f g
  invFun := Sum.inr ∘ g.symm
  source := range Sum.inr
  target := univ
  map_source' _ _ := mem_univ _
  map_target' _ _ := mem_range_self _
  left_inv' := by
    rintro _ ⟨t, rfl⟩
    simp
  right_inv' _ _ := by simp
  open_source := isOpen_range_inr
  open_target := isOpen_univ
  contMDiffOn_toFun := (f.contMDiff.sumElim g.contMDiff).contMDiffOn
  contMDiffOn_invFun := (ContMDiff.inr.comp g.symm.contMDiff).contMDiffOn

theorem isLocalDiffeomorph_sumElim (f g : ℝ ≃ₘ^ω⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ω (Sum.elim f g : ℝ ⊕ ℝ → ℝ) := by
  intro x
  cases x with
  | inl a => exact isLocalDiffeomorphAt_iff.2 ⟨sheetInl f g, mem_range_self a, fun _ _ ↦ rfl⟩
  | inr a => exact isLocalDiffeomorphAt_iff.2 ⟨sheetInr f g, mem_range_self a, fun _ _ ↦ rfl⟩

theorem mfderiv_sumElim_inl (f g : ℝ ≃ₘ^ω⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ) (x : ℝ)
    (v : TangentSpace 𝓘(ℝ, ℝ) x) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Sum.elim f g : ℝ ⊕ ℝ → ℝ) (Sum.inl x) v =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f x v :=
  (congrArg (fun w ↦ mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Sum.elim f g : ℝ ⊕ ℝ → ℝ) (Sum.inl x) w)
    (congrArg (fun L : TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) (Sum.inl x : ℝ ⊕ ℝ) ↦
      L v) mfderiv_sumInl).symm).trans
  ((mfderiv_comp_apply x (((f.contMDiff.sumElim g.contMDiff) (Sum.inl x)).mdifferentiableAt
      (by simp)) ((ContMDiff.inl (n := ω) x).mdifferentiableAt (by simp)) v).symm.trans
    (congrArg (fun L : TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) (f x) ↦ L v)
      (Filter.EventuallyEq.mfderiv_eq (Eventually.of_forall fun _ ↦ rfl))))

theorem mfderiv_sumElim_inr (f g : ℝ ≃ₘ^ω⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ) (x : ℝ)
    (v : TangentSpace 𝓘(ℝ, ℝ) x) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Sum.elim f g : ℝ ⊕ ℝ → ℝ) (Sum.inr x) v =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g x v :=
  (congrArg (fun w ↦ mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Sum.elim f g : ℝ ⊕ ℝ → ℝ) (Sum.inr x) w)
    (congrArg (fun L : TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) (Sum.inr x : ℝ ⊕ ℝ) ↦
      L v) mfderiv_sumInr).symm).trans
  ((mfderiv_comp_apply x (((f.contMDiff.sumElim g.contMDiff) (Sum.inr x)).mdifferentiableAt
      (by simp)) ((ContMDiff.inr (n := ω) x).mdifferentiableAt (by simp)) v).symm.trans
    (congrArg (fun L : TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) (g x) ↦ L v)
      (Filter.EventuallyEq.mfderiv_eq (Eventually.of_forall fun _ ↦ rfl))))

/-- The orientation of the line. -/
noncomputable def lineOrientation : Orientation ℝ ℝ (Fin 1) :=
  (Module.Basis.singleton (Fin 1) ℝ).orientation

theorem card_fin_one : Fintype.card (Fin 1) = finrank ℝ ℝ := by
  simp

/-- The orientation of `ℝ ⊕ ℝ` that is the orientation of the line on the first copy and its
opposite on the second: the one associated by `Sum.elim id (-·)`. -/
noncomputable def twoSheetOrientation :
    VectorBundleOrientation ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ ⊕ ℝ → Type _) (Fin 1) :=
  (VectorBundleOrientation.ofModelSpace 𝓘(ℝ, ℝ) lineOrientation).comap card_fin_one
    (isLocalDiffeomorph_sumElim (Diffeomorph.refl _ _ _) negDiffeo) WithTop.top_ne_coe

theorem twoSheetOrientation_inl : twoSheetOrientation (Sum.inl 0) = lineOrientation := by
  have h : ((((isLocalDiffeomorph_sumElim (Diffeomorph.refl _ _ _) negDiffeo)
      |>.mfderivToContinuousLinearEquiv WithTop.top_ne_coe
        (Sum.inl 0)).symm.toLinearEquiv.toLinearMap : ℝ →ₗ[ℝ] ℝ)) = LinearMap.id :=
    LinearMap.ext fun v ↦ (ContinuousLinearEquiv.symm_apply_eq _).2
      (((isLocalDiffeomorph_sumElim (Diffeomorph.refl _ _ _) negDiffeo)
        |>.mfderivToContinuousLinearEquiv_apply WithTop.top_ne_coe _ v).trans
          ((mfderiv_sumElim_inl _ _ 0 v).trans (congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L v)
            (mfderiv_id (I := 𝓘(ℝ, ℝ)) (x := (0 : ℝ)))))).symm
  exact (Orientation.map_eq_iff_det_pos lineOrientation
    (((isLocalDiffeomorph_sumElim (Diffeomorph.refl _ _ _) negDiffeo)
      |>.mfderivToContinuousLinearEquiv WithTop.top_ne_coe (Sum.inl 0)).symm.toLinearEquiv)
    card_fin_one).2
    (lt_of_lt_of_eq one_pos ((congrArg LinearMap.det h).trans LinearMap.det_id).symm)

theorem mfderiv_negDiffeo (w : ℝ) : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) negDiffeo 0 w = -w :=
  (DFunLike.congr_fun (mfderiv_eq_fderiv (f := ⇑negDiffeo) (x := 0)) w).trans
    (DFunLike.congr_fun (hasFDerivAt_id (0 : ℝ)).neg.fderiv w)

theorem twoSheetOrientation_inr : twoSheetOrientation (Sum.inr 0) = -lineOrientation := by
  have h : ((((isLocalDiffeomorph_sumElim (Diffeomorph.refl _ _ _) negDiffeo)
      |>.mfderivToContinuousLinearEquiv WithTop.top_ne_coe
        (Sum.inr 0)).symm.toLinearEquiv.toLinearMap : ℝ →ₗ[ℝ] ℝ)) =
          (-1 : ℝ) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ) :=
    LinearMap.ext fun v ↦ (ContinuousLinearEquiv.symm_apply_eq _).2
      (((neg_neg v).symm.trans (congrArg Neg.neg (neg_one_smul ℝ v).symm)).trans
        ((mfderiv_negDiffeo ((-1 : ℝ) • v)).symm.trans
          ((mfderiv_sumElim_inr _ _ 0 _).symm.trans
            ((isLocalDiffeomorph_sumElim (Diffeomorph.refl _ _ _) negDiffeo)
              |>.mfderivToContinuousLinearEquiv_apply WithTop.top_ne_coe _ _).symm)))
  have h1 : LinearMap.det ((-1 : ℝ) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) = -1 := by
    rw [LinearMap.det_smul, LinearMap.det_id, Module.finrank_self]
    norm_num
  exact (Orientation.map_eq_neg_iff_det_neg lineOrientation
    (((isLocalDiffeomorph_sumElim (Diffeomorph.refl _ _ _) negDiffeo)
      |>.mfderivToContinuousLinearEquiv WithTop.top_ne_coe (Sum.inr 0)).symm.toLinearEquiv)
    card_fin_one).2 (lt_of_eq_of_lt ((congrArg LinearMap.det h).trans h1) (by norm_num))

/-- **Preconnectedness is forced** in `VectorBundleOrientation.isEmpty_of_comp_eq`: on the two
sheets of `ℝ ⊕ ℝ` over the line, the swap is a deck transformation of the fold and reverses the
orientation `twoSheetOrientation` at `inl 0`, yet the line is orientable. -/
theorem preconnected_forced :
    ¬ PreconnectedSpace (ℝ ⊕ ℝ) ∧
      IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ω
        (Sum.elim (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ω) (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ω) : ℝ ⊕ ℝ → ℝ) ∧
      (Sum.elim (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ω) (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ω) : ℝ ⊕ ℝ → ℝ) ∘
          Diffeomorph.sumComm 𝓘(ℝ, ℝ) ℝ ω ℝ =
        Sum.elim (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ω) (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ω) ∧
      twoSheetOrientation.comap card_fin_one
          (Diffeomorph.sumComm 𝓘(ℝ, ℝ) ℝ ω ℝ).isLocalDiffeomorph WithTop.top_ne_coe (Sum.inl 0) =
        -twoSheetOrientation (Sum.inl 0) ∧
      Nonempty (VectorBundleOrientation ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _) (Fin 1)) := by
  refine ⟨fun h ↦ ?_, isLocalDiffeomorph_sumElim _ _, funext fun z ↦ by cases z <;> rfl, ?_,
    ⟨VectorBundleOrientation.ofModelSpace 𝓘(ℝ, ℝ) lineOrientation⟩⟩
  · rcases isClopen_iff.1 (isClopen_range_inl (X := ℝ) (Y := ℝ)) with h' | h'
    · exact (h' ▸ mem_range_self (0 : ℝ) : Sum.inl (0 : ℝ) ∈ (∅ : Set (ℝ ⊕ ℝ)))
    · obtain ⟨t, ht⟩ := (h'.symm ▸ mem_univ (Sum.inr (0 : ℝ)) : Sum.inr (0 : ℝ) ∈ range Sum.inl)
      exact Sum.inl_ne_inr ht
  · have h : (((Diffeomorph.sumComm 𝓘(ℝ, ℝ) ℝ ω ℝ).isLocalDiffeomorph
        |>.mfderivToContinuousLinearEquiv WithTop.top_ne_coe (Sum.inl 0)).symm.toLinearEquiv) =
          LinearEquiv.refl ℝ ℝ :=
      LinearEquiv.ext fun v ↦ (ContinuousLinearEquiv.symm_apply_eq _).2
        (((Diffeomorph.sumComm 𝓘(ℝ, ℝ) ℝ ω ℝ).isLocalDiffeomorph
          |>.mfderivToContinuousLinearEquiv_apply WithTop.top_ne_coe (Sum.inl 0) v).trans
            (congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L v) mfderiv_sumSwap)).symm
    exact (congrArg (fun L ↦ Orientation.map (Fin 1) L (twoSheetOrientation (Sum.inr 0))) h).trans
      ((DFunLike.congr_fun (Orientation.map_refl (Fin 1)) (twoSheetOrientation (Sum.inr 0))).trans
        (twoSheetOrientation_inr.trans (congrArg Neg.neg twoSheetOrientation_inl).symm))

/-! ### The degree of the rank is forced -/

/-- The shear `(x, y) ↦ (x, y + x²)` of the plane. -/
noncomputable def shear (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, p.2 + p.1 * p.1)

/-- The derivative of the shear at `p`: `(a, b) ↦ (a, b + 2 p.1 a)`. -/
noncomputable def shearDeriv (p : ℝ × ℝ) : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
  ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ + (2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ))
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ - (2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ))
    (fun v ↦ by simp) (fun v ↦ by simp)

theorem shearDeriv_apply (p v : ℝ × ℝ) : shearDeriv p v = (v.1, v.2 + 2 * p.1 * v.1) := by
  simp [shearDeriv]

theorem hasFDerivAt_shear (p : ℝ × ℝ) :
    HasFDerivAt shear (shearDeriv p : ℝ × ℝ →L[ℝ] ℝ × ℝ) p := by
  refine (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add
    (hasFDerivAt_fst.mul hasFDerivAt_fst))).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [shearDeriv_apply]
  ring

/-- The orientation of degree `1` of the plane given by the second coordinate. -/
noncomputable def dyOrientation : Orientation ℝ (ℝ × ℝ) (Fin 1) :=
  rayOfNeZero ℝ (AlternatingMap.ofSubsingleton ℝ (ℝ × ℝ) ℝ 0 (LinearMap.snd ℝ ℝ ℝ))
    fun h ↦ by simpa using congrArg (· fun _ ↦ ((0 : ℝ), (1 : ℝ))) h

/-- **The degree of the rank is forced** in
`VectorBundleOrientation.eventually_mapOrientation_map_symm` (and so in `comap`): in degree `1`
on the plane, of rank `2`, the transport of `dyOrientation` along the inverse derivatives of the
shear is not locally constant. -/
theorem card_forced :
    ¬ ∀ᶠ x in 𝓝 (0 : ℝ × ℝ),
      Orientation.map (Fin 1) (shearDeriv x).symm.toLinearEquiv dyOrientation =
        Orientation.map (Fin 1) (shearDeriv 0).symm.toLinearEquiv dyOrientation := by
  intro h
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h
  have hx : dist ((ε / 2, 0) : ℝ × ℝ) 0 < ε := by
    rw [Prod.dist_eq]
    simp [abs_of_pos hε]
    linarith
  have heq := hball hx
  rw [dyOrientation, Orientation.map_apply, Orientation.map_apply, ray_eq_iff] at heq
  obtain ⟨r₁, r₂, h₁, -, h₃⟩ := heq.exists_pos (fun h' ↦ by
    simpa [shearDeriv_apply] using congrArg (· fun _ ↦ ((0 : ℝ), (1 : ℝ))) h') (fun h' ↦ by
    simpa [shearDeriv_apply] using congrArg (· fun _ ↦ ((0 : ℝ), (1 : ℝ))) h')
  have h₄ := congrArg (· fun _ ↦ ((1 : ℝ), (0 : ℝ))) h₃
  simp [shearDeriv_apply] at h₄
  rcases h₄ with h₄ | h₄ <;> linarith

/-- All other hypotheses of `VectorBundleOrientation.eventually_mapOrientation_map_symm` hold for
the shear: it is smooth and `shearDeriv` is its derivative. -/
theorem card_forced_hypotheses :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 1 shear 0 ∧
      ∀ x, (shearDeriv x : ℝ × ℝ →L[ℝ] ℝ × ℝ) = mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) shear x :=
  ⟨(contDiff_fst.prodMk (contDiff_snd.add (contDiff_fst.mul contDiff_fst))).contMDiff.contMDiffAt,
    fun x ↦ ContinuousLinearMap.ext fun w ↦
      (DFunLike.congr_fun (hasFDerivAt_shear x).fderiv w).symm.trans
        (DFunLike.congr_fun (mfderiv_eq_fderiv (f := shear) (x := x)) w).symm⟩

end OrientationQuotientTest
