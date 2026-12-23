/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.InnerProductSpace.Orientation
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo.MetricTrace
public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo.Separation
public import PseudoRiemannian.ToMathlib.LinearAlgebra.ExteriorPower.Basis
public import PseudoRiemannian.ToMathlib.LinearAlgebra.ExteriorPower.HodgeStar
public import PseudoRiemannian.ToMathlib.Topology.Algebra.Module.Alternating.Basic
public import PseudoRiemannian.ToMathlib.Topology.Algebra.Module.Alternating.Determinant
public import PseudoRiemannian.ToMathlib.Topology.Algebra.Module.Alternating.FiniteDimension

/-!
# The metric volume form and the Hodge star of an oriented pseudo-inner product space

On a finite-dimensional real pseudo-inner product space `E` of dimension `m` and index `s`, with an
orientation `o`, the metric volume form `PseudoInnerProductSpace.volumeForm o` is the top-degree
continuous alternating map whose density against `o` is the metric volume density
`b ↦ √|det ⟪bᵢ, bⱼ⟫|` of `Module.Density.ofBilin` (`ofOrientation_volumeForm`), in every
signature. It is `1` on every positively oriented pseudo-orthonormal basis
(`volumeForm_apply_of_isOrthoᵢ`). Its linearization
`PseudoInnerProductSpace.volumeEquiv o : ⋀^m E ≃ₗ ℝ` is the volume that Mathlib's
`exteriorPower.hodgeStar` takes, and the discriminant of the metric against it is `(-1)^s`
(`discr_volumeEquiv`), by Sylvester's law of inertia (`neg_one_pow_index_eq_prod`).

The Hodge star of `F`-valued forms, `ContinuousAlternatingMap.hodgeStar o hkl`, `k`-forms to
`l`-forms for `l + k = m`, is the transpose of Mathlib's Hodge star on multivectors:
`(⋆β)(w) = (-1)^(k l) β̃(★(w₁ ∧ ⋯ ∧ w_l))`, where `β̃` is `β` read on `⋀^k E`
(`hodgeStar_apply`). Then `⋆1 = vol` (`hodgeStar_fin_zero`), and Mathlib's involution (ported in
`PseudoRiemannian.ToMathlib.LinearAlgebra.ExteriorPower.HodgeStar`) gives `⋆⋆ = (-1)^(k l + s)`
(`hodgeStar_hodgeStar`). The star commutes with maps of the values
(`hodgeStar_compContinuousAlternatingMap`).

Neither `E` nor `F` carries a norm: `E` is a finite-dimensional real topological vector space and
`F` any real topological vector space, as the fibres of a vector bundle are (tangent spaces,
pullbacks, value bundles). `E` is Hausdorff by the metric (`t2Space_of_pseudoInner`), so no
separation axiom is assumed.

## Main definitions

* `PseudoInnerProductSpace.volumeForm o`, `PseudoInnerProductSpace.volumeEquiv o`: the metric
  volume form and the volume on the top exterior power.
* `ContinuousAlternatingMap.hodgeStarMultivector`: Mathlib's star on multivectors for the metric.
* `ContinuousAlternatingMap.hodgeStar o hkl` and `ContinuousAlternatingMap.hodgeStarEquiv o hkl`
  give the star on `F`-valued forms and its continuous linear equivalence.

## Main statements

* `PseudoInnerProductSpace.exists_basis_isOrthoᵢ_abs_eq_one`: pseudo-orthonormal bases exist.
* `PseudoInnerProductSpace.neg_one_pow_index_eq_prod`: `(-1)^s = ∏ᵢ ⟪bᵢ, bᵢ⟫` in every
  pseudo-orthonormal basis.
* `PseudoInnerProductSpace.ofOrientation_volumeForm`: the volume form is the metric density
  against the orientation.
* `PseudoInnerProductSpace.volumeForm_apply_of_isOrthoᵢ`: the volume form is `1` on positively
  oriented pseudo-orthonormal bases.
* `PseudoInnerProductSpace.toAlternatingMap_volumeForm` identifies the Euclidean specialization
  with `Orientation.volumeForm`, including in dimension zero.
* `PseudoInnerProductSpace.discr_volumeEquiv`: the discriminant is `(-1)^s`.
* `ContinuousAlternatingMap.hodgeStar_neg_orientation` describes reversal of orientation.
* `ContinuousAlternatingMap.hodgeStar_hodgeStar`: `⋆⋆ = (-1)^(k l + s)`.
* `ContinuousAlternatingMap.hodgeStar_fin_zero`: `⋆1 = vol`.

## Implementation notes

Mathlib's `exteriorPower.hodgeStar` works for any bijective bilinear form, so it applies to the
metric of any signature; this file only supplies the metric volume and transports the star to
continuous alternating maps, instead of building a second Hodge star. The volume form is the
oriented reading of the one metric density, so it chooses no basis; pseudo-orthonormal bases occur
in proofs only. The star chooses no frame and asks only an orientation; it acts on forms with
values in any topological vector space, in every signature. Mathlib's Hodge star at this pin acts
on multivectors and takes the volume as data.

## References

* N. Bourbaki, *Algèbre*, Chapitre III, §11, no. 11, Proposition 12 (the isomorphisms
  `⋀^p → ⋀^{n-p}`).
* N. Bourbaki, *Espaces vectoriels topologiques*, Chapitre I, §2, no. 3 (on a finite-dimensional
  Hausdorff space every linear map is continuous).
* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 10.1 (the density
  of a form) and 10.3 (orientations and twisted forms).
* S. Lang, *Fundamentals of Differential Geometry*, Chapter X, §1 and §4 (the volume form and the
  star, positive definite and scalar).
* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Chapter 2, Lemma 26 (the index is the number of negative signs in an orthonormal
  basis).
-/

@[expose] public section

noncomputable section

open Module exteriorPower

namespace PseudoInnerProductSpace

section Basis

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [PseudoInnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Every finite-dimensional pseudo-inner product space has a pseudo-orthonormal basis:
orthogonal, with `⟪bᵢ, bᵢ⟫ = ±1`. -/
theorem exists_basis_isOrthoᵢ_abs_eq_one :
    ∃ b : Basis (Fin (finrank ℝ V)) ℝ V,
      metricForm.IsOrthoᵢ b ∧ ∀ i, |pseudoInner ℝ (b i) (b i)| = 1 := by
  obtain ⟨v, hv⟩ := exists_basis_inner_eq_zero (V := V)
  have hne := inner_self_ne_zero_of_inner_eq_zero v hv
  have hpos (i : Fin (finrank ℝ V)) : 0 < √|pseudoInner ℝ (v i) (v i)| :=
    Real.sqrt_pos.2 (abs_pos.2 (hne i))
  let w : Fin (finrank ℝ V) → ℝˣ := fun i ↦ Units.mk0 (√|pseudoInner ℝ (v i) (v i)|)⁻¹
    (inv_ne_zero (hpos i).ne')
  refine ⟨v.unitsSMul w, LinearMap.isOrthoᵢ_def.2 fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · rw [Basis.unitsSMul_apply, Basis.unitsSMul_apply, Units.smul_def, Units.smul_def,
      metricForm_apply, real_pseudoInner_smul_left, pseudoInner_smul_right, hv i j hij,
      mul_zero, mul_zero]
  · have hsq := Real.mul_self_sqrt (abs_nonneg (pseudoInner ℝ (v i) (v i)))
    rw [Basis.unitsSMul_apply, Units.smul_def, real_pseudoInner_smul_left,
      pseudoInner_smul_right, ← mul_assoc, Units.val_mk0, ← mul_inv, hsq, abs_mul, abs_inv,
      abs_abs, inv_mul_cancel₀ (abs_ne_zero.2 (hne i))]

omit [FiniteDimensional ℝ V] in
/-- **Sylvester's law of inertia, in a pseudo-orthonormal basis**: the product of the signs
`⟪bᵢ, bᵢ⟫` is `(-1)^s`, `s` the index. -/
theorem neg_one_pow_index_eq_prod {b : Basis (Fin (finrank ℝ V)) ℝ V}
    (hb : metricForm.IsOrthoᵢ b) (hn : ∀ i, |pseudoInner ℝ (b i) (b i)| = 1) :
    (-1 : ℝ) ^ index V = ∏ i, pseudoInner ℝ (b i) (b i) := by
  have hQ : (QuadraticMap.associated (R := ℝ) (toQuadraticForm V)).IsOrthoᵢ b :=
    LinearMap.isOrthoᵢ_def.2 fun i j hij ↦ by
      rw [toQuadraticForm, QuadraticMap.associated_toQuadraticMap, hb hij, hb (Ne.symm hij),
        add_zero, smul_zero]
  have hidx : index V = {i | pseudoInner ℝ (b i) (b i) < 0}.ncard := by
    rw [index, QuadraticMap.Equivalent.sigNeg_eq
      ⟨(toQuadraticForm V).isometryEquivWeightedSumSquares b hQ⟩,
      QuadraticForm.sigNeg_weightedSumSquares]
    rfl
  have hε (i : Fin (finrank ℝ V)) : pseudoInner ℝ (b i) (b i) =
      if pseudoInner ℝ (b i) (b i) < 0 then -1 else 1 := by
    rcases abs_eq (zero_le_one' ℝ) |>.1 (hn i) with h | h <;> simp [h]
  rw [hidx, Finset.prod_congr rfl fun i _ ↦ hε i, Finset.prod_ite, Finset.prod_const,
    Finset.prod_const_one, mul_one, ← Set.ncard_coe_finset]
  congr 2
  ext i
  simp

omit [FiniteDimensional ℝ V] in
/-- The Gram determinant of a pseudo-orthonormal basis is `±1`. -/
theorem abs_det_toMatrix₂_of_isOrthoᵢ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : Basis ι ℝ V} (hb : metricForm.IsOrthoᵢ b) (hn : ∀ i, |pseudoInner ℝ (b i) (b i)| = 1) :
    |(LinearMap.toMatrix₂ b b (metricForm (V := V))).det| = 1 := by
  have hdiag : LinearMap.toMatrix₂ b b (metricForm (V := V)) =
      Matrix.diagonal fun i ↦ pseudoInner ℝ (b i) (b i) := by
    ext i j
    rw [LinearMap.toMatrix₂_apply]
    rcases eq_or_ne i j with rfl | hij
    · rw [Matrix.diagonal_apply_eq, metricForm_apply]
    · rw [Matrix.diagonal_apply_ne _ hij, hb hij]
  rw [hdiag, Matrix.det_diagonal, Finset.abs_prod]
  exact Finset.prod_eq_one fun i _ ↦ hn i

omit [FiniteDimensional ℝ V] in
/-- The change of basis between two pseudo-orthonormal bases has determinant `±1`. -/
theorem abs_det_of_isOrthoᵢ {ι : Type*} [Fintype ι] [DecidableEq ι] {b c : Basis ι ℝ V}
    (hb : metricForm.IsOrthoᵢ b) (hbn : ∀ i, |pseudoInner ℝ (b i) (b i)| = 1)
    (hc : metricForm.IsOrthoᵢ c) (hcn : ∀ i, |pseudoInner ℝ (c i) (c i)| = 1) :
    |b.det c| = 1 := by
  have h := congrArg Matrix.det (LinearMap.toMatrix₂_mul_basis_toMatrix b b c c
    (metricForm (V := V)))
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, ← b.det_apply] at h
  have h' := congrArg abs h
  rw [abs_mul, abs_mul, abs_det_toMatrix₂_of_isOrthoᵢ hb hbn,
    abs_det_toMatrix₂_of_isOrthoᵢ hc hcn, mul_one, ← abs_mul, ← sq, abs_sq] at h'
  have h0 : 0 ≤ |b.det c| := abs_nonneg _
  nlinarith [sq_abs (b.det c)]

end Basis

end PseudoInnerProductSpace

namespace PseudoInnerProductSpace

section Volume

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [FiniteDimensional ℝ E]
  [PseudoInnerProductSpace ℝ E]

/-- The metric is a bijective bilinear form: Mathlib's `exteriorPower.hodgeStar` applies to it. -/
theorem bijective_metricForm : Function.Bijective (metricForm (V := E)) := by
  have h : ⇑(metricForm.toDual (toBilinForm_nondegenerate (E := E))) = ⇑(metricForm (V := E)) :=
    funext fun _ ↦ LinearMap.ext fun _ ↦ LinearMap.BilinForm.toDual_def _
  exact h ▸ (metricForm.toDual toBilinForm_nondegenerate).bijective

/-- The bilinear form the metric induces on `⋀ⁿ E` is nondegenerate. -/
theorem nondegenerate_exteriorPower_metricForm (n : ℕ) :
    ((metricForm (V := E)).exteriorPower n).Nondegenerate :=
  LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot.2 <| LinearMap.ker_eq_bot.2
    (LinearMap.BilinForm.bijective_exteriorPower _ n bijective_metricForm).injective

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- The metric volume form of an oriented pseudo-inner product space, in every signature: the top
form whose density against `o` is the metric volume density `b ↦ √|det ⟪bᵢ, bⱼ⟫|`
(`ofOrientation_volumeForm`), the inverse of `Module.Density.orientationEquiv o` at
`Module.Density.ofBilin metricForm`. It is `1` on every positively oriented pseudo-orthonormal
basis (`volumeForm_apply_of_isOrthoᵢ`). -/
def volumeForm (o : Orientation ℝ E (Fin (finrank ℝ E))) : E [⋀^Fin (finrank ℝ E)]→L[ℝ] ℝ :=
  haveI := t2Space_of_pseudoInner ℝ E
  haveI : Nonempty (Basis (Fin (finrank ℝ E)) ℝ E) := ⟨Module.finBasis ℝ E⟩
  ((Module.Density.orientationEquiv o).symm
    (Module.Density.ofBilin (metricForm (V := E)))).toContinuousAlternatingMap

/-- **The metric volume form is the metric density against the orientation**:
`b ↦ o.frameSign b • vol b` is `b ↦ √|det ⟪bᵢ, bⱼ⟫|` (Bourbaki, *Variétés* 10.1). -/
theorem ofOrientation_volumeForm (o : Orientation ℝ E (Fin (finrank ℝ E))) :
    Module.Density.ofOrientation o (volumeForm o).toAlternatingMap =
      Module.Density.ofBilin (metricForm (V := E)) :=
  haveI : Nonempty (Basis (Fin (finrank ℝ E)) ℝ E) := ⟨Module.finBasis ℝ E⟩
  (Module.Density.orientationEquiv o).apply_symm_apply _

/-- **The volume form is `1` on every positively oriented pseudo-orthonormal basis.** -/
theorem volumeForm_apply_of_isOrthoᵢ (o : Orientation ℝ E (Fin (finrank ℝ E)))
    {b : Basis (Fin (finrank ℝ E)) ℝ E} (hb : metricForm.IsOrthoᵢ b)
    (hn : ∀ i, |pseudoInner ℝ (b i) (b i)| = 1) (ho : b.orientation = o) :
    volumeForm o b = 1 := by
  subst ho
  have : Nonempty (Basis (Fin (finrank ℝ E)) ℝ E) := ⟨b⟩
  have h := DFunLike.congr_fun (ofOrientation_volumeForm b.orientation) ⇑b
  rwa [Module.Density.ofOrientation_apply, Module.Density.ofBilin_apply_eq_one _
    (fun i j hij ↦ hb hij) (fun i ↦ by rw [metricForm_apply]; exact hn i),
    Module.Basis.frameSign_orientation, b.det_self, sign_one, SignType.coe_one, one_smul,
    ContinuousAlternatingMap.coe_toAlternatingMap] at h

/-- Reversing the orientation reverses the volume form. -/
@[simp]
theorem volumeForm_neg (o : Orientation ℝ E (Fin (finrank ℝ E))) :
    volumeForm (-o) = -volumeForm o := by
  have : Nonempty (Basis (Fin (finrank ℝ E)) ℝ E) := ⟨Module.finBasis ℝ E⟩
  have h : (Module.Density.orientationEquiv (-o)).symm (Module.Density.ofBilin metricForm) =
      -(Module.Density.orientationEquiv o).symm (Module.Density.ofBilin (metricForm (V := E))) := by
    rw [LinearEquiv.symm_apply_eq, Module.Density.orientationEquiv_apply,
      Module.Density.ofOrientation_neg_neg, ← Module.Density.orientationEquiv_apply,
      LinearEquiv.apply_symm_apply]
  ext v
  exact congrArg (· v) h

/-- The volume form on a pseudo-orthonormal basis is `±1`. -/
theorem abs_volumeForm_apply_of_isOrthoᵢ (o : Orientation ℝ E (Fin (finrank ℝ E)))
    {b : Basis (Fin (finrank ℝ E)) ℝ E} (hb : metricForm.IsOrthoᵢ b)
    (hn : ∀ i, |pseudoInner ℝ (b i) (b i)| = 1) : |volumeForm o b| = 1 := by
  rcases o.eq_or_eq_neg b.orientation (by simp) with ho | ho
  · rw [volumeForm_apply_of_isOrthoᵢ o hb hn ho.symm, abs_one]
  · rw [ho, volumeForm_neg, ContinuousAlternatingMap.neg_apply,
      volumeForm_apply_of_isOrthoᵢ _ hb hn rfl, abs_neg, abs_one]

/-- The metric volume form does not vanish. -/
theorem volumeForm_ne_zero (o : Orientation ℝ E (Fin (finrank ℝ E))) : volumeForm o ≠ 0 := by
  obtain ⟨e, he, hen⟩ := exists_basis_isOrthoᵢ_abs_eq_one (V := E)
  intro h
  have h1 := abs_volumeForm_apply_of_isOrthoᵢ o he hen
  simp [h] at h1

/-- The volume on the top exterior power: the linearization of `volumeForm o`, the volume that
Mathlib's `exteriorPower.hodgeStar` takes. -/
def volumeEquiv (o : Orientation ℝ E (Fin (finrank ℝ E))) : ⋀[ℝ]^(finrank ℝ E) E ≃ₗ[ℝ] ℝ :=
  LinearEquiv.ofBijective (alternatingMapLinearEquiv (volumeForm o).toAlternatingMap) <| by
    set f := alternatingMapLinearEquiv (volumeForm o).toAlternatingMap
    obtain ⟨e, he, hen⟩ := exists_basis_isOrthoᵢ_abs_eq_one (V := E)
    have hv : |f (ιMulti ℝ _ e)| = 1 := by
      rw [alternatingMapLinearEquiv_apply_ιMulti]
      exact abs_volumeForm_apply_of_isOrthoᵢ o he hen
    have hsurj : Function.Surjective f := fun r ↦
      ⟨(r / f (ιMulti ℝ _ e)) • ιMulti ℝ _ e, by
        rw [map_smul, smul_eq_mul,
          div_mul_cancel₀ _ (abs_ne_zero.1 (by rw [hv]; exact one_ne_zero))]⟩
    refine ⟨?_, hsurj⟩
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 hsurj
    rw [exteriorPower.finrank_eq, Nat.choose_self, finrank_self]

@[simp]
theorem volumeEquiv_ιMulti (o : Orientation ℝ E (Fin (finrank ℝ E))) (v : Fin (finrank ℝ E) → E) :
    volumeEquiv o (ιMulti ℝ _ v) = volumeForm o v :=
  alternatingMapLinearEquiv_apply_ιMulti _ v

/-- The linearized volume changes sign under reversal of orientation. -/
@[simp]
theorem volumeEquiv_neg_apply (o : Orientation ℝ E (Fin (finrank ℝ E))) (x : ⋀[ℝ]^(finrank ℝ E) E) :
    volumeEquiv (-o) x = -volumeEquiv o x := by
  have h : (volumeEquiv (-o)).toLinearMap = -(volumeEquiv o).toLinearMap := by
    refine exteriorPower.linearMap_ext ?_
    ext w
    simp only [LinearMap.compAlternatingMap_apply, LinearEquiv.coe_coe, LinearMap.neg_apply,
      volumeEquiv_ιMulti, volumeForm_neg, ContinuousAlternatingMap.neg_apply]
  exact LinearMap.congr_fun h x

/-- **The discriminant of the metric is `(-1)^s`** against the metric volume, `s` the index. -/
theorem discr_volumeEquiv (o : Orientation ℝ E (Fin (finrank ℝ E))) :
    (metricForm (V := E)).discr (volumeEquiv o) = (-1) ^ index E := by
  obtain ⟨e, he, hen⟩ := exists_basis_isOrthoᵢ_abs_eq_one (V := E)
  have h := (metricForm (V := E)).discr_mul_vol_mul_vol (volumeEquiv o) (ιMulti ℝ _ e)
    (ιMulti ℝ _ e)
  have hv := abs_volumeForm_apply_of_isOrthoᵢ o he hen
  have hsq : volumeForm o e * volumeForm o e = 1 := by
    rw [← abs_mul_abs_self, hv, one_mul]
  rw [volumeEquiv_ιMulti, hsq, mul_one, LinearMap.BilinForm.bilinForm_ιMulti_ιMulti] at h
  rw [h, neg_one_pow_index_eq_prod he hen]
  have hdiag : (Matrix.of fun i j ↦ metricForm (e j) (e i)) =
      Matrix.diagonal fun i ↦ pseudoInner ℝ (e i) (e i) := by
    ext i j
    rw [Matrix.of_apply]
    rcases eq_or_ne i j with rfl | hij
    · rw [Matrix.diagonal_apply_eq, metricForm_apply]
    · rw [Matrix.diagonal_apply_ne _ hij, he (Ne.symm hij)]
  rw [hdiag, Matrix.det_diagonal]

end Volume

/-- For the pseudo-inner product induced by a real inner product, the metric volume form is
Mathlib's oriented volume form. Both orientations are covered even in dimension zero. -/
theorem toAlternatingMap_volumeForm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (o : Orientation ℝ V (Fin (finrank ℝ V))) :
    letI : Fact (finrank ℝ V = finrank ℝ V) := ⟨rfl⟩
    (volumeForm o).toAlternatingMap = o.volumeForm := by
  let : Fact (finrank ℝ V = finrank ℝ V) := ⟨rfl⟩
  let b := stdOrthonormalBasis ℝ V
  have hb : metricForm.IsOrthoᵢ b.toBasis := LinearMap.isOrthoᵢ_def.2 fun i j hij ↦ by
    rw [metricForm_apply, pseudoInner_eq_inner, OrthonormalBasis.coe_toBasis,
      b.orthonormal.inner_eq_zero hij]
  have hn (i) : |pseudoInner ℝ (b.toBasis i) (b.toBasis i)| = 1 := by
    rw [pseudoInner_eq_inner, OrthonormalBasis.coe_toBasis, real_inner_self_eq_norm_sq,
      b.orthonormal.1 i, one_pow, abs_one]
  rw [AlternatingMap.eq_smul_basis_det b.toBasis (volumeForm o).toAlternatingMap]
  by_cases ho : b.toBasis.orientation = o
  · rw [o.volumeForm_robust b ho, ContinuousAlternatingMap.coe_toAlternatingMap,
      volumeForm_apply_of_isOrthoᵢ o hb hn ho, one_smul]
  · rw [o.volumeForm_robust_neg b ho, (b.toBasis.orientation_ne_iff_eq_neg o).1 (Ne.symm ho),
      volumeForm_neg, ContinuousAlternatingMap.coe_toAlternatingMap,
      ContinuousAlternatingMap.neg_apply, volumeForm_apply_of_isOrthoᵢ _ hb hn rfl]
    ext v
    rw [_root_.smul_apply, smul_eq_mul, neg_one_mul, _root_.neg_apply]

end PseudoInnerProductSpace

namespace ContinuousAlternatingMap

open PseudoInnerProductSpace

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [FiniteDimensional ℝ E] [PseudoInnerProductSpace ℝ E] [AddCommGroup F]
  [Module ℝ F] [TopologicalSpace F] {k l : ℕ}

variable (E) in
/-- Mathlib's Hodge star on multivectors for the metric and the metric volume, from `⋀^l E` to
`⋀^k E`. -/
abbrev hodgeStarMultivector (o : Orientation ℝ E (Fin (finrank ℝ E)))
    (hkl : l + k = finrank ℝ E) : ⋀[ℝ]^l E ≃ₗ[ℝ] ⋀[ℝ]^k E :=
  exteriorPower.hodgeStar metricForm bijective_metricForm (volumeEquiv o) hkl

/-- Reversing the orientation negates the Hodge star on multivectors. -/
@[simp]
theorem hodgeStarMultivector_neg_orientation (o : Orientation ℝ E (Fin (finrank ℝ E)))
    (hkl : l + k = finrank ℝ E) (x : ⋀[ℝ]^l E) :
    hodgeStarMultivector E (-o) hkl x = -hodgeStarMultivector E o hkl x := by
  apply (metricForm.bijective_exteriorPower k bijective_metricForm).injective
  rw [map_neg, hodgeStarMultivector, hodgeStarMultivector,
    exteriorPower_hodgeStar_eq_wedgePairing, exteriorPower_hodgeStar_eq_wedgePairing,
    wedgePairing_eq_apply_topVector_smul _ _ (Module.finBasis ℝ E),
    wedgePairing_eq_apply_topVector_smul _ _ (Module.finBasis ℝ E),
    volumeEquiv_neg_apply, LinearMap.smul_apply, LinearMap.smul_apply, _root_.neg_smul]

/-- The alternating map `w ↦ (-1)^(k l) β̃(★(w₁ ∧ ⋯ ∧ w_l))`, before continuity. -/
def hodgeStarAlternating (o : Orientation ℝ E (Fin (finrank ℝ E)))
    (hkl : l + k = finrank ℝ E) (β : E [⋀^Fin k]→L[ℝ] F) : E [⋀^Fin l]→ₗ[ℝ] F :=
  ((-1 : ℝ) ^ (k * l) • (alternatingMapLinearEquiv β.toAlternatingMap ∘ₗ
    (hodgeStarMultivector E o hkl).toLinearMap)).compAlternatingMap (ιMulti ℝ l)

theorem hodgeStarAlternating_apply (o : Orientation ℝ E (Fin (finrank ℝ E)))
    (hkl : l + k = finrank ℝ E) (β : E [⋀^Fin k]→L[ℝ] F) (w : Fin l → E) :
    hodgeStarAlternating o hkl β w = (-1 : ℝ) ^ (k * l) •
      alternatingMapLinearEquiv β.toAlternatingMap (hodgeStarMultivector E o hkl (ιMulti ℝ l w)) :=
  rfl

/-- The Hodge star of a form in a basis: `⋆β = ∑ₛ γₛ β(b_s)` over increasing index tuples `s`,
with scalar forms `γₛ` that do not depend on `β`. It makes `β ↦ ⋆β` continuous. -/
theorem hodgeStarAlternating_eq_sum (o : Orientation ℝ E (Fin (finrank ℝ E)))
    (hkl : l + k = finrank ℝ E) (β : E [⋀^Fin k]→L[ℝ] F) (w : Fin l → E) :
    hodgeStarAlternating o hkl β w =
      ∑ s : Set.powersetCard (Fin (finrank ℝ E)) k,
        ((-1 : ℝ) ^ (k * l) * ((Module.finBasis ℝ E).exteriorPower k).coord s
          (hodgeStarMultivector E o hkl (ιMulti ℝ l w))) •
          β (Module.finBasis ℝ E ∘ Set.powersetCard.ofFinEmbEquiv.symm s) := by
  set B := (Module.finBasis ℝ E).exteriorPower k
  rw [hodgeStarAlternating_apply]
  conv_lhs => rw [← B.sum_repr (hodgeStarMultivector E o hkl (ιMulti ℝ l w))]
  rw [_root_.map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_smul, smul_smul, B.coord_apply, basis_apply, ιMulti_family,
    alternatingMapLinearEquiv_apply_ιMulti]
  rfl

variable [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]

/-- **The Hodge star of `F`-valued forms**, `k`-forms to `l`-forms for `l + k = m`, in every
signature: `(⋆β)(w) = (-1)^(k l) β̃(★(w₁ ∧ ⋯ ∧ w_l))` (`hodgeStar_apply`), the transpose of
Mathlib's Hodge star on multivectors for the metric and the metric volume of `o`. -/
def hodgeStar (o : Orientation ℝ E (Fin (finrank ℝ E))) (hkl : l + k = finrank ℝ E) :
    (E [⋀^Fin k]→L[ℝ] F) →L[ℝ] E [⋀^Fin l]→L[ℝ] F :=
  haveI := t2Space_of_pseudoInner ℝ E
  { toFun := fun β ↦ (hodgeStarAlternating o hkl β).toContinuousAlternatingMap
    map_add' := fun β γ ↦ by
      ext w
      simp [hodgeStarAlternating_apply, smul_add]
    map_smul' := fun c β ↦ by
      ext w
      simp only [AlternatingMap.coe_toContinuousAlternatingMap, hodgeStarAlternating_apply,
        toAlternatingMap_smul, map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_apply]
      rw [smul_comm]
    cont := by
      set b := Module.finBasis ℝ E
      let γ (s : Set.powersetCard (Fin (finrank ℝ E)) k) : E [⋀^Fin l]→L[ℝ] ℝ :=
        (((-1 : ℝ) ^ (k * l) • ((b.exteriorPower k).coord s ∘ₗ
            (hodgeStarMultivector E o hkl).toLinearMap)).compAlternatingMap
          (ιMulti ℝ l)).toContinuousAlternatingMap
      have hfun : (fun β : E [⋀^Fin k]→L[ℝ] F ↦
          (hodgeStarAlternating o hkl β).toContinuousAlternatingMap) = fun β ↦
          ∑ s, (γ s).smulRight (β (b ∘ Set.powersetCard.ofFinEmbEquiv.symm s)) := by
        funext β
        ext w
        rw [AlternatingMap.coe_toContinuousAlternatingMap, hodgeStarAlternating_eq_sum, sum_apply]
        rfl
      rw [hfun]
      exact continuous_finsetSum _ fun s _ ↦
        (γ s).continuous_smulRight.comp (apply ℝ E F _).continuous }

theorem hodgeStar_apply (o : Orientation ℝ E (Fin (finrank ℝ E))) (hkl : l + k = finrank ℝ E)
    (β : E [⋀^Fin k]→L[ℝ] F) (w : Fin l → E) :
    hodgeStar o hkl β w = (-1 : ℝ) ^ (k * l) •
      alternatingMapLinearEquiv β.toAlternatingMap (hodgeStarMultivector E o hkl (ιMulti ℝ l w)) :=
  rfl

/-- Reversing the orientation negates the Hodge star in every signature. -/
@[simp]
theorem hodgeStar_neg_orientation (o : Orientation ℝ E (Fin (finrank ℝ E)))
    (hkl : l + k = finrank ℝ E) :
    hodgeStar (F := F) (-o) hkl = -hodgeStar o hkl := by
  ext β w
  rw [hodgeStar_apply, hodgeStarMultivector_neg_orientation, map_neg, smul_neg,
    _root_.neg_apply, neg_apply, hodgeStar_apply]

section Values

variable {G : Type*} [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [ContinuousSMul ℝ G]

/-- **The star commutes with maps of the values**: `⋆(q ∘ β) = q ∘ ⋆β`. -/
theorem hodgeStar_compContinuousAlternatingMap (o : Orientation ℝ E (Fin (finrank ℝ E)))
    (hkl : l + k = finrank ℝ E) (q : F →L[ℝ] G) (β : E [⋀^Fin k]→L[ℝ] F) :
    hodgeStar o hkl (q.compContinuousAlternatingMap β) =
      q.compContinuousAlternatingMap (hodgeStar o hkl β) := by
  ext w
  rw [hodgeStar_apply, ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
    hodgeStar_apply, map_smul]
  congr 1
  exact LinearMap.congr_fun (alternatingMapLinearEquiv_comp (q : F →ₗ[ℝ] G) β.toAlternatingMap) _

end Values

/-- The Hodge star of a form, read on `⋀^l E`, is the transpose of the Hodge star of
multivectors. -/
theorem alternatingMapLinearEquiv_hodgeStar (o : Orientation ℝ E (Fin (finrank ℝ E)))
    (hkl : l + k = finrank ℝ E) (β : E [⋀^Fin k]→L[ℝ] F) :
    alternatingMapLinearEquiv (hodgeStar o hkl β).toAlternatingMap =
      (-1 : ℝ) ^ (k * l) • (alternatingMapLinearEquiv β.toAlternatingMap ∘ₗ
        (hodgeStarMultivector E o hkl).toLinearMap) := by
  refine exteriorPower.linearMap_ext ?_
  rw [alternatingMapLinearEquiv_comp_ιMulti]
  rfl

/-- **`⋆⋆ = (-1)^(k l + s)`** on `k`-forms, `s` the index of the metric. -/
theorem hodgeStar_hodgeStar (o : Orientation ℝ E (Fin (finrank ℝ E)))
    (hkl : l + k = finrank ℝ E) (β : E [⋀^Fin k]→L[ℝ] F) :
    hodgeStar o (l := k) (by omega) (hodgeStar o hkl β) =
      (-1 : ℝ) ^ (k * l + index E) • β := by
  have hlk : k + l = finrank ℝ E := by omega
  have hinv (x : ⋀[ℝ]^k E) : hodgeStarMultivector E o hkl (hodgeStarMultivector E o hlk x) =
      ((-1 : ℝ) ^ index E * (-1 : ℝ) ^ (k * l)) • x := by
    have h := exteriorPower.discr_smul_hodgeStar_hodgeStar metricForm bijective_metricForm
      (volumeEquiv o) hlk (LinearMap.BilinForm.isSymm_iff.1 toBilinForm_isSymm) hkl x
    rw [discr_volumeEquiv] at h
    rw [mul_smul, ← h, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  have h2 : (-1 : ℝ) ^ (l * k) * (-1) ^ (k * l) = 1 := by
    rw [Nat.mul_comm l k, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  ext w
  rw [hodgeStar_apply, alternatingMapLinearEquiv_hodgeStar, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hinv, map_smul,
    alternatingMapLinearEquiv_apply_ιMulti, smul_apply, smul_smul, smul_smul]
  congr 1
  rw [← mul_assoc, h2, one_mul, pow_add, mul_comm]

/-- The Hodge star as a continuous linear equivalence, with inverse the complementary star
times `(-1)^(k l + s)`. The coefficient space need not be complete. -/
def hodgeStarEquiv (o : Orientation ℝ E (Fin (finrank ℝ E))) (hkl : l + k = finrank ℝ E) :
    (E [⋀^Fin k]→L[ℝ] F) ≃L[ℝ] E [⋀^Fin l]→L[ℝ] F := by
  have hlk : k + l = finrank ℝ E := by omega
  have hc : (-1 : ℝ) ^ (k * l + index E) * (-1) ^ (k * l + index E) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  exact .equivOfInverse (hodgeStar o hkl) ((-1 : ℝ) ^ (k * l + index E) • hodgeStar o hlk)
    (fun β ↦ by rw [_root_.smul_apply, hodgeStar_hodgeStar, smul_smul, hc, one_smul])
    (fun γ ↦ by
      rw [_root_.smul_apply, map_smul, hodgeStar_hodgeStar, smul_smul, Nat.mul_comm l k, hc,
        one_smul])

/-- The forward map of the Hodge equivalence is the Hodge star. -/
@[simp]
theorem hodgeStarEquiv_apply (o : Orientation ℝ E (Fin (finrank ℝ E)))
    (hkl : l + k = finrank ℝ E) (β : E [⋀^Fin k]→L[ℝ] F) :
    hodgeStarEquiv o hkl β = hodgeStar o hkl β :=
  rfl

/-- The inverse Hodge star in terms of the complementary star and the index. -/
@[simp]
theorem hodgeStarEquiv_symm_apply (o : Orientation ℝ E (Fin (finrank ℝ E)))
    (hkl : l + k = finrank ℝ E) (γ : E [⋀^Fin l]→L[ℝ] F) :
    (hodgeStarEquiv o hkl).symm γ =
      (-1 : ℝ) ^ (k * l + index E) • hodgeStar o (l := k) (by omega) γ :=
  rfl

/-! ### The star of a function -/

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [FiniteDimensional ℝ E]
  [PseudoInnerProductSpace ℝ E] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] in
/-- A `0`-form read on `⋀⁰ E` is its value scaled by the degree-zero coordinate. -/
theorem alternatingMapLinearEquiv_fin_zero (β : E [⋀^Fin 0]→L[ℝ] F) (y : ⋀[ℝ]^0 E) :
    alternatingMapLinearEquiv β.toAlternatingMap y = zeroEquiv ℝ E y • β 0 := by
  obtain ⟨r, rfl⟩ := (zeroEquiv ℝ E).symm.surjective y
  rw [LinearEquiv.apply_symm_apply, zeroEquiv_symm_apply, map_smul,
    alternatingMapLinearEquiv_apply_ιMulti]
  exact congrArg (r • ·) (congrArg β (Subsingleton.elim _ _))

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [FiniteDimensional ℝ E] in
/-- The induced form in degree zero is the degree-zero coordinate. -/
theorem exteriorPower_metricForm_zero_ιMulti (y : ⋀[ℝ]^0 E) (v : Fin 0 → E) :
    (metricForm (V := E)).exteriorPower 0 y (ιMulti ℝ 0 v) = zeroEquiv ℝ E y := by
  obtain ⟨r, rfl⟩ := (zeroEquiv ℝ E).symm.surjective y
  rw [LinearEquiv.apply_symm_apply, zeroEquiv_symm_apply, map_smul, LinearMap.smul_apply,
    LinearMap.BilinForm.bilinForm_ιMulti_ιMulti, Matrix.det_isEmpty, smul_eq_mul, mul_one]

/-- The Hodge dual of a top multivector has degree-zero coordinate its metric volume. -/
theorem zeroEquiv_hodgeStarMultivector (o : Orientation ℝ E (Fin (finrank ℝ E)))
    (hkl : finrank ℝ E + 0 = finrank ℝ E) (w : Fin (finrank ℝ E) → E) :
    zeroEquiv ℝ E (hodgeStarMultivector E o hkl (ιMulti ℝ _ w)) = volumeForm o w := by
  have h := LinearMap.congr_fun (exteriorPower_hodgeStar_eq_wedgePairing metricForm
    bijective_metricForm (volumeEquiv o) hkl (ιMulti ℝ _ w)) (ιMulti ℝ 0 ![])
  have hcoe : ((exteriorPower.wedge ℝ E (finrank ℝ E) 0 (ιMulti ℝ _ w) (ιMulti ℝ 0 ![]) :
      ⋀[ℝ]^(finrank ℝ E + 0) E) : ExteriorAlgebra ℝ E) =
        ((ιMulti ℝ (finrank ℝ E) w : ⋀[ℝ]^(finrank ℝ E) E) : ExteriorAlgebra ℝ E) := by
    simp only [DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul, ιMulti_apply_coe,
      ExteriorAlgebra.ιMulti_zero_apply, mul_one]
  simp only [wedgePairing, LinearMap.compr₂_apply] at h
  rw [apply_eqRec_of_coe_eq hkl (volumeEquiv o : ⋀[ℝ]^(finrank ℝ E) E →ₗ[ℝ] ℝ) hcoe,
    LinearEquiv.coe_coe, volumeEquiv_ιMulti, exteriorPower_metricForm_zero_ιMulti] at h
  exact h

/-- **The Hodge star of a function** is the function times the metric volume: `⋆1 = vol`. -/
theorem hodgeStar_fin_zero (o : Orientation ℝ E (Fin (finrank ℝ E)))
    (hkl : finrank ℝ E + 0 = finrank ℝ E) (β : E [⋀^Fin 0]→L[ℝ] F) :
    hodgeStar o hkl β = (volumeForm o).smulRight (β 0) := by
  ext w
  rw [hodgeStar_apply, alternatingMapLinearEquiv_fin_zero, zeroEquiv_hodgeStarMultivector,
    smulRight_apply, Nat.zero_mul, pow_zero, one_smul]

/-- **The star of a function** in degree `l` with `l + 0 = m`: the function times the metric
volume form, reindexed to `Fin l` (`hodgeStar_fin_zero` at `l = m`). -/
theorem hodgeStar_constOfIsEmpty (o : Orientation ℝ E (Fin (finrank ℝ E)))
    (hl : l + 0 = finrank ℝ E) (c : F) :
    hodgeStar o hl (constOfIsEmpty ℝ E (Fin 0) c) =
      ((volumeForm o).domDomCongr (finCongr hl.symm)).smulRight c := by
  have h : l = finrank ℝ E := hl
  subst h
  ext v
  rw [hodgeStar_fin_zero]
  rfl

end ContinuousAlternatingMap
