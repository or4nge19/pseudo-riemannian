/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.InnerProductSpace.Orientation
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo.MetricPairing
public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo.MetricTrace
public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo.Rescale
public import PseudoRiemannian.ToMathlib.Analysis.Normed.Module.Alternating.DomCoprod
public import PseudoRiemannian.ToMathlib.LinearAlgebra.BilinearForm.DualBasis
public import PseudoRiemannian.ToMathlib.LinearAlgebra.ExteriorPower.Basis
public import PseudoRiemannian.ToMathlib.LinearAlgebra.ExteriorPower.Contraction
public import PseudoRiemannian.ToMathlib.LinearAlgebra.ExteriorPower.HodgeStar
public import PseudoRiemannian.ToMathlib.LinearAlgebra.ExteriorPower.Map
public import PseudoRiemannian.ToMathlib.Topology.Algebra.Module.Alternating.Determinant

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
(`hodgeStar_apply`). The sign gives the usual convention `α ∧ ⋆β = ⟪α, β⟫ vol` for forms with
values paired by any continuous bilinear map (`wedgeCLM_hodgeStar`; `⋆dx = dy` on the oriented
Euclidean plane), with `⋆1 = vol` (`hodgeStar_fin_zero`) and `⟪vol, vol⟫ = (-1)^s`
(`metricPairing_volumeForm`). It inherits from Mathlib's involution
(ported in `PseudoRiemannian.ToMathlib.LinearAlgebra.ExteriorPower.HodgeStar`)
`⋆⋆ = (-1)^(k l + s)` (`hodgeStar_hodgeStar`), and from Mathlib's isometry
`⟪⋆α, ⋆β⟫ = (-1)^s ⟪α, β⟫` for the metric pairing of forms (`metricPairing_hodgeStar`), through
the pairing in any basis of `⋀ⁿ E` against its dual basis (`metricPairing_eq_sum_dualBasis`).
Insertion of a vector into a Hodge dual is the dual of the wedge with its metric covector,
`ι_v ⋆α = (-1)^k ⋆(v♭ ∧ α)` for a `k`-form `α` (`curryLeft_hodgeStar`), from the interior product
on exterior powers (`exteriorPower.contractLeft_hodgeStar`).

**Naturality.** A linear isometric equivalence `e : E₁ ≃L[ℝ] E₂`, `⟪e v, e w⟫ = ⟪v, w⟫`, carries
the volume and the star of `o` to those of the transported orientation (`volumeForm_map`,
`hodgeStarMultivector_map`, `hodgeStar_map`, in the shape of Mathlib's
`Orientation.volumeForm_map`);
reversing the orientation reverses the star (`hodgeStar_map_of_eq_neg`). The star commutes with
maps of the values (`hodgeStar_compContinuousAlternatingMap`).

**Two metrics on one space.** If `g(v, w) = g₀(R v, w)` and `g(S v, w) = g₀(v, w)`, that is
`R = ♯₀ ∘ ♭_g` and `S = R⁻¹`, then `vol_g = √|det R| vol_{g₀}` and `⋆_g β = √|det R| ⋆_{g₀}(β ∘ S)`
for one orientation (`volumeForm_eq_sqrt_abs_det_smul`, `hodgeStar_eq_sqrt_abs_det_smul_comp`).
The sign of `det R` is that of `(-1)^(s - s₀)` and does not enter. The rescaled metric `c g` is the
case `R = c`, `S = c⁻¹` (`volumeForm_rescale`, `hodgeStar_rescale`).

## Main definitions

* `PseudoInnerProductSpace.volumeForm o`, `PseudoInnerProductSpace.volumeEquiv o`: the metric
  volume form and the volume on the top exterior power.
* `AlternatingMap.toContinuousAlternatingMap`: an alternating map on a finite-dimensional space
  as a continuous one.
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
* `ContinuousAlternatingMap.hodgeStar_neg_orientation` describes reversal of orientation.
* `PseudoInnerProductSpace.discr_volumeEquiv`: the discriminant is `(-1)^s`.
* `ContinuousAlternatingMap.hodgeStar_hodgeStar`: `⋆⋆ = (-1)^(k l + s)`.
* `ContinuousAlternatingMap.metricPairing_eq_sum_dualBasis`: the pairing of `n`-forms is the
  contraction against the bilinear form the metric induces on `⋀ⁿ E`, in any basis.
* `ContinuousAlternatingMap.metricPairing_hodgeStar`: `⟪⋆α, ⋆β⟫ = (-1)^s ⟪α, β⟫`.
* `ContinuousAlternatingMap.alternatingMapLinearEquiv_alternatizeUncurryFin_smulRight`: the wedge
  `θ ∧ α` of a linear form with a form is the transpose of the interior product `ι_θ`.
* `ContinuousAlternatingMap.curryLeft_hodgeStar`: `ι_v ⋆α = (-1)^k ⋆(v♭ ∧ α)` for a `k`-form `α`.
* `ContinuousAlternatingMap.hodgeStar_fin_zero`, `wedgeCLM_hodgeStar`, `metricPairing_volumeForm`:
  `⋆1 = vol`, `α ∧ ⋆β = ⟪α, β⟫ vol` and `⟪vol, vol⟫ = (-1)^s`.
* `PseudoInnerProductSpace.volumeForm_map`, `ContinuousAlternatingMap.hodgeStarMultivector_map`,
  `ContinuousAlternatingMap.hodgeStar_map`: naturality under linear isometric equivalences.
* `PseudoInnerProductSpace.volumeForm_eq_sqrt_abs_det_smul`,
  `ContinuousAlternatingMap.hodgeStar_eq_sqrt_abs_det_smul_comp`: two metrics on one space.

## Implementation notes

Mathlib's `exteriorPower.hodgeStar` works for any bijective bilinear form, so it applies to the
metric of any signature; this file only supplies the metric volume and transports the star to
continuous alternating maps, instead of building a second Hodge star. The volume form is the
oriented reading of the one metric density, so it chooses no basis; pseudo-orthonormal bases occur
in proofs only. Beats Mathlib (whose Hodge star at this pin acts on multivectors and takes the
volume as data) and the frame-based stars of the physics libraries by a frame-free,
orientation-only star on vector-valued forms in every signature.

## References

* N. Bourbaki, *Algèbre*, Chapitre III, §11, no. 11, Propositions 12 and 13 (the isomorphisms
  `⋀^p → ⋀^{n-p}` and their naturality up to the determinant).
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

namespace AlternatingMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- On a finite-dimensional space every alternating map is continuous: it is the sum of its values
on increasing basis tuples times the minors of the coordinates
(`AlternatingMap.apply_eq_sum_det_smul`). -/
theorem continuous_of_finiteDimensional (f : E [⋀^Fin n]→ₗ[ℝ] F) : Continuous f := by
  set b := Module.finBasis ℝ E
  have heq : ⇑f = fun v ↦ ∑ s : Set.powersetCard (Fin (finrank ℝ E)) n,
      (Matrix.of fun i j ↦ b.coord (Set.powersetCard.ofFinEmbEquiv.symm s j) (v i)).det •
        f (b ∘ Set.powersetCard.ofFinEmbEquiv.symm s) :=
    funext fun v ↦ f.apply_eq_sum_det_smul b v
  rw [heq]
  refine continuous_finsetSum _ fun s _ ↦ Continuous.smul ?_ continuous_const
  refine Continuous.matrix_det (continuous_matrix fun i j ↦ ?_)
  exact (LinearMap.continuous_of_finiteDimensional
    (b.coord (Set.powersetCard.ofFinEmbEquiv.symm s j))).comp
    (continuous_apply (A := fun _ : Fin n ↦ E) i)

/-- An alternating map on a finite-dimensional space, as a continuous alternating map. -/
def toContinuousAlternatingMap (f : E [⋀^Fin n]→ₗ[ℝ] F) : E [⋀^Fin n]→L[ℝ] F :=
  { f with cont := f.continuous_of_finiteDimensional }

@[simp]
theorem coe_toContinuousAlternatingMap (f : E [⋀^Fin n]→ₗ[ℝ] F) :
    ⇑f.toContinuousAlternatingMap = ⇑f :=
  rfl

@[simp]
theorem toAlternatingMap_toContinuousAlternatingMap (f : E [⋀^Fin n]→ₗ[ℝ] F) :
    f.toContinuousAlternatingMap.toAlternatingMap = f :=
  rfl

end AlternatingMap

namespace PseudoInnerProductSpace

section Volume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoInnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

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

/-- The metric volume form of an oriented pseudo-inner product space, in every signature: the top
form whose density against `o` is the metric volume density `b ↦ √|det ⟪bᵢ, bⱼ⟫|`
(`ofOrientation_volumeForm`), the inverse of `Module.Density.orientationEquiv o` at
`Module.Density.ofBilin metricForm`. It is `1` on every positively oriented pseudo-orthonormal
basis (`volumeForm_apply_of_isOrthoᵢ`). -/
def volumeForm (o : Orientation ℝ E (Fin (finrank ℝ E))) : E [⋀^Fin (finrank ℝ E)]→L[ℝ] ℝ :=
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

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoInnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {k l : ℕ}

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

/-- **The Hodge star of `F`-valued forms**, `k`-forms to `l`-forms for `l + k = m`, in every
signature: `(⋆β)(w) = (-1)^(k l) β̃(★(w₁ ∧ ⋯ ∧ w_l))` (`hodgeStar_apply`), the transpose of
Mathlib's Hodge star on multivectors for the metric and the metric volume of `o`. -/
def hodgeStar (o : Orientation ℝ E (Fin (finrank ℝ E))) (hkl : l + k = finrank ℝ E) :
    (E [⋀^Fin k]→L[ℝ] F) →L[ℝ] E [⋀^Fin l]→L[ℝ] F where
  toFun β := (hodgeStarAlternating o hkl β).toContinuousAlternatingMap
  map_add' β γ := by
    ext w
    simp [hodgeStarAlternating_apply, smul_add]
  map_smul' c β := by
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
    refine continuous_finsetSum _ fun s _ ↦ ?_
    have hsmul : Continuous fun z : F ↦ (γ s).smulRight z :=
      isEmbedding_toContinuousMultilinearMap.continuous_iff.2
        (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin l ↦ E) F
          (γ s).toContinuousMultilinearMap).continuous
    exact hsmul.comp (apply ℝ E F _).continuous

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

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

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

/-! ### The Hodge star is an isometry up to the sign `(-1)^s` -/

section Pairing

variable {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H]
  [NormedSpace ℝ H] (B : F →L[ℝ] G →L[ℝ] H)

open Set.powersetCard in
/-- The pairing of forms over increasing tuples of a basis `bᵢ` with metric dual basis `bⁱ`:
`⟪α, β⟫ₙ = ∑_{i₁ < ⋯ < iₙ} B(α(b_{i₁}, …, b_{iₙ}), β(b^{i₁}, …, b^{iₙ}))`. -/
theorem metricPairing_eq_sum_powersetCard {ι : Type*} [LinearOrder ι] [Fintype ι]
    (b : Basis ι ℝ E) (n : ℕ) (α : E [⋀^Fin n]→L[ℝ] F) (β : E [⋀^Fin n]→L[ℝ] G) :
    metricPairing B n α β = ∑ s : Set.powersetCard ι n, B (α (b ∘ ofFinEmbEquiv.symm s))
      (β (metricForm.dualBasis toBilinForm_nondegenerate b ∘ ofFinEmbEquiv.symm s)) := by
  have h : ∑ I : Fin n → ι,
      B (α (b ∘ I)) (β (metricForm.dualBasis toBilinForm_nondegenerate b ∘ I)) =
        (n.factorial : ℝ) • ∑ s : Set.powersetCard ι n, B (α (b ∘ ofFinEmbEquiv.symm s))
          (β (metricForm.dualBasis toBilinForm_nondegenerate b ∘ ofFinEmbEquiv.symm s)) := by
    rw [Nat.cast_smul_eq_nsmul]
    exact AlternatingMap.sum_apply_comp_apply_comp
      (metricForm.dualBasis toBilinForm_nondegenerate b) (ContinuousLinearMap.toLinearMap₁₂ B)
      α.toAlternatingMap β.toAlternatingMap b
  rw [metricPairing_eq_sum B b, h, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero), one_smul]

/-- **The pairing of forms in any basis `xₛ` of `⋀ⁿ E`**: `⟪α, β⟫ₙ = ∑ₛ B(α̃ xₛ, β̃ xˢ)`, with `xˢ`
the dual basis for the bilinear form the metric induces on `⋀ⁿ E` and `α̃` the form `α` read on
`⋀ⁿ E`. -/
theorem metricPairing_eq_sum_dualBasis {S : Type*} [Fintype S] [DecidableEq S] (n : ℕ)
    (x : Basis S ℝ (⋀[ℝ]^n E)) (α : E [⋀^Fin n]→L[ℝ] F) (β : E [⋀^Fin n]→L[ℝ] G) :
    metricPairing B n α β = ∑ s, B (alternatingMapLinearEquiv α.toAlternatingMap (x s))
      (alternatingMapLinearEquiv β.toAlternatingMap
        ((metricForm.exteriorPower n).dualBasis (nondegenerate_exteriorPower_metricForm n) x
          s)) := by
  set b := Module.finBasis ℝ E
  set c := metricForm.dualBasis toBilinForm_nondegenerate b
  have hcb (i : Fin (finrank ℝ E)) : metricForm (c i) = b.dualBasis i := b.ext fun j ↦ by
    rw [LinearMap.BilinForm.apply_dualBasis_left, Basis.dualBasis_apply_self]
  have hc : (metricForm.exteriorPower n).dualBasis (nondegenerate_exteriorPower_metricForm n)
      (b.exteriorPower n) = c.exteriorPower n := by
    refine DFunLike.coe_injective ((LinearMap.BilinForm.dualBasis_eq_iff _ _ _).2 fun s t ↦ ?_)
    rw [LinearMap.BilinForm.exteriorPower_apply_basis_exteriorPower _ n b c hcb,
      Basis.dualBasis_apply_self]
  refine Eq.trans ?_ (LinearMap.BilinForm.sum_apply_dualBasis_eq
    (nondegenerate_exteriorPower_metricForm n) ((ContinuousLinearMap.toLinearMap₁₂ B).compl₁₂
      (alternatingMapLinearEquiv α.toAlternatingMap)
      (alternatingMapLinearEquiv β.toAlternatingMap)) (b.exteriorPower n) x)
  rw [hc, metricPairing_eq_sum_powersetCard B b]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [LinearMap.compl₁₂_apply, basis_apply, basis_apply, ιMulti_family, ιMulti_family,
    alternatingMapLinearEquiv_apply_ιMulti, alternatingMapLinearEquiv_apply_ιMulti]
  rfl

/-- **The Hodge star is an isometry up to the sign `(-1)^s`** of the metric, `s` its index:
`⟪⋆α, ⋆β⟫ = (-1)^s ⟪α, β⟫`, from Mathlib's `B.discr vol * B(★x, ★y) = B(x, y)` on multivectors. -/
theorem metricPairing_hodgeStar (o : Orientation ℝ E (Fin (finrank ℝ E)))
    (hkl : l + k = finrank ℝ E) (α : E [⋀^Fin k]→L[ℝ] F) (β : E [⋀^Fin k]→L[ℝ] G) :
    metricPairing B l (hodgeStar o hkl α) (hodgeStar o hkl β) =
      (-1 : ℝ) ^ index E • metricPairing B k α β := by
  set y := Module.finBasis ℝ (⋀[ℝ]^k E)
  set x := y.map (hodgeStarMultivector E o hkl).symm
  have hx (t : Fin (finrank ℝ (⋀[ℝ]^k E))) : hodgeStarMultivector E o hkl (x t) = y t := by
    rw [Basis.map_apply, LinearEquiv.apply_symm_apply]
  have hiso (u v : ⋀[ℝ]^l E) : (-1 : ℝ) ^ index E * metricForm.exteriorPower k
      (hodgeStarMultivector E o hkl u) (hodgeStarMultivector E o hkl v) =
        metricForm.exteriorPower l u v := by
    rw [← discr_volumeEquiv o]
    exact exteriorPower.discr_mul_exteriorPower_hodgeStar_hodgeStar metricForm bijective_metricForm
      (volumeEquiv o) hkl u v
  have hdual : (metricForm.exteriorPower k).dualBasis (nondegenerate_exteriorPower_metricForm k) y =
      fun t ↦ (-1 : ℝ) ^ index E • hodgeStarMultivector E o hkl
        ((metricForm.exteriorPower l).dualBasis (nondegenerate_exteriorPower_metricForm l) x
          t) := by
    rw [LinearMap.BilinForm.dualBasis_eq_iff]
    intro i j
    rw [← hx j, map_smul, LinearMap.smul_apply, smul_eq_mul, hiso,
      LinearMap.BilinForm.apply_dualBasis_left]
  have hd : (-1 : ℝ) ^ index E * (-1) ^ index E = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hkl2 : (-1 : ℝ) ^ (k * l) * (-1) ^ (k * l) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [metricPairing_eq_sum_dualBasis B l x, metricPairing_eq_sum_dualBasis B k y, hdual,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [alternatingMapLinearEquiv_hodgeStar, alternatingMapLinearEquiv_hodgeStar]
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, hx, map_smul,
    _root_.smul_apply, smul_smul, hd, hkl2, one_smul]

end Pairing

/-! ### The Hodge star and insertion -/

section Insertion

/-- **The wedge of a linear form with a form is the transpose of the interior product**:
`θ ∧ α = alternatizeUncurryFin (θ.smulRight α)`, read on `⋀^(n+1) E`, is `α` read on `⋀^n E`
after `ι_θ`. It holds over any nontrivially normed field and lives here, beside its consumer. -/
theorem alternatingMapLinearEquiv_alternatizeUncurryFin_smulRight {𝕜 E' F' : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F']
    [NormedSpace 𝕜 F'] {n : ℕ} (θ : E' →L[𝕜] 𝕜) (α : E' [⋀^Fin n]→L[𝕜] F') :
    alternatingMapLinearEquiv (alternatizeUncurryFin (θ.smulRight α)).toAlternatingMap =
      alternatingMapLinearEquiv α.toAlternatingMap ∘ₗ contractLeft n (θ : E' →ₗ[𝕜] 𝕜) := by
  rw [toAlternatingMap_alternatizeUncurryFin,
    ← exteriorPower.alternatingMapLinearEquiv_alternatizeUncurryFin_smulRight]
  rfl

/-- **Insertion into a Hodge dual**: `ι_v ⋆α = (-1)^k ⋆(v♭ ∧ α)` for a `k`-form `α`, in every
signature, where `ι_v` is `curryLeft v` and `v♭ ∧ α = alternatizeUncurryFin (v♭.smulRight α)`
(the wedge of `ContinuousAlternatingMap.domCoprodCLM_ofSubsingleton_lsmul`). -/
theorem curryLeft_hodgeStar (o : Orientation ℝ E (Fin (finrank ℝ E))) {j k : ℕ}
    (hkl : j + 1 + k = finrank ℝ E) (α : E [⋀^Fin k]→L[ℝ] F) (v : E) :
    (hodgeStar o hkl α).curryLeft v =
      (-1 : ℝ) ^ k • hodgeStar o (l := j) (by omega)
        (alternatizeUncurryFin ((flatEquiv ℝ E v).smulRight α)) := by
  have hkl' : j + (k + 1) = finrank ℝ E := by omega
  have hflat : ((flatEquiv ℝ E v : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ) = metricForm.flip v :=
    LinearMap.ext fun u ↦ real_pseudoInner_comm u v
  have hsign : (-1 : ℝ) ^ k * (-1) ^ ((k + 1) * j) * (-1) ^ j = (-1) ^ (k * (j + 1)) := by
    rw [← pow_add, ← pow_add, (by ring : k + (k + 1) * j + j = k * (j + 1) + 2 * j), pow_add,
      pow_mul (-1 : ℝ) 2 j, neg_one_sq, one_pow, mul_one]
  ext w
  have hstar : contractLeft k (metricForm.flip v) (hodgeStarMultivector E o hkl' (ιMulti ℝ j w)) =
      (-1 : ℝ) ^ j • hodgeStarMultivector E o hkl (ιMul ℝ j v (ιMulti ℝ j w)) :=
    contractLeft_hodgeStar metricForm bijective_metricForm (volumeEquiv o) hkl' v _
  rw [curryLeft_apply_apply, hodgeStar_apply, smul_apply, hodgeStar_apply,
    alternatingMapLinearEquiv_alternatizeUncurryFin_smulRight, LinearMap.comp_apply, hflat, hstar,
    ← ιMul_ιMulti, map_smul, smul_smul, smul_smul, hsign]

end Insertion

/-! ### The star of a function and the wedge with a star -/

section Wedge

variable {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H]
  [NormedSpace ℝ H] {n : ℕ}

omit [PseudoInnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A `0`-form read on `⋀⁰ E` is its value scaled by the degree-zero coordinate. -/
theorem alternatingMapLinearEquiv_fin_zero (β : E [⋀^Fin 0]→L[ℝ] F) (y : ⋀[ℝ]^0 E) :
    alternatingMapLinearEquiv β.toAlternatingMap y = zeroEquiv ℝ E y • β 0 := by
  obtain ⟨r, rfl⟩ := (zeroEquiv ℝ E).symm.surjective y
  rw [LinearEquiv.apply_symm_apply, zeroEquiv_symm_apply, map_smul,
    alternatingMapLinearEquiv_apply_ιMulti]
  exact congrArg (r • ·) (congrArg β (Subsingleton.elim _ _))

omit [FiniteDimensional ℝ E] in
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

/-- **A covector crosses the star**: `v♭ ∧ ⋆β = (-1)^k ⋆(ι_v β)` for a `(k + 1)`-form `β`, in
every signature, where `v♭ ∧ γ` is `alternatizeUncurryFin (v♭.smulRight γ)`. -/
theorem alternatizeUncurryFin_smulRight_hodgeStar (o : Orientation ℝ E (Fin (finrank ℝ E)))
    {k l : ℕ} (hkl : l + (k + 1) = finrank ℝ E) (β : E [⋀^Fin (k + 1)]→L[ℝ] F) (v : E) :
    alternatizeUncurryFin ((flatEquiv ℝ E v).smulRight (hodgeStar o hkl β)) =
      (-1 : ℝ) ^ k • hodgeStar o (l := l + 1) (by omega) (β.curryLeft v) := by
  have h := curryLeft_hodgeStar o (j := k) (k := l) (by omega) (hodgeStar o hkl β) v
  rw [hodgeStar_hodgeStar o hkl, curryLeft_smul, _root_.smul_apply] at h
  have h2 := congrArg (hodgeStar o (l := l + 1) (k := k) (by omega)) h
  rw [map_smul, map_smul, hodgeStar_hodgeStar] at h2
  have hs : (-1 : ℝ) ^ (l + ((l + 1) * k + index E)) * (-1) ^ ((k + 1) * l + index E) =
      (-1) ^ k := by
    rw [← pow_add, (by ring : l + ((l + 1) * k + index E) + ((k + 1) * l + index E) =
      k + 2 * (l + k * l + index E)), pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  rw [← hs, mul_smul, h2, smul_smul, smul_smul, ← pow_add, ← pow_add,
    (by ring : l + ((l + 1) * k + index E) + l + ((l + 1) * k + index E) =
      2 * (l + ((l + 1) * k + index E))), pow_mul, neg_one_sq, one_pow, one_smul]

/-- A symmetric pairing of the values pairs forms symmetrically. -/
theorem metricPairing_comm {B : F →L[ℝ] F →L[ℝ] H} (hB : ∀ x y, B x y = B y x) (n : ℕ)
    (α β : E [⋀^Fin n]→L[ℝ] F) : metricPairing B n α β = metricPairing B n β α := by
  have h : B.flip = B := ContinuousLinearMap.ext fun x ↦ ContinuousLinearMap.ext fun y ↦ hB y x
  calc metricPairing B n α β = metricPairing B.flip n α β := by rw [h]
    _ = metricPairing B n β α := metricPairing_flip B n β α

/-- Pairing with the covector `u♭` evaluates at `u`: `⟪u♭, θ⟫ = θ u`. -/
theorem metricPairing_ofSubsingleton_flatEquiv (u : E) (θ : E →L[ℝ] ℝ) :
    metricPairing (ContinuousLinearMap.mul ℝ ℝ) 1
      (ofSubsingleton ℝ E ℝ (0 : Fin 1) (flatEquiv ℝ E u))
      (ofSubsingleton ℝ E ℝ (0 : Fin 1) θ) = θ u := by
  obtain ⟨w, rfl⟩ : ∃ w : E, pseudoInnerSL (𝕜 := ℝ) w = θ := ⟨sharpL E θ, pseudoInnerSL_sharpL θ⟩
  have hu : (flatEquiv ℝ E u : E →L[ℝ] ℝ) = pseudoInnerSL (𝕜 := ℝ) u :=
    ContinuousLinearMap.ext fun x ↦ flatEquiv_apply u x
  rw [hu, metricPairing_ofSubsingleton_pseudoInnerSL, pseudoInnerSL_apply, real_pseudoInner_comm]

omit [PseudoInnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Scaling a nonzero scalar alternating map is injective in the value. -/
theorem smulRight_injective {f : E [⋀^Fin n]→L[ℝ] ℝ} (hf : f ≠ 0) :
    Function.Injective fun z : F ↦ f.smulRight z := by
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra! h
    exact hf (ext h)
  intro z z' h
  have h' := DFunLike.congr_fun h v
  simp only [smulRight_apply] at h'
  exact smul_right_injective F hv h'

variable (B : F →L[ℝ] G →L[ℝ] H)

/-- Mapping the values of the second form is a change of pairing:
`⟪α, q ∘ β⟫_B = ⟪α, β⟫_{B(·)(q ·)}`. -/
theorem metricPairing_compContinuousAlternatingMap_right {G' : Type*} [NormedAddCommGroup G']
    [NormedSpace ℝ G'] (q : G' →L[ℝ] G) (n : ℕ) (α : E [⋀^Fin n]→L[ℝ] F)
    (β : E [⋀^Fin n]→L[ℝ] G') :
    metricPairing B n α (q.compContinuousAlternatingMap β) =
      metricPairing (B.bilinearComp (ContinuousLinearMap.id ℝ F) q) n α β := by
  rw [metricPairing_eq_sum B (Module.finBasis ℝ E),
    metricPairing_eq_sum (B.bilinearComp (ContinuousLinearMap.id ℝ F) q) (Module.finBasis ℝ E)]
  rfl

/-- **The wedge with a star expands along a basis**: `((k + 1) α) ∧ ⋆β = ∑ᵢ ι_{bᵢ} α ∧ ⋆(ι_{bⁱ} β)`
for `(k + 1)`-forms, `bⁱ` the metric dual basis, in every signature. -/
theorem wedgeCLM_hodgeStar_apply_eq_sum (o : Orientation ℝ E (Fin (finrank ℝ E))) {k l : ℕ}
    (hkl : l + (k + 1) = finrank ℝ E) (α : E [⋀^Fin (k + 1)]→L[ℝ] F)
    (β : E [⋀^Fin (k + 1)]→L[ℝ] G) {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ E)
    (v : Fin (k + l + 1) → E) :
    wedgeCLM E (k + 1) l B (((k : ℝ) + 1) • α) (hodgeStar o hkl β)
        (v ∘ finCongr (by omega : k + 1 + l = k + l + 1)) =
      ∑ i, wedgeCLM E k (l + 1) B (α.curryLeft (b i)) (hodgeStar o (l := l + 1) (by omega)
        (β.curryLeft (metricForm.dualBasis toBilinForm_nondegenerate b i))) v := by
  set d := metricForm.dualBasis (V := E) toBilinForm_nondegenerate b with hd
  set A : ι → E →L[ℝ] E [⋀^Fin (k + l)]→L[ℝ] H := fun i ↦
    wedgeCLM E k l B (α.curryLeft (b i)) ∘L (flatEquiv ℝ E (d i)).smulRight (hodgeStar o hkl β)
    with hAdef
  have hcoord (i : ι) (u : E) : flatEquiv ℝ E (d i) u = b.repr u i := by
    have h : ((flatEquiv ℝ E (d i) : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ) = b.coord i := b.ext fun j ↦ by
      rw [ContinuousLinearMap.coe_coe, flatEquiv_apply, ← metricForm_apply, hd,
        LinearMap.BilinForm.apply_dualBasis_left, Basis.coord_apply, Basis.repr_self,
        Finsupp.single_apply]
    exact LinearMap.congr_fun h u
  have hA : (wedgeCLM E k l B).flip (hodgeStar o hkl β) ∘L α.curryLeft = ∑ i, A i := by
    ext1 u
    rw [ContinuousLinearMap.comp_apply, _root_.sum_apply]
    conv_lhs => rw [← b.sum_repr u, _root_.map_sum, _root_.map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hAdef, map_smul, map_smul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, hcoord, map_smul, ContinuousLinearMap.flip_apply]
  have hterm (i : ι) : alternatizeUncurryFin (A i) = wedgeCLM E k (l + 1) B (α.curryLeft (b i))
      (hodgeStar o (l := l + 1) (by omega) (β.curryLeft (d i))) := by
    rw [hAdef, alternatizeUncurryFin_domCoprodCLM_right, alternatizeUncurryFin_smulRight_hodgeStar,
      map_smul, wedgeCLM_apply]
    ext w
    rw [smul_apply, domDomCongr_apply, domDomCongr_apply, smul_apply,
      ← Int.cast_smul_eq_zsmul ℝ, smul_smul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  have hleft : alternatizeUncurryFin ((wedgeCLM E k l B).flip (hodgeStar o hkl β) ∘L
      α.curryLeft) = (wedgeCLM E (k + 1) l B (((k : ℝ) + 1) • α) (hodgeStar o hkl β)).domDomCongr
        (finCongr (by omega)) := by
    rw [alternatizeUncurryFin_domCoprodCLM_left, alternatizeUncurryFin_curryLeft,
      ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add_one, wedgeCLM_apply]
  have hsum : alternatizeUncurryFin (∑ i, A i) v = ∑ i, alternatizeUncurryFin (A i) v :=
    (DFunLike.congr_fun (_root_.map_sum (alternatizeUncurryFinCLM ℝ E H) A Finset.univ) v).trans
      (ContinuousAlternatingMap.sum_apply _ v)
  exact (domDomCongr_apply (finCongr (by omega : k + 1 + l = k + l + 1))
    (wedgeCLM E (k + 1) l B (((k : ℝ) + 1) • α) (hodgeStar o hkl β)) v).symm.trans
    ((DFunLike.congr_fun hleft v).symm.trans ((DFunLike.congr_fun (congrArg alternatizeUncurryFin
      hA) v).trans (hsum.trans (Finset.sum_congr rfl fun i _ ↦ DFunLike.congr_fun (hterm i) v))))

/-- **`α ∧ ⋆β = ⟪α, β⟫ vol`**: for `k`-forms with values paired by any continuous bilinear `B`, in
every signature, the wedge with the Hodge dual, read in degree `m`, is the metric volume times the
metric pairing of the forms. -/
theorem wedgeCLM_hodgeStar (o : Orientation ℝ E (Fin (finrank ℝ E))) :
    ∀ {k l : ℕ} (hkl : l + k = finrank ℝ E) (α : E [⋀^Fin k]→L[ℝ] F)
      (β : E [⋀^Fin k]→L[ℝ] G),
      (wedgeCLM E k l B α (hodgeStar o hkl β)).domDomCongr (finCongr (by omega)) =
        (volumeForm o).smulRight (metricPairing B k α β)
  | 0, l, hkl, α, β => by
    have hl : l = finrank ℝ E := hkl
    subst hl
    rw [hodgeStar_fin_zero]
    ext v
    simp only [domDomCongr_apply, wedgeCLM_apply, domCoprodCLM_fin_zero_left,
      ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply, smulRight_apply,
      metricPairing_zero_apply, map_smul]
    exact congrArg₂ (· • ·) rfl (congrArg (fun z => B (α z) (β 0)) (Subsingleton.elim _ _))
  | k + 1, l, hkl, α, β => by
    have hk : ((k : ℝ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero k
    ext v
    have h1 := wedgeCLM_hodgeStar_apply_eq_sum B o hkl α β (Module.finBasis ℝ E)
      (v ∘ finCongr (by omega : k + l + 1 = finrank ℝ E))
    rw [map_smul, _root_.smul_apply, smul_apply] at h1
    have hIH (i : Fin (finrank ℝ E)) := DFunLike.congr_fun (wedgeCLM_hodgeStar o (k := k)
      (l := l + 1) (by omega) (α.curryLeft (Module.finBasis ℝ E i))
      (β.curryLeft (metricForm.dualBasis toBilinForm_nondegenerate (Module.finBasis ℝ E) i))) v
    simp only [domDomCongr_apply, smulRight_apply] at hIH
    refine (smul_right_inj hk).1 ?_
    rw [domDomCongr_apply, smulRight_apply, metricPairing_succ_eq_sum B (Module.finBasis ℝ E),
      smul_comm, smul_inv_smul₀ hk, Finset.smul_sum]
    exact h1.trans (Finset.sum_congr rfl fun i _ ↦ hIH i)

/-- **`⟪vol, vol⟫ = (-1)^s`**, `s` the index: the metric volume pairs with itself to the sign of
the signature. -/
theorem metricPairing_volumeForm (o : Orientation ℝ E (Fin (finrank ℝ E))) :
    metricPairing (ContinuousLinearMap.mul ℝ ℝ) (finrank ℝ E) (volumeForm o) (volumeForm o) =
      (-1) ^ index E := by
  have hv : hodgeStar o (by omega) (constOfIsEmpty ℝ E (Fin 0) (1 : ℝ)) = volumeForm o := by
    rw [hodgeStar_fin_zero]
    ext w
    rw [smulRight_apply, constOfIsEmpty_apply, smul_eq_mul, mul_one]
  rw [← hv, metricPairing_hodgeStar, metricPairing_zero_apply, constOfIsEmpty_apply,
    ContinuousLinearMap.mul_apply', mul_one, smul_eq_mul, mul_one]

end Wedge

end ContinuousAlternatingMap

/-! ### Naturality under linear isometric equivalences -/

section Naturality

variable {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [PseudoInnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [PseudoInnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k l : ℕ}

namespace PseudoInnerProductSpace

/-- **Naturality of the metric volume form**: under a linear isometric equivalence `e`, the volume
of the transported orientation is the volume of `o` read through `e⁻¹` (after Mathlib's
`Orientation.volumeForm_map`). -/
theorem volumeForm_map (e : E₁ ≃L[ℝ] E₂)
    (he : ∀ v w, pseudoInner ℝ (e v) (e w) = pseudoInner ℝ v w)
    (o : Orientation ℝ E₁ (Fin (finrank ℝ E₁))) (x : Fin (finrank ℝ E₂) → E₂) :
    volumeForm (Orientation.reindex ℝ E₂ (finCongr e.toLinearEquiv.finrank_eq)
        (Orientation.map _ e.toLinearEquiv o)) x =
      volumeForm o (e.symm ∘ x ∘ finCongr e.toLinearEquiv.finrank_eq) := by
  obtain ⟨b, hb, hbn⟩ := exists_basis_isOrthoᵢ_abs_eq_one (V := E₁)
  set h := e.toLinearEquiv.finrank_eq
  set b' := (b.map e.toLinearEquiv).reindex (finCongr h)
  have hb'i (i) : b' i = e (b (Fin.cast h.symm i)) := by
    rw [Module.Basis.reindex_apply, Module.Basis.map_apply]
    rfl
  have hb' : (metricForm (V := E₂)).IsOrthoᵢ b' := LinearMap.isOrthoᵢ_def.2 fun i j hij ↦ by
    rw [hb'i, hb'i, metricForm_apply, he, ← metricForm_apply]
    exact LinearMap.isOrthoᵢ_def.1 hb _ _ fun hc ↦ hij (Fin.cast_injective _ hc)
  have hbn' (i) : |pseudoInner ℝ (b' i) (b' i)| = 1 := by rw [hb'i, he]; exact hbn _
  have hor (o' : Orientation ℝ E₁ (Fin (finrank ℝ E₁))) (ho : o' = b.orientation) :
      Orientation.reindex ℝ E₂ (finCongr h) (Orientation.map _ e.toLinearEquiv o') =
        b'.orientation := by
    rw [ho, Module.Basis.orientation_reindex, Module.Basis.orientation_map]
  set g : E₁ [⋀^Fin (finrank ℝ E₁)]→ₗ[ℝ] ℝ := ((volumeForm (Orientation.reindex ℝ E₂ (finCongr h)
    (Orientation.map _ e.toLinearEquiv o))).toAlternatingMap.compLinearMap
      (e : E₁ →ₗ[ℝ] E₂)).domDomCongr (finCongr h.symm)
  have hg (v) : g v = volumeForm (Orientation.reindex ℝ E₂ (finCongr h)
      (Orientation.map _ e.toLinearEquiv o)) (e ∘ v ∘ Fin.cast h.symm) := rfl
  have hgb : g b = (volumeForm o).toAlternatingMap b := by
    rw [hg, ContinuousAlternatingMap.coe_toAlternatingMap,
      (funext fun i ↦ (hb'i i).symm : ⇑e ∘ ⇑b ∘ Fin.cast h.symm = ⇑b')]
    rcases o.eq_or_eq_neg b.orientation (by simp) with ho | ho
    · rw [hor o ho, volumeForm_apply_of_isOrthoᵢ _ hb' hbn' rfl,
        volumeForm_apply_of_isOrthoᵢ o hb hbn ho.symm]
    · rw [ho, Orientation.map_neg, Orientation.reindex_neg, hor _ rfl, volumeForm_neg,
        ContinuousAlternatingMap.neg_apply, volumeForm_apply_of_isOrthoᵢ _ hb' hbn' rfl,
        volumeForm_neg, ContinuousAlternatingMap.neg_apply,
        volumeForm_apply_of_isOrthoᵢ _ hb hbn rfl]
  have hfg : g = (volumeForm o).toAlternatingMap := by
    rw [AlternatingMap.eq_smul_basis_det b g, AlternatingMap.eq_smul_basis_det b
      (volumeForm o).toAlternatingMap, hgb]
  rw [← ContinuousAlternatingMap.coe_toAlternatingMap (volumeForm o), ← hfg, hg]
  exact congrArg _ (funext fun i ↦ by simp)

/-- **Naturality of the wedge pairing of the metric volume** under a linear isometric
equivalence `e`. -/
theorem wedgePairing_volumeEquiv_map (e : E₁ ≃L[ℝ] E₂)
    (he : ∀ v w, pseudoInner ℝ (e v) (e w) = pseudoInner ℝ v w)
    (o : Orientation ℝ E₁ (Fin (finrank ℝ E₁))) (hkl : l + k = finrank ℝ E₁) (x : ⋀[ℝ]^l E₁)
    (y : ⋀[ℝ]^k E₁) :
    wedgePairing (volumeEquiv (Orientation.reindex ℝ E₂ (finCongr e.toLinearEquiv.finrank_eq)
        (Orientation.map _ e.toLinearEquiv o))) (hkl.trans e.toLinearEquiv.finrank_eq)
        (exteriorPower.map l (e : E₁ →ₗ[ℝ] E₂) x) (exteriorPower.map k (e : E₁ →ₗ[ℝ] E₂) y) =
      wedgePairing (volumeEquiv o) hkl x y := by
  set h := e.toLinearEquiv.finrank_eq
  have hL : ((hkl.trans h) ▸ (volumeEquiv (Orientation.reindex ℝ E₂ (finCongr h)
      (Orientation.map _ e.toLinearEquiv o)) : ⋀[ℝ]^(finrank ℝ E₂) E₂ →ₗ[ℝ] ℝ)) ∘ₗ
        exteriorPower.map (l + k) (e : E₁ →ₗ[ℝ] E₂) =
      hkl ▸ (volumeEquiv o : ⋀[ℝ]^(finrank ℝ E₁) E₁ →ₗ[ℝ] ℝ) := by
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
    rw [LinearMap.compAlternatingMap_apply, LinearMap.compAlternatingMap_apply,
      LinearMap.comp_apply, exteriorPower.map_apply_ιMulti,
      apply_eqRec_of_coe_eq (hkl.trans h) _ (coe_ιMulti_cast (hkl.trans h) _),
      apply_eqRec_of_coe_eq hkl _ (coe_ιMulti_cast hkl _)]
    simp only [LinearEquiv.coe_coe, volumeEquiv_ιMulti]
    rw [volumeForm_map e he o]
    exact congrArg _ (funext fun i ↦ by simp [Fin.cast_cast])
  simp only [wedgePairing, LinearMap.compr₂_apply]
  rw [← exteriorPower.map_wedge]
  exact LinearMap.congr_fun hL _

end PseudoInnerProductSpace

namespace ContinuousAlternatingMap

open PseudoInnerProductSpace

/-- **Naturality of the Hodge star on multivectors** under a linear isometric equivalence `e`:
`★_{e_* o} ∘ ⋀ e = ⋀ e ∘ ★_o`. -/
theorem hodgeStarMultivector_map (e : E₁ ≃L[ℝ] E₂)
    (he : ∀ v w, pseudoInner ℝ (e v) (e w) = pseudoInner ℝ v w)
    (o : Orientation ℝ E₁ (Fin (finrank ℝ E₁))) (hkl : l + k = finrank ℝ E₁) (x : ⋀[ℝ]^l E₁) :
    hodgeStarMultivector E₂ (Orientation.reindex ℝ E₂ (finCongr e.toLinearEquiv.finrank_eq)
        (Orientation.map _ e.toLinearEquiv o)) (hkl.trans e.toLinearEquiv.finrank_eq)
        (exteriorPower.map l (e : E₁ →ₗ[ℝ] E₂) x) =
      exteriorPower.map k (e : E₁ →ₗ[ℝ] E₂) (hodgeStarMultivector E₁ o hkl x) := by
  have hB (v w : E₁) : metricForm (V := E₂) (e v) (e w) = metricForm (V := E₁) v w := by
    rw [metricForm_apply, metricForm_apply]
    exact he v w
  apply ((metricForm (V := E₂)).bijective_exteriorPower k bijective_metricForm).injective
  refine LinearMap.ext fun y₂ ↦ ?_
  obtain ⟨y, rfl⟩ := exteriorPower.map_surjective (n := k) e.toLinearEquiv.surjective y₂
  rw [LinearMap.BilinForm.exteriorPower_map_apply_map hB k, hodgeStarMultivector,
    hodgeStarMultivector, exteriorPower_hodgeStar_eq_wedgePairing,
    exteriorPower_hodgeStar_eq_wedgePairing]
  exact wedgePairing_volumeEquiv_map e he o hkl x y

/-- **Naturality of the Hodge star** under a linear isometric equivalence `e`: the star of the
transported orientation is the star of `o` conjugated by `e` (after Mathlib's
`Orientation.volumeForm_map`). -/
theorem hodgeStar_map (e : E₁ ≃L[ℝ] E₂)
    (he : ∀ v w, pseudoInner ℝ (e v) (e w) = pseudoInner ℝ v w)
    (o : Orientation ℝ E₁ (Fin (finrank ℝ E₁))) (hkl : l + k = finrank ℝ E₁)
    (β : E₂ [⋀^Fin k]→L[ℝ] F) :
    hodgeStar (Orientation.reindex ℝ E₂ (finCongr e.toLinearEquiv.finrank_eq)
        (Orientation.map _ e.toLinearEquiv o)) (hkl.trans e.toLinearEquiv.finrank_eq) β =
      (hodgeStar o hkl (β.compContinuousLinearMap (e : E₁ →L[ℝ] E₂))).compContinuousLinearMap
        (e.symm : E₂ →L[ℝ] E₁) := by
  ext w
  rw [compContinuousLinearMap_apply, hodgeStar_apply, hodgeStar_apply]
  congr 1
  have hw : ιMulti ℝ l w = exteriorPower.map l (e : E₁ →ₗ[ℝ] E₂) (ιMulti ℝ l (e.symm ∘ w)) := by
    rw [exteriorPower.map_apply_ιMulti]
    exact congrArg _ (funext fun i ↦ (e.apply_symm_apply (w i)).symm)
  rw [hw, hodgeStarMultivector_map e he o hkl, ← alternatingMapLinearEquiv_compLinearMap]
  rfl

/-- **An isometry that reverses the orientation reverses the star**: if `e` carries `o` to
`-o₂`, then `⋆_{o₂} β = -(⋆_o (β ∘ e)) ∘ e⁻¹` (`hodgeStar_neg_orientation`). -/
theorem hodgeStar_map_of_eq_neg (e : E₁ ≃L[ℝ] E₂)
    (he : ∀ v w, pseudoInner ℝ (e v) (e w) = pseudoInner ℝ v w)
    {o : Orientation ℝ E₁ (Fin (finrank ℝ E₁))} {o₂ : Orientation ℝ E₂ (Fin (finrank ℝ E₂))}
    (ho : Orientation.reindex ℝ E₂ (finCongr e.toLinearEquiv.finrank_eq)
      (Orientation.map _ e.toLinearEquiv o) = -o₂) (hkl : l + k = finrank ℝ E₁)
    (β : E₂ [⋀^Fin k]→L[ℝ] F) :
    hodgeStar o₂ (hkl.trans e.toLinearEquiv.finrank_eq) β =
      -(hodgeStar o hkl (β.compContinuousLinearMap (e : E₁ →L[ℝ] E₂))).compContinuousLinearMap
        (e.symm : E₂ →L[ℝ] E₁) := by
  rw [← neg_neg o₂, ← ho, hodgeStar_neg_orientation, _root_.neg_apply,
    hodgeStar_map e he o hkl]

end ContinuousAlternatingMap

end Naturality

/-! ### Two metrics on one space -/

section TwoMetrics

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k l : ℕ}

namespace PseudoInnerProductSpace

/-- **The volume of `g` against `g₀`**: if `g(v, w) = g₀(R v, w)`, then `vol_g = √|det R| vol_{g₀}`
for one orientation, in every pair of signatures. -/
theorem volumeForm_eq_sqrt_abs_det_smul (g g₀ : PseudoInnerProductSpace ℝ E)
    (o : Orientation ℝ E (Fin (finrank ℝ E))) {R : E →L[ℝ] E}
    (hR : ∀ v w, (letI := g; pseudoInner ℝ v w) = (letI := g₀; pseudoInner ℝ (R v) w)) :
    (letI := g; volumeForm o) = √|R.det| • (letI := g₀; volumeForm o) := by
  have : Nonempty (Basis (Fin (finrank ℝ E)) ℝ E) := ⟨Module.finBasis ℝ E⟩
  have hB : (letI := g; (metricForm : LinearMap.BilinForm ℝ E)) =
      (letI := g₀; (metricForm : LinearMap.BilinForm ℝ E)).compl₁₂ (R : E →ₗ[ℝ] E)
        LinearMap.id :=
    LinearMap.ext₂ fun v w ↦ hR v w
  have hd (b : Basis (Fin (finrank ℝ E)) ℝ E) :
      (letI := g; Module.Density.ofBilin (ι := Fin (finrank ℝ E)) (metricForm (V := E))) b =
        √|R.det| * (letI := g₀;
          Module.Density.ofBilin (ι := Fin (finrank ℝ E)) (metricForm (V := E))) b := by
    rw [Module.Density.ofBilin_apply, Module.Density.ofBilin_apply,
      ← Real.sqrt_mul (abs_nonneg _), ← abs_mul]
    have hM (B : LinearMap.BilinForm ℝ E) :
        (Matrix.of fun i j ↦ B (b i) (b j)) = LinearMap.toMatrix₂ b b B := by
      ext i j
      rw [LinearMap.toMatrix₂_apply, Matrix.of_apply]
    rw [hM, hM, hB, LinearMap.toMatrix₂_compl₁₂ b b b b, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose, LinearMap.det_toMatrix, LinearMap.toMatrix_id, Matrix.det_one,
      mul_one]
  have hD : (letI := g; Module.Density.ofBilin (ι := Fin (finrank ℝ E)) (metricForm (V := E))) =
      √|R.det| •
        (letI := g₀; Module.Density.ofBilin (ι := Fin (finrank ℝ E)) (metricForm (V := E))) := by
    refine Module.Density.ext fun b ↦ ?_
    rw [Module.Density.apply_eq_abs_det_smul _ (Module.finBasis ℝ E) b,
      Module.Density.smul_apply,
      Module.Density.apply_eq_abs_det_smul (letI := g₀; Module.Density.ofBilin _)
        (Module.finBasis ℝ E) b, hd, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  refine ContinuousAlternatingMap.toAlternatingMap_injective
    ((Module.Density.orientationEquiv (W := ℝ) o).injective ?_)
  rw [ContinuousAlternatingMap.toAlternatingMap_smul, map_smul,
    Module.Density.orientationEquiv_apply, Module.Density.orientationEquiv_apply,
    @ofOrientation_volumeForm E _ _ g _ o, @ofOrientation_volumeForm E _ _ g₀ _ o, hD]

/-- The linearized volumes of two metrics compare as their volume forms. -/
theorem volumeEquiv_eq_sqrt_abs_det_smul (g g₀ : PseudoInnerProductSpace ℝ E)
    (o : Orientation ℝ E (Fin (finrank ℝ E))) {R : E →L[ℝ] E}
    (hR : ∀ v w, (letI := g; pseudoInner ℝ v w) = (letI := g₀; pseudoInner ℝ (R v) w)) :
    ((letI := g; volumeEquiv o) : ⋀[ℝ]^(finrank ℝ E) E →ₗ[ℝ] ℝ) =
      √|R.det| • ((letI := g₀; volumeEquiv o) : ⋀[ℝ]^(finrank ℝ E) E →ₗ[ℝ] ℝ) := by
  refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
  rw [LinearMap.compAlternatingMap_apply, LinearMap.compAlternatingMap_apply,
    LinearEquiv.coe_coe, LinearMap.smul_apply, LinearEquiv.coe_coe,
    @volumeEquiv_ιMulti E _ _ g _ o v, @volumeEquiv_ιMulti E _ _ g₀ _ o v,
    volumeForm_eq_sqrt_abs_det_smul g g₀ o hR, ContinuousAlternatingMap.smul_apply]

end PseudoInnerProductSpace

namespace ContinuousAlternatingMap

open PseudoInnerProductSpace

/-- **The star of `g` on multivectors against `g₀`**: if `g(v, w) = g₀(R v, w)` and
`g(S v, w) = g₀(v, w)`, then `★_g x = √|det R| ⋀ᵏ S (★_{g₀} x)`. -/
theorem hodgeStarMultivector_eq_sqrt_abs_det_smul_map (g g₀ : PseudoInnerProductSpace ℝ E)
    (o : Orientation ℝ E (Fin (finrank ℝ E))) (hkl : l + k = finrank ℝ E) {R S : E →L[ℝ] E}
    (hR : ∀ v w, (letI := g; pseudoInner ℝ v w) = (letI := g₀; pseudoInner ℝ (R v) w))
    (hS : ∀ v w, (letI := g; pseudoInner ℝ (S v) w) = (letI := g₀; pseudoInner ℝ v w))
    (x : ⋀[ℝ]^l E) :
    (letI := g; hodgeStarMultivector E o hkl x) =
      √|R.det| • exteriorPower.map k (S : E →ₗ[ℝ] E)
        (letI := g₀; hodgeStarMultivector E o hkl x) := by
  have hw : wedgePairing (letI := g; volumeEquiv o) hkl =
      √|R.det| • wedgePairing (letI := g₀; volumeEquiv o) hkl := by
    rw [wedgePairing_eq_apply_topVector_smul _ _ (Module.finBasis ℝ E),
      wedgePairing_eq_apply_topVector_smul _ _ (Module.finBasis ℝ E), smul_smul]
    congr 1
    exact LinearMap.congr_fun (volumeEquiv_eq_sqrt_abs_det_smul g g₀ o hR) _
  have hSk (u : ⋀[ℝ]^k E) : (letI := g; metricForm (V := E)).exteriorPower k
      (exteriorPower.map k (S : E →ₗ[ℝ] E) u) =
        (letI := g₀; metricForm (V := E)).exteriorPower k u :=
    LinearMap.ext fun y ↦ by
      simpa only [exteriorPower.map_id, LinearMap.id_apply] using
        LinearMap.BilinForm.exteriorPower_map_apply_map (T := LinearMap.id) (fun v w ↦ hS v w) k u y
  apply ((letI := g; metricForm (V := E)).bijective_exteriorPower k
    (@bijective_metricForm E _ _ g _)).injective
  rw [map_smul, hSk, exteriorPower_hodgeStar_eq_wedgePairing (letI := g₀; metricForm (V := E))
    (@bijective_metricForm E _ _ g₀ _), ← LinearMap.smul_apply, ← hw]
  exact exteriorPower_hodgeStar_eq_wedgePairing (letI := g; metricForm (V := E))
    (@bijective_metricForm E _ _ g _) (letI := g; volumeEquiv o) hkl x

/-- **The star of `g` against `g₀`**: if `g(v, w) = g₀(R v, w)` and `g(S v, w) = g₀(v, w)`, that
is `R = ♯₀ ∘ ♭_g` and `S = R⁻¹`, then `⋆_g β = √|det R| ⋆_{g₀}(β ∘ S)` for one orientation, in
every pair of signatures. -/
theorem hodgeStar_eq_sqrt_abs_det_smul_comp (g g₀ : PseudoInnerProductSpace ℝ E)
    (o : Orientation ℝ E (Fin (finrank ℝ E))) (hkl : l + k = finrank ℝ E) {R S : E →L[ℝ] E}
    (hR : ∀ v w, (letI := g; pseudoInner ℝ v w) = (letI := g₀; pseudoInner ℝ (R v) w))
    (hS : ∀ v w, (letI := g; pseudoInner ℝ (S v) w) = (letI := g₀; pseudoInner ℝ v w)) :
    (letI := g; (hodgeStar o hkl : (E [⋀^Fin k]→L[ℝ] F) →L[ℝ] E [⋀^Fin l]→L[ℝ] F)) =
      √|R.det| • ((letI := g₀; hodgeStar o hkl) ∘L compContinuousLinearMapCLM S) := by
  ext β w
  rw [_root_.smul_apply, ContinuousLinearMap.comp_apply, smul_apply,
    compContinuousLinearMapCLM_apply, @hodgeStar_apply E F _ _ g _ _ _ k l o hkl β w,
    @hodgeStar_apply E F _ _ g₀ _ _ _ k l o hkl _ w,
    hodgeStarMultivector_eq_sqrt_abs_det_smul_map g g₀ o hkl hR hS, map_smul, smul_comm]
  congr 2
  exact (alternatingMapLinearEquiv_compLinearMap β.toAlternatingMap (S : E →ₗ[ℝ] E) _).symm

end ContinuousAlternatingMap

/-! ### The rescaled metric: the case `R = c`, `S = c⁻¹` -/

namespace PseudoInnerProductSpace

variable [PseudoInnerProductSpace ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The rescaled metric, as a bilinear form, is the scaled metric. -/
theorem metricForm_rescale (c : ℝ) [NeZero c] :
    (letI := rescale (V := E) c; (metricForm : LinearMap.BilinForm ℝ E)) = c • metricForm :=
  LinearMap.ext₂ fun _ _ => rfl

/-- **The metric volume of `c g` is `√|c| ^ m` times that of `g`**, for the same orientation and
every `c ≠ 0`. -/
theorem volumeForm_rescale (c : ℝ) [NeZero c] (o : Orientation ℝ E (Fin (finrank ℝ E))) :
    (letI := rescale (V := E) c; volumeForm o) = √|c| ^ finrank ℝ E • volumeForm o := by
  have hdet : √|(c • ContinuousLinearMap.id ℝ E).det| = √|c| ^ finrank ℝ E := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id,
      LinearMap.det_smul, LinearMap.det_id, mul_one, abs_pow, Real.sqrt_eq_iff_mul_self_eq
        (pow_nonneg (abs_nonneg c) _) (pow_nonneg (Real.sqrt_nonneg _) _), ← mul_pow,
      Real.mul_self_sqrt (abs_nonneg c)]
  rw [volumeForm_eq_sqrt_abs_det_smul (rescale c) inferInstance o (R := c • .id ℝ E)
    fun v w ↦ by simp, hdet]

/-- The linearized volume of `c g` is `√|c| ^ m` times that of `g`. -/
theorem volumeEquiv_rescale (c : ℝ) [NeZero c] (o : Orientation ℝ E (Fin (finrank ℝ E))) :
    ((letI := rescale (V := E) c; volumeEquiv o) : ⋀[ℝ]^(finrank ℝ E) E →ₗ[ℝ] ℝ) =
      √|c| ^ finrank ℝ E • (volumeEquiv o : ⋀[ℝ]^(finrank ℝ E) E →ₗ[ℝ] ℝ) := by
  refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
  simp only [LinearMap.compAlternatingMap_apply, LinearEquiv.coe_coe, LinearMap.smul_apply,
    volumeEquiv_ιMulti, volumeForm_rescale, ContinuousAlternatingMap.smul_apply]

/-- **The Hodge star of `c g` on multivectors** is `√|c| ^ m / c ^ k` times that of `g`, from
`⋀^l E` to `⋀^k E`, for every `c ≠ 0` and the same orientation. -/
theorem hodgeStarMultivector_rescale (c : ℝ) [NeZero c] (o : Orientation ℝ E (Fin (finrank ℝ E)))
    {k l : ℕ} (hkl : l + k = finrank ℝ E) (x : ⋀[ℝ]^l E) :
    (letI := rescale (V := E) c; ContinuousAlternatingMap.hodgeStarMultivector E o hkl x) =
      (√|c| ^ finrank ℝ E * (c ^ k)⁻¹) •
        ContinuousAlternatingMap.hodgeStarMultivector E o hkl x := by
  have hdet : √|(c • ContinuousLinearMap.id ℝ E).det| = √|c| ^ finrank ℝ E := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id,
      LinearMap.det_smul, LinearMap.det_id, mul_one, abs_pow, Real.sqrt_eq_iff_mul_self_eq
        (pow_nonneg (abs_nonneg c) _) (pow_nonneg (Real.sqrt_nonneg _) _), ← mul_pow,
      Real.mul_self_sqrt (abs_nonneg c)]
  rw [ContinuousAlternatingMap.hodgeStarMultivector_eq_sqrt_abs_det_smul_map (rescale c)
    inferInstance o hkl (R := c • .id ℝ E) (S := c⁻¹ • .id ℝ E)
    (fun v w ↦ by simp)
    (fun v w ↦ by simp [NeZero.ne c]), hdet,
    ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id,
    exteriorPower.map_smul_eq_pow_smul,
    exteriorPower.map_id, LinearMap.smul_apply, LinearMap.id_apply, smul_smul, inv_pow]

end PseudoInnerProductSpace

namespace ContinuousAlternatingMap

open PseudoInnerProductSpace

variable [PseudoInnerProductSpace ℝ E]

/-- **The Hodge star of `c g`** is `√|c| ^ m / c ^ k` times that of `g` on `k`-forms, for every
`c ≠ 0` and the same orientation. -/
theorem hodgeStar_rescale (c : ℝ) [NeZero c] (o : Orientation ℝ E (Fin (finrank ℝ E)))
    {k l : ℕ} (hkl : l + k = finrank ℝ E) :
    (letI := rescale (V := E) c;
      (hodgeStar o hkl : (E [⋀^Fin k]→L[ℝ] F) →L[ℝ] E [⋀^Fin l]→L[ℝ] F)) =
        (√|c| ^ finrank ℝ E * (c ^ k)⁻¹) • hodgeStar o hkl := by
  have hdet : √|(c • ContinuousLinearMap.id ℝ E).det| = √|c| ^ finrank ℝ E := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id,
      LinearMap.det_smul, LinearMap.det_id, mul_one, abs_pow, Real.sqrt_eq_iff_mul_self_eq
        (pow_nonneg (abs_nonneg c) _) (pow_nonneg (Real.sqrt_nonneg _) _), ← mul_pow,
      Real.mul_self_sqrt (abs_nonneg c)]
  rw [hodgeStar_eq_sqrt_abs_det_smul_comp (rescale c) inferInstance o hkl (R := c • .id ℝ E)
    (S := c⁻¹ • .id ℝ E) (fun v w ↦ by simp)
    (fun v w ↦ by simp [NeZero.ne c]), hdet, mul_smul]
  congr 1
  refine ContinuousLinearMap.ext fun β ↦ ?_
  rw [ContinuousLinearMap.comp_apply, compContinuousLinearMapCLM_apply,
    _root_.smul_apply, ← map_smul, ← inv_pow]
  congr 1
  ext v
  rw [compContinuousLinearMap_apply, smul_apply]
  exact (β.map_smul_univ (fun _ ↦ c⁻¹) v).trans (by simp)

/-- **Conformal invariance of the star on two-forms in dimension four**: `⋆_{c g} = ⋆_g` on
two-forms for every `c ≠ 0`; the dimension is forced by `hodgeStar_rescale`, whose factor
`√|c| ^ m / c ^ k` is `1` for every `c > 0` only when `m = 2 k`. -/
theorem hodgeStar_rescale_two (c : ℝ) [NeZero c] (o : Orientation ℝ E (Fin (finrank ℝ E)))
    (hkl : 2 + 2 = finrank ℝ E) :
    (letI := rescale (V := E) c;
      (hodgeStar o hkl : (E [⋀^Fin 2]→L[ℝ] F) →L[ℝ] E [⋀^Fin 2]→L[ℝ] F)) = hodgeStar o hkl := by
  have hs : √|c| ^ finrank ℝ E * (c ^ 2)⁻¹ = 1 := by
    rw [← hkl, (by ring : √|c| ^ (2 + 2) = (√|c| ^ 2) ^ 2), Real.sq_sqrt (abs_nonneg c), sq_abs,
      mul_inv_cancel₀ (pow_ne_zero 2 (NeZero.ne c))]
  rw [hodgeStar_rescale, hs, one_smul]

end ContinuousAlternatingMap

end TwoMetrics
