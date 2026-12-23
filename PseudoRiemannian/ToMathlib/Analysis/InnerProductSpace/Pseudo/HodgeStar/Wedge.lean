/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo.HodgeStar.Naturality
public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo.Induced
public import PseudoRiemannian.ToMathlib.Analysis.Normed.Module.Alternating.DomCoprod
public import PseudoRiemannian.ToMathlib.LinearAlgebra.BilinearForm.DualBasis
public import PseudoRiemannian.ToMathlib.LinearAlgebra.ExteriorPower.Contraction

/-!
# The Hodge star against pairings and wedges

On a finite-dimensional normed real pseudo-inner product space `E` of index `s`, with values in
normed spaces, the star `ContinuousAlternatingMap.hodgeStar` meets the metric pairing of forms and
the wedge: `⟪⋆α, ⋆β⟫ = (-1)^s ⟪α, β⟫`
(`metricPairing_hodgeStar`), through the pairing in any basis of `⋀ⁿ E` against its dual basis
(`metricPairing_eq_sum_dualBasis`); `ι_v ⋆α = (-1)^k ⋆(v♭ ∧ α)` for a `k`-form `α`
(`curryLeft_hodgeStar`), from the interior product on exterior powers
(`exteriorPower.contractLeft_hodgeStar`); and `α ∧ ⋆β = ⟪α, β⟫ vol` for values paired by any
continuous bilinear map (`wedgeCLM_hodgeStar`), with `⟪vol, vol⟫ = (-1)^s`
(`metricPairing_volumeForm`). The norms are those of the wedge `ContinuousAlternatingMap.wedgeCLM`.
On a finite-dimensional topological vector space, with values in topological vector spaces paired by
a jointly continuous map, the identity is `wedge_hodgeStar`, the normed one its case.

## Main statements

* `ContinuousAlternatingMap.metricPairing_hodgeStar`: `⟪⋆α, ⋆β⟫ = (-1)^s ⟪α, β⟫`.
* `ContinuousAlternatingMap.alternatingMapLinearEquiv_alternatizeUncurryFin_smulRight`: the wedge
  `θ ∧ α` of a linear form with a form is the transpose of the interior product `ι_θ`.
* `ContinuousAlternatingMap.curryLeft_hodgeStar`: `ι_v ⋆α = (-1)^k ⋆(v♭ ∧ α)`.
* `ContinuousAlternatingMap.wedgeCLM_hodgeStar`, `metricPairing_volumeForm`:
  `α ∧ ⋆β = ⟪α, β⟫ vol` and `⟪vol, vol⟫ = (-1)^s`.
* `ContinuousAlternatingMap.wedge_hodgeStar`: `α ∧ ⋆β = ⟪α, β⟫ vol` on topological vector spaces.
-/

@[expose] public section

noncomputable section

open Module exteriorPower

namespace ContinuousAlternatingMap

open PseudoInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoInnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {k l : ℕ}

/-! ### The Hodge star is an isometry up to the sign `(-1)^s` -/

section Pairing

variable {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H]
  [NormedSpace ℝ H] (B : F →L[ℝ] G →L[ℝ] H)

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

/-! ### `α ∧ ⋆β = ⟪α, β⟫ vol` on topological vector spaces -/

section Topological

variable {E F G H : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [FiniteDimensional ℝ E]
  [PseudoInnerProductSpace ℝ E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [AddCommGroup G] [Module ℝ G]
  [TopologicalSpace G] [IsTopologicalAddGroup G] [ContinuousSMul ℝ G] [AddCommGroup H]
  [Module ℝ H] [TopologicalSpace H] [IsTopologicalAddGroup H] [ContinuousSMul ℝ H] {k l : ℕ}

omit [PseudoInnerProductSpace ℝ E] in
open Set.powersetCard in
/-- A form on a finite-dimensional space factors through the coordinate forms of a basis `b`:
`γ = ∑ₛ eˢ γ(b_s)`, `eˢ` the coordinates of `ιMulti` in the basis `b.exteriorPower k`. -/
theorem eq_compContinuousAlternatingMap_pi_coord [T2Space E] {ι : Type*} [LinearOrder ι]
    [Fintype ι] (b : Basis ι ℝ E) (γ : E [⋀^Fin k]→L[ℝ] F) :
    γ = (∑ s : Set.powersetCard ι k,
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Set.powersetCard ι k ↦ ℝ) s).smulRight
        (γ (b ∘ ofFinEmbEquiv.symm s))).compContinuousAlternatingMap (pi fun s ↦
          (((b.exteriorPower k).coord s).compAlternatingMap
            (ιMulti ℝ k)).toContinuousAlternatingMap) := by
  ext w
  conv_lhs => rw [← coe_toAlternatingMap, ← alternatingMapLinearEquiv_apply_ιMulti,
    ← (b.exteriorPower k).sum_repr (ιMulti ℝ k w), _root_.map_sum]
  rw [ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply, _root_.sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [_root_.map_smul, basis_apply, ιMulti_family, alternatingMapLinearEquiv_apply_ιMulti,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, pi_apply,
    AlternatingMap.coe_toContinuousAlternatingMap, LinearMap.compAlternatingMap_apply,
    Basis.coord_apply, coe_toAlternatingMap]

open Set.powersetCard in
/-- **`α ∧ ⋆β = ⟪α, β⟫ vol`** for `k`-forms on a finite-dimensional real topological vector space
with a pseudo-inner product, in every signature, with values in topological vector spaces paired by
a jointly continuous `B`. The normed case is `wedgeCLM_hodgeStar`, through which it is proved: a
form factors through coordinate forms with values in `ℝ^S`, and `E` is isometric to `ℝ^m`. -/
theorem wedge_hodgeStar (B : F →L[ℝ] G →L[ℝ] H) (hB : Continuous fun p : F × G ↦ B p.1 p.2)
    (o : Orientation ℝ E (Fin (finrank ℝ E))) (hkl : l + k = finrank ℝ E)
    (α : E [⋀^Fin k]→L[ℝ] F) (β : E [⋀^Fin k]→L[ℝ] G) :
    (wedge B.toLinearMap₁₂ hB α (hodgeStar o hkl β)).domDomCongr (finCongr (by omega)) =
      (volumeForm o).smulRight (metricPairing B k α β) := by
  classical
  have := t2Space_of_pseudoInner ℝ E
  set b := Module.finBasis ℝ E
  set S := Set.powersetCard (Fin (finrank ℝ E)) k
  set U : E [⋀^Fin k]→L[ℝ] (S → ℝ) := pi fun s ↦
    (((b.exteriorPower k).coord s).compAlternatingMap (ιMulti ℝ k)).toContinuousAlternatingMap
  set φα : (S → ℝ) →L[ℝ] F := ∑ s, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ)
    s).smulRight (α (b ∘ ofFinEmbEquiv.symm s)) with hφα
  set φβ : (S → ℝ) →L[ℝ] G := ∑ s, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ)
    s).smulRight (β (b ∘ ofFinEmbEquiv.symm s)) with hφβ
  set B₀ : (S → ℝ) →L[ℝ] (S → ℝ) →L[ℝ] (S → S → ℝ) := ∑ s, (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : S ↦ ℝ) s).smulRight (ContinuousLinearMap.single ℝ (fun _ : S ↦ S → ℝ) s)
    with hB₀
  set φH : (S → S → ℝ) →L[ℝ] H := ∑ s, ((B (α (b ∘ ofFinEmbEquiv.symm s))).comp φβ).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ S → ℝ) s) with hφH
  have hφ (x y : S → ℝ) : B (φα x) (φβ y) = φH (B₀ x y) := by
    simp only [hφα, hφH, hB₀, _root_.sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.comp_apply, _root_.map_sum,
      _root_.map_smul, _root_.smul_apply, ContinuousLinearMap.single_apply, Pi.single_apply,
      apply_ite]
    refine Finset.sum_congr rfl fun t _ ↦ congrArg (x t • ·) ?_
    rw [Finset.sum_eq_single t (fun i _ hi ↦ ?_) (fun h ↦ absurd (Finset.mem_univ t) h),
      ite_eq_left_of_eq_true _ _ (eq_self t)]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hi)]
    exact (congrArg _ (_root_.map_zero φβ)).trans (_root_.map_zero _)
  have hB₀c : Continuous fun p : (S → ℝ) × (S → ℝ) ↦ B₀ p.1 p.2 :=
    B₀.isBoundedBilinearMap.continuous
  -- the coordinate forms `U` on the normed model `ℝ^m`, isometric to `E`
  let L : E ≃L[ℝ] (Fin (finrank ℝ E) → ℝ) := b.equivFun.toContinuousLinearEquiv
  let inst : PseudoInnerProductSpace ℝ (Fin (finrank ℝ E) → ℝ) := inducedEquiv L.symm
  have hL (v w : E) : pseudoInner ℝ (L v) (L w) = pseudoInner ℝ v w := by
    simp only [inst, pseudoInner_induced, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
  have hU : (U.compContinuousLinearMap (L.symm : (Fin (finrank ℝ E) → ℝ) →L[ℝ] E)
      ).compContinuousLinearMap (L : E →L[ℝ] (Fin (finrank ℝ E) → ℝ)) = U := by
    ext v
    simp [Function.comp_def]
  have hstar := hodgeStar_map L hL o hkl (U.compContinuousLinearMap L.symm)
  rw [hU] at hstar
  have hN := wedgeCLM_hodgeStar B₀ (Orientation.reindex ℝ _ (finCongr L.toLinearEquiv.finrank_eq)
    (Orientation.map _ L.toLinearEquiv o)) (hkl.trans L.toLinearEquiv.finrank_eq)
      (U.compContinuousLinearMap L.symm) (U.compContinuousLinearMap L.symm)
  rw [hstar, wedgeCLM_apply_eq_wedge, wedge_compContinuousLinearMap,
    ← metricPairing_map B₀ L hL k, hU] at hN
  have h3 : finrank ℝ (Fin (finrank ℝ E) → ℝ) = finrank ℝ E := L.toLinearEquiv.finrank_eq.symm
  have hcore : (wedge B₀.toLinearMap₁₂ hB₀c U (hodgeStar o hkl U)).domDomCongr
      (finCongr (by omega)) = (volumeForm o).smulRight (metricPairing B₀ k U U) := by
    refine ContinuousAlternatingMap.ext fun v ↦ ?_
    have hv := DFunLike.congr_fun hN (L ∘ v ∘ finCongr h3)
    simp only [domDomCongr_apply, compContinuousLinearMap_apply, smulRight_apply,
      volumeForm_map L hL o, Function.comp_def, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply, finCongr_apply] at hv ⊢
    exact hv
  have hα : α = φα.compContinuousAlternatingMap U := eq_compContinuousAlternatingMap_pi_coord b α
  have hβ : β = φβ.compContinuousAlternatingMap U := eq_compContinuousAlternatingMap_pi_coord b β
  rw [hα, hβ, hodgeStar_compContinuousAlternatingMap, wedge_compContinuousAlternatingMap
    B₀.toLinearMap₁₂ hB₀c B.toLinearMap₁₂ hB hφ, metricPairing_compContinuousAlternatingMap B B₀
      _ _ φH hφ]
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  have hv := DFunLike.congr_fun hcore v
  rw [domDomCongr_apply, smulRight_apply] at hv
  rw [domDomCongr_apply, ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
    hv, smulRight_apply, _root_.map_smul]

end Topological

end ContinuousAlternatingMap
