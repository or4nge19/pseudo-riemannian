/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.Algebra.Module.Alternating.Topology
public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo.MetricContraction
public import PseudoRiemannian.ToMathlib.Analysis.Normed.Module.Alternating.Curry
public import PseudoRiemannian.ToMathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin
public import PseudoRiemannian.ToMathlib.LinearAlgebra.ExteriorPower.Basis
public import PseudoRiemannian.ToMathlib.LinearAlgebra.ExteriorPower.BilinForm

/-!
# The pairing of alternating forms induced by a pseudo-inner product

On a finite-dimensional real pseudo-inner product space `E`, of any signature, a continuous
bilinear pairing `B : F × G → H` of the values and the metric induce a continuous bilinear pairing
of `n`-forms, `ContinuousAlternatingMap.metricPairing B n`: the contraction of `B(α̃ ·, β̃ ·)` by
the inverse of the bilinear form the metric induces on `⋀ⁿ E` (Bourbaki, *Algèbre* IX, §1, no. 9),
`α̃` the form `α` read on `⋀ⁿ E`. `E` is a topological vector space and `F`, `G`, `H` are any real
topological vector spaces, as the fibres of vector bundles are; no norm is asked.
In a basis `bᵢ` with metric dual basis `bⁱ` it is
`⟪α, β⟫ₙ = ∑_{i₁ < ⋯ < iₙ} B(α(b_{i₁}, …, b_{iₙ}), β(b^{i₁}, …, b^{iₙ}))`
(`metricPairing_eq_sum_powersetCard`), equivalently
`⟪α, β⟫ₙ = (n!)⁻¹ ∑_{i₁ … iₙ} B(α(b_{i₁}, …, b_{iₙ}), β(b^{i₁}, …, b^{iₙ}))`
(`metricPairing_eq_sum`); on normed spaces `⟪α, β⟫_{n+1} = (n + 1)⁻¹ g^{ab} ⟪ι_{eₐ} α, ι_{e_b} β⟫ₙ`
with `ι_u α = α.curryLeft u` (`metricPairing_succ_apply`). On one-forms it is the inverse metric on
covectors (`metricPairing_ofSubsingleton`). The factor `(n!)⁻¹` matches Mathlib's normalization of
`alternatizeUncurryFin` and `extDeriv`, which carry no factor `1/n!`: with it the exterior
derivative satisfies the pointwise identity
`⟪alternatizeUncurryFin f, β⟫_{n+1} = g^{ab} ⟪f(eₐ), ι_{e_b} β⟫ₙ`
(`metricPairing_alternatizeUncurryFin`), the algebraic half of the formal adjointness of `d` and the
codifferential. In a Euclidean space the pairing by an inner product of the values is positive
definite (`metricPairing_innerSL_self_nonneg`, `metricPairing_innerSL_self_eq_zero_iff`); in mixed
signature positivity can fail, in degree one on `⟪v, ·⟫` for a nonzero spacelike `v`
(`metricPairing_ofSubsingleton_pseudoInnerSL_self_neg`).

## Main definitions

* `ContinuousAlternatingMap.metricPairing B n`: the induced pairing of `n`-forms.
* `ContinuousAlternatingMap.curryLeftPairing`: `(α, β) ↦ ((v, u) ↦ P(ι_u α, ι_v β))`.

## Main statements

* `ContinuousAlternatingMap.metricPairing_eq_sum_dualBasis`: the contraction in any basis of
  `⋀ⁿ E` against its dual basis.
* `ContinuousAlternatingMap.metricPairing_eq_sum_powersetCard`, `metricPairing_eq_sum`,
  `metricPairing_eq_sum_of_isOrthoᵢ`: the pairing in a basis and in an orthogonal basis.
* `ContinuousAlternatingMap.metricPairing_swap`, `metricPairing_comm`: symmetry.
* `ContinuousAlternatingMap.metricPairing_compContinuousAlternatingMap`: naturality in the values;
  `metricPairing_map`: naturality under linear isometric equivalences.
* `ContinuousAlternatingMap.metricPairing_succ_apply`: the frame-free recursion, normed spaces.
* `ContinuousAlternatingMap.metricPairing_alternatizeUncurryFin`: the pointwise adjointness
  identity `⟪alternatizeUncurryFin f, β⟫_{n+1} = g^{ab} ⟪f(eₐ), ι_{e_b} β⟫ₙ`.

## Implementation notes

The pairing goes through the exterior powers, which are algebraic, and not through `curryLeft`,
which Mathlib has only on normed spaces: the definition is the contraction
`LinearMap.BilinForm.contraction` by the form `LinearMap.BilinForm.exteriorPower` of the metric, so
it chooses no basis; its continuity in the topology of bounded convergence is that of the finite
sum of `PseudoInnerProductSpace.contraction_exteriorPower_compl₁₂`, through
`ContinuousLinearMap.copy`. The recursion through
`curryLeft` is a theorem on normed spaces. The values are paired by any continuous bilinear map
`B : F →L[ℝ] G →L[ℝ] H`: real forms (`B` the product), forms with values in a Lie algebra with an
invariant inner product (`B = innerSL ℝ`), in vector bundles (`B` a pairing of the fibres), and
complex forms with the Hermitian product (`B (a, b) = conj a * b`, real-bilinear).

## References

* N. Bourbaki, *Algèbre*, Chapitre IX, §1, no. 9 (the bilinear form induced on the exterior
  powers).
* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Chapter 2, pp. 82–83 (metric contraction).
-/

@[expose] public section

open Module PseudoInnerProductSpace exteriorPower

noncomputable section

namespace PseudoInnerProductSpace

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

open Set.powersetCard in
/-- **The induced pairing of alternating maps in a basis**: contracting `B(α̃ ·, β̃ ·)` by the
inverse of the form the metric induces on `⋀ⁿ E` gives
`∑_{i₁ < ⋯ < iₙ} B(α(b_{i₁}, …, b_{iₙ}), β(b^{i₁}, …, b^{iₙ}))`, `bⁱ` the metric dual basis. -/
theorem contraction_exteriorPower_compl₁₂ {F G H : Type*} [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G] [AddCommGroup H] [Module ℝ H] {ι : Type*} [LinearOrder ι]
    [Fintype ι] (b : Basis ι ℝ E) (B : F →ₗ[ℝ] G →ₗ[ℝ] H) {n : ℕ} (α : E [⋀^Fin n]→ₗ[ℝ] F)
    (β : E [⋀^Fin n]→ₗ[ℝ] G) :
    (metricForm.exteriorPower n).contraction (nondegenerate_exteriorPower_metricForm n)
        (B.compl₁₂ (alternatingMapLinearEquiv α) (alternatingMapLinearEquiv β)) =
      ∑ s : Set.powersetCard ι n, B (α (b ∘ ofFinEmbEquiv.symm s))
        (β (metricForm.dualBasis toBilinForm_nondegenerate b ∘ ofFinEmbEquiv.symm s)) := by
  classical
  set c := metricForm.dualBasis (V := E) toBilinForm_nondegenerate b
  have hcb (i : ι) : metricForm (c i) = b.dualBasis i := b.ext fun j ↦ by
    rw [LinearMap.BilinForm.apply_dualBasis_left, Basis.dualBasis_apply_self]
  have hc : (metricForm.exteriorPower n).dualBasis (nondegenerate_exteriorPower_metricForm n)
      (b.exteriorPower n) = c.exteriorPower n := by
    refine DFunLike.coe_injective ((LinearMap.BilinForm.dualBasis_eq_iff _ _ _).2 fun s t ↦ ?_)
    rw [LinearMap.BilinForm.exteriorPower_apply_basis_exteriorPower _ n b c hcb,
      Basis.dualBasis_apply_self]
  rw [LinearMap.BilinForm.contraction_eq_sum _ _ (b.exteriorPower n), hc]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [LinearMap.compl₁₂_apply, basis_apply, basis_apply, ιMulti_family, ιMulti_family,
    alternatingMapLinearEquiv_apply_ιMulti, alternatingMapLinearEquiv_apply_ιMulti]

end PseudoInnerProductSpace

namespace ContinuousAlternatingMap

section Topological

variable {E F G H : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousSMul ℝ E] [FiniteDimensional ℝ E] [PseudoInnerProductSpace ℝ E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [AddCommGroup G] [Module ℝ G]
  [TopologicalSpace G] [IsTopologicalAddGroup G] [ContinuousSMul ℝ G] [AddCommGroup H]
  [Module ℝ H] [TopologicalSpace H] [IsTopologicalAddGroup H] [ContinuousSMul ℝ H] {n : ℕ}

open Set.powersetCard in
/-- The pairing of `n`-forms induced by the metric and a pairing `B` of the values: the
contraction of `B(α̃ ·, β̃ ·)` by the inverse of the bilinear form the metric induces on `⋀ⁿ E`
(Bourbaki, *Algèbre* IX, §1, no. 9), `α̃` the form `α` read on `⋀ⁿ E`. Its continuity is that of
the finite sum `metricPairing_eq_sum_powersetCard`, which `ContinuousLinearMap.copy` replaces by
the contraction, so the value chooses no basis. -/
def metricPairing (B : F →L[ℝ] G →L[ℝ] H) (n : ℕ) :
    (E [⋀^Fin n]→L[ℝ] F) →L[ℝ] (E [⋀^Fin n]→L[ℝ] G) →L[ℝ] H :=
  let P : (E [⋀^Fin n]→L[ℝ] F) →L[ℝ] (E [⋀^Fin n]→L[ℝ] G) →L[ℝ] H :=
    ∑ s : Set.powersetCard (Fin (finrank ℝ E)) n, (ContinuousLinearMap.precomp H (apply ℝ E G
      (metricForm.dualBasis toBilinForm_nondegenerate (Module.finBasis ℝ E) ∘
        ofFinEmbEquiv.symm s))).comp
          (B.comp (apply ℝ E F (Module.finBasis ℝ E ∘ ofFinEmbEquiv.symm s)))
  P.copy (fun α ↦ (P α).copy (fun β ↦ (metricForm.exteriorPower n).contraction
      (nondegenerate_exteriorPower_metricForm n) (B.toLinearMap₁₂.compl₁₂
        (alternatingMapLinearEquiv α.toAlternatingMap)
        (alternatingMapLinearEquiv β.toAlternatingMap)))
      (funext fun β ↦ (contraction_exteriorPower_compl₁₂ (Module.finBasis ℝ E) _ _ _).trans (by
        simp only [P, _root_.sum_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.precomp_apply, apply_apply,
          ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, coe_toAlternatingMap])))
    (funext fun α ↦ ContinuousLinearMap.copy_eq _ _ _)

variable (B : F →L[ℝ] G →L[ℝ] H)

/-- The pairing is the contraction on `⋀ⁿ E`, by definition. -/
theorem metricPairing_apply (α : E [⋀^Fin n]→L[ℝ] F) (β : E [⋀^Fin n]→L[ℝ] G) :
    metricPairing B n α β = (metricForm.exteriorPower n).contraction
      (nondegenerate_exteriorPower_metricForm n) (B.toLinearMap₁₂.compl₁₂
        (alternatingMapLinearEquiv α.toAlternatingMap)
        (alternatingMapLinearEquiv β.toAlternatingMap)) :=
  rfl

open Set.powersetCard in
/-- The pairing of forms over increasing tuples of a basis `bᵢ` with metric dual basis `bⁱ`:
`⟪α, β⟫ₙ = ∑_{i₁ < ⋯ < iₙ} B(α(b_{i₁}, …, b_{iₙ}), β(b^{i₁}, …, b^{iₙ}))`. -/
theorem metricPairing_eq_sum_powersetCard {ι : Type*} [LinearOrder ι] [Fintype ι]
    (b : Basis ι ℝ E) (n : ℕ) (α : E [⋀^Fin n]→L[ℝ] F) (β : E [⋀^Fin n]→L[ℝ] G) :
    metricPairing B n α β = ∑ s : Set.powersetCard ι n, B (α (b ∘ ofFinEmbEquiv.symm s))
      (β (metricForm.dualBasis toBilinForm_nondegenerate b ∘ ofFinEmbEquiv.symm s)) :=
  contraction_exteriorPower_compl₁₂ b _ _ _

/-- **The pairing of forms in any basis `xₛ` of `⋀ⁿ E`**: `⟪α, β⟫ₙ = ∑ₛ B(α̃ xₛ, β̃ xˢ)`, with `xˢ`
the dual basis for the bilinear form the metric induces on `⋀ⁿ E` and `α̃` the form `α` read on
`⋀ⁿ E`. -/
theorem metricPairing_eq_sum_dualBasis {S : Type*} [Fintype S] [DecidableEq S] (n : ℕ)
    (x : Basis S ℝ (⋀[ℝ]^n E)) (α : E [⋀^Fin n]→L[ℝ] F) (β : E [⋀^Fin n]→L[ℝ] G) :
    metricPairing B n α β = ∑ s, B (alternatingMapLinearEquiv α.toAlternatingMap (x s))
      (alternatingMapLinearEquiv β.toAlternatingMap
        ((metricForm.exteriorPower n).dualBasis (nondegenerate_exteriorPower_metricForm n) x
          s)) :=
  LinearMap.BilinForm.contraction_eq_sum _ _ x _

/-- The pairing in a basis `bᵢ` with metric dual basis `bⁱ`:
`⟪α, β⟫ₙ = (n!)⁻¹ ∑_{i₁ … iₙ} B(α(b_{i₁}, …, b_{iₙ}), β(b^{i₁}, …, b^{iₙ}))`, the contraction of
all slots normalized by `n!`. -/
theorem metricPairing_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ E)
    (n : ℕ) (α : E [⋀^Fin n]→L[ℝ] F) (β : E [⋀^Fin n]→L[ℝ] G) :
    metricPairing B n α β = ((n.factorial : ℕ) : ℝ)⁻¹ • ∑ I : Fin n → ι,
      B (α (b ∘ I)) (β (metricForm.dualBasis toBilinForm_nondegenerate b ∘ I)) := by
  let : LinearOrder ι := LinearOrder.lift' _ (Fintype.equivFin ι).injective
  have h := AlternatingMap.sum_apply_comp_apply_comp
    (metricForm.dualBasis toBilinForm_nondegenerate b) B.toLinearMap₁₂ α.toAlternatingMap
    β.toAlternatingMap b
  simp only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, coe_toAlternatingMap] at h
  rw [h, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero), one_smul]
  convert metricPairing_eq_sum_powersetCard B b n α β

/-- On `0`-forms the pairing is `B` on the values. -/
@[simp]
theorem metricPairing_zero_apply (α : E [⋀^Fin 0]→L[ℝ] F) (β : E [⋀^Fin 0]→L[ℝ] G) :
    metricPairing B 0 α β = B (α 0) (β 0) := by
  rw [metricPairing_eq_sum B (Module.finBasis ℝ E), Fintype.sum_unique, Nat.factorial_zero,
    Nat.cast_one, inv_one, one_smul,
    Subsingleton.elim (Module.finBasis ℝ E ∘ (default : Fin 0 → Fin (finrank ℝ E))) (0 : Fin 0 → E),
    Subsingleton.elim (metricForm.dualBasis toBilinForm_nondegenerate (Module.finBasis ℝ E) ∘
      (default : Fin 0 → Fin (finrank ℝ E))) (0 : Fin 0 → E)]

open Set.powersetCard in
/-- **The pairing in an orthogonal basis**, `⟪bᵢ, bⱼ⟫ = 0` for `i ≠ j`:
`⟪α, β⟫ₙ = ∑_{i₁ < ⋯ < iₙ} (∏ⱼ ⟪b_{iⱼ}, b_{iⱼ}⟫)⁻¹ B(α(b_{i₁}, …, b_{iₙ}), β(b_{i₁}, …))`. -/
theorem metricPairing_eq_sum_of_isOrthoᵢ {ι : Type*} [LinearOrder ι] [Fintype ι]
    {b : Basis ι ℝ E} (hb : metricForm.IsOrthoᵢ b) (n : ℕ) (α : E [⋀^Fin n]→L[ℝ] F)
    (β : E [⋀^Fin n]→L[ℝ] G) :
    metricPairing B n α β = ∑ s : Set.powersetCard ι n,
      (∏ j, (pseudoInner ℝ (b (ofFinEmbEquiv.symm s j)) (b (ofFinEmbEquiv.symm s j)))⁻¹) •
        B (α (b ∘ ofFinEmbEquiv.symm s)) (β (b ∘ ofFinEmbEquiv.symm s)) := by
  classical
  rw [metricPairing_eq_sum_powersetCard B b]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hd : metricForm.dualBasis toBilinForm_nondegenerate b ∘ ofFinEmbEquiv.symm s = fun j ↦
      (pseudoInner ℝ (b (ofFinEmbEquiv.symm s j)) (b (ofFinEmbEquiv.symm s j)))⁻¹ •
        (b ∘ ofFinEmbEquiv.symm s) j :=
    funext fun j ↦ dualBasis_of_inner_eq_zero b
      (fun i i' hii' ↦ (metricForm_apply _ _).symm.trans (hb hii')) _
  rw [hd, β.map_smul_univ, map_smul]

/-- **Symmetry**: if `B' y x = B x y`, then `⟪β, α⟫_{B'} = ⟪α, β⟫_B`. -/
theorem metricPairing_swap (B' : G →L[ℝ] F →L[ℝ] H) (h : ∀ x y, B' y x = B x y) (n : ℕ)
    (α : E [⋀^Fin n]→L[ℝ] F) (β : E [⋀^Fin n]→L[ℝ] G) :
    metricPairing B' n β α = metricPairing B n α β := by
  set b := Module.finBasis ℝ E
  set d := metricForm.dualBasis (V := E) toBilinForm_nondegenerate b
  have hdd : metricForm.dualBasis toBilinForm_nondegenerate d = b :=
    LinearMap.BilinForm.dualBasis_dualBasis _ toBilinForm_isSymm b
  rw [metricPairing_eq_sum B' d, metricPairing_eq_sum B b, hdd]
  simp only [h]
  rfl

/-- A symmetric pairing of the values pairs forms symmetrically. -/
theorem metricPairing_comm {B : F →L[ℝ] F →L[ℝ] H} (hB : ∀ x y, B x y = B y x) (n : ℕ)
    (α β : E [⋀^Fin n]→L[ℝ] F) : metricPairing B n α β = metricPairing B n β α :=
  (metricPairing_swap B B (fun x y ↦ hB y x) n α β).symm

/-- **Naturality in the values**: for maps `φF`, `φG`, `φH` of the values compatible with the
pairings, `B (φF u) (φG v) = φH (B₀ u v)`, `⟪φF ∘ α, φG ∘ β⟫_B = φH ⟪α, β⟫_{B₀}`. -/
theorem metricPairing_compContinuousAlternatingMap {F₀ G₀ H₀ : Type*} [AddCommGroup F₀]
    [Module ℝ F₀] [TopologicalSpace F₀] [IsTopologicalAddGroup F₀] [ContinuousSMul ℝ F₀]
    [AddCommGroup G₀] [Module ℝ G₀] [TopologicalSpace G₀] [IsTopologicalAddGroup G₀]
    [ContinuousSMul ℝ G₀] [AddCommGroup H₀] [Module ℝ H₀] [TopologicalSpace H₀]
    [IsTopologicalAddGroup H₀] [ContinuousSMul ℝ H₀] (B₀ : F₀ →L[ℝ] G₀ →L[ℝ] H₀)
    (φF : F₀ →L[ℝ] F) (φG : G₀ →L[ℝ] G) (φH : H₀ →L[ℝ] H)
    (h : ∀ u v, B (φF u) (φG v) = φH (B₀ u v)) (n : ℕ) (α : E [⋀^Fin n]→L[ℝ] F₀)
    (β : E [⋀^Fin n]→L[ℝ] G₀) :
    metricPairing B n (φF.compContinuousAlternatingMap α) (φG.compContinuousAlternatingMap β) =
      φH (metricPairing B₀ n α β) := by
  rw [metricPairing_eq_sum B (Module.finBasis ℝ E), metricPairing_eq_sum B₀ (Module.finBasis ℝ E),
    _root_.map_smul, _root_.map_sum]
  simp only [ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply, h]

/-- **Naturality under linear isometric equivalences**: `⟪α ∘ e, β ∘ e⟫ = ⟪α, β⟫` for
`e : E ≃L[ℝ] E₂` with `⟪e v, e w⟫ = ⟪v, w⟫`. -/
theorem metricPairing_map {E₂ : Type*} [AddCommGroup E₂] [Module ℝ E₂] [TopologicalSpace E₂]
    [ContinuousSMul ℝ E₂] [FiniteDimensional ℝ E₂]
    [PseudoInnerProductSpace ℝ E₂] (e : E ≃L[ℝ] E₂)
    (he : ∀ v w, pseudoInner ℝ (e v) (e w) = pseudoInner ℝ v w) (n : ℕ)
    (α : E₂ [⋀^Fin n]→L[ℝ] F) (β : E₂ [⋀^Fin n]→L[ℝ] G) :
    metricPairing B n (α.compContinuousLinearMap (e : E →L[ℝ] E₂))
        (β.compContinuousLinearMap (e : E →L[ℝ] E₂)) = metricPairing B n α β := by
  set b := Module.finBasis ℝ E
  rw [metricPairing_eq_sum B b, metricPairing_eq_sum B (b.map e.toLinearEquiv),
    dualBasis_map_of_isometry e.toLinearEquiv he b]
  rfl

end Topological

section Normed

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoInnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H] {n : ℕ}

/-- The bilinear map `(α, β) ↦ ((v, u) ↦ P(ι_u α, ι_v β))` of `(n+1)`-forms, for a pairing `P`
of `n`-forms. -/
def curryLeftPairing (P : (E [⋀^Fin n]→L[ℝ] F) →L[ℝ] (E [⋀^Fin n]→L[ℝ] G) →L[ℝ] H) :
    (E [⋀^Fin (n + 1)]→L[ℝ] F) →L[ℝ] (E [⋀^Fin (n + 1)]→L[ℝ] G) →L[ℝ] E →L[ℝ] E →L[ℝ] H :=
  (ContinuousLinearMap.compL ℝ E (E [⋀^Fin n]→L[ℝ] G) (E →L[ℝ] H)).bilinearComp
    (ContinuousLinearMap.precompL E P ∘L
      (curryLeftLI (𝕜 := ℝ) (E := E) (F := F) (n := n)).toContinuousLinearMap)
    (curryLeftLI (𝕜 := ℝ) (E := E) (F := G) (n := n)).toContinuousLinearMap

omit [PseudoInnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
@[simp]
theorem curryLeftPairing_apply (P : (E [⋀^Fin n]→L[ℝ] F) →L[ℝ] (E [⋀^Fin n]→L[ℝ] G) →L[ℝ] H)
    (α : E [⋀^Fin (n + 1)]→L[ℝ] F) (β : E [⋀^Fin (n + 1)]→L[ℝ] G) (v u : E) :
    curryLeftPairing P α β v u = P (α.curryLeft u) (β.curryLeft v) :=
  rfl

variable (B : F →L[ℝ] G →L[ℝ] H)

/-- The recursion in a basis `bᵢ` with metric dual basis `bⁱ`:
`⟪α, β⟫_{n+1} = (n + 1)⁻¹ ∑ᵢ ⟪ι_{bᵢ} α, ι_{bⁱ} β⟫ₙ`. -/
theorem metricPairing_succ_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ E)
    (α : E [⋀^Fin (n + 1)]→L[ℝ] F) (β : E [⋀^Fin (n + 1)]→L[ℝ] G) :
    metricPairing B (n + 1) α β = ((n : ℝ) + 1)⁻¹ • ∑ i, metricPairing B n (α.curryLeft (b i))
      (β.curryLeft (metricForm.dualBasis toBilinForm_nondegenerate b i)) := by
  rw [metricPairing_eq_sum B b, ← (Fin.consEquiv fun _ ↦ ι).sum_comp, Fintype.sum_prod_type]
  simp only [metricPairing_eq_sum B b n, ← Finset.smul_sum, smul_smul, Fin.consEquiv_apply,
    Fin.comp_cons, curryLeft_apply_apply]
  refine congrArg₂ (· • ·) ?_ rfl
  rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, Nat.cast_succ]

/-- The frame-free recursion: `⟪α, β⟫_{n+1} = (n + 1)⁻¹ g^{ab} ⟪ι_{eₐ} α, ι_{e_b} β⟫ₙ`. -/
theorem metricPairing_succ_apply (α : E [⋀^Fin (n + 1)]→L[ℝ] F)
    (β : E [⋀^Fin (n + 1)]→L[ℝ] G) :
    metricPairing B (n + 1) α β = ((n : ℝ) + 1)⁻¹ • metricContraction
      ((metricPairing B n).bilinearComp α.curryLeft β.curryLeft).toLinearMap₁₂ := by
  rw [metricPairing_succ_eq_sum B (Module.finBasis ℝ E),
    metricContraction_eq_sum (Module.finBasis ℝ E)]
  rfl

/-- The recursion in a basis, with the metric dual basis in the first form:
`⟪α, β⟫_{n+1} = (n + 1)⁻¹ ∑ᵢ ⟪ι_{bⁱ} α, ι_{bᵢ} β⟫ₙ`. -/
theorem metricPairing_succ_eq_sum_dualBasis_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ E) (α : E [⋀^Fin (n + 1)]→L[ℝ] F) (β : E [⋀^Fin (n + 1)]→L[ℝ] G) :
    metricPairing B (n + 1) α β = ((n : ℝ) + 1)⁻¹ • ∑ i, metricPairing B n
      (α.curryLeft (metricForm.dualBasis toBilinForm_nondegenerate b i)) (β.curryLeft (b i)) := by
  rw [metricPairing_succ_apply, metricContraction_eq_sum_dualBasis_left b]
  rfl

/-- On one-forms the pairing is the metric contraction `g^{ab} B(α(eₐ), β(e_b))`, the inverse metric
on covectors when `B` is the product. -/
theorem metricPairing_ofSubsingleton (α : E →L[ℝ] F) (β : E →L[ℝ] G) :
    metricPairing B 1 (ofSubsingleton ℝ E F (0 : Fin 1) α)
      (ofSubsingleton ℝ E G (0 : Fin 1) β) =
        metricContraction (B.bilinearComp α β).toLinearMap₁₂ := by
  rw [metricPairing_succ_apply, Nat.cast_zero, zero_add, inv_one, one_smul]
  congr 2
  ext v w
  simp

/-- The real one-forms `⟪v, ·⟫` and `⟪w, ·⟫` pair to `⟪v, w⟫`: the pairing of covectors is the
inverse metric, of either sign in mixed signature. -/
theorem metricPairing_ofSubsingleton_pseudoInnerSL (v w : E) :
    metricPairing (ContinuousLinearMap.mul ℝ ℝ) 1
      (ofSubsingleton ℝ E ℝ (0 : Fin 1) (pseudoInnerSL (𝕜 := ℝ) v))
      (ofSubsingleton ℝ E ℝ (0 : Fin 1) (pseudoInnerSL (𝕜 := ℝ) w)) = pseudoInner ℝ v w := by
  set b := Module.finBasis ℝ E
  rw [metricPairing_ofSubsingleton, metricContraction_eq_sum b, ← metricForm_apply]
  conv_rhs => rw [← (metricForm.dualBasis toBilinForm_nondegenerate b).sum_repr v]
  rw [_root_.map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [_root_.map_smul, LinearMap.smul_apply, LinearMap.BilinForm.dualBasis_repr_apply, smul_eq_mul,
    metricForm_apply, metricForm_apply, real_pseudoInner_comm w]
  rfl

/-- **Positivity fails in mixed signature**, already in degree one: `⟪v, ·⟫` pairs with itself to
`⟪v, v⟫ < 0` for a nonzero spacelike `v`. -/
theorem metricPairing_ofSubsingleton_pseudoInnerSL_self_neg {v : E} (hv : pseudoInner ℝ v v < 0) :
    metricPairing (ContinuousLinearMap.mul ℝ ℝ) 1
      (ofSubsingleton ℝ E ℝ (0 : Fin 1) (pseudoInnerSL (𝕜 := ℝ) v))
      (ofSubsingleton ℝ E ℝ (0 : Fin 1) (pseudoInnerSL (𝕜 := ℝ) v)) < 0 := by
  rwa [metricPairing_ofSubsingleton_pseudoInnerSL]

/-- Swapping the forms swaps the slots of `B`: `⟪β, α⟫_{Bᵀ} = ⟪α, β⟫_B`. -/
theorem metricPairing_flip (n : ℕ) (α : E [⋀^Fin n]→L[ℝ] F) (β : E [⋀^Fin n]→L[ℝ] G) :
    metricPairing B.flip n β α = metricPairing B n α β :=
  metricPairing_swap B B.flip (fun _ _ ↦ rfl) n α β

/-- The pairing is natural in the pairing of the values: `⟪α, β⟫_{L ∘ B} = L ⟪α, β⟫_B`. -/
theorem metricPairing_compL {H' : Type*} [NormedAddCommGroup H'] [NormedSpace ℝ H']
    (L : H →L[ℝ] H') (n : ℕ) (α : E [⋀^Fin n]→L[ℝ] F) (β : E [⋀^Fin n]→L[ℝ] G) :
    metricPairing (ContinuousLinearMap.compL ℝ G H H' L ∘L B) n α β =
      L (metricPairing B n α β) := by
  simpa only [ContinuousLinearMap.id_compContinuousAlternatingMap] using
    metricPairing_compContinuousAlternatingMap (ContinuousLinearMap.compL ℝ G H H' L ∘L B) B
      (.id ℝ F) (.id ℝ G) L (fun _ _ ↦ rfl) n α β

/-- **The pointwise adjointness identity**, in a basis `bᵢ` with metric dual basis `bⁱ`:
`⟪alternatizeUncurryFin f, β⟫_{n+1} = ∑ᵢ ⟪f(bᵢ), ι_{bⁱ} β⟫ₙ`. -/
theorem metricPairing_alternatizeUncurryFin_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ E) :
    ∀ (n : ℕ) (f : E →L[ℝ] E [⋀^Fin n]→L[ℝ] F) (β : E [⋀^Fin (n + 1)]→L[ℝ] G),
      metricPairing B (n + 1) (alternatizeUncurryFin f) β = ∑ i, metricPairing B n (f (b i))
        (β.curryLeft (metricForm.dualBasis toBilinForm_nondegenerate b i))
  | 0, f, β => by
    rw [metricPairing_succ_eq_sum B b]
    simp only [curryLeft_alternatizeUncurryFin_fin_zero, Nat.cast_zero, zero_add, inv_one,
      one_smul]
  | m + 1, f, β => by
    set d := metricForm.dualBasis (V := E) toBilinForm_nondegenerate b with hd
    have hsum (X : E [⋀^Fin (m + 1)]→L[ℝ] F) (Y : E [⋀^Fin (m + 1)]→L[ℝ] G) :
        ∑ i, metricPairing B m (X.curryLeft (b i)) (Y.curryLeft (d i)) =
          ((m : ℝ) + 1) • metricPairing B (m + 1) X Y := by
      rw [metricPairing_succ_eq_sum B b, ← hd, smul_smul, mul_inv_cancel₀ (by positivity),
        one_smul]
    have hterm (i : ι) : metricPairing B (m + 1)
        (alternatizeUncurryFin (((curryLeftLI (𝕜 := ℝ) (E := E) (F := F)
          (n := m)).toContinuousLinearMap ∘L f).flip (b i))) (β.curryLeft (d i)) =
        -∑ j, metricPairing B m ((f (b j)).curryLeft (b i))
          ((β.curryLeft (d j)).curryLeft (d i)) := by
      rw [metricPairing_alternatizeUncurryFin_eq_sum b m, ← hd, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [curryLeft_curryLeft_swap β (d i) (d j), map_neg]
      rfl
    have hc : (((m + 1 : ℕ) : ℝ) + 1)⁻¹ + (((m + 1 : ℕ) : ℝ) + 1)⁻¹ * ((m : ℝ) + 1) = 1 := by
      rw [← mul_one_add, Nat.cast_succ, add_comm 1, inv_mul_cancel₀ (by positivity)]
    rw [metricPairing_succ_eq_sum B b, ← hd]
    simp only [curryLeft_alternatizeUncurryFin, map_sub, _root_.sub_apply, hterm, sub_neg_eq_add,
      Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j ↦ metricPairing B m ((f (b j)).curryLeft (b i))
      ((β.curryLeft (d j)).curryLeft (d i)))]
    simp only [hsum]
    rw [← Finset.smul_sum, smul_add, smul_smul, ← add_smul, hc, one_smul]

/-- **The pointwise adjointness identity**: `⟪alternatizeUncurryFin f, β⟫_{n+1}` is the metric
contraction `g^{ab} ⟪f(eₐ), ι_{e_b} β⟫ₙ`. -/
theorem metricPairing_alternatizeUncurryFin (f : E →L[ℝ] E [⋀^Fin n]→L[ℝ] F)
    (β : E [⋀^Fin (n + 1)]→L[ℝ] G) :
    metricPairing B (n + 1) (alternatizeUncurryFin f) β =
      metricContraction ((metricPairing B n).bilinearComp f β.curryLeft).toLinearMap₁₂ := by
  rw [metricPairing_alternatizeUncurryFin_eq_sum B (Module.finBasis ℝ E),
    metricContraction_eq_sum (Module.finBasis ℝ E)]
  rfl

section InnerProductSpace

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- In an orthonormal basis, the pairing of forms by the inner product of the values is
`(n!)⁻¹ ∑_I ⟪α(b_I), β(b_I)⟫`. -/
theorem metricPairing_innerSL_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ V) (n : ℕ) (α β : V [⋀^Fin n]→L[ℝ] W) :
    metricPairing (innerSL ℝ) n α β =
      ((n.factorial : ℕ) : ℝ)⁻¹ * ∑ I : Fin n → ι, inner ℝ (α (b ∘ I)) (β (b ∘ I)) := by
  rw [metricPairing_eq_sum _ b.toBasis, dualBasis_toBasis_orthonormalBasis, smul_eq_mul,
    OrthonormalBasis.coe_toBasis]
  rfl

/-- In a Euclidean space the pairing of forms by the inner product of the values is positive
semidefinite. In mixed signature positivity can fail, depending on the degree: in degree `0` the
pairing is `B(α(), α())` (`metricPairing_zero_apply`), still nonnegative; in degree one it is the
inverse metric on covectors, negative on `⟪v, ·⟫` for a nonzero spacelike `v`
(`metricPairing_ofSubsingleton_pseudoInnerSL_self_neg`); on top forms it has the sign `(-1)^s` of
the index `s` (`metricPairing_hodgeStar`), positive in signature `(+, -, -)`. -/
theorem metricPairing_innerSL_self_nonneg (n : ℕ) (α : V [⋀^Fin n]→L[ℝ] W) :
    0 ≤ metricPairing (innerSL ℝ) n α α := by
  rw [metricPairing_innerSL_eq_sum (stdOrthonormalBasis ℝ V)]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun I _ ↦ real_inner_self_nonneg)

/-- In a Euclidean space the pairing of forms by the inner product of the values is definite. -/
theorem metricPairing_innerSL_self_eq_zero_iff {n : ℕ} {α : V [⋀^Fin n]→L[ℝ] W} :
    metricPairing (innerSL ℝ) n α α = 0 ↔ α = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, _root_.map_zero]⟩
  set b := stdOrthonormalBasis ℝ V
  rw [metricPairing_innerSL_eq_sum b, mul_eq_zero, inv_eq_zero, Nat.cast_eq_zero] at h
  have hsum := h.resolve_left (Nat.factorial_ne_zero n)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun I _ ↦ real_inner_self_nonneg] at hsum
  refine toAlternatingMap_injective (b.toBasis.ext_alternating fun I _ ↦ ?_)
  have hI := inner_self_eq_zero.1 (hsum I (Finset.mem_univ _))
  simpa [Function.comp_def] using hI

end InnerProductSpace

end Normed

end ContinuousAlternatingMap
