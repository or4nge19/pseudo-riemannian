/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.GroupTheory.Perm.Subgroup
public import PseudoRiemannian.ToMathlib.Topology.Algebra.Module.Alternating.DomCoprod
public import PseudoRiemannian.ToMathlib.Analysis.Normed.Module.Alternating.Basic
public import PseudoRiemannian.ToMathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Bounded exterior multiplication

Exterior multiplication is a bounded bilinear operation, with bound the number of shuffles
times the norm of the coefficient pairing. No dimension or completeness hypothesis is needed.

On `Fin`-indexed forms, `wedgeCLM E a b` bundles `domCoprodCLM` reindexed by `finSumFinEquiv`.
On the underlying alternating maps it is `AlternatingMap.wedgeₗ` (`toAlternatingMap_wedgeCLM`,
by `rfl`): one product, with continuity carried by the operation. It is the family the graded
Leibniz keystones `alternatizeUncurryFin_domCoprodCLM_left` / `_right` alternatize and the map the
chain rule differentiates; statements keep the unbundled spelling (`wedgeCLM_apply` is `rfl`).
A scalar one-form on the left is the right wedge up to the Koszul sign
(`alternatizeUncurryFin_smulRight_eq_neg_one_pow_smul_domCoprodCLM`): the keystone at an empty
block.

The continuous readings of the graded algebra live here too: `domCoprodCLM_assoc` at the honest
pairing generality, `domCoprodCLM_comm`, and the two unit laws. They are the underlying
`AlternatingMap` laws read back through `toAlternatingMap_injective`; continuity is carried by the
operation, not re-proved.

`domCoprodCLM_ofSubsingleton_lsmul`, `domCoprodCLM_ofSubsingleton_flipLinear` and
`domCoprodCLM_ofSubsingleton_curryLeft` are the left-degree-one readings, in the `ofSubsingleton`
spelling that Mathlib's `alternatizeUncurryFin` surface uses. The middle one identifies this
product, at an arbitrary pairing, with `alternatizeUncurryFin (flipLinear c ∘L a)` — the spelling
the contact wedge is built in — so there is one wedge and two readings of it, never two wedges.
They are **upstream candidates kept on purpose**: on forms a one-form factor sits on the
right and the Koszul rule is the general `curryLeft_domCoprodCLM`, through
`DifferentialForm.interiorProduct_wedge_apply_succ`, so the `ofSubsingleton` tower is unreachable
from this library. Unreachable is not deletable here — it is the mathlib-shaped statement.
-/

@[expose] public section

open Equiv
open scoped TensorProduct

noncomputable section

namespace ContinuousAlternatingMap

variable {𝕜 E F G W ι κ : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-! The native normed structures on the nested operator spaces, cached under stable names before
the operator spaces are elaborated: instance search on them is too deep to run at every use. Each
is `inferInstance`; the names are part of the comparator core (`comparator/core.txt`). -/

/-- The operator norm on bilinear maps, cached. -/
local instance instNormedAddCommGroupCLM₂ {𝕜 F G W : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] :
    NormedAddCommGroup (F →L[𝕜] G →L[𝕜] W) := inferInstance

/-- The normed-space structure on bilinear maps, cached. -/
local instance instNormedSpaceCLM₂ {𝕜 F G W : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] :
    NormedSpace 𝕜 (F →L[𝕜] G →L[𝕜] W) := inferInstance

/-- The operator norm on maps from `κ`-forms to `ι ⊕ κ`-forms, cached. -/
local instance instNormedAddCommGroupAltCLM₂ {𝕜 E G W ι κ : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    [Fintype ι] [Fintype κ] :
    NormedAddCommGroup ((E [⋀^κ]→L[𝕜] G) →L[𝕜] (E [⋀^ι ⊕ κ]→L[𝕜] W)) := inferInstance

/-- The normed-space structure on maps from `κ`-forms to `ι ⊕ κ`-forms, cached. -/
local instance instNormedSpaceAltCLM₂ {𝕜 E G W ι κ : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    [Fintype ι] [Fintype κ] :
    NormedSpace 𝕜 ((E [⋀^κ]→L[𝕜] G) →L[𝕜] (E [⋀^ι ⊕ κ]→L[𝕜] W)) := inferInstance

/-- The operator norm on the bilinear exterior products, cached. -/
local instance instNormedAddCommGroupAltCLM₃ {𝕜 E F G W ι κ : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] [Fintype ι] [Fintype κ] :
    NormedAddCommGroup
      ((E [⋀^ι]→L[𝕜] F) →L[𝕜] (E [⋀^κ]→L[𝕜] G) →L[𝕜] (E [⋀^ι ⊕ κ]→L[𝕜] W)) := inferInstance

/-- The normed-space structure on the bilinear exterior products, cached. -/
local instance instNormedSpaceAltCLM₃ {𝕜 E F G W ι κ : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] [Fintype ι] [Fintype κ] :
    NormedSpace 𝕜
      ((E [⋀^ι]→L[𝕜] F) →L[𝕜] (E [⋀^κ]→L[𝕜] G) →L[𝕜] (E [⋀^ι ⊕ κ]→L[𝕜] W)) := inferInstance

/-- Each shuffle has the same bound; there are `choose (card ι + card κ) (card ι)` shuffles. -/
theorem norm_domCoprod_le (B : F →L[𝕜] G →L[𝕜] W)
    (f : E [⋀^ι]→L[𝕜] F) (g : E [⋀^κ]→L[𝕜] G) :
    ‖domCoprod B.toLinearMap₁₂ (B.isBoundedBilinearMap.continuous.congr fun _ => rfl) f g‖ ≤
      ((Fintype.card ι + Fintype.card κ).choose (Fintype.card ι) : ℝ) * ‖B‖ * ‖f‖ * ‖g‖ := by
  classical
  refine opNorm_le_bound _ (by positivity) fun v => ?_
  rw [domCoprod_apply]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ σ : Perm.ModSumCongr ι κ,
      ‖TensorProduct.lift B.toLinearMap₁₂
        (AlternatingMap.domCoprod.summand f.toAlternatingMap g.toAlternatingMap σ v)‖ ≤
        ‖B‖ * ‖f‖ * ‖g‖ * ∏ i, ‖v i‖ := by
    intro σ
    induction σ using Quotient.inductionOn' with | h σ =>
      change ‖TensorProduct.lift B.toLinearMap₁₂
        (Perm.sign σ • (f (v ∘ σ ∘ Sum.inl) ⊗ₜ[𝕜] g (v ∘ σ ∘ Sum.inr)))‖ ≤ _
      rw [Units.smul_def, _root_.map_zsmul, TensorProduct.lift.tmul,
        norm_isUnit_zsmul _ (Perm.sign σ).isUnit]
      calc ‖B (f (v ∘ σ ∘ Sum.inl)) (g (v ∘ σ ∘ Sum.inr))‖
          ≤ ‖B‖ * ‖f (v ∘ σ ∘ Sum.inl)‖ * ‖g (v ∘ σ ∘ Sum.inr)‖ := B.le_opNorm₂ _ _
        _ ≤ ‖B‖ * (‖f‖ * ∏ i, ‖v (σ (Sum.inl i))‖) *
            (‖g‖ * ∏ i, ‖v (σ (Sum.inr i))‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (f.le_opNorm _) (norm_nonneg B))
            (g.le_opNorm _) (norm_nonneg _) (by positivity)
        _ = ‖B‖ * ‖f‖ * ‖g‖ * ∏ i, ‖v (σ i)‖ := by
          rw [Fintype.prod_sum_type]
          ring
        _ = ‖B‖ * ‖f‖ * ‖g‖ * ∏ i, ‖v i‖ := by
          congr 1
          exact Equiv.prod_comp σ (fun i => ‖v i‖)
  calc ∑ σ : Perm.ModSumCongr ι κ, ‖_‖
      ≤ ∑ _σ : Perm.ModSumCongr ι κ, ‖B‖ * ‖f‖ * ‖g‖ * ∏ i, ‖v i‖ :=
        Finset.sum_le_sum fun σ _ => hterm σ
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Equiv.Perm.sumCongrHom.card_quotient, nsmul_eq_mul]
      ring

/-- Exterior multiplication with a fixed pairing, as a continuous bilinear map. -/
def domCoprodBilin {𝕜 E F G W ι κ : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (B : F →L[𝕜] G →L[𝕜] W) :
    (E [⋀^ι]→L[𝕜] F) →L[𝕜] (E [⋀^κ]→L[𝕜] G) →L[𝕜] (E [⋀^ι ⊕ κ]→L[𝕜] W) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ 𝕜 (domCoprod B.toLinearMap₁₂ (B.isBoundedBilinearMap.continuous.congr
      fun _ => rfl))
      (domCoprod_add_left _ _) (domCoprod_smul_left _ _)
      (domCoprod_add_right _ _) (domCoprod_smul_right _ _))
    (((Fintype.card ι + Fintype.card κ).choose (Fintype.card ι) : ℝ) * ‖B‖)
    (norm_domCoprod_le B)

theorem domCoprodBilin_apply (B : F →L[𝕜] G →L[𝕜] W)
    (f : E [⋀^ι]→L[𝕜] F) (g : E [⋀^κ]→L[𝕜] G) :
    domCoprodBilin B f g = domCoprod B.toLinearMap₁₂
      (by simpa only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply]
        using B.isBoundedBilinearMap.continuous) f g := rfl

theorem domCoprodBilin_add (B C : F →L[𝕜] G →L[𝕜] W) :
    domCoprodBilin (E := E) (ι := ι) (κ := κ) (B + C) = domCoprodBilin B + domCoprodBilin C := by
  refine ContinuousLinearMap.ext fun f => ContinuousLinearMap.ext fun g => ?_
  simp only [_root_.add_apply, domCoprodBilin_apply, _root_.map_add]
  exact domCoprod_pairing_add _ _
    (by simpa only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply]
      using B.isBoundedBilinearMap.continuous)
    (by simpa only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply]
      using C.isBoundedBilinearMap.continuous) f g

theorem domCoprodBilin_smul (c : 𝕜) (B : F →L[𝕜] G →L[𝕜] W) :
    domCoprodBilin (E := E) (ι := ι) (κ := κ) (c • B) = c • domCoprodBilin B := by
  refine ContinuousLinearMap.ext fun f => ContinuousLinearMap.ext fun g => ?_
  simp only [_root_.smul_apply, domCoprodBilin_apply, _root_.map_smul]
  exact domCoprod_pairing_smul c _
    (by simpa only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply]
      using B.isBoundedBilinearMap.continuous) f g

theorem norm_domCoprodBilin_le (B : F →L[𝕜] G →L[𝕜] W) :
    ‖domCoprodBilin (E := E) (ι := ι) (κ := κ) B‖ ≤
      ((Fintype.card ι + Fintype.card κ).choose (Fintype.card ι) : ℝ) * ‖B‖ :=
  LinearMap.mkContinuous₂_norm_le _ (by positivity) _

/-- Exterior multiplication is linear in the pairing. -/
def domCoprodLinear {𝕜 E F G W ι κ : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] :
    (F →L[𝕜] G →L[𝕜] W) →ₗ[𝕜]
      ((E [⋀^ι]→L[𝕜] F) →L[𝕜] (E [⋀^κ]→L[𝕜] G) →L[𝕜] (E [⋀^ι ⊕ κ]→L[𝕜] W)) where
  toFun := domCoprodBilin
  map_add' := domCoprodBilin_add
  map_smul' := domCoprodBilin_smul

/-- Exterior multiplication is continuous and linear in the pairing and in each factor. -/
def domCoprodCLM {𝕜 : Type*} (E : Type*) {F G W : Type*} (ι κ : Type*)
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] :
    (F →L[𝕜] G →L[𝕜] W) →L[𝕜]
    (E [⋀^ι]→L[𝕜] F) →L[𝕜] (E [⋀^κ]→L[𝕜] G) →L[𝕜] (E [⋀^ι ⊕ κ]→L[𝕜] W) :=
  (domCoprodLinear (𝕜 := 𝕜) (E := E) (F := F) (G := G) (W := W) (ι := ι) (κ := κ)).mkContinuous
    ((Fintype.card ι + Fintype.card κ).choose (Fintype.card ι) : ℝ)
    fun B => norm_domCoprodBilin_le (𝕜 := 𝕜) (E := E) (F := F) (G := G) (W := W)
      (ι := ι) (κ := κ) B

@[simp] theorem domCoprodCLM_apply (B : F →L[𝕜] G →L[𝕜] W)
    (f : E [⋀^ι]→L[𝕜] F) (g : E [⋀^κ]→L[𝕜] G) :
    domCoprodCLM E ι κ B f g = domCoprod B.toLinearMap₁₂
      (by simpa only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply]
        using B.isBoundedBilinearMap.continuous) f g := rfl

/-- An empty right block: the trilinear map evaluates as the coefficient pairing. -/
theorem domCoprodCLM_apply_of_isEmpty_right [IsEmpty κ] (B : F →L[𝕜] G →L[𝕜] W)
    (f : E [⋀^ι]→L[𝕜] F) (g : E [⋀^κ]→L[𝕜] G) (v : ι ⊕ κ → E) :
    domCoprodCLM E ι κ B f g v = B (f (v ∘ Sum.inl)) (g (v ∘ Sum.inr)) := by
  rw [domCoprodCLM_apply, domCoprod_apply_of_isEmpty_right]
  simp only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply]

/-- An empty left block: the trilinear map evaluates as the coefficient pairing. -/
theorem domCoprodCLM_apply_of_isEmpty_left [IsEmpty ι] (B : F →L[𝕜] G →L[𝕜] W)
    (f : E [⋀^ι]→L[𝕜] F) (g : E [⋀^κ]→L[𝕜] G) (v : ι ⊕ κ → E) :
    domCoprodCLM E ι κ B f g v = B (f (v ∘ Sum.inl)) (g (v ∘ Sum.inr)) := by
  rw [domCoprodCLM_apply, domCoprod_apply_of_isEmpty_left]
  simp only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply]

theorem norm_domCoprodCLM_le :
    ‖domCoprodCLM (𝕜 := 𝕜) (F := F) (G := G) (W := W) E ι κ‖ ≤
      ((Fintype.card ι + Fintype.card κ).choose (Fintype.card ι) : ℝ) :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- `domCoprodCLM` reindexed by `finSumFinEquiv`: exterior multiplication of `Fin`-indexed maps as
one continuous trilinear map, the family `alternatizeUncurryFin` and the chain rule consume.
Statements keep the unbundled spelling (`wedgeCLM_apply` is `rfl`). -/
def wedgeCLM {𝕜 : Type*} (E : Type*) {F G W : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] (a b : ℕ) :
    (F →L[𝕜] G →L[𝕜] W) →L[𝕜]
      (E [⋀^Fin a]→L[𝕜] F) →L[𝕜] (E [⋀^Fin b]→L[𝕜] G) →L[𝕜] E [⋀^Fin (a + b)]→L[𝕜] W :=
  ContinuousLinearMap.compL 𝕜 (E [⋀^Fin a]→L[𝕜] F)
      ((E [⋀^Fin b]→L[𝕜] G) →L[𝕜] E [⋀^Fin a ⊕ Fin b]→L[𝕜] W)
      ((E [⋀^Fin b]→L[𝕜] G) →L[𝕜] E [⋀^Fin (a + b)]→L[𝕜] W)
      (ContinuousLinearMap.compL 𝕜 (E [⋀^Fin b]→L[𝕜] G) (E [⋀^Fin a ⊕ Fin b]→L[𝕜] W)
        (E [⋀^Fin (a + b)]→L[𝕜] W)
        (domDomCongrₗᵢ finSumFinEquiv).toContinuousLinearEquiv.toContinuousLinearMap) ∘L
    domCoprodCLM E (Fin a) (Fin b)

@[simp] theorem wedgeCLM_apply {a b : ℕ} (B : F →L[𝕜] G →L[𝕜] W) (f : E [⋀^Fin a]→L[𝕜] F)
    (g : E [⋀^Fin b]→L[𝕜] G) :
    wedgeCLM E a b B f g = (domCoprodCLM E (Fin a) (Fin b) B f g).domDomCongr finSumFinEquiv :=
  rfl

/-- The continuous exterior product is `AlternatingMap.wedgeₗ` on the underlying maps. -/
theorem toAlternatingMap_wedgeCLM {a b : ℕ} (B : F →L[𝕜] G →L[𝕜] W) (f : E [⋀^Fin a]→L[𝕜] F)
    (g : E [⋀^Fin b]→L[𝕜] G) :
    (wedgeCLM E a b B f g).toAlternatingMap =
      AlternatingMap.wedgeₗ B.toLinearMap₁₂ f.toAlternatingMap g.toAlternatingMap :=
  rfl

/-- Exterior multiplication by a scalar one-form is the alternatization of the uncurried
product: the `(1, k)`-shuffle sum is Mathlib's `alternatizeUncurryFin`, after the degree
identification `Fin (1 + k) ≃ Fin (k + 1)`. -/
theorem domCoprodCLM_ofSubsingleton_lsmul {k : ℕ} (a : E →L[𝕜] 𝕜) (g : E [⋀^Fin k]→L[𝕜] F) :
    (domCoprodCLM E (Fin 1) (Fin k) (ContinuousLinearMap.lsmul 𝕜 𝕜)
        (ofSubsingleton 𝕜 E 𝕜 (0 : Fin 1) a) g).domDomCongr
          (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 k))) =
      alternatizeUncurryFin (a.smulRight g) := by
  ext w
  have hL : (domCoprodCLM E (Fin 1) (Fin k) (ContinuousLinearMap.lsmul 𝕜 𝕜)
        (ofSubsingleton 𝕜 E 𝕜 (0 : Fin 1) a) g).domDomCongr
          (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 k))) w =
      TensorProduct.lift (ContinuousLinearMap.lsmul 𝕜 𝕜).toLinearMap₁₂
        ((AlternatingMap.ofSubsingleton 𝕜 E 𝕜 (0 : Fin 1) (a : E →ₗ[𝕜] 𝕜)).domCoprod
          g.toAlternatingMap (w ∘ finSumFinEquiv.trans (finCongr (Nat.add_comm 1 k)))) := rfl
  rw [hL, AlternatingMap.domCoprod_ofSubsingleton_apply, alternatizeUncurryFin_apply,
    _root_.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, TensorProduct.lift.tmul]
  rfl

/-- Koszul rule at left degree one, for an arbitrary coefficient pairing (Bourbaki, *Variétés*
7.8.4 (6) with `d = 1`): contracting splits off the paired value of the one-form and pushes the
contraction into the right factor. -/
theorem domCoprodCLM_ofSubsingleton_curryLeft {k : ℕ} (B : F →L[𝕜] G →L[𝕜] W)
    (a : E →L[𝕜] F)
    (g : E [⋀^Fin (k + 1)]→L[𝕜] G) (x : E) (u : Fin (k + 1) → E) :
    domCoprodCLM E (Fin 1) (Fin (k + 1)) B (ofSubsingleton 𝕜 E F (0 : Fin 1) a) g
        (Fin.cons x u ∘ finSumFinEquiv.trans (finCongr (Nat.add_comm 1 (k + 1)))) =
      B (a x) (g u) -
        domCoprodCLM E (Fin 1) (Fin k) B (ofSubsingleton 𝕜 E F (0 : Fin 1) a) (g.curryLeft x)
          (u ∘ finSumFinEquiv.trans (finCongr (Nat.add_comm 1 k))) := by
  have hA := AlternatingMap.domCoprod_ofSubsingleton_curryLeft (R := 𝕜) (M := E) (F := F) (G := G)
    (a : E →ₗ[𝕜] F) g.toAlternatingMap x u
  have hgoal : domCoprodCLM E (Fin 1) (Fin (k + 1)) B (ofSubsingleton 𝕜 E F (0 : Fin 1) a) g
        (Fin.cons x u ∘ finSumFinEquiv.trans (finCongr (Nat.add_comm 1 (k + 1)))) =
      TensorProduct.lift B.toLinearMap₁₂
        ((AlternatingMap.ofSubsingleton 𝕜 E F (0 : Fin 1) (a : E →ₗ[𝕜] F)).domCoprod
          g.toAlternatingMap
          (Fin.cons x u ∘ finSumFinEquiv.trans (finCongr (Nat.add_comm 1 (k + 1))))) := rfl
  rw [hgoal, hA, map_sub, TensorProduct.lift.tmul]
  rfl

/-- **Left degree one for an arbitrary pairing, in the `alternatizeUncurryFin` spelling**:
wedging a vector-valued one-form `a` onto a coefficient form `g` is the alternatization of the
family `x ↦ B (a x) (g ·)`, after the degree identification `Fin (1 + k) ≃ Fin (k + 1)`. The
scalar case is `domCoprodCLM_ofSubsingleton_lsmul`; through `flipLinear` this is the product
`FiniteJetBundle.contactWedgeModel` and `FiniteJetBundle.contactWedge` use, so the `θ`-wedge is
this one wedge at left degree one, not a second one. -/
theorem domCoprodCLM_ofSubsingleton_flipLinear {k : ℕ} (B : F →L[𝕜] G →L[𝕜] W) (a : E →L[𝕜] F)
    (g : E [⋀^Fin k]→L[𝕜] G) :
    (domCoprodCLM E (Fin 1) (Fin k) B (ofSubsingleton 𝕜 E F (0 : Fin 1) a) g).domDomCongr
        (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 k))) =
      alternatizeUncurryFin (flipLinear (B.flip.compContinuousAlternatingMap g) ∘L a) := by
  ext w
  have hL : (domCoprodCLM E (Fin 1) (Fin k) B (ofSubsingleton 𝕜 E F (0 : Fin 1) a) g).domDomCongr
        (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 k))) w =
      TensorProduct.lift B.toLinearMap₁₂
        ((AlternatingMap.ofSubsingleton 𝕜 E F (0 : Fin 1) (a : E →ₗ[𝕜] F)).domCoprod
          g.toAlternatingMap (w ∘ finSumFinEquiv.trans (finCongr (Nat.add_comm 1 k)))) := rfl
  rw [hL, AlternatingMap.domCoprod_ofSubsingleton_apply, alternatizeUncurryFin_apply,
    _root_.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, TensorProduct.lift.tmul]
  rfl

section CurryLeftDomCoprod

variable {a b : ℕ}

/-- **The Koszul rule for exterior multiplication** (Bourbaki, *Variétés* 7.8.4 (6)), for
continuous alternating maps at arbitrary degrees and an arbitrary continuous coefficient pairing:
contraction of a product is a graded derivation. Only the term whose left degree was lowered
needs a reindexing, `Fin (a + (b + 1)) ≃ Fin ((a + 1) + b)`; `Nat.add` reduces on the other.
Continuity is carried by the operations, so this is `AlternatingMap.curryLeft_wedgeₗ` read
back through `toAlternatingMap_injective`. -/
theorem curryLeft_domCoprodCLM (B : F →L[𝕜] G →L[𝕜] W) (f : E [⋀^Fin (a + 1)]→L[𝕜] F)
    (g : E [⋀^Fin (b + 1)]→L[𝕜] G) (x : E) :
    curryLeft (n := a + 1 + b)
        ((domCoprodCLM E (Fin (a + 1)) (Fin (b + 1)) B f g).domDomCongr
          (finSumFinEquiv (m := a + 1) (n := b + 1))) x =
      ((domCoprodCLM E (Fin a) (Fin (b + 1)) B (f.curryLeft x) g).domDomCongr
            finSumFinEquiv).domDomCongr (finCongr (Nat.succ_add a b).symm) +
        (-1 : ℤ) ^ (a + 1) •
          (domCoprodCLM E (Fin (a + 1)) (Fin b) B f (g.curryLeft x)).domDomCongr
            finSumFinEquiv := by
  refine toAlternatingMap_injective ?_
  refine Eq.trans (toAlternatingMap_curryLeft _ x) ?_
  exact AlternatingMap.curryLeft_wedgeₗ B.toLinearMap₁₂ f.toAlternatingMap g.toAlternatingMap x

/-- Precomposition with a continuous linear map distributes over the reindexed exterior
product: `(f ∧ g) ∘ A = (f ∘ A) ∧ (g ∘ A)`. -/
theorem domDomCongr_domCoprodCLM_compContinuousLinearMap {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] (B : F →L[𝕜] G →L[𝕜] W) (f : E [⋀^Fin a]→L[𝕜] F)
    (g : E [⋀^Fin b]→L[𝕜] G) (A : E' →L[𝕜] E) :
    ((domCoprodCLM E (Fin a) (Fin b) B f g).domDomCongr finSumFinEquiv).compContinuousLinearMap
        A =
      (domCoprodCLM E' (Fin a) (Fin b) B (f.compContinuousLinearMap A)
        (g.compContinuousLinearMap A)).domDomCongr finSumFinEquiv :=
  (domDomCongr_compContinuousLinearMap finSumFinEquiv _ A).symm.trans
    (congrArg (domDomCongr finSumFinEquiv)
      (domCoprod_compContinuousLinearMap B.toLinearMap₁₂
        (by simpa only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply]
          using B.isBoundedBilinearMap.continuous) f g A).symm)

/-- The Koszul rule for a contraction followed by precomposition with a continuous linear map,
Bourbaki, *Variétés* 8.6.2 (2) at the fibre: the contracted product, read back along `A`, is the
product of the contracted factor with the other factor read back along `A`, up to the sign and
the one reindexing of `curryLeft_domCoprodCLM`. -/
theorem curryLeft_domDomCongr_domCoprodCLM_compContinuousLinearMap {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] (B : F →L[𝕜] G →L[𝕜] W)
    (f : E [⋀^Fin (a + 1)]→L[𝕜] F) (g : E [⋀^Fin (b + 1)]→L[𝕜] G) (x : E) (A : E' →L[𝕜] E) :
    (curryLeft (n := a + 1 + b)
        ((domCoprodCLM E (Fin (a + 1)) (Fin (b + 1)) B f g).domDomCongr
          (finSumFinEquiv (m := a + 1) (n := b + 1))) x).compContinuousLinearMap A =
      ((domCoprodCLM E' (Fin a) (Fin (b + 1)) B ((f.curryLeft x).compContinuousLinearMap A)
            (g.compContinuousLinearMap A)).domDomCongr finSumFinEquiv).domDomCongr
          (finCongr (Nat.succ_add a b).symm) +
        (-1 : ℤ) ^ (a + 1) •
          (domCoprodCLM E' (Fin (a + 1)) (Fin b) B (f.compContinuousLinearMap A)
            ((g.curryLeft x).compContinuousLinearMap A)).domDomCongr finSumFinEquiv := by
  rw [curryLeft_domCoprodCLM, ← domDomCongr_domCoprodCLM_compContinuousLinearMap,
    ← domDomCongr_domCoprodCLM_compContinuousLinearMap, domDomCongr_compContinuousLinearMap]
  ext v
  simp only [compContinuousLinearMap_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply]

end CurryLeftDomCoprod

section Leibniz

variable {a b : ℕ}

/-- **Graded Leibniz keystone, right factor**, for continuous alternating maps: alternatizing the
family `u ↦ f ∧ A u` gives `(-1) ^ a • f ∧ alternatizeUncurryFin A`. On the underlying maps the
family is a partial application of `AlternatingMap.wedgeₗ`, whose keystone this is. -/
theorem alternatizeUncurryFin_domCoprodCLM_right (B : F →L[𝕜] G →L[𝕜] W)
    (f : E [⋀^Fin a]→L[𝕜] F) (A : E →L[𝕜] E [⋀^Fin b]→L[𝕜] G) :
    alternatizeUncurryFin (wedgeCLM E a b B f ∘L A) =
      (-1 : ℤ) ^ a •
        (domCoprodCLM E (Fin a) (Fin (b + 1)) B f (alternatizeUncurryFin A)).domDomCongr
          finSumFinEquiv := by
  refine toAlternatingMap_injective ?_
  rw [toAlternatingMap_alternatizeUncurryFin]
  refine (AlternatingMap.alternatizeUncurryFin_wedgeₗ_right B.toLinearMap₁₂ f.toAlternatingMap
    (toAlternatingMapLinear ∘ₗ (A : E →ₗ[𝕜] E [⋀^Fin b]→L[𝕜] G))).trans ?_
  rw [← toAlternatingMap_alternatizeUncurryFin]
  rfl

/-- **Graded Leibniz keystone, left factor**, for continuous alternating maps: alternatizing the
family `u ↦ A u ∧ g` gives `alternatizeUncurryFin A ∧ g`, reindexed because the raised degree
sits on the left summand. -/
theorem alternatizeUncurryFin_domCoprodCLM_left (B : F →L[𝕜] G →L[𝕜] W)
    (A : E →L[𝕜] E [⋀^Fin a]→L[𝕜] F) (g : E [⋀^Fin b]→L[𝕜] G) :
    alternatizeUncurryFin ((wedgeCLM E a b B).flip g ∘L A) =
      ((domCoprodCLM E (Fin (a + 1)) (Fin b) B (alternatizeUncurryFin A) g).domDomCongr
          finSumFinEquiv).domDomCongr (finCongr (by omega : (a + 1) + b = (a + b) + 1)) := by
  refine toAlternatingMap_injective ?_
  rw [toAlternatingMap_alternatizeUncurryFin]
  refine (AlternatingMap.alternatizeUncurryFin_wedgeₗ_left B.toLinearMap₁₂
    (toAlternatingMapLinear ∘ₗ (A : E →ₗ[𝕜] E [⋀^Fin a]→L[𝕜] F)) g.toAlternatingMap).trans ?_
  rw [← toAlternatingMap_alternatizeUncurryFin]
  rfl

end Leibniz

section GradedAlgebra

variable {a b c : ℕ}

private theorem toAlternatingMap_domCoprodCLM_domDomCongr {n : ℕ} (hn : a + b = n)
    (B : F →L[𝕜] G →L[𝕜] W) (f : E [⋀^Fin a]→L[𝕜] F) (g : E [⋀^Fin b]→L[𝕜] G) :
    (((domCoprodCLM E (Fin a) (Fin b) B f g).domDomCongr finSumFinEquiv).domDomCongr
        (finCongr hn)).toAlternatingMap =
      ((TensorProduct.lift B.toLinearMap₁₂).compAlternatingMap
        ((f.toAlternatingMap.domCoprod g.toAlternatingMap).domDomCongr
          finSumFinEquiv)).domDomCongr (finCongr hn) :=
  rfl

private theorem flip_toLinearMap₁₂ (B : F →L[𝕜] G →L[𝕜] W) :
    (B.flip).toLinearMap₁₂ = B.toLinearMap₁₂.flip :=
  LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl

/-- **Graded commutativity** for continuous alternating maps (Bourbaki, *Variétés* 7.8.3):
swapping the factors and the pairing costs the Koszul sign and the reindexing
`Fin (b + a) ≃ Fin (a + b)`. -/
theorem domCoprodCLM_comm (B : F →L[𝕜] G →L[𝕜] W) (f : E [⋀^Fin a]→L[𝕜] F)
    (g : E [⋀^Fin b]→L[𝕜] G) :
    (domCoprodCLM E (Fin a) (Fin b) B f g).domDomCongr finSumFinEquiv =
      (-1 : ℤ) ^ (a * b) •
        (((domCoprodCLM E (Fin b) (Fin a) B.flip g f).domDomCongr
          finSumFinEquiv).domDomCongr (finCongr (Nat.add_comm b a))) := by
  refine toAlternatingMap_injective ?_
  have hz : ∀ X : E [⋀^Fin (a + b)]→L[𝕜] W,
      ((-1 : ℤ) ^ (a * b) • X).toAlternatingMap = (-1 : ℤ) ^ (a * b) • X.toAlternatingMap :=
    fun X ↦ map_zsmul (toAlternatingMapLinear (R := 𝕜)) ((-1 : ℤ) ^ (a * b)) X
  rw [hz, toAlternatingMap_domCoprodCLM_domDomCongr (Nat.add_comm b a) B.flip g f,
    flip_toLinearMap₁₂]
  exact AlternatingMap.wedgeₗ_comm B.toLinearMap₁₂ f.toAlternatingMap g.toAlternatingMap

/-- A `0`-form on the right pairs into the coefficients; `a + 0` reduces, so nothing is
reindexed. -/
theorem domCoprodCLM_fin_zero_right (B : F →L[𝕜] G →L[𝕜] W) (f : E [⋀^Fin a]→L[𝕜] F)
    (g : E [⋀^Fin 0]→L[𝕜] G) :
    (domCoprodCLM E (Fin a) (Fin 0) B f g).domDomCongr finSumFinEquiv =
      (B.flip (g ![])).compContinuousAlternatingMap f :=
  toAlternatingMap_injective
    (AlternatingMap.wedgeₗ_fin_zero_right B.toLinearMap₁₂ f.toAlternatingMap g.toAlternatingMap)

/-- A `0`-form on the left pairs into the coefficients, after `Fin (0 + b) ≃ Fin b`. -/
theorem domCoprodCLM_fin_zero_left (B : F →L[𝕜] G →L[𝕜] W) (f : E [⋀^Fin 0]→L[𝕜] F)
    (g : E [⋀^Fin b]→L[𝕜] G) :
    (domCoprodCLM E (Fin 0) (Fin b) B f g).domDomCongr finSumFinEquiv =
      (B (f ![])).compContinuousAlternatingMap
        (g.domDomCongr (finCongr (Nat.zero_add b).symm)) :=
  toAlternatingMap_injective
    (AlternatingMap.wedgeₗ_fin_zero_left B.toLinearMap₁₂ f.toAlternatingMap g.toAlternatingMap)

/-- **A scalar one-form on the left is the right wedge up to the Koszul sign**: alternatizing
`u ↦ ξ u • f`, the product `ξ ∧ f`, is `(-1) ^ a` times `f ∧ ξ` in the `ofSubsingleton` spelling.
It is the right keystone at an empty right block, `ξ` read through `constOfIsEmptyLIE`. -/
theorem alternatizeUncurryFin_smulRight_eq_neg_one_pow_smul_domCoprodCLM (ξ : E →L[𝕜] 𝕜)
    (f : E [⋀^Fin a]→L[𝕜] F) :
    alternatizeUncurryFin (ξ.smulRight f) =
      (-1 : ℤ) ^ a • (domCoprodCLM E (Fin a) (Fin 1) (ContinuousLinearMap.lsmul 𝕜 𝕜).flip f
        (ofSubsingleton 𝕜 E 𝕜 (0 : Fin 1) ξ)).domDomCongr finSumFinEquiv := by
  refine Eq.trans ?_ ((alternatizeUncurryFin_domCoprodCLM_right (b := 0)
    (ContinuousLinearMap.lsmul 𝕜 𝕜).flip f (constOfIsEmptyLIE 𝕜 E 𝕜 (Fin 0) ∘L ξ)).trans ?_)
  · refine congrArg alternatizeUncurryFin (ContinuousLinearMap.ext fun u => ?_)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, wedgeCLM_apply,
      domCoprodCLM_fin_zero_right]
    ext v
    simp
  · rw [alternatizeUncurryFin_constOfIsEmptyLIE_comp]

section Assoc

variable {F₁₂ G₂₃ F₃ : Type*} [NormedAddCommGroup F₁₂] [NormedSpace 𝕜 F₁₂]
  [NormedAddCommGroup G₂₃] [NormedSpace 𝕜 G₂₃] [NormedAddCommGroup F₃] [NormedSpace 𝕜 F₃]

/-- **Associativity** for continuous alternating maps, at the honest pairing generality
(Bourbaki, *Variétés* 7.8.3). -/
theorem domCoprodCLM_assoc (B₁₂ : F →L[𝕜] G →L[𝕜] F₁₂) (B₁₂₃ : F₁₂ →L[𝕜] F₃ →L[𝕜] W)
    (B₂₃ : G →L[𝕜] F₃ →L[𝕜] G₂₃) (B₁₂₃' : F →L[𝕜] G₂₃ →L[𝕜] W)
    (hB : ∀ (x : F) (y : G) (z : F₃), B₁₂₃ (B₁₂ x y) z = B₁₂₃' x (B₂₃ y z))
    (f : E [⋀^Fin a]→L[𝕜] F) (g : E [⋀^Fin b]→L[𝕜] G) (h : E [⋀^Fin c]→L[𝕜] F₃) :
    (domCoprodCLM E (Fin (a + b)) (Fin c) B₁₂₃
          ((domCoprodCLM E (Fin a) (Fin b) B₁₂ f g).domDomCongr finSumFinEquiv)
          h).domDomCongr finSumFinEquiv =
      ((domCoprodCLM E (Fin a) (Fin (b + c)) B₁₂₃' f
            ((domCoprodCLM E (Fin b) (Fin c) B₂₃ g h).domDomCongr
              finSumFinEquiv)).domDomCongr finSumFinEquiv).domDomCongr
        (finCongr (add_assoc a b c).symm) :=
  toAlternatingMap_injective
    (AlternatingMap.wedgeₗ_assoc B₁₂.toLinearMap₁₂ B₁₂₃.toLinearMap₁₂ B₂₃.toLinearMap₁₂
      B₁₂₃'.toLinearMap₁₂ hB f.toAlternatingMap g.toAlternatingMap h.toAlternatingMap)

end Assoc

end GradedAlgebra

end ContinuousAlternatingMap
