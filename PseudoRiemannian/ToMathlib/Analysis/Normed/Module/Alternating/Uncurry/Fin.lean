/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import PseudoRiemannian.ToMathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Currying the alternatization of an uncurried alternating map

Mathlib has `ContinuousAlternatingMap.alternatizeUncurryFin_curryLeft`, one of the two composites
of `curryLeft` with `alternatizeUncurryFin`. This file owns the other one: inserting a vector into
slot `0` of `alternatizeUncurryFin f` splits off the head term `f x` and leaves the alternatization
of the curried tail. With `f = a.smulRight η` for a scalar linear form `a` this is the Koszul
identity of Bourbaki, *Variétés* 7.8.4 (5)–(6), the anticommutation of `a ∧ ·` with insertion.

It also owns the naturality of `alternatizeUncurryFin` under precomposition by a continuous linear
map, which is the fibre of the pullback rule for `a ∧ ·`; the antisymmetry of a twice-alternatized
bilinear map, which is the companion of Mathlib's
`alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_of_symmetric`; and the Leibniz rule for the
slot-sum derivation `fderivCompContinuousLinearMap (.id 𝕜 E) A` across `a ∧ ·`, the fibre of the
Lie-derivative Leibniz rule of Bourbaki, *Variétés* 8.4.8 (8).

Upstream target: `Mathlib/Analysis/Normed/Module/Alternating/Uncurry/Fin.lean`, next to
`alternatizeUncurryFin_curryLeft`.

## Main results

* `ContinuousAlternatingMap.curryLeft_alternatizeUncurryFin`
* `ContinuousAlternatingMap.curryLeft_alternatizeUncurryFin_smulRight`
* `ContinuousAlternatingMap.curryLeft_alternatizeUncurryFin_fin_zero`
* `ContinuousAlternatingMap.alternatizeUncurryFin_compContinuousLinearMap`
* `ContinuousAlternatingMap.alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_flip`
* `ContinuousAlternatingMap.fderivCompContinuousLinearMap_alternatizeUncurryFin_smulRight`:
  the Leibniz rule in *every* degree and for every base map — the two degree branches are private,
  since a caller has no reason to pick one;
* `ContinuousAlternatingMap.fderivCompContinuousLinearMap_fin_one`: on a form of degree one the
  derivative of precomposition is precomposition by the increment, whatever the base map.
* `ContinuousAlternatingMap.alternatizeUncurryFin_smulRight_add_left` and `..._add_right`:
  bilinearity of the fibre operation;
* `ContinuousAlternatingMap.ofSubsingleton_symm_fderivCompContinuousLinearMap_id`: the same
  precomposition at `g = .id 𝕜 E`, read through `ofSubsingleton`.
* `ContinuousAlternatingMap.curryLeft_alternatizeUncurryFin_flipLinear` and
  `ContinuousAlternatingMap.fderivCompContinuousLinearMap_alternatizeUncurryFin_flipLinear`: the
  Koszul rule and the Leibniz rule for a **vector-valued** one-form `A` paired with the values of
  the coefficient form, which is the scalar pair above with `smulRight` replaced by
  `flipLinear c ∘L A`. Nothing beyond a nontrivially normed field enters, and no pairing is
  privileged: the coefficient form carries it.
-/

@[expose] public section

open ContinuousAlternatingMap

noncomputable section

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] {n : ℕ}

namespace ContinuousAlternatingMap

/-- Insertion into slot `0` of an alternatized uncurried map, written in the `flip` form that
`fderiv_clm_apply` produces. The companion of `alternatizeUncurryFin_curryLeft`. -/
theorem curryLeft_alternatizeUncurryFin
    (f : E →L[𝕜] E [⋀^Fin (n + 1)]→L[𝕜] F) (x : E) :
    (alternatizeUncurryFin f).curryLeft x =
      f x - alternatizeUncurryFin ((curryLeftLI.toContinuousLinearMap ∘L f).flip x) := by
  rw [eq_sub_iff_add_eq]
  ext v
  have hr (i : Fin (n + 1)) : i.succ.removeNth (Matrix.vecCons x v) =
      Matrix.vecCons x (i.removeNth v) := Fin.cons_comp_succ_succAbove x v i
  simp only [ContinuousAlternatingMap.add_apply, curryLeft_apply_apply,
    alternatizeUncurryFin_apply]
  rw [Fin.sum_univ_succ]
  simp [Fin.removeNth_zero, Fin.val_succ, pow_succ, hr]

/-- Left exterior multiplication by a scalar linear form anticommutes with insertion into slot `0`
(Bourbaki, *Variétés* 7.8.4 (5)–(6)). -/
theorem curryLeft_alternatizeUncurryFin_smulRight (a : E →L[𝕜] 𝕜)
    (η : E [⋀^Fin (n + 1)]→L[𝕜] F) (x : E) :
    (alternatizeUncurryFin (a.smulRight η)).curryLeft x =
      a x • η - alternatizeUncurryFin (a.smulRight (η.curryLeft x)) := by
  rw [curryLeft_alternatizeUncurryFin, ContinuousLinearMap.smulRight_apply]
  congr 2

/-- In the bottom degree the tail of `curryLeft_alternatizeUncurryFin` vanishes. -/
theorem curryLeft_alternatizeUncurryFin_fin_zero
    (f : E →L[𝕜] E [⋀^Fin 0]→L[𝕜] F) (x : E) : (alternatizeUncurryFin f).curryLeft x = f x := by
  ext v
  simp [alternatizeUncurryFin_apply, Subsingleton.elim (Fin.removeNth 0 (Matrix.vecCons x v)) v]

/-- Alternatization of an uncurried map is natural under precomposition: pulling back
`alternatizeUncurryFin f` along `g` alternatizes `f` conjugated by `g` in both the uncurried slot
and the alternating slots. -/
theorem alternatizeUncurryFin_compContinuousLinearMap
    (f : F →L[𝕜] F [⋀^Fin n]→L[𝕜] G) (g : E →L[𝕜] F) :
    (alternatizeUncurryFin f).compContinuousLinearMap g =
      alternatizeUncurryFin (compContinuousLinearMapCLM g ∘L f ∘L g) := by
  ext v
  simp +unfoldPartialApp [alternatizeUncurryFin_apply, Fin.removeNth, Function.comp_def]

/-- Swapping the two uncurried slots of a twice-alternatized bilinear map flips the sign. The
companion of Mathlib's `alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_of_symmetric`, which
says the symmetric part dies. -/
theorem alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_flip
    (f : E →L[𝕜] E →L[𝕜] E [⋀^Fin n]→L[𝕜] F) :
    alternatizeUncurryFin (alternatizeUncurryFinCLM 𝕜 E F ∘L f.flip) =
      -alternatizeUncurryFin (alternatizeUncurryFinCLM 𝕜 E F ∘L f) := by
  have h := alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_of_symmetric
    (f := f + f.flip) (fun x y ↦ by simp [add_comm])
  rw [ContinuousLinearMap.comp_add, alternatizeUncurryFin_add] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Positive-degree branch of `..._smulRight`, which states the rule in every degree. -/
private theorem fderivCompContinuousLinearMap_alternatizeUncurryFin_smulRight_succ
    (a : F →L[𝕜] 𝕜) (η : F [⋀^Fin (n + 1)]→L[𝕜] G) (g dg : E →L[𝕜] F) :
    (alternatizeUncurryFin (a.smulRight η)).fderivCompContinuousLinearMap g dg =
      alternatizeUncurryFin ((a ∘L dg).smulRight (η.compContinuousLinearMap g)) +
        alternatizeUncurryFin ((a ∘L g).smulRight (η.fderivCompContinuousLinearMap g dg)) := by
  have hθ (m : ℕ) (f : F [⋀^Fin (m + 1)]→L[𝕜] G) :
      f.fderivCompContinuousLinearMap g dg =
        alternatizeUncurryFin (compContinuousLinearMapCLM g ∘L f.curryLeft ∘L dg) := by
    rw [fderivCompContinuousLinearMap_eq_alternatizeUncurryFin]; rfl
  set h : E →L[𝕜] E →L[𝕜] E [⋀^Fin n]→L[𝕜] G :=
    ContinuousLinearMap.smulRightL 𝕜 E _ (a ∘L g) ∘L
      (compContinuousLinearMapCLM g ∘L η.curryLeft ∘L dg) with hh
  have hc : compContinuousLinearMapCLM g ∘L
      (alternatizeUncurryFin (a.smulRight η)).curryLeft ∘L dg =
      (a ∘L dg).smulRight (η.compContinuousLinearMap g) -
        alternatizeUncurryFinCLM 𝕜 E G ∘L h := by
    ext x : 1
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      curryLeft_alternatizeUncurryFin_smulRight, map_sub, map_smul,
      compContinuousLinearMapCLM_apply, _root_.sub_apply,
      ContinuousLinearMap.smulRight_apply, alternatizeUncurryFin_compContinuousLinearMap,
      alternatizeUncurryFinCLM_apply, hh]
    congr 1
  have hflip : (a ∘L g).smulRight
      (alternatizeUncurryFin (compContinuousLinearMapCLM g ∘L η.curryLeft ∘L dg)) =
      alternatizeUncurryFinCLM 𝕜 E G ∘L h.flip := by
    ext y : 1
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply, alternatizeUncurryFinCLM_apply,
      ← alternatizeUncurryFin_smul, hh]
    rfl
  have hsub (X Y : E →L[𝕜] E [⋀^Fin (n + 1)]→L[𝕜] G) :
      alternatizeUncurryFin (X - Y) = alternatizeUncurryFin X - alternatizeUncurryFin Y :=
    map_sub (alternatizeUncurryFinCLM 𝕜 E G) X Y
  have hneg := alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_flip (𝕜 := 𝕜) (F := G) h
  rw [hθ, hc, hsub, hθ, hflip, hneg, sub_eq_add_neg]

/-- On a form of degree one the derivative of precomposition is precomposition by the increment:
there is one slot, so the base map never enters. -/
theorem fderivCompContinuousLinearMap_fin_one
    (p : F [⋀^Fin 1]→L[𝕜] G) (g dg : E →L[𝕜] F) :
    p.fderivCompContinuousLinearMap g dg = p.compContinuousLinearMap dg := by
  ext v
  simp only [fderivCompContinuousLinearMap_apply, Fin.sum_univ_one,
    compContinuousLinearMap_apply]
  congr 1
  funext j
  rw [Subsingleton.elim j 0]
  simp

/-- The slot-sum derivation of a one-form is precomposition, read through `ofSubsingleton`. -/
theorem ofSubsingleton_symm_fderivCompContinuousLinearMap_id
    (p : E [⋀^Fin 1]→L[𝕜] 𝕜) (T : E →L[𝕜] E) :
    (ofSubsingleton 𝕜 E 𝕜 (0 : Fin 1)).symm
        (p.fderivCompContinuousLinearMap (ContinuousLinearMap.id 𝕜 E) T) =
      ((ofSubsingleton 𝕜 E 𝕜 (0 : Fin 1)).symm p).comp T := by
  rw [fderivCompContinuousLinearMap_fin_one]
  ext v
  rfl

/-- Bottom-degree branch of `..._smulRight`: the derivation kills a `0`-form, so only the scalar
factor is differentiated. -/
private theorem fderivCompContinuousLinearMap_alternatizeUncurryFin_smulRight_fin_zero
    (a : F →L[𝕜] 𝕜) (η : F [⋀^Fin 0]→L[𝕜] G) (g dg : E →L[𝕜] F) :
    (alternatizeUncurryFin (a.smulRight η)).fderivCompContinuousLinearMap g dg =
      alternatizeUncurryFin ((a ∘L dg).smulRight (η.compContinuousLinearMap g)) := by
  ext v
  simp only [fderivCompContinuousLinearMap_apply, alternatizeUncurryFin_apply,
    Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    Function.update_self, Fin.val_zero, pow_zero, one_smul,
    ContinuousAlternatingMap.smul_apply, compContinuousLinearMap_apply]
  exact congrArg (fun t : Fin 0 → F => a (dg (v 0)) • η t) (Subsingleton.elim _ _)

/-- **Leibniz rule for the derivative of precomposition** across left exterior multiplication by
a scalar linear form: `∂_g(a ∧ η)·dg = (a ∘ dg) ∧ g^*η + (a ∘ g) ∧ (∂_g η·dg)`, in every degree
and for every base map `g`. At `g = .id 𝕜 E` this is the slot-sum derivation `θ_A` and the fibre
of Bourbaki, *Variétés* 8.4.8 (8). -/
theorem fderivCompContinuousLinearMap_alternatizeUncurryFin_smulRight
    (a : F →L[𝕜] 𝕜) (η : F [⋀^Fin n]→L[𝕜] G) (g dg : E →L[𝕜] F) :
    (alternatizeUncurryFin (a.smulRight η)).fderivCompContinuousLinearMap g dg =
      alternatizeUncurryFin ((a ∘L dg).smulRight (η.compContinuousLinearMap g)) +
        alternatizeUncurryFin ((a ∘L g).smulRight (η.fderivCompContinuousLinearMap g dg)) := by
  cases n with
  | zero =>
    have h0 : η.fderivCompContinuousLinearMap g dg = 0 := by
      simp [fderivCompContinuousLinearMap_of_isEmpty]
    rw [h0, ContinuousLinearMap.smulRight_zero,
      show alternatizeUncurryFin (0 : E →L[𝕜] E [⋀^Fin 0]→L[𝕜] G) = 0 from
        _root_.map_zero (alternatizeUncurryFinCLM 𝕜 E G), add_zero,
      fderivCompContinuousLinearMap_alternatizeUncurryFin_smulRight_fin_zero]
  | succ m => exact fderivCompContinuousLinearMap_alternatizeUncurryFin_smulRight_succ a η g dg

/-- Left exterior multiplication by a scalar one-form is additive in the one-form. -/
theorem alternatizeUncurryFin_smulRight_add_left (p q : E [⋀^Fin 1]→L[𝕜] 𝕜)
    (η : E [⋀^Fin n]→L[𝕜] F) :
    alternatizeUncurryFin (((ofSubsingleton 𝕜 E 𝕜 (0 : Fin 1)).symm (p + q)).smulRight η) =
      alternatizeUncurryFin (((ofSubsingleton 𝕜 E 𝕜 (0 : Fin 1)).symm p).smulRight η) +
        alternatizeUncurryFin (((ofSubsingleton 𝕜 E 𝕜 (0 : Fin 1)).symm q).smulRight η) := by
  rw [← alternatizeUncurryFin_add]
  congr 1
  ext v w
  exact add_smul _ _ _

/-- Left exterior multiplication by a scalar one-form is additive in the form. -/
theorem alternatizeUncurryFin_smulRight_add_right (p : E [⋀^Fin 1]→L[𝕜] 𝕜)
    (η θ : E [⋀^Fin n]→L[𝕜] F) :
    alternatizeUncurryFin (((ofSubsingleton 𝕜 E 𝕜 (0 : Fin 1)).symm p).smulRight (η + θ)) =
      alternatizeUncurryFin (((ofSubsingleton 𝕜 E 𝕜 (0 : Fin 1)).symm p).smulRight η) +
        alternatizeUncurryFin (((ofSubsingleton 𝕜 E 𝕜 (0 : Fin 1)).symm p).smulRight θ) := by
  rw [← alternatizeUncurryFin_add]
  congr 1
  ext v w
  exact smul_add _ _ _

section OneFormWedge

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- Evaluating the flip of an alternatized family is the alternatization of the evaluated
family: `flipLinear` is postcomposition by an evaluation, and alternatization is a signed sum. -/
theorem flipLinear_alternatizeUncurryFin (f : E →L[𝕜] E [⋀^Fin n]→L[𝕜] (V →L[𝕜] G)) (t : V) :
    flipLinear (alternatizeUncurryFin f) t =
      alternatizeUncurryFin
        (ContinuousLinearMap.compContinuousAlternatingMapCLM 𝕜 E (V →L[𝕜] G) G (Fin n)
          (ContinuousLinearMap.apply 𝕜 G t) ∘L f) := by
  ext v
  simp [alternatizeUncurryFin_apply]

/-- **The Koszul rule at left degree one for an arbitrary coefficient pairing**, in the
`alternatizeUncurryFin` spelling (Bourbaki, *Variétés* 7.8.4 (5)–(6)): inserting `x` into slot `0`
of `A ∧ c` splits off `c ⌟ A x` and pushes the insertion into `c`. -/
theorem curryLeft_alternatizeUncurryFin_flipLinear (A : E →L[𝕜] V)
    (c : E [⋀^Fin (n + 1)]→L[𝕜] (V →L[𝕜] G)) (x : E) :
    (alternatizeUncurryFin (flipLinear c ∘L A)).curryLeft x =
      flipLinear c (A x) - alternatizeUncurryFin (flipLinear (c.curryLeft x) ∘L A) := by
  rw [curryLeft_alternatizeUncurryFin]
  rfl

/-- Positive-degree branch of `..._flipLinear`, which states the rule in every degree. -/
private theorem fderivCompContinuousLinearMap_alternatizeUncurryFin_flipLinear_succ
    (A : F →L[𝕜] V) (c : F [⋀^Fin (n + 1)]→L[𝕜] (V →L[𝕜] G)) (g dg : E →L[𝕜] F) :
    (alternatizeUncurryFin (flipLinear c ∘L A)).fderivCompContinuousLinearMap g dg =
      alternatizeUncurryFin (flipLinear (c.compContinuousLinearMap g) ∘L (A ∘L dg)) +
        alternatizeUncurryFin
          (flipLinear (c.fderivCompContinuousLinearMap g dg) ∘L (A ∘L g)) := by
  have hθG (f : F [⋀^Fin (n + 1 + 1)]→L[𝕜] G) :
      f.fderivCompContinuousLinearMap g dg =
        alternatizeUncurryFin (compContinuousLinearMapCLM g ∘L f.curryLeft ∘L dg) := by
    rw [fderivCompContinuousLinearMap_eq_alternatizeUncurryFin]; rfl
  have hθV (f : F [⋀^Fin (n + 1)]→L[𝕜] (V →L[𝕜] G)) :
      f.fderivCompContinuousLinearMap g dg =
        alternatizeUncurryFin (compContinuousLinearMapCLM g ∘L f.curryLeft ∘L dg) := by
    rw [fderivCompContinuousLinearMap_eq_alternatizeUncurryFin]; rfl
  set k : E →L[𝕜] E [⋀^Fin n]→L[𝕜] (V →L[𝕜] G) :=
    compContinuousLinearMapCLM g ∘L c.curryLeft ∘L dg with hk
  set h : E →L[𝕜] E →L[𝕜] E [⋀^Fin n]→L[𝕜] G :=
    (ContinuousLinearMap.compL 𝕜 E V (E [⋀^Fin n]→L[𝕜] G)).flip (A ∘L g) ∘L
      (ContinuousAlternatingMap.isBoundedLinearMap_flipLinear 𝕜 E V G
        (Fin n)).toContinuousLinearMap ∘L k with hh
  have hc : compContinuousLinearMapCLM g ∘L
      (alternatizeUncurryFin (flipLinear c ∘L A)).curryLeft ∘L dg =
      flipLinear (c.compContinuousLinearMap g) ∘L (A ∘L dg) -
        alternatizeUncurryFinCLM 𝕜 E G ∘L h := by
    ext x : 1
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      curryLeft_alternatizeUncurryFin_flipLinear, map_sub,
      compContinuousLinearMapCLM_apply, _root_.sub_apply,
      alternatizeUncurryFin_compContinuousLinearMap,
      alternatizeUncurryFinCLM_apply, hh, hk]
    rfl
  have hflip : flipLinear (c.fderivCompContinuousLinearMap g dg) ∘L (A ∘L g) =
      alternatizeUncurryFinCLM 𝕜 E G ∘L h.flip := by
    ext x : 1
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hθV c,
      flipLinear_alternatizeUncurryFin]
    rfl
  have hsub (X Y : E →L[𝕜] E [⋀^Fin (n + 1)]→L[𝕜] G) :
      alternatizeUncurryFin (X - Y) = alternatizeUncurryFin X - alternatizeUncurryFin Y :=
    map_sub (alternatizeUncurryFinCLM 𝕜 E G) X Y
  have hneg := alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_flip (𝕜 := 𝕜) (F := G) h
  rw [hθG _, hc, hsub, hflip, hneg, sub_eq_add_neg]

/-- Bottom-degree branch of `..._flipLinear`: the derivation kills a `0`-form. -/
private theorem fderivCompContinuousLinearMap_alternatizeUncurryFin_flipLinear_fin_zero
    (A : F →L[𝕜] V) (c : F [⋀^Fin 0]→L[𝕜] (V →L[𝕜] G)) (g dg : E →L[𝕜] F) :
    (alternatizeUncurryFin (flipLinear c ∘L A)).fderivCompContinuousLinearMap g dg =
      alternatizeUncurryFin (flipLinear (c.compContinuousLinearMap g) ∘L (A ∘L dg)) := by
  ext v
  simp only [fderivCompContinuousLinearMap_apply, alternatizeUncurryFin_apply,
    Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    ContinuousLinearMap.coe_comp, Function.comp_apply, Function.update_self,
    Fin.val_zero, pow_zero, one_smul, flipLinear_apply_apply,
    compContinuousLinearMap_apply]
  exact congrArg (fun t : Fin 0 → F => c t (A (dg (v 0)))) (Subsingleton.elim _ _)

/-- **Leibniz rule for the derivative of precomposition across `A ∧ ·`**, for a vector-valued
one-form `A` and an arbitrary coefficient pairing: `∂_g(A ∧ c)·dg = (A ∘ dg) ∧ g^*c +
(A ∘ g) ∧ (∂_g c·dg)`, in every degree and for every base map `g`. At `g = .id 𝕜 E` this is the
slot-sum derivation `θ_A`, the fibre of Bourbaki, *Variétés* 8.4.8 (8); the scalar case is
`fderivCompContinuousLinearMap_alternatizeUncurryFin_smulRight`. -/
theorem fderivCompContinuousLinearMap_alternatizeUncurryFin_flipLinear (A : F →L[𝕜] V)
    (c : F [⋀^Fin n]→L[𝕜] (V →L[𝕜] G)) (g dg : E →L[𝕜] F) :
    (alternatizeUncurryFin (flipLinear c ∘L A)).fderivCompContinuousLinearMap g dg =
      alternatizeUncurryFin (flipLinear (c.compContinuousLinearMap g) ∘L (A ∘L dg)) +
        alternatizeUncurryFin
          (flipLinear (c.fderivCompContinuousLinearMap g dg) ∘L (A ∘L g)) := by
  cases n with
  | zero =>
    have h0 : c.fderivCompContinuousLinearMap g dg = 0 := by
      simp [fderivCompContinuousLinearMap_of_isEmpty]
    rw [h0, show flipLinear (0 : E [⋀^Fin 0]→L[𝕜] (V →L[𝕜] G)) ∘L (A ∘L g) =
        (0 : E →L[𝕜] E [⋀^Fin 0]→L[𝕜] G) from
      ContinuousLinearMap.ext fun _ => ext fun _ => rfl,
      show alternatizeUncurryFin (0 : E →L[𝕜] E [⋀^Fin 0]→L[𝕜] G) = 0 from
        _root_.map_zero (alternatizeUncurryFinCLM 𝕜 E G), add_zero,
      fderivCompContinuousLinearMap_alternatizeUncurryFin_flipLinear_fin_zero]
  | succ m =>
    exact fderivCompContinuousLinearMap_alternatizeUncurryFin_flipLinear_succ A c g dg

end OneFormWedge

end ContinuousAlternatingMap

end
