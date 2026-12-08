/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Analysis.Normed.Module.Alternating.Curry

/-!
# The commutator of the Lie derivative with slot-zero insertion, in a chart

On a set in a normed space, subtracting the slot-sum expression `(∂η)(u) + θ_{∂u} η` of
Bourbaki, *Variétés* 8.4.2 (1) for the contracted field `z ↦ i(v z) η z` from the same
expression for `η`, contracted with `v`, leaves exactly `i([u, v]) η`. This is the whole
geometric content of 8.5.7 (10), `[θ_ξ, i(η)] = i([ξ, η])`: only first derivatives of `η`, `u`
and `v` enter, so the hypotheses are `DifferentiableWithinAt`, and no second derivative,
`minSmoothness`, characteristic or completeness assumption appears. The field `u` is not even
assumed differentiable: its derivative occurs on both sides and cancels.

Two elementary facts carry it. Insertion is a continuous bilinear pairing, so it obeys a product
rule; and the slot-sum derivation splits off slot `0`, the slot `0` summand becoming insertion of
the derivative applied to the inserted vector. The two derivatives of `v` along `u` that survive
are the two halves of the Lie bracket.

Upstream targets: `Mathlib/Analysis/Normed/Module/Alternating/Curry.lean` for the algebraic
splitting, `Mathlib/Analysis/Calculus/DifferentialForm/Basic.lean` for the two calculus results.

## Main results

* `ContinuousAlternatingMap.curryLeft_fderivCompContinuousLinearMap`, and its `id` case
  `ContinuousAlternatingMap.curryLeft_fderivCompContinuousLinearMap_id`
* `fderivWithin_curryLeft_apply`
* `curryLeft_lieBracketWithin`
-/

@[expose] public section

open ContinuousAlternatingMap

noncomputable section

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : ℕ}

namespace ContinuousAlternatingMap

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Splitting the slot-sum derivation off slot `0`, along a base map `g`: contracting `θ_{g,A} f`
with `x` is `f` contracted with `A x`, pulled back along `g`, plus `θ_{g,A}` of `f` contracted
with `g x`. -/
theorem curryLeft_fderivCompContinuousLinearMap (f : F [⋀^Fin (n + 1)]→L[𝕜] G) (g A : E →L[𝕜] F)
    (x : E) :
    (f.fderivCompContinuousLinearMap g A).curryLeft x =
      (f.curryLeft (A x)).compContinuousLinearMap g +
        (f.curryLeft (g x)).fderivCompContinuousLinearMap g A := by
  ext v
  simp only [curryLeft_apply_apply, fderivCompContinuousLinearMap_apply, add_apply,
    compContinuousLinearMap_apply, Fin.sum_univ_succ]
  refine congrArg₂ _ (congrArg f (funext fun j ↦ ?_)) (Finset.sum_congr rfl fun i _ ↦
    congrArg f (funext fun j ↦ ?_))
  · refine Fin.cases ?_ (fun j ↦ ?_) j <;> simp
  · refine Fin.cases ?_ (fun j ↦ ?_) j
    · simp [Function.update_apply, (Fin.succ_ne_zero i).symm]
    · simp [Function.update_apply, Fin.succ_inj]

/-- The case `g = id`: contracting `θ_A f` with `x` is `f` contracted with `A x`, plus `θ_A` of
`f` contracted with `x`. -/
theorem curryLeft_fderivCompContinuousLinearMap_id (f : E [⋀^Fin (n + 1)]→L[𝕜] F)
    (A : E →L[𝕜] E) (x : E) :
    (f.fderivCompContinuousLinearMap (ContinuousLinearMap.id 𝕜 E) A).curryLeft x =
      f.curryLeft (A x) +
        (f.curryLeft x).fderivCompContinuousLinearMap (ContinuousLinearMap.id 𝕜 E) A := by
  rw [curryLeft_fderivCompContinuousLinearMap, ContinuousLinearMap.id_apply]
  exact congrArg (· + _) (ContinuousAlternatingMap.ext fun _ => rfl)

end ContinuousAlternatingMap

/-- Product rule for slot-`0` insertion: the pairing is continuous and bilinear, so a
differentiable pair of fields differentiates by Leibniz. -/
theorem fderivWithin_curryLeft_apply {s : Set E} {x : E} {V : E → E}
    {η : E → E [⋀^Fin (n + 1)]→L[𝕜] F} (hs : UniqueDiffWithinAt 𝕜 s x)
    (hη : DifferentiableWithinAt 𝕜 η s x) (hV : DifferentiableWithinAt 𝕜 V s x) (w : E) :
    fderivWithin 𝕜 (fun y ↦ (η y).curryLeft (V y)) s x w =
      (fderivWithin 𝕜 η s x w).curryLeft (V x) + (η x).curryLeft (fderivWithin 𝕜 V s x w) := by
  set L := (curryLeftLI (𝕜 := 𝕜) (E := E) (F := F) (n := n)).toContinuousLinearMap with hLdef
  have hL : HasFDerivWithinAt (fun y ↦ L (η y)) (L.comp (fderivWithin 𝕜 η s x)) s x :=
    HasFDerivAt.comp_hasFDerivWithinAt (g := ⇑L) x (by exact L.hasFDerivAt) hη.hasFDerivWithinAt
  have hc : DifferentiableWithinAt 𝕜 (fun y ↦ (η y).curryLeft) s x := hL.differentiableWithinAt
  have hfd : fderivWithin 𝕜 (fun y ↦ (η y).curryLeft) s x = L.comp (fderivWithin 𝕜 η s x) :=
    hL.fderivWithin hs
  rw [fderivWithin_clm_apply hs hc hV]
  simp only [_root_.add_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, hfd, hLdef]
  exact add_comm _ _

/-- Bourbaki, *Variétés* 8.5.7 (10) in a chart: the slot-sum expression of 8.4.2 (1) for the
contracted field, minus the contraction of that expression for `η`, is insertion of the Lie
bracket. -/
theorem curryLeft_lieBracketWithin {s : Set E} {x : E} {u v : E → E}
    {η : E → E [⋀^Fin (n + 1)]→L[𝕜] F} (hs : UniqueDiffWithinAt 𝕜 s x)
    (hη : DifferentiableWithinAt 𝕜 η s x) (hv : DifferentiableWithinAt 𝕜 v s x) :
    fderivWithin 𝕜 (fun z ↦ (η z).curryLeft (v z)) s x (u x) +
          ((η x).curryLeft (v x)).fderivCompContinuousLinearMap (ContinuousLinearMap.id 𝕜 E)
            (fderivWithin 𝕜 u s x) -
        (fderivWithin 𝕜 η s x (u x) + (η x).fderivCompContinuousLinearMap
          (ContinuousLinearMap.id 𝕜 E) (fderivWithin 𝕜 u s x)).curryLeft (v x) =
      (η x).curryLeft (VectorField.lieBracketWithin 𝕜 u v s x) := by
  rw [fderivWithin_curryLeft_apply hs hη hv, curryLeft_add, _root_.add_apply,
    curryLeft_fderivCompContinuousLinearMap_id, VectorField.lieBracketWithin, map_sub]
  abel

end
