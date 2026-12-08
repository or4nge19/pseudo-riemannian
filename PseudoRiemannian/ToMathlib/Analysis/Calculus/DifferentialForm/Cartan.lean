/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import PseudoRiemannian.ToMathlib.Analysis.Normed.Module.Alternating.DomCoprod
public import PseudoRiemannian.ToMathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin

/-!
# Cartan's formula on a set, without second derivatives

On an open-enough subset of a normed space, and **in positive degree**, the Cartan combination
`d (i(X) η) + i(X) (d η)` of Mathlib's `extDerivWithin` equals the slot-sum expression
`(∂η)(X) + θ_{∂X} η`, where `θ_A = fderivCompContinuousLinearMap (.id 𝕜 E) A`. In degree `0` the
left side has no `i(X) (d η)` term to curry and the identity is
`ContinuousAlternatingMap.curryLeft_alternatizeUncurryFin_fin_zero` instead.

The left side is Bourbaki, *Variétés* 8.4.7 (3), the definition of the Lie derivative; the right
side is 8.4.2 (1), its chart formula. Both sides use only first derivatives of `η` and of `X`, so
the hypotheses are `DifferentiableWithinAt`, not `ContDiffWithinAt`: no second derivative and no
`minSmoothness` appear. This is the fibre engine for `DifferentialForm.lieDeriv` on a
manifold in positive degree; its
degree-`0` branch uses the companion named above.

Upstream target: `Mathlib/Analysis/Calculus/DifferentialForm/Basic.lean`.

It also owns the product rule for left exterior multiplication by a scalar one-form: the fibre
operation is bilinear and continuous, so a differentiable pair of fields differentiates by
Leibniz. This is the derivative half of Bourbaki, *Variétés* 8.4.8 (8).

## Main results

* `extDerivWithin_curryLeft_add_curryLeft_extDerivWithin`
* `fderivWithin_alternatizeUncurryFin_smulRight`
-/

@[expose] public section

open ContinuousAlternatingMap

noncomputable section

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : ℕ}

/-- Cartan's combination against the slot-sum formula, on a set: Bourbaki, *Variétés* 8.4.7 (3)
equals 8.4.2 (1). Only first derivatives of `η` and of `X` enter. -/
theorem extDerivWithin_curryLeft_add_curryLeft_extDerivWithin {s : Set E} {x : E} {X : E → E}
    {η : E → E [⋀^Fin (n + 1)]→L[𝕜] F} (hs : UniqueDiffWithinAt 𝕜 s x)
    (hη : DifferentiableWithinAt 𝕜 η s x) (hX : DifferentiableWithinAt 𝕜 X s x) :
    extDerivWithin (fun y ↦ (η y).curryLeft (X y)) s x + (extDerivWithin η s x).curryLeft (X x) =
      fderivWithin 𝕜 η s x (X x) +
        (η x).fderivCompContinuousLinearMap (ContinuousLinearMap.id 𝕜 E)
          (fderivWithin 𝕜 X s x) := by
  set L := (curryLeftLI (𝕜 := 𝕜) (E := E) (F := F) (n := n)).toContinuousLinearMap
  have hL : HasFDerivWithinAt (fun y ↦ L (η y)) (L.comp (fderivWithin 𝕜 η s x)) s x :=
    HasFDerivAt.comp_hasFDerivWithinAt (g := ⇑L) x (by exact L.hasFDerivAt) hη.hasFDerivWithinAt
  have hc : DifferentiableWithinAt 𝕜 (fun y ↦ (η y).curryLeft) s x := hL.differentiableWithinAt
  have hfd : fderivWithin 𝕜 (fun y ↦ (η y).curryLeft) s x = L.comp (fderivWithin 𝕜 η s x) :=
    hL.fderivWithin hs
  have hflip : (fderivWithin 𝕜 (fun y ↦ (η y).curryLeft) s x).flip (X x) =
      (curryLeftLI.toContinuousLinearMap ∘L fderivWithin 𝕜 η s x).flip (X x) := by
    rw [hfd]
  have key := curryLeft_alternatizeUncurryFin (fderivWithin 𝕜 η s x) (X x)
  have hθ : (η x).fderivCompContinuousLinearMap (ContinuousLinearMap.id 𝕜 E)
      (fderivWithin 𝕜 X s x) = alternatizeUncurryFin ((η x).curryLeft ∘L fderivWithin 𝕜 X s x) := by
    rw [fderivCompContinuousLinearMap_eq_alternatizeUncurryFin]; rfl
  simp only [extDerivWithin]
  rw [fderivWithin_clm_apply hs hc hX, hflip, alternatizeUncurryFin_add, key, hθ]
  abel

/-- **Cartan's combination at a common zero**: `d (i(X) η)` vanishes at a point where `η` and
`X` both vanish and are differentiable, on a set with unique derivatives there. -/
theorem extDerivWithin_curryLeft_eq_zero {s : Set E} {x : E} {X : E → E}
    {η : E → E [⋀^Fin (n + 1)]→L[𝕜] F} (hs : UniqueDiffWithinAt 𝕜 s x)
    (hη : DifferentiableWithinAt 𝕜 η s x) (hX : DifferentiableWithinAt 𝕜 X s x) (hη0 : η x = 0)
    (hX0 : X x = 0) : extDerivWithin (fun y ↦ (η y).curryLeft (X y)) s x = 0 := by
  have h := extDerivWithin_curryLeft_add_curryLeft_extDerivWithin hs hη hX
  rw [hη0, hX0, _root_.map_zero, _root_.map_zero, add_zero, zero_add,
    fderivCompContinuousLinearMap_eq_alternatizeUncurryFin, curryLeft_zero] at h
  exact h.trans (ext fun v => by simp [alternatizeUncurryFin_apply])

-- Cache the native normed structures before elaborating the nested operator spaces.
local instance : NormedAddCommGroup (E →L[𝕜] (E [⋀^Fin n]→L[𝕜] F)) := inferInstance
local instance : NormedSpace 𝕜 (E →L[𝕜] (E [⋀^Fin n]→L[𝕜] F)) := inferInstance
local instance : NormedAddCommGroup
    ((E [⋀^Fin n]→L[𝕜] F) →L[𝕜] (E →L[𝕜] (E [⋀^Fin n]→L[𝕜] F))) := inferInstance
local instance : NormedSpace 𝕜
    ((E [⋀^Fin n]→L[𝕜] F) →L[𝕜] (E →L[𝕜] (E [⋀^Fin n]→L[𝕜] F))) := inferInstance

/-- Product rule for left exterior multiplication by a scalar one-form: the fibre operation is
bilinear and continuous, so it differentiates by Leibniz. -/
theorem fderivWithin_alternatizeUncurryFin_smulRight
    {A : E → (E [⋀^Fin 1]→L[𝕜] 𝕜)} {S : E → (E [⋀^Fin n]→L[𝕜] F)} {s : Set E} {c : E}
    (hs : UniqueDiffWithinAt 𝕜 s c) (hA : DifferentiableWithinAt 𝕜 A s c)
    (hS : DifferentiableWithinAt 𝕜 S s c) (t : E) :
    fderivWithin 𝕜 (fun z ↦ alternatizeUncurryFin
        (((ofSubsingleton 𝕜 E 𝕜 (0 : Fin 1)).symm (A z)).smulRight (S z))) s c t =
      alternatizeUncurryFin
          (((ofSubsingleton 𝕜 E 𝕜 (0 : Fin 1)).symm (fderivWithin 𝕜 A s c t)).smulRight (S c)) +
        alternatizeUncurryFin
          (((ofSubsingleton 𝕜 E 𝕜 (0 : Fin 1)).symm (A c)).smulRight (fderivWithin 𝕜 S s c t)) := by
  set L := (ContinuousLinearMap.smulRightL 𝕜 E (E [⋀^Fin n]→L[𝕜] F)).comp
    (ofSubsingletonLIE (𝕜 := 𝕜) (E := E) (F := 𝕜)
      (0 : Fin 1)).symm.toLinearIsometry.toContinuousLinearMap with hLdef
  have h1 : HasFDerivWithinAt (fun z ↦ L (A z)) (L.comp (fderivWithin 𝕜 A s c)) s c :=
    HasFDerivAt.comp_hasFDerivWithinAt (g := ⇑L) c (by exact ContinuousLinearMap.hasFDerivAt L)
      hA.hasFDerivWithinAt
  have hd : HasFDerivWithinAt (fun z ↦ alternatizeUncurryFin
        (((ofSubsingleton 𝕜 E 𝕜 (0 : Fin 1)).symm (A z)).smulRight (S z))) _ s c :=
    HasFDerivAt.comp_hasFDerivWithinAt (g := ⇑(alternatizeUncurryFinCLM 𝕜 E F)) c
      (by exact ContinuousLinearMap.hasFDerivAt _) (h1.clm_apply hS.hasFDerivWithinAt)
  have hLapp : ∀ (p : E [⋀^Fin 1]→L[𝕜] 𝕜) (q : E [⋀^Fin n]→L[𝕜] F),
      L p q = ((ofSubsingleton 𝕜 E 𝕜 (0 : Fin 1)).symm p).smulRight q := fun _ _ ↦ rfl
  rw [hd.fderivWithin hs]
  simp [hLapp, add_comm]

section Leibniz

variable {G W : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] {a b : ℕ}

-- Cache the native normed structures before elaborating the nested operator spaces.
local instance : NormedAddCommGroup (E [⋀^Fin b]→L[𝕜] G) := inferInstance
local instance : NormedSpace 𝕜 (E [⋀^Fin b]→L[𝕜] G) := inferInstance
local instance : NormedAddCommGroup (E [⋀^Fin a ⊕ Fin b]→L[𝕜] W) := inferInstance
local instance : NormedSpace 𝕜 (E [⋀^Fin a ⊕ Fin b]→L[𝕜] W) := inferInstance
local instance : NormedAddCommGroup (E [⋀^Fin (a + b)]→L[𝕜] W) := inferInstance
local instance : NormedSpace 𝕜 (E [⋀^Fin (a + b)]→L[𝕜] W) := inferInstance

/-- **Graded Leibniz rule for the exterior derivative on a set** (Bourbaki, *Variétés* 8.3.5 (10)):
`d (ω ∧ η) = d ω ∧ η + (-1) ^ a • ω ∧ d η`. Only first derivatives of the factors enter, and no
characteristic, rank or completeness hypothesis is needed. -/
theorem extDerivWithin_domCoprodCLM (B : F →L[𝕜] G →L[𝕜] W)
    {ω : E → E [⋀^Fin a]→L[𝕜] F} {η : E → E [⋀^Fin b]→L[𝕜] G} {s : Set E} {x : E}
    (hs : UniqueDiffWithinAt 𝕜 s x) (hω : DifferentiableWithinAt 𝕜 ω s x)
    (hη : DifferentiableWithinAt 𝕜 η s x) :
    extDerivWithin
        (fun z ↦ (domCoprodCLM E (Fin a) (Fin b) B (ω z) (η z)).domDomCongr finSumFinEquiv) s x =
      ((domCoprodCLM E (Fin (a + 1)) (Fin b) B (extDerivWithin ω s x) (η x)).domDomCongr
            finSumFinEquiv).domDomCongr (finCongr (by omega : (a + 1) + b = (a + b) + 1)) +
        (-1 : ℤ) ^ a •
          (domCoprodCLM E (Fin a) (Fin (b + 1)) B (ω x) (extDerivWithin η s x)).domDomCongr
            finSumFinEquiv := by
  have hc : HasFDerivWithinAt (fun z ↦ wedgeCLM E a b B (ω z))
      ((wedgeCLM E a b B).comp (fderivWithin 𝕜 ω s x)) s x :=
    (wedgeCLM E a b B).hasFDerivAt.comp_hasFDerivWithinAt x hω.hasFDerivWithinAt
  have hflip : ((wedgeCLM E a b B).comp (fderivWithin 𝕜 ω s x)).flip (η x) =
      (wedgeCLM E a b B).flip (η x) ∘L fderivWithin 𝕜 ω s x := rfl
  change alternatizeUncurryFin (fderivWithin 𝕜 (fun z ↦ wedgeCLM E a b B (ω z) (η z)) s x) = _
  rw [(hc.clm_apply hη.hasFDerivWithinAt).fderivWithin hs, alternatizeUncurryFin_add, hflip,
    alternatizeUncurryFin_domCoprodCLM_right, alternatizeUncurryFin_domCoprodCLM_left]
  exact add_comm _ _

end Leibniz

end
