/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import PseudoRiemannian.ToMathlib.LinearAlgebra.Alternating.TraceRankOne

/-!
# `d (i_V (m f)) = (Dm V + tr (DV) m) f` for a top form `f`

`extDerivWithin_curryLeft_smulRight`: on a space of dimension at most `n + 1`, for a scalar top
form `f`, a function `m` with values in any normed space and a vector field `V`, both
differentiable within `s` at `z`,
`extDerivWithin (w ↦ i_{V w} (f ⊗ m w)) s z = f ⊗ (Dm (V z) + tr (DV) • m z)`. The Leibniz rule
(`ContinuousLinearMap.hasFDerivWithinAt_of_bilinear`) splits the derivative; the trace identity
(`ContinuousAlternatingMap.alternatizeUncurryFin_curryLeft_comp_eq_trace_smul`) and its rank-one
case (`ContinuousAlternatingMap.alternatizeUncurryFin_eq_smulRight`) evaluate the two parts. This is
the chart formula of the divergence of a density; `differentiableWithinAt_curryLeft_smulRight` is
the companion regularity. Helpers: `ContinuousAlternatingMap.smulRight_eq_toSpanSingleton_comp`
(`f ⊗ ·` as a continuous linear map) and
`ContinuousAlternatingMap.alternatizeUncurryFin_eq_trace_smul_of_apply` (the trace identity for a
map given pointwise). Division-free; no completeness, any
nontrivially normed field. The rank bound is the trace identity's (forced there).

Upstream target: `Mathlib/Analysis/Calculus/DifferentialForm/Basic.lean`.
-/

@[expose] public section

open Set Module

namespace ContinuousAlternatingMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- `f ⊗ ·` for a scalar alternating map `f`, as a continuous linear map. -/
theorem smulRight_eq_toSpanSingleton_comp {n : ℕ} (f : E [⋀^Fin n]→L[𝕜] 𝕜) (a : F) :
    f.smulRight a =
      ((ContinuousLinearMap.compContinuousAlternatingMapCLM 𝕜 E 𝕜 F (Fin n)).flip f).comp
        (ContinuousLinearMap.toSpanSingletonCLE : F ≃L[𝕜] (𝕜 →L[𝕜] F)).toContinuousLinearMap a :=
  ext fun _ ↦ rfl

end ContinuousAlternatingMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- `w ↦ i_{V w} (f ⊗ m w)` is differentiable where `m` and `V` are. -/
theorem differentiableWithinAt_curryLeft_smulRight {n : ℕ} (f : E [⋀^Fin (n + 1)]→L[𝕜] 𝕜)
    {m : E → F} {V : E → E} {s : Set E} {z : E} (hm : DifferentiableWithinAt 𝕜 m s z)
    (hV : DifferentiableWithinAt 𝕜 V s z) :
    DifferentiableWithinAt 𝕜 (fun w ↦ (f.smulRight (m w)).curryLeft (V w)) s z :=
  (((ContinuousAlternatingMap.curryLeftLI (𝕜 := 𝕜) (E := E) (F := F)
    (n := n)).toContinuousLinearMap.comp
    (((ContinuousLinearMap.compContinuousAlternatingMapCLM 𝕜 E 𝕜 F (Fin (n + 1))).flip
      f).comp (ContinuousLinearMap.toSpanSingletonCLE :
        F ≃L[𝕜] (𝕜 →L[𝕜] F)).toContinuousLinearMap)).hasFDerivWithinAt_of_bilinear
    hm.hasFDerivWithinAt hV.hasFDerivWithinAt).differentiableWithinAt

variable [FiniteDimensional 𝕜 E]

namespace ContinuousAlternatingMap

/-- The trace identity (`alternatizeUncurryFin_curryLeft_comp_eq_trace_smul`) for a map given
pointwise as `v ↦ i_{A v} g`. -/
theorem alternatizeUncurryFin_eq_trace_smul_of_apply {n : ℕ} (h : finrank 𝕜 E ≤ n + 1)
    (g : E [⋀^Fin (n + 1)]→L[𝕜] F) (A : E →L[𝕜] E) {L : E →L[𝕜] E [⋀^Fin n]→L[𝕜] F}
    (hL : ∀ v, L v = g.curryLeft (A v)) :
    alternatizeUncurryFin L = LinearMap.trace 𝕜 E A • g :=
  (congrArg alternatizeUncurryFin (ContinuousLinearMap.ext hL)).trans
    (alternatizeUncurryFin_curryLeft_comp_eq_trace_smul h g A)

end ContinuousAlternatingMap

open ContinuousAlternatingMap in
/-- **`d (i_V (m f)) = (Dm V + tr (DV) m) f` for a top form `f`**: on a space of dimension at most
`n + 1`, for `m` and `V` differentiable within `s` at `z`. -/
theorem extDerivWithin_curryLeft_smulRight {n : ℕ} (h : finrank 𝕜 E ≤ n + 1)
    (f : E [⋀^Fin (n + 1)]→L[𝕜] 𝕜) {m : E → F} {V : E → E} {s : Set E} {z : E}
    (hs : UniqueDiffWithinAt 𝕜 s z) (hm : DifferentiableWithinAt 𝕜 m s z)
    (hV : DifferentiableWithinAt 𝕜 V s z) :
    extDerivWithin (fun w ↦ (f.smulRight (m w)).curryLeft (V w)) s z =
      f.smulRight (fderivWithin 𝕜 m s z (V z) +
        LinearMap.trace 𝕜 E (fderivWithin 𝕜 V s z) • m z) := by
  rw [extDerivWithin, HasFDerivWithinAt.fderivWithin
    (f := fun w ↦ (f.smulRight (m w)).curryLeft (V w))
    (((curryLeftLI (𝕜 := 𝕜) (E := E) (F := F) (n := n)).toContinuousLinearMap.comp
      (((ContinuousLinearMap.compContinuousAlternatingMapCLM 𝕜 E 𝕜 F (Fin (n + 1))).flip
        f).comp (ContinuousLinearMap.toSpanSingletonCLE :
          F ≃L[𝕜] (𝕜 →L[𝕜] F)).toContinuousLinearMap)).hasFDerivWithinAt_of_bilinear
      hm.hasFDerivWithinAt hV.hasFDerivWithinAt) hs,
    ← alternatizeUncurryFinCLM_apply, map_add, alternatizeUncurryFinCLM_apply,
    alternatizeUncurryFinCLM_apply,
    alternatizeUncurryFin_eq_trace_smul_of_apply h (f.smulRight (m z)) (fderivWithin 𝕜 V s z)
      fun _ ↦ ?_, alternatizeUncurryFin_eq_smulRight h f (fderivWithin 𝕜 m s z) (V z) fun _ ↦ ?_]
  · ext v
    simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      smulRight_apply, smul_add, smul_comm (LinearMap.trace 𝕜 E (fderivWithin 𝕜 V s z))]
    exact add_comm _ _
  · exact ext fun _ ↦ rfl
  · exact ext fun _ ↦ rfl
