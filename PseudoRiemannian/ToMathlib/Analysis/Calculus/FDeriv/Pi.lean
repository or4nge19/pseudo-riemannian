/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Functions of one coordinate are Fréchet differentiable

A function `f` on `ι → 𝕜` that near `x` depends on the `i`-th coordinate only,
`f y = f (x + (y i - x i) eᵢ)`, and is differentiable along `eᵢ` at `x` is Fréchet
differentiable at `x`, with derivative `v ↦ v i • f'`
(`hasFDerivAt_of_eventually_eq_add_smul_single`). Mathlib has the converse direction
(restriction of a Fréchet derivative to a line) but not this one (searched at `d13f23b7`:
`hasFDerivAt_apply`, `HasFDerivAt.comp_hasDerivAt`, `hasFDerivAt_pi`).

**Hypotheses.** The local dependence on one coordinate: FORCED (`f y = |y₁|` on `𝕜²` at `0`,
`i = 0`: `t ↦ f (t e₀)` has derivative `0`, but `f` is not differentiable at `0`).
Differentiability along `eᵢ`: FORCED (it is the restriction of the conclusion to the line).
-/

open Filter
open scoped Topology

public section

variable {𝕜 ι F : Type*} [NontriviallyNormedField 𝕜] [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **A function of one coordinate is Fréchet differentiable**: if near `x` the function `f` on
`ι → 𝕜` depends on the `i`-th coordinate only, `f y = f (x + (y i - x i) eᵢ)`, and
`t ↦ f (x + t eᵢ)` has derivative `f'` at `0`, then `f` has Fréchet derivative `v ↦ v i • f'`. -/
theorem hasFDerivAt_of_eventually_eq_add_smul_single {f : (ι → 𝕜) → F} {x : ι → 𝕜} {i : ι}
    {f' : F} (hf : ∀ᶠ y in 𝓝 x, f y = f (x + (y i - x i) • Pi.single i 1))
    (hd : HasDerivAt (fun t : 𝕜 ↦ f (x + t • Pi.single i 1)) f' 0) :
    HasFDerivAt f ((ContinuousLinearMap.proj i : (ι → 𝕜) →L[𝕜] 𝕜).smulRight f') x := by
  have hg : HasFDerivAt (fun y : ι → 𝕜 ↦ y i - x i)
      (ContinuousLinearMap.proj i : (ι → 𝕜) →L[𝕜] 𝕜) x :=
    (hasFDerivAt_apply i x).sub_const (x i)
  have hd' : HasDerivAt (fun t : 𝕜 ↦ f (x + t • Pi.single i 1)) f' (x i - x i) := by
    rwa [sub_self]
  have h := hd'.hasFDerivAt.comp x hg
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq hf
  ext v
  simp
