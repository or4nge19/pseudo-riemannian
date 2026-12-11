/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import comparator.Challenge.ToMathlib.Analysis.Calculus.Nemytskii
public import comparator.Challenge.ToMathlib.Analysis.ODE.VolterraOperator
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.ODE.PicardLindelof
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# The certified core of `PseudoRiemannian.ToMathlib.Analysis.ODE.PicardFunctional`

The definitions and certified statements of this library module, each with the context
it is declared in, extracted by `scripts/comparator_core.lean`. Generated: regenerate, never edit.
-/

section
@[expose] public section
open Function Set Filter Topology ContinuousMap
open scoped ContDiff
namespace ODE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ}

/-- The Robbin–Picard functional on `E × C(Icc a b, E)`:
`Φ (x, γ) = γ - const x - volterraCLM ℝ t₀ (nemytskii f γ)`.  Its zeros in the curve slot are the
solutions of the initial value problem `γ (t₀) = x`, `γ' = f (γ)` (see
`ODE.picardFunctional_eq_zero_iff`), and smooth dependence of solutions on `x` is obtained by
applying the implicit function theorem to it (see `ODE.localFlow`). -/
noncomputable def picardFunctional (t₀ : Icc a b) (f : E → E) (p : E × C(Icc a b, E)) :
    C(Icc a b, E) :=
  p.2 - ContinuousLinearMap.const ℝ (Icc a b) p.1 - volterraCLM ℝ t₀ (nemytskii f p.2)

end ODE
end
end

section
@[expose] public section
open Function Set Filter Topology ContinuousMap
open scoped ContDiff
namespace ODE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ}
variable {f : E → E} {U : Set E} {γ₀ : C(Icc a b, E)} {n : ℕ∞ω}

/-- The Picard functional of a `C^n` vector field (`n ≠ ω`) is `C^n` at every point `(x₀, γ₀)`
whose curve has range inside the regularity domain. -/
theorem contDiffAt_picardFunctional (t₀ : Icc a b) (hn : n ≠ ω) (hU : IsOpen U)
    (hf : ContDiffOn ℝ n f U) (hγ₀ : range ⇑γ₀ ⊆ U) (x₀ : E) :
    ContDiffAt ℝ n (picardFunctional t₀ f) (x₀, γ₀) :=
  sorry

end ODE
end
end

section
@[expose] public section
open Function Set Filter Topology ContinuousMap
open scoped ContDiff
namespace ODE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ}
variable {f : E → E} {U : Set E} {γ₀ : C(Icc a b, E)} {n : ℕ∞ω}

/-- Invertibility of the curve-slot derivative of the Picard functional: if the composed
operator `volterraCLM ℝ t₀ ∘L clmApplyL (nemytskii (fderiv ℝ f) γ₀)` has norm `< 1`, the partial
derivative `id - ⋯` is invertible via the Neumann series. -/
theorem isInvertible_fderiv_picardFunctional_comp_inr [CompleteSpace E] (t₀ : Icc a b)
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hγ₀ : range ⇑γ₀ ⊆ U) (x₀ : E)
    (hlt : ‖(volterraCLM ℝ t₀).comp (clmApplyL (nemytskii (fderiv ℝ f) γ₀))‖ < 1) :
    ((fderiv ℝ (picardFunctional t₀ f) (x₀, γ₀)).comp
      (ContinuousLinearMap.inr ℝ E C(Icc a b, E))).IsInvertible :=
  sorry

end ODE
end
end

section
@[expose] public section
open Function Set Filter Topology ContinuousMap
open scoped ContDiff
namespace ODE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ}
variable {f : E → E} {U : Set E} {γ₀ : C(Icc a b, E)} {n : ℕ∞ω}
section LocalFlow
variable [CompleteSpace E]

/-- The local solution map of the initial value problem (Robbin): given a `C^n` vector field
`f` (with `n ≠ 0`, `n ≠ ω`) on an open set `U`, a base curve `γ₀` with range inside `U`, and an
interval short enough that the curve-slot derivative of the Picard functional is invertible, the
implicit function theorem produces a map `E → C(Icc a b, E)` sending an initial condition `x`
near `x₀` to a zero of `Φ (x, ·)`, hence to a solution curve of `γ (t₀) = x`, `γ' = f (γ)` when
`γ₀` is one (`ODE.eventually_localFlow_solves`). Outside a neighbourhood of `x₀` its value is
junk. It is a solution map, not a flow: no group law is proved. -/
noncomputable def localFlow (t₀ : Icc a b) (hn : n ≠ 0) (hnω : n ≠ ω) (hU : IsOpen U)
    (hf : ContDiffOn ℝ n f U) (hγ₀ : range ⇑γ₀ ⊆ U) (x₀ : E)
    (hlt : ‖(volterraCLM ℝ t₀).comp (clmApplyL (nemytskii (fderiv ℝ f) γ₀))‖ < 1) :
    E → C(Icc a b, E) :=
  (contDiffAt_picardFunctional t₀ hnω hU hf hγ₀ x₀).implicitFunction hn
    (isInvertible_fderiv_picardFunctional_comp_inr t₀ hU
      (hf.of_le (ENat.one_le_iff_ne_zero_withTop.2 hn)) hγ₀ x₀ hlt)

end LocalFlow
end ODE
end
end

section
@[expose] public section
open Function Set Filter Topology ContinuousMap
open scoped ContDiff
namespace ODE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ}
variable {f : E → E} {U : Set E} {γ₀ : C(Icc a b, E)} {n : ℕ∞ω}
section LocalFlow
variable [CompleteSpace E]
variable (t₀ : Icc a b) (hn : n ≠ 0) (hnω : n ≠ ω) (hU : IsOpen U)
  (hf : ContDiffOn ℝ n f U) (hγ₀ : range ⇑γ₀ ⊆ U) (x₀ : E)
  (hlt : ‖(volterraCLM ℝ t₀).comp (clmApplyL (nemytskii (fderiv ℝ f) γ₀))‖ < 1)

/-- Smooth dependence on initial conditions: the local solution map is `C^n` at the base
initial condition. -/
theorem contDiffAt_localFlow :
    ContDiffAt ℝ n (localFlow t₀ hn hnω hU hf hγ₀ x₀ hlt) x₀ :=
  sorry

end LocalFlow
end ODE
end
end
