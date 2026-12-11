/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.ODE.Gronwall

/-!
# The certified core of `PseudoRiemannian.ToMathlib.Analysis.ODE.ExistUnique`

The definitions and certified statements of this library module, each with the context
it is declared in, extracted by `scripts/comparator_core.lean`. Generated: regenerate, never edit.
-/

section
public section
open Set Filter Topology Metric
open scoped NNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {v : ℝ → E → E} {s : ℝ → Set E} {K : ℝ≥0} {f g : ℝ → E} {a b : ℝ}

/-- Uniqueness of ODE solutions solving the equation in the interior: two solutions of
`ẋ = v(t, x)` on `(a, b)`, continuous on `[a, b]` and equal at `a`, agree on `[a, b]`, provided
the right-hand side is Lipschitz in `x` on `s t` for `t ∈ (a, b)`. -/
theorem ODE_solution_unique_of_mem_Icc_right_of_hasDerivAt
    (hv : ∀ t ∈ Ioo a b, LipschitzOnWith K (v t) (s t))
    (hf : ContinuousOn f (Icc a b)) (hf' : ∀ t ∈ Ioo a b, HasDerivAt f (v t (f t)) t)
    (hfs : ∀ t ∈ Ioo a b, f t ∈ s t)
    (hg : ContinuousOn g (Icc a b)) (hg' : ∀ t ∈ Ioo a b, HasDerivAt g (v t (g t)) t)
    (hgs : ∀ t ∈ Ioo a b, g t ∈ s t) (ha : f a = g a) :
    EqOn f g (Icc a b) :=
  sorry

end
end
