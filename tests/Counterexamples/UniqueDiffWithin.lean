/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Unique differentiability within the parameter set is forced

The calculus rules of the pullback connection within a set
(`CovariantDerivative.pullbackWithin_add`, `pullbackWithin_smul`, `pullbackWithin_comp`,
`pullbackWithin_eq_of_mem_baseSet`) and metric compatibility within a set assume
`UniqueMDiffWithinAt J u x`. Each of them equates derivatives within `u` of different maps.

On the horizontal axis `u = ℝ × {0}` of the plane the hypothesis fails at the origin: a derivative
within `u` is pinned down on the first axis only, and the first projection has the two different
derivatives `fst` and `fst + snd` within `u`. Mathlib's `fderivWithin` returns `0` when `0` is a
derivative and otherwise one derivative chosen by `Classical.choose`, separately for each map. So
on `u` an identity between the derivatives within `u` of different maps holds for some choice
functions and fails for others: it is not a consequence of the definitions, and the rules above are
not theorems without the hypothesis. Lean cannot evaluate the choice, so the compiled witness is the
non-uniqueness itself.

## Main statements

* `Counterexample.UniqueDiffWithin.hasFDerivWithinAt_fst_axis`,
  `Counterexample.UniqueDiffWithin.hasFDerivWithinAt_fst_add_snd_axis`: two derivatives.
* `Counterexample.UniqueDiffWithin.not_uniqueMDiffWithinAt_axis`: the hypothesis fails.
-/

@[expose] public section

open Set Filter ContinuousLinearMap
open scoped Manifold Topology

namespace Counterexample.UniqueDiffWithin

/-- The horizontal axis `ℝ × {0}` of the plane. -/
def axis : Set (ℝ × ℝ) := univ ×ˢ {0}

/-- The first projection has derivative `fst` within the axis at the origin. -/
theorem hasFDerivWithinAt_fst_axis :
    HasFDerivWithinAt (Prod.fst : ℝ × ℝ → ℝ) (fst ℝ ℝ ℝ) axis 0 :=
  hasFDerivWithinAt_fst

/-- The first projection also has derivative `fst + snd` within the axis at the origin: on the
axis it agrees with `fst + snd`. -/
theorem hasFDerivWithinAt_fst_add_snd_axis :
    HasFDerivWithinAt (Prod.fst : ℝ × ℝ → ℝ) (fst ℝ ℝ ℝ + snd ℝ ℝ ℝ) axis 0 := by
  refine (fst ℝ ℝ ℝ + snd ℝ ℝ ℝ).hasFDerivWithinAt.congr_of_eventuallyEq ?_ (by simp)
  filter_upwards [self_mem_nhdsWithin] with y (hy : y ∈ univ ×ˢ {(0 : ℝ)})
  simp [mem_singleton_iff.mp hy.2]

/-- The two derivatives differ: they disagree on the vertical unit vector. -/
theorem fst_ne_fst_add_snd : fst ℝ ℝ ℝ ≠ fst ℝ ℝ ℝ + snd ℝ ℝ ℝ := by
  intro h
  have h01 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L (0, 1)) h
  simp at h01

/-- The axis is not a set of unique differentiability at the origin. -/
theorem not_uniqueDiffWithinAt_axis : ¬ UniqueDiffWithinAt ℝ axis 0 := fun h ↦
  fst_ne_fst_add_snd (h.eq hasFDerivWithinAt_fst_axis hasFDerivWithinAt_fst_add_snd_axis)

/-- The manifold form: the hypothesis `UniqueMDiffWithinAt` of the pullback connection within a
set fails on the axis at the origin. -/
theorem not_uniqueMDiffWithinAt_axis : ¬ UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) axis 0 := fun h ↦
  not_uniqueDiffWithinAt_axis (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mp h)

end Counterexample.UniqueDiffWithin
