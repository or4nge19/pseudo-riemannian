/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo.HodgeStar.Basic
public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo.HodgeStar.Naturality
public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo.HodgeStar.TwoMetrics
public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo.HodgeStar.Wedge

/-!
# The metric volume form and the Hodge star of an oriented pseudo-inner product space

The parts, by content:

* `…Pseudo.HodgeStar.Basic`: the metric volume `volumeForm`, `volumeEquiv`, the star
  `ContinuousAlternatingMap.hodgeStar` on vector-valued forms, `⋆1 = vol`, `⋆⋆ = (-1)^(k l + s)`,
  reversal of orientation and maps of the values, on topological vector spaces;
* `…Pseudo.HodgeStar.Wedge`: on normed spaces, `⟪⋆α, ⋆β⟫ = (-1)^s ⟪α, β⟫`, insertion
  `ι_v ⋆α = (-1)^k ⋆(v♭ ∧ α)` and `α ∧ ⋆β = ⟪α, β⟫ vol`;
* `…Pseudo.HodgeStar.Naturality`: linear isometric equivalences;
* `…Pseudo.HodgeStar.TwoMetrics`: two metrics on one space and the rescaled metric.
-/
