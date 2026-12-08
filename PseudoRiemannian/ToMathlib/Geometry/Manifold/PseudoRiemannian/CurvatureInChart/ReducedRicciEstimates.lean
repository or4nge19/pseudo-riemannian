/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.CurvatureInChart.ReducedRicciFamily

/-! # Uniform first-derivative estimates for reduced Ricci

On a compact set `K` of invertible metric values the lower-order coefficient
`Q = reducedRicciFirstOrder` of harmonic-reduced Ricci obeys
`‖Q(G, P) − Q(G, R)‖ ≤ C (‖P‖ + ‖R‖) ‖P − R‖` and
`‖Q(G, P) − Q(H, R)‖ ≤ C ((‖P‖ + ‖R‖) ‖P − R‖ + ‖G − H‖ ‖R‖²)`, for all first derivatives `P`,
`R`. Both hypotheses on `K` are forced. On the line, `Q(r, 1) = 1/r²`
(`reducedRicciInChart_line`), so no constant serves metric values accumulating at the degenerate
value `0`; and `Q(1, t) − Q(2, t) = 3t²/4`, so the `‖G − H‖ ‖R‖²` term cannot be dropped. Both
are checked in `tests/NullCone.lean` (`reducedRicci_unbounded_near_degenerate`,
`reducedRicci_metric_change_same_derivative`).
-/

public section

open ContinuousLinearMap Filter Set
open scoped Topology ContDiff

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local notation "Form" => E →L[ℝ] E →L[ℝ] ℝ

/-- Uniform control of the lower-order Ricci term at a common metric value, for arbitrary
first derivatives and metric values in a compact subset of the invertible locus. -/
theorem exists_norm_reducedRicciFirstOrder_sub_le {K : Set Form} (hK : IsCompact K)
    (hi : ∀ G ∈ K, G.IsInvertible) : ∃ C : ℝ, 0 ≤ C ∧ ∀ G ∈ K, ∀ P R : E →L[ℝ] Form,
      ‖reducedRicciFirstOrder G P - reducedRicciFirstOrder G R‖ ≤
        C * (‖P‖ + ‖R‖) * ‖P - R‖ :=
  hK.exists_norm_sub_le_of_quadratic_lines (𝕜 := ℝ)
    (q := fun p ↦ reducedRicciFirstOrder p.1 p.2)
    (fun G h ↦ (analyticAt_reducedRicciFirstOrder 0 (hi G h)).contDiffAt)
    (fun G _ P ↦ Eventually.of_forall (reducedRicciFirstOrder_smul G P))

/-- A comparison estimate allowing both the metric and its first derivative to vary.
The compact metric set may be disconnected. The estimate is global in both derivative
arguments. -/
theorem exists_norm_reducedRicciFirstOrder_sub_le_of_metrics {K : Set Form} (hK : IsCompact K)
    (hi : ∀ G ∈ K, G.IsInvertible) : ∃ C : ℝ, 0 ≤ C ∧ ∀ G ∈ K, ∀ H ∈ K, ∀ P R : E →L[ℝ] Form,
      ‖reducedRicciFirstOrder G P - reducedRicciFirstOrder H R‖ ≤
        C * ((‖P‖ + ‖R‖) * ‖P - R‖ + ‖G - H‖ * ‖R‖ ^ 2) :=
  hK.exists_norm_sub_le_add_of_quadratic_lines (𝕂 := ℝ)
    (q := fun p ↦ reducedRicciFirstOrder p.1 p.2)
    (fun G h ↦ (analyticAt_reducedRicciFirstOrder 0 (hi G h)).contDiffAt)
    (fun G _ P ↦ Eventually.of_forall (reducedRicciFirstOrder_smul G P))

end PseudoRiemannian
