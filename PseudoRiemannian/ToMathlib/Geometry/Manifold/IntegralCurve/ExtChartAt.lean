/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
public import Mathlib.Geometry.Manifold.Notation

/-!
# Vector fields and integral curves in an extended chart

`VectorField.writtenInExtChartAt I p v` is the vector field `v` read in the extended chart at `p`:
at `z`, the value of `v` at the chart preimage of `z`, transported into the chart by
`tangentCoordChange`. Mathlib inlines exactly this expression (as a local `v'`) in
`exists_isMIntegralCurveAt_of_contMDiffAt`. A solution of the chart ODE `ġ = v_p (g)` staying in
the interior of the chart target transports back to an integral curve of `v`
(`isMIntegralCurveOn_extChartAt_symm_comp`), and the chart field is as regular as `v`
(`VectorField.contDiffAt_writtenInExtChartAt`), at every point of the chart when `v` is `C^n`
near the base point (`VectorField.eventually_contDiffAt_writtenInExtChartAt`).

## Main statements

* `VectorField.writtenInExtChartAt`: the chart representative of a vector field.
* `hasMFDerivAt_extChartAt_symm_comp`, `isMIntegralCurveOn_extChartAt_symm_comp`: **the reverse
  chart bridge**: chart solutions are integral curves.
* `VectorField.contDiffAt_writtenInExtChartAt`,
  `VectorField.eventually_contDiffAt_writtenInExtChartAt`: regularity of the chart field.

## Provenance

Partial port from AutoFormalizer (`Axiomatic_AI`, Apache 2.0),
`Noether/Mathlib/Geometry/Manifold/IntegralCurve/ContinuousDependence.lean` at commit `e6a5f970`
(Lean v4.33.0, Mathlib `c92631ba`): `VectorField.writtenInExtChartAt`,
`writtenInExtChartAt_extChartAt`, the reverse bridge and `contDiffAt_writtenInExtChartAt`. Pin
adaptations: module system; the reverse bridge is re-proved through `HasMFDerivAt.comp` and the
chart derivative lemmas, since its origin proof (like Mathlib's
`exists_isMIntegralCurveAt_of_contMDiffAt`) needs `backward.isDefEq.respectTransparency false`.
`eventually_contDiffAt_writtenInExtChartAt` is new. Not ported: the forward bridge in an
arbitrary chart and the Grönwall estimate, which nothing here uses.
-/

@[expose] public section

open Set Function Filter
open scoped Manifold Topology ContDiff

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {v : (x : M) → TangentSpace I x} [IsManifold I 1 M]

/-- The fibre coordinate of the extended chart of the tangent bundle at `q₀` is the coordinate
change from the chart at the base point to the chart at `q₀.1`. -/
theorem TangentBundle.extChartAt_apply_snd (q₀ q : TangentBundle I M) :
    (extChartAt I.tangent q₀ q).2 = tangentCoordChange I q.1 q₀.1 q.1 q.2 := by
  rw [FiberBundle.extChartAt]
  simp only [PartialEquiv.coe_trans, comp_apply, PartialEquiv.prod_coe, PartialEquiv.refl_coe, id]
  change (trivializationAt E (TangentSpace I) q₀.1 q).2 = _
  rw [TangentBundle.trivializationAt_apply, tangentCoordChange_def]
  rfl

namespace VectorField

variable (I) in
/-- The vector field `v` **written in the extended chart** around `p`: at `z`, the value of `v` at
the chart preimage of `z`, transported into the chart by `tangentCoordChange`. Integral curves of
`v`, read in the chart at `p`, solve `ẏ = writtenInExtChartAt I p v y`, and conversely
(`isMIntegralCurveOn_extChartAt_symm_comp`). -/
noncomputable def writtenInExtChartAt (p : M) (v : (x : M) → TangentSpace I x) (z : E) : E :=
  tangentCoordChange I ((extChartAt I p).symm z) p ((extChartAt I p).symm z)
    (v ((extChartAt I p).symm z))

lemma writtenInExtChartAt_extChartAt {p x : M} (hx : x ∈ (extChartAt I p).source) :
    writtenInExtChartAt I p v (extChartAt I p x) = tangentCoordChange I x p x (v x) := by
  rw [writtenInExtChartAt, (extChartAt I p).left_inv hx]

/-- The chart field is the fibre coordinate of the tangent bundle chart readout of the section
`x ↦ (x, v x)`. -/
lemma writtenInExtChartAt_eq_extChartAt_snd (p : M) :
    writtenInExtChartAt I p v = fun z ↦ (extChartAt I.tangent (⟨p, v p⟩ : TangentBundle I M)
      ((T% v) ((extChartAt I p).symm z))).2 := by
  funext z
  rw [TangentBundle.extChartAt_apply_snd]
  rfl

end VectorField

/-- **Reverse chart bridge**: if `g : ℝ → E` solves the chart ODE `ġ = v_p (g)` at `t` and stays
in the interior of the chart target, then `(extChartAt I p).symm ∘ g` is tangent to `v` at `t`.
The derivative of the inverse chart undoes the coordinate change `tangentCoordChange`. -/
lemma hasMFDerivAt_extChartAt_symm_comp {g : ℝ → E} {p : M} {t : ℝ}
    (hg : HasDerivAt g (VectorField.writtenInExtChartAt I p v (g t)) t)
    (hmem : g t ∈ interior (extChartAt I p).target) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I ((extChartAt I p).symm ∘ g) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (v ((extChartAt I p).symm (g t)))) := by
  have htgt : g t ∈ (extChartAt I p).target := interior_subset hmem
  have hsrc : (extChartAt I p).symm (g t) ∈ (chartAt H p).source := by
    rw [← extChartAt_source (I := I)]
    exact (extChartAt I p).map_target htgt
  have hrange : range I ∈ 𝓝 (g t) :=
    mem_of_superset (isOpen_interior.mem_nhds hmem)
      (interior_subset.trans (extChartAt_target_subset_range p))
  -- the curve in the model space and the inverse chart
  set w := VectorField.writtenInExtChartAt I p v (g t) with hw
  have hg' : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) g t ((1 : ℝ →L[ℝ] ℝ).smulRight w) :=
    hasMFDerivAt_iff_hasFDerivAt.2 hg.hasFDerivAt
  have hsymm : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I p).symm (g t) :=
    (mdifferentiableWithinAt_extChartAt_symm htgt).mdifferentiableAt hrange
  refine (hsymm.hasMFDerivAt.comp t hg').congr_mfderiv ?_
  -- `d(φ⁻¹) (dφ (v xₜ)) = v xₜ`, and `dφ (v xₜ)` is the chart field `w`
  have hinv := congrArg (fun L ↦ L (v ((extChartAt I p).symm (g t))))
    (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := I) htgt)
  rw [mfderivWithin_of_mem_nhds hrange, (hasMFDerivAt_extChartAt hsrc).mfderiv,
    mfderiv_chartAt_eq_tangentCoordChange hsrc] at hinv
  ext
  change mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm (g t) ((1 : ℝ →L[ℝ] ℝ) 1 • w) =
    (1 : ℝ →L[ℝ] ℝ) 1 • v ((extChartAt I p).symm (g t))
  rw [one_apply_eq_self, one_smul, one_smul]
  exact hinv

/-- **The chart preimage of a chart ODE solution is an integral curve of `v`** on any set where
the solution stays in the interior of the chart target. -/
lemma isMIntegralCurveOn_extChartAt_symm_comp {g : ℝ → E} {p : M} {s : Set ℝ}
    (hg : ∀ t ∈ s, HasDerivAt g (VectorField.writtenInExtChartAt I p v (g t)) t)
    (hmem : ∀ t ∈ s, g t ∈ interior (extChartAt I p).target) :
    IsMIntegralCurveOn ((extChartAt I p).symm ∘ g) v s :=
  fun t ht ↦ (hasMFDerivAt_extChartAt_symm_comp (hg t ht) (hmem t ht)).hasMFDerivWithinAt

namespace VectorField

/-- **The chart field of a `C^n` vector field is `C^n`** at the base point of the chart, for every
`n`: the second component of the tangent bundle chart readout of the section `x ↦ (x, v x)`. -/
theorem contDiffAt_writtenInExtChartAt [BoundarylessManifold I M] {n : WithTop ℕ∞} {p : M}
    (hv : CMDiffAt n (T% v) p) :
    ContDiffAt ℝ n (writtenInExtChartAt I p v) (extChartAt I p p) := by
  rw [contMDiffAt_iff] at hv
  obtain ⟨_, hv⟩ := hv
  rw [writtenInExtChartAt_eq_extChartAt_snd]
  exact (hv.contDiffAt (range_mem_nhds_isInteriorPoint BoundarylessManifold.isInteriorPoint)).snd

/-- **The chart field of a vector field `C^n` near `p` is `C^n` near the chart point of `p`**, for
every `n : ℕ∞`: for finite `n` from the base point, and for `n = ∞` from the chart readout of the
section at each nearby point, the tangent bundle of a smooth manifold being smooth. -/
theorem eventually_contDiffAt_writtenInExtChartAt [BoundarylessManifold I M] {n : ℕ∞}
    [IsManifold I n M] {p : M} (hv : ∀ᶠ y in 𝓝 p, CMDiffAt n (T% v) y) :
    ∀ᶠ z in 𝓝 (extChartAt I p p), ContDiffAt ℝ n (writtenInExtChartAt I p v) z := by
  rcases eq_or_ne n ⊤ with rfl | hn
  · have hint : extChartAt I p p ∈ interior (extChartAt I p).target :=
      I.isInteriorPoint_iff.mp BoundarylessManifold.isInteriorPoint
    have hsymm : ∀ᶠ z in 𝓝 (extChartAt I p p),
        ((extChartAt I p).symm z ∈ (chartAt H p).source ∧
          CMDiffAt ∞ (T% v) ((extChartAt I p).symm z)) ∧
        z ∈ interior (extChartAt I p).target := by
      refine Filter.Eventually.and ?_ (isOpen_interior.mem_nhds hint)
      refine (continuousAt_extChartAt_symm p).eventually (p := fun y ↦
        y ∈ (chartAt H p).source ∧ CMDiffAt ∞ (T% v) y) ?_
      rw [(extChartAt I p).left_inv (mem_extChartAt_source p)]
      exact Filter.Eventually.and ((chartAt H p).open_source.mem_nhds (mem_chart_source H p)) hv
    filter_upwards [hsymm] with z ⟨⟨hzs, hzv⟩, hzt⟩
    have hrange : range I ∈ 𝓝 z :=
      mem_of_superset (isOpen_interior.mem_nhds hzt)
        (interior_subset.trans (extChartAt_target_subset_range p))
    have h := (contMDiffAt_iff_of_mem_source (I' := I.tangent)
      (y := (⟨p, v p⟩ : TangentBundle I M)) hzs (by simpa using hzs)).1 hzv
    rw [(extChartAt I p).right_inv (interior_subset hzt)] at h
    rw [writtenInExtChartAt_eq_extChartAt_snd]
    exact (h.2.contDiffAt hrange).snd
  · exact (contDiffAt_writtenInExtChartAt hv.self_of_nhds).eventually (by simpa using hn)

end VectorField
