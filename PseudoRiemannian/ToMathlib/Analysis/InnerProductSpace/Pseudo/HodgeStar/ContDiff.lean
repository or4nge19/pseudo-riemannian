/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PseudoRiemannian.ToMathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import PseudoRiemannian.ToMathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap.Precomp
public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo.HodgeStar.TwoMetrics
public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo.Musical

/-!
# The metric volume and the Hodge star are as smooth as the metric

Let `g q` be pseudo-inner products on a finite-dimensional real normed space `E`, depending on a
parameter `q` in a normed space, `C^n` as the forms `q ↦ ⟪·, ·⟫_q`. Then the inverse metric, the
metric volume form of a fixed orientation and the Hodge star of forms with values in any normed
space are `C^n` in `q`, `ω` included (`PseudoInnerProductSpace.contDiffWithinAt_sharpL`,
`PseudoInnerProductSpace.contDiffWithinAt_volumeForm`,
`ContinuousAlternatingMap.contDiffWithinAt_hodgeStar`, with their variants at a point, on a set and
everywhere), and so is the metric pairing of forms for a `C^n` pairing of the values
(`ContinuousAlternatingMap.contDiffWithinAt_metricPairing`). Near `p`, `vol_q = √|det R_q| vol_p`
and `⋆_q β = √|det R_q| ⋆_p (β ∘ S_q)` for
`R_q = ♯_p ∘ ♭_q` and `S_q = ♯_q ∘ ♭_p` (`volumeForm_eq_sqrt_abs_det_smul`,
`hodgeStar_eq_sqrt_abs_det_smul_comp`); `det R_p = 1`, where `√|·|` is analytic. Every signature
is covered. The nondegeneracy of each `g q` is used: for `t dx²` the volume `√|t| dx` is not
differentiable at `t = 0`.

## References

* S. Lang, *Fundamentals of Differential Geometry*, Chapter X, §1 and §4 (the volume form and the
  star).
-/

@[expose] public section

noncomputable section

open Module
open scoped ContDiff Topology

variable {E F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P]
  {g : P → PseudoInnerProductSpace ℝ E} {s : Set P} {p : P} {n : ℕ∞ω} {k l : ℕ}

namespace PseudoInnerProductSpace

/-- **The inverse metric is as smooth as the metric**, `ω` included. -/
theorem contDiffWithinAt_sharpL
    (hg : ContDiffWithinAt ℝ n (fun q ↦ (letI := g q; (pseudoInnerSL : E →L[ℝ] E →L[ℝ] ℝ))) s p) :
    ContDiffWithinAt ℝ n (fun q ↦ letI := g q; sharpL E) s p := by
  have hi : ContDiffAt ℝ n ContinuousLinearMap.inverse
      (letI := g p; (pseudoInnerSL : E →L[ℝ] E →L[ℝ] ℝ)) := by
    rw [← (letI := g p; coe_sharpEquiv_symm (E := E))]
    exact contDiffAt_map_inverse _
  exact (hi.comp_contDiffWithinAt p hg).congr (fun q _ ↦ (letI := g q; sharpL_eq_inverse))
    (letI := g p; sharpL_eq_inverse)

/-- The factor `q ↦ √|det (♯_p ∘ ♭_q)|` comparing the metric at `q` with the metric at `p` is
`C^n` at `p`. -/
theorem contDiffWithinAt_sqrt_abs_det_sharpL_comp
    (hg : ContDiffWithinAt ℝ n (fun q ↦ (letI := g q; (pseudoInnerSL : E →L[ℝ] E →L[ℝ] ℝ))) s p) :
    ContDiffWithinAt ℝ n (fun q ↦ √|((letI := g p; sharpL E) ∘L
      (letI := g q; (pseudoInnerSL : E →L[ℝ] E →L[ℝ] ℝ))).det|) s p := by
  have hR : (letI := g p; sharpL E) ∘L (letI := g p; (pseudoInnerSL : E →L[ℝ] E →L[ℝ] ℝ)) =
      ContinuousLinearMap.id ℝ E :=
    ContinuousLinearMap.ext fun v ↦ (letI := g p; sharpL_pseudoInnerSL v)
  have h1 : ContDiffAt ℝ n (fun t : ℝ ↦ √|t|) ((letI := g p; sharpL E) ∘L
      (letI := g p; (pseudoInnerSL : E →L[ℝ] E →L[ℝ] ℝ))).det := by
    rw [hR, ContinuousLinearMap.det, ContinuousLinearMap.coe_id, LinearMap.det_id]
    exact (Real.contDiffAt_sqrt (by norm_num : |(1 : ℝ)| ≠ 0)).comp 1
      (contDiffAt_id.congr_of_eventuallyEq ((lt_mem_nhds one_pos).mono fun t ht ↦ abs_of_pos ht))
  exact h1.comp_contDiffWithinAt (f := fun q ↦ ((letI := g p; sharpL E) ∘L
      (letI := g q; (pseudoInnerSL : E →L[ℝ] E →L[ℝ] ℝ))).det) p
    (ContinuousLinearMap.contDiff_det.comp_contDiffWithinAt (contDiffWithinAt_const.clm_comp hg))

/-- **The metric volume form is as smooth as the metric**, `ω` included, for a fixed orientation
and in every signature. -/
theorem contDiffWithinAt_volumeForm
    (hg : ContDiffWithinAt ℝ n (fun q ↦ (letI := g q; (pseudoInnerSL : E →L[ℝ] E →L[ℝ] ℝ))) s p)
    (o : Orientation ℝ E (Fin (finrank ℝ E))) :
    ContDiffWithinAt ℝ n (fun q ↦ letI := g q; volumeForm o) s p :=
  ((contDiffWithinAt_sqrt_abs_det_sharpL_comp hg).smul contDiffWithinAt_const).congr
    (fun q _ ↦ volumeForm_eq_sqrt_abs_det_smul (g q) (g p) o fun _ w ↦
      (letI := g p; pseudoInner_sharpL_left w _).symm)
    (volumeForm_eq_sqrt_abs_det_smul (g p) (g p) o fun _ w ↦
      (letI := g p; pseudoInner_sharpL_left w _).symm)

theorem contDiffAt_volumeForm
    (hg : ContDiffAt ℝ n (fun q ↦ (letI := g q; (pseudoInnerSL : E →L[ℝ] E →L[ℝ] ℝ))) p)
    (o : Orientation ℝ E (Fin (finrank ℝ E))) :
    ContDiffAt ℝ n (fun q ↦ letI := g q; volumeForm o) p :=
  contDiffWithinAt_volumeForm hg o

theorem contDiffOn_volumeForm
    (hg : ContDiffOn ℝ n (fun q ↦ (letI := g q; (pseudoInnerSL : E →L[ℝ] E →L[ℝ] ℝ))) s)
    (o : Orientation ℝ E (Fin (finrank ℝ E))) :
    ContDiffOn ℝ n (fun q ↦ letI := g q; volumeForm o) s :=
  fun q hq ↦ contDiffWithinAt_volumeForm (hg q hq) o

theorem contDiff_volumeForm
    (hg : ContDiff ℝ n (fun q ↦ (letI := g q; (pseudoInnerSL : E →L[ℝ] E →L[ℝ] ℝ))))
    (o : Orientation ℝ E (Fin (finrank ℝ E))) :
    ContDiff ℝ n (fun q ↦ letI := g q; volumeForm o) :=
  contDiff_iff_contDiffAt.2 fun _ ↦ contDiffAt_volumeForm hg.contDiffAt o

end PseudoInnerProductSpace

namespace ContinuousAlternatingMap

open PseudoInnerProductSpace

/-- **The Hodge star is as smooth as the metric**, `ω` included, for a fixed orientation, forms
with values in any normed space, every signature and all degrees `l + k = m`. -/
theorem contDiffWithinAt_hodgeStar
    (hg : ContDiffWithinAt ℝ n (fun q ↦ (letI := g q; (pseudoInnerSL : E →L[ℝ] E →L[ℝ] ℝ))) s p)
    (o : Orientation ℝ E (Fin (finrank ℝ E))) (hkl : l + k = finrank ℝ E) :
    ContDiffWithinAt ℝ n (fun q ↦ letI := g q;
      (hodgeStar o hkl : (E [⋀^Fin k]→L[ℝ] F) →L[ℝ] E [⋀^Fin l]→L[ℝ] F)) s p := by
  have hS : ContDiffWithinAt ℝ n (fun q ↦ (compContinuousLinearMapCLM
      ((letI := g q; sharpL E) ∘L (letI := g p; (pseudoInnerSL : E →L[ℝ] E →L[ℝ] ℝ))) :
        (E [⋀^Fin k]→L[ℝ] F) →L[ℝ] E [⋀^Fin k]→L[ℝ] F)) s p :=
    contDiff_compContinuousLinearMapCLM_of_finiteDimensional.comp_contDiffWithinAt
      ((contDiffWithinAt_sharpL hg).clm_comp contDiffWithinAt_const)
  exact ((contDiffWithinAt_sqrt_abs_det_sharpL_comp hg).smul
    (contDiffWithinAt_const.clm_comp hS)).congr
      (fun q _ ↦ hodgeStar_eq_sqrt_abs_det_smul_comp (g q) (g p) o hkl
        (fun _ w ↦ (letI := g p; pseudoInner_sharpL_left w _).symm)
        (fun _ w ↦ (letI := g q; pseudoInner_sharpL_left w _)))
      (hodgeStar_eq_sqrt_abs_det_smul_comp (g p) (g p) o hkl
        (fun _ w ↦ (letI := g p; pseudoInner_sharpL_left w _).symm)
        (fun _ w ↦ (letI := g p; pseudoInner_sharpL_left w _)))

theorem contDiffAt_hodgeStar
    (hg : ContDiffAt ℝ n (fun q ↦ (letI := g q; (pseudoInnerSL : E →L[ℝ] E →L[ℝ] ℝ))) p)
    (o : Orientation ℝ E (Fin (finrank ℝ E))) (hkl : l + k = finrank ℝ E) :
    ContDiffAt ℝ n (fun q ↦ letI := g q;
      (hodgeStar o hkl : (E [⋀^Fin k]→L[ℝ] F) →L[ℝ] E [⋀^Fin l]→L[ℝ] F)) p :=
  contDiffWithinAt_hodgeStar hg o hkl

theorem contDiffOn_hodgeStar
    (hg : ContDiffOn ℝ n (fun q ↦ (letI := g q; (pseudoInnerSL : E →L[ℝ] E →L[ℝ] ℝ))) s)
    (o : Orientation ℝ E (Fin (finrank ℝ E))) (hkl : l + k = finrank ℝ E) :
    ContDiffOn ℝ n (fun q ↦ letI := g q;
      (hodgeStar o hkl : (E [⋀^Fin k]→L[ℝ] F) →L[ℝ] E [⋀^Fin l]→L[ℝ] F)) s :=
  fun q hq ↦ contDiffWithinAt_hodgeStar (hg q hq) o hkl

theorem contDiff_hodgeStar
    (hg : ContDiff ℝ n (fun q ↦ (letI := g q; (pseudoInnerSL : E →L[ℝ] E →L[ℝ] ℝ))))
    (o : Orientation ℝ E (Fin (finrank ℝ E))) (hkl : l + k = finrank ℝ E) :
    ContDiff ℝ n (fun q ↦ letI := g q;
      (hodgeStar o hkl : (E [⋀^Fin k]→L[ℝ] F) →L[ℝ] E [⋀^Fin l]→L[ℝ] F)) :=
  contDiff_iff_contDiffAt.2 fun _ ↦ contDiffAt_hodgeStar hg.contDiffAt o hkl

/-- **The metric pairing of forms is as smooth as the metric, the pairing of the values and the
forms**, `ω` included, in every signature: `q ↦ ⟪α q, β q⟫` for the metric `g q` and the pairing
`B q`. Near `p` it is `⟪α, β⟫_{g q} = ⟪α, β ∘ S_q⟫_{g p}`, `S_q = ♯_q ∘ ♭_p`. -/
theorem contDiffWithinAt_metricPairing {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {B : P → V →L[ℝ] W →L[ℝ] U} {α : P → E [⋀^Fin k]→L[ℝ] V} {β : P → E [⋀^Fin k]→L[ℝ] W}
    (hg : ContDiffWithinAt ℝ n (fun q ↦ (letI := g q; (pseudoInnerSL : E →L[ℝ] E →L[ℝ] ℝ))) s p)
    (hB : ContDiffWithinAt ℝ n B s p) (hα : ContDiffWithinAt ℝ n α s p)
    (hβ : ContDiffWithinAt ℝ n β s p) :
    ContDiffWithinAt ℝ n (fun q ↦ letI := g q; metricPairing (B q) k (α q) (β q)) s p := by
  set b := Module.finBasis ℝ E
  set S : P → E →L[ℝ] E := fun q ↦ (letI := g q; sharpL E) ∘L
    (letI := g p; (pseudoInnerSL : E →L[ℝ] E →L[ℝ] ℝ))
  set d := (letI := g p; metricForm.dualBasis toBilinForm_nondegenerate b)
  have hd (q : P) (i : Fin (finrank ℝ E)) :
      (letI := g q; metricForm.dualBasis toBilinForm_nondegenerate b i) = S q (d i) := by
    rw [← (letI := g p; sharpL_coord_eq_dualBasis b i), ContinuousLinearMap.comp_apply,
      (letI := g p; pseudoInnerSL_sharpL _), (letI := g q; sharpL_coord_eq_dualBasis b i)]
  have hP (q : P) : (letI := g q; metricPairing (B q) k (α q) (β q)) =
      ((k.factorial : ℕ) : ℝ)⁻¹ • ∑ I : Fin k → Fin (finrank ℝ E), B q (apply ℝ E V (b ∘ I) (α q))
        (apply ℝ E W (d ∘ I) (compContinuousLinearMapCLM (S q) (β q))) := by
    rw [(letI := g q; metricPairing_eq_sum (B q) b k (α q) (β q))]
    exact congrArg _ (Finset.sum_congr rfl fun I _ ↦ congrArg (B q (α q (b ∘ I)))
      (congrArg (β q) (funext fun j ↦ hd q (I j))))
  have hS : ContDiffWithinAt ℝ n (fun q ↦ (compContinuousLinearMapCLM (S q) :
      (E [⋀^Fin k]→L[ℝ] W) →L[ℝ] (E [⋀^Fin k]→L[ℝ] W))) s p :=
    contDiff_compContinuousLinearMapCLM_of_finiteDimensional.comp_contDiffWithinAt
      ((contDiffWithinAt_sharpL hg).clm_comp contDiffWithinAt_const)
  exact (ContDiffWithinAt.const_smul _ (ContDiffWithinAt.sum fun I _ ↦
    (hB.clm_apply ((contDiffWithinAt_const (c := apply ℝ E V (b ∘ I))).clm_apply hα)).clm_apply
      ((contDiffWithinAt_const (c := apply ℝ E W (d ∘ I))).clm_apply (hS.clm_apply hβ)))).congr
    (fun q _ ↦ hP q) (hP p)

end ContinuousAlternatingMap
