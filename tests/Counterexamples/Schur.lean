/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import tests.OpenSubset
public import
  PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Schur

/-!
# Dimension and preconnectedness in Schur's lemma

On the entire warped plane with scale factor `1 + t²`, the Ricci multiplier takes
different values along the time axis. On the discrete manifold of two points, every
function is a Ricci multiplier and is locally constant.

## Main statements

* `warped_plane` isolates the dimension restriction.
* `two_points` isolates preconnectedness in the global conclusion.
-/

@[expose] public noncomputable section

open PseudoInnerProductSpace CovariantDerivative PseudoRiemannian TopologicalSpace OpenSubsetTest
open scoped Manifold ContDiff

namespace Counterexample.Schur

section Surface

local notation "U" => slab isOpen_univ
local notation "I" => 𝓘(ℝ, ℝ × ℝ)

/-- The smooth metric `-dt² + (1 + t²)² dx²` on the entire slab. -/
def warped : PseudoRiemannianMetric I ∞ U :=
  (U).metricOfContDiffOn (warpedForm fun t ↦ 1 + t ^ 2)
    (fun _ v w ↦ by rw [warpedForm_apply, warpedForm_apply]; ring)
    (fun x v hv ↦ (isInvertible_of_warped (s := U)
      (g := warpedForm fun t ↦ 1 + t ^ 2)
      (a := fun t ↦ 1 + t ^ 2) (fun p _ ↦ warpedForm_apply _ p) x.2
      (by positivity)).injective
        (ContinuousLinearMap.ext fun w ↦ by simpa using hv w))
    (by
      rw [contDiffOn_clm_apply]
      intro u
      rw [contDiffOn_clm_apply]
      intro v
      simp only [warpedForm_apply]
      fun_prop)

/-- The dimension hypothesis of `isLocallyConstant_of_ricci_eq` is necessary.
The Ricci multiplier is two at time zero and one at time one. -/
theorem warped_plane :
    letI := warped.toPseudoInnerProductSpace
    letI : IsContMDiffPseudoRiemannianBundle I ∞ (ℝ × ℝ) (TangentSpace I : U → Type) :=
      warped.isContMDiffPseudoRiemannianBundle
    (∀ p : U, (pseudoLeviCivitaConnection I U).ricci p =
      (2 / (1 + p.1.1 ^ 2)) • pseudoInnerSL) ∧
        ¬ IsLocallyConstant (fun p : U ↦ 2 / (1 + p.1.1 ^ 2)) := by
  let _ := warped.toPseudoInnerProductSpace
  have : IsContMDiffPseudoRiemannianBundle I ∞ (ℝ × ℝ) (TangentSpace I : U → Type) :=
    warped.isContMDiffPseudoRiemannianBundle
  constructor
  · intro p
    have hd : deriv (fun t : ℝ ↦ 1 + t ^ 2) = fun t ↦ 2 * t := by
      funext t
      rw [((hasDerivAt_pow 2 t).const_add 1).deriv]
      norm_num
    have hr := ricci_of_warped_opens (cov := pseudoLeviCivitaConnection I U)
      (g := warpedForm fun t ↦ 1 + t ^ 2) (a := fun t ↦ 1 + t ^ 2)
      (fun _ _ _ ↦ rfl) (fun q _ ↦ warpedForm_apply _ q) (fun _ _ ↦ by fun_prop)
      (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I) p
    rw [hd, ((hasDerivAt_id' p.1.1).const_mul 2).deriv, mul_one] at hr
    exact hr
  · intro h
    let γ : ℝ → U := fun t ↦ ⟨(t, 0), ⟨trivial, trivial⟩⟩
    have hc : Continuous γ := (continuous_id.prodMk continuous_const).subtype_mk _
    have he := (h.comp_continuous hc).apply_eq_of_preconnectedSpace 0 1
    norm_num [Function.comp_def, γ] at he

end Surface

section Discrete

local notation "Z" => Fin 0 → ℝ
local notation "I" => 𝓘(ℝ, Z)

/-- The two-point space with its discrete charts. -/
local instance charts : ChartedSpace Z (Fin 2) := ChartedSpace.ofDiscreteTopology

/-- All changes of discrete charts are smooth. -/
local instance manifold : IsManifold I ∞ (Fin 2) := IsManifold.of_discreteTopology ∞

/-- The unique metric in dimension zero. -/
def discreteMetric : PseudoRiemannianMetric I ∞ (Fin 2) where
  pseudoInner _ := 0
  symm _ _ _ := rfl
  nondegenerate _ v _ := Subsingleton.elim (α := Z) v 0
  contMDiff := contMDiff_of_discreteTopology

/-- Preconnectedness in `apply_eq_of_ricci_eq` is necessary even for a smooth metric.
Dimension zero is allowed by its hypothesis `finrank ℝ E ≠ 2`. -/
theorem two_points :
    letI := discreteMetric.toPseudoInnerProductSpace
    letI : IsContMDiffPseudoRiemannianBundle I ∞ Z (TangentSpace I : Fin 2 → Type) :=
      discreteMetric.isContMDiffPseudoRiemannianBundle
    let f : Fin 2 → ℝ := fun i ↦ i.val
    Module.finrank ℝ Z ≠ 2 ∧
      (∀ i, (pseudoLeviCivitaConnection I (Fin 2)).ricci i = f i • pseudoInnerSL) ∧
      IsLocallyConstant f ∧ f 0 ≠ f 1 ∧ ¬ PreconnectedSpace (Fin 2) := by
  let _ := discreteMetric.toPseudoInnerProductSpace
  have : IsContMDiffPseudoRiemannianBundle I ∞ Z (TangentSpace I : Fin 2 → Type) :=
    discreteMetric.isContMDiffPseudoRiemannianBundle
  let f : Fin 2 → ℝ := fun i ↦ i.val
  have hn : Module.finrank ℝ Z ≠ 2 := by simp
  have hr (i : Fin 2) : (pseudoLeviCivitaConnection I (Fin 2)).ricci i = f i • pseudoInnerSL := by
    ext v w
    have h : v = 0 := Subsingleton.elim (α := Z) _ _
    rw [h, map_zero, map_zero]
  have hl := (isPseudoMetricCompatible_pseudoLeviCivitaConnection I).isLocallyConstant_of_ricci_eq
    (torsion_pseudoLeviCivitaConnection_eq_zero I) hr hn
  have he : f 0 ≠ f 1 := by norm_num [f]
  exact ⟨hn, hr, hl, he, fun _ ↦ he (hl.apply_eq_of_preconnectedSpace 0 1)⟩

end Discrete

end Counterexample.Schur
