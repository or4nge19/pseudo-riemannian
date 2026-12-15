/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Penrose
import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.WarpedProduct.RoundTrapping
meta import Lean.Util.CollectAxioms
meta import Lean.Elab.Command

/-!
# A contracting flat witness for Penrose's theorem

In every spatial dimension `n + 2`, take cosmic time in `(-∞, 0)` and scale `a(t) = -t`.
At time `-1` the sphere of radius two is trapped. Keeping the slice and the spacetime
fixed, every radius in `(0, 1]` fails the strict expansion condition.
-/

open Set TopologicalSpace Module PseudoRiemannian PseudoRiemannian.RobertsonWalker
open scoped Manifold ContDiff

namespace Counterexample.PenroseWitness

local notation "J₋" => (Opens.mk (Iio (0 : ℝ)) isOpen_Iio : Opens ℝ)
local notation "a₋" => (Neg.neg : ℝ → ℝ)
local notation "t₀" => (Subtype.mk (-1) neg_one_lt_zero : J₋)

/-- The contracting linear scale has the regularity needed by the Ricci calculation. -/
theorem contDiffAt_scale (t : ℝ) (_ : t ∈ J₋) : ContDiffAt ℝ 2 a₋ t :=
  contDiffAt_id.neg

/-- Positivity of the contracting linear scale on the negative time axis. -/
theorem scale_pos (t : ℝ) (ht : t ∈ J₋) : 0 < a₋ t := neg_pos.mpr ht

/-- The second derivative of the logarithm is strictly negative. -/
theorem log_scale_strict (t : ℝ) (ht : t ∈ J₋) :
    deriv (deriv (Real.log ∘ a₋)) t < 0 := by
  rw [deriv_deriv_log_scale (contDiffAt_scale t ht) (scale_pos t ht), deriv_neg',
    deriv_const]
  exact div_neg_of_neg_of_pos (by norm_num) (pow_pos (scale_pos t ht) 2)

variable (n : ℕ)

local notation "E₀" => EuclideanSpace ℝ (Fin (n + 2))
local notation "Iₘ" => (ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, E₀))
local notation "g" => flatMetric E₀ contDiffAt_scale scale_pos
local notation "W" => isWarpedProduct_flatMetric (V := E₀) contDiffAt_scale scale_pos

/-- All the hypotheses of `TimeOrientation.penrose` hold together on the negative time
axis times Euclidean space. The last conjunct is the conclusion of that theorem. -/
theorem penrose_witness :
    letI : Fact (finrank ℝ E₀ = n + 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
    letI := (g).toPseudoInnerProductSpace
    letI := isLorentzian_flat W
    let o := flatTimeOrientation W
    let slice := {p : J₋ × E₀ | p.1 = t₀}
    PreconnectedSpace (J₋ × E₀) ∧ o.coneStructure.IsCauchyHypersurface slice ∧
      ¬ IsCompact slice ∧ NullConvergence Iₘ (J₋ × E₀) ∧
      o.IsClosedFutureTrappedSurface (𝓡 (n + 1)) (flatSphere t₀ 2) ∧
      ¬ o.IsFutureNullComplete := by
  let _ : Fact (finrank ℝ E₀ = n + 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let _ := (g).toPseudoInnerProductSpace
  let _ := isLorentzian_flat W
  let o := flatTimeOrientation W
  have hJ : Convex ℝ (J₋ : Set ℝ) := convex_Iio _
  have : PreconnectedSpace J₋ := isPreconnected_iff_preconnectedSpace.mp hJ.isPreconnected
  have hS := isCauchyHypersurface_flatSlice W hJ continuous_neg.continuousOn t₀
  have hn := not_isCompact_flatSlice (V := E₀) t₀
  have hRic := nullConvergence_flat W contDiffAt_scale (fun t ht ↦ (log_scale_strict t ht).le)
  have hP : o.IsClosedFutureTrappedSurface (𝓡 (n + 1)) (flatSphere t₀ 2) :=
    (isClosedFutureTrappedSurface_flatSphere_iff W (by norm_num : (0 : ℝ) < 2)
      (differentiable_neg (t₀ : ℝ))).mpr ⟨Nat.succ_pos _, by norm_num⟩
  exact ⟨inferInstance, hS, hn, hRic, hP, o.penrose hS hn hP (fun y _ ↦ hRic y)⟩

/-- Isolate the trapped-surface hypothesis of `TimeOrientation.penrose`. For a positive
radius at most one, the same noncompact Cauchy slice and global null convergence remain.
The sphere is still nonempty, compact, boundaryless, spacelike and of codimension two.
Only strict negativity of all the future null expansions fails. -/
theorem small_sphere {r : ℝ} (hr : 0 < r) (hs : r ≤ 1) :
    letI : Fact (finrank ℝ E₀ = n + 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
    letI := (g).toPseudoInnerProductSpace
    letI := isLorentzian_flat W
    let o := flatTimeOrientation W
    let slice := {p : J₋ × E₀ | p.1 = t₀}
    let S := Metric.sphere (0 : E₀) 1
    PreconnectedSpace (J₋ × E₀) ∧ o.coneStructure.IsCauchyHypersurface slice ∧
      ¬ IsCompact slice ∧ NullConvergence Iₘ (J₋ × E₀) ∧ Nonempty S ∧ CompactSpace S ∧
      BoundarylessManifold (𝓡 (n + 1)) S ∧
      finrank ℝ (ℝ × E₀) = finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) + 2 ∧
      IsSpacelikeImmersion (𝓡 (n + 1)) Iₘ 2 (flatSphere (V := E₀) t₀ r) ∧
      ¬ o.IsClosedFutureTrappedSurface (𝓡 (n + 1)) (flatSphere t₀ r) := by
  let _ : Fact (finrank ℝ E₀ = n + 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let _ := (g).toPseudoInnerProductSpace
  let _ := isLorentzian_flat W
  obtain ⟨hc, hS, hn, hRic, hP, -⟩ := penrose_witness n
  refine ⟨hc, hS, hn, hRic, hP.1, hP.2.1, hP.boundarylessManifold, hP.finrank_eq,
    (isSpacelikeImmersion_flatSphere W t₀ hr.ne').of_le (by simp), ?_⟩
  exact not_trapped_flatSphere_of_mul_abs_le_one W hr (differentiable_neg (t₀ : ℝ))
    (by simpa using hs)

end Counterexample.PenroseWitness

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[
    ``PseudoRiemannian.RobertsonWalker.flatMetric,
    ``PseudoRiemannian.RobertsonWalker.isWarpedProduct_flatMetric,
    ``PseudoRiemannian.RobertsonWalker.inner_negBase,
    ``PseudoRiemannian.RobertsonWalker.inner_negFiber,
    ``PseudoRiemannian.RobertsonWalker.not_isCompact_flatSlice,
    ``PseudoRiemannian.RobertsonWalker.flatScale_pos,
    ``PseudoRiemannian.RobertsonWalker.inner_flatUnitTime,
    ``PseudoRiemannian.RobertsonWalker.flatTimeOrientation,
    ``PseudoRiemannian.RobertsonWalker.isLorentzian_flat,
    ``PseudoRiemannian.RobertsonWalker.mem_flatCone_iff,
    ``PseudoRiemannian.RobertsonWalker.deriv_deriv_log_scale,
    ``PseudoRiemannian.RobertsonWalker.ricci_flat_null,
    ``PseudoRiemannian.RobertsonWalker.nullConvergence_flat,
    ``PseudoRiemannian.RobertsonWalker.dist_le_of_causalLE_flat,
    ``PseudoRiemannian.RobertsonWalker.forall_existsUnique_slice_of_dist_le,
    ``PseudoRiemannian.RobertsonWalker.isCauchyHypersurface_flatSlice,
    ``PseudoRiemannian.IsIsometricImmersion.nullExpansion_of_cov_normal_eq_smul,
    ``PseudoRiemannian.RobertsonWalker.flatSphere,
    ``PseudoRiemannian.RobertsonWalker.mfderiv_flatSphere,
    ``PseudoRiemannian.RobertsonWalker.isSpacelikeImmersion_flatSphere,
    ``PseudoRiemannian.RobertsonWalker.flatSphere_time_normal,
    ``PseudoRiemannian.RobertsonWalker.flatSphere_radial_normal,
    ``PseudoRiemannian.RobertsonWalker.exists_eq_time_add_radial,
    ``PseudoRiemannian.RobertsonWalker.inner_flatSphere_normal,
    ``PseudoRiemannian.RobertsonWalker.isFutureNullNormal_flatSphere_iff,
    ``PseudoRiemannian.RobertsonWalker.cov_flatSphere_normals,
    ``PseudoRiemannian.RobertsonWalker.nullExpansion_flatSphere,
    ``PseudoRiemannian.RobertsonWalker.flatSphere_radial_expansion,
    ``PseudoRiemannian.RobertsonWalker.mem_normalizedFutureNullNormals_flatSphere,
    ``PseudoRiemannian.RobertsonWalker.isClosedFutureTrappedSurface_flatSphere_iff,
    ``PseudoRiemannian.RobertsonWalker.exists_trapped_flatSphere_iff,
    ``PseudoRiemannian.RobertsonWalker.not_trapped_flatSphere_of_mul_abs_le_one,
    ``PseudoRiemannian.RobertsonWalker.not_isFutureNullComplete_flatMetric,
    ``Counterexample.PenroseWitness.contDiffAt_scale,
    ``Counterexample.PenroseWitness.scale_pos,
    ``Counterexample.PenroseWitness.log_scale_strict,
    ``Counterexample.PenroseWitness.penrose_witness,
    ``Counterexample.PenroseWitness.small_sphere] do
    let extra := (← collectAxioms name).filter fun ax ↦ !allowed.contains ax
    unless extra.isEmpty do
      throwError "{name} uses additional axioms {extra}"
