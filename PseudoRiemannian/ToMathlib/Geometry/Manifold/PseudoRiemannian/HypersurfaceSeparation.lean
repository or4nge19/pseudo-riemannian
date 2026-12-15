/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.AvezSeifert
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.CausalPlain
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.CausalCompactness

/-!
# Time separation from a set

The supremum of point separations is attained as soon as the relevant part
of the source lies in a compact subset of the source. For a Cauchy surface
the compact causal shadow suffices, even if the surface is noncompact.

## References

* B. O'Neill, *Semi-Riemannian Geometry*, Theorem 14.44.
-/

public section

open Bundle Set Filter MeasureTheory Manifold
open CovariantDerivative PseudoRiemannian PseudoInnerProductSpace
open scoped Manifold ContDiff Topology NNReal ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace PseudoRiemannian.TimeOrientation

variable [IsManifold I 1 M] [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsLorentzian I M] (o : TimeOrientation I M) {S K : Set M} {p q : M}

local notation "C" => TimeOrientation.coneStructure o

/-- Lorentzian time separation from an arbitrary source, zero off its future. -/
@[expose] noncomputable def timeSeparationFrom (S : Set M) (q : M) : ℝ≥0∞ :=
  ⨆ p ∈ S, o.timeSeparation p q

/-- A point of the source gives a lower bound for separation from the source. -/
theorem timeSeparation_le_timeSeparationFrom (hp : p ∈ S) :
    o.timeSeparation p q ≤ o.timeSeparationFrom S q :=
  le_iSup₂_of_le p hp le_rfl

/-- Positivity of separation from a set is equivalent to chronological reachability. -/
theorem timeSeparationFrom_pos_iff
    [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)]
    (hp : (C).IsCausallyPlain) :
    0 < o.timeSeparationFrom S q ↔ q ∈ (C).chronoFuture S := by
  simp only [timeSeparationFrom, lt_iSup_iff, o.timeSeparation_pos_iff hp, (C).mem_chronoFuture,
    exists_prop]

variable [T2Space M]

/-- Attainment on a compact subset containing all possible nontrivial starting
points. No differentiability or achronality of the source is required. -/
theorem exists_timeSeparation_eq_timeSeparationFrom
    [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)]
    (hG : (C).IsGloballyHyperbolic) (hk : IsCompact K) (hks : K ⊆ S)
    (hsk : ∀ p ∈ S, (C).CausalPrec p q → p ∈ K) (hpos : 0 < o.timeSeparationFrom S q) :
    ∃ p ∈ K, o.timeSeparation p q = o.timeSeparationFrom S q := by
  have hc : UpperSemicontinuousOn (fun x ↦ o.timeSeparation x q) K := by
    intro x _ a ha
    exact ((continuous_id.prodMk (continuous_const (y := q))).continuousWithinAt).eventually
      (o.upperSemicontinuous_timeSeparation hG (x, q) a ha)
  have he {p} (hp : p ∈ S) (h : 0 < o.timeSeparation p q) : p ∈ K :=
    hsk p hp (Classical.byContradiction fun hn ↦ h.ne' (o.timeSeparation_eq_zero hn))
  have hne : K.Nonempty := by
    obtain ⟨p, hp⟩ := lt_iSup_iff.mp hpos
    obtain ⟨hs, h⟩ := lt_iSup_iff.mp hp
    exact ⟨p, he hs h⟩
  obtain ⟨p, hp, hm⟩ := hc.exists_isMaxOn hne hk
  refine ⟨p, hp, le_antisymm (o.timeSeparation_le_timeSeparationFrom (hks hp))
    (iSup₂_le fun x hx ↦ ?_)⟩
  rcases eq_or_ne (o.timeSeparation x q) 0 with hz | hz
  · rw [hz]; exact zero_le
  exact hm (he hx (pos_of_ne_zero hz))

variable [FiniteDimensional ℝ E] [IsManifold I 3 M]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  [BoundarylessManifold I M]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]

/-- In a globally hyperbolic spacetime the separation from a source with
compact causal shadow is realized by a timelike geodesic in its chronological future. -/
theorem exists_isGeodesicOn_timeSeparationFrom
    (hcov : cov.IsPseudoLeviCivitaConnection) (hG : (C).IsGloballyHyperbolic)
    (hk : IsCompact K) (hks : K ⊆ S) (hsk : ∀ p ∈ S, (C).CausalPrec p q → p ∈ K)
    (hpos : 0 < o.timeSeparationFrom S q) :
    ∃ γ : ℝ → M, cov.IsGeodesicOn γ (Icc 0 1) ∧ γ 0 ∈ S ∧ γ 1 = q ∧
      (velocityWithin I γ (Icc 0 1) 0).2 ∈ o.timecone (γ 0) ∧
      ENNReal.ofReal (lorentzianLength I γ 0 1) = o.timeSeparationFrom S q := by
  have : IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _) :=
    IsContMDiffPseudoRiemannianBundle.of_le (n := 1) zero_le
  have : ContMDiffCovariantDerivative cov 0 := cov.contMDiffCovariantDerivative_zero_of_one
  obtain ⟨p, hp, he⟩ := o.exists_timeSeparation_eq_timeSeparationFrom hG hk hks hsk hpos
  have hpq : (C).CausalPrec p q := by
    by_contra hn
    exact hpos.ne (he.symm.trans (o.timeSeparation_eq_zero hn)).symm
  obtain ⟨γ, hg, hc, h₀, h₁, hl⟩ := hcov.exists_isGeodesicOn_timeSeparation hG hpq
  refine ⟨γ, hg, h₀.symm ▸ hks hp, h₁, ?_, hl.trans he⟩
  have hm := hcov.isPseudoMetricCompatible
  obtain ⟨τ, hτ, hv⟩ := o.mem_coneStructure_cone.mp
    (hg.velocityWithin_mem_cone hm hc zero_lt_one (left_mem_Icc.mpr zero_le_one))
  rw [o.timecone_eq_of_mem hτ]
  have h := hpos.trans_eq (hl.trans he).symm
  rw [ENNReal.ofReal_pos, hg.lorentzianLength_eq hm zero_le_one,
    sub_zero, one_mul, Real.sqrt_pos] at h
  exact ⟨h, hv.2⟩

/-- Avez–Seifert from an arbitrary Cauchy surface. Its Cauchy property gives
both global hyperbolicity and compactness of the relevant part of the source. -/
theorem exists_isGeodesicOn_timeSeparationFrom_of_isCauchyHypersurface
    [ParacompactSpace M] (hcov : cov.IsPseudoLeviCivitaConnection)
    (hS : (C).IsCauchyHypersurface S) (hpos : 0 < o.timeSeparationFrom S q) :
    ∃ γ : ℝ → M, cov.IsGeodesicOn γ (Icc 0 1) ∧ γ 0 ∈ S ∧ γ 1 = q ∧
      (velocityWithin I γ (Icc 0 1) 0).2 ∈ o.timecone (γ 0) ∧
      ENNReal.ofReal (lorentzianLength I γ 0 1) = o.timeSeparationFrom S q := by
  have : IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _) :=
    IsContMDiffPseudoRiemannianBundle.of_le (n := 1) zero_le
  have hc := o.isContinuous_coneStructure.toIsProper
  have hp := o.isCausallyPlain_coneStructure
  have hk := hS.isCompact_inter_causalFuture_union_causalPast hc.isClosedConeBundle
    (fun x ↦ ⟨closure_nonempty_iff.mp ⟨x, hc.mem_closure_chronoPast x⟩,
      closure_nonempty_iff.mp ⟨x, hc.mem_closure_chronoFuture x⟩⟩)
    hp (isCompact_singleton (x := q))
  exact o.exists_isGeodesicOn_timeSeparationFrom hcov (hS.isGloballyHyperbolic hc hp)
    hk inter_subset_left (fun x hx h ↦ ⟨hx, Or.inr ⟨q, rfl, (C).causalLE_iff.mpr (Or.inr h)⟩⟩)
    hpos

end PseudoRiemannian.TimeOrientation
