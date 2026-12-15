/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.CausalLength
import tests.Counterexamples.TimeSeparation
import tests.Counterexamples.ViciousCylinder
meta import Lean.Util.CollectAxioms
meta import Lean.Elab.Command

/-!
# Transitive dependency guards for Lorentzian time separation

Check every exported declaration of the length, compactness, comparison and example modules.
-/

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let modules := #[
    `PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.CausalLength,
    `PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.TimeSeparation,
    `PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.LengthLimit,
    `PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.MaximalCausalCurve,
    `PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.TimeSeparationComparison,
    `tests.Counterexamples.ViciousCylinder,
    `tests.Counterexamples.TimeSeparation]
  let env ← getEnv
  let mut names := #[]
  for m in modules do
    let some i := env.header.moduleNames.idxOf? m | throwError "Missing module {m}"
    for ci in env.header.moduleData[i]!.constants do
      names := names.push ci.name
  for n in #[
      ``CovariantDerivative.IsConvexOpen.exists_isGeodesicOn_maximizing,
      ``PseudoRiemannian.TimeOrientation.ofReal_lorentzianLength_eq_lintegral,
      ``PseudoRiemannian.TimeOrientation.lorentzianLength_eq_timeSeparation_of_subset,
      ``PseudoRiemannian.TimeOrientation.timeSeparation,
      ``PseudoRiemannian.TimeOrientation.add_timeSeparation_le,
      ``PseudoRiemannian.TimeOrientation.timeSeparation_pos_iff,
      ``PseudoRiemannian.TimeOrientation.lowerSemicontinuous_timeSeparation,
      ``PseudoRiemannian.TimeOrientation.eventually_lorentzianLength_lt_of_tendsto,
      ``PseudoRiemannian.TimeOrientation.exists_isCausalCurveOn_timeSeparation,
      ``PseudoRiemannian.TimeOrientation.continuous_timeSeparation,
      ``PseudoRiemannian.TimeOrientation.timeSeparation_ofField_const,
      ``Counterexample.HolderBubble.exists_timeSeparation_pos_not_chronoLT,
      ``Counterexample.HolderBubble.bubble_discontinuous,
      ``Counterexample.TimeSeparation.not_attained,
      ``Counterexample.TimeSeparation.slit_discontinuous,
      ``Counterexample.ViciousCylinder.infinite] do
    unless names.contains n do throwError "Missing time declaration {n}"
  for n in names do
    let extra := (← collectAxioms n).filter fun ax ↦ !allowed.contains ax
    unless extra.isEmpty do
      throwError "{n} depends on additional axioms {extra}"
