/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Hawking
import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.WarpedProduct.SliceConvergence
import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.TimelikeFocal
import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Variation.Horismos
import tests.Counterexamples.Hawking
meta import Lean.Util.CollectAxioms
meta import Lean.Elab.Command

/-!
# Axiom guards for Avez–Seifert and Hawking

Check every exported declaration in the rigidity, variation, comparison and example modules.
-/

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let modules := #[
    `PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.NullIndex,
    `PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Variation.Null,
    `PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Variation.Timelike,
    `PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Variation.Horismos,
    `PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.MaximizingCorner,
    `PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.AvezSeifert,
    `PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.HypersurfaceSeparation,
    `PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Variation.ProperTime,
    `PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.TimelikeIndex,
    `PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.NormalMaximizer,
    `PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Hawking,
    `PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.WarpedProduct.SliceConvergence,
    `PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.WarpedProduct.FlatCompleteness,
    `PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.JacobiUniqueness,
    `PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.TimelikeFocal,
    `tests.Counterexamples.Hawking]
  let env ← getEnv
  let mut names := #[]
  for m in modules do
    let some i := env.header.moduleNames.idxOf? m | throwError "Missing module {m}"
    for ci in env.header.moduleData[i]!.constants do
      names := names.push ci.name
  for n in #[
      ``CovariantDerivative.IsPseudoLeviCivitaConnection.exists_isGeodesicOn_reparam,
      ``CovariantDerivative.IsPseudoLeviCivitaConnection.exists_isGeodesicOn_timeSeparation,
      ``PseudoRiemannian.eq_zero_of_normal_jacobi_of_maximizing,
      ``PseudoRiemannian.TimeOrientation.hawking,
      ``PseudoRiemannian.TimeOrientation.hawking_lorentzianLength_le,
      ``PseudoRiemannian.RobertsonWalker.geodesicDomain_eq_univ_flat,
      ``PseudoRiemannian.TimeOrientation.hawking_timeSeparationFrom_le_of_integral_ricci_ge,
      ``PseudoRiemannian.TimeOrientation.hawking_lorentzianLength_le_of_integral_ricci_ge,
      ``PseudoRiemannian.TimeOrientation.hawking_of_integral_ricci_ge,
      ``PseudoRiemannian.TimeOrientation.hawking_lorentzianLength_le_of_isFutureCauchyHypersurface,
      ``Counterexample.Hawking.empty_source,
      ``Counterexample.Hawking.witness,
      ``Counterexample.Hawking.static_scale,
      ``Counterexample.Hawking.cosh_scale,
      ``Counterexample.Hawking.cosh_scale_integral_ricci_neg] do
    unless names.contains n do throwError "Missing declaration {n}"
  for n in names do
    let extra := (← collectAxioms n).filter fun ax ↦ !allowed.contains ax
    unless extra.isEmpty do
      throwError "{n} depends on additional axioms {extra}"
