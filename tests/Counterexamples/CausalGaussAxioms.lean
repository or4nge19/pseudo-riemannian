/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

import tests.Counterexamples.BranchingEmerald
import tests.Counterexamples.BranchingTimelike
import tests.Counterexamples.CauchyHalfLine
import tests.Counterexamples.ChronologicalInterval
import tests.Counterexamples.GaussHalfLine
import tests.Counterexamples.GaussPlane
import tests.Counterexamples.GeodesicSpray
import tests.Counterexamples.GeodesicVariation
import tests.Counterexamples.HalfSpace
import tests.Counterexamples.HilbertOrder
import tests.Counterexamples.HolderBubble
import tests.Counterexamples.MinkowskiRay
import tests.Counterexamples.NullHalfPlane
import tests.Counterexamples.PrueferTimelike
import tests.Counterexamples.Reflectivity
import tests.Counterexamples.TimelikeDimension
meta import Lean.Util.CollectAxioms
meta import Lean.Elab.Command

/-!
# Transitive dependency guards for the causal and geodesic counterexamples

Check each theorem in the witness modules, including the three obstructions to continuous
timelike selection, together with the common relation lemmas.
The joint import also checks that the Cauchy and ladder developments coexist.
-/

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let modules := #[
    `tests.Counterexamples.BranchingEmerald,
    `tests.Counterexamples.BranchingTimelike,
    `tests.Counterexamples.CauchyHalfLine,
    `tests.Counterexamples.ChronologicalInterval,
    `tests.Counterexamples.GaussHalfLine,
    `tests.Counterexamples.GaussPlane,
    `tests.Counterexamples.GeodesicSpray,
    `tests.Counterexamples.GeodesicVariation,
    `tests.Counterexamples.HalfSpace,
    `tests.Counterexamples.HilbertOrder,
    `tests.Counterexamples.HolderBubble,
    `tests.Counterexamples.MinkowskiRay,
    `tests.Counterexamples.NullHalfPlane,
    `tests.Counterexamples.PrueferTimelike,
    `tests.Counterexamples.Reflectivity,
    `tests.Counterexamples.TimelikeDimension]
  let env ← getEnv
  let mut names := #[
    ``Manifold.ConeStructure.IsCausalCurveOn.causalLE_of_le,
    ``Manifold.ConeStructure.IsTimelikeCurveOn.chronoLT_of_lt,
    ``Manifold.ConeStructure.ChronoLT.mem_closure_chronoPast,
    ``Manifold.ConeStructure.ChronoLT.mem_closure_chronoFuture]
  for m in modules do
    let some i := env.header.moduleNames.idxOf? m | throwError "Missing test module {m}"
    for ci in env.header.moduleData[i]!.constants do
      if ci matches .thmInfo _ then names := names.push ci.name
  for name in names do
    let extra := (← collectAxioms name).filter fun ax ↦ !allowed.contains ax
    unless extra.isEmpty do
      throwError "{name} depends on additional axioms {extra}"
