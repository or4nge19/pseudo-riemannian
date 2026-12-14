/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

import tests.Counterexamples.TimeFunction
meta import Lean.Util.CollectAxioms
meta import Lean.Elab.Command

/-!
# Transitive dependency guards for time and Wick geometry

Imported opaque proofs may lack a theorem tag. Inspect the dependencies of every
exported declaration, including the eight predicates and the witnesses below.
-/

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let modules := #[
    `PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.Pseudo.Wick,
    `PseudoRiemannian.ToMathlib.Topology.EMetricSpace.MetricDerivative,
    `PseudoRiemannian.ToMathlib.Geometry.Manifold.Riemannian.Length,
    `PseudoRiemannian.ToMathlib.Geometry.Manifold.Riemannian.ArcLength,
    `PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.CausalCompactness,
    `PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.TimeFunction,
    `PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.Steep,
    `PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.TimeBounds,
    `PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.PseudoRiemannian.Wick,
    `PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Temporal,
    `tests.Counterexamples.CurveLength,
    `tests.Counterexamples.TimeFunction]
  let env ← getEnv
  let mut names := #[]
  for m in modules do
    let some i := env.header.moduleNames.idxOf? m | throwError "Missing module {m}"
    for ci in env.header.moduleData[i]!.constants do
      names := names.push ci.name
  for n in #[
      ``Manifold.ConeStructure.IsTimeFunction, ``Manifold.ConeStructure.IsTemporalFunction,
      ``Manifold.ConeStructure.IsProperTimeFunction, ``Manifold.ConeStructure.HasCauchyLevels,
      ``Manifold.ConeStructure.IsCauchyTimeFunction, ``Manifold.ConeStructure.IsSteep,
      ``PseudoRiemannian.TimeOrientation.IsUnitSteep,
      ``Manifold.ConeStructure.IsLocallyAntiLipschitz,
      ``Manifold.ConeStructure.IsTimeFunction.isCauchyTimeFunction_iff_hasCauchyLevels,
      ``Manifold.ConeStructure.IsCauchyTimeFunction.existsUnique,
      ``Manifold.ConeStructure.IsSteep.isCauchyTimeFunction,
      ``Manifold.ConeStructure.IsLocallyAntiLipschitz.isTimeFunction,
      ``PseudoRiemannian.TimeOrientation.isUnitSteep_iff_timecone,
      ``Counterexample.TimeFunction.jump,
      ``Counterexample.TimeFunction.steep_independent,
      ``Counterexample.TimeFunction.cauchy_levels_not_cauchy_time,
      ``Counterexample.TimeFunction.vacuous_crossing] do
    unless names.contains n do throwError "Missing time declaration {n}"
  for n in names do
    let extra := (← collectAxioms n).filter fun ax ↦ !allowed.contains ax
    unless extra.isEmpty do
      throwError "{n} depends on additional axioms {extra}"
