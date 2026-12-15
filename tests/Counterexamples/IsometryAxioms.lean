/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.IsometryGeodesic
import PseudoRiemannian.ToMathlib.Analysis.Calculus.NullPolarization
import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Killing.Null
import PseudoRiemannian.ToMathlib.Analysis.ODE.Peano
import
  PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.GeodesicPeano
import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Killing.FlatLie
import tests.Counterexamples.Isometry
import tests.Counterexamples.Killing
import tests.Counterexamples.KillingPotential
import tests.Counterexamples.KinkLine
meta import Lean.Util.CollectAxioms
meta import Lean.Elab.Command

/-!
# Axiom guards for local isometries and Killing tensors

Check the transitive dependencies of every exported declaration in the geometry and
counterexample modules, including opaque proofs in the public module data.
-/

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let modules := #[
    `PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Isometry,
    `PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.IsometryGeodesic,
    `PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.IsometryRigidity,
    `PseudoRiemannian.ToMathlib.Analysis.Calculus.KillingField,
    `PseudoRiemannian.ToMathlib.Analysis.Calculus.NullPolarization,
    `PseudoRiemannian.ToMathlib.Analysis.Calculus.Polarization,
    `PseudoRiemannian.ToMathlib.Analysis.ODE.Peano,
    `PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.GeodesicPeano,
    `PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Killing.Collineation,
    `PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Killing.FlatLie,
    `PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Killing.Null,
    `PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Killing.Tensor,
    `PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LieHom,
    `PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Tensor,
    `PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.TensorLie,
    `tests.Counterexamples.Isometry,
    `tests.Counterexamples.Killing,
    `tests.Counterexamples.KillingPotential,
    `tests.Counterexamples.KinkLine]
  let env ← getEnv
  for m in modules do
    let some i := env.header.moduleNames.idxOf? m | throwError "Missing module {m}"
    for ci in env.header.moduleData[i]!.constants do
      let extra := (← collectAxioms ci.name).filter fun ax ↦ !allowed.contains ax
      unless extra.isEmpty do
        throwError "{ci.name} depends on additional axioms {extra}"
