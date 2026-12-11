/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
-- BEGIN IMPORTS
import PseudoRiemannian.ToMathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap.Omega
import PseudoRiemannian.ToMathlib.Analysis.ODE.ExistUnique
import PseudoRiemannian.ToMathlib.Analysis.ODE.Gronwall
import PseudoRiemannian.ToMathlib.Analysis.ODE.LocalFlow
import PseudoRiemannian.ToMathlib.Analysis.ODE.PicardFunctional
import PseudoRiemannian.ToMathlib.Analysis.ODE.Spray
import PseudoRiemannian.ToMathlib.Geometry.Manifold.DifferentialForm.Stokes
import PseudoRiemannian.ToMathlib.Geometry.Manifold.DifferentialForm.StokesHausdorff
import PseudoRiemannian.ToMathlib.Geometry.Manifold.DifferentialForm.VolumeForm
import PseudoRiemannian.ToMathlib.Geometry.Manifold.IntegralCurve.FlowSmooth
import PseudoRiemannian.ToMathlib.Geometry.Manifold.IntegralCurve.LocalFlow
import PseudoRiemannian.ToMathlib.Geometry.Manifold.IsManifold.Basic
import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap
-- END IMPORTS

/-!
# Comparator solution

The library modules that prove the certified statements. Nothing is declared here: the judge
compares the definitions of `comparator.Challenge` with the library's by name, and the library's
theorems are the proofs.
-/
