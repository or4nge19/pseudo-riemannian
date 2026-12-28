/-
Copyright (c) 2020 Nicolò Cavalleri. All rights reserved.
Copyright (c) 2020 Sébastien Gouëzel. All rights reserved.
Copyright (c) 2021 Yury Kudryashov. All rights reserved.
Copyright (c) 2023 Floris van Doorn, Heather Macbeth. All rights reserved.
Copyright (c) 2025 Matteo Cipollina. All rights reserved.
Copyright (c) 2025 Sébastien Gouëzel. All rights reserved.
Copyright (c) 2025 Patrick Massot. All rights reserved.
Copyright (c) 2025 Michael Rothgang. All rights reserved.
Copyright (c) 2026 Myeongjin Kang. All rights reserved.
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE, except the declarations copied
from `Geometry/Manifold/VectorField/LieBracket.lean` and
`Geometry/Manifold/VectorBundle/CovariantDerivative/Curvature/Basic.lean`, which are released under
the MIT license, Copyright (c) 2026 Myeongjin Kang and Matteo Cipollina, with the notice below.
Authors: Sébastien Gouëzel, Yury Kudryashov, Floris van Doorn, Patrick Massot, Michael Rothgang,
  Heather Macbeth, Nicolò Cavalleri, Myeongjin Kang, Matteo Cipollina

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.BumpFunction
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.Notation
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Geometry.Manifold.VectorBundle.Tensoriality
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Orientation
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.NumberTheory.MulChar.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.Star
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.VectorBundle.Basic
public import Mathlib.Topology.VectorBundle.ContinuousAlternatingMap

public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Convex.Cone.Dual
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Geometry.Manifold.ImmersionDiff
public import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.Coevaluation
public import Mathlib.LinearAlgebra.ExteriorPower.HodgeStar
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

/-!
# From the Einstein–Hilbert action to null geodesic incompleteness

How does a stationary integral determine a tensor at every point of a possibly noncompact,
nonorientable manifold? The seven theorems at the end of this file lead from a metric to its
connection and Einstein tensor, and from variations of an integral back to Einstein's equation.
The same notion of density gives Stokes's formula for twisted forms.
In Lorentzian signature the Ricci tensor also governs the focusing of light rays.
With a noncompact Cauchy hypersurface, Penrose's theorem turns null convergence and a closed
future trapped surface into an obstruction to extending future null geodesics.

This file imports only Mathlib. Each block below copies the definitions and the proofs they
depend on verbatim from the indicated file under `PseudoRiemannian/ToMathlib`. The names are
those of the library. `Solution.lean` imports the library and proves the seven statements.
The comparator checks their types and follows each type through the definitions it uses,
including proof terms in those definitions. The only permitted axioms in the solutions are
`propext`, `Quot.sound` and `Classical.choice`.

## From a metric to its field equation

Let `M` be a manifold modelled on a finite-dimensional real normed space `E` through a model
with corners `I : ModelWithCorners ℝ E H`. A pseudo-Riemannian metric `g` assigns a continuous
symmetric nondegenerate bilinear form to each tangent space. In Lean this is an instance
`[∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]`. The class
`IsContMDiffPseudoRiemannianBundle I m E (TangentSpace I)` says these forms give a `C^m` section
of the bundle of bilinear forms. No positivity or constant signature is assumed.

* **`levi_civita`** (O'Neill 3.11). For `n : ℕ∞ω`, including `∞` and `ω`, take a `C^{n+1}` metric
  on a `C^{n+2}` manifold with corners. The Koszul formula gives a torsion-free metric-compatible
  connection. Every such connection is `C^n` and agrees with it on a field `Y` at each point
  where `Y` is differentiable. This last qualification matters. Mathlib's `CovariantDerivative`
  prescribes no value on other germs. In particular `n = 0` needs only a `C¹` metric, while the
  usual smooth version starts with a smooth metric of constant index on a boundaryless manifold.
* **`einstein_conservation`**. On a Hausdorff `C⁴` manifold with corners and a `C²` metric of
  any signature, the Einstein tensor `G = Ric - (scal / 2) g` of any `C²` Levi-Civita connection
  satisfies `div G = 0`. If the Koszul connection is `C²`, every solution of
  `G + Λ g = κ T` with `κ ≠ 0` satisfies `div T = 0`. No regularity or symmetry of `T` is assumed.
  The current `J = (B(V, ·))♯` of a differentiable tensor `B` satisfies
  `div J = (div B)(V) + tr_g B(∇V, ·)`. Thus testing the equality without the first term
  on all fields differentiable at the point detects every component of `div B`. Each
  tangent vector extends to such a field in a local trivialization. This equivalence is
  `CovariantDerivative.IsPseudoMetricCompatible.divergenceBilin_eq_zero_iff`.

## From the action to the equation

**`einstein_hilbert`** takes a `C²` metric of any signature on a Hausdorff, boundaryless `C³`
manifold of dimension `k + 1`, with a `C¹` Levi-Civita connection. For each compactly supported
symmetric `C²` field `h`, vary the metric by `gₛ = g + s h` near zero. Suppose a matter action
`S_m` has first variation `½ ∫ ⟨h, T⟩_g dvol_g` at zero for every such `h`, where `T` is a
continuous symmetric field. The brackets contract both indices using the inverse metric.
Consider the function of `s`

`∫ ((scal_{gₛ} - 2Λ) dvol_{gₛ} - (scal_g - 2Λ) dvol_g) + 2κ S_m(gₛ)`.

Its derivative at zero vanishes for every such variation **if and only if** `G + Λ g = κ T`
at every point. The normalization allows every real `κ`, including zero. Taking the zero
matter action and `T = 0` gives the vacuum principle. Only the metric varies here. No field
equation for the matter variables or boundary term is asserted.

Two details explain the generality of this formulation.

* On a frame `b`, `dvol_g` has value `√|det (g (b i) (b j))|`. Thus it is a density in every
  signature and needs no orientation. The subtraction is **inside** the integral. The difference
  vanishes off the compact set supporting the variation for all sufficiently small `s`.
  The theorem requires neither compactness of `M` nor integrability of its scalar curvature.
* The statement quantifies over families of metrics and their connections that have the required
  properties near zero. The library constructs such families
  (`PseudoRiemannian.exists_pseudoLeviCivitaConnection_family_add_smul_of_two`). Its first
  variation formula gives `-∫ ⟨h, G + Λ g - κ T⟩_g dvol_g`. The fundamental lemma for symmetric
  two-tensors then recovers the pointwise equation. Symmetric variations cannot detect a skew
  field, and integration cannot detect a change at a single point on the plane. The examples
  `ActionPrincipleTest.Flat.hTs_forced_flat` and `ActionPrincipleTest.Flat.hTc_forced_flat` in
  `tests/ActionPrinciple.lean` separate these two obstructions.

## Integration, orientation and signature

**`stokes`** (Bourbaki 11.3.4). Let `A ⊆ M` on a `C²` manifold with corners of dimension `k + 1`.
Let `η` be a twisted `k`-form with values in a real normed space `W`. Reversing the orientation
negates its value. Take a closed `K` off which `η` vanishes, with `A ∩ K` compact. Only at points
of `A ∩ K` must `η` be `C¹`, and only an open neighbourhood of this intersection must be
Hausdorff. Assume `A` is locally polyhedral at points of `A ∩ K` outside a set `Z` whose chart
images are `H^k`-null. This localizes the usual global regularity and separation assumptions.

Read the regular boundary along `f : M₀ → M` from a `C¹` manifold of dimension `k`. On `f ⁻¹' K`
the map is injective, is `C¹` at each point and lands in the regular boundary. It covers that
boundary in `K` up to an `H^k`-null set. The map of orientations puts an outward vector first
almost everywhere. The two densities are intrinsic. Off the exceptional set the
outward-first rule makes the boundary pullback odd in its orientation argument.

1. For every `interior A ⊆ B ⊆ A`, the density of `dη` restricted to `B` is integrable and its
   integral equals the integral over `A`.
2. If `A` is locally polyhedral at **every** point of `A ∩ K`, the density of `f^* η` is integrable.
3. Whenever this boundary density is integrable, `∫_A dη = ∫_{M₀} f^* η`.

In particular, the third assertion retains the exceptional set. It does not infer boundary
integrability from its nullity. The integrals are Bochner integrals, which Mathlib sets to zero
for incomplete `W`. On an oriented open set an ordinary form gives a twisted form by taking its
positive or negative according to the orientation, recovering the oriented formula (11.2.3).

* **`orientable_iff_volume_form`** (Bourbaki 10.2.4). On a Hausdorff, `σ`-compact smooth
  manifold with corners, the existence of a continuous orientation is equivalent to that of a
  nowhere-vanishing smooth top form. This requires neither a metric nor a prior choice of
  orientation. The volume density in the action exists even when no such form exists.
* **`index_locally_constant`** (Sylvester's law in families). On a real vector bundle over
  any topological space, a continuous field of symmetric nondegenerate forms has locally
  constant negative index. For a finite-dimensional fibre this is the largest dimension of a
  negative definite subspace. Thus the index is constant on a connected base even for a
  continuous metric, extending the smooth tangent bundle case (O'Neill 3.1, Exercise 3.10 (b)).
  Different components may have different indices. In infinite dimension the library assigns
  index zero by convention, so no assertion about infinite-dimensional inertia follows.

## Reading the definitions

* `PseudoInnerProductSpace 𝕜 E`, `pseudoInner 𝕜 v w`: a topological module over `ℝ` or `ℂ` with a
  continuous conjugate-symmetric sesquilinear form `pseudoInnerSL` that is nondegenerate.
* `PseudoInnerProductSpace.flatEquiv`, `sharpEquiv`, `sharpL`: the musical isomorphisms
  `v ↦ ⟪v, ·⟫` and their inverse in finite dimension, which raise indices.
* `PseudoInnerProductSpace.index`: the negative index of inertia, `QuadraticMap.sigNeg` of
  `v ↦ ⟪v, v⟫`, and `0` in infinite dimension.
* `Bundle.ContMDiffPseudoRiemannianMetric` packages the forms and their regularity so that we can
  quantify over the metrics `gₛ`. Its `toPseudoInnerProductSpace` supplies the metric on each
  fibre. The matter hypothesis writes the contraction `h_{ab} T^{ab}` as the trace of the
  composite of the raised forms. For symmetric `T` this is the library's `metricInner h T`
  by `PseudoInnerProductSpace.metricInner_eq_trace_sharpL`.
* `CovariantDerivative.curvature`: `R(X, Y)σ = ∇_X ∇_Y σ - ∇_Y ∇_X σ - ∇_[X, Y] σ`, the negative
  of O'Neill's `R_{XY}` (3.35). `curvatureTensor` is the trilinear map through which it factors
  at a point, built by `TensorialAt.mkHom₃OfContMDiff` from its tensoriality on `C²` germs.
* `CovariantDerivative.ricci`, `scalarCurvature`, `einsteinTensor`: `Ric(u, v) = tr (w ↦ R(w, u)v)`
  (O'Neill 3.51), `scal = tr (♯ ∘ Ric)`, and `G = Ric - (scal / 2) g` (O'Neill 12.1).
* `CovariantDerivative.IsPseudoMetricCompatible`: `X ⟪σ, τ⟫ = ⟪∇_X σ, τ⟫ + ⟪σ, ∇_X τ⟫`, as the
  vanishing of the tensor `derivPseudoMetricTensor`. `IsPseudoLeviCivitaConnection`: metric
  compatible and torsion-free (Mathlib's `CovariantDerivative.torsion`).
* `CovariantDerivative.pseudoLeviCivitaConnection I M`: the connection given by the Koszul formula
  (`leviCivitaAuxInner`) and index raising on fields differentiable at the point, and `0` elsewhere.
* `PseudoRiemannian.SatisfiesEinstein I M Λ κ T`: `∀ x, G x + Λ g_x = κ T x` for that connection.
* `DifferentialForm.Valued I V 𝒱 k n`: the `C^n` sections of the bundle of continuous alternating
  `k`-linear maps from the tangent spaces to the fibres of a vector bundle `𝒱` (Bourbaki 8.3.1).
  `DifferentialForm I F k n` is its case at the trivial bundle with fibre `F`, with
  `DifferentialForm.extDeriv` (Mathlib's `extDerivWithin` in the chart at each point, along
  `range I`) and `DifferentialForm.pullback`.
* `Module.AbsDensity ℝ V W ι` specializes `Module.Density` to the absolute value character. A
  density vanishes on frames that are not bases, and applying a linear endomorphism `L` to a
  frame scales its value by `|det L|`. Its value on any one basis therefore determines it.
  `dvol` uses `Module.Density.ofBasis` with the square root of the absolute Gram
  determinant on the model basis. In `Solution.lean`, `Module.Density.ext_basis` and
  `Manifold.volumeDensity_apply` identify this density with `Manifold.volumeDensity` for every
  field of bilinear forms. No choice of volume element enters the hypotheses.
* `Manifold.densityIntegral I ρ` (Bourbaki 10.1–10.4) integrates a field of such densities: it is
  the Bochner integral of its direction `Module.Density.unit` against its measure
  `Manifold.densityMeasure I ρ`, the supremum of the chart measures `‖ρ‖ · Haar` over every chart
  and every basis of the model, and zero unless `Manifold.DensityIntegrable I ρ` holds:
  measurable in the charts, of finite measure. `Module.Density.ofTwisted`
  reads the odd part of a twisted top form against either orientation, giving the same density
  (10.3.3).
  `DifferentialForm.twistedExtDeriv` is the exterior derivative of a twisted form, a form-valued
  function odd in the orientation, read with the orientation carried by the sign of the chart
  transition (10.3.4).
* `VectorBundleOrientation` assigns each fibre an orientation locally constant when read
  in preferred trivializations (Bourbaki 10.2.3). Here the bundle is the tangent bundle.
* `Manifold.IsLocallyPolyhedralAt I n A x` (Bourbaki 11.3.1): a `C^n` map `M → E`, injective on a
  neighbourhood of `x` with invertible derivative at `x`, carries the germ of `A` at `x` onto the
  germ of a finite union of finite intersections of closed half-spaces of `E`.
  `Manifold.regularBoundary I n A` (11.3.2) is the set of points where such a straightening
  carries `A` onto a closed half-space with the image of the point on its boundary hyperplane.

Mathlib supplies `CovariantDerivative`, `CovariantDerivative.torsion`,
`ContMDiffCovariantDerivative`, `VectorField.mlieBracket`, `ContMDiffSection`, `extDerivWithin`,
`Measure.addHaar` and `Measure.hausdorffMeasure`.

## From null convergence to incompleteness

The sign convention is positive on timelike vectors. Null convergence requires
`Ric(k, k) ≥ 0` for every null `k`. A trapped surface is a spacelike immersion of a nonempty
compact manifold without boundary in codimension two. Its null expansion, computed with the
induced metric and the ambient Levi-Civita connection, is strictly negative in every future
null normal direction. The immersion need not be injective.

A noncompact Cauchy hypersurface forces the future horismos of the trapped surface to
be noncompact. If every normalized future null normal entered the chronological future,
the portions of the geodesics before entry would sweep out a compact set. Thus one normal
generates the boundary of the causal future for its entire forward lifetime. This uses
no curvature bound. Null convergence only on that boundary suffices for focusing.
The initial expansion is minus the dimension of the surface, fixing the affine scale.
The forward domain is exactly `[0,b)` for some `0 < b ≤ 1`. As time approaches `b`, the pair
of position and velocity leaves every compact subset of the tangent bundle. The geodesic
itself eventually leaves the causal past of every compact set. Indeed, a limiting position
would extend the geodesic in a convex neighbourhood, and global hyperbolicity excludes
arbitrarily late visits to the causal past of a compact set by a future inextendible causal curve.

A second formulation uses a continuous time function `T` whose nonempty levels are Cauchy.
Properness is tested for the map to `range T`. Thus reparametrizing an unbounded time coordinate
by a homeomorphism onto a bounded interval cannot by itself imply incompleteness.

## References

* B. O'Neill, *Semi-Riemannian Geometry With Applications to Relativity*, Academic Press (1983).
* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, §§8, 10–11.
* D. Hilbert, *Die Grundlagen der Physik (Erste Mitteilung)* (1915).
* R. M. Wald, *General Relativity*, University of Chicago Press (1984).
-/

-- From `Analysis/InnerProductSpace/Pseudo.lean`.

@[expose] public section
open ComplexConjugate Module

/-- A *pseudo-inner product space* is a vector space with a topology and a nondegenerate
Hermitian form whose curried map into the continuous dual is continuous. The class imposes
no positivity condition or continuity assumptions on the vector space operations. -/
class PseudoInnerProductSpace (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] where
  /-- The form as a continuous sesquilinear map, conjugate-linear in its first argument. -/
  pseudoInnerSL : E →L⋆[𝕜] E →L[𝕜] 𝕜
  /-- The form is conjugate-symmetric. -/
  protected pseudoInner_conj_symm (v w : E) : conj (pseudoInnerSL w v) = pseudoInnerSL v w
  /-- The form is nondegenerate: only `0` is orthogonal to every vector. -/
  protected pseudoInner_nondegenerate (v : E) : (∀ w, pseudoInnerSL v w = 0) → v = 0

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

variable (𝕜) in
/-- The pseudo-inner product of `v` and `w`, conjugate-linear in `v` and linear in `w`. -/
def pseudoInner [PseudoInnerProductSpace 𝕜 E] (v w : E) : 𝕜 :=
  PseudoInnerProductSpace.pseudoInnerSL v w

section Basic
variable [PseudoInnerProductSpace 𝕜 E]

@[simp]
lemma PseudoInnerProductSpace.pseudoInnerSL_apply (v w : E) :
    pseudoInnerSL v w = pseudoInner 𝕜 v w :=
  rfl

@[simp]
lemma pseudoInner_conj_symm (v w : E) : conj (pseudoInner 𝕜 w v) = pseudoInner 𝕜 v w :=
  PseudoInnerProductSpace.pseudoInner_conj_symm v w

lemma real_pseudoInner_comm {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [PseudoInnerProductSpace ℝ F] (v w : F) : pseudoInner ℝ w v = pseudoInner ℝ v w :=
  pseudoInner_conj_symm v w

lemma pseudoInner_add_left (u v w : E) :
    pseudoInner 𝕜 (u + v) w = pseudoInner 𝕜 u w + pseudoInner 𝕜 v w := by
  simp [pseudoInner, -PseudoInnerProductSpace.pseudoInnerSL_apply]

lemma pseudoInner_add_right (u v w : E) :
    pseudoInner 𝕜 u (v + w) = pseudoInner 𝕜 u v + pseudoInner 𝕜 u w := by
  simp [pseudoInner, -PseudoInnerProductSpace.pseudoInnerSL_apply]

@[simp]
lemma pseudoInner_neg_right (v w : E) : pseudoInner 𝕜 v (-w) = -pseudoInner 𝕜 v w := by
  simp [pseudoInner, -PseudoInnerProductSpace.pseudoInnerSL_apply]

lemma pseudoInner_smul_left (r : 𝕜) (v w : E) :
    pseudoInner 𝕜 (r • v) w = conj r * pseudoInner 𝕜 v w := by
  simp [pseudoInner, -PseudoInnerProductSpace.pseudoInnerSL_apply]

lemma pseudoInner_smul_right (r : 𝕜) (v w : E) :
    pseudoInner 𝕜 v (r • w) = r * pseudoInner 𝕜 v w := by
  simp [pseudoInner, -PseudoInnerProductSpace.pseudoInnerSL_apply]

lemma ext_pseudoInner_right {u v : E} (h : ∀ w, pseudoInner 𝕜 u w = pseudoInner 𝕜 v w) :
    u = v :=
  sub_eq_zero.mp <| PseudoInnerProductSpace.pseudoInner_nondegenerate (𝕜 := 𝕜) _ fun w ↦ by
    simp [h w]

lemma PseudoInnerProductSpace.injective_pseudoInnerSL :
    Function.Injective (pseudoInnerSL : E →L⋆[𝕜] StrongDual 𝕜 E) :=
  fun _ _ h ↦ ext_pseudoInner_right fun w ↦ congr($h w)

end Basic

namespace PseudoInnerProductSpace

section Musical
variable [T2Space E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [FiniteDimensional 𝕜 E]
  [PseudoInnerProductSpace 𝕜 E]

/-- In finite dimension every continuous linear functional is `pseudoInner 𝕜 v ·` for some `v`. -/
lemma surjective_pseudoInnerSL :
    Function.Surjective (pseudoInnerSL : E →L⋆[𝕜] StrongDual 𝕜 E) := by
  let φ : E →ₗ⋆[𝕜] StrongDual 𝕜 E := (pseudoInnerSL : E →L⋆[𝕜] StrongDual 𝕜 E).toLinearMap
  let e := LinearEquiv.ofInjective φ injective_pseudoInnerSL
  have hrank := lift_rank_eq_of_equiv_equiv (starRingEnd 𝕜) e.toAddEquiv
    (starRingAut (R := 𝕜)).bijective fun r v ↦ map_smulₛₗ e r v
  rw [← finrank_eq_rank, ← finrank_eq_rank, Cardinal.lift_natCast, Cardinal.lift_natCast,
    Nat.cast_inj] at hrank
  have hdual : finrank 𝕜 (StrongDual 𝕜 E) = finrank 𝕜 E :=
    (LinearMap.toContinuousLinearMap (𝕜 := 𝕜) (E := E) (F' := 𝕜)).finrank_eq.symm.trans
      Subspace.dual_finrank_eq
  refine LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq ?_)
  rw [hdual, hrank]

variable (𝕜 E) in
/-- The musical isomorphism `♭ : v ↦ pseudoInner 𝕜 v ·` from `E` onto its dual. It is
conjugate-linear, and its inverse `♯` raises indices. -/
noncomputable def flatEquiv : E ≃L⋆[𝕜] StrongDual 𝕜 E :=
  let e : E ≃ₗ⋆[𝕜] StrongDual 𝕜 E :=
    .ofBijective (pseudoInnerSL : E →L⋆[𝕜] StrongDual 𝕜 E).toLinearMap
      ⟨injective_pseudoInnerSL, surjective_pseudoInnerSL⟩
  haveI := isModuleTopologyOfFiniteDimensional (𝕜 := 𝕜) (E := StrongDual 𝕜 E)
  { e with
    continuous_toFun := pseudoInnerSL.continuous
    continuous_invFun :=
      IsModuleTopology.continuous_of_linearMapₛₗ (RCLike.continuous_conj (K := 𝕜))
        e.symm.toLinearMap }

@[simp]
lemma flatEquiv_apply (v w : E) : flatEquiv 𝕜 E v w = pseudoInner 𝕜 v w :=
  rfl

@[simp]
lemma pseudoInner_flatEquiv_symm_left (η : StrongDual 𝕜 E) (v : E) :
    pseudoInner 𝕜 ((flatEquiv 𝕜 E).symm η) v = η v := by
  rw [← flatEquiv_apply, ContinuousLinearEquiv.apply_symm_apply]

end Musical
end PseudoInnerProductSpace
end

-- From `Analysis/InnerProductSpace/Pseudo/Signature.lean`.

@[expose] public section
open Filter Metric Module QuadraticMap
open scoped Topology

namespace PseudoInnerProductSpace
variable (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [PseudoInnerProductSpace ℝ E]

/-- The quadratic form `v ↦ pseudoInner ℝ v v`. -/
noncomputable def toQuadraticForm : QuadraticForm ℝ E :=
  (pseudoInnerSL : E →L[ℝ] E →L[ℝ] ℝ).toBilinForm.toQuadraticMap

/-- The *index*: the largest dimension of a subspace on which the form is negative definite. It is
`0` when `E` is infinite-dimensional. -/
noncomputable def index : ℕ := sigNeg (toQuadraticForm E)

variable {E}
variable [FiniteDimensional ℝ E] {V W : Submodule ℝ E}
end PseudoInnerProductSpace

end

-- From `Analysis/InnerProductSpace/Pseudo/Lemmas.lean`.

@[expose] public section
open Module QuadraticMap
namespace PseudoInnerProductSpace
section Generic
variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [PseudoInnerProductSpace 𝕜 E]

/-- A vector pairing to zero with every vector is zero. -/
lemma eq_zero_of_pseudoInner_eq_zero {v : E} (h : ∀ w, pseudoInner 𝕜 v w = 0) : v = 0 :=
  PseudoInnerProductSpace.pseudoInner_nondegenerate v h

attribute [simp] pseudoInner_add_left pseudoInner_add_right pseudoInner_smul_left
  pseudoInner_smul_right

end Generic
end PseudoInnerProductSpace
end

-- From `Analysis/InnerProductSpace/Pseudo/Musical.lean`.

@[expose] public section
open Module QuadraticMap
namespace PseudoInnerProductSpace
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [T2Space E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [FiniteDimensional ℝ E]
  [PseudoInnerProductSpace ℝ E]

section Musical

/-- Short-circuit instance: addition on `ℝ` is continuous. -/
theorem continuousAdd_real : ContinuousAdd ℝ :=
  inferInstance

/-- Short-circuit instance: multiplication by a constant on `ℝ` is continuous. -/
theorem continuousConstSMul_real : ContinuousConstSMul ℝ ℝ :=
  inferInstance

/-- Short-circuit instance: the actions of `ℝ` on itself commute. -/
theorem smulCommClass_real : SMulCommClass ℝ ℝ ℝ :=
  inferInstance

attribute [local instance high] continuousAdd_real instIsTopologicalAddGroupReal
  continuousConstSMul_real smulCommClass_real

variable (E) in
/-- The musical isomorphism `♯ : E⋆ ≃L[ℝ] E`, inverse to `flatEquiv ℝ E`. -/
noncomputable def sharpEquiv : (E →L[ℝ] ℝ) ≃L[ℝ] E :=
  let flat : E ≃L⋆[ℝ] (E →L[ℝ] ℝ) := flatEquiv ℝ E
  flat.symm

variable (E) in
/-- Index raising `♯ : E⋆ →L[ℝ] E`, as a continuous linear map. -/
noncomputable def sharpL : (E →L[ℝ] ℝ) →L[ℝ] E :=
  (sharpEquiv E).toContinuousLinearMap

end Musical

/-- Pairing with a raised covector is evaluation. -/
@[simp]
lemma pseudoInner_sharpL_left (v : E) (η : E →L[ℝ] ℝ) : pseudoInner ℝ (sharpL E η) v = η v :=
  pseudoInner_flatEquiv_symm_left η v

/-- Pairing with a raised covector is evaluation. -/
@[simp]
lemma pseudoInner_sharpL_right (v : E) (η : E →L[ℝ] ℝ) : pseudoInner ℝ v (sharpL E η) = η v := by
  rw [real_pseudoInner_comm, pseudoInner_sharpL_left]

end PseudoInnerProductSpace
end

-- From `Geometry/Manifold/BumpFunction.lean`.

public section
open Set Function
open scoped Topology
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {n : ℕ∞ω} [IsManifold I n M] {x : M}

/-- Coordinate bump functions inherit every nonanalytic degree of manifold regularity. -/
theorem SmoothBumpFunction.contMDiff_of_le (f : SmoothBumpFunction I x) (hn : n ≤ ∞) :
    ContMDiff I 𝓘(ℝ, ℝ) n f := by
  refine contMDiff_of_tsupport fun y hy ↦ ?_
  have hys := f.tsupport_subset_chartAt_source hy
  refine ContMDiffAt.congr_of_eventuallyEq ?_
    (f.eqOn_source.eventuallyEq_of_mem ((chartAt H x).open_source.mem_nhds hys))
  exact (f.contDiffAt.of_le hn).contMDiffAt.comp _ (contMDiffAt_extChartAt' hys)

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] {x₀ : M}
end

-- From `Geometry/Manifold/ContMDiffMFDeriv.lean`.

public section
open Set Function Filter ChartedSpace IsManifold Bundle
open scoped Topology Manifold Bundle
section DirectionalDerivative
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {f : M → F} {X : Π x : M, TangentSpace I x} {x : M}

/-- A directional derivative of a `C²` function is differentiable along a differentiable field. -/
theorem ContMDiffAt.mdifferentiableAt_mvfderiv (hf : CMDiffAt 2 f x)
    (hX : MDiffAt (T% X) x) : MDiffAt (fun y ↦ d% f y (X y)) x := by
  -- Named, so that the proof does not depend on the order of Mathlib's `IsManifold` instances.
  have : IsManifold 𝓘(𝕜, F) 1 F := instIsManifoldModelSpace
  have hf' : CMDiffAt 2 f (X x : TangentBundle I M).proj := hf
  have hT := (hf'.contMDiffAt_tangentMap (m := 1) (by norm_num)).mdifferentiableAt
    one_ne_zero
  obtain ⟨_, h⟩ := (mdifferentiableAt_totalSpace _ _).mp (hT.comp x hX)
  convert h using 1
  simp
  rfl

end DirectionalDerivative
end

-- From `LinearAlgebra/Density/Defs.lean`.

@[expose] public section
noncomputable section
open Module
section FrameSign
variable {K E ι : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup E]
  [Module K E]

/-- The sign of a frame against an orientation: `1`, `-1`, or `0` on a degenerate frame. -/
def Orientation.frameSign (o : Orientation K E ι) (v : ι → E) : K :=
  (SignType.sign (Module.Ray.someVector o v) : K)

end FrameSign
section Alternating
variable {R M N ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [Fintype ι]

/-- A top-degree alternating map with values in any module is the determinant against a basis
times its value on that basis. `AlternatingMap.eq_smul_basis_det` is the scalar case. -/
theorem AlternatingMap.eq_smulRight_basis_det [DecidableEq ι] (e : Basis ι R M)
    (f : M [⋀^ι]→ₗ[R] N) : f = e.det.smulRight (f e) :=
  Basis.ext_alternating e fun i hi ↦ by
    have hσ : (fun j ↦ e (i j)) =
        ⇑e ∘ ⇑(Equiv.ofBijective i (Finite.injective_iff_bijective.1 hi)) := rfl
    rw [hσ, AlternatingMap.map_perm, AlternatingMap.smulRight_apply, AlternatingMap.map_perm,
      e.det_self, Units.smul_def, Units.smul_def, smul_one_smul]

/-- A top-degree alternating map with values in any module scales by `det L` under a linear
endomorphism `L`; the basis only witnesses that the degree is the rank. -/
theorem AlternatingMap.apply_comp_eq_det_smul (e : Basis ι R M) (f : M [⋀^ι]→ₗ[R] N)
    (L : M →ₗ[R] M) (v : ι → M) : f (⇑L ∘ v) = LinearMap.det L • f v := by
  classical
  rw [f.eq_smulRight_basis_det e, AlternatingMap.smulRight_apply, AlternatingMap.smulRight_apply,
    e.det_comp, mul_smul]

end Alternating
section MulChar

/-- A homomorphism of monoids with zero out of a commutative group with zero is a multiplicative
character: its only non-unit is `0`, which it sends to `0`. -/
def MonoidWithZeroHom.toMulChar {G₀ R : Type*} [CommGroupWithZero G₀] [CommMonoidWithZero R]
    (f : G₀ →*₀ R) : MulChar G₀ R where
  toMonoidHom := f
  map_nonunit' a ha := by
    rw [not_not.1 (mt isUnit_iff_ne_zero.2 ha)]
    exact f.map_zero

variable (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The absolute value of an ordered field, as a multiplicative character. -/
def MulChar.abs : MulChar K K :=
  (absHom : K →*₀ K).toMulChar

variable {K}

@[simp]
theorem MulChar.abs_apply (x : K) : MulChar.abs K x = |x| :=
  rfl

end MulChar
section Density

/-- A `W`-valued *`χ`-density* on the `K`-module `V`, read on frames `ι → V`: a function of
frames that scales by `χ (det L)` under every linear endomorphism `L` of `V`, and that vanishes on
the frames that are not bases. For `χ = |·|` these are the densities of Bourbaki (*Variétés*
10.1.5, 10.3.3) and Lang (XI §4). -/
structure Module.Density {K R : Type*} [CommRing K] [CommMonoidWithZero R] (χ : MulChar K R)
    (V W ι : Type*) [AddCommGroup V] [Module K V] [Zero W] [SMul R W] where
  /-- The value on a frame. -/
  toFun : (ι → V) → W
  /-- The value scales by `χ (det L)` under a linear endomorphism `L`. -/
  map_comp' : ∀ (L : V →ₗ[K] V) (b : ι → V), toFun (⇑L ∘ b) = χ (LinearMap.det L) • toFun b
  /-- The value vanishes off the bases. -/
  map_eq_zero_of_not_basis' : ∀ b : ι → V,
    ¬(LinearIndependent K b ∧ Submodule.span K (Set.range b) = ⊤) → toFun b = 0

namespace Module.Density
variable {K : Type*} [CommRing K] {V ι : Type*} [AddCommGroup V] [Module K V]
section Basic
variable {R : Type*} [CommMonoidWithZero R] {χ : MulChar K R} {W : Type*} [Zero W] [SMul R W]

instance instFunLike : FunLike (Module.Density χ V W ι) (ι → V) W where
  coe := toFun
  coe_injective ρ σ h := by
    cases ρ
    cases σ
    congr

/-- A density scales by `χ (det L)` under a linear endomorphism `L`. -/
theorem map_comp (ρ : Module.Density χ V W ι) (L : V →ₗ[K] V) (b : ι → V) :
    ρ (⇑L ∘ b) = χ (LinearMap.det L) • ρ b :=
  ρ.map_comp' L b

/-- A density vanishes on the frames that are not bases. -/
theorem map_eq_zero_of_not_basis (ρ : Module.Density χ V W ι) {b : ι → V}
    (hb : ¬(LinearIndependent K b ∧ Submodule.span K (Set.range b) = ⊤)) : ρ b = 0 :=
  ρ.map_eq_zero_of_not_basis' b hb

end Basic
section Group
variable {R : Type*} [CommSemiring R] {χ : MulChar K R} {W : Type*} [AddCommGroup W]
  [Module R W]

instance instZero : Zero (Module.Density χ V W ι) :=
  ⟨⟨fun _ ↦ 0, fun _ _ ↦ (smul_zero _).symm, fun _ _ ↦ rfl⟩⟩

instance instSub : Sub (Module.Density χ V W ι) :=
  ⟨fun ρ σ ↦ ⟨fun b ↦ ρ b - σ b, fun L b ↦ by rw [ρ.map_comp, σ.map_comp, smul_sub],
    fun b hb ↦ by rw [ρ.map_eq_zero_of_not_basis hb, σ.map_eq_zero_of_not_basis hb, sub_zero]⟩⟩

instance instSMul {S : Type*} [SMulZeroClass S W] [SMulCommClass S R W] :
    SMul S (Module.Density χ V W ι) :=
  ⟨fun c ρ ↦ ⟨fun b ↦ c • ρ b, fun L b ↦ by rw [ρ.map_comp, smul_comm],
    fun b hb ↦ by rw [ρ.map_eq_zero_of_not_basis hb, smul_zero]⟩⟩

variable [Fintype ι] [DecidableEq ι]

/-- The density `b ↦ χ (e.det b) • w`, the unique one with value `w` on the basis `e`. -/
def ofBasis (e : Basis ι K V) (w : W) : Module.Density χ V W ι :=
  ⟨fun b ↦ χ (e.det b) • w, fun L b ↦ by rw [e.det_comp, map_mul, mul_smul],
    fun _ hb ↦ by rw [χ.map_nonunit (mt e.is_basis_iff_det.2 hb), zero_smul]⟩

end Group
end Module.Density

/-- The densities of an ordered field `K`, `χ = |·|` (Bourbaki, *Variétés* 10.1.5, 10.3.3; Lang,
XI §4): for `K = ℝ`, the objects a manifold integrates. -/
abbrev Module.AbsDensity (K V W ι : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommGroup V] [Module K V] [Zero W] [SMul K W] :=
  Module.Density (MulChar.abs K) V W ι

namespace Module.Density
section Ordered
variable {K V W ι : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V] [AddCommGroup W] [Module K W] [Fintype ι]

/-- The sign of a frame scales by the sign of `det L`, in the degree of the rank. -/
theorem _root_.Orientation.frameSign_comp_eq [DecidableEq ι] (e : Basis ι K V)
    (o : Orientation K V ι) (L : V →ₗ[K] V) (b : ι → V) :
    o.frameSign (⇑L ∘ b) = (SignType.sign (LinearMap.det L) : K) * o.frameSign b := by
  rw [Orientation.frameSign, Orientation.frameSign,
    (Module.Ray.someVector o).apply_comp_eq_det_smul e L b, smul_eq_mul, sign_mul,
    SignType.coe_mul]

open Classical in
/-- The density of a top-degree alternating map against an orientation (Bourbaki, *Variétés*
10.3.3, `ξ ⊗ ω`): `b ↦ o.frameSign b • φ b` when the degree is the rank, `0` otherwise. -/
def ofOrientation (o : Orientation K V ι) (φ : V [⋀^ι]→ₗ[K] W) : Module.AbsDensity K V W ι :=
  if h : Nonempty (Basis ι K V) then
    ⟨fun b ↦ o.frameSign b • φ b, fun L b ↦ by
      rw [o.frameSign_comp_eq h.some, φ.apply_comp_eq_det_smul h.some, MulChar.abs_apply,
        smul_smul, smul_smul, mul_right_comm, sign_mul_self],
      fun b hb ↦ by
      rw [φ.eq_smulRight_basis_det h.some, AlternatingMap.smulRight_apply,
        not_not.1 (mt isUnit_iff_ne_zero.2 (mt h.some.is_basis_iff_det.2 hb)), zero_smul,
        smul_zero]⟩
  else 0

end Ordered
section Real
variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι]
variable {W : Type*} [SeminormedAddCommGroup W] [NormedSpace ℝ W]

open Classical in
/-- The *direction* of a density: `ρ b / ‖ρ b‖` on a frame where `ρ` does not vanish, `0` if
`ρ = 0`. For a normed `W` (`NormedAddCommGroup`) it does not depend on the frame
(`Module.Density.unit_eq`), and `ρ b = ρ.normDensity b • ρ.unit` (Bourbaki's polar decomposition of
the vector measure, *Variétés* 10.4.3). -/
def unit (ρ : Module.AbsDensity ℝ V W ι) : W :=
  if h : ∃ b, ρ b ≠ 0 then ‖ρ h.choose‖⁻¹ • ρ h.choose else 0

end Real
end Module.Density
end Density
end
end

-- From `Geometry/Manifold/DifferentialForm/Defs.lean`.

@[expose] public section
noncomputable section
section Forms
open Bundle
open scoped Manifold ContDiff
open ContinuousAlternatingMap
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- A `C^n` differential `k`-form on `M` with values in a vector bundle `𝒱` with model fibre `V`
(Bourbaki, *Variétés* 8.3.1) is a `C^n` section of the bundle of continuous alternating maps
`TangentSpace I x [⋀^Fin k]→L[𝕜] 𝒱 x`. -/
abbrev DifferentialForm.Valued {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (V : Type*) [NormedAddCommGroup V] [NormedSpace 𝕜 V] (𝒱 : M → Type*)
    [TopologicalSpace (TotalSpace V 𝒱)] [∀ x, AddCommGroup (𝒱 x)] [∀ x, Module 𝕜 (𝒱 x)]
    [∀ x, TopologicalSpace (𝒱 x)] [∀ x, IsTopologicalAddGroup (𝒱 x)]
    [∀ x, ContinuousSMul 𝕜 (𝒱 x)] [FiberBundle V 𝒱] [VectorBundle 𝕜 V 𝒱] (k : ℕ) (n : ℕ∞ω) :
    Type _ :=
  ContMDiffSection I (E [⋀^Fin k]→L[𝕜] V) n (fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[𝕜] 𝒱 x)

/-- A `C^n` differential `k`-form on `M` with values in `F` is a `C^n` section of the bundle of
continuous alternating maps `TangentSpace I x [⋀^Fin k]→L[𝕜] F`: a form with values in the
trivial bundle with fibre `F` (Bourbaki, *Variétés* 8.3.1). -/
abbrev DifferentialForm {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F] (k : ℕ) (n : ℕ∞ω) :
    Type _ :=
  DifferentialForm.Valued I F (Trivial M F) k n

/-- Chart readout of a `k`-form field at base point `x₀`: the fibre at `x` written in the preferred
trivializations of `TM` and of the trivial value bundle at `x₀`. -/
def DifferentialForm.coord {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {k : ℕ}
    (σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[𝕜] Trivial M F x) (x₀ x : M) :
    E [⋀^Fin k]→L[𝕜] F :=
  inCoordinates E F x₀ x x₀ x (σ x)

/-- Preferred-chart representative of a form field, as a map on the model space. This is the
argument of Mathlib's `extDerivWithin` along `Set.range I`. -/
def DifferentialForm.chartRepr {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {k : ℕ}
    (σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[𝕜] Trivial M F x) (x₀ : M) :
    E → E [⋀^Fin k]→L[𝕜] F :=
  writtenInExtChartAt I 𝓘(𝕜, E [⋀^Fin k]→L[𝕜] F) x₀ (DifferentialForm.coord I σ x₀)

/-- Chartwise exterior derivative: Mathlib's `extDerivWithin` of the preferred-chart representative
along `Set.range I`. Like `mfderiv` and `tangentCoordChange`, it differentiates within the model
range, not on `Set.univ`. -/
def DifferentialForm.extDerivChart {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {k : ℕ}
    (σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[𝕜] Trivial M F x) (x₀ : M) :
    E → E [⋀^Fin (k + 1)]→L[𝕜] F :=
  extDerivWithin (DifferentialForm.chartRepr I σ x₀) (Set.range I)

/-- The *exterior derivative* of a `k`-form field: `DifferentialForm.extDerivChart`, Mathlib's
`extDerivWithin (range I)` of the preferred-chart representative, read back to the fibre by the
preferred trivialization of the alternating bundle. -/
def DifferentialForm.extDeriv {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {k : ℕ}
    (σ : Π x : M, TangentSpace I x [⋀^Fin k]→L[𝕜] Trivial M F x) (x : M) :
    TangentSpace I x [⋀^Fin (k + 1)]→L[𝕜] (Trivial M F x) :=
  (trivializationAt (E [⋀^Fin (k + 1)]→L[𝕜] F)
      (fun y : M ↦ TangentSpace I y [⋀^Fin (k + 1)]→L[𝕜] (Trivial M F y)) x).symm x
    (DifferentialForm.extDerivChart (I := I) σ x (extChartAt I x x))

/-- Pullback of a `k`-form field along `f`: `σ (f x)` precomposed with `mfderiv I I' f x`. -/
def DifferentialForm.pullback {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners 𝕜 E' H')
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {k : ℕ} (f : M → M')
    (σ : Π y : M', TangentSpace I' y [⋀^Fin k]→L[𝕜] Trivial M' F y) (x : M) :
    TangentSpace I x [⋀^Fin k]→L[𝕜] Trivial M F x :=
  (σ (f x)).compContinuousLinearMap (mfderiv I I' f x)

end Forms
section DensityMeasures

open Bundle Set MeasureTheory Module Function
open scoped Manifold ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {ι : Type*}

omit [MeasurableSpace E] [BorelSpace E] in
/-- A density read in the chart at `x₀` on the chart frame of a family `b` of vectors of the
model: at `y`, its value on the image of `b` in the tangent space at the point that `y` names. A
coordinate reading, used in proofs. -/
def Manifold.chartValue {W : Type*} [Zero W] [SMul ℝ W] [IsManifold I 1 M]
    (ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W ι) (x₀ : M) (b : ι → E) (y : E) : W :=
  ρ ((extChartAt I x₀).symm y) (⇑(tangentCoordChange I x₀ ((extChartAt I x₀).symm y)
    ((extChartAt I x₀).symm y)) ∘ b)

/-- The measure of a density on the domain of the chart at `x₀`: the image of `‖ρ (b)‖ₑ` times
the Haar measure of the basis `b` on the target of the chart. It does not depend on `b`
(`Manifold.chartMeasure_eq`). -/
def Manifold.chartMeasure [Fintype ι] {W : Type*} [NormedAddCommGroup W] [Module ℝ W]
    [IsManifold I 1 M] [MeasurableSpace M]
    (ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W ι) (x₀ : M) (b : Basis ι ℝ E) :
    Measure M :=
  ((b.addHaar.restrict (extChartAt I x₀).target).withDensity
    fun y ↦ ‖Manifold.chartValue I ρ x₀ b y‖ₑ).map (extChartAt I x₀).symm

/-- **The measure of a density** (Bourbaki, *Variétés* 10.1.6): the supremum of its chart
measures, over every chart of the atlas and every basis of the model. For a real density `ρ ≥ 0`
it is Bourbaki's measure of `ρ`; in general that of `‖ρ‖`. -/
def Manifold.densityMeasure [Fintype ι] {W : Type*} [NormedAddCommGroup W] [Module ℝ W]
    [IsManifold I 1 M] [MeasurableSpace M]
    (ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W ι) : Measure M :=
  ⨆ (x₀ : M) (b : Basis ι ℝ E), Manifold.chartMeasure I ρ x₀ b

/-- A density is *measurable in the charts* when every chart reading is almost everywhere strongly
measurable on the target of its chart. As for `MeasureTheory.Integrable`, this belongs to
integrability: `MeasureTheory.Measure.withDensity` takes a lower integral, so two densities of
measure zero can have a sum of positive measure. -/
def Manifold.ChartMeasurable [Fintype ι] {W : Type*} [NormedAddCommGroup W] [Module ℝ W]
    [IsManifold I 1 M] (ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W ι) : Prop :=
  ∀ (x₀ : M) (b : Basis ι ℝ E), AEStronglyMeasurable (Manifold.chartValue I ρ x₀ b)
    (b.addHaar.restrict (extChartAt I x₀).target)

/-- A density is *integrable* if it is measurable in the charts and its measure, for the Borel
structure of `M`, is finite (Bourbaki, *Variétés* 10.1.6). Nothing is chosen; one basis and one
chart partition of the support decide it (`Manifold.densityIntegrable_iff_of_basis`). -/
def Manifold.DensityIntegrable [Fintype ι] {W : Type*} [NormedAddCommGroup W] [Module ℝ W]
    [IsManifold I 1 M] (ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W ι) : Prop :=
  letI : MeasurableSpace M := borel M
  Manifold.ChartMeasurable I ρ ∧ IsFiniteMeasure (Manifold.densityMeasure I ρ)

open Classical in
/-- The *integral* of a density (Bourbaki, *Variétés* 10.4.3): its direction `Module.Density.unit`
integrated against its measure, for the Borel structure of `M`, when it is integrable, and `0`
otherwise. Every chart partition of the support and every basis of the model compute it
(`Manifold.densityIntegral_eq_tsum_of_basis`). A top form enters against an orientation, as
`DifferentialForm.orientedDensity`. -/
def Manifold.densityIntegral [Fintype ι] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [IsManifold I 1 M] (ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W ι) : W :=
  letI : MeasurableSpace M := borel M
  if Manifold.DensityIntegrable I ρ then ∫ x, (ρ x).unit ∂Manifold.densityMeasure I ρ else 0

end DensityMeasures

section Densities
open Bundle Set MeasureTheory Module Function
open scoped Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ}

/-- A countable set `s` of chart centres with pairwise disjoint pieces `P x` inside the chart at
each `x ∈ s`, measurable in the model, covering `A` up to a set that is Haar-null in every chart
(no measure on `M` is asked). The centres form a set, not a sequence `ℕ → M`, so an empty
manifold carries the empty partition. -/
def Manifold.IsChartPartition (s : Set M) (P : M → Set M) (A : Set M) : Prop :=
  s.Countable ∧
    (∀ x ∈ s, MeasurableSet ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' P x)) ∧
    (∀ x ∈ s, P x ⊆ (extChartAt I x).source) ∧ s.PairwiseDisjoint P ∧
    ∀ x₀, Measure.addHaar ((extChartAt I x₀).target ∩
      (extChartAt I x₀).symm ⁻¹' (A \ ⋃ x ∈ s, P x)) = 0

/-- A density read in the chart at `x₀`: at `y`, its value on the chart frame of the basis
`Module.finBasisOfFinrankEq` of the model, `Manifold.chartValue` on that basis. A coordinate
reading, used in proofs. -/
def Manifold.chartDensity {W : Type*} [Zero W] [SMul ℝ W] [IsManifold I 1 M]
    [Fact (finrank ℝ E = n)] (ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n))
    (x₀ : M) (y : E) : W :=
  Manifold.chartValue I ρ x₀ (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)) y

omit [MeasurableSpace E] [BorelSpace E] in
/-- The *exterior derivative of a twisted form*, a function odd in the orientation of the model
(Bourbaki, *Variétés* 10.3.4): at `x`, carry `o` to nearby points by the sign of the preferred
chart transition and differentiate the ordinary form so obtained. -/
def DifferentialForm.twistedExtDeriv [IsManifold I 1 M] {k : ℕ}
    (η : Π x : M, Orientation ℝ E (Fin n) → TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x)
    (x : M) (o : Orientation ℝ E (Fin n)) :
    TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] Trivial M W x :=
  DifferentialForm.extDeriv I
    (fun y ↦ η y (if 0 < (tangentCoordChange I x y y).det then o else -o)) x

end Densities

section Polyhedral
open Set Filter Function
open scoped Manifold Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- `A` is *locally polyhedral* at `x` (Bourbaki, *Variétés* 11.3.1, read through local
straightenings): a map `φ : M → E`, `C^n` on a neighbourhood `U` of `x`, injective there, with
invertible derivative at `x`, carries the germ of `A` at `x` onto the germ at `φ x` of a finite
union of finite intersections of closed half-spaces. A chart of the maximal atlas is one such `φ`
(`Manifold.IsLocallyPolyhedralAt.of_mem_maximalAtlas`); `φ` need not land in `range I`, so a
curved model range straightens, and the germ is read in `E`, so the model range contributes its
own faces. -/
def Manifold.IsLocallyPolyhedralAt (n : WithTop ℕ∞) (A : Set M) (x : M) : Prop :=
  ∃ U ∈ 𝓝 x, ∃ φ : M → E, ContMDiffOn I 𝓘(ℝ, E) n φ U ∧ InjOn φ U ∧
    (mfderiv I 𝓘(ℝ, E) φ x).IsInvertible ∧ ∃ (a b : ℕ) (ℓ : Fin a → Fin b → E →L[ℝ] ℝ)
      (c : Fin a → Fin b → ℝ), map φ (𝓝[A] x) = 𝓝[⋃ i, ⋂ j, {y | ℓ i j y ≤ c i j}] (φ x)

/-- The *regular boundary* `∂A` (Bourbaki, *Variétés* 11.3.2, with the pièce of 11.1.2 read in
`E`): the points at which some local straightening of class `n` carries the germ of `A` onto the
germ of a closed half-space whose bounding hyperplane passes through the image of the point. At a
point of the boundary of `M` this asks `A` to fill a half-space germ in `E`: the corner of a
quadrant, and a point near which `A` has empty interior, are not regular. -/
def Manifold.regularBoundary (n : WithTop ℕ∞) (A : Set M) : Set M :=
  {x | ∃ U ∈ 𝓝 x, ∃ φ : M → E, ContMDiffOn I 𝓘(ℝ, E) n φ U ∧ InjOn φ U ∧
    (mfderiv I 𝓘(ℝ, E) φ x).IsInvertible ∧ ∃ ℓ : E →L[ℝ] ℝ, ℓ ≠ 0 ∧
      map φ (𝓝[A] x) = 𝓝[{y | ℓ y ≤ ℓ (φ x)}] (φ x)}

end Polyhedral
end
end

-- From `Geometry/Manifold/VectorField/Pullback.lean`.

public section
open Bundle Set Filter
open scoped Manifold Topology
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- On the chart target, the chart representative of a vector field is its reading in the
preferred tangent trivialization: the inverse of the derivative of the inverse chart is the
trivialization. -/
theorem mpullbackWithin_extChartAt_symm_apply (X : Π y : M, TangentSpace I y) {x₀ y : M}
    (hy : y ∈ (chartAt H x₀).source) :
    VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm X (range I)
        (extChartAt I x₀ y) =
      (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt 𝕜 y (X y) := by
  have hyT : y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by
    simpa [TangentBundle.trivializationAt_baseSet] using hy
  have hy' : y ∈ (extChartAt I x₀).source := by
    simpa [extChartAt_source (I := I)] using hy
  have hinv : (mfderivWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm (range I)
      (extChartAt I x₀ y)).inverse =
      (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt 𝕜 y := by
    rw [← TangentBundle.symmL_trivializationAt hy]
    refine ContinuousLinearMap.inverse_eq ?_ ?_ <;> ext v
    · exact (trivializationAt E (TangentSpace I) x₀).symmL_continuousLinearMapAt hyT v
    · exact (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt_symmL hyT v
  change ((mfderivWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm (range I)
    (extChartAt I x₀ y) : E →L[𝕜] E).inverse)
    (X ((extChartAt I x₀).symm (extChartAt I x₀ y))) = _
  rw [(extChartAt I x₀).left_inv hy']
  exact DFunLike.congr_fun hinv (X y)

/-- The tangent trivialization readout of a vector field, as a map on the model space, is the
`writtenInExtChartAt` form used by `Bundle.contMDiffAt_section_iff`. -/
theorem mpullbackWithin_extChartAt_symm_eqOn (X : Π y : M, TangentSpace I y) (x₀ : M) :
    EqOn (VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm X (range I))
      (fun z ↦ (trivializationAt E (TangentSpace I) x₀
        ⟨(extChartAt I x₀).symm z, X ((extChartAt I x₀).symm z)⟩).2)
      (extChartAt I x₀).target := by
  intro z hz
  have hy : (extChartAt I x₀).symm z ∈ (chartAt H x₀).source := by
    simpa [extChartAt_source (I := I)] using (extChartAt I x₀).map_target hz
  have hyT : (extChartAt I x₀).symm z ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by
    simpa [TangentBundle.trivializationAt_baseSet] using hy
  conv_lhs => rw [show z = extChartAt I x₀ ((extChartAt I x₀).symm z) from
    ((extChartAt I x₀).right_inv hz).symm]
  rw [mpullbackWithin_extChartAt_symm_apply I X hy]
  exact Trivialization.continuousLinearMapAt_apply_of_mem (R := 𝕜) _ hyT _

/-- The chart representative of a vector field differentiable at `x` is differentiable within the
range of the model at the chart point of `x`, with no completeness of the model space. -/
theorem MDifferentiableAt.differentiableWithinAt_mpullbackWithin_vectorField
    {X : Π y : M, TangentSpace I y} {x : M} (hX : MDiffAt (T% X) x) :
    DifferentiableWithinAt 𝕜
      (VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm X (range I))
      (range I) (extChartAt I x x) := by
  have hsec := (mdifferentiableAt_section I X).mp hX
  have hw := hsec.mdifferentiableWithinAt (s := univ)
    |>.differentiableWithinAt_comp_extChartAt_symm
  simp only [preimage_univ, univ_inter] at hw
  refine hw.congr_of_eventuallyEq_of_mem ?_ (mem_range_self _)
  exact ((mpullbackWithin_extChartAt_symm_eqOn I X x).eventuallyEq_of_mem
    (extChartAt_target_mem_nhdsWithin x))

end

-- From `Geometry/Manifold/VectorField/LieBracket.lean`.

public section
open Set Function Filter
open scoped Topology Manifold ContDiff Bundle
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
namespace VectorField
section Chart
variable [IsManifold I 1 M] {f : M → F} {x : M}
  {U : Π y : M, TangentSpace I y}

/-- Differentiation along the inverse-chart pullback agrees with intrinsic differentiation. -/
theorem fderivWithin_apply_mpullbackWithin_extChartAt_symm
    {z : E} (hz : z ∈ (extChartAt I x).target)
    (hf : MDiffAt f ((extChartAt I x).symm z)) :
    fderivWithin 𝕜 (f ∘ (extChartAt I x).symm) (range I) z
        (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm U (range I) z) =
      d% f ((extChartAt I x).symm z) (U ((extChartAt I x).symm z)) := by
  refine (DFunLike.congr_fun (mfderivWithin_eq_fderivWithin (f := f ∘ (extChartAt I x).symm)
    (s := range I) (x := z)) _).symm.trans ?_
  rw [mfderiv_comp_mfderivWithin z hf (mdifferentiableWithinAt_extChartAt_symm hz)
      (I.uniqueMDiffOn z (extChartAt_target_subset_range x hz))]
  change (mfderiv% f ((extChartAt I x).symm z))
      ((mfderiv[range I] (extChartAt I x).symm z)
        ((mfderiv[range I] (extChartAt I x).symm z).inverse
          (U ((extChartAt I x).symm z)))) = _
  rw [(isInvertible_mfderivWithin_extChartAt_symm hz).self_apply_inverse]
  rfl

end Chart
section Real
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : M → F} {X Y : Π y : M, TangentSpace I y} {x : M}

/-- The Lie bracket acts on functions by the commutator of their directional derivatives.
Derivatives within the range of the model include boundary points. -/
theorem mvfderiv_mlieBracket
    (hf : CMDiffAt 2 f x) (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    d% f x (mlieBracket I X Y x) =
      d% (fun y ↦ d% f y (Y y)) x (X x) -
        d% (fun y ↦ d% f y (X y)) x (Y x) := by
  let e := extChartAt I x
  let f' := f ∘ e.symm
  let pull (U : Π y : M, TangentSpace I y) :=
    mpullbackWithin 𝓘(ℝ, E) I e.symm U (range I)
  have hf' : ContDiffWithinAt ℝ 2 f' (range I) (e x) := by
    simpa [f', e, extChartAt_self_eq, chartAt_self_eq] using (contMDiffAt_iff.mp hf).2
  have hpull (U : Π y : M, TangentSpace I y) (hU : MDiffAt (T% U) x) :
      DifferentiableWithinAt ℝ (pull U) (range I) (e x) := by
    exact hU.differentiableWithinAt_mpullbackWithin_vectorField I
  have hfev : ∀ᶠ y in 𝓝 x, MDiffAt f y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by norm_num : (1 : ℕ∞ω) ≠ ∞)).mp
      (hf.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2))).mono
      fun y hy ↦ hy.mdifferentiableAt one_ne_zero
  have hfev' : ∀ᶠ z in 𝓝 (e x), MDiffAt f (e.symm z) :=
    (continuousAt_extChartAt_symm x).eventually (by simpa [e] using hfev)
  have heq (U : Π y : M, TangentSpace I y) :
      ((fun y ↦ d% f y (U y)) ∘ e.symm) =ᶠ[𝓝[range I] (e x)]
        (fun z ↦ fderivWithin ℝ f' (range I) z (pull U z)) := by
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x,
      hfev'.filter_mono nhdsWithin_le_nhds] with z hz hfz
    exact (fderivWithin_apply_mpullbackWithin_extChartAt_symm hz hfz).symm
  have hterm (U : Π y : M, TangentSpace I y) (hU : MDiffAt (T% U) x)
      (v : TangentSpace I x) :
      d% (fun y ↦ d% f y (U y)) x v =
        fderivWithin ℝ (fun z ↦ fderivWithin ℝ f' (range I) z (pull U z))
          (range I) (e x) v := by
    rw [(hf.mdifferentiableAt_mvfderiv hU).mvfderiv]
    simpa [writtenInExtChartAt, extChartAt_self_eq, chartAt_self_eq, e] using!
      congrArg (fun A : E →L[ℝ] F ↦ A v)
        ((heq U).fderivWithin_eq_of_mem (show e x ∈ range I from mem_range_self _))
  have hpull_self (U : Π y : M, TangentSpace I y) : pull U (e x) = U x := by
    simp only [pull, e, mpullbackWithin_apply]
    rw [extChartAt_to_inv]
    exact mfderivWithin_extChartAt_symm_inverse_apply _
  rw [(hf.mdifferentiableAt two_ne_zero).mvfderiv,
    ← mlieBracketWithin_univ, mlieBracketWithin_apply, mfderiv_extChartAt_self]
  change fderivWithin ℝ (writtenInExtChartAt I 𝓘(ℝ, F) x f) (range I) (e x)
      ((ContinuousLinearMap.id ℝ E).inverse
        (lieBracketWithin ℝ (pull X) (pull Y) (e.symm ⁻¹' univ ∩ range I) (e x))) = _
  simp only [ContinuousLinearMap.inverse_id, ContinuousLinearMap.id_apply,
    preimage_univ, univ_inter, writtenInExtChartAt, extChartAt_self_eq,
    modelWithCornersSelf_coe, Function.id_comp]
  change fderivWithin ℝ f' (range I) (e x)
      (lieBracketWithin ℝ (pull X) (pull Y) (range I) (e x)) = _
  rw [fderivWithin_apply_lieBracket hf' (by simp) I.uniqueDiffOn
    (I.range_subset_closure_interior (mem_range_self _)) (mem_range_self _)
    (hpull X hX) (hpull Y hY), hpull_self X, hpull_self Y,
    hterm Y hY, hterm X hX]

end Real
end VectorField
end

-- From `Geometry/Manifold/VectorBundle/ContMDiffSection.lean`.

public section
open Bundle Filter Function Set
open scoped Topology Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {n : ℕ∞ω} [IsManifold I n M] {x : M} {s : Set M} {σ : Π x : M, V x}

/-- A `C^n` section on an open set, `n ≤ ∞`, has a global `C^n` representative of its germ at a
point of the set, zero outside the set. -/
theorem ContMDiffOn.exists_contMDiff_section_eq_nhds (hσ : CMDiff[s] n (T% σ))
    (hs : IsOpen s) (hx : x ∈ s) (hn : n ≤ ∞) :
    ∃ τ : Π x : M, V x, CMDiff n (T% τ) ∧ (∀ y ∉ s, τ y = 0) ∧
      ∀ᶠ y in 𝓝 x, τ y = σ y := by
  obtain ⟨f, _, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.mp
    (hs.mem_nhds hx)
  refine ⟨(f : M → ℝ) • σ,
    (f.contMDiff_of_le hn).contMDiffOn.smul_section_of_tsupport hs hf hσ, ?_, ?_⟩
  · intro y hy
    have hf0 : f y = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hy (hf h))
    simp [hf0]
  · filter_upwards [f.eventuallyEq_one] with y hy
    simp [hy]

end

-- From `Geometry/Manifold/VectorBundle/CovariantDerivative/Local.lean`.

public section
open Bundle Filter Set
open scoped Topology Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {n : ℕ∞ω} [IsManifold I (n + 1) M]
  {cov : (Π x : M, V x) → (Π x : M, TangentSpace I x →L[ℝ] V x)}
  {s t : Set M}

/-- A covariant derivative that is `C^n` on `s` is `C^n` on every open `t ⊆ s`. -/
theorem IsCovariantDerivativeOn.contMDiff_mono (hcov : IsCovariantDerivativeOn F cov s)
    (hreg : ContMDiffCovariantDerivativeOn F n cov s) (hts : t ⊆ s) (ht : IsOpen t)
    (hn : n + 1 ≤ ∞) : ContMDiffCovariantDerivativeOn F n cov t where
  contMDiff {σ} hσ := by
    intro x hx
    obtain ⟨τ, hτ, _, heq⟩ := hσ.exists_contMDiff_section_eq_nhds ht hx hn
    have hlocal := (hreg.contMDiff hτ.contMDiffOn x (hts hx)).contMDiffAt
      (mem_of_superset (ht.mem_nhds hx) hts)
    apply ContMDiffAt.contMDiffWithinAt
    apply hlocal.congr_of_eventuallyEq
    filter_upwards [ht.mem_nhds hx, eventually_eventually_nhds.mpr heq] with y hy hτeq
    congr 1
    exact (hcov.mono hts).congr_of_eventuallyEq
      ((hσ y hy).contMDiffAt (ht.mem_nhds hy) |>.mdifferentiableAt (by simp))
      ((hτ y).mdifferentiableAt (by simp)) (ht.mem_nhds hy) (hτeq.mono fun _ h ↦ h.symm)

/-- A covariant derivative `C^n` on a neighbourhood of `x`, with `n` finite, sends a section
`C^{n+1}` at `x` to a section `C^n` at `x`. -/
theorem IsCovariantDerivativeOn.contMDiffAt [ContMDiffVectorBundle (n + 1) F V I]
    (hcov : IsCovariantDerivativeOn F cov s)
    (hreg : ContMDiffCovariantDerivativeOn F n cov s) {x : M} (hs : s ∈ 𝓝 x)
    {σ : Π x : M, V x} (hσ : CMDiffAt (n + 1) (T% σ) x) (hn : n + 1 < ∞) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] F)) n (fun y ↦ (⟨y, cov σ y⟩ : TotalSpace (E →L[ℝ] F)
      (fun z ↦ TangentSpace I z →L[ℝ] V z))) x := by
  obtain ⟨u, hu, hσu⟩ := (contMDiffAt_iff_contMDiffOn_nhds hn.ne).mp hσ
  obtain ⟨t, htu, ht, hxt⟩ := mem_nhds_iff.mp (inter_mem hu hs)
  have hts : t ⊆ s := htu.trans inter_subset_right
  have hσt := hσu.mono (htu.trans inter_subset_left)
  exact ((hcov.contMDiff_mono hreg hts ht hn.le).contMDiff hσt x hxt).contMDiffAt
    (ht.mem_nhds hxt)

/-- A `C^n` covariant derivative, with `n` finite, sends a section `C^{n+1}` at `x` to a section
`C^n` at `x`. -/
theorem CovariantDerivative.contMDiffAt [ContMDiffVectorBundle (n + 1) F V I]
    (cov : CovariantDerivative I F V) [hreg : ContMDiffCovariantDerivative cov n]
    {x : M} {σ : Π x : M, V x} (hσ : CMDiffAt (n + 1) (T% σ) x) (hn : n + 1 < ∞) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] F)) n (fun y ↦ (⟨y, cov σ y⟩ : TotalSpace (E →L[ℝ] F)
      (fun z ↦ TangentSpace I z →L[ℝ] V z))) x :=
  cov.isCovariantDerivativeOnUniv.contMDiffAt hreg.contMDiff Filter.univ_mem hσ hn

end

-- From `Geometry/Manifold/VectorBundle/CovariantDerivative/Curvature/Basic.lean`.

public section
open Bundle Filter Set
open scoped Manifold ContDiff Topology
namespace CovariantDerivative
section Algebra
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
  [FiberBundle F V]
  (cov : CovariantDerivative I F V)
@[expose] public section

/-- The commutator of covariant derivatives, corrected by the Lie bracket:
`R(X, Y)σ = ∇_X ∇_Y σ - ∇_Y ∇_X σ - ∇_[X, Y] σ`, the negative of O'Neill's `R_{XY}`
(Lemma 3.35). -/
noncomputable def curvature (X Y : Π x : M, TangentSpace I x) (σ : Π x : M, V x) :
    Π x : M, V x :=
  fun x ↦ cov (fun y ↦ cov σ y (Y y)) x (X x) -
    cov (fun y ↦ cov σ y (X y)) x (Y x) - cov σ x (VectorField.mlieBracket I X Y x)

end

theorem curvature_apply (X Y : Π x : M, TangentSpace I x) (σ : Π x : M, V x) (x : M) :
    cov.curvature X Y σ x = cov (fun y ↦ cov σ y (Y y)) x (X x) -
      cov (fun y ↦ cov σ y (X y)) x (Y x) - cov σ x (VectorField.mlieBracket I X Y x) :=
  rfl

/-- Alternation is algebraic and requires no regularity of the inputs. -/
theorem curvature_swap (X Y : Π x : M, TangentSpace I x) (σ : Π x : M, V x) :
    cov.curvature X Y σ = -cov.curvature Y X σ := by
  funext x
  rw [Pi.neg_apply, curvature_apply, curvature_apply, VectorField.mlieBracket_swap_apply,
    map_neg]
  simp only [sub_eq_add_neg, neg_add_rev, neg_neg, add_assoc, add_comm, add_left_comm]

theorem curvature_swap_apply (X Y : Π x : M, TangentSpace I x) (σ : Π x : M, V x) (x : M) :
    cov.curvature X Y σ x = -cov.curvature Y X σ x := by
  rw [curvature_swap]
  rfl

end Algebra
section Tensoriality
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 2 F V I]
  (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov 1]
  {X X' Y Y' : Π x : M, TangentSpace I x} {σ σ' : Π x : M, V x} {f : M → ℝ} {x : M}

/-- Applying the derivative of a `C²` section to a differentiable vector field is differentiable. -/
theorem mdifferentiableAt_apply (hσ : CMDiffAt 2 (T% σ) x)
    (hX : MDiffAt (T% X) x) : MDiffAt (T% (fun y ↦ cov σ y (X y))) x := by
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  have : ContMDiffVectorBundle (1 + 1) F V I := by norm_num; infer_instance
  have hcov := cov.contMDiffAt (n := 1) hσ
    (by exact WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 2))
  exact MDifferentiableAt.clm_bundle_apply (b := id)
    (hcov.mdifferentiableAt one_ne_zero) hX

/-- Derivatives of a scalar coefficient cancel against the corresponding Lie bracket term. -/
theorem curvature_smul_left (hf : MDiffAt f x) (hX : MDiffAt (T% X) x)
    (hσ : CMDiffAt 2 (T% σ) x) :
    cov.curvature (f • X) Y σ x = f x • cov.curvature X Y σ x := by
  have hsection : (fun y ↦ cov σ y ((f • X) y)) = f • fun y ↦ cov σ y (X y) := by
    funext y
    simp
  rw [curvature_apply, curvature_apply, hsection,
    cov.isCovariantDerivativeOnUniv.leibniz (cov.mdifferentiableAt_apply hσ hX) hf,
    VectorField.mlieBracket_smul_left hf hX]
  simp
  module

theorem curvature_add_left (hX : MDiffAt (T% X) x) (hX' : MDiffAt (T% X') x)
    (hσ : CMDiffAt 2 (T% σ) x) :
    cov.curvature (X + X') Y σ x = cov.curvature X Y σ x + cov.curvature X' Y σ x := by
  have hsection : (fun y ↦ cov σ y ((X + X') y)) =
      (fun y ↦ cov σ y (X y)) + fun y ↦ cov σ y (X' y) := by
    funext y
    simp
  rw [curvature_apply, curvature_apply, curvature_apply, hsection,
    cov.isCovariantDerivativeOnUniv.add (cov.mdifferentiableAt_apply hσ hX)
      (cov.mdifferentiableAt_apply hσ hX'), VectorField.mlieBracket_add_left hX hX']
  simp
  module

theorem curvature_smul_right (hf : MDiffAt f x) (hY : MDiffAt (T% Y) x)
    (hσ : CMDiffAt 2 (T% σ) x) :
    cov.curvature X (f • Y) σ x = f x • cov.curvature X Y σ x := by
  rw [curvature_swap_apply, curvature_smul_left cov hf hY hσ,
    curvature_swap_apply cov Y X]
  simp

theorem curvature_add_right (hY : MDiffAt (T% Y) x) (hY' : MDiffAt (T% Y') x)
    (hσ : CMDiffAt 2 (T% σ) x) :
    cov.curvature X (Y + Y') σ x = cov.curvature X Y σ x + cov.curvature X Y' σ x := by
  rw [curvature_swap_apply, curvature_add_left cov hY hY' hσ,
    curvature_swap_apply cov Y X, curvature_swap_apply cov Y' X]
  simp only [neg_add_rev, neg_neg, add_comm]

/-- The commutator is additive in the differentiated section on `C²` germs. -/
theorem curvature_add_section (hσ : CMDiffAt 2 (T% σ) x) (hσ' : CMDiffAt 2 (T% σ') x)
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    cov.curvature X Y (σ + σ') x = cov.curvature X Y σ x + cov.curvature X Y σ' x := by
  have eventually_mdiff (τ : Π y : M, V y) (hτ : CMDiffAt 2 (T% τ) x) :
      ∀ᶠ y in 𝓝 x, MDiffAt (T% τ) y := by
    obtain ⟨u, hu, hτu⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by simp)).mp hτ
    filter_upwards [interior_mem_nhds.mpr hu] with y hy
    exact (((hτu.mono interior_subset) y hy).contMDiffAt
      (isOpen_interior.mem_nhds hy)).mdifferentiableAt two_ne_zero
  have hinner (W : Π y : M, TangentSpace I y) (hW : MDiffAt (T% W) x) :
      cov (fun y ↦ cov (σ + σ') y (W y)) x =
        cov (fun y ↦ cov σ y (W y)) x + cov (fun y ↦ cov σ' y (W y)) x := by
    rw [← cov.isCovariantDerivativeOnUniv.add (cov.mdifferentiableAt_apply hσ hW)
      (cov.mdifferentiableAt_apply hσ' hW)]
    apply cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (cov.mdifferentiableAt_apply (hσ.add_section hσ') hW)
      (mdifferentiableAt_add_section (cov.mdifferentiableAt_apply hσ hW)
        (cov.mdifferentiableAt_apply hσ' hW)) univ_mem
    filter_upwards [eventually_mdiff σ hσ, eventually_mdiff σ' hσ'] with y hy hy'
    rw [cov.isCovariantDerivativeOnUniv.add hy hy']
    rfl
  rw [curvature_apply, curvature_apply, curvature_apply, hinner Y hY, hinner X hX,
    cov.isCovariantDerivativeOnUniv.add (hσ.mdifferentiableAt two_ne_zero)
      (hσ'.mdifferentiableAt two_ne_zero)]
  simp only [add_apply]
  simp only [sub_eq_add_neg, neg_add_rev, add_assoc, add_comm, add_left_comm]

/-- The second derivatives of a scalar coefficient cancel by the bracket derivation identity. -/
theorem curvature_smul_section (hf : CMDiffAt 2 f x) (hσ : CMDiffAt 2 (T% σ) x)
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    cov.curvature X Y (f • σ) x = f x • cov.curvature X Y σ x := by
  have hfd : ∀ᶠ y in 𝓝 x, MDiffAt f y := by
    obtain ⟨u, hu, hfu⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by simp)).mp hf
    filter_upwards [interior_mem_nhds.mpr hu] with y hy
    exact (((hfu.mono interior_subset) y hy).contMDiffAt
      (isOpen_interior.mem_nhds hy)).mdifferentiableAt two_ne_zero
  have hσd : ∀ᶠ y in 𝓝 x, MDiffAt (T% σ) y := by
    obtain ⟨u, hu, hσu⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by simp)).mp hσ
    filter_upwards [interior_mem_nhds.mpr hu] with y hy
    exact (((hσu.mono interior_subset) y hy).contMDiffAt
      (isOpen_interior.mem_nhds hy)).mdifferentiableAt two_ne_zero
  have hfx := hf.mdifferentiableAt two_ne_zero
  have hσx := hσ.mdifferentiableAt two_ne_zero
  have hinner (W : Π y : M, TangentSpace I y) (hW : MDiffAt (T% W) x) :
      cov (fun y ↦ cov (f • σ) y (W y)) x =
        f x • cov (fun y ↦ cov σ y (W y)) x + (d% f x).smulRight (cov σ x (W x)) +
        (d% f x (W x) • cov σ x +
          (d% (fun y ↦ d% f y (W y)) x).smulRight (σ x)) := by
    have hD := cov.mdifferentiableAt_apply hσ hW
    have hg := hf.mdifferentiableAt_mvfderiv hW
    calc
      _ = cov (f • (fun y ↦ cov σ y (W y)) +
          (fun y ↦ d% f y (W y)) • σ) x := by
        apply cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
          (cov.mdifferentiableAt_apply (hf.smul_section hσ) hW)
          (mdifferentiableAt_add_section (hfx.smul_section hD) (hg.smul_section hσx))
          univ_mem
        filter_upwards [hfd, hσd] with y hfy hσy
        rw [cov.isCovariantDerivativeOnUniv.leibniz hσy hfy]
        rfl
      _ = _ := by
        rw [cov.isCovariantDerivativeOnUniv.add (hfx.smul_section hD)
          (hg.smul_section hσx), cov.isCovariantDerivativeOnUniv.leibniz hD hfx,
          cov.isCovariantDerivativeOnUniv.leibniz hσx hg]
  rw [curvature_apply, curvature_apply, hinner Y hY, hinner X hX,
    cov.isCovariantDerivativeOnUniv.leibniz hσx hfx]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  rw [VectorField.mvfderiv_mlieBracket hf hX hY]
  module

end Tensoriality
end CovariantDerivative
end

-- From `Geometry/Manifold/VectorBundle/PseudoRiemannian.lean`.

@[expose] public section
open Bundle ContinuousLinearMap ENat Filter Module Set
open scoped Manifold Topology ContDiff

section
variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n n' : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, PseudoInnerProductSpace ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E]

variable (IB n F E) in
/-- A real vector bundle whose fibres carry a pseudo-inner product is *`C^n` pseudo-Riemannian*
if the form depends `C^n` on the base point. As for `IsContMDiffRiemannianBundle`, this is the
existence of a `C^n` section of the bundle of bilinear forms which agrees with the fibrewise
form. -/
class IsContMDiffPseudoRiemannianBundle : Prop where
  exists_contMDiff : ∃ g : ∀ x : B, E x →L[ℝ] E x →L[ℝ] ℝ,
    ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      (fun b ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) b (g b))
    ∧ ∀ (x : B) (v w : E x), pseudoInner ℝ v w = g x v w

lemma IsContMDiffPseudoRiemannianBundle.of_le
    [h : IsContMDiffPseudoRiemannianBundle IB n F E] (h' : n' ≤ n) :
    IsContMDiffPseudoRiemannianBundle IB n' F E := by
  obtain ⟨g, hg, hgE⟩ := h.exists_contMDiff
  exact ⟨g, hg.of_le h', hgE⟩

instance [IsContMDiffPseudoRiemannianBundle IB 1 F E] :
    IsContMDiffPseudoRiemannianBundle IB 0 F E :=
  IsContMDiffPseudoRiemannianBundle.of_le zero_le_one

instance [IsContMDiffPseudoRiemannianBundle IB 2 F E] :
    IsContMDiffPseudoRiemannianBundle IB 1 F E :=
  IsContMDiffPseudoRiemannianBundle.of_le one_le_two

end

section Pairing
variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, PseudoInnerProductSpace ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {b : M → B} {v w : ∀ x, E (b x)} {s : Set M} {x : M}
section MDifferentiable
variable [h : IsContMDiffPseudoRiemannianBundle IB 1 F E]

/-- The pairing of two differentiable maps into the same fibres of a `C^1` pseudo-Riemannian
bundle is differentiable. -/
lemma MDifferentiableWithinAt.pseudoInner_bundle
    (hv : MDiffAt[s] (fun m ↦ (v m : TotalSpace F E)) x)
    (hw : MDiffAt[s] (fun m ↦ (w m : TotalSpace F E)) x) :
    MDiffAt[s] (fun m ↦ pseudoInner ℝ (v m) (w m)) x := by
  obtain ⟨g, hg, hgE⟩ := h.exists_contMDiff
  simp only [hgE]
  have hb : MDiffAt[s] b x := ((mdifferentiableWithinAt_totalSpace ..).mp hv).1
  have hgvw : MDifferentiableWithinAt IM (IB.prod 𝓘(ℝ))
      (fun m ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial B ℝ) (b m) (g (b m) (v m) (w m))) s x :=
    MDifferentiableWithinAt.clm_bundle_apply₂ (F₁ := F) (F₂ := F)
      (MDifferentiableAt.comp_mdifferentiableWithinAt x
        (hg.mdifferentiableAt one_ne_zero) hb) hv hw
  exact ((mdifferentiableWithinAt_totalSpace ..).mp hgvw).2

/-- The pairing of two differentiable maps into the same fibres of a `C^1` pseudo-Riemannian
bundle is differentiable. -/
lemma MDifferentiableAt.pseudoInner_bundle
    (hv : MDiffAt (fun m ↦ (v m : TotalSpace F E)) x)
    (hw : MDiffAt (fun m ↦ (w m : TotalSpace F E)) x) :
    MDiffAt (fun m ↦ pseudoInner ℝ (v m) (w m)) x :=
  MDifferentiableWithinAt.pseudoInner_bundle hv hw

end MDifferentiable
end Pairing
namespace Bundle

section Construction
variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E]

variable (IB n F E) in
/-- A `C^n` pseudo-Riemannian metric on a vector bundle: a `C^n` family of symmetric nondegenerate
bilinear forms on the fibres. It defines the fibrewise pseudo-inner products through
`toPseudoInnerProductSpace`. -/
structure ContMDiffPseudoRiemannianMetric where
  /-- The bilinear form on the fibre over `b`. -/
  protected pseudoInner (b : B) : E b →L[ℝ] E b →L[ℝ] ℝ
  protected symm (b : B) (v w : E b) : pseudoInner b v w = pseudoInner b w v
  nondegenerate (b : B) (v : E b) (hv : ∀ w : E b, pseudoInner b v w = 0) : v = 0
  contMDiff : ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
    (fun b ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) b (pseudoInner b))

namespace ContMDiffPseudoRiemannianMetric

/-- The pseudo-inner product which a pseudo-Riemannian metric defines on the fibre over `b`. -/
abbrev toPseudoInnerProductSpace (g : ContMDiffPseudoRiemannianMetric IB n F E) (b : B) :
    PseudoInnerProductSpace ℝ (E b) where
  pseudoInnerSL := g.pseudoInner b
  pseudoInner_conj_symm v w := by simpa using g.symm b w v
  pseudoInner_nondegenerate := g.nondegenerate b

instance (g : ContMDiffPseudoRiemannianMetric IB n F E) :
    letI : ∀ b, PseudoInnerProductSpace ℝ (E b) := g.toPseudoInnerProductSpace
    IsContMDiffPseudoRiemannianBundle IB n F E :=
  letI : ∀ b, PseudoInnerProductSpace ℝ (E b) := g.toPseudoInnerProductSpace
  ⟨g.pseudoInner, g.contMDiff, fun _ _ _ ↦ rfl⟩

end ContMDiffPseudoRiemannianMetric
end Construction

end Bundle
end

-- From `Geometry/Manifold/VectorBundle/PseudoRiemannian/Flat.lean`.

@[expose] public section
open Bundle ContinuousLinearMap ENat Filter Module Set
open scoped Manifold Bundle Topology ContDiff
namespace Bundle

section Injective
variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, PseudoInnerProductSpace ℝ (E x)] [FiberBundle F E]

variable (IB F E) in
/-- A vector in `E x` is determined by its pairings with the sections that are differentiable
at `x`.

This is nondegeneracy of the fibrewise form, transported along `FiberBundle.extend`: no positivity
and no finiteness of rank is involved, so this is the form in which the Levi-Civita construction
actually needs it. -/
lemma injective_inner_mdifferentiableAt_section (x : B) :
    Function.Injective (fun X₀ : E x ↦
      fun (Z : Π x, E x) (_ : MDiffAt (T% Z) x) ↦ pseudoInner ℝ X₀ (Z x)) := by
  intro X₀ Y₀ h
  refine sub_eq_zero.mp (PseudoInnerProductSpace.eq_zero_of_pseudoInner_eq_zero (𝕜 := ℝ) fun w ↦ ?_)
  have hw := congr($h _ (FiberBundle.mdifferentiableAt_extend (V := E) _ _ w))
  simp only [FiberBundle.extend_apply_self] at hw
  rw [← PseudoInnerProductSpace.pseudoInnerSL_apply, map_sub, sub_apply,
    PseudoInnerProductSpace.pseudoInnerSL_apply, PseudoInnerProductSpace.pseudoInnerSL_apply, hw,
      sub_self]

end Injective

end Bundle
end

-- From `Geometry/Manifold/VectorBundle/Tensoriality.lean`.

public section
open Bundle FiberBundle Module
open scoped Manifold ContDiff Topology
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  {A : Type*} [AddCommGroup A] [Module 𝕜 A]
  {n : ℕ∞ω} {Φ : (Π x : M, V x) → A} {x : M}
namespace TensorialAt
variable
  (hsmul : ∀ {f : M → 𝕜} {σ : Π x : M, V x},
    CMDiffAt n f x → CMDiffAt n (T% σ) x → Φ (f • σ) = f x • Φ σ)
  (hadd : ∀ {σ τ : Π x : M, V x},
    CMDiffAt n (T% σ) x → CMDiffAt n (T% τ) x → Φ (σ + τ) = Φ σ + Φ τ)

omit [VectorBundle 𝕜 F V] in
include hsmul in
/-- Linearity over scalar germs already forces locality. -/
theorem local_of_contMDiff {σ τ : Π x : M, V x}
    (hσ : CMDiffAt n (T% σ) x) (hτ : CMDiffAt n (T% τ) x)
    (hστ : ∀ᶠ y in 𝓝 x, σ y = τ y) : Φ σ = Φ τ := by
  classical
  let f (y : M) : 𝕜 := if σ y = τ y then 1 else 0
  have hfx : f x = 1 := by simp [f, hστ.self_of_nhds]
  have hf : CMDiffAt n f x :=
    (contMDiffAt_const (c := (1 : 𝕜))).congr_of_eventuallyEq
      (hστ.mono fun y hy ↦ by simp [f, hy])
  have heq : f • σ = f • τ := by
    funext y
    dsimp [f]
    split_ifs with hy <;> simp [hy]
  calc
    Φ σ = Φ (f • σ) := by rw [hsmul hf hσ, hfx, one_smul]
    _ = Φ (f • τ) := congrArg Φ heq
    _ = Φ τ := by rw [hsmul hf hτ, hfx, one_smul]

include hsmul in
/-- Scalar linearity on regular germs forces preservation of zero. -/
theorem zero_of_contMDiff : Φ 0 = 0 := by
  have h := hsmul (f := 0) (σ := 0) contMDiffAt_const
    (contMDiff_zeroSection 𝕜 V).contMDiffAt
  simpa using h

include hsmul hadd in
/-- Additivity on regular germs extends to finite sums. -/
theorem sum_of_contMDiff {ι : Type*} {s : Finset ι} (σ : ι → Π x : M, V x)
    (hσ : ∀ i ∈ s, CMDiffAt n (T% (σ i)) x) :
    Φ (fun y ↦ ∑ i ∈ s, σ i y) = ∑ i ∈ s, Φ (σ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero_of_contMDiff hsmul
  | insert a s ha ih =>
    rw [Finset.forall_mem_insert] at hσ
    simp only [Finset.sum_insert ha, ← ih hσ.2]
    exact hadd hσ.1 (.sum_section hσ.2)

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]

include hsmul hadd in
/-- Finite-rank tensoriality on `C^n` germs forces dependence only on the value at the point. -/
theorem pointwise_of_contMDiff {σ τ : Π x : M, V x}
    (hσ : CMDiffAt n (T% σ) x) (hτ : CMDiffAt n (T% τ) x) (hστ : σ x = τ x) :
    Φ σ = Φ τ := by
  classical
  let t := trivializationAt F V x
  have hx : x ∈ t.baseSet := mem_baseSet_trivializationAt F V x
  let b := finBasis 𝕜 F
  let s (i : Fin (finrank 𝕜 F)) (y : M) := t.symmL 𝕜 y (b i)
  let c (σ : Π x : M, V x) (i : Fin (finrank 𝕜 F)) (y : M) :=
    b.equivFun (t ⟨y, σ y⟩).2 i
  have hc {σ : Π x : M, V x} (hσ : CMDiffAt n (T% σ) x) (i) :
      CMDiffAt n (c σ i) x :=
    (ContinuousLinearMap.proj i ∘L
      b.equivFun.toContinuousLinearEquiv.toContinuousLinearMap).contMDiffAt.comp x
      ((contMDiffAt_section_iff x).1 hσ)
  have hs (i) : CMDiffAt n (T% (s i)) x := by
    refine (contMDiffAt_section_iff x).2 ((contMDiffAt_const :
      ContMDiffAt I 𝓘(𝕜, F) n (fun _ : M ↦ b i) x).congr_of_eventuallyEq ?_)
    filter_upwards [t.open_baseSet.mem_nhds hx] with y hy
    change (t ⟨y, t.symmL 𝕜 y (b i)⟩).2 = b i
    rw [t.symmL_apply hy, t.apply_mk_symm hy]
  have hexpand {σ : Π x : M, V x} (hσ : CMDiffAt n (T% σ) x) :
      Φ σ = ∑ i, c σ i x • Φ (s i) := by
    calc
      Φ σ = Φ (fun y ↦ ∑ i, c σ i y • s i y) := by
        apply local_of_contMDiff hsmul hσ
          (.sum_section fun i _ ↦ (hc hσ i).smul_section (hs i))
        filter_upwards [t.open_baseSet.mem_nhds hx] with y hy
        calc
          σ y = t.symmL 𝕜 y (t ⟨y, σ y⟩).2 := by
            rw [t.symmL_apply hy, t.symm_apply_apply_mk hy]
          _ = _ := by
            conv_lhs => rw [← b.sum_equivFun (t ⟨y, σ y⟩).2]
            simp only [map_sum, map_smul]
            rfl
      _ = ∑ i, Φ (c σ i • s i) :=
        sum_of_contMDiff hsmul hadd _ fun i _ ↦ (hc hσ i).smul_section (hs i)
      _ = _ := Finset.sum_congr rfl fun i _ ↦ hsmul (hc hσ i) (hs i)
  rw [hexpand hσ, hexpand hτ]
  simp only [c, hστ]

variable [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousSMul 𝕜 A]
@[expose] public section

/-- The continuous linear map on the fibre through which an operation tensorial on `C^n` germs
factors, evaluated on the extensions `FiberBundle.extend`. -/
noncomputable def mkHomOfContMDiff (Φ : (Π x : M, V x) → A) (x : M)
    (hsmul : ∀ {f : M → 𝕜} {σ : Π x : M, V x},
      CMDiffAt n f x → CMDiffAt n (T% σ) x → Φ (f • σ) = f x • Φ σ)
    (hadd : ∀ {σ τ : Π x : M, V x},
      CMDiffAt n (T% σ) x → CMDiffAt n (T% τ) x → Φ (σ + τ) = Φ σ + Φ τ) :
    V x →L[𝕜] A :=
  have : T2Space (V x) := FiberBundle.t2Space F V x
  have : FiniteDimensional 𝕜 (V x) := VectorBundle.finiteDimensional 𝕜 F V x
  have : IsTopologicalAddGroup (V x) :=
    (VectorBundle.continuousLinearEquivAt 𝕜 F V x).toContinuousAddEquiv.isTopologicalAddGroup
  have : ContinuousSMul 𝕜 (V x) :=
    (VectorBundle.continuousLinearEquivAt 𝕜 F V x).continuousSMul
  LinearMap.toContinuousLinearMap {
    toFun v := Φ (extend F v)
    map_add' v w := by
      rw [← hadd (contMDiffAt_extend ..) (contMDiffAt_extend ..)]
      apply pointwise_of_contMDiff hsmul hadd (contMDiffAt_extend ..)
        ((contMDiffAt_extend ..).add_section (contMDiffAt_extend ..))
      simp
    map_smul' a v := by
      dsimp
      rw [← hsmul (f := fun _ ↦ a) contMDiffAt_const (contMDiffAt_extend ..)]
      apply pointwise_of_contMDiff hsmul hadd (contMDiffAt_extend ..)
        (contMDiffAt_const.smul_section (contMDiffAt_extend ..))
      simp }

end
end TensorialAt
section Bilinear
variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [FiniteDimensional 𝕜 F']
  {V' : M → Type*} [TopologicalSpace (TotalSpace F' V')]
  [∀ x, AddCommGroup (V' x)] [∀ x, Module 𝕜 (V' x)] [∀ x, TopologicalSpace (V' x)]
  [FiberBundle F' V'] [VectorBundle 𝕜 F' V']
  [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousSMul 𝕜 A]
  {m : ℕ∞ω} (Φ : (Π x : M, V x) → (Π x : M, V' x) → A)
  (hsmul₁ : ∀ τ, CMDiffAt m (T% τ) x → ∀ {f : M → 𝕜} {σ : Π x : M, V x},
    CMDiffAt n f x → CMDiffAt n (T% σ) x → Φ (f • σ) τ = f x • Φ σ τ)
  (hadd₁ : ∀ τ, CMDiffAt m (T% τ) x → ∀ {σ σ' : Π x : M, V x},
    CMDiffAt n (T% σ) x → CMDiffAt n (T% σ') x → Φ (σ + σ') τ = Φ σ τ + Φ σ' τ)
  (hsmul₂ : ∀ σ, CMDiffAt n (T% σ) x → ∀ {f : M → 𝕜} {τ : Π x : M, V' x},
    CMDiffAt m f x → CMDiffAt m (T% τ) x → Φ σ (f • τ) = f x • Φ σ τ)
  (hadd₂ : ∀ σ, CMDiffAt n (T% σ) x → ∀ {τ τ' : Π x : M, V' x},
    CMDiffAt m (T% τ) x → CMDiffAt m (T% τ') x → Φ σ (τ + τ') = Φ σ τ + Φ σ τ')
namespace TensorialAt
@[expose] public section

/-- Factor an operation tensorial on regular germs in each argument. The two regularities may
differ, as they do for differential operators acting on sections and vector fields. -/
noncomputable def mkHom₂OfContMDiff : V x →L[𝕜] V' x →L[𝕜] A := by
  have : T2Space (V x) := FiberBundle.t2Space F V x
  have : FiniteDimensional 𝕜 (V x) := VectorBundle.finiteDimensional 𝕜 F V x
  have : IsTopologicalAddGroup (V x) :=
    (VectorBundle.continuousLinearEquivAt 𝕜 F V x).toContinuousAddEquiv.isTopologicalAddGroup
  have : ContinuousSMul 𝕜 (V x) :=
    (VectorBundle.continuousLinearEquivAt 𝕜 F V x).continuousSMul
  have : T2Space (V' x) := FiberBundle.t2Space F' V' x
  have : FiniteDimensional 𝕜 (V' x) := VectorBundle.finiteDimensional 𝕜 F' V' x
  have : IsTopologicalAddGroup (V' x) :=
    (VectorBundle.continuousLinearEquivAt 𝕜 F' V' x).toContinuousAddEquiv.isTopologicalAddGroup
  have : ContinuousSMul 𝕜 (V' x) :=
    (VectorBundle.continuousLinearEquivAt 𝕜 F' V' x).continuousSMul
  let L₁ (w : V' x) := mkHomOfContMDiff (Φ · (extend F' w)) x
    (hsmul₁ _ (contMDiffAt_extend ..)) (hadd₁ _ (contMDiffAt_extend ..))
  let L₂ (v : V x) := mkHomOfContMDiff (Φ (extend F v)) x
    (hsmul₂ _ (contMDiffAt_extend ..)) (hadd₂ _ (contMDiffAt_extend ..))
  have hb : IsBilinearMap 𝕜 (fun v w ↦ Φ (extend F v) (extend F' w)) := {
    add_left v v' w := (L₁ w).map_add v v'
    smul_left a v w := (L₁ w).map_smul a v
    add_right v w w' := (L₂ v).map_add w w'
    smul_right a v w := (L₂ v).map_smul a w }
  exact hb.toContinuousBilinearMap

end
end TensorialAt
end Bilinear
section Trilinear
variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [FiniteDimensional 𝕜 F']
  {V' : M → Type*} [TopologicalSpace (TotalSpace F' V')]
  [∀ x, AddCommGroup (V' x)] [∀ x, Module 𝕜 (V' x)] [∀ x, TopologicalSpace (V' x)]
  [FiberBundle F' V'] [VectorBundle 𝕜 F' V']
  {F'' : Type*} [NormedAddCommGroup F''] [NormedSpace 𝕜 F''] [FiniteDimensional 𝕜 F'']
  {V'' : M → Type*} [TopologicalSpace (TotalSpace F'' V'')]
  [∀ x, AddCommGroup (V'' x)] [∀ x, Module 𝕜 (V'' x)] [∀ x, TopologicalSpace (V'' x)]
  [FiberBundle F'' V''] [VectorBundle 𝕜 F'' V'']
  [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousSMul 𝕜 A]
  {m k : ℕ∞ω} (Φ : (Π x : M, V x) → (Π x : M, V' x) → (Π x : M, V'' x) → A)
  (hsmul₁ : ∀ τ υ, CMDiffAt m (T% τ) x → CMDiffAt k (T% υ) x →
    ∀ {f : M → 𝕜} {σ : Π x : M, V x}, CMDiffAt n f x → CMDiffAt n (T% σ) x →
      Φ (f • σ) τ υ = f x • Φ σ τ υ)
  (hadd₁ : ∀ τ υ, CMDiffAt m (T% τ) x → CMDiffAt k (T% υ) x →
    ∀ {σ σ' : Π x : M, V x}, CMDiffAt n (T% σ) x → CMDiffAt n (T% σ') x →
      Φ (σ + σ') τ υ = Φ σ τ υ + Φ σ' τ υ)
  (hsmul₂ : ∀ σ υ, CMDiffAt n (T% σ) x → CMDiffAt k (T% υ) x →
    ∀ {f : M → 𝕜} {τ : Π x : M, V' x}, CMDiffAt m f x → CMDiffAt m (T% τ) x →
      Φ σ (f • τ) υ = f x • Φ σ τ υ)
  (hadd₂ : ∀ σ υ, CMDiffAt n (T% σ) x → CMDiffAt k (T% υ) x →
    ∀ {τ τ' : Π x : M, V' x}, CMDiffAt m (T% τ) x → CMDiffAt m (T% τ') x →
      Φ σ (τ + τ') υ = Φ σ τ υ + Φ σ τ' υ)
  (hsmul₃ : ∀ σ τ, CMDiffAt n (T% σ) x → CMDiffAt m (T% τ) x →
    ∀ {f : M → 𝕜} {υ : Π x : M, V'' x}, CMDiffAt k f x → CMDiffAt k (T% υ) x →
      Φ σ τ (f • υ) = f x • Φ σ τ υ)
  (hadd₃ : ∀ σ τ, CMDiffAt n (T% σ) x → CMDiffAt m (T% τ) x →
    ∀ {υ υ' : Π x : M, V'' x}, CMDiffAt k (T% υ) x → CMDiffAt k (T% υ') x →
      Φ σ τ (υ + υ') = Φ σ τ υ + Φ σ τ υ')
namespace TensorialAt
@[expose] public section

/-- The trilinear tensor determined by an operation on regular section germs. Each argument
has its own regularity; no smoothness assumption is imposed on the bundle transitions. -/
noncomputable def mkHom₃OfContMDiff : V x →L[𝕜] V' x →L[𝕜] V'' x →L[𝕜] A := by
  have : T2Space (V x) := FiberBundle.t2Space F V x
  have : FiniteDimensional 𝕜 (V x) := VectorBundle.finiteDimensional 𝕜 F V x
  have : IsTopologicalAddGroup (V x) :=
    (VectorBundle.continuousLinearEquivAt 𝕜 F V x).toContinuousAddEquiv.isTopologicalAddGroup
  have : ContinuousSMul 𝕜 (V x) :=
    (VectorBundle.continuousLinearEquivAt 𝕜 F V x).continuousSMul
  let L (v : V x) := mkHom₂OfContMDiff (Φ (extend F v))
    (fun υ hυ ↦ hsmul₂ _ υ (contMDiffAt_extend ..) hυ)
    (fun υ hυ ↦ hadd₂ _ υ (contMDiffAt_extend ..) hυ)
    (fun τ hτ ↦ hsmul₃ _ τ (contMDiffAt_extend ..) hτ)
    (fun τ hτ ↦ hadd₃ _ τ (contMDiffAt_extend ..) hτ)
  let L₁ (w : V' x) (z : V'' x) := mkHomOfContMDiff (Φ · (extend F' w) (extend F'' z)) x
    (hsmul₁ _ _ (contMDiffAt_extend ..) (contMDiffAt_extend ..))
    (hadd₁ _ _ (contMDiffAt_extend ..) (contMDiffAt_extend ..))
  exact LinearMap.toContinuousLinearMap {
    toFun := L
    map_add' v v' := by
      ext w z
      exact (L₁ w z).map_add v v'
    map_smul' a v := by
      ext w z
      exact (L₁ w z).map_smul a v }

end
end TensorialAt
end Trilinear
end

-- From `Geometry/Manifold/PseudoRiemannian/Defs.lean`.

@[expose] public section

section Curvature
open Bundle FiberBundle
open scoped Manifold ContDiff
namespace CovariantDerivative
section Tensor
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 2 F V I]
  (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov 1]

/-- The *curvature tensor* at `x`, the continuous trilinear map through which the commutator
`R(X, Y)σ` factors at `x`. -/
noncomputable def curvatureTensor (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] V x →L[ℝ] V x := by
  refine TensorialAt.mkHom₃OfContMDiff (I := I) (F := E) (F' := E) (F'' := F)
    (n := 1) (m := 1) (k := 2) (fun X Y σ ↦ cov.curvature X Y σ x) ?_ ?_ ?_ ?_ ?_ ?_
  · intro Y σ hY hσ f X hf hX
    exact cov.curvature_smul_left
      (hf.mdifferentiableAt (by simp)) (hX.mdifferentiableAt (by simp)) hσ
  · intro Y σ hY hσ X X' hX hX'
    exact cov.curvature_add_left
      (hX.mdifferentiableAt (by simp)) (hX'.mdifferentiableAt (by simp)) hσ
  · intro X σ hX hσ f Y hf hY
    exact cov.curvature_smul_right
      (hf.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp)) hσ
  · intro X σ hX hσ Y Y' hY hY'
    exact cov.curvature_add_right
      (hY.mdifferentiableAt (by simp)) (hY'.mdifferentiableAt (by simp)) hσ
  · intro X Y hX hY f σ hf hσ
    exact cov.curvature_smul_section hf hσ
      (hX.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp))
  · intro X Y hX hY σ σ' hσ hσ'
    exact cov.curvature_add_section hσ hσ'
      (hX.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp))

end Tensor
section Ricci
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov 1]

/-- The *Ricci curvature* `Ric(u, v) = tr (w ↦ R(w, u)v)`, the trace in the first and output
slots of the curvature tensor: O'Neill's Definition 3.51, with his sign. -/
noncomputable def ricci (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  let R₂ := ContinuousLinearMap.coeLM ℝ ∘ₗ (cov.curvatureTensor x).toLinearMap
  let R₃ := R₂.compr₂ (ContinuousLinearMap.coeLM ℝ)
  let perm := LinearMap.lflip.toLinearMap ∘ₗ R₃.flip
  let ric := perm.compr₂ (LinearMap.trace ℝ (TangentSpace I x))
  (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ ric).toContinuousLinearMap

end Ricci
section Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov 1]

/-- The *scalar curvature*, the metric trace of Ricci curvature through the inverse metric. -/
noncomputable def scalarCurvature (x : M) : ℝ :=
  LinearMap.trace ℝ (TangentSpace I x)
    ((PseudoInnerProductSpace.sharpL (TangentSpace I x)) ∘L cov.ricci x).toLinearMap

/-- The _Einstein tensor_ `G = Ric - (scal / 2) g` (O'Neill, Definition 12.1), a field of
bilinear forms of the same type as `ricci`. -/
noncomputable def einsteinTensor (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  cov.ricci x - ((cov.scalarCurvature x / 2) • PseudoInnerProductSpace.pseudoInnerSL :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)

end Metric
end CovariantDerivative
end Curvature
open Bundle NormedSpace PseudoInnerProductSpace
open scoped Manifold ContDiff

section Metric
variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, PseudoInnerProductSpace ℝ (V x)] [FiberBundle F V]
local notation "⟪" σ ", " τ "⟫" => fun x ↦ pseudoInner ℝ (σ x) (τ x)
namespace CovariantDerivative
variable (cov : CovariantDerivative I F V)

/-- The function defining the compatibility tensor for `∇` w.r.t. `g`:
prefer using `derivPseudoMetricTensor` instead -/
noncomputable def derivPseudoMetricTensorAux (σ τ : Π x : M, V x) (x : M) : TangentSpace I
    x →L[ℝ] ℝ :=
  d% ⟪σ, τ⟫ x - pseudoInnerSL (E := (V x)) (τ x) ∘L cov σ x - pseudoInnerSL (E := (V x)) (σ x) ∘L
    cov τ x

/-- `derivPseudoMetricTensorAux` evaluated on a tangent vector. -/
@[simp]
lemma derivPseudoMetricTensorAux_apply (σ τ : Π x : M, V x) {x : M} (X₀ : TangentSpace I x) :
    derivPseudoMetricTensorAux I cov σ τ x X₀ =
      d% ⟪σ, τ⟫ x X₀ - pseudoInner ℝ (cov σ x X₀) (τ x) - pseudoInner ℝ (σ x) (cov τ x X₀) := by
  rw [real_pseudoInner_comm (τ x) (cov σ x X₀)]
  simp [derivPseudoMetricTensorAux, ← PseudoInnerProductSpace.pseudoInnerSL_apply]

variable [VectorBundle ℝ F V] [IsContMDiffPseudoRiemannianBundle I 1 F V] {x : M}

/-- `derivPseudoMetricTensorAux` is tensorial in the first section. -/
theorem tensorial_derivPseudoMetricTensorAux₁ (τ : Π x, V x) (hτ : MDiffAt (T% τ) x) :
    TensorialAt I F (derivPseudoMetricTensorAux I cov · τ x) x where
  smul hf hσ := by
    ext X₀
    simp [mvfderiv_fun_mul hf (hσ.pseudoInner_bundle hτ),
      cov.isCovariantDerivativeOnUniv.leibniz hσ hf, pseudoInner_add_left]
    ring
  add hσ hσ' := by
    ext X₀
    simp [mvfderiv_fun_add (hσ.pseudoInner_bundle hτ) (hσ'.pseudoInner_bundle hτ),
      cov.isCovariantDerivativeOnUniv.add hσ hσ', pseudoInner_add_left]
    ring

/-- `derivPseudoMetricTensorAux` is tensorial in the second section. -/
theorem tensorial_derivPseudoMetricTensorAux₂ (σ : Π x, V x) (hσ : MDiffAt (T% σ) x) :
    TensorialAt I F (derivPseudoMetricTensorAux I cov σ · x) x where
  smul hf hτ := by
    ext X₀
    simp [mvfderiv_fun_mul hf (hσ.pseudoInner_bundle hτ),
      cov.isCovariantDerivativeOnUniv.leibniz hτ hf, pseudoInner_add_right,
      pseudoInner_smul_right]
    ring
  add hτ hτ' := by
    ext X₀
    simp [mvfderiv_fun_add (hσ.pseudoInner_bundle hτ) (hσ.pseudoInner_bundle hτ'),
      cov.isCovariantDerivativeOnUniv.add hτ hτ', pseudoInner_add_right]
    ring

variable {I} [ContMDiffVectorBundle 1 F V I] in
/-- The tensor `(X, σ, τ) ↦ X g(σ, τ) - g(∇_X σ, τ) - g(σ, ∇_X τ)` defining when a connection
`∇` on a pseudo-Riemannian bundle `(M, V)` is compatible with the metric `g`. -/
noncomputable def derivPseudoMetricTensor [FiniteDimensional ℝ F] (x : M) :
    V x →L[ℝ] V x →L[ℝ] (TangentSpace I x →L[ℝ] ℝ) :=
  TensorialAt.mkHom₂ (derivPseudoMetricTensorAux I cov · · x) _
    (tensorial_derivPseudoMetricTensorAux₁ I cov) (tensorial_derivPseudoMetricTensorAux₂ I cov)

variable {I} [ContMDiffVectorBundle 1 F V I] in
/-- Predicate saying that a connection `∇` on a pseudo-Riemannian bundle `(V, g)` is compatible
with the ambient metric, i.e. for all differentiable vector fields `X` on `M` and sections `σ` and
`τ` of `V`, we have `X ⟨σ, τ⟩ = ⟨∇_X σ, τ⟩ + ⟨σ, ∇_X τ⟩`. -/
def IsPseudoMetricCompatible [FiniteDimensional ℝ F] : Prop :=
  derivPseudoMetricTensor cov = fun _ ↦ 0

end CovariantDerivative
end Metric

section funpropsetup

attribute [fun_prop] MDifferentiable MDifferentiableAt MDifferentiable.add MDifferentiableAt.add
  mdifferentiableAt_fun_add_section MDifferentiableAt.fun_smul_section

end funpropsetup
section LeviCivita
open FiberBundle Function VectorField
section Injective
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]

/-- A tangent vector at `x` is uniquely determined by its pairing with differentiable
vector fields -/
lemma injective_inner_mdifferentiableAt_vectorField (x : M) :
    Function.Injective
      (fun X₀ : TangentSpace I x ↦
        fun (Z : Π x, TangentSpace I x) (_ : MDiffAt (T% Z) x) ↦ pseudoInner ℝ X₀ (Z x)) :=
  injective_inner_mdifferentiableAt_section (E := TangentSpace I) I E x

end Injective
variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
variable
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  {X X' X'' Y Y' Y'' Z Z' : Π x : M, TangentSpace I x}
variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
variable [IsContMDiffPseudoRiemannianBundle I 1 E (fun (x : M) ↦ TangentSpace I x)]
local notation "⟪" X ", " Y "⟫" => fun x ↦ pseudoInner ℝ (X x) (Y x)

variable {I} in
/-- The pairing of two vector fields differentiable at `x` is differentiable at `x`. -/
@[fun_prop] lemma _root_.MDifferentiableAt.pseudoInner_bundle' {x : M}
    {X Y : Π x : M, TangentSpace I x}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    MDiffAt ⟪X, Y⟫ x :=
  MDifferentiableAt.pseudoInner_bundle hX hY

namespace CovariantDerivative
variable {x : M}

/-- A covariant derivative on the tangent bundle `TM` of a pseudo-Riemannian manifold is called a
**Levi-Civita connection** if it is torsion-free and compatible with `g`.
Note that the bundle metric on `TM` is implicitly hidden in this definition.
-/
structure IsPseudoLeviCivitaConnection [FiniteDimensional ℝ E] : Prop where
  isPseudoMetricCompatible : cov.IsPseudoMetricCompatible (M := M) (V := TangentSpace I)
  torsion : cov.torsion = 0

variable [FiniteDimensional ℝ E]

variable (X Y Z) in
/-- Auxiliary quantity for the construction of the Levi-Civita connection:
If `∇` is the Levi-Civita connection on `TM`, this formula will express `⟨∇ X Y, Z⟩`. -/
noncomputable def leviCivitaAuxInner (x : M) : ℝ :=
  (d% ⟪Y, Z⟫ x (X x) + d% ⟪Z, X⟫ x (Y x) - d% ⟪X, Y⟫ x (Z x)
  - ⟪Y, VectorField.mlieBracket I X Z⟫ x
  - ⟪Z, VectorField.mlieBracket I Y X⟫ x
  + ⟪X, VectorField.mlieBracket I Z Y⟫ x) / 2

/-- `leviCivitaAuxInner` is tensorial with respect to its first argument. -/
theorem tensorialAt_leviCivitaAuxInner₁
    (x : M) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    TensorialAt I E (leviCivitaAuxInner I · Y Z x) x where
  smul hf hX := by
    simp (disch := fun_prop) [leviCivitaAuxInner, mvfderiv_fun_mul,
      mlieBracket_smul_left, mlieBracket_smul_right,
      real_pseudoInner_comm]
    ring
  add hX₁ hX₂ := by
    simp (disch := fun_prop) [leviCivitaAuxInner, mlieBracket_add_right, mlieBracket_add_left,
      mvfderiv_fun_add]
    ring

/-- `leviCivitaAuxInner` is tensorial with respect to its third argument. -/
theorem tensorialAt_leviCivitaAuxInner₃
    (x : M) (hY : MDiffAt (T% Y) x) (hX : MDiffAt (T% X) x) :
    TensorialAt I E (leviCivitaAuxInner I X Y · x) x where
  smul hf hZ := by
    simp (disch := fun_prop) [leviCivitaAuxInner,
      mlieBracket_smul_right, mlieBracket_smul_left,
      mvfderiv_fun_mul,
      real_pseudoInner_comm]
    ring
  add hZ₁ hZ₂ := by
    simp (disch := fun_prop) [leviCivitaAuxInner,
      mlieBracket_add_right, mlieBracket_add_left,
      mvfderiv_fun_add]
    ring

/-- Almost the function underlying our construction of the Levi-Civita connection:
this is the desired `(1,1)`-tensor, but without considerations to the junk value when
applied to non-differentiable vector fields. -/
noncomputable def leviCivitaAuxOfMDiffAt (hY : MDiffAt (T% Y) x) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  -- Use the musical isomorphism `♯` to produce a candidate `∇ Y` as a `(1,1)`-tensor
  -- (rather than a `2`-tensor). Only nondegeneracy of the form is used, through
  -- `sharpL`.
  sharpL (TangentSpace I x) ∘L
    (TensorialAt.mkHom₂ _ (x := x)
      (fun _Z hZ ↦ tensorialAt_leviCivitaAuxInner₁ _ _ hY hZ)
      (fun _X hX ↦ tensorialAt_leviCivitaAuxInner₃ _ _ hY hX))

open scoped Classical in
/-- The function underlying our construction of the Levi-Civita connection on `(M,g)` -/
noncomputable def leviCivitaAux
    (Y : Π x : M, TangentSpace I x) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  if hY : MDiffAt (T% Y) x then leviCivitaAuxOfMDiffAt I hY else 0

/-- `leviCivitaAux` is a covariant derivative on `TM`. -/
lemma isCovariantDerivativeOn_leviCivitaAux :
    IsCovariantDerivativeOn E (leviCivitaAux I (M := M)) where
  add {Y Y'} x hY hY' _ := by
    apply injective_eval_mdifferentiableAt_vectorField; ext X hX
    apply injective_inner_mdifferentiableAt_vectorField; ext Z hZ
    simp (disch := fun_prop) [leviCivitaAux, dite_eq_left, TensorialAt.mkHom₂_apply,
      leviCivitaAuxOfMDiffAt, leviCivitaAuxInner, mvfderiv_fun_add,
      mlieBracket_add_left, mlieBracket_add_right]
    ring
  leibniz {Y f x} hY hf _ := by
    apply injective_eval_mdifferentiableAt_vectorField; ext X hX
    apply injective_inner_mdifferentiableAt_vectorField; ext Z hZ
    simp (disch := fun_prop) [leviCivitaAux, dite_eq_left, leviCivitaAuxOfMDiffAt,
      TensorialAt.mkHom₂_apply, leviCivitaAuxInner, mvfderiv_fun_mul,
      mlieBracket_smul_left, mlieBracket_smul_right,
      real_pseudoInner_comm]
    ring

variable (M) in
/-- A choice of Levi-Civita connection on the tangent bundle `TM` of a pseudo-Riemannian manifold
`(M, g)`: this is unique up to the value on non-differentiable vector fields.
If you know the Levi-Civita connection already, you can use `IsPseudoLeviCivitaConnection` instead.
-/
noncomputable def pseudoLeviCivitaConnection :
    CovariantDerivative I E (TangentSpace I : M → Type _) where
  toFun := leviCivitaAux I
  isCovariantDerivativeOnUniv := isCovariantDerivativeOn_leviCivitaAux I

end CovariantDerivative
end LeviCivita

namespace PseudoRiemannian
open CovariantDerivative
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection I M) 1]

variable (I M) in
/-- _Einstein's equation of the metric_ `G + Λ g = κ T` (O'Neill 12.3, with `Λ`), for a field `T`
of bilinear forms (the stress-energy tensor), a cosmological constant `Λ` and a coupling `κ`
(`κ = 8πG` in physical units): the equation of its Levi-Civita connection. Every
metric-compatible torsion-free connection has the same Einstein tensor
(`CovariantDerivative.IsPseudoLeviCivitaConnection.einsteinTensor_eq`). The binder is the weakest
that names it, a `C¹` Levi-Civita connection; instances supply it for a `C²` metric on a `C³`
manifold and for smooth data. The vacuum equation is the case `T = 0`, where `κ` plays no role
(`PseudoRiemannian.satisfiesEinstein_zero_iff`). -/
def SatisfiesEinstein (Λ κ : ℝ)
    (T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : Prop :=
  ∀ x : M, (pseudoLeviCivitaConnection I M).einsteinTensor x +
    (Λ • PseudoInnerProductSpace.pseudoInnerSL : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) =
      κ • T x

end PseudoRiemannian
end

-- From `Geometry/Manifold/IsManifold/Basic.lean`.

public section
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A `C⁴` manifold is `C³`. -/
instance instIsManifoldThreeOfFour [IsManifold I 4 M] : IsManifold I 3 M :=
  IsManifold.of_le (n := 4) (by norm_cast)

end

-- From `Geometry/Manifold/VectorBundle/Tangent.lean`.

public section
open Bundle
open scoped Manifold ContDiff
namespace TangentBundle
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The tangent bundle of a `C³` manifold is a `C²` vector bundle. -/
instance instContMDiffVectorBundleTwo [h : IsManifold I 3 M] :
    ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I := by
  have : IsManifold I (2 + 1) M := h
  exact TangentBundle.contMDiffVectorBundle

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
end TangentBundle
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
end

-- From `LinearAlgebra/Density/Defs.lean`.

@[expose] public section
noncomputable section
namespace Module.Density
section Ordered
variable {K V W ι : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V] [AddCommGroup W] [Module K W] [Fintype ι]

open Classical in
/-- The density of a *twisted* top form (Bourbaki, *Variétés* 10.3.3), a function `η` of the
orientation: the density of its odd part against any orientation, which does not depend on the
orientation. For odd `η` it is `ofOrientation o (η o)` for every `o`
(`Module.Density.ofTwisted_eq`). -/
def ofTwisted (η : Orientation K V ι → V [⋀^ι]→ₗ[K] W) : Module.AbsDensity K V W ι :=
  if h : Nonempty (Basis ι K V) then
    ofOrientation h.some.orientation
      ((1 + 1 : K)⁻¹ • (η h.some.orientation - η (-h.some.orientation)))
  else 0

end Ordered
end Module.Density
end

-- From `Topology/VectorBundle/Orientation/Defs.lean`.
noncomputable section Orientation
open Bundle
open scoped Topology

variable {B : Type*} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] (ι : Type*)

/-- An orientation of the fibre over a point `b` of the base set of a linear trivialization `e`,
read as an orientation of the model fibre: its transport along the linear equivalence `E b ≃ F`
that `e` gives. -/
def Bundle.Trivialization.mapOrientation (e : Trivialization F (π F E)) [e.IsLinear ℝ] {b : B}
    (hb : b ∈ e.baseSet) : Orientation ℝ (E b) ι ≃ Orientation ℝ F ι :=
  Orientation.map ι (e.linearEquivAt ℝ b hb)

variable (F E) [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- An *orientation* of the real vector bundle `E` with model fibre `F`, indexed by `ι` (Bourbaki,
*Variétés* 10.2.3): an orientation of every fibre forming a continuous section of the orientation
double cover, that is, near each point `b` the fibre orientations read in the preferred
trivialization at `b` agree with that of the fibre over `b`. The theory takes `card ι` to be the
rank of `F`; the base is any topological space, and for `E = TangentSpace I` it is an orientation
of the manifold (10.2.4). -/
structure VectorBundleOrientation where
  /-- The orientation of the fibre over each point. -/
  toFun : ∀ b, Orientation ℝ (E b) ι
  /-- The fibre orientations are locally constant in the preferred trivializations. -/
  eventually_mapOrientation_eq' : ∀ b, ∀ᶠ x in 𝓝 b,
    ∀ hx : x ∈ (trivializationAt F E b).baseSet,
      (trivializationAt F E b).mapOrientation ι hx (toFun x) =
        (trivializationAt F E b).mapOrientation ι (FiberBundle.mem_baseSet_trivializationAt' b)
          (toFun b)

end Orientation

end

-- From `Geometry/Manifold/VectorBundle/CovariantDerivative/Divergence.lean`.

public noncomputable section

namespace CovariantDerivative

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

/-- The trace of the covariant derivative of a vector field. -/
@[expose] def divergence (X : (x : M) → TangentSpace I x) (x : M) : 𝕜 :=
  LinearMap.trace 𝕜 (TangentSpace I x) (cov X x).toLinearMap

end CovariantDerivative
end

/-! ## Definitions for Penrose’s theorem

Lean caches auxiliary proofs by type within a module. Where two source files generate the
same proof type under different names, we clear that elaborator cache at the file boundary.
This preserves the names in the copied terms. The local instance priorities select the
instances used in the original files before their Mathlib imports were combined. -/

-- From `Analysis/InnerProductSpace/Pseudo.lean`.

@[expose] public section
open ComplexConjugate Module

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

section Basic
variable [PseudoInnerProductSpace 𝕜 E]

@[simp]
lemma pseudoInner_zero_left (w : E) : pseudoInner 𝕜 0 w = 0 := by
  simp [pseudoInner, -PseudoInnerProductSpace.pseudoInnerSL_apply]

@[simp]
lemma pseudoInner_zero_right (v : E) : pseudoInner 𝕜 v 0 = 0 := by
  simp [pseudoInner, -PseudoInnerProductSpace.pseudoInnerSL_apply]

@[simp]
lemma pseudoInner_neg_left (v w : E) : pseudoInner 𝕜 (-v) w = -pseudoInner 𝕜 v w := by
  simp [pseudoInner, -PseudoInnerProductSpace.pseudoInnerSL_apply]

lemma pseudoInner_sub_left (u v w : E) :
    pseudoInner 𝕜 (u - v) w = pseudoInner 𝕜 u w - pseudoInner 𝕜 v w := by
  simp [pseudoInner, -PseudoInnerProductSpace.pseudoInnerSL_apply]

lemma pseudoInner_sub_right (u v w : E) :
    pseudoInner 𝕜 u (v - w) = pseudoInner 𝕜 u v - pseudoInner 𝕜 u w := by
  simp [pseudoInner, -PseudoInnerProductSpace.pseudoInnerSL_apply]

lemma real_pseudoInner_smul_left {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [PseudoInnerProductSpace ℝ F] (r : ℝ) (v w : F) :
    pseudoInner ℝ (r • v) w = r * pseudoInner ℝ v w :=
  pseudoInner_smul_left r v w

end Basic

end

-- From `Analysis/InnerProductSpace/Pseudo/Signature.lean`.

@[expose] public section
open Filter Metric Module QuadraticMap
open scoped Topology

namespace PseudoInnerProductSpace
variable (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [PseudoInnerProductSpace ℝ E]

@[simp]
lemma toQuadraticForm_apply (v : E) : toQuadraticForm E v = pseudoInner ℝ v v :=
  rfl

/-- The *coindex*: the largest dimension of a subspace on which the form is positive definite. It
is `0` when `E` is infinite-dimensional. -/
noncomputable def coindex : ℕ := sigPos (toQuadraticForm E)

lemma coindex_le_finrank : coindex E ≤ finrank ℝ E :=
  sigPos_le_finrank _

variable {E}

/-- A form of positive coindex lives on a finite-dimensional space. -/
lemma finiteDimensional_of_coindex_pos (h : 0 < coindex E) : FiniteDimensional ℝ E :=
  Module.finite_of_finrank_pos (h.trans_le (coindex_le_finrank E))

end PseudoInnerProductSpace

end

-- From `Analysis/InnerProductSpace/Pseudo/Musical.lean`.

@[expose] public section
open Module QuadraticMap
namespace PseudoInnerProductSpace
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [T2Space E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [FiniteDimensional ℝ E]
  [PseudoInnerProductSpace ℝ E]

/-- Raising the index of `⟪v, ·⟫` gives back `v`. -/
@[simp]
lemma sharpL_pseudoInnerSL (v : E) : sharpL E (pseudoInnerSL (𝕜 := ℝ) (E := E) v) = v :=
  (sharpEquiv E).apply_symm_apply v

end PseudoInnerProductSpace
end

run_cmd Lean.modifyEnv fun env ↦ Lean.Meta.auxLemmasExt.setState env {}

-- From `Analysis/InnerProductSpace/Pseudo/MetricTrace.lean`.

public section
namespace PseudoInnerProductSpace
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
  [PseudoInnerProductSpace ℝ V]
@[expose] public section

/-- The metric trace `tr_g h = g^{ab} h_{ab}` of a bilinear form: the trace after raising the
second slot. Positivity is not used. -/
noncomputable def metricTrace (h : V →L[ℝ] V →L[ℝ] ℝ) : ℝ :=
  LinearMap.trace ℝ V ((sharpL V).comp h).toLinearMap

end

end PseudoInnerProductSpace
end

-- From `Analysis/InnerProductSpace/PseudoSum.lean`.

@[expose] public section
open Module QuadraticMap
namespace PseudoInnerProductSpace
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [PseudoInnerProductSpace ℝ E]

section Definite

/-- Positive definiteness of the quadratic form on a subspace, read on the pairing. -/
theorem posDef_iff {P : Submodule ℝ E} :
    ((toQuadraticForm E).restrict P).PosDef ↔ ∀ v ∈ P, v ≠ 0 → 0 < pseudoInner ℝ v v := by
  refine ⟨fun h v hv hv0 ↦ ?_, fun h v hv ↦ ?_⟩
  · simpa using h ⟨v, hv⟩ (by simpa using hv0)
  · simpa using h v v.2 (by simpa using hv)

variable [FiniteDimensional ℝ E]

/-- A positive definite subspace bounds the coindex from below. -/
theorem finrank_le_coindex {P : Submodule ℝ E} (hP : ∀ v ∈ P, v ≠ 0 → 0 < pseudoInner ℝ v v) :
    finrank ℝ P ≤ coindex E :=
  le_sigPos_of_posDef (toQuadraticForm E) (posDef_iff.mpr hP)

end Definite

end PseudoInnerProductSpace
end

-- From `Analysis/InnerProductSpace/Pseudo/Causal.lean`.

section
attribute [local instance high] AddGroup.existsAddOfLE
open Module
namespace PseudoInnerProductSpace
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [PseudoInnerProductSpace ℝ E]
@[expose] public section

/-- A timelike vector: `0 < ⟪v, v⟫` (O'Neill, Definition 3.3, for `-g`). -/
def IsTimelike (v : E) : Prop := 0 < pseudoInner ℝ v v

/-- A null (lightlike) vector: `⟪v, v⟫ = 0` and `v ≠ 0` (O'Neill, Definition 3.3). -/
def IsNull (v : E) : Prop := pseudoInner ℝ v v = 0 ∧ v ≠ 0

/-- A causal (nonspacelike) vector: timelike or null (O'Neill, §5). -/
def IsCausal (v : E) : Prop := 0 ≤ pseudoInner ℝ v v ∧ v ≠ 0

/-- A causal vector future-directed relative to `t`: `0 < ⟪v, t⟫`, the causal cone of a
timelike `t` (O'Neill, §5). -/
def IsFutureCausal (t v : E) : Prop := IsCausal v ∧ 0 < pseudoInner ℝ v t

/-- A timelike vector future-directed relative to `t`: in the timecone of `t` (O'Neill, §5). -/
def IsFutureTimelike (t v : E) : Prop := IsTimelike v ∧ 0 < pseudoInner ℝ v t

end
public section
variable {t t' u v w x y : E}

theorem IsTimelike.ne_zero (h : IsTimelike v) : v ≠ 0 := by
  rintro rfl
  simp [IsTimelike] at h

theorem IsTimelike.isCausal (h : IsTimelike v) : IsCausal v := ⟨h.le, h.ne_zero⟩

theorem IsFutureTimelike.isFutureCausal (h : IsFutureTimelike t v) : IsFutureCausal t v :=
  ⟨h.1.isCausal, h.2⟩

theorem IsFutureCausal.ne_zero (h : IsFutureCausal t v) : v ≠ 0 := h.1.2

theorem IsFutureCausal.smul (h : IsFutureCausal t v) {c : ℝ} (hc : 0 < c) :
    IsFutureCausal t (c • v) := by
  refine ⟨⟨?_, smul_ne_zero hc.ne' h.ne_zero⟩, ?_⟩
  · rw [real_pseudoInner_smul_left, pseudoInner_smul_right, ← mul_assoc]
    exact mul_nonneg (mul_self_nonneg c) h.1.1
  · rw [real_pseudoInner_smul_left]
    exact mul_pos hc h.2

/-- No two orthogonal timelike vectors in a Lorentz vector space: they would span a positive
definite plane, of dimension `2 > coindex E`. -/
theorem not_isTimelike_of_inner_eq_zero (hE : coindex E = 1) (hu : IsTimelike u)
    (huv : pseudoInner ℝ u v = 0) : ¬ IsTimelike v := by
  intro hv
  have hvu : pseudoInner ℝ v u = 0 := by rw [real_pseudoInner_comm]; exact huv
  have hli : LinearIndependent ℝ ![u, v] := by
    rw [LinearIndependent.pair_iff]
    intro s r h
    have h1 := congrArg (pseudoInner ℝ u) h
    have h2 := congrArg (pseudoInner ℝ v) h
    simp only [pseudoInner_add_right, pseudoInner_smul_right, huv, hvu, pseudoInner_zero_right,
      mul_zero, add_zero, zero_add] at h1 h2
    exact ⟨(mul_eq_zero.mp h1).resolve_right hu.ne', (mul_eq_zero.mp h2).resolve_right hv.ne'⟩
  have hP : ∀ z ∈ Submodule.span ℝ (Set.range ![u, v]), z ≠ 0 → 0 < pseudoInner ℝ z z := by
    intro z hz hz0
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hz
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hz0 ⊢
    simp only [pseudoInner_add_left, pseudoInner_add_right, real_pseudoInner_smul_left,
      pseudoInner_smul_right, huv, hvu, mul_zero, add_zero, zero_add]
    have hc : c 0 ≠ 0 ∨ c 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hz0 (by simp [h.1, h.2])
    have h0 : 0 ≤ c 0 * (c 0 * pseudoInner ℝ u u) := by
      rw [← mul_assoc]
      exact mul_nonneg (mul_self_nonneg _) hu.le
    have h1 : 0 ≤ c 1 * (c 1 * pseudoInner ℝ v v) := by
      rw [← mul_assoc]
      exact mul_nonneg (mul_self_nonneg _) hv.le
    rcases hc with hc | hc
    · refine add_pos_of_pos_of_nonneg ?_ h1
      rw [← mul_assoc]
      exact mul_pos (mul_self_pos.mpr hc) hu
    · refine add_pos_of_nonneg_of_pos h0 ?_
      rw [← mul_assoc]
      exact mul_pos (mul_self_pos.mpr hc) hv
  have : FiniteDimensional ℝ E := finiteDimensional_of_coindex_pos (hE.symm ▸ zero_lt_one)
  have h := finrank_le_coindex hP
  rw [finrank_span_eq_card hli, Fintype.card_fin, hE] at h
  exact Nat.not_succ_le_self 1 h

/-- The orthogonal complement of a timelike vector is spacelike (O'Neill, Lemma 5.26). A
null `v ⊥ u` is perturbed inside `u^⊥` to a timelike vector, using nondegeneracy. -/
theorem inner_self_neg_of_inner_eq_zero (hE : coindex E = 1) (hu : IsTimelike u)
    (huv : pseudoInner ℝ u v = 0) (hv : v ≠ 0) : pseudoInner ℝ v v < 0 := by
  by_contra hle
  push Not at hle
  rcases hle.lt_or_eq with hpos | hnull
  · exact not_isTimelike_of_inner_eq_zero hE hu huv hpos
  obtain ⟨z, hz⟩ : ∃ z, pseudoInner ℝ v z ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (eq_zero_of_pseudoInner_eq_zero h)
  have hvu : pseudoInner ℝ v u = 0 := by rw [real_pseudoInner_comm]; exact huv
  set z' := z - (pseudoInner ℝ u z / pseudoInner ℝ u u) • u with hz'
  have huz' : pseudoInner ℝ u z' = 0 := by
    rw [hz', pseudoInner_sub_right, pseudoInner_smul_right, div_mul_cancel₀ _ hu.ne', sub_self]
  have hvz' : pseudoInner ℝ v z' = pseudoInner ℝ v z := by
    rw [hz', pseudoInner_sub_right, pseudoInner_smul_right, hvu, mul_zero, sub_zero]
  set a := pseudoInner ℝ v z'
  have ha : a ≠ 0 := by rw [hvz']; exact hz
  set ε := 1 / (|pseudoInner ℝ z' z'| + 1) with hε
  have hε0 : 0 < ε := by positivity
  have hεz : -1 < ε * pseudoInner ℝ z' z' := by
    have h1 : ε * |pseudoInner ℝ z' z'| < 1 := by
      rw [hε, one_div, inv_mul_lt_iff₀ (by positivity), mul_one]
      linarith
    nlinarith [neg_abs_le (pseudoInner ℝ z' z')]
  set w := v + (ε * a) • z'
  refine not_isTimelike_of_inner_eq_zero hE hu (v := w) ?_ ?_
  · simp only [w, pseudoInner_add_right, pseudoInner_smul_right, huv, huz', mul_zero, add_zero]
  · have hz'v : pseudoInner ℝ z' v = a := real_pseudoInner_comm _ _
    have e : pseudoInner ℝ w w = ε * a ^ 2 * (ε * pseudoInner ℝ z' z' + 2) := by
      simp only [w, pseudoInner_add_left, pseudoInner_add_right, real_pseudoInner_smul_left,
        pseudoInner_smul_right, ← hnull, hz'v]
      ring
    rw [IsTimelike, e]
    exact mul_pos (by positivity) (by linarith)

/-- A causal vector is not orthogonal to a timelike vector. -/
theorem IsTimelike.inner_ne_zero (hE : coindex E = 1) (hu : IsTimelike u) (hv : IsCausal v) :
    pseudoInner ℝ u v ≠ 0 :=
  fun h ↦ (inner_self_neg_of_inner_eq_zero hE hu h hv.2).not_ge hv.1

/-- Cauchy–Schwarz on `u^⊥`, a spacelike subspace for timelike `u`. -/
theorem inner_sq_le_of_inner_eq_zero (hE : coindex E = 1) (hu : IsTimelike u)
    (hx : pseudoInner ℝ u x = 0) (hy : pseudoInner ℝ u y = 0) :
    pseudoInner ℝ x y ^ 2 ≤ pseudoInner ℝ x x * pseudoInner ℝ y y := by
  have h (s : ℝ) : 0 ≤ -pseudoInner ℝ y y * (s * s) + -(2 * pseudoInner ℝ x y) * s +
      -pseudoInner ℝ x x := by
    have hz : pseudoInner ℝ u (x + s • y) = 0 := by
      simp only [pseudoInner_add_right, pseudoInner_smul_right, hx, hy, mul_zero, add_zero]
    have hneg : pseudoInner ℝ (x + s • y) (x + s • y) ≤ 0 := by
      by_cases h0 : x + s • y = 0
      · rw [h0, pseudoInner_zero_left]
      · exact (inner_self_neg_of_inner_eq_zero hE hu hz h0).le
    have e : pseudoInner ℝ (x + s • y) (x + s • y) =
        pseudoInner ℝ y y * (s * s) + 2 * pseudoInner ℝ x y * s + pseudoInner ℝ x x := by
      simp only [pseudoInner_add_left, pseudoInner_add_right, real_pseudoInner_smul_left,
        pseudoInner_smul_right]
      rw [real_pseudoInner_comm x y]
      ring
    linarith
  have hd := discrim_le_zero h
  rw [discrim] at hd
  nlinarith

/-- The orthogonal decomposition along a timelike `u`: `v = (⟪u, v⟫ / ⟪u, u⟫) u + v'`,
`v' ⊥ u`. -/
theorem inner_sub_smul_eq_zero (hu : IsTimelike u) (v : E) :
    pseudoInner ℝ u (v - (pseudoInner ℝ u v / pseudoInner ℝ u u) • u) = 0 := by
  rw [pseudoInner_sub_right, pseudoInner_smul_right, div_mul_cancel₀ _ hu.ne', sub_self]

/-- The decomposition of a future causal `v` along a timelike `t`: `v = a t + v'` with `a > 0`,
`v' ⊥ t` and `-⟪v', v'⟫ ≤ a² ⟪t, t⟫`. -/
theorem IsFutureCausal.exists_decomp (ht : IsTimelike t) (hv : IsFutureCausal t v) :
    ∃ a v', 0 < a ∧ pseudoInner ℝ t v' = 0 ∧ v = a • t + v' ∧
      -pseudoInner ℝ v' v' ≤ a ^ 2 * pseudoInner ℝ t t := by
  set a := pseudoInner ℝ t v / pseudoInner ℝ t t
  set v' := v - a • t
  have h0 : pseudoInner ℝ t v' = 0 := inner_sub_smul_eq_zero ht v
  have h0' : pseudoInner ℝ v' t = 0 := by rw [real_pseudoInner_comm]; exact h0
  have hv' : v = a • t + v' := by simp [v']
  have ha : 0 < a := div_pos (by rw [real_pseudoInner_comm]; exact hv.2) ht
  refine ⟨a, v', ha, h0, hv', ?_⟩
  have e1 : pseudoInner ℝ v v = a ^ 2 * pseudoInner ℝ t t + pseudoInner ℝ v' v' := by
    rw [hv']
    simp only [pseudoInner_add_left, pseudoInner_add_right, real_pseudoInner_smul_left,
      pseudoInner_smul_right, h0, h0']
    ring
  linarith [hv.1.1]

/-- Future causal vectors pair non-negatively (O'Neill, Lemma 5.29 and Exercise 5.3). -/
theorem IsFutureCausal.inner_nonneg (hE : coindex E = 1) (ht : IsTimelike t)
    (hv : IsFutureCausal t v) (hw : IsFutureCausal t w) : 0 ≤ pseudoInner ℝ v w := by
  obtain ⟨a, v', ha, hv0, rfl, hva⟩ := hv.exists_decomp ht
  obtain ⟨b, w', hb, hw0, rfl, hwb⟩ := hw.exists_decomp ht
  have hv0' : pseudoInner ℝ v' t = 0 := by rw [real_pseudoInner_comm]; exact hv0
  have hcs := inner_sq_le_of_inner_eq_zero hE ht hv0 hw0
  have hv'0 : pseudoInner ℝ v' v' ≤ 0 := by
    by_cases h : v' = 0
    · rw [h, pseudoInner_zero_left]
    · exact (inner_self_neg_of_inner_eq_zero hE ht hv0 h).le
  have hw'0 : pseudoInner ℝ w' w' ≤ 0 := by
    by_cases h : w' = 0
    · rw [h, pseudoInner_zero_left]
    · exact (inner_self_neg_of_inner_eq_zero hE ht hw0 h).le
  set c := pseudoInner ℝ t t
  have hc : 0 < c := ht
  have hprod : pseudoInner ℝ v' w' ^ 2 ≤ (a * b * c) ^ 2 := by
    calc pseudoInner ℝ v' w' ^ 2 ≤ pseudoInner ℝ v' v' * pseudoInner ℝ w' w' := hcs
      _ = (-pseudoInner ℝ v' v') * (-pseudoInner ℝ w' w') := by ring
      _ ≤ (a ^ 2 * c) * (b ^ 2 * c) :=
        mul_le_mul hva hwb (neg_nonneg.mpr hw'0) (by positivity)
      _ = (a * b * c) ^ 2 := by ring
  have hle : -(a * b * c) ≤ pseudoInner ℝ v' w' :=
    (abs_le_of_sq_le_sq' hprod (by positivity)).1
  have e : pseudoInner ℝ (a • t + v') (b • t + w') = a * b * c + pseudoInner ℝ v' w' := by
    simp only [pseudoInner_add_left, pseudoInner_add_right, real_pseudoInner_smul_left,
      pseudoInner_smul_right, hv0', hw0, c]
    ring
  rw [e]
  linarith

/-- A future timelike and a future causal vector pair positively (O'Neill, Lemma 5.29). -/
theorem IsFutureCausal.inner_pos_of_isTimelike (hE : coindex E = 1) (ht : IsTimelike t)
    (hv : IsFutureCausal t v) (hv' : IsTimelike v) (hw : IsFutureCausal t w) :
    0 < pseudoInner ℝ v w := by
  rcases (hv.inner_nonneg hE ht hw).lt_or_eq with h | h
  · exact h
  · exfalso
    -- `w ⊥ v` with `v` timelike forces `w` spacelike
    exact hv'.inner_ne_zero hE hw.1 h.symm

/-- The future causal cone is convex: sums of future causal vectors are future causal. -/
theorem IsFutureCausal.add (hE : coindex E = 1) (ht : IsTimelike t) (hv : IsFutureCausal t v)
    (hw : IsFutureCausal t w) : IsFutureCausal t (v + w) := by
  have hvw := hv.inner_nonneg hE ht hw
  have hlt : 0 < pseudoInner ℝ (v + w) t := by
    rw [pseudoInner_add_left]
    linarith [hv.2, hw.2]
  refine ⟨⟨?_, fun h ↦ by rw [h, pseudoInner_zero_left] at hlt; exact lt_irrefl _ hlt⟩, hlt⟩
  have e : pseudoInner ℝ (v + w) (v + w) =
      pseudoInner ℝ v v + 2 * pseudoInner ℝ v w + pseudoInner ℝ w w := by
    simp only [pseudoInner_add_left, pseudoInner_add_right]
    rw [real_pseudoInner_comm v w]
    ring
  rw [e]
  linarith [hv.1.1, hw.1.1]

/-- Change of reference vector: the time orientation of `t` is that of every future timelike
`t'`. -/
theorem isFutureCausal_congr (hE : coindex E = 1) (ht : IsTimelike t)
    (ht' : IsFutureTimelike t t') : IsFutureCausal t v ↔ IsFutureCausal t' v := by
  have htt' : IsFutureTimelike t' t := ⟨ht, by rw [real_pseudoInner_comm]; exact ht'.2⟩
  refine ⟨fun h ↦ ⟨h.1, ?_⟩, fun h ↦ ⟨h.1, ?_⟩⟩
  · rw [real_pseudoInner_comm]
    exact ht'.isFutureCausal.inner_pos_of_isTimelike hE ht ht'.1 h
  · rw [real_pseudoInner_comm]
    exact htt'.isFutureCausal.inner_pos_of_isTimelike hE ht'.1 ht h

/-- A causal vector is future- or past-directed. -/
theorem IsCausal.isFutureCausal_or_neg (hE : coindex E = 1) (ht : IsTimelike t)
    (hv : IsCausal v) : IsFutureCausal t v ∨ IsFutureCausal t (-v) := by
  have h : pseudoInner ℝ v t ≠ 0 := by rw [real_pseudoInner_comm]; exact ht.inner_ne_zero hE hv
  rcases h.lt_or_gt with h | h
  · refine .inr ⟨⟨?_, neg_ne_zero.mpr hv.2⟩, ?_⟩
    · rw [pseudoInner_neg_left, pseudoInner_neg_right, neg_neg]
      exact hv.1
    · rw [pseudoInner_neg_left]
      linarith
  · exact .inl ⟨hv, h⟩

/-- Change of reference vector for timelike vectors: the timelike vectors future-directed for
a causal `t` are those future-directed for every future timelike `t'`. The reference `t` may be
null; for causal vectors it must be timelike (`isFutureCausal_congr`). -/
theorem isFutureTimelike_congr (hE : coindex E = 1) (ht : IsCausal t)
    (ht' : IsFutureTimelike t t') : IsFutureTimelike t v ↔ IsFutureTimelike t' v := by
  have htf : IsFutureCausal t' t := ⟨ht, by rw [real_pseudoInner_comm]; exact ht'.2⟩
  refine ⟨fun h ↦ ⟨h.1, ?_⟩, fun h ↦ ⟨h.1, ?_⟩⟩
  · rcases h.1.isCausal.isFutureCausal_or_neg hE ht'.1 with h' | h'
    · exact h'.2
    · have hneg : IsTimelike (-v) := by
        rw [IsTimelike, pseudoInner_neg_left, pseudoInner_neg_right, neg_neg]
        exact h.1
      have hlt := h'.inner_pos_of_isTimelike hE ht'.1 hneg htf
      rw [pseudoInner_neg_left] at hlt
      linarith [h.2]
  · exact IsFutureCausal.inner_pos_of_isTimelike hE ht'.1 ⟨h.1.isCausal, h.2⟩ h.1 htf

end
end PseudoInnerProductSpace
end

run_cmd Lean.modifyEnv fun env ↦ Lean.Meta.auxLemmasExt.setState env {}

-- From `Analysis/InnerProductSpace/PseudoAdjoint.lean`.

public section
open Module
namespace PseudoInnerProductSpace
variable {U : Type*} [AddCommGroup U] [Module ℝ U] [TopologicalSpace U]
  [IsTopologicalAddGroup U] [ContinuousSMul ℝ U] [T2Space U] [FiniteDimensional ℝ U]
  [PseudoInnerProductSpace ℝ U]
  {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [PseudoInnerProductSpace ℝ W]
@[expose] public section

/-- The adjoint `L^† : W → U` of a continuous linear map `L : U → W` between pseudo-inner
product spaces, `⟪L^† z, u⟫ = ⟪z, L u⟫`: the covector `⟪z, L ·⟫` raised by the inverse metric of
`U`. -/
noncomputable def adjoint (L : U →L[ℝ] W) : W →L[ℝ] U :=
  sharpL U ∘L ContinuousLinearMap.precomp ℝ L ∘L (pseudoInnerSL : W →L[ℝ] W →L[ℝ] ℝ)

end

theorem adjoint_apply (L : U →L[ℝ] W) (z : W) :
    adjoint L z = sharpL U ((pseudoInnerSL : W →L[ℝ] W →L[ℝ] ℝ) z ∘L L) :=
  rfl

/-- The defining identity of the adjoint, `⟪L^† z, u⟫ = ⟪z, L u⟫`. -/
@[simp]
theorem inner_adjoint_left (L : U →L[ℝ] W) (z : W) (u : U) :
    pseudoInner ℝ (adjoint L z) u = pseudoInner ℝ z (L u) := by
  rw [adjoint_apply, pseudoInner_sharpL_left]
  exact pseudoInnerSL_apply z (L u)

/-- An isometry is left-inverted by its adjoint, `L^† L = 1`. -/
@[simp]
theorem adjoint_apply_apply {L : U →L[ℝ] W} (hL : ∀ u v,
    pseudoInner ℝ (L u) (L v) = pseudoInner ℝ u v)
    (u : U) : adjoint L (L u) = u := by
  refine sub_eq_zero.mp (eq_zero_of_pseudoInner_eq_zero (𝕜 := ℝ) fun v ↦ ?_)
  rw [pseudoInner_sub_left, inner_adjoint_left, hL, sub_self]

variable [IsTopologicalAddGroup W]
@[expose] public section

/-- The normal part relative to `L`, `z ↦ z - L (L^† z)`; for an isometric `L` it is the
orthogonal projection onto `(L U)^⊥` (O'Neill's `nor`). -/
noncomputable def normalPart (L : U →L[ℝ] W) : W →L[ℝ] W :=
  ContinuousLinearMap.id ℝ W - L ∘L adjoint L

end

theorem normalPart_apply' (L : U →L[ℝ] W) (z : W) : normalPart L z = z - L (adjoint L z) :=
  rfl

variable {L : U →L[ℝ] W}

/-- The normal part kills the image of an isometry. -/
@[simp]
theorem normalPart_apply (hL : ∀ u v, pseudoInner ℝ (L u) (L v) = pseudoInner ℝ u v) (u : U) :
    normalPart L (L u) = 0 := by
  rw [normalPart_apply', adjoint_apply_apply hL, sub_self]

end PseudoInnerProductSpace
end

-- From `Topology/VectorBundle/Constructions.lean`.

public section
namespace Bundle
variable {B B' : Type*} (E : B → Type*) (f : B' → B)

instance Pullback.instAddCommGroup [∀ x : B, AddCommGroup (E x)] (x : B') :
    AddCommGroup ((f *ᵖ E) x) :=
  inferInstanceAs <| AddCommGroup (E (f x))

@[expose] instance Pullback.instIsTopologicalAddGroup [∀ x : B, TopologicalSpace (E x)]
    [∀ x : B, AddCommGroup (E x)] [∀ x : B, IsTopologicalAddGroup (E x)] (x : B') :
    IsTopologicalAddGroup ((f *ᵖ E) x) :=
  inferInstanceAs <| IsTopologicalAddGroup (E (f x))

@[expose] instance Pullback.instContinuousSMul {R : Type*} [Semiring R] [TopologicalSpace R]
    [∀ x : B, TopologicalSpace (E x)] [∀ x : B, AddCommMonoid (E x)] [∀ x : B, Module R (E x)]
    [∀ x : B, ContinuousSMul R (E x)] (x : B') :
    ContinuousSMul R ((f *ᵖ E) x) :=
  inferInstanceAs <| ContinuousSMul R (E (f x))

end Bundle
end

-- From `Geometry/Manifold/VectorBundle/Pullback.lean`.

public section
open Bundle
open scoped Manifold ContDiff
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M' → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ y : M', TopologicalSpace (V y)] [∀ y : M', Nonempty (V y)] [FiberBundle F V]
  {K : Type*} [FunLike K M M'] [ContinuousMapClass K M M']
  {n : ℕ∞ω} {f : K} {s : Set M} {x : M}

/-- A section of a pullback bundle is differentiable at a point iff its lift is. -/
theorem mdifferentiableAt_section_pullback_iff
    {σ : Π y : M, ((f : M → M') *ᵖ V) y} (hf : MDifferentiableAt I I' f x) :
    MDifferentiableAt I (I.prod 𝓘(𝕜, F)) (fun y ↦ TotalSpace.mk' F y (σ y)) x ↔
      MDifferentiableAt I (I'.prod 𝓘(𝕜, F))
        (fun y ↦ (⟨f y, σ y⟩ : TotalSpace F V)) x := by
  rw [mdifferentiableAt_section, mdifferentiableAt_totalSpace]
  exact ⟨fun h ↦ ⟨hf, h⟩, fun h ↦ h.2⟩

end

-- From `Geometry/Manifold/IntegralCurve/Basic.lean`.

public section
attribute [local instance high] NormedField.toNormedSpace
open Bundle NormedSpace Filter
open scoped Manifold ContDiff Topology
section Velocity
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The tangent lift of a curve, with its manifold derivative as fibre component. -/
@[expose] noncomputable def velocity (I : ModelWithCorners 𝕜 E H)
    (γ : 𝕜 → M) (t : 𝕜) : TangentBundle I M :=
  ⟨γ t, mfderiv 𝓘(𝕜) I γ t ((fromTangentSpace (𝕜 := 𝕜) t).symm 1)⟩

variable (I) in
/-- The tangent lift of a curve within a parameter set `s`, with the derivative within `s` as fibre
component. -/
@[expose] noncomputable def velocityWithin (γ : 𝕜 → M) (s : Set 𝕜) (t : 𝕜) : TangentBundle I M :=
  ⟨γ t, mfderivWithin 𝓘(𝕜) I γ s t ((fromTangentSpace (𝕜 := 𝕜) t).symm 1)⟩

end Velocity
section Piecewise
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I) in
/-- `γ` is *piecewise `C^n`* on `[a, b]`: continuous there, and `C^n` on every closed subinterval
whose interior avoids a finite set of breaks (O'Neill's piecewise smooth curve segments, at
regularity `n`). -/
@[expose] def IsPiecewiseContMDiffOn (n : ℕ∞ω) (γ : ℝ → M) (a b : ℝ) : Prop :=
  ContinuousOn γ (Set.Icc a b) ∧ ∃ S : Finset ℝ, ∀ c d, a ≤ c → d ≤ b →
    (∀ t ∈ S, t ∉ Set.Ioo c d) → ContMDiffOn 𝓘(ℝ) I n γ (Set.Icc c d)

end Piecewise
end

-- From `Topology/VectorBundle/Interior.lean`.

@[expose] public section
open Set Filter Bundle
open scoped Topology
namespace Bundle

/-- A point `z` of the source of a trivialization `e` is interior to `S` iff `e.symm` maps every
point near `e z` into `S`. -/
theorem Trivialization.mem_interior_iff {B F : Type*} [TopologicalSpace B] [TopologicalSpace F]
    {E : B → Type*} [TopologicalSpace (TotalSpace F E)] (e : Trivialization F (π F E))
    {S : Set (TotalSpace F E)} {z : TotalSpace F E} (hz : z ∈ e.source) :
    z ∈ interior S ↔ ∀ᶠ p in 𝓝 (e z), e.toOpenPartialHomeomorph.symm p ∈ S := by
  rw [mem_interior_iff_mem_nhds, ← e.toOpenPartialHomeomorph.symm_map_nhds_eq hz]
  exact Iff.rfl

variable {R : Type*} [NontriviallyNormedField R]
  {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace R F]
  {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module R (E x)]
  [TopologicalSpace (TotalSpace F E)]

/-- In a linear trivialization, fibrewise scaling is scaling of the fibre coordinate. -/
theorem Trivialization.apply_mk_smul (e : Trivialization F (π F E)) [e.IsLinear R]
    {v : TotalSpace F E} (hv : v ∈ e.source) (c : R) : (e ⟨v.1, c • v.2⟩).2 = c • (e v).2 := by
  have hb : v.1 ∈ e.baseSet := e.mem_source.1 hv
  have h₁ : e.linearMapAt R v.1 (c • v.2) = (e ⟨v.1, c • v.2⟩).2 := by
    rw [e.coe_linearMapAt_of_mem hb]
  have h₂ : e.linearMapAt R v.1 v.2 = (e v).2 := by
    rw [e.coe_linearMapAt_of_mem hb]
  rw [← h₁, ← h₂, map_smul]

variable [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle R F E]

variable (F E) in
/-- Fibrewise scaling is continuous on the total space of a vector bundle. -/
theorem continuous_fiberSMul (c : R) :
    Continuous fun v : TotalSpace F E ↦ (⟨v.1, c • v.2⟩ : TotalSpace F E) := by
  refine continuous_iff_continuousAt.2 fun v₀ ↦ (FiberBundle.continuousAt_totalSpace F _).2
    ⟨(FiberBundle.continuous_proj F E).continuousAt, ?_⟩
  have hsrc : (trivializationAt F E v₀.1).source ∈ 𝓝 v₀ :=
    (trivializationAt F E v₀.1).open_source.mem_nhds FiberBundle.mem_trivializationAt_proj_source
  refine ((continuous_const_smul c).continuousAt.comp (continuous_snd.continuousAt.comp
    ((trivializationAt F E v₀.1).toOpenPartialHomeomorph.continuousAt
      (mem_of_mem_nhds hsrc)))).congr ?_
  filter_upwards [hsrc] with v hv
  exact ((trivializationAt F E v₀.1).apply_mk_smul hv c).symm

/-- If the fibres of `S` are stable under scaling by `c ≠ 0`, so are those of its interior:
fibrewise scaling by `c` is a homeomorphism. -/
theorem mk_smul_mem_interior {S : Set (TotalSpace F E)} {c : R} (hc : c ≠ 0)
    (hS : ∀ (b : B) (v : E b), TotalSpace.mk' F b v ∈ S → TotalSpace.mk' F b (c • v) ∈ S)
    {b : B} {v : E b} (hv : TotalSpace.mk' F b v ∈ interior S) :
    TotalSpace.mk' F b (c • v) ∈ interior S := by
  have hsub : (fun w : TotalSpace F E ↦ (⟨w.1, c⁻¹ • w.2⟩ : TotalSpace F E)) ⁻¹' S ⊆ S :=
    fun w hw ↦ by simpa [smul_smul, mul_inv_cancel₀ hc] using hS _ _ hw
  refine interior_mono hsub (preimage_interior_subset_interior_preimage
    (continuous_fiberSMul F E c⁻¹) ?_)
  simpa [smul_smul, inv_mul_cancel₀ hc] using hv

include R in
/-- If the fibres of `S` are closed under addition, so are those of its interior. In a
trivialization near `b`, a point near `v + w` is a point near `v` plus the coordinate of `w`. -/
theorem mk_add_mem_interior {S : Set (TotalSpace F E)}
    (hS : ∀ (b : B) (v w : E b), TotalSpace.mk' F b v ∈ S → TotalSpace.mk' F b w ∈ S →
      TotalSpace.mk' F b (v + w) ∈ S)
    {b : B} {v w : E b} (hv : TotalSpace.mk' F b v ∈ interior S)
    (hw : TotalSpace.mk' F b w ∈ interior S) : TotalSpace.mk' F b (v + w) ∈ interior S := by
  set e := trivializationAt F E b
  have hb : b ∈ e.baseSet := mem_baseSet_trivializationAt F E b
  have hsrc : ∀ u : E b, TotalSpace.mk' F b u ∈ e.source := fun _ ↦ e.mem_source.2 hb
  have he : ∀ u : E b, e (TotalSpace.mk' F b u) = (b, e.linearMapAt R b u) := fun u ↦
    Prod.ext (e.coe_fst (hsrc u)) (by rw [e.coe_linearMapAt_of_mem hb])
  set a := e.linearMapAt R b w
  have hv' := (e.mem_interior_iff (hsrc v)).1 hv
  have hw' := (e.mem_interior_iff (hsrc w)).1 hw
  rw [he] at hv' hw'
  refine (e.mem_interior_iff (hsrc (v + w))).2 ?_
  rw [he, map_add]
  have h₁ : Tendsto (fun p : B × F ↦ (p.1, p.2 - a)) (𝓝 (b, e.linearMapAt R b v + a))
      (𝓝 (b, e.linearMapAt R b v)) :=
    (continuous_fst.prodMk (continuous_snd.sub continuous_const)).tendsto' _ _
      (Prod.ext rfl (add_sub_cancel_right (e.linearMapAt R b v) a))
  have h₂ : Tendsto (fun p : B × F ↦ (p.1, a)) (𝓝 (b, e.linearMapAt R b v + a)) (𝓝 (b, a)) :=
    (continuous_fst.prodMk continuous_const).tendsto _
  filter_upwards [h₁.eventually hv', h₂.eventually hw',
    (continuous_fst.tendsto _).eventually (e.open_baseSet.mem_nhds hb)] with p hp₁ hp₂ hp
  rw [← e.mk_symm hp] at hp₁ hp₂ ⊢
  have hsum : e.symm p.1 p.2 = e.symm p.1 (p.2 - a) + e.symm p.1 a := by
    rw [← e.symmₗ_apply (R := R) hp, ← e.symmₗ_apply (R := R) hp, ← e.symmₗ_apply (R := R) hp,
      ← map_add, sub_add_cancel]
  rw [hsum]
  exact hS _ _ _ hp₁ hp₂

end Bundle
end

-- From `Geometry/Manifold/Causality/Defs.lean`.

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff
namespace Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

/-- A *cone structure*: at every point a convex cone of (future-directed causal) tangent vectors not
containing `0`. -/
@[ext]
structure ConeStructure where
  /-- The future causal cone at `x`. -/
  cone : ∀ x : M, ConvexCone ℝ (TangentSpace I x)
  /-- Causal vectors are nonzero, so causal curves cannot pause. -/
  blunt : ∀ x : M, (cone x).Blunt

variable {I M}
namespace ConeStructure
variable (C : ConeStructure I M)

/-- The cone bundle: the tangent vectors that lie in the cone at their base point. -/
def totalSet : Set (TangentBundle I M) := {v | v.2 ∈ C.cone v.1}

section Regularity
variable [IsManifold I 1 M]

/-- The *timelike cone structure* of `C`: at `x`, the vectors `v` such that `(x, v)` is interior,
in the tangent bundle, to the cone bundle (Minguzzi, Definition 2.4 and p. 18). Its cones lie in
the open cones of `C`, and are those open cones when `C.interiorTotalSet` is open. -/
def timelike : ConeStructure I M where
  cone x :=
    { carrier := {v | (⟨x, v⟩ : TangentBundle I M) ∈ interior C.totalSet}
      smul_mem' := fun _ hc _ hv ↦ Bundle.mk_smul_mem_interior hc.ne'
        (fun _ _ h ↦ (C.cone _).smul_mem hc h) hv
      add_mem' := fun _ hv _ hw ↦ Bundle.mk_add_mem_interior (R := ℝ)
        (fun _ _ _ h h' ↦ (C.cone _).add_mem h h') hv hw }
  blunt x h := C.blunt x (interior_subset (s := C.totalSet) h)

end Regularity
end ConeStructure
end Manifold
section Curves
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I) in
/-- `γ` is *locally Lipschitz on* the parameter set `s`: near every parameter of `s` it stays in the
chart at its value and is Lipschitz there in that chart. For a curve in a normed space it is
Mathlib's `LocallyLipschitzOn`. -/
def IsLocallyLipschitzCurveOn (γ : ℝ → M) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, ∃ U ∈ 𝓝[s] t, ∃ K : NNReal,
    MapsTo γ U (extChartAt I (γ t)).source ∧ LipschitzOnWith K (extChartAt I (γ t) ∘ γ) U

/-- `γ` is *future inextendible in `D`* on `s`: it has no limit in `D` at the top of `s`. A curve
with a last parameter `b` and `γ b ∈ D` is not, and neither is a curve on the empty set. -/
def IsFutureInextendibleIn (D : Set M) (γ : ℝ → M) (s : Set ℝ) : Prop :=
  ∀ p ∈ D, ¬ Tendsto (fun t : s ↦ γ t) atTop (𝓝 p)

/-- `γ` is *past inextendible in `D`* on `s`: it has no limit in `D` at the bottom of `s`. -/
def IsPastInextendibleIn (D : Set M) (γ : ℝ → M) (s : Set ℝ) : Prop :=
  ∀ p ∈ D, ¬ Tendsto (fun t : s ↦ γ t) atBot (𝓝 p)

/-- `γ` is *future inextendible* on `s`: it has no future endpoint (O'Neill, Ch. 14). -/
abbrev IsFutureInextendibleOn (γ : ℝ → M) (s : Set ℝ) : Prop := IsFutureInextendibleIn univ γ s

/-- `γ` is *past inextendible* on `s`: it has no past endpoint. -/
abbrev IsPastInextendibleOn (γ : ℝ → M) (s : Set ℝ) : Prop := IsPastInextendibleIn univ γ s

variable (I) in
/-- `γ` is *piecewise `C^n` on `s` with one-sided velocities in `S`*: it is piecewise `C^n` on every
compact subinterval of `s`, and on every closed subinterval where it is `C^n` its velocity within
that subinterval lies in `S`. At a break both one-sided velocities therefore lie in `S`. -/
structure IsPiecewiseConeCurveOn (n : ℕ∞ω) (S : ∀ x : M, Set (TangentSpace I x)) (γ : ℝ → M)
    (s : Set ℝ) : Prop where
  ordConnected : s.OrdConnected
  isPiecewiseContMDiffOn : ∀ a b, Icc a b ⊆ s → IsPiecewiseContMDiffOn I n γ a b
  velocityWithin_mem : ∀ c d, c < d → Icc c d ⊆ s → ContMDiffOn 𝓘(ℝ) I n γ (Icc c d) →
    ∀ t ∈ Icc c d, (velocityWithin I γ (Icc c d) t).2 ∈ S (γ t)

namespace Manifold.ConeStructure
variable (C : ConeStructure I M)

/-- A *future-directed causal curve* on the interval `s` (closed, open, half-open or unbounded):
locally Lipschitz, with velocity within `s` in the cone at almost every parameter. One class serves
segments and inextendible curves. -/
structure IsCausalCurveOn (γ : ℝ → M) (s : Set ℝ) : Prop where
  ordConnected : s.OrdConnected
  isLocallyLipschitzCurveOn : IsLocallyLipschitzCurveOn I γ s
  ae_mem_cone : ∀ᵐ t ∂(volume.restrict s),
    MDifferentiableWithinAt 𝓘(ℝ) I γ s t ∧ (velocityWithin I γ s t).2 ∈ C.cone (γ t)

/-- O'Neill's `p < q` (Ch. 14, p. 402): a future causal curve runs from `p` to `q`. A causal loop
gives `p < p`, so this is not the strict order of the causal preorder. -/
def CausalPrec (p q : M) : Prop :=
  ∃ γ : ℝ → M, C.IsCausalCurveOn γ (Icc 0 1) ∧ γ 0 = p ∧ γ 1 = q

/-- The causal relation `J`, `p ≤ q`: the preorder generated by future causal curves. It is
O'Neill's `p = q ∨ p < q` by `causalLE_iff`. -/
def CausalLE (p q : M) : Prop := Relation.ReflTransGen C.CausalPrec p q

/-- The causal future `J⁺(A)`. -/
def causalFuture (A : Set M) : Set M := {q | ∃ p ∈ A, C.CausalLE p q}

/-- The causal past `J⁻(A)`. -/
def causalPast (A : Set M) : Set M := {p | ∃ q ∈ A, C.CausalLE p q}

section Timelike
variable [IsManifold I 1 M]

/-- A *future-directed timelike curve* on `s`: piecewise `C¹`, with every one-sided velocity
timelike, in the cones of `C.timelike` (O'Neill, Ch. 5, p. 146: no switch of cone at a break). -/
def IsTimelikeCurveOn (γ : ℝ → M) (s : Set ℝ) : Prop :=
  IsPiecewiseConeCurveOn I 1 (fun x ↦ (C.timelike.cone x : Set (TangentSpace I x))) γ s

end Timelike
end Manifold.ConeStructure
end Curves
end
end

-- From `Geometry/Manifold/Causality/Cauchy.lean`.

@[expose] public section
noncomputable section
open Set Filter
open TopologicalSpace
open scoped Topology Manifold ContDiff
namespace Manifold.ConeStructure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] (C : ConeStructure I M)

section Timelike
variable [IsManifold I 1 M]

/-- A *Cauchy hypersurface* (O'Neill, Definition 14.28): a set met at exactly one parameter by
every timelike curve without past or future endpoint. Parameter uniqueness, not point uniqueness:
a closed timelike curve through the set fails the test. -/
def IsCauchyHypersurface (S : Set M) : Prop :=
  ∀ γ : ℝ → M, ∀ s : Set ℝ, C.IsTimelikeCurveOn γ s → IsPastInextendibleOn γ s →
    IsFutureInextendibleOn γ s → ∃! t, t ∈ s ∧ γ t ∈ S

end Timelike
end Manifold.ConeStructure
end
end

-- From `Geometry/Manifold/Causality/TimeFunction.lean`.

@[expose] public section
open Set Filter
open scoped Manifold Topology
namespace Manifold.ConeStructure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {C : ConeStructure I M} {T : M → ℝ} {γ : ℝ → M} {s : Set ℝ} {p q : M}

variable (C) in
/-- A continuous real function strictly increasing on every genuine causal connector. -/
def IsTimeFunction (T : M → ℝ) : Prop :=
  Continuous T ∧ ∀ ⦃p q⦄, C.CausalPrec p q → T p < T q

variable (C) in
/-- Proper time relative to its image with its subspace topology. -/
def IsProperTimeFunction (T : M → ℝ) : Prop :=
  C.IsTimeFunction T ∧ IsProperMap (rangeFactorization T)

variable [IsManifold I 1 M]

variable (C) in
/-- Cauchy hypersurfaces at all attained values. -/
def HasCauchyLevels (T : M → ℝ) : Prop :=
  ∀ r ∈ range T, C.IsCauchyHypersurface (T ⁻¹' {r})

end Manifold.ConeStructure
end

-- From `Geometry/Manifold/ContMDiff/FiniteDimension.lean`.

public section
open Bundle Function Set NormedSpace ContinuousLinearMap
open scoped Manifold ContDiff Topology
section CLMApply
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  {n : ℕ∞ω} [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F₁] {Φ : M → F₁ →L[𝕜] F₂} {s : Set M} {x : M}

/-- A family of continuous linear maps out of a finite-dimensional space is `C^n` iff all its
evaluations are. In a chart this is `contDiffWithinAt_clm_apply`; continuity is detected by
the same finite-dimensional evaluation criterion. -/
theorem contMDiffWithinAt_clm_apply :
    ContMDiffWithinAt I 𝓘(𝕜, F₁ →L[𝕜] F₂) n Φ s x ↔
      ∀ w, ContMDiffWithinAt I 𝓘(𝕜, F₂) n (fun y ↦ Φ y w) s x := by
  refine ⟨fun h w ↦ h.clm_apply contMDiffWithinAt_const, fun h ↦ ?_⟩
  exact contMDiffWithinAt_iff.mpr
    ⟨continuousWithinAt_clm_apply.2 (fun w ↦ (h w).continuousWithinAt),
      contDiffWithinAt_clm_apply.2 (fun w ↦ (contMDiffWithinAt_iff.mp (h w)).2)⟩

/-- The `ContMDiffAt` form of `contMDiffWithinAt_clm_apply`. -/
theorem contMDiffAt_clm_apply :
    ContMDiffAt I 𝓘(𝕜, F₁ →L[𝕜] F₂) n Φ x ↔
      ∀ w, ContMDiffAt I 𝓘(𝕜, F₂) n (fun y ↦ Φ y w) x :=
  contMDiffWithinAt_clm_apply

end CLMApply
end

-- From `Geometry/Manifold/ContMDiff/NormedSpace.lean`.

public section
open Set ChartedSpace
open scoped Topology Manifold
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {s : Set M} {x : M} {n : WithTop ℕ∞}

/-- Pointwise inversion of a `C^n` family of continuous linear maps is `C^n` within a set, at a
point where the family is invertible. Only invertibility at the base point is assumed. This is the
manifold-parameter form of `ContDiffWithinAt.clm_inverse`. -/
theorem ContMDiffWithinAt.clm_inverse [CompleteSpace F] {A : M → F →L[𝕜] F'}
    (hA : ContMDiffWithinAt I 𝓘(𝕜, F →L[𝕜] F') n A s x) (hinv : (A x).IsInvertible) :
    ContMDiffWithinAt I 𝓘(𝕜, F' →L[𝕜] F) n (fun y ↦ ContinuousLinearMap.inverse (A y)) s x :=
  hinv.contDiffAt_map_inverse.comp_contMDiffWithinAt hA

end

-- From `Geometry/Manifold/IntegralCurve/Maximal.lean`.

@[expose] public noncomputable section
open Set Function Filter Metric
open scoped Manifold Topology ContDiff
variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {v : (x : M) → TangentSpace I x} {γ γ' : ℝ → M} {s : Set ℝ} {t₀ : ℝ}

/-- The domain of the maximal integral curve of `v` through `x`: the times reached by an integral
curve of `v` through `x` at time `0` on a preconnected set of times. Closed ends are allowed, so
the curve may run into the boundary of `M`. -/
def maximalIntegralCurveDomain (v : (x : M) → TangentSpace I x) (x : M) : Set ℝ :=
  {t | ∃ γ : ℝ → M, ∃ s : Set ℝ, IsPreconnected s ∧ 0 ∈ s ∧ t ∈ s ∧ γ 0 = x ∧
    IsMIntegralCurveOn γ v s}

open scoped Classical in
/-- The maximal integral curve of `v` through `x` at time `0`, and `x` off its domain. Integral
curves through `x` are unique for a `C¹` field on a Hausdorff manifold
(`eqOn_maximalIntegralCurve`), so it does not depend on the choices made in its definition. -/
def maximalIntegralCurve (v : (x : M) → TangentSpace I x) (x : M) (t : ℝ) : M :=
  if h : t ∈ maximalIntegralCurveDomain v x then h.choose t else x

open Manifold

end

-- From `Geometry/Manifold/VectorBundle/PseudoRiemannian.lean`.

@[expose] public section
open Bundle ContinuousLinearMap ENat Filter Module Set
open scoped Manifold Topology ContDiff

section Pairing
variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, PseudoInnerProductSpace ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {b : M → B} {v w : ∀ x, E (b x)} {s : Set M} {x : M}
section ContMDiff
variable [h : IsContMDiffPseudoRiemannianBundle IB n F E]

/-- The pairing of two `C^n` maps into the same fibres of a pseudo-Riemannian bundle is `C^n`. -/
lemma ContMDiffWithinAt.pseudoInner_bundle
    (hv : CMDiffAt[s] n (fun m ↦ (v m : TotalSpace F E)) x)
    (hw : CMDiffAt[s] n (fun m ↦ (w m : TotalSpace F E)) x) :
    CMDiffAt[s] n (fun m ↦ pseudoInner ℝ (v m) (w m)) x := by
  obtain ⟨g, hg, hgE⟩ := h.exists_contMDiff
  simp only [hgE]
  have hb : CMDiffAt[s] n b x := (contMDiffWithinAt_totalSpace_iff.mp hv).1
  have hgvw : ContMDiffWithinAt IM (IB.prod 𝓘(ℝ)) n
      (fun m ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial B ℝ) (b m) (g (b m) (v m) (w m))) s x :=
    ContMDiffWithinAt.clm_bundle_apply₂ (F₁ := F) (F₂ := F)
      (ContMDiffAt.comp_contMDiffWithinAt x hg.contMDiffAt hb) hv hw
  exact (contMDiffWithinAt_totalSpace_iff.mp hgvw).2

/-- The pairing of two `C^n` maps into the same fibres of a pseudo-Riemannian bundle is `C^n`. -/
lemma ContMDiffAt.pseudoInner_bundle
    (hv : CMDiffAt n (fun m ↦ (v m : TotalSpace F E)) x)
    (hw : CMDiffAt n (fun m ↦ (w m : TotalSpace F E)) x) :
    CMDiffAt n (fun m ↦ pseudoInner ℝ (v m) (w m)) x :=
  ContMDiffWithinAt.pseudoInner_bundle hv hw

/-- The pairing of two `C^n` maps into the same fibres of a pseudo-Riemannian bundle is `C^n`. -/
lemma ContMDiffOn.pseudoInner_bundle
    (hv : CMDiff[s] n (fun m ↦ (v m : TotalSpace F E)))
    (hw : CMDiff[s] n (fun m ↦ (w m : TotalSpace F E))) :
    CMDiff[s] n (fun m ↦ pseudoInner ℝ (v m) (w m)) :=
  fun x hx ↦ (hv x hx).pseudoInner_bundle (hw x hx)

end ContMDiff
end Pairing
end

-- From `Geometry/Manifold/PseudoRiemannian/Basic.lean`.

@[expose] public section
open Bundle Module
open scoped Manifold ContDiff

namespace PseudoRiemannian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]

variable (I) in
/-- The coindex of the metric at `x`: the largest dimension of a subspace of the tangent space on
which the metric is positive definite. It is `0` if the model is infinite-dimensional. -/
noncomputable def coindex (x : M) : ℕ := PseudoInnerProductSpace.coindex (TangentSpace I x)

end PseudoRiemannian

end

-- From `Topology/VectorBundle/Basic.lean`.

@[expose] public section
noncomputable section
open Bundle Set Topology
namespace ContinuousLinearMap
section Semilinear
variable {𝕜₁ 𝕜₂ 𝕜₃ B₁ B₂ B₃ F₁ F₂ F₃ : Type*}
  [NontriviallyNormedField 𝕜₁] [NontriviallyNormedField 𝕜₂] [NontriviallyNormedField 𝕜₃]
  {σ₁₂ : 𝕜₁ →+* 𝕜₂} {σ₂₃ : 𝕜₂ →+* 𝕜₃} {σ₁₃ : 𝕜₁ →+* 𝕜₃}
  [RingHomCompTriple σ₁₂ σ₂₃ σ₁₃]
  [TopologicalSpace B₁] [TopologicalSpace B₂] [TopologicalSpace B₃]
  {E₁ : B₁ → Type*} [∀ x, AddCommMonoid (E₁ x)] [∀ x, Module 𝕜₁ (E₁ x)]
  [NormedAddCommGroup F₁] [NormedSpace 𝕜₁ F₁]
  [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, TopologicalSpace (E₁ x)]
  [FiberBundle F₁ E₁] [VectorBundle 𝕜₁ F₁ E₁]
  {E₂ : B₂ → Type*} [∀ x, AddCommMonoid (E₂ x)] [∀ x, Module 𝕜₂ (E₂ x)]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜₂ F₂]
  [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, TopologicalSpace (E₂ x)]
  [FiberBundle F₂ E₂] [VectorBundle 𝕜₂ F₂ E₂]
  {E₃ : B₃ → Type*} [∀ x, AddCommMonoid (E₃ x)] [∀ x, Module 𝕜₃ (E₃ x)]
  [NormedAddCommGroup F₃] [NormedSpace 𝕜₃ F₃]
  [TopologicalSpace (TotalSpace F₃ E₃)] [∀ x, TopologicalSpace (E₃ x)]
  [FiberBundle F₃ E₃] [VectorBundle 𝕜₃ F₃ E₃]

/-- A map has zero coordinates outside the product of the two chart domains. -/
theorem inCoordinates_eq_zero_of_notMem {x₀ x : B₁} {y₀ y : B₂} (ϕ : E₁ x →SL[σ₁₂] E₂ y)
    (h : (x, y) ∉ (trivializationAt F₁ E₁ x₀).baseSet ×ˢ
      (trivializationAt F₂ E₂ y₀).baseSet) :
    inCoordinates F₁ E₁ F₂ E₂ x₀ x y₀ y ϕ = 0 := by
  ext v
  by_cases hx : x ∈ (trivializationAt F₁ E₁ x₀).baseSet
  · have hy : y ∉ (trivializationAt F₂ E₂ y₀).baseSet := fun hy ↦ h ⟨hx, hy⟩
    rw [inCoordinates, comp_apply, Trivialization.continuousLinearMapAt_apply,
      Trivialization.linearMapAt_def_of_notMem _ hy]
    rfl
  · rw [inCoordinates, comp_apply, comp_apply, Trivialization.symmL_apply_of_notMem _ hx,
      map_zero, map_zero, zero_apply]

end Semilinear
section Inverse
variable {B : Type*} [TopologicalSpace B] {B' : Type*} [TopologicalSpace B']
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  {E₁ : B → Type*} [∀ x, AddCommMonoid (E₁ x)] [∀ x, Module 𝕜 (E₁ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, TopologicalSpace (E₁ x)]
  [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  {E₂ : B' → Type*} [∀ x, AddCommMonoid (E₂ x)] [∀ x, Module 𝕜 (E₂ x)]
  [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, TopologicalSpace (E₂ x)]
  [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]

/-- On the two reference base sets the coordinate legs are equivalences. -/
theorem isInvertible_inCoordinates_iff {x₀ x : B} {y₀ y : B'} {ϕ : E₁ x →L[𝕜] E₂ y}
    (hx : x ∈ (trivializationAt F₁ E₁ x₀).baseSet)
    (hy : y ∈ (trivializationAt F₂ E₂ y₀).baseSet) :
    (inCoordinates F₁ E₁ F₂ E₂ x₀ x y₀ y ϕ).IsInvertible ↔ ϕ.IsInvertible := by
  rw [inCoordinates_eq hx hy, isInvertible_equiv_comp, isInvertible_comp_equiv]

/-- `ContinuousLinearMap.inverse` intertwines `ContinuousLinearMap.inCoordinates` in the two
directions. Invertibility of `ϕ` is not needed: on the base sets of the reference trivializations
the coordinate legs are invertible, and `inverse` reverses composition with an invertible map
whether or not the middle map is invertible. -/
theorem inCoordinates_inverse {x₀ x : B} {y₀ y : B'} (ϕ : E₁ x →L[𝕜] E₂ y)
    (hx : x ∈ (trivializationAt F₁ E₁ x₀).baseSet)
    (hy : y ∈ (trivializationAt F₂ E₂ y₀).baseSet) :
    inCoordinates F₂ E₂ F₁ E₁ y₀ y x₀ x (inverse ϕ) =
      inverse (inCoordinates F₁ E₁ F₂ E₂ x₀ x y₀ y ϕ) := by
  rw [inCoordinates_eq hy hx, inCoordinates_eq hx hy, inverse_equiv_comp, inverse_comp_equiv,
    ContinuousLinearEquiv.symm_symm, ContinuousLinearMap.comp_assoc]

/-- The inverse of the coordinate map equals the coordinate map of the inverse
everywhere. Off either chart domain both maps vanish, and `inverse 0 = 0`. -/
theorem inverse_inCoordinates {x₀ x : B} {y₀ y : B'} (ϕ : E₁ x →L[𝕜] E₂ y) :
    inverse (inCoordinates F₁ E₁ F₂ E₂ x₀ x y₀ y ϕ) =
      inCoordinates F₂ E₂ F₁ E₁ y₀ y x₀ x (inverse ϕ) := by
  by_cases h : (x, y) ∈ (trivializationAt F₁ E₁ x₀).baseSet ×ˢ
      (trivializationAt F₂ E₂ y₀).baseSet
  · exact (inCoordinates_inverse ϕ h.1 h.2).symm
  · rw [inCoordinates_eq_zero_of_notMem ϕ h, inverse_zero]
    symm
    exact inCoordinates_eq_zero_of_notMem _ (fun h' ↦ h ⟨h'.2, h'.1⟩)

end Inverse
end ContinuousLinearMap
end
end

-- From `Geometry/Manifold/VectorBundle/Hom.lean`.

public section
open Bundle Function Set NormedSpace ContinuousLinearMap
open scoped Manifold ContDiff Topology
namespace Bundle.Trivialization
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  {n : WithTop ℕ∞} [ContMDiffVectorBundle n F V I]

/-- The local frame of a trivialization is `C^n`: for a fixed model vector `w`, the section
`x ↦ e.symmL 𝕜 x w` is `C^n` on `e.baseSet`, since its coordinate in `e` is the constant `w`. -/
theorem contMDiffOn_symmL_const (e : Trivialization F (π F V)) [MemTrivializationAtlas e]
    (w : F) :
    ContMDiffOn I (I.prod 𝓘(𝕜, F)) n (fun x ↦ TotalSpace.mk' F x (e.symmL 𝕜 x w))
      e.baseSet := by
  refine (e.contMDiffOn_section_iff e.open_baseSet subset_rfl).mpr ?_
  refine (contMDiffOn_const (c := w)).congr fun x hx ↦ ?_
  rw [← continuousLinearMapAt_apply_of_mem (R := 𝕜) e hx, e.continuousLinearMapAt_symmL hx]

end Bundle.Trivialization
namespace Bundle.Trivialization
section HomBundle
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  {B : Type*} [TopologicalSpace B] {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB} [ChartedSpace HB B]
  {E₁ : B → Type*} [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, TopologicalSpace (E₁ x)]
  {E₂ : B → Type*} [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)]
  [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, TopologicalSpace (E₂ x)]
  [∀ x, IsTopologicalAddGroup (E₂ x)] [∀ x, ContinuousSMul 𝕜 (E₂ x)]
  [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁] [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
  {n : ℕ∞ω} [ContMDiffVectorBundle n F₁ E₁ IB] [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F₁]

/-- The values on a frame detect smoothness of a hom section on an open subset of the frame
domain: finite rank turns `C^n` values on the frame into a `C^n` map in coordinates. No regularity
of the target bundle is needed. -/
theorem contMDiffOn_hom_section_of_symmL_of_subset (e : Trivialization F₁ (π F₁ E₁))
    [MemTrivializationAtlas e] {t : Set B} (ht : IsOpen t) (hte : t ⊆ e.baseSet)
    (ϕ : ∀ x, E₁ x →L[𝕜] E₂ x)
    (h : ∀ w : F₁, ContMDiffOn IB (IB.prod 𝓘(𝕜, F₂)) n
      (fun x ↦ TotalSpace.mk' F₂ x (ϕ x (e.symmL 𝕜 x w))) t) :
    ContMDiffOn IB (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
      (fun x ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun x ↦ E₁ x →L[𝕜] E₂ x) x (ϕ x)) t := by
  intro x₀ hx₀t
  have hx₀ : x₀ ∈ e.baseSet := hte hx₀t
  refine ContMDiffAt.contMDiffWithinAt ?_
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  have ht₁ : x₀ ∈ (trivializationAt F₁ E₁ x₀).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt F₁ E₁ x₀
  have ht₂ : x₀ ∈ (trivializationAt F₂ E₂ x₀).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt F₂ E₂ x₀
  -- The readouts assemble into a `C^n` map into `F₁ →L[𝕜] F₂`.
  have hΨ : ContMDiffAt IB 𝓘(𝕜, F₁ →L[𝕜] F₂) n
      (fun x ↦ ((trivializationAt F₂ E₂ x₀).continuousLinearMapAt 𝕜 x).comp
        ((ϕ x).comp (e.symmL 𝕜 x))) x₀ := by
    rw [contMDiffAt_clm_apply]
    intro w
    have hσ := (h w).contMDiffAt (ht.mem_nhds hx₀t)
    rw [Bundle.contMDiffAt_section_iff] at hσ
    refine hσ.congr_of_eventuallyEq ?_
    filter_upwards [(trivializationAt F₂ E₂ x₀).open_baseSet.mem_nhds ht₂] with y hy
    exact (trivializationAt F₂ E₂ x₀).continuousLinearMapAt_apply_of_mem 𝕜 hy _
  -- Changing from `e` to the reference trivialization at `x₀` costs one coordinate change.
  have hc : ContMDiffAt IB 𝓘(𝕜, F₁ →L[𝕜] F₁) n
      (fun x ↦ ((trivializationAt F₁ E₁ x₀).coordChangeL 𝕜 e x : F₁ →L[𝕜] F₁)) x₀ :=
    (contMDiffOn_coordChangeL (trivializationAt F₁ E₁ x₀) e).contMDiffAt
      (((trivializationAt F₁ E₁ x₀).open_baseSet.inter e.open_baseSet).mem_nhds ⟨ht₁, hx₀⟩)
  refine (hΨ.clm_comp hc).congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt F₁ E₁ x₀).open_baseSet.mem_nhds ht₁,
    e.open_baseSet.mem_nhds hx₀] with y h1 h2
  have hsymm : (e.symmL 𝕜 y).comp
      ((trivializationAt F₁ E₁ x₀).coordChangeL 𝕜 e y : F₁ →L[𝕜] F₁)
      = (trivializationAt F₁ E₁ x₀).symmL 𝕜 y := by
    ext v
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearEquiv.coe_coe]
    -- The inverse frame identities apply only on the common base set.
    rw [(trivializationAt F₁ E₁ x₀).coordChangeL_apply e ⟨h1, h2⟩ v,
      ← e.continuousLinearMapAt_apply_of_mem 𝕜 h2, e.symmL_continuousLinearMapAt h2,
      (trivializationAt F₁ E₁ x₀).symmL_apply h1]
  rw [ContinuousLinearMap.inCoordinates, ← hsymm]
  simp only [← ContinuousLinearMap.comp_assoc]

end HomBundle
end Bundle.Trivialization
end

-- From `Geometry/Manifold/VectorBundle/CovariantDerivative/Trivialization.lean`.

public noncomputable section
open Bundle Function Set NormedSpace ContinuousLinearMap
open scoped Manifold ContDiff Topology
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x : M, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
  [FiberBundle F V]
namespace Bundle.Trivialization
variable [VectorBundle 𝕜 F V]

variable (I) in
/-- The *flat covariant derivative* of a trivialization `e`: differentiate the coordinates of a
section in `e`, then transport the result back into the fibre. -/
@[expose]
def flatCovariantDerivative (e : Trivialization F (π F V)) [e.IsLinear 𝕜]
    (σ : Π x : M, V x) (x : M) : TangentSpace I x →L[𝕜] V x :=
  e.symmL 𝕜 x ∘L mvfderiv I (fun y ↦ e.continuousLinearMapAt 𝕜 y (σ y)) x

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)] in
/-- The coordinates of a section in the trivialization at `x` are differentiable at `x` when the
section is, with no smoothness of the bundle. -/
theorem mdifferentiableAt_continuousLinearMapAt_trivializationAt {σ : Π x : M, V x} {x : M}
    (hσ : MDiffAt (T% σ) x) :
    MDiffAt (fun y ↦ (trivializationAt F V x).continuousLinearMapAt 𝕜 y (σ y)) x :=
  ((mdifferentiableAt_section I σ).1 hσ).congr_of_eventuallyEq (by
    filter_upwards [(trivializationAt F V x).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt F V x)] with y hy
    exact (trivializationAt F V x).continuousLinearMapAt_apply_of_mem 𝕜 hy (σ y))

/-- The flat derivative of `e` is a covariant derivative on any `s ⊆ e.baseSet` on which the
coordinates in `e` of a section differentiable at a point are differentiable there. -/
theorem isCovariantDerivativeOn_flatCovariantDerivative_of (e : Trivialization F (π F V))
    [MemTrivializationAtlas e] {s : Set M} (hs : s ⊆ e.baseSet)
    (he : ∀ {σ : Π x : M, V x} {x : M}, x ∈ s → MDiffAt (T% σ) x →
      MDiffAt (fun y ↦ e.continuousLinearMapAt 𝕜 y (σ y)) x) :
    IsCovariantDerivativeOn F (e.flatCovariantDerivative I) s where
  add {σ σ' x} hσ hσ' hx := by
    have key : (fun y ↦ e.continuousLinearMapAt 𝕜 y ((σ + σ') y))
        = (fun y ↦ e.continuousLinearMapAt 𝕜 y (σ y))
          + fun y ↦ e.continuousLinearMapAt 𝕜 y (σ' y) := by
      funext y; simp [map_add]
    simp only [flatCovariantDerivative, key, mvfderiv_add (he hx hσ) (he hx hσ')]
    ext v
    simp
  leibniz {σ g x} hσ hg hx := by
    have key : (fun y ↦ e.continuousLinearMapAt 𝕜 y ((g • σ) y))
        = g • fun y ↦ e.continuousLinearMapAt 𝕜 y (σ y) := by
      funext y; simp [map_smul]
    simp only [flatCovariantDerivative, key, mvfderiv_smul hg (he hx hσ)]
    ext v
    simp [map_smul, e.symmL_continuousLinearMapAt (hs hx),
      -Bundle.Trivialization.symmL_apply, -Bundle.Trivialization.continuousLinearMapAt_apply]

/-- The flat derivative of the trivialization at `x` is a covariant derivative at `x`, with no
smoothness of the bundle. -/
theorem isCovariantDerivativeOn_flatCovariantDerivative_trivializationAt (x : M) :
    IsCovariantDerivativeOn F ((trivializationAt F V x).flatCovariantDerivative I) {x} :=
  isCovariantDerivativeOn_flatCovariantDerivative_of _
    (singleton_subset_iff.2 (FiberBundle.mem_baseSet_trivializationAt F V x)) fun hx hσ => by
      obtain rfl := hx
      exact mdifferentiableAt_continuousLinearMapAt_trivializationAt hσ

section MDifferentiable
variable (e : Trivialization F (π F V)) [MemTrivializationAtlas e]
  [ContMDiffVectorBundle 1 F V I]

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)] in
/-- On the base set of `e`, the coordinates in `e` of a differentiable section are
differentiable. -/
theorem mdifferentiableAt_continuousLinearMapAt_section {σ : Π x : M, V x} {x : M}
    (hx : x ∈ e.baseSet) (hσ : MDiffAt (T% σ) x) :
    MDiffAt (fun y ↦ e.continuousLinearMapAt 𝕜 y (σ y)) x := by
  refine ((mdifferentiableAt_section_iff (E := V) I e σ hx).1 hσ).congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  exact e.continuousLinearMapAt_apply_of_mem 𝕜 hy (σ y)

/-- The flat covariant derivative of a trivialization `e` is a covariant derivative on
`e.baseSet`. -/
theorem isCovariantDerivativeOn_flatCovariantDerivative :
    IsCovariantDerivativeOn F (e.flatCovariantDerivative I) e.baseSet :=
  e.isCovariantDerivativeOn_flatCovariantDerivative_of subset_rfl fun hx hσ =>
    e.mdifferentiableAt_continuousLinearMapAt_section hx hσ

end MDifferentiable
end Bundle.Trivialization
end

-- From `Geometry/Manifold/VectorBundle/CovariantDerivative/LocalConnectionForm.lean`.

public noncomputable section
open Bundle Function Set
open scoped Manifold Topology
namespace CovariantDerivative
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x : M, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] [ContMDiffVectorBundle 1 F V I]
  {cov : (Π x : M, V x) → (Π x : M, TangentSpace I x →L[𝕜] V x)}

variable (I) in
/-- The *local connection form* of `∇` in a trivialization `e`: the difference between `∇` and
the flat covariant derivative of `e` on its base set, as a one-form valued in the endomorphisms
of `V`. It is `0` off `e.baseSet`. -/
@[expose]
def localConnectionForm (e : Trivialization F (π F V)) [MemTrivializationAtlas e]
    (hcov : IsCovariantDerivativeOn F cov e.baseSet) (x : M) :
    V x →L[𝕜] TangentSpace I x →L[𝕜] V x :=
  hcov.difference (e.isCovariantDerivativeOn_flatCovariantDerivative (I := I)) x

end CovariantDerivative
end

-- From `Geometry/Manifold/VectorBundle/PseudoRiemannian/Flat.lean`.

@[expose] public section
open Bundle ContinuousLinearMap ENat Filter Module Set
open scoped Manifold Bundle Topology ContDiff
namespace Bundle

section Flat
variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, PseudoInnerProductSpace ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [h : IsContMDiffPseudoRiemannianBundle IB n F E]
  {b : M → B} {v : ∀ x, E (b x)} {s : Set M} {x : M}

variable (IB n F E) in
/-- Index lowering is a smooth section of `Hom(E, E⋆)`. -/
lemma contMDiff_pseudoInnerSL :
    ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun z : B ↦ E z →L[ℝ] E z →L[ℝ] ℝ) y
        (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := E y))) := by
  obtain ⟨g, g_smooth, hg⟩ := h.exists_contMDiff
  have hEq : ∀ y : B, PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := (E y)) = g y :=
    fun y ↦ by
    ext w w'; rw [PseudoInnerProductSpace.pseudoInnerSL_apply]; exact hg y w w'
  simpa only [hEq] using g_smooth

end Flat
end Bundle
end

-- From `Geometry/Manifold/VectorBundle/HomInverse.lean`.

public section
open Bundle Set ContinuousLinearMap Filter
open scoped Manifold Topology
variable {𝕜 B F₁ F₂ M : Type*} {n : WithTop ℕ∞}
  {E₁ : B → Type*} {E₂ : B → Type*} [NontriviallyNormedField 𝕜]
  [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)] [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, TopologicalSpace (E₁ x)] [∀ x, AddCommGroup (E₂ x)]
  [∀ x, Module 𝕜 (E₂ x)] [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, TopologicalSpace (E₂ x)]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners 𝕜 EM HM}
  [TopologicalSpace M] [ChartedSpace HM M]
  [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁] [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
  [∀ x, IsTopologicalAddGroup (E₁ x)] [∀ x, ContinuousSMul 𝕜 (E₁ x)]
  [∀ x, IsTopologicalAddGroup (E₂ x)] [∀ x, ContinuousSMul 𝕜 (E₂ x)]
  {b : M → B} {φ : ∀ x, E₁ (b x) →L[𝕜] E₂ (b x)} {s : Set M} {x₀ : M}

/-- Pointwise inversion of a `C^n` fibrewise family of continuous linear maps is `C^n` within a
set, at a point where the family is invertible. -/
theorem ContMDiffWithinAt.clm_bundle_inverse [CompleteSpace F₁]
    (hφ : ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
      (fun x ↦ TotalSpace.mk' (E := fun y ↦ E₁ y →L[𝕜] E₂ y) (F₁ →L[𝕜] F₂) (b x) (φ x)) s x₀)
    (hinv : (φ x₀).IsInvertible) :
    ContMDiffWithinAt IM (IB.prod 𝓘(𝕜, F₂ →L[𝕜] F₁)) n
      (fun x ↦ TotalSpace.mk' (E := fun y ↦ E₂ y →L[𝕜] E₁ y) (F₂ →L[𝕜] F₁) (b x)
        (inverse (φ x))) s x₀ := by
  obtain ⟨hb, hrep⟩ := (contMDiffWithinAt_hom_bundle _).mp hφ
  refine (contMDiffWithinAt_hom_bundle _).mpr ⟨hb, ?_⟩
  rw [← funext fun x ↦ inverse_inCoordinates (x₀ := b x₀) (y₀ := b x₀) (φ x)]
  exact hrep.clm_inverse ((isInvertible_inCoordinates_iff
    (FiberBundle.mem_baseSet_trivializationAt' _) (FiberBundle.mem_baseSet_trivializationAt' _)).2
    hinv)

/-- Pointwise inversion of a `C^n` fibrewise family of continuous linear maps, invertible at the
base point, is `C^n` at that point. -/
theorem ContMDiffAt.clm_bundle_inverse [CompleteSpace F₁]
    (hφ : ContMDiffAt IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
      (fun x ↦ TotalSpace.mk' (E := fun y ↦ E₁ y →L[𝕜] E₂ y) (F₁ →L[𝕜] F₂) (b x) (φ x)) x₀)
    (hinv : (φ x₀).IsInvertible) :
    ContMDiffAt IM (IB.prod 𝓘(𝕜, F₂ →L[𝕜] F₁)) n
      (fun x ↦ TotalSpace.mk' (E := fun y ↦ E₂ y →L[𝕜] E₁ y) (F₂ →L[𝕜] F₁) (b x)
        (inverse (φ x))) x₀ := by
  rw [← contMDiffWithinAt_univ] at hφ ⊢
  exact hφ.clm_bundle_inverse hinv

variable (ψ : ∀ x : B, E₁ x ≃L[𝕜] E₂ x) {t : Set B} {y₀ : B}

/-- A `C^n` bundle map that is fibrewise a continuous linear equivalence has a `C^n` inverse. -/
theorem ContMDiffAt.clm_bundle_symm [CompleteSpace F₁]
    (hψ : ContMDiffAt IB (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
      (fun x ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun y ↦ E₁ y →L[𝕜] E₂ y) x (ψ x)) y₀) :
    ContMDiffAt IB (IB.prod 𝓘(𝕜, F₂ →L[𝕜] F₁)) n
      (fun x ↦ TotalSpace.mk' (F₂ →L[𝕜] F₁) (E := fun y ↦ E₂ y →L[𝕜] E₁ y) x (ψ x).symm) y₀ := by
  simpa [inverse_equiv] using hψ.clm_bundle_inverse (b := id) (isInvertible_equiv (f := ψ y₀))

/-- A `C^n` bundle map that is fibrewise a continuous linear equivalence has a `C^n` inverse. -/
theorem ContMDiff.clm_bundle_symm [CompleteSpace F₁]
    (hψ : ContMDiff IB (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
      (fun x ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun y ↦ E₁ y →L[𝕜] E₂ y) x (ψ x))) :
    ContMDiff IB (IB.prod 𝓘(𝕜, F₂ →L[𝕜] F₁)) n
      (fun x ↦ TotalSpace.mk' (F₂ →L[𝕜] F₁) (E := fun y ↦ E₂ y →L[𝕜] E₁ y) x (ψ x).symm) :=
  fun y ↦ ContMDiffAt.clm_bundle_symm ψ (hψ y)

end

-- From `Geometry/Manifold/VectorBundle/PseudoRiemannian/Sharp.lean`.

@[expose] public section
open Bundle ContinuousLinearMap ENat Filter Module Set
open scoped Manifold Bundle Topology ContDiff
namespace Bundle

section Sharp
variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]
  [∀ x, T2Space (E x)] [∀ x, FiniteDimensional ℝ (E x)]
  [∀ x, PseudoInnerProductSpace ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E]

variable (IB n F E) in
/-- Index raising is a smooth section of `Hom(E⋆, E)`.

This is `ContMDiff.clm_bundle_symm` applied to `♭ = ♯⁻¹`: no metric-specific argument is involved,
only that inverting a smooth fibrewise isomorphism is smooth. -/
lemma contMDiff_sharpL [h : IsContMDiffPseudoRiemannianBundle IB n F E] :
    ContMDiff IB (IB.prod 𝓘(ℝ, (F →L[ℝ] ℝ) →L[ℝ] F)) n
      (fun y ↦ TotalSpace.mk' ((F →L[ℝ] ℝ) →L[ℝ] F)
        (E := fun z : B ↦ (E z →L[ℝ] ℝ) →L[ℝ] E z) y
        (PseudoInnerProductSpace.sharpL (E y))) := by
  refine ContMDiff.clm_bundle_symm (fun y ↦ (PseudoInnerProductSpace.sharpEquiv (E y)).symm) ?_
  have hEq : ∀ y : B,
      (((PseudoInnerProductSpace.sharpEquiv (E y)).symm : E y ≃L[ℝ] (E y →L[ℝ] ℝ)) :
        E y →L[ℝ] (E y →L[ℝ] ℝ)) = PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (E := (E y)) :=
    fun _ ↦ rfl
  simpa only [hEq] using contMDiff_pseudoInnerSL IB n F E

variable
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {b : M → B} {η : ∀ x, E (b x) →L[ℝ] ℝ} {s : Set M} {x : M}

/-- Index raising sends smooth covector fields to smooth vector fields. -/
lemma _root_.ContMDiffWithinAt.sharpL_bundle [IsContMDiffPseudoRiemannianBundle IB n F E]
    (hη : ContMDiffWithinAt IM (IB.prod 𝓘(ℝ, F →L[ℝ] ℝ)) n
      (fun m ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun y : B ↦ E y →L[ℝ] ℝ) (b m) (η m)) s x) :
    ContMDiffWithinAt IM (IB.prod 𝓘(ℝ, F)) n
      (fun m ↦ TotalSpace.mk' F (b m) (PseudoInnerProductSpace.sharpL (E (b m)) (η m))) s x := by
  have hb : ContMDiffWithinAt IM IB n b s x :=
    (contMDiffWithinAt_totalSpace_iff.mp hη).1
  exact ContMDiffWithinAt.clm_bundle_apply (F₁ := F →L[ℝ] ℝ) (F₂ := F)
    (E₁ := fun y : B ↦ E y →L[ℝ] ℝ) (E₂ := E)
    (ContMDiffAt.comp_contMDiffWithinAt x (contMDiff_sharpL IB n F E).contMDiffAt hb) hη

/-- Index raising sends smooth covector fields to smooth vector fields. -/
lemma _root_.ContMDiffOn.sharpL_bundle [IsContMDiffPseudoRiemannianBundle IB n F E]
    (hη : ContMDiffOn IM (IB.prod 𝓘(ℝ, F →L[ℝ] ℝ)) n
      (fun m ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun y : B ↦ E y →L[ℝ] ℝ) (b m) (η m)) s) :
    ContMDiffOn IM (IB.prod 𝓘(ℝ, F)) n
      (fun m ↦ TotalSpace.mk' F (b m) (PseudoInnerProductSpace.sharpL (E (b m)) (η m))) s :=
  fun x hx ↦ (hη x hx).sharpL_bundle

end Sharp
end Bundle
end

run_cmd Lean.modifyEnv fun env ↦ Lean.Meta.auxLemmasExt.setState env {}

-- From `Geometry/Manifold/VectorBundle/CovariantDerivative/Pullback.lean`.

public noncomputable section
open Bundle Set FiberBundle
open scoped Manifold ContDiff
namespace CovariantDerivative
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M' → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ y, AddCommGroup (V y)] [∀ y, Module 𝕜 (V y)]
  [∀ y, TopologicalSpace (V y)] [∀ y, IsTopologicalAddGroup (V y)]
  [∀ y, ContinuousSMul 𝕜 (V y)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] [ContMDiffVectorBundle 1 F V I']

/-- The *pullback* of a connection along a `C¹` map, a connection on the pullback bundle. -/
@[expose]
def pullback (cov : CovariantDerivative I' F V) (f : C^1⟮I, M; I', M'⟯) :
    CovariantDerivative I F ((f : M → M') *ᵖ V) where
  toFun σ x :=
    let A : TangentSpace I x →L[𝕜] ((f : M → M') *ᵖ V) x :=
      (localConnectionForm I' (trivializationAt F V (f x))
        cov.isCovariantDerivativeOn (f x) (σ x)).comp (mfderiv I I' f x)
    (trivializationAt F ((f : M → M') *ᵖ V) x).flatCovariantDerivative I σ x + A
  isCovariantDerivativeOnUniv := by
    constructor
    · intro σ τ x hσ hτ _
      have hflat :=
        Bundle.Trivialization.isCovariantDerivativeOn_flatCovariantDerivative_trivializationAt
          x |>.add hσ hτ (mem_singleton x)
      have hform := map_add (localConnectionForm I' (trivializationAt F V (f x))
        cov.isCovariantDerivativeOn (f x)) (σ x) (τ x)
      refine (congrArg₂ (fun (a : TangentSpace I x →L[𝕜] V (f x)) b ↦
        a + b.comp (mfderiv I I' f x)) hflat hform).trans ?_
      rw [ContinuousLinearMap.add_comp]
      exact add_add_add_comm _ _ _ _
    · intro σ g x hσ hg _
      have hflat :=
        Bundle.Trivialization.isCovariantDerivativeOn_flatCovariantDerivative_trivializationAt
          x |>.leibniz hσ hg (mem_singleton x)
      have hform := map_smul (localConnectionForm I' (trivializationAt F V (f x))
        cov.isCovariantDerivativeOn (f x)) (g x) (σ x)
      refine (congrArg₂ (fun (a : TangentSpace I x →L[𝕜] V (f x)) b ↦
        a + b.comp (mfderiv I I' f x)) hflat hform).trans ?_
      rw [ContinuousLinearMap.smul_comp]
      let v : V (f x) := σ x
      exact (add_right_comm _ _ _).trans
        (congrArg (· + (mvfderiv I g x).smulRight v) (smul_add _ _ _).symm)

end CovariantDerivative
end

-- From `Geometry/Manifold/VectorBundle/CovariantDerivative/LeviCivita.lean`.

section
open Bundle FiberBundle Function NormedSpace PseudoInnerProductSpace VectorField
open scoped Manifold ContDiff
variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
variable
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  {X X' X'' Y Y' Y'' Z Z' : Π x : M, TangentSpace I x}
variable (cov cov' : CovariantDerivative I E (TangentSpace I : M → Type _))
/-- Local notation for a covariant derivative on a vector bundle acting on a vector field and a
section. -/
local syntax:max "∇" term:arg term:arg : term
local macro_rules | `(∇ $X $σ) => `(fun (x : M) ↦ cov $σ x ($X x))
local syntax:max "∇'" term:arg term:arg : term
local macro_rules | `(∇' $X $σ) => `(fun (x : M) ↦ cov' $σ x ($X x))
variable [IsContMDiffPseudoRiemannianBundle I 1 E (fun (x : M) ↦ TangentSpace I x)]
local notation "⟪" X ", " Y "⟫" => fun x ↦ pseudoInner ℝ (X x) (Y x)
namespace CovariantDerivative
variable {x : M}
variable [FiniteDimensional ℝ E]
section existence

public theorem pseudoLeviCivitaConnection_apply_inner
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    pseudoInner ℝ (pseudoLeviCivitaConnection I M Y x (X x)) (Z x) =
      (d% ⟪Y, Z⟫ x (X x) + d% ⟪Z, X⟫ x (Y x) - d% ⟪X, Y⟫ x (Z x)
      - ⟪Y, VectorField.mlieBracket I X Z⟫ x
      - ⟪Z, VectorField.mlieBracket I Y X⟫ x
      + ⟪X, VectorField.mlieBracket I Z Y⟫ x) / 2 := by
  simp only [pseudoLeviCivitaConnection, leviCivitaAux, dite_eq_left hY]
  simp [leviCivitaAuxOfMDiffAt, TensorialAt.mkHom₂_apply _ _ hX hZ, leviCivitaAuxInner]

end existence
end CovariantDerivative
end

-- From `Geometry/Manifold/VectorBundle/PseudoRiemannianFrame.lean`.

public section
open Bundle Set
open scoped Manifold ContDiff Topology
namespace Bundle.Trivialization
variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]
  [∀ x, PseudoInnerProductSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  {n : ℕ∞ω} [ContMDiffVectorBundle n F E IB]
  [IsContMDiffPseudoRiemannianBundle IB n F E]

/-- Metric pairings with the frame detect smoothness on an open subset of a frame domain.
Nondegeneracy suffices: the inverse metric recovers the section from its metric dual. -/
theorem contMDiffOn_section_iff_inner_symmL_of_subset (e : Trivialization F (π F E))
    [MemTrivializationAtlas e] {s : Set B} (hs : IsOpen s) (hse : s ⊆ e.baseSet)
    (V : ∀ x, E x) :
    ContMDiffOn IB (IB.prod 𝓘(ℝ, F)) n (fun x ↦ TotalSpace.mk' F x (V x)) s ↔
      ∀ w : F, ContMDiffOn IB 𝓘(ℝ, ℝ) n
        (fun x ↦ pseudoInner ℝ (V x) (e.symmL ℝ x w)) s := by
  refine ⟨fun h w ↦ h.pseudoInner_bundle ((e.contMDiffOn_symmL_const w).mono hse), fun h ↦ ?_⟩
  have : ∀ x, T2Space (E x) := fun x ↦ FiberBundle.t2Space F E x
  have : ∀ x, FiniteDimensional ℝ (E x) := fun x ↦ VectorBundle.finiteDimensional ℝ F E x
  have hflat : ContMDiffOn IB (IB.prod 𝓘(ℝ, F →L[ℝ] ℝ)) n
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ E x →L[ℝ] ℝ) x
        (PseudoInnerProductSpace.pseudoInnerSL (𝕜 := ℝ) (V x))) s := by
    refine e.contMDiffOn_hom_section_of_symmL_of_subset (F₂ := ℝ)
      (E₂ := Bundle.Trivial B ℝ) hs hse _ fun w x hx ↦ ?_
    rw [Bundle.contMDiffWithinAt_totalSpace_iff]
    exact ⟨contMDiffWithinAt_id, by
      simpa [PseudoInnerProductSpace.pseudoInnerSL_apply] using h w x hx⟩
  simpa only [PseudoInnerProductSpace.sharpL_pseudoInnerSL] using hflat.sharpL_bundle

end Bundle.Trivialization
end

run_cmd Lean.modifyEnv fun env ↦ Lean.Meta.auxLemmasExt.setState env {}

-- From `Geometry/Manifold/VectorBundle/CovariantDerivative/Lift.lean`.

public noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Topology
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
section Bundle
variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x : M, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
local notation "TV" => TangentSpace (I.prod 𝓘(𝕜, F)) (M := TotalSpace F V)
variable [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
namespace CovariantDerivative
variable (cov : CovariantDerivative I F V)

/-- The *horizontal lift* at `v` of a base vector for `∇`, in the chart at `v`: `u ↦ (u, -∇_u s)`,
where `s` is the section through `v` constant in the trivialization at `π v`. -/
@[expose] def horizontalLift (v : TotalSpace F V) : TangentSpace I v.proj →L[𝕜] TV v :=
  (ContinuousLinearMap.id 𝕜 (TangentSpace I v.proj)).prod
    (-((trivializationAt F V v.proj).continuousLinearMapAt 𝕜 v.proj ∘L
      cov (fun y => (trivializationAt F V v.proj).symmL 𝕜 y (trivializationAt F V v.proj v).2)
        v.proj))

end CovariantDerivative
end Bundle
end

-- From `Geometry/Manifold/VectorBundle/CovariantDerivative/Spray.lean`.

public section
open Bundle Filter Set NormedSpace
open scoped Manifold ContDiff Topology
namespace CovariantDerivative
section General
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

/-- The *geodesic spray* of a connection on `TM`: the horizontal lift of `v` at `v`. -/
@[expose] noncomputable def geodesicSpray (v : TangentBundle I M) : TangentSpace I.tangent v :=
  cov.horizontalLift v v.2

end General
end CovariantDerivative
end

-- From `Geometry/Manifold/VectorBundle/CovariantDerivative/LeviCivitaSmooth.lean`.

public section
open Bundle Set VectorField
open scoped Manifold ContDiff Topology
section Pairing
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  {m : ℕ∞ω} [IsContMDiffPseudoRiemannianBundle I m E (TangentSpace I : M → Type _)]
  {Y Z : ∀ x : M, TangentSpace I x} {x : M}

/-- The metric pairing of two vector fields `C^m` at `x` is `C^m` at `x`:
`ContMDiffAt.pseudoInner_bundle` for the tangent bundle, whose fibres unification would otherwise
take for those of a trivial bundle. -/
theorem ContMDiffAt.inner_tangentSpace
    (hY : ContMDiffAt I (I.prod 𝓘(ℝ, E)) m (T% Y) x)
    (hZ : ContMDiffAt I (I.prod 𝓘(ℝ, E)) m (T% Z) x) :
    ContMDiffAt I 𝓘(ℝ, ℝ) m (fun y ↦ pseudoInner ℝ (Y y) (Z y)) x :=
  ContMDiffAt.pseudoInner_bundle (F := E) (E := TangentSpace I) (b := id) hY hZ

end Pairing
namespace CovariantDerivative
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {n : ℕ∞ω} [IsManifold I (n + 2) M]
  [IsContMDiffPseudoRiemannianBundle I (n + 1) E (TangentSpace I : M → Type _)]

/-- On an open set where `X`, `Y`, `Z` are `C^{n+1}`, the pairing `⟪∇_X Y, Z⟫` is `C^n`, by the
Koszul formula. -/
theorem contMDiffOn_pseudoLeviCivitaConnection_apply_inner {s : Set M} (hs : IsOpen s)
    {X Y Z : ∀ x : M, TangentSpace I x}
    (hX : ContMDiffOn I (I.prod 𝓘(ℝ, E)) (n + 1) (T% X) s)
    (hY : ContMDiffOn I (I.prod 𝓘(ℝ, E)) (n + 1) (T% Y) s)
    (hZ : ContMDiffOn I (I.prod 𝓘(ℝ, E)) (n + 1) (T% Z) s) :
    ContMDiffOn I 𝓘(ℝ, ℝ) n
      (fun x ↦ pseudoInner ℝ (pseudoLeviCivitaConnection I M Y x (X x)) (Z x)) s := by
  have : IsManifold I (n + 1 + 1) M := by
    rw [add_assoc, one_add_one_eq_two]
    infer_instance
  have : IsContMDiffPseudoRiemannianBundle I n E (TangentSpace I : M → Type _) :=
    IsContMDiffPseudoRiemannianBundle.of_le (n := n + 1) le_self_add
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  intro x hx
  refine ContMDiffAt.contMDiffWithinAt ?_
  have hXx := hX.contMDiffAt (hs.mem_nhds hx)
  have hYx := hY.contMDiffAt (hs.mem_nhds hx)
  have hZx := hZ.contMDiffAt (hs.mem_nhds hx)
  have hX' := hXx.of_le (le_self_add : n ≤ n + 1)
  have hY' := hYx.of_le (le_self_add : n ≤ n + 1)
  have hZ' := hZx.of_le (le_self_add : n ≤ n + 1)
  have hbr : ∀ {U V : ∀ x : M, TangentSpace I x},
      ContMDiffAt I (I.prod 𝓘(ℝ, E)) (n + 1) (T% U) x →
      ContMDiffAt I (I.prod 𝓘(ℝ, E)) (n + 1) (T% V) x →
      ContMDiffAt I (I.prod 𝓘(ℝ, E)) n (T% (mlieBracket I U V)) x := by
    intro U V hU hV
    have h := ContMDiffWithinAt.mlieBracketWithin_vectorField (I := I) (U := U) (V := V)
      (s := univ) (m := n) (x := x) (contMDiffWithinAt_univ.2 hU)
      (contMDiffWithinAt_univ.2 hV) uniqueMDiffOn_univ (mem_univ x) (by simp)
    rw [mlieBracketWithin_univ] at h
    exact contMDiffWithinAt_univ.1 h
  have h1 := (hYx.inner_tangentSpace hZx).mvfderiv hX' le_rfl
  have h2 := (hZx.inner_tangentSpace hXx).mvfderiv hY' le_rfl
  have h3 := (hXx.inner_tangentSpace hYx).mvfderiv hZ' le_rfl
  have h4 := hY'.inner_tangentSpace (hbr hXx hZx)
  have h5 := hZ'.inner_tangentSpace (hbr hYx hXx)
  have h6 := hX'.inner_tangentSpace (hbr hZx hYx)
  have hK := ((((h1.add h2).sub h3).sub h4).sub h5).add h6
  refine (hK.div_const 2).congr_of_eventuallyEq ?_
  filter_upwards [hs.mem_nhds hx] with y hy
  exact pseudoLeviCivitaConnection_apply_inner I
    ((hX.contMDiffAt (hs.mem_nhds hy)).mdifferentiableAt (by simp))
    ((hY.contMDiffAt (hs.mem_nhds hy)).mdifferentiableAt (by simp))
    ((hZ.contMDiffAt (hs.mem_nhds hy)).mdifferentiableAt (by simp))

/-- A `C^{n+1}` metric has a Levi-Civita connection that is `C^n` on every open set. -/
theorem contMDiffCovariantDerivativeOn_pseudoLeviCivitaConnection {s : Set M} (hs : IsOpen s) :
    ContMDiffCovariantDerivativeOn E n (pseudoLeviCivitaConnection I M).toFun s where
  contMDiff {σ} hσ := by
    have : IsManifold I (n + 1 + 1) M := by
      rw [add_assoc, one_add_one_eq_two]
      infer_instance
    have : ContMDiffVectorBundle (n + 1) E (TangentSpace I : M → Type _) I :=
      TangentBundle.contMDiffVectorBundle
    have : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
      ContMDiffVectorBundle.of_le (n := n + 1) le_self_add
    have : IsContMDiffPseudoRiemannianBundle I n E (TangentSpace I : M → Type _) :=
      IsContMDiffPseudoRiemannianBundle.of_le (n := n + 1) le_self_add
    intro x hx
    let e := trivializationAt E (TangentSpace I : M → Type _) x
    have ht : IsOpen (s ∩ e.baseSet) := hs.inter e.open_baseSet
    have hconn : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
        (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y) y
          (pseudoLeviCivitaConnection I M σ y)) (s ∩ e.baseSet) := by
      refine e.contMDiffOn_hom_section_of_symmL_of_subset ht inter_subset_right _ fun w ↦ ?_
      rw [e.contMDiffOn_section_iff_inner_symmL_of_subset ht inter_subset_right]
      intro w'
      exact contMDiffOn_pseudoLeviCivitaConnection_apply_inner ht
        ((e.contMDiffOn_symmL_const w).mono inter_subset_right)
        (hσ.mono inter_subset_left)
        ((e.contMDiffOn_symmL_const w').mono inter_subset_right)
    exact (hconn.contMDiffAt (ht.mem_nhds
      ⟨hx, FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x⟩)).contMDiffWithinAt

variable (I M) in
/-- The Levi-Civita connection of a `C^{n+1}` metric on a `C^{n+2}` manifold is `C^n`, for every
`n` including `∞` and `ω`. -/
theorem contMDiffCovariantDerivative_pseudoLeviCivitaConnection :
    ContMDiffCovariantDerivative (pseudoLeviCivitaConnection I M) n :=
  ⟨contMDiffCovariantDerivativeOn_pseudoLeviCivitaConnection isOpen_univ⟩

end CovariantDerivative
section InfiniteRegularity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]

/-- The Levi-Civita connection of a `C²` metric on a `C³` manifold is `C¹`. -/
instance CovariantDerivative.instContMDiffCovariantDerivativePseudoLeviCivitaConnectionOne
    [IsManifold I 3 M] [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)] :
    ContMDiffCovariantDerivative (pseudoLeviCivitaConnection I M) 1 := by
  have : IsManifold I (1 + 2) M := by norm_num; infer_instance
  have : IsContMDiffPseudoRiemannianBundle I (1 + 1) E (TangentSpace I : M → Type _) := by
    norm_num; infer_instance
  exact contMDiffCovariantDerivative_pseudoLeviCivitaConnection I M

end InfiniteRegularity
end

-- From `Geometry/Manifold/PseudoRiemannian/NullConvergence.lean`.

public section
open Bundle FiberBundle Filter Module PseudoRiemannian
open scoped Manifold ContDiff Topology
namespace PseudoInnerProductSpace
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [PseudoInnerProductSpace ℝ V]

/-- Nonnegativity of a covariant two-tensor on the metric null cone. Applied to stress-energy
this is the null energy condition. Applied to Ricci this is the null convergence condition. -/
@[expose] def NonnegOnNullCone (B : V →L[ℝ] V →L[ℝ] ℝ) : Prop :=
  ∀ v : V, pseudoInner ℝ v v = 0 → 0 ≤ B v v

end PseudoInnerProductSpace
end

-- From `Geometry/Manifold/PseudoRiemannian/Metric.lean`.

@[expose] public section
open Bundle Module
open scoped Manifold Bundle Topology ContDiff

/-- A `C^n` pseudo-Riemannian metric on `M`: the tangent-bundle case of
`Bundle.ContMDiffPseudoRiemannianMetric`. Use it to produce the instances that theorems are
stated with. -/
abbrev PseudoRiemannianMetric {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (n : ℕ∞ω)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] :=
  Bundle.ContMDiffPseudoRiemannianMetric (IB := I) (n := n) (F := E)
    (E := fun x : M ↦ TangentSpace I x)

end

-- From `Geometry/Manifold/PseudoRiemannian/Lorentzian.lean`.

@[expose] public section

open Module
open scoped Manifold ContDiff
namespace PseudoRiemannian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]

variable (I M) in
/-- A pseudo-Riemannian metric is *Lorentzian* if it has exactly one positive direction at every
point, the signature `(+, -, …, -)` of Physlib's Minkowski product. -/
class IsLorentzian : Prop where
  /-- The metric has coindex `1` at every point. -/
  coindex_eq_one (x : M) : coindex I x = 1

attribute [simp] IsLorentzian.coindex_eq_one

export IsLorentzian (coindex_eq_one)
end PseudoRiemannian
end

-- From `Geometry/Manifold/PseudoRiemannian/Isometry.lean`.

@[expose] public section
open Filter Function Module Set PseudoInnerProductSpace
open scoped Manifold ContDiff Topology

namespace PseudoRiemannian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [∀ y : N, PseudoInnerProductSpace ℝ (TangentSpace J y)]
  [∀ z : P, PseudoInnerProductSpace ℝ (TangentSpace K z)]
  {f f' : M → N} {g : N → P} {x : M} {m n : ℕ∞ω}

variable (I J) in
/-- `f` is **isometric at `x`**: its differential preserves the metric,
`⟪df u, df w⟫ = ⟪u, w⟫` (O'Neill, Definition 3.6, at one point). -/
def IsIsometricAt (f : M → N) (x : M) : Prop :=
  ∀ u w : TangentSpace I x,
    pseudoInner ℝ (mfderiv I J f x u) (mfderiv I J f x w) = pseudoInner ℝ u w

theorem isIsometricAt_iff : IsIsometricAt I J f x ↔ ∀ u w : TangentSpace I x,
    pseudoInner ℝ (mfderiv I J f x u) (mfderiv I J f x w) = pseudoInner ℝ u w :=
  Iff.rfl

variable (I J) in
/-- A **`C^n` isometric immersion** (O'Neill, Definition 4.42): a `C^n` map with
`f^* g_N = g_M`, that is `⟪df u, df v⟫ = ⟪u, v⟫` at every point. The differential is then
injective, since the metric of `M` is nondegenerate, and its image is a nondegenerate subspace. A
semi-Riemannian submanifold is the case of an inclusion. -/
structure IsIsometricImmersion (n : ℕ∞ω) (f : M → N) : Prop where
  /-- The immersion is `C^n`. -/
  contMDiff : ContMDiff I J n f
  /-- The differential preserves the metric at every point. -/
  isIsometricAt : ∀ x, IsIsometricAt I J f x

namespace IsIsometricImmersion

/-- The metric of `M` is induced by `f`. -/
theorem inner_mfderiv (h : IsIsometricImmersion I J n f) (x : M) (u v : TangentSpace I x) :
    pseudoInner ℝ (mfderiv I J f x u) (mfderiv I J f x v) = pseudoInner ℝ u v :=
  h.isIsometricAt x u v

end IsIsometricImmersion
end PseudoRiemannian

end

-- From `Geometry/Manifold/PseudoRiemannian/TimeOrientation.lean`.

@[expose] public section
open Set Filter Bundle PseudoInnerProductSpace Manifold
open scoped Topology Manifold ContDiff
namespace PseudoRiemannian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]

variable (I M) in
/-- A *time orientation* (O'Neill, Ch. 5, before Lemma 5.32): a timecone at every point, given near
every point by the timecones of a continuous timelike vector field. The notion is Lorentzian: in
other signatures the structure may be inhabited, but its cones are not those of the metric (on the
Euclidean plane the constant fields `e₁` and `e₂` give two different half-planes), so every theorem
about time orientations as cones assumes `[IsLorentzian I M]`. -/
@[ext]
structure TimeOrientation where
  /-- The future timecone at `x`. -/
  timecone : ∀ x : M, Set (TangentSpace I x)
  /-- Near every point the timecones are those of a continuous timelike vector field. -/
  exists_local : ∀ x₀ : M, ∃ U ∈ 𝓝 x₀, ∃ T : Π x : M, TangentSpace I x,
    ContinuousOn (fun x ↦ (⟨x, T x⟩ : TangentBundle I M)) U ∧
      ∀ x ∈ U, IsTimelike (T x) ∧ timecone x = {v | IsFutureTimelike (T x) v}

namespace TimeOrientation
variable (o o' : TimeOrientation I M) {x : M} {t v : TangentSpace I x}

/-- Every vector of a timecone is timelike. -/
theorem isTimelike_of_mem_timecone (h : v ∈ o.timecone x) : IsTimelike v := by
  obtain ⟨U, hU, T, -, hT⟩ := o.exists_local x
  rw [(hT x (mem_of_mem_nhds hU)).2] at h
  exact h.1

/-- On a Lorentzian manifold a timecone is the timecone of each of its vectors. -/
theorem timecone_eq_of_mem [IsLorentzian I M] (ht : t ∈ o.timecone x) :
    o.timecone x = {v | IsFutureTimelike t v} := by
  obtain ⟨U, hU, T, -, hT⟩ := o.exists_local x
  obtain ⟨hTx, hcone⟩ := hT x (mem_of_mem_nhds hU)
  rw [hcone] at ht ⊢
  ext v
  exact isFutureTimelike_congr (coindex_eq_one x) hTx.isCausal ht

section Cone
variable [IsLorentzian I M]

/-- The future causal cones of a time orientation of a Lorentzian manifold, a cone structure: at
`x`, the causal vectors pairing positively with a vector of the timecone (O'Neill, Lemma 5.29). -/
def coneStructure : ConeStructure I M where
  cone x :=
    { carrier := {v | ∃ t ∈ o.timecone x, IsFutureCausal t v}
      smul_mem' := fun _ hc _ ⟨t, ht, hv⟩ ↦ ⟨t, ht, hv.smul hc⟩
      add_mem' := fun _ ⟨t, ht, hv⟩ _ ⟨_, ht', hw⟩ ↦ ⟨t, ht,
        hv.add (coindex_eq_one x) (o.isTimelike_of_mem_timecone ht)
          ((isFutureCausal_congr (coindex_eq_one x) (o.isTimelike_of_mem_timecone ht)
            ((o.timecone_eq_of_mem ht ▸ ht' :))).2 hw)⟩ }
  blunt _ := fun ⟨_, _, h⟩ ↦ h.ne_zero rfl

end Cone

end TimeOrientation
end PseudoRiemannian

end

run_cmd Lean.modifyEnv fun env ↦ Lean.Meta.auxLemmasExt.setState env {}

-- From `Geometry/Manifold/PseudoRiemannian/Induced.lean`.

section
open Bundle NormedSpace PseudoInnerProductSpace
open scoped Manifold ContDiff Topology

namespace PseudoRiemannian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H')
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [PseudoInnerProductSpace ℝ W]
section Defs
variable [∀ y : N, PseudoInnerProductSpace ℝ (TangentSpace J y)]
@[expose] public section

/-- The _pullback_ of the metric of `N` along `φ`, `(φ^* g)_x (u, v) = g (dφ u, dφ v)`. It is
degenerate where `dφ` is not injective, or where its image is degenerate. -/
noncomputable def pullbackForm (φ : M → N) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  ContinuousLinearMap.precomp ℝ (mfderiv I J φ x) ∘L
    ((pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace J (φ x)) :
      TangentSpace J (φ x) →L[ℝ] TangentSpace J (φ x) →L[ℝ] ℝ) ∘L mfderiv I J φ x)

end
end Defs
public section
section Apply
variable [∀ y : N, PseudoInnerProductSpace ℝ (TangentSpace J y)]

@[simp]
theorem pullbackForm_apply (φ : M → N) (x : M) (u v : TangentSpace I x) :
    pullbackForm I J φ x u v = pseudoInner ℝ (mfderiv I J φ x u) (mfderiv I J φ x v) :=
  pseudoInnerSL_apply _ _

end Apply
variable [FiniteDimensional ℝ E]

variable {I J} in
/-- Pullbacks of metrics are smooth. A `C^{n+1}` map pulls a `C^n` metric back to a `C^n`
field of bilinear forms. Evaluating twice on a local frame reduces this to the pairing of the
pushed-forward frame fields, which are `C^n` sections along `φ`. -/
theorem contMDiff_pullbackForm {n : ℕ∞ω} [IsManifold I 1 M] [IsManifold I (n + 1) M]
    [IsManifold J 1 N] [∀ y : N, PseudoInnerProductSpace ℝ (TangentSpace J y)]
    [IsContMDiffPseudoRiemannianBundle J n E' (TangentSpace J : N → Type _)]
    {φ : M → N} (hφ : ContMDiff I J (n + 1) φ) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x
        (pullbackForm I J φ x)) := by
  have : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  intro x₀
  let e := trivializationAt E (TangentSpace I : M → Type _) x₀
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E _ x₀
  have hpush (w : E) : ContMDiffOn I (J.prod 𝓘(ℝ, E')) n
      (fun x ↦ (⟨φ x, mfderiv I J φ x (e.symmL ℝ x w)⟩ : TangentBundle J N)) e.baseSet := by
    intro x hx
    have hσ := ((e.contMDiffOn_symmL_const (I := I) (n := n) w) x hx).contMDiffAt
      (e.open_baseSet.mem_nhds hx)
    have hT := (hφ x).contMDiffAt_tangentMap (m := n)
      (X := (⟨x, e.symmL ℝ x w⟩ : TangentBundle I M)) le_rfl
    exact (hT.comp x hσ).contMDiffWithinAt
  refine (e.contMDiffOn_hom_section_of_symmL_of_subset e.open_baseSet subset_rfl _
    fun w ↦ ?_).contMDiffAt (e.open_baseSet.mem_nhds hx₀)
  refine e.contMDiffOn_hom_section_of_symmL_of_subset (F₂ := ℝ) (E₂ := Bundle.Trivial M ℝ)
    e.open_baseSet subset_rfl _ fun w' x hx ↦ ?_
  rw [contMDiffWithinAt_totalSpace_iff]
  refine ⟨contMDiffWithinAt_id, ?_⟩
  simp only [pullbackForm_apply]
  exact (hpush w x hx).pseudoInner_bundle (hpush w' x hx)

end
end PseudoRiemannian

namespace Bundle.ContMDiffPseudoRiemannianMetric
open PseudoRiemannian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [PseudoInnerProductSpace ℝ W]
  {n : ℕ∞ω} [IsManifold I (n + 1) M]
@[expose] public section

/-- The _pullback metric_ along a `C^{n+1}` map whose pullback form is nondegenerate. -/
noncomputable def pullback [∀ y : N, PseudoInnerProductSpace ℝ (TangentSpace J y)]
    [IsContMDiffPseudoRiemannianBundle J n E' (TangentSpace J : N → Type _)]
    (φ : M → N) (hφ : ContMDiff I J (n + 1) φ)
    (hnd : ∀ x (v : TangentSpace I x), (∀ w, pullbackForm I J φ x v w = 0) → v = 0) :
    PseudoRiemannianMetric I n M where
  pseudoInner := pullbackForm I J φ
  symm x v w := by simp only [pullbackForm_apply, real_pseudoInner_comm]
  nondegenerate := hnd
  contMDiff := contMDiff_pullbackForm hφ

end
public section

/-- The pullback metric satisfies its defining hypothesis. -/
theorem inner_pullback [∀ y : N, PseudoInnerProductSpace ℝ (TangentSpace J y)]
    [IsContMDiffPseudoRiemannianBundle J n E' (TangentSpace J : N → Type _)]
    {φ : M → N} (hφ : ContMDiff I J (n + 1) φ)
    (hnd : ∀ x (v : TangentSpace I x), (∀ w, pullbackForm I J φ x v w = 0) → v = 0)
    (x : M) (u v : TangentSpace I x) :
    letI := (pullback φ hφ hnd).toPseudoInnerProductSpace
    pseudoInner ℝ u v = pseudoInner ℝ (mfderiv I J φ x u) (mfderiv I J φ x v) :=
  pullbackForm_apply I J φ x u v

end
end Bundle.ContMDiffPseudoRiemannianMetric
end

-- From `Geometry/Manifold/VectorBundle/CovariantDerivative/PullbackTorsion.lean`.

public section
open Bundle FiberBundle Filter Set VectorField
open scoped Manifold ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
section MFDerivAlong
variable (I I')
@[expose] public section

/-- The *differential along a map*: `T_x f`, with values in the fibre at `x` of the pullback
`f^* TM'`. The pushforward `y ↦ mfderivAlong I I' f y (Y y)` of a vector field is then a section
of `f^* TM'`, O'Neill's vector field `df(Y)` on the map `f` (Definition 1.47). -/
noncomputable def mfderivAlong (f : M → M') (x : M) :
    TangentSpace I x →L[ℝ] (f *ᵖ (TangentSpace I' : M' → Type _)) x :=
  mfderiv I I' f x

end
end MFDerivAlong
end

-- From `Geometry/Manifold/VectorBundle/PseudoRiemannian/Pullback.lean`.

public section
open Bundle
open scoped Manifold ContDiff
namespace Bundle.Pullback

/-- The pseudo-inner product on a pullback fibre is the original fibre's structure. -/
instance instPseudoInnerProductSpace {𝕜 B B' : Type*} [RCLike 𝕜]
    (V : B → Type*) (f : B' → B) [∀ y, AddCommGroup (V y)] [∀ y, Module 𝕜 (V y)]
    [∀ y, TopologicalSpace (V y)] [∀ y, PseudoInnerProductSpace 𝕜 (V y)] (x : B') :
    PseudoInnerProductSpace 𝕜 ((f *ᵖ V) x) :=
  inferInstanceAs <| PseudoInnerProductSpace 𝕜 (V (f x))

end Bundle.Pullback
end

-- From `Geometry/Manifold/PseudoRiemannian/Submanifold.lean`.

public section
open Bundle FiberBundle Filter Set VectorField PseudoInnerProductSpace
open scoped Manifold ContDiff Topology

section Pushforward
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  {f : C^1⟮I, M; J, N⟯} {V : Π x : M, TangentSpace I x} {x : M}

/-- The pushforward of a differentiable vector field by a map that is `C²` at `x` is a
differentiable section of the pullback of the tangent bundle. -/
theorem ContMDiffAt.mdifferentiableAt_mfderiv_section (hf : ContMDiffAt I J 2 f x)
    (hV : MDiffAt (T% V) x) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, E'))
      (fun y ↦ (⟨y, mfderivAlong I J f y (V y)⟩ :
        TotalSpace E' ((f : M → N) *ᵖ (TangentSpace J)))) x :=
  (mdifferentiableAt_section_pullback_iff (hf.mdifferentiableAt two_ne_zero)).mpr
    (((hf.contMDiffAt_tangentMap (m := 1) (X := (⟨x, V x⟩ : TangentBundle I M))
      (by norm_num)).mdifferentiableAt one_ne_zero).comp x hV)

end Pushforward
namespace PseudoRiemannian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [∀ y : N, PseudoInnerProductSpace ℝ (TangentSpace J y)]
namespace IsIsometricImmersion
variable {ι : M → N}

/-- A `C²` isometric immersion bundled as a `C¹` map, the form the pullback connection
`D̄ = ι^* ∇̄` (`CovariantDerivative.pullback`) and the pullback bundle `ι^* TN` take. -/
abbrev toContMDiffMap (h : IsIsometricImmersion I J 2 ι) : C^1⟮I, M; J, N⟯ :=
  ⟨ι, h.contMDiff.of_le (by decide)⟩

/-- The isometry, read in the fibres of `ι^* TN`. -/
theorem inner_mfderivAlong {n : ℕ∞ω} (h : IsIsometricImmersion I J n ι) (x : M)
    (u v : TangentSpace I x) :
    pseudoInner ℝ (mfderivAlong I J ι x u) (mfderivAlong I J ι x v) = pseudoInner ℝ u v :=
  h.inner_mfderiv x u v

variable [FiniteDimensional ℝ E]

section ShapeTensor
variable [FiniteDimensional ℝ E'] [IsManifold I 2 M] [IsManifold J 2 N]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The pushforward of a field differentiable at `x` is a section of `ι^* TN` differentiable at
`x`. -/
theorem mdifferentiableAt_mfderivAlong (h : IsIsometricImmersion I J 2 ι)
    {V : Π y, TangentSpace I y} {x : M} (hV : MDiffAt (T% V) x) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, E'))
      (fun y ↦ (⟨y, mfderivAlong I J ι y (V y)⟩ :
        TotalSpace E' (h.toContMDiffMap *ᵖ (TangentSpace J)))) x :=
  ContMDiffAt.mdifferentiableAt_mfderiv_section (f := h.toContMDiffMap) (h.contMDiff x) hV

/-- The normal part of the induced derivative of a pushforward is tensorial in the field. -/
theorem tensorialAt_normalPart_pullback (h : IsIsometricImmersion I J 2 ι)
    (covN : CovariantDerivative J E' (TangentSpace J : N → Type _)) {x : M}
    (U : Π y, TangentSpace I y) :
    TensorialAt I E (fun V : Π y, TangentSpace I y ↦ normalPart (mfderivAlong I J ι x)
      (covN.pullback h.toContMDiffMap (fun y ↦ mfderivAlong I J ι y (V y)) x (U x))) x := by
  have hι : ContMDiffAt I J 2 h.toContMDiffMap x := h.contMDiff x
  refine ⟨fun {f V} hf hV ↦ ?_, fun {V W} hV hW ↦ ?_⟩
  · have hfun : (fun y ↦ mfderivAlong I J ι y ((f • V) y)) =
        f • fun y ↦ mfderivAlong I J ι y (V y) := by
      funext y
      exact map_smul (mfderivAlong I J ι y) (f y) (V y)
    rw [hfun, (covN.pullback h.toContMDiffMap).isCovariantDerivativeOnUniv.leibniz
      (h.mdifferentiableAt_mfderivAlong hV) hf]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul,
      normalPart_apply (h.inner_mfderivAlong x), smul_zero, add_zero]
  · have hfun : (fun y ↦ mfderivAlong I J ι y ((V + W) y)) =
        (fun y ↦ mfderivAlong I J ι y (V y)) + fun y ↦ mfderivAlong I J ι y (W y) := by
      funext y
      exact map_add (mfderivAlong I J ι y) (V y) (W y)
    rw [hfun, (covN.pullback h.toContMDiffMap).isCovariantDerivativeOnUniv.add
      (h.mdifferentiableAt_mfderivAlong hV) (h.mdifferentiableAt_mfderivAlong hW)]
    simp only [add_apply, map_add]

/-- The normal part of the induced derivative is tensorial in the direction, along any `C¹`
map. -/
theorem tensorialAt_normalPart_pullback_left
    (covN : CovariantDerivative J E' (TangentSpace J : N → Type _)) (f : C^1⟮I, M; J, N⟯) {x : M}
    (V : Π y, TangentSpace I y) :
    TensorialAt I E (fun U : Π y, TangentSpace I y ↦ normalPart (mfderivAlong I J f x)
      (covN.pullback f (fun y ↦ mfderivAlong I J f y (V y)) x (U x))) x :=
  ⟨fun {f U} _ _ ↦ by simp, fun {U W} _ _ ↦ by simp⟩

@[expose] public section

/-- The _shape tensor_ (second fundamental form tensor, O'Neill, Lemma 4.4) of an isometric
immersion: `II(u, v) = nor D̄_u (dι V)` for any field `V` with `V x = v`, the normal part of the
induced derivative of a pushforward. It takes values in the normal space `(dι T_x M)^⊥`. -/
noncomputable def shapeTensor (h : IsIsometricImmersion I J 2 ι)
    (covN : CovariantDerivative J E' (TangentSpace J : N → Type _)) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ((ι : M → N) *ᵖ (TangentSpace J)) x :=
  TensorialAt.mkHom₂ (fun U V : Π y, TangentSpace I y ↦ normalPart (mfderivAlong I J ι x)
      (covN.pullback h.toContMDiffMap (fun y ↦ mfderivAlong I J ι y (V y)) x (U x))) x
    (fun V _ ↦ tensorialAt_normalPart_pullback_left covN h.toContMDiffMap V)
    (fun U _ ↦ h.tensorialAt_normalPart_pullback covN U)

end
end ShapeTensor

end IsIsometricImmersion

end PseudoRiemannian
end

run_cmd Lean.modifyEnv fun env ↦ Lean.Meta.auxLemmasExt.setState env {}

-- From `Geometry/Manifold/PseudoRiemannian/SubmanifoldExpansion.lean`.

public section
open Bundle Set Filter Module PseudoInnerProductSpace
open scoped Manifold ContDiff Topology
namespace PseudoRiemannian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [∀ p : N, PseudoInnerProductSpace ℝ (TangentSpace J p)]
  {ι : N → M}
namespace IsIsometricImmersion

section SecondFundamentalFormAt
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold J 2 N] [IsManifold I 2 M]
  (h : IsIsometricImmersion J I 2 ι) (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  {p : N}
@[expose] public section

/-- The **second fundamental form at `k`** of an isometric immersion, for `k ∈ T_{ι p} M`:
`B_k(u, v) = ⟪II(u, v), k⟫`, the shape tensor contracted with `k`. No extension of `k` is
involved. -/
noncomputable def secondFundamentalFormAt (p : N) (k : (ι *ᵖ (TangentSpace I : M → Type _)) p) :
    TangentSpace J p →L[ℝ] TangentSpace J p →L[ℝ] ℝ :=
  ContinuousLinearMap.postcomp (E := TangentSpace J p) (pseudoInnerSL (𝕜 := ℝ) k) ∘L
    h.shapeTensor cov p

/-- The **expansion** of an isometric immersion along `k ∈ T_{ι p} M`: `θ_p(k) = -tr_g B_k`, the
metric trace of the second fundamental form at `k` over the metric of `N`, negated. For a
spacelike `N` it is `Σ ⟪II(eᵢ, eᵢ), k⟫` over an orthonormal basis (`nullExpansion_eq_sum`). -/
noncomputable def nullExpansion (p : N) (k : (ι *ᵖ (TangentSpace I : M → Type _)) p) : ℝ :=
  -metricTrace (h.secondFundamentalFormAt cov p k)

end
end SecondFundamentalFormAt

end IsIsometricImmersion
end PseudoRiemannian
end

run_cmd Lean.modifyEnv fun env ↦ Lean.Meta.auxLemmasExt.setState env {}

-- From `Geometry/Manifold/VectorBundle/CovariantDerivative/Exponential.lean`.

section
open Bundle Set Filter Metric NormedSpace ContinuousLinearMap
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

section Definition
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
@[expose] public noncomputable section

/-- The interval of the maximal geodesic with initial velocity `v` (O'Neill, Proposition 3.24):
the interval of the maximal integral curve of the geodesic spray through `v`. -/
def geodesicDomain (v : TangentBundle I M) : Set ℝ :=
  maximalIntegralCurveDomain cov.geodesicSpray v

/-- The *maximal geodesic* `γ_v` with initial velocity `v` (O'Neill, Proposition 3.24): the
projection of the maximal integral curve of the geodesic spray through `v`, and the foot point of
`v` off `geodesicDomain v`. -/
def maximalGeodesic (v : TangentBundle I M) (t : ℝ) : M :=
  (maximalIntegralCurve cov.geodesicSpray v t).proj

/-- The domain of the exponential map (O'Neill, Definition 3.29): the tangent vectors whose
maximal geodesic is defined at `1`, hence on `[0, 1]`. -/
def expDomain : Set (TangentBundle I M) :=
  {v | (1 : ℝ) ∈ cov.geodesicDomain v}

end
end Definition

end CovariantDerivative
end

-- From `Geometry/Manifold/PseudoRiemannian/TrappedSurface.lean`.

public section
open Bundle Set Filter Module PseudoInnerProductSpace
open scoped Manifold ContDiff Topology
namespace PseudoRiemannian
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  {ι : N → M} {r : ℕ∞ω}

variable (J I) in
/-- A `C^r` **spacelike immersion**: a `C^r` map whose pullback form is negative definite, so that
`dι` sends every nonzero tangent vector to a spacelike vector (`⟪v, v⟫ < 0`). The differential is
then injective and the pullback form nondegenerate. -/
@[expose] def IsSpacelikeImmersion (r : ℕ∞ω) (ι : N → M) : Prop :=
  ContMDiff J I r ι ∧ ∀ p (u : TangentSpace J p), u ≠ 0 → pullbackForm J I ι p u u < 0

namespace IsSpacelikeImmersion

theorem contMDiff (hi : IsSpacelikeImmersion J I r ι) : ContMDiff J I r ι :=
  And.left hi

/-- The pullback form of a spacelike immersion is nondegenerate. -/
theorem nondegenerate (hi : IsSpacelikeImmersion J I r ι) (p : N) (u : TangentSpace J p)
    (hu : ∀ w, pullbackForm J I ι p u w = 0) : u = 0 := by
  by_contra h
  exact (And.right hi p u h).ne (hu u)

variable [FiniteDimensional ℝ F] [IsManifold J 1 N] [IsManifold I 1 M]
  [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)]

/-- The metric `ι^* g` induced by a spacelike immersion of class `C^r`, `1 ≤ r`, a `C⁰` metric
on `N`; it is negative definite (`pseudoInner_metric_neg`). -/
@[expose] noncomputable def metric (hi : IsSpacelikeImmersion J I r ι) (hr : 1 ≤ r) :
    PseudoRiemannianMetric J 0 N :=
  haveI : IsManifold J (0 + 1) N := by norm_num; infer_instance
  Bundle.ContMDiffPseudoRiemannianMetric.pullback ι (hi.contMDiff.of_le (by simpa using hr))
    hi.nondegenerate

theorem pseudoInner_metric (hi : IsSpacelikeImmersion J I r ι) (hr : 1 ≤ r) (p : N)
    (u v : TangentSpace J p) :
    letI := (hi.metric hr).toPseudoInnerProductSpace
    pseudoInner ℝ u v = pseudoInner ℝ (mfderiv J I ι p u) (mfderiv J I ι p v) :=
  haveI : IsManifold J (0 + 1) N := by norm_num; infer_instance
  Bundle.ContMDiffPseudoRiemannianMetric.inner_pullback (n := 0) _ _ p u v

/-- A spacelike immersion is an isometric immersion for its induced metric. -/
theorem isIsometricImmersion (hi : IsSpacelikeImmersion J I r ι) (hr : 1 ≤ r) :
    letI := (hi.metric hr).toPseudoInnerProductSpace
    IsIsometricImmersion J I r ι :=
  letI := (hi.metric hr).toPseudoInnerProductSpace
  ⟨hi.contMDiff, fun p ↦ isIsometricAt_iff.2 fun u v ↦ (hi.pseudoInner_metric hr p u v).symm⟩

end IsSpacelikeImmersion

namespace TimeOrientation
variable [IsManifold I 1 M] [IsLorentzian I M] (o : TimeOrientation I M)

variable (J) in
/-- A **future null normal** of `ι` at `p`: a vector of `T_{ι p} M` in the future causal cone,
null, and orthogonal to `dι (T_p N)`. -/
def IsFutureNullNormal (ι : N → M) (p : N) (k : (ι *ᵖ (TangentSpace I : M → Type _)) p) : Prop :=
  k ∈ o.coneStructure.cone (ι p) ∧ pseudoInner ℝ k k = 0 ∧
    ∀ u : TangentSpace J p, pseudoInner ℝ k (mfderivAlong J I ι p u) = 0

variable {o} {p : N} {k : (ι *ᵖ (TangentSpace I : M → Type _)) p}

variable [IsManifold I 2 M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold J 2 N]

variable (o J) in
/-- A **closed future trapped surface** (O'Neill, Definition 14.60): a compact, nonempty,
boundaryless `N` of codimension two, immersed spacelike of class `C²`, whose expansion for the
induced metric and the Levi-Civita connection of `M` is negative along every future null normal.
No embedding, global normal frame, extension of the normals or achronality is required. -/
@[expose] def IsClosedFutureTrappedSurface
    [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)] (ι : N → M) : Prop :=
  Nonempty N ∧ CompactSpace N ∧ BoundarylessManifold J N ∧ finrank ℝ E = finrank ℝ F + 2 ∧
    ∃ hi : IsSpacelikeImmersion J I 2 ι,
      letI := (hi.metric (by decide)).toPseudoInnerProductSpace
      ∀ p k, o.IsFutureNullNormal J ι p k →
        (hi.isIsometricImmersion (by decide)).nullExpansion
          (CovariantDerivative.pseudoLeviCivitaConnection I M) p k < 0

/-- The spacelike immersion underlying a closed future trapped surface. -/
theorem IsClosedFutureTrappedSurface.isSpacelikeImmersion
    [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
    (hP : o.IsClosedFutureTrappedSurface J ι) : IsSpacelikeImmersion J I 2 ι :=
  hP.2.2.2.2.choose

end TimeOrientation
end PseudoRiemannian
end

run_cmd Lean.modifyEnv fun env ↦ Lean.Meta.auxLemmasExt.setState env {}

-- From `Geometry/Manifold/PseudoRiemannian/NullGenerator.lean`.

public section
open Bundle Set Filter MeasureTheory Manifold
open CovariantDerivative PseudoRiemannian PseudoInnerProductSpace
open scoped Manifold ContDiff Topology NNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
namespace PseudoRiemannian.TimeOrientation
section Completeness
variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 3 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [IsLorentzian I M] (o : TimeOrientation I M)
local notation "Dg" => pseudoLeviCivitaConnection I M

/-- Every future null geodesic has every nonnegative affine time in its maximal domain. -/
@[expose] def IsFutureNullComplete : Prop :=
  ∀ v : TangentBundle I M, v.2 ∈ o.coneStructure.cone v.proj → IsNull v.2 →
    Ici (0 : ℝ) ⊆ (Dg).geodesicDomain v

end Completeness
end PseudoRiemannian.TimeOrientation
end

/-! ## The theorems -/

public section Statements

open Bundle CovariantDerivative Filter Function MeasureTheory Module Set
open scoped ContDiff Manifold Topology

/-- **The fundamental theorem of pseudo-Riemannian geometry** (O'Neill, Theorem 3.11). Let `M` be a
`C^{n+2}` manifold with corners, modelled on a finite-dimensional real space, with a `C^{n+1}`
pseudo-Riemannian metric of any signature, `n ∈ ℕ∞ω`. The connection
`pseudoLeviCivitaConnection I M` given by the Koszul formula is torsion-free and metric-compatible;
every torsion-free metric-compatible connection `∇` is `C^n`, and `∇_X Y` is its value at every
point where `Y` is differentiable (a Mathlib connection is unconstrained on fields that are not).
The `C²` manifold and the `C¹` metric are implied by the `C^{n+2}` manifold and the `C^{n+1}`
metric; the definitions need them to be stated. O'Neill takes a smooth metric of constant index on
a manifold without boundary, where connections are smooth by definition. -/
theorem levi_civita {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
    [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
    {n : ℕ∞ω} [IsManifold I (n + 2) M]
    [IsContMDiffPseudoRiemannianBundle I (n + 1) E (TangentSpace I : M → Type _)] :
    (pseudoLeviCivitaConnection I M).IsPseudoLeviCivitaConnection ∧
      ∀ cov : CovariantDerivative I E (TangentSpace I : M → Type _),
        cov.IsPseudoLeviCivitaConnection →
          ContMDiffCovariantDerivative cov n ∧
          ∀ (Y : Π x : M, TangentSpace I x) (x : M), MDiffAt (T% Y) x →
            cov Y x = pseudoLeviCivitaConnection I M Y x :=
  sorry

open PseudoInnerProductSpace in
/-- **Twice-contracted Bianchi identity and conservation of stress-energy.**
Write `J = (B(V, ·))♯`. For a differentiable bilinear field `B`, vanishing divergence
is equivalent to `div J = tr_g B(∇V, ·)` for every field `V` differentiable at the point.
This holds for the Einstein tensor of every `C²` Levi-Civita connection and for the
stress-energy of every solution with nonzero coupling. Differentiability of both tensors
is a conclusion. Each `C¹` witness supplies the regularity used to define curvature. -/
theorem einstein_conservation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 4 M]
    [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
    [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)] :
    let conserved (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
        (B : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
      ∀ x : M, MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (B y)) x ∧
        ∀ V : Π y : M, TangentSpace I y, MDiffAt (T% V) x →
          cov.divergence (fun y ↦ sharpL (TangentSpace I y) (B y (V y))) x =
            LinearMap.trace ℝ (TangentSpace I x)
              ((sharpL (TangentSpace I x)).comp ((B x).comp (cov V x))).toLinearMap
    (∀ cov : CovariantDerivative I E (TangentSpace I : M → Type _),
      ∀ [ContMDiffCovariantDerivative cov 2], cov.IsPseudoLeviCivitaConnection →
        ∃ _h₁ : ContMDiffCovariantDerivative cov 1, conserved cov cov.einsteinTensor) ∧
    (∀ [ContMDiffCovariantDerivative (pseudoLeviCivitaConnection I M) 2],
      ∃ _h₁ : ContMDiffCovariantDerivative (pseudoLeviCivitaConnection I M) 1,
        ∀ (Λ κ : ℝ) (T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ),
          PseudoRiemannian.SatisfiesEinstein I M Λ κ T → κ ≠ 0 →
            conserved (pseudoLeviCivitaConnection I M) T) :=
  sorry

section EinsteinHilbert

open PseudoInnerProductSpace

-- Use the vector space instance for the basis in both import environments.
attribute [local instance high] Module.Free.of_divisionRing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M] [T2Space M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  {k : ℕ} [Fact (finrank ℝ E = k + 1)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} [ContMDiffCovariantDerivative cov 1]

/-- Local notation for a field of bilinear forms, seen as a section of `Hom(TM, Hom(TM, ℝ))`. -/
local notation "TB% " h => fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
  (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (h y)

/-- The underlying field of bilinear forms of the metric being varied. -/
local notation "g₀" => fun y ↦ pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I y)

/-- **The Einstein–Hilbert action principle with matter.** Let `g` be a `C²` metric of any
signature on a Hausdorff, boundaryless `C³` manifold of positive finite dimension. Suppose the
first variation of `Smatter` in each compactly supported symmetric `C²` direction `h` is
`½ ∫ ⟨h, T⟩_g dvol_g`, where `T` is continuous and symmetric. Write `gₛ = g + s h` near zero.
Then the derivative at zero of
`∫ ((scal_{gₛ} - 2Λ) dvol_{gₛ} - (scal_g - 2Λ) dvol_g) + 2κ Smatter(gₛ)`
vanishes for all such variations if and only if `G + Λ g = κ T` pointwise. Here `G` is computed
with the given Levi-Civita connection. Subtraction takes place inside
the integral. Neither an orientation nor integrability of `scal_g` is assumed, and `κ` may be
zero. -/
theorem einstein_hilbert (hcov : cov.IsPseudoLeviCivitaConnection) (Λ κ : ℝ)
    {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hTc : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0 (TB% T))
    (hTs : ∀ x a b, T x a b = T x b a)
    (Smatter : (Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) → ℝ) :
    let dvol (g : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) (x : M) :=
      let b : Basis (Fin (k + 1)) ℝ (TangentSpace I x) :=
        finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = k + 1)
      Module.Density.ofBasis (χ := MulChar.abs ℝ) b √|(Matrix.of fun i j ↦ g x (b i) (b j)).det|
    (∀ h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ,
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h) → (∀ x a b, h x a b = h x b a) →
      ∀ K : Set M, IsCompact K → (∀ x ∉ K, h x = 0) →
        HasDerivAt (fun s : ℝ ↦ Smatter fun x ↦
            ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm : TangentSpace I x →L[ℝ]
              TangentSpace I x →L[ℝ] ℝ) +
              s • h x)
          (2⁻¹ * Manifold.densityIntegral I (fun x ↦
            LinearMap.trace ℝ (TangentSpace I x)
              (((sharpL (TangentSpace I x)).comp (h x)).comp
                ((sharpL (TangentSpace I x)).comp (T x))).toLinearMap • dvol g₀ x)) 0) →
    ((∀ (h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (K : Set M),
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2 (TB% h) → (∀ x a b, h x a b = h x b a) →
      IsCompact K → (∀ x ∉ K, h x = 0) →
      ∀ (gs : ℝ → ContMDiffPseudoRiemannianMetric I 2 E (TangentSpace I : M → Type _))
        (covs : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
        [∀ s, ContMDiffCovariantDerivative (covs s) 1],
        (∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, (gs s).pseudoInner x =
          ((PseudoInnerProductSpace.sharpEquiv (TangentSpace I x)).symm : TangentSpace I x →L[ℝ]
            TangentSpace I x →L[ℝ] ℝ) +
            s • h x) →
        (∀ᶠ s in 𝓝 (0 : ℝ),
          letI := (gs s).toPseudoInnerProductSpace; (covs s).IsPseudoLeviCivitaConnection) →
        HasDerivAt (fun s ↦ Manifold.densityIntegral I (fun x ↦
            ((letI := (gs s).toPseudoInnerProductSpace; (covs s).scalarCurvature x) - 2 * Λ) •
                dvol (gs s).pseudoInner x -
              (cov.scalarCurvature x - 2 * Λ) • dvol g₀ x) +
            2 * κ * Smatter (gs s).pseudoInner) 0 0) ↔
      ∀ x : M, cov.einsteinTensor x +
        (Λ • PseudoInnerProductSpace.pseudoInnerSL :
          TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) = κ • T x) :=
  sorry

end EinsteinHilbert

open Classical in
/-- **Stokes's formula** (Bourbaki, *Variétés* 11.3.4), for twisted forms, so that no orientation
is assumed. `M` is a `C²` manifold with corners of dimension `k + 1`; `A ⊆ M` is locally polyhedral
at the points of `A ∩ K` off a set `Z` whose chart images are `H^k`-null, `K` is closed and `A ∩ K`
is compact; `η` is a twisted `k`-form (odd in the orientation) with values in a real normed space
`W`, vanishing off `K` and `C¹` at the points of `A ∩ K`; an open `U ⊇ A ∩ K` is Hausdorff. The
boundary is read along a map `f : M₀ → M` from a `k`-manifold, `C¹` at the points of `f ⁻¹' K` and
injective on it, which lands in the regular boundary `∂A` there and covers `∂A ∩ K` up to an
`H^k`-null set. For `y ∈ f ⁻¹' K` outside a chart-null subset of `M₀`, `ĩ y` sends each orientation
of `T_y M₀` to the orientation of `T_{f y} M` obtained by putting an outward vector first. Write
`ρ B` for the intrinsic density of `dη` restricted to `B` and `τ` for that of the boundary
pullback. Then
1. `dη` is integrable over every `B` between the interior of `A` and `A`, with the same integral;
2. when `A` is polyhedral at every point of `A ∩ K`, the boundary side is integrable;
3. when the boundary side is integrable, `∫_A dη = ∫_{M₀} f^* η`.
Integrals are Bochner integrals, so both sides are `0` when `W` is not complete. Bourbaki asks `M`
Hausdorff and without boundary, `A` locally polyhedral at every point and `η` of class `C¹` on all
of `M`. On an open set oriented by `o`, an ordinary form `σ` is the twisted form `η x o' = ± σ x`
according as `o' = o x`, which gives `∫_A dσ = ∫_{∂A} σ` (11.2.3 (ii)). -/
theorem stokes {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    [MeasurableSpace E₀] [BorelSpace E₀]
    {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
    {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ 1 M₀]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ}
    [Fact (finrank ℝ E = k + 1)] [Fact (finrank ℝ E₀ = k)]
    {A K Z : Set M} (hK : IsClosed K)
    {η : Π x : M, Orientation ℝ E (Fin (k + 1)) → TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x}
    (hodd : ∀ x o, η x (-o) = -η x o) (hηK : ∀ x ∉ K, η x = 0)
    (hA : ∀ x ∈ A ∩ K, x ∉ Z → Manifold.IsLocallyPolyhedralAt I 1 A x) (hc : IsCompact (A ∩ K))
    (hZ : ∀ x₀ : M, Measure.hausdorffMeasure (k : ℝ)
      (extChartAt I x₀ '' (Z ∩ (extChartAt I x₀).source)) = 0)
    (hη : ∀ x ∈ A ∩ K, ∃ o : Orientation ℝ E (Fin (k + 1)),
      ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) 1 (fun y ↦ TotalSpace.mk'
        (E [⋀^Fin k]→L[ℝ] W) y (η y (if 0 < (tangentCoordChange I x y y).det then o else -o))) x)
    {U : Set M} (hU : IsOpen U) (hUD : A ∩ K ⊆ U) [T2Space U]
    {f : M₀ → M} (hf : ∀ y, f y ∈ K → ContMDiffAt I₀ I 1 f y) (hfi : InjOn f (f ⁻¹' K))
    (hfr : ∀ y, f y ∈ K → f y ∈ Manifold.regularBoundary I 1 A)
    (hcov : ∀ x₀ : M, Measure.hausdorffMeasure (k : ℝ) (extChartAt I x₀ ''
      ((Manifold.regularBoundary I 1 A ∩ K) \ range f ∩ (extChartAt I x₀).source)) = 0)
    {ĩ : M₀ → Orientation ℝ E₀ (Fin k) → Orientation ℝ E (Fin (k + 1))}
    (hout : ∃ N : Set M₀, (∀ y₀ : M₀, Measure.addHaar
      ((extChartAt I₀ y₀).target ∩ (extChartAt I₀ y₀).symm ⁻¹' N) = 0) ∧
      ∀ y, f y ∈ K → y ∉ N → ∀ ξ (u : E) (w : Fin k → E₀),
        (∀ᶠ v in 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt I (f y) (f y) + t • v ∉
          extChartAt I (f y) '' (A ∩ (extChartAt I (f y)).source)) →
        ξ.frameSign w = (ĩ y ξ).frameSign (Fin.cons u fun l ↦ mfderiv I₀ I f y (w l))) :
    let ρ : Set M → Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin (k + 1)) :=
      fun B x ↦ if x ∈ B then
        Module.Density.ofTwisted (V := TangentSpace I x) (W := W)
          (fun ξ ↦ (DifferentialForm.twistedExtDeriv I η x ξ).toAlternatingMap) else 0
    let τ : Π y : M₀, Module.AbsDensity ℝ (TangentSpace I₀ y) W (Fin k) :=
      fun y ↦ Module.Density.ofTwisted (V := TangentSpace I₀ y) (W := W) fun ξ ↦
        (DifferentialForm.pullback I₀ I f (fun x ↦ η x (ĩ y ξ)) y).toAlternatingMap
    (∀ B : Set M, interior A ⊆ B → B ⊆ A →
      Manifold.DensityIntegrable I (ρ B) ∧
        Manifold.densityIntegral I (ρ B) = Manifold.densityIntegral I (ρ A)) ∧
    ((∀ x ∈ A ∩ K, Manifold.IsLocallyPolyhedralAt I 1 A x) →
      Manifold.DensityIntegrable I₀ τ) ∧
    (Manifold.DensityIntegrable I₀ τ →
      Manifold.densityIntegral I (ρ A) = Manifold.densityIntegral I₀ τ) :=
  sorry

/-- **Orientable iff a volume form exists** (Bourbaki, *Variétés* 10.2.4): a Hausdorff,
`σ`-compact `C^∞` manifold with corners of dimension `n` has an orientation, a pointwise orientation
of its tangent spaces continuous against every chart, exactly when it carries a nowhere-vanishing
`C^∞` `n`-form. -/
theorem orientable_iff_volume_form {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ} [T2Space M] [SigmaCompactSpace M]
    [IsManifold I ∞ M] [Fact (finrank ℝ E = n)] :
    Nonempty (VectorBundleOrientation E (TangentSpace I : M → Type _) (Fin n)) ↔
      ∃ μ : DifferentialForm (M := M) I ℝ n ∞, ∀ x, μ x ≠ 0 :=
  sorry

/-- **The index of a pseudo-Riemannian metric is locally constant** (Sylvester's law of inertia
in families): on a vector bundle `E` over any topological space, a fibrewise nondegenerate
symmetric form that is a continuous section of the bundle of bilinear forms has a locally constant
index, the largest dimension of a negative definite subspace of the fibre. Nothing is assumed of
the base, and the metric is only continuous. On a manifold this applies to the tangent bundle of a
metric of any regularity. In infinite dimension the index is `0` by definition, and the statement
is empty there. O'Neill assumes a constant index in the definition of a metric tensor
(Definition 3.1) and observes, for a smooth metric, that a connected manifold makes the assumption
superfluous (Exercise 3.10 (b)). -/
theorem index_locally_constant {B : Type*} [TopologicalSpace B]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
    [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, PseudoInnerProductSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
    (g : ∀ x : B, E x →L[ℝ] E x →L[ℝ] ℝ)
    (hg : Continuous fun x ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
      (E := fun y ↦ E y →L[ℝ] E y →L[ℝ] ℝ) x (g x))
    (hgE : ∀ (x : B) (v w : E x), pseudoInner ℝ v w = g x v w) :
    IsLocallyConstant fun x ↦ PseudoInnerProductSpace.index (E x) :=
  sorry

open PseudoRiemannian Manifold PseudoInnerProductSpace in
/-- **Penrose's singularity theorem.** On a connected boundaryless Hausdorff `C³` spacetime
with a time-oriented `C²` Lorentzian metric, let a closed future trapped surface satisfy
null convergence on the boundary of its causal future. A noncompact Cauchy hypersurface or
a time function with Cauchy levels that is nonproper onto its image forces future null
incompleteness. A future null normal with expansion minus the surface dimension generates
that boundary throughout its maximal forward interval `[0,b)`, where `0 < b ≤ 1`. Its tangent
lift escapes every compact set. As affine time approaches `b`, the geodesic itself leaves
the causal past of every compact set. -/
theorem penrose {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
    {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
    [T2Space M] [PreconnectedSpace M] [IsManifold I 3 M] [IsManifold J 2 N]
    [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
    [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
    [IsLorentzian I M] [BoundarylessManifold I M]
    (o : TimeOrientation I M) {ι : N → M}
    (hP : o.IsClosedFutureTrappedSurface J ι)
    (hRic : ∀ y ∈ frontier (o.coneStructure.causalFuture (range ι)),
      NonnegOnNullCone ((pseudoLeviCivitaConnection I M).ricci y))
    (hglobal : (∃ S, o.coneStructure.IsCauchyHypersurface S ∧ ¬ IsCompact S) ∨
      ∃ T, o.coneStructure.IsTimeFunction T ∧ o.coneStructure.HasCauchyLevels T ∧
        ¬ o.coneStructure.IsProperTimeFunction T) :
    let D := pseudoLeviCivitaConnection I M
    let hi := hP.isSpacelikeImmersion
    letI := (hi.metric (by decide)).toPseudoInnerProductSpace
    ¬ o.IsFutureNullComplete ∧
      ∃ x k, o.IsFutureNullNormal J ι x k ∧
        (hi.isIsometricImmersion (by decide)).nullExpansion D x k = -(finrank ℝ F : ℝ) ∧
        (⟨ι x, k⟩ : TangentBundle I M) ∉ D.expDomain ∧
        ∃ b ∈ Ioc (0 : ℝ) 1, D.geodesicDomain ⟨ι x, k⟩ ∩ Ici 0 = Ico 0 b ∧
          MapsTo (D.maximalGeodesic ⟨ι x, k⟩) (Ico 0 b)
            (frontier (o.coneStructure.causalFuture (range ι))) ∧
          Tendsto (velocity I (D.maximalGeodesic ⟨ι x, k⟩)) (𝓝[<] b)
            (cocompact (TangentBundle I M)) ∧
          ∀ K : Set M, IsCompact K →
            ∀ᶠ t in 𝓝[<] b, D.maximalGeodesic ⟨ι x, k⟩ t ∉ o.coneStructure.causalPast K :=
  sorry

end Statements
