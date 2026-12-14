/-
Copyright (c) 2020 Sébastien Gouëzel. All rights reserved.
Copyright (c) 2021 Yury Kudryashov. All rights reserved.
Copyright (c) 2025 Patrick Massot. All rights reserved.
Copyright (c) 2025 Michael Rothgang. All rights reserved.
Copyright (c) 2026 Myeongjin Kang. All rights reserved.
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE, except the declarations copied
from `Geometry/Manifold/VectorField/LieBracket.lean` and
`Geometry/Manifold/VectorBundle/CovariantDerivative/Curvature/Basic.lean`, which are released under
the MIT license, Copyright (c) 2026 Myeongjin Kang and Matteo Cipollina, with the notice below.
Authors: Sébastien Gouëzel, Yury Kudryashov, Floris van Doorn, Patrick Massot, Michael Rothgang,
  Heather Macbeth, Myeongjin Kang, Matteo Cipollina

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
public import Mathlib.NumberTheory.MulChar.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.Star
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.VectorBundle.Basic
public import Mathlib.Topology.VectorBundle.ContinuousAlternatingMap

/-!
# The Einstein–Hilbert action, Levi-Civita connections and Stokes's formula

How does a stationary integral determine a tensor at every point of a possibly noncompact,
nonorientable manifold? The six theorems at the end of this file lead from a metric to its
connection and Einstein tensor, and from variations of an integral back to Einstein's equation.
The same notion of density gives Stokes's formula for twisted forms.

This file imports only Mathlib. Each block below copies the definitions and the proofs they
depend on verbatim from the indicated file under `PseudoRiemannian/ToMathlib`. The names are
those of the library. `Solution.lean` imports the library and proves the six statements.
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
* `DifferentialForm I F k n`: the `C^n` sections of the bundle of continuous alternating `k`-linear
  maps on the tangent spaces (Bourbaki 8.3.1), with `DifferentialForm.extDeriv` (Mathlib's
  `extDerivWithin` in the chart at each point, along `range I`) and `DifferentialForm.pullback`.
* `Module.AbsDensity ℝ V W ι` specializes `Module.Density` to the absolute value character. A
  density vanishes on frames that are not bases, and applying a linear endomorphism `L` to a
  frame scales its value by `|det L|`. Its value on any one basis therefore determines it.
  `dvol` uses `Module.Density.ofBasis` with the square root of the absolute Gram
  determinant on the model basis. In `Solution.lean`, `Module.Density.ext_basis` and
  `Manifold.volumeDensity_apply` identify this density with `Manifold.volumeDensity` for every
  field of bilinear forms. No choice of volume element enters the hypotheses.
* `Manifold.densityIntegral I ρ` (Bourbaki 10.1–10.4) integrates a field of such densities using
  `Manifold.chartDensity` and the Haar measure of the model. It sums over a countable partition of
  the support up to chart-null sets (`Manifold.IsChartPartition`) and returns zero unless
  `Manifold.DensityIntegrable I ρ` holds. `Module.Density.ofTwisted` reads the odd part
  of a twisted top form against either orientation, giving the same density (10.3.3).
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

## Limits of this comparison

Only the six theorems below are targets. In particular this comparison makes no claim about
the Gauss lemma, causal plainness or singularity theorems.
A library result can enter the comparison only when all the definitions
in its statement, including their proof dependencies, reproduce in this single Mathlib file.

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

/-- A `C^n` differential `k`-form on `M` with values in `F` is a `C^n` section of the bundle of
continuous alternating maps `TangentSpace I x [⋀^Fin k]→L[𝕜] F`. -/
abbrev DifferentialForm {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F] (k : ℕ) (n : ℕ∞ω) :
    Type _ :=
  ContMDiffSection I (E [⋀^Fin k]→L[𝕜] F) n
    (fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[𝕜] (Trivial M F x))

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

/-- A density read in the chart at `x₀`: at `y`, its value on the chart frame of the model basis
`Module.finBasisOfFinrankEq`, whose Haar measure it is integrated against. It asks of the values
only what the densities ask. -/
def Manifold.chartDensity {W : Type*} [Zero W] [SMul ℝ W] [IsManifold I 1 M]
    [Fact (finrank ℝ E = n)] (ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n))
    (x₀ : M) (y : E) : W :=
  ρ ((extChartAt I x₀).symm y) (⇑(tangentCoordChange I x₀ ((extChartAt I x₀).symm y)
    ((extChartAt I x₀).symm y)) ∘ ⇑(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)))

/-- A density is *integrable* if some chart partition of its support has pieces on which the chart
densities are integrable, with summable norms (Bourbaki, *Variétés* 10.1). The norm of `W` need
not be compatible with its scalars. -/
def Manifold.DensityIntegrable {W : Type*} [NormedAddCommGroup W] [Module ℝ W] [IsManifold I 1 M]
    [Fact (finrank ℝ E = n)] (ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)) :
    Prop :=
  ∃ sP : Set M × (M → Set M), Manifold.IsChartPartition I sP.1 sP.2 {x | ρ x ≠ 0} ∧
    (∀ x ∈ sP.1, IntegrableOn (Manifold.chartDensity I ρ x)
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' sP.2 x)
      (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar) ∧
    Summable fun x : sP.1 ↦ ∫ y in (extChartAt I (x : M)).target ∩
      (extChartAt I (x : M)).symm ⁻¹' sP.2 x, ‖Manifold.chartDensity I ρ x y‖
        ∂(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).addHaar

open Classical in
/-- The *integral* of a density: the sum of its chart integrals over a chart partition of its
support, `0` unless the density is integrable (Bourbaki, *Variétés* 10.1–10.4). A top form enters
against an orientation, as `DifferentialForm.orientedDensity`. -/
def Manifold.densityIntegral [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    (ρ : Π x : M, Module.AbsDensity ℝ (TangentSpace I x) W (Fin n)) : W :=
  if h : Manifold.DensityIntegrable I ρ then
    ∑' x : h.choose.1, ∫ y in (extChartAt I (x : M)).target ∩
      (extChartAt I (x : M)).symm ⁻¹' h.choose.2 x,
      Manifold.chartDensity I ρ x y ∂(finBasisOfFinrankEq ℝ E
        (Fact.out : finrank ℝ E = n)).addHaar
  else 0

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

end Statements
