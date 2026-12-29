# Pseudo-Riemannian geometry

We formalize in Lean 4 the geometry of pseudo-Riemannian metrics of arbitrary signature.
The index of a continuous nondegenerate symmetric form on a real vector bundle of finite rank
is locally constant, so signature is a theorem rather than data. We construct the Levi-Civita
connection and identify its affinely parametrized geodesics with the Euler–Lagrange curves of
*L(v) = g(v, v)/2*, whose fibre Hessian is *g*. We derive the Gauss–Codazzi equations and the
contracted Bianchi identity.

Let *g* be a C² metric on a Hausdorff C³ manifold *M* without boundary, of positive finite
dimension, and let Λ be a constant. For a compactly supported symmetric C² covariant two-tensor
*h*, put *gₛ = g + sh* for *s* near zero. The relative Einstein–Hilbert action
*S(s)* = ∫<sub>*M*</sub> [(*R*<sub>*gₛ*</sub> − 2Λ) dμ<sub>*gₛ*</sub> − (*R*<sub>*g*</sub> − 2Λ)
dμ<sub>*g*</sub>] has first variation

> *S*′(0) = −∫<sub>*M*</sub> ⟨Ric<sub>*g*</sub> − ½ *R*<sub>*g*</sub> *g* + Λ*g*, *h*⟩<sub>*g*</sub> dμ<sub>*g*</sub>.

No integrability of *R*<sub>*g*</sub> is assumed, and *M* need not be orientable or compact;
when *R*<sub>*g*</sub> dμ<sub>*g*</sub> is integrable, the same formula with Λ = 0 is the first
variation of the total scalar curvature. Four-dimensional de Sitter space has infinite volume, so
its integrand (*R* − 2Λ) dμ is not integrable, yet it is a critical point of the relative action
with Λ = 3/ℓ².
Let a matter action *S*<sub>m</sub> have first variation ½ ∫<sub>*M*</sub> ⟨*T*, *h*⟩<sub>*g*</sub>
dμ<sub>*g*</sub> along *gₛ*, for a continuous symmetric *T*. Then *S* + 2κ*S*<sub>m</sub> is
stationary under every such variation if and only if *g* solves Einstein's equation
Ric<sub>*g*</sub> − ½ *R*<sub>*g*</sub> *g* + Λ*g* = κ*T*, for every coupling κ (κ = 8π*G* in
physical units). The first variation of a relative matter Lagrangian
∫<sub>*M*</sub> [(½ *G*<sup>−1</sup>(α, α) + *c*) dμ<sub>*G*</sub> − (½ |α♯|² + *c*) dμ<sub>*g*</sub>]
along *G* = *g* + *sh* holds for a continuous metric, covector field α, function *c* and
compactly supported *h*, on manifolds with corners. A C¹ scalar field φ with continuous potential
*V*(φ) is such a matter model, with *T* = dφ ⊗ dφ − (½ |∇φ|² + *V*(φ)) *g*. The coupled
Einstein–scalar system asks φ to be C² and adds the Klein–Gordon equation □φ = *V*′(φ), which
Einstein's equation implies only where dφ ≠ 0. Varying the field, the first variation of the
scalar action along φ + *s*ψ is ∫<sub>*M*</sub> ψ (□φ − *V*′(φ)) dμ<sub>*g*</sub> for compactly
supported ψ; so for κ ≠ 0, φ of class C² and *V* of class C¹, the total action is stationary in
the metric and in the field if and only if (*g*, φ) solves the Einstein–scalar system. Solutions:
de Sitter space with a constant field at a critical point of *V*, and the coordinate φ(*x*) = *x*
of the flat line.
Applications include the Friedmann constraint for closed Robertson–Walker data and the vacuum
Einstein equations for four-dimensional de Sitter space and, in static coordinates, for every
warped product carrying the Kottler metric. On surfaces without boundary, the Jackiw–Teitelboim
field equations are equivalent to stationarity of the relative bulk action under compactly
supported variations.

Causality is developed for cone structures, after Minguzzi, and the metric is a corollary. A
time-oriented Lorentzian metric that is locally Lipschitz in charts is causally plain
(`PseudoRiemannian.TimeOrientation.isCausallyPlain_coneStructure_of_locallyLipschitz`), so push-up
holds for it; on a continuous cone structure with √|t| cones, crossing of Cauchy slices fails. The
causal ladder uses Minguzzi's definitions: global hyperbolicity is causality with compact causal
emeralds *J*⁺(*K*₁) ∩ *J*⁻(*K*₂), and compact emeralds make *J* closed on every Hausdorff manifold,
with no causality or closed-cone hypothesis (`Manifold.ConeStructure.isClosed_causalLE_of_isCompact`).
On a metrizable manifold where every point has a nonempty chronological past and future,
a Cauchy hypersurface in O'Neill's sense is closed and achronal, and its complement is
*I*⁻(*S*) ∪ *I*⁺(*S*). For a causally plain cone structure every inextendible causal curve
meets it (`Manifold.ConeStructure.isCauchyHypersurface_iff_forall_isCausalCurveOn`).
On a paracompact Hausdorff finite-dimensional C¹ manifold with a closed cone bundle, these
hypotheses also give global hyperbolicity. For any compact *K* and Cauchy hypersurface *S*,
*S* ∩ (*J*⁺(*K*) ∪ *J*⁻(*K*)) is compact. In particular compactness is
independent of the choice of Cauchy hypersurface. A time function with Cauchy levels at every
attained value is proper into its image exactly when one such hypersurface is compact.

A Cauchy time function is onto and covers the real line along every inextendible causal
curve. On a metrizable manifold with nonempty chronological past and future at each point,
causal plainness makes this equivalent for a surjective time function to having Cauchy
levels. The [square-root plane](tests/Counterexamples/TimeFunction.lean) separates these
conditions. Every inextendible timelike curve sees all values of `t + arctan x`, while
the inextendible causal line at `t = 0` misses `π / 2`.

The **Hawking–King–McCarthy–Malament theorem** (`PseudoRiemannian.TimeOrientation.hkmm`): a
bijection of two smooth strongly causal Lorentzian manifolds of equal dimension at least three
that preserves and reflects chronology is a smooth conformal diffeomorphism. No continuity is
assumed. It also preserves the timecones (`PseudoRiemannian.TimeOrientation.hkmm_timecone`).
The proof reads coordinates from intersections of light cones near a point, so it does not
use null geodesics as curves. Malament's extension to distinguishing spacetimes is not included.

For locally Lipschitz curves on any real interval in an extended metric space, any almost
everywhere metric derivative integrates to the variation
(`LocallyLipschitzOn.eVariationOn_eq_lintegral_of_tendsto_edist_div`).
On a Riemannian manifold the metric derivative equals the speed at differentiability points.
This gives Cauchy levels for functions steep with respect to a complete auxiliary metric,
including in infinite dimension (`Manifold.ConeStructure.IsSteep.isCauchyHypersurface`).

On a finite-dimensional time-oriented manifold with continuous Lorentzian metric, every
temporal function is steep for some continuous auxiliary Riemannian metric. This metric
need not be complete. For a multiple of the Wick form of dT, the largest allowed multiplier
is ½ in dimensions at least two and 1 on a time line. Dividing the Wick form by twice the
gradient square therefore identifies auxiliary steepness with Lorentzian unit steepness
in dimensions at least two (`PseudoRiemannian.TimeOrientation.isUnitSteep_iff_isSteep`).
The time-line example `T = 3t/4` shows why the dimension matters. When the auxiliary
metric can vary, neither bound implies the other. To test Lorentzian unit steepness of a
C¹ function it suffices to bound proper-time speed on future timelike vectors alone.

The Gauss lemma holds on the interior of the domain of the exponential map, for a C¹
Levi-Civita connection of any signature on a manifold with corners, with no normal neighbourhood
(`CovariantDerivative.IsPseudoLeviCivitaConnection.inner_mfderiv_expAt_radial`). Parallel transport
along a C¹ curve on any interval is a continuous linear equivalence, an isometry for every metric
connection (`CovariantDerivative.parallelTransportAlong`); the null, weak, dominant and strong energy
conditions are fibrewise predicates on bilinear forms, with the perfect-fluid criteria as theorems.

The **Penrose singularity theorem** (`PseudoRiemannian.TimeOrientation.penrose`) gives future
null geodesic incompleteness in a connected boundaryless spacetime with a noncompact Cauchy
hypersurface, a closed future trapped surface and null convergence.

The proof first finds a future null normal that generates the boundary of the causal future
of the surface for its whole forward lifetime. This step uses no curvature inequality. If
every normal entered the chronological future, the points reached before entry would form a
compact set by `isCompact_image_maximalIntegralCurve_of_forall_exit`. The normalized normals
project properly to the parameter manifold of the immersion, which need not be Hausdorff.

Null convergence **on that boundary alone** bounds the affine lifetime. With initial expansion
minus the dimension of the immersed surface, the maximal forward interval is [0, b) with
0 < b ≤ 1. Its tangent lift escapes every compact set and the geodesic itself eventually
leaves the causal past of every compact set as affine time approaches b
(`exists_futureNullNormal_generating_frontier`). The underlying escape lemma applies to
families of trajectories of a C¹ vector field tangent to the boundary of a Hausdorff
Banach manifold with corners
(`tendsto_maximalIntegralCurve_cocompact`).
A second formulation uses a time function with Cauchy levels that fails to be proper into
its image (`penrose_of_not_isProperTimeFunction`).

The integral criteria below also hold on disconnected spacetimes. It suffices that
the trapped surface meet a component where the Cauchy slice is noncompact. A compact
future boundary projects onto the slice in each component it meets. In the
[punctured time line](tests/Counterexamples/Projection.lean), the half-integers form
a noncompact Cauchy hypersurface with a compact slice in the source component.

For a surface of dimension $d$ with initial expansion $-d$, the weighted theorem
`exists_futureNullNormal_generating_frontier_of_integral_ricci_ge` gives the same
escape conclusions with any positive bound $B$. The required lower bound is

$$
\int_0^b (1-t/b)^2 \operatorname{Ric}(\dot\gamma,\dot\gamma)\,dt
\;\ge\;d/B-d .
$$

It suffices to test lengths arbitrarily close to $B$ from above on each normalized
generator staying on the boundary, whenever those lengths lie in its domain. In
particular, a deficit $0 \le \varepsilon < d$ gives $B=d/(d-\varepsilon)$.

For incompleteness alone, `penrose_of_eventually_le_integral_ricci` uses the ordinary
integral of null Ricci curvature. On each complete normalized generator of the future
horismos it must eventually stay above a constant strictly greater than $-d$.
The constant and the starting time may vary by generator. More generally, a single
violating index test on each such generator suffices (`penrose_of_integral_ricci_gt`).

Under Einstein's equation, `penrose_of_nullEnergy` needs only nonnegative coupling and
the null energy condition on the boundary. The quantitative result
`exists_futureNullNormal_generating_frontier_of_nullEnergy` restricts the field equation
itself to that boundary.

[Two spatially flat models](tests/Counterexamples/Contracting.lean) separate the
hypotheses. For the metrics $e^{-2t}(dt^2-dx^2)$ and $e^{-2\sin t}(dt^2-dx^2)$ the
zero-time slice is noncompact and Cauchy. A round sphere in that slice is strictly
future trapped exactly when its dimension is positive and its radius exceeds one.
The first metric satisfies null convergence and is future null incomplete. In the
second metric all null geodesics are complete, and Ricci curvature is negative
on a null vector on the frontier. The completeness proof only needs a lower bound
for the conformal exponent along each individual flat null line.

## Build

Lean v4.36.0, Mathlib `fc4f59e5`.

```bash
lake exe cache get
lake build --wfail PseudoRiemannian tests
python3 check-types.py --axioms
python3 check-types.py --imports
python3 check-types.py --test-axioms
python3 check-types.py --census
```

`import PseudoRiemannian` imports every library module. `--imports` checks the transitive
axiom dependencies of every library declaration, including opaque data and generated
constants. `--census` reads the compiled library
together with Mathlib and fails on any duplicate statement, wrapper, deprecated or private
declaration, or import of `ToMathlib/Geometry` from a lower layer, that
`scripts/census-baseline.json` does not already record; the baseline only shrinks. A new entry
passes only as a reviewed exception in `scripts/census-exceptions.json`, with its reason.

The reference audit compares the public declaration types against an already-built checkout of DSO
at the extraction revision, following the original geometry module imports.

```bash
DSO_CHECKOUT=/path/to/DeSitterObservers lake env lean scripts/CheckDSOPort.lean
```

## Comparator

[`Challenge.lean`](Challenge.lean) imports only Mathlib and states seven theorems over verbatim
copies of the library definitions they use. [`Solution.lean`](Solution.lean) proves the same
statements from the library. [`comparator.json`](comparator.json) lists these seven targets.

* `levi_civita` gives existence, regularity and uniqueness on differentiable germs for a Cⁿ⁺¹
  metric on a Cⁿ⁺² manifold with corners.
* `einstein_conservation` proves div G = 0 for every C² Levi-Civita connection and div T = 0
  for every solution with nonzero coupling. Testing the current identity on differentiable
  vector fields detects all components of the divergence.
* `einstein_hilbert` equates stationarity of the relative Einstein–Hilbert action plus 2κ times
  a matter action with G + Λg = κT.
* `stokes` gives all three parts of Bourbaki 11.3.4 for twisted forms using intrinsic densities
  on both manifolds. The integral of dη is independent of the set between the interior and
  the domain. Local polyhedrality along the support gives boundary integrability, and
  integrability gives the boundary formula.
* `orientable_iff_volume_form` equates orientability of the tangent bundle with existence of
  a nowhere-vanishing smooth top form on a Hausdorff σ-compact smooth manifold with corners.
* `index_locally_constant` gives local constancy of the negative index of a continuous metric
  on a real vector bundle over any base.
* `penrose` assumes null convergence on the boundary of the causal future of a closed
  future trapped surface. A noncompact Cauchy hypersurface or a time function with Cauchy
  levels nonproper onto its image implies future null incompleteness. The theorem gives a
  normalized generator of that boundary, its exact forward interval and escape of both
  position and tangent lift at its finite endpoint.

The action and Stokes's formula both integrate fields of `Module.AbsDensity`. The action takes
a C² metric of any signature on a Hausdorff boundaryless C³ manifold of positive finite
dimension. The stress tensor is continuous and symmetric and gives the first variation of the
matter action. The gravitational densities are subtracted before integration, so compactly
supported symmetric C² variations require neither an orientation nor integrability of the
scalar curvature.

The [comparator](https://github.com/leanprover/comparator) judge runs on Linux.
Lean CI also runs the preliminary check below. It loads Challenge and Solution in
separate Lean environments and compares the seven theorem signatures. For every other
declaration reached from those signatures, it compares the full kernel declaration
using Lean's expression equality. A separate traversal checks the Solution proofs,
including opaque definitions, for axioms beyond `propext`, `Quot.sound` and
`Classical.choice`. The Linux judge provides the sandboxed comparison.

```bash
lake build Challenge Solution
scripts/check_comparator.sh
```

## Layout

| Path | Contents |
| --- | --- |
| `PseudoRiemannian/ToMathlib/Geometry/Manifold/PseudoRiemannian/` | Metrics, curvature in charts, isometries, submanifolds, warped products, Einstein tensor, variational formulas, the Gauss lemma, causal plainness, energy conditions; the Hodge star of a `C^n` metric, twisted and oriented, the metric volume form, Gauss's law with no orientation, and `F ∧ ⋆G = ⟪F, G⟫ vol` on sections with the energy density as a density |
| `PseudoRiemannian/ToMathlib/Geometry/Manifold/VectorBundle/` | Covariant derivatives, Levi-Civita, curvature, pullbacks, parallel transport, geodesics and the exponential map; sections as a module over the functions, invertible bundle morphisms as isomorphisms of sections; pairings of bundles and the exterior product in bundles of alternating maps; the Hodge star of a bundle metric as a `C^n` section, values in any vector bundle; the `C^n` metric pairing of bundle-valued forms along a pairing |
| `PseudoRiemannian/ToMathlib/Geometry/Manifold/DifferentialForm/` | Differential forms, with values in a normed space or in a vector bundle (`DifferentialForm.Valued`, the exterior product through a pairing); densities and their integrals, Stokes |
| `PseudoRiemannian/ToMathlib/Geometry/Manifold/Causality/` | Cone structures, causal and timelike curves, the relations `J`, `I`, `E` and the causal order; strong causality, the limit-curve theorems, the causal ladder, global hyperbolicity, Cauchy hypersurfaces, the projection onto them along a timelike flow and Penrose's compactness step; chronological isomorphisms are conformal (`ChronologicalIso/`) |
| `PseudoRiemannian/ToMathlib/Analysis/InnerProductSpace/Pseudo*` | Indefinite inner products; the metric volume form of an orientation, the Hodge star and the metric pairing of forms with values in any real topological vector space, every signature: `⋆⋆`, `α ∧ ⋆β = ⟪α, β⟫ vol`, naturality, two metrics, conformal invariance in the middle degree, smoothness in the metric |
| `PseudoRiemannian/FLRW/` | Closed Friedmann–Lemaître–Robertson–Walker data and causal structure |
| `PseudoRiemannian/DeSitterSpace.lean` | Four-dimensional de Sitter space |
| `PseudoRiemannian/Mechanics/` | Symplectic and Lagrangian mechanics on the tangent and cotangent bundles; the Hamiltonian vector field of a strongly nondegenerate form, its naturality, and the symplectomorphism group |
| `PseudoRiemannian/SdS/` | Schwarzschild–de Sitter: lapse, horizons and the vacuum equation in the static chart |
| `PseudoRiemannian/JT/` | Jackiw–Teitelboim gravity on `dS₂`: field equations, bulk action principle, time orientation, causal order and `O⁺(2,1)` covariance |
| `tests/` | Examples, countermodels and checks of the API |

On each fibre, `PseudoInnerProductSpace 𝕜 E` is a continuous, conjugate-symmetric, nondegenerate
form `pseudoInner 𝕜 v w` over `ℝ` or `ℂ`. It does not extend `Inner`, so an inner product and an
indefinite form coexist on one space, and on an inner product space the form is Mathlib's `inner`
(`pseudoInner_eq_inner`). In finite dimension the form identifies `E` with its continuous dual
(`PseudoInnerProductSpace.flatEquiv`). For positive inner products, Mathlib's Riesz map
`InnerProductSpace.toDualMap` is surjective exactly when the space is complete
(`InnerProductSpace.surjective_toDualMap_iff_completeSpace`).

The Einstein tensor *G = Ric − (scal/2) g* is defined for a `CovariantDerivative`. Einstein's
equation *G + Λg = κT* is a statement about the metric, `PseudoRiemannian.SatisfiesEinstein`,
read on its Levi-Civita connection, and every metric-compatible torsion-free connection has the
same Einstein tensor (`CovariantDerivative.IsPseudoLeviCivitaConnection.einsteinTensor_eq`). For
other connections it is not: a flat connection has *G = 0* whatever the metric. Neither half of
the Levi-Civita condition can be dropped: the tests give a flat torsion-free connection and a flat
metric connection with torsion, both with *G = 0*, for a conformally flat metric that is not
vacuum (`EinsteinCountermodelsTest.einsteinTensor_trivialTangent_and_not_satisfiesEinstein`,
`EinsteinCountermodelsTest.einsteinTensor_weitzenboeck_and_not_satisfiesEinstein`).
Einstein's equation of a metric is natural: solutions pull back along `C³` local isometries
between manifolds of the same dimension, and the equation is invariant under surjective ones
(`PseudoRiemannian.satisfiesEinstein_mpullbackBilin_iff`). A `C²` local isometry of `C^n`
metrics is `C^(n+1)` at interior points (`PseudoRiemannian.contMDiffAt_succ_of_isometry`, from
the transformation law of the Christoffel symbols), so on manifolds without boundary the same
holds for `C²` maps between `C²` metrics
(`PseudoRiemannian.satisfiesEinstein_mpullbackBilin_iff_of_two`). Isometries are objects with a
regularity parameter (`PseudoRiemannian.IsIsometricAt`, `IsLocalIsometryAt`,
`IsIsometricImmersion I J n`, `Diffeomorph.IsIsometry`); the isometry group is a subgroup of the
group of diffeomorphisms (`PseudoRiemannian.isometryGroup`, `Diffeomorph.instGroup`) and does not
depend on the regularity of `C²` isometries (`PseudoRiemannian.isometryGroup_eq`); every linear
isometry of tangent spaces of a pseudosphere is the differential of a unique ambient isometry
(O'Neill 4.30, `PseudoRiemannian.existsUnique_linearIsometry_pseudosphere`). The static region of the
Kottler metric is nonempty exactly when *m* ≤ 0 or 9*m*²Λ < 1
(`PseudoRiemannian.SdS.exists_lapse_pos_iff`). The test suite builds Schwarzschild–de Sitter end
to end and checks that for *m* ≠ 0 the Schwarzschild metric is Ricci-flat and flat at no point.

Signature, dimension and time orientation are readouts, not structure. The general theorems
assume no signature and no dimension beyond the ones their statements force (trace reversal
outside dimension two, for instance); Lorentzian and four-dimensional statements are corollaries.
The curvature tensor is *R*(*X*, *Y*) = ∇<sub>*X*</sub>∇<sub>*Y*</sub> −
∇<sub>*Y*</sub>∇<sub>*X*</sub> − ∇<sub>[*X*, *Y*]</sub>, the negative of O'Neill's; Ricci and
scalar curvature agree with his. The Laplacian is div grad, the d'Alembertian in Lorentzian
signature. Lorentzian means coindex one, signature (+, −, …, −), as in Physlib, and timelike
means ⟪*v*, *v*⟫ > 0; O'Neill's statements, in the signature (−, +, …, +), transfer by *g* ↦ −*g*
(`PseudoRiemannian.negMetric`), and the physics files keep their mostly-plus metrics and state
their causal claims for −*g*. A time orientation (`PseudoRiemannian.TimeOrientation`) is a
choice of timecones, locally those of a continuous timelike vector field; on a Lorentzian manifold
its future causal cones form a cone structure (`TimeOrientation.coneStructure`), continuous for a
continuous metric, and all causal relations are those of the cone structure engine. On the curved
surface `dS₂` the tangential projection of the ambient time gives one
(`PseudoRiemannian.JT.ambientTime`):
`p ≤ q` iff `η (p, q) ≥ 1` with the time increasing, `p ≪ q` iff `η (p, q) > 1` with the time
increasing, and orthochronous isometries of `ℝ^{1,2}` preserve both. There is deliberately no
bundled `Spacetime` structure: it would be a wrapper with no consumer.

The library generalizes Mathlib's Riemannian bundles, metric connections and Levi-Civita
connection to indefinite signature. Its names insert `Pseudo` before the metric noun
(`IsPseudoMetricCompatible`, `IsPseudoLeviCivitaConnection`, `pseudoLeviCivitaConnection`,
`ContMDiffAt.pseudoInner_bundle`), so it imports together with all of Mathlib
(`tests/JointImport.lean`, built in CI). A Riemannian bundle is a pseudo-Riemannian bundle
(`IsContMDiffRiemannianBundle.toIsContMDiffPseudoRiemannianBundle`), and Mathlib's metric
compatibility, Levi-Civita predicate and Levi-Civita connection are the positive definite cases
(`CovariantDerivative.isLeviCivitaConnection_iff_isPseudoLeviCivitaConnection`).

## Owed

- Upstream: generalize Mathlib's Riemannian bundle, metric-connection and Levi-Civita files to
  indefinite signature in place, which retires the `Pseudo` names and their bridges.
- The identification of the musical map of `PseudoInnerProductSpace` with Mathlib's
  `InnerProductSpace.toDualMap` for positive inner products.
- A single dominating covariance statement: a C² metric from a C¹ Levi-Civita connection,
  `IsManifold 3` from a C² tangent bundle, and the `fderivWithin` law at corners.
- Calabi–Hartman: isometries of class C¹.
- The contracted Bianchi identity at low regularity.
- Normal coordinates as definitions; uniqueness of the extremal curves of O'Neill 5.34;
  rigidity of local isometries (O'Neill 3.62).
- Causality: the equality of the Lipschitz causal relation with O'Neill's piecewise-smooth one at
  C² and with chains of C¹ segments at C^{1,1}; that a Cauchy hypersurface is a topological
  hypersurface, the remaining rungs of the ladder (stable ⇒ strong causality, Hawking–Sachs),
  existence of smooth temporal splittings, Lorentzian distance and the Cauchy problem.
- For both forms of Penrose's theorem the complete Minkowski plane isolates the trapped
  surface condition. Its two-point sphere shows that nonpositive expansion does not suffice.
  An empty source shows why the surface must be nonempty. In three-dimensional Minkowski
  space the [past unit hyperbola](tests/Counterexamples/Hyperbola.lean) is properly embedded
  with noncompact image. Every future null normal `k` has expansion `-k.1 / cosh x < 0` at
  parameter `x`, yet the spacetime is future null complete. This isolates compactness of
  the source. Restricting to any nondegenerate compact interval preserves the formula
  at both endpoints and isolates the boundaryless-source assumption. The oscillating
  metric isolates frontier null convergence.
  Separate countermodels for compact Cauchy slices and disconnected spacetimes remain open.
- General Jacobi fields, the full second variation formula and conjugate points
  (O'Neill, chapters 8 and 10).
- A measure on manifolds from a density: the density integral is a sum of chart integrals, not
  the integral of a `Measure`; the divergence theorem on manifolds with boundary (it is proved
  here for boundaryless manifolds).
- Definitions of the Einstein–Hilbert and matter actions behind the variational statements, and
  a constructed Kottler metric (the library theorems take it as a hypothesis).
- The Kretschmann invariant.
- A non-constant Einstein–scalar solution in dimension ≥ 2.
- Compiled countermodels for the hypotheses whose necessity no test yet witnesses: the
  variational, divergence-theorem, null-focusing and Robertson–Walker light-cone statements, the
  Levi-Civita hypothesis and compact support in the action principle.
- The DSO port audit (`scripts/CheckDSOPort.lean`) after the generalizations, and after the
  removal of the deprecated aliases that kept the original names.

## Acknowledgments

This library sits on Mathlib's manifold, vector-bundle, and Riemannian API.
Sébastien Gouëzel, Patrick Massot, Michael Rothgang, Heather Macbeth, Floris van
Doorn, Nicolò Cavalleri, and Yury Kudryashov authored the underlying
fundamental work (smooth manifolds, `ContMDiff` / `MFDeriv`, vector bundles,
Riemannian bundles, connections, Levi-Civita, sprays, tensoriality, integral
curves, pullbacks). Other contributors include Myeongjin Kang (curvature / Bianchi),
Michał Pacholski (Hessian / Hom), and David Loeffler (quadratic-form signature). File copyright and
`Authors` lines keep that provenance; this tree extends it to indefinite
signature and Einstein's equation.

## Provenance

Extracted from [DSO at `a78067fa`](https://github.com/or4nge19/DeSitterObservers/tree/a78067faed28a9bb33a6b0952d8843e078dbe01f).
The package builds with Mathlib as its sole direct dependency.

The fibrewise metric follows [Sébastien Gouëzel’s proposal](https://leanprover.zulipchat.com/#narrow/channel/287929-mathlib4/topic/The.20future.20of.20pseudo-Riemannian.20manifolds/near/619490991).
[Physlib PR 968](https://github.com/leanprover-community/physlib/pull/968) develops the same approach.

File headers and [NOTICE](NOTICE) record the upstream contributions.

## References

- Barrett O'Neill, *Semi-Riemannian Geometry With Applications to Relativity*, Academic Press
  (1983). The main reference for the geometry; module docs cite it by number.
- S. W. Hawking, A. R. King and P. J. McCarthy, *A new topology for curved space–time which
  incorporates the causal, differential, and conformal structures*, J. Math. Phys. 17 (1976).
- David B. Malament, *The class of continuous timelike curves determines the topology of
  spacetime*, J. Math. Phys. 18 (1977).
- Serge Lang, *Differential and Riemannian Manifolds*, Springer GTM 160 (1995). Theorem 7.1 of
  Chapter VII constructs the canonical spray from the kinetic energy; Theorem 4.2 of Chapter VIII
  identifies it with the spray of the metric connection.
- N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 11.2.3 and
  11.3.4 (the Stokes formula).
- Arthur L. Besse, [*Einstein Manifolds*](https://doi.org/10.1007/978-3-540-74311-8) (1987).
  Theorem 1.174(d) gives the variation of the Ricci tensor and 1.174(e) that of scalar curvature.
  Proposition 4.17 gives the first variation of total scalar curvature on a compact Riemannian
  manifold.
- Robert M. Wald, *General Relativity*, University of Chicago Press (1984), for the constraint
  equations.
- W. Cui and D. K. Kolchmeyer, *A de Sitter anti-scrambling algebra*, arXiv:2607.13665 (2026),
  for the Jackiw–Teitelboim and Schwarzschild–de Sitter files.
