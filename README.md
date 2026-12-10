# Pseudo-Riemannian geometry

We formalize in Lean 4 the geometry of pseudo-Riemannian metrics of arbitrary signature.
The index of a continuous nondegenerate symmetric form on a real vector bundle of finite rank
is locally constant. We construct the Levi-Civita connection and identify its affinely
parametrized geodesics with the Euler–Lagrange curves of $L(v)=g(v,v)/2$, whose fibre Hessian
is $g$. We derive the Gauss–Codazzi equations and the contracted Bianchi identity.

Let $g$ be a $C^2$ metric on a smooth Hausdorff manifold $M$ without boundary, of positive finite
dimension. Write $d\mu_g$ for its volume density and suppose its scalar curvature $R_g$ is
integrable with respect to $d\mu_g$. For every compactly supported symmetric $C^2$
covariant two-tensor $h$,

```math
\left.\frac{d}{ds}\right|_{s=0}\int_M R_{g+sh}\,d\mu_{g+sh}
= -\int_M \left\langle \operatorname{Ric}_g-\tfrac12 R_g g,\,h\right\rangle_g\,d\mu_g .
```

The formula holds on nonorientable manifolds. Applications include the Friedmann constraint for
closed Robertson–Walker data and the vacuum Einstein equations for four-dimensional de Sitter
space and the Kottler metric in static coordinates. On surfaces without boundary, the
Jackiw–Teitelboim field equations are equivalent to stationarity of the bulk action under
compactly supported variations.

## Build

Lean v4.34.1, Mathlib `d13f23b7`.

```bash
lake exe cache get
lake build --wfail PseudoRiemannian tests
python3 check-types.py --axioms
python3 check-types.py --imports
python3 check-types.py --test-axioms
```

The reference audit compares the public declaration types against an already-built checkout
of DSO at the extraction revision. It follows the original geometry module imports.

```bash
DSO_CHECKOUT=/path/to/DeSitterObservers lake env lean scripts/CheckDSOPort.lean
```

## Layout

| Path | Contents |
| --- | --- |
| `PseudoRiemannian/ToMathlib/Geometry/Manifold/PseudoRiemannian/` | Metric, curvature, Einstein tensor, stress-energy, warped products |
| `PseudoRiemannian/ToMathlib/Geometry/Manifold/VectorBundle/` | Covariant derivatives, Levi-Civita, pullbacks |
| `PseudoRiemannian/ToMathlib/Analysis/InnerProductSpace/Pseudo*` | Indefinite inner products |
| `PseudoRiemannian/FLRW/` | Closed FLRW data and causal structure |
| `PseudoRiemannian/DeSitterSpace.lean` | Four-dimensional de Sitter vacuum |
| `PseudoRiemannian/Mechanics/` | Symplectic and Lagrangian mechanics on the tangent and cotangent bundles |
| `PseudoRiemannian/SdS/` | Schwarzschild–de Sitter lapse, horizons and the vacuum equation in the static chart |
| `PseudoRiemannian/JT/` | Two-dimensional dilaton gravity and its bulk action principle on boundaryless surfaces |
| `tests/` | Examples that check the API |

`import PseudoRiemannian` exposes the library on Mathlib’s manifold API. On each fibre,
`PseudoInnerProductSpace` gives the metric map to the continuous dual. This map is invertible
in finite dimension. For a positive inner product it is surjective precisely when the space
is complete. The Einstein tensor and the equation $G+\Lambda g=\kappa T$ are defined on a
`CovariantDerivative`.

## Acknowledgments

This library sits on Mathlib's manifold, vector-bundle, and Riemannian API.
Sébastien Gouëzel, Patrick Massot, Michael Rothgang, Heather Macbeth, Floris van
Doorn, Nicolò Cavalleri, and Yury Kudryashov authored the underlying
fundamental work (smooth manifolds, `ContMDiff` / `MFDeriv`, vector bundles,
Riemannian bundles, connections, Levi-Civita, sprays, tensoriality, integral
curves, pullbacks). Myeongjin Kang (curvature / Bianchi), Michał Pacholski
(Hessian / Hom), David Loeffler (quadratic-form signature), the Tau Ceti
contributors, and OpenAI appear where their headers say so. File copyright and
`Authors` lines keep that provenance; this tree extends it to indefinite
signature and Einstein's equation.

## Provenance

Extracted from [`or4nge19/DeSitterObservers`](https://github.com/or4nge19/DeSitterObservers)
at `a78067fa`. The density and Stokes modules come from Noether
`68901e77`, adapted to the Mathlib pin above. Cotangent geometry, Cartan
calculus and Lagrangian mechanics come from DSO's matching Noether revision
`a44342eb`. The package builds with Mathlib as its sole direct dependency. The port retains
upstream declaration names. Importing the original Noether mechanics modules alongside this
library gives duplicate declarations, including `TangentBundle.trivializationAt_self_snd`.

The metric design follows the [Zulip discussion](https://leanprover.zulipchat.com/#narrow/channel/287929-mathlib4/topic/The.20future.20of.20pseudo-Riemannian.20manifolds/with/619509253)
and [Physlib PR 968](https://github.com/leanprover-community/physlib/pull/968).
The package generalizes declarations from the positive-definite connection
modules at the pinned Mathlib revision. Importing both versions in one
environment gives declaration-name conflicts.

For the geodesic spray see Lang, *Fundamentals of Differential Geometry*,
VII §7 and VIII §4. For metric and curvature variations see Besse, *Einstein
Manifolds*, Theorem 1.174 and §4.C. File headers and [NOTICE](NOTICE) record
the upstream contributions.
