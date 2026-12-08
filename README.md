# Pseudo-Riemannian geometry

A Lean 4 library of pseudo-Riemannian vector bundles, the Levi-Civita connection,
curvature, and Einstein's equation `G + Λ g = κ T`.

The statements sit on Mathlib's manifold API. Fibres carry a
`PseudoInnerProductSpace`; the Einstein tensor is a field on a
`CovariantDerivative`. Signatures are unrestricted. Vacuum, matter, and the
contracted Bianchi identity are theorems about that field. Warped products,
Robertson–Walker spacetimes, the Kottler family, and de Sitter space are
instances.

The metric is a continuous nondegenerate pairing on each fibre. It maps each vector
to a covector. In finite dimension this map is invertible. Even for a positive inner
product, surjectivity is equivalent to completeness (the Riesz representation theorem
and its converse). The index of a smooth finite-rank metric is locally constant. The kinetic Lagrangian `g(v,v)/2` has the metric as its
fibre Hessian, and its Euler–Lagrange trajectories are Levi-Civita geodesics.
For a covariant metric variation `h`, the Einstein–Hilbert first variation is
`−∫ ⟨G,h⟩ dvol` on a smooth Hausdorff manifold without boundary of positive finite dimension,
for a C² metric, a compactly supported symmetric C² variation and integrable scalar-curvature
density.
The volume density works on nonorientable manifolds.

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

`import PseudoRiemannian` is the curated surface.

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
`a44342eb`. The package builds with Mathlib as its sole direct dependency.

The metric design follows the [Zulip discussion](https://leanprover.zulipchat.com/#narrow/channel/287929-mathlib4/topic/The.20future.20of.20pseudo-Riemannian.20manifolds/with/619509253)
and [Physlib PR 968](https://github.com/leanprover-community/physlib/pull/968).
The package generalizes declarations from the positive-definite connection
modules at the pinned Mathlib revision. Importing both versions in one
environment gives declaration-name conflicts.

For the geodesic spray see Lang, *Fundamentals of Differential Geometry*,
VII §7 and VIII §4. For metric and curvature variations see Besse, *Einstein
Manifolds*, Theorem 1.174 and §4.C. File headers and [NOTICE](NOTICE) record
the upstream contributions.
