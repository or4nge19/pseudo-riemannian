# Pseudo-Riemannian geometry

A Lean 4 library of pseudo-Riemannian vector bundles, the Levi-Civita connection,
curvature, and Einstein's equation `G + Λ g = κ T`.

The statements sit on Mathlib's manifold API. Fibres carry a
`PseudoInnerProductSpace`; the Einstein tensor is a field on a
`CovariantDerivative`. Signatures are unrestricted. Vacuum, matter, and the
contracted Bianchi identity are theorems about that field. Warped products,
Robertson–Walker spacetimes, the Kottler family, and de Sitter space are
instances.

## Build

Lean v4.34.1, Mathlib `d13f23b7`.

```bash
lake exe cache get
lake build PseudoRiemannian
```

## Layout

| Path | Contents |
| --- | --- |
| `PseudoRiemannian/ToMathlib/Geometry/Manifold/PseudoRiemannian/` | Metric, curvature, Einstein tensor, stress-energy, warped products |
| `PseudoRiemannian/ToMathlib/Geometry/Manifold/VectorBundle/` | Covariant derivatives, Levi-Civita, pullbacks |
| `PseudoRiemannian/ToMathlib/Analysis/InnerProductSpace/Pseudo*` | Indefinite inner products |
| `PseudoRiemannian/FLRW/` | Closed FLRW data and causal structure |
| `PseudoRiemannian/DeSitterSpace.lean` | Four-dimensional de Sitter vacuum |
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
at `a78067fa`. Third-party Mathlib and related headers are unchanged.
`FromMathlib` bricks the geometry imports (total-space charts, vertical bundle,
vector-field brackets, open-submanifold derivative) live in this tree.
This branch includes the density-integral layer (`DivergenceTheorem`,
`EinsteinHilbert`, `FundamentalLemma`, `ScalarCurvatureAdjoint`,
`WeightedEinsteinHilbert`, `KineticLagrangian`, `FLRW/SymplecticForm`),
copyright Matteo Cipollina. Those statements call the Noether density-integral
modules for Stokes. Jackiw–Teitelboim, the Schwarzschild–de Sitter layer,
`InteriorBoundary`, and the geodesic-spray flow are not included.
