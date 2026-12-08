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

## Provenance

Extracted from [`or4nge19/DeSitterObservers`](https://github.com/or4nge19/DeSitterObservers)
at `a78067fa`. Development files are that commit's blobs. Mathlib, Tau Ceti, OpenAI, and other
third-party headers are unchanged.

Jackiw–Teitelboim and the Schwarzschild–de Sitter lapse are not included: their
imports leave this development. The geodesic-spray test is not included:
`InteriorBoundary` imports Noether. The Kottler theorem itself is present.
