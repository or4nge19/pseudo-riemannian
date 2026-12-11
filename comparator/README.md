# Comparator: certified capstones

The [comparator](https://github.com/leanprover/comparator) judge (CI job `comparator.yml`) checks
that the theorems `comparator.Solution` exports have exactly the statements `comparator.Challenge`
declares, that the Challenge is written against Mathlib alone, and that every proof uses only
`propext`, `Quot.sound` and `Classical.choice`. The statements are the library's own, on its own
definitions, and the Challenge holds those definitions themselves: the library's source text, under
the library's names, extracted mechanically.

## Trust model

**The judge's rule.** `Comparator/Compare.lean` looks every constant up by name in the two exported
environments. A theorem listed in `config.json` is compared by name, universe parameters and type.
Every other constant reached from those types is compared whole (type, value, reducibility hints,
constructors and recursors), and the walk continues through its value. Axioms are checked on the
Solution. The module a constant comes from plays no part.

**The files.**

* `comparator/Challenge/…/X.lean` mirrors the library module `PseudoRiemannian.….X`: the listed
  definitions and statements of `X`, in source order, each inside the scopes, `variable`s, `open`s
  and notations it is declared in. A statement is proved by `sorry`; nothing else is. A mirror
  imports Mathlib and earlier mirrors only. `comparator/Challenge.lean` imports the mirrors.
* `comparator/Solution.lean` imports the library modules that contain the rows, and declares
  nothing. The judge's own comparison is the certificate: a definition of the Challenge passes only
  if it is the library's constant.
* `config.json` lists the rows, and every theorem Lean abstracted from a copied definition's proof
  obligations (`D._proof_n`), so that those are compared by statement and their axioms checked. It
  has no definition holes.
* `core.txt` lists the definitions and the rows. Every library theorem a definition cites is a
  row. Classes and structures are shared as themselves.

**Why mirrors.** A copy must be the library's constant exactly, including the names and statements
of the auxiliary declarations it cites. Lean abstracts the proofs inside a definition differently in
a module file and in a plain one, and it reuses an abstracted proof for every later obligation of
the same statement in the same file (`IsTopologicalAddGroup F`, `RingHomIsometric (RingHom.id 𝕜)`).
Each copy therefore sits in a module, in the mirror of its own file, after the copies that precede
it there, and sees the Mathlib modules its file saw.

**What is mechanical.** Every gate runs in the ordinary CI job, `.github/workflows/lean.yml`; the
comparator job never compiles the Solution outside the judge's sandbox.

| Gate | Checks |
|---|---|
| `scripts/check_comparator_core.sh` | Provenance. `scripts/comparator_core.lean` regenerates the mirrors, the imports, `theorem_names` and the census from the library source; any difference fails. CI never runs `--update`: the Challenge is frozen text. |
| `comparator/check-statements.py` | Shape. One `sorry` per row, each the whole proof of a statement; Challenge imports Mathlib and mirrors only; `Solution.lean` declares nothing; no definition holes. |
| `lake build Challenge Solution` | The Challenge compiles against Mathlib alone. |
| `scripts/check_shared_constants.sh` | The judge's walk, by name, from the `theorem_names`, under `comparator.Challenge` and `comparator.Solution`; the digests must be identical. |
| `check-types.py --axioms`, `--imports` | No `axiom`, `set_option` or `native_decide` in any Lean file, `comparator/` and `scripts/` included; the library's theorems use the three permitted axioms only. |

**The kernel may only shrink.** `kernel.txt` records, for every row, the library definitions and
statements its statement reaches and their source lines. The provenance gate fails when a number
grows, unless the commit regenerates the census and says why.

## Capstones

Every statement below carries the library's hypotheses unchanged. The library's docstrings say
which hypotheses are forced, and by which counterexample.

### Stokes

| Theorem | Certifies | Beats the source | Library |
|---|---|---|---|
| `DifferentialForm.densityIntegral_twistedExtDeriv_eq_densityIntegral_pullback` | Stokes for a twisted form on a locally polyhedral set (*Variétés* 11.3.4). | Corners allowed; `T2Space` only on an open `U ⊇ A ∩ K`; `A` polyhedral off an `H^k`-null set; the form `C¹` only at the points of `A ∩ K`; any injective outward-first `C¹` parametrization of `∂A`. | `DifferentialForm/StokesHausdorff` |
| `DifferentialForm.densityIntegral_extDeriv_eq_densityIntegral_pullback` | `∫_A dσ = ∫_{∂A} σ` for an ordinary form (11.2.3 (ii)). | Hausdorff and oriented only on `U`, not on `M`. | same |
| `DifferentialForm.densityIntegral_extDeriv_eq_zero` | `∫_M dσ = 0` for a compactly supported `C¹` form without boundary. | Hausdorff and oriented only on `U ⊇ K`; Hausdorffness cannot be dropped (`tests/Counterexamples/HausdorffWitness`). | same |
| `DifferentialForm.densityIntegral_extDeriv_eq_densityIntegral_pullback_of_linearIndependent` | Stokes on a region cut by finitely many constraints. | Transversality only off an `H^k`-null set; the model range itself may be cut by constraints. | same |
| `DifferentialForm.densityIntegral_extDeriv_eq_densityIntegral_pullback_of_sublevel` | Stokes on a pièce `{g ≤ 0}` (11.2.3). | `dg ≠ 0` only off an `H^k`-null subset of `{g = 0}`; Bourbaki asks it everywhere. | same |
| `DifferentialForm.densityIntegral_extDeriv_polyhedron_eq` | Stokes for a locally polyhedral set in a model space. | `σ` `C¹` only within `P` along `P ∩ K`; no smoothness or compactness of `P`. | `DifferentialForm/Stokes` |
| `DifferentialForm.densityIntegral_extDeriv_image_polyhedron_eq` | Stokes for the `C¹` image of a polyhedron. | `h` only `C¹` on `P`, so `h^* σ` is not `C¹`. | same |

### Orientations

| Theorem | Certifies | Beats the source | Library |
|---|---|---|---|
| `Manifold.exists_isOrientationOn_univ_iff` | Orientable iff a nowhere-vanishing `C^∞` top form exists (*Variétés* 10.2.4). | An orientation is the sign of a volume form, not data. | `DifferentialForm/VolumeForm` |
| `Manifold.IsOrientationOn.exists_differentialForm` | An orientation on an open `U` is, on any closed `s ⊆ U`, the sign of one `C^∞` top form. | Local in `U`. | same |

### The bundle of alternating maps

| Theorem | Certifies | Beats the source | Library |
|---|---|---|---|
| `ContMDiffVectorBundle.continuousAlternatingMap_of_contDiff` | The alternating-map bundle of `C^n` bundles is `C^n` when alternating precomposition is (*Variétés* 7.6.1–7.6.2). | The exact condition: see the next row. | `VectorBundle/ContinuousAlternatingMap` |
| `contDiff_compContinuousLinearMapCLM_of_contMDiffVectorBundle` | The condition is necessary. | Necessity, from one pair of bundles. | same |
| `ContMDiffVectorBundle.continuousAlternatingMap_of_leInfty` | `C^n` for every `n ≤ ∞`. | Over every nontrivially normed field; Mathlib master's instance asks `CharZero 𝕜`. | same |
| `ContMDiffVectorBundle.continuousAlternatingMap_of_neZero` | `C^n` for every `n`, `ω` included, when `(card ι)!` is nonzero in `𝕜`. | Positive characteristic. | same |
| `ContMDiffVectorBundle.continuousAlternatingMap_of_finiteDimensional` | `C^n`, `ω` included, on finite-dimensional model fibres. | Every characteristic. | same |
| `ContinuousAlternatingMap.contDiff_omega_compContinuousLinearMapCLM_iff` | Alternating precomposition is `C^ω` iff it is the diagonal of a continuous multilinear map. | An exact criterion at `ω`. | `FDeriv/ContinuousAlternatingMap/Omega` |

### ODEs and flows

| Theorem | Certifies | Beats the source | Library |
|---|---|---|---|
| `ContDiffOn.exists_contDiffOn_isIntegralCurveOn` | The `C^n` local flow of a `C^n` vector field on an open subset of a Banach space. | Joint `C^n` dependence on time and initial point, `1 ≤ n ≤ ∞`. | `ODE/LocalFlow` |
| `exists_contMDiffOn_isMIntegralCurveOn` | The `C^n` local flow on a boundaryless manifold. | Mathlib has local integral curves, not their smooth dependence. | `IntegralCurve/LocalFlow` |
| `IsMComplete.contMDiff_uncurry_flow` | `(t, x) ↦ φ_t x` is `C^n` on `ℝ × M` for a complete field. | The global flow, from completeness alone. | `IntegralCurve/FlowSmooth` |
| `ODE.contDiffAt_localFlow` | Smooth dependence on initial conditions. | Through Robbin's Picard functional. | `ODE/PicardFunctional` |
| `ContDiffOn.exists_contDiffOn_spray_flow` | The flow of a quadratic spray on a prescribed interval `(-T, T)`. | Any `T > 0`. | `ODE/Spray` |
| `norm_le_exp_integral_mul_add_integral_of_norm_deriv_le` | Grönwall's inequality. | Time-dependent integrable coefficients, an a.e. differential inequality. | `ODE/Gronwall` |
| `ODE_solution_unique_of_mem_Icc_right_of_hasDerivAt` | Uniqueness of solutions on `[a, b]`. | The equation only on `(a, b)`. | `ODE/ExistUnique` |

Cited by the definitions or statements above, and certified with them:
`ODE.contDiffAt_picardFunctional`, `ODE.isInvertible_fderiv_picardFunctional_comp_inr` and
`instIsManifoldThreeOfFour`.

### Definitions scheduled to change

The Challenge holds 24 definitions in 22 mirrors. When one of these changes the Challenge is
regenerated, and the change is a visible diff of the Challenge in review.

* `Manifold.densityIntegral`, `Manifold.DensityIntegrable`, `Manifold.chartDensity`,
  `Manifold.IsChartPartition`: the density integral is a sum of chart integrals; it moves to the
  Riesz–Markov–Kakutani `rieszMeasure`.
* `DifferentialForm` and the operators on it: the root `DifferentialForm` meets
  `Manifold.DifferentialForm` of Mathlib PR #45315.
* The metric class `PseudoInnerProductSpace` (below).

## Schedule: the metric rows

Levi-Civita existence and uniqueness, the local constancy of the index, the contracted Bianchi
identity, the Einstein vacuum solutions and the Levi-Civita divergence theorem reach
`PseudoInnerProductSpace` and declarations the co-importability work renames
(`IsLeviCivitaConnection`, `IsMetricCompatible`, `leviCivitaConnection`, `derivMetricTensor`,
`inner_bundle`). They are certified once the class and its names are final, so that the Challenge
holds the final definitions. A class is shared as itself, like any definition: the closure of
`PseudoRiemannian.isLocallyConstant_index`, two classes and four definitions in four mirrors, already
passes the judge's walk. The Hausdorff witness of `tests/Counterexamples` (26 definitions, one
inductive type, 13 rows) follows with them.

## Local checks

```bash
python3 comparator/check-statements.py      # shape: one sorry per row, imports, no holes
./scripts/check_comparator_core.sh          # provenance and the kernel census
lake build Challenge Solution               # the Challenge compiles against Mathlib alone
./scripts/check_shared_constants.sh         # the judge's walk, replicated
./scripts/check_comparator_core.sh --update # after a deliberate library change only
```

The judge itself runs in CI under `landrun` and `systemd-run`, with `lean4export`.
