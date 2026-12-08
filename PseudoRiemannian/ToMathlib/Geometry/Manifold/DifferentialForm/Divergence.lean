/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import PseudoRiemannian.ToMathlib.LinearAlgebra.Alternating.Trace
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.DifferentialForm.DensityForm
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.DifferentialForm.InteriorProduct
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.DifferentialForm.Stokes
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.DifferentialForm.VolumeDensity

/-!
# The divergence theorem

Bourbaki, *Variétés* 11.3.4 at `η = i_X μ`: the divergence theorem is Stokes for the odd
`k`-form `η x o = i_{X x} (ofDensity μ x o)`, the contraction of a vector field with the twisted
top form of a density (`DifferentialForm.ofDensity`, `DensityForm.lean`). No orientation of `M`,
no definition of the divergence, no measure on `M`: a divergence enters as any function `div`
with `d̃ (i_X μ) = div • μ`. This file owns:

* `DifferentialForm.densityIntegral_twistedExtDeriv_eq_zero`: Stokes for a twisted form without
  boundary, `∫_M d̃ η = 0` for an odd `C¹` form of compact support (the case `A = univ`, `Z = ∅`,
  `M₀ = ∅` of `densityIntegral_twistedExtDeriv_eq_densityIntegral_pullback_of_t2Space`).
* `DifferentialForm.curryLeft_ofDensity_neg`: `i_X (ofDensity μ)` is odd in the orientation.
* `DifferentialForm.densityIntegral_divergence_eq_flux` (with boundary: `∫_A d̃ (i_X μ)` is the
  flux of `X` through the regular boundary of `A`, along any admissible parametrization) and
  `DifferentialForm.densityIntegral_divergence_eq_zero` (closed case); the regularity of
  `i_X (ofDensity μ)` is `DifferentialForm.contMDiffAt_ofDensity` and
  `DifferentialForm.contMDiffAt_curryLeft`.
* `DifferentialForm.densityIntegral_smul_eq_flux_of_divergence`,
  `DifferentialForm.densityIntegral_smul_eq_zero_of_divergence`: the same for every `div` with
  `d̃ (i_X μ) = div • μ`; `Manifold.densityIntegral_smul_volumeDensity_eq_zero_of_divergence`:
  `μ = volumeDensity g`, `g` a `C¹` field of nondegenerate bilinear forms of any signature.

**Hypotheses.**
* Twisted forms, no orientation of `M`: a strengthening (`orientedDensity_eq_of_odd`).
* `IsManifold I 2 M`, `T2Space M`: ROUTE (the Stokes headline's, Stokes.lean); not shown forced.
* `BoundarylessManifold I M` (closed case): FORCED (paper: `[0, ∞)`, `X = -φ ∂ₓ` with `φ` a bump,
  `φ(0) ≠ 0`: `∫ div X = φ(0) ≠ 0`).
* Compact support of `X`: FORCED (paper: `ℝ`, `X = tanh x ∂ₓ`, `μ = dx`: `∫ div X = 2`).
* `X` and the chart density of `μ` of class `C¹` on the support: FORCED (paper: `c` the Cantor
  function, `X = c φ ∂ₓ`: the pointwise derivative is `c φ'` almost everywhere, and
  `∫ c φ' = -∫ φ dc ≠ 0`).
* The `|det|` law of `μ`: FORCED (without it `orientedDensity (ofDensity μ) ≠ μ`: `μ` is not a
  density).
* The boundary hypotheses `hA … hbi` of the flux theorems: inherited, with the verdicts of the
  Stokes headline (Stokes.lean header).
* A definition of `div`: CUT (a theorem under `hdiv`; the chart formula discharges it).
* `g` of class `C¹` and nondegenerate on the support (volume corollary): those of
  `Manifold.contDiffWithinAt_chartDensity_volumeDensity` (`VolumeDensity.lean`).
-/

@[expose] public section

open Set MeasureTheory Module Function Bundle Filter
open scoped Manifold Topology ContDiff

noncomputable section

section Divergence

open ContinuousAlternatingMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ 1 M₀]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ}
  [Fact (finrank ℝ E = k + 1)] [Fact (finrank ℝ E₀ = k)]

/-- **Stokes for a twisted form without boundary**: `∫_M d̃ η = 0` for an odd `C^1` form of
compact support; no orientation of `M`. The case `A = univ`, `Z = ∅`, `M₀ = ∅` of
`densityIntegral_twistedExtDeriv_eq_densityIntegral_pullback_of_t2Space`. -/
theorem DifferentialForm.densityIntegral_twistedExtDeriv_eq_zero [T2Space M]
    [BoundarylessManifold I M]
    {η : Π x : M, Orientation ℝ E (Fin (k + 1)) → TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M W x}
    (hodd : ∀ x o, η x (-o) = -η x o) {K : Set M} (hK : IsCompact K) (hηK : ∀ x ∉ K, η x = 0)
    (hη : ∀ x ∈ K, ∃ o : Orientation ℝ E (Fin (k + 1)),
      ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] W)) 1 (fun y ↦ TotalSpace.mk'
        (E [⋀^Fin k]→L[ℝ] W) y (η y (if 0 < (tangentCoordChange I x y y).det then o else -o))) x)
    (o : M → Orientation ℝ E (Fin (k + 1))) :
    Manifold.densityIntegral I (DifferentialForm.orientedDensity I o fun x ↦
      DifferentialForm.twistedExtDeriv I η x (o x)) = 0 := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin k)) Empty := ChartedSpace.empty _ _
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin k)) = k) := ⟨finrank_euclideanSpace_fin⟩
  have key :=
    DifferentialForm.densityIntegral_twistedExtDeriv_eq_densityIntegral_pullback_of_t2Space I
    (M₀ := Empty) (I₀ := 𝓘(ℝ, EuclideanSpace ℝ (Fin k))) (A := univ) (Z := ∅) hK.isClosed hodd
    hηK (fun x _ _ ↦ Manifold.isLocallyPolyhedralAt_univ I le_rfl x) (by simpa using hK)
    (fun x₀ ↦ by simp) (fun x hx ↦ hη x hx.2) (f := Empty.elim) (fun y ↦ y.elim)
    (Set.subsingleton_of_subsingleton.injOn _) (fun y ↦ y.elim)
    (fun x₀ ↦ by simp [Manifold.regularBoundary_univ_eq_empty I le_rfl])
    (ĩ := fun y ↦ y.elim) ⟨∅, fun y₀ ↦ y₀.elim, fun y ↦ y.elim⟩ o Empty.elim
    (Manifold.densityIntegrable_of_isEmpty 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) _)
  simp only [mem_univ, ↓reduceIte] at key
  exact key.trans (Manifold.densityIntegral_of_isEmpty _ _)

omit [MeasurableSpace E] [BorelSpace E] [IsManifold I 2 M] in
/-- `i_X` of the twisted top form of a density is odd in the orientation. -/
theorem DifferentialForm.curryLeft_ofDensity_neg
    (μ : Π x : M, (Fin (k + 1) → TangentSpace I x) → W) (X : Π x : M, TangentSpace I x) (x : M)
    (o : Orientation ℝ E (Fin (k + 1))) :
    curryLeft (E := E) (F := W) (DifferentialForm.ofDensity I μ x (-o)) (X x) =
      -curryLeft (E := E) (F := W) (DifferentialForm.ofDensity I μ x o) (X x) := by
  rw [DifferentialForm.ofDensity_neg]
  ext v
  rfl

open Classical in
/-- **The divergence theorem** (Bourbaki 11.3.4 at `η = i_X μ`): for a density `μ` with the
`|det|` law, `C^1` in its charts along `A ∩ K`, and a `C^1` field `X` vanishing off `K`, the
integral over `A` of `d̃ (i_X μ)` is the flux of `X` through the boundary, read along any
admissible parametrization `f`. No orientation of `M`. -/
theorem DifferentialForm.densityIntegral_divergence_eq_flux [T2Space M] {A K Z : Set M}
    (hK : IsClosed K) {μ : Π x : M, (Fin (k + 1) → TangentSpace I x) → W}
    (hμ : ∀ x (L : E →L[ℝ] E) b, μ x (⇑L ∘ b) = |L.det| • μ x b)
    {X : Π x : M, TangentSpace I x} (hXK : ∀ x ∉ K, X x = 0)
    (hA : ∀ x ∈ A ∩ K, x ∉ Z → Manifold.IsLocallyPolyhedralAt I 1 A x) (hc : IsCompact (A ∩ K))
    (hZ : ∀ x₀ : M, Measure.hausdorffMeasure (k : ℝ)
      (extChartAt I x₀ '' (Z ∩ (extChartAt I x₀).source)) = 0)
    (hX : ∀ x ∈ A ∩ K, ContMDiffAt I (I.prod 𝓘(ℝ, E)) 1 (fun y ↦ TotalSpace.mk' E y (X y)) x)
    (hμc : ∀ x ∈ A ∩ K, ContDiffWithinAt ℝ 1 (Manifold.chartDensity I μ x) (range I)
      (extChartAt I x x))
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
        ξ.frameSign w = (ĩ y ξ).frameSign (Fin.cons u fun l ↦ mfderiv I₀ I f y (w l)))
    (o : M → Orientation ℝ E (Fin (k + 1))) (o₀ : M₀ → Orientation ℝ E₀ (Fin k))
    (hbi : Manifold.DensityIntegrable I₀ (DifferentialForm.orientedDensity I₀ o₀ fun y ↦
      DifferentialForm.pullback I₀ I f (fun x ↦ curryLeft (E := E) (F := W)
        (DifferentialForm.ofDensity I μ x (ĩ y (o₀ y))) (X x)) y)) :
    Manifold.densityIntegral I (DifferentialForm.orientedDensity I o fun x ↦
        if x ∈ A then DifferentialForm.twistedExtDeriv I (fun y o' ↦
          curryLeft (E := E) (F := W) (DifferentialForm.ofDensity I μ y o') (X y)) x (o x)
        else 0) =
      Manifold.densityIntegral I₀ (DifferentialForm.orientedDensity I₀ o₀ fun y ↦
        DifferentialForm.pullback I₀ I f (fun x ↦ curryLeft (E := E) (F := W)
          (DifferentialForm.ofDensity I μ x (ĩ y (o₀ y))) (X x)) y) :=
  DifferentialForm.densityIntegral_twistedExtDeriv_eq_densityIntegral_pullback_of_t2Space I hK
    (DifferentialForm.curryLeft_ofDensity_neg I μ X)
    (fun x hx ↦ funext fun o' ↦ by
      rw [hXK x hx]
      exact map_zero _) hA hc hZ
    (fun x hx ↦ ⟨o x, DifferentialForm.contMDiffAt_curryLeft I
      (DifferentialForm.contMDiffAt_ofDensity I hμ (hμc x hx) (o x)) (hX x hx)⟩)
    hf hfi hfr hcov hout o o₀ hbi

/-- **The divergence theorem without boundary**: `∫_M d̃ (i_X μ) = 0` for a `C^1` field of
compact support and a density `C^1` in its charts on the support. No orientation of `M`. -/
theorem DifferentialForm.densityIntegral_divergence_eq_zero [T2Space M]
    [BoundarylessManifold I M] {μ : Π x : M, (Fin (k + 1) → TangentSpace I x) → W}
    (hμ : ∀ x (L : E →L[ℝ] E) b, μ x (⇑L ∘ b) = |L.det| • μ x b)
    {X : Π x : M, TangentSpace I x} {K : Set M} (hK : IsCompact K) (hXK : ∀ x ∉ K, X x = 0)
    (hX : ∀ x ∈ K, ContMDiffAt I (I.prod 𝓘(ℝ, E)) 1 (fun y ↦ TotalSpace.mk' E y (X y)) x)
    (hμc : ∀ x ∈ K, ContDiffWithinAt ℝ 1 (Manifold.chartDensity I μ x) (range I)
      (extChartAt I x x))
    (o : M → Orientation ℝ E (Fin (k + 1))) :
    Manifold.densityIntegral I (DifferentialForm.orientedDensity I o fun x ↦
      DifferentialForm.twistedExtDeriv I (fun y o' ↦
        curryLeft (E := E) (F := W) (DifferentialForm.ofDensity I μ y o') (X y)) x (o x)) =
      0 :=
  DifferentialForm.densityIntegral_twistedExtDeriv_eq_zero I
    (DifferentialForm.curryLeft_ofDensity_neg I μ X) hK
    (fun x hx ↦ funext fun o' ↦ by
      rw [hXK x hx]
      exact map_zero _)
    (fun x hx ↦ ⟨o x, DifferentialForm.contMDiffAt_curryLeft I
      (DifferentialForm.contMDiffAt_ofDensity I hμ (hμc x hx) (o x)) (hX x hx)⟩) o

/-- **`∫ div X dμ = 0`**: every function `div` with `d̃ (i_X μ) = div • μ` (for instance the
trace of a covariant derivative compatible with `μ`) integrates to `0` against `μ`, under the
hypotheses of `densityIntegral_divergence_eq_zero`. No definition of the divergence. -/
theorem DifferentialForm.densityIntegral_smul_eq_zero_of_divergence [T2Space M]
    [BoundarylessManifold I M] {μ : Π x : M, (Fin (k + 1) → TangentSpace I x) → W}
    (hμ : ∀ x (L : E →L[ℝ] E) b, μ x (⇑L ∘ b) = |L.det| • μ x b)
    {X : Π x : M, TangentSpace I x} {K : Set M} (hK : IsCompact K) (hXK : ∀ x ∉ K, X x = 0)
    (hX : ∀ x ∈ K, ContMDiffAt I (I.prod 𝓘(ℝ, E)) 1 (fun y ↦ TotalSpace.mk' E y (X y)) x)
    (hμc : ∀ x ∈ K, ContDiffWithinAt ℝ 1 (Manifold.chartDensity I μ x) (range I)
      (extChartAt I x x))
    (o : M → Orientation ℝ E (Fin (k + 1))) {div : M → ℝ}
    (hdiv : DifferentialForm.orientedDensity I o (fun x ↦ DifferentialForm.twistedExtDeriv I
      (fun y o' ↦ curryLeft (E := E) (F := W) (DifferentialForm.ofDensity I μ y o') (X y))
        x (o x)) = fun x b ↦ div x • μ x b) :
    Manifold.densityIntegral I (fun x b ↦ div x • μ x b) = 0 := by
  rw [← hdiv]
  exact DifferentialForm.densityIntegral_divergence_eq_zero I hμ hK hXK hX hμc o

open Classical in
/-- **`∫_A div X dμ = flux`**: every function `div` with `d̃ (i_X μ) = div • μ` on `A` integrates
over `A` to the flux of `X`, under the hypotheses of `densityIntegral_divergence_eq_flux`. -/
theorem DifferentialForm.densityIntegral_smul_eq_flux_of_divergence [T2Space M] {A K Z : Set M}
    (hK : IsClosed K) {μ : Π x : M, (Fin (k + 1) → TangentSpace I x) → W}
    (hμ : ∀ x (L : E →L[ℝ] E) b, μ x (⇑L ∘ b) = |L.det| • μ x b)
    {X : Π x : M, TangentSpace I x} (hXK : ∀ x ∉ K, X x = 0)
    (hA : ∀ x ∈ A ∩ K, x ∉ Z → Manifold.IsLocallyPolyhedralAt I 1 A x) (hc : IsCompact (A ∩ K))
    (hZ : ∀ x₀ : M, Measure.hausdorffMeasure (k : ℝ)
      (extChartAt I x₀ '' (Z ∩ (extChartAt I x₀).source)) = 0)
    (hX : ∀ x ∈ A ∩ K, ContMDiffAt I (I.prod 𝓘(ℝ, E)) 1 (fun y ↦ TotalSpace.mk' E y (X y)) x)
    (hμc : ∀ x ∈ A ∩ K, ContDiffWithinAt ℝ 1 (Manifold.chartDensity I μ x) (range I)
      (extChartAt I x x))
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
        ξ.frameSign w = (ĩ y ξ).frameSign (Fin.cons u fun l ↦ mfderiv I₀ I f y (w l)))
    (o : M → Orientation ℝ E (Fin (k + 1))) (o₀ : M₀ → Orientation ℝ E₀ (Fin k))
    (hbi : Manifold.DensityIntegrable I₀ (DifferentialForm.orientedDensity I₀ o₀ fun y ↦
      DifferentialForm.pullback I₀ I f (fun x ↦ curryLeft (E := E) (F := W)
        (DifferentialForm.ofDensity I μ x (ĩ y (o₀ y))) (X x)) y))
    {div : M → ℝ} (hdiv : ∀ x ∈ A, DifferentialForm.orientedDensity I o (fun x ↦
      DifferentialForm.twistedExtDeriv I (fun y o' ↦ curryLeft (E := E) (F := W)
        (DifferentialForm.ofDensity I μ y o') (X y)) x (o x)) x = fun b ↦ div x • μ x b) :
    Manifold.densityIntegral I (fun x b ↦ if x ∈ A then div x • μ x b else 0) =
      Manifold.densityIntegral I₀ (DifferentialForm.orientedDensity I₀ o₀ fun y ↦
        DifferentialForm.pullback I₀ I f (fun x ↦ curryLeft (E := E) (F := W)
          (DifferentialForm.ofDensity I μ x (ĩ y (o₀ y))) (X x)) y) := by
  rw [← DifferentialForm.densityIntegral_divergence_eq_flux I hK hμ hXK hA hc hZ hX hμc hf hfi hfr
    hcov hout o o₀ hbi]
  congr 1
  funext x b
  by_cases hx : x ∈ A
  · rw [ite_eq_left hx]
    refine (congrFun (hdiv x hx) b).symm.trans ?_
    simp only [DifferentialForm.orientedDensity, ite_eq_left hx]
  · simp [DifferentialForm.orientedDensity, hx]

/-- **`∫ div X dμ_g = 0` for the volume density of `g`**: `g` of class `C^1` and nondegenerate
on the support of `X`; any signature. -/
theorem Manifold.densityIntegral_smul_volumeDensity_eq_zero_of_divergence [T2Space M]
    [BoundarylessManifold I M]
    {g : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {X : Π x : M, TangentSpace I x} {K : Set M} (hK : IsCompact K) (hXK : ∀ x ∉ K, X x = 0)
    (hX : ∀ x ∈ K, ContMDiffAt I (I.prod 𝓘(ℝ, E)) 1 (fun y ↦ TotalSpace.mk' E y (X y)) x)
    (hg : ∀ x ∈ K, ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) y (g y)) x)
    (hnd : ∀ x ∈ K, ∀ v : TangentSpace I x, (∀ w, g x v w = 0) → v = 0)
    (o : M → Orientation ℝ E (Fin (k + 1))) {div : M → ℝ}
    (hdiv : DifferentialForm.orientedDensity I o (fun x ↦ DifferentialForm.twistedExtDeriv I
      (fun y o' ↦ curryLeft (E := E) (F := ℝ)
        (DifferentialForm.ofDensity I (Manifold.volumeDensity (n := k + 1) I g) y o') (X y)) x
        (o x)) = fun x b ↦ div x * Manifold.volumeDensity (n := k + 1) I g x b) :
    Manifold.densityIntegral I (fun x b ↦ div x * Manifold.volumeDensity (n := k + 1) I g x b) =
      0 :=
  DifferentialForm.densityIntegral_smul_eq_zero_of_divergence I
    (Manifold.volumeDensity_comp I g) hK hXK hX
    (fun x hx ↦ Manifold.contDiffWithinAt_chartDensity_volumeDensity I (hg x hx) (hnd x hx)) o
    hdiv

end Divergence
