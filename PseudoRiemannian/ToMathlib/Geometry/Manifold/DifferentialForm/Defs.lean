/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.VectorBundle.ContinuousAlternatingMap
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Sign.Basic
public import Mathlib.LinearAlgebra.Orientation

/-!
# Differential forms and their integrals: definitions

This file defines the sign of a frame against an orientation, densities on a real vector space,
orientations of real vector bundles, differential forms on a manifold modelled on `E`, possibly
with corners, their exterior derivative and pullback, the integral of a density, and the locally
polyhedral sets and regular boundaries over which Stokes's formula integrates (Bourbaki,
*Variétés* 8.3, 10.1–10.4, 11.3). The theory is in the files that import it.

## Main definitions

* `Orientation.frameSign`: the sign, `1`, `-1` or `0`, of a frame against a linear orientation.
* `Module.Density V W ι`: the `W`-valued functions of frames `ι → V` that scale by `|det L|`
  under every linear endomorphism `L`, a module; `Module.Density.ofBasis`,
  `Module.Density.ofOrientation`, `Module.Density.ofTwisted`, `Module.Density.ofBilin`,
  `Module.Density.comap` and `Module.Density.prod` construct densities, and
  `Module.Density.norm`, `Module.Density.unit` and `Module.Density.ratio` read them.
* `Bundle.Trivialization.mapOrientation`: an orientation of a fibre read in a trivialization.
* `VectorBundleOrientation F E ι`: an orientation of the real vector bundle `E`, a choice of
  orientation of every fibre that is locally constant in the trivializations.

* `DifferentialForm I F k n`: the `C^n` `F`-valued `k`-forms, sections of the bundle of continuous
  alternating maps `TangentSpace I x [⋀^Fin k]→L[𝕜] F`.
* `DifferentialForm.coord`, `DifferentialForm.chartRepr`, `DifferentialForm.extDerivChart`: a form
  field read in the trivializations at a point, as a map on the model space, and Mathlib's
  `extDerivWithin` of that map along `Set.range I`.
* `DifferentialForm.extDeriv`: the exterior derivative of a form field.
* `DifferentialForm.pullback`: the pullback of a form field along a map.
* `Manifold.IsChartPartition`: countably many chart centres with disjoint pieces, measurable in
  their charts, covering a set up to a set that is Haar-null in every chart.
* `Manifold.chartDensity`: a density read in a chart, on the chart frame of the model basis.
* `Manifold.DensityIntegrable`, `Manifold.densityIntegral`: the integral of a density, `0` unless
  integrable.
* `DifferentialForm.orientedDensity`, `DifferentialForm.twistedExtDeriv`: the density of a top form
  against a pointwise orientation, and the exterior derivative of a twisted form.
* `Manifold.IsOrientationOn`: an orientation on an open set, a pointwise orientation whose sign
  against every chart frame is continuous.
* `Manifold.IsLocallyPolyhedralAt`, `Manifold.regularBoundary`: locally polyhedral sets and their
  regular boundary, read through local straightenings.

## Implementation notes

Every definition here imports Mathlib only, and the proofs inside definition values cite Mathlib
lemmas or lemmas of this file, by `rw` and term mode: a copy of this file into a single file
reproduces every constant. `Module.Density.ofBilin`, `Module.Density.comap` and
`Module.Density.prod` are defined by their value on a reference basis; their values on all frames
are theorems.

## References

* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 8.3, 10.1–10.4,
  11.1 and 11.3.
-/

@[expose] public section

noncomputable section

section FrameSign

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*}

/-- The sign of a frame against a linear orientation: `1`, `-1`, or `0` on a degenerate frame. -/
def Orientation.frameSign (o : Orientation ℝ E ι) (v : ι → E) : ℝ :=
  (SignType.sign (Module.Ray.someVector o v) : ℝ)

end FrameSign

section Alternating

open Module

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

section Density

open Module

/-- A `W`-valued *density* on the real vector space `V`, read on frames `ι → V`: a function of
frames that scales by `|det L|` under every linear endomorphism `L` of `V` (Bourbaki, *Variétés*
10.1.5, 10.3.3; Lang, XI §4). For `finrank ℝ V = card ι` the densities form a line, and they vanish
on degenerate frames. Beats Bourbaki's real densities by values in any real vector space and frames
indexed by any type. -/
structure Module.Density (V W ι : Type*) [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] where
  /-- The value on a frame. -/
  toFun : (ι → V) → W
  /-- The value scales by `|det L|` under a linear endomorphism `L`. -/
  map_comp' : ∀ (L : V →ₗ[ℝ] V) (b : ι → V), toFun (⇑L ∘ b) = |LinearMap.det L| • toFun b

namespace Module.Density

section Group

variable {V W ι : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

instance instFunLike : FunLike (Module.Density V W ι) (ι → V) W where
  coe := toFun
  coe_injective ρ σ h := by
    cases ρ
    cases σ
    congr

/-- A density scales by `|det L|` under a linear endomorphism `L`. -/
theorem map_comp (ρ : Module.Density V W ι) (L : V →ₗ[ℝ] V) (b : ι → V) :
    ρ (⇑L ∘ b) = |LinearMap.det L| • ρ b :=
  ρ.map_comp' L b

instance instZero : Zero (Module.Density V W ι) :=
  ⟨⟨fun _ ↦ 0, fun _ _ ↦ (smul_zero _).symm⟩⟩

instance instAdd : Add (Module.Density V W ι) :=
  ⟨fun ρ σ ↦ ⟨fun b ↦ ρ b + σ b, fun L b ↦ by rw [ρ.map_comp, σ.map_comp, smul_add]⟩⟩

instance instNeg : Neg (Module.Density V W ι) :=
  ⟨fun ρ ↦ ⟨fun b ↦ -ρ b, fun L b ↦ by rw [ρ.map_comp, smul_neg]⟩⟩

instance instSub : Sub (Module.Density V W ι) :=
  ⟨fun ρ σ ↦ ⟨fun b ↦ ρ b - σ b, fun L b ↦ by rw [ρ.map_comp, σ.map_comp, smul_sub]⟩⟩

instance instSMul {S : Type*} [SMul S W] [SMulCommClass S ℝ W] :
    SMul S (Module.Density V W ι) :=
  ⟨fun c ρ ↦ ⟨fun b ↦ c • ρ b, fun L b ↦ by rw [ρ.map_comp, smul_comm]⟩⟩

instance instAddCommGroup : AddCommGroup (Module.Density V W ι) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule {S : Type*} [Semiring S] [Module S W] [SMulCommClass S ℝ W] :
    Module S (Module.Density V W ι) :=
  DFunLike.coe_injective.module S ⟨⟨DFunLike.coe, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

/-- Precomposition of frames with an equivalence of index types. -/
def domDomCongr {ι' : Type*} (σ : ι ≃ ι') (ρ : Module.Density V W ι) :
    Module.Density V W ι' :=
  ⟨fun b ↦ ρ (b ∘ ⇑σ), fun L b ↦ ρ.map_comp L (b ∘ ⇑σ)⟩

open Classical in
/-- The pointwise ratio `σ / ρ` of two real densities, read on a frame where `ρ` does not vanish,
`0` if `ρ = 0`. It does not depend on the frame when `finrank ℝ V = card ι`. -/
def ratio (σ ρ : Module.Density V ℝ ι) : ℝ :=
  if h : ∃ b, ρ b ≠ 0 then σ h.choose / ρ h.choose else 0

variable [Fintype ι]

/-- The density of a top-degree alternating map against an orientation (Bourbaki, *Variétés*
10.3.3, `ξ ⊗ ω`): `b ↦ o.frameSign b • φ b`. -/
def ofOrientation [FiniteDimensional ℝ V] (h : finrank ℝ V = Fintype.card ι)
    (o : Orientation ℝ V ι) (φ : V [⋀^ι]→ₗ[ℝ] W) : Module.Density V W ι :=
  ⟨fun b ↦ o.frameSign b • φ b, fun L b ↦ by
    rw [Orientation.frameSign, Orientation.frameSign,
      (Module.Ray.someVector o).apply_comp_eq_det_smul
        ((finBasisOfFinrankEq ℝ V h).reindex (Fintype.equivFin ι).symm) L b,
      smul_eq_mul, sign_mul, SignType.coe_mul,
      φ.apply_comp_eq_det_smul
        ((finBasisOfFinrankEq ℝ V h).reindex (Fintype.equivFin ι).symm) L b,
      smul_smul, smul_smul, mul_right_comm, sign_mul_self]⟩

variable [DecidableEq ι]

/-- The density `b ↦ |e.det b| • w`, the unique one with value `w` on the basis `e`. -/
def ofBasis (e : Basis ι ℝ V) (w : W) : Module.Density V W ι :=
  ⟨fun b ↦ |e.det b| • w, fun L b ↦ by rw [e.det_comp, abs_mul, mul_smul]⟩

/-- The density of a twisted top form, a function `η` of the orientation that is odd (Bourbaki,
*Variétés* 10.3.3), read against the orientation of a reference basis; for odd `η` every
orientation gives the same density (`Module.Density.ofTwisted_eq`). -/
def ofTwisted [FiniteDimensional ℝ V] (h : finrank ℝ V = Fintype.card ι)
    (η : Orientation ℝ V ι → V [⋀^ι]→ₗ[ℝ] W) : Module.Density V W ι :=
  ofOrientation h ((finBasisOfFinrankEq ℝ V h).reindex (Fintype.equivFin ι).symm).orientation
    (η ((finBasisOfFinrankEq ℝ V h).reindex (Fintype.equivFin ι).symm).orientation)

/-- The volume density of a bilinear form, of any signature, degenerate forms included:
`b ↦ √|det (g (b i) (b j))|` (`Module.Density.ofBilin_apply`; O'Neill 7.19, Lang X §1). It is
defined as the density with that value on a reference basis. -/
def ofBilin [FiniteDimensional ℝ V] (h : finrank ℝ V = Fintype.card ι)
    (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : Module.Density V ℝ ι :=
  ofBasis ((finBasisOfFinrankEq ℝ V h).reindex (Fintype.equivFin ι).symm)
    √|(Matrix.of fun i j ↦ g ((finBasisOfFinrankEq ℝ V h).reindex (Fintype.equivFin ι).symm i)
      ((finBasisOfFinrankEq ℝ V h).reindex (Fintype.equivFin ι).symm j)).det|

/-- The pullback of a density along a linear map `f : V' →ₗ[ℝ] V`: `b ↦ ρ (f ∘ b)`
(`Module.Density.comap_apply`; Bourbaki, *Variétés* 10.4.2). It is defined as the density with that
value on a reference basis of `V'`. -/
def comap {V' : Type*} [AddCommGroup V'] [Module ℝ V'] [FiniteDimensional ℝ V']
    (h' : finrank ℝ V' = Fintype.card ι) (f : V' →ₗ[ℝ] V) (ρ : Module.Density V W ι) :
    Module.Density V' W ι :=
  ofBasis ((finBasisOfFinrankEq ℝ V' h').reindex (Fintype.equivFin ι).symm)
    (ρ (⇑f ∘ ⇑((finBasisOfFinrankEq ℝ V' h').reindex (Fintype.equivFin ι).symm)))

/-- The product of a real density on `V` and a `W`-valued density on `V'` (Bourbaki, *Variétés*
10.2.6): on a product frame its value is the product of the values
(`Module.Density.prod_apply_sumElim`). It is defined as the density with that value on the
product of reference bases. -/
def prod {V' ι' : Type*} [AddCommGroup V'] [Module ℝ V'] [Fintype ι'] [DecidableEq ι']
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ V'] (h : finrank ℝ V = Fintype.card ι)
    (h' : finrank ℝ V' = Fintype.card ι') (ρ : Module.Density V ℝ ι)
    (σ : Module.Density V' W ι') : Module.Density (V × V') W (ι ⊕ ι') :=
  ofBasis (((finBasisOfFinrankEq ℝ V h).reindex (Fintype.equivFin ι).symm).prod
      ((finBasisOfFinrankEq ℝ V' h').reindex (Fintype.equivFin ι').symm))
    (ρ ((finBasisOfFinrankEq ℝ V h).reindex (Fintype.equivFin ι).symm) •
      σ ((finBasisOfFinrankEq ℝ V' h').reindex (Fintype.equivFin ι').symm))

end Group

section Normed

variable {V W ι : Type*} [AddCommGroup V] [Module ℝ V] [SeminormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The pointwise norm `b ↦ ‖ρ b‖` of a vector-valued density: Bourbaki's module `|ω|`
(*Variétés* 10.1.6, 10.4.4). -/
def norm (ρ : Module.Density V W ι) : Module.Density V ℝ ι :=
  ⟨fun b ↦ ‖ρ b‖, fun L b ↦ by
    rw [ρ.map_comp, norm_smul, Real.norm_eq_abs, abs_abs, smul_eq_mul]⟩

open Classical in
/-- The *direction* of a density: `ρ b / ‖ρ b‖` on a frame where `ρ` does not vanish, `0` if
`ρ = 0`. When `finrank ℝ V = card ι` it does not depend on the frame and `ρ = ‖ρ‖ • unit`
(Bourbaki's polar decomposition of the vector measure, *Variétés* 10.4.3). -/
def unit (ρ : Module.Density V W ι) : W :=
  if h : ∃ b, ρ b ≠ 0 then ‖ρ h.choose‖⁻¹ • ρ h.choose else 0

end Normed

end Module.Density

end Density

section BundleOrientation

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

variable {ι} in
/-- Reading an orientation in a trivialization commutes with reversing it. -/
theorem Bundle.Trivialization.mapOrientation_neg (e : Trivialization F (π F E)) [e.IsLinear ℝ]
    {b : B} (hb : b ∈ e.baseSet) (o : Orientation ℝ (E b) ι) :
    e.mapOrientation ι hb (-o) = -e.mapOrientation ι hb o :=
  Module.Ray.map_neg _ o

variable (F E) [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- An *orientation* of the real vector bundle `E` with model fibre `F`, indexed by `ι` (Bourbaki,
*Variétés* 10.2.3): an orientation of every fibre forming a continuous section of the orientation
double cover, that is, near each point `b` the fibre orientations read in the preferred
trivialization at `b` agree with that of the fibre over `b`. It is meaningful when `card ι` is the
rank. The base is any topological space; for `E = TangentSpace I` it is an orientation of the
manifold (10.2.4). Beats chart-sign definitions of manifold orientations by needing no chart data,
no quotient and no manifold. -/
structure VectorBundleOrientation where
  /-- The orientation of the fibre over each point. -/
  toFun : ∀ b, Orientation ℝ (E b) ι
  /-- The fibre orientations are locally constant in the preferred trivializations. -/
  eventually_mapOrientation_eq' : ∀ b, ∀ᶠ x in 𝓝 b,
    ∀ hx : x ∈ (trivializationAt F E b).baseSet,
      (trivializationAt F E b).mapOrientation ι hx (toFun x) =
        (trivializationAt F E b).mapOrientation ι (FiberBundle.mem_baseSet_trivializationAt' b)
          (toFun b)

namespace VectorBundleOrientation

variable {F E ι}

instance instDFunLike :
    DFunLike (VectorBundleOrientation F E ι) B fun b ↦ Orientation ℝ (E b) ι where
  coe := toFun
  coe_injective o o' h := by
    cases o
    cases o'
    congr

/-- The opposite orientation, reversing the orientation of every fibre. -/
instance instNeg : Neg (VectorBundleOrientation F E ι) where
  neg o := ⟨fun b ↦ -o.toFun b, fun b ↦ (o.eventually_mapOrientation_eq' b).mono fun _ hx hx' ↦ by
    rw [Trivialization.mapOrientation_neg, Trivialization.mapOrientation_neg, hx hx']⟩

end VectorBundleOrientation

end BundleOrientation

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
`Module.finBasisOfFinrankEq`, whose Haar measure it is integrated against. -/
def Manifold.chartDensity [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    (ρ : Π x : M, (Fin n → TangentSpace I x) → W) (x₀ : M) (y : E) : W :=
  ρ ((extChartAt I x₀).symm y) (⇑(tangentCoordChange I x₀ ((extChartAt I x₀).symm y)
    ((extChartAt I x₀).symm y)) ∘ ⇑(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)))

/-- A density is *integrable* if some chart partition of its support has pieces on which the chart
densities are integrable, with summable norms (Bourbaki, *Variétés* 10.1). -/
def Manifold.DensityIntegrable [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    (ρ : Π x : M, (Fin n → TangentSpace I x) → W) : Prop :=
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
    (ρ : Π x : M, (Fin n → TangentSpace I x) → W) : W :=
  if h : Manifold.DensityIntegrable I ρ then
    ∑' x : h.choose.1, ∫ y in (extChartAt I (x : M)).target ∩
      (extChartAt I (x : M)).symm ⁻¹' h.choose.2 x,
      Manifold.chartDensity I ρ x y ∂(finBasisOfFinrankEq ℝ E
        (Fact.out : finrank ℝ E = n)).addHaar
  else 0

/-- The *oriented density* of a top form `σ` against a pointwise orientation `o`:
`b ↦ (o x).frameSign b • σ x b` (Bourbaki, *Variétés* 10.4.3). A twisted top form `η` has the
density `orientedDensity o (η · (o ·))`, the same for every `o`
(`DifferentialForm.orientedDensity_eq_of_odd`). -/
def DifferentialForm.orientedDensity (o : M → Orientation ℝ E (Fin n))
    (σ : Π x : M, TangentSpace I x [⋀^Fin n]→L[ℝ] Bundle.Trivial M W x) :
    Π x : M, (Fin n → TangentSpace I x) → W :=
  fun x b ↦ (o x).frameSign b • σ x b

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

/-- An *orientation on `U`* (Bourbaki, *Variétés* 10.2.3): a pointwise linear orientation whose
sign against every chart frame is continuous on the chart over `U`. `U = univ` is an orientation
of `M`. -/
def Manifold.IsOrientationOn [IsManifold I 1 M] [Fact (finrank ℝ E = n)]
    (o : M → Orientation ℝ E (Fin n)) (U : Set M) : Prop :=
  ∀ x₀ : M, ContinuousOn (fun x ↦ (o x).frameSign (⇑(tangentCoordChange I x₀ x x) ∘
    ⇑(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)))) ((chartAt H x₀).source ∩ U)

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
