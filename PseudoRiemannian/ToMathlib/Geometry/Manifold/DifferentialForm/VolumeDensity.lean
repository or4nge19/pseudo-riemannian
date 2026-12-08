/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.VectorBundle.Riemannian
public import PseudoRiemannian.ToMathlib.Analysis.Calculus.ContDiff.Multipliers
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.Riemannian
public import PseudoRiemannian.ToMathlib.LinearAlgebra.Matrix.SesquilinearForm
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.DifferentialForm.Density

/-!
# The volume density of a field of bilinear forms

A field `g x : T_x M →L[ℝ] T_x M →L[ℝ] ℝ` of bilinear forms, of any signature, with no symmetry
or nondegeneracy asked, has the volume density `b ↦ √|det (g x (b i) (b j))|` on tangent frames.
It is a density in the sense of `Density.lean` (a function of frames with the `|det|` law, the
frame reading of Bourbaki's module `|ω|` of a top form, *Variétés* 10.1.5–10.1.6); no density
carrier is introduced. This file owns:

* `Manifold.volumeDensity`, nonnegative (`Manifold.volumeDensity_nonneg`), with the `|det|` law
  (`Manifold.volumeDensity_comp`) through the Gram identity
  `volumeDensity g x b = |det_e b| * √|det G_e|`, `e = finBasisOfFinrankEq`
  (`Manifold.volumeDensity_eq_abs_det_mul`, from `LinearMap.det_of_apply_eq`).
* Nonvanishing exactly on bases where `g x` is nondegenerate
  (`Manifold.volumeDensity_ne_zero_iff`), the Riemannian readout `Manifold.volumeDensity_pos`.
* Frames: orthogonal (`Manifold.volumeDensity_eq_sqrt_prod`), orthonormal of any signature
  (`Manifold.volumeDensity_eq_one`), pullback along any fibrewise map
  (`Manifold.volumeDensity_pullback`), and a function against a density
  (`Manifold.smul_density_comp`).
* Chart regularity at the chart centre: the chart density is `√|det A|`, `A` the reading of `g`
  in the trivialization at the point (`Manifold.chartDensity_volumeDensity_eq`), continuous for
  `g` continuous (`Manifold.continuousWithinAt_chartDensity_volumeDensity`) and `C^k`, `k = ω`
  included, for `g` of class `C^k` and nondegenerate at the point
  (`Manifold.contDiffWithinAt_chartDensity_volumeDensity`).

**Hypotheses.**
* The `|det|` law: `Fact (finrank ℝ E = n)` is FORCED (`E = ℝ²`, `n = 1`, `g` Euclidean,
  `b = e₁`, `L = diag (1, 0)`: the left side is `1`, the right side `0`). Symmetry,
  nondegeneracy and the sign of `g` are CUT (the Gram route uses none); `FiniteDimensional ℝ E`
  is CUT (off it `n = 0`, both Gram determinants are `1` and `LinearMap.det = 1`).
* Nonvanishing and the Riemannian readout: `FiniteDimensional ℝ E` is FORCED (`E = ℓ²`, so
  `n = finrank E = 0`, `g = 0`: the density is `√1 = 1 ≠ 0` while `g` is degenerate);
  nondegeneracy and linear independence are FORCED, the statement being an iff (`g = 0`; a
  dependent frame).
* Chart regularity: `FiniteDimensional ℝ E` and `Fact (finrank ℝ E = n)` are the definition
  (`chartDensity` reads frames on `finBasisOfFinrankEq`). Nondegeneracy at `x` is FORCED for
  `C^k` (`g = y² dy²` on `ℝ`: the chart density `|y|` is not `C¹` at `0`) and CUT for
  continuity (`√|·|` is continuous). `IsManifold I (k + 1) M` is CUT: only `IsManifold I 1 M`
  is asked, the section predicate being read in the trivialization at the same point.
-/

@[expose] public section

open Set Module Function Bundle
open scoped Manifold Topology ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- **The volume density of a field of bilinear forms** (any signature): on a tangent frame `b`,
`√|det (g x (b i) (b j))|`. No symmetry or nondegeneracy is asked; it obeys the `|det|` law
(`Manifold.volumeDensity_comp`) and vanishes exactly off nondegenerate `g` and bases. -/
def Manifold.volumeDensity (g : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    Π x : M, (Fin n → TangentSpace I x) → ℝ :=
  fun x b ↦ √|(Matrix.of fun i j ↦ g x (b i) (b j)).det|

/-- The volume density is nonnegative. -/
theorem Manifold.volumeDensity_nonneg
    (g : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M)
    (b : Fin n → TangentSpace I x) : 0 ≤ Manifold.volumeDensity I g x b :=
  Real.sqrt_nonneg _

/-- **The Gram identity**: on a frame `b`, the volume density is `|det_e b| * √|det G_e|`, with
`G_e` the matrix of `g x` on the model basis `e`. -/
theorem Manifold.volumeDensity_eq_abs_det_mul [FiniteDimensional ℝ E] [Fact (finrank ℝ E = n)]
    (g : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M) (b : Fin n → E) :
    Manifold.volumeDensity I g x b =
      |(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).det b| *
        √|(LinearMap.toMatrix₂ (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n))
          (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)) (g x).toLinearMap₁₂).det| :=
  (congrArg (fun t : ℝ ↦ √|t|) (LinearMap.det_of_apply_eq (g x).toLinearMap₁₂
    (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n))
    (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)) b b)).trans (by
      rw [mul_right_comm, abs_mul, Real.sqrt_mul (abs_nonneg _), abs_mul_self,
        Real.sqrt_mul_self_eq_abs]
      rfl)

/-- **The `|det|` law of the volume density**, for every field of bilinear forms: the Gram
matrix of `L ∘ b` is `Pᵀ G P`. No finite dimension is asked: off it `n = 0` and `det = 1`. -/
theorem Manifold.volumeDensity_comp [Fact (finrank ℝ E = n)]
    (g : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M) (L : E →L[ℝ] E)
    (b : Fin n → E) :
    Manifold.volumeDensity I g x (⇑L ∘ b) = |L.det| • Manifold.volumeDensity I g x b := by
  by_cases hE : FiniteDimensional ℝ E
  · exact (congrArg (fun t : ℝ ↦ √|t|) (LinearMap.det_of_apply_comp (g x).toLinearMap₁₂
      (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n))
      (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)) (L : E →ₗ[ℝ] E) (L : E →ₗ[ℝ] E)
        b b)).trans (by
      rw [abs_mul, Real.sqrt_mul (abs_nonneg _), abs_mul_self, Real.sqrt_mul_self_eq_abs,
        smul_eq_mul]
      rfl)
  · obtain rfl : n = 0 := (Fact.out : finrank ℝ E = n).symm.trans (finrank_of_not_finite hE)
    rw [ContinuousLinearMap.det, LinearMap.det_eq_one_of_not_module_finite hE, abs_one, one_smul]
    exact congrArg (Manifold.volumeDensity I g x) (Subsingleton.elim _ _)

/-- **Nonvanishing**: the volume density is nonzero on `b` exactly when `b` is linearly
independent and `g x` is nondegenerate. -/
theorem Manifold.volumeDensity_ne_zero_iff [FiniteDimensional ℝ E] [Fact (finrank ℝ E = n)]
    (g : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M)
    (b : Fin n → TangentSpace I x) :
    Manifold.volumeDensity I g x b ≠ 0 ↔
      LinearIndependent ℝ b ∧ ∀ v : TangentSpace I x, (∀ w, g x v w = 0) → v = 0 :=
  (Iff.of_eq (congrArg (· ≠ 0) (Manifold.volumeDensity_eq_abs_det_mul I g x b))).trans
    (mul_ne_zero_iff.trans (and_congr (abs_ne_zero.trans (isUnit_iff_ne_zero.symm.trans
      ((finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).is_basis_iff_det.symm.trans
        ⟨And.left, fun h ↦ ⟨h, LinearIndependent.span_eq_top_of_card_eq_finrank' (V := E) h
          ((Fintype.card_fin n).trans (Fact.out : finrank ℝ E = n).symm)⟩⟩)))
      (Real.sqrt_ne_zero'.trans (abs_pos.trans (LinearMap.separatingLeft_iff_det_ne_zero
        (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n))).symm))))

/-- **On an orthogonal frame** the volume density is `√|∏ g (b i) (b i)|`. -/
theorem Manifold.volumeDensity_eq_sqrt_prod
    (g : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M)
    (b : Fin n → TangentSpace I x) (hb : ∀ i j, i ≠ j → g x (b i) (b j) = 0) :
    Manifold.volumeDensity I g x b = √|∏ i, g x (b i) (b i)| := by
  have hdiag : (Matrix.of fun i j ↦ g x (b i) (b j)) = Matrix.diagonal fun i ↦ g x (b i) (b i) :=
    Matrix.ext fun i j ↦ by
      by_cases h : i = j
      · subst h
        simp
      · simp [Matrix.diagonal_apply_ne _ h, hb i j h]
  unfold Manifold.volumeDensity
  rw [hdiag, Matrix.det_diagonal]

/-- **An orthonormal frame of any signature** (`g (b i) (b j) = ε i δ_ij`, `|ε i| = 1`) has
volume `1`. -/
theorem Manifold.volumeDensity_eq_one
    (g : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M)
    (b : Fin n → TangentSpace I x) (ε : Fin n → ℝ)
    (hb : ∀ i j, g x (b i) (b j) = if i = j then ε i else 0) (hε : ∀ i, |ε i| = 1) :
    Manifold.volumeDensity I g x b = 1 := by
  rw [Manifold.volumeDensity_eq_sqrt_prod I g x b fun i j h ↦ by rw [hb, ite_eq_right h]]
  simp [hb, Finset.abs_prod, hε]

/-- **Pullback**: on the image frame `D x ∘ b` the volume density of `g` is the volume density of
any field `g'` with `g' x u w = g (f x) (D x u) (D x w)`; at `D = mfderiv f`, an isometry carries
volume densities to volume densities. -/
theorem Manifold.volumeDensity_pullback {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H')
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    (g : Π y : N, TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ) {f : M → N}
    (D : Π x : M, TangentSpace I x →L[ℝ] TangentSpace J (f x))
    (g' : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) {x : M}
    (hg : ∀ u w : TangentSpace I x, g (f x) (D x u) (D x w) = g' x u w)
    (b : Fin n → TangentSpace I x) :
    Manifold.volumeDensity J g (f x) (⇑(D x) ∘ b) = Manifold.volumeDensity I g' x b := by
  simp only [Manifold.volumeDensity, Function.comp_apply, hg]

/-- **A function against a density**: `x b ↦ μ x b • f x` keeps the `|det|` law of `μ`; the
integral of `f` against `μ` is `densityIntegral` of it. -/
theorem Manifold.smul_density_comp {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {μ : Π x : M, (Fin n → TangentSpace I x) → ℝ}
    (hμ : ∀ x (L : E →L[ℝ] E) b, μ x (⇑L ∘ b) = |L.det| • μ x b) (f : M → W) (x : M)
    (L : E →L[ℝ] E) (b : Fin n → E) :
    μ x (⇑L ∘ b) • f x = |L.det| • (μ x b • f x) := by
  rw [hμ, smul_assoc]

/-- **The Riemannian readout**: for a Mathlib Riemannian metric on `TM` (no continuity asked) the
volume density is positive on every basis. -/
theorem Manifold.volumeDensity_pos [IsManifold I 1 M] [FiniteDimensional ℝ E]
    [Fact (finrank ℝ E = n)] (G : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (x : M) {b : Fin n → TangentSpace I x} (hb : LinearIndependent ℝ b) :
    0 < Manifold.volumeDensity I G.inner x b :=
  (Manifold.volumeDensity_nonneg I _ x b).lt_of_ne
    (((Manifold.volumeDensity_ne_zero_iff I G.inner x b).2 ⟨hb, fun v hv ↦
      Classical.byContradiction fun h ↦ (G.pos x v h).ne' (hv v)⟩).symm)

/-- **The volume density in its chart**: at a point of the chart at `x`, the chart density is
`√|det A|`, `A` the matrix of the reading of `g` in the trivialization at `x` on the model
basis. -/
theorem Manifold.chartDensity_volumeDensity_eq [IsManifold I 1 M] [FiniteDimensional ℝ E]
    [Fact (finrank ℝ E = n)] (g : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    {x : M} {z : E} (hz : z ∈ (extChartAt I x).target) :
    Manifold.chartDensity I (Manifold.volumeDensity (n := n) I g) x z =
      √|(Matrix.of fun i j ↦ (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
        (fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x
          ⟨(extChartAt I x).symm z, g ((extChartAt I x).symm z)⟩).2
            (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n) i)
            (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n) j)).det| := by
  simp only [Manifold.chartDensity, Manifold.volumeDensity,
    TangentBundle.bilin_trivializationAt_apply
      (extChartAt_source I x ▸ (extChartAt I x).map_target hz)]
  rfl

/-- **Continuity of the volume density in its chart**: `g` continuous at `x` as a section of the
bilinear-form bundle makes its chart density continuous at the chart centre, within the model
range. No nondegeneracy. -/
theorem Manifold.continuousWithinAt_chartDensity_volumeDensity [IsManifold I 1 M]
    [FiniteDimensional ℝ E] [Fact (finrank ℝ E = n)]
    {g : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hg : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) y (g y)) x) :
    ContinuousWithinAt (Manifold.chartDensity I (Manifold.volumeDensity (n := n) I g) x) (range I)
      (extChartAt I x x) :=
  ((Real.continuous_sqrt.comp continuous_abs).continuousAt.comp_continuousWithinAt
    (ContDiffWithinAt.matrix_det (A := fun z ↦ Matrix.of fun i j ↦
      (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
        (fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x
          ⟨(extChartAt I x).symm z, g ((extChartAt I x).symm z)⟩).2
            (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n) i)
            (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n) j)) fun _ _ ↦
      (hg.contDiffWithinAt_bilin_trivializationAt.clm_apply contDiffWithinAt_const).clm_apply
        contDiffWithinAt_const).continuousWithinAt).congr_of_eventuallyEq_of_mem
    (Filter.eventually_of_mem (extChartAt_target_mem_nhdsWithin x) fun _ hz ↦
      Manifold.chartDensity_volumeDensity_eq I g hz) (mem_range_self _)

/-- **Smoothness of the volume density in its chart**: `g` of class `C^k` at `x` and
nondegenerate there make its chart density `C^k` at the chart centre, within the model range
(`k = ω` included). -/
theorem Manifold.contDiffWithinAt_chartDensity_volumeDensity [IsManifold I 1 M]
    [FiniteDimensional ℝ E] [Fact (finrank ℝ E = n)] {k : ℕ∞ω}
    {g : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hg : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) k
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) y (g y)) x)
    (hnd : ∀ v : TangentSpace I x, (∀ w, g x v w = 0) → v = 0) :
    ContDiffWithinAt ℝ k (Manifold.chartDensity I (Manifold.volumeDensity (n := n) I g) x)
      (range I)
      (extChartAt I x x) := by
  have hd : (Matrix.of fun i j ↦ (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x
        ⟨(extChartAt I x).symm (extChartAt I x x),
          g ((extChartAt I x).symm (extChartAt I x x))⟩).2
          (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n) i)
          (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n) j)).det ≠ 0 := by
    rw [extChartAt_to_inv x]
    simp only [TangentBundle.bilin_trivializationAt_apply (mem_chart_source H x),
      tangentCoordChange_self (mem_extChartAt_source x)]
    exact abs_pos.1 (Real.sqrt_ne_zero'.1 ((Manifold.volumeDensity_ne_zero_iff I g x
      (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n))).2
        ⟨(finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n)).linearIndependent, hnd⟩))
  exact (((ContDiffWithinAt.matrix_det (A := fun z ↦ Matrix.of fun i j ↦
      (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
        (fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x
          ⟨(extChartAt I x).symm z, g ((extChartAt I x).symm z)⟩).2
            (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n) i)
            (finBasisOfFinrankEq ℝ E (Fact.out : finrank ℝ E = n) j)) fun _ _ ↦
      (hg.contDiffWithinAt_bilin_trivializationAt.clm_apply contDiffWithinAt_const).clm_apply
        contDiffWithinAt_const).norm ℝ hd).sqrt
          (norm_ne_zero_iff.2 hd)).congr_of_eventuallyEq_of_mem
    (Filter.eventually_of_mem (extChartAt_target_mem_nhdsWithin x) fun _ hz ↦
      Manifold.chartDensity_volumeDensity_eq I g hz) (mem_range_self _)
