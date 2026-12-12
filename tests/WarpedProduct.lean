/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.WarpedProduct.Ricci
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivitaSmooth

/-! # Warped products, end to end

The first section installs `warpedMetric` on `B × F` for smooth pseudo-Riemannian `B`, `F` and a
smooth positive warping function, and applies O'Neill 7.35 and 7.43 to the library's
`pseudoLeviCivitaConnection`: these are the instance-plumbing regressions (the metric instance is a
`letI`, never a global instance).

The second section is the FLRW sanity check, for a general Levi-Civita connection of a warped
product whose base and fibre data are those of FLRW at the point (`ȧ`, `ä` are written `a'`,
`a''`). With a one-dimensional base `(I, -dt²)` (a unit timelike `∂t`, `Ric^B = 0`,
`scal^B = 0`, `H^a(∂t, ∂t) = ä`, `⟪grad a, grad a⟫ = -ȧ²`, `Δa = -ä`) and a three-dimensional
fibre with `Ric^F = 2K g_F` and `scal^F = 6K` (constant curvature `K`), O'Neill 7.43 gives
`Ric_tt = -3ä/a`, the fibre block `(2K + aä + 2ȧ²) g_F` and `scal = 6 (ä/a + (ȧ² + K)/a²)`. In
dimension `1 + 1` with a flat fibre it gives `Ric_tt = -ä/a` and `Ric_xx = a ä g_F(∂x, ∂x)`, that
is `Ric = (ä / a) g`, the value of the coordinate computation of `-dt² + a(t)² dx²`.
-/

public section

open Bundle NormedSpace CovariantDerivative PseudoRiemannian
open scoped Manifold ContDiff Topology

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]
  [∀ b : B, PseudoInnerProductSpace ℝ (TangentSpace IB b)]
  [∀ p : F, PseudoInnerProductSpace ℝ (TangentSpace IF p)]

/-! ### The installed metric -/

section Installed

variable [IsManifold IB ∞ B] [IsManifold IF ∞ F]
  [IsContMDiffPseudoRiemannianBundle IB ∞ EB (TangentSpace IB : B → Type _)]
  [IsContMDiffPseudoRiemannianBundle IF ∞ EF (TangentSpace IF : F → Type _)]
  {f : B → ℝ} (hf : ContMDiff IB 𝓘(ℝ) ∞ f) (hf0 : ∀ b, 0 < f b)

/-- The smooth warped metric: `∞ + 1 = ∞` is supplied by hand. -/
noncomputable def smoothWarpedMetric : PseudoRiemannianMetric (IB.prod IF) ∞ (B × F) :=
  haveI : IsManifold IB (∞ + 1) B := by rw [show (∞ : ℕ∞ω) + 1 = ∞ by simp]; infer_instance
  haveI : IsManifold IF (∞ + 1) F := by rw [show (∞ : ℕ∞ω) + 1 = ∞ by simp]; infer_instance
  warpedMetric IB IF F f hf hf0

theorem isWarpedProduct_smoothWarpedMetric :
    letI := (smoothWarpedMetric (IF := IF) (F := F) hf hf0).toPseudoInnerProductSpace
    IsWarpedProduct IB IF F f :=
  haveI : IsManifold IB (∞ + 1) B := by rw [show (∞ : ℕ∞ω) + 1 = ∞ by simp]; infer_instance
  haveI : IsManifold IF (∞ + 1) F := by rw [show (∞ : ℕ∞ω) + 1 = ∞ by simp]; infer_instance
  isWarpedProduct_warpedMetric IB IF F f hf hf0

/-- O'Neill 7.35 (1) for the constructed Levi-Civita connections of `B × F` and `B`. -/
example (x : B × F) (a : TangentSpace IB x.1) {Y : Π b : B, TangentSpace IB b}
    (hY : MDiffAt (T% Y) x.1) :
    letI := (smoothWarpedMetric (IF := IF) (F := F) hf hf0).toPseudoInnerProductSpace
    pseudoLeviCivitaConnection (IB.prod IF) (B × F) (liftB IB IF Y) x (inlT IB IF x a) =
      inlT IB IF x (pseudoLeviCivitaConnection IB B Y x.1 a) := by
  let _ := (smoothWarpedMetric (IF := IF) (F := F) hf hf0).toPseudoInnerProductSpace
  exact (isWarpedProduct_smoothWarpedMetric hf hf0).cov_liftB_inlT
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection _)
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection _)
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection (M := F) _)
    ((hf x.1).mdifferentiableAt (by simp)) hY a

omit [FiniteDimensional ℝ EB] [IsManifold IB ∞ B]
  [∀ b : B, PseudoInnerProductSpace ℝ (TangentSpace IB b)]
  [IsContMDiffPseudoRiemannianBundle IB ∞ EB (TangentSpace IB : B → Type _)] in
/-- A smooth metric has a `C¹` Levi-Civita connection, the regularity curvature asks for. -/
theorem contMDiffCovariantDerivative_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
    [IsContMDiffPseudoRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] :
    ContMDiffCovariantDerivative (pseudoLeviCivitaConnection I M) 1 := by
  have : IsManifold I (1 + 2) M := by norm_num; infer_instance
  have : IsContMDiffPseudoRiemannianBundle I (1 + 1) E (TangentSpace I : M → Type _) := by
    norm_num; infer_instance
  exact contMDiffCovariantDerivative_pseudoLeviCivitaConnection I M

/-- O'Neill 7.43, scalar curvature, for the constructed Levi-Civita connections. -/
example [T2Space B] [T2Space F] (x : B × F) :
    letI := (smoothWarpedMetric (IF := IF) (F := F) hf hf0).toPseudoInnerProductSpace
    letI := contMDiffCovariantDerivative_one (IB.prod IF) (B × F)
    letI := contMDiffCovariantDerivative_one IB B
    letI := contMDiffCovariantDerivative_one IF F
    (pseudoLeviCivitaConnection (IB.prod IF) (B × F)).scalarCurvature x =
      (pseudoLeviCivitaConnection IB B).scalarCurvature x.1 -
        2 * Module.finrank ℝ EF * (pseudoLeviCivitaConnection IB B).laplacian f x.1 / f x.1 +
        (pseudoLeviCivitaConnection IF F).scalarCurvature x.2 / f x.1 ^ 2 -
        Module.finrank ℝ EF * (Module.finrank ℝ EF - 1) *
          pseudoInner ℝ (gradient IB f x.1) (gradient IB f x.1) / f x.1 ^ 2 := by
  let _ := (smoothWarpedMetric (IF := IF) (F := F) hf hf0).toPseudoInnerProductSpace
  have := contMDiffCovariantDerivative_one (IB.prod IF) (B × F)
  have := contMDiffCovariantDerivative_one IB B
  have := contMDiffCovariantDerivative_one IF F
  exact (isWarpedProduct_smoothWarpedMetric hf hf0).scalarCurvature_eq
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection _)
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection _)
    (isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection (M := F) _) ((hf x.1).of_le (by simp))

end Installed

/-! ### FLRW -/

section FLRW

variable [T2Space B] [IsManifold IB 2 B]
  [ContMDiffVectorBundle 2 EB (TangentSpace IB : B → Type _) IB]
  [T2Space F] [IsManifold IF 2 F] [ContMDiffVectorBundle 2 EF (TangentSpace IF : F → Type _) IF]
  [ContMDiffVectorBundle 2 (EB × EF) (TangentSpace (IB.prod IF) : B × F → Type _) (IB.prod IF)]
  [∀ x : B × F, PseudoInnerProductSpace ℝ (TangentSpace (IB.prod IF) x)]
  [IsContMDiffPseudoRiemannianBundle IB 1 EB (TangentSpace IB : B → Type _)]
  [IsContMDiffPseudoRiemannianBundle IF 1 EF (TangentSpace IF : F → Type _)]
  [IsContMDiffPseudoRiemannianBundle (IB.prod IF) 1 (EB × EF)
    (TangentSpace (IB.prod IF) : B × F → Type _)]
  {a : B → ℝ} (hW : IsWarpedProduct IB IF F a)
  {cov : CovariantDerivative (IB.prod IF) (EB × EF) (TangentSpace (IB.prod IF) : B × F → Type _)}
  {covB : CovariantDerivative IB EB (TangentSpace IB : B → Type _)}
  {covF : CovariantDerivative IF EF (TangentSpace IF : F → Type _)}
  [ContMDiffCovariantDerivative cov 1] [ContMDiffCovariantDerivative covB 1]
  [ContMDiffCovariantDerivative covF 1]
  (hcov : cov.IsPseudoLeviCivitaConnection) (hcovB : covB.IsPseudoLeviCivitaConnection)
  (hcovF : covF.IsPseudoLeviCivitaConnection) {x : B × F} (ha : CMDiffAt 2 a x.1)
  {a' a'' K : ℝ}

include hW hcov hcovB hcovF ha

omit [ContMDiffVectorBundle 2 EF (TangentSpace IF : F → Type _) IF]
  [ContMDiffCovariantDerivative covF 1] in
/-- FLRW: `Ric_tt = -3 ä / a`. -/
example (hd : Module.finrank ℝ EF = 3) (t : TangentSpace IB x.1) (hRicB : covB.ricci x.1 t t = 0)
    (hH : (covB.hessian (trivial IB B ℝ) a x.1 t t : ℝ) = a'') :
    cov.ricci x (inlT IB IF x t) (inlT IB IF x t) = -3 * a'' / a x.1 := by
  rw [hW.ricci_inlT_inlT hcov hcovB hcovF ha, hRicB, hH, hd]
  push_cast
  ring

omit [ContMDiffVectorBundle 2 EB (TangentSpace IB : B → Type _) IB]
  [ContMDiffCovariantDerivative covB 1] in
/-- FLRW: the fibre block is `(2K + a ä + 2 ȧ²) g_F`. -/
example (hd : Module.finrank ℝ EF = 3) (hRicF : ∀ v w,
    covF.ricci x.2 v w = 2 * K * pseudoInner ℝ v w)
    (hbox : covB.laplacian a x.1 = -a'')
    (hgrad : pseudoInner ℝ (gradient IB a x.1) (gradient IB a x.1) = -a' ^ 2)
    (v w : TangentSpace IF x.2) :
    cov.ricci x (inrT IB IF x v) (inrT IB IF x w) =
      (2 * K + a x.1 * a'' + 2 * a' ^ 2) * pseudoInner ℝ v w := by
  rw [hW.ricci_inrT_inrT hcov hcovB hcovF ha, hRicF, hW.inner_inrT_inrT, hbox, hgrad, hd]
  field_simp [hW.ne_zero x.1]
  push_cast
  ring

/-- FLRW: `scal = 6 (ä / a + (ȧ² + K) / a²)`. -/
example (hd : Module.finrank ℝ EF = 3) (hscalB : covB.scalarCurvature x.1 = 0)
    (hscalF : covF.scalarCurvature x.2 = 6 * K) (hbox : covB.laplacian a x.1 = -a'')
    (hgrad : pseudoInner ℝ (gradient IB a x.1) (gradient IB a x.1) = -a' ^ 2) :
    cov.scalarCurvature x = 6 * (a'' / a x.1 + (a' ^ 2 + K) / a x.1 ^ 2) := by
  rw [hW.scalarCurvature_eq hcov hcovB hcovF ha, hscalB, hscalF, hbox, hgrad, hd]
  field_simp [hW.ne_zero x.1]
  push_cast
  ring

omit [ContMDiffVectorBundle 2 EF (TangentSpace IF : F → Type _) IF]
  [ContMDiffCovariantDerivative covF 1] in
/-- `1 + 1` FLRW, horizontal block: `Ric = (ä / a) g`, as in the coordinate computation. -/
example (hd : Module.finrank ℝ EF = 1) (t : TangentSpace IB x.1) (ht : pseudoInner ℝ t t = -1)
    (hRicB : covB.ricci x.1 t t = 0) (hH : (covB.hessian (trivial IB B ℝ) a x.1 t t : ℝ) = a'') :
    cov.ricci x (inlT IB IF x t) (inlT IB IF x t) =
      a'' / a x.1 * pseudoInner ℝ (inlT IB IF x t) (inlT IB IF x t) := by
  rw [hW.ricci_inlT_inlT hcov hcovB hcovF ha, hRicB, hH, hd, hW.inner_inlT_inlT, ht]
  push_cast
  ring

omit [ContMDiffVectorBundle 2 EB (TangentSpace IB : B → Type _) IB]
  [ContMDiffCovariantDerivative covB 1] in
/-- `1 + 1` FLRW, vertical block: `Ric = (ä / a) g`, as in the coordinate computation. -/
example (hd : Module.finrank ℝ EF = 1) (hRicF : ∀ v w, covF.ricci x.2 v w = 0)
    (hbox : covB.laplacian a x.1 = -a'') (v w : TangentSpace IF x.2) :
    cov.ricci x (inrT IB IF x v) (inrT IB IF x w) =
      a'' / a x.1 * pseudoInner ℝ (inrT IB IF x v) (inrT IB IF x w) := by
  rw [hW.ricci_inrT_inrT hcov hcovB hcovF ha, hRicF, hbox, hd]
  field_simp [hW.ne_zero x.1]
  push_cast
  ring

end FLRW

end
