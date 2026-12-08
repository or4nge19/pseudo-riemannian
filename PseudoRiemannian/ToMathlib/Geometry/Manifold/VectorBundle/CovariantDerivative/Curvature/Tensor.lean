/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Basic
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.Tensoriality

/-!
# The curvature tensor of a connection

The covariant-derivative commutator factors through the values of its two direction fields
and its section. Its tensorial laws, proved from the connection axioms and regularity, produce
a native curried continuous trilinear map. The direction germs need only be differentiable;
the section germ needs two continuous derivatives. The construction is independent of their choice
of extension.
-/

public section

open Bundle FiberBundle
open scoped Manifold ContDiff

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 2 F V I]
  (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov 1]

@[expose] public section

/-- **Curvature** as a continuous trilinear tensor, obtained from the connection commutator. -/
noncomputable def curvatureTensor (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] V x →L[ℝ] V x := by
  refine TensorialAt.mkHom₃OfContMDiff (I := I) (F := E) (F' := E) (F'' := F)
    (n := 1) (m := 1) (k := 2) (fun X Y σ ↦ cov.curvature X Y σ x) ?_ ?_ ?_ ?_ ?_ ?_
  · intro Y σ hY hσ f X hf hX
    exact cov.curvature_smul_left
      (hf.mdifferentiableAt (by simp)) (hX.mdifferentiableAt (by simp)) hσ
  · intro Y σ hY hσ X X' hX hX'
    exact cov.curvature_add_left
      (hX.mdifferentiableAt (by simp)) (hX'.mdifferentiableAt (by simp)) hσ
  · intro X σ hX hσ f Y hf hY
    exact cov.curvature_smul_right
      (hf.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp)) hσ
  · intro X σ hX hσ Y Y' hY hY'
    exact cov.curvature_add_right
      (hY.mdifferentiableAt (by simp)) (hY'.mdifferentiableAt (by simp)) hσ
  · intro X Y hX hY f σ hf hσ
    exact cov.curvature_smul_section hf hσ
      (hX.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp))
  · intro X Y hX hY σ σ' hσ hσ'
    exact cov.curvature_add_section hσ hσ'
      (hX.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp))

end

/-- The defining extensions are a computational choice; evaluation holds for every regular germ. -/
theorem curvatureTensor_apply_eq_extend (x : M) (u v : TangentSpace I x) (w : V x) :
    cov.curvatureTensor x u v w = cov.curvature (extend E u) (extend E v) (extend F w) x :=
  rfl

/-- Evaluation recovers the commutator on differentiable directions and a `C²` section germ. -/
theorem curvatureTensor_apply {X Y : ∀ x : M, TangentSpace I x} {σ : ∀ x : M, V x} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hσ : CMDiffAt 2 (T% σ) x) :
    cov.curvatureTensor x (X x) (Y x) (σ x) = cov.curvature X Y σ x := by
  rw [curvatureTensor_apply_eq_extend]
  calc
    cov.curvature (extend E (X x)) (extend E (Y x)) (extend F (σ x)) x =
        cov.curvature X Y (extend F (σ x)) x :=
      TensorialAt.pointwise₂ (I := I) (F := E) (F' := E)
        (Φ := fun U W ↦ cov.curvature U W (extend F (σ x)) x)
        (σ := extend E (X x)) (σ' := X) (τ := extend E (Y x)) (τ' := Y)
        (fun Y _ ↦ ⟨fun hf hX ↦ cov.curvature_smul_left hf hX (contMDiffAt_extend ..),
          fun hX hX' ↦ cov.curvature_add_left hX hX' (contMDiffAt_extend ..)⟩)
        (fun X _ ↦ ⟨fun hf hY ↦ cov.curvature_smul_right hf hY (contMDiffAt_extend ..),
          fun hY hY' ↦ cov.curvature_add_right hY hY' (contMDiffAt_extend ..)⟩)
        (mdifferentiableAt_extend I E (X x)) hX (mdifferentiableAt_extend I E (Y x)) hY
        (by simp) (by simp)
    _ = cov.curvature X Y σ x := TensorialAt.pointwise_of_contMDiff
      (Φ := fun τ ↦ cov.curvature X Y τ x)
      (fun hf hτ ↦ cov.curvature_smul_section hf hτ hX hY)
      (fun hτ hτ' ↦ cov.curvature_add_section hτ hτ' hX hY)
      (contMDiffAt_extend I F (σ x)) hσ (by simp)

/-- Curvature changes sign when the direction arguments are exchanged. -/
theorem curvatureTensor_swap (x : M) (u v : TangentSpace I x) :
    cov.curvatureTensor x u v = -cov.curvatureTensor x v u := by
  ext w
  exact cov.curvature_swap_apply (extend E u) (extend E v) (extend F w) x

/-- Curvature vanishes on a repeated direction. -/
@[simp]
theorem curvatureTensor_self (x : M) (u : TangentSpace I x) :
    cov.curvatureTensor x u u = 0 := by
  ext w
  simp only [curvatureTensor_apply_eq_extend, curvature_self, Pi.zero_apply,
    zero_apply]

/-- Values on regular section germs uniquely determine the curvature tensor. -/
theorem eq_curvatureTensor {x : M}
    (R : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] V x →L[ℝ] V x)
    (hR : ∀ X Y σ, CMDiffAt 1 (T% X) x → CMDiffAt 1 (T% Y) x →
      CMDiffAt 2 (T% σ) x → R (X x) (Y x) (σ x) = cov.curvature X Y σ x) :
    R = cov.curvatureTensor x := by
  ext u v w
  simpa only [curvatureTensor_apply_eq_extend, extend_apply_self] using
    hR (extend E u) (extend E v) (extend F w)
      (contMDiffAt_extend ..) (contMDiffAt_extend ..) (contMDiffAt_extend ..)

/-- The commutator depends only on the three input values once its regularity requirements hold. -/
theorem curvature_congr_of_value_eq
    {X X' Y Y' : ∀ x : M, TangentSpace I x} {σ σ' : ∀ x : M, V x} {x : M}
    (hX : MDiffAt (T% X) x) (hX' : MDiffAt (T% X') x)
    (hY : MDiffAt (T% Y) x) (hY' : MDiffAt (T% Y') x)
    (hσ : CMDiffAt 2 (T% σ) x) (hσ' : CMDiffAt 2 (T% σ') x)
    (hXX' : X x = X' x) (hYY' : Y x = Y' x) (hσσ' : σ x = σ' x) :
    cov.curvature X Y σ x = cov.curvature X' Y' σ' x := by
  rw [← cov.curvatureTensor_apply hX hY hσ, ← cov.curvatureTensor_apply hX' hY' hσ',
    hXX', hYY', hσσ']

/-- Vanishing of the tensor is equivalent to vanishing of the actual commutator on regular germs. -/
theorem curvatureTensor_eq_zero_iff (x : M) : cov.curvatureTensor x = 0 ↔
    ∀ X Y σ, MDiffAt (T% X) x → MDiffAt (T% Y) x → CMDiffAt 2 (T% σ) x →
      cov.curvature X Y σ x = 0 := by
  constructor
  · intro hR X Y σ hX hY hσ
    rw [← cov.curvatureTensor_apply hX hY hσ, hR]
    rfl
  · intro hR
    symm
    apply cov.eq_curvatureTensor
    intro X Y σ hX hY hσ
    exact (hR X Y σ (hX.mdifferentiableAt (by simp))
      (hY.mdifferentiableAt (by simp)) hσ).symm

end CovariantDerivative
