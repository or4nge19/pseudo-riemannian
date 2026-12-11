/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.PseudoRiemannianFrame
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Spray

/-!
# Regularity of the pseudo-Riemannian Levi-Civita connection

On a `C^{n+2}` manifold with a `C^{n+1}` nondegenerate metric, the constructed Levi-Civita
connection is `C^n`. The exponent includes `∞` and `ω`, and the signature is unrestricted.
The Koszul formula gives smooth pairings with a local frame. The smooth inverse metric recovers
the vector field, and evaluation on that frame recovers the hom-bundle section.

The proof adapts the frame argument in AutoFormalizer `e6a5f970c556ae61c99c185707630ee983eb3065`,
`Noether/Mathlib/Geometry/Manifold/VectorBundle/CovariantDerivative/LeviCivitaSmooth.lean`, to the
pseudo-Riemannian fork's connection and musical isomorphisms. No second connection is defined.
The degree-one metric and degree-two manifold instances are required to name the connection;
the higher regularity hypotheses imply them mathematically. Two instances supply the regularity
that names curvature: `C¹` for a `C²` metric on a `C³` manifold, and every `C^n`, `n ≤ ∞`, for
smooth data. Regularity passes from one Levi-Civita connection to every other
(`IsLeviCivitaConnection.contMDiffCovariantDerivative_of`). The geodesic spray of a Levi-Civita
connection inherits its regularity, with no Hausdorff hypothesis
(`IsLeviCivitaConnection.contMDiff_geodVF`).
-/

public section

open Bundle Set VectorField
open scoped Manifold ContDiff Topology

section Pairing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  {m : ℕ∞ω} [IsContMDiffPseudoRiemannianBundle I m E (TangentSpace I : M → Type _)]
  {Y Z : ∀ x : M, TangentSpace I x} {x : M}

/-- Pairing vector fields preserves regularity. Specifying the tangent bundle prevents
unification from confusing its fibres with a trivial bundle over the model space. -/
theorem ContMDiffAt.inner_tangentSpace
    (hY : ContMDiffAt I (I.prod 𝓘(ℝ, E)) m (T% Y) x)
    (hZ : ContMDiffAt I (I.prod 𝓘(ℝ, E)) m (T% Z) x) :
    ContMDiffAt I 𝓘(ℝ, ℝ) m (fun y ↦ inner ℝ (Y y) (Z y)) x :=
  ContMDiffAt.inner_bundle (F := E) (E := TangentSpace I) (b := id) hY hZ

end Pairing

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {n : ℕ∞ω} [IsManifold I (n + 2) M]
  [IsContMDiffPseudoRiemannianBundle I (n + 1) E (TangentSpace I : M → Type _)]

/-- The Koszul formula expresses the connection's metric pairings using one derivative
of the metric and vector fields. This works on any open set, in every signature. -/
theorem contMDiffOn_leviCivitaConnection_apply_inner {s : Set M} (hs : IsOpen s)
    {X Y Z : ∀ x : M, TangentSpace I x}
    (hX : ContMDiffOn I (I.prod 𝓘(ℝ, E)) (n + 1) (T% X) s)
    (hY : ContMDiffOn I (I.prod 𝓘(ℝ, E)) (n + 1) (T% Y) s)
    (hZ : ContMDiffOn I (I.prod 𝓘(ℝ, E)) (n + 1) (T% Z) s) :
    ContMDiffOn I 𝓘(ℝ, ℝ) n
      (fun x ↦ inner ℝ (leviCivitaConnection I M Y x (X x)) (Z x)) s := by
  have : IsManifold I (n + 1 + 1) M := by
    rw [add_assoc, show (1 : ℕ∞ω) + 1 = 2 by norm_num]
    infer_instance
  have : IsContMDiffPseudoRiemannianBundle I n E (TangentSpace I : M → Type _) :=
    IsContMDiffPseudoRiemannianBundle.of_le (n := n + 1) le_self_add
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  intro x hx
  refine ContMDiffAt.contMDiffWithinAt ?_
  have hXx := hX.contMDiffAt (hs.mem_nhds hx)
  have hYx := hY.contMDiffAt (hs.mem_nhds hx)
  have hZx := hZ.contMDiffAt (hs.mem_nhds hx)
  have hX' := hXx.of_le (le_self_add : n ≤ n + 1)
  have hY' := hYx.of_le (le_self_add : n ≤ n + 1)
  have hZ' := hZx.of_le (le_self_add : n ≤ n + 1)
  have hbr : ∀ {U V : ∀ x : M, TangentSpace I x},
      ContMDiffAt I (I.prod 𝓘(ℝ, E)) (n + 1) (T% U) x →
      ContMDiffAt I (I.prod 𝓘(ℝ, E)) (n + 1) (T% V) x →
      ContMDiffAt I (I.prod 𝓘(ℝ, E)) n (T% (mlieBracket I U V)) x := by
    intro U V hU hV
    have h := ContMDiffWithinAt.mlieBracketWithin_vectorField (I := I) (U := U) (V := V)
      (s := univ) (m := n) (x := x) (contMDiffWithinAt_univ.2 hU)
      (contMDiffWithinAt_univ.2 hV) uniqueMDiffOn_univ (mem_univ x) (by simp)
    rw [mlieBracketWithin_univ] at h
    exact contMDiffWithinAt_univ.1 h
  have h1 := (hYx.inner_tangentSpace hZx).mvfderiv hX' le_rfl
  have h2 := (hZx.inner_tangentSpace hXx).mvfderiv hY' le_rfl
  have h3 := (hXx.inner_tangentSpace hYx).mvfderiv hZ' le_rfl
  have h4 := hY'.inner_tangentSpace (hbr hXx hZx)
  have h5 := hZ'.inner_tangentSpace (hbr hYx hXx)
  have h6 := hX'.inner_tangentSpace (hbr hZx hYx)
  have hK := ((((h1.add h2).sub h3).sub h4).sub h5).add h6
  refine (hK.div_const 2).congr_of_eventuallyEq ?_
  filter_upwards [hs.mem_nhds hx] with y hy
  exact leviCivitaConnection_apply_inner I
    ((hX.contMDiffAt (hs.mem_nhds hy)).mdifferentiableAt (by simp))
    ((hY.contMDiffAt (hs.mem_nhds hy)).mdifferentiableAt (by simp))
    ((hZ.contMDiffAt (hs.mem_nhds hy)).mdifferentiableAt (by simp))

/-- **Local regularity of Levi-Civita**: a `C^{n+1}` metric yields a `C^n` connection.
Two frame criteria recover first the vector section, then the linear-map section. -/
theorem contMDiffCovariantDerivativeOn_leviCivitaConnection {s : Set M} (hs : IsOpen s) :
    ContMDiffCovariantDerivativeOn E n (leviCivitaConnection I M).toFun s where
  contMDiff {σ} hσ := by
    have : IsManifold I (n + 1 + 1) M := by
      rw [add_assoc, show (1 : ℕ∞ω) + 1 = 2 by norm_num]
      infer_instance
    have : ContMDiffVectorBundle (n + 1) E (TangentSpace I : M → Type _) I :=
      TangentBundle.contMDiffVectorBundle
    have : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
      ContMDiffVectorBundle.of_le (n := n + 1) le_self_add
    have : IsContMDiffPseudoRiemannianBundle I n E (TangentSpace I : M → Type _) :=
      IsContMDiffPseudoRiemannianBundle.of_le (n := n + 1) le_self_add
    intro x hx
    let e := trivializationAt E (TangentSpace I : M → Type _) x
    have ht : IsOpen (s ∩ e.baseSet) := hs.inter e.open_baseSet
    have hconn : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
        (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y) y
          (leviCivitaConnection I M σ y)) (s ∩ e.baseSet) := by
      refine e.contMDiffOn_hom_section_of_symmL_of_subset ht inter_subset_right _ fun w ↦ ?_
      rw [e.contMDiffOn_section_iff_inner_symmL_of_subset ht inter_subset_right]
      intro w'
      exact contMDiffOn_leviCivitaConnection_apply_inner ht
        ((e.contMDiffOn_symmL_const w).mono inter_subset_right)
        (hσ.mono inter_subset_left)
        ((e.contMDiffOn_symmL_const w').mono inter_subset_right)
    exact (hconn.contMDiffAt (ht.mem_nhds
      ⟨hx, FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x⟩)).contMDiffWithinAt

variable (I M) in
/-- **Regularity of the Levi-Civita connection**, including the smooth and analytic exponents.
Together with metric compatibility, vanishing torsion and uniqueness, this completes the
fundamental theorem for a finite-dimensional pseudo-Riemannian manifold. -/
theorem contMDiffCovariantDerivative_leviCivitaConnection :
    ContMDiffCovariantDerivative (leviCivitaConnection I M) n :=
  ⟨contMDiffCovariantDerivativeOn_leviCivitaConnection isOpen_univ⟩

/-- Every metric-compatible torsion-free connection has the expected local regularity.
Uniqueness is only needed on differentiable fields, precisely the fields tested by smoothness. -/
theorem IsLeviCivitaConnection.contMDiffCovariantDerivativeOn
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hcov : cov.IsLeviCivitaConnection) {s : Set M} (hs : IsOpen s) :
    ContMDiffCovariantDerivativeOn E n cov.toFun s where
  contMDiff {σ} hσ := by
    have h := (contMDiffCovariantDerivativeOn_leviCivitaConnection hs).contMDiff hσ
    refine h.congr fun x hx ↦ ?_
    congr 1
    ext v
    exact hcov.uniqueness I (isLeviCivitaConnection_leviCivitaConnection I)
      ((hσ.contMDiffAt (hs.mem_nhds hx)).mdifferentiableAt (by simp)) v

/-- Regularity follows from the defining properties of a Levi-Civita connection. -/
theorem IsLeviCivitaConnection.contMDiffCovariantDerivative
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hcov : cov.IsLeviCivitaConnection) : ContMDiffCovariantDerivative cov n :=
  ⟨hcov.contMDiffCovariantDerivativeOn isOpen_univ⟩

/-- **The geodesic spray of a Levi-Civita connection is as regular as the connection**: `C^n` on
`TM` for a `C^{n+1}` metric on a `C^{n+2}` manifold. No Hausdorff hypothesis: the connection is
regular on every frame domain (`contMDiffAt_horizontalLift`). -/
theorem IsLeviCivitaConnection.contMDiff_geodVF
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hcov : cov.IsLeviCivitaConnection) :
    ContMDiff I.tangent I.tangent.tangent n (T% cov.geodVF) := fun v₀ ↦ by
  have : IsManifold I (n + 1 + 1) M := by
    rw [add_assoc, one_add_one_eq_two]
    infer_instance
  have : ContMDiffVectorBundle (n + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffCovariantDerivativeOn E n cov
      (trivializationAt E (TangentSpace I) v₀.proj).baseSet :=
    hcov.contMDiffCovariantDerivativeOn (trivializationAt E (TangentSpace I) v₀.proj).open_baseSet
  exact cov.contMDiffAt_horizontalLift v₀ (U := fun v ↦ v.2) contMDiffAt_id

end CovariantDerivative

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov cov' : CovariantDerivative I E (TangentSpace I : M → Type _)}

/-- **Regularity passes between Levi-Civita connections**, at every order and with no regularity
of the metric beyond `C¹`: two of them agree on differentiable sections
(`IsLeviCivitaConnection.uniqueness`), and a `C^{n+1}` section is differentiable. -/
theorem CovariantDerivative.IsLeviCivitaConnection.contMDiffCovariantDerivative_of {n : ℕ∞ω}
    (hcov : cov.IsLeviCivitaConnection) (hcov' : cov'.IsLeviCivitaConnection)
    [hn : ContMDiffCovariantDerivative cov' n] : ContMDiffCovariantDerivative cov n where
  contMDiff := ⟨fun {σ} hσ ↦ (hn.contMDiff.contMDiff hσ).congr fun x hx ↦ by
    congr 1
    ext v
    exact hcov.uniqueness I hcov'
      ((hσ.contMDiffAt (isOpen_univ.mem_nhds hx)).mdifferentiableAt (by simp)) v⟩

end Transfer

section InfiniteRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]

/-- A smooth nondegenerate metric has a smooth Levi-Civita connection. -/
theorem CovariantDerivative.contMDiffCovariantDerivative_leviCivitaConnection_infty
    [IsManifold I ∞ M]
    [IsContMDiffPseudoRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] :
    ContMDiffCovariantDerivative (leviCivitaConnection I M) ∞ := by
  have h2 : (∞ : ℕ∞ω) + 2 = ∞ := by
    rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, ← add_assoc]
    simp
  have : IsManifold I (∞ + 2) M := by rw [h2]; infer_instance
  have : IsContMDiffPseudoRiemannianBundle I (∞ + 1) E (TangentSpace I : M → Type _) := by
    rw [show (∞ : ℕ∞ω) + 1 = ∞ by simp]
    infer_instance
  exact contMDiffCovariantDerivative_leviCivitaConnection I M

/-- **The Levi-Civita connection of a smooth metric is `C^n` for every `n ≤ ∞`**, as an instance,
so that its curvature, Ricci and scalar curvature are named without a regularity binder. -/
instance CovariantDerivative.instContMDiffCovariantDerivativeLeviCivitaConnection {n : ℕ∞ω}
    [ENat.LEInfty n] [IsManifold I ∞ M]
    [IsContMDiffPseudoRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] :
    ContMDiffCovariantDerivative (leviCivitaConnection I M) n := by
  have hle (k : ℕ) : n + k ≤ ∞ := by
    have hn : n ≤ ∞ := ENat.LEInfty.out
    induction n with
    | top => simp at hn
    | coe m => exact_mod_cast le_top
  have : IsManifold I (n + 2) M := IsManifold.of_le (n := ∞) (by exact_mod_cast hle 2)
  have : IsContMDiffPseudoRiemannianBundle I (n + 1) E (TangentSpace I : M → Type _) :=
    .of_le (n := ∞) (by exact_mod_cast hle 1)
  exact contMDiffCovariantDerivative_leviCivitaConnection I M

/-- **The Levi-Civita connection of a `C²` metric on a `C³` manifold is `C¹`**, as an instance:
the textbook class at which its curvature, Ricci and Einstein tensors are named. The case `n = 1`
of `contMDiffCovariantDerivative_leviCivitaConnection`; the Christoffel symbols are one
derivative below the metric and two below the charts. -/
instance CovariantDerivative.instContMDiffCovariantDerivativeLeviCivitaConnectionOne
    [IsManifold I 3 M] [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)] :
    ContMDiffCovariantDerivative (leviCivitaConnection I M) 1 := by
  have : IsManifold I (1 + 2) M := by norm_num; infer_instance
  have : IsContMDiffPseudoRiemannianBundle I (1 + 1) E (TangentSpace I : M → Type _) := by
    norm_num; infer_instance
  exact contMDiffCovariantDerivative_leviCivitaConnection I M

/-- An analytic nondegenerate metric has an analytic Levi-Civita connection. -/
theorem CovariantDerivative.contMDiffCovariantDerivative_leviCivitaConnection_analytic
    [IsManifold I ω M]
    [IsContMDiffPseudoRiemannianBundle I ω E (TangentSpace I : M → Type _)] :
    ContMDiffCovariantDerivative (leviCivitaConnection I M) ω := by
  have : IsManifold I (ω + 2) M := by simp; infer_instance
  have : IsContMDiffPseudoRiemannianBundle I (ω + 1) E (TangentSpace I : M → Type _) := by
    simp
    infer_instance
  exact contMDiffCovariantDerivative_leviCivitaConnection I M

end InfiniteRegularity
