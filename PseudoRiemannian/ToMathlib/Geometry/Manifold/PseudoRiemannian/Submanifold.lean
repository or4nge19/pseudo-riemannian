/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Induced
public import PseudoRiemannian.ToMathlib.Analysis.InnerProductSpace.PseudoAdjoint
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.PullbackCurvature
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.PullbackSmooth
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.MetricPullback
public import Mathlib.Geometry.Manifold.ImmersionDiff

/-!
# Semi-Riemannian submanifolds

An isometric immersion `ι : M → N` of pseudo-Riemannian manifolds (O'Neill, Definition 4.42)
carries the induced connection `D̄ = ι^* ∇̄` on vector fields along `ι`, the sections of `ι^* TN`.
The pushforward `dι Y` of a vector field is such a section (`mfderivAlong`), and its induced
derivative splits into a tangential and a normal part (O'Neill, Lemmas 4.3 and 4.4):
`D̄_u (dι Y) = dι (∇_u Y) + II(u, Y x)`. The tangential part is the Levi-Civita connection `∇` of
the induced metric; the normal part is the shape tensor `II`, a symmetric tensor with values in
the normal space `(dι T_x M)^⊥`. The **Gauss equation** (O'Neill, Theorem 4.5) recovers the
curvature of `M` from the tangential curvature of `N` and `II`. Signature and codimension are
arbitrary.

## Main definitions

* `PseudoRiemannian.IsIsometricImmersion ι`: `ι` is smooth and `⟪dι u, dι v⟫ = ⟪u, v⟫`.
* `PseudoRiemannian.IsIsometricImmersion.shapeTensor`: the shape tensor
  `II(u, v) = nor D̄_u (dι V)`.

## Main statements

* `ContMDiffAt.contMDiffAt_mfderiv_section`, `ContMDiffAt.mdifferentiableAt_mfderiv_section`:
  pushforwards of regular fields are regular sections along a map.
* `PseudoRiemannian.IsIsometricImmersion.injective`, `inner_mfderivAlong`,
  `isIsometricImmersion_pullback`: basic API and the constructor; `comp` and `of_comp`:
  compositions, and maps through which an isometric immersion factors isometrically.
* `PseudoRiemannian.IsIsometricImmersion.shapeTensor_apply`, `inner_shapeTensor_mfderivAlong`,
  `shapeTensor_comm`: the shape tensor is the normal part, is normal and is symmetric (O'Neill,
  Lemma 4.4).
* `PseudoRiemannian.IsIsometricImmersion.inner_pullback_normal`: **Weingarten's identity**
  `⟪D̄_u ξ, dι v⟫ = -⟪ξ, II(u, v)⟫` for normal sections `ξ`.
* `PseudoRiemannian.IsIsometricImmersion.inner_apply_eq_inner_pullback`,
  `adjoint_pullback_apply`: the Levi-Civita connection of `M` is the tangential part of the
  induced connection (O'Neill, Lemma 4.3).
* `PseudoRiemannian.IsIsometricImmersion.pullback_mfderivAlong`: the **Gauss formula**
  `D̄_u (dι Y) = dι (∇_u Y) + II(u, Y x)`.
* `PseudoRiemannian.IsIsometricImmersion.inner_curvatureTensor`: the **Gauss equation**.
* `PseudoRiemannian.isIsometricImmersion_continuousLinearMap`: a linear isometry of a
  pseudo-inner product space is an isometric immersion of its constant metric (O'Neill,
  Lemma 3.7).

## Conventions

The curvature tensor is `R(X, Y) = ∇_X ∇_Y - ∇_Y ∇_X - ∇_[X, Y]`, the negative of O'Neill's
`R_{XY}` (O'Neill, Lemma 3.35 and Remark 3.55). O'Neill's Gauss equation therefore reads
`⟪R(u, v) w, t⟫ = ⟪R̄(u, v) w, t⟫ + ⟪II(u, t), II(v, w)⟫ - ⟪II(u, w), II(v, t)⟫`.

## Implementation notes

The tangential part is the Koszul formula of `M` evaluated in `N`, whose brackets are the torsion
identity of the induced connection (`CovariantDerivative.pullback_mfderivAlong_sub`). The Gauss
equation pairs second derivatives with tangent vectors, as O'Neill does, and uses that the
curvature of `D̄` is the pullback of the curvature of `∇̄` (`curvatureTensor_pullback`). Theorems
take the fibrewise instance `[∀ x, PseudoInnerProductSpace ℝ (TangentSpace I x)]` with the
hypothesis `h : IsIsometricImmersion ι`; `isIsometricImmersion_pullback` provides the pullback
metric `ι^* g` (`Bundle.ContMDiffPseudoRiemannianMetric.pullback`) when it is nondegenerate.
O'Neill works with a submanifold `M ⊆ N` and transfers the results to immersions locally
(Lemma 4.43); here they are proved for an isometric immersion directly.

## References

* Barrett O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic
  Press (1983), Lemma 3.7 and chapter 4 (Lemmas 4.3 and 4.4, Theorem 4.5, Definition 4.42).
-/

public section

open Bundle FiberBundle Filter Set VectorField PseudoInnerProductSpace
open scoped Manifold ContDiff Topology

/-! ### Pushforwards of vector fields along a map -/

section Pushforward

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  {f : C^1⟮I, M; J, N⟯} {V : Π x : M, TangentSpace I x} {x : M}

/-- The pushforward of a `C^m` vector field by a `C^n` map is a `C^m` section of the pullback
of the tangent bundle, for `m + 1 ≤ n`. -/
theorem ContMDiffAt.contMDiffAt_mfderiv_section {n m : ℕ∞ω} (hf : ContMDiffAt I J n f x)
    (hV : CMDiffAt m (T% V) x) (hmn : m + 1 ≤ n) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E')) m
      (fun y ↦ (⟨y, mfderivAlong I J f y (V y)⟩ :
        TotalSpace E' ((f : M → N) *ᵖ (TangentSpace J)))) x :=
  (contMDiffAt_section_pullback_iff (hf.of_le (le_self_add.trans hmn))).mpr
    ((hf.contMDiffAt_tangentMap (X := (⟨x, V x⟩ : TangentBundle I M)) hmn).comp x hV)

/-- The pushforward of a differentiable vector field by a map that is `C²` at `x` is a
differentiable section of the pullback of the tangent bundle. -/
theorem ContMDiffAt.mdifferentiableAt_mfderiv_section (hf : ContMDiffAt I J 2 f x)
    (hV : MDiffAt (T% V) x) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, E'))
      (fun y ↦ (⟨y, mfderivAlong I J f y (V y)⟩ :
        TotalSpace E' ((f : M → N) *ᵖ (TangentSpace J)))) x :=
  (mdifferentiableAt_section_pullback_iff (hf.mdifferentiableAt two_ne_zero)).mpr
    (((hf.contMDiffAt_tangentMap (m := 1) (X := (⟨x, V x⟩ : TangentBundle I M))
      (by norm_num)).mdifferentiableAt one_ne_zero).comp x hV)

end Pushforward

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [∀ y : N, PseudoInnerProductSpace ℝ (TangentSpace J y)]

/-- An _isometric immersion_ (O'Neill, Definition 4.42) of a pseudo-Riemannian manifold `M` into a
pseudo-Riemannian manifold `N`: a smooth map with `ι^* g_N = g_M`, that is
`⟪dι u, dι v⟫ = ⟪u, v⟫`. The differential is then injective, since the metric of `M` is
nondegenerate, and the image of each `dι` is a nondegenerate subspace. A semi-Riemannian
submanifold is the case of an inclusion. -/
structure IsIsometricImmersion (ι : C^1⟮I, M; J, N⟯) : Prop where
  /-- The immersion is smooth. -/
  contMDiff : ContMDiff I J ∞ ι
  /-- The metric of `M` is induced by `ι`. -/
  inner_mfderiv : ∀ x (u v : TangentSpace I x),
    pseudoInner ℝ (mfderiv I J ι x u) (mfderiv I J ι x v) = pseudoInner ℝ u v

namespace IsIsometricImmersion

variable {ι : C^1⟮I, M; J, N⟯}

theorem contMDiffAt (h : IsIsometricImmersion ι) (x : M) {n : ℕ∞ω} (hn : n ≤ ∞) :
    ContMDiffAt I J n ι x :=
  (h.contMDiff x).of_le hn

/-- The isometry, read in the fibres of `ι^* TN`. -/
theorem inner_mfderivAlong (h : IsIsometricImmersion ι) (x : M) (u v : TangentSpace I x) :
    pseudoInner ℝ (mfderivAlong I J ι x u) (mfderivAlong I J ι x v) = pseudoInner ℝ u v :=
  h.inner_mfderiv x u v

/-- The differential of an isometric immersion is injective. -/
theorem injective (h : IsIsometricImmersion ι) (x : M) : Function.Injective (mfderiv I J ι x) :=
  injective_of_inner_eq (A := (mfderiv I J ι x).toLinearMap) one_ne_zero fun u v ↦ by
    rw [one_mul]; exact h.inner_mfderiv x u v

/-- An isometric immersion is an immersion in the sense of differentials, when the target is
finite-dimensional. -/
theorem isDiffImmersionAt [FiniteDimensional ℝ E'] (h : IsIsometricImmersion ι) (x : M) :
    IsDiffImmersionAt I J ι x :=
  .of_injective_of_finiteDimensional (h.injective x)

section Comp

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]
  [∀ z : P, PseudoInnerProductSpace ℝ (TangentSpace K z)] {ψ : C^1⟮J, N; K, P⟯}

/-- A composition of isometric immersions is an isometric immersion. -/
theorem comp (hψ : IsIsometricImmersion ψ) (hι : IsIsometricImmersion ι) :
    IsIsometricImmersion (ψ.comp ι) where
  contMDiff := hψ.contMDiff.comp hι.contMDiff
  inner_mfderiv x u v := by
    have hd : mfderiv I K (ψ.comp ι) x = (mfderiv J K ψ (ι x)).comp (mfderiv I J ι x) :=
      mfderiv_comp x ((hψ.contMDiff (ι x)).mdifferentiableAt (by simp))
        ((hι.contMDiff x).mdifferentiableAt (by simp))
    rw [hd]
    exact (hψ.inner_mfderiv _ _ _).trans (hι.inner_mfderiv x u v)

/-- A smooth map through which an isometric immersion factors isometrically is an isometric
immersion: if `ψ` and `ψ ∘ φ` are isometric immersions, so is `φ`. Ambient isometries that
preserve a submanifold restrict to isometries of it this way. -/
theorem of_comp {φ : C^1⟮I, M; J, N⟯} (hψ : IsIsometricImmersion ψ)
    (h : IsIsometricImmersion (ψ.comp φ)) (hφ : ContMDiff I J ∞ φ) : IsIsometricImmersion φ where
  contMDiff := hφ
  inner_mfderiv x u v := by
    have hd : mfderiv I K (ψ.comp φ) x = (mfderiv J K ψ (φ x)).comp (mfderiv I J φ x) :=
      mfderiv_comp x ((hψ.contMDiff (φ x)).mdifferentiableAt (by simp))
        ((hφ x).mdifferentiableAt (by simp))
    rw [← hψ.inner_mfderiv, ← h.inner_mfderiv, hd]
    rfl

end Comp

variable [FiniteDimensional ℝ E]

omit [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)] in
/-- The pullback metric makes an immersion isometric: if the pullback form `ι^* g` is
nondegenerate, the metric it defines (`Bundle.ContMDiffPseudoRiemannianMetric.pullback`) turns
`ι` into an isometric immersion. -/
theorem isIsometricImmersion_pullback [IsManifold I 1 M] [IsManifold J 1 N] {n : ℕ∞ω}
    [IsManifold I (n + 1) M]
    [IsContMDiffPseudoRiemannianBundle J n E' (TangentSpace J : N → Type _)]
    (hι : ContMDiff I J ∞ ι) (hn : n + 1 ≤ ∞)
    (hnd : ∀ x (v : TangentSpace I x), (∀ w, pullbackForm I J ι x v w = 0) → v = 0) :
    letI := (Bundle.ContMDiffPseudoRiemannianMetric.pullback (ι : M → N) (hι.of_le hn)
      hnd).toPseudoInnerProductSpace
    IsIsometricImmersion ι :=
  letI := (Bundle.ContMDiffPseudoRiemannianMetric.pullback (ι : M → N) (hι.of_le hn)
    hnd).toPseudoInnerProductSpace
  ⟨hι, fun x u v ↦ (pullbackForm_apply I J ι x u v).symm⟩

/-! ### The shape tensor -/

section ShapeTensor

variable [FiniteDimensional ℝ E'] [IsManifold I 2 M] [IsManifold J 2 N]

/-- The normal part of the induced derivative of a pushforward is tensorial in the field. -/
theorem tensorialAt_normalPart_pullback (h : IsIsometricImmersion ι)
    (covN : CovariantDerivative J E' (TangentSpace J : N → Type _)) {x : M}
    (U : Π y, TangentSpace I y) :
    TensorialAt I E (fun V : Π y, TangentSpace I y ↦ normalPart (mfderivAlong I J ι x)
      (covN.pullback ι (fun y ↦ mfderivAlong I J ι y (V y)) x (U x))) x := by
  have hι : ContMDiffAt I J 2 ι x := h.contMDiffAt x (by simp)
  refine ⟨fun {f V} hf hV ↦ ?_, fun {V W} hV hW ↦ ?_⟩
  · have hfun : (fun y ↦ mfderivAlong I J ι y ((f • V) y)) =
        f • fun y ↦ mfderivAlong I J ι y (V y) := by
      funext y
      exact map_smul (mfderivAlong I J ι y) (f y) (V y)
    rw [hfun, (covN.pullback ι).isCovariantDerivativeOnUniv.leibniz
      (hι.mdifferentiableAt_mfderiv_section hV) hf]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul,
      normalPart_apply (h.inner_mfderivAlong x), smul_zero, add_zero]
  · have hfun : (fun y ↦ mfderivAlong I J ι y ((V + W) y)) =
        (fun y ↦ mfderivAlong I J ι y (V y)) + fun y ↦ mfderivAlong I J ι y (W y) := by
      funext y
      exact map_add (mfderivAlong I J ι y) (V y) (W y)
    rw [hfun, (covN.pullback ι).isCovariantDerivativeOnUniv.add
      (hι.mdifferentiableAt_mfderiv_section hV) (hι.mdifferentiableAt_mfderiv_section hW)]
    simp only [add_apply, map_add]

/-- The normal part of the induced derivative is tensorial in the direction. -/
theorem tensorialAt_normalPart_pullback_left
    (covN : CovariantDerivative J E' (TangentSpace J : N → Type _)) {x : M}
    (V : Π y, TangentSpace I y) :
    TensorialAt I E (fun U : Π y, TangentSpace I y ↦ normalPart (mfderivAlong I J ι x)
      (covN.pullback ι (fun y ↦ mfderivAlong I J ι y (V y)) x (U x))) x :=
  ⟨fun {f U} _ _ ↦ by simp, fun {U W} _ _ ↦ by simp⟩

@[expose] public section

/-- The _shape tensor_ (second fundamental form tensor, O'Neill, Lemma 4.4) of an isometric
immersion: `II(u, v) = nor D̄_u (dι V)` for any field `V` with `V x = v`, the normal part of the
induced derivative of a pushforward. It takes values in the normal space `(dι T_x M)^⊥`. -/
noncomputable def shapeTensor (h : IsIsometricImmersion ι)
    (covN : CovariantDerivative J E' (TangentSpace J : N → Type _)) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ((ι : M → N) *ᵖ (TangentSpace J)) x :=
  TensorialAt.mkHom₂ (fun U V : Π y, TangentSpace I y ↦ normalPart (mfderivAlong I J ι x)
      (covN.pullback ι (fun y ↦ mfderivAlong I J ι y (V y)) x (U x))) x
    (fun V _ ↦ tensorialAt_normalPart_pullback_left covN V)
    (fun U _ ↦ h.tensorialAt_normalPart_pullback covN U)

end

/-- The shape tensor on a differentiable field: `II(u, V x) = nor D̄_u (dι V)`. -/
theorem shapeTensor_apply (h : IsIsometricImmersion ι)
    (covN : CovariantDerivative J E' (TangentSpace J : N → Type _)) {V : Π y, TangentSpace I y}
    {x : M} (hV : MDiffAt (T% V) x) (u : TangentSpace I x) :
    h.shapeTensor covN x u (V x) = normalPart (mfderivAlong I J ι x)
      (covN.pullback ι (fun y ↦ mfderivAlong I J ι y (V y)) x u) := by
  have := TensorialAt.mkHom₂_apply (Φ := fun U V : Π y, TangentSpace I y ↦
      normalPart (mfderivAlong I J ι x)
        (covN.pullback ι (fun y ↦ mfderivAlong I J ι y (V y)) x (U x)))
    (fun V _ ↦ tensorialAt_normalPart_pullback_left covN V)
    (fun U _ ↦ h.tensorialAt_normalPart_pullback covN U) (mdifferentiableAt_extend I E u) hV
  simp only [extend_apply_self] at this
  exact this

/-- The shape tensor is normal: `⟪II(u, v), dι w⟫ = 0`. -/
@[simp]
theorem inner_shapeTensor_mfderivAlong (h : IsIsometricImmersion ι)
    (covN : CovariantDerivative J E' (TangentSpace J : N → Type _)) (x : M)
    (u v w : TangentSpace I x) :
    pseudoInner ℝ (h.shapeTensor covN x u v) (mfderivAlong I J ι x w) = 0 := by
  rw [← extend_apply_self E v, h.shapeTensor_apply covN (mdifferentiableAt_extend I E v)]
  exact inner_normalPart_apply (h.inner_mfderivAlong x) _ w

variable {covN : CovariantDerivative J E' (TangentSpace J : N → Type _)}
  [IsContMDiffPseudoRiemannianBundle J 1 E' (TangentSpace J : N → Type _)]

/-- **Weingarten's identity** for a normal section `ξ` along `ι`:
`⟪D̄_u ξ, dι v⟫ = -⟪ξ, II(u, v)⟫`. -/
theorem inner_pullback_normal (h : IsIsometricImmersion ι) (hcovN : covN.IsPseudoMetricCompatible)
    {ξ : Π y, ((ι : M → N) *ᵖ (TangentSpace J)) y}
    (hξ : ∀ y (w : TangentSpace I y), pseudoInner ℝ (ξ y) (mfderivAlong I J ι y w) = 0) {x : M}
    (hξx : MDifferentiableAt I (I.prod 𝓘(ℝ, E'))
      (fun y ↦ (⟨y, ξ y⟩ : TotalSpace E' ((ι : M → N) *ᵖ (TangentSpace J)))) x)
    (u v : TangentSpace I x) :
    pseudoInner ℝ (covN.pullback ι ξ x u) (mfderivAlong I J ι x v) =
      -pseudoInner ℝ (ξ x) (h.shapeTensor covN x u v) := by
  set V : Π y, TangentSpace I y := extend E v
  have hV : MDiffAt (T% V) x := mdifferentiableAt_extend I E v
  have hι : ContMDiffAt I J 2 ι x := h.contMDiffAt x (by simp)
  have hd := (hcovN.pullback ι).mvfderiv_inner_eq (fun _ ↦ u) hξx
    (hι.mdifferentiableAt_mfderiv_section hV)
  have hzero : (fun y ↦ pseudoInner ℝ (ξ y) (mfderivAlong I J ι y (V y))) = fun _ ↦ 0 :=
    funext fun y ↦ hξ y (V y)
  simp only at hd
  rw [hzero, mvfderiv_const, zero_apply] at hd
  have hnor : pseudoInner ℝ (ξ x) (covN.pullback ι (fun y ↦ mfderivAlong I J ι y (V y)) x u) =
      pseudoInner ℝ (ξ x) (h.shapeTensor covN x u v) := by
    rw [← extend_apply_self E v, h.shapeTensor_apply covN hV]
    conv_lhs => rw [← apply_adjoint_add_normalPart (mfderivAlong I J ι x)
      (covN.pullback ι (fun y ↦ mfderivAlong I J ι y (V y)) x u)]
    rw [pseudoInner_add_right, hξ, zero_add]
  rw [show V x = v from extend_apply_self E v] at hd
  linarith

omit [IsContMDiffPseudoRiemannianBundle J 1 E' (TangentSpace J : N → Type _)] in
/-- The shape tensor is symmetric (O'Neill, Lemma 4.4), by the torsion identity of the induced
connection. -/
theorem shapeTensor_comm (h : IsIsometricImmersion ι) (hcovN : covN.torsion = 0) (x : M)
    (u v : TangentSpace I x) :
    h.shapeTensor covN x u v = h.shapeTensor covN x v u := by
  have hU := mdifferentiableAt_extend I E u
  have hV := mdifferentiableAt_extend I E v
  have hι : ContMDiffAt I J 2 ι x := h.contMDiffAt x (by simp)
  have key := covN.pullback_mfderivAlong_sub hcovN ι hι hU hV
  have h1 := h.shapeTensor_apply covN hV u
  have h2 := h.shapeTensor_apply covN hU v
  simp only [extend_apply_self] at h1 h2 key
  rw [h1, h2, ← sub_eq_zero, ← map_sub, key, normalPart_apply (h.inner_mfderivAlong x)]

/-! ### The Gauss formula -/

variable [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

/-- The Levi-Civita connection of `M` is the tangential part of the induced connection
(O'Neill, Lemma 4.3): `⟪∇_u Y, v⟫ = ⟪D̄_u (dι Y), dι v⟫`, with `D̄` the pullback of the Levi-Civita
connection of `N`. The Koszul formula of `M` is evaluated in `N`, where the brackets are the
torsion of `D̄` along `ι`. -/
theorem inner_apply_eq_inner_pullback (h : IsIsometricImmersion ι)
    (hcovN : covN.IsPseudoLeviCivitaConnection) (hcov : cov.IsPseudoLeviCivitaConnection)
    {Y : Π y, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) (u v : TangentSpace I x) :
    pseudoInner ℝ (cov Y x u) v =
      pseudoInner ℝ (covN.pullback ι (fun y ↦ mfderivAlong I J ι y (Y y)) x u)
        (mfderivAlong I J ι x v) := by
  set X : Π y, TangentSpace I y := extend E u
  set Z : Π y, TangentSpace I y := extend E v
  have hX : MDiffAt (T% X) x := mdifferentiableAt_extend I E u
  have hZ : MDiffAt (T% Z) x := mdifferentiableAt_extend I E v
  have hXx : X x = u := extend_apply_self _ u
  have hZx : Z x = v := extend_apply_self _ v
  have hι : ContMDiffAt I J 2 ι x := h.contMDiffAt x (by simp)
  have hD := hcovN.isPseudoMetricCompatible.pullback ι
  have K := hcov.apply_eq I hX hY hZ
  have hpair (A B : Π y, TangentSpace I y) :
      (fun y ↦ pseudoInner ℝ (A y) (B y)) =
        fun y ↦ pseudoInner ℝ (mfderivAlong I J ι y (A y)) (mfderivAlong I J ι y (B y)) :=
    funext fun y ↦ (h.inner_mfderivAlong y _ _).symm
  have hd (A B C : Π y, TangentSpace I y) (hA : MDiffAt (T% A) x) (hB : MDiffAt (T% B) x) :
      mvfderiv I (fun y ↦ pseudoInner ℝ (A y) (B y)) x (C x) =
        pseudoInner ℝ (covN.pullback ι (fun y ↦ mfderivAlong I J ι y (A y)) x (C x))
          (mfderivAlong I J ι x (B x)) +
        pseudoInner ℝ (mfderivAlong I J ι x (A x))
          (covN.pullback ι (fun y ↦ mfderivAlong I J ι y (B y)) x (C x)) := by
    rw [hpair]
    exact hD.mvfderiv_inner_eq C (hι.mdifferentiableAt_mfderiv_section hA)
      (hι.mdifferentiableAt_mfderiv_section hB)
  have hb (A B C : Π y, TangentSpace I y) (hA : MDiffAt (T% A) x) (hB : MDiffAt (T% B) x) :
      pseudoInner ℝ (C x) (mlieBracket I A B x) =
        pseudoInner ℝ (mfderivAlong I J ι x (C x))
          (covN.pullback ι (fun y ↦ mfderivAlong I J ι y (B y)) x (A x) -
            covN.pullback ι (fun y ↦ mfderivAlong I J ι y (A y)) x (B x)) := by
    rw [← h.inner_mfderivAlong, covN.pullback_mfderivAlong_sub hcovN.torsion ι hι hA hB]
  simp only at K
  rw [hd Y Z X hY hZ, hd Z X Y hZ hX, hd X Y Z hX hY, hb X Z Y hX hZ, hb Y X Z hY hX,
    hb Z Y X hZ hY, hXx, hZx] at K
  rw [K]
  simp only [pseudoInner_sub_right]
  set a := mfderivAlong I J ι x u
  set b := mfderivAlong I J ι x (Y x)
  set c := mfderivAlong I J ι x v
  set DYZ := covN.pullback ι (fun y ↦ mfderivAlong I J ι y (Z y)) x (Y x)
  set DZX := covN.pullback ι (fun y ↦ mfderivAlong I J ι y (X y)) x v
  set DXY := covN.pullback ι (fun y ↦ mfderivAlong I J ι y (Y y)) x u
  rw [real_pseudoInner_comm a DYZ, real_pseudoInner_comm b DZX,
    real_pseudoInner_comm DXY c]
  ring

/-- The tangential part of the induced derivative is the Levi-Civita connection of `M`
(O'Neill, Lemma 4.3): `D_u Y = tan D̄_u (dι Y)`, read through the adjoint of `dι`. -/
theorem adjoint_pullback_apply (h : IsIsometricImmersion ι)
    (hcovN : covN.IsPseudoLeviCivitaConnection) (hcov : cov.IsPseudoLeviCivitaConnection)
    {Y : Π y, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    PseudoInnerProductSpace.adjoint (mfderivAlong I J ι x)
        (covN.pullback ι (fun y ↦ mfderivAlong I J ι y (Y y)) x u) = cov Y x u := by
  refine sub_eq_zero.mp (eq_zero_of_pseudoInner_eq_zero (𝕜 := ℝ) fun v ↦ ?_)
  rw [pseudoInner_sub_left, PseudoInnerProductSpace.inner_adjoint_left,
    h.inner_apply_eq_inner_pullback hcovN hcov hY, sub_self]

/-- The **Gauss formula** (O'Neill, after Lemma 4.4): the induced derivative of a pushforward splits
into its tangential part, the pushforward of the Levi-Civita derivative of `M`, and its normal
part, the shape tensor: `D̄_u (dι Y) = dι (∇_u Y) + II(u, Y x)`. -/
theorem pullback_mfderivAlong (h : IsIsometricImmersion ι)
    (hcovN : covN.IsPseudoLeviCivitaConnection) (hcov : cov.IsPseudoLeviCivitaConnection)
    {Y : Π y, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    covN.pullback ι (fun y ↦ mfderivAlong I J ι y (Y y)) x u =
      mfderivAlong I J ι x (cov Y x u) + h.shapeTensor covN x u (Y x) := by
  rw [h.shapeTensor_apply covN hY, ← h.adjoint_pullback_apply hcovN hcov hY,
    apply_adjoint_add_normalPart]

end ShapeTensor

/-! ### The Gauss equation -/

section GaussEquation

open CovariantDerivative

variable [FiniteDimensional ℝ E'] [T2Space M] [IsManifold I ∞ M] [T2Space N] [IsManifold J ∞ N]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  [IsContMDiffPseudoRiemannianBundle J 1 E' (TangentSpace J : N → Type _)]
  {covN : CovariantDerivative J E' (TangentSpace J : N → Type _)}
  [ContMDiffCovariantDerivative covN 1]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]

/-- The **Gauss equation** (O'Neill, Theorem 4.5): the curvature of `M` is the tangential
curvature of `N` corrected by the shape tensor,
`⟪R(u, v) w, t⟫ = ⟪R̄(dι u, dι v) dι w, dι t⟫ + ⟪II(u, t), II(v, w)⟫ - ⟪II(u, w), II(v, t)⟫`,
in the curvature convention `R(X, Y) = ∇_X ∇_Y - ∇_Y ∇_X - ∇_[X, Y]` (O'Neill's `R_{XY}` is its
negative). -/
theorem inner_curvatureTensor (h : IsIsometricImmersion ι)
    (hcovN : covN.IsPseudoLeviCivitaConnection) (hcov : cov.IsPseudoLeviCivitaConnection) (x : M)
    (u v w t : TangentSpace I x) :
    pseudoInner ℝ (cov.curvatureTensor x u v w) t =
      pseudoInner ℝ (covN.curvatureTensor (ι x) (mfderiv I J ι x u) (mfderiv I J ι x v)
          (mfderiv I J ι x w)) (mfderiv I J ι x t) +
        pseudoInner ℝ (h.shapeTensor covN x u t) (h.shapeTensor covN x v w) -
        pseudoInner ℝ (h.shapeTensor covN x u w) (h.shapeTensor covN x v t) := by
  have hι2 : ContMDiff I J 2 ι := h.contMDiff.of_le (by simp)
  have : ContMDiffVectorBundle 2 E' ((ι : M → N) *ᵖ (TangentSpace J)) I :=
    ContMDiffVectorBundle.pullback_of_contMDiff hι2
  have : ContMDiffCovariantDerivative (covN.pullback ι) 1 := by
    have : ContMDiffVectorBundle (1 + 1) E' (TangentSpace J : N → Type _) J := by
      norm_num; infer_instance
    have : IsManifold J (1 + 1) N := by norm_num; infer_instance
    exact covN.contMDiffCovariantDerivative_pullback (n := 1) ι
      (h.contMDiff.of_le (by norm_num)) (by norm_num)
  set X : Π y, TangentSpace I y := extend E u
  set Y : Π y, TangentSpace I y := extend E v
  set Z : Π y, TangentSpace I y := extend E w
  have hX : MDiffAt (T% X) x := mdifferentiableAt_extend I E u
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend I E v
  have hZ : CMDiffAt 2 (T% Z) x := contMDiffAt_extend I E w
  have hZ1 : MDiffAt (T% Z) x := hZ.mdifferentiableAt two_ne_zero
  have hι : ContMDiffAt I J 2 ι x := h.contMDiffAt x (by simp)
  have hιZ := (h.contMDiffAt x (n := 3) (by simp)).contMDiffAt_mfderiv_section hZ (by norm_num)
  have hZev : ∀ᶠ y in 𝓝 x, MDiffAt (T% Z) y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by norm_num : (2 : ℕ∞ω) ≠ ∞)).mp hZ).mono
      fun y hy ↦ hy.mdifferentiableAt two_ne_zero
  -- the second covariant derivative of `M`, paired with a tangent vector
  have key (A B : Π y, TangentSpace I y) (hA : MDiffAt (T% A) x) (hB : MDiffAt (T% B) x) :
      pseudoInner ℝ (cov (fun y ↦ cov Z y (B y)) x (A x)) t =
        pseudoInner ℝ ((covN.pullback ι) (fun y ↦ (covN.pullback ι)
            (fun z ↦ mfderivAlong I J ι z (Z z)) y (B y)) x (A x)) (mfderivAlong I J ι x t) +
          pseudoInner ℝ (h.shapeTensor covN x (B x) (Z x)) (h.shapeTensor covN x (A x) t) := by
    have hW : MDiffAt (T% (fun y ↦ cov Z y (B y))) x := cov.mdifferentiableAt_apply hZ hB
    have hDZ := (covN.pullback ι).mdifferentiableAt_apply hιZ hB
    let S : Π y, ((ι : M → N) *ᵖ (TangentSpace J)) y :=
      fun y ↦ h.shapeTensor covN y (B y) (Z y)
    have hdιW := hι.mdifferentiableAt_mfderiv_section hW
    have hev : ∀ᶠ y in 𝓝 x, mfderivAlong I J ι y (cov Z y (B y)) + S y =
        (covN.pullback ι) (fun z ↦ mfderivAlong I J ι z (Z z)) y (B y) := by
      filter_upwards [hZev] with y hy
      exact (h.pullback_mfderivAlong hcovN hcov hy (B y)).symm
    have hS : MDifferentiableAt I (I.prod 𝓘(ℝ, E'))
        (fun y ↦ (⟨y, S y⟩ : TotalSpace E' ((ι : M → N) *ᵖ (TangentSpace J)))) x := by
      refine (mdifferentiableAt_sub_section hDZ hdιW).congr_of_eventuallyEq ?_
      filter_upwards [hev] with y hy
      exact congrArg (TotalSpace.mk' E' y) (eq_sub_of_add_eq' hy)
    have hsum : (covN.pullback ι) (fun y ↦ mfderivAlong I J ι y (cov Z y (B y))) x (A x) +
        (covN.pullback ι) S x (A x) = (covN.pullback ι) (fun y ↦ (covN.pullback ι)
          (fun z ↦ mfderivAlong I J ι z (Z z)) y (B y)) x (A x) := by
      rw [← add_apply, ← (covN.pullback ι).isCovariantDerivativeOnUniv.add hdιW hS,
        (covN.pullback ι).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
          (mdifferentiableAt_add_section hdιW hS) hDZ univ_mem hev]
    have hwein := h.inner_pullback_normal hcovN.isPseudoMetricCompatible (ξ := S)
      (fun y w ↦ h.inner_shapeTensor_mfderivAlong covN y (B y) (Z y) w) hS (A x) t
    rw [h.inner_apply_eq_inner_pullback hcovN hcov hW, eq_sub_of_add_eq hsum,
      pseudoInner_sub_left, hwein]
    ring
  have hbracket := h.inner_apply_eq_inner_pullback hcovN hcov hZ1 (mlieBracket I X Y x) t
  have hR := (covN.pullback ι).curvatureTensor_apply hX hY hιZ
  have hM := cov.curvatureTensor_apply hX hY hZ
  have hbridge : pseudoInner ℝ ((covN.pullback ι).curvatureTensor x (X x) (Y x)
      (mfderivAlong I J ι x (Z x))) (mfderivAlong I J ι x t) =
      pseudoInner ℝ (covN.curvatureTensor (ι x) (mfderiv I J ι x u) (mfderiv I J ι x v)
        (mfderiv I J ι x w)) (mfderiv I J ι x t) := by
    rw [curvatureTensor_pullback covN ι hι]
    simp only [X, Y, Z, extend_apply_self]
    rfl
  rw [hR, curvature_apply] at hbridge
  rw [← extend_apply_self E u, ← extend_apply_self E v, ← extend_apply_self E w, hM,
    curvature_apply]
  simp only [pseudoInner_sub_left] at hbridge ⊢
  rw [key X Y hX hY, key Y X hY hX, hbracket]
  simp only [X, Y, Z, extend_apply_self] at hbridge ⊢
  rw [real_pseudoInner_comm _ (h.shapeTensor covN x v w)]
  linarith

end GaussEquation

end IsIsometricImmersion

/-! ### Isometric immersions into a pseudo-inner product space -/

section VectorSpace

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [PseudoInnerProductSpace ℝ W]

attribute [local instance] tangentPseudoInnerProductSpace

omit [∀ y : N, PseudoInnerProductSpace ℝ (TangentSpace J y)] in
/-- An isometric immersion into a pseudo-inner product space `W`, with its constant metric,
read in `W`: `⟪dι u, dι v⟫ = ⟪u, v⟫` for the `W`-valued derivative `mvfderiv`. -/
theorem IsIsometricImmersion.inner_mvfderiv {ι : C^1⟮I, M; 𝓘(ℝ, W), W⟯}
    (h : IsIsometricImmersion ι) (x : M) (u v : TangentSpace I x) :
    pseudoInner ℝ (mvfderiv I ι x u) (mvfderiv I ι x v) = pseudoInner ℝ u v :=
  (pseudoInnerSL_apply (𝕜 := ℝ) (E := W) _ _).symm.trans (h.inner_mfderiv x u v)

omit [∀ y : N, PseudoInnerProductSpace ℝ (TangentSpace J y)] in
/-- A smooth map into a pseudo-inner product space with `⟪dι u, dι v⟫ = ⟪u, v⟫` is an isometric
immersion. -/
theorem IsIsometricImmersion.of_inner_mvfderiv {ι : C^1⟮I, M; 𝓘(ℝ, W), W⟯}
    (hι : ContMDiff I 𝓘(ℝ, W) ∞ ι)
    (h : ∀ x (u v : TangentSpace I x), pseudoInner ℝ (mvfderiv I ι x u) (mvfderiv I ι x v) =
      pseudoInner ℝ u v) :
    IsIsometricImmersion ι :=
  ⟨hι, fun x u v ↦ (pseudoInnerSL_apply (𝕜 := ℝ) (E := W) _ _).trans (h x u v)⟩

omit [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [∀ y : N, PseudoInnerProductSpace ℝ (TangentSpace J y)] in
/-- A linear isometry of a pseudo-inner product space is an isometric immersion of its
constant metric (O'Neill, Lemma 3.7). -/
theorem isIsometricImmersion_continuousLinearMap {f : W →L[ℝ] W}
    (hf : (pseudoInnerSL (𝕜 := ℝ) (E := W)).toBilinForm.IsOrthogonal f) :
    IsIsometricImmersion (⟨f, f.contMDiff⟩ : C^1⟮𝓘(ℝ, W), W; 𝓘(ℝ, W), W⟯) :=
  .of_inner_mvfderiv f.contMDiff fun x u v ↦ by
    change pseudoInner ℝ (mvfderiv 𝓘(ℝ, W) f x u) (mvfderiv 𝓘(ℝ, W) f x v) =
      pseudoInnerSL (𝕜 := ℝ) (E := W) u v
    rw [mvfderiv_eq_fderiv, f.fderiv, ← pseudoInnerSL_apply]
    exact hf u v

end VectorSpace

end PseudoRiemannian
