/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Noether.Noether.Geometry.Mechanics.Momentum
public import Noether.Noether.Geometry.Manifold.DifferentialForm.ZeroForm
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.MFDeriv.VectorValued
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.FirstIntegrals
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivitaSmooth
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.PullbackTorsion

/-!
# The kinetic Lagrangian of a pseudo-Riemannian metric

The relativistic particle of energy `½ g(v, v)` is noether's autonomous Lagrangian mechanics on
`TM` at `L v = ⟪v, v⟫ / 2`. This file identifies the objects each library already owns; it
defines nothing. For a `C^∞` metric of any signature:

* `L` is `C^∞` (`contMDiff_inner_self_div_two`), its fibre derivative is the flat map, so the
  Legendre map `𝔽L` is `v ↦ ⟪v, ·⟫` (`fiberDeriv_inner_self_div_two`,
  `legendreMap_inner_self_div_two`), its fibre Hessian is the metric
  (`fiberHessianIn_inner_self_div_two`), and its energy `⟨𝔽L v, v⟩ - L v` is `L` itself
  (`energyFun_inner_self_div_two`; Arnold §15);
* `Ω_L = 𝔽L^* ω` is symplectic, the fibre Hessian being nondegenerate in every signature
  (`isSymplectic_lagrangianTwoForm_inner_self_div_two`);
* **the geodesic spray of the Levi-Civita connection is the Lagrangian field of `L`**,
  `i(S) Ω_L = d E_L`, and the only one (`IsLeviCivitaConnection.isLagrangianField_geodVF`,
  `isLagrangianField_inner_self_div_two_iff`; Lang VII, Theorem 7.1 defines the canonical spray
  this way and VIII, Theorem 4.2 identifies it with the spray of the metric derivative);
* hence the Euler–Lagrange equations of `L` are the geodesic equation: a curve with
  differentiable velocity is a geodesic exactly when its velocity lift is a Hamiltonian curve of
  `(Ω_L, E_L)` (`IsLeviCivitaConnection.isHamiltonianCurve_velocity_iff`);
* noether's momentum of a vector field `ξ` is `⟪ξ, v⟫` (`momentum_inner_self_div_two_apply`), a
  Killing field is a strict symmetry of `L`
  (`IsKilling.isInfinitesimalSymmetry_inner_self_div_two`), and Hamiltonian Noether conserves
  `⟪ξ, c⟫` and `⟪c, c⟫` along every Hamiltonian curve
  (`IsKilling.inner_eq_of_isHamiltonianCurve`, `inner_eq_of_isHamiltonianCurve`). Through the
  geodesic equation these are the first integrals of `PseudoRiemannian/FirstIntegrals.lean`
  (`IsKilling.inner_velocity_eq_of_forall_acceleration_eq_zero`,
  `IsLeviCivitaConnection.inner_velocity_eq_of_forall_acceleration_eq_zero`).

## Route

noether reads `T𝔽L` through its base and vertical blocks and never computes the cross block
`(T𝔽L (a, 0))_fib`. Here it is computed in the chart at `v` along the section `s_v` through `v`
constant in the tangent frame at `π v` (`Bundle.mfderiv_apply_inl`): the readout of `𝔽L ∘ s_v` is
`y ↦ ⟪s_v y, ∂_·⟫`, so metric compatibility differentiates it
(`IsMetricCompatible.mvfderiv_inner_symmL_trivializationAt`). The spray reads `(v, -∇_v s_v)`
(`CovariantDerivative.snd_geodVF`), and `i(S) Ω_L - d E_L` tested on `(a, b)` is
`⟪v, ∇_a s_v - ∇_v ∂_a⟫`, which vanishes because a torsion-free connection is symmetric on frame
fields at the centre (`CovariantDerivative.apply_symmL_trivializationAt_comm`). The Killing
computation is the same: `T L (ξ^T v) = ⟪∇_v ξ, v⟫` (`CovariantDerivative.snd_mfderiv_section_eq`).

## Hypotheses

* `C^∞` manifold and metric: FORCED by noether's carriers (`legendreMap`, `lagrangianTwoForm` and
  `energy` take `hL : C^∞ L`, `IsLagrangianField` a `C^∞` field); the metric is the fibre Hessian
  of `L`, so `L` is `C^∞` exactly when the metric is.
* `FiniteDimensional ℝ E`: ROUTE (the flat map as an isomorphism, the Levi-Civita connection).
* Levi-Civita (`IsMetricCompatible` and `torsion = 0`): FORCED, by hand. On `ℝ` with `∇_∂ ∂ = ∂`
  (torsion-free, not metric) `log (1 + t)` is a geodesic but not a line; on Euclidean `ℝ²` the
  metric connection `∇_u w = D_u w + ⟪u, w⟫ a - ⟪a, w⟫ u` (Cartan's vectorial torsion) has
  geodesics `x'' + |x'|² a - ⟪a, x'⟩ x' = 0`, not lines.
* Velocity differentiable: ROUTE (`mfderiv_velocity_eq_geodVF_iff`, pointwise); a `C²` curve has
  it.
* Killing field smooth (`Cₛ^∞`): FORCED by noether's carrier (`momentum` takes a smooth section);
  `IsKilling` already carries differentiability.
* Hamiltonian curve differentiable: FORCED (noether, `hasDerivAt_energyFun_of_isHamiltonianCurve`).

## References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, §15 (Legendre transformation),
  §20 (Noether's theorem).
* S. Lang, *Fundamentals of Differential Geometry*, VII §7 (the canonical spray, Theorem 7.1),
  VIII §4 (Theorem 4.2).
* B. O'Neill, *Semi-Riemannian Geometry*, Chapter 3 (geodesics), Chapter 9 (Killing fields).
-/

public section

open Bundle
open scoped Manifold ContDiff Topology

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]

section Fibre

/-- **The kinetic Lagrangian is as regular as the metric**: `v ↦ ⟪v, v⟫ / 2` pairs the identity
section of `TM` with itself (`ContMDiff.inner_bundle`). -/
theorem contMDiff_inner_self_div_two [IsManifold I 1 M] {n : ℕ∞ω}
    [IsContMDiffPseudoRiemannianBundle I n E (TangentSpace I : M → Type _)] :
    ContMDiff (I.prod 𝓘(ℝ, E)) 𝓘(ℝ) n (fun v : TangentBundle I M ↦ inner ℝ v.2 v.2 / 2) :=
  (ContMDiff.inner_bundle (F := E) (E := TangentSpace I) (IM := I.prod 𝓘(ℝ, E)) (n := n)
    (b := fun v : TangentBundle I M ↦ v.proj) (v := fun v ↦ v.2) (w := fun v ↦ v.2)
    contMDiff_id contMDiff_id).div_const 2

variable [FiniteDimensional ℝ E]

/-- On one fibre, `w ↦ ⟪w, w⟫ / 2` has derivative `♭ w₀ = ⟪w₀, ·⟫` at `w₀`: the quadratic form of
the symmetric bilinear `♭` (`ContinuousLinearMap.hasFDerivAt_apply_self`). -/
theorem hasFDerivAt_inner_self_div_two {x : M} (w₀ : TangentSpace I x) :
    HasFDerivAt (fun w : TangentSpace I x ↦ inner ℝ w w / 2)
      (PseudoInnerProductSpace.flatEquiv (TangentSpace I x) w₀ : TangentSpace I x →L[ℝ] ℝ) w₀ := by
  let B : E →L[ℝ] E →L[ℝ] ℝ := (PseudoInnerProductSpace.flatEquiv (TangentSpace I x) :
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
  have hB (u w : TangentSpace I x) : B u w = inner ℝ u w :=
    PseudoInnerProductSpace.flatEquiv_apply u w
  have hsymm (u w : E) : B u w = B w u :=
    (hB u w).trans ((PseudoInnerProductSpace.inner_comm (E := TangentSpace I x) u w).trans
      (hB w u).symm)
  have h' : HasFDerivAt (fun y : E ↦ ((2 : ℝ)⁻¹ • B) y y) (B w₀) w₀ := by
    refine (((2 : ℝ)⁻¹ • B).hasFDerivAt_apply_self w₀).congr_fderiv
      (ContinuousLinearMap.ext fun u ↦ ?_)
    change (2 : ℝ)⁻¹ * B w₀ u + (2 : ℝ)⁻¹ * B u w₀ = B w₀ u
    linarith [hsymm u w₀]
  refine h'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun (w : TangentSpace I x) ↦ ?_)
  change inner ℝ w w / 2 = (2 : ℝ)⁻¹ * B w w
  linarith [hB w w]

variable [IsManifold I 1 M]

/-- **The fibre derivative of the kinetic Lagrangian is the flat map**: `𝔽L v = ⟪v, ·⟫`. -/
theorem fiberDeriv_inner_self_div_two (v : TangentBundle I M) :
    Bundle.fiberDeriv (fun v : TangentBundle I M ↦ inner ℝ v.2 v.2 / 2) v =
      PseudoInnerProductSpace.flatEquiv (TangentSpace I v.proj) v.2 := by
  rw [Bundle.fiberDeriv_tangentBundle]
  exact (hasFDerivAt_inner_self_div_two (I := I) v.2).fderiv

/-- **The fibre Hessian of the kinetic Lagrangian is the metric**, at every `v`. -/
theorem fiberHessianIn_inner_self_div_two (v : TangentBundle I M) :
    Bundle.fiberHessianIn (trivializationAt E (TangentSpace I) v.proj)
        (fun v : TangentBundle I M ↦ inner ℝ v.2 v.2 / 2) v =
      (PseudoInnerProductSpace.flatEquiv (TangentSpace I v.proj) :
        TangentSpace I v.proj →L[ℝ] TangentSpace I v.proj →L[ℝ] ℝ) := by
  rw [Bundle.fiberHessianIn_tangentBundle]
  have h : (fun w : TangentSpace I v.proj ↦ fderiv ℝ (fun u : TangentSpace I v.proj ↦
      inner ℝ u u / 2) w) = fun w ↦ (PseudoInnerProductSpace.flatEquiv (TangentSpace I v.proj) :
        TangentSpace I v.proj →L[ℝ] TangentSpace I v.proj →L[ℝ] ℝ) w :=
    funext fun w ↦ (hasFDerivAt_inner_self_div_two (I := I) w).fderiv
  exact h ▸ (PseudoInnerProductSpace.flatEquiv (TangentSpace I v.proj) :
    TangentSpace I v.proj →L[ℝ] TangentSpace I v.proj →L[ℝ] ℝ).fderiv

end Fibre

section Legendre

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [IsContMDiffPseudoRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- **The Legendre map of the kinetic Lagrangian is the flat map** `v ↦ ⟪v, ·⟫`, into noether's
cotangent bundle. -/
theorem legendreMap_inner_self_div_two (v : TangentBundle I M) :
    legendreMap I M (fun v : TangentBundle I M ↦ inner ℝ v.2 v.2 / 2)
      contMDiff_inner_self_div_two v =
      ⟨v.proj, PseudoInnerProductSpace.flatEquiv (TangentSpace I v.proj) v.2⟩ := by
  rw [legendreMap_apply, Bundle.fiberDerivMap, fiberDeriv_inner_self_div_two]

omit [IsContMDiffPseudoRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
/-- **The energy of the kinetic Lagrangian is the Lagrangian** (Arnold §15:
`E = ⟨p, q̇⟩ - L = ⟪v, v⟫ - ⟪v, v⟫ / 2`). -/
theorem energyFun_inner_self_div_two :
    energyFun I M (fun v : TangentBundle I M ↦ inner ℝ v.2 v.2 / 2) =
      fun v ↦ inner ℝ v.2 v.2 / 2 := by
  funext v
  rw [energyFun, fiberDeriv_inner_self_div_two, PseudoInnerProductSpace.flatEquiv_apply]
  ring

/-- **`Ω_L` is symplectic in every signature**: it is closed (`extDerivₗ_lagrangianTwoForm`) and
its fibre Hessian is the metric, injective by nondegeneracy; positivity is never used. -/
theorem isSymplectic_lagrangianTwoForm_inner_self_div_two :
    DifferentialForm.IsSymplectic (I.prod 𝓘(ℝ, E)) (lagrangianTwoForm I M
      (fun v : TangentBundle I M ↦ inner ℝ v.2 v.2 / 2) contMDiff_inner_self_div_two) :=
  (isSymplectic_lagrangianTwoForm_iff I M (by simp [minSmoothness_of_isRCLikeNormedField])).2
    fun v ↦ by
      rw [fiberHessianIn_inner_self_div_two]
      exact (PseudoInnerProductSpace.flatEquiv (TangentSpace I v.proj)).injective

/-- **The fibre block of `T𝔽L`** in the chart at `v`: along `(a, b)` and tested on `d`, the
derivative along `a` of the pairing of the frame sections `s_v`, `∂_d`, plus `⟪b, d⟫`; the
vertical block is noether's Hessian, the cross block is read along `s_v`
(`Bundle.mfderiv_apply_inl`). -/
theorem snd_mfderiv_fiberDerivMap_inner_self_div_two_apply (v : TangentBundle I M) (w : E × E)
    (d : E) :
    (mfderiv (I.prod 𝓘(ℝ, E)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (Bundle.fiberDerivMap (fun v : TangentBundle I M ↦ inner ℝ v.2 v.2 / 2)) v w).2 d =
      mvfderiv I (fun y ↦ inner ℝ ((trivializationAt E (TangentSpace I) v.proj).symmL ℝ y v.2)
        ((trivializationAt E (TangentSpace I) v.proj).symmL ℝ y d)) v.proj w.1 +
      inner ℝ (show TangentSpace I v.proj from w.2) d := by
  have hL : ContMDiff (I.prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (fun v : TangentBundle I M ↦ inner ℝ v.2 v.2 / 2) := contMDiff_inner_self_div_two
  have hT : ∀ p : TangentBundle I M, MDifferentiableAt (I.prod 𝓘(ℝ, E))
      (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (Bundle.fiberDerivMap
        (fun v : TangentBundle I M ↦ inner ℝ v.2 v.2 / 2)) p :=
    Bundle.mdifferentiableAt_fiberDerivMap (n := ∞) (hL.of_le (by simp)) (by simp)
  have hw : w = ((w.1, 0) : E × E) + ((0, w.2) : E × E) := by simp
  have hsum := congrArg (fun z : E × (E →L[ℝ] ℝ) ↦ z.2 d)
    ((congrArg (mfderiv (I.prod 𝓘(ℝ, E)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (Bundle.fiberDerivMap (fun v : TangentBundle I M ↦ inner ℝ v.2 v.2 / 2)) v) hw).trans
      ((mfderiv (I.prod 𝓘(ℝ, E)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
        (Bundle.fiberDerivMap (fun v : TangentBundle I M ↦ inner ℝ v.2 v.2 / 2)) v).map_add
        ((w.1, 0) : E × E) ((0, w.2) : E × E)))
  have h2 : (mfderiv (I.prod 𝓘(ℝ, E)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (Bundle.fiberDerivMap (fun v : TangentBundle I M ↦ inner ℝ v.2 v.2 / 2)) v
        ((0, w.2) : E × E)).2 d = inner ℝ (show TangentSpace I v.proj from w.2) d := by
    rw [Bundle.mfderiv_fiberDerivMap_inr_apply _ (hT v), fiberHessianIn_inner_self_div_two]
    exact PseudoInnerProductSpace.flatEquiv_apply (E := TangentSpace I v.proj) _ _
  have h1 : (mfderiv (I.prod 𝓘(ℝ, E)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (Bundle.fiberDerivMap (fun v : TangentBundle I M ↦ inner ℝ v.2 v.2 / 2)) v
        ((w.1, 0) : E × E)).2 d =
      mvfderiv I (fun y ↦ inner ℝ ((trivializationAt E (TangentSpace I) v.proj).symmL ℝ y v.2)
        ((trivializationAt E (TangentSpace I) v.proj).symmL ℝ y d)) v.proj w.1 := by
    rw [Bundle.mfderiv_apply_inl (hT v) w.1, TangentBundle.trivializationAt_self_snd]
    have hS := Bundle.hasMFDerivAt_mk_symmL_trivializationAt (I := I) v
    rw [TangentBundle.trivializationAt_self_snd] at hS
    have hFS : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (fun y ↦ Bundle.fiberDerivMap
        (fun v : TangentBundle I M ↦ inner ℝ v.2 v.2 / 2)
          ⟨y, (trivializationAt E (TangentSpace I) v.proj).symmL ℝ y v.2⟩) v.proj :=
      (hT _).comp v.proj hS.mdifferentiableAt
    refine (congrArg (fun z : E × (E →L[ℝ] ℝ) ↦ z.2 d)
      (Bundle.mfderiv_totalSpace hFS w.1)).trans ?_
    let G : M → E →L[ℝ] ℝ := fun y ↦ (trivializationAt (E →L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace I x →L[ℝ] Trivial M ℝ x) v.proj (Bundle.fiberDerivMap
        (fun v : TangentBundle I M ↦ inner ℝ v.2 v.2 / 2)
          ⟨y, (trivializationAt E (TangentSpace I) v.proj).symmL ℝ y v.2⟩)).2
    have hG : MDifferentiableAt I 𝓘(ℝ, E →L[ℝ] ℝ) G v.proj := by
      have := (Bundle.hasMFDerivAt_trivializationAt_snd (IB := I) (F := E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] Trivial M ℝ x)
        (Bundle.fiberDerivMap (fun v : TangentBundle I M ↦ inner ℝ v.2 v.2 / 2)
          ⟨v.proj, (trivializationAt E (TangentSpace I) v.proj).symmL ℝ v.proj v.2⟩)
        ).mdifferentiableAt.comp v.proj hFS
      exact this
    have hGd : (fun y ↦ G y d) = fun y ↦ inner ℝ
        ((trivializationAt E (TangentSpace I) v.proj).symmL ℝ y v.2)
        ((trivializationAt E (TangentSpace I) v.proj).symmL ℝ y d) := by
      funext y
      have h := Bundle.hom_trivializationAt_trivial_snd (𝕜 := ℝ) (F := E) (E := TangentSpace I)
        v.proj y (Bundle.fiberDeriv (fun v : TangentBundle I M ↦ inner ℝ v.2 v.2 / 2)
          ⟨y, (trivializationAt E (TangentSpace I) v.proj).symmL ℝ y v.2⟩)
      refine (congrArg (fun φ : E →L[ℝ] ℝ ↦ φ d) h).trans ?_
      rw [ContinuousLinearMap.comp_apply, fiberDeriv_inner_self_div_two]
      exact PseudoInnerProductSpace.flatEquiv_apply (E := TangentSpace I y) _ _
    rw [← hGd, mvfderiv_clm_apply_const hG d w.1]
    rfl
  exact hsum.trans (congrArg₂ (· + ·) h1 h2)

/-- **`d E_L` of the kinetic Lagrangian** in the chart at `v`: along `(a, b)`, the derivative along
`a` of half the squared frame section `s_v`, plus `⟪b, v⟫`. -/
theorem mvfderiv_energyFun_inner_self_div_two_apply (v : TangentBundle I M) (w : E × E) :
    mvfderiv (I.prod 𝓘(ℝ, E))
      (energyFun I M (fun v : TangentBundle I M ↦ inner ℝ v.2 v.2 / 2)) v w =
      mvfderiv I (fun y ↦ inner ℝ ((trivializationAt E (TangentSpace I) v.proj).symmL ℝ y v.2)
        ((trivializationAt E (TangentSpace I) v.proj).symmL ℝ y v.2) / 2) v.proj w.1 +
      inner ℝ (show TangentSpace I v.proj from w.2) v.2 := by
  have hL : ContMDiff (I.prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (fun v : TangentBundle I M ↦ inner ℝ v.2 v.2 / 2) := contMDiff_inner_self_div_two
  have hE : MDifferentiableAt (I.prod 𝓘(ℝ, E)) 𝓘(ℝ)
      (energyFun I M (fun v : TangentBundle I M ↦ inner ℝ v.2 v.2 / 2)) v :=
    (contMDiff_energyFun I M (n := ∞) (hL.of_le (by simp)) v).mdifferentiableAt (by simp)
  have hw : w = ((w.1, 0) : E × E) + ((0, w.2) : E × E) := by simp
  have hsum := (congrArg (mfderiv (I.prod 𝓘(ℝ, E)) 𝓘(ℝ)
      (energyFun I M (fun v : TangentBundle I M ↦ inner ℝ v.2 v.2 / 2)) v) hw).trans
    ((mfderiv (I.prod 𝓘(ℝ, E)) 𝓘(ℝ)
      (energyFun I M (fun v : TangentBundle I M ↦ inner ℝ v.2 v.2 / 2)) v).map_add
        ((w.1, 0) : E × E) ((0, w.2) : E × E))
  have h2 : mfderiv (I.prod 𝓘(ℝ, E)) 𝓘(ℝ)
      (energyFun I M (fun v : TangentBundle I M ↦ inner ℝ v.2 v.2 / 2)) v ((0, w.2) : E × E) =
      inner ℝ (show TangentSpace I v.proj from w.2) v.2 := by
    rw [mfderiv_energyFun_inr I M _ hL v w.2, fiberHessianIn_inner_self_div_two]
    exact PseudoInnerProductSpace.flatEquiv_apply (E := TangentSpace I v.proj) _ _
  have h1 : mfderiv (I.prod 𝓘(ℝ, E)) 𝓘(ℝ)
      (energyFun I M (fun v : TangentBundle I M ↦ inner ℝ v.2 v.2 / 2)) v ((w.1, 0) : E × E) =
      mvfderiv I (fun y ↦ inner ℝ ((trivializationAt E (TangentSpace I) v.proj).symmL ℝ y v.2)
        ((trivializationAt E (TangentSpace I) v.proj).symmL ℝ y v.2) / 2) v.proj w.1 := by
    rw [Bundle.mfderiv_apply_inl hE w.1, TangentBundle.trivializationAt_self_snd,
      energyFun_inner_self_div_two]
    rfl
  exact hsum.trans (congrArg₂ (· + ·) h1 h2)

variable {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

/-- **Metric compatibility on frame fields at the centre**: with `∂_a` the field constant `a` in
the tangent frame at `x`, `d⟪∂_b, ∂_d⟫(a) = ⟪∇_a ∂_b, d⟫ + ⟪b, ∇_a ∂_d⟫` at `x`. -/
theorem _root_.CovariantDerivative.IsMetricCompatible.mvfderiv_inner_symmL_trivializationAt
    (hcov : cov.IsMetricCompatible) (x : M) (b d a : E) :
    mvfderiv I (fun y ↦ inner ℝ ((trivializationAt E (TangentSpace I) x).symmL ℝ y b)
      ((trivializationAt E (TangentSpace I) x).symmL ℝ y d)) x a =
      inner ℝ (cov (fun y ↦ (trivializationAt E (TangentSpace I) x).symmL ℝ y b) x a)
        (show TangentSpace I x from d) +
      inner ℝ (show TangentSpace I x from b)
        (cov (fun y ↦ (trivializationAt E (TangentSpace I) x).symmL ℝ y d) x a) := by
  have hx : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I) x
  have hσ (b : E) : MDiffAt (T% (fun y ↦ (trivializationAt E (TangentSpace I) x).symmL ℝ y b)) x :=
    (((trivializationAt E (TangentSpace I) x).contMDiffOn_symmL_const (n := 1) b).contMDiffAt
      ((trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds hx)).mdifferentiableAt
        one_ne_zero
  have h := hcov.mvfderiv_inner_eq (fun _ : M ↦ a) (hσ b) (hσ d)
  simp only [TangentBundle.symmL_trivializationAt_self] at h
  exact h

/-- **`d E_L` for a metric connection**: in the chart at `v`,
`d E_L (a, b) = ⟪∇_a s_v, v⟫ + ⟪b, v⟫`, with `s_v` the section through `v` constant in the tangent
frame at `π v`. -/
theorem mvfderiv_energyFun_inner_self_div_two_apply_eq (hcov : cov.IsMetricCompatible)
    (v : TangentBundle I M) (w : E × E) :
    mvfderiv (I.prod 𝓘(ℝ, E))
      (energyFun I M (fun v : TangentBundle I M ↦ inner ℝ v.2 v.2 / 2)) v w =
      inner ℝ (cov (fun y ↦ (trivializationAt E (TangentSpace I) v.proj).symmL ℝ y v.2) v.proj
        w.1) v.2 + inner ℝ (show TangentSpace I v.proj from w.2) v.2 := by
  have hx : v.proj ∈ (trivializationAt E (TangentSpace I) v.proj).baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I) v.proj
  have hσ : MDiffAt (T% (fun y ↦ (trivializationAt E (TangentSpace I) v.proj).symmL ℝ y v.2))
      v.proj :=
    (((trivializationAt E (TangentSpace I) v.proj).contMDiffOn_symmL_const (n := 1)
      v.2).contMDiffAt ((trivializationAt E (TangentSpace I) v.proj).open_baseSet.mem_nhds
        hx)).mdifferentiableAt one_ne_zero
  have hC := mvfderiv_comp_apply_eq_deriv_mul (g := fun r : ℝ ↦ r / 2)
    (differentiableAt_id.div_const 2) (hσ.inner_bundle hσ) w.1
  simp only [deriv_div_const, deriv_id''] at hC
  have hA := hcov.mvfderiv_inner_symmL_trivializationAt v.proj v.2 v.2 w.1
  have hsym : inner ℝ v.2 (cov (fun y ↦ (trivializationAt E (TangentSpace I) v.proj).symmL ℝ y v.2)
      v.proj w.1) = inner ℝ (cov (fun y ↦ (trivializationAt E (TangentSpace I) v.proj).symmL ℝ y
        v.2) v.proj w.1) v.2 :=
    PseudoInnerProductSpace.inner_comm _ _
  dsimp only at hA hC
  rw [mvfderiv_energyFun_inner_self_div_two_apply, hC, hA]
  dsimp only
  linarith

/-- **The fibre block of `T𝔽L` for a metric connection**, in the chart at `v`:
`(T𝔽L (a, b))_fib d = ⟪∇_a s_v, d⟫ + ⟪v, ∇_a ∂_d⟫ + ⟪b, d⟫`. -/
theorem snd_mfderiv_fiberDerivMap_inner_self_div_two_apply_eq (hcov : cov.IsMetricCompatible)
    (v : TangentBundle I M) (w : E × E) (d : E) :
    (mfderiv (I.prod 𝓘(ℝ, E)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (Bundle.fiberDerivMap (fun v : TangentBundle I M ↦ inner ℝ v.2 v.2 / 2)) v w).2 d =
      inner ℝ (cov (fun y ↦ (trivializationAt E (TangentSpace I) v.proj).symmL ℝ y v.2) v.proj
        w.1) (show TangentSpace I v.proj from d) +
      inner ℝ v.2 (cov (fun y ↦ (trivializationAt E (TangentSpace I) v.proj).symmL ℝ y d) v.proj
        w.1) + inner ℝ (show TangentSpace I v.proj from w.2) d := by
  rw [snd_mfderiv_fiberDerivMap_inner_self_div_two_apply,
    hcov.mvfderiv_inner_symmL_trivializationAt v.proj v.2 d w.1]

/-- **`i(S) Ω_L = d E_L` pointwise** for the spray `S` of a torsion-free metric connection: in the
chart at `v` the two sides differ by `⟪v, ∇_a s_v - ∇_v ∂_a⟫`, which torsion-freeness kills
(`CovariantDerivative.apply_symmL_trivializationAt_comm`). -/
theorem lagrangianTwoForm_inner_self_div_two_geodVF (hcov : cov.IsMetricCompatible)
    (hT : cov.torsion = 0) (v : TangentBundle I M) (w : E × E) :
    lagrangianTwoForm I M (fun v : TangentBundle I M ↦ inner ℝ v.2 v.2 / 2)
        contMDiff_inner_self_div_two v ![cov.geodVF v, w] =
      mfderiv (I.prod 𝓘(ℝ, E)) 𝓘(ℝ)
        (energyFun I M (fun v : TangentBundle I M ↦ inner ℝ v.2 v.2 / 2)) v w := by
  have hL : ContMDiff (I.prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (fun v : TangentBundle I M ↦ inner ℝ v.2 v.2 / 2) := contMDiff_inner_self_div_two
  have hT' : MDifferentiableAt (I.prod 𝓘(ℝ, E)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (Bundle.fiberDerivMap (fun v : TangentBundle I M ↦ inner ℝ v.2 v.2 / 2)) v :=
    Bundle.mdifferentiableAt_fiberDerivMap (n := ∞) (hL.of_le (by simp)) (by simp) v
  refine (lagrangianTwoForm_apply I M _ _ v (cov.geodVF v) w).trans ?_
  rw [Bundle.fst_mfderiv_fiberDerivMap_apply _ hT' (cov.geodVF v),
    Bundle.fst_mfderiv_fiberDerivMap_apply _ hT' w,
    snd_mfderiv_fiberDerivMap_inner_self_div_two_apply_eq hcov]
  erw [snd_mfderiv_fiberDerivMap_inner_self_div_two_apply_eq hcov v (cov.geodVF v) w.1,
    mvfderiv_energyFun_inner_self_div_two_apply_eq hcov]
  rw [cov.snd_geodVF]
  dsimp only
  have hfst : (cov.geodVF v).1 = v.2 := rfl
  simp only [hfst]
  rw [cov.apply_symmL_trivializationAt_comm hT v.proj w.1 v.2]
  have hneg : inner ℝ (-cov (fun y ↦ (trivializationAt E (TangentSpace I) v.proj).symmL ℝ y v.2)
      v.proj v.2) (show TangentSpace I v.proj from w.1) = -inner ℝ (cov (fun y ↦
        (trivializationAt E (TangentSpace I) v.proj).symmL ℝ y v.2) v.proj v.2)
          (show TangentSpace I v.proj from w.1) :=
    PseudoInnerProductSpace.inner_neg_left _ _
  dsimp only at hneg
  linarith

end Legendre

section Noether

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [IsContMDiffPseudoRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- **noether's momentum of a vector field is its metric pairing with the velocity**:
`J_ξ v = ⟨𝔽L v, ξ⟩ = ⟪ξ, v⟫`, DSO's Killing momentum. -/
theorem momentum_inner_self_div_two_apply (ξ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (v : TangentBundle I M) :
    momentum I M (fun v : TangentBundle I M ↦ inner ℝ v.2 v.2 / 2) contMDiff_inner_self_div_two ξ
      v ![] = inner ℝ (ξ v.proj) v.2 := by
  rw [momentum_apply, fiberDeriv_inner_self_div_two, PseudoInnerProductSpace.flatEquiv_apply,
    PseudoInnerProductSpace.inner_comm]

/-- **Killing fields are strict symmetries of the kinetic Lagrangian**: the complete lift kills
`L`. In the chart at `v`, `T L (ξ^T v) = ⟪∇_v ξ, v⟫` for any torsion-free metric connection (the
Levi-Civita connection, which exists), and the Killing equation makes `∇ξ` skew. -/
theorem IsKilling.isInfinitesimalSymmetry_inner_self_div_two {ξ : Π x : M, TangentSpace I x}
    (hξ : IsKilling I ξ) :
    IsInfinitesimalSymmetry I M (fun v : TangentBundle I M ↦ inner ℝ v.2 v.2 / 2) ξ 0 := by
  have hcov := CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection I (M := M)
  rw [isInfinitesimalSymmetry_zero_iff]
  intro v
  rw [← energyFun_inner_self_div_two]
  refine (mvfderiv_energyFun_inner_self_div_two_apply_eq hcov.isMetricCompatible v
    (tangentLiftFun I M ξ v)).trans ?_
  change inner ℝ (CovariantDerivative.leviCivitaConnection I M (fun y ↦
      (trivializationAt E (TangentSpace I) v.proj).symmL ℝ y v.2) v.proj (ξ v.proj)) v.2 +
    @inner ℝ (TangentSpace I v.proj) _ (mfderiv I (I.prod 𝓘(ℝ, E))
      (fun q ↦ (⟨q, ξ q⟩ : TangentBundle I M)) v.proj v.2).2 v.2 = 0
  have hsec := (CovariantDerivative.leviCivitaConnection I M).snd_mfderiv_section_eq
    (hξ.mdifferentiable v.proj) v.2
  have hself : (trivializationAt E (TangentSpace I) v.proj ⟨v.proj, ξ v.proj⟩).2 = ξ v.proj :=
    TangentBundle.trivializationAt_self_snd (⟨v.proj, ξ v.proj⟩ : TangentBundle I M)
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_self, hself] at hsec
  have hsec' : (mfderiv I (I.prod 𝓘(ℝ, E)) (fun q ↦ (⟨q, ξ q⟩ : TangentBundle I M)) v.proj
      v.2).2 = CovariantDerivative.leviCivitaConnection I M ξ v.proj v.2 -
        CovariantDerivative.leviCivitaConnection I M (fun y ↦
          (trivializationAt E (TangentSpace I) v.proj).symmL ℝ y (ξ v.proj)) v.proj v.2 :=
    hsec
  rw [hsec', (CovariantDerivative.leviCivitaConnection I M).apply_symmL_trivializationAt_comm
    hcov.torsion v.proj v.2 (ξ v.proj), PseudoInnerProductSpace.inner_sub_left]
  have hskew := ((isKilling_iff_cov hcov.isMetricCompatible hcov.torsion).mp hξ).2 v.proj v.2 v.2
  rw [PseudoInnerProductSpace.inner_comm (v.2 : TangentSpace I v.proj)] at hskew
  linarith

/-- **Energy conservation, by noether's mechanics**: along every differentiable Hamiltonian curve
`c` of the kinetic Lagrangian, `⟪c, c⟫` is constant (`hasDerivAt_energyFun_of_isHamiltonianCurve`,
with `E_L = L`). -/
theorem inner_eq_of_isHamiltonianCurve {c : ℝ → TangentBundle I M}
    (hc : DifferentialForm.IsHamiltonianCurve (I.prod 𝓘(ℝ, E)) ENat.coe_top_add_one.le
      (lagrangianTwoForm I M (fun v : TangentBundle I M ↦ inner ℝ v.2 v.2 / 2)
        contMDiff_inner_self_div_two)
      (energy I M (fun v : TangentBundle I M ↦ inner ℝ v.2 v.2 / 2)
        contMDiff_inner_self_div_two) c)
    (hcd : ∀ t, MDifferentiableAt 𝓘(ℝ) (I.prod 𝓘(ℝ, E)) c t) (a b : ℝ) :
    inner ℝ (c a).2 (c a).2 = inner ℝ (c b).2 (c b).2 := by
  have hd (t : ℝ) := hasDerivAt_energyFun_of_isHamiltonianCurve I M _ _ hc (hcd t)
  have h := is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt) (fun t ↦ (hd t).deriv) a b
  rw [energyFun_inner_self_div_two] at h
  linarith

/-- **Killing momentum is conserved, by Noether's theorem**: along every differentiable
Hamiltonian curve `c` of the kinetic Lagrangian, `⟪ξ, c⟫` is constant for a smooth Killing field:
noether's Hamiltonian Noether (`extDerivₗ_momentum_apply_eq_zero_of_isHamiltonianCurve`) at the
symmetry `IsKilling.isInfinitesimalSymmetry_inner_self_div_two`. -/
theorem IsKilling.inner_eq_of_isHamiltonianCurve {ξ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hξ : IsKilling I ξ) {c : ℝ → TangentBundle I M}
    (hc : DifferentialForm.IsHamiltonianCurve (I.prod 𝓘(ℝ, E)) ENat.coe_top_add_one.le
      (lagrangianTwoForm I M (fun v : TangentBundle I M ↦ inner ℝ v.2 v.2 / 2)
        contMDiff_inner_self_div_two)
      (energy I M (fun v : TangentBundle I M ↦ inner ℝ v.2 v.2 / 2)
        contMDiff_inner_self_div_two) c)
    (hcd : ∀ t, MDifferentiableAt 𝓘(ℝ) (I.prod 𝓘(ℝ, E)) c t) (a b : ℝ) :
    inner ℝ (ξ (c a).proj) (c a).2 = inner ℝ (ξ (c b).proj) (c b).2 := by
  have hL : ContMDiff (I.prod 𝓘(ℝ, E)) 𝓘(ℝ) (minSmoothness ℝ ∞)
      (fun v : TangentBundle I M ↦ inner ℝ v.2 v.2 / 2) :=
    (contMDiff_inner_self_div_two (n := ∞)).of_le minSmoothness_of_isRCLikeNormedField.le
  have h := DifferentialForm.apply_eq_apply_of_extDerivₗ_apply_eq_zero _
    (momentum I M _ (hL.of_le le_minSmoothness) ξ) hcd
    (extDerivₗ_momentum_apply_eq_zero_of_isHamiltonianCurve I M hL ξ
      (hξ.isInfinitesimalSymmetry_inner_self_div_two) hc) a b
  rwa [momentum_inner_self_div_two_apply, momentum_inner_self_div_two_apply] at h

end Noether

end PseudoRiemannian

namespace CovariantDerivative.IsLeviCivitaConnection

open PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

/-- **The geodesic spray is the Lagrangian field of the kinetic Lagrangian**: `i(S) Ω_L = d E_L`
for the spray `S` of a Levi-Civita connection, in every signature. -/
theorem isLagrangianField_geodVF
    (hcov : cov.IsLeviCivitaConnection) :
    IsLagrangianField I M (fun v : TangentBundle I M ↦ inner ℝ v.2 v.2 / 2)
      contMDiff_inner_self_div_two ⟨cov.geodVF, hcov.contMDiff_geodVF⟩ := by
  refine ContMDiffSection.ext fun v ↦ ContinuousAlternatingMap.ext fun u ↦ ?_
  have hu : u = ![u 0] := funext fun i ↦ by fin_cases i; rfl
  rw [hu]
  exact (lagrangianTwoForm_inner_self_div_two_geodVF hcov.isMetricCompatible hcov.torsion v
    (u 0)).trans (extDerivₗ_energy_apply I M _ _ v (u 0)).symm

/-- **The Lagrangian field of the kinetic Lagrangian is the geodesic spray, and only it**: `Ω_L`
is nondegenerate, so `i(X) Ω_L = d E_L` has one solution
(`DifferentialForm.IsHamiltonian.unique`). -/
theorem isLagrangianField_inner_self_div_two_iff
    (hcov : cov.IsLeviCivitaConnection) (X : Cₛ^∞⟮I.prod 𝓘(ℝ, E); E × E,
      (TangentSpace (I.prod 𝓘(ℝ, E)) : TangentBundle I M → Type _)⟯) :
    IsLagrangianField I M (fun v : TangentBundle I M ↦ inner ℝ v.2 v.2 / 2)
      contMDiff_inner_self_div_two X ↔ ∀ v, X v = cov.geodVF v := by
  constructor
  · intro hX v
    exact congrArg (fun Y : Cₛ^∞⟮I.prod 𝓘(ℝ, E); E × E,
      (TangentSpace (I.prod 𝓘(ℝ, E)) : TangentBundle I M → Type _)⟯ ↦ Y v)
      (DifferentialForm.IsHamiltonian.unique _ isSymplectic_lagrangianTwoForm_inner_self_div_two.2
        hX hcov.isLagrangianField_geodVF)
  · intro hX
    have : X = ⟨cov.geodVF, hcov.contMDiff_geodVF⟩ := ContMDiffSection.ext hX
    exact this ▸ hcov.isLagrangianField_geodVF

/-- **The Euler–Lagrange equations of `⟪v, v⟫ / 2` are the geodesic equation**: a curve with
differentiable velocity is a geodesic of the Levi-Civita connection exactly when its velocity lift
is a Hamiltonian curve of `(Ω_L, E_L)`; a `C²` curve has differentiable velocity. -/
theorem isHamiltonianCurve_velocity_iff
    (hcov : cov.IsLeviCivitaConnection) (γ : C^1⟮𝓘(ℝ), ℝ; I, M⟯)
    (hγ : ∀ t, MDifferentiableAt 𝓘(ℝ) I.tangent (velocity I γ) t) :
    DifferentialForm.IsHamiltonianCurve (I.prod 𝓘(ℝ, E)) ENat.coe_top_add_one.le
        (lagrangianTwoForm I M (fun v : TangentBundle I M ↦ inner ℝ v.2 v.2 / 2)
          contMDiff_inner_self_div_two)
        (energy I M (fun v : TangentBundle I M ↦ inner ℝ v.2 v.2 / 2)
          contMDiff_inner_self_div_two) (velocity I γ) ↔
      ∀ t, cov.acceleration γ t = 0 := by
  constructor
  · intro hc t
    exact (cov.mfderiv_velocity_eq_geodVF_iff γ (hγ t)).1
      (hcov.isLagrangianField_geodVF.mfderiv_eq_of_isHamiltonianCurve _
        isSymplectic_lagrangianTwoForm_inner_self_div_two.2 hc t)
  · intro ha
    exact hcov.isLagrangianField_geodVF.isHamiltonianCurve _ fun t ↦
      (cov.mfderiv_velocity_eq_geodVF_iff γ (hγ t)).2 (ha t)

/-- **The energy first integral of geodesics, by noether's route**: along a geodesic of a
Levi-Civita connection with differentiable velocity, `⟪γ̇, γ̇⟫` is constant; the curvature-side
proof is `inner_velocity_eq_of_acceleration_eq_zero`. -/
theorem inner_velocity_eq_of_forall_acceleration_eq_zero
    (hcov : cov.IsLeviCivitaConnection) (γ : C^1⟮𝓘(ℝ), ℝ; I, M⟯)
    (hγ : ∀ t, MDifferentiableAt 𝓘(ℝ) I.tangent (velocity I γ) t)
    (ha : ∀ t, cov.acceleration γ t = 0) (a b : ℝ) :
    inner ℝ (velocity I γ a).2 (velocity I γ a).2 = inner ℝ (velocity I γ b).2 (velocity I γ b).2 :=
  inner_eq_of_isHamiltonianCurve ((hcov.isHamiltonianCurve_velocity_iff γ hγ).2 ha) hγ a b

/-- **The Killing first integral of geodesics, by Noether's theorem**: along a geodesic of a
Levi-Civita connection with differentiable velocity, `⟪ξ, γ̇⟫` is constant for a smooth Killing
field; the curvature-side proof is `IsKilling.inner_velocity_eq_of_acceleration_eq_zero`. -/
theorem _root_.PseudoRiemannian.IsKilling.inner_velocity_eq_of_forall_acceleration_eq_zero
    {ξ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} (hξ : IsKilling I ξ)
    (hcov : cov.IsLeviCivitaConnection) (γ : C^1⟮𝓘(ℝ), ℝ; I, M⟯)
    (hγ : ∀ t, MDifferentiableAt 𝓘(ℝ) I.tangent (velocity I γ) t)
    (ha : ∀ t, cov.acceleration γ t = 0) (a b : ℝ) :
    inner ℝ (ξ (γ a)) (velocity I γ a).2 = inner ℝ (ξ (γ b)) (velocity I γ b).2 :=
  hξ.inner_eq_of_isHamiltonianCurve ((hcov.isHamiltonianCurve_velocity_iff γ hγ).2 ha) hγ a b

end CovariantDerivative.IsLeviCivitaConnection
