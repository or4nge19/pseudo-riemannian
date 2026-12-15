/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Analysis.Calculus.Polarization
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.MFDeriv.VectorValued
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import
  PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.PullbackWithin

/-!
# Covariant derivatives of multilinear forms

## Main definitions

* `CovariantDerivative.tensor` differentiates an arbitrary covariant tensor field on
  a finite-rank vector bundle. The result is linear in the direction and multilinear
  in the original arguments. No fibre norm is chosen.
* `Bundle.Trivialization.tensorCoordinates` expresses a field in a local frame.

## Main statements

* `tensor_one_eq_homBundle` and `tensor_two_eq_homBundle` identify the first two
  positive ranks with the dual and iterated Hom connections.
* `CovariantDerivative.mvfderivWithin_tensor_apply` is the Leibniz rule along any
  differentiable map within a set of unique differentiability. In particular it works
  at the ends of a curve. This also characterizes the derivative independently of
  the frame, by testing on sections with prescribed values.
-/

public noncomputable section

open Bundle Filter Function
open scoped Manifold ContDiff Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ}

namespace MultilinearMap

variable {W : Type*} [AddCommGroup W] [Module 𝕜 W]

/-- Insert an endomorphism in each argument, one at a time, and add. -/
@[expose] def sumInserts (T : (Fin n → W) →ₘₗ[𝕜] 𝕜) :
    Module.End 𝕜 W →ₗ[𝕜] (Fin n → W) →ₘₗ[𝕜] 𝕜 where
  toFun A := ∑ i : Fin n, T.compLinearMap (update (fun _ ↦ LinearMap.id) i A)
  map_add' A B := by
    ext v
    simp only [add_apply, sum_apply, compLinearMap_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h (C : Module.End 𝕜 W) :
        (fun j ↦ update (fun _ ↦ LinearMap.id) i C j (v j)) = update v i (C (v i)) :=
      funext fun j ↦ Function.apply_update (fun k (L : Module.End 𝕜 W) ↦ L (v k))
        (fun _ ↦ LinearMap.id) i C j
    rw [h, h, h, LinearMap.add_apply, T.map_update_add]
  map_smul' c A := by
    ext v
    simp only [RingHom.id_apply, smul_apply, sum_apply, compLinearMap_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h (C : Module.End 𝕜 W) :
        (fun j ↦ update (fun _ ↦ LinearMap.id) i C j (v j)) = update v i (C (v i)) :=
      funext fun j ↦ Function.apply_update (fun k (L : Module.End 𝕜 W) ↦ L (v k))
        (fun _ ↦ LinearMap.id) i C j
    rw [h, h, LinearMap.smul_apply, T.map_update_smul, RingHom.id_apply]

/-- The slot formula for the infinitesimal action of an endomorphism. -/
theorem sumInserts_apply (T : (Fin n → W) →ₘₗ[𝕜] 𝕜) (A : Module.End 𝕜 W) (v : Fin n → W) :
    T.sumInserts A v = ∑ i, T (update v i (A (v i))) := by
  simp only [sumInserts, LinearMap.coe_mk, AddHom.coe_mk, sum_apply, compLinearMap_apply]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg T (funext fun j ↦ ?_)
  exact Function.apply_update (fun k (L : Module.End 𝕜 W) ↦ L (v k))
    (fun _ ↦ LinearMap.id) i A j

/-- The linear equivalence between curried bilinear maps and two-slot tensors.
The first argument occupies slot zero. -/
@[expose] def ofBilinear {R : Type*} [CommSemiring R] {U Z : Type*}
    [AddCommMonoid U] [Module R U] [AddCommMonoid Z] [Module R Z] :
    (U →ₗ[R] U →ₗ[R] Z) ≃ₗ[R] (Fin 2 → U) →ₘₗ[R] Z :=
  ((LinearEquiv.refl R U).arrowCongr
    (ofSubsingletonₗ R (RingHom.id R) U Z (0 : Fin 1))).trans
      (multilinearCurryLeftEquiv (RingHom.id R) (fun _ : Fin 2 ↦ U) Z).symm

/-- Evaluation of the uncurried bilinear map in slot order. -/
@[simp] theorem ofBilinear_apply {R : Type*} [CommSemiring R] {U Z : Type*}
    [AddCommMonoid U] [Module R U] [AddCommMonoid Z] [Module R Z]
    (B : U →ₗ[R] U →ₗ[R] Z) (v : Fin 2 → U) :
    ofBilinear B v = B (v 0) (v 1) := rfl

end MultilinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A fixed continuous linear change of coordinates in the target preserves and
reflects differentiability of a vector-valued map on a manifold. -/
theorem ContinuousLinearEquiv.comp_mdifferentiableAt_iff
    {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] (e : F ≃L[𝕜] G)
    {f : M → F} {x : M} :
    MDifferentiableAt I 𝓘(𝕜, G) (e ∘ f) x ↔ MDifferentiableAt I 𝓘(𝕜, F) f x := by
  refine ⟨fun h ↦ ?_, fun h ↦ e.toContinuousLinearMap.mdifferentiableAt.comp x h⟩
  simpa only [ContinuousLinearEquiv.coe_coe, Function.comp_def, e.symm_apply_apply] using
    e.symm.toContinuousLinearMap.mdifferentiableAt.comp x h

/-- The manifold product rule for a varying multilinear form and varying arguments. -/
theorem HasMFDerivWithinAt.multilinear_apply
    {T : M → F [×n]→L[𝕜] 𝕜} {v : Fin n → M → F} {s : Set M} {x : M}
    {T' : E →L[𝕜] F [×n]→L[𝕜] 𝕜} {v' : Fin n → E →L[𝕜] F}
    (hT : HasMFDerivWithinAt I 𝓘(𝕜, F [×n]→L[𝕜] 𝕜) T s x T')
    (hv : ∀ i, HasMFDerivWithinAt I 𝓘(𝕜, F) (v i) s x (v' i)) :
    HasMFDerivWithinAt I 𝓘(𝕜) (fun y ↦ T y (v · y)) s x
      (ContinuousMultilinearMap.apply 𝕜 (fun _ : Fin n ↦ F) 𝕜 (v · x) ∘L T' +
        ∑ i, (T x).toContinuousLinearMap (v · x) i ∘L v' i : E →L[𝕜] 𝕜) := by
  refine ⟨?_, ?_⟩
  · have hc := (ContinuousMultilinearMap.hasStrictFDerivAt_uncurry
      (T x, (v · x))).hasFDerivAt.continuousAt
    exact hc.tendsto.comp (hT.1.prodMk_nhds
      (tendsto_pi_nhds.mpr fun i ↦ (hv i).1))
  · simpa only [mfld_simps] using!
      hT.2.continuousMultilinearMap_apply (fun i ↦ (hv i).2)

/-- The differential of a multilinear evaluation within a set. -/
theorem mvfderivWithin_multilinear_apply
    {T : M → F [×n]→L[𝕜] 𝕜} {v : Fin n → M → F} {s : Set M} {x : M}
    (hs : UniqueMDiffWithinAt I s x) (hT : MDifferentiableWithinAt I 𝓘(𝕜, F [×n]→L[𝕜] 𝕜) T s x)
    (hv : ∀ i, MDiffAt[s] (v i) x) (u : TangentSpace I x) :
    mvfderivWithin I (fun y ↦ T y (v · y)) s x u =
      mvfderivWithin I T s x u (v · x) +
        ∑ i, T x (update (v · x) i (mvfderivWithin I (v i) s x u)) := by
  have h := (hT.hasMFDerivWithinAt.multilinear_apply
    (fun i ↦ (hv i).hasMFDerivWithinAt)).mfderivWithin hs
  have he (A : E →L[𝕜] 𝕜) (B : Fin n → E →L[𝕜] 𝕜) (w : E) :
      (A + ∑ i, B i) w = A w + ∑ i, B i w := by rw [add_apply, sum_apply]
  exact (DFunLike.congr_fun h u).trans (he
    (ContinuousMultilinearMap.apply 𝕜 (fun _ : Fin n ↦ F) 𝕜 (v · x) ∘L
      (mfderivWithin I 𝓘(𝕜, F [×n]→L[𝕜] 𝕜) T s x : E →L[𝕜] F [×n]→L[𝕜] 𝕜))
    (fun i ↦ (T x).toContinuousLinearMap (v · x) i ∘L
      (mfderivWithin I 𝓘(𝕜, F) (v i) s x : E →L[𝕜] F)) u)

variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]

/-- Components of a tensor in a bundle trivialization, as one multilinear map on
the model fibre. -/
@[expose] def Bundle.Trivialization.tensorCoordinates (e : Trivialization F (π F V)) [e.IsLinear 𝕜]
    (T : Π x, (Fin n → V x) →ₘₗ[𝕜] 𝕜) (x : M) : F [×n]→L[𝕜] 𝕜 :=
  ⟨(T x).compLinearMap (fun _ ↦ (e.symmL 𝕜 x).toLinearMap),
    MultilinearMap.continuous_of_finiteDimensional _⟩

namespace CovariantDerivative

variable [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
  [ContMDiffVectorBundle 1 F V I]

variable (I F V) in
omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] [ContMDiffVectorBundle 1 F V I] in
/-- Without regularity constraints every vector bundle admits a connection.
Use the flat derivative of the preferred frame separately at each point. -/
theorem nonempty : Nonempty (CovariantDerivative I F V) := by
  refine ⟨⟨fun σ x ↦ (trivializationAt F V x).flatCovariantDerivative I σ x, ?_⟩⟩
  have h := Trivialization.isCovariantDerivativeOn_flatCovariantDerivative_trivializationAt
    (I := I) (F := F) (V := V)
  exact ⟨fun {_ _ x} hu hv _ ↦ (h x).add hu hv rfl,
    fun {_ _ x} hu hf _ ↦ (h x).leibniz hu hf rfl⟩

/-- The covariant derivative on tensor powers of the dual bundle. Subtract the
infinitesimal action of the local connection form from the differential in a frame. -/
@[expose] def tensor (cov : CovariantDerivative I F V)
    (T : Π x, (Fin n → V x) →ₘₗ[𝕜] 𝕜) (x : M) :
    TangentSpace I x →ₗ[𝕜] (Fin n → V x) →ₘₗ[𝕜] 𝕜 :=
  let e := trivializationAt F V x
  let Γ := localConnectionForm I e cov.isCovariantDerivativeOn x
  let A : TangentSpace I x →ₗ[𝕜] Module.End 𝕜 (V x) :=
    LinearMap.flip ((ContinuousLinearMap.coeLM 𝕜).comp Γ.toLinearMap)
  let dT := mvfderiv I (e.tensorCoordinates T) x
  (MultilinearMap.compLinearMapₗ (fun _ ↦ (e.continuousLinearMapAt 𝕜 x).toLinearMap)).comp
      (ContinuousMultilinearMap.toMultilinearMapLinear.comp dT.toLinearMap) -
    (T x).sumInserts.comp A

/-- Evaluation of the covariant derivative in the preferred frame. -/
theorem tensor_apply (cov : CovariantDerivative I F V)
    (T : Π x, (Fin n → V x) →ₘₗ[𝕜] 𝕜) (x : M) (u : TangentSpace I x) (v : Fin n → V x) :
    cov.tensor T x u v =
      let e := trivializationAt F V x
      mvfderiv I (e.tensorCoordinates T) x u (fun i ↦ e.continuousLinearMapAt 𝕜 x (v i)) -
        ∑ i, T x (update v i (localConnectionForm I e cov.isCovariantDerivativeOn x (v i) u)) := by
  unfold tensor
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, sub_apply,
    MultilinearMap.sumInserts_apply]
  rfl

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {f : N → M} {s : Set N} {x : N} {T : Π y, (Fin n → V y) →ₘₗ[𝕜] 𝕜}
  {v : Fin n → Π y, V (f y)}

/-- **Leibniz rule along a map**. The first term differentiates the tensor and
each summand differentiates one of the vectors along the map. -/
theorem mvfderivWithin_tensor_apply (cov : CovariantDerivative I F V)
    (hs : UniqueMDiffWithinAt J s x) (hf : MDifferentiableWithinAt J I f s x)
    (hT : MDifferentiableAt I 𝓘(𝕜, F [×n]→L[𝕜] 𝕜)
      ((trivializationAt F V (f x)).tensorCoordinates T) (f x))
    (hv : ∀ i, MDifferentiableWithinAt J (I.prod 𝓘(𝕜, F))
      (fun y ↦ (⟨f y, v i y⟩ : TotalSpace F V)) s x) (u : TangentSpace J x) :
    MDifferentiableWithinAt J 𝓘(𝕜) (fun y ↦ T (f y) (v · y)) s x ∧
    mvfderivWithin J (fun y ↦ T (f y) (v · y)) s x u =
      cov.tensor T (f x) (mfderivWithin J I f s x u) (v · x) +
        ∑ i, T (f x) (update (v · x) i (cov.pullbackWithin J f s (v i) x u)) := by
  let e := trivializationAt F V (f x)
  let a := e.tensorCoordinates T ∘ f
  let b := fun i y ↦ e.continuousLinearMapAt 𝕜 (f y) (v i y)
  have ha : MDifferentiableWithinAt J 𝓘(𝕜, F [×n]→L[𝕜] 𝕜) a s x :=
    hT.comp_mdifferentiableWithinAt x hf
  have hb (i) : MDifferentiableWithinAt J 𝓘(𝕜, F) (b i) s x :=
    Trivialization.mdifferentiableWithinAt_continuousLinearMapAt_trivializationAt (hv i)
  have hx : f x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt F V (f x)
  have he (y) (hy : f y ∈ e.baseSet) : T (f y) (v · y) = a y (b · y) :=
    congrArg (T (f y)) (funext fun i ↦ (e.symmL_continuousLinearMapAt hy (v i y)).symm)
  have h : (fun y ↦ T (f y) (v · y)) =ᶠ[𝓝[s] x] fun y ↦ a y (b · y) := by
    filter_upwards [hf.continuousWithinAt.preimage_mem_nhdsWithin
      (e.open_baseSet.mem_nhds hx)] with y hy using he y hy
  refine ⟨(ha.hasMFDerivWithinAt.multilinear_apply fun i ↦
    (hb i).hasMFDerivWithinAt).mdifferentiableWithinAt.congr_of_eventuallyEq h (he x hx), ?_⟩
  rw [h.mvfderivWithin_eq (he x hx), mvfderivWithin_multilinear_apply hs ha hb,
    tensor_apply]
  have h₁ (i : Fin n) (w : F) :
      a x (update (b · x) i w) = T (f x) (update (v · x) i (e.symmL 𝕜 (f x) w)) := by
    have h₂ : (e.symmL 𝕜 (f x)) ∘ (b · x) = (v · x) :=
      funext fun j ↦ e.symmL_continuousLinearMapAt hx _
    exact congrArg (T (f x)) ((Function.comp_update (e.symmL 𝕜 (f x)) (b · x) i w).trans
      (by rw [h₂]))
  simp only [pullbackWithin_eq_localConnectionForm, add_apply,
    ContinuousLinearMap.comp_apply, MultilinearMap.map_update_add, Finset.sum_add_distrib, h₁]
  unfold a
  rw [mvfderiv_comp_mfderivWithin x hT hf hs, ContinuousLinearMap.comp_apply]
  unfold b e
  abel

/-- Tensorial evaluation on test sections. In particular the expression on the right
depends only on the values of the sections at the point. -/
theorem tensor_apply_section (cov : CovariantDerivative I F V)
    {p : M} {w : Fin n → Π y, V y}
    (hT : MDifferentiableAt I 𝓘(𝕜, F [×n]→L[𝕜] 𝕜)
      ((trivializationAt F V p).tensorCoordinates T) p)
    (hw : ∀ i, MDifferentiableAt I (I.prod 𝓘(𝕜, F)) (T% (w i)) p)
    (u : TangentSpace I p) :
    cov.tensor T p u (w · p) = mvfderiv I (fun y ↦ T y (w · y)) p u -
      ∑ i, T p (update (w · p) i (cov (w i) p u)) := by
  have hp : UniqueMDiffWithinAt I Set.univ p := uniqueMDiffWithinAt_univ I
  have hid : MDifferentiableWithinAt I I id Set.univ p :=
    mdifferentiableAt_id.mdifferentiableWithinAt
  have h := (cov.mvfderivWithin_tensor_apply (f := id) (v := w) hp hid hT
    (fun i ↦ (hw i).mdifferentiableWithinAt) u).2
  have hc (i) : cov.pullbackWithin I id Set.univ (w i) p = cov (w i) p := by
    have e := cov.pullbackWithin_comp hp hid (hw i)
    simpa only [mfderivWithin_univ, mfderiv_id, ContinuousLinearMap.comp_id] using! e
  simp only [hc, mvfderivWithin_univ, mfderivWithin_univ, mfderiv_id,
    ContinuousLinearMap.id_apply, id_eq] at h
  exact eq_sub_of_add_eq h.symm

/-- Covariant differentiation commutes with every permutation of the arguments. -/
theorem tensor_domDomCongr (cov : CovariantDerivative I F V) {p : M}
    (hT : MDifferentiableAt I 𝓘(𝕜, F [×n]→L[𝕜] 𝕜)
      ((trivializationAt F V p).tensorCoordinates T) p)
    (u : TangentSpace I p) (σ : Equiv.Perm (Fin n)) :
    cov.tensor (fun y ↦ (T y).domDomCongr σ) p u = (cov.tensor T p u).domDomCongr σ := by
  let L := (ContinuousMultilinearMap.domDomCongrₗᵢ 𝕜 F 𝕜 σ).toContinuousLinearEquiv
  have hσ : MDifferentiableAt I 𝓘(𝕜, F [×n]→L[𝕜] 𝕜)
      ((trivializationAt F V p).tensorCoordinates (fun y ↦ (T y).domDomCongr σ)) p :=
    L.toContinuousLinearMap.mdifferentiableAt.comp p hT
  ext a
  let w := fun i ↦ FiberBundle.extend F (a i)
  have hw (i) : MDiffAt (T% (w i)) p := FiberBundle.mdifferentiableAt_extend ..
  have hw' : (w · p) = a := funext fun _ ↦ FiberBundle.extend_apply_self ..
  rw [← hw', MultilinearMap.domDomCongr_apply, cov.tensor_apply_section hσ hw,
    cov.tensor_apply_section hT (fun i ↦ hw (σ i))]
  refine congrArg (_ - ·) (Fintype.sum_equiv σ.symm _ _ fun i ↦ ?_)
  simp only [MultilinearMap.domDomCongr_apply, Equiv.apply_symm_apply]
  exact congrArg (T p) (by
    simpa only [Equiv.apply_symm_apply] using!
      update_comp_eq_of_injective (w · p) σ.injective (σ.symm i) (cov (w i) p u))


section Hom

open FiberBundle ContinuousLinearMap

variable {p : M} {α : Π y, V y →L[𝕜] 𝕜} {B : Π y, V y →L[𝕜] V y →L[𝕜] 𝕜}

omit [ContMDiffVectorBundle 1 F V I] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul 𝕜 (V x)] in
/-- In rank one, differentiability of tensor components is precisely differentiability
of the dual section. The identification works in both directions. -/
theorem mdifferentiableAt_tensorCoordinates_one_iff :
    MDifferentiableAt I 𝓘(𝕜, F [×1]→L[𝕜] 𝕜)
      ((trivializationAt F V p).tensorCoordinates
        (fun y ↦ MultilinearMap.ofSubsingleton (RingHom.id 𝕜) _ _ (0 : Fin 1)
          (α y).toLinearMap)) p ↔
      MDiffAt (fun y ↦ TotalSpace.mk' (F →L[𝕜] 𝕜)
        (E := fun y ↦ V y →L[𝕜] 𝕜) y (α y)) p := by
  let L := (ContinuousMultilinearMap.ofSubsingletonₗᵢ 𝕜 F (0 : Fin 1)
    (G' := 𝕜)).toContinuousLinearEquiv
  let a := fun y ↦ inCoordinates F V 𝕜 (Trivial M 𝕜) p y p y (α y)
  have he : (trivializationAt F V p).tensorCoordinates
      (fun y ↦ MultilinearMap.ofSubsingleton (RingHom.id 𝕜) _ _ (0 : Fin 1)
        (α y).toLinearMap) = L ∘ a := by
    funext y
    ext v
    suffices α y ((trivializationAt F V p).symmL 𝕜 y (v 0)) = a y (v 0) from this
    simp [a, inCoordinates]
  rw [he, mdifferentiableAt_hom_bundle]
  exact L.comp_mdifferentiableAt_iff.trans
    ⟨fun h ↦ ⟨mdifferentiableAt_id, h⟩, fun h ↦ h.2⟩

omit [ContMDiffVectorBundle 1 F V I] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul 𝕜 (V x)] in
/-- Differentiability of a two-slot tensor in components agrees with differentiability
as a section of the iterated Hom bundle. -/
theorem mdifferentiableAt_tensorCoordinates_two_iff :
    MDifferentiableAt I 𝓘(𝕜, F [×2]→L[𝕜] 𝕜)
      ((trivializationAt F V p).tensorCoordinates
        (fun y ↦ MultilinearMap.ofBilinear (B y).toLinearMap₁₂)) p ↔
      MDiffAt (fun y ↦ TotalSpace.mk' (F →L[𝕜] F →L[𝕜] 𝕜)
        (E := fun y ↦ V y →L[𝕜] V y →L[𝕜] 𝕜) y (B y)) p := by
  let L := ((ContinuousLinearEquiv.refl 𝕜 F).arrowCongr
    (ContinuousMultilinearMap.ofSubsingletonₗᵢ 𝕜 F (0 : Fin 1)
      (G' := 𝕜)).toContinuousLinearEquiv).trans
    (continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin 2 ↦ F) 𝕜).symm.toContinuousLinearEquiv
  let b := fun y ↦ inCoordinates F V (F →L[𝕜] 𝕜) (fun y ↦ V y →L[𝕜] 𝕜) p y p y (B y)
  have he : (trivializationAt F V p).tensorCoordinates
      (fun y ↦ MultilinearMap.ofBilinear (B y).toLinearMap₁₂) =ᶠ[𝓝 p] L ∘ b := by
    filter_upwards [(trivializationAt F V p).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F V p)] with y hy
    ext v
    suffices B y ((trivializationAt F V p).symmL 𝕜 y (v 0))
        ((trivializationAt F V p).symmL 𝕜 y (v 1)) = b y (v 0) (v 1) from this
    unfold b
    rw [inCoordinates_apply_eq₂ hy hy (by simp)]
    simp [Trivialization.symmL_apply _ hy]
  rw [mdifferentiableAt_hom_bundle]
  have hl := ContinuousLinearEquiv.comp_mdifferentiableAt_iff
    (I := I) (f := b) (x := p) (F := F →L[𝕜] F →L[𝕜] 𝕜) (G := F [×2]→L[𝕜] 𝕜) L
  exact ⟨fun h ↦ ⟨mdifferentiableAt_id, hl.mp (h.congr_of_eventuallyEq he.symm)⟩,
    fun h ↦ (hl.mpr h.2).congr_of_eventuallyEq he⟩

/-- On one-forms the tensor derivative is the dual connection induced by the
given connection and the trivial scalar connection. -/
theorem tensor_one_eq_homBundle (cov : CovariantDerivative I F V)
    (hα : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[𝕜] 𝕜)
      (E := fun y ↦ V y →L[𝕜] 𝕜) y (α y)) p) (u : TangentSpace I p) :
    cov.tensor (fun y ↦ MultilinearMap.ofSubsingleton (RingHom.id 𝕜) _ _ (0 : Fin 1)
        (α y).toLinearMap) p u =
      MultilinearMap.ofSubsingleton (RingHom.id 𝕜) _ _ 0
        (cov.homBundle (trivial I M 𝕜) α p u).toLinearMap := by
  ext v
  let w := fun i ↦ FiberBundle.extend F (v i)
  have hw (i) : MDiffAt (T% (w i)) p := mdifferentiableAt_extend ..
  have hw' : (w · p) = v := funext fun _ ↦ extend_apply_self ..
  rw [← hw', cov.tensor_apply_section (mdifferentiableAt_tensorCoordinates_one_iff.mpr hα) hw,
    Fin.sum_univ_one]
  suffices mvfderiv I (fun y ↦ α y (w 0 y)) p u -
      α p (update (w · p) 0 (cov (w 0) p u) 0) =
      cov.homBundle (trivial I M 𝕜) α p u (w 0 p) from this
  rw [update_self, cov.homBundle_apply (trivial I M 𝕜) hα (hw 0), trivial_apply]

/-- On bilinear forms the two covariant slots are the two successive applications of
the Hom connection, with the original argument order. -/
theorem tensor_two_eq_homBundle (cov : CovariantDerivative I F V)
    (hB : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[𝕜] F →L[𝕜] 𝕜)
      (E := fun y ↦ V y →L[𝕜] V y →L[𝕜] 𝕜) y (B y)) p) (u : TangentSpace I p) :
    cov.tensor (fun y ↦ MultilinearMap.ofBilinear (B y).toLinearMap₁₂) p u =
      MultilinearMap.ofBilinear
        (cov.homBundle (cov.homBundle (trivial I M 𝕜)) B p u).toLinearMap₁₂ := by
  ext v
  let w := fun i ↦ FiberBundle.extend F (v i)
  have hw (i) : MDiffAt (T% (w i)) p := mdifferentiableAt_extend ..
  have hw' : (w · p) = v := funext fun _ ↦ extend_apply_self ..
  rw [← hw', cov.tensor_apply_section (mdifferentiableAt_tensorCoordinates_two_iff.mpr hB) hw,
    Fin.sum_univ_two]
  simp only [MultilinearMap.ofBilinear_apply, toLinearMap₁₂_apply_apply_apply, update_self,
    update_of_ne zero_ne_one, update_of_ne one_ne_zero,
    cov.homBundle_homBundle_apply cov (trivial I M 𝕜) hB (hw 0) (hw 1), trivial_apply,
    ← sub_sub]

end Hom

end CovariantDerivative
