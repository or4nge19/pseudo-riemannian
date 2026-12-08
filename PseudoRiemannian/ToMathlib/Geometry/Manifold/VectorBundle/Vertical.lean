/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.MDifferentiable
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.Pullback

/-!
# The vertical subbundle of a vector bundle is the pullback of the bundle

Let `E → B` be a vector bundle with model fibre `F`. A tangent vector to the total space at `p`
is *vertical* when the tangent map of the projection kills it. The vertical tangent vectors at
`p` are the fibre `E (π p)` — the fibre at `p` of the pullback bundle `π *ᵖ E` — and the vertical
`C^n` vector fields on the total space are the `C^n` sections of `π *ᵖ E`. Mathlib has the
pullback bundle and its `C^n` structure; this file is the identification.

## Main results

* `Bundle.verticalAt p : E p.proj →L[𝕜] TangentSpace (IB.prod 𝓘(𝕜, F)) p` — the vertical
  tangent vector with a given fibre value; the vertical lift of a section `s` is
  `p ↦ verticalAt p (s p.proj)`.
* `Bundle.range_verticalAt`, `Bundle.verticalAt_injective`, `Bundle.verticalEquiv` — its range is
  `ker (mfderiv π p)` and it is injective, so `E p.proj ≃ₗ[𝕜] ker (mfderiv π p)`;
  `Bundle.eq_verticalAt_of_fst_eq_zero` writes a vector with vanishing base component as the
  vertical vector of its fibre component.
* `Bundle.trivializationAt_verticalAt` — read in the tangent frame at `p₀`, the vertical vector
  with fibre value `v` at `p` is `(0, v read in the frame of `E` at `π p₀`)`.
* `Bundle.contMDiffAt_verticalAt_iff_trivializationAt`, `Bundle.contMDiffAt_verticalAt_iff` —
  `p ↦ verticalAt p (Φ p)` is `C^n` at `p₀` iff the readout of `Φ` in the frame at `π p₀` is, iff
  `Φ` is `C^n` at `p₀` as a section of `π *ᵖ E`.
* `Bundle.verticalSection` — the injective linear map from `C^n` sections of `π *ᵖ E` to `C^n`
  vector fields on the total space, with range the fields with values in `ker (mfderiv π)`
  (`Bundle.range_verticalSection`).
## Port

Extracted from `noether@ab084e0d12e8c6be0377295f61d60416e26bc43a`,
`Noether/FromMathlib/Geometry/Manifold/VectorBundle/Vertical.lean`.
Pin adaptations: public modules and staged imports, explicit exposed data definitions;
The original native bundle constructions and theorem statements are retained.

-/

public noncomputable section

open Bundle Set
open scoped Manifold Topology ContDiff

variable {𝕜 : Type*} {B : Type*} {F : Type*} {E : B → Type*}
variable [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)]
  [FiberBundle F E] [VectorBundle 𝕜 F E]

namespace Bundle

/-- The vertical tangent vector at `p` with fibre value `v`, read in the trivialization at
`π p`. -/
@[expose] def verticalAt (p : TotalSpace F E) : E p.proj →L[𝕜] TangentSpace (IB.prod 𝓘(𝕜, F)) p :=
  (ContinuousLinearMap.inr 𝕜 EB F).comp
    ((trivializationAt F E p.proj).continuousLinearMapAt 𝕜 p.proj)

theorem verticalAt_apply (p : TotalSpace F E) (v : E p.proj) :
    verticalAt (IB := IB) p v = ((0 : EB), (trivializationAt F E p.proj ⟨p.proj, v⟩).2) :=
  Prod.ext rfl (congrFun
    (Trivialization.coe_linearMapAt_of_mem _ (mem_baseSet_trivializationAt F E p.proj)) v)

@[simp] theorem verticalAt_fst (p : TotalSpace F E) (v : E p.proj) :
    (verticalAt (IB := IB) p v).1 = 0 :=
  rfl

theorem verticalAt_injective (p : TotalSpace F E) :
    Function.Injective (verticalAt (IB := IB) p) := by
  intro v v' h
  have hb := mem_baseSet_trivializationAt F E p.proj
  rw [← (trivializationAt F E p.proj).symmL_continuousLinearMapAt (R := 𝕜) hb v,
    ← (trivializationAt F E p.proj).symmL_continuousLinearMapAt (R := 𝕜) hb v']
  exact congrArg ((trivializationAt F E p.proj).symmL 𝕜 p.proj) (congrArg Prod.snd h)

/-- A tangent vector to the total space with vanishing base component is the vertical vector of
its fibre component, read back through the trivialization at `π p`. -/
theorem eq_verticalAt_of_fst_eq_zero {p : TotalSpace F E} {w : TangentSpace (IB.prod 𝓘(𝕜, F)) p}
    (hw : w.1 = 0) :
    w = verticalAt (IB := IB) p ((trivializationAt F E p.proj).symm p.proj w.2) := by
  rw [verticalAt_apply, Trivialization.apply_mk_symm _ (mem_baseSet_trivializationAt F E p.proj)]
  exact Prod.ext hw rfl

section Kernel

variable [IsManifold IB 1 B] [ContMDiffVectorBundle 1 F E IB]

omit [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)] [VectorBundle 𝕜 F E] [IsManifold IB 1 B]
  [ContMDiffVectorBundle 1 F E IB] in
/-- A tangent vector to the total space is vertical iff its base component vanishes. -/
theorem mem_ker_mfderiv_proj_iff (p : TotalSpace F E) (w : TangentSpace (IB.prod 𝓘(𝕜, F)) p) :
    w ∈ LinearMap.ker (mfderiv (IB.prod 𝓘(𝕜, F)) IB (π F E) p).toLinearMap ↔ w.1 = 0 := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, mfderiv_proj]
  rfl

omit [IsManifold IB 1 B] [ContMDiffVectorBundle 1 F E IB] in
/-- **The vertical vectors at `p` are the fibre `E (π p)`**: `verticalAt p` has range
`ker (mfderiv π p)`. -/
theorem range_verticalAt (p : TotalSpace F E) :
    LinearMap.range (verticalAt (IB := IB) p).toLinearMap =
      LinearMap.ker (mfderiv (IB.prod 𝓘(𝕜, F)) IB (π F E) p).toLinearMap := by
  ext w
  rw [mem_ker_mfderiv_proj_iff]
  constructor
  · rintro ⟨v, rfl⟩
    rfl
  · intro hw
    refine ⟨(trivializationAt F E p.proj).symm p.proj w.2, ?_⟩
    rw [ContinuousLinearMap.coe_coe, verticalAt_apply,
      Trivialization.apply_mk_symm _ (mem_baseSet_trivializationAt F E p.proj)]
    exact Prod.ext hw.symm rfl

/-- The fibre of the pullback `π *ᵖ E` at `p` is the vertical subspace `ker (mfderiv π p)`. -/
@[expose] def verticalEquiv (p : TotalSpace F E) :
    E p.proj ≃ₗ[𝕜] LinearMap.ker (mfderiv (IB.prod 𝓘(𝕜, F)) IB (π F E) p).toLinearMap :=
  (LinearEquiv.ofInjective (verticalAt (IB := IB) p).toLinearMap
    (verticalAt_injective p)).trans (LinearEquiv.ofEq _ _ (range_verticalAt p))

omit [IsManifold IB 1 B] [ContMDiffVectorBundle 1 F E IB] in
@[simp] theorem coe_verticalEquiv_apply (p : TotalSpace F E) (v : E p.proj) :
    (verticalEquiv (IB := IB) p v : TangentSpace (IB.prod 𝓘(𝕜, F)) p) = verticalAt p v :=
  rfl

end Kernel

section Smoothness

variable (F E) in
/-- The bundle projection as a `C^n` map, so that Mathlib's pullback bundle `π *ᵖ E` is a `C^n`
vector bundle over the total space. -/
@[expose] def projCMDiff (n : ℕ∞ω) : C^n⟮IB.prod 𝓘(𝕜, F), TotalSpace F E; IB, B⟯ :=
  ⟨π F E, contMDiff_proj E⟩

omit [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)] [VectorBundle 𝕜 F E] in
@[simp] theorem projCMDiff_apply (n : ℕ∞ω) (p : TotalSpace F E) :
    projCMDiff (IB := IB) F E n p = p.proj :=
  rfl

variable {n : ℕ∞ω} [IsManifold IB 1 B] [ContMDiffVectorBundle 1 F E IB]

omit [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)] [VectorBundle 𝕜 F E] [IsManifold IB 1 B]
  [ContMDiffVectorBundle 1 F E IB] in
/-- A point of the total space in the chart at `p₀` projects into the base set of the frame of `E`
at `π p₀`. -/
theorem proj_mem_baseSet_trivializationAt_of_mem_chart_source {p₀ p : TotalSpace F E}
    (hp : p ∈ (chartAt (ModelProd HB F) p₀).source) :
    p.proj ∈ (trivializationAt F E p₀.proj).baseSet := by
  rw [FiberBundle.chartedSpace_chartAt] at hp
  exact (trivializationAt F E p₀.proj).mem_source.mp hp.1

/-- **The vertical vector with fibre value `v` at `p`, read in the tangent frame at `p₀`**, is
`(0, v read in the frame of `E` at `π p₀`)`: the tangent cocycle has no cross term on verticals
(`tangentCoordChange_totalSpace_inr`). -/
theorem trivializationAt_verticalAt {p₀ p : TotalSpace F E}
    (hp : p ∈ (chartAt (ModelProd HB F) p₀).source) (v : E p.proj) :
    (trivializationAt (EB × F) (TangentSpace (IB.prod 𝓘(𝕜, F))) p₀
        ⟨p, verticalAt (IB := IB) p v⟩).2 =
      ((0 : EB), (trivializationAt F E p₀.proj ⟨p.proj, v⟩).2) := by
  have hpp : p.proj ∈ (trivializationAt F E p.proj).baseSet := mem_baseSet_trivializationAt F E _
  rw [verticalAt_apply]
  refine (tangentCoordChange_totalSpace_inr (IB := IB) hp _).trans (Prod.ext rfl ?_)
  show Trivialization.coordChangeL 𝕜 (trivializationAt F E p.proj)
      (trivializationAt F E p₀.proj) p.proj ((trivializationAt F E p.proj ⟨p.proj, v⟩).2) =
    (trivializationAt F E p₀.proj ⟨p.proj, v⟩).2
  rw [Trivialization.coordChangeL_apply _ _
    ⟨hpp, proj_mem_baseSet_trivializationAt_of_mem_chart_source hp⟩,
    Trivialization.symm_apply_apply_mk _ hpp v]

/-- **A vertical vector field is `C^n` iff its readout in the frame at `π p₀` is.** The tangent
cocycle has no cross term on verticals (`tangentCoordChange_totalSpace_inr`), so the readout of the
field in the tangent frame at `p₀` is `(0, readout of `Φ` in the frame of `E` at `π p₀`)`. -/
theorem contMDiffAt_verticalAt_iff_trivializationAt {Φ : ∀ p : TotalSpace F E, E p.proj}
    (p₀ : TotalSpace F E) :
    ContMDiffAt (IB.prod 𝓘(𝕜, F)) ((IB.prod 𝓘(𝕜, F)).prod 𝓘(𝕜, EB × F)) n
        (fun p => TotalSpace.mk' (EB × F) p (verticalAt (IB := IB) p (Φ p))) p₀ ↔
      ContMDiffAt (IB.prod 𝓘(𝕜, F)) 𝓘(𝕜, F) n
        (fun p => (trivializationAt F E p₀.proj ⟨p.proj, Φ p⟩).2) p₀ := by
  refine (contMDiffAt_section (E := TangentSpace (IB.prod 𝓘(𝕜, F))) p₀).trans ?_
  -- the readout of the field in the frame at `p₀` is `(0, readout of `Φ`)` near `p₀`
  have hread : ∀ᶠ p in 𝓝 p₀,
      (trivializationAt (EB × F) (TangentSpace (IB.prod 𝓘(𝕜, F))) p₀
          ⟨p, verticalAt (IB := IB) p (Φ p)⟩).2 =
        ((0 : EB), (trivializationAt F E p₀.proj ⟨p.proj, Φ p⟩).2) := by
    filter_upwards [(chartAt (ModelProd HB F) p₀).open_source.mem_nhds
      (mem_chart_source (ModelProd HB F) p₀)] with p hp
    exact trivializationAt_verticalAt hp (Φ p)
  constructor
  · intro h
    have := (ContinuousLinearMap.contMDiff (ContinuousLinearMap.snd 𝕜 EB F)).contMDiffAt.comp p₀ h
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [hread] with p hp
    rw [Function.comp_apply, hp]
    rfl
  · intro h
    have := (ContinuousLinearMap.contMDiff (ContinuousLinearMap.inr 𝕜 EB F)).contMDiffAt.comp p₀ h
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [hread] with p hp
    rw [hp]
    rfl

/-- **A vertical vector field is `C^n` iff its fibre part is a `C^n` section of `π *ᵖ E`.** -/
theorem contMDiffAt_verticalAt_iff {Φ : ∀ p : TotalSpace F E, E p.proj}
    (p₀ : TotalSpace F E) :
    ContMDiffAt (IB.prod 𝓘(𝕜, F)) ((IB.prod 𝓘(𝕜, F)).prod 𝓘(𝕜, EB × F)) n
        (fun p => TotalSpace.mk' (EB × F) p (verticalAt (IB := IB) p (Φ p))) p₀ ↔
      ContMDiffAt (IB.prod 𝓘(𝕜, F)) ((IB.prod 𝓘(𝕜, F)).prod 𝓘(𝕜, F)) n
        (fun p => TotalSpace.mk' F (E := projCMDiff (IB := IB) F E n *ᵖ E) p (Φ p)) p₀ :=
  (contMDiffAt_verticalAt_iff_trivializationAt p₀).trans
    (contMDiffAt_section (F := F) (E := projCMDiff (IB := IB) F E n *ᵖ E)
      (s := fun p => Φ p) p₀).symm

variable (IB F E n) in
/-- **Vertical vector fields are the sections of `π *ᵖ E`.** A `C^n` section `Φ` of the pullback
bundle is the vector field `p ↦ verticalAt p (Φ p)` on the total space. Linear and injective;
its range is the fields with values in `ker (mfderiv π)` (`range_verticalSection`). -/
@[expose] def verticalSection :
    Cₛ^n⟮IB.prod 𝓘(𝕜, F); F, projCMDiff (IB := IB) F E n *ᵖ E⟯ →ₗ[𝕜]
      Cₛ^n⟮IB.prod 𝓘(𝕜, F); EB × F, TangentSpace (IB.prod 𝓘(𝕜, F)) (M := TotalSpace F E)⟯ where
  toFun Φ := ⟨fun p => verticalAt p (Φ p),
    fun p => (contMDiffAt_verticalAt_iff (IB := IB) (Φ := fun p => Φ p) p).2 (Φ.contMDiff p)⟩
  map_add' Φ Ψ := by
    ext p
    exact map_add (verticalAt (𝕜 := 𝕜) (IB := IB) p) (Φ p) (Ψ p)
  map_smul' c Φ := by
    ext p
    exact map_smul (verticalAt (𝕜 := 𝕜) (IB := IB) p) c (Φ p)

@[simp] theorem verticalSection_apply
    (Φ : Cₛ^n⟮IB.prod 𝓘(𝕜, F); F, projCMDiff (IB := IB) F E n *ᵖ E⟯) (p : TotalSpace F E) :
    verticalSection F E IB n Φ p = verticalAt p (Φ p) :=
  rfl

theorem verticalSection_injective : Function.Injective (verticalSection F E IB n) :=
  fun _ _ h => ContMDiffSection.ext fun p =>
    verticalAt_injective (IB := IB) p (congrArg (fun X => X p) h)

/-- The vertical sections are exactly the `C^n` vector fields on the total space with values in
`ker (mfderiv π)`. -/
theorem range_verticalSection :
    Set.range (verticalSection F E IB n) =
      {X | ∀ p, X p ∈ LinearMap.ker (mfderiv (IB.prod 𝓘(𝕜, F)) IB (π F E) p).toLinearMap} := by
  ext X
  constructor
  · rintro ⟨Φ, rfl⟩ p
    exact (range_verticalAt (IB := IB) p) ▸ ⟨Φ p, rfl⟩
  · intro hX
    set Φ : ∀ p : TotalSpace F E, E p.proj :=
      fun p => (trivializationAt F E p.proj).symm p.proj (X p).2 with hΦ
    have hXΦ : ∀ p, verticalAt (IB := IB) p (Φ p) = X p := fun p => by
      rw [hΦ, verticalAt_apply,
        Trivialization.apply_mk_symm _ (mem_baseSet_trivializationAt F E p.proj)]
      exact Prod.ext ((mem_ker_mfderiv_proj_iff p (X p)).1 (hX p)).symm rfl
    refine ⟨⟨Φ, fun p => (contMDiffAt_verticalAt_iff (IB := IB) (Φ := Φ) p).1 ?_⟩,
      ContMDiffSection.ext hXΦ⟩
    exact (X.contMDiff p).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q => congrArg (TotalSpace.mk q) (hXΦ q))

end Smoothness

end Bundle
