/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.DifferentialForm.LieDeriv
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.MFDeriv.LocallyConstant
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions

/-!
# Differential forms of degree zero

A `0`-form is a function: `DifferentialForm.zeroFormEquiv` is the `𝕜`-linear equivalence
`Ω⁰(M; F) ≃ C^n⟮I, M; 𝓘(𝕜, F), F⟯`, reading a form at the empty tuple in one direction and
`ContinuousAlternatingMap.constOfIsEmpty` in the other. Both directions preserve regularity at
the same `n`; nothing is assumed beyond a `C¹` base.

The two operators of the Cartan calculus are then the classical ones at this degree:

* `DifferentialForm.extDerivₗ_zeroForm_apply`: `(d f)_x ![v] = mfderiv I 𝓘(𝕜, F) f x v`, the
  manifold lift of Mathlib's `extDerivWithin_constOfIsEmpty`. The unbundled
  `DifferentialForm.extDeriv_zeroForm_apply` asks only differentiability at the one point, and
  `DifferentialForm.extDerivₗ_zeroFormEquiv_symm_apply` is the same law for a function, in the
  one-slot spelling `d g = ofSubsingleton (T g)`, zero where `g` is locally constant
  (`DifferentialForm.extDerivₗ_zeroFormEquiv_symm_apply_eq_zero`); on the line it is
  `(d f)_t w = w₀ • f'(t)` (`DifferentialForm.extDerivₗ_zeroForm_line_apply`);
* `DifferentialForm.lieDeriv_zeroForm_apply`: `(θ_X f)_x = (d f)_x (X x)`, the directional
  derivative. This is what makes `θ_X f = 0` say that `f` is a first integral of `X`.

A closed `0`-form is locally constant over an `IsRCLikeNormedField`, corners included
(`DifferentialForm.isLocallyConstant_zeroFormEquiv_of_extDerivₗ_eq_zero`, through
`isLocallyConstant_of_mfderiv_eq_zero`), hence constant on a preconnected manifold, and `0` if it
has compact support and the manifold is not compact
(`DifferentialForm.eq_zero_of_extDerivₗ_eq_zero_of_hasCompactSupport`, `H⁰_c(M) = 0`: a
compactly supported conserved current of degree `0` vanishes); along a curve
(any differentiable map from a normed space) only differentiability and closedness at its points
are needed (`DifferentialForm.apply_eq_apply_of_extDeriv_eq_zero`, the conserved quantity of
mechanics without an integral). Pullback at degree `0` is composition
(`DifferentialForm.zeroFormEquiv_pullbackₗ_apply`).

A form read on `C^n` vector fields is a `C^n` function (`DifferentialForm.contMDiff_apply`): it is
the `0`-form `i(Z_k) ⋯ i(Z₁) β`.

Without this file a Hamiltonian `H : M → 𝕜` is not a term of the form type, so `i(X) Ω = dH` is
not statable.
-/

@[expose] public section

open Bundle Set ContinuousAlternatingMap
open scoped Manifold ContDiff

noncomputable section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {HM : Type*} [TopologicalSpace HM] (I : ModelWithCorners 𝕜 E HM)
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I 1 M]
  {n : ℕ∞ω}

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- At degree `0` the preferred-coordinate readout is the constant alternating map on the value
at the empty tuple: neither trivialization can act on a slot that is not there. -/
theorem DifferentialForm.inCoordinates_fin_zero {x₀ x : M}
    (ϕ : TangentSpace I x [⋀^Fin 0]→L[𝕜] Trivial M F x) :
    inCoordinates E F (E₁ := TangentSpace I) (E₂ := Trivial M F) x₀ x x₀ x ϕ =
      constOfIsEmpty 𝕜 E (Fin 0) (ϕ ![]) := by
  refine ContinuousAlternatingMap.ext fun w ↦ ?_
  rw [Subsingleton.elim w (![] : Fin 0 → E)]
  simp only [ContinuousAlternatingMap.inCoordinates,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
    ContinuousAlternatingMap.constOfIsEmpty_apply]
  rw [Subsingleton.elim (⇑(Trivialization.symmL 𝕜 (trivializationAt E (TangentSpace I) x₀) x)
    ∘ ![]) (![] : Fin 0 → TangentSpace I x)]
  change (trivializationAt F (Trivial M F) x₀).continuousLinearMapAt 𝕜 x (ϕ ![]) = ϕ ![]
  simp

/-- A `C^n` `0`-form is a `C^n` function, `𝕜`-linearly and reversibly. -/
def DifferentialForm.zeroFormEquiv :
    DifferentialForm (M := M) I F 0 n ≃ₗ[𝕜] C^n⟮I, M; 𝓘(𝕜, F), F⟯ where
  toFun f := ⟨fun x ↦ f x ![], by
    intro x₀
    have hf := (contMDiffAt_section (F := E [⋀^Fin 0]→L[𝕜] F)
      (E := fun x : M ↦ TangentSpace I x [⋀^Fin 0]→L[𝕜] (Trivial M F x))
      (s := fun y ↦ f y) x₀).mp (f.contMDiff x₀)
    refine ((ContinuousAlternatingMap.apply 𝕜 E F
      ![]).contDiff.contDiffAt.comp_contMDiffAt hf).congr_of_eventuallyEq ?_
    filter_upwards with y
    simp only [FiberBundle.trivializationAt_continuousAlternatingMap_apply]
    exact congrArg (fun g : E [⋀^Fin 0]→L[𝕜] F ↦ g ![])
      (DifferentialForm.inCoordinates_fin_zero I F (f y)).symm⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun g := ⟨fun x ↦ constOfIsEmpty 𝕜 E (Fin 0) (g x), by
    intro x₀
    refine (contMDiffAt_section (F := E [⋀^Fin 0]→L[𝕜] F)
      (E := fun x : M ↦ TangentSpace I x [⋀^Fin 0]→L[𝕜] (Trivial M F x))
      (s := fun y ↦ constOfIsEmpty 𝕜 E (Fin 0) (g y)) x₀).mpr ?_
    refine ((constOfIsEmptyLIE 𝕜 E F
      (Fin 0)).toContinuousLinearEquiv.contDiff.contDiffAt.comp_contMDiffAt
      (g.contMDiff x₀)).congr_of_eventuallyEq ?_
    filter_upwards with y
    simp only [FiberBundle.trivializationAt_continuousAlternatingMap_apply]
    exact (DifferentialForm.inCoordinates_fin_zero I F _).trans rfl⟩
  left_inv f := ContMDiffSection.ext fun x ↦ ContinuousAlternatingMap.ext fun w ↦ by
    rw [Subsingleton.elim w (![] : Fin 0 → TangentSpace I x)]; rfl
  right_inv _ := rfl

@[simp] theorem DifferentialForm.zeroFormEquiv_apply (f : DifferentialForm (M := M) I F 0 n)
    (x : M) : DifferentialForm.zeroFormEquiv I F f x = f x ![] := rfl

@[simp] theorem DifferentialForm.zeroFormEquiv_symm_apply (g : C^n⟮I, M; 𝓘(𝕜, F), F⟯) (x : M) :
    (DifferentialForm.zeroFormEquiv I F (n := n)).symm g x = constOfIsEmpty 𝕜 E (Fin 0) (g x) :=
  rfl

variable {I F} in
/-- **A form read on vector fields is as regular as both**: `β (Z₁, …, Z_k)` is the `0`-form
`i(Z_k) ⋯ i(Z₁) β` (`DifferentialForm.zeroFormEquiv`). -/
theorem DifferentialForm.contMDiff_apply {k : ℕ} (β : DifferentialForm (M := M) I F k n)
    (Z : Fin k → Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiff I 𝓘(𝕜, F) n fun y => β y fun i => Z i y := by
  induction k with
  | zero => exact (DifferentialForm.zeroFormEquiv I F β).contMDiff.congr fun y =>
      congrArg (β y) (Subsingleton.elim _ _)
  | succ k ih => exact (ih (DifferentialForm.interiorProduct I (Z 0) β) (Fin.tail Z)).congr fun y =>
      (congrArg (β y) (Fin.cons_self_tail fun i => Z i y)).symm

/-- At degree `0` the exterior derivative is the manifold derivative: `(dσ)_x ![v] = T_x σ (v)`.
Only differentiability of the function at the one point is asked, so this holds with corners and
at every finite order. -/
theorem DifferentialForm.extDeriv_zeroForm_apply
    {σ : Π x : M, TangentSpace I x [⋀^Fin 0]→L[𝕜] Trivial M F x} {x : M}
    (hσ : MDifferentiableAt I 𝓘(𝕜, F) (fun y ↦ σ y ![]) x) (v : TangentSpace I x) :
    DifferentialForm.extDeriv I σ x ![v] = mfderiv I 𝓘(𝕜, F) (fun y ↦ σ y ![]) x v := by
  have hmem : extChartAt I x x ∈ range I :=
    extChartAt_target_subset_range x (mem_extChartAt_target x)
  have hchart : DifferentialForm.chartRepr I σ x =
      fun z ↦ constOfIsEmpty 𝕜 E (Fin 0)
        (writtenInExtChartAt I 𝓘(𝕜, F) x (fun y ↦ σ y ![]) z) := by
    funext z
    rw [DifferentialForm.chartRepr]
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, id_eq]
    exact DifferentialForm.inCoordinates_fin_zero I F _
  rw [DifferentialForm.extDeriv, FiberBundle.trivializationAt_continuousAlternatingMap_symm,
    DifferentialForm.extDerivChart, hchart,
    extDerivWithin_constOfIsEmpty _ (I.uniqueDiffOn _ hmem), hσ.mfderiv]
  simp only [ContinuousLinearMap.compContinuousAlternatingMap_coe,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_apply]
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_self]
  change (trivializationAt F (Trivial M F) x).symmL 𝕜 x
    (fderivWithin 𝕜 (writtenInExtChartAt I 𝓘(𝕜, F) x fun y ↦ σ y ![]) (range I)
      (extChartAt I x x) (ContinuousLinearMap.id 𝕜 E ((![v] : Fin 1 → TangentSpace I x) 0))) = _
  simp only [ContinuousLinearMap.coe_id', Matrix.cons_val_fin_one, Function.id_def,
    Trivial.fiberBundle_trivializationAt', Trivial.symmL_trivialization,
    ContinuousLinearMap.id_apply]
  rfl

/-- `d` of a `0`-form is the differential of the corresponding function. -/
theorem DifferentialForm.extDerivₗ_zeroForm_apply [IsManifold I (minSmoothness 𝕜 2) M]
    {m : ℕ∞ω} (hmn : m + 1 ≤ n) (f : DifferentialForm (M := M) I F 0 n) (x : M)
    (v : TangentSpace I x) :
    DifferentialForm.extDerivₗ I hmn f x ![v] =
      mfderiv I 𝓘(𝕜, F) (DifferentialForm.zeroFormEquiv I F f) x v :=
  DifferentialForm.extDeriv_zeroForm_apply I F
    ((DifferentialForm.zeroFormEquiv I F f).contMDiff.mdifferentiableAt
      (zero_lt_one.trans_le (le_add_self.trans hmn)).ne') v

/-- **`d f` of a `0`-form on the line reads `w₀ • f'`** (`DifferentialForm.extDerivₗ_zeroForm_apply`
on the model space `𝕜`), over any nontrivially normed field and any value space. -/
theorem DifferentialForm.extDerivₗ_zeroForm_line_apply {m : ℕ∞ω} (hmn : m + 1 ≤ n)
    (f : DifferentialForm (M := 𝕜) 𝓘(𝕜, 𝕜) F 0 n) (t : 𝕜) (w : Fin 1 → 𝕜) :
    DifferentialForm.extDerivₗ 𝓘(𝕜, 𝕜) (F := F) (k := 0) hmn f t w =
      w 0 • deriv (fun s => f s ![]) t :=
  (congrArg (DifferentialForm.extDerivₗ 𝓘(𝕜, 𝕜) (F := F) (k := 0) hmn f t)
      (funext fun i => (congrArg w (Fin.fin_one_eq_zero i)).trans
        (Matrix.cons_val_fin_one (w 0) ![] i).symm)).trans <|
    (DifferentialForm.extDerivₗ_zeroForm_apply 𝓘(𝕜, 𝕜) F hmn f t (w 0)).trans <|
    (congrArg (fun L : 𝕜 →L[𝕜] F => L (w 0)) mfderiv_eq_fderiv).trans <|
    (congrArg (fderiv 𝕜 (fun s => f s ![]) t) (mul_one (w 0)).symm).trans <|
    (fderiv 𝕜 (fun s => f s ![]) t).map_smul (w 0) 1

/-- **`d` of a function is its differential in the one-slot spelling**:
`d g = ofSubsingleton (T g)` (`DifferentialForm.extDerivₗ_zeroForm_apply` on every one-tuple). -/
theorem DifferentialForm.extDerivₗ_zeroFormEquiv_symm_apply [IsManifold I (minSmoothness 𝕜 2) M]
    {m : ℕ∞ω} (hmn : m + 1 ≤ n) (g : C^n⟮I, M; 𝓘(𝕜, F), F⟯) (x : M) :
    DifferentialForm.extDerivₗ I hmn ((DifferentialForm.zeroFormEquiv I F).symm g) x =
      ofSubsingleton 𝕜 E F (0 : Fin 1) (mfderiv I 𝓘(𝕜, F) g x : E →L[𝕜] F) :=
  ContinuousAlternatingMap.ext fun w =>
    (congrArg (DifferentialForm.extDerivₗ I hmn ((DifferentialForm.zeroFormEquiv I F).symm g) x)
      (funext fun i => (congrArg w (Subsingleton.elim (α := Fin 1) i 0)).trans
        (Matrix.cons_val_fin_one (w 0) _ i).symm)).trans
    ((DifferentialForm.extDerivₗ_zeroForm_apply I F hmn _ x (w 0)).trans
      (congrArg (fun f : C^n⟮I, M; 𝓘(𝕜, F), F⟯ => mfderiv I 𝓘(𝕜, F) f x (w 0))
        ((DifferentialForm.zeroFormEquiv I F).apply_symm_apply g)))

/-- **`d g` vanishes where `g` is locally constant**: its differential is that of a constant
(`DifferentialForm.extDerivₗ_zeroFormEquiv_symm_apply`, `Filter.EventuallyEq.mfderiv_eq`). -/
theorem DifferentialForm.extDerivₗ_zeroFormEquiv_symm_apply_eq_zero
    [IsManifold I (minSmoothness 𝕜 2) M] {m : ℕ∞ω} (hmn : m + 1 ≤ n) (g : C^n⟮I, M; 𝓘(𝕜, F), F⟯)
    {x : M} (h : ∀ᶠ y in nhds x, g y = g x) :
    DifferentialForm.extDerivₗ I hmn ((DifferentialForm.zeroFormEquiv I F).symm g) x = 0 :=
  (DifferentialForm.extDerivₗ_zeroFormEquiv_symm_apply I F hmn g x).trans
    (ContinuousAlternatingMap.ext fun v => DFunLike.congr_fun
      ((Filter.EventuallyEq.mfderiv_eq (I := I) (I' := 𝓘(𝕜, F)) (f₁ := ⇑g)
        (f := fun _ => g x) h).trans (mfderiv_const ..)) (v 0))

/-- `θ_X` of a `0`-form is the derivative of the corresponding function along `X`. -/
theorem DifferentialForm.lieDeriv_zeroForm_apply [IsManifold I (minSmoothness 𝕜 2) M]
    {m : ℕ∞ω} (hmn : m + 1 ≤ n) (X : Cₛ^n⟮I; E, (TangentSpace I : M → Type _)⟯)
    (f : DifferentialForm (M := M) I F 0 n) (x : M) :
    DifferentialForm.lieDeriv I hmn X 0 f x ![] =
      mfderiv I 𝓘(𝕜, F) (DifferentialForm.zeroFormEquiv I F f) x (X x) := by
  rw [← DifferentialForm.extDerivₗ_zeroForm_apply I F hmn f x (X x)]
  rfl

/-- **A closed `0`-form is locally constant**: `d f = 0` is `mfderiv f = 0`
(`DifferentialForm.extDerivₗ_zeroForm_apply`, `isLocallyConstant_of_mfderiv_eq_zero`), corners
included; on a preconnected manifold `f` is constant
(`IsLocallyConstant.apply_eq_of_preconnectedSpace`). -/
theorem DifferentialForm.isLocallyConstant_zeroFormEquiv_of_extDerivₗ_eq_zero
    [IsRCLikeNormedField 𝕜] [IsManifold I (minSmoothness 𝕜 2) M] {m : ℕ∞ω} (hmn : m + 1 ≤ n)
    {f : DifferentialForm (M := M) I F 0 n} (hf : DifferentialForm.extDerivₗ I hmn f = 0) :
    IsLocallyConstant (DifferentialForm.zeroFormEquiv I F f) :=
  isLocallyConstant_of_mfderiv_eq_zero
    ((DifferentialForm.zeroFormEquiv I F f).contMDiff.mdifferentiable
      (zero_lt_one.trans_le (le_add_self.trans hmn)).ne')
    fun x => ContinuousLinearMap.ext fun v =>
      (DifferentialForm.extDerivₗ_zeroForm_apply I F hmn f x v).symm.trans
        (congrArg (fun β : DifferentialForm (M := M) I F (0 + 1) m => β x ![v]) hf)

/-- **A closed compactly supported `0`-form on a noncompact preconnected manifold is `0`**
(`H⁰_c(M) = 0`), corners included: it is constant
(`DifferentialForm.isLocallyConstant_zeroFormEquiv_of_extDerivₗ_eq_zero`) and tends to `0` along
the cocompact filter (`HasCompactSupport.is_zero_at_infty`). The obstruction to integrated
conservation laws over a one-dimensional base, where the current is a `0`-form. -/
theorem DifferentialForm.eq_zero_of_extDerivₗ_eq_zero_of_hasCompactSupport [IsRCLikeNormedField 𝕜]
    [IsManifold I (minSmoothness 𝕜 2) M] [PreconnectedSpace M] [NoncompactSpace M] {m : ℕ∞ω}
    (hmn : m + 1 ≤ n) {f : DifferentialForm (M := M) I F 0 n}
    (hf : DifferentialForm.extDerivₗ I hmn f = 0)
    (hc : HasCompactSupport (DifferentialForm.zeroFormEquiv I F f)) : f = 0 :=
  (DifferentialForm.zeroFormEquiv I F).map_eq_zero_iff.1 <| ContMDiffMap.ext fun x ↦
    tendsto_nhds_unique tendsto_const_nhds (hc.is_zero_at_infty.congr fun y ↦
      (DifferentialForm.isLocallyConstant_zeroFormEquiv_of_extDerivₗ_eq_zero I F hmn
        hf).apply_eq_of_preconnectedSpace y x)

/-- **A closed `0`-form is constant along every differentiable curve** (mechanics without an
integral): `σ (γ b) = σ (γ a)` for `γ` from any normed space, the function `σ · ![]`
differentiable and `d σ = 0` at the points of `γ`, by the mean value theorem on `σ ∘ γ`
(`DifferentialForm.extDeriv_zeroForm_apply`, `is_const_of_fderiv_eq_zero`). No completeness of
`F`, no `C^2` family, no density integral, no regularity off the curve. -/
theorem DifferentialForm.apply_eq_apply_of_extDeriv_eq_zero [IsRCLikeNormedField 𝕜]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {σ : Π x : M, TangentSpace I x [⋀^Fin 0]→L[𝕜] Trivial M F x} {γ : E' → M}
    (hσ : ∀ t, MDifferentiableAt I 𝓘(𝕜, F) (fun y ↦ σ y ![]) (γ t))
    (hdσ : ∀ t, DifferentialForm.extDeriv I σ (γ t) = 0)
    (hγ : MDifferentiable 𝓘(𝕜, E') I γ) (a b : E') :
    (σ (γ b) ![] : F) = σ (γ a) ![] :=
  is_const_of_fderiv_eq_zero (f := (fun y ↦ σ y ![]) ∘ γ)
    (fun t ↦ mdifferentiableAt_iff_differentiableAt.1 ((hσ t).comp t (hγ t))) (fun t ↦ by
      rw [← mfderiv_eq_fderiv, mfderiv_comp t (hσ t) (hγ t)]
      exact ContinuousLinearMap.ext fun v ↦ by
        rw [ContinuousLinearMap.comp_apply, ← DifferentialForm.extDeriv_zeroForm_apply I F (hσ t),
          hdσ t]
        rfl) b a

section Pullback

variable {I F} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- **Pullback at degree `0` is composition**: `f^* g = g ∘ f`. -/
theorem DifferentialForm.zeroFormEquiv_pullbackₗ_apply {m p : ℕ∞ω} (hm : m ≤ ∞)
    (hmp : m + 1 ≤ p) (f : C^p⟮I, M; I', M'⟯) (g : DifferentialForm (M := M') I' F 0 m) (x : M) :
    DifferentialForm.zeroFormEquiv I F (DifferentialForm.pullbackₗ hm hmp f g) x =
      DifferentialForm.zeroFormEquiv I' F g (f x) :=
  congrArg (g (f x)) (Subsingleton.elim _ _)

end Pullback

end

/-! ### A `0`-form whose differential vanishes on the velocity of a real curve

`DifferentialForm.apply_eq_apply_of_extDeriv_eq_zero` above needs the whole differential to vanish
on the curve. Conservation laws in mechanics give less, `d f (ċ) = 0` on the velocity only
(`IsHamiltonianCurve`, Hamiltonian Noether); along a real curve that suffices, by the mean value
theorem on `ℝ`. Proved in DeSitterObservers for the relativistic particle and moved here. -/

public section

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (minSmoothness ℝ 2) M]

/-- **A `0`-form whose differential vanishes on the velocity of a curve is constant along it**:
`f ∘ c` has derivative `d f (ċ) = 0` (`DifferentialForm.extDerivₗ_zeroForm_apply`). -/
theorem DifferentialForm.apply_eq_apply_of_extDerivₗ_apply_eq_zero {m n : ℕ∞ω}
    (hmn : m + 1 ≤ n) (f : DifferentialForm (M := M) I ℝ 0 n) {c : ℝ → M}
    (hc : ∀ t, MDifferentiableAt 𝓘(ℝ) I c t)
    (h : ∀ t, DifferentialForm.extDerivₗ I hmn f (c t) ![mfderiv 𝓘(ℝ) I c t (1 : ℝ)] = 0)
    (a b : ℝ) : f (c a) ![] = f (c b) ![] := by
  have hn : n ≠ 0 := ((zero_lt_one.trans_le (le_add_self.trans hmn))).ne'
  have hd (t : ℝ) : HasDerivAt (fun s ↦ DifferentialForm.zeroFormEquiv I ℝ f (c s)) 0 t :=
    hasDerivAt_iff_hasFDerivAt.2 ((hasMFDerivAt_iff_hasFDerivAt.1
      ((((DifferentialForm.zeroFormEquiv I ℝ f).contMDiff (c t)).mdifferentiableAt
        hn).hasMFDerivAt.comp t (hc t).hasMFDerivAt)).congr_fderiv
      (ContinuousLinearMap.ext_ring (((DifferentialForm.extDerivₗ_zeroForm_apply I ℝ hmn f (c t)
        _).symm.trans (h t)).trans (smul_zero (1 : ℝ)).symm)))
  exact is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt) (fun t ↦ (hd t).deriv) a b

end
