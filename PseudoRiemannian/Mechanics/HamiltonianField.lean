/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import PseudoRiemannian.Mechanics.Hamiltonian
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.Diffeomorph.Group

/-!
# The Hamiltonian vector field

A `2`-form `Ω` is a `C^m` bundle morphism `Ω♭ : TM → T*M`, `x ↦ Ω_x(·, ·)`
(`DifferentialForm.flat`), and `DifferentialForm.IsStronglyNondegenerate` says that it is
invertible on every fibre. It is then an isomorphism of bundles, so `X ↦ i(X) Ω` is a linear
equivalence from vector fields onto one-forms over the `C^m` functions, and `X_f = (Ω♭)⁻¹ (d f)` is
the unique solution of Hamilton's equation `DifferentialForm.IsHamiltonian`, which stays the general
relation. Maps act: a map with `φ^* Ω' = Ω` carries `X_{φ^* f'}` to `X'_{f'}` at every point where
`T φ` is onto, and the diffeomorphisms preserving `Ω` form a group, which carries `X_f` to
`X_{f ∘ Φ⁻¹}`.

## Main definitions

* `DifferentialForm.IsStronglyNondegenerate.flatEquiv`: `X ↦ i(X) Ω`, linear over the functions.
* `DifferentialForm.IsStronglyNondegenerate.hamiltonianVectorField`: `f ↦ X_f`, `𝕜`-linear.
* `DifferentialForm.symplectomorphismGroup`: the `C^n` diffeomorphisms with `Φ^* Ω = Ω`, `n ≠ 0`.

## Main statements

* `DifferentialForm.IsStronglyNondegenerate.isHamiltonian_iff`: `i(X) Ω = d f ↔ X = X_f`.
* `DifferentialForm.IsNondegenerate.isStronglyNondegenerate`,
  `DifferentialForm.existsUnique_isHamiltonian_of_isNondegenerate`: in finite dimension over a
  complete field, nondegenerate is strongly nondegenerate, and `X_f` exists and is unique.
* `DifferentialForm.IsStronglyNondegenerate.pullback`: strong nondegeneracy pulls back along maps
  with invertible differentials.
* `DifferentialForm.IsStronglyNondegenerate.mfderiv_hamiltonianVectorField_pullback`:
  `T φ (X_{φ^* f'}) = X'_{f'} ∘ φ` at a point where `T φ` is onto.
* `DifferentialForm.mfderiv_hamiltonianVectorField_of_mem_symplectomorphismGroup`: a
  symplectomorphism carries `X_f` to `X_{f ∘ Φ⁻¹}`.

## Conventions

McDuff–Salamon's `i(X_f) Ω = d f`. Arnold's `I` (§37) pairs a vector in the second slot,
`ω¹_ξ(η) = ω²(η, ξ)`, so for the same form his `I dH` is `-X_H`.

## References

* N. Bourbaki, *Variétés différentielles et analytiques. Fascicule de résultats*, 7.2.3, 7.4.2.
* S. Lang, *Differential and Riemannian Manifolds*, Springer (1995), V, §6, Proposition 6.1.
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd edition, Oxford University
  Press (2017), §3.1, (3.1.2).
* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd edition, Springer (1989), §37.

## Tags

Hamiltonian vector field, musical isomorphism, symplectomorphism
-/

@[expose] public section

open Bundle Function Module
open scoped Manifold ContDiff
open ContinuousAlternatingMap

noncomputable section

namespace DifferentialForm

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {HM : Type*} [TopologicalSpace HM] {I : ModelWithCorners 𝕜 E HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I 1 M]
  {m n : ℕ∞ω} {Ω : DifferentialForm (M := M) I 𝕜 2 m}

section Flat

variable [CompleteSpace E]

/-- **`Ω♭`, the musical isomorphism** of a strongly nondegenerate `2`-form: `X ↦ i(X) Ω` from `C^m`
vector fields onto `C^m` one-forms, linear over the `C^m` functions. It is the bundle isomorphism
`ContMDiffSection.clmApplyEquiv` at `Ω♭` (Lang, V, Proposition 6.1). -/
def IsStronglyNondegenerate.flatEquiv (hΩ : IsStronglyNondegenerate I Ω) :
    Cₛ^m⟮I; E, (TangentSpace I : M → Type _)⟯ ≃ₗ[C^m⟮I, M; 𝕜⟯]
      DifferentialForm (M := M) I 𝕜 1 m :=
  ContMDiffSection.clmApplyEquiv (DifferentialForm.flat I Ω) hΩ

@[simp] theorem IsStronglyNondegenerate.flatEquiv_apply (hΩ : IsStronglyNondegenerate I Ω)
    (X : Cₛ^m⟮I; E, (TangentSpace I : M → Type _)⟯) : hΩ.flatEquiv X = interiorProduct I X Ω :=
  rfl

theorem IsStronglyNondegenerate.flatEquiv_symm_apply (hΩ : IsStronglyNondegenerate I Ω)
    (α : DifferentialForm (M := M) I 𝕜 1 m) (x : M) :
    hΩ.flatEquiv.symm α x = (curryLeft (E := E) (F := 𝕜) (Ω x)).inverse (α x) :=
  rfl

variable [IsManifold I (minSmoothness 𝕜 2) M]

/-- **The Hamiltonian vector field** `X_f = (Ω♭)⁻¹ (d f)`, linear in `f`. -/
def IsStronglyNondegenerate.hamiltonianVectorField (hΩ : IsStronglyNondegenerate I Ω)
    (hmn : m + 1 ≤ n) :
    DifferentialForm (M := M) I 𝕜 0 n →ₗ[𝕜] Cₛ^m⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  hΩ.flatEquiv.symm.toLinearMap.restrictScalars 𝕜 ∘ₗ extDerivₗ I hmn

theorem IsStronglyNondegenerate.isHamiltonian_hamiltonianVectorField
    (hΩ : IsStronglyNondegenerate I Ω) (hmn : m + 1 ≤ n) (f : DifferentialForm (M := M) I 𝕜 0 n) :
    IsHamiltonian I hmn Ω (hΩ.hamiltonianVectorField hmn f) f :=
  hΩ.flatEquiv.apply_symm_apply (extDerivₗ I hmn f)

/-- `X_f` is the unique solution of Hamilton's equation; `IsHamiltonian` stays the general
relation. -/
theorem IsStronglyNondegenerate.isHamiltonian_iff (hΩ : IsStronglyNondegenerate I Ω)
    (hmn : m + 1 ≤ n) {X : Cₛ^m⟮I; E, (TangentSpace I : M → Type _)⟯}
    {f : DifferentialForm (M := M) I 𝕜 0 n} :
    IsHamiltonian I hmn Ω X f ↔ X = hΩ.hamiltonianVectorField hmn f :=
  ⟨fun h ↦ IsHamiltonian.unique I (IsStronglyNondegenerate.isNondegenerate (I := I) hΩ) h
      (hΩ.isHamiltonian_hamiltonianVectorField hmn f),
    fun h ↦ h ▸ hΩ.isHamiltonian_hamiltonianVectorField hmn f⟩

end Flat

section FiniteDimensional

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E]

/-- In finite dimension over a complete field, nondegenerate is strongly nondegenerate: `Ω♭_x` is
an injective map between spaces of the same dimension. -/
theorem IsNondegenerate.isStronglyNondegenerate (h : IsNondegenerate I Ω) :
    IsStronglyNondegenerate I Ω := by
  intro x
  let e := LinearMap.toContinuousLinearMap.trans
    (ofSubsingletonLIE (𝕜 := 𝕜) (E := E) (F := 𝕜) (0 : Fin 1)).toLinearEquiv
  have : FiniteDimensional 𝕜 (E [⋀^Fin 1]→L[𝕜] 𝕜) := e.finiteDimensional
  have hinj := (isNondegenerate_iff I Ω).1 h x
  exact ⟨(LinearEquiv.ofBijective (curryLeft (E := E) (F := 𝕜) (Ω x)).toLinearMap
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (e.finrank_eq.symm.trans Subspace.dual_finrank_eq).symm
        (f := (curryLeft (E := E) (F := 𝕜) (Ω x)).toLinearMap)).1 hinj⟩).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun _ ↦ rfl⟩

/-- **Hamilton's equation in finite dimension**: over a complete field, for a nondegenerate
`2`-form and a `C^n` function `f`, the equation `i(X) Ω = d f` has exactly one `C^m` solution. -/
theorem existsUnique_isHamiltonian_of_isNondegenerate [IsManifold I (minSmoothness 𝕜 2) M]
    (hnd : IsNondegenerate I Ω) (hmn : m + 1 ≤ n) (f : DifferentialForm (M := M) I 𝕜 0 n) :
    ∃! X : Cₛ^m⟮I; E, (TangentSpace I : M → Type _)⟯, IsHamiltonian I hmn Ω X f := by
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  exact ⟨_, hnd.isStronglyNondegenerate.isHamiltonian_hamiltonianVectorField hmn f,
    fun _ hY ↦ (hnd.isStronglyNondegenerate.isHamiltonian_iff hmn).1 hY⟩

end FiniteDimensional

section Maps

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M'] {p : ℕ∞ω}

/-- Strong nondegeneracy pulls back along a map with invertible differentials:
`(φ^* Ω')♭_x = (T_x φ)^* ∘ Ω'♭_{φ x} ∘ T_x φ`. -/
theorem IsStronglyNondegenerate.pullback (hm : m ≤ ∞) (hmp : m + 1 ≤ p)
    {Ω' : DifferentialForm (M := M') I' 𝕜 2 m} (hΩ' : IsStronglyNondegenerate I' Ω')
    (φ : C^p⟮I, M; I', M'⟯) (hφ : ∀ x, (mfderiv I I' φ x).IsInvertible) :
    IsStronglyNondegenerate I (pullbackₗ hm hmp φ Ω') := fun x ↦ by
  have hc : curryLeft (E := E) (F := 𝕜) (pullbackₗ hm hmp φ Ω' x) =
      compContinuousLinearMapCLM (mfderiv I I' φ x : E →L[𝕜] E') ∘L
        curryLeft (E := E') (F := 𝕜) (Ω' (φ x)) ∘L (mfderiv I I' φ x : E →L[𝕜] E') :=
    ContinuousLinearMap.ext fun v ↦ curryLeft_compContinuousLinearMap (𝕜 := 𝕜) (E := E)
      (F := E') (G := 𝕜) (Ω' (φ x)) (mfderiv I I' φ x) v
  rw [hc]
  refine ContinuousLinearMap.IsInvertible.comp (ContinuousLinearMap.IsInvertible.of_inverse
      (g := compContinuousLinearMapCLM ((mfderiv I I' φ x).inverse : E' →L[𝕜] E)) ?_ ?_)
    ((hΩ' (φ x)).comp (hφ x))
  · exact ContinuousLinearMap.ext fun β ↦ ContinuousAlternatingMap.ext fun v ↦
      congrArg β (funext fun i ↦ (hφ x).inverse_apply_self (v i))
  · exact ContinuousLinearMap.ext fun α ↦ ContinuousAlternatingMap.ext fun w ↦
      congrArg α (funext fun i ↦ (hφ x).self_apply_inverse (w i))

variable [CompleteSpace E] [CompleteSpace E'] [IsManifold I (minSmoothness 𝕜 2) M]
  [IsManifold I' (minSmoothness 𝕜 2) M']

/-- **`X_f` is natural**: if `φ^* Ω' = Ω`, then `T φ (X_{φ^* f'}) = X'_{f'} ∘ φ` at every point
where `T φ` is onto (McDuff–Salamon, Proposition 3.1.10 for symplectomorphisms). At `x` it tests
`Ω'_{φ x}(T φ X, ·)` on the range of `T φ` and concludes by injectivity of `Ω'♭_{φ x}`. -/
theorem IsStronglyNondegenerate.mfderiv_hamiltonianVectorField_pullback
    (hmn : m + 1 ≤ n) (hm : m ≤ ∞) (hmp : m + 1 ≤ p) (hn : n ≤ ∞) (hnp : n + 1 ≤ p)
    (φ : C^p⟮I, M; I', M'⟯) {x : M} (hφ : Surjective (mfderiv I I' φ x))
    {Ω' : DifferentialForm (M := M') I' 𝕜 2 m} (hΩ : IsStronglyNondegenerate I Ω)
    (hΩ' : IsStronglyNondegenerate I' Ω') (hrel : pullbackₗ hm hmp φ Ω' = Ω)
    (f' : DifferentialForm (M := M') I' 𝕜 0 n) :
    mfderiv I I' φ x (hΩ.hamiltonianVectorField hmn (pullbackₗ hn hnp φ f') x) =
      hΩ'.hamiltonianVectorField hmn f' (φ x) := by
  set X := hΩ.hamiltonianVectorField hmn (pullbackₗ hn hnp φ f')
  set X' := hΩ'.hamiltonianVectorField hmn f'
  have h₁ : interiorProduct I X Ω = extDerivₗ I hmn (pullbackₗ hn hnp φ f') :=
    hΩ.isHamiltonian_hamiltonianVectorField hmn _
  have h₂ : interiorProduct I' X' Ω' = extDerivₗ I' hmn f' :=
    hΩ'.isHamiltonian_hamiltonianVectorField hmn f'
  refine (hΩ' (φ x)).injective (ContinuousAlternatingMap.ext fun w' ↦ ?_)
  obtain ⟨w, hw⟩ := hφ (w' 0)
  have hw' : w' = fun i ↦ mfderiv I I' φ x (![w] i) :=
    funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; exact hw.symm
  have hv : Matrix.vecCons (mfderiv I I' φ x (X x)) (fun i ↦ mfderiv I I' φ x (![w] i)) =
      fun i ↦ mfderiv I I' φ x (Matrix.vecCons (X x) ![w] i) :=
    funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
  rw [hw']
  calc curryLeft (E := E') (F := 𝕜) (Ω' (φ x)) (mfderiv I I' φ x (X x))
        (fun i ↦ mfderiv I I' φ x (![w] i))
      = pullbackₗ hm hmp φ Ω' x (Matrix.vecCons (X x) ![w]) := congrArg (Ω' (φ x)) hv
    _ = interiorProduct I X Ω x ![w] :=
      congrArg (fun σ : DifferentialForm (M := M) I 𝕜 2 m ↦ σ x (Matrix.vecCons (X x) ![w])) hrel
    _ = extDerivₗ I' hmn f' (φ x) (fun i ↦ mfderiv I I' φ x (![w] i)) :=
      congrArg (fun α : DifferentialForm (M := M) I 𝕜 1 m ↦ α x ![w])
        (h₁.trans (extDerivₗ_pullbackₗ_zeroForm hmn hn hnp φ f'))
    _ = curryLeft (E := E') (F := 𝕜) (Ω' (φ x)) (X' (φ x)) (fun i ↦ mfderiv I I' φ x (![w] i)) :=
      (congrArg (fun α : DifferentialForm (M := M') I' 𝕜 1 m ↦
        α (φ x) (fun i ↦ mfderiv I I' φ x (![w] i))) h₂).symm

end Maps

section Group

variable (Ω) in
/-- **The symplectomorphism group** `Symp(M, Ω)` (McDuff–Salamon, (3.1.2)): the `C^n`
diffeomorphisms `Φ` with `Φ^* Ω = Ω`, a subgroup of the diffeomorphism group, after
`PseudoRiemannian.isometryGroup`. For `n ≠ 0` the inverse preserves `Ω` by the chain rule, so one
condition is asked; a diffeomorphism of class `0` is only a homeomorphism. -/
def symplectomorphismGroup (hn : n ≠ 0) : Subgroup (M ≃ₘ^n⟮I, I⟯ M) where
  carrier := {Φ | DifferentialForm.pullback I I Φ ⇑Ω = ⇑Ω}
  mul_mem' {Φ Ψ} (hΦ : DifferentialForm.pullback I I Φ ⇑Ω = ⇑Ω)
      (hΨ : DifferentialForm.pullback I I Ψ ⇑Ω = ⇑Ω) := by
    rw [Set.mem_ofPred_eq]
    funext x
    rw [Diffeomorph.coe_mul, DifferentialForm.pullback_comp (x := x)
      (Φ.contMDiffAt.mdifferentiableAt hn) (Ψ.contMDiffAt.mdifferentiableAt hn), hΦ]
    exact congrFun hΨ x
  one_mem' := by
    rw [Set.mem_ofPred_eq, Diffeomorph.coe_one, DifferentialForm.pullback_id]
  inv_mem' {Φ} (hΦ : DifferentialForm.pullback I I Φ ⇑Ω = ⇑Ω) := by
    rw [Set.mem_ofPred_eq, Diffeomorph.inv_def]
    funext y
    have hc := DifferentialForm.pullback_comp (x := y) (Φ.contMDiffAt.mdifferentiableAt hn)
      (Φ.symm.contMDiffAt.mdifferentiableAt hn) ⇑Ω
    rw [hΦ, (funext Φ.apply_symm_apply : (Φ ∘ Φ.symm : M → M) = id),
      DifferentialForm.pullback_id] at hc
    exact hc.symm

theorem mem_symplectomorphismGroup_iff (hn : n ≠ 0) {Φ : M ≃ₘ^n⟮I, I⟯ M} :
    Φ ∈ symplectomorphismGroup Ω hn ↔ DifferentialForm.pullback I I Φ ⇑Ω = ⇑Ω :=
  Iff.rfl

variable [CompleteSpace E] [IsManifold I (minSmoothness 𝕜 2) M]

/-- A symplectomorphism carries `X_f` to `X_{f ∘ Φ⁻¹}`. -/
theorem mfderiv_hamiltonianVectorField_of_mem_symplectomorphismGroup {p : ℕ∞ω} (hp : p ≠ 0)
    {Φ : M ≃ₘ^p⟮I, I⟯ M} (hΦ : Φ ∈ symplectomorphismGroup Ω hp) (hΩ : IsStronglyNondegenerate I Ω)
    (hmn : m + 1 ≤ n) (hn : n ≤ ∞) (hnp : n + 1 ≤ p) (f : DifferentialForm (M := M) I 𝕜 0 n)
    (x : M) :
    mfderiv I I Φ x (hΩ.hamiltonianVectorField hmn f x) =
      hΩ.hamiltonianVectorField hmn (pullbackₗ hn hnp (Φ.symm : C^p⟮I, M; I, M⟯) f) (Φ x) := by
  have hf : pullbackₗ hn hnp (Φ : C^p⟮I, M; I, M⟯)
      (pullbackₗ hn hnp (Φ.symm : C^p⟮I, M; I, M⟯) f) = f :=
    (zeroFormEquiv I 𝕜).injective (ContMDiffMap.ext fun y ↦ by
      rw [zeroFormEquiv_pullbackₗ_apply, zeroFormEquiv_pullbackₗ_apply]
      exact congrArg _ (Φ.symm_apply_apply y))
  have h := hΩ.mfderiv_hamiltonianVectorField_pullback hmn ((le_self_add.trans hmn).trans hn)
    (hmn.trans (le_self_add.trans hnp)) hn hnp (Φ : C^p⟮I, M; I, M⟯) (x := x)
    (Φ.isInvertible_mfderiv hp).surjective hΩ
    (ContMDiffSection.ext fun y ↦ congrFun ((mem_symplectomorphismGroup_iff hp).1 hΦ) y)
    (pullbackₗ hn hnp (Φ.symm : C^p⟮I, M; I, M⟯) f)
  rw [hf] at h
  exact h

end Group

end DifferentialForm
