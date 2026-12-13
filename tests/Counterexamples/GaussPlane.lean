/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import tests.Counterexamples.GeodesicSpray
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.VectorSpace
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The two connection hypotheses of the Gauss lemma

On the plane with metric `dx² + exp(2x) dy²`, the trivial connection has straight geodesics
but fails metric compatibility. Adding the single coefficient `Γʸₓᵧ = 1` makes the connection
metric and introduces torsion. We compute both exponentials from their spray equations.
-/

@[expose] public section

open Set Manifold Bundle CovariantDerivative PseudoRiemannian
open scoped Manifold ContDiff Topology

noncomputable section

namespace Counterexample.GaussPlane

local notation "P" => ℝ × ℝ
local notation "𝓟₀" => 𝓘(ℝ, P)
local notation "D" => trivialTangent ℝ P

/-- The diagonal metric with length scale `exp x` in the second coordinate. -/
def form (p : P) : P →L[ℝ] P →L[ℝ] ℝ :=
  let x := ContinuousLinearMap.fst ℝ ℝ ℝ
  let y := ContinuousLinearMap.snd ℝ ℝ ℝ
  x.smulRight x + Real.exp (2 * p.1) • y.smulRight y

/-- The metric evaluated in the global frame. -/
theorem form_apply (p u v : P) :
    form p u v = u.1 * v.1 + Real.exp (2 * p.1) * (u.2 * v.2) := rfl

/-- Smoothness of the coefficients at every order. -/
theorem contDiff_form (n : ℕ∞ω) : ContDiff ℝ n form := by
  have h {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (A B : F) :
      ContDiff ℝ n (fun p : P ↦ A + Real.exp (2 * p.1) • B) := by fun_prop
  exact h ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ))
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ))

/-- The induced metric on the tangent bundle. -/
local instance metric : ∀ p : P, PseudoInnerProductSpace ℝ (TangentSpace 𝓟₀ p) :=
  (ContMDiffPseudoRiemannianMetric.ofContDiff form
    (fun p u v ↦ by rw [form_apply, form_apply]; ring)
    (fun p u hu ↦ by
      have h := hu (1, 0)
      have k := hu (0, 1)
      simp [form_apply, Real.exp_ne_zero] at h k
      exact Prod.ext h k) (contDiff_form ∞)).toPseudoInnerProductSpace

/-- Smoothness as a metric on the manifold. -/
local instance regular (n : ℕ∞ω) :
    IsContMDiffPseudoRiemannianBundle 𝓟₀ n P (TangentSpace 𝓟₀ : P → Type _) :=
  (isContMDiffPseudoRiemannianBundle_iff_contDiff (g := form) (fun _ _ _ ↦ rfl)).2
    (contDiff_form n)

/-- The vertical part of the trivial spray vanishes. -/
theorem spray_flat (x u : P) : (D).geodesicSpray ⟨x, u⟩ = (u, (0 : P)) := by
  refine Prod.ext rfl ?_
  rw [snd_geodesicSpray]
  simp only [TangentBundle.symmL_model_space]
  exact (congrArg (fun L ↦ -(L u)) (trivialTangent_constField u x)).trans neg_zero

/-- The trivial exponential at zero is the identity on the whole plane. -/
theorem expAt_flat (u : P) : u ∈ (D).expDomainAt 0 ∧ (D).expAt 0 u = u := by
  let c : ℝ → TangentBundle 𝓟₀ P := fun t ↦ ⟨t • u, u⟩
  have h0 : c 0 = ⟨0, u⟩ := congrArg
    (fun x : P ↦ (⟨x, u⟩ : TangentBundle 𝓟₀ P)) (zero_smul ℝ u)
  have h1 : (c 1).proj = u := one_smul ℝ u
  refine And.imp_right (fun h ↦ h.trans h1) (expAt_of_hasDerivWithinAt (D) c h0 ?_)
  intro t _
  have hd : HasDerivAt (fun t : ℝ ↦ t • u) u t := by simpa using (hasDerivAt_id t).smul_const u
  exact ((hd.prodMk (hasDerivAt_const t u)).congr_deriv
    (spray_flat (t • u) u).symm).hasDerivWithinAt

/-- For the trivial connection the radial pairing at `(1,1)` with `(0,1)` changes from
one to `exp 2`. This drops only metric compatibility in `inner_mfderiv_expAt_radial`. -/
theorem flat_pairing :
    (D).torsion = 0 ∧ ((1, 1) : P) ∈ interior ((D).expDomainAt 0) ∧
    pseudoInner ℝ (mfderiv 𝓟₀ 𝓟₀ (fun u : P ↦ (D).expAt 0 u) (1, 1) (1, 1))
      (mfderiv 𝓟₀ 𝓟₀ (fun u : P ↦ (D).expAt 0 u) (1, 1) (0, 1)) = Real.exp 2 ∧
    pseudoInner ℝ (E := TangentSpace 𝓟₀ (0 : P)) (1, 1) (0, 1) = 1 := by
  have he : (fun u : P ↦ (D).expAt 0 u) = id := funext fun u ↦ (expAt_flat u).2
  refine ⟨torsion_trivialTangent_eq_zero, (D).isOpen_expDomainAt 0 |>.interior_eq.symm ▸
    (expAt_flat _).1, ?_, ?_⟩
  · let f : P → P := fun u ↦ (D).expAt 0 u
    suffices form (f (1, 1)) (mfderiv 𝓟₀ 𝓟₀ f (1, 1) (1, 1))
        (mfderiv 𝓟₀ 𝓟₀ f (1, 1) (0, 1)) = Real.exp 2 from this
    have hf : f = id := he
    rw [hf, mfderiv_id]
    suffices form (1, 1) (1, 1) (0, 1) = Real.exp 2 from this
    norm_num [form_apply]
  · suffices form 0 (1, 1) (0, 1) = 1 from this
    norm_num [form_apply]

/-- Metric compatibility fails by applying the Gauss lemma to `flat_pairing`. -/
theorem not_isPseudoMetricCompatible : ¬ (D).IsPseudoMetricCompatible := by
  intro h
  obtain ⟨ht, hi, he, hr⟩ := flat_pairing
  have hl : (D).IsPseudoLeviCivitaConnection := ⟨h, ht⟩
  have hbad := hl.inner_mfderiv_expAt_radial hi (0, 1)
  rw [he, hr] at hbad
  exact (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2)).ne hbad.symm

/-- The added tensor in the order section, differentiating vector. -/
def A : P →L[ℝ] P →L[ℝ] P :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
    ((0, 1) : P))

/-- The sole coefficient is `Γʸₓᵧ = 1`. -/
theorem A_apply (z u : P) : A z u = (0, z.2 * u.1) := by
  simp [A]

/-- The connection in which `∂ₓ` and `exp(-x) ∂ᵧ` are parallel. -/
def connection : CovariantDerivative 𝓟₀ P (TangentSpace 𝓟₀ : P → Type _) :=
  (D).addOneForm (fun _ ↦ A)

/-- A constant connection tensor is smooth. -/
local instance smooth (n : ℕ∞ω) : ContMDiffCovariantDerivative connection n :=
  ContMDiffCovariantDerivative.addOneForm (D)
    ((contMDiff_tensor_iff_contDiff (f := fun _ ↦ A)).mpr contDiff_const)

/-- Coordinate formula for the covariant derivative. -/
theorem connection_apply (σ : ∀ x : P, TangentSpace 𝓟₀ x) (x u : P) :
    connection σ x u = fderiv ℝ (fun y ↦ (σ y : P)) x u + A (σ x) u := by
  exact (trivialTangent_addOneForm_const_apply A σ x u).trans
    (congrArg (fun z : P ↦ z + A (σ x) u) (trivialTangent_apply σ x u))

/-- The two connection terms cancel exactly the derivative of the warp factor. -/
theorem compatible : connection.IsPseudoMetricCompatible := by
  rw [isPseudoMetricCompatible_iff]
  intro x X σ τ _ hσ hτ
  let s : P → P := fun y ↦ σ y
  let t : P → P := fun y ↦ τ y
  let u : P := X x
  have hs : DifferentiableAt ℝ s x := TangentBundle.mdifferentiableAt_section_model_space_iff.mp hσ
  have ht : DifferentiableAt ℝ t x := TangentBundle.mdifferentiableAt_section_model_space_iff.mp hτ
  have h₁ := ((hasFDerivAt_fst (𝕜 := ℝ)).comp x hs.hasFDerivAt).mul
    ((hasFDerivAt_fst (𝕜 := ℝ)).comp x ht.hasFDerivAt)
  have h₂ := ((hasFDerivAt_snd (𝕜 := ℝ)).comp x hs.hasFDerivAt).mul
    ((hasFDerivAt_snd (𝕜 := ℝ)).comp x ht.hasFDerivAt)
  have he := ((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).const_mul 2).exp
  have hd := h₁.add (he.mul h₂)
  suffices fderiv ℝ (fun p ↦ form p (s p) (t p)) x u =
      form x (connection σ x u) (t x) + form x (s x) (connection τ x u) by
    rw [mvfderiv_eq_fderiv]
    exact this
  refine (DFunLike.congr_fun hd.fderiv u).trans ?_
  rw [connection_apply, connection_apply, form_apply, form_apply]
  have aux (z w dz dw : P) :
      z.1 * dw.1 + w.1 * dz.1 + (Real.exp (2 * x.1) * (z.2 * dw.2 + w.2 * dz.2) +
        z.2 * w.2 * (Real.exp (2 * x.1) * (2 * u.1))) =
      form x (dz + A z u) w + form x z (dw + A w u) := by
    simp [form_apply, A_apply]
    ring
  exact aux (s x) (t x) (fderiv ℝ s x u) (fderiv ℝ t x u)

/-- Spray of the metric connection in the global frame. -/
theorem spray (x u : P) : connection.geodesicSpray ⟨x, u⟩ = (u, -A u u) := by
  refine Prod.ext rfl ?_
  rw [snd_geodesicSpray]
  simp only [TangentBundle.symmL_model_space]
  exact congrArg Neg.neg (trivialTangent_addOneForm_const_constField A u x u)

/-- Integral of the vertical velocity factor, including zero horizontal speed. -/
def factor (a t : ℝ) : ℝ := if a = 0 then t else (1 - Real.exp (-(t * a))) / a

/-- The factor recovers the exponential decay of the vertical velocity. -/
theorem hasDerivAt_factor (a t : ℝ) : HasDerivAt (factor a) (Real.exp (-(t * a))) t := by
  unfold factor
  by_cases ha : a = 0
  · subst a
    simpa using hasDerivAt_id' t
  simp only [ha, ↓reduceIte]
  refine (((((hasDerivAt_id' t).mul_const a).neg.exp).const_sub 1).div_const a).congr_deriv ?_
  simp only [Pi.neg_apply]
  field_simp

/-- The exponential is defined everywhere, including the vertical axis. -/
theorem expAt_connection (a b : ℝ) :
    (a, b) ∈ connection.expDomainAt 0 ∧
    connection.expAt 0 (a, b) = (a, b * factor a 1) := by
  let f : ℝ → P := fun t ↦ (t * a, b * factor a t)
  let g : ℝ → P := fun t ↦ (a, b * Real.exp (-(t * a)))
  let c : ℝ → TangentBundle 𝓟₀ P := fun t ↦ ⟨f t, g t⟩
  have hf : f 0 = 0 := by ext <;> simp [f, factor]
  have hg : g 0 = (a, b) := by simp [g]
  have h0 : c 0 = ⟨0, (a, b)⟩ :=
    congrArg₂ (fun x u : P ↦ (⟨x, u⟩ : TangentBundle 𝓟₀ P)) hf hg
  have h1 : (c 1).proj = (a, b * factor a 1) := Prod.ext (one_mul a) rfl
  refine And.imp_right (fun h ↦ h.trans h1) (expAt_of_hasDerivWithinAt connection c h0 ?_)
  intro t _
  have hx : HasDerivAt (fun t ↦ t * a) a t := by simpa using (hasDerivAt_id' t).mul_const a
  have hdf : HasDerivAt f (g t) t := hx.prodMk ((hasDerivAt_factor a t).const_mul b)
  have hdg : HasDerivAt g (-A (g t) (g t)) t := by
    refine ((hasDerivAt_const t a).prodMk (hx.neg.exp.const_mul b)).congr_deriv ?_
    simp [g, A_apply, mul_assoc]
  exact ((hdf.prodMk hdg).congr_deriv (spray (f t) (g t)).symm).hasDerivWithinAt

/-- Reflection of horizontal speed reverses the order of the velocity factors. -/
theorem factor_neg (a : ℝ) : factor a 1 = Real.exp (-a) * factor (-a) 1 := by
  by_cases ha : a = 0
  · simp [ha]
  simp [factor, ha, Real.exp_neg]
  field_simp
  ring

/-- At horizontal speed zero the reflection identity determines the derivative uniquely. -/
theorem derivative_factor {d : ℝ} (hd : HasDerivAt (fun a ↦ factor a 1) d 0) : d = -1 / 2 := by
  have hn := (hasDerivAt_id' (0 : ℝ)).neg
  have hd' : HasDerivAt (fun a ↦ factor a 1) d (-0) := by simpa
  have h := hn.exp.mul (hd'.comp 0 hn)
  have he := hd.unique (h.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun a ↦ factor_neg a))
  simp [factor] at he
  linarith

/-- At unit vertical velocity the derivative fixes the radial vector. Its horizontal
column has vertical component minus one half. -/
theorem columns :
    let f : P → P := fun u ↦ connection.expAt 0 u
    fderiv ℝ f (0, 1) (0, 1) = ((0, 1) : P) ∧ (fderiv ℝ f (0, 1) (1, 0)).2 = -1 / 2 := by
  intro f
  have hi : ((0, 1) : P) ∈ interior (connection.expDomainAt 0) := by
    rw [(connection.isOpen_expDomainAt 0).interior_eq]
    exact (expAt_connection 0 1).1
  have hd : DifferentiableAt ℝ f (0, 1) := mdifferentiableAt_iff_differentiableAt.mp
    ((connection.contMDiffAt_expAt (n := 1) le_rfl hi).mdifferentiableAt one_ne_zero)
  constructor
  · have hy := (hasDerivAt_const (1 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id' (1 : ℝ))
    refine (hd.hasFDerivAt.comp_hasDerivAt 1 hy).unique (hy.congr_of_eventuallyEq ?_)
    exact Filter.Eventually.of_forall fun t ↦
      (expAt_connection 0 t).2.trans (by simp [factor])
  · have hx := (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (1 : ℝ))
    apply derivative_factor
    have hd' := (hasFDerivAt_snd (𝕜 := ℝ)).comp (0, 1) hd.hasFDerivAt
    refine (hd'.comp_hasDerivAt 0 hx).congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun a ↦
      ((congrArg Prod.snd (expAt_connection a 1).2).trans (one_mul _)).symm

/-- Dropping torsion-freeness alone in the Gauss lemma gives minus one half versus zero. -/
theorem torsion_pairing :
    connection.IsPseudoMetricCompatible ∧ ((0, 1) : P) ∈ interior (connection.expDomainAt 0) ∧
    pseudoInner ℝ (mfderiv 𝓟₀ 𝓟₀ (fun u : P ↦ connection.expAt 0 u) (0, 1) (0, 1))
      (mfderiv 𝓟₀ 𝓟₀ (fun u : P ↦ connection.expAt 0 u) (0, 1) (1, 0)) = -1 / 2 ∧
    pseudoInner ℝ (E := TangentSpace 𝓟₀ (0 : P)) (0, 1) (1, 0) = 0 := by
  refine ⟨compatible, ?_, ?_, ?_⟩
  · rw [(connection.isOpen_expDomainAt 0).interior_eq]
    exact (expAt_connection 0 1).1
  · let f : P → P := fun u ↦ connection.expAt 0 u
    rw [mfderiv_eq_fderiv]
    suffices form (f (0, 1)) (fderiv ℝ f (0, 1) (0, 1)) (fderiv ℝ f (0, 1) (1, 0)) =
        -1 / 2 from this
    have he : f (0, 1) = (0, 1) := (expAt_connection 0 1).2.trans (by simp [factor])
    obtain ⟨hy, hx⟩ := columns
    rw [he, hy, form_apply, hx]
    norm_num
  · suffices form 0 (0, 1) (1, 0) = 0 from this
    norm_num [form_apply]

/-- The metric connection has nonzero torsion. -/
theorem torsion_ne_zero : connection.torsion ≠ 0 := by
  intro ht
  obtain ⟨h, hi, he, hr⟩ := torsion_pairing
  have hl : connection.IsPseudoLeviCivitaConnection := ⟨h, ht⟩
  have hbad := hl.inner_mfderiv_expAt_radial hi (1, 0)
  rw [he, hr] at hbad
  norm_num at hbad

end Counterexample.GaussPlane
