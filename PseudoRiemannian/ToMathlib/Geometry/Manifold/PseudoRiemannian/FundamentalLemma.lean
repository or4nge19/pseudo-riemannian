/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.DivergenceIntegrals
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.DifferentialForm.DensityFundamentalLemma

/-!
# The fundamental lemma for symmetric two-tensors

noether's integral fundamental lemma
(`Manifold.eq_zero_of_forall_densityIntegral_volumeDensity_eq_zero`) recovers a continuous
function from its integrals against test functions. The variation of a metric is a symmetric
two-tensor, so an action principle needs the tensor form: a continuous symmetric field of bilinear
forms `S` is determined by the integrals `∫ ⟨h, S⟩_g dvol_g` against
the compactly supported symmetric fields `h` of class `C^n`, in every signature.

* `PseudoInnerProductSpace.metricInner_smulRight_innerSL`: `⟨v♭ ⊗ v♭, S⟩_g = S(v, v)`.
* `PseudoRiemannian.eq_of_forall_densityIntegral_metricInner_mul_volumeDensity_eq`: **two
  continuous symmetric fields with the same integrals against every test field agree**, and
  `eq_zero_of_forall_densityIntegral_metricInner_mul_volumeDensity_eq_zero`.

**Route.** At `x₀` and `v`, a global `C^n` vector field `X` with `X x₀ = v`
(`FiberBundle.extend` cut off by a bump, `ContMDiffOn.exists_contMDiff_section_eq_nhds`) gives the
test fields `χ X♭ ⊗ X♭`, whose pairing with `S` is `χ S(X, X)`; noether's lemma kills `S(X, X)`, so
`S(v, v) = 0`, and polarization (symmetry of `S`) gives `S x₀ = 0`.

**Hypotheses.**
* `S` (or `A`, `B`) symmetric: FORCED (an antisymmetric continuous `S ≠ 0` pairs to zero with every
  symmetric `h`, `metricInner_eq_zero_of_symm_of_antisymm`).
* `S` continuous: FORCED (`S` nonzero at one point only: every integral vanishes).
* `T2Space M`: ROUTE (noether's continuous fundamental lemma and integrability criterion, and the
  bump-function extension of a tangent vector).
* The metric of class `C^n`: ROUTE (it makes the test fields `X♭ ⊗ X♭` of class `C^n`).
* `IsManifold I (n + 1) M`, `n : ℕ`: ROUTE (the tangent bundle is of class `C^n`,
  `TangentBundle.contMDiffVectorBundle`, so `v` extends to a `C^n` field; bump functions are `C^n`
  already at class `n`, `SmoothBumpFunction.contMDiff_of_le`). `IsManifold I 1 M`, which it implies,
  is stated for elaboration: it gives the tangent bundle the topology the metric's binder needs.
-/

open Bundle Set Filter Module PseudoInnerProductSpace
open scoped Manifold Topology ContDiff

public section

namespace PseudoInnerProductSpace

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
  [PseudoInnerProductSpace ℝ V]

/-- **The pairing with a square**: `⟨v♭ ⊗ v♭, S⟩_g = S(v, v)` for every bilinear form `S`, in
every signature. The composite `♯ ∘ (v♭ ⊗ v♭) ∘ ♯ ∘ S` is the rank-one map `u ↦ S(u, v) v`. -/
theorem metricInner_smulRight_innerSL (v : V) (S : V →L[ℝ] V →L[ℝ] ℝ) :
    metricInner ((innerSL (𝕜 := ℝ) v).smulRight (innerSL (𝕜 := ℝ) v)) S = S v v := by
  have h : (((sharpL V).comp ((innerSL (𝕜 := ℝ) v).smulRight (innerSL (𝕜 := ℝ) v))).comp
      ((sharpL V).comp S)).toLinearMap = (S.toLinearMap₁₂.flip v).smulRight v := by
    ext u
    simp [inner_sharpL_right]
  rw [metricInner, h, LinearMap.trace_smulRight]
  rfl

end PseudoInnerProductSpace

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 1 M] {n : ℕ}
  [IsManifold I (n + 1) M] [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I n E (TangentSpace I : M → Type _)]
  {k : ℕ} [Fact (finrank ℝ E = k + 1)]

/-- Local notation for a field of bilinear forms, seen as a section of `Hom(TM, Hom(TM, ℝ))`. -/
local notation "TB% " h => fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
  (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) y (h y)

/-- **The fundamental lemma for symmetric two-tensors** (du Bois-Reymond, tensor form), in every
signature: two continuous symmetric fields of bilinear forms `A`, `B` with
`∫ ⟨h, A⟩_g dvol_g = ∫ ⟨h, B⟩_g dvol_g` for every symmetric field `h` of class `C^n` vanishing off
a compact set are equal. At `x₀`, the test fields `χ X♭ ⊗ X♭` with `X x₀ = v` reduce it to
noether's scalar lemma for `(A - B)(X, X)`
(`Manifold.eq_zero_of_forall_densityIntegral_volumeDensity_eq_zero`), and symmetry recovers
`A x₀ - B x₀` from its diagonal. -/
theorem eq_of_forall_densityIntegral_metricInner_mul_volumeDensity_eq
    {A B : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hA : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0 (TB% A))
    (hB : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0 (TB% B))
    (hAs : ∀ x a b, A x a b = A x b a) (hBs : ∀ x a b, B x a b = B x b a)
    (h0 : ∀ h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ,
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n (TB% h) → (∀ x a b, h x a b = h x b a) →
      ∀ K : Set M, IsCompact K → (∀ x ∉ K, h x = 0) →
        Manifold.densityIntegral I (fun x b ↦ metricInner (h x) (A x) *
          Manifold.volumeDensity (n := k + 1) I (fun y ↦ innerSL (𝕜 := ℝ) (E := TangentSpace I y))
            x b) =
        Manifold.densityIntegral I (fun x b ↦ metricInner (h x) (B x) *
          Manifold.volumeDensity (n := k + 1) I (fun y ↦ innerSL (𝕜 := ℝ) (E := TangentSpace I y))
            x b)) :
    A = B := by
  have : IsManifold I n M := IsManifold.of_le (n := n + 1) le_self_add
  have : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _) :=
    IsContMDiffPseudoRiemannianBundle.of_le (n := (n : ℕ∞ω)) zero_le
  set vol : Π x : M, (Fin (k + 1) → TangentSpace I x) → ℝ :=
    Manifold.volumeDensity (n := k + 1) I (fun y ↦ innerSL (𝕜 := ℝ) (E := TangentSpace I y))
    with hvol
  funext x₀
  -- Polarization: a symmetric form is determined by its diagonal.
  suffices hd : ∀ v : TangentSpace I x₀, A x₀ v v = B x₀ v v by
    ext a b
    have h1 := hd (a + b)
    have h2 := hd a
    have h3 := hd b
    simp only [map_add, add_apply] at h1
    rw [hAs x₀ b a, hBs x₀ b a] at h1
    linarith
  intro v
  -- A global `C^n` vector field through `v`.
  obtain ⟨s, hs, hXs⟩ := FiberBundle.exists_contMDiffOn_extend (k := (n : ℕ∞ω)) I E v
  obtain ⟨t, hts, ht, hxt⟩ := mem_nhds_iff.mp hs
  obtain ⟨X, hX, -, hXx⟩ := (hXs.mono hts).exists_contMDiff_section_eq_nhds ht hxt
    (by exact_mod_cast le_top)
  have hXv : X x₀ = v := hXx.self_of_nhds.trans (FiberBundle.extend_apply_self E v)
  have hX0 : CMDiff 0 (T% X) := hX.of_le zero_le
  -- The diagonal `(A - B)(X, X)` is continuous.
  have hdiag (C : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
      (hC : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0 (TB% C)) :
      Continuous fun y ↦ C y (X y) (X y) := by
    have h := ((hC.clm_bundle_apply hX0).sharpL_bundle).inner_bundle hX0
    refine (h.continuous).congr fun y ↦ ?_
    exact inner_sharpL_left _ _
  set f : M → ℝ := fun y ↦ A y (X y) (X y) - B y (X y) (X y) with hf_def
  have hf : Continuous f := (hdiag A hA).sub (hdiag B hB)
  -- The test fields `χ X♭ ⊗ X♭`.
  set q : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ := fun y ↦
    (innerSL (𝕜 := ℝ) (X y)).smulRight (innerSL (𝕜 := ℝ) (X y)) with hq_def
  have hq : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n (TB% q) := fun y ↦
    ((hX y).innerSL_bundle).smulRight_bundle (hX y).innerSL_bundle
  have hlaw (g : M → ℝ) : ∀ x (L : E →L[ℝ] E) b, g x * vol x (⇑L ∘ b) =
      |L.det| • (g x * vol x b) :=
    fun x L b ↦ by rw [hvol, Manifold.volumeDensity_comp, smul_eq_mul, smul_eq_mul, mul_left_comm]
  have key := Manifold.eq_zero_of_forall_densityIntegral_volumeDensity_eq_zero I
    (r := (n : ℕ∞ω)) (by exact_mod_cast le_top) (n := k + 1)
    (contMDiff_innerSL I 0 E (TangentSpace I : M → Type _)) hf (fun χ hχ hχc ↦ ?_) (x := x₀)
    fun w hw ↦ innerSL_nondegenerate w hw
  · rw [hf_def] at key
    simp only [hXv] at key
    linarith
  -- For a test function `χ`, the field `χ X♭ ⊗ X♭` is a test field.
  have hK := hχc.isCompact
  have hχK : ∀ x ∉ tsupport χ, χ x = 0 := fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
  have hpair (C : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (y : M) :
      metricInner (χ y • q y) (C y) = χ y * C y (X y) (X y) := by
    rw [metricInner_smul_left]
    exact congrArg (χ y * ·) (metricInner_smulRight_innerSL (X y) (C y))
  have hint (C : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
      (hC : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0 (TB% C)) :
      Manifold.DensityIntegrable I (fun x b ↦ metricInner (χ x • q x) (C x) * vol x b) := by
    simp only [hpair]
    exact Manifold.densityIntegrable_mul_volumeDensity I hK
      (fun x hx ↦ by rw [hχK x hx, zero_mul])
      (fun x _ ↦ (hχ.continuous.mul (hdiag C hC)).continuousAt)
      fun _ _ ↦ (contMDiff_innerSL I 0 E (TangentSpace I : M → Type _)).contMDiffAt
  have hχq : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n (TB% fun y ↦ χ y • q y) :=
    fun y ↦ (hχ y).smul_section (hq y)
  have hE := h0 (fun y ↦ χ y • q y) hχq
    (fun x a b ↦ by
      simp only [hq_def, smul_apply, ContinuousLinearMap.smulRight_apply,
        smul_eq_mul, real_innerSL_apply]
      ring) (tsupport χ) hK (fun x hx ↦ by ext a b; simp [hχK x hx])
  have h2 := Manifold.densityIntegrable_sub_and_densityIntegral_sub I (hlaw _) (hlaw _)
    (hint A hA) (hint B hB)
  rw [hE, sub_self] at h2
  rw [← h2.2]
  congr 1
  funext x b
  simp only [Pi.sub_apply, hpair, hf_def, smul_eq_mul]
  ring

/-- **The fundamental lemma for symmetric two-tensors, homogeneous form**: a continuous
symmetric field of bilinear forms with `∫ ⟨h, S⟩_g dvol_g = 0` for every symmetric test field `h`
of class `C^n` is zero (`eq_of_forall_densityIntegral_metricInner_mul_volumeDensity_eq`). -/
theorem eq_zero_of_forall_densityIntegral_metricInner_mul_volumeDensity_eq_zero
    {S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hS : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0 (TB% S))
    (hSs : ∀ x a b, S x a b = S x b a)
    (h0 : ∀ h : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ,
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n (TB% h) → (∀ x a b, h x a b = h x b a) →
      ∀ K : Set M, IsCompact K → (∀ x ∉ K, h x = 0) →
        Manifold.densityIntegral I (fun x b ↦ metricInner (h x) (S x) *
          Manifold.volumeDensity (n := k + 1) I (fun y ↦ innerSL (𝕜 := ℝ) (E := TangentSpace I y))
            x b) = 0) :
    S = 0 := by
  have hz : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0
      (TB% (0 : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)) :=
    contMDiff_zeroSection ℝ (fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
  refine eq_of_forall_densityIntegral_metricInner_mul_volumeDensity_eq (n := n) (k := k) hS hz hSs
    (fun _ _ _ ↦ rfl) fun h hh hsymm K hK hhK ↦ ?_
  rw [h0 h hh hsymm K hK hhK]
  have h00 : (fun x b ↦ metricInner (h x)
      ((0 : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x) *
      Manifold.volumeDensity (n := k + 1) I (fun y ↦ innerSL (𝕜 := ℝ) (E := TangentSpace I y))
        x b) = 0 := by
    funext x b
    simp [metricInner]
  rw [h00, Manifold.densityIntegral_zero]

end PseudoRiemannian
