/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.DifferentialForm.Stokes

/-!
# Falsifiers of the Stokes hypotheses

Compiled witnesses that hypotheses of `Stokes.lean` are forced, each a concrete datum meeting every
other hypothesis with the conclusion false.

**`IsLindelof (f ⁻¹' K)` in boundary independence** (`DifferentialForm.BoundarySideWitness`,
against `DifferentialForm.densityIntegral_pullback_eq_of_regularBoundary`). The data:
`M = ℝ²` (as `Fin 2 → ℝ`), `A = {p 1 ≤ 0}`, `∂A` the axis, `K = [0, 1] × {0}`, `η = ± dx⁰` on `K`
(odd in the orientation), `0` off `K`.
* `fL : ℝ → ℝ²`, `t ↦ (t, 0)`: the honest parametrization, outward-first (`hout_f`), with
  boundary integral `-(vol [0, 1]) ≠ 0` (`lhs_ne_zero`); `fL ⁻¹' K = [0, 1]` is Lindelöf
  (`isLindelof_preimage_fL`).
* `f₁ : D × ℝ → ℝ²`, `(r, t) ↦ (r, t)`, `D` an uncountable discrete copy of `ℝ`: a non-Lindelöf
  `1`-manifold. `f₁ ⁻¹' K = {(r, 0) : r ∈ [0, 1]}` meets each chart in one point, so it is
  chart-null (`null_f₁`, which makes the outward condition vacuous), `f₁` is injective and onto
  `ℝ²`, and its boundary density vanishes (`orientedDensity_f₁_eq_zero`): its integral is `0`
  (`rhs_eq_zero`).
Every other hypothesis holds (`isClosed_K`, `η_neg`, `η_of_notMem`, `K_subset_regularBoundary`,
`K_subset_range_fL`, `K_subset_range_f₁`, `contMDiff_f₁`), so `densityIntegral_pullback_ne`
contradicts the conclusion, and the only hypothesis that fails is `IsLindelof (f₁ ⁻¹' K)`
(`not_isLindelof_preimage_f₁`). The support of `f₁`'s boundary density is empty
(`setOf_orientedDensity_f₁_ne_zero`), so the hypothesis read on that support alone does not carry
the theorem: what a Lindelöf `f₁ ⁻¹' K` supplies is the `H^k`-nullity of the image of the
chart-null exceptional set.

**`IsLindelof (f ⁻¹' K)` in polyhedral Stokes** (`DifferentialForm.PolyhedronWitness`, against
`DifferentialForm.densityIntegral_extDeriv_polyhedron_eq` and, at `h = id`,
`DifferentialForm.densityIntegral_extDeriv_image_polyhedron_eq`). The same half-plane `A` as
`P`, `K = Ksq = [0, 1] × [-1, 0]`, the `1`-form `σ = φ (x⁰) ψ (x¹) dx⁰` on `A` and `0` above the
axis (`φ`, `ψ` smooth bumps supported in `(0, 1)` and `(-1, 1)`, `ψ 0 = 1`): `C¹` within `A`
(`contMDiffWithinAt_σ`), vanishing off `Ksq` (`σ_of_notMem`). The region side is the boundary
integral along `fL`, `(∫ φ) |c| ≠ 0` (`lhs_fL_ne_zero`), while the fold
`fsq : D × ℝ → ℝ²`, `(d, s) ↦ (d, s²)`, `C¹` (`contMDiff_fsq`), injective over `Ksq` (`injOn_fsq`),
landing in `∂A` (`hfr_fsq`), covering it (`hcov_fsq`), outward-first off the chart-null
`fsq ⁻¹' Ksq` (`hout_fsq`), has boundary integral `0` (`rhs_fsq_eq_zero`):
`densityIntegral_extDeriv_polyhedron_ne` and `densityIntegral_extDeriv_image_polyhedron_ne`. Only
`IsLindelof (fsq ⁻¹' Ksq)` fails (`not_isLindelof_preimage_fsq`). Here `σ` need not vanish on the
top edge of `Ksq`, which lies in `∂A`: `σ` is `C¹` only within `A`.

**Orientation, support and transversality** (section `Falsifiers`, on the line): a sign-flip
orientation field gives `∫ o · df = -2 f 0` (`signFlip_integral`, from `halfLine_integral_deriv`
and `negHalfLine_integral_deriv`), so continuity of the orientation is forced; an exact form
without compact support has a non-conserved charge (`arctan_charge_not_conserved`); on the
boundaryless `(0, 1)` an integrable non-compactly-supported `df` integrates to `1`
(`unitInterval_integral_deriv_id`); at a critical zero the region `{x² ≤ 0}` is null
(`regularValue_forced`), so transversality is forced in the transversal corollary.
-/

@[expose] public section

open Bundle Set Filter MeasureTheory Module Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace DifferentialForm.BoundarySideWitness

/-- An uncountable discrete index: `D × ℝ` is a non-Lindelöf `1`-manifold. -/
def D : Type := ℝ

instance : TopologicalSpace D := ⊥
instance : DiscreteTopology D := ⟨rfl⟩
instance : ChartedSpace (Fin 0 → ℝ) D := ChartedSpace.ofDiscreteTopology
instance : IsManifold 𝓘(ℝ, Fin 0 → ℝ) 1 D := IsManifold.of_discreteTopology 1

local instance : Fact (finrank ℝ (Fin 2 → ℝ) = 1 + 1) := ⟨by simp⟩
local instance : Fact (finrank ℝ ℝ = 1) := ⟨by simp⟩
local instance : Fact (finrank ℝ ((Fin 0 → ℝ) × ℝ) = 1) := ⟨by simp⟩

/-- The model of `D × ℝ`. -/
abbrev I₁ : ModelWithCorners ℝ ((Fin 0 → ℝ) × ℝ) (ModelProd (Fin 0 → ℝ) ℝ) :=
  𝓘(ℝ, Fin 0 → ℝ).prod 𝓘(ℝ, ℝ)

/-- The lower half-plane. -/
def A : Set (Fin 2 → ℝ) := {p | p 1 ≤ 0}
/-- The unit segment of the axis, the support of `η`. -/
def K : Set (Fin 2 → ℝ) := {p | p 0 ∈ Icc (0 : ℝ) 1 ∧ p 1 = 0}

/-- The twisted form `± dx⁰` on `K`. -/
def η : (Fin 2 → ℝ) → Orientation ℝ (Fin 2 → ℝ) (Fin (1 + 1)) →
    (Fin 2 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
  fun x ζ ↦ (K.indicator (fun _ ↦ (1 : ℝ)) x * ζ.frameSign ⇑(Pi.basisFun ℝ (Fin 2))) •
    ContinuousAlternatingMap.ofSubsingleton ℝ (Fin 2 → ℝ) ℝ (0 : Fin 1)
      (ContinuousLinearMap.proj 0)

/-- The honest parametrization of the axis. -/
def fL : ℝ →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.single ℝ (fun _ : Fin 2 ↦ ℝ) 0

/-- The pathological parametrization by the non-Lindelöf `D × ℝ`. -/
def f₁ (p : D × ℝ) : Fin 2 → ℝ := ![(p.1 : ℝ), p.2]

/-- The standard orientation of the plane. -/
def ζ₀ : Orientation ℝ (Fin 2 → ℝ) (Fin (1 + 1)) := (Pi.basisFun ℝ (Fin 2)).orientation

/-- The standard orientation of the line. -/
def ξ₀ : Orientation ℝ ℝ (Fin 1) := (Basis.singleton (Fin 1) ℝ).orientation

/-- The outward-first orientation of `fL`: `ξ` positive on `1` goes to `-ζ₀`. -/
def ĩ (_ : ℝ) (ξ : Orientation ℝ ℝ (Fin 1)) : Orientation ℝ (Fin 2 → ℝ) (Fin (1 + 1)) :=
  if ξ.frameSign (fun _ ↦ (1 : ℝ)) = 1 then -ζ₀ else ζ₀

theorem isClosed_K : IsClosed K :=
  (isClosed_Icc.preimage (continuous_apply 0)).inter (isClosed_eq (continuous_apply 1)
    continuous_const)

theorem K_subset_regularBoundary :
    K ⊆ Manifold.regularBoundary 𝓘(ℝ, Fin 2 → ℝ) 1 A := by
  intro x hx
  refine ⟨univ, univ_mem, id, contMDiff_id.contMDiffOn, injOn_id _, ?_,
    ContinuousLinearMap.proj 1, fun h ↦ by simpa using congrArg (fun L ↦ L (Pi.single 1 1)) h,
    ?_⟩
  · rw [mfderiv_id]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  · rw [map_id]
    exact congrArg (nhdsWithin x) (Set.ext fun y ↦ by simp [A, hx.2])

theorem η_neg (x : Fin 2 → ℝ) (ζ : Orientation ℝ (Fin 2 → ℝ) (Fin (1 + 1))) :
    η x (-ζ) = -η x ζ := by
  ext v
  simp [η, Orientation.frameSign_neg]

theorem η_of_notMem {x : Fin 2 → ℝ} (hx : x ∉ K) : η x = 0 := by
  funext ζ
  simp [η, indicator_of_notMem hx]

theorem frameSign_one (ξ : Orientation ℝ ℝ (Fin 1)) :
    ξ.frameSign (fun _ ↦ (1 : ℝ)) = 1 ∨ ξ.frameSign (fun _ ↦ (1 : ℝ)) = -1 := by
  have h := ξ.someVector_apply_basis_ne_zero (Basis.singleton (Fin 1) ℝ)
  have hb : ⇑(Basis.singleton (Fin 1) ℝ) = fun _ ↦ (1 : ℝ) :=
    funext fun _ ↦ Basis.singleton_apply _ _ _
  rw [hb] at h
  unfold Orientation.frameSign
  rcases h.lt_or_gt with h | h
  · simp [sign_neg h]
  · simp [sign_pos h]

theorem frameSign_fin_one (ξ : Orientation ℝ ℝ (Fin 1)) (w : Fin 1 → ℝ) :
    ξ.frameSign w = (SignType.sign (w 0) : ℝ) * ξ.frameSign (fun _ ↦ (1 : ℝ)) := by
  have hw : w = ⇑((w 0) • ContinuousLinearMap.id ℝ ℝ) ∘ (fun _ ↦ (1 : ℝ)) := by
    funext i
    fin_cases i
    simp
  have hd : ((w 0) • ContinuousLinearMap.id ℝ ℝ).det = w 0 := by
    simp [ContinuousLinearMap.det]
  conv_lhs => rw [hw]
  rw [Orientation.frameSign_comp, hd]

theorem frameSign_ξ₀ : ξ₀.frameSign (fun _ ↦ (1 : ℝ)) = 1 := by
  have hb : ⇑(Basis.singleton (Fin 1) ℝ) = fun _ ↦ (1 : ℝ) :=
    funext fun _ ↦ Basis.singleton_apply _ _ _
  rw [ξ₀, Module.Basis.frameSign_orientation, ← hb, Basis.det_self]
  simp

theorem frameSign_ζ₀ (y : ℝ) (u : Fin 2 → ℝ) (w : Fin 1 → ℝ) :
    ζ₀.frameSign (Fin.cons u fun l ↦ mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL y (w l)) =
      (SignType.sign (-(w 0 * u 1)) : ℝ) := by
  have hF : (Fin.cons u fun l ↦ mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL y (w l) :
      Fin (1 + 1) → Fin 2 → ℝ) = ![u, fL (w 0)] := by
    funext i
    fin_cases i
    · rfl
    · simp only [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
      rfl
  refine (Module.Basis.frameSign_orientation (Pi.basisFun ℝ (Fin 2)) _).trans ?_
  rw [hF, Basis.det_apply, Matrix.det_fin_two]
  simp [Basis.toMatrix_apply, fL]

theorem ĩ_ξ₀ (y : ℝ) : ĩ y ξ₀ = -ζ₀ := by
  simp [ĩ, frameSign_ξ₀]

theorem pos_of_outward (y : ℝ) (u : Fin 2 → ℝ)
    (h : ∀ᶠ v in 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      extChartAt 𝓘(ℝ, Fin 2 → ℝ) (fL y) (fL y) + t • v ∉
        extChartAt 𝓘(ℝ, Fin 2 → ℝ) (fL y) '' (A ∩ (extChartAt 𝓘(ℝ, Fin 2 → ℝ) (fL y)).source)) :
    0 < u 1 := by
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq,
    PartialEquiv.refl_source, inter_univ, image_id] at h
  by_contra hu
  have ht : Tendsto (fun ε : ℝ ↦ u - ε • Pi.single (1 : Fin 2) (1 : ℝ)) (𝓝[>] 0) (𝓝 u) := by
    simpa using ((by fun_prop : Continuous fun ε : ℝ ↦
      u - ε • Pi.single (1 : Fin 2) (1 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨ε, hε, hε'⟩ := ((ht.eventually h).and self_mem_nhdsWithin).exists
  obtain ⟨t, ht1, ht2⟩ := (hε.and self_mem_nhdsWithin).exists
  refine ht1 ?_
  simp [A, fL]
  nlinarith [hε', ht2, not_lt.1 hu]

theorem hout_f : ∃ N : Set ℝ, (∀ y₀ : ℝ, Measure.addHaar
      ((extChartAt 𝓘(ℝ, ℝ) y₀).target ∩ (extChartAt 𝓘(ℝ, ℝ) y₀).symm ⁻¹' N) = 0) ∧
    ∀ y, fL y ∈ K → y ∉ N → ∀ ξ (u : Fin 2 → ℝ) (w : Fin 1 → ℝ),
      (∀ᶠ v in 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt 𝓘(ℝ, Fin 2 → ℝ) (fL y) (fL y) + t • v ∉
        extChartAt 𝓘(ℝ, Fin 2 → ℝ) (fL y) '' (A ∩ (extChartAt 𝓘(ℝ, Fin 2 → ℝ) (fL y)).source)) →
      ξ.frameSign w = (ĩ y ξ).frameSign
        (Fin.cons u fun l ↦ mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL y (w l)) := by
  refine ⟨∅, fun _ ↦ by simp, fun y _ _ ξ u w hu ↦ ?_⟩
  have hu1 := pos_of_outward y u hu
  rw [frameSign_fin_one ξ w]
  unfold ĩ
  rcases frameSign_one ξ with h | h
  · rw [ite_eq_left h, Orientation.frameSign_neg, frameSign_ζ₀ y u w, h]
    simp [Left.sign_neg, sign_mul, sign_pos hu1]
  · rw [ite_eq_right (by rw [h]; norm_num), frameSign_ζ₀ y u w, h]
    simp [Left.sign_neg, sign_mul, sign_pos hu1]

theorem fL_mem_K {y : ℝ} : fL y ∈ K ↔ y ∈ Icc (0 : ℝ) 1 := by
  simp [K, fL]

theorem K_subset_range_fL : K ⊆ range fL := fun p hp ↦ ⟨p 0, by
  funext i
  fin_cases i
  · simp [fL]
  · simp [fL, hp.2]⟩

theorem K_subset_range_f₁ : K ⊆ range f₁ := fun p _ ↦ ⟨(((p 0 : ℝ) : D), p 1), by
  funext i
  fin_cases i <;> rfl⟩

theorem tcc_model (y z v : ℝ) : tangentCoordChange 𝓘(ℝ, ℝ) y z z v = v := by
  simp

theorem proj_mfderiv_fL (y t : ℝ) : ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL y t) = t := by
  simp only [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
  exact Pi.single_eq_same (M := fun _ : Fin 2 ↦ ℝ) 0 t

/-- The honest side: the boundary density of `f` is `-|b 0|` over `[0,1]`. -/
theorem density_f (y : ℝ) (b : Fin 1 → ℝ) :
    DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀) (fun y ↦
      DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL (fun x ↦ η x (ĩ y ξ₀)) y) y b =
      (Icc (0 : ℝ) 1).indicator (fun _ ↦ -|b 0|) y := by
  have hζ : (-ζ₀).frameSign ⇑(Pi.basisFun ℝ (Fin 2)) = -1 := by
    rw [Orientation.frameSign_neg, ζ₀, Module.Basis.frameSign_orientation, Basis.det_self]
    simp
  have key : DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀) (fun y ↦
      DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL (fun x ↦ η x (ĩ y ξ₀)) y) y b =
      ξ₀.frameSign b * ((K.indicator (fun _ ↦ (1 : ℝ)) (fL y) *
        (ĩ y ξ₀).frameSign ⇑(Pi.basisFun ℝ (Fin 2))) *
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL y (b 0))) :=
    (DifferentialForm.orientedDensity_apply _ _ _ _ _).trans rfl
  rw [key, proj_mfderiv_fL]
  simp only [ĩ_ξ₀, hζ, frameSign_fin_one ξ₀ b, frameSign_ξ₀]
  by_cases hy : y ∈ Icc (0 : ℝ) 1
  · rw [indicator_of_mem (fL_mem_K.2 hy), indicator_of_mem hy, ← sign_mul_self (b 0)]
    ring
  · simp [hy, mt fL_mem_K.1 hy]

/-- The honest boundary integral is `-(vol [0,1]) |β 0| ≠ 0`. -/
theorem lhs_ne_zero : Manifold.densityIntegral 𝓘(ℝ, ℝ)
    (DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀) fun y ↦
      DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL (fun x ↦ η x (ĩ y ξ₀)) y) ≠ 0 := by
  rw [Manifold.densityIntegral_eq_setIntegral 𝓘(ℝ, ℝ) (x₀ := (0 : ℝ))
    (by rw [extChartAt_model_space_eq_id]; exact subset_univ _)]
  have hcd : Manifold.chartDensity 𝓘(ℝ, ℝ) (DifferentialForm.orientedDensity 𝓘(ℝ, ℝ)
      (fun _ ↦ ξ₀) fun y ↦ DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL
        (fun x ↦ η x (ĩ y ξ₀)) y) 0 = (Icc (0 : ℝ) 1).indicator (fun _ ↦
          -|finBasisOfFinrankEq ℝ ℝ (Fact.out : finrank ℝ ℝ = 1) 0|) := by
    funext y
    unfold Manifold.chartDensity Manifold.chartValue
    refine (density_f _ _).trans ?_
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq]
    exact congrArg (fun c : ℝ ↦ (Icc (0 : ℝ) 1).indicator (fun _ ↦ -|c|) y) (tcc_model 0 y _)
  rw [hcd]
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_target, Measure.restrict_univ]
  rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul]
  refine mul_ne_zero ?_ (neg_ne_zero.2 (abs_ne_zero.2 (Basis.ne_zero _ 0)))
  rw [Measure.real]
  exact ENNReal.toReal_ne_zero.2 ⟨((isOpen_Ioo.measure_pos _ (nonempty_Ioo.2 zero_lt_one)).trans_le
    (measure_mono Ioo_subset_Icc_self)).ne', isCompact_Icc.measure_lt_top.ne⟩

/-- An orientation of the model of `D × ℝ`. -/
def o₁ : Orientation ℝ ((Fin 0 → ℝ) × ℝ) (Fin 1) :=
  (finBasisOfFinrankEq ℝ ((Fin 0 → ℝ) × ℝ)
    (Fact.out : finrank ℝ ((Fin 0 → ℝ) × ℝ) = 1)).orientation

theorem extChartAt_I₁_symm_snd (y₀ : D × ℝ) (z : (Fin 0 → ℝ) × ℝ) :
    ((extChartAt I₁ y₀).symm z).2 = z.2 := by
  rw [extChartAt_prod]
  simp [chartAt_self_eq]

/-- `f₁⁻¹ K` meets every chart of `D × ℝ` in at most one point: it is chart-null. -/
theorem null_f₁ (y₀ : D × ℝ) : Measure.addHaar
    ((extChartAt I₁ y₀).target ∩ (extChartAt I₁ y₀).symm ⁻¹' (f₁ ⁻¹' K)) = 0 := by
  refine measure_mono_null (fun z hz ↦ ?_) (Measure.addHaar_submodule Measure.addHaar
    (LinearMap.ker (LinearMap.snd ℝ (Fin 0 → ℝ) ℝ)) fun h ↦ ?_)
  · refine LinearMap.mem_ker.2 ((extChartAt_I₁_symm_snd y₀ z).symm.trans ?_)
    simpa [f₁] using hz.2.2
  · have h1 : ((0 : Fin 0 → ℝ), (1 : ℝ)) ∈ LinearMap.ker (LinearMap.snd ℝ (Fin 0 → ℝ) ℝ) := by
      rw [h]
      exact Submodule.mem_top
    simp at h1

theorem density_f₁_eq_zero {y : D × ℝ} (hy : f₁ y ∉ K) :
    DifferentialForm.orientedDensity I₁ (fun _ ↦ o₁) (fun y ↦
      DifferentialForm.pullback I₁ 𝓘(ℝ, Fin 2 → ℝ) f₁ (fun x ↦ η x ζ₀) y) y = 0 := by
  refine Module.Density.ext fun b ↦ ?_
  have key : DifferentialForm.orientedDensity I₁ (fun _ ↦ o₁) (fun y ↦
      DifferentialForm.pullback I₁ 𝓘(ℝ, Fin 2 → ℝ) f₁ (fun x ↦ η x ζ₀) y) y b =
      o₁.frameSign b * ((K.indicator (fun _ ↦ (1 : ℝ)) (f₁ y) *
        ζ₀.frameSign ⇑(Pi.basisFun ℝ (Fin 2))) *
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
            (mfderiv I₁ 𝓘(ℝ, Fin 2 → ℝ) f₁ y (b 0))) :=
    (DifferentialForm.orientedDensity_apply _ _ _ _ _).trans rfl
  refine key.trans ?_
  rw [indicator_of_notMem hy, zero_mul, zero_mul, mul_zero]
  rfl

/-- The pathological side integrates to `0`: its density lives on a chart-null set. -/
theorem rhs_eq_zero : Manifold.densityIntegral I₁
    (DifferentialForm.orientedDensity I₁ (fun _ ↦ o₁) fun y ↦
      DifferentialForm.pullback I₁ 𝓘(ℝ, Fin 2 → ℝ) f₁ (fun x ↦ η x ζ₀) y) = 0 := by
  have hP : Manifold.IsChartPartition I₁ (∅ : Set (D × ℝ)) (fun _ ↦ ∅)
      {x | DifferentialForm.orientedDensity I₁ (fun _ ↦ o₁) (fun y ↦
        DifferentialForm.pullback I₁ 𝓘(ℝ, Fin 2 → ℝ) f₁ (fun x ↦ η x ζ₀) y) x ≠ 0} :=
    ⟨countable_empty, fun _ h ↦ h.elim, fun _ h ↦ h.elim, pairwiseDisjoint_empty, fun y₀ ↦
      measure_mono_null (inter_subset_inter_right _ (preimage_mono fun _ hy ↦
        not_not.1 fun h ↦ hy.1 (density_f₁_eq_zero h))) (null_f₁ y₀)⟩
  rw [Manifold.densityIntegral_eq_tsum I₁
    ((Manifold.densityIntegrable_iff_exists_isChartPartition I₁).2
      ⟨(∅, fun _ ↦ ∅), hP, fun _ ↦ ⟨fun _ h ↦ h.elim, summable_empty⟩⟩) hP]
  simp

theorem contMDiff_f₁ : ContMDiff I₁ 𝓘(ℝ, Fin 2 → ℝ) 1 f₁ := by
  refine contMDiff_pi_module_iff.2 fun i ↦ ?_
  fin_cases i
  · have hg : ContMDiff 𝓘(ℝ, Fin 0 → ℝ) 𝓘(ℝ, ℝ) 1 (fun r : D ↦ @id ℝ r) :=
      contMDiff_of_discreteTopology
    exact hg.comp contMDiff_fst
  · exact contMDiff_snd


/-- The falsifier's pathology is exactly non-Lindelöfness: `f₁⁻¹ K` is an uncountable discrete
subset of `D × ℝ`. A Lindelöf hypothesis on `f ⁻¹' K` and `f₁ ⁻¹' K` excludes it. -/
theorem not_isLindelof_preimage_f₁ : ¬ IsLindelof (f₁ ⁻¹' K) := by
  intro h
  obtain ⟨t, ht, hcov⟩ := h.elim_countable_subcover (fun r : D ↦ ({r} ×ˢ univ : Set (D × ℝ)))
    (fun r ↦ (isOpen_discrete {r}).prod isOpen_univ)
    (fun p _ ↦ mem_iUnion.2 ⟨p.1, rfl, trivial⟩)
  have hsub : Icc (0 : ℝ) 1 ⊆ (fun r : D ↦ @id ℝ r) '' t := fun x hx ↦ by
    obtain ⟨r, hr, hxr⟩ := mem_iUnion₂.1 (hcov (⟨hx, rfl⟩ : ((x : D), (0 : ℝ)) ∈ f₁ ⁻¹' K))
    exact ⟨r, hr, (mem_singleton_iff.1 hxr.1).symm⟩
  have h0 : MeasureTheory.volume (Icc (0 : ℝ) 1) = 0 :=
    measure_mono_null hsub ((ht.image _).measure_zero _)
  simp at h0

/-- `fL ⁻¹' K = [0, 1]` is compact, hence Lindelöf: the honest side meets the hypothesis. -/
theorem isLindelof_preimage_fL : IsLindelof (fL ⁻¹' K) := by
  have h : fL ⁻¹' K = Icc (0 : ℝ) 1 := ext fun _ ↦ fL_mem_K
  rw [h]
  exact isCompact_Icc.isLindelof

/-- **The conclusion of boundary independence fails** for two parametrizations meeting every
hypothesis but `IsLindelof (f₁ ⁻¹' K)`. -/
theorem densityIntegral_pullback_ne :
    Manifold.densityIntegral 𝓘(ℝ, ℝ)
      (DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀) fun y ↦
        DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL (fun x ↦ η x (ĩ y ξ₀)) y) ≠
      Manifold.densityIntegral I₁ (DifferentialForm.orientedDensity I₁ (fun _ ↦ o₁) fun y ↦
        DifferentialForm.pullback I₁ 𝓘(ℝ, Fin 2 → ℝ) f₁ (fun x ↦ η x ζ₀) y) :=
  fun h ↦ lhs_ne_zero (h.trans rhs_eq_zero)

/-- `f₁` has no derivative along the axis: its first coordinate factors through the discrete
`D`, whose tangent spaces are `0`. -/
theorem proj_mfderiv_f₁ (y : D × ℝ) (v : TangentSpace I₁ y) :
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
      (mfderiv I₁ 𝓘(ℝ, Fin 2 → ℝ) f₁ y v) = 0 := by
  have hg : ContMDiff 𝓘(ℝ, Fin 0 → ℝ) 𝓘(ℝ, ℝ) 1 (fun r : D ↦ @id ℝ r) :=
    contMDiff_of_discreteTopology
  have hfun : ⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) ∘ f₁ =
      (fun r : D ↦ @id ℝ r) ∘ Prod.fst := rfl
  have h2 := mfderiv_comp y
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).mdifferentiableAt
    ((contMDiff_f₁ y).mdifferentiableAt one_ne_zero)
  rw [hfun, mfderiv_comp y (hg.mdifferentiableAt one_ne_zero) mdifferentiableAt_fst,
    ContinuousLinearMap.mfderiv_eq] at h2
  exact (DFunLike.congr_fun h2 v).symm.trans (by
    rw [ContinuousLinearMap.comp_apply,
      Subsingleton.elim (α := Fin 0 → ℝ) (mfderiv I₁ 𝓘(ℝ, Fin 0 → ℝ) Prod.fst y v) 0]
    exact map_zero _)

/-- **The boundary density of `f₁` vanishes everywhere**: `η` reads only the axis direction,
along which `f₁` does not move. -/
theorem orientedDensity_f₁_eq_zero (y : D × ℝ) :
    DifferentialForm.orientedDensity I₁ (fun _ ↦ o₁) (fun y ↦
      DifferentialForm.pullback I₁ 𝓘(ℝ, Fin 2 → ℝ) f₁ (fun x ↦ η x ζ₀) y) y = 0 := by
  refine Module.Density.ext fun b ↦ ?_
  have key : DifferentialForm.orientedDensity I₁ (fun _ ↦ o₁) (fun y ↦
      DifferentialForm.pullback I₁ 𝓘(ℝ, Fin 2 → ℝ) f₁ (fun x ↦ η x ζ₀) y) y b =
      o₁.frameSign b * ((K.indicator (fun _ ↦ (1 : ℝ)) (f₁ y) *
        ζ₀.frameSign ⇑(Pi.basisFun ℝ (Fin 2))) *
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
            (mfderiv I₁ 𝓘(ℝ, Fin 2 → ℝ) f₁ y (b 0))) :=
    (DifferentialForm.orientedDensity_apply _ _ _ _ _).trans rfl
  rw [key, proj_mfderiv_f₁, mul_zero, mul_zero]
  rfl

/-- **A Lindelöf support does not carry boundary independence**: the boundary density of `f₁`
has empty, hence Lindelöf, support, and `fL`'s has support `[0, 1]`; the conclusion still fails
(`densityIntegral_pullback_ne`). Boundary independence read with its Lindelöf hypothesis on the
support of the density only is false; what fails is the `H^k`-nullity of `f₁` of its chart-null
exceptional set, which a Lindelöf `f₁ ⁻¹' K` gives. -/
theorem setOf_orientedDensity_f₁_ne_zero : {y | DifferentialForm.orientedDensity I₁ (fun _ ↦ o₁)
    (fun y ↦ DifferentialForm.pullback I₁ 𝓘(ℝ, Fin 2 → ℝ) f₁ (fun x ↦ η x ζ₀) y) y ≠ 0} = ∅ :=
  eq_empty_iff_forall_notMem.2 fun y hy ↦ hy (orientedDensity_f₁_eq_zero y)

end DifferentialForm.BoundarySideWitness

namespace DifferentialForm.PolyhedronWitness

open DifferentialForm.BoundarySideWitness

local instance : Fact (finrank ℝ (Fin 2 → ℝ) = 1 + 1) := ⟨by simp⟩
local instance : Fact (finrank ℝ ℝ = 1) := ⟨by simp⟩
local instance : Fact (finrank ℝ ((Fin 0 → ℝ) × ℝ) = 1) := ⟨by simp⟩

/-- The unit square below the axis. -/
def Ksq : Set (Fin 2 → ℝ) := {p | p 0 ∈ Icc (0 : ℝ) 1 ∧ p 1 ∈ Icc (-1 : ℝ) 0}

/-- A bump supported in `(0, 1)`. -/
def φ : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- A bump supported in `(-1, 1)`, equal to `1` at `0`. -/
def ψ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- The `1`-form `φ (x⁰) ψ (x¹) dx⁰` on `A`, `0` above the axis. -/
def σ : (Fin 2 → ℝ) → (Fin 2 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ := fun x ↦
  (if x 1 ≤ 0 then φ (x 0) * ψ (x 1) else 0) •
    ContinuousAlternatingMap.ofSubsingleton ℝ (Fin 2 → ℝ) ℝ (0 : Fin 1)
      (ContinuousLinearMap.proj 0)

/-- The folded parametrization `(d, s) ↦ (d, s²)` by the non-Lindelöf `D × ℝ`. -/
def fsq (p : D × ℝ) : Fin 2 → ℝ := ![(p.1 : ℝ), p.2 ^ 2]

theorem isCompact_Ksq : IsCompact Ksq := by
  have h : Ksq = univ.pi ![Icc (0 : ℝ) 1, Icc (-1) 0] := by
    ext p
    simp [Ksq, Fin.forall_fin_two]
  rw [h]
  exact isCompact_univ_pi fun i ↦ by fin_cases i <;> exact isCompact_Icc

theorem Ksq_subset_A : Ksq ⊆ A := fun _ hp ↦ hp.2.2

theorem mem_A {x : Fin 2 → ℝ} : x ∈ A ↔ x 1 ≤ 0 := Iff.rfl

theorem polyhedral (x : Fin 2 → ℝ) : ∃ (a b : ℕ) (ℓ : Fin a → Fin b → (Fin 2 → ℝ) →L[ℝ] ℝ)
    (c : Fin a → Fin b → ℝ), A =ᶠ[𝓝 x] ⋃ i, ⋂ j, {y | ℓ i j y ≤ c i j} :=
  ⟨1, 1, fun _ _ ↦ ContinuousLinearMap.proj 1, fun _ _ ↦ 0,
    Filter.EventuallyEqSet.of_eq (Set.ext fun y ↦ by simp [A])⟩

theorem mem_Ksq_of_σ_ne_zero {x : Fin 2 → ℝ} (h : σ x ≠ 0) : x ∈ Ksq := by
  have h1 : (if x 1 ≤ 0 then φ (x 0) * ψ (x 1) else 0) ≠ 0 := fun h0 ↦ h (by simp [σ, h0])
  by_cases hx1 : x 1 ≤ 0
  · rw [ite_eq_left hx1] at h1
    have hφ : support φ = Metric.ball (1 / 2 : ℝ) (1 / 2) := φ.support_eq
    have hψ : support ψ = Metric.ball (0 : ℝ) 1 := ψ.support_eq
    have h0 : x 0 ∈ Metric.ball (1 / 2 : ℝ) (1 / 2) := hφ ▸ left_ne_zero_of_mul h1
    have h2 : x 1 ∈ Metric.ball (0 : ℝ) 1 := hψ ▸ right_ne_zero_of_mul h1
    rw [Real.ball_eq_Ioo] at h0 h2
    exact ⟨⟨by linarith [h0.1], by linarith [h0.2]⟩, ⟨by linarith [h2.1], hx1⟩⟩
  · exact absurd (ite_eq_right hx1) h1

theorem σ_of_notMem {x : Fin 2 → ℝ} (hx : x ∉ Ksq) : σ x = 0 :=
  not_not.1 fun h ↦ hx (mem_Ksq_of_σ_ne_zero h)

theorem contMDiffWithinAt_σ (x : Fin 2 → ℝ) (hx : x ∈ A) :
    ContMDiffWithinAt 𝓘(ℝ, Fin 2 → ℝ) (𝓘(ℝ, Fin 2 → ℝ).prod
      𝓘(ℝ, (Fin 2 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ)) 1
      (fun x ↦ TotalSpace.mk' ((Fin 2 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ) (E := fun y : Fin 2 → ℝ ↦
        TangentSpace 𝓘(ℝ, Fin 2 → ℝ) y [⋀^Fin 1]→L[ℝ] Trivial (Fin 2 → ℝ) ℝ y) x (σ x)) A x := by
  have hg : ContDiff ℝ 1 fun y : Fin 2 → ℝ ↦ (φ (y 0) * ψ (y 1)) •
      ContinuousAlternatingMap.ofSubsingleton ℝ (Fin 2 → ℝ) ℝ (0 : Fin 1)
        (ContinuousLinearMap.proj 0) :=
    ((φ.contDiff.comp (contDiff_apply ℝ (fun _ ↦ ℝ) 0)).mul
      (ψ.contDiff.comp (contDiff_apply ℝ (fun _ ↦ ℝ) 1))).smul contDiff_const
  have hread : (fun y ↦ (trivializationAt ((Fin 2 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ)
      (fun y : Fin 2 → ℝ ↦ TangentSpace 𝓘(ℝ, Fin 2 → ℝ) y [⋀^Fin 1]→L[ℝ]
        Trivial (Fin 2 → ℝ) ℝ y) x ⟨y, σ y⟩).2) = σ := by
    funext y
    simp only [FiberBundle.trivializationAt_continuousAlternatingMap_apply]
    exact inCoordinates_tangent_trivial_modelSpace x y (σ y)
  refine contMDiffWithinAt_section_iff.2 ?_
  rw [hread]
  exact (hg.contDiffWithinAt.congr (fun y hy ↦ by simp [σ, ite_eq_left (mem_A.1 hy)])
    (by simp [σ, ite_eq_left (mem_A.1 hx)])).contMDiffWithinAt

/-- A regular boundary point of `A` in `Ksq` lies on the unit segment `K` of the axis. -/
theorem regularBoundary_inter_Ksq_subset_K :
    Manifold.regularBoundary 𝓘(ℝ, Fin 2 → ℝ) 1 A ∩ Ksq ⊆ K := by
  rintro p ⟨hp, hpK⟩
  refine ⟨hpK.1, le_antisymm (Manifold.regularBoundary_subset 𝓘(ℝ, Fin 2 → ℝ) 1 A hp) ?_⟩
  by_contra hlt
  exact Manifold.notMem_interior_of_mem_regularBoundary hp
    (interior_maximal (t := {q : Fin 2 → ℝ | q 1 < 0}) (s := A)
      (fun q (hq : q 1 < 0) ↦ (le_of_lt hq : q 1 ≤ 0))
      (isOpen_lt (continuous_apply 1) continuous_const) (not_le.1 hlt))

theorem fL_mem_Ksq {y : ℝ} : fL y ∈ Ksq ↔ y ∈ Icc (0 : ℝ) 1 := by
  simp [Ksq, fL]

theorem preimage_fL : fL ⁻¹' Ksq = Icc (0 : ℝ) 1 := ext fun _ ↦ fL_mem_Ksq

theorem hout_fL : ∃ N : Set ℝ, (∀ y₀ : ℝ, Measure.addHaar
      ((extChartAt 𝓘(ℝ, ℝ) y₀).target ∩ (extChartAt 𝓘(ℝ, ℝ) y₀).symm ⁻¹' N) = 0) ∧
    ∀ y, fL y ∈ Ksq → y ∉ N → ∀ (u : Fin 2 → ℝ) (w : Fin 1 → ℝ),
      (∀ᶠ v in 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ), fL y + t • v ∉ A) →
      ξ₀.frameSign w = (-ζ₀).frameSign
        (Fin.cons u fun l ↦ mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL y (w l)) := by
  refine ⟨∅, fun _ ↦ by simp, fun y _ _ u w hu ↦ ?_⟩
  have hu1 := pos_of_outward y u (by
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq,
      PartialEquiv.refl_source, inter_univ, image_id]
    exact hu)
  rw [frameSign_fin_one ξ₀ w, frameSign_ξ₀, Orientation.frameSign_neg, frameSign_ζ₀ y u w]
  simp [Left.sign_neg, sign_mul, sign_pos hu1]

/-- The honest boundary density of `σ` along `fL` is `φ y |b 0|`. -/
theorem density_fL (y : ℝ) (b : Fin 1 → ℝ) :
    DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀)
      (DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL σ) y b = φ y * |b 0| := by
  have key : DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀)
      (DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL σ) y b =
      ξ₀.frameSign b * ((if fL y 1 ≤ 0 then φ (fL y 0) * ψ (fL y 1) else 0) *
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL y (b 0))) :=
    (DifferentialForm.orientedDensity_apply _ _ _ _ _).trans rfl
  have h1 : fL y 1 = 0 := by simp [fL]
  have h0 : fL y 0 = y := by simp [fL]
  have hψ : ψ 0 = 1 := ψ.one_of_mem_closedBall (Metric.mem_closedBall_self ψ.rIn_pos.le)
  rw [key, proj_mfderiv_fL, h1, ite_eq_left le_rfl, h0, hψ, frameSign_fin_one ξ₀ b, frameSign_ξ₀,
    ← sign_mul_self (b 0)]
  ring

/-- The honest boundary integral is `(∫ φ) |c| > 0`. -/
theorem lhs_fL_ne_zero : Manifold.densityIntegral 𝓘(ℝ, ℝ)
    (DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀)
      (DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL σ)) ≠ 0 := by
  rw [Manifold.densityIntegral_eq_setIntegral 𝓘(ℝ, ℝ) (x₀ := (0 : ℝ))
    (by rw [extChartAt_model_space_eq_id]; exact subset_univ _)]
  have hcd : Manifold.chartDensity 𝓘(ℝ, ℝ) (DifferentialForm.orientedDensity 𝓘(ℝ, ℝ)
      (fun _ ↦ ξ₀) (DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL σ)) 0 =
      fun y ↦ φ y * |finBasisOfFinrankEq ℝ ℝ (Fact.out : finrank ℝ ℝ = 1) 0| := by
    funext y
    unfold Manifold.chartDensity Manifold.chartValue
    refine (density_fL _ _).trans ?_
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq]
    exact congrArg (fun c : ℝ ↦ φ y * |c|) (tcc_model 0 y _)
  rw [hcd]
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_target, Measure.restrict_univ]
  rw [integral_mul_const]
  exact mul_ne_zero φ.integral_pos.ne' (abs_ne_zero.2 (Basis.ne_zero _ 0))

theorem mem_preimage_f₁ {p : D × ℝ} : p ∈ f₁ ⁻¹' K ↔ (p.1 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ p.2 = 0 :=
  Iff.rfl

theorem mem_preimage_fsq {p : D × ℝ} :
    p ∈ fsq ⁻¹' Ksq ↔ (p.1 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ p.2 = 0 :=
  and_congr_right fun _ ↦ ⟨fun h ↦ (pow_eq_zero_iff two_ne_zero).1
    (le_antisymm h.2 (sq_nonneg p.2) : p.2 ^ 2 = 0), fun h ↦ by simp [fsq, h]⟩

theorem preimage_fsq : fsq ⁻¹' Ksq = f₁ ⁻¹' K :=
  ext fun _ ↦ mem_preimage_fsq.trans mem_preimage_f₁.symm

/-- `fsq ⁻¹' Ksq = f₁ ⁻¹' K` is chart-null. -/
theorem null_fsq (y₀ : D × ℝ) : Measure.addHaar
    ((extChartAt I₁ y₀).target ∩ (extChartAt I₁ y₀).symm ⁻¹' (fsq ⁻¹' Ksq)) = 0 := by
  rw [preimage_fsq]
  exact null_f₁ y₀

theorem not_isLindelof_preimage_fsq : ¬ IsLindelof (fsq ⁻¹' Ksq) :=
  preimage_fsq ▸ not_isLindelof_preimage_f₁

theorem contMDiff_fsq : ContMDiff I₁ 𝓘(ℝ, Fin 2 → ℝ) 1 fsq := by
  refine contMDiff_pi_module_iff.2 fun i ↦ ?_
  fin_cases i
  · have hg : ContMDiff 𝓘(ℝ, Fin 0 → ℝ) 𝓘(ℝ, ℝ) 1 (fun r : D ↦ @id ℝ r) :=
      contMDiff_of_discreteTopology
    exact hg.comp contMDiff_fst
  · exact (contDiff_id.pow 2).contMDiff.comp contMDiff_snd

theorem injOn_fsq : InjOn fsq (fsq ⁻¹' Ksq) := fun p hp q hq h ↦ by
  have h0 : @Eq ℝ p.1 q.1 := by simpa [fsq] using congrFun h 0
  exact Prod.ext h0 ((mem_preimage_fsq.1 hp).2.trans (mem_preimage_fsq.1 hq).2.symm)

theorem fsq_mem_K {y : D × ℝ} (hy : fsq y ∈ Ksq) : fsq y ∈ K := by
  exact ⟨hy.1, by simp [fsq, (mem_preimage_fsq.1 hy).2]⟩

theorem K_subset_range_fsq : K ⊆ range fsq := fun p hp ↦ ⟨(((p 0 : ℝ) : D), 0), by
  funext i
  fin_cases i
  · rfl
  · simp [fsq, hp.2]⟩

theorem hout_fsq (o : Orientation ℝ (Fin 2 → ℝ) (Fin (1 + 1))) :
    ∃ N : Set (D × ℝ), (∀ y₀ : D × ℝ, Measure.addHaar
      ((extChartAt I₁ y₀).target ∩ (extChartAt I₁ y₀).symm ⁻¹' N) = 0) ∧
    ∀ y, fsq y ∈ Ksq → y ∉ N → ∀ (u : Fin 2 → ℝ) (w : Fin 1 → (Fin 0 → ℝ) × ℝ),
      (∀ᶠ v in 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ), fsq y + t • v ∉ A) →
      (o₁).frameSign w = o.frameSign
        (Fin.cons u fun l ↦ mfderiv I₁ 𝓘(ℝ, Fin 2 → ℝ) fsq y (w l)) :=
  ⟨fsq ⁻¹' Ksq, null_fsq, fun _ hy hyN ↦ absurd hy hyN⟩

/-- The folded side integrates to `0`: its density lives on the chart-null `fsq ⁻¹' Ksq`. -/
theorem rhs_fsq_eq_zero : Manifold.densityIntegral I₁ (DifferentialForm.orientedDensity I₁
    (fun _ ↦ o₁) (DifferentialForm.pullback I₁ 𝓘(ℝ, Fin 2 → ℝ) fsq σ)) = 0 := by
  have h0 : ∀ y, fsq y ∉ Ksq → DifferentialForm.orientedDensity I₁ (fun _ ↦ o₁)
      (DifferentialForm.pullback I₁ 𝓘(ℝ, Fin 2 → ℝ) fsq σ) y = 0 := fun y hy ↦
    Module.Density.ext fun b ↦ (DifferentialForm.orientedDensity_apply _ _ _ _ _).trans
      ((congrArg (o₁.frameSign b • ·) (DFunLike.congr_fun (σ_of_notMem hy) _)).trans (smul_zero _))
  have hP : Manifold.IsChartPartition I₁ (∅ : Set (D × ℝ)) (fun _ ↦ ∅)
      {x | DifferentialForm.orientedDensity I₁ (fun _ ↦ o₁)
        (DifferentialForm.pullback I₁ 𝓘(ℝ, Fin 2 → ℝ) fsq σ) x ≠ 0} :=
    ⟨countable_empty, fun _ h ↦ h.elim, fun _ h ↦ h.elim, pairwiseDisjoint_empty, fun y₀ ↦
      measure_mono_null (inter_subset_inter_right _ (preimage_mono fun _ hy ↦
        not_not.1 fun h ↦ hy.1 (h0 _ h))) (null_fsq y₀)⟩
  rw [Manifold.densityIntegral_eq_tsum I₁
    ((Manifold.densityIntegrable_iff_exists_isChartPartition I₁).2
      ⟨(∅, fun _ ↦ ∅), hP, fun _ ↦ ⟨fun _ h ↦ h.elim, summable_empty⟩⟩) hP]
  simp

attribute [local instance] ChartedSpace.ofDiscreteTopology in
open Classical in
/-- **The conclusion of polyhedral Stokes fails** for `fsq`, which meets every hypothesis
but `IsLindelof (fsq ⁻¹' Ksq)`: the region side is the honest boundary integral along `fL`,
nonzero, while the boundary density along `fsq` lives on a chart-null set. -/
theorem densityIntegral_extDeriv_polyhedron_ne :
    Manifold.densityIntegral 𝓘(ℝ, Fin 2 → ℝ) (DifferentialForm.orientedDensity
        𝓘(ℝ, Fin 2 → ℝ) (fun _ ↦ -ζ₀)
        fun x ↦ if x ∈ A then DifferentialForm.extDeriv 𝓘(ℝ, Fin 2 → ℝ) σ x else 0) ≠
      Manifold.densityIntegral I₁ (DifferentialForm.orientedDensity I₁ (fun _ ↦ o₁)
        (DifferentialForm.pullback I₁ 𝓘(ℝ, Fin 2 → ℝ) fsq σ)) := by
  rw [DifferentialForm.densityIntegral_extDeriv_polyhedron_eq (f := fL) (o₀ := fun _ ↦ ξ₀)
    isCompact_Ksq (fun x _ ↦ polyhedral x) (fun _ hx ↦ σ_of_notMem hx)
    (fun x hx ↦ contMDiffWithinAt_σ x hx.1) (-ζ₀)
    (fun _ _ ↦ fL.contDiff.contMDiff.contMDiffAt)
    (fun a _ b _ h ↦ by simpa [fL] using congrFun h 0)
    (by
      rw [preimage_fL]
      exact isCompact_Icc.isLindelof)
    (fun _ hy ↦ K_subset_regularBoundary (fL_mem_K.2 (fL_mem_Ksq.1 hy)))
    (by
      rw [sdiff_eq_empty.2 (regularBoundary_inter_Ksq_subset_K.trans K_subset_range_fL)]
      exact measure_empty) hout_fL, rhs_fsq_eq_zero]
  exact lhs_fL_ne_zero

theorem hfr_fsq (y : D × ℝ) (hy : fsq y ∈ Ksq) :
    fsq y ∈ Manifold.regularBoundary 𝓘(ℝ, Fin 2 → ℝ) 1 A :=
  K_subset_regularBoundary (fsq_mem_K hy)

theorem hcov_fsq : Measure.hausdorffMeasure ((1 : ℕ) : ℝ)
    ((Manifold.regularBoundary 𝓘(ℝ, Fin 2 → ℝ) 1 A ∩ Ksq) \ range fsq) = 0 := by
  rw [sdiff_eq_empty.2 (regularBoundary_inter_Ksq_subset_K.trans K_subset_range_fsq)]
  exact measure_empty

theorem convex_A : Convex ℝ A :=
  convex_halfSpace_le (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).isLinear 0

theorem isClosed_A : IsClosed A := isClosed_le (continuous_apply 1) continuous_const

/-- At `h = id` the inverse is the identity on `A`, continuous within it. -/
theorem continuousWithinAt_invFunOn_id {y : Fin 2 → ℝ} (hy : y ∈ id '' A) :
    ContinuousWithinAt (invFunOn id A) (id '' A) y :=
  continuousWithinAt_id.congr_of_mem (fun _ hz ↦ invFunOn_eq hz) hy

attribute [local instance] ChartedSpace.ofDiscreteTopology in
open Classical in
/-- **The conclusion of Stokes for the `C¹` image of a polyhedron fails** at `h = id`,
`R = P = A` (every hypothesis on `h` holds: `convex_A`, `isClosed_A`,
`continuousWithinAt_invFunOn_id`), for `fsq`, which meets every hypothesis but
`IsLindelof (fsq ⁻¹' Ksq)`. -/
theorem densityIntegral_extDeriv_image_polyhedron_ne :
    Manifold.densityIntegral 𝓘(ℝ, Fin 2 → ℝ) (DifferentialForm.orientedDensity
        𝓘(ℝ, Fin 2 → ℝ) (fun _ ↦ -ζ₀)
        fun x ↦ if x ∈ id '' A then DifferentialForm.extDeriv 𝓘(ℝ, Fin 2 → ℝ) σ x else 0) ≠
      Manifold.densityIntegral I₁ (DifferentialForm.orientedDensity I₁ (fun _ ↦ o₁)
        (DifferentialForm.pullback I₁ 𝓘(ℝ, Fin 2 → ℝ) fsq σ)) := by
  rw [DifferentialForm.densityIntegral_extDeriv_image_polyhedron_eq (f := fL)
    (o₀ := fun _ ↦ ξ₀) (h := id) (R := A) isCompact_Ksq (fun x _ ↦ polyhedral x) convex_A
    isClosed_A contDiffOn_id (fun y _ ↦ ⟨ContinuousLinearEquiv.refl ℝ _, hasFDerivWithinAt_id y A⟩)
    (injOn_id A) (fun _ hy ↦ continuousWithinAt_invFunOn_id hy.1) (mapsTo_id A)
    (by
      rw [image_id, inter_eq_right.2 Ksq_subset_A]
      exact isCompact_Ksq) (fun _ hx ↦ σ_of_notMem hx)
    (fun x hx ↦ contMDiffWithinAt_σ x (by simpa using hx.1)) (-ζ₀)
    (fun _ _ ↦ fL.contDiff.contMDiff.contMDiffAt)
    (fun a _ b _ h ↦ by simpa [fL] using congrFun h 0)
    (by
      rw [preimage_fL]
      exact isCompact_Icc.isLindelof)
    (fun _ hy ↦ by
      rw [image_id]
      exact K_subset_regularBoundary (fL_mem_K.2 (fL_mem_Ksq.1 hy)))
    (by
      rw [image_id, sdiff_eq_empty.2 (regularBoundary_inter_Ksq_subset_K.trans K_subset_range_fL)]
      exact measure_empty) (by simpa only [image_id] using hout_fL), rhs_fsq_eq_zero]
  exact lhs_fL_ne_zero

end DifferentialForm.PolyhedronWitness

section Falsifiers

/-- Half-line, outward-first sign (Bourbaki 11.2.1): `∫_{(0,∞)} f' = -f 0 = (sign of the outward
vector -1) • f 0` for a compactly supported `C¹` `f`. -/
theorem halfLine_integral_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    ∫ x in Ioi (0 : ℝ), deriv f x = -f 0 := by
  have h0 : Tendsto f atTop (𝓝 0) := hc.is_zero_at_infty.mono_left atTop_le_cocompact
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hf.continuous.continuousWithinAt
    (fun x _ ↦ (hf.differentiable one_ne_zero x).hasDerivAt)
    ((hf.continuous_deriv le_rfl).integrable_of_hasCompactSupport hc.deriv).integrableOn h0,
    zero_sub]

/-- Negative half-line: `∫_{(-∞,0]} f' = f 0` for a compactly supported `C¹` `f`. -/
theorem negHalfLine_integral_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    ∫ x in Iic (0 : ℝ), deriv f x = f 0 := by
  have h0 : Tendsto f atBot (𝓝 0) := hc.is_zero_at_infty.mono_left atBot_le_cocompact
  rw [integral_Iic_of_hasDerivAt_of_tendsto hf.continuous.continuousWithinAt
    (fun x _ ↦ (hf.differentiable one_ne_zero x).hasDerivAt)
    ((hf.continuous_deriv le_rfl).integrable_of_hasCompactSupport hc.deriv).integrableOn h0,
    sub_zero]

/-- **Orientation is forced** (falsifier of a pointwise orientation in Stokes): the sign-flip
field `o = +` on `(0,∞)`, `-` on `(-∞,0]` gives `∫ o · df = -2 f 0`, nonzero when `f 0 ≠ 0`. -/
theorem signFlip_integral {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    ∫ x, (Ioi (0 : ℝ)).indicator (deriv f) x - (Iic (0 : ℝ)).indicator (deriv f) x =
      -2 * f 0 := by
  have hi : Integrable (deriv f) :=
    (hf.continuous_deriv le_rfl).integrable_of_hasCompactSupport hc.deriv
  rw [integral_sub (hi.indicator measurableSet_Ioi) (hi.indicator measurableSet_Iic),
    integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Iic,
    halfLine_integral_deriv hf hc, negHalfLine_integral_deriv hf hc]
  ring

/-- **Support is forced for the charge**: `θ = d(t · arctan x)` is exact on `ℝ²`, but
`Q t = ∫ ι_t^* θ = ∫ t / (1 + x²) dx = π t` is not conserved. -/
theorem arctan_charge_not_conserved :
    (∫ x : ℝ, (1 : ℝ) * (1 + x ^ 2)⁻¹) - ∫ x : ℝ, (0 : ℝ) * (1 + x ^ 2)⁻¹ = Real.pi := by
  simp [integral_univ_inv_one_add_sq]

/-- **Compact support is forced on a manifold** (not "`η`, `dη` integrable", which suffices on the
whole model): on the boundaryless manifold `(0,1)`, `f x = x` and `f' = 1` are integrable and
`∫ df = 1`. -/
theorem unitInterval_integral_deriv_id : ∫ x in Ioo (0 : ℝ) 1, deriv (fun x : ℝ ↦ x) x = 1 := by
  simp

/-- **Transversality is forced** in the transversal corollary: at a critical zero the region
`{x² ≤ 0} = {0}` is null, so `∫_D f' = 0`, while the would-be boundary term is `± f 0`. (In
11.3.4 itself `{0}` is polyhedral with empty regular boundary, and both sides vanish.) -/
theorem regularValue_forced (f : ℝ → ℝ) : ∫ x in {x : ℝ | x ^ 2 ≤ 0}, deriv f x = 0 :=
  setIntegral_measure_zero _ (measure_mono_null (fun x hx ↦ Set.mem_singleton_iff.2
    ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm hx (sq_nonneg x)))) Real.volume_singleton)

end Falsifiers
