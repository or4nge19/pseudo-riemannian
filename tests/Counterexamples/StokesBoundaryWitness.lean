/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import tests.Counterexamples.StokesWitness
public import PseudoRiemannian.ToMathlib.Geometry.Manifold.DifferentialForm.DensityPositivity

/-!
# Falsifiers of the boundary hypotheses of the Stokes formula

Each theorem here applies a statement of `Stokes.lean` to a datum meeting every hypothesis but
one, and derives `False`; it therefore compiles both that the other hypotheses hold and that the
conclusion fails. The data are those of `tests/Counterexamples/StokesWitness.lean`: the lower
half-plane `A`, the unit segment `K` of the axis, the twisted form `η = ± dx⁰` on `K`, its honest
parametrization `fL : t ↦ (t, 0)` with the outward-first orientation `ĩ`, whose boundary integral
is nonzero (`lhs_ne_zero`), and the `C¹` form `σ = φ(x⁰) ψ(x¹) dx⁰` of `PolyhedronWitness`.

**Boundary independence**, `DifferentialForm.densityIntegral_pullback_eq_of_regularBoundary`:
* `hodd`: the even form `ηe x _ = η x ζ₀`, read against the orientation fields `ξ₀` and `-ξ₀`,
  changes sign (`not_odd_ηe`);
* `hηK`: at `K = ∅` the remaining hypotheses are vacuous (`not_eq_zero_of_notMem_empty`);
* `hfi`: the map `fd`, which is `fL` on `t ≤ 2` and `fL (t - 3)` beyond (the jump at `2` lies
  off `K`, where no regularity is asked), covers `K` twice and doubles the integral
  (`not_injOn_fd`);
* `hfr`: `fL` lands in the interior of the half-plane `Ahi = {x¹ ≤ 1}` (`not_hfr_Ahi`);
* `hcov`: a constant map misses `K` (`not_hcov_fc`);
* `hout`: the inward-first orientation `-ĩ` changes the sign (`not_hout_neg`).

**Integrability of the boundary density**,
`DifferentialForm.densityIntegrable_pullback_of_regularBoundary_of_t2Space`: the smooth twisted
form `ηd = ± dx⁰` has boundary density `-|dt|` along `fL`, not integrable on the line
(`not_densityIntegrable_ηd`); it is a falsifier at `K = ℝ²`, where `A ∩ K` is not compact
(`not_isCompact_inter_univ`), and at `K = ∅` (`not_eq_zero_of_notMem_empty_ηd`).

**The image theorem**, `DifferentialForm.densityIntegral_extDeriv_image_polyhedron_eq`, at the
open half-plane `P = {x¹ < 0}` and `h = id`: its regular boundary is empty, while the integral of
`dσ` over it is that over `A`, nonzero; only `h '' P ∩ K` compact fails
(`not_isCompact_image_Aint_inter`).
-/

@[expose] public section

open Bundle Set Filter MeasureTheory Module Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace DifferentialForm.BoundaryHypothesesWitness

open DifferentialForm.BoundarySideWitness

local instance : Fact (finrank ℝ (Fin 2 → ℝ) = 1 + 1) := ⟨by simp⟩
local instance : Fact (finrank ℝ ℝ = 1) := ⟨by simp⟩
local instance : Fact (finrank ℝ ((Fin 0 → ℝ) × ℝ) = 1) := ⟨by simp⟩

/-! ### The honest parametrization -/

theorem hf_fL (y : ℝ) (_ : fL y ∈ K) : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) 1 fL y :=
  fL.contDiff.contMDiff.contMDiffAt

theorem injective_fL : Injective fL := fun a b h ↦ by simpa [fL] using congrFun h 0

theorem hcov_fL (x₀ : Fin 2 → ℝ) : Measure.hausdorffMeasure ((1 : ℕ) : ℝ)
    (extChartAt 𝓘(ℝ, Fin 2 → ℝ) x₀ '' ((Manifold.regularBoundary 𝓘(ℝ, Fin 2 → ℝ) 1 A ∩ K) \
      range fL ∩ (extChartAt 𝓘(ℝ, Fin 2 → ℝ) x₀).source)) = 0 := by
  rw [sdiff_eq_empty.2 (inter_subset_right.trans K_subset_range_fL)]
  simp

/-- The honest boundary density, read on the model basis, is `-|c|` on `[0, 1]`. -/
theorem lhs_eq_integral : Manifold.densityIntegral 𝓘(ℝ, ℝ)
    (DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀) fun y ↦
      DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL (fun x ↦ η x (ĩ y ξ₀)) y) =
    ∫ y, (Icc (0 : ℝ) 1).indicator
      (fun _ ↦ -|finBasisOfFinrankEq ℝ ℝ (Fact.out : finrank ℝ ℝ = 1) 0|) y
      ∂(finBasisOfFinrankEq ℝ ℝ (Fact.out : finrank ℝ ℝ = 1)).addHaar := by
  rw [Manifold.densityIntegral_modelSpace]
  exact integral_congr_ae (ae_of_all _ fun y ↦ density_f y _)

/-- `proj 0` of the derivative of a map with derivative `fL` is the identity. -/
theorem proj_mfderiv_of_hasFDerivAt {F : ℝ → Fin 2 → ℝ} {y : ℝ}
    (hF : HasFDerivAt F (fL : ℝ →L[ℝ] Fin 2 → ℝ) y) (t : ℝ) :
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) F y t) = t := by
  simp only [mfderiv_eq_fderiv, hF.fderiv]
  exact Pi.single_eq_same (M := fun _ : Fin 2 ↦ ℝ) 0 t

/-- `ζ₀` on an outward vector followed by the derivative of a map with derivative `fL`. -/
theorem frameSign_ζ₀_of_hasFDerivAt {F : ℝ → Fin 2 → ℝ} {y : ℝ}
    (hF : HasFDerivAt F (fL : ℝ →L[ℝ] Fin 2 → ℝ) y) (u : Fin 2 → ℝ) (w : Fin 1 → ℝ) :
    ζ₀.frameSign (Fin.cons u fun l ↦ mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) F y (w l)) =
      (SignType.sign (-(w 0 * u 1)) : ℝ) := by
  have hF' : (Fin.cons u fun l ↦ mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) F y (w l) :
      Fin (1 + 1) → Fin 2 → ℝ) = ![u, fL (w 0)] := by
    funext i
    fin_cases i
    · rfl
    · simp only [mfderiv_eq_fderiv, hF.fderiv]
      rfl
  refine (Module.Basis.frameSign_orientation (Pi.basisFun ℝ (Fin 2)) _).trans ?_
  rw [hF', Basis.det_apply, Matrix.det_fin_two]
  simp [Basis.toMatrix_apply, fL]

/-- The outward-first condition for a map with derivative `fL` at the points of the axis. -/
theorem outward_of_hasFDerivAt {F : ℝ → Fin 2 → ℝ} {y y' : ℝ} (hy : F y = fL y')
    (hF : HasFDerivAt F (fL : ℝ →L[ℝ] Fin 2 → ℝ) y) (ξ : Orientation ℝ ℝ (Fin 1))
    (u : Fin 2 → ℝ) (w : Fin 1 → ℝ)
    (hu : ∀ᶠ v in 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt 𝓘(ℝ, Fin 2 → ℝ) (F y) (F y) + t • v ∉
      extChartAt 𝓘(ℝ, Fin 2 → ℝ) (F y) '' (A ∩ (extChartAt 𝓘(ℝ, Fin 2 → ℝ) (F y)).source)) :
    ξ.frameSign w = (ĩ y ξ).frameSign
      (Fin.cons u fun l ↦ mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) F y (w l)) := by
  rw [hy] at hu
  have hu1 := pos_of_outward y' u hu
  rw [frameSign_fin_one ξ w]
  unfold ĩ
  rcases frameSign_one ξ with h | h
  · rw [ite_eq_left h, Orientation.frameSign_neg, frameSign_ζ₀_of_hasFDerivAt hF u w, h]
    simp [Left.sign_neg, sign_mul, sign_pos hu1]
  · rw [ite_eq_right (by rw [h]; norm_num), frameSign_ζ₀_of_hasFDerivAt hF u w, h]
    simp [Left.sign_neg, sign_mul, sign_pos hu1]

/-- The boundary density of `η` along a map with derivative `fL`: `-|b 0|` over `K`. -/
theorem density_of_hasFDerivAt {F : ℝ → Fin 2 → ℝ} {y : ℝ}
    (hF : HasFDerivAt F (fL : ℝ →L[ℝ] Fin 2 → ℝ) y) (b : Fin 1 → ℝ) :
    DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀) (fun y ↦
      DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) F (fun x ↦ η x (ĩ y ξ₀)) y) y b =
      K.indicator (fun _ ↦ -|b 0|) (F y) := by
  have hζ : (-ζ₀).frameSign ⇑(Pi.basisFun ℝ (Fin 2)) = -1 := by
    rw [Orientation.frameSign_neg, ζ₀, Module.Basis.frameSign_orientation, Basis.det_self]
    simp
  have key : DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀) (fun y ↦
      DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) F (fun x ↦ η x (ĩ y ξ₀)) y) y b =
      ξ₀.frameSign b * ((K.indicator (fun _ ↦ (1 : ℝ)) (F y) *
        (ĩ y ξ₀).frameSign ⇑(Pi.basisFun ℝ (Fin 2))) *
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) F y (b 0))) :=
    (DifferentialForm.orientedDensity_apply _ _ _ _ _).trans rfl
  rw [key, proj_mfderiv_of_hasFDerivAt hF, ĩ_ξ₀, hζ, frameSign_fin_one ξ₀ b, frameSign_ξ₀]
  by_cases h : F y ∈ K
  · rw [indicator_of_mem h, indicator_of_mem h, ← sign_mul_self (b 0)]
    ring
  · simp [indicator_of_notMem h]

/-- The boundary density of `η` along a map that misses `K` at `y` vanishes there. -/
theorem density_of_notMem {F : ℝ → Fin 2 → ℝ} {y : ℝ} (hy : F y ∉ K)
    (ĩ' : ℝ → Orientation ℝ ℝ (Fin 1) → Orientation ℝ (Fin 2 → ℝ) (Fin (1 + 1)))
    (o : ℝ → Orientation ℝ ℝ (Fin 1)) (b : Fin 1 → ℝ) :
    DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) o (fun y ↦
      DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) F (fun x ↦ η x (ĩ' y (o y))) y) y b =
      0 := by
  have key : DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) o (fun y ↦
      DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) F (fun x ↦ η x (ĩ' y (o y))) y) y b =
      (o y).frameSign b * ((K.indicator (fun _ ↦ (1 : ℝ)) (F y) *
        (ĩ' y (o y)).frameSign ⇑(Pi.basisFun ℝ (Fin 2))) *
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) F y (b 0))) :=
    (DifferentialForm.orientedDensity_apply _ _ _ _ _).trans rfl
  rw [key, indicator_of_notMem hy]
  ring

/-- The boundary integral along a parametrization that never meets `K` is `0`. -/
theorem densityIntegral_pullback_eq_zero {g : ℝ → Fin 2 → ℝ} (hg : ∀ y, g y ∉ K)
    (ĩ' : ℝ → Orientation ℝ ℝ (Fin 1) → Orientation ℝ (Fin 2 → ℝ) (Fin (1 + 1)))
    (o : ℝ → Orientation ℝ ℝ (Fin 1)) :
    Manifold.densityIntegral 𝓘(ℝ, ℝ) (DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) o fun y ↦
      DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) g (fun x ↦ η x (ĩ' y (o y))) y) = 0 := by
  have h0 : (DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) o fun y ↦
      DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) g (fun x ↦ η x (ĩ' y (o y))) y) = 0 :=
    funext fun y ↦ Module.Density.ext fun b ↦ density_of_notMem (hg y) ĩ' o b
  rw [h0, Manifold.densityIntegral_zero]

/-- The constant map at `(0, 1)`, which misses `K`. -/
def fc (_ : ℝ) : Fin 2 → ℝ := ![0, 1]

theorem fc_notMem (y : ℝ) : fc y ∉ K := by simp [fc, K]

theorem preimage_fc : fc ⁻¹' K = ∅ :=
  eq_empty_iff_forall_notMem.2 fun y hy ↦ fc_notMem y (mem_preimage.1 hy)

/-! ### Boundary independence -/

/-- **`η = 0` off `K` is forced in boundary independence**: at `K = ∅` every other hypothesis of
`DifferentialForm.densityIntegral_pullback_eq_of_regularBoundary` holds for `fL` and `f₁` alike,
vacuously, and the conclusion fails (`densityIntegral_pullback_ne`). -/
theorem not_eq_zero_of_notMem_empty : ¬ ∀ x ∉ (∅ : Set (Fin 2 → ℝ)), η x = 0 := fun h ↦
  densityIntegral_pullback_ne (DifferentialForm.densityIntegral_pullback_eq_of_regularBoundary
    𝓘(ℝ, Fin 2 → ℝ) (A := A) isClosed_empty η_neg h (f := fL) (fun _ h ↦ h.elim)
    (by rw [preimage_empty]; exact injOn_empty _) (by rw [preimage_empty]; exact isLindelof_empty)
    (fun _ h ↦ h.elim) (fun _ ↦ by simp) (ĩ := ĩ) ⟨∅, fun _ ↦ by simp, fun _ h ↦ h.elim⟩
    (f₁ := f₁) (fun _ h ↦ h.elim) (by rw [preimage_empty]; exact injOn_empty _)
    (by rw [preimage_empty]; exact isLindelof_empty) (fun _ h ↦ h.elim) (fun _ ↦ by simp)
    (ĩ₁ := fun _ _ ↦ ζ₀) ⟨∅, fun _ ↦ by simp, fun _ h ↦ h.elim⟩ (fun _ ↦ ξ₀) (fun _ ↦ o₁))

/-- **`hcov` is forced in boundary independence**: the constant map `fc` meets every other
hypothesis, vacuously, and integrates to `0`. -/
theorem not_hcov_fc : ¬ ∀ x₀ : Fin 2 → ℝ, Measure.hausdorffMeasure ((1 : ℕ) : ℝ)
    (extChartAt 𝓘(ℝ, Fin 2 → ℝ) x₀ '' ((Manifold.regularBoundary 𝓘(ℝ, Fin 2 → ℝ) 1 A ∩ K) \
      range fc ∩ (extChartAt 𝓘(ℝ, Fin 2 → ℝ) x₀).source)) = 0 := fun h ↦
  lhs_ne_zero ((DifferentialForm.densityIntegral_pullback_eq_of_regularBoundary
    𝓘(ℝ, Fin 2 → ℝ) isClosed_K η_neg (fun _ ↦ η_of_notMem) (f := fL) hf_fL
    injective_fL.injOn isLindelof_preimage_fL (fun _ hy ↦ K_subset_regularBoundary hy) hcov_fL
    (ĩ := ĩ) hout_f (f₁ := fc) (fun y hy ↦ (fc_notMem y hy).elim)
    (by rw [preimage_fc]; exact injOn_empty _) (by rw [preimage_fc]; exact isLindelof_empty)
    (fun y hy ↦ (fc_notMem y hy).elim) h (ĩ₁ := ĩ)
    ⟨∅, fun _ ↦ by simp, fun y hy ↦ (fc_notMem y hy).elim⟩ (fun _ ↦ ξ₀) (fun _ ↦ ξ₀)).trans
    (densityIntegral_pullback_eq_zero fc_notMem ĩ (fun _ ↦ ξ₀)))

/-- The orientation-free form `η x ζ₀`, even in the orientation. -/
def ηe (x : Fin 2 → ℝ) (_ : Orientation ℝ (Fin 2 → ℝ) (Fin (1 + 1))) :
    (Fin 2 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
  η x ζ₀

/-- The honest boundary integral `L` of `η` along `fL` is `-|c|` times the measure of `[0, 1]`;
the boundary integral of `η x ζ₀` read against `ξ₀` is `-L`. -/
theorem densityIntegral_ζ₀ : Manifold.densityIntegral 𝓘(ℝ, ℝ)
    (DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀) fun y ↦
      DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL (fun x ↦ η x ζ₀) y) =
    -Manifold.densityIntegral 𝓘(ℝ, ℝ)
    (DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀) fun y ↦
      DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL (fun x ↦ η x (ĩ y ξ₀)) y) := by
  have hp (y : ℝ) (b : Fin 1 → ℝ) : DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀)
      (fun y ↦ DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL (fun x ↦ η x ζ₀) y) y b =
      -DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀) (fun y ↦
        DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL (fun x ↦ η x (ĩ y ξ₀)) y) y b := by
    have k1 : DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀) (fun y ↦
        DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL (fun x ↦ η x ζ₀) y) y b =
        ξ₀.frameSign b * ((K.indicator (fun _ ↦ (1 : ℝ)) (fL y) *
          ζ₀.frameSign ⇑(Pi.basisFun ℝ (Fin 2))) *
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
              (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL y (b 0))) :=
      (DifferentialForm.orientedDensity_apply _ _ _ _ _).trans rfl
    have k2 : DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀) (fun y ↦
        DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL (fun x ↦ η x (ĩ y ξ₀)) y) y b =
        ξ₀.frameSign b * ((K.indicator (fun _ ↦ (1 : ℝ)) (fL y) *
          (ĩ y ξ₀).frameSign ⇑(Pi.basisFun ℝ (Fin 2))) *
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
              (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL y (b 0))) :=
      (DifferentialForm.orientedDensity_apply _ _ _ _ _).trans rfl
    rw [k1, k2, ĩ_ξ₀, Orientation.frameSign_neg]
    ring
  have h : (DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀) fun y ↦
      DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL (fun x ↦ η x ζ₀) y) =
      -(DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀) fun y ↦
        DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL (fun x ↦ η x (ĩ y ξ₀)) y) :=
    funext fun y ↦ Module.Density.ext fun b ↦ hp y b
  exact (congrArg (Manifold.densityIntegral 𝓘(ℝ, ℝ)) h).trans (Manifold.densityIntegral_neg _)

/-- Reading against `-ξ₀` negates the boundary integral of `η x ζ₀`. -/
theorem densityIntegral_neg_ξ₀ : Manifold.densityIntegral 𝓘(ℝ, ℝ)
    (DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ -ξ₀) fun y ↦
      DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL (fun x ↦ η x ζ₀) y) =
    -Manifold.densityIntegral 𝓘(ℝ, ℝ)
    (DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀) fun y ↦
      DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL (fun x ↦ η x ζ₀) y) := by
  have h : (DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ -ξ₀) fun y ↦
      DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL (fun x ↦ η x ζ₀) y) =
      -(DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀) fun y ↦
        DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL (fun x ↦ η x ζ₀) y) := by
    refine funext fun y ↦ Module.Density.ext fun (b : Fin 1 → ℝ) ↦ ?_
    have k1 : DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ -ξ₀) (fun y ↦
        DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL (fun x ↦ η x ζ₀) y) y b =
        (-ξ₀).frameSign b * DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL
          (fun x ↦ η x ζ₀) y b :=
      (DifferentialForm.orientedDensity_apply _ _ _ _ _).trans rfl
    have k2 : DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀) (fun y ↦
        DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL (fun x ↦ η x ζ₀) y) y b =
        ξ₀.frameSign b * DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL
          (fun x ↦ η x ζ₀) y b :=
      (DifferentialForm.orientedDensity_apply _ _ _ _ _).trans rfl
    refine k1.trans (Eq.trans ?_ (congrArg Neg.neg k2.symm))
    rw [Orientation.frameSign_neg]
    ring
  exact (congrArg (Manifold.densityIntegral 𝓘(ℝ, ℝ)) h).trans (Manifold.densityIntegral_neg _)

/-- **Oddness is forced in boundary independence**: the even form `ηe`, with `fL` on both sides
read against `ξ₀` and `-ξ₀`, meets every other hypothesis, while the two boundary integrals have
opposite signs. -/
theorem not_odd_ηe : ¬ ∀ x o, ηe x (-o) = -ηe x o := fun h ↦ by
  have e : Manifold.densityIntegral 𝓘(ℝ, ℝ) (DifferentialForm.orientedDensity 𝓘(ℝ, ℝ)
      (fun _ ↦ ξ₀) fun y ↦
        DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL (fun x ↦ η x ζ₀) y) =
      Manifold.densityIntegral 𝓘(ℝ, ℝ) (DifferentialForm.orientedDensity 𝓘(ℝ, ℝ)
      (fun _ ↦ -ξ₀) fun y ↦
        DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL (fun x ↦ η x ζ₀) y) :=
    DifferentialForm.densityIntegral_pullback_eq_of_regularBoundary 𝓘(ℝ, Fin 2 → ℝ) (A := A)
      isClosed_K h (fun x hx ↦ funext fun _ ↦ by rw [ηe, η_of_notMem hx]; rfl) (f := fL) hf_fL
      injective_fL.injOn isLindelof_preimage_fL (fun _ hy ↦ K_subset_regularBoundary hy) hcov_fL
      (ĩ := ĩ) hout_f (f₁ := fL) hf_fL injective_fL.injOn isLindelof_preimage_fL
      (fun _ hy ↦ K_subset_regularBoundary hy) hcov_fL (ĩ₁ := ĩ) hout_f (fun _ ↦ ξ₀)
      (fun _ ↦ -ξ₀)
  rw [densityIntegral_neg_ξ₀, densityIntegral_ζ₀] at e
  exact lhs_ne_zero (by linarith)

/-- Reading `η` against the inward-first `-ĩ` negates the boundary integral. -/
theorem densityIntegral_neg_ĩ : Manifold.densityIntegral 𝓘(ℝ, ℝ)
    (DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀) fun y ↦
      DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL (fun x ↦ η x (-ĩ y ξ₀)) y) =
    -Manifold.densityIntegral 𝓘(ℝ, ℝ)
    (DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀) fun y ↦
      DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL (fun x ↦ η x (ĩ y ξ₀)) y) := by
  have h : (DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀) fun y ↦
      DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL (fun x ↦ η x (-ĩ y ξ₀)) y) =
      -(DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀) fun y ↦
        DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL (fun x ↦ η x (ĩ y ξ₀)) y) := by
    refine funext fun y ↦ Module.Density.ext fun (b : Fin 1 → ℝ) ↦ ?_
    have k1 : DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀) (fun y ↦
        DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL (fun x ↦ η x (-ĩ y ξ₀)) y) y b =
        ξ₀.frameSign b * ((K.indicator (fun _ ↦ (1 : ℝ)) (fL y) *
          (-ĩ y ξ₀).frameSign ⇑(Pi.basisFun ℝ (Fin 2))) *
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
              (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL y (b 0))) :=
      (DifferentialForm.orientedDensity_apply _ _ _ _ _).trans rfl
    have k2 : DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀) (fun y ↦
        DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL (fun x ↦ η x (ĩ y ξ₀)) y) y b =
        ξ₀.frameSign b * ((K.indicator (fun _ ↦ (1 : ℝ)) (fL y) *
          (ĩ y ξ₀).frameSign ⇑(Pi.basisFun ℝ (Fin 2))) *
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
              (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL y (b 0))) :=
      (DifferentialForm.orientedDensity_apply _ _ _ _ _).trans rfl
    refine k1.trans (Eq.trans ?_ (congrArg Neg.neg k2.symm))
    rw [Orientation.frameSign_neg]
    ring
  exact (congrArg (Manifold.densityIntegral 𝓘(ℝ, ℝ)) h).trans (Manifold.densityIntegral_neg _)

/-- **The outward-first condition is forced in boundary independence**: the inward-first
orientation `-ĩ` of `fL` meets every other hypothesis and flips the sign of the integral. -/
theorem not_hout_neg : ¬ ∃ N : Set ℝ, (∀ y₀ : ℝ, Measure.addHaar
      ((extChartAt 𝓘(ℝ, ℝ) y₀).target ∩ (extChartAt 𝓘(ℝ, ℝ) y₀).symm ⁻¹' N) = 0) ∧
    ∀ y, fL y ∈ K → y ∉ N → ∀ ξ (u : Fin 2 → ℝ) (w : Fin 1 → ℝ),
      (∀ᶠ v in 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt 𝓘(ℝ, Fin 2 → ℝ) (fL y) (fL y) + t • v ∉
        extChartAt 𝓘(ℝ, Fin 2 → ℝ) (fL y) '' (A ∩ (extChartAt 𝓘(ℝ, Fin 2 → ℝ) (fL y)).source)) →
      ξ.frameSign w = (-ĩ y ξ).frameSign
        (Fin.cons u fun l ↦ mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL y (w l)) := fun h ↦ by
  have e : Manifold.densityIntegral 𝓘(ℝ, ℝ) (DifferentialForm.orientedDensity 𝓘(ℝ, ℝ)
      (fun _ ↦ ξ₀) fun y ↦
        DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL (fun x ↦ η x (-ĩ y ξ₀)) y) =
      Manifold.densityIntegral 𝓘(ℝ, ℝ) (DifferentialForm.orientedDensity 𝓘(ℝ, ℝ)
      (fun _ ↦ ξ₀) fun y ↦
        DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL (fun x ↦ η x (ĩ y ξ₀)) y) :=
    DifferentialForm.densityIntegral_pullback_eq_of_regularBoundary 𝓘(ℝ, Fin 2 → ℝ) (A := A)
      isClosed_K η_neg (fun _ ↦ η_of_notMem) (f := fL) hf_fL injective_fL.injOn
      isLindelof_preimage_fL (fun _ hy ↦ K_subset_regularBoundary hy) hcov_fL
      (ĩ := fun y ξ ↦ -ĩ y ξ) h (f₁ := fL) hf_fL injective_fL.injOn isLindelof_preimage_fL
      (fun _ hy ↦ K_subset_regularBoundary hy) hcov_fL (ĩ₁ := ĩ) hout_f (fun _ ↦ ξ₀) (fun _ ↦ ξ₀)
  rw [densityIntegral_neg_ĩ] at e
  exact lhs_ne_zero (by linarith)

/-- The half-plane `{x¹ ≤ 1}`, whose interior contains `K`. -/
def Ahi : Set (Fin 2 → ℝ) := {p | p 1 ≤ 1}

theorem mem_interior_Ahi {x : Fin 2 → ℝ} (hx : x 1 < 1) : x ∈ interior Ahi :=
  interior_maximal (t := {q : Fin 2 → ℝ | q 1 < 1}) (fun q (hq : q 1 < 1) ↦ (le_of_lt hq : q 1 ≤ 1))
    (isOpen_lt (continuous_apply 1) continuous_const) hx

theorem regularBoundary_Ahi_inter_K : Manifold.regularBoundary 𝓘(ℝ, Fin 2 → ℝ) 1 Ahi ∩ K = ∅ :=
  eq_empty_iff_forall_notMem.2 fun x hx ↦ Manifold.notMem_interior_of_mem_regularBoundary hx.1
    (mem_interior_Ahi (by rw [hx.2.2]; exact zero_lt_one))

/-- No vector is outward from `Ahi` at a point of its interior. -/
theorem not_outward_Ahi {x : Fin 2 → ℝ} (hx : x 1 < 1) (u : Fin 2 → ℝ) :
    ¬ ∀ᶠ v in 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt 𝓘(ℝ, Fin 2 → ℝ) x x + t • v ∉
      extChartAt 𝓘(ℝ, Fin 2 → ℝ) x '' (Ahi ∩ (extChartAt 𝓘(ℝ, Fin 2 → ℝ) x).source) := fun h ↦ by
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq,
    PartialEquiv.refl_source, inter_univ, image_id] at h
  have ht : Tendsto (fun t : ℝ ↦ x + t • u) (𝓝[>] 0) (𝓝 x) := by
    simpa using ((by fun_prop : Continuous fun t : ℝ ↦ x + t • u).tendsto 0).mono_left
      nhdsWithin_le_nhds
  obtain ⟨t, h1, h2⟩ := (h.self_of_nhds.and
    (ht.eventually (interior_mem_nhds.1 (isOpen_interior.mem_nhds (mem_interior_Ahi hx))))).exists
  exact h1 h2

/-- **`hfr` is forced in boundary independence**: for `Ahi`, `fL` meets every other hypothesis
(no vector is outward at the points of `K`, and `∂Ahi ∩ K = ∅` is covered by anything), and so
does the constant `fc`, while their integrals differ. -/
theorem not_hfr_Ahi : ¬ ∀ y, fL y ∈ K → fL y ∈ Manifold.regularBoundary 𝓘(ℝ, Fin 2 → ℝ) 1 Ahi :=
  fun h ↦ lhs_ne_zero ((DifferentialForm.densityIntegral_pullback_eq_of_regularBoundary
    𝓘(ℝ, Fin 2 → ℝ) (A := Ahi) isClosed_K η_neg (fun _ ↦ η_of_notMem) (f := fL) hf_fL
    injective_fL.injOn isLindelof_preimage_fL h
    (fun _ ↦ by rw [regularBoundary_Ahi_inter_K]; simp) (ĩ := ĩ)
    ⟨∅, fun _ ↦ by simp, fun y hy _ _ u _ hu ↦
      (not_outward_Ahi (by rw [hy.2]; exact zero_lt_one) u hu).elim⟩
    (f₁ := fc) (fun y hy ↦ (fc_notMem y hy).elim) (by rw [preimage_fc]; exact injOn_empty _)
    (by rw [preimage_fc]; exact isLindelof_empty) (fun y hy ↦ (fc_notMem y hy).elim)
    (fun _ ↦ by rw [regularBoundary_Ahi_inter_K]; simp) (ĩ₁ := ĩ)
    ⟨∅, fun _ ↦ by simp, fun y hy ↦ (fc_notMem y hy).elim⟩ (fun _ ↦ ξ₀) (fun _ ↦ ξ₀)).trans
    (densityIntegral_pullback_eq_zero fc_notMem ĩ (fun _ ↦ ξ₀)))

/-- The double cover of `K`: `fL` on `t ≤ 2` and `fL (t - 3)` beyond. Its jump at `2` lies off
`K`, where no regularity is asked. -/
def fd (t : ℝ) : Fin 2 → ℝ := fL (t - if t ≤ 2 then 0 else 3)

theorem fd_eventuallyEq {y : ℝ} (hy : y ≠ 2) :
    fd =ᶠ[𝓝 y] fun t ↦ fL (t - if y ≤ 2 then 0 else 3) := by
  rcases hy.lt_or_gt with h | h
  · filter_upwards [eventually_lt_nhds h] with t ht
    simp [fd, ht.le, h.le]
  · filter_upwards [eventually_gt_nhds h] with t ht
    simp [fd, not_le.2 ht, not_le.2 h]

theorem hasFDerivAt_fL_sub (c y : ℝ) :
    HasFDerivAt (fun t : ℝ ↦ fL (t - c)) (fL : ℝ →L[ℝ] Fin 2 → ℝ) y :=
  (fL.hasFDerivAt.sub_const (fL c)).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ map_sub fL t c)

theorem hasFDerivAt_fd {y : ℝ} (hy : y ≠ 2) : HasFDerivAt fd (fL : ℝ →L[ℝ] Fin 2 → ℝ) y :=
  (hasFDerivAt_fL_sub _ y).congr_of_eventuallyEq (fd_eventuallyEq hy)

theorem fd_mem_K {y : ℝ} : fd y ∈ K ↔ y - (if y ≤ 2 then 0 else 3) ∈ Icc (0 : ℝ) 1 := fL_mem_K

theorem ne_two_of_fd_mem {y : ℝ} (hy : fd y ∈ K) : y ≠ 2 := by
  rintro rfl
  have h := fd_mem_K.1 hy
  norm_num at h

theorem hf_fd (y : ℝ) (hy : fd y ∈ K) : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) 1 fd y := by
  have hc : ContDiff ℝ 1 fun t : ℝ ↦ fL (t - if y ≤ 2 then 0 else 3) :=
    fL.contDiff.comp (contDiff_id.sub contDiff_const)
  exact (hc.contMDiff y).congr_of_eventuallyEq (fd_eventuallyEq (ne_two_of_fd_mem hy))

theorem K_subset_range_fd : K ⊆ range fd := fun p hp ↦ by
  obtain ⟨t, rfl⟩ := K_subset_range_fL hp
  have ht : t ≤ 2 := ((fL_mem_K.1 hp).2).trans (by norm_num)
  exact ⟨t, by simp [fd, ht]⟩

theorem hout_fd : ∃ N : Set ℝ, (∀ y₀ : ℝ, Measure.addHaar
      ((extChartAt 𝓘(ℝ, ℝ) y₀).target ∩ (extChartAt 𝓘(ℝ, ℝ) y₀).symm ⁻¹' N) = 0) ∧
    ∀ y, fd y ∈ K → y ∉ N → ∀ ξ (u : Fin 2 → ℝ) (w : Fin 1 → ℝ),
      (∀ᶠ v in 𝓝 u, ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt 𝓘(ℝ, Fin 2 → ℝ) (fd y) (fd y) + t • v ∉
        extChartAt 𝓘(ℝ, Fin 2 → ℝ) (fd y) '' (A ∩ (extChartAt 𝓘(ℝ, Fin 2 → ℝ) (fd y)).source)) →
      ξ.frameSign w = (ĩ y ξ).frameSign
        (Fin.cons u fun l ↦ mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fd y (w l)) :=
  ⟨∅, fun _ ↦ by simp, fun y hyK _ ξ u w hu ↦
    outward_of_hasFDerivAt (F := fd) (y' := y - if y ≤ 2 then 0 else 3) rfl
      (hasFDerivAt_fd (ne_two_of_fd_mem hyK)) ξ u w hu⟩

/-- `fd` meets `K` over `[0, 1]` and over `[3, 4]`. -/
theorem indicator_K_fd (y c : ℝ) : K.indicator (fun _ ↦ c) (fd y) =
    (Icc (0 : ℝ) 1).indicator (fun _ ↦ c) y + (Icc (0 : ℝ) 1).indicator (fun _ ↦ c) (y - 3) := by
  by_cases hy : y ≤ 2
  · have h3 : y - 3 ∉ Icc (0 : ℝ) 1 := fun h ↦ by linarith [h.1]
    by_cases h : y ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem (fd_mem_K.2 (by rwa [ite_eq_left hy, sub_zero])),
        indicator_of_mem h, indicator_of_notMem h3, add_zero]
    · rw [indicator_of_notMem (fun h' ↦ h (by simpa [hy] using fd_mem_K.1 h')),
        indicator_of_notMem h, indicator_of_notMem h3, add_zero]
  · have h0 : y ∉ Icc (0 : ℝ) 1 := fun h ↦ hy (h.2.trans (by norm_num))
    by_cases h : y - 3 ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem (fd_mem_K.2 (by rwa [ite_eq_right hy])), indicator_of_mem h,
        indicator_of_notMem h0, zero_add]
    · rw [indicator_of_notMem (fun h' ↦ h (by simpa [hy] using fd_mem_K.1 h')),
        indicator_of_notMem h, indicator_of_notMem h0, add_zero]

/-- The boundary density of the double cover: `-|b 0|` on `[0, 1] ∪ [3, 4]`. -/
theorem density_fd (y : ℝ) (b : Fin 1 → ℝ) :
    DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀) (fun y ↦
      DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fd (fun x ↦ η x (ĩ y ξ₀)) y) y b =
      (Icc (0 : ℝ) 1).indicator (fun _ ↦ -|b 0|) y +
        (Icc (0 : ℝ) 1).indicator (fun _ ↦ -|b 0|) (y - 3) := by
  rw [← indicator_K_fd]
  by_cases hK : fd y ∈ K
  · exact density_of_hasFDerivAt (hasFDerivAt_fd (ne_two_of_fd_mem hK)) b
  · rw [density_of_notMem hK ĩ (fun _ ↦ ξ₀) b, indicator_of_notMem hK]

/-- The double cover integrates to twice the honest boundary integral. -/
theorem rhs_fd : Manifold.densityIntegral 𝓘(ℝ, ℝ) (DifferentialForm.orientedDensity 𝓘(ℝ, ℝ)
      (fun _ ↦ ξ₀) fun y ↦
        DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fd (fun x ↦ η x (ĩ y ξ₀)) y) =
    2 * Manifold.densityIntegral 𝓘(ℝ, ℝ) (DifferentialForm.orientedDensity 𝓘(ℝ, ℝ)
      (fun _ ↦ ξ₀) fun y ↦
        DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL (fun x ↦ η x (ĩ y ξ₀)) y) := by
  have hi : Integrable ((Icc (0 : ℝ) 1).indicator
      fun _ ↦ -|finBasisOfFinrankEq ℝ ℝ (Fact.out : finrank ℝ ℝ = 1) 0|)
      (finBasisOfFinrankEq ℝ ℝ (Fact.out : finrank ℝ ℝ = 1)).addHaar :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  rw [lhs_eq_integral, Manifold.densityIntegral_modelSpace]
  rw [integral_congr_ae (ae_of_all _ fun y ↦ density_fd y _), integral_add hi
    (hi.comp_sub_right 3), integral_sub_right_eq_self]
  ring

/-- **Injectivity is forced in boundary independence**: the double cover `fd` meets every other
hypothesis and integrates to twice the honest integral. -/
theorem not_injOn_fd : ¬ InjOn fd (fd ⁻¹' K) := fun h ↦ by
  have e : Manifold.densityIntegral 𝓘(ℝ, ℝ) (DifferentialForm.orientedDensity 𝓘(ℝ, ℝ)
      (fun _ ↦ ξ₀) fun y ↦
        DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL (fun x ↦ η x (ĩ y ξ₀)) y) =
      Manifold.densityIntegral 𝓘(ℝ, ℝ) (DifferentialForm.orientedDensity 𝓘(ℝ, ℝ)
      (fun _ ↦ ξ₀) fun y ↦
        DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fd (fun x ↦ η x (ĩ y ξ₀)) y) :=
    DifferentialForm.densityIntegral_pullback_eq_of_regularBoundary
      𝓘(ℝ, Fin 2 → ℝ) (A := A) isClosed_K η_neg (fun _ ↦ η_of_notMem) (f := fL) hf_fL
      injective_fL.injOn isLindelof_preimage_fL (fun _ hy ↦ K_subset_regularBoundary hy) hcov_fL
      (ĩ := ĩ) hout_f (f₁ := fd) hf_fd h (HereditarilyLindelofSpace.isLindelof _)
      (fun _ hy ↦ K_subset_regularBoundary hy)
      (fun _ ↦ by rw [sdiff_eq_empty.2 (inter_subset_right.trans K_subset_range_fd)]; simp)
      (ĩ₁ := ĩ) hout_fd (fun _ ↦ ξ₀) (fun _ ↦ ξ₀)
  rw [rhs_fd] at e
  exact lhs_ne_zero (by linarith)

/-! ### Integrability of the boundary density -/

/-- The smooth twisted form `± dx⁰`, nowhere zero. -/
def ηd (_ : Fin 2 → ℝ) (ζ : Orientation ℝ (Fin 2 → ℝ) (Fin (1 + 1))) :
    (Fin 2 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
  ζ.frameSign ⇑(Pi.basisFun ℝ (Fin 2)) •
    ContinuousAlternatingMap.ofSubsingleton ℝ (Fin 2 → ℝ) ℝ (0 : Fin 1)
      (ContinuousLinearMap.proj 0)

theorem ηd_neg (x : Fin 2 → ℝ) (ζ : Orientation ℝ (Fin 2 → ℝ) (Fin (1 + 1))) :
    ηd x (-ζ) = -ηd x ζ := by
  ext v
  simp [ηd, Orientation.frameSign_neg]

theorem contMDiffAt_ηd (x : Fin 2 → ℝ) : ∃ o : Orientation ℝ (Fin 2 → ℝ) (Fin (1 + 1)),
    ContMDiffAt 𝓘(ℝ, Fin 2 → ℝ) (𝓘(ℝ, Fin 2 → ℝ).prod 𝓘(ℝ, (Fin 2 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ)) 1
      (fun y ↦ TotalSpace.mk' ((Fin 2 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ) (E := fun y : Fin 2 → ℝ ↦
        TangentSpace 𝓘(ℝ, Fin 2 → ℝ) y [⋀^Fin 1]→L[ℝ] Trivial (Fin 2 → ℝ) ℝ y) y (ηd y
          (if 0 < (tangentCoordChange 𝓘(ℝ, Fin 2 → ℝ) x y y).det then o else -o))) x := by
  refine ⟨ζ₀, ?_⟩
  have hdet (y : Fin 2 → ℝ) : (tangentCoordChange 𝓘(ℝ, Fin 2 → ℝ) x y y).det = 1 := by
    rw [tangentCoordChange, tangentBundleCore_coordChange_model_space]
    simp [ContinuousLinearMap.det]
  have hread : (fun y ↦ (trivializationAt ((Fin 2 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ)
      (fun y : Fin 2 → ℝ ↦ TangentSpace 𝓘(ℝ, Fin 2 → ℝ) y [⋀^Fin 1]→L[ℝ]
        Trivial (Fin 2 → ℝ) ℝ y) x ⟨y, ηd y
          (if 0 < (tangentCoordChange 𝓘(ℝ, Fin 2 → ℝ) x y y).det then ζ₀ else -ζ₀)⟩).2) =
      fun y ↦ ηd y (if 0 < (tangentCoordChange 𝓘(ℝ, Fin 2 → ℝ) x y y).det then ζ₀ else -ζ₀) := by
    funext y
    simp only [FiberBundle.trivializationAt_continuousAlternatingMap_apply]
    exact inCoordinates_tangent_trivial_modelSpace x y _
  have hconst : (fun y ↦ ηd y
      (if 0 < (tangentCoordChange 𝓘(ℝ, Fin 2 → ℝ) x y y).det then ζ₀ else -ζ₀)) =
      fun _ ↦ ηd x ζ₀ := by
    funext y
    rw [hdet, ite_eq_left zero_lt_one]
    rfl
  rw [← contMDiffWithinAt_univ]
  refine contMDiffWithinAt_section_iff.2 ?_
  rw [hread, hconst]
  exact contMDiffWithinAt_const

/-- The axis lies in the regular boundary of the lower half-plane. -/
theorem axis_subset_regularBoundary {x : Fin 2 → ℝ} (hx : x 1 = 0) :
    x ∈ Manifold.regularBoundary 𝓘(ℝ, Fin 2 → ℝ) 1 A := by
  refine ⟨univ, univ_mem, id, contMDiff_id.contMDiffOn, injOn_id _, ?_,
    ContinuousLinearMap.proj 1, fun h ↦ by simpa using congrArg (fun L ↦ L (Pi.single 1 1)) h,
    ?_⟩
  · rw [mfderiv_id]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  · rw [map_id]
    exact congrArg (nhdsWithin x) (Set.ext fun y ↦ by simp [A, hx])

/-- The outward-first condition for `fL` holds at every parameter. -/
theorem hout_fL_univ (S : Set (Fin 2 → ℝ)) : ∃ N : Set ℝ, (∀ y₀ : ℝ, Measure.addHaar
      ((extChartAt 𝓘(ℝ, ℝ) y₀).target ∩ (extChartAt 𝓘(ℝ, ℝ) y₀).symm ⁻¹' N) = 0) ∧
    ∀ y, fL y ∈ S → y ∉ N → ∀ ξ (u : Fin 2 → ℝ) (w : Fin 1 → ℝ),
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

/-- The boundary density of `ηd` along `fL` is `-|b 0|` everywhere. -/
theorem density_ηd (y : ℝ) (b : Fin 1 → ℝ) :
    DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀) (fun y ↦
      DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL (fun x ↦ ηd x (ĩ y ξ₀)) y) y b =
      -|b 0| := by
  have hζ : (-ζ₀).frameSign ⇑(Pi.basisFun ℝ (Fin 2)) = -1 := by
    rw [Orientation.frameSign_neg, ζ₀, Module.Basis.frameSign_orientation, Basis.det_self]
    simp
  have key : DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀) (fun y ↦
      DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL (fun x ↦ ηd x (ĩ y ξ₀)) y) y b =
      ξ₀.frameSign b * ((ĩ y ξ₀).frameSign ⇑(Pi.basisFun ℝ (Fin 2)) *
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL y (b 0))) :=
    (DifferentialForm.orientedDensity_apply _ _ _ _ _).trans rfl
  rw [key, proj_mfderiv_fL, ĩ_ξ₀, hζ, frameSign_fin_one ξ₀ b, frameSign_ξ₀,
    ← sign_mul_self (b 0)]
  ring

/-- **The boundary density of `ηd` along `fL` is not integrable**: it is the nonzero constant
`-|c|` on the model basis, against a Haar measure of infinite mass. -/
theorem not_densityIntegrable_ηd : ¬ Manifold.DensityIntegrable 𝓘(ℝ, ℝ)
    (DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀) fun y ↦
      DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL (fun x ↦ ηd x (ĩ y ξ₀)) y) := by
  intro hi
  have hP : Manifold.IsChartPartition 𝓘(ℝ, ℝ) {(0 : ℝ)} (fun _ ↦ univ)
      {x | DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀) (fun y ↦
        DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL (fun x ↦ ηd x (ĩ y ξ₀)) y) x ≠
          0} :=
    ⟨countable_singleton 0, fun _ _ ↦ by simp, fun _ _ ↦ by simp,
      pairwiseDisjoint_singleton _ _, fun _ ↦ by simp⟩
  have h1 := ((Manifold.densityIntegrable_iff 𝓘(ℝ, ℝ) hP).1 hi).1 0 (mem_singleton 0)
  have hcd : Manifold.chartDensity 𝓘(ℝ, ℝ) (DifferentialForm.orientedDensity 𝓘(ℝ, ℝ)
      (fun _ ↦ ξ₀) fun y ↦ DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fL
        (fun x ↦ ηd x (ĩ y ξ₀)) y) 0 =
        fun _ ↦ -|finBasisOfFinrankEq ℝ ℝ (Fact.out : finrank ℝ ℝ = 1) 0| := by
    funext y
    unfold Manifold.chartDensity Manifold.chartValue
    exact (density_ηd _ _).trans (congrArg (fun t ↦ -|t|) (tcc_model 0 _ _))
  simp only [hcd, extChartAt_model_space_eq_id, PartialEquiv.refl_target, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, preimage_univ, inter_univ, integrableOn_univ] at h1
  rcases integrable_const_iff.1 h1 with h | h
  · exact Basis.ne_zero _ 0 (abs_eq_zero.1 (neg_eq_zero.1 h))
  · exact (@measure_ne_top _ _ _ h univ) (measure_univ_of_isAddLeftInvariant _)

/-- **Compactness of `A ∩ K` is forced in the integrability of the boundary density**: at
`K = ℝ²` the smooth `ηd` and `fL` meet every other hypothesis of
`DifferentialForm.densityIntegrable_pullback_of_regularBoundary_of_t2Space`, and the boundary
density is not integrable (`not_densityIntegrable_ηd`). -/
theorem not_isCompact_inter_univ : ¬ IsCompact (A ∩ univ) := fun h ↦
  not_densityIntegrable_ηd
    (DifferentialForm.densityIntegrable_pullback_of_regularBoundary_of_t2Space
      𝓘(ℝ, Fin 2 → ℝ) (A := A) (K := univ) ηd_neg (fun _ h ↦ (h trivial).elim)
      (fun x _ ↦ let ⟨_, _, _, _, hx⟩ := PolyhedronWitness.polyhedral x
        Manifold.isLocallyPolyhedralAt_of_eventuallyEq hx) h (fun x _ ↦ contMDiffAt_ηd x)
      (f := fL) (fun _ _ ↦ fL.contDiff.contMDiff.contMDiffAt) injective_fL.injOn
      (fun y _ ↦ axis_subset_regularBoundary (by simp [fL])) (ĩ := ĩ) (hout_fL_univ univ)
      (fun _ ↦ ξ₀))

/-- **`η = 0` off `K` is forced in the integrability of the boundary density**: at `K = ∅`
every other hypothesis is vacuous, and the boundary density of `ηd` along `fL` is not
integrable. -/
theorem not_eq_zero_of_notMem_empty_ηd : ¬ ∀ x ∉ (∅ : Set (Fin 2 → ℝ)), ηd x = 0 := fun h ↦
  not_densityIntegrable_ηd
    (DifferentialForm.densityIntegrable_pullback_of_regularBoundary_of_t2Space
      𝓘(ℝ, Fin 2 → ℝ) (A := A) (K := ∅) ηd_neg h (fun _ h ↦ h.2.elim)
      (by rw [inter_empty]; exact isCompact_empty) (fun _ h ↦ h.2.elim) (f := fL)
      (fun _ h ↦ h.elim) (by rw [preimage_empty]; exact injOn_empty _) (fun _ h ↦ h.elim)
      (ĩ := ĩ) ⟨∅, fun _ ↦ by simp, fun _ h ↦ h.elim⟩ (fun _ ↦ ξ₀))

end DifferentialForm.BoundaryHypothesesWitness

/-! ### The image theorem -/

namespace DifferentialForm.ImageHypothesesWitness

open DifferentialForm.BoundarySideWitness DifferentialForm.PolyhedronWitness
  DifferentialForm.BoundaryHypothesesWitness

local instance : Fact (finrank ℝ (Fin 2 → ℝ) = 1 + 1) := ⟨by simp⟩
local instance : Fact (finrank ℝ ℝ = 1) := ⟨by simp⟩

/-- The open lower half-plane, the interior of `A`. -/
def Aint : Set (Fin 2 → ℝ) := {p | p 1 < 0}

theorem isOpen_Aint : IsOpen Aint := isOpen_lt (continuous_apply 1) continuous_const

theorem interior_A : interior A = Aint := by
  have h := (isOpenMap_eval (X := fun _ : Fin 2 ↦ ℝ) 1).preimage_interior_eq_interior_preimage
    (continuous_apply 1) (Iic 0)
  rw [interior_Iic] at h
  have e1 : A = Function.eval 1 ⁻¹' Iic (0 : ℝ) := by
    ext p
    simp [A]
  have e2 : Aint = Function.eval 1 ⁻¹' Iio (0 : ℝ) := by
    ext p
    simp [Aint]
  rw [e1, e2, h]

theorem regularBoundary_Aint : Manifold.regularBoundary 𝓘(ℝ, Fin 2 → ℝ) 1 Aint = ∅ :=
  eq_empty_iff_forall_notMem.2 fun x hx ↦ Manifold.notMem_interior_of_mem_regularBoundary hx
    (by
      rw [isOpen_Aint.interior_eq]
      exact Manifold.regularBoundary_subset 𝓘(ℝ, Fin 2 → ℝ) 1 Aint hx)

/-- The constant map at `(0, 5)`, which misses `Ksq`. -/
def fc5 (_ : ℝ) : Fin 2 → ℝ := ![0, 5]

theorem fc5_notMem (y : ℝ) : fc5 y ∉ Ksq := fun h ↦ by
  have h1 := h.2.2
  norm_num [fc5] at h1

open Classical in
/-- The integral of `dσ` over the open half-plane is the honest boundary integral along `fL`,
nonzero: the frontier of `A` is null. -/
theorem lhs_Aint_ne_zero : Manifold.densityIntegral 𝓘(ℝ, Fin 2 → ℝ)
    (DifferentialForm.orientedDensity 𝓘(ℝ, Fin 2 → ℝ) (fun _ ↦ -ζ₀)
      fun x ↦ if x ∈ id '' Aint then DifferentialForm.extDeriv 𝓘(ℝ, Fin 2 → ℝ) σ x else 0) ≠ 0 := by
  have hsplit (B : Set (Fin 2 → ℝ)) : DifferentialForm.orientedDensity 𝓘(ℝ, Fin 2 → ℝ)
      (fun _ ↦ -ζ₀) (fun x ↦ if x ∈ B then DifferentialForm.extDeriv 𝓘(ℝ, Fin 2 → ℝ) σ x
        else 0) = fun x ↦ if x ∈ B then DifferentialForm.orientedDensity 𝓘(ℝ, Fin 2 → ℝ)
          (fun _ ↦ -ζ₀) (DifferentialForm.extDeriv 𝓘(ℝ, Fin 2 → ℝ) σ) x else 0 := by
    refine funext fun x ↦ Module.Density.ext fun b ↦ ?_
    by_cases hx : x ∈ B <;> simp [hx]
  have hA := DifferentialForm.densityIntegral_extDeriv_image_polyhedron_eq (f := fL)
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
      exact measure_empty) (by simpa only [image_id] using hout_fL)
  rw [image_id, hsplit] at hA ⊢
  rw [Manifold.densityIntegral_ite_mem_eq_of_interior_subset 𝓘(ℝ, Fin 2 → ℝ)
    (ρ := DifferentialForm.orientedDensity 𝓘(ℝ, Fin 2 → ℝ) (fun _ ↦ -ζ₀)
      (DifferentialForm.extDeriv 𝓘(ℝ, Fin 2 → ℝ) σ)) (K := Ksq) (Z := ∅)
    (fun x hx ↦ Module.Density.ext fun b ↦ by
      simp [DifferentialForm.extDeriv_apply_eq_zero_of_forall_mem
        𝓘(ℝ, Fin 2 → ℝ) isCompact_Ksq.isClosed.isOpen_compl (fun y hy ↦ σ_of_notMem hy) hx])
    (fun x _ _ ↦ let ⟨_, _, _, _, hx⟩ := polyhedral x
      Manifold.isLocallyPolyhedralAt_of_eventuallyEq hx) (fun _ ↦ by simp)
    interior_A.subset (fun x (hx : x 1 < 0) ↦ (le_of_lt hx : x 1 ≤ 0)), hA]
  exact lhs_fL_ne_zero

/-- **Compactness of `h '' P ∩ K` is forced in the image theorem**: at the open half-plane
`P = Aint`, `h = id`, `R = A`, every other hypothesis of
`DifferentialForm.densityIntegral_extDeriv_image_polyhedron_eq` holds for `σ`, `K = Ksq` and a
parametrization `fc5` missing `Ksq` (the regular boundary of `Aint` is empty), while the integral
of `dσ` over `Aint` is nonzero (`lhs_Aint_ne_zero`). -/
theorem not_isCompact_image_Aint_inter : ¬ IsCompact (id '' Aint ∩ Ksq) := fun hPK ↦ by
  classical
  refine lhs_Aint_ne_zero ((DifferentialForm.densityIntegral_extDeriv_image_polyhedron_eq
    (I₀ := 𝓘(ℝ, ℝ)) (f := fc5) (o₀ := fun _ ↦ ξ₀) (h := id) (R := A) (P := Aint) isCompact_Ksq
    (fun x hx ↦ ⟨1, 0, fun _ ↦ Fin.elim0, fun _ ↦ Fin.elim0, by
      simp only [iInter_of_empty, iUnion_const]
      exact eventuallyEqSet_univ.2 (isOpen_Aint.mem_nhds hx)⟩) convex_A isClosed_A contDiffOn_id
    (fun y _ ↦ ⟨ContinuousLinearEquiv.refl ℝ _, hasFDerivWithinAt_id y Aint⟩) (injOn_id Aint)
    (fun _ hy ↦ continuousWithinAt_id.congr_of_mem (fun _ hz ↦ invFunOn_eq hz) hy.1)
    (fun x (hx : x 1 < 0) ↦ (le_of_lt hx : x 1 ≤ 0)) hPK (fun _ hx ↦ σ_of_notMem hx)
    (fun x hx ↦ contMDiffWithinAt_σ x (le_of_lt (by simpa [Aint] using hx.1))) (-ζ₀)
    (fun y hy ↦ (fc5_notMem y hy).elim)
    (fun y hy ↦ (fc5_notMem y hy).elim)
    (HereditarilyLindelofSpace.isLindelof _) (fun y hy ↦ (fc5_notMem y hy).elim)
    (by rw [regularBoundary_Aint]; simp)
    ⟨∅, fun _ ↦ by simp, fun y hy ↦ (fc5_notMem y hy).elim⟩).trans ?_)
  have h0 : DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀)
      (DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fc5 σ) = 0 := by
    refine funext fun y ↦ Module.Density.ext fun (b : Fin 1 → ℝ) ↦ ?_
    have key : DifferentialForm.orientedDensity 𝓘(ℝ, ℝ) (fun _ ↦ ξ₀)
        (DifferentialForm.pullback 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fc5 σ) y b =
        ξ₀.frameSign b * ((if fc5 y 1 ≤ 0 then φ (fc5 y 0) * ψ (fc5 y 1) else 0) *
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℝ) fc5 y (b 0))) :=
      (DifferentialForm.orientedDensity_apply _ _ _ _ _).trans rfl
    have h5 : ¬ fc5 y 1 ≤ 0 := by norm_num [fc5]
    rw [key, ite_eq_right h5, zero_mul, mul_zero]
    rfl
  rw [h0, Manifold.densityIntegral_zero]

end DifferentialForm.ImageHypothesesWitness
