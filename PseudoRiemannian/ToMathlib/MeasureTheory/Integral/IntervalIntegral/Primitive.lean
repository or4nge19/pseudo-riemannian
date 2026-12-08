/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The primitive of a function continuous on a closed interval

For `f` continuous on `[a, b]`, the primitive `x ↦ ∫_a^x f` is continuous on `[a, b]`
(**`intervalIntegral.continuousOn_primitive_interval`**) and has derivative `f x` at every interior
point `x` (**`intervalIntegral.integral_hasDerivAt_right`**). These are the forms in which
monotonicity arguments on `[a, b]` use the fundamental theorem of calculus, with `f` known only on
the closed interval.

The upstream home is `Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean`, next
to `intervalIntegral.integral_hasDerivAt_right`.

## Main statements

* `ContinuousOn.continuousOn_primitive_Icc`, `ContinuousOn.hasDerivAt_primitive_of_mem_Ioo`.
* `ContinuousOn.hasDerivAt_primitive_of_isOpen`: the same on an open order-connected set, from
  any base point in it.
-/

public section

open Set MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {a b : ℝ}

/-- The primitive `x ↦ ∫_a^x f` of a function continuous on `[a, b]` is continuous on `[a, b]`. -/
theorem ContinuousOn.continuousOn_primitive_Icc (hf : ContinuousOn f (Icc a b)) (hab : a ≤ b) :
    ContinuousOn (fun x ↦ ∫ t in a..x, f t) (Icc a b) := by
  have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := a) (b := b)
    (f := f) (by rw [uIcc_of_le hab]; exact hf.integrableOn_Icc)
  rwa [uIcc_of_le hab] at this

/-- **Fundamental theorem of calculus at an interior point**: the primitive of a function
continuous on `[a, b]` has derivative `f x` at every `x ∈ (a, b)`. -/
theorem ContinuousOn.hasDerivAt_primitive_of_mem_Ioo [CompleteSpace E]
    (hf : ContinuousOn f (Icc a b)) {x : ℝ} (hx : x ∈ Ioo a b) :
    HasDerivAt (fun y ↦ ∫ t in a..y, f t) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right
    ((hf.mono (by rw [uIcc_of_le hx.1.le]; exact Icc_subset_Icc_right hx.2.le)).intervalIntegrable)
    ((hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
    (hf.continuousAt (Icc_mem_nhds hx.1 hx.2))

/-- **Fundamental theorem of calculus on an open interval**: for `f` continuous on an open
order-connected set `U`, the primitive `x ↦ ∫_u^x f` from any `u ∈ U` has derivative `f x` at
every `x ∈ U`. -/
theorem ContinuousOn.hasDerivAt_primitive_of_isOpen [CompleteSpace E] {U : Set ℝ}
    (hf : ContinuousOn f U) (hU : IsOpen U) (hc : U.OrdConnected) {u x : ℝ} (hu : u ∈ U)
    (hx : x ∈ U) : HasDerivAt (fun y ↦ ∫ t in u..y, f t) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right
    ((hf.mono (hc.uIcc_subset hu hx)).intervalIntegrable)
    (hf.stronglyMeasurableAtFilter hU x hx) (hf.continuousAt (hU.mem_nhds hx))
