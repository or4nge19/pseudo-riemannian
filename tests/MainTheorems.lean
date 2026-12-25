/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

import PseudoRiemannian

/-!
# The main theorems of the library

One line for each main theorem, grouped by the module that declares it: a name that is renamed or
removed fails here, so a change of this file is a change of what the library promises its users.
`check-types.py --axioms` audits the proofs. Section headers name the module relative to
`PseudoRiemannian`.
-/

/-! ### `DeSitterSpace` -/

#guard_msgs (drop info) in
#check @PseudoRiemannian.satisfiesEinstein_deSitter_four

/-! ### `Mechanics.CanonicalSymplectic` -/

#guard_msgs (drop info) in
#check @isSymplectic_canonicalTwoForm

#guard_msgs (drop info) in
#check @canonicalTwoForm_apply

#guard_msgs (drop info) in
#check @isHamiltonian_canonicalTwoForm_unique

#guard_msgs (drop info) in
#check @lieDeriv_canonicalTwoForm_eq_zero

/-! ### `Mechanics.EulerLagrange` -/

#guard_msgs (drop info) in
#check @snd_mfderiv_fiberDerivMap_model_space_inl_apply

#guard_msgs (drop info) in
#check @isHamiltonianCurve_lagrangianTwoForm_iff_eulerLagrange

#guard_msgs (drop info) in
#check @hasDerivAt_energyFun_of_isHamiltonianCurve

/-! ### `Mechanics.Hamiltonian` -/

#guard_msgs (drop info) in
#check @DifferentialForm.IsHamiltonian.unique

#guard_msgs (drop info) in
#check @DifferentialForm.IsHamiltonian.lieDeriv_eq_zero

#guard_msgs (drop info) in
#check @DifferentialForm.isHamiltonian_neg_mlieBracket_of_symplectic

#guard_msgs (drop info) in
#check @DifferentialForm.IsHamiltonian.lieDeriv_eq_zero_iff

/-! ### `Mechanics.HamiltonianField` -/

#guard_msgs (drop info) in
#check @DifferentialForm.IsStronglyNondegenerate.isHamiltonian_iff

#guard_msgs (drop info) in
#check @DifferentialForm.existsUnique_isHamiltonian_of_isNondegenerate

#guard_msgs (drop info) in
#check @DifferentialForm.IsStronglyNondegenerate.pullback

#guard_msgs (drop info) in
#check @DifferentialForm.IsStronglyNondegenerate.mfderiv_hamiltonianVectorField_pullback

#guard_msgs (drop info) in
#check @DifferentialForm.mfderiv_hamiltonianVectorField_of_mem_symplectomorphismGroup

/-! ### `Mechanics.Legendre` -/

#guard_msgs (drop info) in
#check @isNondegenerate_lagrangianTwoForm_of_isRegular

#guard_msgs (drop info) in
#check @IsLagrangianField.isSecondOrder

#guard_msgs (drop info) in
#check @isHamiltonianCurve_canonicalTwoForm_of_lagrangianTwoForm

#guard_msgs (drop info) in
#check @extDerivₗ_lagrangianOneForm

#guard_msgs (drop info) in
#check @extDerivₗ_lagrangianOneForm_of_minSmoothness_le

/-! ### `Mechanics.Momentum` -/

#guard_msgs (drop info) in
#check @contMDiff_tangentLiftFun

#guard_msgs (drop info) in
#check @isHamiltonian_tangentLift_momentum

#guard_msgs (drop info) in
#check @lieDeriv_tangentLift_lagrangianOneForm

#guard_msgs (drop info) in
#check @lieDeriv_momentum_sub_eq_zero

#guard_msgs (drop info) in
#check @hasDerivAt_momentum_sub_eulerLagrange_model_space

#guard_msgs (drop info) in
#check @lieDeriv_momentum_planeKinetic_rotation_eq_zero

#guard_msgs (drop info) in
#check @lieDeriv_tangentLift_lagrangianOneForm_planeKinetic_dilation_ne_zero

#guard_msgs (drop info) in
#check @lieDeriv_tangentLift_lagrangianOneForm_planeKinetic_dilation_ne_extDerivₗ

#guard_msgs (drop info) in
#check @not_isHamiltonian_tangentLift_momentum_planeKinetic_dilation

#guard_msgs (drop info) in
#check @lieDeriv_flatSpray_momentum_planeKinetic_dilation_sub_ne_zero

#guard_msgs (drop info) in
#check @not_forall_snd_mfderiv_fiberDerivMap_tangentLiftFun_planeKinetic_dilation

#guard_msgs (drop info) in
#check @not_forall_mfderiv_energyFun_tangentLiftFun_planeKinetic_dilation

#guard_msgs (drop info) in
#check @not_forall_isHamiltonianCurve_extDerivₗ_momentum_planeKinetic_dilation_sub

#guard_msgs (drop info) in
#check @not_forall_snd_mfderiv_fiberDerivMap_tangentLiftFun_one

#guard_msgs (drop info) in
#check @not_forall_hasDerivAt_momentum_sub_eulerLagrange_one

#guard_msgs (drop info) in
#check @hasMFDerivAt_tangentMap_flow

#guard_msgs (drop info) in
#check @isMIntegralCurve_tangentMap_flow

#guard_msgs (drop info) in
#check @isInfinitesimalSymmetry_of_tangentMap_flow

#guard_msgs (drop info) in
#check @not_forall_hasMFDerivAt_tangentMap_flow_of_proj

#guard_msgs (drop info) in
#check @not_forall_hasMFDerivAt_tangentMap_flow_of_not_mdifferentiableAt

/-! ### `Mechanics.Symplectic` -/

#guard_msgs (drop info) in
#check @DifferentialForm.IsHamiltonianCurve.extDerivₗ_apply_eq_zero

/-! ### `SdS.Lapse` -/

#guard_msgs (drop info) in
#check @PseudoRiemannian.SdS.exists_lapse_pos_iff

/-! ### `ToMathlib.Algebra.MvPolynomial.Derivation` -/

#guard_msgs (drop info) in
#check @Derivation.mvMapCoeffs

/-! ### `ToMathlib.Algebra.MvPolynomial.PartialDerivatives` -/

#guard_msgs (drop info) in
#check @MvPolynomial.derivation_apply_eq_mvMapCoeffs_add_sum_pderiv_smul

#guard_msgs (drop info) in
#check @MvPolynomial.forall_pderiv_eq_zero_iff_mem_range_expand

/-! ### `ToMathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap.Omega` -/

#guard_msgs (drop info) in
#check @ContinuousAlternatingMap.contDiff_omega_compContinuousLinearMapCLM_iff_exists_extension

#guard_msgs (drop info) in
#check @ContinuousAlternatingMap.exists_swap_natural_lift_iff_exists_alternatization_section

#guard_msgs (drop info) in
#check @ContinuousAlternatingMap.exists_target_natural_lift_iff_exists_projection

/-! ### `ToMathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap.Ultrametric` -/

#guard_msgs (drop info) in
#check @ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM_of_norm_mem_zpow_target

#guard_msgs (drop info) in
#check @contDiff_omega_compContinuousLinearMapCLM_laurentSeries

/-! ### `ToMathlib.Analysis.InnerProductSpace.Dual` -/

#guard_msgs (drop info) in
#check @InnerProductSpace.surjective_toDualMap_iff_completeSpace

/-! ### `ToMathlib.Analysis.InnerProductSpace.Pseudo` -/

#guard_msgs (drop info) in
#check @pseudoInner_eq_inner

/-! ### `ToMathlib.Analysis.InnerProductSpace.Pseudo.HodgeStar.ContDiff` -/

#guard_msgs (drop info) in
#check @ContinuousAlternatingMap.contDiffWithinAt_metricPairing

/-! ### `ToMathlib.Analysis.InnerProductSpace.Pseudo.HodgeStar.Naturality` -/

#guard_msgs (drop info) in
#check @ContinuousAlternatingMap.hodgeStar_map

#guard_msgs (drop info) in
#check @PseudoInnerProductSpace.volumeForm_map

/-! ### `ToMathlib.Analysis.InnerProductSpace.Pseudo.HodgeStar.TwoMetrics` -/

#guard_msgs (drop info) in
#check @ContinuousAlternatingMap.hodgeStar_rescale_middle

#guard_msgs (drop info) in
#check @ContinuousAlternatingMap.hodgeStar_eq_sqrt_abs_det_smul_comp

#guard_msgs (drop info) in
#check @ContinuousAlternatingMap.metricPairing_rescale

/-! ### `ToMathlib.Analysis.InnerProductSpace.Pseudo.HodgeStar.Wedge` -/

#guard_msgs (drop info) in
#check @ContinuousAlternatingMap.wedgeCLM_hodgeStar

#guard_msgs (drop info) in
#check @ContinuousAlternatingMap.wedge_hodgeStar

/-! ### `ToMathlib.Analysis.InnerProductSpace.Pseudo.MetricPairing` -/

#guard_msgs (drop info) in
#check @ContinuousAlternatingMap.metricPairing_eq_sum_of_isOrthoᵢ

#guard_msgs (drop info) in
#check @ContinuousAlternatingMap.metricPairing_map

#guard_msgs (drop info) in
#check @ContinuousAlternatingMap.metricPairing_swap

/-! ### `ToMathlib.Analysis.Normed.Module.Alternating.TriangularTruncation` -/

#guard_msgs (drop info) in
#check @GeneralSchauderBasis.alternatization_triangularTruncation

#guard_msgs (drop info) in
#check @GeneralSchauderBasis.closedComplemented_range_toContinuousMultilinearMapCLM

#guard_msgs (drop info) in
#check @GeneralSchauderBasis.triangularTruncation_ne_self_of_factorial_eq_zero

#guard_msgs (drop info) in
#check @ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM_of_unconditionalBasis_target

/-! ### `ToMathlib.Analysis.Normed.Module.Bases.Discrete` -/

#guard_msgs (drop info) in
#check @exists_unconditionalSchauderBasis_of_norm_mem_zpow

/-! ### `ToMathlib.Analysis.Normed.Module.Bases.Ultrametric` -/

#guard_msgs (drop info) in
#check @exists_unconditionalSchauderBasis_of_countable_dense_span

#guard_msgs (drop info) in
#check @UniformSpace.Completion.isEmpty_unconditionalSchauderBasis_of_not_completeSpace

/-! ### `ToMathlib.Analysis.ODE.ScalarParameter` -/

#guard_msgs (drop info) in
#check @ContDiff.hasDerivAt_of_isIntegralCurveOn_Icc

#guard_msgs (drop info) in
#check @ContDiff.exists_forall_isIntegralCurveOn_Icc

#guard_msgs (drop info) in
#check @ContDiff.eqOn_of_isIntegralCurveOn_Icc

#guard_msgs (drop info) in
#check @ContDiff.hasDerivAt_of_isIntegralCurveOn_uIcc

#guard_msgs (drop info) in
#check @ContDiff.exists_forall_isIntegralCurveOn_uIcc

#guard_msgs (drop info) in
#check @ContDiff.eqOn_of_isIntegralCurveOn_uIcc

#guard_msgs (drop info) in
#check @IsIntegralCurveOn.comp_neg

#guard_msgs (drop info) in
#check @isIntegralCurveOn_comp_neg_iff

#guard_msgs (drop info) in
#check @Continuous.hasDerivAt_exp_integral_mul_integral

#guard_msgs (drop info) in
#check @sub_eq_exp_mul_sub_sub_integral_of_hasDerivAt

/-! ### `ToMathlib.Geometry.Manifold.Causality.Cauchy` -/

#guard_msgs (drop info) in
#check @Manifold.ConeStructure.isCauchyHypersurface_iff_forall_isCausalCurveOn

/-! ### `ToMathlib.Geometry.Manifold.Causality.Ladder` -/

#guard_msgs (drop info) in
#check @Manifold.ConeStructure.isClosed_causalLE_of_isCompact

/-! ### `ToMathlib.Geometry.Manifold.Causality.Steep` -/

#guard_msgs (drop info) in
#check @Manifold.ConeStructure.IsSteep.isCauchyHypersurface

/-! ### `ToMathlib.Geometry.Manifold.ContMDiffTransitions` -/

#guard_msgs (drop info) in
#check @IsLocalHomeomorph.isManifold

/-! ### `ToMathlib.Geometry.Manifold.ContMDiffTransitions.LocalDiffeomorph` -/

#guard_msgs (drop info) in
#check @contMDiff_comp_iff_of_forall_section

#guard_msgs (drop info) in
#check @existsUnique_comp_eq_of_forall_section

#guard_msgs (drop info) in
#check @IsLocalDiffeomorph.contMDiff_comp_iff

#guard_msgs (drop info) in
#check @IsLocalDiffeomorph.existsUnique_comp_eq

#guard_msgs (drop info) in
#check @IsLocalDiffeomorph.contMDiffTransitions

#guard_msgs (drop info) in
#check @IsLocalHomeomorph.isLocalDiffeomorph

#guard_msgs (drop info) in
#check @IsLocalHomeomorph.maximalAtlas_chartedSpaceOfRightInverse_eq

#guard_msgs (drop info) in
#check @IsLocalDiffeomorph.maximalAtlas_chartedSpaceOfRightInverse_eq

#guard_msgs (drop info) in
#check @IsQuotientCoveringMap.contMDiffTransitions

#guard_msgs (drop info) in
#check @MulAction.isLocalDiffeomorph_quotientMk

#guard_msgs (drop info) in
#check @AddSubgroup.isManifold_quotient

/-! ### `ToMathlib.Geometry.Manifold.CotangentBundle` -/

#guard_msgs (drop info) in
#check @chartRepr_tautologicalOneForm

/-! ### `ToMathlib.Geometry.Manifold.DifferentialForm.Density` -/

#guard_msgs (drop info) in
#check @Manifold.densityIntegral_eq_tsum

/-! ### `ToMathlib.Geometry.Manifold.DifferentialForm.DensityFundamentalLemma` -/

#guard_msgs (drop info) in
#check @Manifold.addHaar_setOf_ne_zero_of_densityIntegral_smul_eq_zero

/-! ### `ToMathlib.Geometry.Manifold.DifferentialForm.DensityLocal` -/

#guard_msgs (drop info) in
#check @DifferentialForm.densityIntegral_orientedDensity_eq_sum_setIntegral

#guard_msgs (drop info) in
#check @Manifold.densityIntegrable_iff_and_hasSum_densityIntegral_ite

#guard_msgs (drop info) in
#check @Manifold.densityIntegrable_iff_and_hasSum_of_mem_maximalAtlas

/-! ### `ToMathlib.Geometry.Manifold.DifferentialForm.DensityNaturality` -/

#guard_msgs (drop info) in
#check @Manifold.densityIntegral_comp_partialDiffeomorph

/-! ### `ToMathlib.Geometry.Manifold.DifferentialForm.DensityPositivity` -/

#guard_msgs (drop info) in
#check @Manifold.densityIntegral_pos_iff

/-! ### `ToMathlib.Geometry.Manifold.DifferentialForm.Divergence` -/

#guard_msgs (drop info) in
#check @DifferentialForm.densityIntegral_twistedExtDeriv_eq_zero

#guard_msgs (drop info) in
#check @DifferentialForm.densityIntegral_divergence_eq_flux

/-! ### `ToMathlib.Geometry.Manifold.DifferentialForm.DivergenceChart` -/

#guard_msgs (drop info) in
#check @DifferentialForm.chartDensity_divergence

/-! ### `ToMathlib.Geometry.Manifold.DifferentialForm.ExtDeriv` -/

#guard_msgs (drop info) in
#check @DifferentialForm.eq_zero_of_rank_lt

/-! ### `ToMathlib.Geometry.Manifold.DifferentialForm.InteriorProduct` -/

#guard_msgs (drop info) in
#check @DifferentialForm.contMDiffAt_curryLeft_hom

#guard_msgs (drop info) in
#check @DifferentialForm.interiorProduct_eq_clmApply

/-! ### `ToMathlib.Geometry.Manifold.DifferentialForm.LieDeriv` -/

#guard_msgs (drop info) in
#check @DifferentialForm.lieDeriv_interiorProduct

/-! ### `ToMathlib.Geometry.Manifold.DifferentialForm.OrientationQuotient` -/

#guard_msgs (drop info) in
#check @VectorBundleOrientation.comap_comp

#guard_msgs (drop info) in
#check @VectorBundleOrientation.exists_comap_eq_iff

#guard_msgs (drop info) in
#check @VectorBundleOrientation.nonempty_iff_exists_comap_eq_of_deck

#guard_msgs (drop info) in
#check @VectorBundleOrientation.isEmpty_of_comp_eq

#guard_msgs (drop info) in
#check @MulAction.nonempty_orientation_quotient_iff

#guard_msgs (drop info) in
#check @AddAction.nonempty_orientation_quotient_iff

/-! ### `ToMathlib.Geometry.Manifold.DifferentialForm.Stokes` -/

#guard_msgs (drop info) in
#check @DifferentialForm.densityIntegral_pullback_eq_of_regularBoundary

#guard_msgs (drop info) in
#check @DifferentialForm.densityIntegral_extDeriv_image_polyhedron_eq

/-! ### `ToMathlib.Geometry.Manifold.DifferentialForm.StokesHausdorff` -/

#guard_msgs (drop info) in
#check @DifferentialForm.densityIntegral_twistedExtDeriv_eq_densityIntegral_pullback

#guard_msgs (drop info) in
#check @DifferentialForm.densityIntegral_extDeriv_eq_densityIntegral_pullback

#guard_msgs (drop info) in
#check @DifferentialForm.densityIntegral_extDeriv_eq_zero

#guard_msgs (drop info) in
#check @DifferentialForm.densityIntegral_extDeriv_eq_densityIntegral_pullback_of_linearIndependent

#guard_msgs (drop info) in
#check @DifferentialForm.densityIntegral_extDeriv_eq_densityIntegral_pullback_of_sublevel

/-! ### `ToMathlib.Geometry.Manifold.DifferentialForm.VolumeDensity` -/

#guard_msgs (drop info) in
#check @Manifold.contDiffWithinAt_chartDensity_volumeDensity

/-! ### `ToMathlib.Geometry.Manifold.DifferentialForm.VolumeForm` -/

#guard_msgs (drop info) in
#check @VectorBundleOrientation.exists_of_frameSign_eq_sign

#guard_msgs (drop info) in
#check @VectorBundleOrientation.exists_differentialForm

#guard_msgs (drop info) in
#check @VectorBundleOrientation.nonempty_iff_exists_smooth_ne_zero

#guard_msgs (drop info) in
#check @VectorBundleOrientation.exists_of_det_nonneg

/-! ### `ToMathlib.Geometry.Manifold.DifferentialForm.ZeroForm` -/

#guard_msgs (drop info) in
#check @DifferentialForm.zeroFormEquiv

#guard_msgs (drop info) in
#check @DifferentialForm.eq_zero_of_extDerivₗ_eq_zero_of_hasCompactSupport

/-! ### `ToMathlib.Geometry.Manifold.Instances.MoebiusBand` -/

#guard_msgs (drop info) in
#check @AffineIsometryEquiv.isEmpty_orientation_quotient

#guard_msgs (drop info) in
#check @MoebiusBand.isEmpty_orientation

#guard_msgs (drop info) in
#check @MoebiusBand.densityIntegral_twistedExtDeriv_eq_zero

#guard_msgs (drop info) in
#check @MoebiusBand.densityIntegral_twistedExtDeriv_hodgeStar

/-! ### `ToMathlib.Geometry.Manifold.IntegralCurve.Escape` -/

#guard_msgs (drop info) in
#check @isCompact_image_maximalIntegralCurve_of_forall_exit

#guard_msgs (drop info) in
#check @tendsto_maximalIntegralCurve_cocompact

/-! ### `ToMathlib.Geometry.Manifold.IntegralCurve.FlowLaw` -/

#guard_msgs (drop info) in
#check @ContMDiffAt.exists_localFlow

/-! ### `ToMathlib.Geometry.Manifold.PseudoRiemannian.CausalPlain` -/

#guard_msgs (drop info) in
#check @PseudoRiemannian.TimeOrientation.isCausallyPlain_coneStructure_of_locallyLipschitz

/-! ### `ToMathlib.Geometry.Manifold.PseudoRiemannian.Covariance` -/

#guard_msgs (drop info) in
#check @PseudoRiemannian.satisfiesEinstein_mpullbackBilin_iff

/-! ### `ToMathlib.Geometry.Manifold.PseudoRiemannian.Einstein` -/

#guard_msgs (drop info) in
#check @CovariantDerivative.IsPseudoLeviCivitaConnection.einsteinTensor_eq

/-! ### `ToMathlib.Geometry.Manifold.PseudoRiemannian.Exponential` -/

#guard_msgs (drop info) in
#check @CovariantDerivative.IsPseudoLeviCivitaConnection.inner_mfderiv_expAt_radial

/-! ### `ToMathlib.Geometry.Manifold.PseudoRiemannian.HodgeStar` -/

#guard_msgs (drop info) in
#check @PseudoRiemannian.densityIntegral_twistedExtDeriv_hodgeStar

#guard_msgs (drop info) in
#check @PseudoRiemannian.twistedHodgeStar_twistedHodgeStar

#guard_msgs (drop info) in
#check @PseudoRiemannian.contMDiffAt_twistedHodgeStar

#guard_msgs (drop info) in
#check @PseudoRiemannian.contMDiff_hodgeStar

#guard_msgs (drop info) in
#check @PseudoRiemannian.wedge_twistedHodgeStar

#guard_msgs (drop info) in
#check @PseudoRiemannian.wedge_hodgeStar_apply

#guard_msgs (drop info) in
#check @PseudoRiemannian.orientedDensity_wedge_twistedHodgeStar

#guard_msgs (drop info) in
#check @PseudoRiemannian.orientedDensity_wedge_twistedHodgeStar_rescale

/-! ### `ToMathlib.Geometry.Manifold.PseudoRiemannian.IsometryRegularity` -/

#guard_msgs (drop info) in
#check @PseudoRiemannian.contMDiffAt_succ_of_isometry

#guard_msgs (drop info) in
#check @PseudoRiemannian.satisfiesEinstein_mpullbackBilin_iff_of_two

#guard_msgs (drop info) in
#check @PseudoRiemannian.isometryGroup_eq

/-! ### `ToMathlib.Geometry.Manifold.PseudoRiemannian.Penrose` -/

#guard_msgs (drop info) in
#check @PseudoRiemannian.TimeOrientation.penrose

#guard_msgs (drop info) in
#check @PseudoRiemannian.TimeOrientation.exists_futureNullNormal_generating_frontier

#guard_msgs (drop info) in
#check @PseudoRiemannian.TimeOrientation.penrose_of_not_isProperTimeFunction

#guard_msgs (drop info) in
#check @PseudoRiemannian.TimeOrientation.exists_futureNullNormal_generating_frontier_of_integral_ricci_ge

#guard_msgs (drop info) in
#check @PseudoRiemannian.TimeOrientation.penrose_of_eventually_le_integral_ricci

#guard_msgs (drop info) in
#check @PseudoRiemannian.TimeOrientation.penrose_of_integral_ricci_gt

#guard_msgs (drop info) in
#check @PseudoRiemannian.TimeOrientation.penrose_of_nullEnergy

#guard_msgs (drop info) in
#check @PseudoRiemannian.TimeOrientation.exists_futureNullNormal_generating_frontier_of_nullEnergy

/-! ### `ToMathlib.Geometry.Manifold.PseudoRiemannian.Pseudosphere` -/

#guard_msgs (drop info) in
#check @PseudoRiemannian.isEinstein_pseudosphere

/-! ### `ToMathlib.Geometry.Manifold.PseudoRiemannian.Pseudosphere.Isometry` -/

#guard_msgs (drop info) in
#check @PseudoRiemannian.existsUnique_linearIsometry_pseudosphere

/-! ### `ToMathlib.Geometry.Manifold.PseudoRiemannian.Temporal` -/

#guard_msgs (drop info) in
#check @PseudoRiemannian.TimeOrientation.isUnitSteep_iff_isSteep

/-! ### `ToMathlib.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap` -/

#guard_msgs (drop info) in
#check @ContMDiffVectorBundle.continuousAlternatingMap_of_separableSpace

#guard_msgs (drop info) in
#check @ContMDiffVectorBundle.continuousAlternatingMap_of_norm_mem_zpow

/-! ### `ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.HorizontalField` -/

#guard_msgs (drop info) in
#check @CovariantDerivative.contMDiff_horizontalLift_of_contMDiffOn

#guard_msgs (drop info) in
#check @CovariantDerivative.contMDiff_horizontalLift_of_christoffel

#guard_msgs (drop info) in
#check @CovariantDerivative.horizontalLift_eq_of_or

/-! ### `ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita` -/

#guard_msgs (drop info) in
#check @CovariantDerivative.isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection

/-! ### `ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Riemannian` -/

#guard_msgs (drop info) in
#check @CovariantDerivative.isLeviCivitaConnection_iff_isPseudoLeviCivitaConnection

/-! ### `ToMathlib.Geometry.Manifold.VectorBundle.FiberDerivative` -/

#guard_msgs (drop info) in
#check @Bundle.fiberDeriv_eq_mfderiv_comp_verticalAt

#guard_msgs (drop info) in
#check @Bundle.contMDiff_fiberDerivMap

#guard_msgs (drop info) in
#check @Bundle.fiberDeriv_tangentBundle

#guard_msgs (drop info) in
#check @Bundle.isRegularAt_tangentBundle

#guard_msgs (drop info) in
#check @Bundle.isInvertible_mfderiv_fiberDerivMap

/-! ### `ToMathlib.Geometry.Manifold.VectorBundle.HodgeStar` -/

#guard_msgs (drop info) in
#check @Bundle.contMDiff_hodgeStar

#guard_msgs (drop info) in
#check @Bundle.contMDiffWithinAt_metricPairing

#guard_msgs (drop info) in
#check @Bundle.ContMDiffPseudoRiemannianMetric.wedge_hodgeStar_apply

/-! ### `ToMathlib.Geometry.Manifold.VectorBundle.Hom` -/

#guard_msgs (drop info) in
#check @ContMDiffWithinAt.clm_comp_bundle

#guard_msgs (drop info) in
#check @ContMDiffAt.clm_comp_bundle

#guard_msgs (drop info) in
#check @ContMDiffOn.clm_comp_bundle

#guard_msgs (drop info) in
#check @ContMDiff.clm_comp_bundle

#guard_msgs (drop info) in
#check @MDifferentiableAt.clm_comp_bundle

/-! ### `ToMathlib.Geometry.Manifold.VectorBundle.HomSection` -/

#guard_msgs (drop info) in
#check @ContMDiffSection.clmApplyEquiv_symm

#guard_msgs (drop info) in
#check @ContMDiffSection.clmApplyEquiv_clmComp

#guard_msgs (drop info) in
#check @VectorBundle.isInvertible_of_bijective

/-! ### `ToMathlib.Geometry.Manifold.VectorBundle.PseudoRiemannian` -/

#guard_msgs (drop info) in
#check @ContMDiffAt.pseudoInner_bundle

#guard_msgs (drop info) in
#check @IsContMDiffRiemannianBundle.toIsContMDiffPseudoRiemannianBundle

/-! ### `ToMathlib.Geometry.Manifold.VectorBundle.PseudoRiemannian.Musical` -/

#guard_msgs (drop info) in
#check @Bundle.clmApplyEquiv_pseudoInnerSL_symm_apply

/-! ### `ToMathlib.LinearAlgebra.Alternating.Expansion` -/

#guard_msgs (drop info) in
#check @AlternatingMap.smul_apply_eq_sum_neg_one_pow_smul

/-! ### `ToMathlib.LinearAlgebra.Alternating.Trace` -/

#guard_msgs (drop info) in
#check @AlternatingMap.sum_map_update_eq_trace_smul

#guard_msgs (drop info) in
#check @ContinuousAlternatingMap.alternatizeUncurryFin_curryLeft_comp_eq_trace_smul

/-! ### `ToMathlib.LinearAlgebra.Density.Basic` -/

#guard_msgs (drop info) in
#check @Module.Density.map_comp_continuousLinearMap

/-! ### `ToMathlib.Topology.Algebra.Module.Alternating.Split` -/

#guard_msgs (drop info) in
#check @ContinuousAlternatingMap.splitProj_swap

/-! ### `ToMathlib.Topology.EMetricSpace.MetricDerivative` -/

#guard_msgs (drop info) in
#check @LocallyLipschitzOn.eVariationOn_eq_lintegral_of_tendsto_edist_div
