/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Shared.Proof.Algebra.Group.LatticeImageCollapse
import Shared.Proof.AlgebraicTopology.Hurewicz.DegreeSix
import Shared.Proof.AlgebraicTopology.Hurewicz.SphereGenerator
import Shared.Proof.Analysis.Complex.RiemannMapping.SectorRoots
import Shared.Proof.Analysis.Complex.RiemannMapping.TriangleNormalization
import Shared.Proof.Data.Int.SignedResidual
import Shared.Proof.LibShims
import Shared.Proof.Recognition.SixSphere
import Shared.Proof.SingularHomology
import Shared.Proof.SphereTopology
import Shared.Proof.LatticeMatrices
import Shared.Proof.Shortcuts
import Shared.Proof.LCP.LocalModels
import Shared.Proof.LCP.EllipticPeriods
import Shared.Proof.LCP.PeriodConstruction
import Shared.Proof.Analysis.Complex.RiemannMapping.CornerRoots
import Shared.Proof.Analysis.Complex.RiemannMapping.DiscTriangle
import Shared.Proof.LCP.AnalyticFillings
import Shared.Proof.LCP.GlobalAssembly
import Shared.Proof.LCP.CuspSpecialData

/-!
# Axiom probes for the declarations under `Shared/Proof`

Compile this file directly; nothing imports it, because `#print axioms` is an evidence
command rather than library content.

`Shared/Proof` holds the declarations that both the old proof (`Hopf/Proof`) and the center
construction (`Center/Proof`, `W4W1` on `center-solution`) use.  `Solution.lean` covers those in
the dependency closure of the native proof's final theorem; this file probes every declaration of
the tree regardless.
-/

/-! ## `Shared.Proof.AlgebraicTopology.Hurewicz.DegreeSix` -/

#check @SixthHurewicz.homotopyMap
#print axioms SixthHurewicz.homotopyMap
#check @SixthHurewicz.hurewiczLinearEquiv
#print axioms SixthHurewicz.hurewiczLinearEquiv
#check @SixthHurewicz.hurewiczLinearEquiv_natural
#print axioms SixthHurewicz.hurewiczLinearEquiv_natural

/-! ## `Shared.Proof.AlgebraicTopology.Hurewicz.SphereGenerator` -/

#check @SixthHurewicz.homotopyMap_bijective_of_homologyMap_bijective
#print axioms SixthHurewicz.homotopyMap_bijective_of_homologyMap_bijective

/-! ## `Shared.Proof.Analysis.Complex.RiemannMapping.SectorRoots` -/

#check @RiemannBoundary.cubic_sector_slack
#print axioms RiemannBoundary.cubic_sector_slack
#check @RiemannBoundary.quartic_sector_slack
#print axioms RiemannBoundary.quartic_sector_slack
#check @RiemannBoundary.principalRoot_three_upper
#print axioms RiemannBoundary.principalRoot_three_upper
#check @RiemannBoundary.quarticRootRotation
#print axioms RiemannBoundary.quarticRootRotation
#check @RiemannBoundary.quarticRootRotation_re
#print axioms RiemannBoundary.quarticRootRotation_re
#check @RiemannBoundary.quarticRootRotation_im
#print axioms RiemannBoundary.quarticRootRotation_im
#check @RiemannBoundary.norm_quarticRootRotation
#print axioms RiemannBoundary.norm_quarticRootRotation
#check @RiemannBoundary.quarticRootRotation_pow_four
#print axioms RiemannBoundary.quarticRootRotation_pow_four
#check @RiemannBoundary.rotatedPrincipalRootFour
#print axioms RiemannBoundary.rotatedPrincipalRootFour
#check @RiemannBoundary.rotatedPrincipalRootFour_pow
#print axioms RiemannBoundary.rotatedPrincipalRootFour_pow
#check @RiemannBoundary.rotatedPrincipalRootFour_zero
#print axioms RiemannBoundary.rotatedPrincipalRootFour_zero
#check @RiemannBoundary.norm_rotatedPrincipalRootFour
#print axioms RiemannBoundary.norm_rotatedPrincipalRootFour
#check @RiemannBoundary.rotatedPrincipalRootFour_re
#print axioms RiemannBoundary.rotatedPrincipalRootFour_re
#check @RiemannBoundary.rotatedPrincipalRootFour_im
#print axioms RiemannBoundary.rotatedPrincipalRootFour_im
#check @RiemannBoundary.rotatedPrincipalRootFour_re_add_im
#print axioms RiemannBoundary.rotatedPrincipalRootFour_re_add_im
#check @RiemannBoundary.rotatedPrincipalRootFour_upper
#print axioms RiemannBoundary.rotatedPrincipalRootFour_upper
#check @RiemannBoundary.rotatedPrincipalRootFour_ofReal_nonneg_boundary
#print axioms RiemannBoundary.rotatedPrincipalRootFour_ofReal_nonneg_boundary
#check @RiemannBoundary.rotatedPrincipalRootFour_ofReal_nonpos_im
#print axioms RiemannBoundary.rotatedPrincipalRootFour_ofReal_nonpos_im
#check @RiemannBoundary.continuousOn_rotatedPrincipalRootFour_closedUpper
#print axioms RiemannBoundary.continuousOn_rotatedPrincipalRootFour_closedUpper
#check @RiemannBoundary.continuousAt_rotatedPrincipalRootFour_zero
#print axioms RiemannBoundary.continuousAt_rotatedPrincipalRootFour_zero
#check @RiemannBoundary.analyticOnNhd_rotatedPrincipalRootFour_upper
#print axioms RiemannBoundary.analyticOnNhd_rotatedPrincipalRootFour_upper

/-! ## `Shared.Proof.Analysis.Complex.RiemannMapping.TriangleNormalization` -/

#check @TriangleRiemannNormalization.discCoordinate
#print axioms TriangleRiemannNormalization.discCoordinate
#check @TriangleRiemannNormalization.discCoordinate_injective
#print axioms TriangleRiemannNormalization.discCoordinate_injective
#check @TriangleRiemannNormalization.discCoordinate_ne
#print axioms TriangleRiemannNormalization.discCoordinate_ne
#check @TriangleRiemannNormalization.discCoordinate_norm_le
#print axioms TriangleRiemannNormalization.discCoordinate_norm_le
#check @TriangleRiemannNormalization.punctureMap
#print axioms TriangleRiemannNormalization.punctureMap
#check @TriangleRiemannNormalization.punctureMap_isEmbedding
#print axioms TriangleRiemannNormalization.punctureMap_isEmbedding
#check @TriangleRiemannNormalization.punctureMap_surjective
#print axioms TriangleRiemannNormalization.punctureMap_surjective
#check @TriangleRiemannNormalization.punctureHomeomorph
#print axioms TriangleRiemannNormalization.punctureHomeomorph
#check @TriangleRiemannNormalization.normalizationHomeomorph
#print axioms TriangleRiemannNormalization.normalizationHomeomorph
#check @TriangleRiemannNormalization.normalizationHomeomorph_apply
#print axioms TriangleRiemannNormalization.normalizationHomeomorph_apply
#check @TriangleRiemannNormalization.normalizationHomeomorph_first
#print axioms TriangleRiemannNormalization.normalizationHomeomorph_first
#check @TriangleRiemannNormalization.normalizationHomeomorph_second
#print axioms TriangleRiemannNormalization.normalizationHomeomorph_second
#check @TriangleRiemannNormalization.normalizationHomeomorph_strict_iff
#print axioms TriangleRiemannNormalization.normalizationHomeomorph_strict_iff

/-! ## `Shared.Proof.Data.Int.SignedResidual` -/

#check @ThreefoldHomology.signed_residual_coordinate_zero
#print axioms ThreefoldHomology.signed_residual_coordinate_zero

/-! ## `Shared.Proof.Algebra.Group.LatticeImageCollapse` -/

#check @LatticeImageCollapse.A1
#print axioms LatticeImageCollapse.A1
#check @LatticeImageCollapse.A2
#print axioms LatticeImageCollapse.A2
#check @LatticeImageCollapse.epsilon
#print axioms LatticeImageCollapse.epsilon
#check @LatticeImageCollapse.epsilonPrime
#print axioms LatticeImageCollapse.epsilonPrime
#check @LatticeImageCollapse.gamma
#print axioms LatticeImageCollapse.gamma
#check @LatticeImageCollapse.image_eq_one_of_gamma_eq_zero
#print axioms LatticeImageCollapse.image_eq_one_of_gamma_eq_zero
#check @LatticeImageCollapse.image_eq_zpow_gamma
#print axioms LatticeImageCollapse.image_eq_zpow_gamma
#check @LatticeImageCollapse.gamma_epsilonPrime
#print axioms LatticeImageCollapse.gamma_epsilonPrime
#check @LatticeImageCollapse.image_epsilonPrime_eq
#print axioms LatticeImageCollapse.image_epsilonPrime_eq
#check @LatticeImageCollapse.image_firstBasis_eq
#print axioms LatticeImageCollapse.image_firstBasis_eq
#check @LatticeImageCollapse.A1_fixes_epsilon
#print axioms LatticeImageCollapse.A1_fixes_epsilon
#check @LatticeImageCollapse.image_epsilon_commute_first
#print axioms LatticeImageCollapse.image_epsilon_commute_first
#check @LatticeImageCollapse.A2_fixes_epsilonPrime
#print axioms LatticeImageCollapse.A2_fixes_epsilonPrime
#check @LatticeImageCollapse.image_epsilon_commute_second
#print axioms LatticeImageCollapse.image_epsilon_commute_second


/-! ## `Shared.Proof.Recognition.SixSphere` (moved from `Hopf.Proof.Recognition`) -/

#check @MetricSixSphere
#print axioms MetricSixSphere
#check @MorseCancellation.native_middle_terminal_homology_subsingleton
#print axioms MorseCancellation.native_middle_terminal_homology_subsingleton
#check @MorseCancellation.nativeMiddleCutSequence_terminal_homology_subsingleton
#print axioms MorseCancellation.nativeMiddleCutSequence_terminal_homology_subsingleton
#check @MorseCancellation.middle_section_classes_span
#print axioms MorseCancellation.middle_section_classes_span
#check @MorseCancellation.canonical_middle_matrix_surjective
#print axioms MorseCancellation.canonical_middle_matrix_surjective
#check @MorseCancellation.minimal_ordered_index_two_count_zero
#print axioms MorseCancellation.minimal_ordered_index_two_count_zero
#check @MorseCancellation.minimal_ordered_index_four_count_zero
#print axioms MorseCancellation.minimal_ordered_index_four_count_zero
#check @ManifoldMorse.SurgeryWindows.middleMatrix_injective_of_complete_blocks
#print axioms ManifoldMorse.SurgeryWindows.middleMatrix_injective_of_complete_blocks
#check @ManifoldMorse.SurgeryWindows.middleMatrix_bijective_of_complete_blocks
#print axioms ManifoldMorse.SurgeryWindows.middleMatrix_bijective_of_complete_blocks
#check @ManifoldMorse.SurgeryWindows.middle_counts_equal
#print axioms ManifoldMorse.SurgeryWindows.middle_counts_equal
#check @MorseCancellation.ordered_no_middle_indices_count_two
#print axioms MorseCancellation.ordered_no_middle_indices_count_two
#check @MorseCancellation.exists_two_critical_point_morse_of_homotopySixSphere
#print axioms MorseCancellation.exists_two_critical_point_morse_of_homotopySixSphere
#check @MorseCancellation.nonempty_homeomorph_of_homotopySixSphere
#print axioms MorseCancellation.nonempty_homeomorph_of_homotopySixSphere
#check @homeomorphic_sixSphere_of_homotopySixSphere
#print axioms homeomorphic_sixSphere_of_homotopySixSphere

/-! ## `Shared.Proof.SingularHomology` (moved from `Hopf.SingularHomology`) -/

#check @nullhomotopic_of_homotopySixSphere_comp
#print axioms nullhomotopic_of_homotopySixSphere_comp
#check @manifoldMap_nullhomotopic_of_homotopySixSphere
#print axioms manifoldMap_nullhomotopic_of_homotopySixSphere

/-! ## `Shared.Proof.SphereTopology` (moved from `Hopf.SphereTopology`) -/

#check @exists_smooth_nullhomotopy_of_homotopySixSphere
#print axioms exists_smooth_nullhomotopy_of_homotopySixSphere
#check @exists_smooth_disk_extension_of_homotopySixSphere
#print axioms exists_smooth_disk_extension_of_homotopySixSphere
#check @exists_embedded_disk_of_homotopySixSphere
#print axioms exists_embedded_disk_of_homotopySixSphere
#check @MorseCancellation.exists_disk_in_level_basin_of_index_cut
#print axioms MorseCancellation.exists_disk_in_level_basin_of_index_cut
#check @MorseCancellation.exists_actual_regular_level_disk_of_index_cut
#print axioms MorseCancellation.exists_actual_regular_level_disk_of_index_cut
#check @MorseCancellation.exists_embedded_regular_level_disk_of_index_cut
#print axioms MorseCancellation.exists_embedded_regular_level_disk_of_index_cut
#check @MorseCancellation.exists_native_middle_level_circle_disk
#print axioms MorseCancellation.exists_native_middle_level_circle_disk
#check @MorseCancellation.exists_native_middle_level_circle_isotopy
#print axioms MorseCancellation.exists_native_middle_level_circle_isotopy
#check @MorseCancellation.exists_equal_level_circle_isotopy
#print axioms MorseCancellation.exists_equal_level_circle_isotopy
#check @MorseCancellation.exists_new_attaching_circle_placement
#print axioms MorseCancellation.exists_new_attaching_circle_placement
#check @MorseCancellation.exists_handle_trade_transverse_level_data
#print axioms MorseCancellation.exists_handle_trade_transverse_level_data
#check @MorseCancellation.cancel_one_two_pair_at_preserved_middle_cut
#print axioms MorseCancellation.cancel_one_two_pair_at_preserved_middle_cut
#check @MorseCancellation.cancel_one_two_pair_at_unchanged_cut_of_unique_minimum
#print axioms MorseCancellation.cancel_one_two_pair_at_unchanged_cut_of_unique_minimum
#check @MorseCancellation.exists_one_to_three_handle_trade
#print axioms MorseCancellation.exists_one_to_three_handle_trade
#check @MorseCancellation.exists_one_to_three_handle_trade_at_cut
#print axioms MorseCancellation.exists_one_to_three_handle_trade_at_cut
#check @MorseCancellation.exists_one_to_three_handle_trade_of_ordered_indices
#print axioms MorseCancellation.exists_one_to_three_handle_trade_of_ordered_indices
#check @MorseCancellation.outer_index_minimal_index_one_count_zero
#print axioms MorseCancellation.outer_index_minimal_index_one_count_zero
#check @MorseCancellation.outer_index_minimal_outer_counts_zero
#print axioms MorseCancellation.outer_index_minimal_outer_counts_zero
#check @MorseCancellation.exists_minimal_ordered_morse_system_without_outer_indices
#print axioms MorseCancellation.exists_minimal_ordered_morse_system_without_outer_indices
#check @ManifoldMorse.SurgeryWindows.lastLower_homology_subsingleton
#print axioms ManifoldMorse.SurgeryWindows.lastLower_homology_subsingleton
#check @ManifoldMorse.SurgeryWindows.upper_homology_subsingleton_of_later_indices
#print axioms ManifoldMorse.SurgeryWindows.upper_homology_subsingleton_of_later_indices
#check @ManifoldMorse.SurgeryWindows.middleMatrix_surjective_of_homotopySphere
#print axioms ManifoldMorse.SurgeryWindows.middleMatrix_surjective_of_homotopySphere
#check @ManifoldMorse.SurgeryWindows.middleMatrix_surjective_of_complete_blocks
#print axioms ManifoldMorse.SurgeryWindows.middleMatrix_surjective_of_complete_blocks


/-! ## `Shared.Proof.LatticeMatrices` -/

#check @det_T₁
#print axioms det_T₁
#check @det_T₂
#print axioms det_T₂
#check @T₁_cube
#print axioms T₁_cube
#check @T₂_fourth
#print axioms T₂_fourth
#check @M₀_sub_one_mulVec
#print axioms M₀_sub_one_mulVec
#check @A₁_fixed_iff
#print axioms A₁_fixed_iff
#check @A₂_fixed_iff
#print axioms A₂_fixed_iff


/-! ## `Shared.Proof.Shortcuts` -/

#check @dualCuspN_square_zero
#print axioms dualCuspN_square_zero
#check @dualCuspNReal_square_zero
#print axioms dualCuspNReal_square_zero


/-! ## `Shared.Proof.LCP.LocalModels` -/

#check @CuspUniformization.exponential
#print axioms CuspUniformization.exponential
#check @CuspQuotient.projection_quotientMap
#print axioms CuspQuotient.projection_quotientMap
#check @SpecialPeriods.CuspFamily.Data
#print axioms SpecialPeriods.CuspFamily.Data


/-! ## `Shared.Proof.LCP.EllipticPeriods` -/

#check @SpecialPeriods.rho_cube
#print axioms SpecialPeriods.rho_cube
#check @Elliptic.FiniteQuotient.chartedSpace
#print axioms Elliptic.FiniteQuotient.chartedSpace
#check @Elliptic.FiniteQuotient.project_holomorphic
#print axioms Elliptic.FiniteQuotient.project_holomorphic
#check @Elliptic.FiniteQuotient.spaceSecondCountableTopology
#print axioms Elliptic.FiniteQuotient.spaceSecondCountableTopology


/-! ## `Shared.Proof.LCP.PeriodConstruction` -/

#check @SpecialPeriods.Triangle.generatorOneSL_cube
#print axioms SpecialPeriods.Triangle.generatorOneSL_cube
#check @SpecialPeriods.Triangle.generatorTwoSL_fourth
#print axioms SpecialPeriods.Triangle.generatorTwoSL_fourth
#check @SpecialPeriods.triangleGeometricAction
#print axioms SpecialPeriods.triangleGeometricAction
#check @SpecialPeriods.triangleOrbitProjection_isOpenQuotientMap
#print axioms SpecialPeriods.triangleOrbitProjection_isOpenQuotientMap
#check @SpecialPeriods.triangleCompactifiedChartedSpace
#print axioms SpecialPeriods.triangleCompactifiedChartedSpace


/-! ## `Shared.Proof.Analysis.Complex.RiemannMapping.CornerRoots` -/

#check @RiemannBoundary.principalRoot_three_real_boundary
#print axioms RiemannBoundary.principalRoot_three_real_boundary


/-! ## `Shared.Proof.Analysis.Complex.RiemannMapping.DiscTriangle` -/

#check @RiemannMapping.triangleSideParameter
#print axioms RiemannMapping.triangleSideParameter


/-! ## `Shared.Proof.LCP.AnalyticFillings` -/

#check @SpecialPeriods.Threefold.specialBaseCover
#print axioms SpecialPeriods.Threefold.specialBaseCover
#check @SpecialPeriods.Threefold.cuspModelEquiv
#print axioms SpecialPeriods.Threefold.cuspModelEquiv
#check @SpecialPeriods.Threefold.ModelChange.isManifold
#print axioms SpecialPeriods.Threefold.ModelChange.isManifold


/-! ## `Shared.Proof.LCP.GlobalAssembly` -/

#check @SpecialPeriods.Threefold.localPiece_isManifold
#print axioms SpecialPeriods.Threefold.localPiece_isManifold
#check @SpecialPeriods.Threefold.specialCuspPiece_isManifold
#print axioms SpecialPeriods.Threefold.specialCuspPiece_isManifold
#check @SpecialPeriods.Threefold.gluingData
#print axioms SpecialPeriods.Threefold.gluingData
#check @SpecialPeriods.Threefold.gluingData_transition_holomorphic
#print axioms SpecialPeriods.Threefold.gluingData_transition_holomorphic


/-! ## `Shared.Proof.LCP.CuspSpecialData` -/

#check @ThreefoldOverlapMappingTorus.Cusp.specialData
#print axioms ThreefoldOverlapMappingTorus.Cusp.specialData
#check @ThreefoldOverlapMappingTorus.Cusp.specialPuncturedHomeomorph
#print axioms ThreefoldOverlapMappingTorus.Cusp.specialPuncturedHomeomorph
#check @ThreefoldOverlapMappingTorus.Cusp.specialBoundaryInclusion
#print axioms ThreefoldOverlapMappingTorus.Cusp.specialBoundaryInclusion
