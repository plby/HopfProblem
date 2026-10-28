# K7 period convention dictionary — Stage 6 receipt

Model: Claude Opus 5.5 (effort: high). Seat `seat/stage6-algebra-K7`, worktree
`/home/goblin/hopf-stage6-algebra-K7`.

## Inputs verified before editing

- `sha256sum CENTER_NATIVE_PERIOD_CONVENTION_DICTIONARY_LEDGER.md` =
  `e8504eb1f683b1552022afc9e103088273dc66341778a05c61c227207a5ba4a8` (equals the reviewed hash).
- `git rev-parse HEAD` = `146a7854216a580a771c878ec6fd98807dade72c` (center/native).

## Actual supplier signatures

Every `#check` name of the ledger §4 inventories (1496 names; the `K7Interface` substitution reversed:
`NativePeriods` → `Center.Native.Complex`, `NativeAlgebra` → `Center.Native.Algebra`,
`NativeGraph` → `Center.Native.Complex.GraphNormalization`, other prefixes dropped), minus the 293 K7
outputs and their 57 generated `Dictionary` names, was checked against HEAD 146a7854 with
`import Lib`, `import Center`, `import Unused`: 1382 names, 1378 resolve. The verbatim `#check` output
is `SUPPLIER_SIGNATURES.txt` next to this file.

Missing at HEAD (all four are K6 N35, returned by K6 as false-as-stated and not landed):
`RiemannSurface.power_not_covering`, `RiemannSurface.regular_local_inverse`,
`RiemannSurface.regular_principal_cover`, `RiemannSurface.restrict_free_locus`. No K7 record names
them in its signature, representation or dependencies (they occur only in the §4 supplier quotation),
so no K7 boundary waits on them.

## Boundaries

| Boundary | Commit | Outputs | Focused check | Axioms |
|---|---|---|---|---|
| B01 | — (reuse only) | K6 N03: `HolomorphicGraph.row_normalization`, `row_frame_formula`, `holomorphic_row`, `kernelPlane_injective`, `rowPlane_injective` | landed source matches the ledger signatures (whitespace-normalized) | landed by K6 |
| B02 | — (reuse only) | K6 N06/N07/N10: 11 `HolomorphicGraph.annihilator_*`/`dual_*`/`pullback_pairing` outputs | landed source matches the ledger signatures | landed by K6 |
| B03 | — (reuse only) | K6 N11: 8 `HolomorphicGraph.block*`/`active_graph` outputs | landed source matches the ledger signatures | landed by K6 |
| B04 | 9166ef16 | `PeriodLinearAlgebra.real_kernel_row_transversality` | `lake.sh build Lib.Geometry.Complex.GraphNormalization` green; ledger signature identical | ⊆ [propext, Classical.choice, Quot.sound] |
| B05 | 5631057d | `PeriodLinearAlgebra.det_restrictScalars_complex` | `lake.sh build Lib.LinearAlgebra.Complex.Realification` green; ledger signatures identical | 1 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B06 | 48f6db2b | `PeriodLinearAlgebra.antisymplectic_hermitian` | `lake.sh build Lib.Geometry.Complex.GraphNormalization` green; ledger signatures identical | 1 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B07 | deed4653 | `PeriodLinearAlgebra.symmetric_two_negative_det` | `lake.sh build Lib.Geometry.Complex.PeriodPlane.SymplecticGraph` green; ledger signatures identical | 1 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B08 | 30b839f3 | `AffineMarking.linearAffine`, `AffineMarking.involution_lifts` | `lake.sh build Lib.LinearAlgebra.AffineSpace.Marking` green; ledger signatures identical | 2 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B09 | 1d658775 | `AffineMarking.marked_extension_transport` | `lake.sh build Lib.LinearAlgebra.AffineSpace.Marking` green; ledger signatures identical | 1 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B10 | 103f0b44 | `PeripheralTransport.inverse_peripheral`, `PeripheralTransport.coinvariants`, `PeripheralTransport.reverseRebase`, `PeripheralTransport.reverseRebase_mk`, `PeripheralTransport.cocycle_reverse_rebase`, `PeripheralTransport.boundary_reverse` | `lake.sh build Lib.Topology.MappingTorus.PeripheralTransport` green; ledger signatures identical | 6 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B11 | — (reuse only) | C3 N24: `ComplexGeometry.imaginary_square_div` | landed source (`Lib/Analysis/Complex/Mobius.lean`) matches the ledger signature | landed by C3 |
| B12 | 17044f45 | `HolomorphicCover.pointed_lift` | `lake.sh build Lib.Geometry.Complex.Surface.Covering` green; ledger signatures identical | 1 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B13 | 9cda6b93 | `Monoid.CoprodI.factorInversion`, `Monoid.CoprodI.factorInversion_of`, `Monoid.CoprodI.factorInversion_involutive`, `Monoid.Coprod.factorInversion`, `Monoid.Coprod.factorInversion_factors` | `lake.sh build Lib.GroupTheory.FreeProduct.FactorInversion` green; ledger signatures identical | 5 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B14 | d3d0f701 | `ComplexGeometry.compact_pair_quotient`, `ComplexGeometry.compactPairQuotientAtlas`, `ComplexGeometry.compactPairQuotientAtlas_local` | `lake.sh build Lib.Geometry.Complex.Quotient.ChangeOfMarking` green; ledger signatures identical | 3 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B15 | 5dddad24 | `ComplexGeometry.equivariantQuotientHomeomorph`, `ComplexGeometry.equivariantQuotientHomeomorph_mk`, `ComplexGeometry.equivariantQuotient_biholomorphic`, `ComplexGeometry.equivariantQuotient_base`, `ComplexGeometry.conjugacy_free_proper` | `lake.sh build Lib.Geometry.Complex.Quotient.ChangeOfMarking` green; ledger signatures identical | 5 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B16 | dcb4dcfa | `Center.Native.PeriodConvention.native_data` | `lake.sh build Center.Native.Algebra.PeriodConvention` green; ledger signatures identical | 1 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B17 | 6da77dc4 | `Center.Native.PeriodConvention.native_geometric_receipt` | `lake.sh build Center.Native.Algebra.PeriodConvention` green; ledger signatures identical | 1 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B18 | 3ff54bb5 | `Center.Native.PeriodConvention.nativeTriple`, `Center.Native.PeriodConvention.nativeTriple_spec`, `Center.Native.PeriodConvention.native_cusp_germs` | `lake.sh build Center.Native.Algebra.PeriodConvention` green; ledger signatures identical | 3 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B19 | 662ee452 | `Center.Native.PeriodConvention.native_kernel_covariance`, `Center.Native.PeriodConvention.native_peripheral_increment` | `lake.sh build Center.Native.Algebra.PeriodConvention` green; ledger signatures identical | 2 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B20 | bbbe88c6 | `Center.Native.PeriodConvention.markingInvolution`, `Center.Native.PeriodConvention.markingInvolution_identities`, `Center.Native.PeriodConvention.markingReal`, `Center.Native.PeriodConvention.markingComplex`, `Center.Native.PeriodConvention.marking_coordinates`, `Center.Native.PeriodConvention.marking_involutive`, `Center.Native.PeriodConvention.totalMarking`, `Center.Native.PeriodConvention.totalMarking_apply` | `lake.sh build Center.Native.Algebra.PeriodConvention` green; ledger signatures identical | 8 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B21 | 2f9fbe7d | `Center.Native.PeriodConvention.conversion`, `Center.Native.PeriodConvention.conversionMultiplier`, `Center.Native.PeriodConvention.conversionFinalBlock`, `Center.Native.PeriodConvention.conversion_normalized` | `lake.sh build Center.Native.Algebra.PeriodConvention` green; ledger signatures identical | 4 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B22 | 834ad807 | `Center.Native.PeriodConvention.conversion_sign` | `lake.sh build Center.Native.Algebra.PeriodConvention` green; ledger signatures identical | 1 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B23 | 35322438 | `Center.Native.PeriodConvention.lowerRegion`, `Center.Native.PeriodConvention.upperRegion`, `Center.Native.PeriodConvention.graphRegionHomeomorph`, `Center.Native.PeriodConvention.graphRegionHomeomorph_apply`, `Center.Native.PeriodConvention.graphRegionHomeomorph_symm_apply`, `Center.Native.PeriodConvention.conversion_biholomorphic`, `Center.Native.PeriodConvention.rowPlane`, `Center.Native.PeriodConvention.period_real_determinant`, `Center.Native.PeriodConvention.native_and_converted_transverse` | `lake.sh build Center.Native.Algebra.PeriodConvention` green; ledger signatures identical | 9 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B24 | 0f2444fe | `Center.Native.PeriodConvention.coordinateDual`, `Center.Native.PeriodConvention.coordinateDual_apply`, `Center.Native.PeriodConvention.rowHermitian`, `Center.Native.PeriodConvention.planes_annihilator`, `Center.Native.PeriodConvention.converted_kernel`, `Center.Native.PeriodConvention.normalized_block_lagrangian`, `Center.Native.PeriodConvention.row_form_signature`, `Center.Native.PeriodConvention.exterior_transport`, `Center.Native.PeriodConvention.normalized_row_lagrangian` | `lake.sh build Center.Native.Algebra.PeriodConvention` green; ledger signatures identical | 9 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B25 | 84b32141 | `Center.Native.PeriodConvention.factorInversion`, `Center.Native.PeriodConvention.upperTriple`, `Center.Native.PeriodConvention.inverse_generator_covariance`, `Center.Native.PeriodConvention.converted_plane_covariance`, `Center.Native.PeriodConvention.conversion_intertwines` | `lake.sh build Center.Native.Algebra.PeriodConvention` green; ledger signatures identical | 5 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B26 | 0f86d568 | `Center.Native.PeriodConvention.reversedPeripheral`, `Center.Native.PeriodConvention.rebasedLog`, `Center.Native.PeriodConvention.rebasedParameter`, `Center.Native.PeriodConvention.reversed_peripheral_word`, `Center.Native.PeriodConvention.reversed_peripheral_coordinate` | `lake.sh build Center.Native.Algebra.PeriodConvention` green; ledger signatures identical | 5 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B27 | 3e1e86ac | `Center.Native.PeriodConvention.convertedShiftOne`, `Center.Native.PeriodConvention.convertedShiftTwo`, `Center.Native.PeriodConvention.residueInvolution`, `Center.Native.PeriodConvention.convertedLiftOne`, `Center.Native.PeriodConvention.convertedLiftTwo`, `Center.Native.PeriodConvention.converted_lift_coordinates`, `Center.Native.PeriodConvention.converted_lift_powers`, `Center.Native.PeriodConvention.finite_marking_transport`, `Center.Native.PeriodConvention.finite_charge_table`, `Center.Native.PeriodConvention.converted_finite_powers` | `lake.sh build Center.Native.Algebra.PeriodConvention` green; ledger signatures identical | 10 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B28 | 232bc934 | `Center.Native.PeriodConvention.convertedCuspShift`, `Center.Native.PeriodConvention.convertedCuspLift`, `Center.Native.PeriodConvention.converted_cusp_lift`, `Center.Native.PeriodConvention.affine_cusp_transport` | `lake.sh build Center.Native.Algebra.PeriodConvention` green; ledger signatures identical | 4 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B29 | 4c33e312 | `Center.Native.PeriodConvention.signed_deck_receipt`, `Center.Native.PeriodConvention.deck_character_transport`, `Center.Native.PeriodConvention.converted_deck_values` | `lake.sh build Center.Native.Algebra.PeriodConvention` green; ledger signatures identical | 3 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B30 | d39f9e24 | `Center.Native.PeriodConvention.transportedSplitting`, `Center.Native.PeriodConvention.noether_joint_transport`, `Center.Native.PeriodConvention.transportedSplitting_eγ` | `lake.sh build Center.Native.Algebra.PeriodConvention` green; ledger signatures identical | 3 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B31 | 17ad7f19 | `Center.Native.PeriodConvention.cuspImage`, `Center.Native.PeriodConvention.cuspCoinvariants`, `Center.Native.PeriodConvention.cuspCoinvariantCoordinates`, `Center.Native.PeriodConvention.cuspCoinvariantCoordinates_mk`, `Center.Native.PeriodConvention.cuspImage_exact` | `lake.sh build Center.Native.Algebra.PeriodConvention` green; ledger signatures identical | 5 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B32 | 80f680aa | `Center.Native.PeriodConvention.rebaseMatrix`, `Center.Native.PeriodConvention.windingTransport`, `Center.Native.PeriodConvention.windingTransport_mk`, `Center.Native.PeriodConvention.winding_coordinates`, `Center.Native.PeriodConvention.boundary_section_transport` | `lake.sh build Center.Native.Algebra.PeriodConvention` green; ledger signatures identical | 5 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B33 | fe9465e8 | `Center.Native.PeriodConvention.convertedMatrixInput`, `Center.Native.PeriodConvention.convertedPeriods`, `Center.Native.PeriodConvention.convertedQuotientFrame`, `Center.Native.PeriodConvention.standardFibreAtlas`, `Center.Native.PeriodConvention.nativePeriodChart`, `Center.Native.PeriodConvention.convertedPeriodChart`, `Center.Native.PeriodConvention.period_charts_apply`, `Center.Native.PeriodConvention.period_charts_biholomorphic`, `Center.Native.PeriodConvention.native_affine_coordinates` | `lake.sh build Center.Native.Algebra.PeriodConvention` green; ledger signatures identical | 9 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B34 | ebd28292 | `Center.Native.PeriodConvention.upstairs_comparison` | `lake.sh build Center.Native.Algebra.PeriodConvention` green; ledger signatures identical | 1 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B35 | 3ddae34c | `Center.Native.PeriodConvention.convertedDeckGroup`, `Center.Native.PeriodConvention.deckConjugacy`, `Center.Native.PeriodConvention.deckConjugacy_apply`, `Center.Native.PeriodConvention.ConvertedOpen`, `Center.Native.PeriodConvention.convertedOpenTopology`, `Center.Native.PeriodConvention.convertedMk`, `Center.Native.PeriodConvention.converted_quotient_topology`, `Center.Native.PeriodConvention.convertedDeck_holomorphic`, `Center.Native.PeriodConvention.convertedOpenAtlas`, `Center.Native.PeriodConvention.openComparison`, `Center.Native.PeriodConvention.openComparison_mk`, `Center.Native.PeriodConvention.convertedProjection`, `Center.Native.PeriodConvention.open_comparison_biholomorphic`, `Center.Native.PeriodConvention.convertedDeckProjection`, `Center.Native.PeriodConvention.converted_exact_kernel`, `Center.Native.PeriodConvention.finiteNeighborhoodComparison`, `Center.Native.PeriodConvention.finiteNeighborhoodComparison_apply`, `Center.Native.PeriodConvention.finiteNeighborhood_biholomorphic`, `Center.Native.PeriodConvention.converted_generators`, `Center.Native.PeriodConvention.ConvertedFibre`, `Center.Native.PeriodConvention.convertedFibreTopology`, `Center.Native.PeriodConvention.fibreComparison`, `Center.Native.PeriodConvention.fibreComparison_apply`, `Center.Native.PeriodConvention.fibre_comparison_geometry` | `lake.sh build Center.Native.Algebra.PeriodConvention` green; ledger signatures identical | 24 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B36 | 8b70e06d | `Center.Native.PeriodConvention.rebased_upper_triple`, `Center.Native.PeriodConvention.rebased_algebra` | `lake.sh build Center.Native.Algebra.PeriodConvention` green; ledger signatures identical | 2 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B37 | 3315be4d | `Center.Native.PeriodConvention.rebasedRemainder`, `Center.Native.PeriodConvention.rebased_cusp_germ` | `lake.sh build Center.Native.Algebra.PeriodConvention` green; ledger signatures identical | 2 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B38 | 714097a8 | `Center.Native.PeriodConvention.generatorLog`, `Center.Native.PeriodConvention.logarithmic_signs`, `Center.Native.PeriodConvention.generator_log_matrix`, `Center.Native.PeriodConvention.converted_monodromy_signs` | `lake.sh build Center.Native.Algebra.PeriodConvention` green; ledger signatures identical | 4 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B39 | 64c2210a | `Center.Native.PeriodConvention.upperRowRestriction`, `Center.Native.PeriodConvention.upperRowRestriction_apply`, `Center.Native.PeriodConvention.upper_presentation`, `Center.Native.PeriodConvention.upper_presentation_unique`, `Center.Native.PeriodConvention.upper_presentation_pullback` | `lake.sh build Center.Native.Algebra.PeriodConvention` green; ledger signatures identical | 5 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B40 | 8b5588bd | `Center.Native.PeriodConvention.parameter_transport`, `Center.Native.PeriodConvention.cusp_limits` | `lake.sh build Center.Native.Algebra.PeriodConvention` green; ledger signatures identical | 2 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B41 | b5268f07 | `Center.Native.PeriodConvention.Dictionary`, `Center.Native.PeriodConvention.nativePeriodConventionDictionary`, `Center.Native.PeriodConvention.Dictionary.mk`, `Center.Native.PeriodConvention.Dictionary.markingInvolution_identities`, `Center.Native.PeriodConvention.Dictionary.conversion_normalized`, `Center.Native.PeriodConvention.Dictionary.conversion_sign`, `Center.Native.PeriodConvention.Dictionary.graphRegionHomeomorph_apply`, `Center.Native.PeriodConvention.Dictionary.graphRegionHomeomorph_symm_apply`, `Center.Native.PeriodConvention.Dictionary.conversion_biholomorphic`, `Center.Native.PeriodConvention.Dictionary.period_real_determinant`, `Center.Native.PeriodConvention.Dictionary.native_and_converted_transverse`, `Center.Native.PeriodConvention.Dictionary.planes_annihilator`, `Center.Native.PeriodConvention.Dictionary.converted_kernel`, `Center.Native.PeriodConvention.Dictionary.normalized_block_lagrangian`, `Center.Native.PeriodConvention.Dictionary.normalized_row_lagrangian`, `Center.Native.PeriodConvention.Dictionary.row_form_signature`, `Center.Native.PeriodConvention.Dictionary.exterior_transport`, `Center.Native.PeriodConvention.Dictionary.inverse_generator_covariance`, `Center.Native.PeriodConvention.Dictionary.converted_plane_covariance`, `Center.Native.PeriodConvention.Dictionary.conversion_intertwines`, `Center.Native.PeriodConvention.Dictionary.reversed_peripheral_word`, `Center.Native.PeriodConvention.Dictionary.reversed_peripheral_coordinate`, `Center.Native.PeriodConvention.Dictionary.finite_marking_transport`, `Center.Native.PeriodConvention.Dictionary.finite_charge_table`, `Center.Native.PeriodConvention.Dictionary.converted_finite_powers`, `Center.Native.PeriodConvention.Dictionary.converted_lift_coordinates`, `Center.Native.PeriodConvention.Dictionary.converted_lift_powers`, `Center.Native.PeriodConvention.Dictionary.affine_cusp_transport`, `Center.Native.PeriodConvention.Dictionary.converted_cusp_lift`, `Center.Native.PeriodConvention.Dictionary.signed_deck_receipt`, `Center.Native.PeriodConvention.Dictionary.deck_character_transport`, `Center.Native.PeriodConvention.Dictionary.converted_deck_values`, `Center.Native.PeriodConvention.Dictionary.noether_joint_transport`, `Center.Native.PeriodConvention.Dictionary.transportedSplitting_eγ`, `Center.Native.PeriodConvention.Dictionary.cuspImage_exact`, `Center.Native.PeriodConvention.Dictionary.cuspCoinvariantCoordinates_mk`, `Center.Native.PeriodConvention.Dictionary.windingTransport_mk`, `Center.Native.PeriodConvention.Dictionary.winding_coordinates`, `Center.Native.PeriodConvention.Dictionary.boundary_section_transport`, `Center.Native.PeriodConvention.Dictionary.period_charts_apply`, `Center.Native.PeriodConvention.Dictionary.period_charts_biholomorphic`, `Center.Native.PeriodConvention.Dictionary.native_affine_coordinates`, `Center.Native.PeriodConvention.Dictionary.upstairs_comparison`, `Center.Native.PeriodConvention.Dictionary.openComparison_mk`, `Center.Native.PeriodConvention.Dictionary.open_comparison_biholomorphic`, `Center.Native.PeriodConvention.Dictionary.converted_exact_kernel`, `Center.Native.PeriodConvention.Dictionary.converted_generators`, `Center.Native.PeriodConvention.Dictionary.fibre_comparison_geometry`, `Center.Native.PeriodConvention.Dictionary.rebased_upper_triple`, `Center.Native.PeriodConvention.Dictionary.rebased_algebra`, `Center.Native.PeriodConvention.Dictionary.rebased_cusp_germ`, `Center.Native.PeriodConvention.Dictionary.logarithmic_signs`, `Center.Native.PeriodConvention.Dictionary.generator_log_matrix`, `Center.Native.PeriodConvention.Dictionary.converted_monodromy_signs`, `Center.Native.PeriodConvention.Dictionary.upperRowRestriction_apply`, `Center.Native.PeriodConvention.Dictionary.upper_presentation`, `Center.Native.PeriodConvention.Dictionary.upper_presentation_unique`, `Center.Native.PeriodConvention.Dictionary.parameter_transport`, `Center.Native.PeriodConvention.Dictionary.cusp_limits` | `lake.sh build Center.Native.Algebra.PeriodConvention` green; ledger signatures identical | 59 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B42 | bf3df73a | `Center.Native.PeriodConvention.admissible_shifted_supplier` | `lake.sh build Center.Native.Algebra.PeriodConvention` green; ledger signatures identical | 1 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B43 | 02f3ec89 | `Center.Native.PeriodConvention.full_kernel_supplier` | `lake.sh build Center.Native.Algebra.PeriodConvention` green; ledger signatures identical | 1 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B44 | 2748321c | `Center.Native.PeriodConvention.nativeQuotientFactor`, `Center.Native.PeriodConvention.native_normalized_quotient`, `Center.Native.PeriodConvention.native_carrier_duality` | `lake.sh build Center.Native.Algebra.PeriodConvention` green; ledger signatures identical | 3 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B45 | 6f14a3e7 | `Center.Native.PeriodConvention.nativeComplexStructureMatrix`, `Center.Native.PeriodConvention.native_signatures`, `Center.Native.PeriodConvention.nativeComplexStructure_coordinates` | `lake.sh build Center.Native.Algebra.PeriodConvention` green; ledger signatures identical | 3 outputs ⊆ [propext, Classical.choice, Quot.sound] |
| B46 | 160bc3da | `Center.Native.PeriodConvention.regularLocusAtlas`, `Center.Native.PeriodConvention.regularBaseAtlas`, `Center.Native.PeriodConvention.regular_atlas_compatibility`, `Center.Native.PeriodConvention.regularCoarseCoordinate`, `Center.Native.PeriodConvention.regularCoarseCoordinate_apply`, `Center.Native.PeriodConvention.native_surface_supplier` | `lake.sh build Center.Native.Algebra.PeriodConvention` green; ledger signatures identical | 6 outputs ⊆ [propext, Classical.choice, Quot.sound] |

## Returns and supplier waits

- **B47 / N47 — RETURN to Stage 1–3 (missing mathematical step): `marked_regular_meridians`.**
  The record asks, for every regular point `z`, for a marking `mark : FreeGroup (Fin 2) ≃*
  TraversalGroup (regularMk z)` whose two generators are positive meridians about `0` and `1` (and
  whose product is a positive infinity meridian) *and* whose endpoint images are exactly `a₁`, `a₂`
  (and `a₀`). The suppliers give only: an abstract pair-of-pants marking with the meridian properties
  (`RiemannSurface.pair_of_pants_marking`, existential paths, no control of the lifted endpoints), and
  `RiemannSurface.peripheral_normal_closure` (kernel of the endpoint map and an abstract isomorphism
  `Γ ≅ C₃ * C₄`); the K6 analysis of the lifted meridians is private and yields only the orders `3`,
  `4`. The textbook (K6 P027/P028b, register H7) treats "based loops compatible with the retained
  marking" as given input; no accepted text proves that such a marking exists for the native
  action. Two genuinely new steps are needed: (i) the local rotation analysis at the cone points
  — a positive meridian about `0` lifts to a counterclockwise arc about a lift `u • p₁` of the cone
  point, so its endpoint is `u a₁ u⁻¹` with exponent `+1` (this uses
  `deriv nativeFirstMobius nativeFirstPoint = exp (2πi/3)`, `nativeFirstMobius_deriv`, and the
  analogue `i` at `p₂`); (ii) a simultaneous-conjugacy argument: if the endpoint images `x, y` of a
  free basis of meridians generate `Γ` as the factors `C₃ * C₄` and `x ~ a₁`, `y ~ a₂`, then
  `(x, y) = (w a₁ w⁻¹, w a₂ w⁻¹)` for one `w` (automorphisms of `C₃ * C₄` preserving the conjugacy
  classes of `a₁`, `a₂` are inner), after which conjugating the marking by a traversal with endpoint
  `w⁻¹` gives the record. Neither step is in the K6/C3 suppliers or the K7 textbook. The node is not
  false as far as I can tell (the orientation `exp (2πi/3)` matches `a₁`). Because the boundary is
  one commit, the other eight N47 outputs are also not committed; a draft that compiles all of them
  against the B46 head except `marked_regular_meridians` (and with one `sorry` for the
  `¬ SimplyConnectedSpace regularLocus` conjunct of `three_covers`, provable from `endpoint_exact` +
  the torsion of `a₁` + the free traversal group of `ℂ ∖ {0, 1}`) is kept *outside the tree* at
  `/home/goblin/seats/stage6-algebra-K7/scratch/N47_draft.lean` for the next seat.
- No supplier waits: all 1378 resolvable supplier names were present; the four absent K6 N35 names
  are consumed by no K7 record.

## Unrecorded helpers

All unrecorded declarations are `private` (none is consumed by another file):

- `PeriodLinearAlgebra.mulVec_surjective_iff_transpose_injective` (B04).
- `PeriodLinearAlgebra.splitTwo` (B07).
- `PeripheralTransport.rho_conj_apply` (B10); the range equality of `reverseRebase` is proved inline
  (an exposed definition of a `module` file cannot use a private lemma).
- `ComplexGeometry.symm_equivariant` (B15).
- B20: markingInvolution_sq, markingReal_involutive, markingComplex_involutive (private)
- B23: ne_zero_of_im_ne_zero, conversion_mem_upper, conversion_mem_lower, continuous_conversion_on, continuousOn_discriminant, differentiableOn_conversion (private)
- B25: upperTriple_im_ne, nativeTriple_first, nativeTriple_second, marking_conj_homology, castC_mul, mem_rowPlane_iff (private); conversion_intertwines placed before its consumer inverse_generator_covariance
- B26: cuspParameter_inv_shift (private)
- B27: realMat_A₁_cube, realMat_A₂_four, affine_iterate (private); converted_finite_powers placed before converted_lift_powers
- B28: totalMarking_sq (private)
- B29: convertedShift_charges, markingReal_zero_coord (private)
- B31: M₀_sub_one_mulVec, mem_cuspImage, cuspCoordinateMap, cuspCoordinateMap_surjective, cuspImage_eq_ker (private)
- B32: rebase_coords, rebase_inverse, rebase_map_cuspImage (private); windingTransport is Submodule.Quotient.equiv of x ↦ -C M₀⁻¹ x
- B33: period_real_bijective, nativeTriple_mem_lower, upperTriple_mem, hol_periodMap, upperTriple_hol, globalPeriodHomeo, globalPeriodHomeo_bihol, embed_realMat (private); the by-sorry fields of convertedMatrixInput/convertedQuotientFrame/standardFibreAtlas filled; nativePeriodChart/convertedPeriodChart are globalPeriodHomeo of the C3 resp. converted global quotient frame
- B34: hol_comp, hol_fibre_linear (private)
- B35: totalMarking_symm_apply, marking_equivariant, native_free_proper, converted_free_proper, periodTotal_deck_holomorphic, periodTotal_marking_bihol, marking_translation, totalMarking_inv, deckConjugacy_symm_val, continuous_convertedProjection, contMDiff_of_val_comp, exists_transport_atlas, nativePreimage, convertedPreimage, nativePreimageAtlas, convertedPreimageAtlas, nativeDeck_period_covariance' (private; the last re-proves the private C3 lemma of the same content)
- B36: rebased_algebra placed before its consumer rebased_upper_triple
- B38: rebasedLog_reversed (private, extracted from the proof of reversed_peripheral_coordinate; that proof now uses it, statement unchanged)
- B39: rowVec_coords, rowVec_injective, nativeGraphPlane_injective (private); upperRowRestriction is the inverse of LinearEquiv.ofInjective of the row frame
- B40: cuspRegular_bounded (private; re-proves the private C3 lemma of the same content)
- B44: rowPlane_covariance (private; extracted, now also used by converted_plane_covariance, statement unchanged), periodSection, periodMap_section, quotientFactorMap, quotientFactorMap_spec, quotientFactorMap_bijective (private); nativeQuotientFactor := LinearEquiv.ofBijective of w ↦ Π(p(gz)) A_g s(w)
- B45: realPositiveIndex_reindex, realInertia_reindex, graph_im_det_ne (private); the identification Q_Λ = reindex (weightedForm 6) is proved locally (Center.Native.Complex.GraphNormalization.native_form_dictionary is outside the recorded import frontier)
- B46: regularLocusOpens, regularBaseOpens, stabilizer_card_conj, stabilizer_card, regular_iff_coordinate (private); the atlases are the open-subset structures of baseAtlas resp. coarseBaseAtlas

Where a C3 lemma was private (`nativeDeck_period_covariance`, `nativeCuspRegular_bounded`), its
short proof is repeated privately (B35, B40). B33's `hol_periodMap` is not a repetition: it
generalises C3's private `nativePeriod_holomorphic` (the native triple `scalarLift`,
`firstAffineFunction`, `shiftedSecond c`) to an arbitrary triple of holomorphic functions on the
upper half-plane (see "For the ledger").

## Import changes

- B05: `Lib/LinearAlgebra/Complex/Realification.lean` additionally imports
  `Mathlib.RingTheory.Complex` and `Mathlib.RingTheory.Norm.Transitivity` (`LinearMap.det_restrictScalars`,
  `Algebra.norm_complex_apply`).
- B07: `Lib/Geometry/Complex/PeriodPlane/SymplecticGraph.lean` imports
  `Lib.Geometry.Complex.GraphNormalization` (the ledger's N07 imports field); no cycle; `lake build
  Center` green after the change.
- B10: `Lib/Topology/MappingTorus/PeripheralTransport.lean` additionally imports `Mathlib.Tactic.Abel`
  and `Mathlib.Tactic.Group` (tactics).
- B16: `Center/Native/Algebra/PeriodConvention.lean` imports exactly the recorded production frontier.
- New modules registered: `Lib.lean` (+5: Realification, Marking, PeripheralTransport,
  FactorInversion, ChangeOfMarking), `Center.lean` and `Center/Proof/AxiomAudit.lean`
  (+PeriodConvention); every output is probed (`#check` + `#print axioms`) in `Lib/AxiomAudit.lean`
  resp. `Center/Proof/AxiomAudit.lean`, appended per boundary.

## Final check and closure lines

Head after B46: `160bc3da` (42 commits on 146a7854; B01–B03, B11 reuse only; B47 returned).

- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1` →
  `Build completed successfully (10121 jobs).`; audit lines (across wrapped output):
  8863 × `[propext, Classical.choice, Quot.sound]`, 262 × `[propext, Quot.sound]`, 56 × `[propext]`,
  5 × `[Quot.sound]`, 42 × `does not depend on any axioms`; 0 `sorryAx`.
- chain `lake.sh build Solution S6Shortcuts S6 Challenge` → `Build completed successfully (9720 jobs).`;
  the only `sorry` warning is the sanctioned `Challenge.lean:42:8`.
- `python3 scripts/lib_stock_census.py --check` → `ratchet PASS: 38 <= baseline 1648`.
- isolation greps: no `Lib/` file imports Shared/Hopf/Center/W4W1/Unused; `Shared/` imports no
  Hopf/Center; `Center/` imports no Hopf; `Unused` is imported only inside `Unused/`; the new and
  appended FREE code names no project constant; no `sorry`/`axiom`/`opaque`/`native_decide` in the
  `.lean` files changed since 146a7854 (one hit: the word "axiom" in the `Lib/AxiomAudit.lean`
  header); `git diff --check 146a7854 HEAD` → no output.
- closure (`lake.sh env lean --run scripts/closure_count.lean <module> <constant> <prefix>`):
  `Center.Native.mathoverflow_1973_of_native` (module `W4W1.NativeCircuit`) → `103200 constants`,
  0 from `Hopf`, 0 from `Shared.Proof.LCP` (unchanged: no output of this packet enters it).
  Main CHARGED output `Center.Native.PeriodConvention.nativePeriodConventionDictionary` →
  `82478 constants`, 0 from `Hopf`, 0 from `Shared.Proof.LCP`; `native_surface_supplier` →
  `70813 constants`, 0 / 0.
- Public outputs: 284 of the 293 §3 names resolve (`#check` of each with `import Lib`, `import
  Center`); the missing 9 are exactly the N47 outputs. A whitespace-normalized textual comparison of
  every N01–N46 ledger declaration block with the source (fields displayed as `by sorry` matched as
  wildcards) finds 221/221 present.

## For the ledger

- Order within the file differs from the record order only where a later-listed output is consumed
  by an earlier one: `conversion_intertwines` precedes `inverse_generator_covariance` (B25),
  `converted_finite_powers` precedes `converted_lift_powers` (B27), `rebased_algebra` precedes
  `rebased_upper_triple` (B36). Signatures are unchanged.
- Recorded hypotheses the proofs do not use are kept (linter `unusedVariables`/`unusedSectionVars`):
  N06 `hQ`, `hn`; N08 `hm`, `hχ`; N14 `[FiniteDimensional ℂ E]` in `compact_pair_quotient`;
  N25 `hc` in `inverse_generator_covariance`; N36 `hc` in
  `rebased_upper_triple`; and the named `∀`-binders of the N41 `Dictionary` fields (`ht`, `hp`,
  `hs`, `hE`, `hf`).
- `windingTransport` (N32) is the quotient map of `λ ↦ -C M₀⁻¹ λ` (`Submodule.Quotient.equiv`);
  `windingTransport_mk` holds by `rfl` in its first form. `nativeQuotientFactor` (N44) is
  `LinearEquiv.ofBijective` of `w ↦ Π(p(g z)) A_g (0, 0, w₀, w₁)`. `upperRowRestriction` (N39) is the
  inverse of the row frame `a ↦ Πᵀ a`. The period charts (N33) are global period coordinates of the
  global quotient frames; `standardFibreAtlas` is the product structure. `deckConjugacy` (N35) is
  `MulEquiv.subgroupMap`, so `deckConjugacy_apply` is `rfl`.
- N45: the identification `Q_Λ = reindex (weightedForm 6)` is proved inside the boundary because
  `Center.Native.Complex.GraphNormalization` (K6 N47, `native_form_dictionary`) is not in the
  recorded import frontier.
- N47: see the return above; the record should be split (covers, pullback and definitions are
  provable now) and the marking statement given an accepted textbook proof.
- Candidate Lib promotion: the private `hol_periodMap` (B33, `PeriodConvention.lean`) — the period
  map `z ↦ nativePeriodMap (t z) (u z) (v z)` of any holomorphic triple `t u v` on the upper
  half-plane is holomorphic. It generalises C3's private `nativePeriod_holomorphic`, which would
  become its instance.
- FREE records without a consumer in the landed K7 tree (ruling (g)/`Unused` decision at the next
  amendment): N05 (`Realification.lean`), N06's `antisymplectic_hermitian`, N08, N09
  (`Marking.lean`), N10's `reverseRebase`/`cocycle_reverse_rebase` family, N12 (until N47 lands)
  and N14. The two corresponding imports of `PeriodConvention.lean`
  (`Lib.LinearAlgebra.Complex.Realification` for N05, `Lib.LinearAlgebra.AffineSpace.Marking` for
  N08/N09) are frontier-only: recorded in the production frontier, but no landed proof uses them.
- `Dictionary.parameter_transport` (N41) binds `∀ (c a : ℂ)`, shadowing the structure parameter
  `c`, exactly as recorded. The field is strictly stronger than the unshadowed one and harmless;
  rename the bound variable at the next amendment.

## For the owner

The dictionary is complete except for the exact marking of the regular meridians (N47): the
statement that the two standard meridians of `ℂ ∖ {0, 1}` lift, at every base point, to exactly
`a₁` and `a₂` is used by the papers as a convention of the marking, but nothing proves that a
marking with this property and with genuine positive meridians exists. The orientation data
(`a₁` rotates by `+2π/3` at its vertex, `a₂` by `+π/2`) make it true; a short argument (local
rotation at the cone points plus "automorphisms of `C₃ * C₄` fixing the two elliptic conjugacy
classes are inner") would close it.

Model: Claude Opus 5.5, effort high.

## Integration and review notes 2026-10-28

Fix seat (Claude Opus 5.5, effort high). Merge head `993b16b1` = `seat/stage6-algebra-K7` (160bc3da)
+ center/native `eb058ecd` (C3 amendment `d74d65a2`, K6 amendment); `git merge-base --is-ancestor
eb058ecd HEAD` holds. Own ledger records unchanged by the recertification (`bd7e9903…`).

### Integration of the landed C3/K6 amendment forms (item 0)

- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1` at `993b16b1`
  → `Build completed successfully (10123 jobs).` on the first run, with no source change.
- Integration changes: **0**. The K7 additions since 146a7854 (the eleven `.lean` files of
  B04–B46) call none of the changed supplier forms of the recert §4 table: no occurrence of K6
  `surface_fundamentalGroup_countable`, `overlap_components_countable` (N38),
  `essential_graph_invariant` (N43), `holomorphic_log_descent` (N44), `peripheral_normal_closure`
  (N46), the four N35 outputs, nor of C3 `sphere_torsor_translate`, `differentialRatio*`,
  `sphereMap_meromorphic_coordinate`, `squareRoot_character_from_order`,
  `firstAffineFunction_root_sign_independent`, `finite_quotient_characters`, the N28 witness,
  `nativeAffineGauge_peripheral`, `nativeRadialBaseChange_not_holomorphic` (grep of the added lines).
  The K6 moves to `Unused/` touch no K7 consumer (no `Lib`/`Center`/`Shared` file imports `Unused`).
- Actual amended supplier signatures at `993b16b1` (verbatim `#check`, appended to
  `SUPPLIER_SIGNATURES.txt`): the four K6 N35 outputs now resolve (`regular_principal_cover` and
  `restrict_free_locus` with `[T2Space S] [LocallyCompactSpace S]` after the topology;
  `regular_local_inverse`, `power_not_covering`); `essential_graph_invariant a xi z hxi`;
  `holomorphic_log_descent p hs hloc L hL hper`; `peripheral_normal_closure` without `ha hb`; N38's
  two theorems with the `omit` scopes of the new column. All agree with the recert §4 new column.
  The earlier "Missing at HEAD" list is therefore empty at this head.

### Items

| Item | Status | Commit |
|---|---|---|
| 0 Build the merged head, integrate the amendment forms | done; green first try, 0 source changes | `b63ed9b1` |
| 1 Review lows L1–L4 (documentation/ledger) | done (L1 N15 `hp` removed from the unused list; L2 `hol_periodMap` a generalisation, listed as Lib-promotion candidate; L3 consumer-free FREE records and the two frontier-only imports; L4 shadowed `c`) | `9529d465` |
| 2 Optional tidy of `realPositiveIndex_reindex`/`realInertia_reindex` (L5) | skipped: the review's tidy is a new public FREE lemma in K6's `GraphNormalization.lean` ("realInertia is invariant under coordinate permutation"), which is a public change outside this seat's mandate; a private-only rewrite saves only a few lines. Left for the next K6/K7 amendment. | — |
| 3 This section, `PROGRESS.md` | done | this commit |

N47 is not implemented (still returned to Stage 1–3; `scratch/N47_draft.lean` untouched).

### Final check and closure lines at the integrated head

- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1` →
  `Build completed successfully (10123 jobs).`; audit lines (across wrapped output, including the
  chain): 8872 × `[propext, Classical.choice, Quot.sound]`, 262 × `[propext, Quot.sound]`,
  56 × `[propext]`, 5 × `[Quot.sound]`, 42 × `does not depend on any axioms`; 0 `sorryAx`.
- chain `lake.sh build Solution S6Shortcuts S6 Challenge` → `Build completed successfully (9719 jobs).`;
  only `sorry` warning the sanctioned `Challenge.lean:42:8`.
- `python3 scripts/lib_stock_census.py --check` → `ratchet PASS: 38 <= baseline 1648`.
- isolation greps: no `Lib/` `.lean` file imports Shared/Hopf/Center/W4W1/Unused; `Shared/` imports
  no Hopf/Center; `Center/` imports no Hopf; `Unused` is imported only inside `Unused/`; no
  `sorry`/`axiom`/`opaque`/`native_decide`/`admit` in added `.lean` lines since 146a7854;
  `git diff --check eb058ecd HEAD` → no output.
- closure (`scripts/closure_count.lean`), prefixes `Hopf` and `Shared.Proof.LCP`:
  `Center.Native.mathoverflow_1973_of_native` → `103200 constants`, 0 / 0 (unchanged);
  `nativePeriodConventionDictionary` → `82474 constants`, 0 / 0 (was 82478: −4, with no K7 source
  change; the closure meets the amendments only in K6's `GraphNormalization.lean`, whose hygiene
  rewrite factors the duplicated diagonal-rescaling step of `hermitian_inertia`/`inertia_real_diagonal`
  into the private `inv_sqrt_abs_mul_self` (now in the closure) and shortens proofs, so the count of
  auxiliary proof constants drops; none of the changed C3 forms is in this closure — not traced
  constant by constant); `native_surface_supplier` → `70813 constants`, 0 / 0 (unchanged).

### For the owner

The review's §6 simplifications, one line each, ranked; no decision taken:

1. Close N47 by transporting one base-point marking along paths in the regular locus
   (`isPathConnected_regularLocus`): mark at an interior point of the fundamental triangle and
   conjugate by the projected path; this needs only a local rotation/orientation lemma in K6
   (`cone_order` made public with the clause "the positive meridian about cone value `i` acts with
   derivative `e^{2πi/a_i}`"), not the theorem on automorphisms of `C₃ * C₄`.
2. Retire the content-free FREE record N09 and the trivial conjuncts of N08 (the joint transport is
   the definition `transportedSplitting s = −Js` plus `noether_joint_transport`).
3. Give N41 one public surface: either the `Dictionary` structure or the 56 theorems, not both
   (−290 duplicated lines).
4. N05 and N14 (and `antisymplectic_hermitian`) are true FREE facts with no K7 consumer; the saving
   is maintenance only.

Fix seat model: Claude Opus 5.5, effort high.

## N47 amendment packet 2026-10-28 (ledger 8681fea9…)

Model: codex (xhigh), one seat, no delegation. Worktree
`/home/goblin/hopf-stage6-algebra-K7-N47`; branch `seat/stage6-algebra-K7-N47`.
Initial HEAD verified: `bfe3ccb824f54356f4b87fec5fd4a064a7de2ea7`.
B01–B46 and the C3/K6 amendments are landed. The original N47 draft is read-only;
a copy is retained in this seat's scratch directory.

Verified frozen SHA-256 values before editing:

- Ledger: `8681fea9c23ac0eda1563d1c58b41f723f70d7b255b7eef404265113fe47a85a`.
- Textbook: `75149fdf8c5c2b3fcf3120969c43200a27f860641f2d36a9f712ea803a158bb0`.
- Decomposition: `23b510dcf3dfc6c3d762e298e5b4770a69d18952b17e214b91962ac907799fa3`.

The independent N47 textbook review and ledger re-freeze both give GO.
The explicit task order is B47F, B47R, B47a, B47b; the first two are independent.
The ledger classifies B47R as FREE and places its three generic outputs in
`Lib/Geometry/Complex/Surface/MeridianEndpoint.lean`; this recorded destination
is used despite the task summary's CHARGED label.

### Actual supplier signatures

[N47_SUPPLIER_SIGNATURES.txt](N47_SUPPLIER_SIGNATURES.txt) records the verbatim
compiler output of all 65 proof-API checks plus the four records' existing
type/definition dependencies (291 distinct checks, exit 0). The prospective
N47a names and their generated proof constants were excluded because they are
owned outputs, not suppliers. No missing or mismatched supplier was found.
K6's current `peripheral_normal_closure` omits the former lower-bound binders,
as already certified by the independent re-freeze.

### B47F — generating conjugates and simultaneous conjugacy

Commit: `27d0bcec` (`Generating conjugates of free-product factors`).
Both promised outputs are implemented in
`Lib/GroupTheory/FreeProduct/ConjugateFactors.lean` and registered in `Lib.lean`
and `Lib/AxiomAudit.lean`. Written signatures match the frozen record modulo
whitespace. All auxiliary declarations are private.

The proof uses the checked binary/indexed ULift maps. It strips the first and
last letters, expands the remaining conjugations with `NeWord.append`, and uses
`Word.equiv` uniqueness to exclude a nonidentity right-factor letter.
`Subgroup.closure_induction` converts generation into surjectivity of that
substitution. The second theorem applies the criterion to the conjugated
surjection, then uses commutativity in each factor.

- Focused build: `Build completed successfully (1159 jobs).`
- Separate importing probe: both `#check` commands resolve; exit 0.
- `Monoid.Coprod.conjugate_factors_generate_iff`: `[propext, Classical.choice, Quot.sound]`.
- `Monoid.Coprod.surjective_factorwise_conjugate_is_inner`: `[propext, Classical.choice, Quot.sound]`.
- `git diff --check`: no output. No forbidden imports or proof admissions.

For the ledger: no additional public output. For the owner: no return or
convention change. The required innerness theorem is retained even if the
native consumer uses the reviewer's direct generating-pair argument.

### B47R — positive local meridian endpoints

Commit: `5d2e3b46` (`Endpoints of positive meridians in rotation charts`).
The three promised outputs are in
`Lib/Geometry/Complex/Surface/MeridianEndpoint.lean`, registered in `Lib.lean`
and `Lib/AxiomAudit.lean`. All written public signatures match the record modulo
whitespace; all helpers are private.

The proof descends the coarse coordinate through the rotation power, proves the
descended holomorphic function locally injective, and takes a local logarithm of
its nonvanishing divided difference. This gives an explicit exponential lift
whose terminal logarithm differs by exactly `2πi`; the punctured-disc cyclic
group identifies its winding with the positive round meridian. The rotation
arc ends at the specified stabilizer element, and transporting its tail
conjugates that element. Both tail-invariance statements preserve their circles.
This implements P027's positive-winding argument; no native orientation is chosen
or changed. The elementary private path/winding calculations follow those in
`Surface/Covering.lean`; no private supplier constant is referenced and that
landed module is unchanged. Additional public-input type certificates are appended
to `N47_SUPPLIER_SIGNATURES.txt`.

- Focused build: `Build completed successfully (8776 jobs).`
- Separate importing probe: all three names resolve, exit 0.
- All three axiom lists: `[propext, Classical.choice, Quot.sound]`.
- No warnings in the new module; dependency warnings are unchanged.
- `git diff --check`: no output; no admissions or forbidden imports.

For the ledger: no additional public output. Returns: none.

### B47a — native covers and period pullback

Commit: `061071a1` (`Universal regular cover and native period pullback`).
All eight outputs are appended to `Center/Native/Algebra/PeriodConvention.lean`;
their written signatures and six data bodies match the frozen record. The original
draft's existing proofs are retained. The sole admission is replaced by the private
P032 proof: if the regular locus were simply connected, endpoint exactness would
make the endpoint homomorphism injective; transporting the pair-of-pants marking
would put an element of exact order three in a free group.

- Focused build: `Build completed successfully (9161 jobs).`
- Separate importing probe: eight outputs resolve, exit 0.
- All eight axiom lists are contained in `[propext, Classical.choice, Quot.sound]`.
- `git diff --check`: no output. No admissions, new hypotheses, or returns.

No K6 call required a signature workaround. The current `endpoint_exact`,
`universal_path_cover`, `intermediate_cover` and `intermediate_equivariance`
elaborate directly. For the ledger: no additional public output.

### B47b — compatible positive regular meridians

Commit: this boundary (`Compatible positive regular meridian marking`).
Both promised outputs are appended to `Center/Native/Algebra/PeriodConvention.lean`
and registered in `Center/Proof/AxiomAudit.lean`. All written public signatures
match the amended record modulo whitespace; every auxiliary declaration is private.
Additional native supplier type certificates are appended to
`N47_SUPPLIER_SIGNATURES.txt`.

The frozen first and second Mobius derivatives give the characters
`exp(2πi/3)` and `exp(2πi/4)` in the centered chart. The effective rotation
charts and B47R therefore give conjugacy to `a₁` and `a₂` with exponent +1.
No orientation or generator is changed. Transporting the pair-of-pants marking
gives a generating endpoint pair. The reviewer's direct P028 argument elaborates:
for conjugators `g,h`, the relative conjugator `g⁻¹h` factors as `ab`, and
`ga` conjugates both canonical generators to the endpoint pair. Endpoint
surjectivity supplies one correcting loop. Conjugating the marking by that loop
preserves the three positive meridian conditions and makes the endpoints exactly
`a₁`, `a₂`, and `a₀`.

- Focused build: `Build completed successfully (9163 jobs).`
- Separate importing probe: both outputs resolve, exit 0.
- Both axiom lists: `[propext, Classical.choice, Quot.sound]`.
- All fifteen new public output signatures match the four records textually
  modulo whitespace. No admissions or new hypotheses.

For the ledger: no additional public output. For the owner: no returns and no
convention changes; the required B47F innerness theorem is exported, while this
native proof uses its generation criterion directly. The comprehensive results follow.

The first comprehensive run caught the two new root `Lib.lean` imports after
its module comment. They were moved into the import header; no proof changed.
The corrected source passed the full build and audits. This two-line registration
correction is included in the final boundary commit.

### Final N47 checks

All Lake and Lean calls used the guarded seat wrapper, the prescribed Git
configuration environment, and cores 16–19. No concurrent build ran in this
worktree, and no package checkout changed.

- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1`:
  `Build completed successfully (10125 jobs).`
- `lake.sh build Solution S6Shortcuts S6 Challenge`:
  `Build completed successfully (9721 jobs).`
- Comprehensive audit: 9209 axiom lists; chain: one axiom list. Every list is a
  subset of `[propext, Classical.choice, Quot.sound]`.
- The sanctioned pre-existing `Challenge.lean` admission is unchanged.
- `python3 scripts/lib_stock_census.py --check`: `ratchet PASS: 38 <= baseline 1648`.
- Isolation: zero forbidden imports in Lib, Shared, or Center; zero changed
  files under Hopf or Shared.
- Added Lean lines contain none of `sorry`, `axiom`, `opaque`, `native_decide`,
  or `admit`. No unreferenced new private helper was found.
- `git diff --check bfe3ccb8 HEAD` and `git diff --check`: no output.

Logs are under `/home/goblin/seats/stage6-algebra-K7-N47/scratch/`:
`comprehensive.log`, `chain.log`, `census.log`, `hygiene.log`, and `closures.log`.
The initial root-import error is retained in `comprehensive-first.log`; the
successful comprehensive log is the corrected run.

The standard `scripts/closure_count.lean` first confirmed the main theorem at
103200 constants and zero from `Shared.Proof.LCP`. The remaining sequential
processes were stopped by exact PID, then the closure checks were combined in
scratch `closure_batch.lean`. It imports the two recorded environments together
and uses the same `getUsedConstantsAsSet` dependency walk, caching each constant's
direct dependencies across the four roots. A separate visited set is built for
each root; both prefix totals are counted from that same set. This avoids
repeated environment loading and repeated decoding of shared proof dependencies.
The complete batch output is retained in `scratch/closure-batch.log`.

The combined closure check exited 0. Its main-theorem count agrees with the
independent standard-script result. Counts (total / Shared.Proof.LCP / Hopf):

| Declaration | Total | Shared.Proof.LCP | Hopf | Change from `bfe3ccb8` |
|---|---:|---:|---:|---|
| `Center.Native.mathoverflow_1973_of_native` | 103200 | 0 | 0 | unchanged |
| `Center.Native.PeriodConvention.nativePeriodConventionDictionary` | 82474 | 0 | 0 | unchanged |
| `Center.Native.PeriodConvention.native_surface_supplier` | 70813 | 0 | 0 | unchanged |
| `Center.Native.PeriodConvention.marked_regular_meridians` | 72993 | 0 | 0 | new declaration |

The existing declarations were not edited, and all three baseline totals are
unchanged. The new marking is checked as its own root; its dependency closure includes the native endpoint suppliers and the new
positive-meridian and free-product arguments. There is no old analytic supplier
in any of the four closures.

### N47 disposition

All four amended boundaries and all fifteen public outputs are complete.
Returns to Stage 1–3: none. Returns to Stage 5: none. Supplier waits: none.
The historical N47 return earlier in this report is superseded by this packet.
For the ledger: no additional public helper or hypothesis requires a record.
For the owner: the frozen orientations, circuits, and generator names are
unchanged. The four boundary commits are ready for coordinator review and merge;
this seat has neither merged nor pushed.

Model and effort: codex (xhigh). Emotional state: +90.

## Review fixes 2026-10-29 (N47 packet)

Fix seat: Claude Opus 5.5. Review: `/home/goblin/s6-notes/review/stage6-algebra-K7-N47-FABLE-REVIEW.md`
(MERGEABLE WITH FIXES; F1 medium, F2–F5 low; decisions D1–D4). Base head `37fcdebc`.
No recorded public statement changed: the type of every public declaration of
`Lib.Geometry.Complex.Surface.Covering`, `Lib.Geometry.Complex.Surface.MeridianEndpoint` and
`Center.Native.Algebra.PeriodConvention` (324 constants), together with the value of every public
definition among them, has the same expression hash before and after the fixes.

### For the ledger

- **F1 dedup (K6 N45/N46, K7 N47R).** The 23 punctured-disc winding helpers that were private,
  verbatim-identical copies in `Lib/Geometry/Complex/Surface/Covering.lean` and
  `Lib/Geometry/Complex/Surface/MeridianEndpoint.lean` now exist once, as public declarations of
  the new FREE module `Lib/Geometry/Complex/Surface/PuncturedDiscWinding.lean` (namespace
  `RiemannSurface.PuncturedDisc`; imports `Mathlib.Analysis.Complex.CoveringMap`,
  `Mathlib.Topology.Homotopy.Lifting`, `Lib.Topology.Homotopy.PuncturedPlaneCyclic`,
  `Lib.AlgebraicTopology.FundamentalGroup.MapOfEq`; registered in `Lib.lean`, probed in
  `Lib/AxiomAudit.lean`). Both files import it; both private copies are gone (same statements, same
  proofs). Only statement adjustments: `pDisc` and `circle_in_pDisc` write the twice-punctured plane
  as the subtype `{z : ℂ // z ≠ 0 ∧ z ≠ 1}` it abbreviates (the module precedes `Covering.lean`,
  which defines the abbreviation), and `quotient_symm_trans'` is stated for an arbitrary
  topological space. The K6 N45/N46 records (`Covering.lean`) and the K7 N47R record
  (`MeridianEndpoint.lean`) gain a dependency on this module. New public names:
  `RiemannSurface.PuncturedDisc.quotient_symm_trans'`, `period_zsmul_inj`, `periodIndex`,
  `periodIndex_eq`, `windingHom`, `windingHom_mk`, `cPath`, `exp_log_real`, `pDisc`, `pDisc_ne`,
  `pDiscCoord`, `pDiscWind`, `pDiscHomeomorph`, `pDisc_cyclic`, `pDisc_eq_pow`, `deck_conj`,
  `deck_translate`, `quotient_cast_cast_self`, `deck_of_path`, `windingHom_conj`,
  `pDisc_pathConnected`, `pDisc_circle_wind`, `circle_in_pDisc` (all in `RiemannSurface.PuncturedDisc`).
- **F5 / D1 (N47b dependencies).** N47b consumes `Monoid.Coprod.conjugate_factors_generate_iff`
  directly (in the private `endpoint_common_conjugator`), together with `effective_rotation`,
  `endpoint_exact`, `pair_of_pants_marking`, the two N47R conjugation lemmas and the native
  derivative, stabilizer and coordinate facts. It does not consume `Γ.lift`, `Γ.lift_a₁`,
  `Γ.lift_a₂`, `Γ.hom_ext`, `MonoidHom.ext_multiplicative_zmod`, nor
  `Monoid.Coprod.surjective_factorwise_conjugate_is_inner`. Coordinator decision D1: the latter stays
  in Lib as library-grade, unconsumed mathematics (P029), not moved to `Unused/`.
- **D3 (textbook, no Lean change).** The textbook's P031 should cite P028 directly: conjugate the
  generating endpoint pair `(g a₁ g⁻¹, h a₂ h⁻¹)` by `g⁻¹`, apply P028 to `t = g⁻¹h` to get `t = ab`,
  and take `w = ga`; P029 becomes a remark. This is the route the Lean proof takes.

### For the owner

The review's §6 ranking, one line each, no decision requested:

1. Dedup of the punctured-disc winding toolkit — done here (F1).
2. Textbook P031 through P028 directly — already the Lean route; textbook note under D3.
3. Upstream N47F to Mathlib: the `Monoid.Coprod ≃* CoprodI` bridge is an explicit Mathlib TODO
   (`Mathlib/GroupTheory/Coprod/Basic.lean:114`), and Mathlib has no generation criterion for
   conjugated factors.
4. Path-transport route for N47b — rejected by the reviewer; it presupposes a compatible marking.
5. N47R without the winding machinery — no change; the current route is shorter with item 1.
6. P032 by torsion — already the simplest; no change.

### Items

- 1 F1 (medium): done, `1a696018` — new FREE module `PuncturedDiscWinding.lean`, both private copies removed.
- 2 F2–F4 (low): done, `5f4aa26a` — `regularLocus_pathConnected` reused at both sites, no-op `let := h` dropped, eight N47a docstrings.
- 3 F5, D1–D3 (ledger/receipt): done, `d6ba7ddf` — notes above; no Lean change.
- D2: decided by the coordinator (hoist in this merge) and carried out as item 1.
- D4 (K8 recertification scope): outside this fix seat; not touched.
- 4 this list and `PROGRESS.md`: done, this commit.

### Final check and closure lines

All Lake and Lean calls used the guarded seat wrapper with the Git environment triple, cores 16–19,
one at a time; no package checkout change was reported. Logs:
`/home/goblin/.claude/jobs/06995e68/tmp/fix-K7-N47/`.

- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1`:
  `Build completed successfully (10126 jobs).` (one new module). 9232 axiom lists (9209 + the 23 new
  probes), every one within `[propext, Classical.choice, Quot.sound]`; no `sorryAx`.
- `lake.sh build Solution S6Shortcuts S6 Challenge`: `Build completed successfully (9722 jobs).`;
  the chain's axiom list is standard; the sanctioned `Challenge.lean` admission is unchanged.
- `python3 scripts/lib_stock_census.py --check`: `ratchet PASS: 38 <= baseline 1648`.
- Isolation: no `Shared`/`Hopf`/`Center`/`W4W1` import in Lib, no `Hopf`/`Center` import in Shared,
  no `Hopf` import in Center; no changed file under `Hopf/` or `Shared/`; no added `sorry`, `axiom`,
  `opaque`, `native_decide` or `admit`.
- `git diff --check bfe3ccb8 HEAD`: clean.
- No new warnings: the warning lines of `Covering.lean` and `PeriodConvention.lean` match the
  pre-fix comprehensive log up to line numbers; `PuncturedDiscWinding.lean` and
  `MeridianEndpoint.lean` have none.

Closure (total / `Shared.Proof.LCP` / `Hopf`), same batch runner as the N47 packet:

| Declaration | Before (37fcdebc) | After |
|---|---:|---:|
| `Center.Native.mathoverflow_1973_of_native` | 103200 / 0 / 0 | 103200 / 0 / 0 |
| `Center.Native.PeriodConvention.nativePeriodConventionDictionary` | 82474 / 0 / 0 | 82474 / 0 / 0 |
| `Center.Native.PeriodConvention.native_surface_supplier` | 70813 / 0 / 0 | 70813 / 0 / 0 |
| `Center.Native.PeriodConvention.marked_regular_meridians` | 72993 / 0 / 0 | 72980 / 0 / 0 |

`marked_regular_meridians` reached both copies of the helpers it shares (the `Covering.lean` copies
through K6 N45/N46, the `MeridianEndpoint.lean` copies through N47R); now it reaches one; the 13
fewer constants are those duplicates. The other three closures reach only the `Covering.lean` copies, which are replaced
one for one by the public declarations, so their totals are unchanged.
