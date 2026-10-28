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
| B40 | (this commit) | `Center.Native.PeriodConvention.parameter_transport`, `Center.Native.PeriodConvention.cusp_limits` | `lake.sh build Center.Native.Algebra.PeriodConvention` green; ledger signatures identical | 2 outputs ⊆ [propext, Classical.choice, Quot.sound] |

## Returns and supplier waits

None so far.

## Unrecorded helpers

- `PeriodLinearAlgebra.mulVec_surjective_iff_transpose_injective` (private, B04): a complex matrix is
  surjective iff its transpose is injective (rank of the transpose).
- `PeriodLinearAlgebra.splitTwo` (private, B07): the coordinate splitting `ℂ² ≅ ℂ × ℂ` by two
  distinct indices.
- `ComplexGeometry.symm_equivariant` (private, B15): the inverse of an equivariant homeomorphism is
  equivariant along the inverse group isomorphism.

## Import changes

- B05: `Lib/LinearAlgebra/Complex/Realification.lean` additionally imports
  `Mathlib.RingTheory.Complex` and `Mathlib.RingTheory.Norm.Transitivity` (the proof uses
  `LinearMap.det_restrictScalars` and `Algebra.norm_complex_apply`).
- B10: `Lib/Topology/MappingTorus/PeripheralTransport.lean` additionally imports
  `Mathlib.Tactic.Abel` and `Mathlib.Tactic.Group` (tactics used in the proofs). The quotient
  identification `reverseRebase` is `Submodule.Quotient.equiv` of `x ↦ -ρ(h) ρ(g)⁻¹ x`, with its
  range equality proved inline (an exposed definition cannot use a private lemma);
  `reverseRebase_mk` holds by `rfl`. Private helper `rho_conj_apply`.
- B07: `Lib/Geometry/Complex/PeriodPlane/SymplecticGraph.lean` imports
  `Lib.Geometry.Complex.GraphNormalization`, as the ledger's N07 imports field records
  (`HolomorphicGraph.inertia`, `HolomorphicGraph.hermitian_inertia`); no cycle (GraphNormalization
  does not import SymplecticGraph); `lake build Center` green after the change.
