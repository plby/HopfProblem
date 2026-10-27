# K5 — actual supplier signatures at head 7c957af8

Every declaration named in the ledger §4.3 supplier blocks (K3, K4, C5 and the C1/C2/C3 context; 1,248
occurrences, 1248 distinct names as extracted from the quoted Lean blocks), looked up by
`getConstInfo` in one file importing `Lib` and `Center` (`lake.sh env lean`, exit 0). `OK` lines give the
actual type at head (pretty-printed, verbatim); `MISSING` names do not exist at head. Three K3 N14 names
(`identity_character_not_injective`, `neg_identity_coinvariants`, `neg_identity_coinvariants_mk`) are
listed missing only because the extraction lost their namespace; they exist as
`MappingTorus.LatticeModel.Data.*` (checked in B28).

Resolved: 905. Missing: 343.

## Missing at head (with the ledger supplier block quoting them)

```text
Center.Native.Algebra.NoetherComplement.geometric_charge    [External K4 N60]
Center.Native.Algebra.NoetherComplement.signed_unit_framing    [External K4 N60]
Center.Native.Complex.AdmissibleConstant    [Frozen C3-N26 — Global nondegeneracy]
Center.Native.Complex.C5CorrectedFilling    [Frozen C3-N48 — Relative filled comparison: conditional consequence]
Center.Native.Complex.C5RelativeFilledComparison    [Frozen C3-N48 — Relative filled comparison: conditional consequence]
Center.Native.Complex.C5RelativeFilledComparison.punctured    [Frozen C3-N48 — Relative filled comparison: conditional consequence]
Center.Native.Complex.CorrectedAnnulus    [Frozen C3-N45 — Specified annular comparison]
Center.Native.Complex.CuspFilling.nativeChartCharacter    [External C5 N03]
Center.Native.Complex.CuspFilling.nativeChartCharacter_apply    [External C5 N03]
Center.Native.Complex.CuspFilling.nativeConeIndex    [External C5 N03]
Center.Native.Complex.CuspFilling.nativeFanHomeomorph    [External C5 N03]
Center.Native.Complex.CuspFilling.nativeFanHomeomorph_chart    [External C5 N03]
Center.Native.Complex.CuspFilling.nativeFanHomeomorph_height    [External C5 N03]
Center.Native.Complex.CuspFilling.nativeFanHomeomorph_holomorphic    [External C5 N03]
Center.Native.Complex.CuspFilling.native_natural_complex    [External C5 N03]
Center.Native.Complex.CuspFilling.naturalCapAtlas    [External C5 N03]
Center.Native.Complex.CuspRegular    [Frozen C3-N18 — First affine torsor]
Center.Native.Complex.FirstAffineCondition    [Frozen C3-N18 — First affine torsor]
Center.Native.Complex.HomogeneousCondition    [Frozen C3-N18 — First affine torsor]
Center.Native.Complex.NativeAnnularParameters    [Frozen C3-N45 — Specified annular comparison]
Center.Native.Complex.NativeBoundaryAnnulus    [Frozen C3-N45 — Specified annular comparison]
Center.Native.Complex.NativeCapAnnulus    [Frozen C3-N45 — Specified annular comparison]
Center.Native.Complex.NativeCoinvariants    [Frozen C3-N46 — Native zero boundary class]
Center.Native.Complex.NativeCuspAnnulus    [Frozen C3-N45 — Specified annular comparison]
Center.Native.Complex.NativeCuspData    [Frozen C3-N30 — Marked cusp matrix]
Center.Native.Complex.NativeCuspInput    [Frozen C3-N35 — Simultaneous C5 input]
Center.Native.Complex.NativeFanIndex    [Frozen C3-N38 — Native fan]
Center.Native.Complex.NativeFilledNeighborhood    [Frozen C3-N48 — Relative filled comparison: conditional consequence]
Center.Native.Complex.NativeMarkedCuspReceipt    [Frozen C3-N47 — Complete marked annular cusp receipt]
Center.Native.Complex.NativeOpenFibre    [Frozen C3-N28 — Actual open center]
Center.Native.Complex.NormalizedSecondAffineCondition    [Frozen C3-N23 — Second extension]
Center.Native.Complex.SecondAffineCondition    [Frozen C3-N23 — Second extension]
Center.Native.Complex.admissibleConstant_iff    [Frozen C3-N26 — Global nondegeneracy]
Center.Native.Complex.admissibleConstant_nonempty_open    [Frozen C3-N26 — Global nondegeneracy]
Center.Native.Complex.coarseDiscriminant    [Frozen C3-N26 — Global nondegeneracy]
Center.Native.Complex.coarseDiscriminant_continuous    [Frozen C3-N26 — Global nondegeneracy]
Center.Native.Complex.coarseDiscriminant_cusp_divergence    [Frozen C3-N26 — Global nondegeneracy]
Center.Native.Complex.coarseDiscriminant_mk    [Frozen C3-N26 — Global nondegeneracy]
Center.Native.Complex.constructedCoarseCoordinate    [Frozen C3-N28 — Actual open center]
Center.Native.Complex.constructedCoarseCoordinate_biholomorphic    [Frozen C3-N28 — Actual open center]
Center.Native.Complex.constructedCoarseCoordinate_mk    [Frozen C3-N28 — Actual open center]
Center.Native.Complex.constructedDeck_holomorphic    [Frozen C3-N28 — Actual open center]
Center.Native.Complex.constructedOpenAtlas    [Frozen C3-N28 — Actual open center]
Center.Native.Complex.constructedOpen_projection    [Frozen C3-N28 — Actual open center]
Center.Native.Complex.constructedOpen_smooth    [Frozen C3-N28 — Actual open center]
Center.Native.Complex.constructedPeriodInput    [Frozen C3-N27 — Plane and stabilizers]
Center.Native.Complex.constructedPeriodInput_equivariant    [Frozen C3-N27 — Plane and stabilizers]
Center.Native.Complex.constructedPeriodInput_indefinite    [Frozen C3-N27 — Plane and stabilizers]
Center.Native.Complex.constructedPeriodInput_kernel    [Frozen C3-N27 — Plane and stabilizers]
Center.Native.Complex.constructedPeriodInput_stabilizer    [Frozen C3-N27 — Plane and stabilizers]
Center.Native.Complex.constructedQuotientFrame    [Frozen C3-N27 — Plane and stabilizers]
Center.Native.Complex.correctedAnnulusAtlas    [Frozen C3-N45 — Specified annular comparison]
Center.Native.Complex.correctedAnnulusTopology    [Frozen C3-N45 — Specified annular comparison]
Center.Native.Complex.correctedCuspHeight    [Frozen C3-N45 — Specified annular comparison]
Center.Native.Complex.correctedCuspHeight_mk    [Frozen C3-N45 — Specified annular comparison]
Center.Native.Complex.correctedNativeRadius    [Frozen C3-N45 — Specified annular comparison]
Center.Native.Complex.correctedRealPeriodPoint    [Frozen C3-N45 — Specified annular comparison]
Center.Native.Complex.cuspCorrection    [Frozen C3-N44 — Actual complex cusp lift]
Center.Native.Complex.discriminant_transform_invariant    [Frozen C3-N26 — Global nondegeneracy]
Center.Native.Complex.finite_quotient_characters    [Frozen C3-N27 — Plane and stabilizers]
Center.Native.Complex.firstAffineFunction    [Frozen C3-N22 — First extension]
Center.Native.Complex.firstAffineFunction_fixed_values    [Frozen C3-N27 — Plane and stabilizers]
Center.Native.Complex.firstAffineFunction_root_sign_independent    [Frozen C3-N22 — First extension]
Center.Native.Complex.firstAffineFunction_spec    [Frozen C3-N22 — First extension]
Center.Native.Complex.firstAffine_exists_unique    [Frozen C3-N22 — First extension]
Center.Native.Complex.graph_freedom_exact    [Frozen C3-N29 — Exact freedom]
Center.Native.Complex.nativeAffineGauge    [Frozen C3-N33 — Native gauge]
Center.Native.Complex.nativeAffineGauge_holomorphic    [Frozen C3-N33 — Native gauge]
Center.Native.Complex.nativeAffineGauge_peripheral    [Frozen C3-N33 — Native gauge]
Center.Native.Complex.nativeAffineGauge_shift_formula    [Frozen C3-N44 — Actual complex cusp lift]
Center.Native.Complex.nativeAffineGauge_vector_formula    [Frozen C3-N44 — Actual complex cusp lift]
Center.Native.Complex.nativeAffinePolynomial    [Frozen C3-N33 — Native gauge]
Center.Native.Complex.nativeAnnularCollar    [Frozen C3-N45 — Specified annular comparison]
Center.Native.Complex.nativeAnnularComparison    [Frozen C3-N45 — Specified annular comparison]
Center.Native.Complex.nativeAnnularComparison_real_period    [Frozen C3-N45 — Specified annular comparison]
Center.Native.Complex.nativeAnnularComparison_smooth    [Frozen C3-N45 — Specified annular comparison]
Center.Native.Complex.nativeAnnularEmbedding    [Frozen C3-N45 — Specified annular comparison]
Center.Native.Complex.nativeAnnularParameters_exists    [Frozen C3-N45 — Specified annular comparison]
Center.Native.Complex.nativeAnnular_coordinates    [Frozen C3-N45 — Specified annular comparison]
Center.Native.Complex.nativeAuxiliaryG    [Frozen C3-N21 — Native coefficient line]
Center.Native.Complex.nativeAuxiliaryG_automorphy    [Frozen C3-N21 — Native coefficient line]
Center.Native.Complex.nativeAuxiliaryG_holomorphic    [Frozen C3-N21 — Native coefficient line]
Center.Native.Complex.nativeAuxiliaryG_orders    [Frozen C3-N21 — Native coefficient line]
Center.Native.Complex.nativeAuxiliaryRoot    [Frozen C3-N21 — Native coefficient line]
Center.Native.Complex.nativeAuxiliaryRoot_cusp    [Frozen C3-N21 — Native coefficient line]
Center.Native.Complex.nativeAuxiliaryRoot_exists    [Frozen C3-N21 — Native coefficient line]
Center.Native.Complex.nativeAuxiliaryRoot_spec    [Frozen C3-N21 — Native coefficient line]
Center.Native.Complex.nativeBoundaryComparison    [Frozen C3-N45 — Specified annular comparison]
Center.Native.Complex.nativeBoundaryComparison_identity    [Frozen C3-N45 — Specified annular comparison]
Center.Native.Complex.nativeBoundaryComparison_isotopy    [Frozen C3-N46 — Native zero boundary class]
Center.Native.Complex.nativeBoundaryDelta    [Frozen C3-N45 — Specified annular comparison]
Center.Native.Complex.nativeBoundaryDelta_continuous    [Frozen C3-N46 — Native zero boundary class]
Center.Native.Complex.nativeBoundaryDelta_defect    [Frozen C3-N46 — Native zero boundary class]
Center.Native.Complex.nativeBoundaryDelta_explicit    [Frozen C3-N46 — Native zero boundary class]
Center.Native.Complex.nativeBoundaryMk    [Frozen C3-N45 — Specified annular comparison]
Center.Native.Complex.nativeBoundaryT    [Frozen C3-N46 — Native zero boundary class]
Center.Native.Complex.nativeBoundaryTranslation    [Frozen C3-N46 — Native zero boundary class]
Center.Native.Complex.nativeBoundaryTranslationLift    [Frozen C3-N46 — Native zero boundary class]
Center.Native.Complex.nativeBoundaryTranslation_zero    [Frozen C3-N46 — Native zero boundary class]
Center.Native.Complex.nativeBoundaryV    [Frozen C3-N46 — Native zero boundary class]
Center.Native.Complex.nativeBoundaryV_formula    [Frozen C3-N46 — Native zero boundary class]
Center.Native.Complex.nativeCapAnnulusCharts    [Frozen C3-N45 — Specified annular comparison]
Center.Native.Complex.nativeCapAnnulusTopology    [Frozen C3-N45 — Specified annular comparison]
Center.Native.Complex.nativeCapPeriodPoint    [Frozen C3-N45 — Specified annular comparison]
Center.Native.Complex.nativeCoefficientFrame    [Frozen C3-N18 — First affine torsor]
Center.Native.Complex.nativeCoefficientLine    [Frozen C3-N18 — First affine torsor]
Center.Native.Complex.nativeCoefficientLine_iso    [Frozen C3-N21 — Native coefficient line]
Center.Native.Complex.nativeCoefficientLine_iso_multiply    [Frozen C3-N21 — Native coefficient line]
Center.Native.Complex.nativeCoefficient_cusp_frame    [Frozen C3-N18 — First affine torsor]
Center.Native.Complex.nativeCoefficient_finite_frames    [Frozen C3-N18 — First affine torsor]
Center.Native.Complex.nativeCoefficient_frame_overlap    [Frozen C3-N18 — First affine torsor]
Center.Native.Complex.nativeCoinvariantEquiv    [Frozen C3-N46 — Native zero boundary class]
Center.Native.Complex.nativeCoinvariantEquiv_mk    [Frozen C3-N46 — Native zero boundary class]
Center.Native.Complex.nativeCoinvariantRelations    [Frozen C3-N46 — Native zero boundary class]
Center.Native.Complex.nativeCoinvariantRelations_exact    [Frozen C3-N46 — Native zero boundary class]
Center.Native.Complex.nativeCollarAnnulusHomeomorph    [Frozen C3-N45 — Specified annular comparison]
Center.Native.Complex.nativeCollarAnnulusHomeomorph_apply    [Frozen C3-N45 — Specified annular comparison]
Center.Native.Complex.nativeCollar_formula    [Frozen C3-N45 — Specified annular comparison]
Center.Native.Complex.nativeCollar_original_logarithms    [Frozen C3-N45 — Specified annular comparison]
Center.Native.Complex.nativeCuspAnnulusAtlas    [Frozen C3-N45 — Specified annular comparison]
Center.Native.Complex.nativeCuspAnnulusHomeomorph    [Frozen C3-N45 — Specified annular comparison]
Center.Native.Complex.nativeCuspAnnulusHomeomorph_apply    [Frozen C3-N45 — Specified annular comparison]
Center.Native.Complex.nativeCuspAnnulusTopology    [Frozen C3-N45 — Specified annular comparison]
Center.Native.Complex.nativeCuspCorrection    [Frozen C3-N30 — Marked cusp matrix]
Center.Native.Complex.nativeCuspData    [Frozen C3-N30 — Marked cusp matrix]
Center.Native.Complex.nativeCuspFirstBlock    [Frozen C3-N44 — Actual complex cusp lift]
Center.Native.Complex.nativeCuspInput    [Frozen C3-N35 — Simultaneous C5 input]
Center.Native.Complex.nativeCuspInput_exists    [Frozen C3-N35 — Simultaneous C5 input]
Center.Native.Complex.nativeCuspLastBlock    [Frozen C3-N44 — Actual complex cusp lift]
Center.Native.Complex.nativeCuspNilpotentBlock    [Frozen C3-N44 — Actual complex cusp lift]
Center.Native.Complex.nativeCuspPeriodData    [Frozen C3-N35 — Simultaneous C5 input]
Center.Native.Complex.nativeCuspPolynomial    [Frozen C3-N44 — Actual complex cusp lift]
Center.Native.Complex.nativeCuspPolynomial_eq    [Frozen C3-N44 — Actual complex cusp lift]
Center.Native.Complex.nativeCuspPolynomial_shift    [Frozen C3-N44 — Actual complex cusp lift]
Center.Native.Complex.nativeCuspShift_coordinates    [Frozen C3-N44 — Actual complex cusp lift]
Center.Native.Complex.nativeCuspShift_nilpotent    [Frozen C3-N44 — Actual complex cusp lift]
Center.Native.Complex.nativeCusp_four_clauses    [Frozen C3-N35 — Simultaneous C5 input]
Center.Native.Complex.nativeCusp_no_constant_real_conjugacy    [Frozen C3-N33 — Native gauge]
Center.Native.Complex.nativeCusp_product_shifts    [Frozen C3-N44 — Actual complex cusp lift]
Center.Native.Complex.nativeDerivativeRatio    [Frozen C3-N21 — Native coefficient line]
Center.Native.Complex.nativeDiscriminant    [Frozen C3-N26 — Global nondegeneracy]
Center.Native.Complex.nativeDiscriminantMinimum    [Frozen C3-N26 — Global nondegeneracy]
Center.Native.Complex.nativeDiscriminant_invariant    [Frozen C3-N26 — Global nondegeneracy]
Center.Native.Complex.nativeDiscriminant_minimum_exists    [Frozen C3-N26 — Global nondegeneracy]
Center.Native.Complex.nativeDiscriminant_uniform_divergence    [Frozen C3-N26 — Global nondegeneracy]
Center.Native.Complex.nativeDownRays    [Frozen C3-N38 — Native fan]
Center.Native.Complex.nativeEllipticCoordinate    [Frozen C3-N18 — First affine torsor]
Center.Native.Complex.nativeEquivariantPeriodPlane    [Frozen C3-N40 — Existence and open theorem]
Center.Native.Complex.nativeEquivariantPeriodPlane_family    [Frozen C3-N40 — Existence and open theorem]
Center.Native.Complex.nativeExplicitDelta    [Frozen C3-N46 — Native zero boundary class]
Center.Native.Complex.nativeFaceCone    [Frozen C3-N38 — Native fan]
Center.Native.Complex.nativeFanHeightOne    [Frozen C3-N38 — Native fan]
Center.Native.Complex.nativeFanIndexCountable    [Frozen C3-N38 — Native fan]
Center.Native.Complex.nativeFanShears    [Frozen C3-N38 — Native fan]
Center.Native.Complex.nativeFan_existing_latticeShift    [Frozen C3-N38 — Native fan]
Center.Native.Complex.nativeFan_existing_rays    [Frozen C3-N38 — Native fan]
Center.Native.Complex.nativeFan_ordered_determinants    [Frozen C3-N38 — Native fan]
Center.Native.Complex.nativeFan_translation_full    [Frozen C3-N38 — Native fan]
Center.Native.Complex.nativeFan_translation_label    [Frozen C3-N38 — Native fan]
Center.Native.Complex.nativeFilledNeighborhoodTopology    [Frozen C3-N48 — Relative filled comparison: conditional consequence]
Center.Native.Complex.nativeFilledToricAction    [Frozen C3-N48 — Relative filled comparison: conditional consequence]
Center.Native.Complex.nativeFirstLocalSolution    [Frozen C3-N18 — First affine torsor]
Center.Native.Complex.nativeFirstSectionEquiv    [Frozen C3-N18 — First affine torsor]
Center.Native.Complex.nativeFirstSectionEquiv_apply    [Frozen C3-N18 — First affine torsor]
Center.Native.Complex.nativeFirstTorsor    [Frozen C3-N18 — First affine torsor]
Center.Native.Complex.nativeHolomorphicCuspIdentification    [Frozen C3-N45 — Specified annular comparison]
Center.Native.Complex.nativeHolomorphicCuspIdentification_biholomorphic    [Frozen C3-N45 — Specified annular comparison]
Center.Native.Complex.nativeHolomorphicCuspIdentification_formula    [Frozen C3-N45 — Specified annular comparison]
Center.Native.Complex.nativeHomogeneousSectionEquiv    [Frozen C3-N18 — First affine torsor]
Center.Native.Complex.nativeHomogeneousSectionEquiv_apply    [Frozen C3-N18 — First affine torsor]
Center.Native.Complex.nativeLogPeriodMap    [Frozen C3-N33 — Native gauge]
Center.Native.Complex.nativeLogPeriodMap_apply    [Frozen C3-N33 — Native gauge]
Center.Native.Complex.nativeLogPeriodMatrix    [Frozen C3-N30 — Marked cusp matrix]
Center.Native.Complex.nativeLogPeriod_exponential    [Frozen C3-N30 — Marked cusp matrix]
Center.Native.Complex.nativeLogPeriod_original_columns    [Frozen C3-N30 — Marked cusp matrix]
Center.Native.Complex.nativeLogPeriod_shift    [Frozen C3-N30 — Marked cusp matrix]
Center.Native.Complex.nativeMappingTorusHomeomorph    [Frozen C3-N46 — Native zero boundary class]
Center.Native.Complex.nativeMappingTorusHomeomorph_mk    [Frozen C3-N46 — Native zero boundary class]
Center.Native.Complex.nativeMarkedCuspReceipt    [Frozen C3-N47 — Complete marked annular cusp receipt]
Center.Native.Complex.nativeMarkedCuspReceipt_exists    [Frozen C3-N47 — Complete marked annular cusp receipt]
Center.Native.Complex.nativeMarkedPeriodPlane    [Frozen C3-N40 — Existence and open theorem]
Center.Native.Complex.nativeMarkedPeriodPlane_marking    [Frozen C3-N40 — Existence and open theorem]
Center.Native.Complex.nativeMatrixInput    [Frozen C3-N27 — Plane and stabilizers]
Center.Native.Complex.nativeNilpotentOperator    [Frozen C3-N33 — Native gauge]
Center.Native.Complex.nativeNilpotentOperator_apply    [Frozen C3-N33 — Native gauge]
Center.Native.Complex.nativeNilpotent_indefinite    [Frozen C3-N41 — Cusp and attachment scope]
Center.Native.Complex.nativeOpenFibreHomeomorph    [Frozen C3-N28 — Actual open center]
Center.Native.Complex.nativeOpenFibreHomeomorph_mk    [Frozen C3-N28 — Actual open center]
Center.Native.Complex.nativeOpenFibreTopology    [Frozen C3-N28 — Actual open center]
Center.Native.Complex.nativeOpenFibre_complex    [Frozen C3-N28 — Actual open center]
Center.Native.Complex.nativePeripheralLattice    [Frozen C3-N46 — Native zero boundary class]
Center.Native.Complex.nativePeripheralLift_literal    [Frozen C3-N44 — Actual complex cusp lift]
Center.Native.Complex.nativePeripheralLinear    [Frozen C3-N46 — Native zero boundary class]
Center.Native.Complex.nativePeripheralLinear_apply    [Frozen C3-N46 — Native zero boundary class]
Center.Native.Complex.nativeQ    [Frozen C3-N45 — Specified annular comparison]
Center.Native.Complex.nativeRadialBaseChange    [Frozen C3-N41 — Cusp and attachment scope]
Center.Native.Complex.nativeRadialBaseChange_not_holomorphic    [Frozen C3-N41 — Cusp and attachment scope]
Center.Native.Complex.nativeRealCoinvariantEquiv    [Frozen C3-N46 — Native zero boundary class]
Center.Native.Complex.nativeRealCoinvariantEquiv_mk    [Frozen C3-N46 — Native zero boundary class]
Center.Native.Complex.nativeRealPeriodPoint    [Frozen C3-N45 — Specified annular comparison]
Center.Native.Complex.nativeRegularPeriodMap    [Frozen C3-N35 — Simultaneous C5 input]
Center.Native.Complex.nativeRestrictedUnits    [Frozen C3-N48 — Relative filled comparison: conditional consequence]
Center.Native.Complex.nativeRootSection    [Frozen C3-N21 — Native coefficient line]
Center.Native.Complex.nativeRootSection_divisor    [Frozen C3-N21 — Native coefficient line]
Center.Native.Complex.nativeRootSection_upstairs    [Frozen C3-N21 — Native coefficient line]
Center.Native.Complex.nativeS    [Frozen C3-N45 — Specified annular comparison]
Center.Native.Complex.nativeSecondLine    [Frozen C3-N23 — Second extension]
Center.Native.Complex.nativeSecondLine_iso    [Frozen C3-N23 — Second extension]
Center.Native.Complex.nativeSecondSectionEquiv    [Frozen C3-N23 — Second extension]
Center.Native.Complex.nativeSecondTorsor    [Frozen C3-N23 — Second extension]
Center.Native.Complex.nativeShearTranslation    [Frozen C3-N46 — Native zero boundary class]
Center.Native.Complex.nativeShearTranslation_class    [Frozen C3-N46 — Native zero boundary class]
Center.Native.Complex.nativeSigma    [Frozen C3-N45 — Specified annular comparison]
Center.Native.Complex.nativeSmoothFan    [Frozen C3-N38 — Native fan]
Center.Native.Complex.nativeSmoothFan_cones    [Frozen C3-N38 — Native fan]
Center.Native.Complex.nativeSymmetricPeriod_cusp    [Frozen C3-N41 — Cusp and attachment scope]
Center.Native.Complex.nativeToricCorrection    [Frozen C3-N35 — Simultaneous C5 input]
Center.Native.Complex.nativeUncorrectedPeriod    [Frozen C3-N45 — Specified annular comparison]
Center.Native.Complex.nativeUnits    [Frozen C3-N38 — Native fan]
Center.Native.Complex.nativeUpRays    [Frozen C3-N38 — Native fan]
Center.Native.Complex.nativeVarpi    [Frozen C3-N45 — Specified annular comparison]
Center.Native.Complex.native_affine_quotient_shift    [Frozen C3-N44 — Actual complex cusp lift]
Center.Native.Complex.native_logarithmic_frame    [Frozen C3-N44 — Actual complex cusp lift]
Center.Native.Complex.native_period_plane_exists    [Frozen C3-N40 — Existence and open theorem]
Center.Native.Complex.native_quantitative_radius    [Frozen C3-N35 — Simultaneous C5 input]
Center.Native.Complex.native_units_filled_chart_holomorphic    [Frozen C3-N38 — Native fan]
Center.Native.Complex.normalized_graph_canonicity    [Frozen C3-N29 — Exact freedom]
Center.Native.Complex.relativeFilledComparison_zero_framing    [Frozen C3-N48 — Relative filled comparison: conditional consequence]
Center.Native.Complex.secondAffineFunction    [Frozen C3-N23 — Second extension]
Center.Native.Complex.secondAffineFunction_spec    [Frozen C3-N23 — Second extension]
Center.Native.Complex.secondAffine_constant_freedom    [Frozen C3-N23 — Second extension]
Center.Native.Complex.secondAffine_exists_normalized_unique    [Frozen C3-N23 — Second extension]
Center.Native.Complex.shiftedSecond    [Frozen C3-N26 — Global nondegeneracy]
ComplexGeometry.AffineLineTorsor    [Frozen C3-N11 — Cusp-controlled Cousin]
ComplexGeometry.CurveMeromorphicOn    [Frozen C3-N20 — Meromorphic section and divisor sheaf]
ComplexGeometry.CuspFilling.Correction    [External C5 N04]
ComplexGeometry.CuspFilling.CrossingAt    [External C5 N20]
ComplexGeometry.CuspFilling.Filled    [External C5 N07]
ComplexGeometry.CuspFilling.FillingData    [External C5 N07]
ComplexGeometry.CuspFilling.JointFilled    [External C5 N07]
ComplexGeometry.CuspFilling.JointOpen    [External C5 N07]
ComplexGeometry.CuspFilling.NormalCrossings    [External C5 N07]
ComplexGeometry.CuspFilling.PeriodicFan    [External C5 N04]
ComplexGeometry.CuspFilling.atlas_real_smooth    [External C5 N01]
ComplexGeometry.CuspFilling.correctedAction    [External C5 N04]
ComplexGeometry.CuspFilling.correctedAction_dense_formula    [External C5 N04]
ComplexGeometry.CuspFilling.correctedAction_holomorphic    [External C5 N04]
ComplexGeometry.CuspFilling.correctionUnits    [External C5 N04]
ComplexGeometry.CuspFilling.denseTorusPoint    [External C5 N04]
ComplexGeometry.CuspFilling.denseTorusPoint_characters    [External C5 N04]
ComplexGeometry.CuspFilling.fanSlice    [External C5 N04]
ComplexGeometry.CuspFilling.filledHeight    [External C5 N07]
ComplexGeometry.CuspFilling.filledHeight_mk    [External C5 N07]
ComplexGeometry.CuspFilling.filledMk    [External C5 N07]
ComplexGeometry.CuspFilling.filledTopology    [External C5 N07]
ComplexGeometry.CuspFilling.filling_exists    [External C5 N07]
ComplexGeometry.CuspFilling.jointAction    [External C5 N07]
ComplexGeometry.CuspFilling.jointFilledTopology    [External C5 N07]
ComplexGeometry.CuspFilling.jointHeightParameter    [External C5 N07]
ComplexGeometry.CuspFilling.jointHeightParameter_mk    [External C5 N07]
ComplexGeometry.CuspFilling.jointOpenTopology    [External C5 N07]
ComplexGeometry.CuspFilling.margin    [External C5 N05]
ComplexGeometry.CuspFilling.periodLattice    [External C5 N06]
ComplexGeometry.CuspFilling.periodLattice_full    [External C5 N06]
ComplexGeometry.CuspFilling.periodMatrix    [External C5 N05]
ComplexGeometry.CuspFilling.perturbation    [External C5 N05]
ComplexGeometry.CuspFilling.quotient_character    [External C5 N01]
ComplexGeometry.CuspFilling.realPeriodEquiv    [External C5 N06]
ComplexGeometry.CuspFilling.realPeriodEquiv_formula    [External C5 N06]
ComplexGeometry.CuspFilling.realPeriodPoint    [External C5 N20]
ComplexGeometry.CuspFilling.regularCharacter    [External C5 N01]
ComplexGeometry.CuspFilling.regularCharacter_chart    [External C5 N01]
ComplexGeometry.CuspFilling.regularCharacter_holomorphic    [External C5 N01]
ComplexGeometry.CuspFilling.relative_filled_deformation    [External C5 N20]
ComplexGeometry.CuspFilling.scaledCorrection    [External C5 N07]
ComplexGeometry.CuspFilling.scaledFilledTopology    [External C5 N07]
ComplexGeometry.CuspFilling.uniform_radius    [External C5 N05]
ComplexGeometry.DifferentialRatio    [Frozen C3-N19 — Derivative-ratio rule]
ComplexGeometry.DivisorSection    [Frozen C3-N20 — Meromorphic section and divisor sheaf]
ComplexGeometry.LineIso    [Frozen C3-N11 — Cusp-controlled Cousin]
ComplexGeometry.LineSection    [Frozen C3-N11 — Cusp-controlled Cousin]
ComplexGeometry.LineSectionOn    [Frozen C3-N20 — Meromorphic section and divisor sheaf]
ComplexGeometry.LineTransition    [Frozen C3-N11 — Cusp-controlled Cousin]
ComplexGeometry.MeromorphicLineSection    [Frozen C3-N20 — Meromorphic section and divisor sheaf]
ComplexGeometry.PolynomialDegreeLE    [Frozen C3-N11 — Cusp-controlled Cousin]
ComplexGeometry.ReflectedTriangle.compactTriangleOfHalfStrip    [Frozen C3-N50 — Compactification from a half-strip]
ComplexGeometry.TorsorSection    [Frozen C3-N11 — Cusp-controlled Cousin]
ComplexGeometry.differentialRatio    [Frozen C3-N19 — Derivative-ratio rule]
ComplexGeometry.differentialRatio_exists_unique    [Frozen C3-N19 — Derivative-ratio rule]
ComplexGeometry.differentialRatio_mobius    [Frozen C3-N19 — Derivative-ratio rule]
ComplexGeometry.differentialRatio_order    [Frozen C3-N19 — Derivative-ratio rule]
ComplexGeometry.differentialRatio_spec    [Frozen C3-N19 — Derivative-ratio rule]
ComplexGeometry.divisorDivision_germ    [Frozen C3-N20 — Meromorphic section and divisor sheaf]
ComplexGeometry.divisorMultiplication    [Frozen C3-N20 — Meromorphic section and divisor sheaf]
ComplexGeometry.divisorMultiplication_germ    [Frozen C3-N20 — Meromorphic section and divisor sheaf]
ComplexGeometry.divisorMultiplication_natural    [Frozen C3-N20 — Meromorphic section and divisor sheaf]
ComplexGeometry.divisorSectionRestrict    [Frozen C3-N20 — Meromorphic section and divisor sheaf]
ComplexGeometry.divisorSectionRestrict_value    [Frozen C3-N20 — Meromorphic section and divisor sheaf]
ComplexGeometry.lineSectionDivisor    [Frozen C3-N20 — Meromorphic section and divisor sheaf]
ComplexGeometry.lineSectionDivisor_frame    [Frozen C3-N20 — Meromorphic section and divisor sheaf]
ComplexGeometry.lineSectionDivisor_locallyFinite    [Frozen C3-N20 — Meromorphic section and divisor sheaf]
ComplexGeometry.lineSectionRestrict    [Frozen C3-N20 — Meromorphic section and divisor sheaf]
ComplexGeometry.lineSectionRestrict_coefficient    [Frozen C3-N20 — Meromorphic section and divisor sheaf]
ComplexGeometry.logarithmic_differential_ratio    [Frozen C3-N19 — Derivative-ratio rule]
ComplexGeometry.negativeOne_cousin_unique    [Frozen C3-N11 — Cusp-controlled Cousin]
ComplexGeometry.normalized_cousin_unique    [Frozen C3-N11 — Cusp-controlled Cousin]
ComplexGeometry.planar_negativeOne_cousin    [Frozen C3-N11 — Cusp-controlled Cousin]
ComplexGeometry.planar_normalized_cousin    [Frozen C3-N11 — Cusp-controlled Cousin]
ComplexGeometry.real_valued_holomorphic_constant    [Frozen C3-N41 — Cusp and attachment scope]
ComplexGeometry.riemannSphereSecondCountable    [Frozen C3-N20 — Meromorphic section and divisor sheaf]
ComplexGeometry.sphereAtlas    [Frozen C3-N11 — Cusp-controlled Cousin]
ComplexGeometry.sphereFiniteCoordinate    [Frozen C3-N11 — Cusp-controlled Cousin]
ComplexGeometry.sphereLine    [Frozen C3-N11 — Cusp-controlled Cousin]
ComplexGeometry.sphereLine_infinity_transition    [Frozen C3-N11 — Cusp-controlled Cousin]
ComplexGeometry.sphereMap_meromorphic_coordinate    [Frozen C3-N19 — Derivative-ratio rule]
ComplexGeometry.spherePolynomialSection    [Frozen C3-N11 — Cusp-controlled Cousin]
ComplexGeometry.spherePolynomialSection_finite    [Frozen C3-N11 — Cusp-controlled Cousin]
ComplexGeometry.sphere_torsor_exists    [Frozen C3-N11 — Cusp-controlled Cousin]
ComplexGeometry.sphere_torsor_negativeOne_unique    [Frozen C3-N11 — Cusp-controlled Cousin]
ComplexGeometry.sphere_torsor_polynomial_freedom    [Frozen C3-N11 — Cusp-controlled Cousin]
ComplexGeometry.sphere_torsor_translate    [Frozen C3-N11 — Cusp-controlled Cousin]
ComplexGeometry.sphere_torsor_zero_constant    [Frozen C3-N11 — Cusp-controlled Cousin]
ComplexGeometry.squareRoot_character_from_order    [Frozen C3-N19 — Derivative-ratio rule]
GermSpace    [Frozen C3-N51 — Etale space of local germs]
GermSpace.Total    [Frozen C3-N51 — Etale space of local germs]
GermSpace.basic    [Frozen C3-N51 — Etale space of local germs]
GermSpace.basic_isOpen    [Frozen C3-N51 — Etale space of local germs]
GermSpace.evaluation    [Frozen C3-N51 — Etale space of local germs]
GermSpace.evaluation_germ    [Frozen C3-N51 — Etale space of local germs]
GermSpace.evenlyCovered_of_branches    [Frozen C3-N51 — Etale space of local germs]
GermSpace.projection    [Frozen C3-N51 — Etale space of local germs]
GermSpace.projection_continuous    [Frozen C3-N51 — Etale space of local germs]
GermSpace.projection_injOn_basic    [Frozen C3-N51 — Etale space of local germs]
GermSpace.projection_isLocalHomeomorph    [Frozen C3-N51 — Etale space of local germs]
GermSpace.projection_isOpenMap    [Frozen C3-N51 — Etale space of local germs]
GermSpace.sectionOf    [Frozen C3-N51 — Etale space of local germs]
GermSpace.sectionOf_continuous    [Frozen C3-N51 — Etale space of local germs]
GermSpace.topology    [Frozen C3-N51 — Etale space of local germs]
ZMod.signed_bezout_normalizer    [External K4 N18]
ZMod.signed_crt    [External K4 N18]
identity_character_not_injective    [External K3 N14]
neg_identity_coinvariants    [External K3 N14]
neg_identity_coinvariants_mk    [External K3 N14]
```

## Resolved (actual types)

```text
Center.Native.Algebra.MappingTorusTranslations.coinvariantCoordinates : Center.Native.Algebra.MappingTorusTranslations.nativeData.Coinvariants ≃+
  ℤ × ℤ
Center.Native.Algebra.MappingTorusTranslations.coinvariantCoordinates_mk : ∀ (z : Fin 4 → ℤ),
  Center.Native.Algebra.MappingTorusTranslations.coinvariantCoordinates
      (Center.Native.Algebra.MappingTorusTranslations.nativeData.image.mkQ
        (Center.Native.Algebra.MappingTorusTranslations.latticeCoordinates z)) =
    (z 0, z 1)
Center.Native.Algebra.MappingTorusTranslations.fibreCoordinates : Center.Native.Algebra.MappingTorusTranslations.nativeData.Fibre ≃ₜ+
  Center.Native.Torus 4
Center.Native.Algebra.MappingTorusTranslations.fibreCoordinates_mk : ∀ (x : Fin 4 → ℝ),
  Center.Native.Algebra.MappingTorusTranslations.fibreCoordinates
      (Center.Native.Algebra.MappingTorusTranslations.integerLattice.mkQ x) =
    Center.Native.toTorus x
Center.Native.Algebra.MappingTorusTranslations.forward_attachment : ∀ (D : Center.Native.CuspCapData) (l : ℤ)
  (q : Center.Native.MappingTorus × ↑Center.Native.Collar),
  D.capInclusion l (D.collar q) = D.inclusion l (D.cuspEnd (Center.Native.cuspShear l q.1, q.2)) ∧
    Center.Native.Algebra.MappingTorusTranslations.coinvariantCoordinates
        (Center.Native.Algebra.MappingTorusTranslations.nativeData.defect
          (Center.Native.Algebra.MappingTorusTranslations.shearSection l)) =
      (l, 0)
Center.Native.Algebra.MappingTorusTranslations.image_coordinates : ∀
  (x : ↥Center.Native.Algebra.MappingTorusTranslations.integerLattice),
  x ∈ Center.Native.Algebra.MappingTorusTranslations.nativeData.image ↔ ↑x 0 = 0 ∧ ↑x 1 = 0
Center.Native.Algebra.MappingTorusTranslations.integerLattice : Submodule ℤ (Fin 4 → ℝ)
Center.Native.Algebra.MappingTorusTranslations.integralMonodromy : ↥Center.Native.Algebra.MappingTorusTranslations.integerLattice ≃ₗ[ℤ]
  ↥Center.Native.Algebra.MappingTorusTranslations.integerLattice
Center.Native.Algebra.MappingTorusTranslations.integralMonodromy_apply : ∀
  (x : ↥Center.Native.Algebra.MappingTorusTranslations.integerLattice),
  ↑(Center.Native.Algebra.MappingTorusTranslations.integralMonodromy x) =
    Center.Native.Algebra.MappingTorusTranslations.realMonodromy ↑x
Center.Native.Algebra.MappingTorusTranslations.latticeCoordinates : (Fin 4 → ℤ) ≃ₗ[ℤ]
  ↥Center.Native.Algebra.MappingTorusTranslations.integerLattice
Center.Native.Algebra.MappingTorusTranslations.latticeCoordinates_apply : ∀ (z : Fin 4 → ℤ) (i : Fin 4),
  ↑(Center.Native.Algebra.MappingTorusTranslations.latticeCoordinates z) i = ↑(z i)
Center.Native.Algebra.MappingTorusTranslations.mem_integerLattice : ∀ (x : Fin 4 → ℝ),
  x ∈ Center.Native.Algebra.MappingTorusTranslations.integerLattice ↔ ∃ z, ∀ (i : Fin 4), x i = ↑(z i)
Center.Native.Algebra.MappingTorusTranslations.nativeChartedSpace : ChartedSpace ((Fin 4 → ℝ) × ℝ)
  Center.Native.MappingTorus
Center.Native.Algebra.MappingTorusTranslations.nativeData : MappingTorus.LatticeModel.Data (Fin 4 → ℝ)
Center.Native.Algebra.MappingTorusTranslations.nativeDiscrete : DiscreteTopology
  ↥Center.Native.Algebra.MappingTorusTranslations.integerLattice
Center.Native.Algebra.MappingTorusTranslations.nativeFull : IsZLattice ℝ
  Center.Native.Algebra.MappingTorusTranslations.integerLattice
Center.Native.Algebra.MappingTorusTranslations.nativeHomeomorph : Center.Native.Algebra.MappingTorusTranslations.nativeData.Total
    Center.Native.paperData.cuspShift ≃ₜ
  Center.Native.MappingTorus
Center.Native.Algebra.MappingTorusTranslations.nativeHomeomorph_mk : ∀
  (x : Center.Native.Algebra.MappingTorusTranslations.nativeData.Fibre) (s : ℝ),
  Center.Native.Algebra.MappingTorusTranslations.nativeHomeomorph
      (Center.Native.Algebra.MappingTorusTranslations.nativeData.point Center.Native.paperData.cuspShift x s) =
    Quotient.mk'' (Center.Native.Algebra.MappingTorusTranslations.fibreCoordinates x, s)
Center.Native.Algebra.MappingTorusTranslations.nativeTotalChartedSpace : ChartedSpace ((Fin 4 → ℝ) × ℝ)
  (Center.Native.Algebra.MappingTorusTranslations.nativeData.Total Center.Native.paperData.cuspShift)
Center.Native.Algebra.MappingTorusTranslations.nativeTranslation : ↥Center.Native.Algebra.MappingTorusTranslations.nativeData.Section →
  Center.Native.MappingTorus ≃ₜ Center.Native.MappingTorus
Center.Native.Algebra.MappingTorusTranslations.nativeTranslation_smooth : ∀
  (f : ↥Center.Native.Algebra.MappingTorusTranslations.nativeData.Section),
  ContMDiff (modelWithCornersSelf ℝ ℝ) (modelWithCornersSelf ℝ (Fin 4 → ℝ)) ↑⊤ ⇑↑f →
    ContMDiff (modelWithCornersSelf ℝ ((Fin 4 → ℝ) × ℝ)) (modelWithCornersSelf ℝ ((Fin 4 → ℝ) × ℝ)) ↑⊤
        ⇑(Center.Native.Algebra.MappingTorusTranslations.nativeTranslation f) ∧
      ContMDiff (modelWithCornersSelf ℝ ((Fin 4 → ℝ) × ℝ)) (modelWithCornersSelf ℝ ((Fin 4 → ℝ) × ℝ)) ↑⊤
        ⇑(Center.Native.Algebra.MappingTorusTranslations.nativeTranslation f).symm
Center.Native.Algebra.MappingTorusTranslations.native_affineParam : ∀ (x : Fin 4 → ℝ) (s r : ℝ),
  Center.Native.ToricCap.affineParam (x, s, r) =
    Center.Native.ToricCap.param
      (x -
          MappingTorus.LatticeModel.Data.polynomial Center.Native.Algebra.MappingTorusTranslations.realMonodromy
            Center.Native.paperData.cuspShift s,
        s, r)
Center.Native.Algebra.MappingTorusTranslations.native_chart_compatibility : (IsLocalDiffeomorph
    (modelWithCornersSelf ℝ ((Fin 4 → ℝ) × ℝ)) (modelWithCornersSelf ℝ ((Fin 4 → ℝ) × ℝ)) ↑⊤ fun p =>
    Quotient.mk'' (Center.Native.toTorus p.1, p.2)) ∧
  ContMDiff (modelWithCornersSelf ℝ ((Fin 4 → ℝ) × ℝ)) (modelWithCornersSelf ℝ ((Fin 4 → ℝ) × ℝ)) ↑⊤
      ⇑Center.Native.Algebra.MappingTorusTranslations.nativeHomeomorph ∧
    ContMDiff (modelWithCornersSelf ℝ ((Fin 4 → ℝ) × ℝ)) (modelWithCornersSelf ℝ ((Fin 4 → ℝ) × ℝ)) ↑⊤
      ⇑Center.Native.Algebra.MappingTorusTranslations.nativeHomeomorph.symm
Center.Native.Algebra.MappingTorusTranslations.native_classification : ∀
  (f g : ↥Center.Native.Algebra.MappingTorusTranslations.nativeData.Section),
  Center.Native.Algebra.MappingTorusTranslations.coinvariantCoordinates
        (Center.Native.Algebra.MappingTorusTranslations.nativeData.defect f) =
      Center.Native.Algebra.MappingTorusTranslations.coinvariantCoordinates
        (Center.Native.Algebra.MappingTorusTranslations.nativeData.defect g) ↔
    Center.Native.Algebra.MappingTorusTranslations.nativeData.Isotopic (g - f) 0
Center.Native.Algebra.MappingTorusTranslations.native_shear_agreement : ∀ (l : ℤ)
  (z : Center.Native.Algebra.MappingTorusTranslations.nativeData.Total Center.Native.paperData.cuspShift),
  Center.Native.Algebra.MappingTorusTranslations.nativeHomeomorph
      ((Center.Native.Algebra.MappingTorusTranslations.nativeData.translation Center.Native.paperData.cuspShift
          (Center.Native.Algebra.MappingTorusTranslations.shearSection l))
        z) =
    (Center.Native.cuspShearHomeo l) (Center.Native.Algebra.MappingTorusTranslations.nativeHomeomorph z)
Center.Native.Algebra.MappingTorusTranslations.native_smooth_classification : ∀
  (f g : ↥Center.Native.Algebra.MappingTorusTranslations.nativeData.Section),
  ContMDiff (modelWithCornersSelf ℝ ℝ) (modelWithCornersSelf ℝ (Fin 4 → ℝ)) ↑⊤ ⇑↑f →
    ContMDiff (modelWithCornersSelf ℝ ℝ) (modelWithCornersSelf ℝ (Fin 4 → ℝ)) ↑⊤ ⇑↑g →
      (Center.Native.Algebra.MappingTorusTranslations.coinvariantCoordinates
            (Center.Native.Algebra.MappingTorusTranslations.nativeData.defect f) =
          Center.Native.Algebra.MappingTorusTranslations.coinvariantCoordinates
            (Center.Native.Algebra.MappingTorusTranslations.nativeData.defect g) ↔
        Center.Native.Algebra.MappingTorusTranslations.nativeData.SmoothIsotopic (g - f) 0)
Center.Native.Algebra.MappingTorusTranslations.native_untwisting_polynomial : ∀ (s : ℝ),
  Center.Native.ToricCap.isotopy s =
    -MappingTorus.LatticeModel.Data.polynomial Center.Native.Algebra.MappingTorusTranslations.realMonodromy
        Center.Native.paperData.cuspShift s
Center.Native.Algebra.MappingTorusTranslations.realMonodromy : (Fin 4 → ℝ) ≃L[ℝ] Fin 4 → ℝ
Center.Native.Algebra.MappingTorusTranslations.realMonodromy_apply : ∀ (x : Fin 4 → ℝ),
  Center.Native.Algebra.MappingTorusTranslations.realMonodromy x = Center.Native.M₀ℝ.mulVec x
Center.Native.Algebra.MappingTorusTranslations.shearSection : ℤ →
  ↥Center.Native.Algebra.MappingTorusTranslations.nativeData.Section
Center.Native.Algebra.MappingTorusTranslations.shearSection_apply : ∀ (l : ℤ) (s : ℝ),
  ↑(Center.Native.Algebra.MappingTorusTranslations.shearSection l) s =
    Center.Native.Algebra.MappingTorusTranslations.integerLattice.mkQ (Center.Native.shearVector l s)
Center.Native.Algebra.MappingTorusTranslations.shear_full_class : ∀ (l : ℤ),
  Center.Native.Algebra.MappingTorusTranslations.coinvariantCoordinates
      (Center.Native.Algebra.MappingTorusTranslations.nativeData.defect
        (Center.Native.Algebra.MappingTorusTranslations.shearSection l)) =
    (l, 0)
Center.Native.Algebra.MappingTorusTranslations.shear_polynomial : ∀ (l : ℤ) (s : ℝ),
  Center.Native.shearVector l s =
    MappingTorus.LatticeModel.Data.polynomial Center.Native.Algebra.MappingTorusTranslations.realMonodromy
      (fun i => ↑((l • Center.Native.eγ) i)) s
Center.Native.Complex.ClosedTarget : Type
Center.Native.Complex.PeriodInput : Type
Center.Native.Complex.ScalarLiftCondition : (UpperHalfPlane → ℂ) → Prop
Center.Native.Complex.analyticRealizationOfAtlas : ComplexGeometry.Atlas (EuclideanSpace ℂ (Fin 3))
    (Center.Native.closedCenter.Space 0) →
  Center.Native.Complex.ClosedTarget
Center.Native.Complex.baseAtlas : ComplexGeometry.Atlas ℂ UpperHalfPlane
Center.Native.Complex.baseMk_holomorphic : ComplexGeometry.Hol Center.Native.Complex.baseAtlas.charts
  Center.Native.Complex.coarseBaseAtlas.charts Center.Native.baseMk
Center.Native.Complex.closedCarrier_eq : Center.Native.closedCenter.Space 0 =
  Glue Center.Native.toricCuspCap.cuspEnd (Center.Native.toricCuspCap.shearedCollar 0)
Center.Native.Complex.coarseBaseAtlas : ComplexGeometry.Atlas ℂ Center.Native.BaseOrbifold
Center.Native.Complex.cuspExponential : UpperHalfPlane → ℂ
Center.Native.Complex.cuspExponential_shift : ∀ (z : UpperHalfPlane),
  Center.Native.Complex.cuspExponential (Center.Native.a₀ • z) = Center.Native.Complex.cuspExponential z
Center.Native.Complex.cuspParameter : UpperHalfPlane → ℂ
Center.Native.Complex.cuspParameter_formula : ∀ (z : UpperHalfPlane),
  Center.Native.Complex.cuspParameter z = -2 / (↑z - (1 + ↑√2))
Center.Native.Complex.cuspParameter_holomorphic : ContMDiff (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) 1
  Center.Native.Complex.cuspParameter
Center.Native.Complex.cuspParameter_positive : ∀ (z : UpperHalfPlane), 0 < (Center.Native.Complex.cuspParameter z).im
Center.Native.Complex.cuspParameter_shift : ∀ (z : UpperHalfPlane),
  Center.Native.Complex.cuspParameter (Center.Native.a₀ • z) = Center.Native.Complex.cuspParameter z + 1
Center.Native.Complex.deck_holomorphic : ∀ (P : Center.Native.Complex.PeriodInput) (g : ↥Center.Native.DeckGroup),
  ComplexGeometry.Hol (ComplexGeometry.vectorAtlas P.periods).charts (ComplexGeometry.vectorAtlas P.periods).charts
    fun p => g • p
Center.Native.Complex.discriminant : ℂ → ℂ → ℂ → ℝ
Center.Native.Complex.firstTransform : ℂ → ℂ → ℂ → ℂ × ℂ × ℂ
Center.Native.Complex.first_covariance : ∀ (t u v : ℂ),
  t ≠ 0 →
    Center.Native.Complex.periodMatrix ((t - 1) / t) ((1 - u) / t) (v + 2 - 6 * (1 - u) ^ 2 / t) *
        Matrix.map Center.Native.A₁ Int.cast =
      !![-1 / t, 0; (1 - u) / t, 1] * Center.Native.Complex.periodMatrix t u v
Center.Native.Complex.graphMatrix : ℂ → ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ
Center.Native.Complex.graph_determinant : ∀ (t u v : ℂ),
  ((Center.Native.Complex.graphMatrix t u v).map Complex.im).det = 6 * u.im ^ 2 - t.im * v.im
Center.Native.Complex.graph_nondegenerate : ∀ (t u v : ℂ),
  t.im < 0 →
    0 < Center.Native.Complex.discriminant t u v → IsUnit ((Center.Native.Complex.graphMatrix t u v).map Complex.im).det
Center.Native.Complex.monodromy : Center.Native.Γ → Center.Native.E 4 →L[ℝ] Center.Native.E 4
Center.Native.Complex.monodromy_apply : ∀ (g : Center.Native.Γ) (x : Center.Native.E 4),
  (Center.Native.Complex.monodromy g) x = (Center.Native.paperData.linRepReal g).mulVec x
Center.Native.Complex.nativeAffineQuotientHomeomorph : ComplexGeometry.ConstantAffineQuotient
    Center.Native.Complex.nativeDeckAffine ≃ₜ
  Center.Native.OpenCenter
Center.Native.Complex.nativeAffineQuotientHomeomorph_mk : ∀ (p : UpperHalfPlane × Center.Native.E 4),
  Center.Native.Complex.nativeAffineQuotientHomeomorph
      (ComplexGeometry.constantAffineMk Center.Native.Complex.nativeDeckAffine p) =
    Center.Native.openCenterMk p
Center.Native.Complex.nativeCoarseCoordinate : UpperHalfPlane → ℂ
Center.Native.Complex.nativeCoarseCoordinate_holomorphic : ComplexGeometry.Hol Center.Native.Complex.baseAtlas.charts
  ComplexGeometry.complexCharts Center.Native.Complex.nativeCoarseCoordinate
Center.Native.Complex.nativeCuspHomeomorph : UpperHalfPlane ≃ₜ UpperHalfPlane
Center.Native.Complex.nativeCuspHomeomorph_apply : ∀ (z : UpperHalfPlane),
  ↑(Center.Native.Complex.nativeCuspHomeomorph z) = Center.Native.Complex.cuspParameter z ∧
    Center.Native.Complex.nativeTriangle.cusp z = Center.Native.Complex.nativeCuspHomeomorph z
Center.Native.Complex.nativeCuspHomeomorph_biholomorphic : ComplexGeometry.Bihol
  Center.Native.Complex.baseAtlas.charts Center.Native.Complex.baseAtlas.charts
  Center.Native.Complex.nativeCuspHomeomorph
Center.Native.Complex.nativeCusp_primitive : ∀ (g : Center.Native.Γ) (t : ℝ),
  (∀ (z : UpperHalfPlane), Center.Native.Complex.cuspParameter (g • z) = Center.Native.Complex.cuspParameter z + ↑t) ↔
    ∃ n, g = Center.Native.a₀ ^ n ∧ t = ↑n
Center.Native.Complex.nativeDeckAffine : ComplexGeometry.ConstantAffineAction Center.Native.Complex.baseAtlas
  (Center.Native.E 4) ↥Center.Native.paperData.DeckGroup
Center.Native.Complex.nativeDeckAffine_coordinates : ∀ (g : ↥Center.Native.paperData.DeckGroup) (z : UpperHalfPlane)
  (x : Center.Native.E 4),
  ↑g (z, x) =
      (Center.Native.Complex.nativeDeckProjection g • z,
        (Center.Native.Complex.nativeDeckAffine.linear g) x + Center.Native.Complex.nativeDeckAffine.shift g) ∧
    ↑(Center.Native.Complex.nativeDeckAffine.linear g) =
      Center.Native.Complex.monodromy (Center.Native.Complex.nativeDeckProjection g)
Center.Native.Complex.nativeDeckBaseAction : MulAction (↥Center.Native.paperData.DeckGroup) UpperHalfPlane
Center.Native.Complex.nativeDeckProjection : ↥Center.Native.paperData.DeckGroup →* Center.Native.Γ
Center.Native.Complex.nativeDeck_exact_kernel : Function.Surjective ⇑Center.Native.Complex.nativeDeckProjection ∧
  ∀ (g : ↥Center.Native.paperData.DeckGroup),
    Center.Native.Complex.nativeDeckProjection g = 1 ↔ ∃ v, ↑g = Center.Native.translationHomeo v
Center.Native.Complex.nativeDeck_free_proper : IsCancelSMul (↥Center.Native.paperData.DeckGroup)
    (UpperHalfPlane × Center.Native.E 4) ∧
  ProperlyDiscontinuousSMul (↥Center.Native.paperData.DeckGroup) (UpperHalfPlane × Center.Native.E 4)
Center.Native.Complex.nativeExactExtension : ComplexGeometry.ExactLatticeExtension
  Center.Native.Complex.nativeDeckAffine Center.Native.Complex.nativeFullLattice
Center.Native.Complex.nativeExactExtension_project : Center.Native.Complex.nativeExactExtension.project =
  Center.Native.Complex.nativeDeckProjection
Center.Native.Complex.nativeFirstMobius : ℂ → ℂ
Center.Native.Complex.nativeFirstPoint : UpperHalfPlane
Center.Native.Complex.nativeForm : (Fin 4 → ℂ) → (Fin 4 → ℂ) → ℂ
Center.Native.Complex.nativeForm_invariant : ∀ (x y : Fin 4 → ℂ),
  Center.Native.Complex.nativeForm ((Matrix.map Center.Native.A₁ Int.cast).mulVec x)
        ((Matrix.map Center.Native.A₁ Int.cast).mulVec y) =
      Center.Native.Complex.nativeForm x y ∧
    Center.Native.Complex.nativeForm ((Matrix.map Center.Native.A₂ Int.cast).mulVec x)
        ((Matrix.map Center.Native.A₂ Int.cast).mulVec y) =
      Center.Native.Complex.nativeForm x y
Center.Native.Complex.nativeFullLattice : Submodule ℤ (Center.Native.E 4)
Center.Native.Complex.nativeFullLattice_discrete : DiscreteTopology ↥Center.Native.Complex.nativeFullLattice
Center.Native.Complex.nativeFullLattice_full : IsZLattice ℝ Center.Native.Complex.nativeFullLattice
Center.Native.Complex.nativeFullLattice_mem : ∀ (x : Center.Native.E 4),
  x ∈ Center.Native.Complex.nativeFullLattice ↔ ∃ v, Center.Native.realVec v = x
Center.Native.Complex.nativeGraphFrame : (t u v : ℂ) →
  (Fin 2 → ℂ) ≃ₗ[ℂ] ↥(Center.Native.Complex.nativeGraphPlane t u v)
Center.Native.Complex.nativeGraphFrame_apply : ∀ (t u v : ℂ) (x : Fin 2 → ℂ),
  ↑((Center.Native.Complex.nativeGraphFrame t u v) x) = ![x 0, x 1, -6 * u * x 0 - t * x 1, -v * x 0 - u * x 1]
Center.Native.Complex.nativeGraphPlane : ℂ → ℂ → ℂ → Submodule ℂ (Fin 4 → ℂ)
Center.Native.Complex.nativeLastPlane : Submodule ℤ (Fin 4 → ℤ)
Center.Native.Complex.nativeLastPlane_primitive : ∀ (k : ℤ) (x : Fin 4 → ℤ),
  k ≠ 0 → k • x ∈ Center.Native.Complex.nativeLastPlane → x ∈ Center.Native.Complex.nativeLastPlane
Center.Native.Complex.nativeNilpotent : Matrix (Fin 4) (Fin 4) ℤ
Center.Native.Complex.nativeNilpotent_exact : (Matrix.toLin' Center.Native.Complex.nativeNilpotent).range =
    Center.Native.Complex.nativeLastPlane ∧
  (Matrix.toLin' Center.Native.Complex.nativeNilpotent).ker = Center.Native.Complex.nativeLastPlane ∧
    (Function.Surjective fun x =>
        (Center.Native.Complex.nativeNilpotent.mulVec x 2, Center.Native.Complex.nativeNilpotent.mulVec x 3)) ∧
      ∀ (x : Fin 4 → ℤ), Center.Native.Complex.nativeNilpotent.mulVec x = ![0, 0, x 1, -x 0]
Center.Native.Complex.nativeOrderedRealPeriodMatrix : ℂ → ℂ → ℂ → Matrix (Fin 4) (Fin 4) ℝ
Center.Native.Complex.nativePeriodMap : ℂ → ℂ → ℂ → (Fin 4 → ℂ) →L[ℂ] Fin 2 → ℂ
Center.Native.Complex.nativePeriodMap_apply : ∀ (t u v : ℂ) (x : Fin 4 → ℂ),
  (Center.Native.Complex.nativePeriodMap t u v) x = (Center.Native.Complex.periodMatrix t u v).mulVec x
Center.Native.Complex.nativeReflectionS : ℂ → ℂ
Center.Native.Complex.nativeReflectionU : ℂ → ℂ
Center.Native.Complex.nativeReflectionV : ℂ → ℂ
Center.Native.Complex.nativeSecondMobius : ℂ → ℂ
Center.Native.Complex.nativeSecondPoint : UpperHalfPlane
Center.Native.Complex.nativeSymmetricPeriod : ℂ → ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ
Center.Native.Complex.nativeSymplecticBasis : ComplexGeometry.SymplecticBasisData Center.Native.Complex.realForm 2
Center.Native.Complex.nativeSymplecticBasis_coordinates : ∀ (v : ComplexGeometry.GraphComplex 2) (x y : Fin 4 → ℂ),
  Center.Native.Complex.nativeSymplecticBasis.complexBasis v = ![v.1 1 / 6, v.1 0, v.2 0, v.2 1] ∧
    (Center.Native.Complex.nativeSymplecticBasis.form x) y = Center.Native.Complex.nativeForm x y
Center.Native.Complex.nativeSymplectic_graph : ∀ (t u v : ℂ),
  ComplexGeometry.symplecticBasisGraph Center.Native.Complex.nativeSymplecticBasis
        (Center.Native.Complex.nativeSymmetricPeriod t u v) =
      Center.Native.Complex.nativeGraphPlane t u v ∧
    Module.finrank ℂ ↥(Center.Native.Complex.nativeGraphPlane t u v) = 2 ∧
      ∀ x ∈ Center.Native.Complex.nativeGraphPlane t u v,
        ∀ y ∈ Center.Native.Complex.nativeGraphPlane t u v, Center.Native.Complex.nativeForm x y = 0
Center.Native.Complex.nativeTriangle : ComplexGeometry.ReflectedTriangle Center.Native.Γ 3 4
Center.Native.Complex.nativeTriangle_chamber : ↑Center.Native.Complex.nativeTriangle.chamber =
  {z | 0 < (↑z).re ∧ √2 < ‖↑z - 1‖ ∧ ‖↑z + (1 + ↑√2)‖ < 2 * (1 + √2)}
Center.Native.Complex.nativeTriangle_cusp_strip : ∃ Y,
  ∀ (z : UpperHalfPlane),
    Y < (Center.Native.Complex.cuspParameter z).im →
      (z ∈ Center.Native.Complex.nativeTriangle.chamber ↔
        1 / (2 * (1 + √2)) < (Center.Native.Complex.cuspParameter z).re ∧
          (Center.Native.Complex.cuspParameter z).re < 1 / √2)
Center.Native.Complex.nativeTriangle_marking : Center.Native.Complex.nativeTriangle.p₁ =
    Center.Native.Complex.nativeFirstPoint ∧
  Center.Native.Complex.nativeTriangle.p₂ = Center.Native.Complex.nativeSecondPoint ∧
    Center.Native.Complex.nativeTriangle.g₁ = Center.Native.a₁ ∧
      Center.Native.Complex.nativeTriangle.g₂ = Center.Native.a₂
Center.Native.Complex.nativeTriangle_reflections : ∀ (z : UpperHalfPlane),
  ↑((Center.Native.Complex.nativeTriangle.reflection 0) z) = Center.Native.Complex.nativeReflectionU ↑z ∧
    ↑((Center.Native.Complex.nativeTriangle.reflection 1) z) = Center.Native.Complex.nativeReflectionS ↑z ∧
      ↑((Center.Native.Complex.nativeTriangle.reflection 2) z) = Center.Native.Complex.nativeReflectionV ↑z
Center.Native.Complex.native_affine_shifts : Center.Native.paperData.shift₁ = ![1 / 3, 2 / 3, -4 / 3, 0] ∧
  Center.Native.paperData.shift₂ = ![-1 / 4, -3 / 4, 3 / 4, 0] ∧
    Center.Native.paperData.cuspShift = ![-1 / 12, 1 / 12, -1 / 12, 4 / 12] ∧
      Center.Native.paperData.cuspShift =
        -(Center.Native.realMat Center.Native.M₀).mulVec
            ((Center.Native.realMat Center.Native.A₁).mulVec Center.Native.paperData.shift₂ +
              Center.Native.paperData.shift₁)
Center.Native.Complex.native_fixed_point_characters : Center.Native.a₁ • Center.Native.Complex.nativeFirstPoint =
    Center.Native.Complex.nativeFirstPoint ∧
  Center.Native.a₂ • Center.Native.Complex.nativeSecondPoint = Center.Native.Complex.nativeSecondPoint ∧
    deriv Center.Native.Complex.nativeFirstMobius ↑Center.Native.Complex.nativeFirstPoint =
        Complex.exp (2 * ↑Real.pi * Complex.I / 3) ∧
      deriv Center.Native.Complex.nativeSecondMobius ↑Center.Native.Complex.nativeSecondPoint = Complex.I
Center.Native.Complex.native_generator_formulas : ∀ (z : UpperHalfPlane),
  ↑(Center.Native.a₁ • z) = Center.Native.Complex.nativeFirstMobius ↑z ∧
    ↑(Center.Native.a₂ • z) = Center.Native.Complex.nativeSecondMobius ↑z ∧
      Center.Native.Complex.nativeFirstMobius ↑z =
          Center.Native.Complex.nativeReflectionU (Center.Native.Complex.nativeReflectionS ↑z) ∧
        Center.Native.Complex.nativeSecondMobius ↑z =
          Center.Native.Complex.nativeReflectionS (Center.Native.Complex.nativeReflectionV ↑z)
Center.Native.Complex.native_geometric_inputs : FaithfulSMul Center.Native.Γ UpperHalfPlane ∧
  ProperlyDiscontinuousSMul Center.Native.Γ UpperHalfPlane ∧
    (∀ (z : UpperHalfPlane), ∃ g, g • z ∈ Center.Native.closedTile) ∧
      ∀ (R : ℝ), 1 / 2 ≤ R → Center.Native.HoroballPreciselyInvariant R
Center.Native.Complex.native_hermitian_signature : ∀ (t u v : ℂ),
  t.im < 0 →
    0 < Center.Native.Complex.discriminant t u v →
      ComplexGeometry.HasHermitianInertia
          (fun x y => Complex.I * Center.Native.Complex.nativeForm ↑x fun i => (starRingEnd ℂ) (↑y i)) 1 1 ∧
        IsCompl (Center.Native.Complex.nativeGraphPlane t u v)
          (ComplexGeometry.conjugate Center.Native.Complex.realForm (Center.Native.Complex.nativeGraphPlane t u v))
Center.Native.Complex.native_real_determinant : ∀ (t u v : ℂ),
  (Center.Native.Complex.nativeOrderedRealPeriodMatrix t u v).det = t.im * v.im - 6 * u.im ^ 2 ∧
    (Center.Native.Complex.nativeOrderedRealPeriodMatrix t u v).det =
      -((Center.Native.Complex.graphMatrix t u v).map Complex.im).det
Center.Native.Complex.native_transform_orders : ∀ (t u v : ℂ),
  t.im ≠ 0 →
    (fun p => Center.Native.Complex.firstTransform p.1 p.2.1 p.2.2)^[3] (t, u, v) = (t, u, v) ∧
      (fun p => Center.Native.Complex.secondTransform p.1 p.2.1 p.2.2)^[4] (t, u, v) = (t, u, v)
Center.Native.Complex.native_transform_product : ∀ (t u v : ℂ),
  t ≠ 0 →
    have p := Center.Native.Complex.secondTransform t u v;
    Center.Native.Complex.firstTransform p.1 p.2.1 p.2.2 = (t + 1, u, v - 1)
Center.Native.Complex.openCenterMk_holomorphic : ∀ (P : Center.Native.Complex.PeriodInput),
  ComplexGeometry.Hol (ComplexGeometry.vectorAtlas P.periods).charts (Center.Native.Complex.periodOpenAtlas P).charts
    Center.Native.openCenterMk
Center.Native.Complex.open_projection_holomorphic : ∀ (P : Center.Native.Complex.PeriodInput),
  ComplexGeometry.Hol (Center.Native.Complex.periodOpenAtlas P).charts Center.Native.Complex.coarseBaseAtlas.charts
    Center.Native.baseProjection
Center.Native.Complex.open_real_compatible : ∀ (P : Center.Native.Complex.PeriodInput),
  ComplexGeometry.Smooth (Center.Native.Complex.periodOpenAtlas P).charts Center.Native.instChartedSpaceOpenCenter id ∧
    ComplexGeometry.Smooth Center.Native.instChartedSpaceOpenCenter (Center.Native.Complex.periodOpenAtlas P).charts id
Center.Native.Complex.periodMatrix : ℂ → ℂ → ℂ → Matrix (Fin 2) (Fin 4) ℂ
Center.Native.Complex.periodOpenAtlas : Center.Native.Complex.PeriodInput →
  ComplexGeometry.Atlas (EuclideanSpace ℂ (Fin 3)) Center.Native.OpenCenter
Center.Native.Complex.realForm : ComplexGeometry.RealForm (Center.Native.E 4) (Fin 4 → ℂ)
Center.Native.Complex.realForm_coordinates : ∀ (x : Center.Native.E 4) (w : Fin 4 → ℂ) (i : Fin 4),
  Center.Native.Complex.realForm.embed x i = ↑(x i) ∧
    Center.Native.Complex.realForm.re w i = (w i).re ∧ Center.Native.Complex.realForm.im w i = (w i).im
Center.Native.Complex.scalarLift : UpperHalfPlane → ℂ
Center.Native.Complex.scalarLift_cusp : ∃ ε Y,
  0 < ε ∧
    ∃ h u,
      AnalyticOnNhd ℂ h (Metric.ball 0 ε) ∧
        AnalyticOnNhd ℂ u (Metric.ball 0 ε) ∧
          u 0 ≠ 0 ∧
            ∀ (z : UpperHalfPlane),
              Y < (Center.Native.Complex.cuspParameter z).im →
                ‖Center.Native.Complex.cuspExponential z‖ < ε ∧
                  Center.Native.Complex.scalarLift z =
                      -Center.Native.Complex.cuspParameter z + h (Center.Native.Complex.cuspExponential z) ∧
                    Complex.exp (-2 * ↑Real.pi * Complex.I * Center.Native.Complex.scalarLift z) =
                      Center.Native.Complex.cuspExponential z * u (Center.Native.Complex.cuspExponential z)
Center.Native.Complex.scalarLift_exists_unique : ∃! t, Center.Native.Complex.ScalarLiftCondition t
Center.Native.Complex.scalarLift_finite_marking : Center.Native.Complex.scalarLift
      Center.Native.Complex.nativeFirstPoint =
    ↑ComplexGeometry.modularFirstPoint ∧
  Center.Native.Complex.scalarLift Center.Native.Complex.nativeSecondPoint = -Complex.I ∧
    ComplexGeometry.curveMultiplicity Center.Native.Complex.baseAtlas
          { charts := ComplexGeometry.complexCharts, manifold := ⋯ } Center.Native.Complex.scalarLift
          Center.Native.Complex.nativeFirstPoint =
        1 ∧
      ComplexGeometry.curveMultiplicity Center.Native.Complex.baseAtlas
          { charts := ComplexGeometry.complexCharts, manifold := ⋯ } Center.Native.Complex.scalarLift
          Center.Native.Complex.nativeSecondPoint =
        2
Center.Native.Complex.scalarLift_spec : Center.Native.Complex.ScalarLiftCondition Center.Native.Complex.scalarLift
Center.Native.Complex.secondTransform : ℂ → ℂ → ℂ → ℂ × ℂ × ℂ
Center.Native.Complex.second_covariance : ∀ (t u v : ℂ),
  t ≠ 0 →
    Center.Native.Complex.periodMatrix (-1 / t) (1 + u / t) (v - 3 - 6 * u ^ 2 / t) *
        Matrix.map Center.Native.A₂ Int.cast =
      !![1 / t, 0; -u / t, 1] * Center.Native.Complex.periodMatrix t u v
Collar.Isotopy : (A : Type u) → [TopologicalSpace A] → Type u
Collar.boundary_extension : ∀ {A : Type u} [inst : TopologicalSpace A] [CompactSpace A] {Y : Type v}
  [inst_2 : TopologicalSpace Y] [T2Space Y] (a b : ℝ),
  b < a →
    ∀ (i : A × ↑(Set.Ico 0 a) → Y),
      Topology.IsOpenEmbedding i →
        ∀ (J : Collar.Isotopy (A × ↑(Set.Ico 0 a))),
          (∀ (t : ↑unitInterval) (z : A × ↑(Set.Ico 0 a)), b ≤ ↑z.2 → (J.maps t) z = z) →
            ∃ K,
              (∀ (t : ↑unitInterval) (z : A × ↑(Set.Ico 0 a)), (K.maps t) (i z) = i ((J.maps t) z)) ∧
                ∀ (t : ↑unitInterval), ∀ y ∉ Set.range i, (K.maps t) y = y
Collar.end_family_extension : ∀ {A : Type u} [inst : TopologicalSpace A] {S : Type v} (p : A → S) {O : Type w}
  [inst_1 : TopologicalSpace O] (a b d : ℝ) (hb : 0 < b) (hbd : b < d) (hda : d < a) (e : A × ↑(Set.Ioo 0 a) → O),
  Topology.IsOpenEmbedding e →
    IsClosed (e '' {z | ↑z.2 ≤ d}) →
      ∀ (J : ↑(Set.Ioo 0 a) → A ≃ₜ A),
        (Continuous fun z => (J z.1) z.2) →
          (Continuous fun z => (J z.1).symm z.2) →
            (∀ (r : ↑(Set.Ioo 0 a)) (x : A), p ((J r) x) = p x) →
              ∀ (I : Collar.Isotopy A),
                I.maps 1 = J ⟨b, ⋯⟩ →
                  (∀ (t : ↑unitInterval) (x : A), p ((I.maps t) x) = p x) →
                    ∃ K,
                      (∀ (x : A) (r : ↑(Set.Ioo 0 a)), ↑r ≤ b → K (e (x, r)) = e ((J r) x, r)) ∧
                        (∀ y ∉ e '' {z | ↑z.2 ≤ d}, K y = y) ∧
                          ∀ (x : A) (r : ↑(Set.Ioo 0 a)), ∃ x', K (e (x, r)) = e (x', r) ∧ p x' = p x
Collar.extendHomeomorph : {X : Type u_2} →
  {Y : Type u_3} →
    [inst : TopologicalSpace X] →
      [inst_1 : TopologicalSpace Y] →
        (i : X → Y) →
          Topology.IsOpenEmbedding i → (C : Set X) → IsClosed (i '' C) → (φ : X ≃ₜ X) → (∀ x ∉ C, φ x = x) → Y ≃ₜ Y
Collar.extendHomeomorph_apply : ∀ {X : Type u_2} {Y : Type u_3} [inst : TopologicalSpace X]
  [inst_1 : TopologicalSpace Y] (i : X → Y) (hi : Topology.IsOpenEmbedding i) (C : Set X) (hC : IsClosed (i '' C))
  (φ : X ≃ₜ X) (hs : ∀ x ∉ C, φ x = x) (y : Y),
  (Collar.extendHomeomorph i hi C hC φ hs) y = Collar.extendMap i hi (⇑φ) y
Collar.extendMap : {X : Type u_2} →
  {Y : Type u_3} →
    [inst : TopologicalSpace X] →
      [inst_1 : TopologicalSpace Y] → (i : X → Y) → Topology.IsOpenEmbedding i → (X → X) → Y → Y
Collar.extendMap_apply : ∀ {X : Type u_2} {Y : Type u_3} [inst : TopologicalSpace X] [inst_1 : TopologicalSpace Y]
  (i : X → Y) (hi : Topology.IsOpenEmbedding i) (φ : X → X) (x : X), Collar.extendMap i hi φ (i x) = i (φ x)
Collar.extendMap_of_not_mem : ∀ {X : Type u_2} {Y : Type u_3} [inst : TopologicalSpace X]
  [inst_1 : TopologicalSpace Y] (i : X → Y) (hi : Topology.IsOpenEmbedding i) (φ : X → X) {y : Y},
  y ∉ Set.range i → Collar.extendMap i hi φ y = y
Collar.extendMap_of_not_mem_image : ∀ {X : Type u_2} {Y : Type u_3} [inst : TopologicalSpace X]
  [inst_1 : TopologicalSpace Y] (i : X → Y) (hi : Topology.IsOpenEmbedding i) (φ : X → X) (C : Set X),
  (∀ x ∉ C, φ x = x) → ∀ {y : Y}, y ∉ i '' C → Collar.extendMap i hi φ y = y
Collar.extend_family : ∀ {T : Type u_1} {X : Type u_2} {Y : Type u_3} [inst : TopologicalSpace T]
  [inst_1 : TopologicalSpace X] [inst_2 : TopologicalSpace Y] (i : X → Y),
  Topology.IsOpenEmbedding i →
    ∀ (C : Set X),
      IsClosed (i '' C) →
        ∀ (φ : T → X ≃ₜ X),
          (Continuous fun z => (φ z.1) z.2) →
            (Continuous fun z => (φ z.1).symm z.2) →
              (∀ (t : T), ∀ x ∉ C, (φ t) x = x) →
                ∃ ψ,
                  (Continuous fun z => (ψ z.1) z.2) ∧
                    (Continuous fun z => (ψ z.1).symm z.2) ∧
                      (∀ (t : T) (x : X), (ψ t) (i x) = i ((φ t) x)) ∧ ∀ (t : T), ∀ y ∉ i '' C, (ψ t) y = y
Collar.open_end_extension : ∀ {A : Type u} [inst : TopologicalSpace A] {O : Type v} [inst_1 : TopologicalSpace O]
  (a d : ℝ) (e : A × ↑(Set.Ioo 0 a) → O),
  Topology.IsOpenEmbedding e →
    IsClosed (e '' {z | ↑z.2 ≤ d}) →
      ∀ (J : Collar.Isotopy (A × ↑(Set.Ioo 0 a))),
        (∀ (t : ↑unitInterval) (z : A × ↑(Set.Ioo 0 a)), d ≤ ↑z.2 → (J.maps t) z = z) →
          ∃ K,
            (∀ (t : ↑unitInterval) (z : A × ↑(Set.Ioo 0 a)), (K.maps t) (e z) = e ((J.maps t) z)) ∧
              ∀ (t : ↑unitInterval), ∀ y ∉ e '' {z | ↑z.2 ≤ d}, (K.maps t) y = y
Collar.smooth_extension : ∀ {F : Type u} [inst : NormedAddCommGroup F] [inst_1 : NormedSpace ℝ F] {HA : Type v}
  [inst_2 : TopologicalSpace HA] {HY : Type w} [inst_3 : TopologicalSpace HY] {A : Type u_1} {Y : Type u_2}
  [inst_4 : TopologicalSpace A] [inst_5 : TopologicalSpace Y] [inst_6 : ChartedSpace HA A] [inst_7 : ChartedSpace HY Y]
  (IA : ModelWithCorners ℝ F HA) (IY : ModelWithCorners ℝ F HY) (e : A → Y),
  Topology.IsOpenEmbedding e →
    IsLocalDiffeomorph IA IY (↑⊤) e →
      ∀ (S : Set A),
        IsClosed (e '' S) →
          ∀ (J : ℝ → A ≃ₜ A),
            (ContMDiff ((modelWithCornersSelf ℝ ℝ).prod IA) IA ↑⊤ fun z => (J z.1) z.2) →
              (ContMDiff ((modelWithCornersSelf ℝ ℝ).prod IA) IA ↑⊤ fun z => (J z.1).symm z.2) →
                (∀ (t : ℝ), ∀ x ∉ S, (J t) x = x) →
                  ∃ K,
                    (ContMDiff ((modelWithCornersSelf ℝ ℝ).prod IY) IY ↑⊤ fun z => (K z.1) z.2) ∧
                      (ContMDiff ((modelWithCornersSelf ℝ ℝ).prod IY) IY ↑⊤ fun z => (K z.1).symm z.2) ∧
                        (∀ (t : ℝ) (x : A), (K t) (e x) = e ((J t) x)) ∧ ∀ (t : ℝ), ∀ y ∉ Set.range e, (K t) y = y
Collar.symm_apply_of_not_mem : ∀ {X : Type u_2} [inst : TopologicalSpace X] {C : Set X} (φ : X ≃ₜ X),
  (∀ x ∉ C, φ x = x) → ∀ x ∉ C, φ.symm x = x
ComplexGeometry.AffineMappingTorus : {V : Type uV} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] → (Λ : Submodule ℤ V) → (M : V ≃L[ℝ] V) → (∀ (x : V), x ∈ Λ ↔ M x ∈ Λ) → V → Type uV
ComplexGeometry.AffineSectionOn : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type uF} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                ComplexGeometry.HolomorphicPeriodFamily F a R → (B → B) → (B → V) → Set B → Prop
ComplexGeometry.AffineTorusData : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type uF} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                ComplexGeometry.HolomorphicPeriodFamily F a R →
                                  {G : Type u} →
                                    [inst : Group G] → [MulAction G B] → Submodule ℤ V → Type (max (max u uB) uV)
ComplexGeometry.Atlas : (E : Type uE) →
  [inst : NormedAddCommGroup E] → [NormedSpace ℂ E] → (X : Type u) → [TopologicalSpace X] → Type (max u uE)
ComplexGeometry.Bihol : {E : Type uE} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℂ E] →
      {F : Type uF} →
        [inst_2 : NormedAddCommGroup F] →
          [NormedSpace ℂ F] →
            {X : Type u} →
              [inst_4 : TopologicalSpace X] →
                {Y : Type v} → [inst_5 : TopologicalSpace Y] → ChartedSpace E X → ChartedSpace F Y → X ≃ₜ Y → Prop
ComplexGeometry.BranchDisc : {Y : Type uY} →
  [inst : TopologicalSpace Y] →
    {Z : Type uZ} →
      [inst_1 : TopologicalSpace Z] →
        ComplexGeometry.Atlas ℂ Y → ComplexGeometry.Atlas ℂ Z → (Y → Z) → Z → Type (max (max (uI + 1) uY) uZ)
ComplexGeometry.CenteredCurveChart : {X : Type uX} →
  [inst : TopologicalSpace X] → ComplexGeometry.Atlas ℂ X → X → Type uX
ComplexGeometry.CompactTransporterFinite : {G : Type uG} →
  [inst : Group G] → {X : Type uB} → [TopologicalSpace X] → [MulAction G X] → Prop
ComplexGeometry.CompactifiedTriangleQuotient : (G : Type uG) → [inst : Group G] → [MulAction G UpperHalfPlane] → Type
ComplexGeometry.CompletedPullback : {X : Type uX} →
  [inst : TopologicalSpace X] →
    {Y : Type uY} →
      [inst_1 : TopologicalSpace Y] →
        {Z : Type uZ} →
          [inst_2 : TopologicalSpace Z] →
            ComplexGeometry.Atlas ℂ X →
              (b : ComplexGeometry.Atlas ℂ Y) →
                (c : ComplexGeometry.Atlas ℂ Z) → ComplexGeometry.CurveBranchedCover b c → (X → Z) → Type (max uX uY uX)
ComplexGeometry.ComplexStructure : {V : Type uV} →
  [inst : NormedAddCommGroup V] → [NormedSpace ℝ V] → Type (max 0 uV)
ComplexGeometry.ConstantAffineAction : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          ComplexGeometry.Atlas E B →
            (V : Type uV) →
              [inst : NormedAddCommGroup V] →
                [NormedSpace ℝ V] → (G : Type uG) → [inst : Group G] → [MulAction G B] → Type (max uG uV)
ComplexGeometry.ConstantAffineAction.action : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {a : ComplexGeometry.Atlas E B} →
            {V : Type uV} →
              [inst_3 : NormedAddCommGroup V] →
                [inst_4 : NormedSpace ℝ V] →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] → ComplexGeometry.ConstantAffineAction a V G → MulAction G (B × V)
ComplexGeometry.ConstantAffineAction.action_apply : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] {a : ComplexGeometry.Atlas E B} {V : Type uV}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] {G : Type uG} [inst_5 : Group G] [inst_6 : MulAction G B]
  (D : ComplexGeometry.ConstantAffineAction a V G) (g : G) (b : B) (x : V),
  g • (b, x) = (g • b, (D.linear g) x + D.shift g)
ComplexGeometry.ConstantAffineAction.baseHomeomorph : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {a : ComplexGeometry.Atlas E B} →
            {V : Type uV} →
              [inst_3 : NormedAddCommGroup V] →
                [inst_4 : NormedSpace ℝ V] →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] → ComplexGeometry.ConstantAffineAction a V G → G → B ≃ₜ B
ComplexGeometry.ConstantAffineAction.base_biholomorphic : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] {a : ComplexGeometry.Atlas E B} {V : Type uV}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] {G : Type uG} [inst_5 : Group G] [inst_6 : MulAction G B]
  (D : ComplexGeometry.ConstantAffineAction a V G) (g : G), ComplexGeometry.Bihol a.charts a.charts (D.baseHomeomorph g)
ComplexGeometry.ConstantAffineAction.shift_inv : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] {a : ComplexGeometry.Atlas E B} {V : Type uV}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] {G : Type uG} [inst_5 : Group G] [inst_6 : MulAction G B]
  (D : ComplexGeometry.ConstantAffineAction a V G) (g : G), D.shift g⁻¹ = -(D.linear g).symm (D.shift g)
ComplexGeometry.ConstantAffineAction.shift_one : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] {a : ComplexGeometry.Atlas E B} {V : Type uV}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] {G : Type uG} [inst_5 : Group G] [inst_6 : MulAction G B]
  (D : ComplexGeometry.ConstantAffineAction a V G), D.shift 1 = 0
ComplexGeometry.ConstantAffineQuotient : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {a : ComplexGeometry.Atlas E B} →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] → ComplexGeometry.ConstantAffineAction a V G → Type (max uB uV)
ComplexGeometry.Covariant : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type uF} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {B' : Type u} →
                              [inst_9 : TopologicalSpace B'] →
                                {E' : Type v} →
                                  [inst_10 : NormedAddCommGroup E'] →
                                    [inst_11 : NormedSpace ℂ E'] →
                                      {V' : Type w} →
                                        [inst_12 : NormedAddCommGroup V'] →
                                          [inst_13 : NormedSpace ℝ V'] →
                                            {W' : Type uW} →
                                              [inst_14 : NormedAddCommGroup W'] →
                                                [inst_15 : NormedSpace ℂ W'] →
                                                  {F' : Type uF} →
                                                    [inst_16 : NormedAddCommGroup F'] →
                                                      [inst_17 : NormedSpace ℂ F'] →
                                                        {a : ComplexGeometry.Atlas E B} →
                                                          {a' : ComplexGeometry.Atlas E' B'} →
                                                            {R : ComplexGeometry.RealForm V W} →
                                                              {R' : ComplexGeometry.RealForm V' W'} →
                                                                ComplexGeometry.HolomorphicPeriodFamily F a R →
                                                                  ComplexGeometry.HolomorphicPeriodFamily F' a' R' →
                                                                    (B → B') → (V →L[ℝ] V') → Prop
ComplexGeometry.CurveBranchedCover : {Y : Type uY} →
  [inst : TopologicalSpace Y] →
    {Z : Type uZ} →
      [inst_1 : TopologicalSpace Z] →
        ComplexGeometry.Atlas ℂ Y → ComplexGeometry.Atlas ℂ Z → Type (max (max (uI + 1) uY) uZ)
ComplexGeometry.CurveMeromorphic : {X : Type uX} →
  [inst : TopologicalSpace X] → ComplexGeometry.Atlas ℂ X → (X → ℂ) → Prop
ComplexGeometry.CuspLogQuotient : {r : ℕ} → ComplexGeometry.CuspPeriodData r → Type
ComplexGeometry.CuspPeriodData : ℕ → Type
ComplexGeometry.CuspToricQuotient : {r : ℕ} → ComplexGeometry.CuspPeriodData r → Type
ComplexGeometry.EquivariantPeriodPlane : {S : Type uS} →
  [inst : TopologicalSpace S] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      ℕ →
                        ComplexGeometry.Atlas E S →
                          ComplexGeometry.RealForm V W →
                            Submodule ℤ V →
                              (G : Type uG) → [inst : Group G] → [MulAction G S] → Type (max (max (max uG uS) uV) uW)
ComplexGeometry.EquivariantPlaneMap : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {a : ComplexGeometry.Atlas E B} →
            {W : Type uW} →
              [inst_3 : NormedAddCommGroup W] →
                [inst_4 : NormedSpace ℂ W] →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] →
                        ComplexGeometry.FlatLinearData a W G → (r : ℕ) → (B → ComplexGeometry.RankPlane r W) → Prop
ComplexGeometry.EquivariantVectorMap : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {a : ComplexGeometry.Atlas E B} →
            {W : Type uW} →
              [inst_3 : NormedAddCommGroup W] →
                [inst_4 : NormedSpace ℂ W] →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] → ComplexGeometry.FlatLinearData a W G → (B → W) → Prop
ComplexGeometry.ExactLatticeExtension : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {a : ComplexGeometry.Atlas E B} →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [MulAction G B] →
                        {T : Type uT} →
                          [inst_7 : Group T] →
                            [inst_8 : MulAction T B] →
                              ComplexGeometry.ConstantAffineAction a V T → Submodule ℤ V → Type (max (max uG uT) uV)
ComplexGeometry.ExtensionFibre : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          [FiniteDimensional ℂ E] →
            {V : Type uV} →
              [inst_4 : NormedAddCommGroup V] →
                [inst_5 : NormedSpace ℝ V] →
                  [FiniteDimensional ℝ V] →
                    {a : ComplexGeometry.Atlas E B} →
                      {G : Type uG} →
                        [inst_7 : Group G] →
                          [inst_8 : MulAction G B] →
                            {T : Type uT} →
                              [inst_9 : Group T] →
                                [inst_10 : MulAction T B] →
                                  (D : ComplexGeometry.ConstantAffineAction a V T) →
                                    (Λ : Submodule ℤ V) →
                                      ComplexGeometry.ExactLatticeExtension D Λ → B → Type (max 0 uB uV)
ComplexGeometry.FlatAssociated : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {W : Type uW} →
            [inst_3 : NormedAddCommGroup W] →
              [inst_4 : NormedSpace ℂ W] →
                {a : ComplexGeometry.Atlas E B} →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] → ComplexGeometry.FlatLinearData a W G → Type (max uB uW)
ComplexGeometry.FlatGrassmannAssociated : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {W : Type uW} →
            [inst_3 : NormedAddCommGroup W] →
              [inst_4 : NormedSpace ℂ W] →
                {a : ComplexGeometry.Atlas E B} →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] → ComplexGeometry.FlatLinearData a W G → ℕ → Type (max uB uW)
ComplexGeometry.FlatHolomorphicPlaneSection : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {W : Type uW} →
            [inst_3 : NormedAddCommGroup W] →
              [inst_4 : NormedSpace ℂ W] →
                {a : ComplexGeometry.Atlas E B} →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] → ComplexGeometry.FlatLinearData a W G → ℕ → Type (max 0 uB uW)
ComplexGeometry.FlatHolomorphicSection : {B : Type uB} →
  [inst : TopologicalSpace B] →
    [T2Space B] →
      [LocallyCompactSpace B] →
        [SecondCountableTopology B] →
          {E : Type uE} →
            [inst_4 : NormedAddCommGroup E] →
              [inst_5 : NormedSpace ℂ E] →
                [FiniteDimensional ℂ E] →
                  {W : Type uW} →
                    [inst_7 : NormedAddCommGroup W] →
                      [inst_8 : NormedSpace ℂ W] →
                        [FiniteDimensional ℂ W] →
                          {a : ComplexGeometry.Atlas E B} →
                            {G : Type uG} →
                              [inst_10 : Group G] →
                                [inst_11 : MulAction G B] →
                                  [ContinuousConstSMul G B] →
                                    [baseFree : IsCancelSMul G B] →
                                      [baseProper : ProperlyDiscontinuousSMul G B] →
                                        ComplexGeometry.FlatLinearData a W G → Type (max 0 uB uW)
ComplexGeometry.FlatLinearData : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          ComplexGeometry.Atlas E B →
            (W : Type uW) →
              [inst : NormedAddCommGroup W] →
                [NormedSpace ℂ W] → (G : Type uG) → [inst : Group G] → [MulAction G B] → Type (max uG uW)
ComplexGeometry.FlatLinearData.action : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {a : ComplexGeometry.Atlas E B} →
            {W : Type uW} →
              [inst_3 : NormedAddCommGroup W] →
                [inst_4 : NormedSpace ℂ W] →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] → ComplexGeometry.FlatLinearData a W G → MulAction G (B × W)
ComplexGeometry.FlatLinearData.planeAction : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {a : ComplexGeometry.Atlas E B} →
            {W : Type uW} →
              [inst_3 : NormedAddCommGroup W] →
                [inst_4 : NormedSpace ℂ W] →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] →
                        ComplexGeometry.FlatLinearData a W G → (r : ℕ) → MulAction G (B × ComplexGeometry.RankPlane r W)
ComplexGeometry.GaugeOrbit : {F : Type uF} → [NormedAddCommGroup F] → ℝ → (ℂ → F) → Type uF
ComplexGeometry.GraphComplex : ℕ → Type
ComplexGeometry.GraphReal : ℕ → Type
ComplexGeometry.HasHermitianInertia : {W : Type uW} →
  [inst : AddCommGroup W] → [_root_.Module ℂ W] → (W → W → ℂ) → ℕ → ℕ → Prop
ComplexGeometry.HasInertia : {V : Type uV} → [inst : AddCommGroup V] → [_root_.Module ℝ V] → (V → ℝ) → ℕ → ℕ → Prop
ComplexGeometry.HeightOneFan : {r : ℕ} → {ι : Type uI} → ComplexGeometry.SmoothFan (r + 1) ι → Prop
ComplexGeometry.Hol : {E : Type uE} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℂ E] →
      {F : Type uF} →
        [inst_2 : NormedAddCommGroup F] →
          [NormedSpace ℂ F] →
            {X : Type u} →
              [inst_4 : TopologicalSpace X] →
                {Y : Type v} → [inst_5 : TopologicalSpace Y] → ChartedSpace E X → ChartedSpace F Y → (X → Y) → Prop
ComplexGeometry.HolOn : {E : Type uE} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℂ E] →
      {F : Type uF} →
        [inst_2 : NormedAddCommGroup F] →
          [NormedSpace ℂ F] →
            {X : Type u} →
              [inst_4 : TopologicalSpace X] →
                {Y : Type v} →
                  [inst_5 : TopologicalSpace Y] → ChartedSpace E X → ChartedSpace F Y → (X → Y) → Set X → Prop
ComplexGeometry.HolomorphicAffineSection : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {B' : Type u} →
            [inst_3 : TopologicalSpace B'] →
              {E' : Type v} →
                [inst_4 : NormedAddCommGroup E'] →
                  [inst_5 : NormedSpace ℂ E'] →
                    {V' : Type w} →
                      [inst_6 : NormedAddCommGroup V'] →
                        [inst_7 : NormedSpace ℝ V'] →
                          {W' : Type uW} →
                            [inst_8 : NormedAddCommGroup W'] →
                              [inst_9 : NormedSpace ℂ W'] →
                                {F' : Type uF} →
                                  [inst_10 : NormedAddCommGroup F'] →
                                    [inst_11 : NormedSpace ℂ F'] →
                                      {a : ComplexGeometry.Atlas E B} →
                                        {a' : ComplexGeometry.Atlas E' B'} →
                                          {R' : ComplexGeometry.RealForm V' W'} →
                                            ComplexGeometry.HolomorphicPeriodFamily F' a' R' →
                                              (B → B') → (B → V') → Prop
ComplexGeometry.HolomorphicPeriodFamily : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      (F : Type uF) →
                        [inst_7 : NormedAddCommGroup F] →
                          [NormedSpace ℂ F] →
                            ComplexGeometry.Atlas E B → ComplexGeometry.RealForm V W → Type (max uB uW)
ComplexGeometry.HolomorphicPeriodFamily.pair : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          [FiniteDimensional ℂ E] →
            {V : Type uV} →
              [inst_4 : NormedAddCommGroup V] →
                [inst_5 : NormedSpace ℝ V] →
                  [FiniteDimensional ℝ V] →
                    {W : Type uW} →
                      [inst_7 : NormedAddCommGroup W] →
                        [inst_8 : NormedSpace ℂ W] →
                          [FiniteDimensional ℂ W] →
                            {F : Type uF} →
                              [inst_10 : NormedAddCommGroup F] →
                                [inst_11 : NormedSpace ℂ F] →
                                  [FiniteDimensional ℂ F] →
                                    {a : ComplexGeometry.Atlas E B} →
                                      {R : ComplexGeometry.RealForm V W} →
                                        ComplexGeometry.HolomorphicPeriodFamily F a R →
                                          ComplexGeometry.HolomorphicPeriodFamily (F × F) a R.pair
ComplexGeometry.HolomorphicPeriodFamily.pair_plane : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [inst_3 : FiniteDimensional ℂ E] {V : Type uV}
  [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace ℝ V] [inst_6 : FiniteDimensional ℝ V] {W : Type uW}
  [inst_7 : NormedAddCommGroup W] [inst_8 : NormedSpace ℂ W] [inst_9 : FiniteDimensional ℂ W] {F : Type uF}
  [inst_10 : NormedAddCommGroup F] [inst_11 : NormedSpace ℂ F] [inst_12 : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (b : B), P.pair.plane b = (P.plane b).prod (P.plane b)
ComplexGeometry.HolomorphicPlaneMap : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {W : Type uW} →
            [inst_3 : NormedAddCommGroup W] →
              [inst_4 : NormedSpace ℂ W] →
                ComplexGeometry.Atlas E B → (r : ℕ) → (B → ComplexGeometry.RankPlane r W) → Prop
ComplexGeometry.HolomorphicUnitCocycle : ℕ → ℝ → Type
ComplexGeometry.IsSubfan : {n : ℕ} → {ι : Type uI} → ComplexGeometry.SmoothFan n ι → Set ι → Prop
ComplexGeometry.LiftGerm : {X : Type uX} →
  [inst : TopologicalSpace X] →
    {Y : Type uY} →
      [inst_1 : TopologicalSpace Y] →
        {Z : Type uZ} →
          [inst_2 : TopologicalSpace Z] →
            ComplexGeometry.Atlas ℂ X →
              (b : ComplexGeometry.Atlas ℂ Y) →
                (c : ComplexGeometry.Atlas ℂ Z) →
                  ComplexGeometry.CurveBranchedCover b c → (X → Z) → X → Type (max 0 uX uY)
ComplexGeometry.LogStrip : ℝ → TopologicalSpace.Opens ℂ
ComplexGeometry.LowerHalfPlane : TopologicalSpace.Opens ℂ
ComplexGeometry.MarkedPeriodPlane : {S : Type uS} →
  [inst : TopologicalSpace S] →
    {V : Type uV} →
      [inst_1 : NormedAddCommGroup V] →
        [inst_2 : NormedSpace ℝ V] →
          {W : Type uW} →
            [inst_3 : NormedAddCommGroup W] →
              [inst_4 : NormedSpace ℂ W] →
                {r : ℕ} →
                  {a : ComplexGeometry.Atlas ℂ S} →
                    {R : ComplexGeometry.RealForm V W} →
                      {Λ : Submodule ℤ V} →
                        {G : Type uG} →
                          [inst : Group G] → [MulAction G S] → Type uC → Type (max (max (max (max uC uG) uS) uV) uW)
ComplexGeometry.ModularLowerGroup : Subgroup (↥ComplexGeometry.LowerHalfPlane ≃ₜ ↥ComplexGeometry.LowerHalfPlane)
ComplexGeometry.PeriodCuspMark : {S : Type uS} →
  [inst : TopologicalSpace S] →
    {V : Type uV} →
      [inst_1 : NormedAddCommGroup V] →
        [inst_2 : NormedSpace ℝ V] →
          {W : Type uW} →
            [inst_3 : NormedAddCommGroup W] →
              [inst_4 : NormedSpace ℂ W] →
                {r : ℕ} →
                  {a : ComplexGeometry.Atlas ℂ S} →
                    {R : ComplexGeometry.RealForm V W} →
                      {Λ : Submodule ℤ V} →
                        {G : Type uG} →
                          [inst_5 : Group G] →
                            [inst_6 : MulAction G S] →
                              ComplexGeometry.EquivariantPeriodPlane r a R Λ G → Type (max (max (max uG uS) uV) uW)
ComplexGeometry.QuotientBundle : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type uF} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                ComplexGeometry.HolomorphicPeriodFamily F a R → Type (max uW uB)
ComplexGeometry.QuotientFrame : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type uF} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                ComplexGeometry.HolomorphicPeriodFamily F a R → Type (max (max uB uF) uW)
ComplexGeometry.QuotientMatrixInput : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type uF} →
                        [inst_7 : NormedAddCommGroup F] →
                          [NormedSpace ℂ F] →
                            ComplexGeometry.Atlas E B →
                              ComplexGeometry.RealForm V W → Type (max (max (max (u + 1) uB) uF) uW)
ComplexGeometry.RankPlane : ℕ → (W : Type uW) → [inst : NormedAddCommGroup W] → [NormedSpace ℂ W] → Type (max 0 uW)
ComplexGeometry.RealAffineGaugeData : {V : Type uV} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type uW} →
        [inst_2 : NormedAddCommGroup W] →
          [inst_3 : NormedSpace ℂ W] →
            {F : Type uF} →
              [inst_4 : NormedAddCommGroup F] →
                [NormedSpace ℂ F] → ComplexGeometry.RealForm V W → Type (max (max uF uV) uW)
ComplexGeometry.RealForm : (V : Type uV) →
  [inst : NormedAddCommGroup V] →
    [NormedSpace ℝ V] → (W : Type uW) → [inst : NormedAddCommGroup W] → [NormedSpace ℂ W] → Type (max uV uW)
ComplexGeometry.RealForm.pair : {V : Type uV} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type uW} →
        [inst_2 : NormedAddCommGroup W] →
          [inst_3 : NormedSpace ℂ W] → ComplexGeometry.RealForm V W → ComplexGeometry.RealForm (V × V) (W × W)
ComplexGeometry.ReflectedTriangle : (G : Type uG) → [inst : Group G] → [MulAction G UpperHalfPlane] → ℕ → ℕ → Type uG
ComplexGeometry.ResidualLatticeFibre : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          [FiniteDimensional ℂ E] →
            {V : Type uV} →
              [inst_4 : NormedAddCommGroup V] →
                [inst_5 : NormedSpace ℝ V] →
                  [FiniteDimensional ℝ V] →
                    {a : ComplexGeometry.Atlas E B} →
                      {G : Type uG} →
                        [inst_7 : Group G] →
                          [inst_8 : MulAction G B] →
                            {T : Type uT} →
                              [inst_9 : Group T] →
                                [inst_10 : MulAction T B] →
                                  (D : ComplexGeometry.ConstantAffineAction a V T) →
                                    (Λ : Submodule ℤ V) → ComplexGeometry.ExactLatticeExtension D Λ → B → Type uV
ComplexGeometry.RotationChart : {S : Type v} →
  [inst : TopologicalSpace S] →
    {G : Type u} →
      [inst_1 : Group G] → [MulAction G S] → ComplexGeometry.Atlas ℂ S → S → OpenPartialHomeomorph S ℂ → Type (max u v)
ComplexGeometry.ShearInvariantFan : {r : ℕ} →
  {ι : Type uI} → ComplexGeometry.SmoothFan (r + 1) ι → Matrix (Fin r) (Fin r) ℤ → Type uI
ComplexGeometry.Smooth : {E : Type uE} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℝ E] →
      {F : Type uF} →
        [inst_2 : NormedAddCommGroup F] →
          [NormedSpace ℝ F] →
            {X : Type u} →
              [inst_4 : TopologicalSpace X] →
                {Y : Type v} → [inst_5 : TopologicalSpace Y] → ChartedSpace E X → ChartedSpace F Y → (X → Y) → Prop
ComplexGeometry.SmoothCone : ℕ → Type
ComplexGeometry.SmoothCone.IsFace : {n : ℕ} → ComplexGeometry.SmoothCone n → ComplexGeometry.SmoothCone n → Prop
ComplexGeometry.SmoothCone.atlas : {n : ℕ} →
  (σ : ComplexGeometry.SmoothCone n) → ComplexGeometry.Atlas (Fin n → ℂ) σ.characterPoint
ComplexGeometry.SmoothCone.characterCoordinate : {n : ℕ} →
  (σ : ComplexGeometry.SmoothCone n) → Fin n → ↥σ.characterMonoid
ComplexGeometry.SmoothCone.characterMonoid : {n : ℕ} → ComplexGeometry.SmoothCone n → AddSubmonoid (Fin n → ℤ)
ComplexGeometry.SmoothCone.characterPoint : {n : ℕ} → ComplexGeometry.SmoothCone n → Type
ComplexGeometry.SmoothCone.characterPointTopology : {n : ℕ} →
  (σ : ComplexGeometry.SmoothCone n) → TopologicalSpace σ.characterPoint
ComplexGeometry.SmoothCone.coordinateHomeomorph : {n : ℕ} →
  (σ : ComplexGeometry.SmoothCone n) → σ.characterPoint ≃ₜ ↥σ.smoothChartOpen
ComplexGeometry.SmoothCone.coordinateHomeomorph_apply : ∀ {n : ℕ} (σ : ComplexGeometry.SmoothCone n)
  (p : σ.characterPoint) (i : Fin n), ↑(σ.coordinateHomeomorph p) i = p (Multiplicative.ofAdd (σ.characterCoordinate i))
ComplexGeometry.SmoothCone.coordinateHomeomorph_biholomorphic : ∀ {n : ℕ} (σ : ComplexGeometry.SmoothCone n),
  ComplexGeometry.Bihol σ.atlas.charts inferInstance σ.coordinateHomeomorph
ComplexGeometry.SmoothCone.coordinateHomeomorph_inverse : ∀ {n : ℕ} (σ : ComplexGeometry.SmoothCone n)
  (z : ↥σ.smoothChartOpen) (m : ↥σ.characterMonoid),
  (σ.coordinateHomeomorph.symm z) (Multiplicative.ofAdd m) = ∏ i, ↑z i ^ (↑m ⬝ᵥ σ.basis i)
ComplexGeometry.SmoothCone.faceEmbedding : {n : ℕ} →
  (σ τ : ComplexGeometry.SmoothCone n) → σ.IsFace τ → σ.characterPoint → τ.characterPoint
ComplexGeometry.SmoothCone.faceEmbedding_character : ∀ {n : ℕ} (σ τ : ComplexGeometry.SmoothCone n) (h : σ.IsFace τ)
  (p : σ.characterPoint) (m : ↥τ.characterMonoid),
  (σ.faceEmbedding τ h p) (Multiplicative.ofAdd m) = p (Multiplicative.ofAdd ⟨↑m, ⋯⟩)
ComplexGeometry.SmoothCone.faceEmbedding_comp : ∀ {n : ℕ} (σ τ υ : ComplexGeometry.SmoothCone n) (hστ : σ.IsFace τ)
  (hτυ : τ.IsFace υ) (hσυ : σ.IsFace υ) (p : σ.characterPoint),
  τ.faceEmbedding υ hτυ (σ.faceEmbedding τ hστ p) = σ.faceEmbedding υ hσυ p
ComplexGeometry.SmoothCone.faceEmbedding_holomorphic : ∀ {n : ℕ} (σ τ : ComplexGeometry.SmoothCone n)
  (h : σ.IsFace τ),
  Topology.IsOpenEmbedding (σ.faceEmbedding τ h) ∧
    ComplexGeometry.Hol σ.atlas.charts τ.atlas.charts (σ.faceEmbedding τ h)
ComplexGeometry.SmoothCone.realCone : {n : ℕ} → ComplexGeometry.SmoothCone n → Set (Fin n → ℝ)
ComplexGeometry.SmoothCone.smoothChartOpen : {n : ℕ} →
  ComplexGeometry.SmoothCone n → TopologicalSpace.Opens (Fin n → ℂ)
ComplexGeometry.SmoothFan : ℕ → Type uI → Type uI
ComplexGeometry.Submersive : {E : Type uE} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℂ E] →
      {F : Type uF} →
        [inst_2 : NormedAddCommGroup F] →
          [NormedSpace ℂ F] →
            {X : Type u} →
              [inst_4 : TopologicalSpace X] →
                {Y : Type v} → [inst_5 : TopologicalSpace Y] → ChartedSpace E X → ChartedSpace F Y → (X → Y) → Prop
ComplexGeometry.SymplecticBasisData : {V : Type uV} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type uW} →
        [inst_2 : NormedAddCommGroup W] →
          [inst_3 : NormedSpace ℂ W] → ComplexGeometry.RealForm V W → ℕ → Type (max uV uW)
ComplexGeometry.ToricFanSpace : {n : ℕ} → {ι : Type uI} → ComplexGeometry.SmoothFan n ι → Type uI
ComplexGeometry.ToricOpen : (r : ℕ) → ℝ → TopologicalSpace.Opens ((Fin r → ℂ) × ℂ)
ComplexGeometry.ToricPeriodCuspMark : {S : Type uS} →
  [inst : TopologicalSpace S] →
    {V : Type uV} →
      [inst_1 : NormedAddCommGroup V] →
        [inst_2 : NormedSpace ℝ V] →
          {W : Type uW} →
            [inst_3 : NormedAddCommGroup W] →
              [inst_4 : NormedSpace ℂ W] →
                {r : ℕ} →
                  {a : ComplexGeometry.Atlas ℂ S} →
                    {R : ComplexGeometry.RealForm V W} →
                      {Λ : Submodule ℤ V} →
                        {G : Type uG} →
                          [inst_5 : Group G] →
                            [inst_6 : MulAction G S] →
                              ComplexGeometry.EquivariantPeriodPlane r a R Λ G → Type (max (max (max uG uS) uV) uW)
ComplexGeometry.ToricTube : {r : ℕ} →
  {ι : Type uI} → (fan : ComplexGeometry.SmoothFan (r + 1) ι) → ComplexGeometry.HeightOneFan fan → ℝ → Type (max 0 uI)
ComplexGeometry.TranslationCoinvariants : {V : Type uV} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] → (Λ : Submodule ℤ V) → (M : V ≃L[ℝ] V) → (∀ (x : V), x ∈ Λ ↔ M x ∈ Λ) → Type uV
ComplexGeometry.TranslationIsotopy : {V : Type uV} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      (Λ : Submodule ℤ V) →
        (M : V ≃L[ℝ] V) →
          (hM : ∀ (x : V), x ∈ Λ ↔ M x ∈ Λ) →
            ComplexGeometry.TranslationSection Λ M hM → ComplexGeometry.TranslationSection Λ M hM → Prop
ComplexGeometry.TranslationLift : {V : Type uV} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      (Λ : Submodule ℤ V) →
        (M : V ≃L[ℝ] V) → (hM : ∀ (x : V), x ∈ Λ ↔ M x ∈ Λ) → ComplexGeometry.TranslationSection Λ M hM → Type uV
ComplexGeometry.TranslationSection : {V : Type uV} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] → (Λ : Submodule ℤ V) → (M : V ≃L[ℝ] V) → (∀ (x : V), x ∈ Λ ↔ M x ∈ Λ) → Type uV
ComplexGeometry.TriangleCornerSector : TopologicalSpace.Opens UpperHalfPlane →
  (Fin 3 → UpperHalfPlane ≃ₜ UpperHalfPlane) → UpperHalfPlane → ℕ → Fin 3 → Fin 3 → Prop
ComplexGeometry.affineCuspGauge_holomorphic : ∀ {E : Type u} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  {F : Type v} [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℂ F] (N : E →L[ℂ] E) (d : E) (U : Set ℂ)
  (P : ℂ → E →L[ℂ] F),
  DifferentiableOn ℂ P U → DifferentiableOn ℂ (fun s => (P s) (ComplexGeometry.affineCuspPolynomial N d s)) U
ComplexGeometry.affineCuspGauge_peripheral : ∀ {E : Type uE} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  {F : Type uF} [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℂ F] (N : E →L[ℂ] E),
  N ∘SL N = 0 →
    ∀ (d : E) (Y : ℝ) (P : ℂ → E →L[ℂ] F),
      DifferentiableOn ℂ P ↑(ComplexGeometry.logStripOpen Y) →
        (∀ s ∈ ComplexGeometry.logStripOpen Y, ∀ (x : E), (P (s + 1)) (x + N x) = (P s) x) →
          have A := fun s => (P s) (ComplexGeometry.affineCuspPolynomial N d s);
          ∃ (hA : DifferentiableOn ℂ A ↑(ComplexGeometry.logStripOpen Y)),
            (∀ (s : ↥(ComplexGeometry.LogStrip Y)) (v : F),
                (ComplexGeometry.logarithmicTranslation Y A hA) (⟨↑s + 1, ⋯⟩, v + (P (↑s + 1)) d) =
                  (⟨↑s + 1, ⋯⟩, v - A ↑s)) ∧
              ComplexGeometry.Bihol (ComplexGeometry.gaugeOrbitAtlas Y A hA).charts
                (ComplexGeometry.gaugeOrbitAtlas Y (fun x => 0) ⋯).charts
                (ComplexGeometry.logarithmicTranslationQuotient Y A hA)
ComplexGeometry.affineCuspGauge_shift : ∀ {E : Type u} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  {F : Type v} [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℂ F] (N : E →L[ℂ] E),
  N ∘SL N = 0 →
    ∀ (d : E) (P : ℂ → E →L[ℂ] F),
      (∀ (s : ℂ) (x : E), (P (s + 1)) (x + N x) = (P s) x) →
        ∀ (s : ℂ) (x : E),
          (P (s + 1)) (x + N x + d) - (P (s + 1)) (ComplexGeometry.affineCuspPolynomial N d (s + 1)) =
            (P s) x - (P s) (ComplexGeometry.affineCuspPolynomial N d s)
ComplexGeometry.affineCuspPolynomial : {E : Type u} →
  [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℂ E] → (E →L[ℂ] E) → E → ℂ → E
ComplexGeometry.affineCuspPolynomial_holomorphic : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℂ E] (N : E →L[ℂ] E) (d : E), Differentiable ℂ (ComplexGeometry.affineCuspPolynomial N d)
ComplexGeometry.affineCuspPolynomial_shift : ∀ {E : Type u} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  (N : E →L[ℂ] E),
  N ∘SL N = 0 →
    ∀ (d : E) (s : ℂ),
      ComplexGeometry.affineCuspPolynomial N d (s + 1) =
        ComplexGeometry.affineCuspPolynomial N d s + N (ComplexGeometry.affineCuspPolynomial N d s) + d
ComplexGeometry.affineLatticeHomeomorph : {V : Type uV} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      (Λ : Submodule ℤ V) → (M : V ≃L[ℝ] V) → (∀ (x : V), x ∈ Λ ↔ M x ∈ Λ) → V → V ⧸ Λ ≃ₜ V ⧸ Λ
ComplexGeometry.affineMappingTorusMk : {V : Type uV} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      (Λ : Submodule ℤ V) →
        (M : V ≃L[ℝ] V) →
          (hM : ∀ (x : V), x ∈ Λ ↔ M x ∈ Λ) → (d : V) → ℝ → V ⧸ Λ → ComplexGeometry.AffineMappingTorus Λ M hM d
ComplexGeometry.affineMappingTorusMk_shift : ∀ {V : Type uV} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  [FiniteDimensional ℝ V] (Λ : Submodule ℤ V) [inst_3 : DiscreteTopology ↥Λ] [IsZLattice ℝ Λ] (M : V ≃L[ℝ] V)
  (hM : ∀ (x : V), x ∈ Λ ↔ M x ∈ Λ) (d : V) (θ : ℝ) (x : V ⧸ Λ),
  ComplexGeometry.affineMappingTorusMk Λ M hM d (θ + 1) ((ComplexGeometry.affineLatticeHomeomorph Λ M hM d) x) =
    ComplexGeometry.affineMappingTorusMk Λ M hM d θ x
ComplexGeometry.affineMappingTorusTopology : {V : Type uV} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      (Λ : Submodule ℤ V) →
        (M : V ≃L[ℝ] V) →
          (hM : ∀ (x : V), x ∈ Λ ↔ M x ∈ Λ) → (d : V) → TopologicalSpace (ComplexGeometry.AffineMappingTorus Λ M hM d)
ComplexGeometry.affineSection_constant : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type uV}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type uF}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F] {B' : Type u}
  [inst_9 : TopologicalSpace B'] {E' : Type v} [inst_10 : NormedAddCommGroup E'] [inst_11 : NormedSpace ℂ E']
  [FiniteDimensional ℂ E'] {V' : Type w} [inst_13 : NormedAddCommGroup V'] [inst_14 : NormedSpace ℝ V']
  [FiniteDimensional ℝ V'] {W' : Type uW} [inst_16 : NormedAddCommGroup W'] [inst_17 : NormedSpace ℂ W']
  [FiniteDimensional ℂ W'] {F' : Type uF} [inst_19 : NormedAddCommGroup F'] [inst_20 : NormedSpace ℂ F']
  [FiniteDimensional ℂ F'] {a : ComplexGeometry.Atlas E B} {a' : ComplexGeometry.Atlas E' B'}
  {R' : ComplexGeometry.RealForm V' W'} (P' : ComplexGeometry.HolomorphicPeriodFamily F' a' R') (h : B → B'),
  ComplexGeometry.Hol a.charts a'.charts h → ∀ (t : V'), ComplexGeometry.HolomorphicAffineSection P' h fun x => t
ComplexGeometry.affineSection_frame_independent : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type uV}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type uF}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  {J : Type u} (Q : J → ComplexGeometry.QuotientFrame P) (h : B → B),
  ComplexGeometry.Hol a.charts a.charts h →
    ∀ (t : B → V),
      (∀ (b : B), ∃ j, h b ∈ (Q j).domain) →
        (ComplexGeometry.HolomorphicAffineSection P h t ↔
          ∀ (j : J),
            ComplexGeometry.HolOn a.charts inferInstance (fun b => ((Q j).matrix (h b)) (R.embed (t b)))
              (h ⁻¹' ↑(Q j).domain))
ComplexGeometry.affineSection_iff_differential : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type uV}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type uF}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F] {B' : Type u}
  [inst_9 : TopologicalSpace B'] {E' : Type v} [inst_10 : NormedAddCommGroup E'] [inst_11 : NormedSpace ℂ E']
  [FiniteDimensional ℂ E'] {V' : Type w} [inst_13 : NormedAddCommGroup V'] [inst_14 : NormedSpace ℝ V']
  [inst_15 : FiniteDimensional ℝ V'] {W' : Type uW} [inst_16 : NormedAddCommGroup W'] [inst_17 : NormedSpace ℂ W']
  [inst_18 : FiniteDimensional ℂ W'] {F' : Type uF} [inst_19 : NormedAddCommGroup F'] [inst_20 : NormedSpace ℂ F']
  [FiniteDimensional ℂ F'] {a : ComplexGeometry.Atlas E B} {a' : ComplexGeometry.Atlas E' B'}
  {R' : ComplexGeometry.RealForm V' W'} (P' : ComplexGeometry.HolomorphicPeriodFamily F' a' R') (h : B → B'),
  ComplexGeometry.Hol a.charts a'.charts h →
    ∀ (t : B → V'),
      ComplexGeometry.Smooth a.charts inferInstance t →
        (ComplexGeometry.HolomorphicAffineSection P' h t ↔
          ∀ (b : B) (v : E), (mfderiv% t b) (Complex.I • v) = (ComplexGeometry.fibreJ P' (h b)) ((mfderiv% t b) v))
ComplexGeometry.affineSection_smooth : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type uV}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type uF}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F] {B' : Type u}
  [inst_9 : TopologicalSpace B'] {E' : Type v} [inst_10 : NormedAddCommGroup E'] [inst_11 : NormedSpace ℂ E']
  [FiniteDimensional ℂ E'] {V' : Type w} [inst_13 : NormedAddCommGroup V'] [inst_14 : NormedSpace ℝ V']
  [FiniteDimensional ℝ V'] {W' : Type uW} [inst_16 : NormedAddCommGroup W'] [inst_17 : NormedSpace ℂ W']
  [FiniteDimensional ℂ W'] {F' : Type uF} [inst_19 : NormedAddCommGroup F'] [inst_20 : NormedSpace ℂ F']
  [FiniteDimensional ℂ F'] {a : ComplexGeometry.Atlas E B} {a' : ComplexGeometry.Atlas E' B'}
  {R' : ComplexGeometry.RealForm V' W'} (P' : ComplexGeometry.HolomorphicPeriodFamily F' a' R') (h : B → B'),
  ComplexGeometry.Hol a.charts a'.charts h →
    ∀ (t : B → V'), ComplexGeometry.HolomorphicAffineSection P' h t → ComplexGeometry.Smooth a.charts inferInstance t
ComplexGeometry.affineTorusAction : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type uF} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                (P : ComplexGeometry.HolomorphicPeriodFamily F a R) →
                                  {G : Type u} →
                                    [inst_9 : Group G] →
                                      [inst_10 : MulAction G B] →
                                        {Λ : Submodule ℤ V} →
                                          ComplexGeometry.AffineTorusData P Λ → MulAction G (B × V ⧸ Λ)
ComplexGeometry.affineTorusAction_apply : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type uV}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type uF}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  {G : Type u} [inst_9 : Group G] [inst_10 : MulAction G B] {Λ : Submodule ℤ V}
  (D : ComplexGeometry.AffineTorusData P Λ) (g : G) (b : B) (x : V),
  g • (b, Λ.mkQ x) = (g • b, Λ.mkQ ((D.linear g) x) + D.shift g b)
ComplexGeometry.affineTorusAction_holomorphic : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type uV}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type uF}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  {G : Type u} [inst_9 : Group G] [inst_10 : MulAction G B] {Λ : Submodule ℤ V} [T2Space B] [SecondCountableTopology B]
  [inst_13 : DiscreteTopology ↥Λ] [IsZLattice ℝ Λ] (D : ComplexGeometry.AffineTorusData P Λ) (g : G),
  ComplexGeometry.Hol (ComplexGeometry.torusAtlas P Λ).charts (ComplexGeometry.torusAtlas P Λ).charts fun p => g • p
ComplexGeometry.affine_biholomorphic : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type uV}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type uF}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F] {B' : Type u}
  [inst_9 : TopologicalSpace B'] {E' : Type v} [inst_10 : NormedAddCommGroup E'] [inst_11 : NormedSpace ℂ E']
  [inst_12 : FiniteDimensional ℂ E'] {V' : Type w} [inst_13 : NormedAddCommGroup V'] [inst_14 : NormedSpace ℝ V']
  [inst_15 : FiniteDimensional ℝ V'] {W' : Type uW} [inst_16 : NormedAddCommGroup W'] [inst_17 : NormedSpace ℂ W']
  [inst_18 : FiniteDimensional ℂ W'] {F' : Type uF} [inst_19 : NormedAddCommGroup F'] [inst_20 : NormedSpace ℂ F']
  [inst_21 : FiniteDimensional ℂ F'] {a : ComplexGeometry.Atlas E B} {a' : ComplexGeometry.Atlas E' B'}
  {R : ComplexGeometry.RealForm V W} {R' : ComplexGeometry.RealForm V' W'}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R) (P' : ComplexGeometry.HolomorphicPeriodFamily F' a' R')
  (h : B ≃ₜ B'),
  ComplexGeometry.Bihol a.charts a'.charts h →
    ∀ (A : V ≃L[ℝ] V'),
      ComplexGeometry.Covariant P P' ⇑h ↑A →
        ∀ (t : B → V'), ComplexGeometry.HolomorphicAffineSection P' (⇑h) t → ∃ f, ComplexGeometry.Bihol ⋯ ⋯ f ∧ ⋯ ∧ ⋯
ComplexGeometry.affine_coordinate_cocycle : ∀ {B : Type uB} [TopologicalSpace B] {V : Type uV}
  [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V] [FiniteDimensional ℝ V] {F : Type uF}
  [inst_3 : NormedAddCommGroup F] [inst_4 : NormedSpace ℂ F] [FiniteDimensional ℂ F] {G : Type u} [inst_6 : Group G]
  [inst_7 : MulAction G B] (A : G → V ≃L[ℝ] V) (t : G → B → V),
  (∀ (g h : G) (x : V), (A (g * h)) x = (A g) ((A h) x)) →
    (∀ (g h : G) (b : B), t (g * h) b = (A g) (t h b) + t g (h • b)) →
      ∀ (L : B → V ≃L[ℝ] F) (C : G → B → F →L[ℂ] F),
        (∀ (g : G) (b : B) (x : V), (L (g • b)) ((A g) x) = (C g b) ((L b) x)) →
          ∀ (g h : G) (b : B),
            C (g * h) b = C g (h • b) ∘SL C h b ∧
              (L ((g * h) • b)) (t (g * h) b) = (C g (h • b)) ((L (h • b)) (t h b)) + (L (g • h • b)) (t g (h • b))
ComplexGeometry.affine_hol_iff : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type uV}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type uF}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F] {B' : Type u}
  [inst_9 : TopologicalSpace B'] {E' : Type v} [inst_10 : NormedAddCommGroup E'] [inst_11 : NormedSpace ℂ E']
  [inst_12 : FiniteDimensional ℂ E'] {V' : Type w} [inst_13 : NormedAddCommGroup V'] [inst_14 : NormedSpace ℝ V']
  [inst_15 : FiniteDimensional ℝ V'] {W' : Type uW} [inst_16 : NormedAddCommGroup W'] [inst_17 : NormedSpace ℂ W']
  [inst_18 : FiniteDimensional ℂ W'] {F' : Type uF} [inst_19 : NormedAddCommGroup F'] [inst_20 : NormedSpace ℂ F']
  [inst_21 : FiniteDimensional ℂ F'] {a : ComplexGeometry.Atlas E B} {a' : ComplexGeometry.Atlas E' B'}
  {R : ComplexGeometry.RealForm V W} {R' : ComplexGeometry.RealForm V' W'}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R) (P' : ComplexGeometry.HolomorphicPeriodFamily F' a' R')
  (h : B → B'),
  ComplexGeometry.Hol a.charts a'.charts h →
    ∀ (A : V →L[ℝ] V'),
      ComplexGeometry.Covariant P P' h A →
        ∀ (t : B → V'),
          (ComplexGeometry.Hol (ComplexGeometry.vectorAtlas P).charts (ComplexGeometry.vectorAtlas P').charts fun p =>
              (h p.1, ⋯)) ↔
            ComplexGeometry.HolomorphicAffineSection P' h t
ComplexGeometry.affine_lift_independent : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type uV}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type uF}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  {Λ : Submodule ℤ V} [DiscreteTopology ↥Λ] (h : B → B),
  ComplexGeometry.Hol a.charts a.charts h →
    ∀ (t t' : B → V) (U : Set B),
      IsOpen U →
        ContinuousOn t U →
          ContinuousOn t' U →
            (∀ b ∈ U, Λ.mkQ (t b) = Λ.mkQ (t' b)) →
              (ComplexGeometry.AffineSectionOn P h t U ↔ ComplexGeometry.AffineSectionOn P h t' U)
ComplexGeometry.affine_torus_biholomorphic : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type uV}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type uF}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F] {B' : Type u}
  [inst_9 : TopologicalSpace B'] {E' : Type v} [inst_10 : NormedAddCommGroup E'] [inst_11 : NormedSpace ℂ E']
  [inst_12 : FiniteDimensional ℂ E'] {V' : Type w} [inst_13 : NormedAddCommGroup V'] [inst_14 : NormedSpace ℝ V']
  [inst_15 : FiniteDimensional ℝ V'] {W' : Type uW} [inst_16 : NormedAddCommGroup W'] [inst_17 : NormedSpace ℂ W']
  [inst_18 : FiniteDimensional ℂ W'] {F' : Type uF} [inst_19 : NormedAddCommGroup F'] [inst_20 : NormedSpace ℂ F']
  [inst_21 : FiniteDimensional ℂ F'] {a : ComplexGeometry.Atlas E B} {a' : ComplexGeometry.Atlas E' B'}
  {R : ComplexGeometry.RealForm V W} {R' : ComplexGeometry.RealForm V' W'}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R) (P' : ComplexGeometry.HolomorphicPeriodFamily F' a' R')
  (Λ : Submodule ℤ V) [inst_22 : DiscreteTopology ↥Λ] (Λ' : Submodule ℤ V') [inst_23 : DiscreteTopology ↥Λ']
  (h : B ≃ₜ B'),
  ComplexGeometry.Bihol a.charts a'.charts h → ∀ (A : V ≃L[ℝ] V'), ComplexGeometry.Covariant P P' ⇑h ⋯ → ⋯ → ⋯
ComplexGeometry.affine_torus_holomorphic : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type uV}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type uF}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F] {B' : Type u}
  [inst_9 : TopologicalSpace B'] {E' : Type v} [inst_10 : NormedAddCommGroup E'] [inst_11 : NormedSpace ℂ E']
  [inst_12 : FiniteDimensional ℂ E'] {V' : Type w} [inst_13 : NormedAddCommGroup V'] [inst_14 : NormedSpace ℝ V']
  [inst_15 : FiniteDimensional ℝ V'] {W' : Type uW} [inst_16 : NormedAddCommGroup W'] [inst_17 : NormedSpace ℂ W']
  [inst_18 : FiniteDimensional ℂ W'] {F' : Type uF} [inst_19 : NormedAddCommGroup F'] [inst_20 : NormedSpace ℂ F']
  [inst_21 : FiniteDimensional ℂ F'] {a : ComplexGeometry.Atlas E B} {a' : ComplexGeometry.Atlas E' B'}
  {R : ComplexGeometry.RealForm V W} {R' : ComplexGeometry.RealForm V' W'}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R) (P' : ComplexGeometry.HolomorphicPeriodFamily F' a' R')
  (Λ : Submodule ℤ V) [inst_22 : DiscreteTopology ↥Λ] (Λ' : Submodule ℤ V') [inst_23 : DiscreteTopology ↥Λ']
  (h : B → B'),
  ComplexGeometry.Hol a.charts a'.charts h → ∀ (A : V →L[ℝ] V'), ComplexGeometry.Covariant P P' h A → ⋯ → ⋯
ComplexGeometry.affine_vector_action : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [inst_3 : FiniteDimensional ℂ E] {V : Type uV}
  [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace ℝ V] [inst_6 : FiniteDimensional ℝ V] {W : Type uW}
  [inst_7 : NormedAddCommGroup W] [inst_8 : NormedSpace ℂ W] [inst_9 : FiniteDimensional ℂ W] {F : Type uF}
  [inst_10 : NormedAddCommGroup F] [inst_11 : NormedSpace ℂ F] [inst_12 : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  {G : Type u} [inst_13 : Group G] [inst_14 : MulAction G B] (A : G → V ≃L[ℝ] V) (t : G → B → V),
  (∀ (x : V), (A 1) x = x) →
    (∀ (g h : G) (x : V), (A (g * h)) x = (A g) ((A h) x)) →
      (∀ (b : B), t 1 b = 0) →
        (∀ (g h : G) (b : B), t (g * h) b = (A g) (t h b) + t g (h • b)) →
          (∀ (g : G), ComplexGeometry.Hol a.charts a.charts fun b => g • b) →
            (∀ (g : G), ComplexGeometry.Covariant P P (fun b => g • b) ↑(A g)) →
              (∀ (g : G), ComplexGeometry.HolomorphicAffineSection P (fun b => g • b) (t g)) →
                ∃ action,
                  (∀ (g : G) (b : B) (x : V), SMul.smul g (b, x) = (g • b, (A g) x + t g b)) ∧
                    ∀ (g : G),
                      ComplexGeometry.Hol (ComplexGeometry.vectorAtlas P).charts (ComplexGeometry.vectorAtlas P).charts
                        fun p => g • p
ComplexGeometry.alternating_compatibility : ∀ {V : Type uV} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_2 : NormedAddCommGroup W] [inst_3 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] (R : ComplexGeometry.RealForm V W) (P : Submodule ℂ W)
  (hP : IsCompl P (ComplexGeometry.conjugate R P)) (omegaForm : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (Ω : W →ₗ[ℂ] W →ₗ[ℂ] ℂ),
  (∀ (x y : V), (Ω (R.embed x)) (R.embed y) = ↑((omegaForm x) y)) →
    ((∀ (x y : V),
        (omegaForm (↑((ComplexGeometry.planeComplexStructureEquiv R) ⟨P, hP⟩) x))
            (↑((ComplexGeometry.planeComplexStructureEquiv R) ⟨P, hP⟩) y) =
          (omegaForm x) y) ↔
      ∀ x ∈ P, ∀ y ∈ P, (Ω x) y = 0)
ComplexGeometry.analytic_matrix_first_order : ∀ {r : ℕ} (C : ℂ → Matrix (Fin r) (Fin r) ℂ) (R : ℝ),
  0 < R →
    (∀ (i j : Fin r), AnalyticOnNhd ℂ (fun q => C q i j) (Metric.ball 0 R)) →
      ∃ C₁,
        (∀ (i j : Fin r), AnalyticOnNhd ℂ (fun q => C₁ q i j) (Metric.ball 0 R)) ∧
          (∀ q ∈ Metric.ball 0 R, C q - C 0 = q • C₁ q) ∧
            ∃ ρ K, 0 < ρ ∧ ρ < R ∧ 0 ≤ K ∧ ∀ q ∈ Metric.ball 0 ρ, ∀ (i j : Fin r), ‖C q i j - C 0 i j‖ ≤ K * ‖q‖
ComplexGeometry.blockExponential : {r : ℕ} →
  Matrix (Fin r) (Fin r) ℂ → ℂ → (Fin r → ℂ) × (Fin r → ℂ) → (Fin r → ℂ) × (Fin r → ℂ)
ComplexGeometry.blockExponential_eq_exp : ∀ {r : ℕ} (B : Matrix (Fin r) (Fin r) ℂ) (s : ℂ)
  (v : ComplexGeometry.GraphComplex r),
  ComplexGeometry.blockExponential B s v = (NormedSpace.exp (s • ComplexGeometry.blockNilpotentOperator B)) v
ComplexGeometry.blockNilpotent : {r : ℕ} →
  Matrix (Fin r) (Fin r) ℂ → (Fin r → ℂ) × (Fin r → ℂ) → (Fin r → ℂ) × (Fin r → ℂ)
ComplexGeometry.blockNilpotentOperator : {r : ℕ} →
  Matrix (Fin r) (Fin r) ℂ → ComplexGeometry.GraphComplex r →L[ℂ] ComplexGeometry.GraphComplex r
ComplexGeometry.blockNilpotentOperator_apply : ∀ {r : ℕ} (B : Matrix (Fin r) (Fin r) ℂ)
  (v : ComplexGeometry.GraphComplex r),
  (ComplexGeometry.blockNilpotentOperator B) v = ComplexGeometry.blockNilpotent B v
ComplexGeometry.blockNilpotentOperator_square : ∀ {r : ℕ} (B : Matrix (Fin r) (Fin r) ℂ),
  ComplexGeometry.blockNilpotentOperator B ∘SL ComplexGeometry.blockNilpotentOperator B = 0
ComplexGeometry.blockPeriod : {r : ℕ} → Matrix (Fin r) (Fin r) ℂ → (Fin r → ℂ) × (Fin r → ℂ) → Fin r → ℂ
ComplexGeometry.blockPeriod_exp_kernel : ∀ {r : ℕ} (B C : Matrix (Fin r) (Fin r) ℂ) (s : ℂ),
  Submodule.map (↑(NormedSpace.exp (-s • ComplexGeometry.blockNilpotentOperator B)))
      (ComplexGeometry.originalGraphPlane (-s • B + C)) =
    ComplexGeometry.originalGraphPlane C
ComplexGeometry.blockPeriod_exponential : ∀ {r : ℕ} (B C : Matrix (Fin r) (Fin r) ℂ) (s : ℂ)
  (v : (Fin r → ℂ) × (Fin r → ℂ)),
  ComplexGeometry.blockPeriod (-s • B + C) (ComplexGeometry.blockExponential B s v) = ComplexGeometry.blockPeriod C v
ComplexGeometry.blockPeriod_kernel_graph : ∀ {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ),
  {v | ComplexGeometry.blockPeriod Z v = 0} = ↑(ComplexGeometry.originalGraphPlane Z) ∧
    ComplexGeometry.originalGraphPlane Z =
      Submodule.comap (↑↑(ComplexGeometry.graphBlockExchange r)) (ComplexGeometry.normalizedPlane r Z)
ComplexGeometry.blockPeriod_kernel_untwisted : ∀ {r : ℕ} (B C : Matrix (Fin r) (Fin r) ℂ) (s : ℂ),
  ComplexGeometry.blockExponential B (-s) '' {v | ComplexGeometry.blockPeriod (-s • B + C) v = 0} =
    {v | ComplexGeometry.blockPeriod C v = 0}
ComplexGeometry.boundaryPolynomial : {V : Type uV} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type uW} →
        [inst_2 : NormedAddCommGroup W] →
          [inst_3 : NormedSpace ℂ W] →
            {F : Type uF} →
              [inst_4 : NormedAddCommGroup F] →
                [inst_5 : NormedSpace ℂ F] →
                  {R : ComplexGeometry.RealForm V W} → ComplexGeometry.RealAffineGaugeData R → ℂ → W
ComplexGeometry.branchedCover_unique_based_lift : ∀ {X : Type uX} [inst : TopologicalSpace X] {Y : Type uY}
  [inst_1 : TopologicalSpace Y] {Z : Type uZ} [inst_2 : TopologicalSpace Z] (a : ComplexGeometry.Atlas ℂ X)
  (b : ComplexGeometry.Atlas ℂ Y) (c : ComplexGeometry.Atlas ℂ Z) (p : ComplexGeometry.CurveBranchedCover b c)
  (f : X → Z) [T2Space X] [T2Space Y] [T2Space Z] [SecondCountableTopology X] [SecondCountableTopology Y]
  [SecondCountableTopology Z] [ConnectedSpace X] [ConnectedSpace Y] [ConnectedSpace Z],
  ComplexGeometry.Hol a.charts c.charts f →
    IsClosed (f ⁻¹' p.branchValues) →
      DiscreteTopology ↑(f ⁻¹' p.branchValues) →
        (∀ (x : X),
            f x ∈ p.branchValues →
              ∀ (y : Y),
                p.map y = f x →
                  ∃ m r,
                    0 < m ∧
                      0 < r ∧
                        ComplexGeometry.curveMultiplicity a c f x = ↑m ∧
                          ComplexGeometry.curveMultiplicity b c p.map y = ↑r ∧ r ∣ m) →
          ∀ [SimplyConnectedSpace X] (x₀ : X),
            f x₀ ∉ p.branchValues →
              ∀ (y₀ : Y), p.map y₀ = f x₀ → ∃! g, ComplexGeometry.Hol a.charts b.charts g ∧ p.map ∘ g = f ∧ g x₀ = y₀
ComplexGeometry.centeredCurveChart_exists : ∀ {X : Type uX} [inst : TopologicalSpace X]
  (a : ComplexGeometry.Atlas ℂ X) (x : X), Nonempty (ComplexGeometry.CenteredCurveChart a x)
ComplexGeometry.coarse_projection : ∀ {S : Type v} [inst : TopologicalSpace S] [inst_1 : T2Space S]
  [inst_2 : SecondCountableTopology S] {G : Type u} [inst_3 : Group G] [inst_4 : MulAction G S]
  [inst_5 : ContinuousConstSMul G S] [inst_6 : ProperlyDiscontinuousSMul G S] (a : ComplexGeometry.Atlas ℂ S)
  (hG : ∀ (g : G), ComplexGeometry.Hol a.charts a.charts fun p => g • p) {X : Type w} [inst_7 : TopologicalSpace X]
  [inst_8 : MulAction G X] {H : Type uE} [inst_9 : NormedAddCommGroup H] [inst_10 : NormedSpace ℂ H]
  (c : ComplexGeometry.Atlas H X) (hX : ∀ (g : G), ComplexGeometry.Hol c.charts c.charts fun x => g • x) {Q : Type uB}
  [inst_11 : TopologicalSpace Q] (q : X → Q) (hq : IsQuotientCoveringMap q G) (p : X → S),
  ComplexGeometry.Hol c.charts a.charts p →
    (∀ (g : G) (x : X), p (g • x) = g • p x) →
      ∃ f,
        ComplexGeometry.Hol (ComplexGeometry.quotientAtlas c hq hX).charts
            (ComplexGeometry.surfaceQuotientAtlas a hG).charts f ∧
          ∀ (x : X), f (q x) = ⟦p x⟧
ComplexGeometry.compactTransporterFinite_iff : ∀ {G : Type uG} [inst : Group G] {X : Type uB}
  [inst_1 : TopologicalSpace X] [inst_2 : MulAction G X],
  ComplexGeometry.CompactTransporterFinite ↔ ProperlyDiscontinuousSMul G X
ComplexGeometry.completedPullbackEvaluation : {X : Type uX} →
  [inst : TopologicalSpace X] →
    {Y : Type uY} →
      [inst_1 : TopologicalSpace Y] →
        {Z : Type uZ} →
          [inst_2 : TopologicalSpace Z] →
            (a : ComplexGeometry.Atlas ℂ X) →
              (b : ComplexGeometry.Atlas ℂ Y) →
                (c : ComplexGeometry.Atlas ℂ Z) →
                  (p : ComplexGeometry.CurveBranchedCover b c) →
                    (f : X → Z) → ComplexGeometry.CompletedPullback a b c p f → Y
ComplexGeometry.completedPullbackEvaluation_germ : ∀ {X : Type uX} [inst : TopologicalSpace X] {Y : Type uY}
  [inst_1 : TopologicalSpace Y] {Z : Type uZ} [inst_2 : TopologicalSpace Z] (a : ComplexGeometry.Atlas ℂ X)
  (b : ComplexGeometry.Atlas ℂ Y) (c : ComplexGeometry.Atlas ℂ Z) (p : ComplexGeometry.CurveBranchedCover b c)
  (f : X → Z) (x : X) (g : ComplexGeometry.LiftGerm a b c p f x) (φ : X → Y),
  ↑g = ↑φ → ComplexGeometry.completedPullbackEvaluation a b c p f ⟨x, g⟩ = φ x
ComplexGeometry.completedPullbackProjection : {X : Type uX} →
  [inst : TopologicalSpace X] →
    {Y : Type uY} →
      [inst_1 : TopologicalSpace Y] →
        {Z : Type uZ} →
          [inst_2 : TopologicalSpace Z] →
            (a : ComplexGeometry.Atlas ℂ X) →
              (b : ComplexGeometry.Atlas ℂ Y) →
                (c : ComplexGeometry.Atlas ℂ Z) →
                  (p : ComplexGeometry.CurveBranchedCover b c) →
                    (f : X → Z) → ComplexGeometry.CompletedPullback a b c p f → X
ComplexGeometry.completedPullbackTopology : {X : Type uX} →
  [inst : TopologicalSpace X] →
    {Y : Type uY} →
      [inst_1 : TopologicalSpace Y] →
        {Z : Type uZ} →
          [inst_2 : TopologicalSpace Z] →
            (a : ComplexGeometry.Atlas ℂ X) →
              (b : ComplexGeometry.Atlas ℂ Y) →
                (c : ComplexGeometry.Atlas ℂ Z) →
                  (p : ComplexGeometry.CurveBranchedCover b c) →
                    (f : X → Z) → TopologicalSpace (ComplexGeometry.CompletedPullback a b c p f)
ComplexGeometry.completedPullback_regular_fibre : ∀ {X : Type uX} [inst : TopologicalSpace X] {Y : Type uY}
  [inst_1 : TopologicalSpace Y] {Z : Type uZ} [inst_2 : TopologicalSpace Z] (a : ComplexGeometry.Atlas ℂ X)
  (b : ComplexGeometry.Atlas ℂ Y) (c : ComplexGeometry.Atlas ℂ Z) (p : ComplexGeometry.CurveBranchedCover b c)
  (f : X → Z) [T2Space X] [T2Space Y] [T2Space Z] [SecondCountableTopology X] [SecondCountableTopology Y]
  [SecondCountableTopology Z] [ConnectedSpace X] [ConnectedSpace Y] [ConnectedSpace Z],
  ComplexGeometry.Hol a.charts c.charts f →
    IsClosed (f ⁻¹' p.branchValues) →
      DiscreteTopology ↑(f ⁻¹' p.branchValues) →
        (∀ (x : X),
            f x ∈ p.branchValues →
              ∀ (y : Y),
                p.map y = f x →
                  ∃ m r,
                    0 < m ∧
                      0 < r ∧
                        ComplexGeometry.curveMultiplicity a c f x = ↑m ∧
                          ComplexGeometry.curveMultiplicity b c p.map y = ↑r ∧ r ∣ m) →
          ∀ (x : X),
            f x ∉ p.branchValues →
              Function.Bijective fun g => ⟨ComplexGeometry.completedPullbackEvaluation a b c p f ⟨x, g⟩, ⋯⟩
ComplexGeometry.completedPullback_unbranched : ∀ {X : Type uX} [inst : TopologicalSpace X] {Y : Type uY}
  [inst_1 : TopologicalSpace Y] {Z : Type uZ} [inst_2 : TopologicalSpace Z] (a : ComplexGeometry.Atlas ℂ X)
  (b : ComplexGeometry.Atlas ℂ Y) (c : ComplexGeometry.Atlas ℂ Z) (p : ComplexGeometry.CurveBranchedCover b c)
  (f : X → Z) [T2Space X] [T2Space Y] [T2Space Z] [SecondCountableTopology X] [SecondCountableTopology Y]
  [SecondCountableTopology Z] [ConnectedSpace X] [ConnectedSpace Y] [ConnectedSpace Z],
  ComplexGeometry.Hol a.charts c.charts f →
    IsClosed (f ⁻¹' p.branchValues) →
      DiscreteTopology ↑(f ⁻¹' p.branchValues) →
        (∀ (x : X),
            f x ∈ p.branchValues →
              ∀ (y : Y),
                p.map y = f x →
                  ∃ m r,
                    0 < m ∧
                      0 < r ∧
                        ComplexGeometry.curveMultiplicity a c f x = ↑m ∧
                          ComplexGeometry.curveMultiplicity b c p.map y = ↑r ∧ r ∣ m) →
          IsCoveringMap (ComplexGeometry.completedPullbackProjection a b c p f) ∧
            Function.Surjective (ComplexGeometry.completedPullbackProjection a b c p f) ∧
              T2Space (ComplexGeometry.CompletedPullback a b c p f) ∧
                ∃ d,
                  ComplexGeometry.Hol d.charts a.charts (ComplexGeometry.completedPullbackProjection a b c p f) ∧
                    ComplexGeometry.Hol d.charts b.charts (ComplexGeometry.completedPullbackEvaluation a b c p f) ∧
                      p.map ∘ ComplexGeometry.completedPullbackEvaluation a b c p f =
                        f ∘ ComplexGeometry.completedPullbackProjection a b c p f
ComplexGeometry.complexCharts : ChartedSpace ℂ ℂ
ComplexGeometry.complex_differentiable_iff : ∀ {E : Type uE} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  {F : Type uF} [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℂ F] {f : E → F} {x : E},
  DifferentiableAt ℝ f x → (DifferentiableAt ℂ f x ↔ ∃ A, ContinuousLinearMap.restrictScalars ℝ A = fderiv ℝ f x)
ComplexGeometry.complexify : {V : Type uV} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type uW} →
        [inst_2 : NormedAddCommGroup W] →
          [inst_3 : NormedSpace ℂ W] →
            {V' : Type w} →
              [inst_4 : NormedAddCommGroup V'] →
                [inst_5 : NormedSpace ℝ V'] →
                  {W' : Type uW} →
                    [inst_6 : NormedAddCommGroup W'] →
                      [inst_7 : NormedSpace ℂ W'] →
                        ComplexGeometry.RealForm V W → ComplexGeometry.RealForm V' W' → (V →L[ℝ] V') → W →L[ℂ] W'
ComplexGeometry.complexify_apply : ∀ {V : Type uV} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_2 : NormedAddCommGroup W] [inst_3 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {V' : Type w} [inst_4 : NormedAddCommGroup V'] [inst_5 : NormedSpace ℝ V']
  [FiniteDimensional ℝ V'] {W' : Type uW} [inst_7 : NormedAddCommGroup W'] [inst_8 : NormedSpace ℂ W']
  [FiniteDimensional ℂ W'] {R : ComplexGeometry.RealForm V W} {R' : ComplexGeometry.RealForm V' W'} (A : V →L[ℝ] V')
  (w : W), (ComplexGeometry.complexify R R' A) w = R'.embed (A (R.re w)) + Complex.I • R'.embed (A (R.im w))
ComplexGeometry.complexify_embed : ∀ {V : Type uV} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_2 : NormedAddCommGroup W] [inst_3 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {V' : Type w} [inst_4 : NormedAddCommGroup V'] [inst_5 : NormedSpace ℝ V']
  [FiniteDimensional ℝ V'] {W' : Type uW} [inst_7 : NormedAddCommGroup W'] [inst_8 : NormedSpace ℂ W']
  [FiniteDimensional ℂ W'] {R : ComplexGeometry.RealForm V W} {R' : ComplexGeometry.RealForm V' W'} (A : V →L[ℝ] V')
  (v : V), (ComplexGeometry.complexify R R' A) (R.embed v) = R'.embed (A v)
ComplexGeometry.conjugate : {V : Type uV} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type uW} →
        [inst_2 : NormedAddCommGroup W] →
          [inst_3 : NormedSpace ℂ W] → ComplexGeometry.RealForm V W → Submodule ℂ W → Submodule ℂ W
ComplexGeometry.constantAffineHomeomorph : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {a : ComplexGeometry.Atlas E B} →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] → ComplexGeometry.ConstantAffineAction a V G → G → B × V ≃ₜ B × V
ComplexGeometry.constantAffineMk : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {a : ComplexGeometry.Atlas E B} →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] →
                        (D : ComplexGeometry.ConstantAffineAction a V G) →
                          B × V → ComplexGeometry.ConstantAffineQuotient D
ComplexGeometry.constantAffineQuotientAtlas : {B : Type uB} →
  [inst : TopologicalSpace B] →
    [T2Space B] →
      [LocallyCompactSpace B] →
        [SecondCountableTopology B] →
          {E : Type uE} →
            [inst_4 : NormedAddCommGroup E] →
              [inst_5 : NormedSpace ℂ E] →
                [FiniteDimensional ℂ E] →
                  {V : Type uV} →
                    [inst_7 : NormedAddCommGroup V] →
                      [inst_8 : NormedSpace ℝ V] →
                        [FiniteDimensional ℝ V] →
                          {W : Type uW} →
                            [inst_10 : NormedAddCommGroup W] →
                              [inst_11 : NormedSpace ℂ W] →
                                [FiniteDimensional ℂ W] →
                                  {F : Type uF} →
                                    [inst_13 : NormedAddCommGroup F] →
                                      [inst_14 : NormedSpace ℂ F] →
                                        [FiniteDimensional ℂ F] →
                                          {a : ComplexGeometry.Atlas E B} →
                                            {R : ComplexGeometry.RealForm V W} →
                                              {G : Type uG} →
                                                [inst_16 : Group G] →
                                                  [inst_17 : MulAction G B] →
                                                    (D : ComplexGeometry.ConstantAffineAction a V G) →
                                                      IsCancelSMul G (B × V) →
                                                        ProperlyDiscontinuousSMul G (B × V) →
                                                          (P : ComplexGeometry.HolomorphicPeriodFamily F a R) →
                                                            (∀ (g : G),
                                                                ComplexGeometry.Covariant P P (fun b => g • b)
                                                                  ↑(D.linear g)) →
                                                              ComplexGeometry.Atlas (E × F)
                                                                (ComplexGeometry.ConstantAffineQuotient D)
ComplexGeometry.constantAffineQuotientAtlas_descent : ∀ {B : Type uB} [inst : TopologicalSpace B]
  [inst_1 : T2Space B] [inst_2 : LocallyCompactSpace B] [inst_3 : SecondCountableTopology B] {E : Type uE}
  [inst_4 : NormedAddCommGroup E] [inst_5 : NormedSpace ℂ E] [inst_6 : FiniteDimensional ℂ E] {V : Type uV}
  [inst_7 : NormedAddCommGroup V] [inst_8 : NormedSpace ℝ V] [inst_9 : FiniteDimensional ℝ V] {W : Type uW}
  [inst_10 : NormedAddCommGroup W] [inst_11 : NormedSpace ℂ W] [inst_12 : FiniteDimensional ℂ W] {F : Type uF}
  [inst_13 : NormedAddCommGroup F] [inst_14 : NormedSpace ℂ F] [inst_15 : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} {G : Type uG} [inst_16 : Group G]
  [inst_17 : MulAction G B] (D : ComplexGeometry.ConstantAffineAction a V G) (totalFree : IsCancelSMul G (B × V))
  (totalProper : ProperlyDiscontinuousSMul G (B × V)) (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (hP : ∀ (g : G), ComplexGeometry.Covariant P P (fun b => g • b) ↑(D.linear g)) {Y : Type uY}
  [inst_18 : TopologicalSpace Y] {H : Type uH} [inst_19 : NormedAddCommGroup H] [inst_20 : NormedSpace ℂ H]
  (b : ComplexGeometry.Atlas H Y) (f : B → Y),
  ComplexGeometry.Hol a.charts b.charts f →
    (∀ (g : G) (z : B), f (g • z) = f z) →
      ∃! fbar,
        ComplexGeometry.Hol (ComplexGeometry.constantAffineQuotientAtlas D totalFree totalProper P hP).charts b.charts
            fbar ∧
          ∀ (z : B) (x : V), fbar (ComplexGeometry.constantAffineMk D (z, x)) = f z
ComplexGeometry.constantAffineQuotientAtlas_projection : ∀ {B : Type uB} [inst : TopologicalSpace B]
  [inst_1 : T2Space B] [inst_2 : LocallyCompactSpace B] [inst_3 : SecondCountableTopology B] {E : Type uE}
  [inst_4 : NormedAddCommGroup E] [inst_5 : NormedSpace ℂ E] [inst_6 : FiniteDimensional ℂ E] {V : Type uV}
  [inst_7 : NormedAddCommGroup V] [inst_8 : NormedSpace ℝ V] [inst_9 : FiniteDimensional ℝ V] {W : Type uW}
  [inst_10 : NormedAddCommGroup W] [inst_11 : NormedSpace ℂ W] [inst_12 : FiniteDimensional ℂ W] {F : Type uF}
  [inst_13 : NormedAddCommGroup F] [inst_14 : NormedSpace ℂ F] [inst_15 : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} {G : Type uG} [inst_16 : Group G]
  [inst_17 : MulAction G B] (D : ComplexGeometry.ConstantAffineAction a V G) (totalFree : IsCancelSMul G (B × V))
  (totalProper : ProperlyDiscontinuousSMul G (B × V)) (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (hP : ∀ (g : G), ComplexGeometry.Covariant P P (fun b => g • b) ↑(D.linear g)),
  ComplexGeometry.Hol (ComplexGeometry.vectorAtlas P).charts
    (ComplexGeometry.constantAffineQuotientAtlas D totalFree totalProper P hP).charts
    (ComplexGeometry.constantAffineMk D)
ComplexGeometry.constantAffineQuotientAtlas_smooth : ∀ {B : Type uB} [inst : TopologicalSpace B] [inst_1 : T2Space B]
  [inst_2 : LocallyCompactSpace B] [inst_3 : SecondCountableTopology B] {E : Type uE} [inst_4 : NormedAddCommGroup E]
  [inst_5 : NormedSpace ℂ E] [inst_6 : FiniteDimensional ℂ E] {V : Type uV} [inst_7 : NormedAddCommGroup V]
  [inst_8 : NormedSpace ℝ V] [inst_9 : FiniteDimensional ℝ V] {W : Type uW} [inst_10 : NormedAddCommGroup W]
  [inst_11 : NormedSpace ℂ W] [inst_12 : FiniteDimensional ℂ W] {F : Type uF} [inst_13 : NormedAddCommGroup F]
  [inst_14 : NormedSpace ℂ F] [inst_15 : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B}
  {R : ComplexGeometry.RealForm V W} {G : Type uG} [inst_16 : Group G] [inst_17 : MulAction G B]
  (D : ComplexGeometry.ConstantAffineAction a V G) (totalFree : IsCancelSMul G (B × V))
  (totalProper : ProperlyDiscontinuousSMul G (B × V)) (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (hP : ∀ (g : G), ComplexGeometry.Covariant P P (fun b => g • b) ↑(D.linear g))
  (c : ChartedSpace (E × V) (ComplexGeometry.ConstantAffineQuotient D)),
  IsLocalDiffeomorph (modelWithCornersSelf ℝ (E × V)) (modelWithCornersSelf ℝ (E × V)) (↑⊤)
      (ComplexGeometry.constantAffineMk D) →
    ComplexGeometry.Smooth (ComplexGeometry.constantAffineQuotientAtlas D totalFree totalProper P hP).charts c id ∧
      ComplexGeometry.Smooth c (ComplexGeometry.constantAffineQuotientAtlas D totalFree totalProper P hP).charts id
ComplexGeometry.constantAffineQuotientTopology : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {a : ComplexGeometry.Atlas E B} →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] →
                        (D : ComplexGeometry.ConstantAffineAction a V G) →
                          TopologicalSpace (ComplexGeometry.ConstantAffineQuotient D)
ComplexGeometry.constantAffineQuotient_topology : ∀ {B : Type uB} [inst : TopologicalSpace B] [T2Space B]
  [LocallyCompactSpace B] [SecondCountableTopology B] {E : Type uE} [inst_4 : NormedAddCommGroup E]
  [inst_5 : NormedSpace ℂ E] [FiniteDimensional ℂ E] {V : Type uV} [inst_7 : NormedAddCommGroup V]
  [inst_8 : NormedSpace ℝ V] [FiniteDimensional ℝ V] {a : ComplexGeometry.Atlas E B} {G : Type uG} [inst_10 : Group G]
  [inst_11 : MulAction G B] (D : ComplexGeometry.ConstantAffineAction a V G),
  IsCancelSMul G (B × V) →
    ProperlyDiscontinuousSMul G (B × V) →
      IsQuotientCoveringMap (ComplexGeometry.constantAffineMk D) G ∧
        T2Space (ComplexGeometry.ConstantAffineQuotient D) ∧
          SecondCountableTopology (ComplexGeometry.ConstantAffineQuotient D)
ComplexGeometry.constantAffine_biholomorphic : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [inst_3 : FiniteDimensional ℂ E] {V : Type uV}
  [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace ℝ V] [inst_6 : FiniteDimensional ℝ V] {W : Type uW}
  [inst_7 : NormedAddCommGroup W] [inst_8 : NormedSpace ℂ W] [inst_9 : FiniteDimensional ℂ W] {F : Type uF}
  [inst_10 : NormedAddCommGroup F] [inst_11 : NormedSpace ℂ F] [inst_12 : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} {G : Type uG} [inst_13 : Group G]
  [inst_14 : MulAction G B] (D : ComplexGeometry.ConstantAffineAction a V G)
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R),
  (∀ (g : G), ComplexGeometry.Covariant P P (fun b => g • b) ↑(D.linear g)) →
    ∀ (g : G),
      ComplexGeometry.Bihol (ComplexGeometry.vectorAtlas P).charts (ComplexGeometry.vectorAtlas P).charts
        (ComplexGeometry.constantAffineHomeomorph D g)
ComplexGeometry.constantAffine_constant_section : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [FiniteDimensional ℂ E] {V : Type uV}
  [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : Type uW}
  [inst_7 : NormedAddCommGroup W] [inst_8 : NormedSpace ℂ W] [FiniteDimensional ℂ W] {F : Type uF}
  [inst_10 : NormedAddCommGroup F] [inst_11 : NormedSpace ℂ F] [FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B}
  {R : ComplexGeometry.RealForm V W} {G : Type uG} [inst_13 : Group G] [inst_14 : MulAction G B]
  (D : ComplexGeometry.ConstantAffineAction a V G) (P : ComplexGeometry.HolomorphicPeriodFamily F a R) (g : G),
  ComplexGeometry.HolomorphicAffineSection P (fun b => g • b) fun x => D.shift g
ComplexGeometry.constantAffine_frame_equation : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [FiniteDimensional ℂ E] {V : Type uV}
  [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : Type uW}
  [inst_7 : NormedAddCommGroup W] [inst_8 : NormedSpace ℂ W] [FiniteDimensional ℂ W] {F : Type uF}
  [inst_10 : NormedAddCommGroup F] [inst_11 : NormedSpace ℂ F] [FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B}
  {R : ComplexGeometry.RealForm V W} {G : Type uG} [inst_13 : Group G] [inst_14 : MulAction G B]
  (D : ComplexGeometry.ConstantAffineAction a V G) (P : ComplexGeometry.HolomorphicPeriodFamily F a R),
  (∀ (g : G), ComplexGeometry.Covariant P P (fun b => g • b) ↑(D.linear g)) →
    ∀ (g : G) (Q Q' : ComplexGeometry.QuotientFrame P),
      ∃ C,
        ComplexGeometry.HolOn a.charts inferInstance C (↑Q.domain ∩ (fun b => g • b) ⁻¹' ↑Q'.domain) ∧
          ∀ b ∈ ↑Q.domain ∩ (fun b => g • b) ⁻¹' ↑Q'.domain,
            Function.Bijective ⇑(C b) ∧
              (∀ (w : W),
                  (Q'.matrix (g • b)) ((ComplexGeometry.complexify R R ↑(D.linear g)) w) = (C b) ((Q.matrix b) w)) ∧
                ∀ (x : V),
                  (Q'.matrix (g • b)) (R.embed ((D.linear g) x + D.shift g)) =
                    (C b) ((Q.matrix b) (R.embed x)) + (Q'.matrix (g • b)) (R.embed (D.shift g))
ComplexGeometry.constantAffine_holomorphic : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [inst_3 : FiniteDimensional ℂ E] {V : Type uV}
  [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace ℝ V] [inst_6 : FiniteDimensional ℝ V] {W : Type uW}
  [inst_7 : NormedAddCommGroup W] [inst_8 : NormedSpace ℂ W] [inst_9 : FiniteDimensional ℂ W] {F : Type uF}
  [inst_10 : NormedAddCommGroup F] [inst_11 : NormedSpace ℂ F] [inst_12 : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} {G : Type uG} [inst_13 : Group G]
  [inst_14 : MulAction G B] (D : ComplexGeometry.ConstantAffineAction a V G)
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R),
  (∀ (g : G), ComplexGeometry.Covariant P P (fun b => g • b) ↑(D.linear g)) →
    ∀ (g : G),
      ComplexGeometry.Hol (ComplexGeometry.vectorAtlas P).charts (ComplexGeometry.vectorAtlas P).charts fun p => g • p
ComplexGeometry.constant_section_coordinates : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type uV}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type uF}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (Q : ComplexGeometry.QuotientFrame P) (x : V),
  ComplexGeometry.HolOn a.charts inferInstance (fun b => (Q.matrix b) (R.embed x)) ↑Q.domain
ComplexGeometry.constant_translation : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type uV}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type uF}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (x : V),
  (ComplexGeometry.Hol (ComplexGeometry.vectorAtlas P).charts (ComplexGeometry.vectorAtlas P).charts fun p =>
      (p.1, p.2 + x)) ∧
    ComplexGeometry.Hol (ComplexGeometry.vectorAtlas P).charts (ComplexGeometry.vectorAtlas P).charts fun p =>
      (p.1, p.2 - x)
ComplexGeometry.constant_translation_coordinates : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type uV}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type uF}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (Q : ComplexGeometry.QuotientFrame P) (b : B) (x t : V),
  (Q.matrix b) (R.embed (x + t)) = (Q.matrix b) (R.embed x) + (Q.matrix b) (R.embed t)
ComplexGeometry.contDiffAt_chartRep_of_contMDiffAt_hol : ∀ {X : Type u} [inst : NormedAddCommGroup X]
  [inst_1 : NormedSpace ℂ X] {Y : Type v} [inst_2 : NormedAddCommGroup Y] [inst_3 : NormedSpace ℂ Y] {M : Type w}
  [inst_4 : TopologicalSpace M] [inst_5 : ChartedSpace X M] {N : Type uB} [inst_6 : TopologicalSpace N]
  [inst_7 : ChartedSpace Y N] {f : M → N} {x : M},
  ContMDiffAt (modelWithCornersSelf ℂ X) (modelWithCornersSelf ℂ Y) 1 f x →
    ContDiffAt ℂ 1 (↑(chartAt Y (f x)) ∘ f ∘ ↑(chartAt X x).symm) (↑(chartAt X x) x)
ComplexGeometry.correctedChartAction : {r : ℕ} →
  {ι : Type uI} →
    (fan : ComplexGeometry.SmoothFan (r + 1) ι) →
      (hfan : ComplexGeometry.HeightOneFan fan) →
        (B : Matrix (Fin r) (Fin r) ℤ) →
          (S : ComplexGeometry.ShearInvariantFan fan B) →
            (ρ : ℝ) →
              ComplexGeometry.HolomorphicUnitCocycle r ρ →
                (ell : Fin r → ℤ) →
                  (i : ι) →
                    (p : (fan.cone i).characterPoint) →
                      ‖ComplexGeometry.toricHeight fan hfan (ComplexGeometry.toricChartMap fan i p)‖ < ρ →
                        (fan.cone ((S.permutation (Multiplicative.ofAdd ell)) i)).characterPoint
ComplexGeometry.correctedChartAction_character : ∀ {r : ℕ} {ι : Type uI} (fan : ComplexGeometry.SmoothFan (r + 1) ι)
  (hfan : ComplexGeometry.HeightOneFan fan) (B : Matrix (Fin r) (Fin r) ℤ) (S : ComplexGeometry.ShearInvariantFan fan B)
  (ρ : ℝ) (U : ComplexGeometry.HolomorphicUnitCocycle r ρ) (ell : Fin r → ℤ) (i : ι) (p : (fan.cone i).characterPoint)
  (hp : ‖ComplexGeometry.toricHeight fan hfan (ComplexGeometry.toricChartMap fan i p)‖ < ρ)
  (m : ↥(fan.cone ((S.permutation (Multiplicative.ofAdd ell)) i)).characterMonoid),
  (ComplexGeometry.correctedChartAction fan hfan B S ρ U ell i p hp) (Multiplicative.ofAdd m) =
    (∏ j,
        U.value ell (ComplexGeometry.toricHeight fan hfan (ComplexGeometry.toricChartMap fan i p)) j ^ ↑m j.castSucc) *
      p (Multiplicative.ofAdd ⟨ComplexGeometry.shearCharacter B ell ↑m, ⋯⟩)
ComplexGeometry.correctedChartAction_overlap : ∀ {r : ℕ} {ι : Type uI} (fan : ComplexGeometry.SmoothFan (r + 1) ι)
  (hfan : ComplexGeometry.HeightOneFan fan) (B : Matrix (Fin r) (Fin r) ℤ) (S : ComplexGeometry.ShearInvariantFan fan B)
  (ρ : ℝ) (U : ComplexGeometry.HolomorphicUnitCocycle r ρ) (ell : Fin r → ℤ) (i j : ι) (p : (fan.cone i).characterPoint)
  (q : (fan.cone j).characterPoint)
  (hp : ‖ComplexGeometry.toricHeight fan hfan (ComplexGeometry.toricChartMap fan i p)‖ < ρ)
  (hq : ‖ComplexGeometry.toricHeight fan hfan (ComplexGeometry.toricChartMap fan j q)‖ < ρ),
  ComplexGeometry.toricChartMap fan i p = ComplexGeometry.toricChartMap fan j q →
    ComplexGeometry.toricChartMap fan ((S.permutation (Multiplicative.ofAdd ell)) i)
        (ComplexGeometry.correctedChartAction fan hfan B S ρ U ell i p hp) =
      ComplexGeometry.toricChartMap fan ((S.permutation (Multiplicative.ofAdd ell)) j)
        (ComplexGeometry.correctedChartAction fan hfan B S ρ U ell j q hq)
ComplexGeometry.correctedToricAction : {r : ℕ} →
  {ι : Type uI} →
    (fan : ComplexGeometry.SmoothFan (r + 1) ι) →
      (hfan : ComplexGeometry.HeightOneFan fan) →
        (B : Matrix (Fin r) (Fin r) ℤ) →
          ComplexGeometry.ShearInvariantFan fan B →
            (ρ : ℝ) →
              ComplexGeometry.HolomorphicUnitCocycle r ρ →
                (Fin r → ℤ) → ComplexGeometry.ToricTube fan hfan ρ ≃ₜ ComplexGeometry.ToricTube fan hfan ρ
ComplexGeometry.correctedToricAction_biholomorphic : ∀ {r : ℕ} {ι : Type uI}
  (fan : ComplexGeometry.SmoothFan (r + 1) ι) (hfan : ComplexGeometry.HeightOneFan fan) (B : Matrix (Fin r) (Fin r) ℤ)
  (S : ComplexGeometry.ShearInvariantFan fan B) (ρ : ℝ) (U : ComplexGeometry.HolomorphicUnitCocycle r ρ)
  (ell : Fin r → ℤ),
  ComplexGeometry.Bihol (ComplexGeometry.toricTubeAtlas fan hfan ρ).charts
    (ComplexGeometry.toricTubeAtlas fan hfan ρ).charts (ComplexGeometry.correctedToricAction fan hfan B S ρ U ell)
ComplexGeometry.correctedToricAction_chart : ∀ {r : ℕ} {ι : Type uI} (fan : ComplexGeometry.SmoothFan (r + 1) ι)
  (hfan : ComplexGeometry.HeightOneFan fan) (B : Matrix (Fin r) (Fin r) ℤ) (S : ComplexGeometry.ShearInvariantFan fan B)
  (ρ : ℝ) (U : ComplexGeometry.HolomorphicUnitCocycle r ρ) (ell : Fin r → ℤ) (i : ι) (p : (fan.cone i).characterPoint)
  (hp : ‖ComplexGeometry.toricHeight fan hfan (ComplexGeometry.toricChartMap fan i p)‖ < ρ),
  ↑((ComplexGeometry.correctedToricAction fan hfan B S ρ U ell) ⟨ComplexGeometry.toricChartMap fan i p, hp⟩) =
    ComplexGeometry.toricChartMap fan ((S.permutation (Multiplicative.ofAdd ell)) i)
      (ComplexGeometry.correctedChartAction fan hfan B S ρ U ell i p hp)
ComplexGeometry.correctedToricAction_laws : ∀ {r : ℕ} {ι : Type uI} (fan : ComplexGeometry.SmoothFan (r + 1) ι)
  (hfan : ComplexGeometry.HeightOneFan fan) (B : Matrix (Fin r) (Fin r) ℤ) (S : ComplexGeometry.ShearInvariantFan fan B)
  (ρ : ℝ) (U : ComplexGeometry.HolomorphicUnitCocycle r ρ) (ell μ : Fin r → ℤ)
  (x : ComplexGeometry.ToricTube fan hfan ρ),
  (ComplexGeometry.correctedToricAction fan hfan B S ρ U 0) x = x ∧
    (ComplexGeometry.correctedToricAction fan hfan B S ρ U (ell + μ)) x =
        (ComplexGeometry.correctedToricAction fan hfan B S ρ U ell)
          ((ComplexGeometry.correctedToricAction fan hfan B S ρ U μ) x) ∧
      (ComplexGeometry.correctedToricAction fan hfan B S ρ U ell).symm x =
          (ComplexGeometry.correctedToricAction fan hfan B S ρ U (-ell)) x ∧
        ComplexGeometry.toricHeight fan hfan ↑((ComplexGeometry.correctedToricAction fan hfan B S ρ U ell) x) =
          ComplexGeometry.toricHeight fan hfan ↑x
ComplexGeometry.covariance_iff_intertwines : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type uV}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type uF}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F] {B' : Type u}
  [inst_9 : TopologicalSpace B'] {E' : Type v} [inst_10 : NormedAddCommGroup E'] [inst_11 : NormedSpace ℂ E']
  [FiniteDimensional ℂ E'] {V' : Type w} [inst_13 : NormedAddCommGroup V'] [inst_14 : NormedSpace ℝ V']
  [inst_15 : FiniteDimensional ℝ V'] {W' : Type uW} [inst_16 : NormedAddCommGroup W'] [inst_17 : NormedSpace ℂ W']
  [inst_18 : FiniteDimensional ℂ W'] {F' : Type uF} [inst_19 : NormedAddCommGroup F'] [inst_20 : NormedSpace ℂ F']
  [FiniteDimensional ℂ F'] {a : ComplexGeometry.Atlas E B} {a' : ComplexGeometry.Atlas E' B'}
  {R : ComplexGeometry.RealForm V W} {R' : ComplexGeometry.RealForm V' W'}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R) (P' : ComplexGeometry.HolomorphicPeriodFamily F' a' R')
  (h : B → B') (A : V ≃L[ℝ] V'),
  ComplexGeometry.Covariant P P' h ↑A ↔
    ∀ (b : B) (x : V), A ((ComplexGeometry.fibreJ P b) x) = (ComplexGeometry.fibreJ P' (h b)) (A x)
ComplexGeometry.curveLocalFunction : {X : Type uX} →
  [inst : TopologicalSpace X] → ComplexGeometry.Atlas ℂ X → (X → ℂ) → X → ℂ → ℂ
ComplexGeometry.curveMeromorphicOrder : {X : Type uX} →
  [inst : TopologicalSpace X] → ComplexGeometry.Atlas ℂ X → (X → ℂ) → X → WithTop ℤ
ComplexGeometry.curveMeromorphicOrder_chart : ∀ {X : Type uX} [inst : TopologicalSpace X]
  (a : ComplexGeometry.Atlas ℂ X) (f : X → ℂ),
  ComplexGeometry.CurveMeromorphic a f →
    ∀ (x : X) (c : ComplexGeometry.CenteredCurveChart a x),
      ComplexGeometry.curveMeromorphicOrder a f x = meromorphicOrderAt (f ∘ ↑c.chart.symm) 0
ComplexGeometry.curveMeromorphic_coordinate_independent : ∀ {X : Type uX} [inst : TopologicalSpace X] [T2Space X]
  [SecondCountableTopology X] [ConnectedSpace X] (a : ComplexGeometry.Atlas ℂ X) (f : X → ℂ) (x : X)
  (c d : ComplexGeometry.CenteredCurveChart a x),
  MeromorphicNFAt (f ∘ ↑c.chart.symm) 0 ↔ MeromorphicNFAt (f ∘ ↑d.chart.symm) 0
ComplexGeometry.curveMeromorphic_finite_order : ∀ {X : Type uX} [inst : TopologicalSpace X] [T2Space X]
  [SecondCountableTopology X] [ConnectedSpace X] (a : ComplexGeometry.Atlas ℂ X) (f : X → ℂ),
  ComplexGeometry.CurveMeromorphic a f → (∃ x, f x ≠ 0) → ∀ (x : X), ComplexGeometry.curveMeromorphicOrder a f x ≠ ⊤
ComplexGeometry.curveMeromorphic_holomorphic_iff : ∀ {X : Type uX} [inst : TopologicalSpace X] [T2Space X]
  [SecondCountableTopology X] [ConnectedSpace X] (a : ComplexGeometry.Atlas ℂ X) (f : X → ℂ),
  ComplexGeometry.CurveMeromorphic a f →
    (ComplexGeometry.Hol a.charts ComplexGeometry.complexCharts f ↔
      ∀ (x : X), 0 ≤ ComplexGeometry.curveMeromorphicOrder a f x)
ComplexGeometry.curveMeromorphic_root : ∀ {X : Type uX} [inst : TopologicalSpace X] [T2Space X]
  [SecondCountableTopology X] [ConnectedSpace X] (a : ComplexGeometry.Atlas ℂ X) [SimplyConnectedSpace X] (r : ℕ),
  0 < r →
    ∀ (f : X → ℂ),
      ComplexGeometry.CurveMeromorphic a f →
        (∃ x, f x ≠ 0) →
          (∀ (x : X), ∃ n, ComplexGeometry.curveMeromorphicOrder a f x = ↑↑r * ↑n) →
            ∃ g,
              ComplexGeometry.CurveMeromorphic a g ∧
                (∀ (x : X), g x ^ r = f x) ∧
                  (∀ (x : X),
                      ↑r * ComplexGeometry.curveMeromorphicOrder a g x = ComplexGeometry.curveMeromorphicOrder a f x) ∧
                    ∀ (h : X → ℂ),
                      ComplexGeometry.CurveMeromorphic a h →
                        (∀ (x : X), h x ^ r = f x) → ∃ ζ, ζ ^ r = 1 ∧ ∀ (x : X), h x = ζ * g x
ComplexGeometry.curveMeromorphic_root_based_unique : ∀ {X : Type uX} [inst : TopologicalSpace X] [T2Space X]
  [SecondCountableTopology X] [ConnectedSpace X] (a : ComplexGeometry.Atlas ℂ X) (r : ℕ),
  0 < r →
    ∀ (f g h : X → ℂ),
      ComplexGeometry.CurveMeromorphic a g →
        ComplexGeometry.CurveMeromorphic a h →
          (∀ (x : X), g x ^ r = f x) → (∀ (x : X), h x ^ r = f x) → ∀ (x₀ : X), f x₀ ≠ 0 → g x₀ = h x₀ → g = h
ComplexGeometry.curveMultiplicity : {X : Type uX} →
  [inst : TopologicalSpace X] →
    ComplexGeometry.Atlas ℂ X →
      {Y : Type uY} → [inst : TopologicalSpace Y] → ComplexGeometry.Atlas ℂ Y → (X → Y) → X → ℕ∞
ComplexGeometry.cuspExpPoint : {r : ℕ} →
  (D : ComplexGeometry.CuspPeriodData r) →
    ↥(ComplexGeometry.LogStrip (ComplexGeometry.cuspHeight D)) × (Fin r → ℂ) → ↥(ComplexGeometry.ToricOpen r D.radius)
ComplexGeometry.cuspExponentiation : {r : ℕ} →
  (D : ComplexGeometry.CuspPeriodData r) → ComplexGeometry.CuspLogQuotient D ≃ₜ ComplexGeometry.CuspToricQuotient D
ComplexGeometry.cuspExponentiation_biholomorphic : ∀ {r : ℕ} (D : ComplexGeometry.CuspPeriodData r),
  ComplexGeometry.Bihol (ComplexGeometry.cuspLogAtlas D).charts (ComplexGeometry.cuspToricAtlas D).charts
    (ComplexGeometry.cuspExponentiation D)
ComplexGeometry.cuspExponentiation_log_inverse : ∀ {r : ℕ} (D : ComplexGeometry.CuspPeriodData r)
  (p : ↥(ComplexGeometry.ToricOpen r D.radius)) (s : ↥(ComplexGeometry.LogStrip (ComplexGeometry.cuspHeight D)))
  (v : Fin r → ℂ),
  Complex.exp (2 * ↑Real.pi * Complex.I * ↑s) = (↑p).2 →
    (∀ (j : Fin r), Complex.exp (2 * ↑Real.pi * Complex.I * v j) = (↑p).1 j) →
      (ComplexGeometry.cuspExponentiation D).symm (ComplexGeometry.cuspToricMk D p) = ComplexGeometry.cuspLogMk D (s, v)
ComplexGeometry.cuspExponentiation_mk : ∀ {r : ℕ} (D : ComplexGeometry.CuspPeriodData r)
  (p : ↥(ComplexGeometry.LogStrip (ComplexGeometry.cuspHeight D)) × (Fin r → ℂ)),
  (ComplexGeometry.cuspExponentiation D) (ComplexGeometry.cuspLogMk D p) =
    ComplexGeometry.cuspToricMk D (ComplexGeometry.cuspExpPoint D p)
ComplexGeometry.cuspGraphMatrix : {r : ℕ} → ComplexGeometry.CuspPeriodData r → ℂ → Matrix (Fin r) (Fin r) ℂ
ComplexGeometry.cuspHeight : {r : ℕ} → ComplexGeometry.CuspPeriodData r → ℝ
ComplexGeometry.cuspLogAtlas : {r : ℕ} →
  (D : ComplexGeometry.CuspPeriodData r) → ComplexGeometry.Atlas (ℂ × (Fin r → ℂ)) (ComplexGeometry.CuspLogQuotient D)
ComplexGeometry.cuspLogMk : {r : ℕ} →
  (D : ComplexGeometry.CuspPeriodData r) →
    ↥(ComplexGeometry.LogStrip (ComplexGeometry.cuspHeight D)) × (Fin r → ℂ) → ComplexGeometry.CuspLogQuotient D
ComplexGeometry.cuspLogMk_localBiholomorphic : ∀ {r : ℕ} (D : ComplexGeometry.CuspPeriodData r),
  IsLocalDiffeomorph (modelWithCornersSelf ℂ (ℂ × (Fin r → ℂ))) (modelWithCornersSelf ℂ (ℂ × (Fin r → ℂ))) 1
    (ComplexGeometry.cuspLogMk D)
ComplexGeometry.cuspLogQuotientTopology : {r : ℕ} →
  (D : ComplexGeometry.CuspPeriodData r) → TopologicalSpace (ComplexGeometry.CuspLogQuotient D)
ComplexGeometry.cuspLogRelation : {r : ℕ} →
  (D : ComplexGeometry.CuspPeriodData r) →
    Setoid (↥(ComplexGeometry.LogStrip (ComplexGeometry.cuspHeight D)) × (Fin r → ℂ))
ComplexGeometry.cuspToricAction : {r : ℕ} →
  (D : ComplexGeometry.CuspPeriodData r) →
    MulAction (Multiplicative (Fin r → ℤ)) ↥(ComplexGeometry.ToricOpen r D.radius)
ComplexGeometry.cuspToricAtlas : {r : ℕ} →
  (D : ComplexGeometry.CuspPeriodData r) → ComplexGeometry.Atlas ((Fin r → ℂ) × ℂ) (ComplexGeometry.CuspToricQuotient D)
ComplexGeometry.cuspToricMk : {r : ℕ} →
  (D : ComplexGeometry.CuspPeriodData r) → ↥(ComplexGeometry.ToricOpen r D.radius) → ComplexGeometry.CuspToricQuotient D
ComplexGeometry.cuspToricMk_localBiholomorphic : ∀ {r : ℕ} (D : ComplexGeometry.CuspPeriodData r),
  IsLocalDiffeomorph (modelWithCornersSelf ℂ ((Fin r → ℂ) × ℂ)) (modelWithCornersSelf ℂ ((Fin r → ℂ) × ℂ)) 1
    (ComplexGeometry.cuspToricMk D)
ComplexGeometry.cuspToricQuotientTopology : {r : ℕ} →
  (D : ComplexGeometry.CuspPeriodData r) → TopologicalSpace (ComplexGeometry.CuspToricQuotient D)
ComplexGeometry.cuspUnit : {r : ℕ} → ComplexGeometry.CuspPeriodData r → (Fin r → ℤ) → ℂ → Fin r → ℂ
ComplexGeometry.cuspUnit_holomorphic_cocycle : ∀ {r : ℕ} (D : ComplexGeometry.CuspPeriodData r) (ell μ : Fin r → ℤ),
  (∀ (j : Fin r), AnalyticOnNhd ℂ (fun q => ComplexGeometry.cuspUnit D ell q j) (Metric.ball 0 D.radius)) ∧
    (∀ (q : ℂ) (j : Fin r), ComplexGeometry.cuspUnit D ell q j ≠ 0) ∧
      (∀ (q : ℂ) (j : Fin r), ComplexGeometry.cuspUnit D 0 q j = 1) ∧
        ∀ (q : ℂ) (j : Fin r),
          ComplexGeometry.cuspUnit D (ell + μ) q j =
            ComplexGeometry.cuspUnit D ell q j * ComplexGeometry.cuspUnit D μ q j
ComplexGeometry.cusp_correction_small : ∀ {r : ℕ} (D : ComplexGeometry.CuspPeriodData r) (ε : ℝ),
  0 < ε →
    ∃ ρ,
      0 < ρ ∧
        ρ < D.radius ∧
          ∀ (q : ℂ),
            0 < ‖q‖ →
              ‖q‖ < ρ →
                ‖ComplexGeometry.realMatrixOperator ((2 * Real.pi / Real.log ‖q‖) • (D.correction q).map Complex.im)‖ <
                  ε
ComplexGeometry.cusp_lattice_relabelling : ∀ {r : ℕ} (D : ComplexGeometry.CuspPeriodData r)
  (s : ↥(ComplexGeometry.LogStrip (ComplexGeometry.cuspHeight D))) (v : Fin r → ℂ) (m : Fin r → ℤ),
  ComplexGeometry.cuspExpPoint D (s, v + (ComplexGeometry.cuspGraphMatrix D ↑s).mulVec fun j => ↑(m j)) =
    Multiplicative.ofAdd (-m) • ComplexGeometry.cuspExpPoint D (s, v)
ComplexGeometry.cusp_logarithmic_displacement : ∀ {r : ℕ} (D : ComplexGeometry.CuspPeriodData r) (ell : Fin r → ℤ)
  (p : ↥(ComplexGeometry.ToricOpen r D.radius)),
  have p' := Multiplicative.ofAdd ell • p;
  (fun j => Real.log ‖(↑p').1 j‖ - Real.log ‖(↑p).1 j‖) =
    Real.log ‖(↑p).2‖ •
      (D.monodromy.map Int.cast + (2 * Real.pi / Real.log ‖(↑p).2‖) • (D.correction (↑p).2).map Complex.im).mulVec
        fun j => ↑(ell j)
ComplexGeometry.cusp_logarithmic_lower_bound : ∀ {r : ℕ} (D : ComplexGeometry.CuspPeriodData r),
  0 < r →
    ∃ ρ,
      0 < ρ ∧
        ρ < D.radius ∧
          ∀ (ell : Fin r → ℤ) (p : ↥(ComplexGeometry.ToricOpen r D.radius)),
            ‖(↑p).2‖ < ρ →
              have p' := Multiplicative.ofAdd ell • p;
              |Real.log ‖(↑p).2‖| / (2 * ‖ComplexGeometry.realMatrixOperator (D.monodromy.map Int.cast)⁻¹‖) *
                  ‖fun j => ↑(ell j)‖ ≤
                ‖fun j => Real.log ‖(↑p').1 j‖ - Real.log ‖(↑p).1 j‖‖
ComplexGeometry.cyclicAffineMap : ℂ → (ℂ → ℂ) → (ℂ → ℂ) → ℂ × ℂ → ℂ × ℂ
ComplexGeometry.cyclicLineNorm : ℕ → ℂ → (ℂ → ℂ) → ℂ → ℂ
ComplexGeometry.cyclic_affine_invariant_section : ∀ (m : ℕ),
  0 < m →
    ∀ (ζ : ℂ),
      IsPrimitiveRoot ζ m →
        ∀ (R : ℝ),
          0 < R →
            ∀ (a b : ℂ → ℂ),
              AnalyticOnNhd ℂ a (Metric.ball 0 R) →
                AnalyticOnNhd ℂ b (Metric.ball 0 R) →
                  (∀ (p : ℂ × ℂ), p.1 ∈ Metric.ball 0 R → (ComplexGeometry.cyclicAffineMap ζ a b)^[m] p = p) →
                    ∃ f,
                      AnalyticOnNhd ℂ f (Metric.ball 0 R) ∧
                        (∀ w ∈ Metric.ball 0 R, f (ζ * w) = a w * f w + b w) ∧
                          ∀ w ∈ Metric.ball 0 R,
                            f w =
                              (↑m)⁻¹ *
                                ∑ j ∈ Finset.range m, ((ComplexGeometry.cyclicAffineMap ζ a b)^[j] ((ζ ^ j)⁻¹ * w, 0)).2
ComplexGeometry.cyclic_character_descent : ∀ (m r : ℕ),
  0 < m →
    r < m →
      ∀ (ζ : ℂ),
        IsPrimitiveRoot ζ m →
          ∀ (R : ℝ),
            0 < R →
              ∀ (f : ℂ → ℂ),
                AnalyticOnNhd ℂ f (Metric.ball 0 R) →
                  (∀ z ∈ Metric.ball 0 R, f (ζ * z) = ζ ^ r * f z) →
                    ∃ F, AnalyticOnNhd ℂ F (Metric.ball 0 (R ^ m)) ∧ ∀ z ∈ Metric.ball 0 R, f z = z ^ r * F (z ^ m)
ComplexGeometry.cyclic_line_eigenframe : ∀ (m r : ℕ),
  0 < m →
    r < m →
      ∀ (ζ : ℂ),
        IsPrimitiveRoot ζ m →
          ∀ (R : ℝ),
            0 < R →
              ∀ (a : ℂ → ℂ),
                AnalyticOnNhd ℂ a (Metric.ball 0 R) →
                  a 0 = ζ ^ r →
                    (∀ w ∈ Metric.ball 0 R, ComplexGeometry.cyclicLineNorm m ζ a w = 1) →
                      ∃ ρ,
                        0 < ρ ∧
                          ρ ≤ R ∧
                            ∃ e,
                              AnalyticOnNhd ℂ e (Metric.ball 0 ρ) ∧
                                e 0 = 1 ∧
                                  (∀ w ∈ Metric.ball 0 ρ, e w ≠ 0) ∧
                                    (∀ w ∈ Metric.ball 0 ρ, a w * e w = ζ ^ r * e (ζ * w)) ∧
                                      ∀ (f : ℂ → ℂ),
                                        AnalyticOnNhd ℂ f (Metric.ball 0 ρ) →
                                          (∀ w ∈ Metric.ball 0 ρ, f (ζ * w) = a w * f w) →
                                            ∃ F,
                                              AnalyticOnNhd ℂ F (Metric.ball 0 (ρ ^ m)) ∧
                                                (∀ w ∈ Metric.ball 0 ρ, f w = w ^ r * e w * F (w ^ m)) ∧
                                                  ∀ (H : ℂ → ℂ),
                                                    AnalyticOnNhd ℂ H (Metric.ball 0 (ρ ^ m)) →
                                                      (∀ w ∈ Metric.ball 0 ρ, f w = w ^ r * e w * H (w ^ m)) →
                                                        Set.EqOn H F (Metric.ball 0 (ρ ^ m))
ComplexGeometry.cyclic_translation_ramification : ∀ (Λ : Submodule ℤ ℂ) [inst : DiscreteTopology ↥Λ]
  [IsZLattice ℝ Λ],
  ∀ t ∉ Λ,
    t + t ∈ Λ →
      ∃ A,
        (∀ (z w : ℂ), Multiplicative.ofAdd 1 • (z, Λ.mkQ w) = (-z, Λ.mkQ (w + t))) ∧
          ∃ X top c q p,
            IsQuotientCoveringMap q (Multiplicative (ZMod 2)) ∧
              ComplexGeometry.Hol (prodChartedSpace ℂ ℂ ℂ (ℂ ⧸ Λ)) c.charts q ∧
                ComplexGeometry.Hol c.charts inferInstance p ∧
                  (∀ (z : ℂ) (w : ℂ ⧸ Λ), p (q (z, w)) = z ^ 2) ∧
                    ¬Manifold.IsSubmersionAt (modelWithCornersSelf ℂ (ℂ × ℂ)) (modelWithCornersSelf ℂ ℂ) 1 p (q (0, 0))
ComplexGeometry.equivariantPeriodPlane_fixed : ∀ {S : Type uS} [inst : TopologicalSpace S] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [FiniteDimensional ℂ E] {V : Type uV}
  [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : Type uW}
  [inst_7 : NormedAddCommGroup W] [inst_8 : NormedSpace ℂ W] [FiniteDimensional ℂ W] (r : ℕ)
  (a : ComplexGeometry.Atlas E S) (R : ComplexGeometry.RealForm V W) (Λ : Submodule ℤ V) [inst_10 : DiscreteTopology ↥Λ]
  [IsZLattice ℝ Λ] (G : Type uG) [inst_12 : Group G] [inst_13 : MulAction G S]
  (P : ComplexGeometry.EquivariantPeriodPlane r a R Λ G) (g : G) (s : S),
  g • s = s →
    Submodule.map (↑(ComplexGeometry.complexify R R ↑(P.representation g))) (P.family.plane s) = P.family.plane s
ComplexGeometry.equivariantPlaneMap_fixed : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] {a : ComplexGeometry.Atlas E B} {W : Type uW}
  [inst_3 : NormedAddCommGroup W] [inst_4 : NormedSpace ℂ W] {G : Type uG} [inst_5 : Group G] [inst_6 : MulAction G B]
  (D : ComplexGeometry.FlatLinearData a W G) (r : ℕ) (f : B → ComplexGeometry.RankPlane r W),
  ComplexGeometry.EquivariantPlaneMap D r f →
    ∀ (b : B) (g : ↥(MulAction.stabilizer G b)), Submodule.map ↑↑(D.linear ↑g) ↑(f b) = ↑(f b)
ComplexGeometry.equivariantVectorMap_fixed : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] {a : ComplexGeometry.Atlas E B} {W : Type uW}
  [inst_3 : NormedAddCommGroup W] [inst_4 : NormedSpace ℂ W] {G : Type uG} [inst_5 : Group G] [inst_6 : MulAction G B]
  (D : ComplexGeometry.FlatLinearData a W G) (v : B → W),
  ComplexGeometry.EquivariantVectorMap D v → ∀ (b : B) (g : ↥(MulAction.stabilizer G b)), (D.linear ↑g) (v b) = v b
ComplexGeometry.extensionFibreHomeomorph : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {a : ComplexGeometry.Atlas E B} →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] →
                        {T : Type uT} →
                          [inst_7 : Group T] →
                            [inst_8 : MulAction T B] →
                              (D : ComplexGeometry.ConstantAffineAction a V T) →
                                (Λ : Submodule ℤ V) →
                                  (K : ComplexGeometry.ExactLatticeExtension D Λ) →
                                    [T2Space B] →
                                      [LocallyCompactSpace B] →
                                        [SecondCountableTopology B] →
                                          [inst_12 : FiniteDimensional ℂ E] →
                                            [inst_13 : FiniteDimensional ℝ V] →
                                              [inst_14 : DiscreteTopology ↥Λ] →
                                                [IsZLattice ℝ Λ] →
                                                  IsCancelSMul T (B × V) →
                                                    ProperlyDiscontinuousSMul T (B × V) →
                                                      (b : B) →
                                                        ComplexGeometry.ResidualLatticeFibre D Λ K b ≃ₜ
                                                          ComplexGeometry.ExtensionFibre D Λ K b
ComplexGeometry.extensionFibreHomeomorph_mk : ∀ {B : Type uB} [inst : TopologicalSpace B] [inst_1 : T2Space B]
  [inst_2 : LocallyCompactSpace B] [inst_3 : SecondCountableTopology B] {E : Type uE} [inst_4 : NormedAddCommGroup E]
  [inst_5 : NormedSpace ℂ E] [inst_6 : FiniteDimensional ℂ E] {V : Type uV} [inst_7 : NormedAddCommGroup V]
  [inst_8 : NormedSpace ℝ V] [inst_9 : FiniteDimensional ℝ V] {a : ComplexGeometry.Atlas E B} {G : Type uG}
  [inst_10 : Group G] [inst_11 : MulAction G B] {T : Type uT} [inst_12 : Group T] [inst_13 : MulAction T B]
  (D : ComplexGeometry.ConstantAffineAction a V T) (Λ : Submodule ℤ V) [inst_14 : DiscreteTopology ↥Λ]
  [inst_15 : IsZLattice ℝ Λ] (K : ComplexGeometry.ExactLatticeExtension D Λ) (totalFree : IsCancelSMul T (B × V))
  (totalProper : ProperlyDiscontinuousSMul T (B × V)) (b : B) (v : V),
  ↑((ComplexGeometry.extensionFibreHomeomorph D Λ K totalFree totalProper b)
        (ComplexGeometry.residualLatticeMk D Λ K b v)) =
    ComplexGeometry.constantAffineMk D (b, v)
ComplexGeometry.extensionFibreTopology : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          [inst_3 : FiniteDimensional ℂ E] →
            {V : Type uV} →
              [inst_4 : NormedAddCommGroup V] →
                [inst_5 : NormedSpace ℝ V] →
                  [inst_6 : FiniteDimensional ℝ V] →
                    {a : ComplexGeometry.Atlas E B} →
                      {G : Type uG} →
                        [inst_7 : Group G] →
                          [inst_8 : MulAction G B] →
                            {T : Type uT} →
                              [inst_9 : Group T] →
                                [inst_10 : MulAction T B] →
                                  (D : ComplexGeometry.ConstantAffineAction a V T) →
                                    (Λ : Submodule ℤ V) →
                                      (K : ComplexGeometry.ExactLatticeExtension D Λ) →
                                        (b : B) → TopologicalSpace (ComplexGeometry.ExtensionFibre D Λ K b)
ComplexGeometry.extensionFibre_complex : ∀ {B : Type uB} [inst : TopologicalSpace B] [inst_1 : T2Space B]
  [inst_2 : LocallyCompactSpace B] [inst_3 : SecondCountableTopology B] {E : Type uE} [inst_4 : NormedAddCommGroup E]
  [inst_5 : NormedSpace ℂ E] [inst_6 : FiniteDimensional ℂ E] {V : Type uV} [inst_7 : NormedAddCommGroup V]
  [inst_8 : NormedSpace ℝ V] [inst_9 : FiniteDimensional ℝ V] {W : Type uW} [inst_10 : NormedAddCommGroup W]
  [inst_11 : NormedSpace ℂ W] [inst_12 : FiniteDimensional ℂ W] {F : Type uF} [inst_13 : NormedAddCommGroup F]
  [inst_14 : NormedSpace ℂ F] [inst_15 : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B}
  {R : ComplexGeometry.RealForm V W} {G : Type uG} [inst_16 : Group G] [inst_17 : MulAction G B] {T : Type uT}
  [inst_18 : Group T] [inst_19 : MulAction T B] (D : ComplexGeometry.ConstantAffineAction a V T) (Λ : Submodule ℤ V)
  [inst_20 : DiscreteTopology ↥Λ] [inst_21 : IsZLattice ℝ Λ] (K : ComplexGeometry.ExactLatticeExtension D Λ)
  (totalFree : IsCancelSMul T (B × V)) (totalProper : ProperlyDiscontinuousSMul T (B × V))
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (hP : ∀ (g : T), ComplexGeometry.Covariant P P (fun b => g • b) ↑(D.linear g)) (b : B)
  [Finite ↥(MulAction.stabilizer G b)],
  ∃ c d,
    ComplexGeometry.Bihol d.charts c.charts (ComplexGeometry.extensionFibreHomeomorph D Λ K totalFree totalProper b) ∧
      ComplexGeometry.Hol c.charts (ComplexGeometry.constantAffineQuotientAtlas D totalFree totalProper P hP).charts
          Subtype.val ∧
        ComplexGeometry.Hol (ComplexGeometry.fibreTorusAtlas P Λ b).charts d.charts
            (Quotient.mk (MulAction.orbitRel (↥(MulAction.stabilizer G b)) (V ⧸ Λ))) ∧
          CompactSpace (ComplexGeometry.ExtensionFibre D Λ K b)
ComplexGeometry.extensionFibre_no_stabilizer : ∀ {B : Type uB} [inst : TopologicalSpace B] [T2Space B]
  [LocallyCompactSpace B] [SecondCountableTopology B] {E : Type uE} [inst_4 : NormedAddCommGroup E]
  [inst_5 : NormedSpace ℂ E] [inst_6 : FiniteDimensional ℂ E] {V : Type uV} [inst_7 : NormedAddCommGroup V]
  [inst_8 : NormedSpace ℝ V] [inst_9 : FiniteDimensional ℝ V] {W : Type uW} [inst_10 : NormedAddCommGroup W]
  [inst_11 : NormedSpace ℂ W] [inst_12 : FiniteDimensional ℂ W] {F : Type uF} [inst_13 : NormedAddCommGroup F]
  [inst_14 : NormedSpace ℂ F] [inst_15 : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B}
  {R : ComplexGeometry.RealForm V W} {G : Type uG} [inst_16 : Group G] [inst_17 : MulAction G B] {T : Type uT}
  [inst_18 : Group T] [inst_19 : MulAction T B] (D : ComplexGeometry.ConstantAffineAction a V T) (Λ : Submodule ℤ V)
  [inst_20 : DiscreteTopology ↥Λ] [IsZLattice ℝ Λ] (K : ComplexGeometry.ExactLatticeExtension D Λ),
  IsCancelSMul T (B × V) →
    ProperlyDiscontinuousSMul T (B × V) →
      ∀ (P : ComplexGeometry.HolomorphicPeriodFamily F a R),
        (∀ (g : T), ComplexGeometry.Covariant P P (fun b => g • b) ↑(D.linear g)) →
          ∀ (b : B),
            MulAction.stabilizer G b = ⊥ →
              ∃ e,
                (∀ (v : V), ↑(e (Λ.mkQ v)) = ComplexGeometry.constantAffineMk D (b, v)) ∧
                  ∃ c, ComplexGeometry.Bihol (ComplexGeometry.fibreTorusAtlas P Λ b).charts c.charts e
ComplexGeometry.extensionProjection : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {a : ComplexGeometry.Atlas E B} →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] →
                        {T : Type uT} →
                          [inst_7 : Group T] →
                            [inst_8 : MulAction T B] →
                              (D : ComplexGeometry.ConstantAffineAction a V T) →
                                (Λ : Submodule ℤ V) →
                                  [FiniteDimensional ℂ E] →
                                    [FiniteDimensional ℝ V] →
                                      ComplexGeometry.ExactLatticeExtension D Λ →
                                        ComplexGeometry.ConstantAffineQuotient D → MulAction.orbitRel.Quotient G B
ComplexGeometry.extensionProjection_mk : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [inst_3 : FiniteDimensional ℂ E] {V : Type uV}
  [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace ℝ V] [inst_6 : FiniteDimensional ℝ V]
  {a : ComplexGeometry.Atlas E B} {G : Type uG} [inst_7 : Group G] [inst_8 : MulAction G B] {T : Type uT}
  [inst_9 : Group T] [inst_10 : MulAction T B] (D : ComplexGeometry.ConstantAffineAction a V T) (Λ : Submodule ℤ V)
  (K : ComplexGeometry.ExactLatticeExtension D Λ) (b : B) (v : V),
  ComplexGeometry.extensionProjection D Λ K (ComplexGeometry.constantAffineMk D (b, v)) = ⟦b⟧
ComplexGeometry.extension_lattice_invariant : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [FiniteDimensional ℂ E] {V : Type uV}
  [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace ℝ V] [FiniteDimensional ℝ V] {a : ComplexGeometry.Atlas E B}
  {G : Type uG} [inst_7 : Group G] [inst_8 : MulAction G B] {T : Type uT} [inst_9 : Group T] [inst_10 : MulAction T B]
  (D : ComplexGeometry.ConstantAffineAction a V T) (Λ : Submodule ℤ V) (K : ComplexGeometry.ExactLatticeExtension D Λ)
  (g : T) (v : V), v ∈ Λ ↔ (D.linear g) v ∈ Λ
ComplexGeometry.fanGluingRelation : {n : ℕ} →
  {ι : Type uI} → (fan : ComplexGeometry.SmoothFan n ι) → Setoid ((i : ι) × (fan.cone i).characterPoint)
ComplexGeometry.fibreAtlas : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type uF} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                ComplexGeometry.HolomorphicPeriodFamily F a R →
                                  B →
                                    [FiniteDimensional ℂ E] →
                                      [FiniteDimensional ℝ V] →
                                        [FiniteDimensional ℂ W] → [FiniteDimensional ℂ F] → ComplexGeometry.Atlas F V
ComplexGeometry.fibreAtlas_id_hol : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type uV}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type uF}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  (a : ComplexGeometry.Atlas E B) (R : ComplexGeometry.RealForm V W)
  (P P' : ComplexGeometry.HolomorphicPeriodFamily F a R) (b : B),
  P.plane b = P'.plane b →
    ComplexGeometry.Hol (ComplexGeometry.fibreAtlas P b).charts (ComplexGeometry.fibreAtlas P' b).charts id
ComplexGeometry.fibreJ : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                [fdV : FiniteDimensional ℝ V] →
                  {W : Type uW} →
                    [inst_5 : NormedAddCommGroup W] →
                      [inst_6 : NormedSpace ℂ W] →
                        [fdW : FiniteDimensional ℂ W] →
                          {F : Type uF} →
                            [inst_7 : NormedAddCommGroup F] →
                              [inst_8 : NormedSpace ℂ F] →
                                {a : ComplexGeometry.Atlas E B} →
                                  {R : ComplexGeometry.RealForm V W} →
                                    ComplexGeometry.HolomorphicPeriodFamily F a R → B → V →L[ℝ] V
ComplexGeometry.fibreJ_smooth : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type uV}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type uF}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R),
  ComplexGeometry.Smooth a.charts inferInstance (ComplexGeometry.fibreJ P)
ComplexGeometry.fibreOrbitRel : {G : Type u} →
  [inst : Group G] →
    {X : Type v} → {B : Type w} → [MulAction G X] → [MulAction G B] → (p : X → B) → (s : B) → Setoid ↑(p ⁻¹' {s})
ComplexGeometry.fibreTorusAtlas : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type uF} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                ComplexGeometry.HolomorphicPeriodFamily F a R →
                                  (Λ : Submodule ℤ V) →
                                    [DiscreteTopology ↥Λ] →
                                      B →
                                        [FiniteDimensional ℂ E] →
                                          [FiniteDimensional ℝ V] →
                                            [FiniteDimensional ℂ W] →
                                              [FiniteDimensional ℂ F] → ComplexGeometry.Atlas F (V ⧸ Λ)
ComplexGeometry.fibreTorusAtlas_quotient : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type uV}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type uF}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (Λ : Submodule ℤ V) [inst_9 : DiscreteTopology ↥Λ] (b : B),
  (ComplexGeometry.fibreTorusAtlas P Λ b).charts = CoveringQuotient.chartedSpace ⋯
ComplexGeometry.fibreTorus_cover_holomorphic : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type uV}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type uF}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (Λ : Submodule ℤ V) [inst_9 : DiscreteTopology ↥Λ] (b : B),
  ComplexGeometry.Hol (ComplexGeometry.fibreAtlas P b).charts (ComplexGeometry.fibreTorusAtlas P Λ b).charts ⇑Λ.mkQ
ComplexGeometry.fibreTranslation : {B : Type uB} →
  {Y : Type uV} → [inst : AddCommGroup Y] → (H : AddSubgroup Y) → MulAction (Multiplicative ↥H) (B × Y)
ComplexGeometry.fibre_isQuotientCoveringMap : ∀ {B : Type uB} [inst : TopologicalSpace B] {Y : Type uV}
  [inst_1 : AddCommGroup Y] [inst_2 : TopologicalSpace Y] [IsTopologicalAddGroup Y] {X : Type uW}
  [inst_4 : TopologicalSpace X] (H : AddSubgroup Y) {f : Y → X},
  IsAddQuotientCoveringMap f ↥H → IsQuotientCoveringMap (fun p => (p.1, f p.2)) (Multiplicative ↥H)
ComplexGeometry.fibre_translation_holomorphic : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type uV}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type uF}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (b : B) (t : V),
  ComplexGeometry.Hol (ComplexGeometry.fibreAtlas P b).charts (ComplexGeometry.fibreAtlas P b).charts fun x => t + x
ComplexGeometry.fibre_uniformization : ∀ {B : Type uB} [inst : TopologicalSpace B] [T2Space B]
  [SecondCountableTopology B] {E : Type uE} [inst_3 : NormedAddCommGroup E] [inst_4 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_5 : NormedAddCommGroup V] [inst_6 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_7 : NormedAddCommGroup W] [inst_8 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_9 : NormedAddCommGroup F] [inst_10 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R) (Λ : Submodule ℤ V) [inst_11 : DiscreteTopology ↥Λ]
  [IsZLattice ℝ Λ] (Q : ComplexGeometry.QuotientFrame P) (b : B) (hb : b ∈ Q.domain),
  ∃ e,
    ComplexGeometry.Bihol (ComplexGeometry.fibreTorusAtlas P Λ b).charts
        (DiscreteQuotient.chartedSpace (ComplexGeometry.frameLattice P Λ Q b hb)) e ∧
      ∀ (x : V), e (Λ.mkQ x) = (ComplexGeometry.frameLattice P Λ Q b hb).mkQ ((Q.matrix b) (R.embed x))
ComplexGeometry.finiteFan_hausdorff : ∀ {n : ℕ} {ι : Type uI} (fan : ComplexGeometry.SmoothFan n ι) [Finite ι],
  T2Space (ComplexGeometry.ToricFanSpace fan)
ComplexGeometry.finite_stabilizers : ∀ {G : Type u} [inst : Group G] {Y : Type w} [inst_1 : TopologicalSpace Y]
  [inst_2 : MulAction G Y] [ProperlyDiscontinuousSMul G Y] (y : Y), (↑(MulAction.stabilizer G y)).Finite
ComplexGeometry.flatAssociatedAtlas : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {W : Type uW} →
            [inst_3 : NormedAddCommGroup W] →
              [inst_4 : NormedSpace ℂ W] →
                {a : ComplexGeometry.Atlas E B} →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] →
                        [T2Space B] →
                          [LocallyCompactSpace B] →
                            [SecondCountableTopology B] →
                              [FiniteDimensional ℂ E] →
                                [FiniteDimensional ℂ W] →
                                  [ContinuousConstSMul G B] →
                                    (D : ComplexGeometry.FlatLinearData a W G) →
                                      [IsCancelSMul G B] →
                                        [ProperlyDiscontinuousSMul G B] →
                                          ComplexGeometry.Atlas (E × W) (ComplexGeometry.FlatAssociated D)
ComplexGeometry.flatAssociatedAtlas_charts : ∀ {B : Type uB} [inst : TopologicalSpace B] [inst_1 : T2Space B]
  [inst_2 : LocallyCompactSpace B] [inst_3 : SecondCountableTopology B] {E : Type uE} [inst_4 : NormedAddCommGroup E]
  [inst_5 : NormedSpace ℂ E] [inst_6 : FiniteDimensional ℂ E] {W : Type uW} [inst_7 : NormedAddCommGroup W]
  [inst_8 : NormedSpace ℂ W] [inst_9 : FiniteDimensional ℂ W] {a : ComplexGeometry.Atlas E B} {G : Type uG}
  [inst_10 : Group G] [inst_11 : MulAction G B] [inst_12 : ContinuousConstSMul G B] [baseFree : IsCancelSMul G B]
  [baseProper : ProperlyDiscontinuousSMul G B] (D : ComplexGeometry.FlatLinearData a W G),
  (ComplexGeometry.flatAssociatedAtlas D).charts = CoveringQuotient.chartedSpace ⋯
ComplexGeometry.flatAssociatedMk : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {W : Type uW} →
            [inst_3 : NormedAddCommGroup W] →
              [inst_4 : NormedSpace ℂ W] →
                {a : ComplexGeometry.Atlas E B} →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] →
                        (D : ComplexGeometry.FlatLinearData a W G) → B → W → ComplexGeometry.FlatAssociated D
ComplexGeometry.flatAssociatedProjection : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {W : Type uW} →
            [inst_3 : NormedAddCommGroup W] →
              [inst_4 : NormedSpace ℂ W] →
                {a : ComplexGeometry.Atlas E B} →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] →
                        (D : ComplexGeometry.FlatLinearData a W G) →
                          ComplexGeometry.FlatAssociated D → MulAction.orbitRel.Quotient G B
ComplexGeometry.flatAssociatedProjection_mk : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] {W : Type uW} [inst_3 : NormedAddCommGroup W]
  [inst_4 : NormedSpace ℂ W] {a : ComplexGeometry.Atlas E B} {G : Type uG} [inst_5 : Group G] [inst_6 : MulAction G B]
  (D : ComplexGeometry.FlatLinearData a W G) (b : B) (w : W),
  ComplexGeometry.flatAssociatedProjection D (ComplexGeometry.flatAssociatedMk D b w) = ⟦b⟧
ComplexGeometry.flatAssociatedTopology : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {W : Type uW} →
            [inst_3 : NormedAddCommGroup W] →
              [inst_4 : NormedSpace ℂ W] →
                {a : ComplexGeometry.Atlas E B} →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] →
                        (D : ComplexGeometry.FlatLinearData a W G) → TopologicalSpace (ComplexGeometry.FlatAssociated D)
ComplexGeometry.flatAssociated_cover : ∀ {B : Type uB} [inst : TopologicalSpace B] [T2Space B]
  [LocallyCompactSpace B] [SecondCountableTopology B] {E : Type uE} [inst_4 : NormedAddCommGroup E]
  [inst_5 : NormedSpace ℂ E] [FiniteDimensional ℂ E] {W : Type uW} [inst_7 : NormedAddCommGroup W]
  [inst_8 : NormedSpace ℂ W] [FiniteDimensional ℂ W] {a : ComplexGeometry.Atlas E B} {G : Type uG} [inst_10 : Group G]
  [inst_11 : MulAction G B] [ContinuousConstSMul G B] [baseFree : IsCancelSMul G B]
  [baseProper : ProperlyDiscontinuousSMul G B] (D : ComplexGeometry.FlatLinearData a W G),
  IsQuotientCoveringMap (fun p => ComplexGeometry.flatAssociatedMk D p.1 p.2) G
ComplexGeometry.flatAssociated_topology : ∀ {B : Type uB} [inst : TopologicalSpace B] [inst_1 : T2Space B]
  [inst_2 : LocallyCompactSpace B] [inst_3 : SecondCountableTopology B] {E : Type uE} [inst_4 : NormedAddCommGroup E]
  [inst_5 : NormedSpace ℂ E] [inst_6 : FiniteDimensional ℂ E] {W : Type uW} [inst_7 : NormedAddCommGroup W]
  [inst_8 : NormedSpace ℂ W] [inst_9 : FiniteDimensional ℂ W] {a : ComplexGeometry.Atlas E B} {G : Type uG}
  [inst_10 : Group G] [inst_11 : MulAction G B] [inst_12 : ContinuousConstSMul G B] [baseFree : IsCancelSMul G B]
  [baseProper : ProperlyDiscontinuousSMul G B] (D : ComplexGeometry.FlatLinearData a W G),
  T2Space (ComplexGeometry.FlatAssociated D) ∧
    SecondCountableTopology (ComplexGeometry.FlatAssociated D) ∧
      ComplexGeometry.Hol (ComplexGeometry.flatAssociatedAtlas D).charts (ComplexGeometry.flatBaseAtlas D).charts
        (ComplexGeometry.flatAssociatedProjection D)
ComplexGeometry.flatBaseAtlas : {B : Type uB} →
  [inst : TopologicalSpace B] →
    [T2Space B] →
      [LocallyCompactSpace B] →
        [SecondCountableTopology B] →
          {E : Type uE} →
            [inst_4 : NormedAddCommGroup E] →
              [inst_5 : NormedSpace ℂ E] →
                {W : Type uW} →
                  [inst_6 : NormedAddCommGroup W] →
                    [inst_7 : NormedSpace ℂ W] →
                      {a : ComplexGeometry.Atlas E B} →
                        {G : Type uG} →
                          [inst_8 : Group G] →
                            [inst_9 : MulAction G B] →
                              [ContinuousConstSMul G B] →
                                [baseFree : IsCancelSMul G B] →
                                  [baseProper : ProperlyDiscontinuousSMul G B] →
                                    ComplexGeometry.FlatLinearData a W G →
                                      ComplexGeometry.Atlas E (MulAction.orbitRel.Quotient G B)
ComplexGeometry.flatLocalChart : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {W : Type uW} →
            [inst_3 : NormedAddCommGroup W] →
              [inst_4 : NormedSpace ℂ W] →
                {a : ComplexGeometry.Atlas E B} →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] →
                        [T2Space B] →
                          [LocallyCompactSpace B] →
                            [SecondCountableTopology B] →
                              [FiniteDimensional ℂ E] →
                                [FiniteDimensional ℂ W] →
                                  [ContinuousConstSMul G B] →
                                    (D : ComplexGeometry.FlatLinearData a W G) →
                                      [IsCancelSMul G B] →
                                        [ProperlyDiscontinuousSMul G B] →
                                          B →
                                            OpenPartialHomeomorph (ComplexGeometry.FlatAssociated D)
                                              (MulAction.orbitRel.Quotient G B × W)
ComplexGeometry.flatLocalChart_apply : ∀ {B : Type uB} [inst : TopologicalSpace B] [inst_1 : T2Space B]
  [inst_2 : LocallyCompactSpace B] [inst_3 : SecondCountableTopology B] {E : Type uE} [inst_4 : NormedAddCommGroup E]
  [inst_5 : NormedSpace ℂ E] [inst_6 : FiniteDimensional ℂ E] {W : Type uW} [inst_7 : NormedAddCommGroup W]
  [inst_8 : NormedSpace ℂ W] [inst_9 : FiniteDimensional ℂ W] {a : ComplexGeometry.Atlas E B} {G : Type uG}
  [inst_10 : Group G] [inst_11 : MulAction G B] [inst_12 : ContinuousConstSMul G B] [baseFree : IsCancelSMul G B]
  [baseProper : ProperlyDiscontinuousSMul G B] (D : ComplexGeometry.FlatLinearData a W G) (b₀ : B),
  ∀ q ∈ (ComplexGeometry.flatLocalLift D b₀).source,
    ∀ (w : W),
      ↑(ComplexGeometry.flatLocalChart D b₀)
            (ComplexGeometry.flatAssociatedMk D (↑(ComplexGeometry.flatLocalLift D b₀) q) w) =
          (q, w) ∧
        ↑(ComplexGeometry.flatLocalChart D b₀).symm (q, w) =
          ComplexGeometry.flatAssociatedMk D (↑(ComplexGeometry.flatLocalLift D b₀) q) w
ComplexGeometry.flatLocalChart_holomorphic : ∀ {B : Type uB} [inst : TopologicalSpace B] [inst_1 : T2Space B]
  [inst_2 : LocallyCompactSpace B] [inst_3 : SecondCountableTopology B] {E : Type uE} [inst_4 : NormedAddCommGroup E]
  [inst_5 : NormedSpace ℂ E] [inst_6 : FiniteDimensional ℂ E] {W : Type uW} [inst_7 : NormedAddCommGroup W]
  [inst_8 : NormedSpace ℂ W] [inst_9 : FiniteDimensional ℂ W] {a : ComplexGeometry.Atlas E B} {G : Type uG}
  [inst_10 : Group G] [inst_11 : MulAction G B] [inst_12 : ContinuousConstSMul G B] [baseFree : IsCancelSMul G B]
  [baseProper : ProperlyDiscontinuousSMul G B] (D : ComplexGeometry.FlatLinearData a W G) (b₀ : B),
  ComplexGeometry.HolOn (ComplexGeometry.flatAssociatedAtlas D).charts (ComplexGeometry.flatProductQuotientCharts D)
      (↑(ComplexGeometry.flatLocalChart D b₀)) (ComplexGeometry.flatLocalChart D b₀).source ∧
    ComplexGeometry.HolOn (ComplexGeometry.flatProductQuotientCharts D) (ComplexGeometry.flatAssociatedAtlas D).charts
      (↑(ComplexGeometry.flatLocalChart D b₀).symm) (ComplexGeometry.flatLocalChart D b₀).target
ComplexGeometry.flatLocalChart_source_target : ∀ {B : Type uB} [inst : TopologicalSpace B] [inst_1 : T2Space B]
  [inst_2 : LocallyCompactSpace B] [inst_3 : SecondCountableTopology B] {E : Type uE} [inst_4 : NormedAddCommGroup E]
  [inst_5 : NormedSpace ℂ E] [inst_6 : FiniteDimensional ℂ E] {W : Type uW} [inst_7 : NormedAddCommGroup W]
  [inst_8 : NormedSpace ℂ W] [inst_9 : FiniteDimensional ℂ W] {a : ComplexGeometry.Atlas E B} {G : Type uG}
  [inst_10 : Group G] [inst_11 : MulAction G B] [inst_12 : ContinuousConstSMul G B] [baseFree : IsCancelSMul G B]
  [baseProper : ProperlyDiscontinuousSMul G B] (D : ComplexGeometry.FlatLinearData a W G) (b₀ : B),
  (ComplexGeometry.flatLocalChart D b₀).source =
      ComplexGeometry.flatAssociatedProjection D ⁻¹' (ComplexGeometry.flatLocalLift D b₀).source ∧
    (ComplexGeometry.flatLocalChart D b₀).target = (ComplexGeometry.flatLocalLift D b₀).source ×ˢ Set.univ
ComplexGeometry.flatLocalChart_transition : ∀ {B : Type uB} [inst : TopologicalSpace B] [inst_1 : T2Space B]
  [inst_2 : LocallyCompactSpace B] [inst_3 : SecondCountableTopology B] {E : Type uE} [inst_4 : NormedAddCommGroup E]
  [inst_5 : NormedSpace ℂ E] [inst_6 : FiniteDimensional ℂ E] {W : Type uW} [inst_7 : NormedAddCommGroup W]
  [inst_8 : NormedSpace ℂ W] [inst_9 : FiniteDimensional ℂ W] {a : ComplexGeometry.Atlas E B} {G : Type uG}
  [inst_10 : Group G] [inst_11 : MulAction G B] [inst_12 : ContinuousConstSMul G B] [baseFree : IsCancelSMul G B]
  [baseProper : ProperlyDiscontinuousSMul G B] (D : ComplexGeometry.FlatLinearData a W G) (b₀ b₁ : B),
  ∀ q ∈ (ComplexGeometry.flatLocalLift D b₀).source ∩ (ComplexGeometry.flatLocalLift D b₁).source,
    ∃ U,
      q ∈ U ∧
        ↑U ⊆ (ComplexGeometry.flatLocalLift D b₀).source ∩ (ComplexGeometry.flatLocalLift D b₁).source ∧
          ∃ g,
            ∀ q' ∈ U,
              ↑(ComplexGeometry.flatLocalLift D b₁) q' = g • ↑(ComplexGeometry.flatLocalLift D b₀) q' ∧
                ∀ (w : W),
                  ↑(ComplexGeometry.flatLocalChart D b₁) (↑(ComplexGeometry.flatLocalChart D b₀).symm (q', w)) =
                    (q', (D.linear g) w)
ComplexGeometry.flatLocalLift : {B : Type uB} →
  [inst : TopologicalSpace B] →
    [T2Space B] →
      [LocallyCompactSpace B] →
        [SecondCountableTopology B] →
          {E : Type uE} →
            [inst_4 : NormedAddCommGroup E] →
              [inst_5 : NormedSpace ℂ E] →
                {W : Type uW} →
                  [inst_6 : NormedAddCommGroup W] →
                    [inst_7 : NormedSpace ℂ W] →
                      {a : ComplexGeometry.Atlas E B} →
                        {G : Type uG} →
                          [inst_8 : Group G] →
                            [inst_9 : MulAction G B] →
                              [ContinuousConstSMul G B] →
                                [baseFree : IsCancelSMul G B] →
                                  [baseProper : ProperlyDiscontinuousSMul G B] →
                                    ComplexGeometry.FlatLinearData a W G →
                                      B → OpenPartialHomeomorph (MulAction.orbitRel.Quotient G B) B
ComplexGeometry.flatPlaneMk : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {W : Type uW} →
            [inst_3 : NormedAddCommGroup W] →
              [inst_4 : NormedSpace ℂ W] →
                {a : ComplexGeometry.Atlas E B} →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] →
                        (D : ComplexGeometry.FlatLinearData a W G) →
                          (r : ℕ) → B → ComplexGeometry.RankPlane r W → ComplexGeometry.FlatGrassmannAssociated D r
ComplexGeometry.flatPlaneProjection : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {W : Type uW} →
            [inst_3 : NormedAddCommGroup W] →
              [inst_4 : NormedSpace ℂ W] →
                {a : ComplexGeometry.Atlas E B} →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] →
                        (D : ComplexGeometry.FlatLinearData a W G) →
                          (r : ℕ) → ComplexGeometry.FlatGrassmannAssociated D r → MulAction.orbitRel.Quotient G B
ComplexGeometry.flatPlaneSectionEquiv : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {W : Type uW} →
            [inst_3 : NormedAddCommGroup W] →
              [inst_4 : NormedSpace ℂ W] →
                {a : ComplexGeometry.Atlas E B} →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] →
                        (D : ComplexGeometry.FlatLinearData a W G) →
                          (r : ℕ) →
                            [T2Space B] →
                              [LocallyCompactSpace B] →
                                [SecondCountableTopology B] →
                                  [FiniteDimensional ℂ E] →
                                    [FiniteDimensional ℂ W] →
                                      [ContinuousConstSMul G B] →
                                        [IsCancelSMul G B] →
                                          [ProperlyDiscontinuousSMul G B] →
                                            { f // ComplexGeometry.EquivariantPlaneMap D r f } ≃
                                              ComplexGeometry.FlatHolomorphicPlaneSection D r
ComplexGeometry.flatPlaneSectionEquiv_apply : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] {W : Type uW} [inst_3 : NormedAddCommGroup W]
  [inst_4 : NormedSpace ℂ W] {a : ComplexGeometry.Atlas E B} {G : Type uG} [inst_5 : Group G] [inst_6 : MulAction G B]
  (D : ComplexGeometry.FlatLinearData a W G) (r : ℕ) [inst_7 : T2Space B] [inst_8 : LocallyCompactSpace B]
  [inst_9 : SecondCountableTopology B] [inst_10 : FiniteDimensional ℂ E] [inst_11 : FiniteDimensional ℂ W]
  [inst_12 : ContinuousConstSMul G B] [inst_13 : IsCancelSMul G B] [inst_14 : ProperlyDiscontinuousSMul G B]
  (f : { f // ComplexGeometry.EquivariantPlaneMap D r f }) (b : B),
  ↑((ComplexGeometry.flatPlaneSectionEquiv D r) f) ⟦b⟧ = ComplexGeometry.flatPlaneMk D r b (↑f b)
ComplexGeometry.flatProductQuotientCharts : {B : Type uB} →
  [inst : TopologicalSpace B] →
    [T2Space B] →
      [LocallyCompactSpace B] →
        [SecondCountableTopology B] →
          {E : Type uE} →
            [inst_4 : NormedAddCommGroup E] →
              [inst_5 : NormedSpace ℂ E] →
                {W : Type uW} →
                  [inst_6 : NormedAddCommGroup W] →
                    [inst_7 : NormedSpace ℂ W] →
                      {a : ComplexGeometry.Atlas E B} →
                        {G : Type uG} →
                          [inst_8 : Group G] →
                            [inst_9 : MulAction G B] →
                              [ContinuousConstSMul G B] →
                                [baseFree : IsCancelSMul G B] →
                                  [baseProper : ProperlyDiscontinuousSMul G B] →
                                    ComplexGeometry.FlatLinearData a W G →
                                      ChartedSpace (E × W) (MulAction.orbitRel.Quotient G B × W)
ComplexGeometry.flatSectionEquiv : {B : Type uB} →
  [inst : TopologicalSpace B] →
    [inst_1 : T2Space B] →
      [inst_2 : LocallyCompactSpace B] →
        [inst_3 : SecondCountableTopology B] →
          {E : Type uE} →
            [inst_4 : NormedAddCommGroup E] →
              [inst_5 : NormedSpace ℂ E] →
                {W : Type uW} →
                  [inst_6 : NormedAddCommGroup W] →
                    [inst_7 : NormedSpace ℂ W] →
                      {a : ComplexGeometry.Atlas E B} →
                        {G : Type uG} →
                          [inst_8 : Group G] →
                            [inst_9 : MulAction G B] →
                              [inst_10 : ContinuousConstSMul G B] →
                                [inst_11 : FiniteDimensional ℂ E] →
                                  [inst_12 : FiniteDimensional ℂ W] →
                                    (D : ComplexGeometry.FlatLinearData a W G) →
                                      [inst_13 : IsCancelSMul G B] →
                                        [inst_14 : ProperlyDiscontinuousSMul G B] →
                                          { v // ComplexGeometry.EquivariantVectorMap D v } ≃
                                            ComplexGeometry.FlatHolomorphicSection D
ComplexGeometry.flatSectionEquiv_apply : ∀ {B : Type uB} [inst : TopologicalSpace B] [inst_1 : T2Space B]
  [inst_2 : LocallyCompactSpace B] [inst_3 : SecondCountableTopology B] {E : Type uE} [inst_4 : NormedAddCommGroup E]
  [inst_5 : NormedSpace ℂ E] [inst_6 : FiniteDimensional ℂ E] {W : Type uW} [inst_7 : NormedAddCommGroup W]
  [inst_8 : NormedSpace ℂ W] [inst_9 : FiniteDimensional ℂ W] {a : ComplexGeometry.Atlas E B} {G : Type uG}
  [inst_10 : Group G] [inst_11 : MulAction G B] [inst_12 : ContinuousConstSMul G B] [baseFree : IsCancelSMul G B]
  [baseProper : ProperlyDiscontinuousSMul G B] (D : ComplexGeometry.FlatLinearData a W G)
  (v : { v // ComplexGeometry.EquivariantVectorMap D v }) (b : B),
  ↑((ComplexGeometry.flatSectionEquiv D) v) ⟦b⟧ = ComplexGeometry.flatAssociatedMk D b (↑v b)
ComplexGeometry.frameAt : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          [FiniteDimensional ℂ E] →
            {V : Type uV} →
              [inst_4 : NormedAddCommGroup V] →
                [inst_5 : NormedSpace ℝ V] →
                  [FiniteDimensional ℝ V] →
                    {W : Type uW} →
                      [inst_7 : NormedAddCommGroup W] →
                        [inst_8 : NormedSpace ℂ W] →
                          [FiniteDimensional ℂ W] →
                            {F : Type uF} →
                              [inst_10 : NormedAddCommGroup F] →
                                [inst_11 : NormedSpace ℂ F] →
                                  [FiniteDimensional ℂ F] →
                                    {a : ComplexGeometry.Atlas E B} →
                                      {R : ComplexGeometry.RealForm V W} →
                                        (P : ComplexGeometry.HolomorphicPeriodFamily F a R) →
                                          B → ComplexGeometry.QuotientFrame P
ComplexGeometry.frameChange : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type uF} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                (P : ComplexGeometry.HolomorphicPeriodFamily F a R) →
                                  (Q Q' : ComplexGeometry.QuotientFrame P) →
                                    (b : B) →
                                      b ∈ ↑Q.domain ∩ ↑Q'.domain →
                                        [FiniteDimensional ℂ E] →
                                          [FiniteDimensional ℝ V] →
                                            [FiniteDimensional ℂ W] → [FiniteDimensional ℂ F] → F ≃L[ℂ] F
ComplexGeometry.frameChange_apply : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type uV}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type uF}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (Q Q' : ComplexGeometry.QuotientFrame P) (b : B) (hb : b ∈ ↑Q.domain ∩ ↑Q'.domain) (w : W),
  (ComplexGeometry.frameChange P Q Q' b hb) ((Q.matrix b) w) = (Q'.matrix b) w
ComplexGeometry.frameChange_cocycle : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type uV}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type uF}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (Q₀ Q₁ Q₂ : ComplexGeometry.QuotientFrame P) (b : B) (h₀ : b ∈ Q₀.domain) (h₁ : b ∈ Q₁.domain) (h₂ : b ∈ Q₂.domain),
  ↑(ComplexGeometry.frameChange P Q₁ Q₂ b ⋯) ∘SL ↑(ComplexGeometry.frameChange P Q₀ Q₁ b ⋯) =
    ↑(ComplexGeometry.frameChange P Q₀ Q₂ b ⋯)
ComplexGeometry.frameChange_holomorphic : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type uV}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type uF}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (Q Q' : ComplexGeometry.QuotientFrame P),
  ∃ C,
    ComplexGeometry.HolOn a.charts inferInstance C (↑Q.domain ∩ ↑Q'.domain) ∧
      ∀ (b : B) (hb : b ∈ ↑Q.domain ∩ ↑Q'.domain), C b = ↑(ComplexGeometry.frameChange P Q Q' b hb)
ComplexGeometry.frameLattice : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          [fdE : FiniteDimensional ℂ E] →
            {V : Type uV} →
              [inst_3 : NormedAddCommGroup V] →
                [inst_4 : NormedSpace ℝ V] →
                  [fdV : FiniteDimensional ℝ V] →
                    {W : Type uW} →
                      [inst_5 : NormedAddCommGroup W] →
                        [inst_6 : NormedSpace ℂ W] →
                          [fdW : FiniteDimensional ℂ W] →
                            {F : Type uF} →
                              [inst_7 : NormedAddCommGroup F] →
                                [inst_8 : NormedSpace ℂ F] →
                                  [fdF : FiniteDimensional ℂ F] →
                                    {a : ComplexGeometry.Atlas E B} →
                                      {R : ComplexGeometry.RealForm V W} →
                                        (P : ComplexGeometry.HolomorphicPeriodFamily F a R) →
                                          Submodule ℤ V →
                                            (Q : ComplexGeometry.QuotientFrame P) →
                                              (b : B) → b ∈ Q.domain → Submodule ℤ F
ComplexGeometry.frameLattice_discrete : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type uV}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type uF}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (Λ : Submodule ℤ V) [DiscreteTopology ↥Λ] (Q : ComplexGeometry.QuotientFrame P) (b : B) (hb : b ∈ Q.domain),
  DiscreteTopology ↥(ComplexGeometry.frameLattice P Λ Q b hb)
ComplexGeometry.frameRealEquiv : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type uF} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                (P : ComplexGeometry.HolomorphicPeriodFamily F a R) →
                                  (Q : ComplexGeometry.QuotientFrame P) →
                                    (b : B) →
                                      b ∈ Q.domain →
                                        [FiniteDimensional ℂ E] →
                                          [FiniteDimensional ℝ V] →
                                            [FiniteDimensional ℂ W] → [FiniteDimensional ℂ F] → V ≃L[ℝ] F
ComplexGeometry.frameRealEquiv_apply : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type uV}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type uF}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (Q : ComplexGeometry.QuotientFrame P) (b : B) (hb : b ∈ Q.domain) (x : V),
  (ComplexGeometry.frameRealEquiv P Q b hb) x = (Q.matrix b) (R.embed x)
ComplexGeometry.free_base_projection_descent : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type uV}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type uF}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  {G : Type u} [inst_9 : Group G] [inst_10 : MulAction G B] {Λ : Submodule ℤ V} [inst_11 : T2Space B]
  [inst_12 : SecondCountableTopology B] [inst_13 : DiscreteTopology ↥Λ] [inst_14 : IsZLattice ℝ Λ]
  (D : ComplexGeometry.AffineTorusData P Λ) {X : Type v} [inst_15 : TopologicalSpace X] (q : B × V ⧸ Λ → X)
  (hq : IsQuotientCoveringMap q G) {Y : Type w} [inst_16 : TopologicalSpace Y] (r : B → Y)
  (hr : IsQuotientCoveringMap r G),
  ∃ p,
    ComplexGeometry.Hol (ComplexGeometry.quotientAtlas (ComplexGeometry.torusAtlas P Λ) hq ⋯).charts
        (ComplexGeometry.quotientAtlas a hr ⋯).charts p ∧
      ComplexGeometry.Submersive (ComplexGeometry.quotientAtlas (ComplexGeometry.torusAtlas P Λ) hq ⋯).charts
          (ComplexGeometry.quotientAtlas a hr ⋯).charts p ∧
        (∀ (b : B) (x : V ⧸ Λ), p (q (b, x)) = r b) ∧ ∀ (b : B), ∃ e, ∀ (x : V ⧸ Λ), ↑(e x) = q (b, x)
ComplexGeometry.free_quotient_topology : ∀ {G : Type u} [inst : Group G] {M : Type v} [inst_1 : TopologicalSpace M]
  [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M] [inst_5 : MulAction G M] [ContinuousConstSMul G M]
  [IsCancelSMul G M] [ProperlyDiscontinuousSMul G M],
  IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel G M)) G ∧
    T2Space (MulAction.orbitRel.Quotient G M) ∧ SecondCountableTopology (MulAction.orbitRel.Quotient G M)
ComplexGeometry.gaugeOrbitAtlas : {F : Type uF} →
  [inst : NormedAddCommGroup F] →
    [inst_1 : NormedSpace ℂ F] →
      (Y : ℝ) →
        (A : ℂ → F) →
          DifferentiableOn ℂ A ↑(ComplexGeometry.logStripOpen Y) →
            ComplexGeometry.Atlas (ℂ × F) (ComplexGeometry.GaugeOrbit Y A)
ComplexGeometry.gaugeOrbitMk : {F : Type uF} →
  [inst : NormedAddCommGroup F] →
    (Y : ℝ) → (A : ℂ → F) → ↥(ComplexGeometry.LogStrip Y) × F → ComplexGeometry.GaugeOrbit Y A
ComplexGeometry.gaugeOrbitMk_localBiholomorphic : ∀ {F : Type uF} [inst : NormedAddCommGroup F]
  [inst_1 : NormedSpace ℂ F] (Y : ℝ) (A : ℂ → F) (hA : DifferentiableOn ℂ A ↑(ComplexGeometry.logStripOpen Y)),
  IsLocalDiffeomorph (modelWithCornersSelf ℂ (ℂ × F)) (modelWithCornersSelf ℂ (ℂ × F)) 1
    (ComplexGeometry.gaugeOrbitMk Y A)
ComplexGeometry.gaugeOrbitRel : {F : Type uF} →
  [NormedAddCommGroup F] → (Y : ℝ) → (ℂ → F) → Setoid (↥(ComplexGeometry.LogStrip Y) × F)
ComplexGeometry.gaugeOrbitTopology : {F : Type uF} →
  [inst : NormedAddCommGroup F] → (Y : ℝ) → (A : ℂ → F) → TopologicalSpace (ComplexGeometry.GaugeOrbit Y A)
ComplexGeometry.graphBlockExchange : (r : ℕ) → ComplexGeometry.GraphComplex r ≃L[ℂ] ComplexGeometry.GraphComplex r
ComplexGeometry.graphPlaneRank : {r : ℕ} →
  Matrix (Fin r) (Fin r) ℂ → ComplexGeometry.RankPlane r (ComplexGeometry.GraphComplex r)
ComplexGeometry.graphQuotient : {r : ℕ} → Matrix (Fin r) (Fin r) ℂ → ComplexGeometry.GraphComplex r →L[ℂ] Fin r → ℂ
ComplexGeometry.graphQuotient_apply : ∀ {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ) (v : ComplexGeometry.GraphComplex r),
  (ComplexGeometry.graphQuotient Z) v = Z.mulVec v.1 + v.2
ComplexGeometry.graphQuotient_real : ∀ {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ) (v : ComplexGeometry.GraphReal r),
  (ComplexGeometry.graphQuotient Z) ((ComplexGeometry.normalizedRealForm r).embed v) =
      ComplexGeometry.realGraphPeriod Z v ∧
    ComplexGeometry.realGraphPeriod Z v = ComplexGeometry.normalizedCoordinate r Z (v.2, v.1)
ComplexGeometry.heightCharacter : (r : ℕ) → Fin (r + 1) → ℤ
ComplexGeometry.holomorphicRealSection : {V : Type uV} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type uW} →
        [inst_2 : NormedAddCommGroup W] →
          [inst_3 : NormedSpace ℂ W] →
            {F : Type uF} →
              [inst_4 : NormedAddCommGroup F] →
                [inst_5 : NormedSpace ℂ F] →
                  {R : ComplexGeometry.RealForm V W} →
                    (D : ComplexGeometry.RealAffineGaugeData R) →
                      [FiniteDimensional ℝ V] →
                        [FiniteDimensional ℂ W] → [FiniteDimensional ℂ F] → ↥(ComplexGeometry.LogStrip D.height) → V
ComplexGeometry.holomorphic_inverse_chart : ∀ {f : ℂ → ℂ} {D : Set ℂ},
  IsOpen D →
    ContDiffOn ℂ 1 f D →
      ∀ {z₀ : ℂ},
        z₀ ∈ D → deriv f z₀ ≠ 0 → ∃ ψ, ↑ψ = f ∧ z₀ ∈ ψ.source ∧ ψ.source ⊆ D ∧ ContDiffOn ℂ 1 (↑ψ.symm) ψ.target
ComplexGeometry.holomorphic_real_smooth : ∀ {E : Type uE} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {F : Type uF} [inst_3 : NormedAddCommGroup F] [inst_4 : NormedSpace ℂ F]
  [FiniteDimensional ℂ F] {f : E → F}, ContDiff ℂ 1 f → ContDiff ℝ (↑⊤) f
ComplexGeometry.im_complexify : ∀ {V : Type uV} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_2 : NormedAddCommGroup W] [inst_3 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {V' : Type w} [inst_4 : NormedAddCommGroup V'] [inst_5 : NormedSpace ℝ V']
  [FiniteDimensional ℝ V'] {W' : Type uW} [inst_7 : NormedAddCommGroup W'] [inst_8 : NormedSpace ℂ W']
  [FiniteDimensional ℂ W'] {R : ComplexGeometry.RealForm V W} {R' : ComplexGeometry.RealForm V' W'} (A : V →L[ℝ] V')
  (w : W), R'.im ((ComplexGeometry.complexify R R' A) w) = A (R.im w)
ComplexGeometry.imaginary_square_div : ∀ (t u : ℂ),
  t.im ≠ 0 → (u ^ 2 / t).im + (u / t).im ^ 2 / (t.im / Complex.normSq t) = u.im ^ 2 / t.im
ComplexGeometry.indefinite_rank_four : ComplexGeometry.HasInertia
  (fun v => v.1 0 ^ 2 - v.1 1 ^ 2 + v.2 0 ^ 2 - v.2 1 ^ 2) 2 2
ComplexGeometry.injective_frame_localQuotient : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type uV}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type uF}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} (D : TopologicalSpace.Opens B) (M : B → F →L[ℂ] W),
  ComplexGeometry.HolOn a.charts inferInstance M ↑D →
    (∀ z ∈ D, Function.Injective ⇑(M z)) →
      Module.finrank ℂ W = 2 * Module.finrank ℂ F →
        ∀ b₀ ∈ D,
          ∃ U,
            b₀ ∈ U ∧
              ↑U ⊆ ↑D ∧
                ∃ L,
                  ComplexGeometry.HolOn a.charts inferInstance L ↑U ∧
                    ∀ z ∈ U, Function.Surjective ⇑(L z) ∧ (↑(L z)).ker = (↑(M z)).range
ComplexGeometry.kernel_holomorphic : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [FiniteDimensional ℂ E] {V : Type uV}
  [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : Type uW}
  [inst_7 : NormedAddCommGroup W] [inst_8 : NormedSpace ℂ W] [FiniteDimensional ℂ W] {F : Type uF}
  [inst_10 : NormedAddCommGroup F] [inst_11 : NormedSpace ℂ F] [FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B}
  {R : ComplexGeometry.RealForm V W} (L : B → W →L[ℂ] F),
  ComplexGeometry.Hol a.charts inferInstance L →
    (∀ (b : B), Function.Surjective ⇑(L b)) →
      (∀ (b : B), IsCompl (↑(L b)).ker (ComplexGeometry.conjugate R (↑(L b)).ker)) →
        Module.finrank ℂ W = 2 * Module.finrank ℂ F → ∃ P, ∀ (b : B), P.plane b = (↑(L b)).ker
ComplexGeometry.latticeDifference : {V : Type uV} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] → (Λ : Submodule ℤ V) → (M : V ≃L[ℝ] V) → (∀ (x : V), x ∈ Λ ↔ M x ∈ Λ) → ↥Λ →ₗ[ℤ] ↥Λ
ComplexGeometry.latticeLinearHomeomorph : {V : Type uV} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] → (Λ : Submodule ℤ V) → (M : V ≃L[ℝ] V) → (∀ (x : V), x ∈ Λ ↔ M x ∈ Λ) → V ⧸ Λ ≃ₜ V ⧸ Λ
ComplexGeometry.latticeLinearHomeomorph_mk : ∀ {V : Type uV} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  [FiniteDimensional ℝ V] (Λ : Submodule ℤ V) [inst_3 : DiscreteTopology ↥Λ] [IsZLattice ℝ Λ] (M : V ≃L[ℝ] V)
  (hM : ∀ (x : V), x ∈ Λ ↔ M x ∈ Λ) (x : V), (ComplexGeometry.latticeLinearHomeomorph Λ M hM) (Λ.mkQ x) = Λ.mkQ (M x)
ComplexGeometry.latticeLinearMap : {V : Type uV} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] → (Λ : Submodule ℤ V) → (A : V →L[ℝ] V) → (∀ x ∈ Λ, A x ∈ Λ) → V ⧸ Λ →+ V ⧸ Λ
ComplexGeometry.latticeLinearMap_mk : ∀ {E : Type uE} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst : NormedAddCommGroup V] [inst_2 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_3 : NormedAddCommGroup W] [inst_4 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_5 : NormedAddCommGroup F] [inst_6 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] (Λ : Submodule ℤ V) (A : V →L[ℝ] V) (hA : ∀ x ∈ Λ, A x ∈ Λ) (x : V),
  (ComplexGeometry.latticeLinearMap Λ A hA) (Λ.mkQ x) = Λ.mkQ (A x)
ComplexGeometry.latticeOrbitHomeomorph : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {V : Type uV} →
      [inst_1 : NormedAddCommGroup V] → (Λ : Submodule ℤ V) → Quotient (ComplexGeometry.latticeOrbitRel Λ) ≃ₜ B × V ⧸ Λ
ComplexGeometry.latticeOrbitHomeomorph_mk : ∀ {B : Type uB} [inst : TopologicalSpace B] {V : Type uV}
  [inst_1 : NormedAddCommGroup V] (Λ : Submodule ℤ V) (b : B) (v : V),
  (ComplexGeometry.latticeOrbitHomeomorph Λ) ⟦(b, v)⟧ = (b, Λ.mkQ v)
ComplexGeometry.latticeOrbitRel : {B : Type uB} →
  {V : Type uV} → [inst : AddCommGroup V] → Submodule ℤ V → Setoid (B × V)
ComplexGeometry.latticeShear : {r : ℕ} → Matrix (Fin r) (Fin r) ℤ → (Fin r → ℤ) → (Fin (r + 1) → ℤ) → Fin (r + 1) → ℤ
ComplexGeometry.lattice_chart_transition : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type uV}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type uF}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (Λ : Submodule ℤ V) [DiscreteTopology ↥Λ] (Q Q' : ComplexGeometry.QuotientFrame P) (b : B)
  (hb : b ∈ ↑Q.domain ∩ ↑Q'.domain) (x : V) (ell : ↥Λ),
  (Q'.matrix b) (R.embed (x + ↑ell)) =
    (ComplexGeometry.frameChange P Q Q' b hb) ((Q.matrix b) (R.embed x)) + (Q'.matrix b) (R.embed ↑ell)
ComplexGeometry.linear_covariance : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type uV}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type uF}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F] {B' : Type u}
  [inst_9 : TopologicalSpace B'] {E' : Type v} [inst_10 : NormedAddCommGroup E'] [inst_11 : NormedSpace ℂ E']
  [FiniteDimensional ℂ E'] {V' : Type w} [inst_13 : NormedAddCommGroup V'] [inst_14 : NormedSpace ℝ V']
  [FiniteDimensional ℝ V'] {W' : Type uW} [inst_16 : NormedAddCommGroup W'] [inst_17 : NormedSpace ℂ W']
  [FiniteDimensional ℂ W'] {F' : Type uF} [inst_19 : NormedAddCommGroup F'] [inst_20 : NormedSpace ℂ F']
  [FiniteDimensional ℂ F'] {a : ComplexGeometry.Atlas E B} {a' : ComplexGeometry.Atlas E' B'}
  {R : ComplexGeometry.RealForm V W} {R' : ComplexGeometry.RealForm V' W'}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R) (P' : ComplexGeometry.HolomorphicPeriodFamily F' a' R')
  (h : B → B'),
  ComplexGeometry.Hol a.charts a'.charts h →
    ∀ (A : V →L[ℝ] V'),
      ComplexGeometry.Covariant P P' h A →
        ∀ (Q : ComplexGeometry.QuotientFrame P) (Q' : ComplexGeometry.QuotientFrame P'),
          ∃ C, ComplexGeometry.HolOn a.charts ⋯ C ⋯ ∧ ∀ (b : B), ⋯
ComplexGeometry.localOrbitRel : {S : Type v} →
  (G : Type u) → [inst : Group G] → [MulAction G S] → (U : Set S) → Setoid ↑U
ComplexGeometry.logProductAtlas : {F : Type uF} →
  [inst : NormedAddCommGroup F] →
    [inst_1 : NormedSpace ℂ F] → (Y : ℝ) → ComplexGeometry.Atlas (ℂ × F) (↥(ComplexGeometry.LogStrip Y) × F)
ComplexGeometry.logStripOpen : ℝ → TopologicalSpace.Opens ℂ
ComplexGeometry.logarithmicTranslation : {F : Type uF} →
  [inst : NormedAddCommGroup F] →
    [inst_1 : NormedSpace ℂ F] →
      (Y : ℝ) →
        (A : ℂ → F) →
          DifferentiableOn ℂ A ↑(ComplexGeometry.logStripOpen Y) →
            ↥(ComplexGeometry.LogStrip Y) × F ≃ₜ ↥(ComplexGeometry.LogStrip Y) × F
ComplexGeometry.logarithmicTranslationQuotient : {F : Type uF} →
  [inst : NormedAddCommGroup F] →
    [inst_1 : NormedSpace ℂ F] →
      (Y : ℝ) →
        (A : ℂ → F) →
          DifferentiableOn ℂ A ↑(ComplexGeometry.logStripOpen Y) →
            ComplexGeometry.GaugeOrbit Y A ≃ₜ ComplexGeometry.GaugeOrbit Y fun x => 0
ComplexGeometry.logarithmicTranslationQuotient_biholomorphic : ∀ {F : Type uF} [inst : NormedAddCommGroup F]
  [inst_1 : NormedSpace ℂ F] (Y : ℝ) (A : ℂ → F) (hA : DifferentiableOn ℂ A ↑(ComplexGeometry.logStripOpen Y)),
  ComplexGeometry.Bihol (ComplexGeometry.gaugeOrbitAtlas Y A hA).charts
    (ComplexGeometry.gaugeOrbitAtlas Y (fun x => 0) ⋯).charts (ComplexGeometry.logarithmicTranslationQuotient Y A hA)
ComplexGeometry.logarithmicTranslationQuotient_mk : ∀ {F : Type uF} [inst : NormedAddCommGroup F]
  [inst_1 : NormedSpace ℂ F] (Y : ℝ) (A : ℂ → F) (hA : DifferentiableOn ℂ A ↑(ComplexGeometry.logStripOpen Y))
  (p : ↥(ComplexGeometry.LogStrip Y) × F),
  (ComplexGeometry.logarithmicTranslationQuotient Y A hA) (ComplexGeometry.gaugeOrbitMk Y A p) =
    ComplexGeometry.gaugeOrbitMk Y (fun x => 0) ((ComplexGeometry.logarithmicTranslation Y A hA) p)
ComplexGeometry.logarithmicTranslation_biholomorphic : ∀ {F : Type uF} [inst : NormedAddCommGroup F]
  [inst_1 : NormedSpace ℂ F] (Y : ℝ) (A : ℂ → F) (hA : DifferentiableOn ℂ A ↑(ComplexGeometry.logStripOpen Y)),
  ComplexGeometry.Bihol (ComplexGeometry.logProductAtlas Y).charts (ComplexGeometry.logProductAtlas Y).charts
    (ComplexGeometry.logarithmicTranslation Y A hA)
ComplexGeometry.logarithmicTranslation_lattice_unchanged : ∀ {F : Type uF} [inst : NormedAddCommGroup F]
  [inst_1 : NormedSpace ℂ F] (Y : ℝ) (A : ℂ → F) (hA : DifferentiableOn ℂ A ↑(ComplexGeometry.logStripOpen Y))
  (p : ↥(ComplexGeometry.LogStrip Y) × F) (l : F),
  (ComplexGeometry.logarithmicTranslation Y A hA) (p.1, p.2 + l) =
    (((ComplexGeometry.logarithmicTranslation Y A hA) p).1, ((ComplexGeometry.logarithmicTranslation Y A hA) p).2 + l)
ComplexGeometry.lowerAtlas : ComplexGeometry.Atlas ℂ ↥ComplexGeometry.LowerHalfPlane
ComplexGeometry.lowerFirst : ↥ComplexGeometry.LowerHalfPlane ≃ₜ ↥ComplexGeometry.LowerHalfPlane
ComplexGeometry.lowerHalfPlaneOpen : TopologicalSpace.Opens ℂ
ComplexGeometry.lowerSecond : ↥ComplexGeometry.LowerHalfPlane ≃ₜ ↥ComplexGeometry.LowerHalfPlane
ComplexGeometry.lowerToUpper : ↥ComplexGeometry.LowerHalfPlane ≃ₜ UpperHalfPlane
ComplexGeometry.lowerToUpper_biholomorphic : ComplexGeometry.Bihol ComplexGeometry.lowerAtlas.charts
  ComplexGeometry.upperAtlas.charts ComplexGeometry.lowerToUpper
ComplexGeometry.mem_conjugate : ∀ {V : Type uV} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  {W : Type uW} [inst_2 : NormedAddCommGroup W] [inst_3 : NormedSpace ℂ W] (R : ComplexGeometry.RealForm V W)
  (P : Submodule ℂ W) (w : W), w ∈ ComplexGeometry.conjugate R P ↔ R.embed (R.re w) - Complex.I • R.embed (R.im w) ∈ P
ComplexGeometry.mem_frameAt_domain : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type uV}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type uF}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (b : B), b ∈ (ComplexGeometry.frameAt P b).domain
ComplexGeometry.mem_negativePlane : ∀ {V : Type uV} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  {W : Type uW} [inst_2 : NormedAddCommGroup W] [inst_3 : NormedSpace ℂ W] (R : ComplexGeometry.RealForm V W)
  (J : ComplexGeometry.ComplexStructure) (w : W),
  w ∈ ComplexGeometry.negativePlane R J ↔ R.embed (↑J (R.re w)) + Complex.I • R.embed (↑J (R.im w)) = -Complex.I • w
ComplexGeometry.minimum_of_divergence : ∀ {K : Type u} [inst : TopologicalSpace K] [CompactSpace K] [T2Space K]
  (D : Set K),
  D.Finite →
    D.Nonempty →
      Dᶜ.Nonempty →
        ∀ (f : { x // x ∉ D } → ℝ),
          Continuous f →
            (∀ (A : ℝ), ∃ V, IsOpen V ∧ D ⊆ V ∧ ∀ (x : { x // x ∉ D }), ↑x ∈ V → A < f x) →
              ∃ x,
                (∀ (y : { x // x ∉ D }), f x ≤ f y) ∧ ∀ (c : ℂ), (∀ (y : { x // x ∉ D }), 0 < f y + c.im) ↔ -f x < c.im
ComplexGeometry.modularBranchedCover : ComplexGeometry.CurveBranchedCover ComplexGeometry.lowerAtlas
  { charts := ComplexGeometry.complexCharts, manifold := ⋯ }
ComplexGeometry.modularBranchedCover_map : ComplexGeometry.modularBranchedCover.map =
    ComplexGeometry.modularCoordinate ∧
  ComplexGeometry.modularBranchedCover.branchValues = {0, 1}
ComplexGeometry.modularCoordinate : ↥ComplexGeometry.LowerHalfPlane → ℂ
ComplexGeometry.modularCoordinate_holomorphic : ComplexGeometry.Hol ComplexGeometry.lowerAtlas.charts
  ComplexGeometry.complexCharts ComplexGeometry.modularCoordinate
ComplexGeometry.modularCoordinate_normalized : ComplexGeometry.modularCoordinate ComplexGeometry.modularFirstPoint =
    0 ∧
  ComplexGeometry.modularCoordinate ComplexGeometry.modularSecondPoint = 1 ∧
    ComplexGeometry.curveMultiplicity ComplexGeometry.lowerAtlas
          { charts := ComplexGeometry.complexCharts, manifold := ⋯ } ComplexGeometry.modularCoordinate
          ComplexGeometry.modularFirstPoint =
        3 ∧
      ComplexGeometry.curveMultiplicity ComplexGeometry.lowerAtlas
          { charts := ComplexGeometry.complexCharts, manifold := ⋯ } ComplexGeometry.modularCoordinate
          ComplexGeometry.modularSecondPoint =
        2
ComplexGeometry.modularCoordinate_primitive_pole : ∃ ε Y,
  0 < ε ∧
    ∃ u,
      AnalyticOnNhd ℂ u (Metric.ball 0 ε) ∧
        u 0 ≠ 0 ∧
          ∀ (z : ↥ComplexGeometry.LowerHalfPlane),
            (↑z).im < -Y →
              ComplexGeometry.modularCoordinate z ^ (-1) =
                Complex.exp (-2 * ↑Real.pi * Complex.I * ↑z) * u (Complex.exp (-2 * ↑Real.pi * Complex.I * ↑z))
ComplexGeometry.modularFirstPoint : ↥ComplexGeometry.LowerHalfPlane
ComplexGeometry.modularReflectionS : ℂ → ℂ
ComplexGeometry.modularReflectionU : ℂ → ℂ
ComplexGeometry.modularReflectionV : ℂ → ℂ
ComplexGeometry.modularSecondPoint : ↥ComplexGeometry.LowerHalfPlane
ComplexGeometry.modularTriangle : ComplexGeometry.ReflectedTriangle (↥ComplexGeometry.ModularLowerGroup) 3 2
ComplexGeometry.modularTriangle_chamber : ∀ (z : ↥ComplexGeometry.LowerHalfPlane),
  ComplexGeometry.lowerToUpper z ∈ ComplexGeometry.modularTriangle.chamber ↔ 0 < (↑z).re ∧ (↑z).re < 1 / 2 ∧ 1 < ‖↑z‖
ComplexGeometry.modularTriangle_marking : ComplexGeometry.modularTriangle.p₁ =
    ComplexGeometry.lowerToUpper ComplexGeometry.modularFirstPoint ∧
  ComplexGeometry.modularTriangle.p₂ = ComplexGeometry.lowerToUpper ComplexGeometry.modularSecondPoint ∧
    ↑ComplexGeometry.modularTriangle.g₁ = ComplexGeometry.lowerFirst ∧
      ↑ComplexGeometry.modularTriangle.g₂ = ComplexGeometry.lowerSecond
ComplexGeometry.modularUpperAction : MulAction (↥ComplexGeometry.ModularLowerGroup) UpperHalfPlane
ComplexGeometry.modular_reflection_products : ∀ (z : ↥ComplexGeometry.LowerHalfPlane),
  ↑(ComplexGeometry.lowerFirst z) = ComplexGeometry.modularReflectionU (ComplexGeometry.modularReflectionS ↑z) ∧
    ↑(ComplexGeometry.lowerSecond z) = ComplexGeometry.modularReflectionS (ComplexGeometry.modularReflectionV ↑z) ∧
      ↑(ComplexGeometry.lowerToUpper.symm
              ((ComplexGeometry.modularTriangle.reflection 0) (ComplexGeometry.lowerToUpper z))) =
          ComplexGeometry.modularReflectionU ↑z ∧
        ↑(ComplexGeometry.lowerToUpper.symm
                ((ComplexGeometry.modularTriangle.reflection 1) (ComplexGeometry.lowerToUpper z))) =
            ComplexGeometry.modularReflectionS ↑z ∧
          ↑(ComplexGeometry.lowerToUpper.symm
                ((ComplexGeometry.modularTriangle.reflection 2) (ComplexGeometry.lowerToUpper z))) =
            ComplexGeometry.modularReflectionV ↑z
ComplexGeometry.naturalRealSection : {V : Type uV} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type uW} →
        [inst_2 : NormedAddCommGroup W] →
          [inst_3 : NormedSpace ℂ W] →
            {F : Type uF} →
              [inst_4 : NormedAddCommGroup F] →
                [inst_5 : NormedSpace ℂ F] →
                  {R : ComplexGeometry.RealForm V W} → ComplexGeometry.RealAffineGaugeData R → ℝ → V
ComplexGeometry.negativePlane : {V : Type uV} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type uW} →
        [inst_2 : NormedAddCommGroup W] →
          [inst_3 : NormedSpace ℂ W] → ComplexGeometry.RealForm V W → ComplexGeometry.ComplexStructure → Submodule ℂ W
ComplexGeometry.negativePlane_equiv : ∀ {V : Type uV} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  {W : Type uW} [inst_2 : NormedAddCommGroup W] [inst_3 : NormedSpace ℂ W] (R : ComplexGeometry.RealForm V W)
  [fdV : FiniteDimensional ℝ V] [fdW : FiniteDimensional ℂ W] (P : { P // IsCompl P (ComplexGeometry.conjugate R P) }),
  ComplexGeometry.negativePlane R ((ComplexGeometry.planeComplexStructureEquiv R) P) = ↑P
ComplexGeometry.normalizedComplexSymplecticForm : (n : ℕ) →
  (Fin n → ℂ) × (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) × (Fin n → ℂ) →ₗ[ℂ] ℂ
ComplexGeometry.normalizedComplexSymplecticForm_apply : ∀ (n : ℕ) (u v : (Fin n → ℂ) × (Fin n → ℂ)),
  ((ComplexGeometry.normalizedComplexSymplecticForm n) u) v = u.1 ⬝ᵥ v.2 - v.1 ⬝ᵥ u.2
ComplexGeometry.normalizedComplexSymplecticForm_real : ∀ (n : ℕ) (u v : (Fin n → ℝ) × (Fin n → ℝ)),
  ((ComplexGeometry.normalizedComplexSymplecticForm n) ((ComplexGeometry.normalizedRealForm n).embed u))
      ((ComplexGeometry.normalizedRealForm n).embed v) =
    ↑(((ComplexGeometry.normalizedSymplecticForm n) u) v)
ComplexGeometry.normalizedCoordinate : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ → (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℂ
ComplexGeometry.normalizedMarkingMatrix : (n : ℕ) →
  Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℂ
ComplexGeometry.normalizedPeriodChange : (n : ℕ) →
  Matrix (Fin n) (Fin n) ℂ →
    Matrix (Fin n) (Fin n) ℝ →
      Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℂ
ComplexGeometry.normalizedPlane : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ → Submodule ℂ ((Fin n → ℂ) × (Fin n → ℂ))
ComplexGeometry.normalizedPlaneJ : (n : ℕ) →
  (Z : Matrix (Fin n) (Fin n) ℂ) →
    IsUnit (Z.map Complex.im).det → (Fin n → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) × (Fin n → ℝ)
ComplexGeometry.normalizedPlane_isotropic : ∀ (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ),
  Z.transpose = Z →
    ∀ u ∈ ComplexGeometry.normalizedPlane n Z,
      ∀ v ∈ ComplexGeometry.normalizedPlane n Z, ((ComplexGeometry.normalizedComplexSymplecticForm n) u) v = 0
ComplexGeometry.normalizedPlane_transverse : ∀ (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ),
  IsUnit (Z.map Complex.im).det →
    IsCompl (ComplexGeometry.normalizedPlane n Z)
      (ComplexGeometry.conjugate (ComplexGeometry.normalizedRealForm n) (ComplexGeometry.normalizedPlane n Z))
ComplexGeometry.normalizedQuotient : (n : ℕ) → Matrix (Fin n) (Fin n) ℂ → (Fin n → ℂ) × (Fin n → ℂ) →L[ℂ] Fin n → ℂ
ComplexGeometry.normalizedQuotient_apply : ∀ (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ) (w : (Fin n → ℂ) × (Fin n → ℂ)),
  (ComplexGeometry.normalizedQuotient n Z) w = w.1 + Z.mulVec w.2
ComplexGeometry.normalizedRealForm : (n : ℕ) →
  ComplexGeometry.RealForm ((Fin n → ℝ) × (Fin n → ℝ)) ((Fin n → ℂ) × (Fin n → ℂ))
ComplexGeometry.normalizedRealForm_coordinates : ∀ (n : ℕ) (u : (Fin n → ℝ) × (Fin n → ℝ))
  (w : (Fin n → ℂ) × (Fin n → ℂ)),
  (ComplexGeometry.normalizedRealForm n).embed u = (fun i => ↑(u.1 i), fun i => ↑(u.2 i)) ∧
    (ComplexGeometry.normalizedRealForm n).re w = (fun i => (w.1 i).re, fun i => (w.2 i).re) ∧
      (ComplexGeometry.normalizedRealForm n).im w = (fun i => (w.1 i).im, fun i => (w.2 i).im)
ComplexGeometry.normalizedSymplectic : (n : ℕ) → (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ) → ℝ
ComplexGeometry.normalizedSymplecticForm : (n : ℕ) →
  (Fin n → ℝ) × (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) × (Fin n → ℝ) →ₗ[ℝ] ℝ
ComplexGeometry.normalizedSymplecticForm_apply : ∀ (n : ℕ) (u v : (Fin n → ℝ) × (Fin n → ℝ)),
  ((ComplexGeometry.normalizedSymplecticForm n) u) v = ComplexGeometry.normalizedSymplectic n u v
ComplexGeometry.normalizedSymplectic_J_invariant : ∀ (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ),
  Z.transpose = Z →
    ∀ (hY : IsUnit (Z.map Complex.im).det) (u v : (Fin n → ℝ) × (Fin n → ℝ)),
      ComplexGeometry.normalizedSymplectic n ((ComplexGeometry.normalizedPlaneJ n Z hY) u)
          ((ComplexGeometry.normalizedPlaneJ n Z hY) v) =
        ComplexGeometry.normalizedSymplectic n u v
ComplexGeometry.normalized_J_coordinates : ∀ (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ)
  (hY : IsUnit (Z.map Complex.im).det) (x y : Fin n → ℝ),
  have X := Z.map Complex.re;
  have Y := Z.map Complex.im;
  (ComplexGeometry.normalizedPlaneJ n Z hY) (x, y) =
    (-Y.mulVec y - X.mulVec (Y⁻¹.mulVec (x + X.mulVec y)), Y⁻¹.mulVec (x + X.mulVec y))
ComplexGeometry.normalized_J_formula : ∀ (n : ℕ) (X Y : Matrix (Fin n) (Fin n) ℝ),
  X.transpose = X →
    ∀ (x y : Fin n → ℝ),
      have a := x + X.mulVec y;
      have jx := -Y.mulVec y - X.mulVec (Y⁻¹.mulVec a);
      have jy := Y⁻¹.mulVec a;
      x ⬝ᵥ jy - jx ⬝ᵥ y = a ⬝ᵥ Y⁻¹.mulVec a + y ⬝ᵥ Y.mulVec y
ComplexGeometry.normalized_J_intertwines : ∀ (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ)
  (hY : IsUnit (Z.map Complex.im).det) (u : (Fin n → ℝ) × (Fin n → ℝ)),
  (ComplexGeometry.normalizedQuotient n Z)
        ((ComplexGeometry.normalizedRealForm n).embed ((ComplexGeometry.normalizedPlaneJ n Z hY) u)) =
      Complex.I • (ComplexGeometry.normalizedQuotient n Z) ((ComplexGeometry.normalizedRealForm n).embed u) ∧
    ComplexGeometry.normalizedCoordinate n Z ((ComplexGeometry.normalizedPlaneJ n Z hY) u) =
      Complex.I • ComplexGeometry.normalizedCoordinate n Z u
ComplexGeometry.normalized_frame_exists : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type uV}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type uF}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (b₀ : B),
  have n := Module.finrank ℂ F;
  ∃ e U,
    b₀ ∈ U ∧
      ∃ Z L,
        (∀ (i j : Fin n), ComplexGeometry.HolOn a.charts inferInstance (fun b => Z b i j) ↑U) ∧
          ComplexGeometry.HolOn a.charts inferInstance L ↑U ∧
            Z b₀ = Complex.I • 1 ∧
              ∀ b ∈ U,
                (↑(L b)).ker = P.plane b ∧
                  IsUnit ((Z b).map Complex.im).det ∧
                    ∀ (x y : Fin n → ℝ),
                      (L b) (R.embed (e.symm (x, y))) = (fun i => ↑(x i)) + (Z b).mulVec fun i => ↑(y i)
ComplexGeometry.normalized_inverse : ∀ (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ),
  IsUnit (Z.map Complex.im).det →
    ∀ (w : Fin n → ℂ),
      have X := Z.map Complex.re;
      have Y := Z.map Complex.im;
      have y := Y⁻¹.mulVec fun i => (w i).im;
      have x := (fun i => (w i).re) - X.mulVec y;
      ((fun i => ↑(x i)) + Z.mulVec fun i => ↑(y i)) = w
ComplexGeometry.normalized_inverse_left : ∀ (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ),
  IsUnit (Z.map Complex.im).det →
    ∀ (x y : Fin n → ℝ),
      have w := (fun i => ↑(x i)) + Z.mulVec fun i => ↑(y i);
      ((Z.map Complex.im)⁻¹.mulVec fun i => (w i).im) = y ∧ (fun i => (w i).re) - (Z.map Complex.re).mulVec y = x
ComplexGeometry.normalized_marking_change : ∀ (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ)
  (A B C D : Matrix (Fin n) (Fin n) ℝ),
  IsUnit (A.map Complex.ofReal + Z * C.map Complex.ofReal).det →
    have M := A.map Complex.ofReal + Z * C.map Complex.ofReal;
    have N := B.map Complex.ofReal + Z * D.map Complex.ofReal;
    M * (M⁻¹ * N) = N
ComplexGeometry.normalized_marking_coordinates : ∀ (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ)
  (A B C D : Matrix (Fin n) (Fin n) ℝ),
  IsUnit (ComplexGeometry.normalizedMarkingMatrix n Z A C).det →
    ∀ (x y x' y' : Fin n → ℝ),
      x = A.mulVec x' + B.mulVec y' →
        y = C.mulVec x' + D.mulVec y' →
          ComplexGeometry.normalizedPeriodChange n Z A B C D =
              (A.map Complex.ofReal + Z * C.map Complex.ofReal)⁻¹ * (B.map Complex.ofReal + Z * D.map Complex.ofReal) ∧
            ComplexGeometry.normalizedCoordinate n (ComplexGeometry.normalizedPeriodChange n Z A B C D) (x', y') =
              (ComplexGeometry.normalizedMarkingMatrix n Z A C)⁻¹.mulVec
                (ComplexGeometry.normalizedCoordinate n Z (x, y))
ComplexGeometry.normalized_marking_frameChange : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [inst_3 : FiniteDimensional ℂ E] {V : Type uV}
  [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace ℝ V] [inst_6 : FiniteDimensional ℝ V] {W : Type uW}
  [inst_7 : NormedAddCommGroup W] [inst_8 : NormedSpace ℂ W] [inst_9 : FiniteDimensional ℂ W]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (n : ℕ)
  (P : ComplexGeometry.HolomorphicPeriodFamily (Fin n → ℂ) a R) (Q Q' : ComplexGeometry.QuotientFrame P)
  (s s' : V ≃L[ℝ] (Fin n → ℝ) × (Fin n → ℝ)) (Z : B → Matrix (Fin n) (Fin n) ℂ) (A B₀ C D : Matrix (Fin n) (Fin n) ℝ),
  (∀ (v : V), (s v).1 = A.mulVec (s' v).1 + B₀.mulVec (s' v).2 ∧ (s v).2 = C.mulVec (s' v).1 + D.mulVec (s' v).2) →
    (∀ b ∈ Q.domain, ∀ (v : V), (Q.matrix b) (R.embed v) = ComplexGeometry.normalizedCoordinate n (Z b) (s v)) →
      (∀ b ∈ Q'.domain,
          ∀ (v : V),
            (Q'.matrix b) (R.embed v) =
              ComplexGeometry.normalizedCoordinate n (ComplexGeometry.normalizedPeriodChange n (Z b) A B₀ C D) (s' v)) →
        ∀ (b : B) (hb : b ∈ Q.domain ∧ b ∈ Q'.domain),
          IsUnit (ComplexGeometry.normalizedMarkingMatrix n (Z b) A C).det →
            ∀ (w : Fin n → ℂ),
              (ComplexGeometry.frameChange P Q Q' b hb) w =
                (ComplexGeometry.normalizedMarkingMatrix n (Z b) A C)⁻¹.mulVec w
ComplexGeometry.normalized_marking_periodChart : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [inst_3 : FiniteDimensional ℂ E] {V : Type uV}
  [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace ℝ V] [inst_6 : FiniteDimensional ℝ V] {W : Type uW}
  [inst_7 : NormedAddCommGroup W] [inst_8 : NormedSpace ℂ W] [inst_9 : FiniteDimensional ℂ W]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (n : ℕ)
  (P : ComplexGeometry.HolomorphicPeriodFamily (Fin n → ℂ) a R) (Q Q' : ComplexGeometry.QuotientFrame P)
  (e : OpenPartialHomeomorph B E) (he : e.source ⊆ ↑Q.domain) (he' : e.source ⊆ ↑Q'.domain)
  (s s' : V ≃L[ℝ] (Fin n → ℝ) × (Fin n → ℝ)) (Z : B → Matrix (Fin n) (Fin n) ℂ) (A B₀ C D : Matrix (Fin n) (Fin n) ℝ),
  (∀ (v : V), (s v).1 = A.mulVec (s' v).1 + B₀.mulVec (s' v).2 ∧ (s v).2 = C.mulVec (s' v).1 + D.mulVec (s' v).2) →
    (∀ b ∈ Q.domain, ∀ (v : V), (Q.matrix b) (R.embed v) = ComplexGeometry.normalizedCoordinate n (Z b) (s v)) →
      (∀ b ∈ Q'.domain,
          ∀ (v : V),
            (Q'.matrix b) (R.embed v) =
              ComplexGeometry.normalizedCoordinate n (ComplexGeometry.normalizedPeriodChange n (Z b) A B₀ C D) (s' v)) →
        ∀ z ∈ e.target,
          IsUnit (ComplexGeometry.normalizedMarkingMatrix n (Z (↑e.symm z)) A C).det →
            ∀ (w : Fin n → ℂ),
              ↑(ComplexGeometry.periodChart P Q' e he') (↑(ComplexGeometry.periodChart P Q e he).symm (z, w)) =
                (z, (ComplexGeometry.normalizedMarkingMatrix n (Z (↑e.symm z)) A C)⁻¹.mulVec w)
ComplexGeometry.normalized_period_form : ∀ (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ),
  (Z.map Complex.re).transpose = Z.map Complex.re →
    ∀ (hY : IsUnit (Z.map Complex.im).det) (x y : Fin n → ℝ),
      have X := Z.map Complex.re;
      have Y := Z.map Complex.im;
      ComplexGeometry.normalizedSymplectic n (x, y) ((ComplexGeometry.normalizedPlaneJ n Z hY) (x, y)) =
        (x + X.mulVec y) ⬝ᵥ Y⁻¹.mulVec (x + X.mulVec y) + y ⬝ᵥ Y.mulVec y
ComplexGeometry.normalized_period_indefinite : have Z :=
  Matrix.diagonal fun i => if i = 0 then Complex.I else -Complex.I;
∃ (hY : IsUnit (Z.map Complex.im).det),
  ComplexGeometry.HasInertia
    (fun u => ComplexGeometry.normalizedSymplectic 2 u ((ComplexGeometry.normalizedPlaneJ 2 Z hY) u)) 2 2
ComplexGeometry.normalized_period_inertia : ∀ (n p q : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ),
  (Z.map Complex.re).transpose = Z.map Complex.re →
    ∀ (hY : IsUnit (Z.map Complex.im).det),
      ComplexGeometry.HasInertia (fun y => y ⬝ᵥ (Z.map Complex.im).mulVec y) p q →
        ComplexGeometry.HasInertia
          (fun u => ComplexGeometry.normalizedSymplectic n u ((ComplexGeometry.normalizedPlaneJ n Z hY) u)) (2 * p)
          (2 * q)
ComplexGeometry.ofQuotientMatrices : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type uF} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            (a : ComplexGeometry.Atlas E B) →
                              (R : ComplexGeometry.RealForm V W) →
                                ComplexGeometry.QuotientMatrixInput a R →
                                  [FiniteDimensional ℂ E] →
                                    [FiniteDimensional ℝ V] →
                                      [FiniteDimensional ℂ W] →
                                        [FiniteDimensional ℂ F] → ComplexGeometry.HolomorphicPeriodFamily F a R
ComplexGeometry.ofQuotientMatrices_kernel : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type uV}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type uF}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  (a : ComplexGeometry.Atlas E B) (R : ComplexGeometry.RealForm V W) (D : ComplexGeometry.QuotientMatrixInput a R)
  (i : D.Index), ∀ b ∈ D.domain i, (ComplexGeometry.ofQuotientMatrices a R D).plane b = (↑(D.matrix i b)).ker
ComplexGeometry.orbitProjection : {G : Type u} →
  [inst : Group G] →
    {X : Type v} →
      {B : Type w} →
        [inst_1 : MulAction G X] →
          [inst_2 : MulAction G B] →
            (p : X → B) →
              (∀ (g : G) (x : X), p (g • x) = g • p x) →
                MulAction.orbitRel.Quotient G X → MulAction.orbitRel.Quotient G B
ComplexGeometry.orbitProjection_mk : ∀ {G : Type u} [inst : Group G] {X : Type v} [TopologicalSpace X] {B : Type w}
  [TopologicalSpace B] [inst_3 : MulAction G X] [inst_4 : MulAction G B] (p : X → B)
  (he : ∀ (g : G) (x : X), p (g • x) = g • p x) (x : X), ComplexGeometry.orbitProjection p he ⟦x⟧ = ⟦p x⟧
ComplexGeometry.orbit_fibre_homeomorph : ∀ {G : Type u} [inst : Group G] {X : Type v} [inst_1 : TopologicalSpace X]
  {B : Type w} [TopologicalSpace B] [inst_3 : MulAction G X] [inst_4 : MulAction G B] (p : X → B)
  (he : ∀ (g : G) (x : X), p (g • x) = g • p x) [T2Space (MulAction.orbitRel.Quotient G X)] (s : B),
  IsCompact (p ⁻¹' {s}) → ∃ e, ∀ (x : ↑(p ⁻¹' {s})), ↑(e ⟦x⟧) = ⟦↑x⟧
ComplexGeometry.originalGraphAtlas : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          [FiniteDimensional ℂ E] →
            (a : ComplexGeometry.Atlas E B) →
              {r : ℕ} →
                (Z : B → Matrix (Fin r) (Fin r) ℂ) →
                  (∀ (i j : Fin r), ComplexGeometry.Hol a.charts inferInstance fun b => Z b i j) →
                    (∀ (b : B), IsUnit ((Z b).map Complex.im).det) →
                      ComplexGeometry.Atlas (E × (Fin r → ℂ)) (B × ComplexGeometry.GraphReal r)
ComplexGeometry.originalGraphAtlas_compatible : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [inst_3 : FiniteDimensional ℂ E]
  (a : ComplexGeometry.Atlas E B) {r : ℕ} (Z : B → Matrix (Fin r) (Fin r) ℂ)
  (hZ : ∀ (i j : Fin r), ComplexGeometry.Hol a.charts inferInstance fun b => Z b i j)
  (hY : ∀ (b : B), IsUnit ((Z b).map Complex.im).det),
  ComplexGeometry.Smooth (ComplexGeometry.originalGraphAtlas a Z hZ hY).charts (ComplexGeometry.realProductCharts a)
      id ∧
    ComplexGeometry.Smooth (ComplexGeometry.realProductCharts a) (ComplexGeometry.originalGraphAtlas a Z hZ hY).charts
      id
ComplexGeometry.originalGraphAtlas_sections : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [inst_3 : FiniteDimensional ℂ E]
  (a : ComplexGeometry.Atlas E B) {r : ℕ} (Z : B → Matrix (Fin r) (Fin r) ℂ)
  (hZ : ∀ (i j : Fin r), ComplexGeometry.Hol a.charts inferInstance fun b => Z b i j)
  (hY : ∀ (b : B), IsUnit ((Z b).map Complex.im).det) (x : ComplexGeometry.GraphReal r),
  ComplexGeometry.Hol a.charts (ComplexGeometry.originalGraphAtlas a Z hZ hY).charts fun b => (b, x)
ComplexGeometry.originalGraphCoordinate : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          (a : ComplexGeometry.Atlas E B) →
            {r : ℕ} →
              (Z : B → Matrix (Fin r) (Fin r) ℂ) →
                (∀ (i j : Fin r), ComplexGeometry.Hol a.charts inferInstance fun b => Z b i j) →
                  (∀ (b : B), IsUnit ((Z b).map Complex.im).det) → B × ComplexGeometry.GraphReal r ≃ₜ B × (Fin r → ℂ)
ComplexGeometry.originalGraphCoordinate_biholomorphic : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [inst_3 : FiniteDimensional ℂ E]
  (a : ComplexGeometry.Atlas E B) {r : ℕ} (Z : B → Matrix (Fin r) (Fin r) ℂ)
  (hZ : ∀ (i j : Fin r), ComplexGeometry.Hol a.charts inferInstance fun b => Z b i j)
  (hY : ∀ (b : B), IsUnit ((Z b).map Complex.im).det),
  ComplexGeometry.Bihol (ComplexGeometry.originalGraphAtlas a Z hZ hY).charts
    (ComplexGeometry.originalGraphProductCharts a r) (ComplexGeometry.originalGraphCoordinate a Z hZ hY)
ComplexGeometry.originalGraphCoordinate_smooth : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [FiniteDimensional ℂ E] (a : ComplexGeometry.Atlas E B)
  {r : ℕ} (Z : B → Matrix (Fin r) (Fin r) ℂ)
  (hZ : ∀ (i j : Fin r), ComplexGeometry.Hol a.charts inferInstance fun b => Z b i j)
  (hY : ∀ (b : B), IsUnit ((Z b).map Complex.im).det),
  ComplexGeometry.Smooth (ComplexGeometry.realProductCharts a) (ComplexGeometry.originalGraphProductCharts a r)
      ⇑(ComplexGeometry.originalGraphCoordinate a Z hZ hY) ∧
    ComplexGeometry.Smooth (ComplexGeometry.originalGraphProductCharts a r) (ComplexGeometry.realProductCharts a)
      ⇑(ComplexGeometry.originalGraphCoordinate a Z hZ hY).symm
ComplexGeometry.originalGraphFamily : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          [FiniteDimensional ℂ E] →
            (a : ComplexGeometry.Atlas E B) →
              {r : ℕ} →
                (Z : B → Matrix (Fin r) (Fin r) ℂ) →
                  (∀ (i j : Fin r), ComplexGeometry.Hol a.charts inferInstance fun b => Z b i j) →
                    (∀ (b : B), IsUnit ((Z b).map Complex.im).det) →
                      ComplexGeometry.HolomorphicPeriodFamily (Fin r → ℂ) a (ComplexGeometry.normalizedRealForm r)
ComplexGeometry.originalGraphFamily_frame : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [inst_3 : FiniteDimensional ℂ E]
  (a : ComplexGeometry.Atlas E B) {r : ℕ} (Z : B → Matrix (Fin r) (Fin r) ℂ)
  (hZ : ∀ (i j : Fin r), ComplexGeometry.Hol a.charts inferInstance fun b => Z b i j)
  (hY : ∀ (b : B), IsUnit ((Z b).map Complex.im).det),
  (ComplexGeometry.Hol a.charts inferInstance fun b => ComplexGeometry.originalGraphFrame (Z b)) ∧
    ∀ (b : B),
      Function.Injective ⇑(ComplexGeometry.originalGraphFrame (Z b)) ∧
        (↑(ComplexGeometry.originalGraphFrame (Z b))).range = (ComplexGeometry.originalGraphFamily a Z hZ hY).plane b
ComplexGeometry.originalGraphFamily_plane : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [inst_3 : FiniteDimensional ℂ E]
  (a : ComplexGeometry.Atlas E B) {r : ℕ} (Z : B → Matrix (Fin r) (Fin r) ℂ)
  (hZ : ∀ (i j : Fin r), ComplexGeometry.Hol a.charts inferInstance fun b => Z b i j)
  (hY : ∀ (b : B), IsUnit ((Z b).map Complex.im).det) (b : B),
  (ComplexGeometry.originalGraphFamily a Z hZ hY).plane b = ComplexGeometry.originalGraphPlane (Z b)
ComplexGeometry.originalGraphFrame : {r : ℕ} →
  Matrix (Fin r) (Fin r) ℂ → (Fin r → ℂ) →L[ℂ] ComplexGeometry.GraphComplex r
ComplexGeometry.originalGraphFrame_apply : ∀ {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ) (v : Fin r → ℂ),
  (ComplexGeometry.originalGraphFrame Z) v = (v, -Z.mulVec v)
ComplexGeometry.originalGraphMatrixInput : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          (a : ComplexGeometry.Atlas E B) →
            {r : ℕ} →
              (Z : B → Matrix (Fin r) (Fin r) ℂ) →
                (∀ (i j : Fin r), ComplexGeometry.Hol a.charts inferInstance fun b => Z b i j) →
                  (∀ (b : B), IsUnit ((Z b).map Complex.im).det) →
                    ComplexGeometry.QuotientMatrixInput a (ComplexGeometry.normalizedRealForm r)
ComplexGeometry.originalGraphPlane : {r : ℕ} →
  Matrix (Fin r) (Fin r) ℂ → Submodule ℂ (ComplexGeometry.GraphComplex r)
ComplexGeometry.originalGraphPlane_conjugate : ∀ {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ),
  ComplexGeometry.conjugate (ComplexGeometry.normalizedRealForm r) (ComplexGeometry.originalGraphPlane Z) =
    ComplexGeometry.originalGraphPlane (Z.map ⇑(starRingEnd ℂ))
ComplexGeometry.originalGraphPlane_exchange : ∀ {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ),
  ComplexGeometry.originalGraphPlane Z =
    Submodule.comap (↑↑(ComplexGeometry.graphBlockExchange r)) (ComplexGeometry.normalizedPlane r Z)
ComplexGeometry.originalGraphPlane_mem : ∀ {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ)
  (v : ComplexGeometry.GraphComplex r), v ∈ ComplexGeometry.originalGraphPlane Z ↔ v.2 = -Z.mulVec v.1
ComplexGeometry.originalGraphPlane_transverse_iff : ∀ {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ),
  IsCompl (ComplexGeometry.originalGraphPlane Z)
      (ComplexGeometry.conjugate (ComplexGeometry.normalizedRealForm r) (ComplexGeometry.originalGraphPlane Z)) ↔
    IsUnit (Z.map Complex.im).det
ComplexGeometry.originalGraphProductCharts : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          ComplexGeometry.Atlas E B → (r : ℕ) → ChartedSpace (E × (Fin r → ℂ)) (B × (Fin r → ℂ))
ComplexGeometry.originalGraphQuotientFrame : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          [inst_3 : FiniteDimensional ℂ E] →
            (a : ComplexGeometry.Atlas E B) →
              {r : ℕ} →
                (Z : B → Matrix (Fin r) (Fin r) ℂ) →
                  (hZ : ∀ (i j : Fin r), ComplexGeometry.Hol a.charts inferInstance fun b => Z b i j) →
                    (hY : ∀ (b : B), IsUnit ((Z b).map Complex.im).det) →
                      ComplexGeometry.QuotientFrame (ComplexGeometry.originalGraphFamily a Z hZ hY)
ComplexGeometry.periodChart : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type uF} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                (P : ComplexGeometry.HolomorphicPeriodFamily F a R) →
                                  (Q : ComplexGeometry.QuotientFrame P) →
                                    (e : OpenPartialHomeomorph B E) →
                                      e.source ⊆ ↑Q.domain →
                                        [FiniteDimensional ℂ E] →
                                          [FiniteDimensional ℝ V] →
                                            [FiniteDimensional ℂ W] →
                                              [FiniteDimensional ℂ F] → OpenPartialHomeomorph (B × V) (E × F)
ComplexGeometry.periodChart_apply : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type uV}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type uF}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (Q : ComplexGeometry.QuotientFrame P) (e : OpenPartialHomeomorph B E) (he : e.source ⊆ ↑Q.domain) (b : B) (x : V),
  ↑(ComplexGeometry.periodChart P Q e he) (b, x) = (↑e b, (Q.matrix b) (R.embed x))
ComplexGeometry.periodChart_real_smooth : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type uV}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type uF}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (Q : ComplexGeometry.QuotientFrame P) (e : OpenPartialHomeomorph B E) (he : e.source ⊆ ↑Q.domain),
  ComplexGeometry.HolOn a.charts inferInstance (↑e) e.source →
    ComplexGeometry.HolOn inferInstance a.charts (↑e.symm) e.target →
      ContMDiffOn (modelWithCornersSelf ℝ (E × V)) (modelWithCornersSelf ℝ (E × F)) (↑⊤)
          (↑(ComplexGeometry.periodChart P Q e he)) (ComplexGeometry.periodChart P Q e he).source ∧
        ContMDiffOn (modelWithCornersSelf ℝ (E × F)) (modelWithCornersSelf ℝ (E × V)) (↑⊤)
          (↑(ComplexGeometry.periodChart P Q e he).symm) (ComplexGeometry.periodChart P Q e he).target
ComplexGeometry.periodChart_source_target : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type uV}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type uF}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (Q : ComplexGeometry.QuotientFrame P) (e : OpenPartialHomeomorph B E) (he : e.source ⊆ ↑Q.domain),
  (ComplexGeometry.periodChart P Q e he).source = e.source ×ˢ Set.univ ∧
    (ComplexGeometry.periodChart P Q e he).target = e.target ×ˢ Set.univ
ComplexGeometry.periodChart_symm_apply : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type uV}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type uF}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (Q : ComplexGeometry.QuotientFrame P) (e : OpenPartialHomeomorph B E) (he : e.source ⊆ ↑Q.domain) (z : E)
  (hz : z ∈ e.target) (w : F),
  ↑(ComplexGeometry.periodChart P Q e he).symm (z, w) =
    (↑e.symm z, (ComplexGeometry.frameRealEquiv P Q (↑e.symm z) ⋯).symm w)
ComplexGeometry.periodChart_transition : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type uV}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type uF}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (Q₀ Q₁ : ComplexGeometry.QuotientFrame P) (e₀ e₁ : OpenPartialHomeomorph B E) (h₀ : e₀.source ⊆ ↑Q₀.domain)
  (h₁ : e₁.source ⊆ ↑Q₁.domain) (z : E) (hz : z ∈ e₀.target) (hz₁ : ↑e₀.symm z ∈ e₁.source) (w : F),
  ↑(ComplexGeometry.periodChart P Q₁ e₁ h₁) (↑(ComplexGeometry.periodChart P Q₀ e₀ h₀).symm (z, w)) =
    (↑e₁ (↑e₀.symm z), (ComplexGeometry.frameChange P Q₀ Q₁ (↑e₀.symm z) ⋯) w)
ComplexGeometry.period_choice_independent : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type uV}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type uF}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  (a : ComplexGeometry.Atlas E B) (R : ComplexGeometry.RealForm V W)
  (P P' : ComplexGeometry.HolomorphicPeriodFamily F a R),
  (∀ (b : B), P.plane b = P'.plane b) →
    ComplexGeometry.Hol (ComplexGeometry.vectorAtlas P).charts (ComplexGeometry.vectorAtlas P').charts id ∧
      ComplexGeometry.Hol (ComplexGeometry.vectorAtlas P').charts (ComplexGeometry.vectorAtlas P).charts id
ComplexGeometry.period_form_inertia : ∀ (n p q : ℕ) (X Y : Matrix (Fin n) (Fin n) ℝ),
  IsUnit Y.det →
    ComplexGeometry.HasInertia (fun y => y ⬝ᵥ Y.mulVec y) p q →
      ComplexGeometry.HasInertia
        (fun v => (v.1 + X.mulVec v.2) ⬝ᵥ Y⁻¹.mulVec (v.1 + X.mulVec v.2) + v.2 ⬝ᵥ Y.mulVec v.2) (2 * p) (2 * q)
ComplexGeometry.planeComplexStructureEquiv : {V : Type uV} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type uW} →
        [inst_2 : NormedAddCommGroup W] →
          [inst_3 : NormedSpace ℂ W] →
            (R : ComplexGeometry.RealForm V W) →
              [FiniteDimensional ℝ V] →
                [FiniteDimensional ℂ W] →
                  { P // IsCompl P (ComplexGeometry.conjugate R P) } ≃ ComplexGeometry.ComplexStructure
ComplexGeometry.plane_half_dimension : ∀ {V : Type uV} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  {W : Type uW} [inst_2 : NormedAddCommGroup W] [inst_3 : NormedSpace ℂ W] (R : ComplexGeometry.RealForm V W)
  [fdV : FiniteDimensional ℝ V] [fdW : FiniteDimensional ℂ W] (P : Submodule ℂ W),
  IsCompl P (ComplexGeometry.conjugate R P) → Module.finrank ℝ V = 2 * Module.finrank ℂ ↥P
ComplexGeometry.powerSeries_descent : ∀ (m : ℕ),
  0 < m →
    ∀ (r : ℝ),
      0 < r →
        ∀ (f : ℂ → ℂ),
          DifferentiableOn ℂ f (Metric.ball 0 r) →
            (∀ (z : ℂ), z ^ m = 1 → ∀ w ∈ Metric.ball 0 r, f (z * w) = f w) →
              ∃ H, DifferentiableOn ℂ H (Metric.ball 0 (r ^ m)) ∧ ∀ z ∈ Metric.ball 0 r, f z = H (z ^ m)
ComplexGeometry.properlyDiscontinuous_of_compact_preimage : ∀ {G : Type u} [inst : Group G] {X : Type v}
  [inst_1 : TopologicalSpace X] {Y : Type w} [inst_2 : TopologicalSpace Y] [inst_3 : MulAction G X]
  [inst_4 : MulAction G Y] [ProperlyDiscontinuousSMul G X] (p : X → Y),
  Continuous p →
    Function.Surjective p →
      (∀ (g : G) (x : X), p (g • x) = g • p x) →
        (∀ (K : Set Y), IsCompact K → IsCompact (p ⁻¹' K)) → ProperlyDiscontinuousSMul G Y
ComplexGeometry.quotientAtlas : {E : Type uE} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℂ E] →
      {M : Type u} →
        [inst_2 : TopologicalSpace M] →
          {Q : Type v} →
            [inst_3 : TopologicalSpace Q] →
              {G : Type w} →
                [inst_4 : Group G] →
                  [inst_5 : MulAction G M] →
                    {q : M → Q} →
                      (a : ComplexGeometry.Atlas E M) →
                        IsQuotientCoveringMap q G →
                          (∀ (g : G), ComplexGeometry.Hol a.charts a.charts fun x => g • x) → ComplexGeometry.Atlas E Q
ComplexGeometry.quotientAtlas_charts : ∀ {E : Type uE} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  {M : Type u} [inst_2 : TopologicalSpace M] {Q : Type v} [inst_3 : TopologicalSpace Q] {G : Type w} [inst_4 : Group G]
  [inst_5 : MulAction G M] (a : ComplexGeometry.Atlas E M) {q : M → Q} (hq : IsQuotientCoveringMap q G)
  (hG : ∀ (g : G), ComplexGeometry.Hol a.charts a.charts fun x => g • x),
  (ComplexGeometry.quotientAtlas a hq hG).charts = CoveringQuotient.chartedSpace hq
ComplexGeometry.quotientAtlas_unique : ∀ {E : Type uE} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  {M : Type u} [inst_2 : TopologicalSpace M] {Q : Type v} [inst_3 : TopologicalSpace Q] {G : Type w} [inst_4 : Group G]
  [inst_5 : MulAction G M] (a : ComplexGeometry.Atlas E M) {q : M → Q} (hq : IsQuotientCoveringMap q G)
  (hG : ∀ (g : G), ComplexGeometry.Hol a.charts a.charts fun x => g • x) (b : ComplexGeometry.Atlas E Q),
  ComplexGeometry.Hol a.charts b.charts q →
    (∀ (x : M),
        ComplexGeometry.HolOn b.charts a.charts (↑(CoveringQuotient.localInverse hq x))
          (CoveringQuotient.localInverse hq x).source) →
      ComplexGeometry.Hol b.charts (ComplexGeometry.quotientAtlas a hq hG).charts id ∧
        ComplexGeometry.Hol (ComplexGeometry.quotientAtlas a hq hG).charts b.charts id
ComplexGeometry.quotientBundleAtlas : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type uF} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                (P : ComplexGeometry.HolomorphicPeriodFamily F a R) →
                                  [FiniteDimensional ℂ E] →
                                    [FiniteDimensional ℝ V] →
                                      [FiniteDimensional ℂ W] →
                                        [FiniteDimensional ℂ F] →
                                          ComplexGeometry.Atlas (E × F) (ComplexGeometry.QuotientBundle P)
ComplexGeometry.quotientBundleChart : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type uF} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                (P : ComplexGeometry.HolomorphicPeriodFamily F a R) →
                                  (Q : ComplexGeometry.QuotientFrame P) →
                                    (e : OpenPartialHomeomorph B E) →
                                      e.source ⊆ ↑Q.domain →
                                        [FiniteDimensional ℂ E] →
                                          [FiniteDimensional ℝ V] →
                                            [FiniteDimensional ℂ W] →
                                              [FiniteDimensional ℂ F] →
                                                OpenPartialHomeomorph (ComplexGeometry.QuotientBundle P) (E × F)
ComplexGeometry.quotientBundleChart_holomorphic : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [inst_3 : FiniteDimensional ℂ E] {V : Type uV}
  [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace ℝ V] [inst_6 : FiniteDimensional ℝ V] {W : Type uW}
  [inst_7 : NormedAddCommGroup W] [inst_8 : NormedSpace ℂ W] [inst_9 : FiniteDimensional ℂ W] {F : Type uF}
  [inst_10 : NormedAddCommGroup F] [inst_11 : NormedSpace ℂ F] [inst_12 : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (Q : ComplexGeometry.QuotientFrame P) (e : OpenPartialHomeomorph B E) (he : e.source ⊆ ↑Q.domain),
  ComplexGeometry.HolOn a.charts inferInstance (↑e) e.source →
    ComplexGeometry.HolOn inferInstance a.charts (↑e.symm) e.target →
      ComplexGeometry.HolOn (ComplexGeometry.quotientBundleAtlas P).charts inferInstance
          (↑(ComplexGeometry.quotientBundleChart P Q e he)) (ComplexGeometry.quotientBundleChart P Q e he).source ∧
        ComplexGeometry.HolOn inferInstance (ComplexGeometry.quotientBundleAtlas P).charts
          (↑(ComplexGeometry.quotientBundleChart P Q e he).symm) (ComplexGeometry.quotientBundleChart P Q e he).target
ComplexGeometry.quotientBundleChart_mk : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [inst_3 : FiniteDimensional ℂ E] {V : Type uV}
  [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace ℝ V] [inst_6 : FiniteDimensional ℝ V] {W : Type uW}
  [inst_7 : NormedAddCommGroup W] [inst_8 : NormedSpace ℂ W] [inst_9 : FiniteDimensional ℂ W] {F : Type uF}
  [inst_10 : NormedAddCommGroup F] [inst_11 : NormedSpace ℂ F] [inst_12 : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (Q : ComplexGeometry.QuotientFrame P) (e : OpenPartialHomeomorph B E) (he : e.source ⊆ ↑Q.domain),
  ∀ b ∈ e.source, ∀ (w : W), ↑(ComplexGeometry.quotientBundleChart P Q e he) ⟦(b, w)⟧ = (↑e b, (Q.matrix b) w)
ComplexGeometry.quotientBundleRel : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type uF} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                ComplexGeometry.HolomorphicPeriodFamily F a R → Setoid (B × W)
ComplexGeometry.quotient_hol_iff : ∀ {E : Type uE} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  {M : Type u} [inst_2 : TopologicalSpace M] {Q : Type v} [inst_3 : TopologicalSpace Q] {G : Type w} [inst_4 : Group G]
  [inst_5 : MulAction G M] (a : ComplexGeometry.Atlas E M) {q : M → Q} (hq : IsQuotientCoveringMap q G)
  (hG : ∀ (g : G), ComplexGeometry.Hol a.charts a.charts fun x => g • x) {F : Type uF} [inst_6 : NormedAddCommGroup F]
  [inst_7 : NormedSpace ℂ F] {Y : Type uB} [inst_8 : TopologicalSpace Y] (b : ComplexGeometry.Atlas F Y) (f : Q → Y),
  ComplexGeometry.Hol (ComplexGeometry.quotientAtlas a hq hG).charts b.charts f ↔
    ComplexGeometry.Hol a.charts b.charts (f ∘ q)
ComplexGeometry.quotient_intertwines : ∀ {V : Type uV} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  {W : Type uW} [inst_2 : NormedAddCommGroup W] [inst_3 : NormedSpace ℂ W] (R : ComplexGeometry.RealForm V W)
  [fdV : FiniteDimensional ℝ V] [fdW : FiniteDimensional ℂ W] (P : Submodule ℂ W)
  (hP : IsCompl P (ComplexGeometry.conjugate R P)) (v : V),
  P.mkQ (R.embed (↑((ComplexGeometry.planeComplexStructureEquiv R) ⟨P, hP⟩) v)) = Complex.I • P.mkQ (R.embed v)
ComplexGeometry.quotient_locally_biholomorphic : ∀ {E : Type uE} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℂ E] {M : Type u} [inst_2 : TopologicalSpace M] {Q : Type v} [inst_3 : TopologicalSpace Q]
  {G : Type w} [inst_4 : Group G] [inst_5 : MulAction G M] (a : ComplexGeometry.Atlas E M) {q : M → Q}
  (hq : IsQuotientCoveringMap q G) (hG : ∀ (g : G), ComplexGeometry.Hol a.charts a.charts fun x => g • x),
  ComplexGeometry.Hol a.charts (ComplexGeometry.quotientAtlas a hq hG).charts q ∧
    ∀ (x : M),
      ComplexGeometry.HolOn (ComplexGeometry.quotientAtlas a hq hG).charts a.charts
        (↑(CoveringQuotient.localInverse hq x)) (CoveringQuotient.localInverse hq x).source
ComplexGeometry.quotient_separation : ∀ {G : Type u} [inst : Group G] {Y : Type w} [inst_1 : TopologicalSpace Y]
  [inst_2 : MulAction G Y] [ContinuousConstSMul G Y] [ProperlyDiscontinuousSMul G Y] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y],
  T2Space (MulAction.orbitRel.Quotient G Y) ∧ SecondCountableTopology (MulAction.orbitRel.Quotient G Y)
ComplexGeometry.ramification_derivative : ∀ (m : ℕ),
  1 < m →
    deriv (fun z => z ^ m) 0 = 0 ∧
      ¬Manifold.IsSubmersionAt (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) 1 (fun z => z ^ m) 0
ComplexGeometry.re_complexify : ∀ {V : Type uV} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_2 : NormedAddCommGroup W] [inst_3 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {V' : Type w} [inst_4 : NormedAddCommGroup V'] [inst_5 : NormedSpace ℝ V']
  [FiniteDimensional ℝ V'] {W' : Type uW} [inst_7 : NormedAddCommGroup W'] [inst_8 : NormedSpace ℂ W']
  [FiniteDimensional ℂ W'] {R : ComplexGeometry.RealForm V W} {R' : ComplexGeometry.RealForm V' W'} (A : V →L[ℝ] V')
  (w : W), R'.re ((ComplexGeometry.complexify R R' A) w) = A (R.re w)
ComplexGeometry.realGaugeDelta : {V : Type uV} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type uW} →
        [inst_2 : NormedAddCommGroup W] →
          [inst_3 : NormedSpace ℂ W] →
            {F : Type uF} →
              [inst_4 : NormedAddCommGroup F] →
                [inst_5 : NormedSpace ℂ F] →
                  {R : ComplexGeometry.RealForm V W} →
                    (D : ComplexGeometry.RealAffineGaugeData R) →
                      [FiniteDimensional ℝ V] →
                        [FiniteDimensional ℂ W] →
                          [FiniteDimensional ℂ F] →
                            (a b : ℝ) → (y : ℝ → ℝ) → (∀ r ∈ Set.Ioo a b, D.height < y r) → ℝ × ↑(Set.Ioo a b) → V
ComplexGeometry.realGaugeDelta_continuous : ∀ {V : Type uV} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  [inst_2 : FiniteDimensional ℝ V] {W : Type uW} [inst_3 : NormedAddCommGroup W] [inst_4 : NormedSpace ℂ W]
  [inst_5 : FiniteDimensional ℂ W] {F : Type uF} [inst_6 : NormedAddCommGroup F] [inst_7 : NormedSpace ℂ F]
  [inst_8 : FiniteDimensional ℂ F] {R : ComplexGeometry.RealForm V W} (D : ComplexGeometry.RealAffineGaugeData R)
  (a b : ℝ) (y : ℝ → ℝ) (hy : ∀ r ∈ Set.Ioo a b, D.height < y r),
  ContinuousOn y (Set.Ioo a b) → Continuous (ComplexGeometry.realGaugeDelta D a b y hy)
ComplexGeometry.realGaugeDelta_exact_covariance : ∀ {V : Type uV} [inst : NormedAddCommGroup V]
  [inst_1 : NormedSpace ℝ V] [inst_2 : FiniteDimensional ℝ V] {W : Type uW} [inst_3 : NormedAddCommGroup W]
  [inst_4 : NormedSpace ℂ W] [inst_5 : FiniteDimensional ℂ W] {F : Type uF} [inst_6 : NormedAddCommGroup F]
  [inst_7 : NormedSpace ℂ F] [inst_8 : FiniteDimensional ℂ F] {R : ComplexGeometry.RealForm V W}
  (D : ComplexGeometry.RealAffineGaugeData R) (a b : ℝ) (y : ℝ → ℝ) (hy : ∀ r ∈ Set.Ioo a b, D.height < y r) (θ : ℝ)
  (r : ↑(Set.Ioo a b)),
  ComplexGeometry.realGaugeDelta D a b y hy (θ + 1, r) =
    ComplexGeometry.realGaugeDelta D a b y hy (θ, r) + D.nilpotent (ComplexGeometry.realGaugeDelta D a b y hy (θ, r))
ComplexGeometry.realGaugeDelta_formula : ∀ {V : Type uV} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  [inst_2 : FiniteDimensional ℝ V] {W : Type uW} [inst_3 : NormedAddCommGroup W] [inst_4 : NormedSpace ℂ W]
  [inst_5 : FiniteDimensional ℂ W] {F : Type uF} [inst_6 : NormedAddCommGroup F] [inst_7 : NormedSpace ℂ F]
  [inst_8 : FiniteDimensional ℂ F] {R : ComplexGeometry.RealForm V W} (D : ComplexGeometry.RealAffineGaugeData R)
  (a b : ℝ) (y : ℝ → ℝ) (hy : ∀ r ∈ Set.Ioo a b, D.height < y r) (θ : ℝ) (r : ↑(Set.Ioo a b)),
  have s := ⟨↑θ + Complex.I * ↑(y ↑r), ⋯⟩;
  ComplexGeometry.realGaugeDelta D a b y hy (θ, r) =
    (ComplexGeometry.realPeriodEquiv R (D.period ↑s) ⋯).symm
      ((D.period ↑s) (ComplexGeometry.boundaryPolynomial D ↑s - ComplexGeometry.boundaryPolynomial D ↑θ))
ComplexGeometry.realGaugeDelta_smooth : ∀ {V : Type uV} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  [inst_2 : FiniteDimensional ℝ V] {W : Type uW} [inst_3 : NormedAddCommGroup W] [inst_4 : NormedSpace ℂ W]
  [inst_5 : FiniteDimensional ℂ W] {F : Type uF} [inst_6 : NormedAddCommGroup F] [inst_7 : NormedSpace ℂ F]
  [inst_8 : FiniteDimensional ℂ F] {R : ComplexGeometry.RealForm V W} (D : ComplexGeometry.RealAffineGaugeData R)
  (a b : ℝ) (y : ℝ → ℝ) (hy : ∀ r ∈ Set.Ioo a b, D.height < y r),
  ContDiffOn ℝ (↑⊤) y (Set.Ioo a b) →
    ∃ δ,
      ContDiffOn ℝ (↑⊤) δ (Set.univ ×ˢ Set.Ioo a b) ∧
        ∀ (θ r : ℝ),
          r ∈ Set.Ioo a b → ∀ (hr : r ∈ Set.Ioo a b), δ (θ, r) = ComplexGeometry.realGaugeDelta D a b y hy (θ, ⟨r, hr⟩)
ComplexGeometry.realGauge_sections_covariant : ∀ {V : Type uV} [inst : NormedAddCommGroup V]
  [inst_1 : NormedSpace ℝ V] [inst_2 : FiniteDimensional ℝ V] {W : Type uW} [inst_3 : NormedAddCommGroup W]
  [inst_4 : NormedSpace ℂ W] [inst_5 : FiniteDimensional ℂ W] {F : Type uF} [inst_6 : NormedAddCommGroup F]
  [inst_7 : NormedSpace ℂ F] [inst_8 : FiniteDimensional ℂ F] {R : ComplexGeometry.RealForm V W}
  (D : ComplexGeometry.RealAffineGaugeData R) (s : ↥(ComplexGeometry.LogStrip D.height)) (θ : ℝ),
  ComplexGeometry.naturalRealSection D (θ + 1) =
      ComplexGeometry.naturalRealSection D θ + D.nilpotent (ComplexGeometry.naturalRealSection D θ) + D.shift ∧
    ComplexGeometry.holomorphicRealSection D ⟨↑s + 1, ⋯⟩ =
      ComplexGeometry.holomorphicRealSection D s + D.nilpotent (ComplexGeometry.holomorphicRealSection D s) + D.shift
ComplexGeometry.realGraphInverse : {r : ℕ} → Matrix (Fin r) (Fin r) ℂ → (Fin r → ℂ) → (Fin r → ℝ) × (Fin r → ℝ)
ComplexGeometry.realGraphInverse_left : ∀ {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ),
  IsUnit (Z.map Complex.im).det →
    Function.LeftInverse (ComplexGeometry.realGraphInverse Z) (ComplexGeometry.realGraphPeriod Z)
ComplexGeometry.realGraphInverse_right : ∀ {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ),
  IsUnit (Z.map Complex.im).det →
    Function.RightInverse (ComplexGeometry.realGraphInverse Z) (ComplexGeometry.realGraphPeriod Z)
ComplexGeometry.realGraphPeriod : {r : ℕ} → Matrix (Fin r) (Fin r) ℂ → (Fin r → ℝ) × (Fin r → ℝ) → Fin r → ℂ
ComplexGeometry.realGraphPeriod_bijective_iff : ∀ {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ),
  Function.Bijective (ComplexGeometry.realGraphPeriod Z) ↔ IsUnit (Z.map Complex.im).det
ComplexGeometry.realLatticeShear : {r : ℕ} →
  Matrix (Fin r) (Fin r) ℤ → (Fin r → ℤ) → (Fin (r + 1) → ℝ) → Fin (r + 1) → ℝ
ComplexGeometry.realMatrixOperator : {n : ℕ} → Matrix (Fin n) (Fin n) ℝ → (Fin n → ℝ) →L[ℝ] Fin n → ℝ
ComplexGeometry.realMatrixOperator_apply : ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ),
  (ComplexGeometry.realMatrixOperator A) v = A.mulVec v
ComplexGeometry.realPeriodEquiv : {V : Type uV} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type uW} →
        [inst_2 : NormedAddCommGroup W] →
          [inst_3 : NormedSpace ℂ W] →
            {F : Type uF} →
              [inst_4 : NormedAddCommGroup F] →
                [inst_5 : NormedSpace ℂ F] →
                  (R : ComplexGeometry.RealForm V W) →
                    [FiniteDimensional ℝ V] →
                      [FiniteDimensional ℂ W] →
                        [FiniteDimensional ℂ F] → (L : W →L[ℂ] F) → Function.Bijective (⇑L ∘ ⇑R.embed) → V ≃L[ℝ] F
ComplexGeometry.realPeriodEquiv_apply : ∀ {V : Type uV} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  [inst_2 : FiniteDimensional ℝ V] {W : Type uW} [inst_3 : NormedAddCommGroup W] [inst_4 : NormedSpace ℂ W]
  [inst_5 : FiniteDimensional ℂ W] {F : Type uF} [inst_6 : NormedAddCommGroup F] [inst_7 : NormedSpace ℂ F]
  [inst_8 : FiniteDimensional ℂ F] (R : ComplexGeometry.RealForm V W) (L : W →L[ℂ] F)
  (hL : Function.Bijective (⇑L ∘ ⇑R.embed)) (v : V), (ComplexGeometry.realPeriodEquiv R L hL) v = L (R.embed v)
ComplexGeometry.realProductCharts : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} → [inst_3 : NormedAddCommGroup V] → ComplexGeometry.Atlas E B → ChartedSpace (E × V) (B × V)
ComplexGeometry.realQuotientEquiv : {V : Type uV} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type uW} →
        [inst_2 : NormedAddCommGroup W] →
          [inst_3 : NormedSpace ℂ W] →
            (R : ComplexGeometry.RealForm V W) →
              (P : Submodule ℂ W) → IsCompl P (ComplexGeometry.conjugate R P) → V ≃ₗ[ℝ] W ⧸ P
ComplexGeometry.realQuotientEquiv_apply : ∀ {V : Type uV} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  {W : Type uW} [inst_2 : NormedAddCommGroup W] [inst_3 : NormedSpace ℂ W] (R : ComplexGeometry.RealForm V W)
  [fdV : FiniteDimensional ℝ V] [fdW : FiniteDimensional ℂ W] (P : Submodule ℂ W)
  (hP : IsCompl P (ComplexGeometry.conjugate R P)) (v : V),
  (ComplexGeometry.realQuotientEquiv R P hP) v = P.mkQ (R.embed v)
ComplexGeometry.real_affine_gauge_sections : ∀ {E : Type u} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {F : Type v} [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℝ F] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ F] {J : Type w} [inst_6 : TopologicalSpace J] (M : E ≃L[ℝ] E) (d : E) (P : ℝ → J → E ≃L[ℝ] F)
  (k : ℝ → E) (A : ℝ → J → F),
  (∀ (θ : ℝ) (r : J) (x : E), (P (θ + 1) r) (M x) = (P θ r) x) →
    (∀ (θ : ℝ), k (θ + 1) = M (k θ) + d) →
      (∀ (θ : ℝ) (r : J), A (θ + 1) r = A θ r + (P (θ + 1) r) d) →
        (Continuous fun p => ↑(P p.1 p.2)) →
          (Continuous fun p => A p.1 p.2) →
            Continuous k →
              (∀ (θ : ℝ) (r : J), (P (θ + 1) r).symm (A (θ + 1) r) = M ((P θ r).symm (A θ r)) + d) ∧
                (∀ (θ : ℝ) (r : J), (P (θ + 1) r).symm (A (θ + 1) r) - k (θ + 1) - M ((P θ r).symm (A θ r) - k θ) = 0) ∧
                  Continuous fun p => (P p.1 p.2).symm (A p.1 p.2) - k p.1
ComplexGeometry.real_bijective_kernel_period : ∀ {V : Type uV} [inst : NormedAddCommGroup V]
  [inst_1 : NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : Type uW} [inst_3 : NormedAddCommGroup W]
  [inst_4 : NormedSpace ℂ W] [FiniteDimensional ℂ W] {F : Type uF} [inst_6 : NormedAddCommGroup F]
  [inst_7 : NormedSpace ℂ F] [FiniteDimensional ℂ F] (R : ComplexGeometry.RealForm V W) (L : W →L[ℂ] F),
  (Function.Bijective fun v => L (R.embed v)) →
    Function.Surjective ⇑L ∧
      IsCompl (↑L).ker (ComplexGeometry.conjugate R (↑L).ker) ∧ Module.finrank ℂ ↥(↑L).ker = Module.finrank ℂ F
ComplexGeometry.residualLatticeAction : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {a : ComplexGeometry.Atlas E B} →
                  {G : Type uG} →
                    [inst_5 : Group G] →
                      [inst_6 : MulAction G B] →
                        {T : Type uT} →
                          [inst_7 : Group T] →
                            [inst_8 : MulAction T B] →
                              (D : ComplexGeometry.ConstantAffineAction a V T) →
                                (Λ : Submodule ℤ V) →
                                  [FiniteDimensional ℂ E] →
                                    [FiniteDimensional ℝ V] →
                                      ComplexGeometry.ExactLatticeExtension D Λ →
                                        (b : B) → MulAction (↥(MulAction.stabilizer G b)) (V ⧸ Λ)
ComplexGeometry.residualLatticeAction_apply : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [inst_3 : FiniteDimensional ℂ E] {V : Type uV}
  [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace ℝ V] [inst_6 : FiniteDimensional ℝ V]
  {a : ComplexGeometry.Atlas E B} {G : Type uG} [inst_7 : Group G] [inst_8 : MulAction G B] {T : Type uT}
  [inst_9 : Group T] [inst_10 : MulAction T B] (D : ComplexGeometry.ConstantAffineAction a V T) (Λ : Submodule ℤ V)
  (K : ComplexGeometry.ExactLatticeExtension D Λ) (b : B) (g : ↥(MulAction.stabilizer G b)) (lift : T),
  K.project lift = ↑g → ∀ (v : V), g • Λ.mkQ v = Λ.mkQ ((D.linear lift) v + D.shift lift)
ComplexGeometry.residualLatticeAction_free : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [inst_3 : FiniteDimensional ℂ E] {V : Type uV}
  [inst_4 : NormedAddCommGroup V] [inst_5 : NormedSpace ℝ V] [inst_6 : FiniteDimensional ℝ V]
  {a : ComplexGeometry.Atlas E B} {G : Type uG} [inst_7 : Group G] [inst_8 : MulAction G B] {T : Type uT}
  [inst_9 : Group T] [inst_10 : MulAction T B] (D : ComplexGeometry.ConstantAffineAction a V T) (Λ : Submodule ℤ V)
  (K : ComplexGeometry.ExactLatticeExtension D Λ),
  IsCancelSMul T (B × V) → ∀ (b : B), IsCancelSMul (↥(MulAction.stabilizer G b)) (V ⧸ Λ)
ComplexGeometry.residualLatticeAction_holomorphic : ∀ {B : Type uB} [inst : TopologicalSpace B] [T2Space B]
  [LocallyCompactSpace B] [SecondCountableTopology B] {E : Type uE} [inst_4 : NormedAddCommGroup E]
  [inst_5 : NormedSpace ℂ E] [inst_6 : FiniteDimensional ℂ E] {V : Type uV} [inst_7 : NormedAddCommGroup V]
  [inst_8 : NormedSpace ℝ V] [inst_9 : FiniteDimensional ℝ V] {W : Type uW} [inst_10 : NormedAddCommGroup W]
  [inst_11 : NormedSpace ℂ W] [inst_12 : FiniteDimensional ℂ W] {F : Type uF} [inst_13 : NormedAddCommGroup F]
  [inst_14 : NormedSpace ℂ F] [inst_15 : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B}
  {R : ComplexGeometry.RealForm V W} {G : Type uG} [inst_16 : Group G] [inst_17 : MulAction G B] {T : Type uT}
  [inst_18 : Group T] [inst_19 : MulAction T B] (D : ComplexGeometry.ConstantAffineAction a V T) (Λ : Submodule ℤ V)
  [inst_20 : DiscreteTopology ↥Λ] [IsZLattice ℝ Λ] (K : ComplexGeometry.ExactLatticeExtension D Λ)
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R),
  (∀ (g : T), ComplexGeometry.Covariant P P (fun b => g • b) ↑(D.linear g)) →
    ∀ (b : B) (g : ↥(MulAction.stabilizer G b)),
      ComplexGeometry.Hol (ComplexGeometry.fibreTorusAtlas P Λ b).charts (ComplexGeometry.fibreTorusAtlas P Λ b).charts
        fun v => g • v
ComplexGeometry.residualLatticeFibreTopology : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          [inst_3 : FiniteDimensional ℂ E] →
            {V : Type uV} →
              [inst_4 : NormedAddCommGroup V] →
                [inst_5 : NormedSpace ℝ V] →
                  [inst_6 : FiniteDimensional ℝ V] →
                    {a : ComplexGeometry.Atlas E B} →
                      {G : Type uG} →
                        [inst_7 : Group G] →
                          [inst_8 : MulAction G B] →
                            {T : Type uT} →
                              [inst_9 : Group T] →
                                [inst_10 : MulAction T B] →
                                  (D : ComplexGeometry.ConstantAffineAction a V T) →
                                    (Λ : Submodule ℤ V) →
                                      (K : ComplexGeometry.ExactLatticeExtension D Λ) →
                                        (b : B) → TopologicalSpace (ComplexGeometry.ResidualLatticeFibre D Λ K b)
ComplexGeometry.residualLatticeMk : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          [inst_3 : FiniteDimensional ℂ E] →
            {V : Type uV} →
              [inst_4 : NormedAddCommGroup V] →
                [inst_5 : NormedSpace ℝ V] →
                  [inst_6 : FiniteDimensional ℝ V] →
                    {a : ComplexGeometry.Atlas E B} →
                      {G : Type uG} →
                        [inst_7 : Group G] →
                          [inst_8 : MulAction G B] →
                            {T : Type uT} →
                              [inst_9 : Group T] →
                                [inst_10 : MulAction T B] →
                                  (D : ComplexGeometry.ConstantAffineAction a V T) →
                                    (Λ : Submodule ℤ V) →
                                      (K : ComplexGeometry.ExactLatticeExtension D Λ) →
                                        (b : B) → V → ComplexGeometry.ResidualLatticeFibre D Λ K b
ComplexGeometry.restrictFan : {n : ℕ} →
  {ι : Type uI} →
    (fan : ComplexGeometry.SmoothFan n ι) →
      (J : Set ι) → ComplexGeometry.IsSubfan fan J → ComplexGeometry.SmoothFan n ↑J
ComplexGeometry.restrictFan_cone : ∀ {n : ℕ} {ι : Type uI} (fan : ComplexGeometry.SmoothFan n ι) (J : Set ι)
  (hJ : ComplexGeometry.IsSubfan fan J) (i : ↑J), (ComplexGeometry.restrictFan fan J hJ).cone i = fan.cone ↑i
ComplexGeometry.rotationChart_exists : ∀ {S : Type v} [inst : TopologicalSpace S] [T2Space S]
  [SecondCountableTopology S] {G : Type u} [inst_3 : Group G] [inst_4 : MulAction G S] [ContinuousConstSMul G S]
  [surfaceProper : ProperlyDiscontinuousSMul G S] (a : ComplexGeometry.Atlas ℂ S),
  (∀ (g : G), ComplexGeometry.Hol a.charts a.charts fun p => g • p) →
    ∀ (s : S) (u : OpenPartialHomeomorph S ℂ),
      s ∈ u.source →
        ↑u s = 0 →
          ComplexGeometry.HolOn a.charts inferInstance (↑u) u.source →
            ComplexGeometry.HolOn inferInstance a.charts (↑u.symm) u.target →
              Nonempty (ComplexGeometry.RotationChart a s u)
ComplexGeometry.rotationQuotient : {S : Type v} →
  [inst : TopologicalSpace S] →
    [T2Space S] →
      [SecondCountableTopology S] →
        {G : Type u} →
          [inst_3 : Group G] →
            [inst_4 : MulAction G S] →
              [ContinuousConstSMul G S] →
                [surfaceProper : ProperlyDiscontinuousSMul G S] →
                  (a : ComplexGeometry.Atlas ℂ S) →
                    {s : S} →
                      {u : OpenPartialHomeomorph S ℂ} →
                        (c : ComplexGeometry.RotationChart a s u) →
                          Quotient (ComplexGeometry.localOrbitRel G c.coordinate.source) ≃ₜ
                            ↑(Metric.ball 0 (c.radius ^ c.order))
ComplexGeometry.rotationQuotient_mk : ∀ {S : Type v} [inst : TopologicalSpace S] [inst_1 : T2Space S]
  [inst_2 : SecondCountableTopology S] {G : Type u} [inst_3 : Group G] [inst_4 : MulAction G S]
  [inst_5 : ContinuousConstSMul G S] [surfaceProper : ProperlyDiscontinuousSMul G S] (a : ComplexGeometry.Atlas ℂ S)
  {s : S} {u : OpenPartialHomeomorph S ℂ} (c : ComplexGeometry.RotationChart a s u) (p : ↑c.coordinate.source),
  ↑((ComplexGeometry.rotationQuotient a c) ⟦p⟧) = ↑c.coordinate ↑p ^ c.order
ComplexGeometry.saturated_coordinate : ∀ {S : Type v} [inst : TopologicalSpace S] [inst_1 : T2Space S]
  [inst_2 : SecondCountableTopology S] {G : Type u} [inst_3 : Group G] [inst_4 : MulAction G S]
  [inst_5 : ContinuousConstSMul G S] [surfaceProper : ProperlyDiscontinuousSMul G S] (a : ComplexGeometry.Atlas ℂ S),
  (∀ (g : G), ComplexGeometry.Hol a.charts a.charts fun p => g • p) →
    ∀ {s : S} {u : OpenPartialHomeomorph S ℂ} (c : ComplexGeometry.RotationChart a s u),
      (∀ (g : G),
          ∀ p ∈ (fun x => g • x) '' c.coordinate.source,
            ↑(ComplexGeometry.surfaceOrbitChart a c) ⟦p⟧ = ↑c.coordinate (g⁻¹ • p) ^ c.order) ∧
        ComplexGeometry.HolOn a.charts inferInstance (fun p => ↑(ComplexGeometry.surfaceOrbitChart a c) ⟦p⟧)
          (⋃ g, (fun x => g • x) '' c.coordinate.source)
ComplexGeometry.shearCharacter : {r : ℕ} →
  Matrix (Fin r) (Fin r) ℤ → (Fin r → ℤ) → (Fin (r + 1) → ℤ) → Fin (r + 1) → ℤ
ComplexGeometry.split_derivative : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type uV}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type uF}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (Q : ComplexGeometry.QuotientFrame P) (e : OpenPartialHomeomorph B E),
  e.source ⊆ ↑Q.domain →
    ComplexGeometry.HolOn a.charts inferInstance (↑e) e.source →
      ComplexGeometry.HolOn inferInstance a.charts (↑e.symm) e.target →
        ∀ b ∈ e.source,
          ∀ (x : V) (v : E) (u : V),
            have φ := fun y => (y.1, (Q.matrix (↑e.symm y.1)) (R.embed y.2));
            (fderiv ℝ φ (↑e b, x)) (Complex.I • v, (ComplexGeometry.fibreJ P b) u) =
              Complex.I • (fderiv ℝ φ (↑e b, x)) (v, u)
ComplexGeometry.standardSymplectic : {r : ℕ} → (Fin r → ℂ) × (Fin r → ℂ) → (Fin r → ℂ) × (Fin r → ℂ) → ℂ
ComplexGeometry.subfanEmbedding : {n : ℕ} →
  {ι : Type uI} →
    (fan : ComplexGeometry.SmoothFan n ι) →
      (J : Set ι) →
        (hJ : ComplexGeometry.IsSubfan fan J) →
          ComplexGeometry.ToricFanSpace (ComplexGeometry.restrictFan fan J hJ) → ComplexGeometry.ToricFanSpace fan
ComplexGeometry.subfanEmbedding_chart : ∀ {n : ℕ} {ι : Type uI} (fan : ComplexGeometry.SmoothFan n ι) (J : Set ι)
  (hJ : ComplexGeometry.IsSubfan fan J) (i : ↑J) (p : (fan.cone ↑i).characterPoint),
  ComplexGeometry.subfanEmbedding fan J hJ
      (ComplexGeometry.toricChartMap (ComplexGeometry.restrictFan fan J hJ) i (cast ⋯ p)) =
    ComplexGeometry.toricChartMap fan (↑i) p
ComplexGeometry.subfanEmbedding_open : ∀ {n : ℕ} {ι : Type uI} (fan : ComplexGeometry.SmoothFan n ι) (J : Set ι)
  (hJ : ComplexGeometry.IsSubfan fan J),
  Topology.IsOpenEmbedding (ComplexGeometry.subfanEmbedding fan J hJ) ∧
    ComplexGeometry.Hol (ComplexGeometry.toricFanAtlas (ComplexGeometry.restrictFan fan J hJ)).charts
      (ComplexGeometry.toricFanAtlas fan).charts (ComplexGeometry.subfanEmbedding fan J hJ)
ComplexGeometry.surfaceOrbitChart : {S : Type v} →
  [inst : TopologicalSpace S] →
    [T2Space S] →
      [SecondCountableTopology S] →
        {G : Type u} →
          [inst_3 : Group G] →
            [inst_4 : MulAction G S] →
              [ContinuousConstSMul G S] →
                [surfaceProper : ProperlyDiscontinuousSMul G S] →
                  (a : ComplexGeometry.Atlas ℂ S) →
                    {s : S} →
                      {u : OpenPartialHomeomorph S ℂ} →
                        ComplexGeometry.RotationChart a s u → OpenPartialHomeomorph (MulAction.orbitRel.Quotient G S) ℂ
ComplexGeometry.surfaceOrbitChart_holomorphic : ∀ {S : Type v} [inst : TopologicalSpace S] [inst_1 : T2Space S]
  [inst_2 : SecondCountableTopology S] {G : Type u} [inst_3 : Group G] [inst_4 : MulAction G S]
  [inst_5 : ContinuousConstSMul G S] [inst_6 : ProperlyDiscontinuousSMul G S] (a : ComplexGeometry.Atlas ℂ S)
  (hG : ∀ (g : G), ComplexGeometry.Hol a.charts a.charts fun p => g • p) {s : S} {u : OpenPartialHomeomorph S ℂ}
  (c : ComplexGeometry.RotationChart a s u),
  ComplexGeometry.HolOn (ComplexGeometry.surfaceQuotientAtlas a hG).charts inferInstance
      (↑(ComplexGeometry.surfaceOrbitChart a c)) (ComplexGeometry.surfaceOrbitChart a c).source ∧
    ComplexGeometry.HolOn inferInstance (ComplexGeometry.surfaceQuotientAtlas a hG).charts
      (↑(ComplexGeometry.surfaceOrbitChart a c).symm) (ComplexGeometry.surfaceOrbitChart a c).target
ComplexGeometry.surfaceOrbitChart_source : ∀ {S : Type v} [inst : TopologicalSpace S] [inst_1 : T2Space S]
  [inst_2 : SecondCountableTopology S] {G : Type u} [inst_3 : Group G] [inst_4 : MulAction G S]
  [inst_5 : ContinuousConstSMul G S] [surfaceProper : ProperlyDiscontinuousSMul G S] (a : ComplexGeometry.Atlas ℂ S)
  {s : S} {u : OpenPartialHomeomorph S ℂ} (c : ComplexGeometry.RotationChart a s u),
  (ComplexGeometry.surfaceOrbitChart a c).source = Quotient.mk (MulAction.orbitRel G S) '' c.coordinate.source
ComplexGeometry.surfaceQuotientAtlas : {S : Type v} →
  [inst : TopologicalSpace S] →
    {G : Type u} →
      [inst_1 : Group G] →
        [inst_2 : MulAction G S] →
          [ContinuousConstSMul G S] →
            (a : ComplexGeometry.Atlas ℂ S) →
              (∀ (g : G), ComplexGeometry.Hol a.charts a.charts fun p => g • p) →
                [T2Space S] →
                  [SecondCountableTopology S] →
                    [ProperlyDiscontinuousSMul G S] → ComplexGeometry.Atlas ℂ (MulAction.orbitRel.Quotient G S)
ComplexGeometry.surfaceQuotientAtlas_unique : ∀ {S : Type v} [inst : TopologicalSpace S] [inst_1 : T2Space S]
  [inst_2 : SecondCountableTopology S] {G : Type u} [inst_3 : Group G] [inst_4 : MulAction G S]
  [inst_5 : ContinuousConstSMul G S] [inst_6 : ProperlyDiscontinuousSMul G S] (a : ComplexGeometry.Atlas ℂ S)
  (hG : ∀ (g : G), ComplexGeometry.Hol a.charts a.charts fun p => g • p)
  (c : ComplexGeometry.Atlas ℂ (MulAction.orbitRel.Quotient G S)),
  (∀ (s : S) (u : OpenPartialHomeomorph S ℂ) (r : ComplexGeometry.RotationChart a s u),
      ComplexGeometry.HolOn c.charts inferInstance (↑(ComplexGeometry.surfaceOrbitChart a r))
          (ComplexGeometry.surfaceOrbitChart a r).source ∧
        ComplexGeometry.HolOn inferInstance c.charts (↑(ComplexGeometry.surfaceOrbitChart a r).symm)
          (ComplexGeometry.surfaceOrbitChart a r).target) →
    ComplexGeometry.Hol c.charts (ComplexGeometry.surfaceQuotientAtlas a hG).charts id ∧
      ComplexGeometry.Hol (ComplexGeometry.surfaceQuotientAtlas a hG).charts c.charts id
ComplexGeometry.surface_invariant_descent : ∀ {S : Type v} [inst : TopologicalSpace S] [inst_1 : T2Space S]
  [inst_2 : SecondCountableTopology S] {G : Type u} [inst_3 : Group G] [inst_4 : MulAction G S]
  [inst_5 : ContinuousConstSMul G S] [surfaceProper : ProperlyDiscontinuousSMul G S] (a : ComplexGeometry.Atlas ℂ S)
  (hG : ∀ (g : G), ComplexGeometry.Hol a.charts a.charts fun p => g • p) (f : S → ℂ),
  ComplexGeometry.Hol a.charts inferInstance f →
    (∀ (g : G) (p : S), f (g • p) = f p) →
      ∃ F,
        ComplexGeometry.Hol (ComplexGeometry.surfaceQuotientAtlas a hG).charts inferInstance F ∧ ∀ (p : S), F ⟦p⟧ = f p
ComplexGeometry.surface_quotient_holomorphic : ∀ {S : Type v} [inst : TopologicalSpace S] [inst_1 : T2Space S]
  [inst_2 : SecondCountableTopology S] {G : Type u} [inst_3 : Group G] [inst_4 : MulAction G S]
  [inst_5 : ContinuousConstSMul G S] [surfaceProper : ProperlyDiscontinuousSMul G S] (a : ComplexGeometry.Atlas ℂ S)
  (hG : ∀ (g : G), ComplexGeometry.Hol a.charts a.charts fun p => g • p),
  ComplexGeometry.Hol a.charts (ComplexGeometry.surfaceQuotientAtlas a hG).charts (Quotient.mk (MulAction.orbitRel G S))
ComplexGeometry.symplecticBasisGraph : {V : Type uV} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type uW} →
        [inst_2 : NormedAddCommGroup W] →
          [inst_3 : NormedSpace ℂ W] →
            {R : ComplexGeometry.RealForm V W} →
              {r : ℕ} → ComplexGeometry.SymplecticBasisData R r → Matrix (Fin r) (Fin r) ℂ → Submodule ℂ W
ComplexGeometry.symplecticBasisGraphFrame : {V : Type uV} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type uW} →
        [inst_2 : NormedAddCommGroup W] →
          [inst_3 : NormedSpace ℂ W] →
            {R : ComplexGeometry.RealForm V W} →
              {r : ℕ} →
                (S : ComplexGeometry.SymplecticBasisData R r) →
                  (Ω : Matrix (Fin r) (Fin r) ℂ) → (Fin r → ℂ) ≃ₗ[ℂ] ↥(ComplexGeometry.symplecticBasisGraph S Ω)
ComplexGeometry.symplecticBasisGraphFrame_apply : ∀ {V : Type uV} [inst : NormedAddCommGroup V]
  [inst_1 : NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : Type uW} [inst_3 : NormedAddCommGroup W]
  [inst_4 : NormedSpace ℂ W] [FiniteDimensional ℂ W] {R : ComplexGeometry.RealForm V W} {r : ℕ}
  (S : ComplexGeometry.SymplecticBasisData R r) (Ω : Matrix (Fin r) (Fin r) ℂ) (v : Fin r → ℂ),
  ↑((ComplexGeometry.symplecticBasisGraphFrame S Ω) v) = S.complexBasis (v, -Ω.mulVec v)
ComplexGeometry.symplecticBasisGraph_lagrangian_iff : ∀ {V : Type uV} [inst : NormedAddCommGroup V]
  [inst_1 : NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : Type uW} [inst_3 : NormedAddCommGroup W]
  [inst_4 : NormedSpace ℂ W] [FiniteDimensional ℂ W] {R : ComplexGeometry.RealForm V W} {r : ℕ}
  (S : ComplexGeometry.SymplecticBasisData R r) (Ω : Matrix (Fin r) (Fin r) ℂ),
  (Module.finrank ℂ ↥(ComplexGeometry.symplecticBasisGraph S Ω) = r ∧
      ∀ x ∈ ComplexGeometry.symplecticBasisGraph S Ω,
        ∀ y ∈ ComplexGeometry.symplecticBasisGraph S Ω, (S.form x) y = 0) ↔
    Ω.transpose = Ω
ComplexGeometry.symplecticBasisGraph_transverse_iff : ∀ {V : Type uV} [inst : NormedAddCommGroup V]
  [inst_1 : NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : Type uW} [inst_3 : NormedAddCommGroup W]
  [inst_4 : NormedSpace ℂ W] [FiniteDimensional ℂ W] {R : ComplexGeometry.RealForm V W} {r : ℕ}
  (S : ComplexGeometry.SymplecticBasisData R r) (Ω : Matrix (Fin r) (Fin r) ℂ),
  IsCompl (ComplexGeometry.symplecticBasisGraph S Ω)
      (ComplexGeometry.conjugate R (ComplexGeometry.symplecticBasisGraph S Ω)) ↔
    IsUnit (Ω.map Complex.im).det
ComplexGeometry.symplecticBasisHermitian : {V : Type uV} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      {W : Type uW} →
        [inst_2 : NormedAddCommGroup W] →
          [inst_3 : NormedSpace ℂ W] →
            {R : ComplexGeometry.RealForm V W} →
              {r : ℕ} →
                (S : ComplexGeometry.SymplecticBasisData R r) →
                  (Ω : Matrix (Fin r) (Fin r) ℂ) →
                    ↥(ComplexGeometry.symplecticBasisGraph S Ω) → ↥(ComplexGeometry.symplecticBasisGraph S Ω) → ℂ
ComplexGeometry.symplecticBasisHermitian_inertia : ∀ {V : Type uV} [inst : NormedAddCommGroup V]
  [inst_1 : NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : Type uW} [inst_3 : NormedAddCommGroup W]
  [inst_4 : NormedSpace ℂ W] [FiniteDimensional ℂ W] {R : ComplexGeometry.RealForm V W} {r : ℕ}
  (S : ComplexGeometry.SymplecticBasisData R r) (Ω : Matrix (Fin r) (Fin r) ℂ),
  Ω.transpose = Ω →
    ∀ (p q : ℕ),
      ComplexGeometry.HasInertia (fun v => v ⬝ᵥ (-2 • Ω.map Complex.im).mulVec v) p q →
        ComplexGeometry.HasHermitianInertia (ComplexGeometry.symplecticBasisHermitian S Ω) p q
ComplexGeometry.symplecticBasisHermitian_matrix : ∀ {V : Type uV} [inst : NormedAddCommGroup V]
  [inst_1 : NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : Type uW} [inst_3 : NormedAddCommGroup W]
  [inst_4 : NormedSpace ℂ W] [FiniteDimensional ℂ W] {R : ComplexGeometry.RealForm V W} {r : ℕ}
  (S : ComplexGeometry.SymplecticBasisData R r) (Ω : Matrix (Fin r) (Fin r) ℂ),
  Ω.transpose = Ω →
    ∀ (v w : Fin r → ℂ),
      ComplexGeometry.symplecticBasisHermitian S Ω ((ComplexGeometry.symplecticBasisGraphFrame S Ω) v)
          ((ComplexGeometry.symplecticBasisGraphFrame S Ω) w) =
        ∑ i, ∑ j, v i * (-2 * ↑(Ω i j).im) * (starRingEnd ℂ) (w j)
ComplexGeometry.symplecticGraphColumn : {r : ℕ} → Matrix (Fin r) (Fin r) ℂ → Fin r → (Fin r → ℂ) × (Fin r → ℂ)
ComplexGeometry.symplecticGraph_hermitian : ∀ {r : ℕ} (Ω : Matrix (Fin r) (Fin r) ℂ),
  Ω.transpose = Ω →
    ∀ (i j : Fin r),
      Complex.I *
          ComplexGeometry.standardSymplectic (ComplexGeometry.symplecticGraphColumn Ω i)
            (fun k => (starRingEnd ℂ) ((ComplexGeometry.symplecticGraphColumn Ω j).1 k), fun k =>
              (starRingEnd ℂ) ((ComplexGeometry.symplecticGraphColumn Ω j).2 k)) =
        -2 * ↑(Ω i j).im
ComplexGeometry.symplecticGraph_isotropic_iff : ∀ {r : ℕ} (Ω : Matrix (Fin r) (Fin r) ℂ),
  (∀ (i j : Fin r),
      ComplexGeometry.standardSymplectic (ComplexGeometry.symplecticGraphColumn Ω i)
          (ComplexGeometry.symplecticGraphColumn Ω j) =
        0) ↔
    Ω.transpose = Ω
ComplexGeometry.symplecticGraph_pairing : ∀ {r : ℕ} (Ω : Matrix (Fin r) (Fin r) ℂ) (i j : Fin r),
  ComplexGeometry.standardSymplectic (ComplexGeometry.symplecticGraphColumn Ω i)
      (ComplexGeometry.symplecticGraphColumn Ω j) =
    Ω j i - Ω i j
ComplexGeometry.toricChartMap : {n : ℕ} →
  {ι : Type uI} →
    (fan : ComplexGeometry.SmoothFan n ι) → (i : ι) → (fan.cone i).characterPoint → ComplexGeometry.ToricFanSpace fan
ComplexGeometry.toricChartMap_covered : ∀ {n : ℕ} {ι : Type uI} (fan : ComplexGeometry.SmoothFan n ι)
  (x : ComplexGeometry.ToricFanSpace fan), ∃ i p, ComplexGeometry.toricChartMap fan i p = x
ComplexGeometry.toricChartMap_open : ∀ {n : ℕ} {ι : Type uI} (fan : ComplexGeometry.SmoothFan n ι) (i : ι),
  Topology.IsOpenEmbedding (ComplexGeometry.toricChartMap fan i) ∧
    ComplexGeometry.Hol (fan.cone i).atlas.charts (ComplexGeometry.toricFanAtlas fan).charts
      (ComplexGeometry.toricChartMap fan i)
ComplexGeometry.toricChartMap_overlap : ∀ {n : ℕ} {ι : Type uI} (fan : ComplexGeometry.SmoothFan n ι) (i j k : ι)
  (hi : (fan.cone k).IsFace (fan.cone i)) (hj : (fan.cone k).IsFace (fan.cone j)) (p : (fan.cone k).characterPoint),
  ComplexGeometry.toricChartMap fan i ((fan.cone k).faceEmbedding (fan.cone i) hi p) =
    ComplexGeometry.toricChartMap fan j ((fan.cone k).faceEmbedding (fan.cone j) hj p)
ComplexGeometry.toricChartPartialHomeomorph : {n : ℕ} →
  {ι : Type uI} →
    (fan : ComplexGeometry.SmoothFan n ι) → ι → OpenPartialHomeomorph (ComplexGeometry.ToricFanSpace fan) (Fin n → ℂ)
ComplexGeometry.toricChartPartialHomeomorph_spec : ∀ {n : ℕ} {ι : Type uI} (fan : ComplexGeometry.SmoothFan n ι)
  (i : ι),
  (ComplexGeometry.toricChartPartialHomeomorph fan i).source = Set.range (ComplexGeometry.toricChartMap fan i) ∧
    (ComplexGeometry.toricChartPartialHomeomorph fan i).target = ↑(fan.cone i).smoothChartOpen ∧
      (∀ (p : (fan.cone i).characterPoint),
          ↑(ComplexGeometry.toricChartPartialHomeomorph fan i) (ComplexGeometry.toricChartMap fan i p) =
            ↑((fan.cone i).coordinateHomeomorph p)) ∧
        ComplexGeometry.HolOn (ComplexGeometry.toricFanAtlas fan).charts inferInstance
            (↑(ComplexGeometry.toricChartPartialHomeomorph fan i))
            (ComplexGeometry.toricChartPartialHomeomorph fan i).source ∧
          ComplexGeometry.HolOn inferInstance (ComplexGeometry.toricFanAtlas fan).charts
            (↑(ComplexGeometry.toricChartPartialHomeomorph fan i).symm)
            (ComplexGeometry.toricChartPartialHomeomorph fan i).target
ComplexGeometry.toricFanAtlas : {n : ℕ} →
  {ι : Type uI} →
    (fan : ComplexGeometry.SmoothFan n ι) → ComplexGeometry.Atlas (Fin n → ℂ) (ComplexGeometry.ToricFanSpace fan)
ComplexGeometry.toricFanTopology : {n : ℕ} →
  {ι : Type uI} → (fan : ComplexGeometry.SmoothFan n ι) → TopologicalSpace (ComplexGeometry.ToricFanSpace fan)
ComplexGeometry.toricFan_finite_pair : ∀ {n : ℕ} {ι : Type uI} (fan : ComplexGeometry.SmoothFan n ι)
  (x y : ComplexGeometry.ToricFanSpace fan),
  ∃ J,
    J.Finite ∧
      ∃ (hJ : ComplexGeometry.IsSubfan fan J),
        x ∈ Set.range (ComplexGeometry.subfanEmbedding fan J hJ) ∧
          y ∈ Set.range (ComplexGeometry.subfanEmbedding fan J hJ)
ComplexGeometry.toricFan_hausdorff_secondCountable : ∀ {n : ℕ} {ι : Type uI} (fan : ComplexGeometry.SmoothFan n ι)
  [Countable ι],
  T2Space (ComplexGeometry.ToricFanSpace fan) ∧ SecondCountableTopology (ComplexGeometry.ToricFanSpace fan)
ComplexGeometry.toricHeight : {r : ℕ} →
  {ι : Type uI} →
    (fan : ComplexGeometry.SmoothFan (r + 1) ι) →
      ComplexGeometry.HeightOneFan fan → ComplexGeometry.ToricFanSpace fan → ℂ
ComplexGeometry.toricHeight_chart : ∀ {r : ℕ} {ι : Type uI} (fan : ComplexGeometry.SmoothFan (r + 1) ι)
  (hfan : ComplexGeometry.HeightOneFan fan) (i : ι) (p : (fan.cone i).characterPoint),
  ComplexGeometry.toricHeight fan hfan (ComplexGeometry.toricChartMap fan i p) =
    p (Multiplicative.ofAdd ⟨ComplexGeometry.heightCharacter r, ⋯⟩)
ComplexGeometry.toricHeight_holomorphic : ∀ {r : ℕ} {ι : Type uI} (fan : ComplexGeometry.SmoothFan (r + 1) ι)
  (hfan : ComplexGeometry.HeightOneFan fan),
  ComplexGeometry.Hol (ComplexGeometry.toricFanAtlas fan).charts ComplexGeometry.complexCharts
    (ComplexGeometry.toricHeight fan hfan)
ComplexGeometry.toricOpenSet : (r : ℕ) → ℝ → TopologicalSpace.Opens ((Fin r → ℂ) × ℂ)
ComplexGeometry.toricTubeAtlas : {r : ℕ} →
  {ι : Type uI} →
    (fan : ComplexGeometry.SmoothFan (r + 1) ι) →
      (hfan : ComplexGeometry.HeightOneFan fan) →
        (ρ : ℝ) → ComplexGeometry.Atlas (Fin (r + 1) → ℂ) (ComplexGeometry.ToricTube fan hfan ρ)
ComplexGeometry.toricTubeTopology : {r : ℕ} →
  {ι : Type uI} →
    (fan : ComplexGeometry.SmoothFan (r + 1) ι) →
      (hfan : ComplexGeometry.HeightOneFan fan) → (ρ : ℝ) → TopologicalSpace (ComplexGeometry.ToricTube fan hfan ρ)
ComplexGeometry.toricTube_inclusion_localBiholomorphic : ∀ {r : ℕ} {ι : Type uI}
  (fan : ComplexGeometry.SmoothFan (r + 1) ι) (hfan : ComplexGeometry.HeightOneFan fan) (ρ : ℝ),
  IsLocalDiffeomorph (modelWithCornersSelf ℂ (Fin (r + 1) → ℂ)) (modelWithCornersSelf ℂ (Fin (r + 1) → ℂ)) 1 Subtype.val
ComplexGeometry.torusAffine_hol : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type uV}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type uF}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F] {B' : Type u}
  [inst_9 : TopologicalSpace B'] {E' : Type v} [inst_10 : NormedAddCommGroup E'] [inst_11 : NormedSpace ℂ E']
  [inst_12 : FiniteDimensional ℂ E'] {V' : Type w} [inst_13 : NormedAddCommGroup V'] [inst_14 : NormedSpace ℝ V']
  [inst_15 : FiniteDimensional ℝ V'] {W' : Type uW} [inst_16 : NormedAddCommGroup W'] [inst_17 : NormedSpace ℂ W']
  [inst_18 : FiniteDimensional ℂ W'] {F' : Type uF} [inst_19 : NormedAddCommGroup F'] [inst_20 : NormedSpace ℂ F']
  [inst_21 : FiniteDimensional ℂ F'] {a : ComplexGeometry.Atlas E B} {a' : ComplexGeometry.Atlas E' B'}
  {R : ComplexGeometry.RealForm V W} {R' : ComplexGeometry.RealForm V' W'}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R) (P' : ComplexGeometry.HolomorphicPeriodFamily F' a' R')
  (Λ : Submodule ℤ V) [inst_22 : DiscreteTopology ↥Λ] (Λ' : Submodule ℤ V') [inst_23 : DiscreteTopology ↥Λ']
  (h : B → B'),
  ComplexGeometry.Hol a.charts a'.charts h → ∀ (A : V →L[ℝ] V'), ComplexGeometry.Covariant P P' h A → ∀ (hΛ : ⋯), ⋯
ComplexGeometry.torusAtlas : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type uF} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                ComplexGeometry.HolomorphicPeriodFamily F a R →
                                  (Λ : Submodule ℤ V) →
                                    [DiscreteTopology ↥Λ] →
                                      [FiniteDimensional ℂ E] →
                                        [FiniteDimensional ℝ V] →
                                          [FiniteDimensional ℂ W] →
                                            [FiniteDimensional ℂ F] → ComplexGeometry.Atlas (E × F) (B × V ⧸ Λ)
ComplexGeometry.torusPairAtlas : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type uF} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                ComplexGeometry.HolomorphicPeriodFamily F a R →
                                  (Λ : Submodule ℤ V) →
                                    [DiscreteTopology ↥Λ] →
                                      [FiniteDimensional ℂ E] →
                                        [FiniteDimensional ℝ V] →
                                          [FiniteDimensional ℂ W] →
                                            [FiniteDimensional ℂ F] →
                                              ComplexGeometry.Atlas (E × F × F) (B × (V ⧸ Λ) × V ⧸ Λ)
ComplexGeometry.torus_cover_holomorphic : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type uV}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type uF}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (Λ : Submodule ℤ V) [inst_9 : DiscreteTopology ↥Λ],
  ComplexGeometry.Hol (ComplexGeometry.vectorAtlas P).charts (ComplexGeometry.torusAtlas P Λ).charts fun p =>
    (p.1, Λ.mkQ p.2)
ComplexGeometry.torus_fibres : ∀ {B : Type uB} [inst : TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
  {E : Type uE} [inst_3 : NormedAddCommGroup E] [inst_4 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type uV}
  [inst_5 : NormedAddCommGroup V] [inst_6 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_7 : NormedAddCommGroup W] [inst_8 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type uF}
  [inst_9 : NormedAddCommGroup F] [inst_10 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (Λ : Submodule ℤ V) [inst_11 : DiscreteTopology ↥Λ] [IsZLattice ℝ Λ] (b : B),
  CompactSpace (V ⧸ Λ) ∧
    ConnectedSpace (V ⧸ Λ) ∧
      LieAddGroup (modelWithCornersSelf ℂ F) 1 (V ⧸ Λ) ∧
        ComplexGeometry.Hol (ComplexGeometry.fibreTorusAtlas P Λ b).charts (ComplexGeometry.torusAtlas P Λ).charts
          fun x => (b, x)
ComplexGeometry.torus_local_lift : ∀ {B : Type uB} [inst : TopologicalSpace B] [T2Space B]
  [SecondCountableTopology B] {E : Type uE} [inst_3 : NormedAddCommGroup E] [inst_4 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_5 : NormedAddCommGroup V] [inst_6 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_7 : NormedAddCommGroup W] [inst_8 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_9 : NormedAddCommGroup F] [inst_10 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] (Λ : Submodule ℤ V) [inst_11 : DiscreteTopology ↥Λ] [IsZLattice ℝ Λ] (t : B → V ⧸ Λ),
  Continuous t → ∀ (b : B), ∃ U, b ∈ U ∧ ∃ s, ContinuousOn s ↑U ∧ ∀ z ∈ U, Λ.mkQ (s z) = t z
ComplexGeometry.torus_operations : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type uV}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type uF}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (Λ : Submodule ℤ V) [inst_9 : DiscreteTopology ↥Λ],
  (ComplexGeometry.Hol a.charts (ComplexGeometry.torusAtlas P Λ).charts fun b => (b, 0)) ∧
    (ComplexGeometry.Hol (ComplexGeometry.torusAtlas P Λ).charts (ComplexGeometry.torusAtlas P Λ).charts fun p =>
        (p.1, -p.2)) ∧
      ComplexGeometry.Hol (ComplexGeometry.torusPairAtlas P Λ).charts (ComplexGeometry.torusAtlas P Λ).charts fun p =>
        (p.1, p.2.1 + p.2.2)
ComplexGeometry.torus_projection : ∀ {B : Type uB} [inst : TopologicalSpace B] [T2Space B]
  [SecondCountableTopology B] {E : Type uE} [inst_3 : NormedAddCommGroup E] [inst_4 : NormedSpace ℂ E]
  [fdE : FiniteDimensional ℂ E] {V : Type uV} [inst_5 : NormedAddCommGroup V] [inst_6 : NormedSpace ℝ V]
  [fdV : FiniteDimensional ℝ V] {W : Type uW} [inst_7 : NormedAddCommGroup W] [inst_8 : NormedSpace ℂ W]
  [fdW : FiniteDimensional ℂ W] {F : Type uF} [inst_9 : NormedAddCommGroup F] [inst_10 : NormedSpace ℂ F]
  [fdF : FiniteDimensional ℂ F] {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R) (Λ : Submodule ℤ V) [inst_11 : DiscreteTopology ↥Λ]
  [IsZLattice ℝ Λ],
  ComplexGeometry.Hol (ComplexGeometry.torusAtlas P Λ).charts a.charts Prod.fst ∧
    ComplexGeometry.Submersive (ComplexGeometry.torusAtlas P Λ).charts a.charts Prod.fst ∧ IsProperMap Prod.fst
ComplexGeometry.total_projection_descent : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type uV}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type uF}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  {G : Type u} [inst_9 : Group G] [inst_10 : MulAction G B] {Λ : Submodule ℤ V} [inst_11 : T2Space B]
  [inst_12 : SecondCountableTopology B] [inst_13 : DiscreteTopology ↥Λ] [inst_14 : IsZLattice ℝ Λ]
  (D : ComplexGeometry.AffineTorusData P Λ) {X : Type v} [inst_15 : TopologicalSpace X] (q : B × V ⧸ Λ → X)
  (hq : IsQuotientCoveringMap q G) {Y : Type w} [inst_16 : TopologicalSpace Y] {H : Type uE}
  [inst_17 : NormedAddCommGroup H] [inst_18 : NormedSpace ℂ H] (c : ComplexGeometry.Atlas H Y) (f : B → Y),
  ComplexGeometry.Hol a.charts c.charts f →
    (∀ (g : G) (b : B), f (g • b) = f b) →
      ∃ p,
        ComplexGeometry.Hol (ComplexGeometry.quotientAtlas (ComplexGeometry.torusAtlas P Λ) hq ⋯).charts c.charts p ∧
          ∀ (b : B) (x : V ⧸ Λ), p (q (b, x)) = f b
ComplexGeometry.translationClass : {V : Type uV} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      [FiniteDimensional ℝ V] →
        (Λ : Submodule ℤ V) →
          [inst_3 : DiscreteTopology ↥Λ] →
            [IsZLattice ℝ Λ] →
              (M : V ≃L[ℝ] V) →
                (hM : ∀ (x : V), x ∈ Λ ↔ M x ∈ Λ) →
                  ComplexGeometry.TranslationSection Λ M hM → ComplexGeometry.TranslationCoinvariants Λ M hM
ComplexGeometry.translationClass_isotopy_iff : ∀ {V : Type uV} [inst : NormedAddCommGroup V]
  [inst_1 : NormedSpace ℝ V] [inst_2 : FiniteDimensional ℝ V] (Λ : Submodule ℤ V) [inst_3 : DiscreteTopology ↥Λ]
  [inst_4 : IsZLattice ℝ Λ] (M : V ≃L[ℝ] V) (hM : ∀ (x : V), x ∈ Λ ↔ M x ∈ Λ)
  (σ τ : ComplexGeometry.TranslationSection Λ M hM),
  ComplexGeometry.translationClass Λ M hM σ = ComplexGeometry.translationClass Λ M hM τ ↔
    ComplexGeometry.TranslationIsotopy Λ M hM σ τ
ComplexGeometry.translationClass_of_lift : ∀ {V : Type uV} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  [inst_2 : FiniteDimensional ℝ V] (Λ : Submodule ℤ V) [inst_3 : DiscreteTopology ↥Λ] [inst_4 : IsZLattice ℝ Λ]
  (M : V ≃L[ℝ] V) (hM : ∀ (x : V), x ∈ Λ ↔ M x ∈ Λ) (σ : ComplexGeometry.TranslationSection Λ M hM)
  (s : ComplexGeometry.TranslationLift Λ M hM σ),
  ComplexGeometry.translationClass Λ M hM σ =
    (ComplexGeometry.latticeDifference Λ M hM).range.mkQ (ComplexGeometry.translationDefect Λ M hM σ s)
ComplexGeometry.translationClass_surjective : ∀ {V : Type uV} [inst : NormedAddCommGroup V]
  [inst_1 : NormedSpace ℝ V] [inst_2 : FiniteDimensional ℝ V] (Λ : Submodule ℤ V) [inst_3 : DiscreteTopology ↥Λ]
  [inst_4 : IsZLattice ℝ Λ] (M : V ≃L[ℝ] V) (hM : ∀ (x : V), x ∈ Λ ↔ M x ∈ Λ),
  Function.Surjective (ComplexGeometry.translationClass Λ M hM)
ComplexGeometry.translationClass_zero_iff : ∀ {V : Type uV} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  [inst_2 : FiniteDimensional ℝ V] (Λ : Submodule ℤ V) [inst_3 : DiscreteTopology ↥Λ] [inst_4 : IsZLattice ℝ Λ]
  (M : V ≃L[ℝ] V) (hM : ∀ (x : V), x ∈ Λ ↔ M x ∈ Λ) (σ : ComplexGeometry.TranslationSection Λ M hM),
  ComplexGeometry.translationClass Λ M hM σ = 0 ↔ ∃ s, ∀ (θ : ℝ), s.value (θ + 1) = M (s.value θ)
ComplexGeometry.translationDefect : {V : Type uV} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      (Λ : Submodule ℤ V) →
        (M : V ≃L[ℝ] V) →
          (hM : ∀ (x : V), x ∈ Λ ↔ M x ∈ Λ) →
            (σ : ComplexGeometry.TranslationSection Λ M hM) → ComplexGeometry.TranslationLift Λ M hM σ → ↥Λ
ComplexGeometry.translationDefect_change_lift : ∀ {V : Type uV} [inst : NormedAddCommGroup V]
  [inst_1 : NormedSpace ℝ V] [FiniteDimensional ℝ V] (Λ : Submodule ℤ V) [inst_3 : DiscreteTopology ↥Λ] [IsZLattice ℝ Λ]
  (M : V ≃L[ℝ] V) (hM : ∀ (x : V), x ∈ Λ ↔ M x ∈ Λ) (σ : ComplexGeometry.TranslationSection Λ M hM)
  (s t : ComplexGeometry.TranslationLift Λ M hM σ),
  ∃ l,
    (∀ (θ : ℝ), t.value θ = s.value θ + ↑l) ∧
      ComplexGeometry.translationDefect Λ M hM σ t =
        ComplexGeometry.translationDefect Λ M hM σ s + (ComplexGeometry.latticeDifference Λ M hM) l
ComplexGeometry.translationDefect_constant : ∀ {V : Type uV} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  [FiniteDimensional ℝ V] (Λ : Submodule ℤ V) [inst_3 : DiscreteTopology ↥Λ] [IsZLattice ℝ Λ] (M : V ≃L[ℝ] V)
  (hM : ∀ (x : V), x ∈ Λ ↔ M x ∈ Λ) (σ : ComplexGeometry.TranslationSection Λ M hM)
  (s : ComplexGeometry.TranslationLift Λ M hM σ) (θ : ℝ),
  s.value (θ + 1) - M (s.value θ) = ↑(ComplexGeometry.translationDefect Λ M hM σ s)
ComplexGeometry.translationHomeomorph : {V : Type uV} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      (Λ : Submodule ℤ V) →
        (M : V ≃L[ℝ] V) →
          (hM : ∀ (x : V), x ∈ Λ ↔ M x ∈ Λ) →
            (d : V) →
              ComplexGeometry.TranslationSection Λ M hM →
                ComplexGeometry.AffineMappingTorus Λ M hM d ≃ₜ ComplexGeometry.AffineMappingTorus Λ M hM d
ComplexGeometry.translationHomeomorph_mk : ∀ {V : Type uV} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  [FiniteDimensional ℝ V] (Λ : Submodule ℤ V) [inst_3 : DiscreteTopology ↥Λ] [IsZLattice ℝ Λ] (M : V ≃L[ℝ] V)
  (hM : ∀ (x : V), x ∈ Λ ↔ M x ∈ Λ) (d : V) (σ : ComplexGeometry.TranslationSection Λ M hM) (θ : ℝ) (x : V ⧸ Λ),
  (ComplexGeometry.translationHomeomorph Λ M hM d σ) (ComplexGeometry.affineMappingTorusMk Λ M hM d θ x) =
      ComplexGeometry.affineMappingTorusMk Λ M hM d θ (x + σ.value θ) ∧
    (ComplexGeometry.translationHomeomorph Λ M hM d σ).symm (ComplexGeometry.affineMappingTorusMk Λ M hM d θ x) =
      ComplexGeometry.affineMappingTorusMk Λ M hM d θ (x - σ.value θ)
ComplexGeometry.translationLift_exists : ∀ {V : Type uV} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  [FiniteDimensional ℝ V] (Λ : Submodule ℤ V) [inst_3 : DiscreteTopology ↥Λ] [IsZLattice ℝ Λ] (M : V ≃L[ℝ] V)
  (hM : ∀ (x : V), x ∈ Λ ↔ M x ∈ Λ) (σ : ComplexGeometry.TranslationSection Λ M hM),
  Nonempty (ComplexGeometry.TranslationLift Λ M hM σ)
ComplexGeometry.translation_family_isotopy : ∀ {V : Type uV} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  [FiniteDimensional ℝ V] (Λ : Submodule ℤ V) [inst_3 : DiscreteTopology ↥Λ] [IsZLattice ℝ Λ] (M : V ≃L[ℝ] V)
  (hM : ∀ (x : V), x ∈ Λ ↔ M x ∈ Λ) (d : V) (a b : ℝ),
  a < b →
    ∀ (δ : C(ℝ × ↑(Set.Ioo a b), V)),
      (∀ (θ : ℝ) (r : ↑(Set.Ioo a b)), δ (θ + 1, r) = M (δ (θ, r))) →
        ∃ H,
          (Continuous fun p => (H p.1) p.2) ∧
            (Continuous fun p => (H p.1).symm p.2) ∧
              (∀ (u : ↑(Set.Icc 0 1)) (θ : ℝ) (x : V ⧸ Λ) (r : ↑(Set.Ioo a b)),
                  (H u) (ComplexGeometry.affineMappingTorusMk Λ M hM d θ x, r) =
                    (ComplexGeometry.affineMappingTorusMk Λ M hM d θ (x + Λ.mkQ (↑u • δ (θ, r))), r)) ∧
                (∀ (u : ↑(Set.Icc 0 1)) (θ : ℝ) (x : V ⧸ Λ) (r : ↑(Set.Ioo a b)),
                    (H u).symm (ComplexGeometry.affineMappingTorusMk Λ M hM d θ x, r) =
                      (ComplexGeometry.affineMappingTorusMk Λ M hM d θ (x - Λ.mkQ (↑u • δ (θ, r))), r)) ∧
                  H ⟨0, ⋯⟩ = Homeomorph.refl (ComplexGeometry.AffineMappingTorus Λ M hM d × ↑(Set.Ioo a b))
ComplexGeometry.translation_family_lift : ∀ {V : Type uV} [inst : NormedAddCommGroup V] [inst_1 : NormedSpace ℝ V]
  [FiniteDimensional ℝ V] (Λ : Submodule ℤ V) [inst_3 : DiscreteTopology ↥Λ] [IsZLattice ℝ Λ] (M : V ≃L[ℝ] V)
  (hM : ∀ (x : V), x ∈ Λ ↔ M x ∈ Λ) (a b : ℝ),
  a < b →
    ∀ (σ : C(ℝ × ↑(Set.Ioo a b), V ⧸ Λ)),
      (∀ (θ : ℝ) (r : ↑(Set.Ioo a b)), σ (θ + 1, r) = (ComplexGeometry.latticeLinearHomeomorph Λ M hM) (σ (θ, r))) →
        ∃ s,
          (∀ (θ : ℝ) (r : ↑(Set.Ioo a b)), Λ.mkQ (s (θ, r)) = σ (θ, r)) ∧
            ∃ n, ∀ (θ : ℝ) (r : ↑(Set.Ioo a b)), s (θ + 1, r) - M (s (θ, r)) = ↑n
ComplexGeometry.translation_family_zero_iff : ∀ {V : Type uV} [inst : NormedAddCommGroup V]
  [inst_1 : NormedSpace ℝ V] [inst_2 : FiniteDimensional ℝ V] (Λ : Submodule ℤ V) [inst_3 : DiscreteTopology ↥Λ]
  [inst_4 : IsZLattice ℝ Λ] (M : V ≃L[ℝ] V) (hM : ∀ (x : V), x ∈ Λ ↔ M x ∈ Λ) (a b : ℝ),
  a < b →
    ∀ (σ : C(ℝ × ↑(Set.Ioo a b), V ⧸ Λ))
      (hσ : ∀ (θ : ℝ) (r : ↑(Set.Ioo a b)), σ (θ + 1, r) = (ComplexGeometry.latticeLinearHomeomorph Λ M hM) (σ (θ, r))),
      (∀ (r : ↑(Set.Ioo a b)),
          ComplexGeometry.translationClass Λ M hM
              { value := { toFun := fun θ => σ (θ, r), continuous_toFun := ⋯ }, covariance := ⋯ } =
            0) ↔
        ∃ s,
          (∀ (θ : ℝ) (r : ↑(Set.Ioo a b)), Λ.mkQ (s (θ, r)) = σ (θ, r)) ∧
            ∀ (θ : ℝ) (r : ↑(Set.Ioo a b)), s (θ + 1, r) = M (s (θ, r))
ComplexGeometry.translation_isotopy_explicit : ∀ {V : Type uV} [inst : NormedAddCommGroup V]
  [inst_1 : NormedSpace ℝ V] [FiniteDimensional ℝ V] (Λ : Submodule ℤ V) [inst_3 : DiscreteTopology ↥Λ] [IsZLattice ℝ Λ]
  (M : V ≃L[ℝ] V) (hM : ∀ (x : V), x ∈ Λ ↔ M x ∈ Λ) (d : V) (σ : ComplexGeometry.TranslationSection Λ M hM)
  (s : ComplexGeometry.TranslationLift Λ M hM σ),
  (∀ (θ : ℝ), s.value (θ + 1) = M (s.value θ)) →
    ∃ H,
      (Continuous fun p => (H p.1) p.2) ∧
        (Continuous fun p => (H p.1).symm p.2) ∧
          (∀ (u : ↑(Set.Icc 0 1)) (θ : ℝ) (x : V ⧸ Λ),
              (H u) (ComplexGeometry.affineMappingTorusMk Λ M hM d θ x) =
                ComplexGeometry.affineMappingTorusMk Λ M hM d θ (x + Λ.mkQ (↑u • s.value θ))) ∧
            (∀ (u : ↑(Set.Icc 0 1)) (θ : ℝ) (x : V ⧸ Λ),
                (H u).symm (ComplexGeometry.affineMappingTorusMk Λ M hM d θ x) =
                  ComplexGeometry.affineMappingTorusMk Λ M hM d θ (x - Λ.mkQ (↑u • s.value θ))) ∧
              H ⟨0, ⋯⟩ = Homeomorph.refl (ComplexGeometry.AffineMappingTorus Λ M hM d) ∧
                H ⟨1, ⋯⟩ = ComplexGeometry.translationHomeomorph Λ M hM d σ
ComplexGeometry.transporter_preimage : ∀ {G : Type u} [inst : Group G] {X : Type v} [TopologicalSpace X] {Y : Type w}
  [TopologicalSpace Y] [inst_3 : MulAction G X] [inst_4 : MulAction G Y] (p : X → Y),
  Function.Surjective p →
    (∀ (g : G) (x : X), p (g • x) = g • p x) →
      ∀ (K L : Set Y),
        {g | ((fun y => g • y) '' K ∩ L).Nonempty} = {g | ((fun x => g • x) '' p ⁻¹' K ∩ p ⁻¹' L).Nonempty}
ComplexGeometry.triangleCompactAtlas : {G : Type uG} →
  [inst : Group G] →
    [inst_1 : MulAction G UpperHalfPlane] →
      {m n : ℕ} →
        ComplexGeometry.ReflectedTriangle G m n →
          ComplexGeometry.Atlas ℂ (ComplexGeometry.CompactifiedTriangleQuotient G)
ComplexGeometry.triangleCoordinate : {G : Type uG} →
  [inst : Group G] →
    [inst_1 : MulAction G UpperHalfPlane] → {m n : ℕ} → ComplexGeometry.ReflectedTriangle G m n → UpperHalfPlane → ℂ
ComplexGeometry.triangleCoordinate_holomorphic : ∀ {G : Type uG} [inst : Group G]
  [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ} (T : ComplexGeometry.ReflectedTriangle G m n),
  ComplexGeometry.Hol ComplexGeometry.upperAtlas.charts ComplexGeometry.complexCharts
    (ComplexGeometry.triangleCoordinate T)
ComplexGeometry.triangleCoordinate_orbits : ∀ {G : Type uG} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane]
  {m n : ℕ} (T : ComplexGeometry.ReflectedTriangle G m n) (z w : UpperHalfPlane),
  ComplexGeometry.triangleCoordinate T z = ComplexGeometry.triangleCoordinate T w ↔
    ComplexGeometry.triangleOrbit G z = ComplexGeometry.triangleOrbit G w
ComplexGeometry.triangleCoordinate_orders : ∀ {G : Type uG} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane]
  {m n : ℕ} (T : ComplexGeometry.ReflectedTriangle G m n),
  ComplexGeometry.curveMultiplicity ComplexGeometry.upperAtlas
        { charts := ComplexGeometry.complexCharts, manifold := ⋯ } (ComplexGeometry.triangleCoordinate T) T.p₁ =
      ↑m ∧
    ComplexGeometry.curveMultiplicity ComplexGeometry.upperAtlas
          { charts := ComplexGeometry.complexCharts, manifold := ⋯ } (ComplexGeometry.triangleCoordinate T) T.p₂ =
        ↑n ∧
      ∀ (z : UpperHalfPlane),
        ComplexGeometry.triangleCoordinate T z ≠ 0 →
          ComplexGeometry.triangleCoordinate T z ≠ 1 →
            ComplexGeometry.curveMultiplicity ComplexGeometry.upperAtlas
                { charts := ComplexGeometry.complexCharts, manifold := ⋯ } (ComplexGeometry.triangleCoordinate T) z =
              1
ComplexGeometry.triangleCoordinate_primitive_pole : ∀ {G : Type uG} [inst : Group G]
  [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ} (T : ComplexGeometry.ReflectedTriangle G m n),
  ∃ ε Y,
    0 < ε ∧
      T.height ≤ Y ∧
        ∃ u,
          AnalyticOnNhd ℂ u (Metric.ball 0 ε) ∧
            u 0 ≠ 0 ∧
              ∀ (z : UpperHalfPlane),
                Y < (↑(T.cusp z)).im →
                  ‖ComplexGeometry.triangleCuspExponential T z‖ < ε ∧
                    (ComplexGeometry.triangleCoordinate T z)⁻¹ =
                      ComplexGeometry.triangleCuspExponential T z * u (ComplexGeometry.triangleCuspExponential T z)
ComplexGeometry.triangleCornerCoordinate : UpperHalfPlane → ℂ → UpperHalfPlane → ℂ
ComplexGeometry.triangleCuspExponential : {G : Type uG} →
  [inst : Group G] →
    [inst_1 : MulAction G UpperHalfPlane] → {m n : ℕ} → ComplexGeometry.ReflectedTriangle G m n → UpperHalfPlane → ℂ
ComplexGeometry.triangleOrbit : (G : Type uG) →
  [inst : Group G] →
    [inst_1 : MulAction G UpperHalfPlane] → UpperHalfPlane → MulAction.orbitRel.Quotient G UpperHalfPlane
ComplexGeometry.triangleSphereCoordinate : {G : Type uG} →
  [inst : Group G] →
    [inst_1 : MulAction G UpperHalfPlane] →
      {m n : ℕ} →
        ComplexGeometry.ReflectedTriangle G m n → ComplexGeometry.CompactifiedTriangleQuotient G ≃ₜ RiemannSphere
ComplexGeometry.triangleSphereCoordinate_biholomorphic : ∀ {G : Type uG} [inst : Group G]
  [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ} (T : ComplexGeometry.ReflectedTriangle G m n),
  ComplexGeometry.Bihol (ComplexGeometry.triangleCompactAtlas T).charts inferInstance
      (ComplexGeometry.triangleSphereCoordinate T) ∧
    (ComplexGeometry.triangleSphereCoordinate T) ↑(ComplexGeometry.triangleOrbit G T.p₁) = ↑0 ∧
      (ComplexGeometry.triangleSphereCoordinate T) ↑(ComplexGeometry.triangleOrbit G T.p₂) = ↑1 ∧
        (ComplexGeometry.triangleSphereCoordinate T) OnePoint.infty = OnePoint.infty
ComplexGeometry.triangleSphereCoordinate_unique : ∀ {G : Type uG} [inst : Group G]
  [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ} (T : ComplexGeometry.ReflectedTriangle G m n)
  (e : ComplexGeometry.CompactifiedTriangleQuotient G ≃ₜ RiemannSphere),
  ComplexGeometry.Bihol (ComplexGeometry.triangleCompactAtlas T).charts inferInstance e →
    e ↑(ComplexGeometry.triangleOrbit G T.p₁) = ↑0 →
      e ↑(ComplexGeometry.triangleOrbit G T.p₂) = ↑1 →
        e OnePoint.infty = OnePoint.infty → e = ComplexGeometry.triangleSphereCoordinate T
ComplexGeometry.triangle_chamber_avoids_reflections : ∀ {G : Type uG} [inst : Group G]
  [inst_1 : MulAction G UpperHalfPlane] {m n : ℕ} (T : ComplexGeometry.ReflectedTriangle G m n),
  ∀ z ∈ T.chamber, ∀ (i : Fin 3), (T.reflection i) z ≠ z
ComplexGeometry.triangle_primitive_sectors : ∀ {G : Type uG} [inst : Group G] [inst_1 : MulAction G UpperHalfPlane]
  {m n : ℕ} (T : ComplexGeometry.ReflectedTriangle G m n),
  ComplexGeometry.TriangleCornerSector T.chamber T.reflection T.p₁ m 0 1 ∧
    ComplexGeometry.TriangleCornerSector T.chamber T.reflection T.p₂ n 1 2
ComplexGeometry.untwisted_graph_holomorphic : ∀ {r : ℕ} (C : ℂ → Matrix (Fin r) (Fin r) ℂ) (R : ℝ),
  0 < R →
    (∀ (i j : Fin r), AnalyticOnNhd ℂ (fun q => C q i j) (Metric.ball 0 R)) →
      ∀ q ∈ Metric.ball 0 R,
        ∃ U,
          IsOpen U ∧
            q ∈ U ∧
              U ⊆ Metric.ball 0 R ∧
                ComplexGeometry.HolOn ComplexGeometry.complexCharts inferInstance
                    (fun z => ComplexGeometry.originalGraphFrame (C z)) U ∧
                  ∀ z ∈ U, (↑(ComplexGeometry.originalGraphFrame (C z))).range = ↑(ComplexGeometry.graphPlaneRank (C z))
ComplexGeometry.upperAtlas : ComplexGeometry.Atlas ℂ UpperHalfPlane
ComplexGeometry.vectorAtlas : {B : Type uB} →
  [inst : TopologicalSpace B] →
    {E : Type uE} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : NormedSpace ℂ E] →
          {V : Type uV} →
            [inst_3 : NormedAddCommGroup V] →
              [inst_4 : NormedSpace ℝ V] →
                {W : Type uW} →
                  [inst_5 : NormedAddCommGroup W] →
                    [inst_6 : NormedSpace ℂ W] →
                      {F : Type uF} →
                        [inst_7 : NormedAddCommGroup F] →
                          [inst_8 : NormedSpace ℂ F] →
                            {a : ComplexGeometry.Atlas E B} →
                              {R : ComplexGeometry.RealForm V W} →
                                ComplexGeometry.HolomorphicPeriodFamily F a R →
                                  [FiniteDimensional ℂ E] →
                                    [FiniteDimensional ℝ V] →
                                      [FiniteDimensional ℂ W] →
                                        [FiniteDimensional ℂ F] → ComplexGeometry.Atlas (E × F) (B × V)
ComplexGeometry.vectorAtlas_chart : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type uV}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type uF}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (Q : ComplexGeometry.QuotientFrame P) (e : OpenPartialHomeomorph B E) (he : e.source ⊆ ↑Q.domain),
  ComplexGeometry.HolOn a.charts inferInstance (↑e) e.source →
    ComplexGeometry.HolOn inferInstance a.charts (↑e.symm) e.target →
      ComplexGeometry.HolOn (ComplexGeometry.vectorAtlas P).charts inferInstance
          (↑(ComplexGeometry.periodChart P Q e he)) (ComplexGeometry.periodChart P Q e he).source ∧
        ComplexGeometry.HolOn inferInstance (ComplexGeometry.vectorAtlas P).charts
          (↑(ComplexGeometry.periodChart P Q e he).symm) (ComplexGeometry.periodChart P Q e he).target
ComplexGeometry.vectorAtlas_real_compatible : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type uV}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type uF}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R),
  ComplexGeometry.Smooth (ComplexGeometry.vectorAtlas P).charts (ComplexGeometry.realProductCharts a) id ∧
    ComplexGeometry.Smooth (ComplexGeometry.realProductCharts a) (ComplexGeometry.vectorAtlas P).charts id
ComplexGeometry.vectorAtlas_unique : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type uV}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type uF}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W} (P : ComplexGeometry.HolomorphicPeriodFamily F a R)
  (c : ComplexGeometry.Atlas (E × F) (B × V)),
  ComplexGeometry.Smooth c.charts (ComplexGeometry.realProductCharts a) id ∧
      ComplexGeometry.Smooth (ComplexGeometry.realProductCharts a) c.charts id →
    (∀ (b : B), ComplexGeometry.Hol (ComplexGeometry.fibreAtlas P b).charts c.charts fun x => (b, x)) →
      (∀ (x : V), ComplexGeometry.Hol a.charts c.charts fun b => (b, x)) →
        ComplexGeometry.Hol c.charts (ComplexGeometry.vectorAtlas P).charts id ∧
          ComplexGeometry.Hol (ComplexGeometry.vectorAtlas P).charts c.charts id
ComplexGeometry.vector_projection : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type uV}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type uF}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R),
  ComplexGeometry.Hol (ComplexGeometry.vectorAtlas P).charts a.charts Prod.fst ∧
    ComplexGeometry.Submersive (ComplexGeometry.vectorAtlas P).charts a.charts Prod.fst
ComplexGeometry.vector_sections_fibres : ∀ {B : Type uB} [inst : TopologicalSpace B] {E : Type uE}
  [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E] {V : Type uV}
  [inst_3 : NormedAddCommGroup V] [inst_4 : NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V] {W : Type uW}
  [inst_5 : NormedAddCommGroup W] [inst_6 : NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W] {F : Type uF}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
  {a : ComplexGeometry.Atlas E B} {R : ComplexGeometry.RealForm V W}
  (P : ComplexGeometry.HolomorphicPeriodFamily F a R),
  (∀ (x : V), ComplexGeometry.Hol a.charts (ComplexGeometry.vectorAtlas P).charts fun b => (b, x)) ∧
    ∀ (b : B),
      ComplexGeometry.Hol (ComplexGeometry.fibreAtlas P b).charts (ComplexGeometry.vectorAtlas P).charts fun x => (b, x)
ComplexGeometry.zeroTranslation : {V : Type uV} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : NormedSpace ℝ V] →
      (Λ : Submodule ℤ V) →
        (M : V ≃L[ℝ] V) → (hM : ∀ (x : V), x ∈ Λ ↔ M x ∈ Λ) → ComplexGeometry.TranslationSection Λ M hM
ComplexManifold.contDiffOn_infty_of_one : ∀ {E : Type u} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  {F : Type v} [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℂ F] [FiniteDimensional ℂ E]
  [FiniteDimensional ℂ F] {s : Set E}, IsOpen s → ∀ {f : E → F}, ContDiffOn ℂ 1 f s → ContDiffOn ℂ (↑⊤) f s
ComplexManifold.holomorphic_descent : ∀ {E : Type u} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  {F : Type v} [inst_2 : NormedAddCommGroup F] [inst_3 : NormedSpace ℂ F] {M : Type w} [inst_4 : TopologicalSpace M]
  [inst_5 : ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) 1 M] {Q : Type a} [inst_7 : TopologicalSpace Q]
  {G : Type b} [inst_8 : Group G] [inst_9 : MulAction G M] {Z : Type c} [inst_10 : TopologicalSpace Z]
  [inst_11 : ChartedSpace F Z] {q : M → Q} (hq : IsQuotientCoveringMap q G),
  (∀ (g : G), ContMDiff (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) 1 fun x => g • x) →
    ∀ (f : M → Z),
      ContMDiff (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ F) 1 f →
        (∀ (g : G) (x : M), f (g • x) = f x) →
          ∃! Φ, ContMDiff (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ F) 1 Φ ∧ ∀ (x : M), Φ (q x) = f x
ComplexManifold.maxAtlas : {H : Type u} →
  [inst : TopologicalSpace H] →
    {M : Type v} →
      [inst_1 : TopologicalSpace M] → StructureGroupoid H → ChartedSpace H M → Set (OpenPartialHomeomorph M H)
ComplexManifold.quotient_atlas_unique : ∀ {E : Type u} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  {M : Type v} [inst_2 : TopologicalSpace M] [inst_3 : ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) 1 M]
  {Q : Type w} [inst_5 : TopologicalSpace Q] {q : M → Q} (c₁ c₂ : ChartedSpace E Q),
  Function.Surjective q →
    IsLocalDiffeomorph (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) 1 q →
      IsLocalDiffeomorph (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) 1 q →
        IsManifold (modelWithCornersSelf ℂ E) 1 Q →
          IsManifold (modelWithCornersSelf ℂ E) 1 Q →
            ComplexManifold.maxAtlas (contDiffGroupoid 1 (modelWithCornersSelf ℂ E)) c₁ =
              ComplexManifold.maxAtlas (contDiffGroupoid 1 (modelWithCornersSelf ℂ E)) c₂
ComplexManifold.quotient_isManifold : ∀ {E : Type u} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E]
  {M : Type v} [inst_2 : TopologicalSpace M] [inst_3 : ChartedSpace E M] [IsManifold (modelWithCornersSelf ℂ E) 1 M]
  {Q : Type w} [inst_5 : TopologicalSpace Q] {G : Type a} [inst_6 : Group G] [inst_7 : MulAction G M] {q : M → Q}
  (hq : IsQuotientCoveringMap q G),
  (∀ (g : G), ContMDiff (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) 1 fun x => g • x) →
    IsManifold (modelWithCornersSelf ℂ E) 1 Q ∧
      IsLocalDiffeomorph (modelWithCornersSelf ℂ E) (modelWithCornersSelf ℂ E) 1 q
EquivariantAffine.PreciseSlices : (G : Type v) →
  [inst : Group G] → (U : Type w) → [TopologicalSpace U] → [MulAction G U] → Prop
EquivariantAffine.affine_weighted_sum : ∀ {E : Type u} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {ι : Type w} (s : Finset ι) (a : ι → ℝ) (x : ι → E),
  ∑ i ∈ s, a i = 1 → ∀ (R : E →L[ℝ] E) (c : E), R (∑ i ∈ s, a i • x i) + c = ∑ i ∈ s, a i • (R (x i) + c)
EquivariantAffine.continuous_section : ∀ {E : Type u} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {G : Type v} [inst_2 : Group G] {U : Type w} [inst_3 : TopologicalSpace U] [inst_4 : MulAction G U]
  [ContinuousConstSMul G U] [T2Space (MulAction.orbitRel.Quotient G U)]
  [ParacompactSpace (MulAction.orbitRel.Quotient G U)],
  EquivariantAffine.PreciseSlices G U →
    ∀ (R : G →* E ≃L[ℝ] E) (coc : G → E),
      (∀ (g h : G), coc (g * h) = coc g + (R g) (coc h)) → ∃ h, ∀ (g : G) (x : U), h (g • x) = (R g) (h x) + coc g
EquivariantAffine.finite_fixed : ∀ {E : Type u} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {G : Type v}
  [inst_2 : Group G] [inst_3 : Fintype G] (R : G →* E ≃L[ℝ] E) (coc : G → E),
  (∀ (g h : G), coc (g * h) = coc g + (R g) (coc h)) →
    ∀ (g : G), (R g) ((↑(Fintype.card G))⁻¹ • ∑ h, coc h) + coc g = (↑(Fintype.card G))⁻¹ • ∑ h, coc h
EquivariantAffine.finite_quotient_compact_preimage : ∀ {K : Type u_1} [inst : Group K] [Finite K] {X : Type u_2}
  [inst_2 : TopologicalSpace X] [T2Space X] [inst_4 : MulAction K X] [ContinuousConstSMul K X]
  (S : Set (MulAction.orbitRel.Quotient K X)), IsCompact S → IsCompact (Quotient.mk'' ⁻¹' S)
EquivariantAffine.invariant_bump : ∀ {G : Type v} [inst : Group G] {U : Type w} [inst_1 : TopologicalSpace U]
  [inst_2 : MulAction G U] {F : Type u_1} [inst_3 : NormedAddCommGroup F] [inst_4 : NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {H : Type u_2} [inst_6 : TopologicalSpace H] [inst_7 : ChartedSpace H U]
  (I : ModelWithCorners ℝ F H) [IsManifold I (↑⊤) U] [T2Space U] [SecondCountableTopology U]
  [inst_11 : TopologicalSpace G] [DiscreteTopology G] [ProperSMul G U]
  [ParacompactSpace (MulAction.orbitRel.Quotient G U)],
  (∀ (g : G), ContMDiff I I ↑⊤ fun x => g • x) →
    ∀ (x : U) [Finite ↥(MulAction.stabilizer G x)] (P : Set U),
      IsOpen P →
        (∀ (h : ↥(MulAction.stabilizer G x)), (fun y => ↑h • y) '' P = P) →
          (∀ g ∉ MulAction.stabilizer G x, Disjoint ((fun y => g • y) '' P) P) →
            ∀ (C L : Set U),
              IsCompact C →
                IsCompact L →
                  C ⊆ interior L →
                    L ⊆ P →
                      ∃ b,
                        ContMDiff I (modelWithCornersSelf ℝ ℝ) (↑⊤) b ∧
                          (∀ (z : U), 0 ≤ b z) ∧
                            (∀ (g : G) (z : U), b (g • z) = b z) ∧
                              tsupport b ⊆ EquivariantAffine.saturation L ∧ ∀ z ∈ C, 0 < b z
EquivariantAffine.invariant_partition : ∀ {G : Type v} [inst : Group G] {U : Type w} [inst_1 : TopologicalSpace U]
  [inst_2 : MulAction G U] {F : Type u_1} [inst_3 : NormedAddCommGroup F] [inst_4 : NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {H : Type u_2} [inst_6 : TopologicalSpace H] [inst_7 : ChartedSpace H U]
  (I : ModelWithCorners ℝ F H) [IsManifold I (↑⊤) U] [T2Space U] [SecondCountableTopology U]
  [inst_11 : TopologicalSpace G] [DiscreteTopology G] [ProperSMul G U]
  [ParacompactSpace (MulAction.orbitRel.Quotient G U)],
  (∀ (g : G), ContMDiff I I ↑⊤ fun x => g • x) →
    ∀ {ι : Type u_3} (V : ι → Set U),
      (∀ (i : ι), IsOpen (V i)) →
        (∀ (x : U), ∃ i, x ∈ EquivariantAffine.saturation (V i)) →
          ∃ ρ,
            (ρ.IsSubordinate fun i => EquivariantAffine.saturation (V i)) ∧
              ∀ (i : ι) (g : G) (x : U), (ρ i) (g • x) = (ρ i) x
EquivariantAffine.isOpen_saturation : ∀ {G : Type v} [inst : Group G] {U : Type w} [inst_1 : TopologicalSpace U]
  [inst_2 : MulAction G U] [ContinuousConstSMul G U] {V : Set U}, IsOpen V → IsOpen (EquivariantAffine.saturation V)
EquivariantAffine.local_section : ∀ {E : Type u} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {G : Type v} [inst_2 : Group G] {U : Type w} [inst_3 : TopologicalSpace U] [inst_4 : MulAction G U]
  [ContinuousConstSMul G U] (x : U) [inst_6 : Fintype ↥(MulAction.stabilizer G x)] (V : Set U),
  IsOpen V →
    x ∈ V →
      (∀ (h : ↥(MulAction.stabilizer G x)), (fun y => ↑h • y) '' V = V) →
        (∀ g ∉ MulAction.stabilizer G x, Disjoint ((fun y => g • y) '' V) V) →
          ∀ (R : G →* E ≃L[ℝ] E) (coc : G → E),
            (∀ (g h : G), coc (g * h) = coc g + (R g) (coc h)) →
              ∃ h,
                ContinuousOn h (EquivariantAffine.saturation V) ∧
                  (∀ (g : G),
                      ∀ y ∈ V,
                        h (g • y) = (R g) ((↑(Fintype.card ↥(MulAction.stabilizer G x)))⁻¹ • ∑ k, coc ↑k) + coc g) ∧
                    ∀ (g : G), ∀ y ∈ EquivariantAffine.saturation V, h (g • y) = (R g) (h y) + coc g
EquivariantAffine.locallyFinite_translates : ∀ {G : Type v} [inst : Group G] {U : Type w}
  [inst_1 : TopologicalSpace U] [inst_2 : MulAction G U] [inst_3 : TopologicalSpace G] [DiscreteTopology G]
  [ContinuousSMul G U] [ProperSMul G U] [WeaklyLocallyCompactSpace U] {T : Set U},
  IsCompact T → LocallyFinite fun g => (fun y => g • y) '' T
EquivariantAffine.preciseSlices_of_proper : ∀ {G : Type v} [inst : Group G] {U : Type w}
  [inst_1 : TopologicalSpace U] [inst_2 : MulAction G U] [inst_3 : TopologicalSpace G] [DiscreteTopology G]
  [ProperSMul G U] [T2Space U] [LocallyCompactSpace U], EquivariantAffine.PreciseSlices G U
EquivariantAffine.proper_slices : ∀ {G : Type v} [inst : Group G] {U : Type w} [inst_1 : TopologicalSpace U]
  [inst_2 : MulAction G U] [inst_3 : TopologicalSpace G] [DiscreteTopology G] [ContinuousSMul G U] [ProperSMul G U]
  [T2Space U] [LocallyCompactSpace U] (x : U),
  ∀ W ∈ nhds x,
    Finite ↥(MulAction.stabilizer G x) ∧
      ∃ V,
        IsOpen V ∧
          x ∈ V ∧
            V ⊆ W ∧
              IsCompact (closure V) ∧
                (∀ (h : ↥(MulAction.stabilizer G x)), (fun y => ↑h • y) '' V = V) ∧
                  ∀ g ∉ MulAction.stabilizer G x, Disjoint ((fun y => g • y) '' V) V
EquivariantAffine.saturation : {G : Type v} → [inst : Group G] → {U : Type w} → [MulAction G U] → Set U → Set U
EquivariantAffine.smooth_section : ∀ {E : Type u} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {G : Type v} [inst_2 : Group G] {U : Type w} [inst_3 : TopologicalSpace U] [inst_4 : MulAction G U] {F : Type u_1}
  [inst_5 : NormedAddCommGroup F] [inst_6 : NormedSpace ℝ F] [FiniteDimensional ℝ F] {H : Type u_2}
  [inst_8 : TopologicalSpace H] [inst_9 : ChartedSpace H U] (I : ModelWithCorners ℝ F H) [IsManifold I (↑⊤) U]
  [T2Space U] [SecondCountableTopology U] [inst_13 : TopologicalSpace G] [DiscreteTopology G] [ProperSMul G U]
  [ParacompactSpace (MulAction.orbitRel.Quotient G U)],
  (∀ (g : G), ContMDiff I I ↑⊤ fun x => g • x) →
    ∀ (R : G →* E ≃L[ℝ] E) (coc : G → E),
      (∀ (g h : G), coc (g * h) = coc g + (R g) (coc h)) →
        ∃ h, ContMDiff I (modelWithCornersSelf ℝ E) (↑⊤) h ∧ ∀ (g : G) (x : U), h (g • x) = (R g) (h x) + coc g
EquivariantTranslation.Data : (E : Type u) →
  [inst : NormedAddCommGroup E] → [NormedSpace ℝ E] → (G : Type v) → [Group G] → Type (max u v)
EquivariantTranslation.Data.Fibre : {E : Type u} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → {G : Type v} → [inst_2 : Group G] → EquivariantTranslation.Data E G → Type u
EquivariantTranslation.Data.H1 : {E : Type u} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → {G : Type v} → [inst_2 : Group G] → EquivariantTranslation.Data E G → Type (max u v)
EquivariantTranslation.Data.Homotopic : {E : Type u} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {G : Type v} →
        [inst_2 : Group G] →
          {U : Type w} →
            [inst_3 : TopologicalSpace U] →
              [inst_4 : MulAction G U] →
                (D : EquivariantTranslation.Data E G) → ↥(D.sections U) → ↥(D.sections U) → Prop
EquivariantTranslation.Data.SmoothHomotopic : {E : Type u} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {G : Type v} →
        [inst_2 : Group G] →
          {U : Type w} →
            [inst_3 : TopologicalSpace U] →
              [inst_4 : MulAction G U] →
                (D : EquivariantTranslation.Data E G) →
                  [DiscreteTopology ↥D.lattice] →
                    {F : Type u_1} →
                      [inst_6 : NormedAddCommGroup F] →
                        [inst_7 : NormedSpace ℝ F] →
                          {H : Type u_2} →
                            [inst_8 : TopologicalSpace H] →
                              [ChartedSpace H U] → ModelWithCorners ℝ F H → ↥(D.sections U) → ↥(D.sections U) → Prop
EquivariantTranslation.Data.classification : {E : Type u} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {G : Type v} →
        [inst_2 : Group G] →
          {U : Type w} →
            [inst_3 : TopologicalSpace U] →
              [inst_4 : MulAction G U] →
                (D : EquivariantTranslation.Data E G) →
                  [inst_5 : DiscreteTopology ↥D.lattice] →
                    [inst_6 : SimplyConnectedSpace U] →
                      [inst_7 : LocallyPathConnectedSpace U] →
                        [inst_8 : ContinuousConstSMul G U] →
                          [T2Space (MulAction.orbitRel.Quotient G U)] →
                            [ParacompactSpace (MulAction.orbitRel.Quotient G U)] →
                              EquivariantAffine.PreciseSlices G U → ↥(D.sections U) ⧸ D.defectHom.ker ≃+ D.H1
EquivariantTranslation.Data.classification_mk : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {G : Type v} [inst_2 : Group G] {U : Type w} [inst_3 : TopologicalSpace U]
  [inst_4 : MulAction G U] (D : EquivariantTranslation.Data E G) [inst_5 : DiscreteTopology ↥D.lattice]
  [inst_6 : SimplyConnectedSpace U] [inst_7 : LocallyPathConnectedSpace U] [inst_8 : ContinuousConstSMul G U]
  [inst_9 : T2Space (MulAction.orbitRel.Quotient G U)] [inst_10 : ParacompactSpace (MulAction.orbitRel.Quotient G U)]
  (hs : EquivariantAffine.PreciseSlices G U) (f : ↥(D.sections U)), (D.classification hs) ↑f = D.defectHom f
EquivariantTranslation.Data.coboundary : {E : Type u} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {G : Type v} → [inst_2 : Group G] → (D : EquivariantTranslation.Data E G) → ↥D.lattice →+ ↥D.cocycles
EquivariantTranslation.Data.coboundary_apply : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {G : Type v} [inst_2 : Group G] (D : EquivariantTranslation.Data E G) (l : ↥D.lattice)
  (g : G), ↑(D.coboundary l) g = l - (D.integralAction g) l
EquivariantTranslation.Data.cocycle_real : ∀ {E : Type u} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {G : Type v} [inst_2 : Group G] (D : EquivariantTranslation.Data E G) (d : ↥D.cocycles) (g h : G),
  ↑(↑d (g * h)) = ↑(↑d g) + (D.realAction g) ↑(↑d h)
EquivariantTranslation.Data.cocycles : {E : Type u} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {G : Type v} → [inst_2 : Group G] → (D : EquivariantTranslation.Data E G) → AddSubgroup (G → ↥D.lattice)
EquivariantTranslation.Data.cocycles_carrier : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {G : Type v} [inst_2 : Group G] (D : EquivariantTranslation.Data E G),
  ↑D.cocycles = {d | ∀ (g h : G), d (g * h) = d g + (D.integralAction g) (d h)}
EquivariantTranslation.Data.defectHom : {E : Type u} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {G : Type v} →
        [inst_2 : Group G] →
          {U : Type w} →
            [inst_3 : TopologicalSpace U] →
              [inst_4 : MulAction G U] →
                (D : EquivariantTranslation.Data E G) →
                  [DiscreteTopology ↥D.lattice] →
                    [ContinuousConstSMul G U] →
                      [SimplyConnectedSpace U] → [LocallyPathConnectedSpace U] → ↥(D.sections U) →+ D.H1
EquivariantTranslation.Data.defectHom_lift : ∀ {E : Type u} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {G : Type v} [inst_2 : Group G] {U : Type w} [inst_3 : TopologicalSpace U] [inst_4 : MulAction G U]
  (D : EquivariantTranslation.Data E G) [inst_5 : DiscreteTopology ↥D.lattice] [inst_6 : ContinuousConstSMul G U]
  [inst_7 : SimplyConnectedSpace U] [inst_8 : LocallyPathConnectedSpace U] (f : ↥(D.sections U)) (b : C(U, E)),
  (∀ (x : U), D.lattice.mkQ (b x) = ↑f x) →
    ∀ (d : ↥D.cocycles), (∀ (g : G) (x : U), b (g • x) - (D.realAction g) (b x) = ↑(↑d g)) → D.defectHom f = ↑d
EquivariantTranslation.Data.exists_adjust : ∀ {E : Type u} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {G : Type v} [inst_2 : Group G] {U : Type w} [inst_3 : TopologicalSpace U] [inst_4 : MulAction G U]
  (D : EquivariantTranslation.Data E G) [inst_5 : DiscreteTopology ↥D.lattice] [inst_6 : ContinuousConstSMul G U]
  [inst_7 : SimplyConnectedSpace U] [inst_8 : LocallyPathConnectedSpace U] {f g : ↥(D.sections U)},
  D.defectHom f = D.defectHom g →
    ∀ {bf bg : C(U, E)},
      (∀ (x : U), D.lattice.mkQ (bf x) = ↑f x) →
        (∀ (x : U), D.lattice.mkQ (bg x) = ↑g x) →
          ∀ {df dg : ↥D.cocycles},
            (∀ (a : G) (x : U), bf (a • x) - (D.realAction a) (bf x) = ↑(↑df a)) →
              (∀ (a : G) (x : U), bg (a • x) - (D.realAction a) (bg x) = ↑(↑dg a)) →
                ∃ l, ∀ (a : G) (x : U), bg (a • x) + ↑l - (D.realAction a) (bg x + ↑l) = ↑(↑df a)
EquivariantTranslation.Data.exists_lift : ∀ {E : Type u} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {G : Type v} [inst_2 : Group G] {U : Type w} [inst_3 : TopologicalSpace U] [inst_4 : MulAction G U]
  (D : EquivariantTranslation.Data E G) [DiscreteTopology ↥D.lattice] [SimplyConnectedSpace U]
  [LocallyPathConnectedSpace U] (f : ↥(D.sections U)), ∃ b, ∀ (x : U), D.lattice.mkQ (b x) = ↑f x
EquivariantTranslation.Data.fibreAction : {E : Type u} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {G : Type v} → [inst_2 : Group G] → (D : EquivariantTranslation.Data E G) → G → D.Fibre ≃ₜ+ D.Fibre
EquivariantTranslation.Data.fibreAction_mk : ∀ {E : Type u} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {G : Type v} [inst_2 : Group G] (D : EquivariantTranslation.Data E G) (g : G) (x : E),
  (D.fibreAction g) (D.lattice.mkQ x) = D.lattice.mkQ ((D.realAction g) x)
EquivariantTranslation.Data.finite_order_norm : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {G : Type v} [inst_2 : Group G] (D : EquivariantTranslation.Data E G) (d : ↥D.cocycles)
  (g : G) (m : ℕ), g ^ m = 1 → ∑ j ∈ Finset.range m, (D.integralAction (g ^ j)) (↑d g) = 0
EquivariantTranslation.Data.homotopic_iff : ∀ {E : Type u} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {G : Type v} [inst_2 : Group G] {U : Type w} [inst_3 : TopologicalSpace U] [inst_4 : MulAction G U]
  (D : EquivariantTranslation.Data E G) [inst_5 : DiscreteTopology ↥D.lattice] [inst_6 : ContinuousConstSMul G U]
  [inst_7 : SimplyConnectedSpace U] [inst_8 : LocallyPathConnectedSpace U] (f g : ↥(D.sections U)),
  D.Homotopic f g ↔ D.defectHom f = D.defectHom g
EquivariantTranslation.Data.homotopy_invariance : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {G : Type v} [inst_2 : Group G] {U : Type w} [inst_3 : TopologicalSpace U]
  [inst_4 : MulAction G U] (D : EquivariantTranslation.Data E G) [inst_5 : DiscreteTopology ↥D.lattice]
  [inst_6 : ContinuousConstSMul G U] [inst_7 : SimplyConnectedSpace U] [inst_8 : LocallyPathConnectedSpace U]
  (f g : ↥(D.sections U)), D.Homotopic f g → D.defectHom f = D.defectHom g
EquivariantTranslation.Data.interpolate_equivariant : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {G : Type v} [inst_2 : Group G] {U : Type w} [TopologicalSpace U] [inst_4 : MulAction G U]
  (D : EquivariantTranslation.Data E G) (b b' : U → E) (d : ↥D.cocycles),
  (∀ (a : G) (x : U), b (a • x) - (D.realAction a) (b x) = ↑(↑d a)) →
    (∀ (a : G) (x : U), b' (a • x) - (D.realAction a) (b' x) = ↑(↑d a)) →
      ∀ (t : ℝ) (a : G) (x : U),
        D.lattice.mkQ ((1 - t) • b (a • x) + t • b' (a • x)) =
          (D.fibreAction a) (D.lattice.mkQ ((1 - t) • b x + t • b' x))
EquivariantTranslation.Data.lift_change : ∀ {E : Type u} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {G : Type v} [inst_2 : Group G] {U : Type w} [TopologicalSpace U] [inst_4 : MulAction G U]
  (D : EquivariantTranslation.Data E G) (b : U → E) (l : ↥D.lattice) (g : G) (x : U),
  b (g • x) + ↑l - (D.realAction g) (b x + ↑l) = b (g • x) - (D.realAction g) (b x) + ↑(↑(D.coboundary l) g)
EquivariantTranslation.Data.lift_cocycle : ∀ {E : Type u} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {G : Type v} [inst_2 : Group G] {U : Type w} [inst_3 : TopologicalSpace U] [inst_4 : MulAction G U]
  (D : EquivariantTranslation.Data E G) [DiscreteTopology ↥D.lattice] [ContinuousConstSMul G U] [ConnectedSpace U]
  (f : ↥(D.sections U)) (b : C(U, E)),
  (∀ (x : U), D.lattice.mkQ (b x) = ↑f x) → ∃ d, ∀ (g : G) (x : U), b (g • x) - (D.realAction g) (b x) = ↑(↑d g)
EquivariantTranslation.Data.peripheralData : {E : Type u} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {G : Type v} → [inst_2 : Group G] → EquivariantTranslation.Data E G → G → MappingTorus.LatticeModel.Data E
EquivariantTranslation.Data.realize : ∀ {E : Type u} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {G : Type v} [inst_2 : Group G] {U : Type w} [inst_3 : TopologicalSpace U] [inst_4 : MulAction G U]
  (D : EquivariantTranslation.Data E G) [inst_5 : DiscreteTopology ↥D.lattice] [inst_6 : SimplyConnectedSpace U]
  [inst_7 : LocallyPathConnectedSpace U] [inst_8 : ContinuousConstSMul G U] [T2Space (MulAction.orbitRel.Quotient G U)]
  [ParacompactSpace (MulAction.orbitRel.Quotient G U)],
  EquivariantAffine.PreciseSlices G U → ∀ (d : ↥D.cocycles), ∃ f, D.defectHom f = ↑d
EquivariantTranslation.Data.realize_smooth : ∀ {E : Type u} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {G : Type v} [inst_2 : Group G] {U : Type w} [inst_3 : TopologicalSpace U] [inst_4 : MulAction G U]
  (D : EquivariantTranslation.Data E G) [inst_5 : DiscreteTopology ↥D.lattice] [inst_6 : SimplyConnectedSpace U]
  [inst_7 : LocallyPathConnectedSpace U] {F : Type u_1} [inst_8 : NormedAddCommGroup F] [inst_9 : NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {H : Type u_2} [inst_11 : TopologicalSpace H] [inst_12 : ChartedSpace H U]
  (I : ModelWithCorners ℝ F H) [IsManifold I (↑⊤) U] [T2Space U] [SecondCountableTopology U]
  [inst_16 : TopologicalSpace G] [DiscreteTopology G] [inst_18 : ProperSMul G U]
  [ParacompactSpace (MulAction.orbitRel.Quotient G U)],
  (∀ (a : G), ContMDiff I I ↑⊤ fun x => a • x) →
    ∀ (d : ↥D.cocycles), ∃ f, ContMDiff I (modelWithCornersSelf ℝ E) ↑⊤ ⇑↑f ∧ D.defectHom f = ↑d
EquivariantTranslation.Data.restriction : {E : Type u} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {G : Type v} →
        [inst_2 : Group G] →
          {U : Type w} →
            [inst_3 : TopologicalSpace U] →
              [inst_4 : MulAction G U] →
                (D : EquivariantTranslation.Data E G) →
                  (g : G) →
                    (η : C(ℝ, U)) → (∀ (s : ℝ), η (s + 1) = g • η s) → ↥(D.sections U) → ↥(D.peripheralData g).Section
EquivariantTranslation.Data.restriction_apply : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {G : Type v} [inst_2 : Group G] {U : Type w} [inst_3 : TopologicalSpace U]
  [inst_4 : MulAction G U] (D : EquivariantTranslation.Data E G) (g : G) (η : C(ℝ, U))
  (hη : ∀ (s : ℝ), η (s + 1) = g • η s) (f : ↥(D.sections U)) (s : ℝ), ↑(D.restriction g η hη f) s = ↑f (η s)
EquivariantTranslation.Data.restriction_defect : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {G : Type v} [inst_2 : Group G] {U : Type w} [inst_3 : TopologicalSpace U]
  [inst_4 : MulAction G U] (D : EquivariantTranslation.Data E G) [inst_5 : DiscreteTopology ↥D.lattice] (g : G)
  (η : C(ℝ, U)) (hη : ∀ (s : ℝ), η (s + 1) = g • η s) (f : ↥(D.sections U)) (b : C(U, E)),
  (∀ (x : U), D.lattice.mkQ (b x) = ↑f x) →
    ∀ (d : ↥D.cocycles),
      (∀ (a : G) (x : U), b (a • x) - (D.realAction a) (b x) = ↑(↑d a)) →
        (D.peripheralData g).defect (D.restriction g η hη f) = (D.peripheralData g).image.mkQ (↑d g) ∧
          ∀ (s : ℝ), b (η (s + 1)) - (D.realAction g) (b (η s)) = ↑(↑d g)
EquivariantTranslation.Data.restriction_homotopy : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {G : Type v} [inst_2 : Group G] {U : Type w} [inst_3 : TopologicalSpace U]
  [inst_4 : MulAction G U] (D : EquivariantTranslation.Data E G) (g : G) (η : C(ℝ, U))
  (hη : ∀ (s : ℝ), η (s + 1) = g • η s) (f₀ f₁ : ↥(D.sections U)),
  D.Homotopic f₀ f₁ → (D.peripheralData g).Isotopic (D.restriction g η hη f₀) (D.restriction g η hη f₁)
EquivariantTranslation.Data.restriction_smooth : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {G : Type v} [inst_2 : Group G] {U : Type w} [inst_3 : TopologicalSpace U]
  [inst_4 : MulAction G U] (D : EquivariantTranslation.Data E G) [inst_5 : DiscreteTopology ↥D.lattice] {F : Type u_1}
  [inst_6 : NormedAddCommGroup F] [inst_7 : NormedSpace ℝ F] {H : Type u_2} [inst_8 : TopologicalSpace H]
  [inst_9 : ChartedSpace H U] (I : ModelWithCorners ℝ F H) (g : G) (η : C(ℝ, U)) (hη : ∀ (s : ℝ), η (s + 1) = g • η s),
  ContMDiff (modelWithCornersSelf ℝ ℝ) I ↑⊤ ⇑η →
    ∀ (f : ↥(D.sections U)),
      ContMDiff I (modelWithCornersSelf ℝ E) ↑⊤ ⇑↑f →
        ∀ (b : C(U, E)),
          ContMDiff I (modelWithCornersSelf ℝ E) ↑⊤ ⇑b →
            ContMDiff (modelWithCornersSelf ℝ ℝ) (modelWithCornersSelf ℝ E) ↑⊤ ⇑↑(D.restriction g η hη f) ∧
              ContDiff ℝ (↑⊤) (⇑b ∘ ⇑η)
EquivariantTranslation.Data.restriction_smooth_homotopy : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {G : Type v} [inst_2 : Group G] {U : Type w} [inst_3 : TopologicalSpace U]
  [inst_4 : MulAction G U] (D : EquivariantTranslation.Data E G) [inst_5 : DiscreteTopology ↥D.lattice] {F : Type u_1}
  [inst_6 : NormedAddCommGroup F] [inst_7 : NormedSpace ℝ F] {H : Type u_2} [inst_8 : TopologicalSpace H]
  [inst_9 : ChartedSpace H U] (I : ModelWithCorners ℝ F H) (g : G) (η : C(ℝ, U)) (hη : ∀ (s : ℝ), η (s + 1) = g • η s),
  ContMDiff (modelWithCornersSelf ℝ ℝ) I ↑⊤ ⇑η →
    ∀ (f₀ f₁ : ↥(D.sections U)),
      D.SmoothHomotopic I f₀ f₁ →
        (D.peripheralData g).SmoothIsotopic (D.restriction g η hη f₀) (D.restriction g η hη f₁)
EquivariantTranslation.Data.sectionOf : {E : Type u} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {G : Type v} →
        [inst_2 : Group G] →
          {U : Type w} →
            [inst_3 : TopologicalSpace U] →
              [inst_4 : MulAction G U] →
                (D : EquivariantTranslation.Data E G) →
                  (d : ↥D.cocycles) →
                    (h : C(U, E)) → (∀ (g : G) (x : U), h (g • x) = (D.realAction g) (h x) + ↑(↑d g)) → ↥(D.sections U)
EquivariantTranslation.Data.sections : {E : Type u} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {G : Type v} →
        [inst_2 : Group G] →
          (D : EquivariantTranslation.Data E G) →
            (U : Type w) → [inst_3 : TopologicalSpace U] → [MulAction G U] → AddSubgroup C(U, D.Fibre)
EquivariantTranslation.Data.sections_carrier : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {G : Type v} [inst_2 : Group G] {U : Type w} [inst_3 : TopologicalSpace U]
  [inst_4 : MulAction G U] (D : EquivariantTranslation.Data E G),
  ↑(D.sections U) = {f | ∀ (g : G) (x : U), f (g • x) = (D.fibreAction g) (f x)}
EquivariantTranslation.Data.smooth_homotopic_iff : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {G : Type v} [inst_2 : Group G] {U : Type w} [inst_3 : TopologicalSpace U]
  [inst_4 : MulAction G U] (D : EquivariantTranslation.Data E G) [inst_5 : DiscreteTopology ↥D.lattice]
  [inst_6 : ContinuousConstSMul G U] [inst_7 : SimplyConnectedSpace U] [inst_8 : LocallyPathConnectedSpace U]
  {F : Type u_1} [inst_9 : NormedAddCommGroup F] [inst_10 : NormedSpace ℝ F] {H : Type u_2}
  [inst_11 : TopologicalSpace H] [inst_12 : ChartedSpace H U] (I : ModelWithCorners ℝ F H) (f g : ↥(D.sections U)),
  ContMDiff I (modelWithCornersSelf ℝ E) ↑⊤ ⇑↑f →
    ContMDiff I (modelWithCornersSelf ℝ E) ↑⊤ ⇑↑g → (D.SmoothHomotopic I f g ↔ D.defectHom f = D.defectHom g)
EquivariantTranslation.Data.toLatticeData : {E : Type u} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {G : Type v} → [inst_2 : Group G] → EquivariantTranslation.Data E G → MappingTorus.LatticeModel.Data E
EquivariantTranslation.quotientTranslation : {G : Type v} →
  [inst : Group G] →
    {U : Type u} →
      {T : Type w} →
        [inst_1 : TopologicalSpace U] →
          [inst_2 : TopologicalSpace T] →
            [inst_3 : AddCommGroup T] →
              [IsTopologicalAddGroup T] →
                [inst_5 : MulAction G U] →
                  [inst_6 : MulAction G (U × T)] →
                    (R : G → T ≃ₜ+ T) →
                      (a : G → U → T) →
                        (∀ (g : G) (u : U) (x : T), g • (u, x) = (g • u, (R g) x + a g u)) →
                          (f : C(U, T)) →
                            (∀ (g : G) (u : U), f (g • u) = (R g) (f u)) →
                              MulAction.orbitRel.Quotient G (U × T) ≃ₜ MulAction.orbitRel.Quotient G (U × T)
EquivariantTranslation.quotientTranslation_mk : ∀ {G : Type v} [inst : Group G] {U : Type u} {T : Type w}
  [inst_1 : TopologicalSpace U] [inst_2 : TopologicalSpace T] [inst_3 : AddCommGroup T]
  [inst_4 : IsTopologicalAddGroup T] [inst_5 : MulAction G U] [inst_6 : MulAction G (U × T)] (R : G → T ≃ₜ+ T)
  (a : G → U → T) (ha : ∀ (g : G) (u : U) (x : T), g • (u, x) = (g • u, (R g) x + a g u)) (f : C(U, T))
  (hf : ∀ (g : G) (u : U), f (g • u) = (R g) (f u)) (u : U) (x : T),
  (EquivariantTranslation.quotientTranslation R a ha f hf) (Quotient.mk'' (u, x)) = Quotient.mk'' (u, x + f u)
Glue.SmoothCharts : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {H : Type u_2} →
        [inst_2 : TopologicalSpace H] →
          ModelWithCorners ℝ E H →
            {B : Type u_3} →
              {O : Type u_4} →
                {C : Type u_5} →
                  [inst : TopologicalSpace O] →
                    [inst_3 : TopologicalSpace C] →
                      [ChartedSpace H O] → [ChartedSpace H C] → (B → O) → (B → C) → Type (max (max u_2 u_4) u_5)
Glue.capMap : {A : Type u_4} →
  {O : Type u_5} → {C : Type u_6} → (A → O) → (e₁ : A → O) → (i : A → C) → (O → O) → C → Glue e₁ i
Glue.capMap_apply : ∀ {A : Type u_4} {O : Type u_5} {C : Type u_6} (e₀ e₁ : A → O) (i : A → C),
  Function.Injective i → ∀ (K : O → O) (z : A), Glue.capMap e₀ e₁ i K (i z) = Glue.inl e₁ i (K (e₀ z))
Glue.capMap_of_mem : ∀ {A : Type u_4} {O : Type u_5} {C : Type u_6} (e₀ e₁ : A → O) (i : A → C),
  Function.Injective i →
    ∀ (K : O → O) (C' : Set C),
      (∀ (z : A), i z ∈ C' → e₁ z = K (e₀ z)) → ∀ {c : C}, c ∈ C' → Glue.capMap e₀ e₁ i K c = Glue.inr e₁ i c
Glue.capMap_of_not_mem : ∀ {A : Type u_4} {O : Type u_5} {C : Type u_6} (e₀ e₁ : A → O) (i : A → C) (K : O → O)
  {c : C}, c ∉ Set.range i → Glue.capMap e₀ e₁ i K c = Glue.inr e₁ i c
Glue.compareAlong : {A : Type u_4} →
  {O : Type u_5} →
    {C : Type u_6} →
      [inst : TopologicalSpace A] →
        [inst_1 : TopologicalSpace O] →
          [inst_2 : TopologicalSpace C] →
            (e₀ e₁ : A → O) →
              Continuous e₀ →
                Continuous e₁ →
                  (i : A → C) →
                    Topology.IsOpenEmbedding i →
                      (C' : Set C) →
                        IsOpen C' →
                          C' ∪ Set.range i = Set.univ →
                            (K : O ≃ₜ O) → (∀ (z : A), i z ∈ C' → e₁ z = K (e₀ z)) → Glue e₀ i ≃ₜ Glue e₁ i
Glue.compareAlong_inr : ∀ {A : Type u_4} {O : Type u_5} {C : Type u_6} [inst : TopologicalSpace A]
  [inst_1 : TopologicalSpace O] [inst_2 : TopologicalSpace C] (e₀ e₁ : A → O) (he₀ : Continuous e₀)
  (he₁ : Continuous e₁) (i : A → C) (hi : Topology.IsOpenEmbedding i) (C' : Set C) (hC' : IsOpen C')
  (hcover : C' ∪ Set.range i = Set.univ) (K : O ≃ₜ O) (h : ∀ (z : A), i z ∈ C' → e₁ z = K (e₀ z)) {c : C},
  c ∈ C' → (Glue.compareAlong e₀ e₁ he₀ he₁ i hi C' hC' hcover K h) (Glue.inr e₀ i c) = Glue.inr e₁ i c
Glue.compatibleHomeomorph : {B : Type u} →
  {O : Type v} →
    {C : Type w} →
      [inst : TopologicalSpace O] →
        [inst_1 : TopologicalSpace C] →
          (f₀ f₁ : B → O) → (i : B → C) → (K : O ≃ₜ O) → (∀ (b : B), f₁ b = K (f₀ b)) → Glue f₀ i ≃ₜ Glue f₁ i
Glue.compatibleHomeomorph_inl : ∀ {B : Type u} {O : Type v} {C : Type w} [inst : TopologicalSpace O]
  [inst_1 : TopologicalSpace C] (f₀ f₁ : B → O) (i : B → C) (K : O ≃ₜ O) (h : ∀ (b : B), f₁ b = K (f₀ b)) (x : O),
  (Glue.compatibleHomeomorph f₀ f₁ i K h) (Glue.inl f₀ i x) = Glue.inl f₁ i (K x)
Glue.compatibleHomeomorph_inr : ∀ {B : Type u} {O : Type v} {C : Type w} [inst : TopologicalSpace O]
  [inst_1 : TopologicalSpace C] (f₀ f₁ : B → O) (i : B → C) (K : O ≃ₜ O) (h : ∀ (b : B), f₁ b = K (f₀ b)) (x : C),
  (Glue.compatibleHomeomorph f₀ f₁ i K h) (Glue.inr f₀ i x) = Glue.inr f₁ i x
Glue.compatible_smooth : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {H : Type u_2}
  [inst_2 : TopologicalSpace H] (I : ModelWithCorners ℝ E H) {B : Type u_3} {O : Type u_4} {C : Type u_5}
  [inst_3 : TopologicalSpace O] [inst_4 : TopologicalSpace C] [inst_5 : ChartedSpace H O] [inst_6 : ChartedSpace H C]
  (f₀ f₁ : B → O) (i : B → C) (K : O ≃ₜ O) (h : ∀ (b : B), f₁ b = K (f₀ b)) (S₀ : Glue.SmoothCharts I f₀ i)
  (S₁ : Glue.SmoothCharts I f₁ i),
  ContMDiff I I ↑⊤ ⇑K →
    ContMDiff I I ↑⊤ ⇑K.symm →
      ContMDiff I I ↑⊤ ⇑(Glue.compatibleHomeomorph f₀ f₁ i K h) ∧
        ContMDiff I I ↑⊤ ⇑(Glue.compatibleHomeomorph f₀ f₁ i K h).symm
Glue.contMDiffAt_extChartAt_comp_of_eventuallyEq : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {H : Type u_2} [inst_2 : TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type u_3}
  {N : Type u_4} [inst_3 : TopologicalSpace M] [inst_4 : ChartedSpace H M] [inst_5 : TopologicalSpace N]
  [inst_6 : ChartedSpace H N] {g : M → N} {x : M},
  ↑(extChartAt I (g x)) ∘ g =ᶠ[nhds x] ↑(extChartAt I x) →
    ContMDiffAt I (modelWithCornersSelf ℝ E) (↑⊤) (↑(extChartAt I (g x)) ∘ g) x
Glue.contMDiff_capMap : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {H : Type u_2}
  [inst_2 : TopologicalSpace H] (I : ModelWithCorners ℝ E H) {A : Type u_3} {O : Type u_4} {C : Type u_5}
  [inst_3 : TopologicalSpace A] [inst_4 : TopologicalSpace O] [inst_5 : TopologicalSpace C] [inst_6 : ChartedSpace H A]
  [inst_7 : ChartedSpace H O] [inst_8 : ChartedSpace H C] (e₀ e₁ : A → O),
  ContMDiff I I (↑⊤) e₀ →
    ∀ (i : A → C),
      Topology.IsOpenEmbedding i →
        IsLocalDiffeomorph I I (↑⊤) i →
          ∀ (K : O ≃ₜ O),
            ContMDiff I I ↑⊤ ⇑K →
              ∀ (C' : Set C),
                IsOpen C' →
                  C' ∪ Set.range i = Set.univ →
                    (∀ (z : A), i z ∈ C' → e₁ z = K (e₀ z)) →
                      ∀ [inst_9 : ChartedSpace H (Glue e₁ i)],
                        IsLocalDiffeomorph I I (↑⊤) (Glue.inl e₁ i) →
                          IsLocalDiffeomorph I I (↑⊤) (Glue.inr e₁ i) → ContMDiff I I (↑⊤) (Glue.capMap e₀ e₁ i ⇑K)
Glue.continuous_capMap : ∀ {A : Type u_4} {O : Type u_5} {C : Type u_6} [inst : TopologicalSpace A]
  [inst_1 : TopologicalSpace O] [inst_2 : TopologicalSpace C] (e₀ e₁ : A → O),
  Continuous e₀ →
    ∀ (i : A → C),
      Topology.IsOpenEmbedding i →
        ∀ (K : O ≃ₜ O) (C' : Set C),
          IsOpen C' →
            C' ∪ Set.range i = Set.univ → (∀ (z : A), i z ∈ C' → e₁ z = K (e₀ z)) → Continuous (Glue.capMap e₀ e₁ i ⇑K)
Glue.emptyGlueHomeomorph : {B : Type u_4} →
  {O : Type u_5} →
    {C : Type u_6} →
      [IsEmpty B] →
        [inst : TopologicalSpace O] → [inst_1 : TopologicalSpace C] → (f : B → O) → (i : B → C) → O ⊕ C ≃ₜ Glue f i
Glue.emptyGlueHomeomorph_apply : ∀ {B : Type u_4} {O : Type u_5} {C : Type u_6} [inst : IsEmpty B]
  [inst_1 : TopologicalSpace O] [inst_2 : TopologicalSpace C] (f : B → O) (i : B → C) (x : O ⊕ C),
  (Glue.emptyGlueHomeomorph f i) x = Glue.mk f i x
Glue.gluingCharts : {H : Type u_1} →
  {B : Type u_2} →
    {O : Type u_3} →
      {C : Type u_4} →
        [inst : TopologicalSpace H] →
          [inst_1 : TopologicalSpace B] →
            [inst_2 : TopologicalSpace O] →
              [inst_3 : TopologicalSpace C] →
                [ChartedSpace H O] →
                  [ChartedSpace H C] →
                    (f : B → O) →
                      (i : B → C) → Topology.IsOpenEmbedding f → Topology.IsOpenEmbedding i → ChartedSpace H (Glue f i)
Glue.homeomorph_chartAt_eventuallyEq : ∀ {H : Type u_1} {M : Type u_2} {N : Type u_3} [inst : TopologicalSpace H]
  [inst_1 : TopologicalSpace M] [inst_2 : TopologicalSpace N] [inst_3 : ChartedSpace H M] (g : M ≃ₜ N) (z : N),
  ↑(chartAt H z) =ᶠ[nhds z] ↑(chartAt H (g.symm z)) ∘ ⇑g.symm
Glue.inner_agreement : ∀ {A : Type u} {C : Type v} {O : Type w} (B C' : Set C) (a b : ℝ)
  (param : ↑B ≃ A × ↑(Set.Ioo 0 a)) (f₀ f₁ : ↑B → O) (K : O → O),
  (∀ (y : ↑B), ↑(param y).2 ≤ b → f₁ y = K (f₀ y)) →
    (∀ (y : ↑B), ↑y ∈ C' → ↑(param y).2 < b) → ∀ (y : ↑B), ↑y ∈ C' → f₁ y = K (f₀ y)
Glue.isLocalDiffeomorph_of_openEmbedding : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {H : Type u_2} [inst_2 : TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type u_3} {N : Type u_4}
  [inst_3 : TopologicalSpace M] [inst_4 : ChartedSpace H M] [inst_5 : TopologicalSpace N] [inst_6 : ChartedSpace H N]
  [inst_7 : Nonempty M] (φ : M → N) (hφ : Topology.IsOpenEmbedding φ),
  (∀ (x : M), ContMDiffAt I (modelWithCornersSelf ℝ E) (↑⊤) (↑(extChartAt I (φ x)) ∘ φ) x) →
    (∀ (x : M),
        ContMDiffAt I (modelWithCornersSelf ℝ E) (↑⊤)
          (↑(extChartAt I x) ∘ ↑(Topology.IsOpenEmbedding.toOpenPartialHomeomorph φ hφ).symm) (φ x)) →
      IsLocalDiffeomorph I I (↑⊤) φ
Glue.pushed_homeomorph_smooth : ∀ {F : Type u_1} {H : Type u_2} {M : Type u_3} {N : Type u_4}
  [inst : NormedAddCommGroup F] [inst_1 : NormedSpace ℝ F] [inst_2 : TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  [inst_3 : TopologicalSpace M] [inst_4 : ChartedSpace H M] [inst_5 : TopologicalSpace N] (g : M ≃ₜ N),
  IsLocalDiffeomorph I I ↑⊤ ⇑g ∧ ContMDiff I I ↑⊤ ⇑g.symm
Glue.reparamHomeomorph : {B : Type u} →
  {O : Type v} →
    {C : Type w} →
      [inst : TopologicalSpace B] →
        [inst_1 : TopologicalSpace O] →
          [inst_2 : TopologicalSpace C] →
            (e : B → O) → (f : B → C) → (s : B ≃ₜ B) → Glue e (f ∘ ⇑s.symm) ≃ₜ Glue (e ∘ ⇑s) f
Glue.reparamHomeomorph_inl : ∀ {B : Type u} {O : Type v} {C : Type w} [inst : TopologicalSpace B]
  [inst_1 : TopologicalSpace O] [inst_2 : TopologicalSpace C] (e : B → O) (f : B → C) (s : B ≃ₜ B) (x : O),
  (Glue.reparamHomeomorph e f s) (Glue.inl e (f ∘ ⇑s.symm) x) = Glue.inl (e ∘ ⇑s) f x
Glue.reparamHomeomorph_inr : ∀ {B : Type u} {O : Type v} {C : Type w} [inst : TopologicalSpace B]
  [inst_1 : TopologicalSpace O] [inst_2 : TopologicalSpace C] (e : B → O) (f : B → C) (s : B ≃ₜ B) (x : C),
  (Glue.reparamHomeomorph e f s) (Glue.inr e (f ∘ ⇑s.symm) x) = Glue.inr (e ∘ ⇑s) f x
Glue.reparam_forward : ∀ {B : Type u} {O : Type v} {C : Type w} [inst : TopologicalSpace B] [TopologicalSpace O]
  [TopologicalSpace C] (e : B → O) (f : B → C) (s : B ≃ₜ B) (q : B),
  Glue.inr e (f ∘ ⇑s.symm) (f q) = Glue.inl e (f ∘ ⇑s.symm) (e (s q))
Glue.smoothCharts : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {H : Type u_2} →
        [inst_2 : TopologicalSpace H] →
          (I : ModelWithCorners ℝ E H) →
            {B : Type u_3} →
              {O : Type u_4} →
                {C : Type u_5} →
                  [inst_3 : TopologicalSpace B] →
                    [inst_4 : TopologicalSpace O] →
                      [inst_5 : TopologicalSpace C] →
                        [inst_6 : ChartedSpace H B] →
                          [inst_7 : ChartedSpace H O] →
                            [inst_8 : ChartedSpace H C] →
                              (f : B → O) →
                                (i : B → C) →
                                  Topology.IsOpenEmbedding f →
                                    Topology.IsOpenEmbedding i →
                                      IsLocalDiffeomorph I I (↑⊤) f →
                                        IsLocalDiffeomorph I I (↑⊤) i → Glue.SmoothCharts I f i
Glue.smoothCharts_charts : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {H : Type u_2}
  [inst_2 : TopologicalSpace H] (I : ModelWithCorners ℝ E H) {B : Type u_3} {O : Type u_4} {C : Type u_5}
  [inst_3 : TopologicalSpace B] [inst_4 : TopologicalSpace O] [inst_5 : TopologicalSpace C] [inst_6 : ChartedSpace H B]
  [inst_7 : ChartedSpace H O] [inst_8 : ChartedSpace H C] (f : B → O) (i : B → C) (hf : Topology.IsOpenEmbedding f)
  (hi : Topology.IsOpenEmbedding i) (hfs : IsLocalDiffeomorph I I (↑⊤) f) (his : IsLocalDiffeomorph I I (↑⊤) i),
  (Glue.smoothCharts I f i hf hi hfs his).charts = Glue.gluingCharts f i hf hi
Glue.smooth_of_piecewise : ∀ {B : Type u} {O C : Type v} {X : Type w} [inst : TopologicalSpace O]
  [inst_1 : TopologicalSpace C] [inst_2 : TopologicalSpace X] {E : Type u_1} [inst_3 : NormedAddCommGroup E]
  [inst_4 : NormedSpace ℝ E] {H : Type u_2} [inst_5 : TopologicalSpace H] [inst_6 : ChartedSpace H O]
  [inst_7 : ChartedSpace H C] [inst_8 : ChartedSpace H X] (I : ModelWithCorners ℝ E H) (f : B → O) (i : B → C)
  [inst_9 : ChartedSpace H (Glue f i)],
  IsLocalDiffeomorph I I (↑⊤) (Glue.inl f i) →
    IsLocalDiffeomorph I I (↑⊤) (Glue.inr f i) →
      ∀ (h : Glue f i → X),
        ContMDiff I I (↑⊤) (h ∘ Glue.inl f i) → ContMDiff I I (↑⊤) (h ∘ Glue.inr f i) → ContMDiff I I (↑⊤) h
MappingTorus.LatticeModel.Data : (E : Type u) → [inst : NormedAddCommGroup E] → [NormedSpace ℝ E] → Type u
MappingTorus.LatticeModel.Data.Coinvariants : {E : Type u} →
  [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → MappingTorus.LatticeModel.Data E → Type u
MappingTorus.LatticeModel.Data.Fibre : {E : Type u} →
  [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → MappingTorus.LatticeModel.Data E → Type u
MappingTorus.LatticeModel.Data.Intertwiner : {E : Type u} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {E' : Type v} →
        [inst_2 : NormedAddCommGroup E'] →
          [inst_3 : NormedSpace ℝ E'] →
            MappingTorus.LatticeModel.Data E → MappingTorus.LatticeModel.Data E' → Type (max u v)
MappingTorus.LatticeModel.Data.Intertwiner.affineConjugacy : {E : Type u} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {E' : Type v} →
        [inst_2 : NormedAddCommGroup E'] →
          [inst_3 : NormedSpace ℝ E'] →
            {D : MappingTorus.LatticeModel.Data E} →
              {D' : MappingTorus.LatticeModel.Data E'} →
                (L : D.Intertwiner D') →
                  (c : E) → (c' a : E') → L.realMap c + a - D'.monodromy a - c' ∈ D'.lattice → D.Total c ≃ₜ D'.Total c'
MappingTorus.LatticeModel.Data.Intertwiner.affineConjugacy_mk : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {E' : Type v} [inst_2 : NormedAddCommGroup E'] [inst_3 : NormedSpace ℝ E']
  {D : MappingTorus.LatticeModel.Data E} {D' : MappingTorus.LatticeModel.Data E'} (L : D.Intertwiner D') (c : E)
  (c' a : E') (h : L.realMap c + a - D'.monodromy a - c' ∈ D'.lattice) (x : D.Fibre) (s : ℝ),
  (L.affineConjugacy c c' a h) (D.point c x s) = D'.point c' (L.fibreMap x + D'.lattice.mkQ a) s
MappingTorus.LatticeModel.Data.Intertwiner.affineConjugacy_translation : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {E' : Type v} [inst_2 : NormedAddCommGroup E'] [inst_3 : NormedSpace ℝ E']
  {D : MappingTorus.LatticeModel.Data E} {D' : MappingTorus.LatticeModel.Data E'} (L : D.Intertwiner D') (c : E)
  (c' a : E') (h : L.realMap c + a - D'.monodromy a - c' ∈ D'.lattice) (f : ↥D.Section) (z : D.Total c),
  (L.affineConjugacy c c' a h) ((D.translation c f) z) =
    (D'.translation c' (L.sectionMap f)) ((L.affineConjugacy c c' a h) z)
MappingTorus.LatticeModel.Data.Intertwiner.coinvariantMap : {E : Type u} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {E' : Type v} →
        [inst_2 : NormedAddCommGroup E'] →
          [inst_3 : NormedSpace ℝ E'] →
            {D : MappingTorus.LatticeModel.Data E} →
              {D' : MappingTorus.LatticeModel.Data E'} → D.Intertwiner D' → D.Coinvariants ≃+ D'.Coinvariants
MappingTorus.LatticeModel.Data.Intertwiner.coinvariantMap_mk : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {E' : Type v} [inst_2 : NormedAddCommGroup E'] [inst_3 : NormedSpace ℝ E']
  {D : MappingTorus.LatticeModel.Data E} {D' : MappingTorus.LatticeModel.Data E'} (L : D.Intertwiner D')
  (d : ↥D.lattice), L.coinvariantMap (D.image.mkQ d) = D'.image.mkQ (L.latticeMap d)
MappingTorus.LatticeModel.Data.Intertwiner.defect_natural : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {E' : Type v} [inst_2 : NormedAddCommGroup E'] [inst_3 : NormedSpace ℝ E']
  {D : MappingTorus.LatticeModel.Data E} {D' : MappingTorus.LatticeModel.Data E'} [inst_4 : DiscreteTopology ↥D.lattice]
  [inst_5 : DiscreteTopology ↥D'.lattice] (L : D.Intertwiner D') (f : ↥D.Section),
  D'.defect (L.sectionMap f) = L.coinvariantMap (D.defect f)
MappingTorus.LatticeModel.Data.Intertwiner.fibreMap : {E : Type u} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {E' : Type v} →
        [inst_2 : NormedAddCommGroup E'] →
          [inst_3 : NormedSpace ℝ E'] →
            {D : MappingTorus.LatticeModel.Data E} →
              {D' : MappingTorus.LatticeModel.Data E'} → D.Intertwiner D' → D.Fibre ≃ₜ+ D'.Fibre
MappingTorus.LatticeModel.Data.Intertwiner.fibreMap_mk : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {E' : Type v} [inst_2 : NormedAddCommGroup E'] [inst_3 : NormedSpace ℝ E']
  {D : MappingTorus.LatticeModel.Data E} {D' : MappingTorus.LatticeModel.Data E'} (L : D.Intertwiner D') (x : E),
  L.fibreMap (D.lattice.mkQ x) = D'.lattice.mkQ (L.realMap x)
MappingTorus.LatticeModel.Data.Intertwiner.map_lattice : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {E' : Type v} [inst_2 : NormedAddCommGroup E'] [inst_3 : NormedSpace ℝ E']
  {D : MappingTorus.LatticeModel.Data E} {D' : MappingTorus.LatticeModel.Data E'} (L : D.Intertwiner D'),
  Submodule.map (↑(LinearEquiv.restrictScalars ℤ ↑L.realMap)) D.lattice = D'.lattice
MappingTorus.LatticeModel.Data.Intertwiner.sectionMap : {E : Type u} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {E' : Type v} →
        [inst_2 : NormedAddCommGroup E'] →
          [inst_3 : NormedSpace ℝ E'] →
            {D : MappingTorus.LatticeModel.Data E} →
              {D' : MappingTorus.LatticeModel.Data E'} → D.Intertwiner D' → ↥D.Section → ↥D'.Section
MappingTorus.LatticeModel.Data.Intertwiner.sectionMap_apply : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {E' : Type v} [inst_2 : NormedAddCommGroup E'] [inst_3 : NormedSpace ℝ E']
  {D : MappingTorus.LatticeModel.Data E} {D' : MappingTorus.LatticeModel.Data E'} (L : D.Intertwiner D')
  (f : ↥D.Section) (s : ℝ), ↑(L.sectionMap f) s = L.fibreMap (↑f s)
MappingTorus.LatticeModel.Data.Isotopic : {E : Type u} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → (D : MappingTorus.LatticeModel.Data E) → ↥D.Section → ↥D.Section → Prop
MappingTorus.LatticeModel.Data.Section : {E : Type u} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → (D : MappingTorus.LatticeModel.Data E) → AddSubgroup C(ℝ, D.Fibre)
MappingTorus.LatticeModel.Data.SmoothIsotopic : {E : Type u} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      (D : MappingTorus.LatticeModel.Data E) → [DiscreteTopology ↥D.lattice] → ↥D.Section → ↥D.Section → Prop
MappingTorus.LatticeModel.Data.Total : {E : Type u} →
  [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → MappingTorus.LatticeModel.Data E → E → Type u
MappingTorus.LatticeModel.Data.affine : {E : Type u} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → (D : MappingTorus.LatticeModel.Data E) → E → D.Fibre ≃ₜ D.Fibre
MappingTorus.LatticeModel.Data.affineLift : {E : Type u} →
  [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → MappingTorus.LatticeModel.Data E → E → E ≃ₜ E
MappingTorus.LatticeModel.Data.affineLift_zpow_contDiff : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (c : E) (n : ℤ), ContDiff ℝ ↑⊤ ⇑(D.affineLift c ^ n)
MappingTorus.LatticeModel.Data.affine_apply : ∀ {E : Type u} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (D : MappingTorus.LatticeModel.Data E) (c : E) (x : D.Fibre), (D.affine c) x = D.fibreMonodromy x + D.lattice.mkQ c
MappingTorus.LatticeModel.Data.affine_symm_apply : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (c : E) (x : D.Fibre),
  (D.affine c).symm x = D.fibreMonodromy.symm (x - D.lattice.mkQ c)
MappingTorus.LatticeModel.Data.base : {E : Type u} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → (D : MappingTorus.LatticeModel.Data E) → (c : E) → C(D.Total c, MappingTorus.Circle)
MappingTorus.LatticeModel.Data.base_bundle : ∀ {E : Type u} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (D : MappingTorus.LatticeModel.Data E) (c : E) (a : MappingTorus.Circle),
  ∃ U, IsOpen U ∧ a ∈ U ∧ ∃ h, ∀ (z : { z // (D.base c) z ∈ U }), ↑(h z).1 = (D.base c) ↑z
MappingTorus.LatticeModel.Data.base_mk : ∀ {E : Type u} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (D : MappingTorus.LatticeModel.Data E) (c : E) (x : D.Fibre) (s : ℝ), (D.base c) (D.point c x s) = ↑s
MappingTorus.LatticeModel.Data.character : {E : Type u} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      (D : MappingTorus.LatticeModel.Data E) →
        (g : ↥D.lattice →+ ℤ) → (∀ (l : ↥D.lattice), g (D.integral l) = g l) → D.Coinvariants →+ ℤ
MappingTorus.LatticeModel.Data.character_mk : ∀ {E : Type u} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (D : MappingTorus.LatticeModel.Data E) (g : ↥D.lattice →+ ℤ) (hg : ∀ (l : ↥D.lattice), g (D.integral l) = g l)
  (d : ↥D.lattice), (D.character g hg) (D.image.mkQ d) = g d
MappingTorus.LatticeModel.Data.collar_converse : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) [inst_2 : DiscreteTopology ↥D.lattice]
  (f : ↥D.Section), D.Isotopic f 0 → D.defect f = 0
MappingTorus.LatticeModel.Data.compact_fundamental_domain : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) [FiniteDimensional ℝ E]
  [inst_3 : DiscreteTopology ↥D.lattice] [IsZLattice ℝ D.lattice], ∃ K, IsCompact K ∧ ⇑D.lattice.mkQ '' K = Set.univ
MappingTorus.LatticeModel.Data.constant_conjugacy : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (c a : E),
  (∀ (x : D.Fibre), (D.affine c) (x - D.lattice.mkQ a) + D.lattice.mkQ a = D.fibreMonodromy x) ↔
    c + a - D.monodromy a ∈ D.lattice
MappingTorus.LatticeModel.Data.constant_conjugacy_exists : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (c : E),
  (∃ a, c + a - D.monodromy a ∈ D.lattice) ↔ ∃ v l, c = v - D.monodromy v + ↑l
MappingTorus.LatticeModel.Data.contMDiff_total_of_comp : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (c : E) [inst_2 : DiscreteTopology ↥D.lattice]
  {F' : Type u_1} [inst_3 : NormedAddCommGroup F'] [inst_4 : NormedSpace ℝ F'] {H' : Type u_2}
  [inst_5 : TopologicalSpace H'] {N : Type u_3} [inst_6 : TopologicalSpace N] [inst_7 : ChartedSpace H' N]
  (J : ModelWithCorners ℝ F' H') (g : D.Total c → N),
  (ContMDiff (modelWithCornersSelf ℝ (E × ℝ)) J ↑⊤ fun p => g (D.point c (D.lattice.mkQ p.1) p.2)) →
    ContMDiff (modelWithCornersSelf ℝ (E × ℝ)) J (↑⊤) g
MappingTorus.LatticeModel.Data.continuous_point : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (c : E), Continuous fun p => D.point c p.1 p.2
MappingTorus.LatticeModel.Data.cutoff : {E : Type u} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      (D : MappingTorus.LatticeModel.Data E) →
        (c : E) →
          (v : C(ℝ, E)) →
            (∀ (s : ℝ), v (s + 1) = D.monodromy (v s)) →
              {J : Type v} → [inst_2 : TopologicalSpace J] → C(J, ℝ) → ℝ → D.Total c × J ≃ₜ D.Total c × J
MappingTorus.LatticeModel.Data.cutoff_boundary : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (c : E) (f : ↥D.Section) (v : C(ℝ, E))
  (hv : ∀ (s : ℝ), v (s + 1) = D.monodromy (v s)),
  (∀ (s : ℝ), D.lattice.mkQ (v s) = ↑f s) →
    ∀ (χ : C(ℝ, ℝ)) (r : ℝ) (z : D.Total c),
      (χ r = 1 → (D.cutoff c v hv χ 1) (z, r) = ((D.translation c f) z, r)) ∧
        (χ r = 0 → ∀ (t : ℝ), (D.cutoff c v hv χ t) (z, r) = (z, r))
MappingTorus.LatticeModel.Data.cutoff_joint : ∀ {E : Type u} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (D : MappingTorus.LatticeModel.Data E) (c : E) (v : C(ℝ, E)) (hv : ∀ (s : ℝ), v (s + 1) = D.monodromy (v s))
  {J : Type v} [inst_2 : TopologicalSpace J] (χ : C(J, ℝ)),
  (Continuous fun z => (D.cutoff c v hv χ z.1) z.2) ∧
    (Continuous fun z => (D.cutoff c v hv χ z.1).symm z.2) ∧
      D.cutoff c v hv χ 0 = Homeomorph.refl (D.Total c × J) ∧
        ∀ (t : ℝ), (D.cutoff c v hv χ t).symm = D.cutoff c v hv χ (-t)
MappingTorus.LatticeModel.Data.cutoff_mk : ∀ {E : Type u} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (D : MappingTorus.LatticeModel.Data E) (c : E) (v : C(ℝ, E)) (hv : ∀ (s : ℝ), v (s + 1) = D.monodromy (v s))
  {J : Type v} [inst_2 : TopologicalSpace J] (χ : C(J, ℝ)) (t : ℝ) (x : D.Fibre) (s : ℝ) (r : J),
  (D.cutoff c v hv χ t) (D.point c x s, r) = (D.point c (x + D.lattice.mkQ ((t * χ r) • v s)) s, r)
MappingTorus.LatticeModel.Data.cutoff_smooth : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) [inst_2 : DiscreteTopology ↥D.lattice] (c : E)
  (v : C(ℝ, E)) (hv : ∀ (s : ℝ), v (s + 1) = D.monodromy (v s)),
  ContDiff ℝ ↑⊤ ⇑v →
    ∀ (χ : C(ℝ, ℝ)),
      ContDiff ℝ ↑⊤ ⇑χ →
        (ContMDiff ((modelWithCornersSelf ℝ ℝ).prod ((modelWithCornersSelf ℝ (E × ℝ)).prod (modelWithCornersSelf ℝ ℝ)))
            ((modelWithCornersSelf ℝ (E × ℝ)).prod (modelWithCornersSelf ℝ ℝ)) ↑⊤ fun z =>
            (D.cutoff c v hv χ z.1) z.2) ∧
          ContMDiff ((modelWithCornersSelf ℝ ℝ).prod ((modelWithCornersSelf ℝ (E × ℝ)).prod (modelWithCornersSelf ℝ ℝ)))
            ((modelWithCornersSelf ℝ (E × ℝ)).prod (modelWithCornersSelf ℝ ℝ)) ↑⊤ fun z =>
            (D.cutoff c v hv χ z.1).symm z.2
MappingTorus.LatticeModel.Data.deckGroup : {E : Type u} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → MappingTorus.LatticeModel.Data E → E → Subgroup (Equiv.Perm (E × ℝ))
MappingTorus.LatticeModel.Data.defect : {E : Type u} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      (D : MappingTorus.LatticeModel.Data E) → [DiscreteTopology ↥D.lattice] → ↥D.Section → D.Coinvariants
MappingTorus.LatticeModel.Data.defectHom : {E : Type u} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      (D : MappingTorus.LatticeModel.Data E) → [DiscreteTopology ↥D.lattice] → ↥D.Section →+ D.Coinvariants
MappingTorus.LatticeModel.Data.defectHom_apply : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) [inst_2 : DiscreteTopology ↥D.lattice]
  (f : ↥D.Section), D.defectHom f = D.defect f
MappingTorus.LatticeModel.Data.defect_constant : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) [DiscreteTopology ↥D.lattice] (f : ↥D.Section)
  (b : C(ℝ, E)), (∀ (s : ℝ), D.lattice.mkQ (b s) = ↑f s) → ∃ d, ∀ (s : ℝ), b (s + 1) - D.monodromy (b s) = ↑d
MappingTorus.LatticeModel.Data.defect_isotopy : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) [inst_2 : DiscreteTopology ↥D.lattice]
  (f g : ↥D.Section), D.Isotopic f g → D.defect f = D.defect g
MappingTorus.LatticeModel.Data.defect_lift : ∀ {E : Type u} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (D : MappingTorus.LatticeModel.Data E) [inst_2 : DiscreteTopology ↥D.lattice] (f : ↥D.Section) (b : C(ℝ, E)),
  (∀ (s : ℝ), D.lattice.mkQ (b s) = ↑f s) →
    ∀ (d : ↥D.lattice), (∀ (s : ℝ), b (s + 1) - D.monodromy (b s) = ↑d) → D.defect f = D.image.mkQ d
MappingTorus.LatticeModel.Data.defect_surjective_smooth : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) [inst_2 : DiscreteTopology ↥D.lattice]
  (d : ↥D.lattice),
  ∃ f, ContMDiff (modelWithCornersSelf ℝ ℝ) (modelWithCornersSelf ℝ E) ↑⊤ ⇑↑f ∧ D.defect f = D.image.mkQ d
MappingTorus.LatticeModel.Data.defect_zero_iff : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) [inst_2 : DiscreteTopology ↥D.lattice]
  (f : ↥D.Section),
  D.defect f = 0 ↔ ∃ b, (∀ (s : ℝ), D.lattice.mkQ (b s) = ↑f s) ∧ ∀ (s : ℝ), b (s + 1) = D.monodromy (b s)
MappingTorus.LatticeModel.Data.defect_zero_smooth_iff : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) [inst_2 : DiscreteTopology ↥D.lattice]
  (f : ↥D.Section),
  ContMDiff (modelWithCornersSelf ℝ ℝ) (modelWithCornersSelf ℝ E) ↑⊤ ⇑↑f →
    (D.defect f = 0 ↔
      ∃ b, ContDiff ℝ (↑⊤) b ∧ (∀ (s : ℝ), D.lattice.mkQ (b s) = ↑f s) ∧ ∀ (s : ℝ), b (s + 1) = D.monodromy (b s))
MappingTorus.LatticeModel.Data.descend : {E : Type u} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {E' : Type v} →
        [inst_2 : NormedAddCommGroup E'] →
          [inst_3 : NormedSpace ℝ E'] →
            (D : MappingTorus.LatticeModel.Data E) →
              (D' : MappingTorus.LatticeModel.Data E') →
                (c : E) →
                  (c' : E') →
                    (Φ : ℝ → D.Fibre ≃ₜ D'.Fibre) →
                      (Continuous fun p => (Φ p.2) p.1) →
                        (Continuous fun p => (Φ p.2).symm p.1) →
                          (∀ (s : ℝ) (x : D.Fibre), (Φ (s + 1)) ((D.affine c) x) = (D'.affine c') ((Φ s) x)) →
                            D.Total c ≃ₜ D'.Total c'
MappingTorus.LatticeModel.Data.exists_adjust : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) [inst_2 : DiscreteTopology ↥D.lattice]
  {f g : ↥D.Section},
  D.defect f = D.defect g →
    ∀ {bf bg : C(ℝ, E)},
      (∀ (s : ℝ), D.lattice.mkQ (bf s) = ↑f s) →
        (∀ (s : ℝ), D.lattice.mkQ (bg s) = ↑g s) →
          ∀ {df dg : ↥D.lattice},
            (∀ (s : ℝ), bf (s + 1) - D.monodromy (bf s) = ↑df) →
              (∀ (s : ℝ), bg (s + 1) - D.monodromy (bg s) = ↑dg) →
                ∃ l, ∀ (s : ℝ), bg (s + 1) + ↑l - D.monodromy (bg s + ↑l) = ↑df
MappingTorus.LatticeModel.Data.exists_lift : ∀ {E : Type u} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (D : MappingTorus.LatticeModel.Data E) [DiscreteTopology ↥D.lattice] (f : ↥D.Section),
  ∃ b, ∀ (s : ℝ), D.lattice.mkQ (b s) = ↑f s
MappingTorus.LatticeModel.Data.exists_smooth_local_lift : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) [inst_2 : DiscreteTopology ↥D.lattice] {F : Type v}
  [inst_3 : NormedAddCommGroup F] [inst_4 : NormedSpace ℝ F] {H : Type w} [inst_5 : TopologicalSpace H] {M : Type u_1}
  [inst_6 : TopologicalSpace M] [inst_7 : ChartedSpace H M] (I : ModelWithCorners ℝ F H) {f : M → D.Fibre} {y : M},
  ContMDiffAt I (modelWithCornersSelf ℝ E) (↑⊤) f y →
    ∃ g, ContMDiffAt I (modelWithCornersSelf ℝ E) (↑⊤) g y ∧ ∀ᶠ (y' : M) in nhds y, D.lattice.mkQ (g y') = f y'
MappingTorus.LatticeModel.Data.familyCutoff : {E : Type u} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      (D : MappingTorus.LatticeModel.Data E) →
        (c : E) →
          {J : Type u_1} →
            [inst_2 : TopologicalSpace J] →
              (v : C(ℝ × J, E)) →
                (∀ (s : ℝ) (r : J), v (s + 1, r) = D.monodromy (v (s, r))) →
                  C(J, ℝ) → ℝ → D.Total c × J ≃ₜ D.Total c × J
MappingTorus.LatticeModel.Data.familyCutoff_joint : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (c : E) {J : Type u_1} [inst_2 : TopologicalSpace J]
  (v : C(ℝ × J, E)) (hv : ∀ (s : ℝ) (r : J), v (s + 1, r) = D.monodromy (v (s, r))) (χ : C(J, ℝ)),
  (Continuous fun z => (D.familyCutoff c v hv χ z.1) z.2) ∧
    (Continuous fun z => (D.familyCutoff c v hv χ z.1).symm z.2) ∧
      D.familyCutoff c v hv χ 0 = Homeomorph.refl (D.Total c × J)
MappingTorus.LatticeModel.Data.familyCutoff_mk : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (c : E) {J : Type u_1} [inst_2 : TopologicalSpace J]
  (v : C(ℝ × J, E)) (hv : ∀ (s : ℝ) (r : J), v (s + 1, r) = D.monodromy (v (s, r))) (χ : C(J, ℝ)) (t : ℝ) (x : D.Fibre)
  (s : ℝ) (r : J),
  (D.familyCutoff c v hv χ t) (D.point c x s, r) = (D.point c (x + D.lattice.mkQ ((t * χ r) • v (s, r))) s, r)
MappingTorus.LatticeModel.Data.familyScaled : {E : Type u} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      (D : MappingTorus.LatticeModel.Data E) →
        {J : Type u_1} →
          [inst_2 : TopologicalSpace J] →
            (v : C(ℝ × J, E)) → (∀ (s : ℝ) (r : J), v (s + 1, r) = D.monodromy (v (s, r))) → ℝ → J → ↥D.Section
MappingTorus.LatticeModel.Data.familySection : {E : Type u} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      (D : MappingTorus.LatticeModel.Data E) →
        {J : Type v} →
          [inst_2 : TopologicalSpace J] →
            (f : C(ℝ × J, D.Fibre)) → (∀ (s : ℝ) (r : J), f (s + 1, r) = D.fibreMonodromy (f (s, r))) → J → ↥D.Section
MappingTorus.LatticeModel.Data.familySection_apply : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) {J : Type v} [inst_2 : TopologicalSpace J]
  (f : C(ℝ × J, D.Fibre)) (hf : ∀ (s : ℝ) (r : J), f (s + 1, r) = D.fibreMonodromy (f (s, r))) (r : J) (s : ℝ),
  ↑(D.familySection f hf r) s = f (s, r)
MappingTorus.LatticeModel.Data.fibreMonodromy : {E : Type u} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → (D : MappingTorus.LatticeModel.Data E) → D.Fibre ≃ₜ+ D.Fibre
MappingTorus.LatticeModel.Data.fibreMonodromy_mk : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (x : E),
  D.fibreMonodromy (D.lattice.mkQ x) = D.lattice.mkQ (D.monodromy x)
MappingTorus.LatticeModel.Data.fibre_topology : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) [FiniteDimensional ℝ E]
  [inst_3 : DiscreteTopology ↥D.lattice] [IsZLattice ℝ D.lattice],
  T2Space D.Fibre ∧ SecondCountableTopology D.Fibre ∧ CompactSpace D.Fibre
MappingTorus.LatticeModel.Data.image : {E : Type u} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → (D : MappingTorus.LatticeModel.Data E) → Submodule ℤ ↥D.lattice
MappingTorus.LatticeModel.Data.interpolate_covariant : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (b b' : ℝ → E) (d : ↥D.lattice),
  (∀ (s : ℝ), b (s + 1) - D.monodromy (b s) = ↑d) →
    (∀ (s : ℝ), b' (s + 1) - D.monodromy (b' s) = ↑d) →
      ∀ (t s : ℝ),
        D.lattice.mkQ ((1 - t) • b (s + 1) + t • b' (s + 1)) =
          D.fibreMonodromy (D.lattice.mkQ ((1 - t) • b s + t • b' s))
MappingTorus.LatticeModel.Data.interval_joint_isotopy : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) [inst_2 : DiscreteTopology ↥D.lattice] (J : Set ℝ),
  J.OrdConnected →
    ∀ (r₀ : ↑J) (f g : C(ℝ × ↑J, D.Fibre)) (hf : ∀ (s : ℝ) (r : ↑J), f (s + 1, r) = D.fibreMonodromy (f (s, r)))
      (hg : ∀ (s : ℝ) (r : ↑J), g (s + 1, r) = D.fibreMonodromy (g (s, r))),
      D.defect (D.familySection f hf r₀) = D.defect (D.familySection g hg r₀) →
        ∃ H,
          (∀ (s : ℝ) (r : ↑J), H (0, s, r) = f (s, r)) ∧
            (∀ (s : ℝ) (r : ↑J), H (1, s, r) = g (s, r)) ∧
              ∀ (t : ↑unitInterval) (s : ℝ) (r : ↑J), H (t, s + 1, r) = D.fibreMonodromy (H (t, s, r))
MappingTorus.LatticeModel.Data.interval_joint_lift : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) [DiscreteTopology ↥D.lattice] (J : Set ℝ),
  J.OrdConnected →
    J.Nonempty →
      ∀ (f : C(ℝ × ↑J, D.Fibre)),
        (∀ (s : ℝ) (r : ↑J), f (s + 1, r) = D.fibreMonodromy (f (s, r))) →
          ∃ b,
            (∀ (s : ℝ) (r : ↑J), D.lattice.mkQ (b (s, r)) = f (s, r)) ∧
              ∃ d, ∀ (s : ℝ) (r : ↑J), b (s + 1, r) - D.monodromy (b (s, r)) = ↑d
MappingTorus.LatticeModel.Data.interval_joint_smooth_isotopy : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) [inst_2 : DiscreteTopology ↥D.lattice] (J : Set ℝ),
  J.OrdConnected →
    ∀ (r₀ : ↑J) (f g : C(ℝ × ↑J, D.Fibre)) (hf : ∀ (s : ℝ) (r : ↑J), f (s + 1, r) = D.fibreMonodromy (f (s, r)))
      (hg : ∀ (s : ℝ) (r : ↑J), g (s + 1, r) = D.fibreMonodromy (g (s, r))) (F G : ℝ × ℝ → D.Fibre),
      (∀ (s : ℝ) (r : ↑J), F (s, ↑r) = f (s, r)) →
        (∀ (s : ℝ) (r : ↑J), G (s, ↑r) = g (s, r)) →
          ContMDiffOn (modelWithCornersSelf ℝ (ℝ × ℝ)) (modelWithCornersSelf ℝ E) (↑⊤) F (Set.univ ×ˢ J) →
            ContMDiffOn (modelWithCornersSelf ℝ (ℝ × ℝ)) (modelWithCornersSelf ℝ E) (↑⊤) G (Set.univ ×ˢ J) →
              D.defect (D.familySection f hf r₀) = D.defect (D.familySection g hg r₀) →
                ∃ H,
                  ContMDiffOn (modelWithCornersSelf ℝ (ℝ × ℝ × ℝ)) (modelWithCornersSelf ℝ E) (↑⊤) H
                      (Set.Icc 0 1 ×ˢ Set.univ ×ˢ J) ∧
                    (∀ (s r : ℝ), r ∈ J → H (0, s, r) = F (s, r)) ∧
                      (∀ (s r : ℝ), r ∈ J → H (1, s, r) = G (s, r)) ∧
                        ∀ t ∈ Set.Icc 0 1, ∀ (s r : ℝ), r ∈ J → H (t, s + 1, r) = D.fibreMonodromy (H (t, s, r))
MappingTorus.LatticeModel.Data.interval_joint_zero : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) [inst_2 : DiscreteTopology ↥D.lattice] (J : Set ℝ),
  J.OrdConnected →
    ∀ (r₀ : ↑J) (f : C(ℝ × ↑J, D.Fibre)) (hf : ∀ (s : ℝ) (r : ↑J), f (s + 1, r) = D.fibreMonodromy (f (s, r))),
      D.defect (D.familySection f hf r₀) = 0 →
        ∃ b,
          (∀ (s : ℝ) (r : ↑J), D.lattice.mkQ (b (s, r)) = f (s, r)) ∧
            ∀ (s : ℝ) (r : ↑J), b (s + 1, r) = D.monodromy (b (s, r))
MappingTorus.LatticeModel.Data.interval_smooth_lift : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) [inst_2 : DiscreteTopology ↥D.lattice] (J : Set ℝ),
  J.OrdConnected →
    J.Nonempty →
      ∀ (f : ℝ × ℝ → D.Fibre),
        ContMDiffOn (modelWithCornersSelf ℝ (ℝ × ℝ)) (modelWithCornersSelf ℝ E) (↑⊤) f (Set.univ ×ˢ J) →
          (∀ (s r : ℝ), r ∈ J → f (s + 1, r) = D.fibreMonodromy (f (s, r))) →
            ∃ b,
              ContDiffOn ℝ (↑⊤) b (Set.univ ×ˢ J) ∧
                (∀ (s r : ℝ), r ∈ J → D.lattice.mkQ (b (s, r)) = f (s, r)) ∧
                  ∃ d, ∀ (s r : ℝ), r ∈ J → b (s + 1, r) - D.monodromy (b (s, r)) = ↑d
MappingTorus.LatticeModel.Data.isOpenMap_point : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (c : E), IsOpenMap fun p => D.point c p.1 p.2
MappingTorus.LatticeModel.Data.isotopic_iff : ∀ {E : Type u} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (D : MappingTorus.LatticeModel.Data E) [inst_2 : DiscreteTopology ↥D.lattice] (f g : ↥D.Section),
  D.Isotopic f g ↔ D.defect f = D.defect g
MappingTorus.LatticeModel.Data.isotopyClassEquiv : {E : Type u} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      (D : MappingTorus.LatticeModel.Data E) →
        [inst_2 : DiscreteTopology ↥D.lattice] → ↥D.Section ⧸ D.defectHom.ker ≃+ D.Coinvariants
MappingTorus.LatticeModel.Data.isotopyClassEquiv_mk : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) [inst_2 : DiscreteTopology ↥D.lattice]
  (f : ↥D.Section), D.isotopyClassEquiv ↑f = D.defect f
MappingTorus.LatticeModel.Data.joint_end_correction : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) [inst_2 : DiscreteTopology ↥D.lattice] (c : E)
  {O : Type v} [inst_3 : TopologicalSpace O] (a b d : ℝ) (hb : 0 < b) (hbd : b < d) (hda : d < a)
  (e : D.Total c × ↑(Set.Ioo 0 a) → O),
  Topology.IsOpenEmbedding e →
    IsClosed (e '' {z | ↑z.2 ≤ d}) →
      ∀ (f : C(ℝ × ↑(Set.Ioo 0 a), D.Fibre))
        (hf : ∀ (s : ℝ) (r : ↑(Set.Ioo 0 a)), f (s + 1, r) = D.fibreMonodromy (f (s, r))),
        D.defect (D.familySection f hf ⟨b, ⋯⟩) = 0 →
          ∃ K,
            (∀ (x : D.Fibre) (s : ℝ) (r : ↑(Set.Ioo 0 a)),
                ↑r ≤ b → (K.maps 1) (e (D.point c x s, r)) = e (D.point c (x + f (s, r)) s, r)) ∧
              (∀ (t : ↑unitInterval), ∀ y ∉ e '' {z | ↑z.2 ≤ d}, (K.maps t) y = y) ∧
                ∀ (t : ↑unitInterval) (x : D.Fibre) (s : ℝ) (r : ↑(Set.Ioo 0 a)),
                  ∃ x', (K.maps t) (e (D.point c x s, r)) = e (D.point c x' s, r)
MappingTorus.LatticeModel.Data.lattice_covering : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) [DiscreteTopology ↥D.lattice],
  IsCoveringMap ⇑D.lattice.mkQ ∧ IsOpenMap ⇑D.lattice.mkQ
MappingTorus.LatticeModel.Data.lattice_disjoint_balls : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) [DiscreteTopology ↥D.lattice],
  ∃ ε, 0 < ε ∧ ∀ (l m : ↥D.lattice), l ≠ m → Disjoint (Metric.ball (↑l) ε) (Metric.ball (↑m) ε)
MappingTorus.LatticeModel.Data.lattice_smooth : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) [inst_2 : DiscreteTopology ↥D.lattice],
  IsManifold (modelWithCornersSelf ℝ E) (↑⊤) D.Fibre ∧
    ContMDiff (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E) ↑⊤ ⇑D.lattice.mkQ ∧
      IsLocalDiffeomorph (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E) ↑⊤ ⇑D.lattice.mkQ
MappingTorus.LatticeModel.Data.lift_change : ∀ {E : Type u} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (D : MappingTorus.LatticeModel.Data E) (b : ℝ → E) (l : ↥D.lattice) (s : ℝ),
  b (s + 1) + ↑l - D.monodromy (b s + ↑l) = b (s + 1) - D.monodromy (b s) + ↑(l - D.integral l)
MappingTorus.LatticeModel.Data.lift_smooth : ∀ {E : Type u} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (D : MappingTorus.LatticeModel.Data E) [inst_2 : DiscreteTopology ↥D.lattice] {F : Type v}
  [inst_3 : NormedAddCommGroup F] [inst_4 : NormedSpace ℝ F] {H : Type w} [inst_5 : TopologicalSpace H] {U : Type u_1}
  [inst_6 : TopologicalSpace U] [inst_7 : ChartedSpace H U] (I : ModelWithCorners ℝ F H) (f : U → D.Fibre)
  (b : C(U, E)),
  ContMDiff I (modelWithCornersSelf ℝ E) (↑⊤) f →
    (∀ (y : U), D.lattice.mkQ (b y) = f y) → ContMDiff I (modelWithCornersSelf ℝ E) ↑⊤ ⇑b
MappingTorus.LatticeModel.Data.lift_unique : ∀ {E : Type u} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (D : MappingTorus.LatticeModel.Data E) [DiscreteTopology ↥D.lattice] {U : Type v} [inst_3 : TopologicalSpace U]
  [SimplyConnectedSpace U] [LocallyPathConnectedSpace U] (f : C(U, D.Fibre)) (a : U) (x : E),
  D.lattice.mkQ x = f a → ∃! b, b a = x ∧ ∀ (y : U), D.lattice.mkQ (b y) = f y
MappingTorus.LatticeModel.Data.lifts_differ : ∀ {E : Type u} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (D : MappingTorus.LatticeModel.Data E) [DiscreteTopology ↥D.lattice] {U : Type v} [inst_3 : TopologicalSpace U]
  [ConnectedSpace U] (b b' : C(U, E)),
  (∀ (y : U), D.lattice.mkQ (b y) = D.lattice.mkQ (b' y)) → ∃ l, ∀ (y : U), b' y = b y + ↑l
MappingTorus.LatticeModel.Data.mk_positive : ∀ {E : Type u} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (D : MappingTorus.LatticeModel.Data E) (c : E) (x : D.Fibre) (s : ℝ),
  D.point c ((D.affine c) x) (s + 1) = D.point c x s
MappingTorus.LatticeModel.Data.monodromy_mem : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) {v : E}, v ∈ D.lattice → D.monodromy v ∈ D.lattice
MappingTorus.LatticeModel.Data.monodromy_nilpotent : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (M : E ≃L[ℝ] E),
  (↑M - ContinuousLinearMap.id ℝ E) * (↑M - ContinuousLinearMap.id ℝ E) = 0 → ∀ (v : E), M (M v - v) = M v - v
MappingTorus.LatticeModel.Data.monodromy_zpow_linear : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (n : ℤ),
  ∃ L, ∀ (x : E), (D.monodromy.toHomeomorph ^ n) x = L x
MappingTorus.LatticeModel.Data.parallelepiped_surjective : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) {ι : Type v} [inst_2 : Fintype ι]
  (b : Module.Basis ι ℝ E),
  Submodule.span ℤ (Set.range ⇑b) = D.lattice →
    IsCompact (parallelepiped ⇑b) ∧ ⇑D.lattice.mkQ '' parallelepiped ⇑b = Set.univ
MappingTorus.LatticeModel.Data.point : {E : Type u} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → (D : MappingTorus.LatticeModel.Data E) → (c : E) → D.Fibre → ℝ → D.Total c
MappingTorus.LatticeModel.Data.point_eq_point_iff : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (c : E) (x y : D.Fibre) (s t : ℝ),
  D.point c x s = D.point c y t ↔ ∃ n, t = s + ↑n ∧ y = (D.affine c ^ n) x
MappingTorus.LatticeModel.Data.point_surjective : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (c : E) (z : D.Total c), ∃ x s, D.point c x s = z
MappingTorus.LatticeModel.Data.polynomial : {E : Type u} →
  [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → (E ≃L[ℝ] E) → E → ℝ → E
MappingTorus.LatticeModel.Data.polynomial_integer : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (M : E ≃L[ℝ] E),
  (↑M - ContinuousLinearMap.id ℝ E) * (↑M - ContinuousLinearMap.id ℝ E) = 0 →
    ∀ (v : E) (j : ℤ) (s : ℝ),
      (∀ (x : E), (M ^ j) x = x + ↑j • (M x - x)) ∧
        MappingTorus.LatticeModel.Data.polynomial M v (s + ↑j) -
              (M ^ j) (MappingTorus.LatticeModel.Data.polynomial M v s) =
            j • v + (j * (j - 1) / 2) • (M v - v) ∧
          ↑(j * (j - 1) / 2) = ↑j * (↑j - 1) / 2
MappingTorus.LatticeModel.Data.polynomial_natural : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {E' : Type v} [inst_2 : NormedAddCommGroup E'] [inst_3 : NormedSpace ℝ E']
  (D : MappingTorus.LatticeModel.Data E) (D' : MappingTorus.LatticeModel.Data E') (L : D.Intertwiner D') (v : E)
  (s : ℝ),
  L.realMap (MappingTorus.LatticeModel.Data.polynomial D.monodromy v s) =
    MappingTorus.LatticeModel.Data.polynomial D'.monodromy (L.realMap v) s
MappingTorus.LatticeModel.Data.polynomial_recurrence : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (M : E ≃L[ℝ] E),
  (↑M - ContinuousLinearMap.id ℝ E) * (↑M - ContinuousLinearMap.id ℝ E) = 0 →
    ∀ (v : E),
      MappingTorus.LatticeModel.Data.polynomial M v 0 = 0 ∧
        MappingTorus.LatticeModel.Data.polynomial M v 1 = v ∧
          ∀ (s : ℝ),
            MappingTorus.LatticeModel.Data.polynomial M v (s + 1) =
              M (MappingTorus.LatticeModel.Data.polynomial M v s) + v
MappingTorus.LatticeModel.Data.polynomial_section : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) [inst_2 : DiscreteTopology ↥D.lattice],
  (↑D.monodromy - ContinuousLinearMap.id ℝ E) * (↑D.monodromy - ContinuousLinearMap.id ℝ E) = 0 →
    ∀ (d : ↥D.lattice),
      ∃ f,
        (∀ (s : ℝ), ↑f s = D.lattice.mkQ (MappingTorus.LatticeModel.Data.polynomial D.monodromy (↑d) s)) ∧
          ContMDiff (modelWithCornersSelf ℝ ℝ) (modelWithCornersSelf ℝ E) ↑⊤ ⇑↑f ∧
            ∀ (l : ℤ), D.defect (l • f) = l • D.image.mkQ d
MappingTorus.LatticeModel.Data.polynomial_smooth : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (M : E ≃L[ℝ] E) (v : E), ContDiff ℝ (↑⊤) (MappingTorus.LatticeModel.Data.polynomial M v)
MappingTorus.LatticeModel.Data.polynomial_untwist : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) [inst_2 : DiscreteTopology ↥D.lattice] (c : E),
  (↑D.monodromy - ContinuousLinearMap.id ℝ E) * (↑D.monodromy - ContinuousLinearMap.id ℝ E) = 0 →
    ∃ k,
      (∀ (s : ℝ), k s = MappingTorus.LatticeModel.Data.polynomial D.monodromy c s) ∧
        ∃ (hk : ∀ (s : ℝ), k (s + 1) = D.monodromy (k s) + c),
          ContMDiff (modelWithCornersSelf ℝ (E × ℝ)) (modelWithCornersSelf ℝ (E × ℝ)) ↑⊤ ⇑(D.untwist c k hk) ∧
            ContMDiff (modelWithCornersSelf ℝ (E × ℝ)) (modelWithCornersSelf ℝ (E × ℝ)) ↑⊤ ⇑(D.untwist c k hk).symm ∧
              ∀ (z : D.Total c), (D.base 0) ((D.untwist c k hk) z) = (D.base c) z
MappingTorus.LatticeModel.Data.positiveSetoid : {E : Type u} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → (D : MappingTorus.LatticeModel.Data E) → E → Setoid (D.Fibre × ℝ)
MappingTorus.LatticeModel.Data.positive_deck_free : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (c : E) (j : ℤ) (p : D.Fibre × ℝ),
  ((D.affine c ^ j) p.1, p.2 + ↑j) = p → j = 0
MappingTorus.LatticeModel.Data.positive_deck_proper : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (c : E) (K : Set (D.Fibre × ℝ)),
  IsCompact K → {j | ((fun p => ((D.affine c ^ j) p.1, p.2 + ↑j)) '' K ∩ K).Nonempty}.Finite
MappingTorus.LatticeModel.Data.projection : {E : Type u} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → (D : MappingTorus.LatticeModel.Data E) → (c : E) → E × ℝ → D.Total c
MappingTorus.LatticeModel.Data.projection_isQuotientCoveringMap : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (c : E) [DiscreteTopology ↥D.lattice],
  IsQuotientCoveringMap (D.projection c) ↥(D.deckGroup c)
MappingTorus.LatticeModel.Data.relative_defect_laws : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) [inst_2 : DiscreteTopology ↥D.lattice]
  (f g : ↥D.Section), D.defect (-f) = -D.defect f ∧ D.defect (f + g) = D.defect f + D.defect g
MappingTorus.LatticeModel.Data.scaledSection : {E : Type u} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      (D : MappingTorus.LatticeModel.Data E) →
        (v : C(ℝ, E)) → (∀ (s : ℝ), v (s + 1) = D.monodromy (v s)) → ℝ → ↥D.Section
MappingTorus.LatticeModel.Data.sectionGroup : {E : Type u} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → (D : MappingTorus.LatticeModel.Data E) → AddSubgroup C(ℝ, D.Fibre)
MappingTorus.LatticeModel.Data.sectionGroup_carrier : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E),
  ↑D.sectionGroup = {f | ∀ (s : ℝ), f (s + 1) = D.fibreMonodromy (f s)}
MappingTorus.LatticeModel.Data.section_zpow : ∀ {E : Type u} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (D : MappingTorus.LatticeModel.Data E) (f : C(ℝ, D.Fibre)),
  (∀ (s : ℝ), f (s + 1) = D.fibreMonodromy (f s)) →
    ∀ (s : ℝ) (n : ℤ), f (s + ↑n) = (D.fibreMonodromy.toHomeomorph ^ n) (f s)
MappingTorus.LatticeModel.Data.smoothIsotopic_iff : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) [inst_2 : DiscreteTopology ↥D.lattice]
  (f g : ↥D.Section),
  ContMDiff (modelWithCornersSelf ℝ ℝ) (modelWithCornersSelf ℝ E) ↑⊤ ⇑↑f →
    ContMDiff (modelWithCornersSelf ℝ ℝ) (modelWithCornersSelf ℝ E) ↑⊤ ⇑↑g →
      (D.SmoothIsotopic f g ↔ D.defect f = D.defect g)
MappingTorus.LatticeModel.Data.smooth_joint_end_correction : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) [inst_2 : DiscreteTopology ↥D.lattice] (c : E)
  {F : Type v} [inst_3 : NormedAddCommGroup F] [inst_4 : NormedSpace ℝ F] {H : Type w} [inst_5 : TopologicalSpace H]
  {O : Type u_1} [inst_6 : TopologicalSpace O] [inst_7 : ChartedSpace H O] (I : ModelWithCorners ℝ F H) (a b d : ℝ),
  b < d →
    d < a →
      ∀ (e : OpenPartialHomeomorph (D.Total c × ℝ) O),
        e.source = Set.univ ×ˢ Set.Ioo 0 a →
          ContMDiffOn ((modelWithCornersSelf ℝ (E × ℝ)).prod (modelWithCornersSelf ℝ ℝ)) I (↑⊤) (↑e) e.source →
            ContMDiffOn I ((modelWithCornersSelf ℝ (E × ℝ)).prod (modelWithCornersSelf ℝ ℝ)) (↑⊤) (↑e.symm) e.target →
              IsClosed (↑e '' {z | 0 < z.2 ∧ z.2 ≤ d}) →
                ∀ (v : ℝ × ℝ → E),
                  ContDiffOn ℝ (↑⊤) v (Set.univ ×ˢ Set.Ioo 0 a) →
                    (∀ (s r : ℝ), r ∈ Set.Ioo 0 a → v (s + 1, r) = D.monodromy (v (s, r))) →
                      ∃ K,
                        K 0 = Homeomorph.refl O ∧
                          (ContMDiff ((modelWithCornersSelf ℝ ℝ).prod I) I ↑⊤ fun z => (K z.1) z.2) ∧
                            (ContMDiff ((modelWithCornersSelf ℝ ℝ).prod I) I ↑⊤ fun z => (K z.1).symm z.2) ∧
                              (∀ (x : D.Fibre) (s r : ℝ),
                                  0 < r →
                                    r ≤ b →
                                      (K 1) (↑e (D.point c x s, r)) =
                                        ↑e (D.point c (x + D.lattice.mkQ (v (s, r))) s, r)) ∧
                                (∀ (t : ℝ), ∀ y ∉ ↑e '' {z | 0 < z.2 ∧ z.2 ≤ d}, (K t) y = y) ∧
                                  ∀ (t : ℝ) (x : D.Fibre) (s r : ℝ),
                                    r ∈ Set.Ioo 0 a → ∃ x', (K t) (↑e (D.point c x s, r)) = ↑e (D.point c x' s, r)
MappingTorus.LatticeModel.Data.smooth_recurrence : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (M : E ≃L[ℝ] E) (v : E),
  ∃ b, ContDiff ℝ (↑⊤) b ∧ b 0 = 0 ∧ ∀ (s : ℝ), b (s + 1) = M (b s) + v
MappingTorus.LatticeModel.Data.smooth_untwist : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) [inst_2 : DiscreteTopology ↥D.lattice] (c : E),
  ∃ k,
    ∃ (hk : ∀ (s : ℝ), k (s + 1) = D.monodromy (k s) + c),
      ContDiff ℝ ↑⊤ ⇑k ∧
        ContMDiff (modelWithCornersSelf ℝ (E × ℝ)) (modelWithCornersSelf ℝ (E × ℝ)) ↑⊤ ⇑(D.untwist c k hk) ∧
          ContMDiff (modelWithCornersSelf ℝ (E × ℝ)) (modelWithCornersSelf ℝ (E × ℝ)) ↑⊤ ⇑(D.untwist c k hk).symm
MappingTorus.LatticeModel.Data.torusHomeomorph : {E : Type u} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      (D : MappingTorus.LatticeModel.Data E) → (c : E) → D.Total c ≃ₜ MappingTorus.Torus (D.affine c).symm
MappingTorus.LatticeModel.Data.torusHomeomorph_base : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (c : E) (z : D.Total c),
  (MappingTorus.base (D.affine c).symm) ((D.torusHomeomorph c) z) = (D.base c) z
MappingTorus.LatticeModel.Data.totalChartedSpace : {E : Type u} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      (D : MappingTorus.LatticeModel.Data E) →
        (c : E) → [DiscreteTopology ↥D.lattice] → ChartedSpace (E × ℝ) (D.Total c)
MappingTorus.LatticeModel.Data.total_covering : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (c : E) [DiscreteTopology ↥D.lattice],
  IsCoveringMap fun p => D.point c (D.lattice.mkQ p.1) p.2
MappingTorus.LatticeModel.Data.total_dimension : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E], Module.finrank ℝ (E × ℝ) = Module.finrank ℝ E + 1
MappingTorus.LatticeModel.Data.total_projection_surjective : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (c : E),
  Function.Surjective fun p => D.point c (D.lattice.mkQ p.1) p.2
MappingTorus.LatticeModel.Data.total_smooth : ∀ {E : Type u} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (D : MappingTorus.LatticeModel.Data E) (c : E) [inst_2 : DiscreteTopology ↥D.lattice],
  IsManifold (modelWithCornersSelf ℝ (E × ℝ)) (↑⊤) (D.Total c) ∧
    IsLocalDiffeomorph (modelWithCornersSelf ℝ (E × ℝ)) (modelWithCornersSelf ℝ (E × ℝ)) ↑⊤ fun p =>
      D.point c (D.lattice.mkQ p.1) p.2
MappingTorus.LatticeModel.Data.total_topology : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (c : E) [FiniteDimensional ℝ E]
  [inst_3 : DiscreteTopology ↥D.lattice] [IsZLattice ℝ D.lattice],
  T2Space (D.Total c) ∧ SecondCountableTopology (D.Total c) ∧ CompactSpace (D.Total c)
MappingTorus.LatticeModel.Data.translateMap : {E : Type u} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      (D : MappingTorus.LatticeModel.Data E) →
        (c : E) → (f : C(ℝ, D.Fibre)) → (∀ (s : ℝ), f (s + 1) = D.fibreMonodromy (f s)) → C(D.Total c, D.Total c)
MappingTorus.LatticeModel.Data.translation : {E : Type u} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → (D : MappingTorus.LatticeModel.Data E) → (c : E) → ↥D.Section → D.Total c ≃ₜ D.Total c
MappingTorus.LatticeModel.Data.translation_descent_iff : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (c : E) (f : C(ℝ, D.Fibre)),
  (∃ h, ∀ (x : D.Fibre) (s : ℝ), h (D.point c x s) = D.point c (x + f s) s) ↔
    ∀ (s : ℝ), f (s + 1) = D.fibreMonodromy (f s)
MappingTorus.LatticeModel.Data.translation_joint : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (c : E) {P : Type v} [inst_2 : TopologicalSpace P]
  (f : P → ↥D.Section),
  (Continuous fun z => ↑(f z.1) z.2) →
    (Continuous fun z => (D.translation c (f z.1)) z.2) ∧ Continuous fun z => (D.translation c (f z.1)).symm z.2
MappingTorus.LatticeModel.Data.translation_laws : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (c : E) (f g : ↥D.Section),
  (D.translation c f).symm = D.translation c (-f) ∧
    D.translation c (f + g) = (D.translation c g).trans (D.translation c f)
MappingTorus.LatticeModel.Data.translation_mk : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (c : E) (f : ↥D.Section) (x : D.Fibre) (s : ℝ),
  (D.translation c f) (D.point c x s) = D.point c (x + ↑f s) s
MappingTorus.LatticeModel.Data.translation_smooth : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) [inst_2 : DiscreteTopology ↥D.lattice] (c : E)
  {F : Type v} [inst_3 : NormedAddCommGroup F] [inst_4 : NormedSpace ℝ F] {H : Type w} [inst_5 : TopologicalSpace H]
  {P : Type u_1} [inst_6 : TopologicalSpace P] [inst_7 : ChartedSpace H P] (I : ModelWithCorners ℝ F H)
  (f : P → ↥D.Section),
  (ContMDiff (I.prod (modelWithCornersSelf ℝ ℝ)) (modelWithCornersSelf ℝ E) ↑⊤ fun z => ↑(f z.1) z.2) →
    (ContMDiff (I.prod (modelWithCornersSelf ℝ (E × ℝ))) (modelWithCornersSelf ℝ (E × ℝ)) ↑⊤ fun z =>
        (D.translation c (f z.1)) z.2) ∧
      ContMDiff (I.prod (modelWithCornersSelf ℝ (E × ℝ))) (modelWithCornersSelf ℝ (E × ℝ)) ↑⊤ fun z =>
        (D.translation c (f z.1)).symm z.2
MappingTorus.LatticeModel.Data.translation_unique : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (c : E) (h : D.Total c ≃ₜ D.Total c),
  (∀ (s : ℝ), ∃ v, ∀ (x : D.Fibre), h (D.point c x s) = D.point c (x + v) s) → ∃! f, h = D.translation c f
MappingTorus.LatticeModel.Data.untwist : {E : Type u} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      (D : MappingTorus.LatticeModel.Data E) →
        (c : E) → (k : C(ℝ, E)) → (∀ (s : ℝ), k (s + 1) = D.monodromy (k s) + c) → D.Total c ≃ₜ D.Total 0
MappingTorus.LatticeModel.Data.untwist_conjugacy : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (c : E) (k : C(ℝ, E))
  (hk : ∀ (s : ℝ), k (s + 1) = D.monodromy (k s) + c) (f : ↥D.Section) (z : D.Total c),
  (D.untwist c k hk) ((D.translation c f) z) = (D.translation 0 f) ((D.untwist c k hk) z)
MappingTorus.LatticeModel.Data.untwist_mk : ∀ {E : Type u} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (D : MappingTorus.LatticeModel.Data E) (c : E) (k : C(ℝ, E)) (hk : ∀ (s : ℝ), k (s + 1) = D.monodromy (k s) + c)
  (x : D.Fibre) (s : ℝ), (D.untwist c k hk) (D.point c x s) = D.point 0 (x - D.lattice.mkQ (k s)) s
MappingTorus.LatticeModel.Data.untwist_smooth : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) [inst_2 : DiscreteTopology ↥D.lattice] (c : E)
  (k : C(ℝ, E)) (hk : ∀ (s : ℝ), k (s + 1) = D.monodromy (k s) + c),
  ContDiff ℝ ↑⊤ ⇑k →
    ContMDiff (modelWithCornersSelf ℝ (E × ℝ)) (modelWithCornersSelf ℝ (E × ℝ)) ↑⊤ ⇑(D.untwist c k hk) ∧
      ContMDiff (modelWithCornersSelf ℝ (E × ℝ)) (modelWithCornersSelf ℝ (E × ℝ)) ↑⊤ ⇑(D.untwist c k hk).symm
MappingTorus.LatticeModel.Data.untwist_symm_mk : ∀ {E : Type u} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (c : E) (k : C(ℝ, E))
  (hk : ∀ (s : ℝ), k (s + 1) = D.monodromy (k s) + c) (x : D.Fibre) (s : ℝ),
  (D.untwist c k hk).symm (D.point 0 x s) = D.point c (x + D.lattice.mkQ (k s)) s
```
