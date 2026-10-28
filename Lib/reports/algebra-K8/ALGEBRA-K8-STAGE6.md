# K8 theta recognition — Stage 6 receipt

Model: Claude Opus 5.5 (effort: high). Seat `seat/stage6-algebra-K8`, worktree
`/home/goblin/hopf-stage6-algebra-K8`.

## Inputs verified before editing

- `sha256sum CENTER_NATIVE_THETA_RECOGNITION_LEDGER.md` =
  `82af5474d2db3c7a40d2824150ca3f621ef370f74051619880c201827aeb66b6` (equals the reviewed hash).
- `git rev-parse HEAD` = `bfe3ccb824f54356f4b87fec5fd4a064a7de2ea7` (center/native).

## Actual supplier signatures

All 129 names of the ledger §4 `#check` inventory (which contains every "Exact named external
input" of every record) were checked against HEAD bfe3ccb8 with `import Mathlib`, `import Lib`,
`import Center`, `import Unused`: all 129 resolve. The verbatim `#check` output is
`SUPPLIER_SIGNATURES.txt` next to this file.

## Boundaries

| Boundary | Commit | Outputs | Focused check | Axioms |
|---|---|---|---|---|
| B01 | see PROGRESS.md | `JacobiTheta.oddTerm`, `odd`, `oddDerivative`, `odd_gaussian_bound`, `odd_summable`, `odd_analytic`, `odd_entire`, `odd_termwise`, `odd_eq_jacobiTheta₂`, `odd_eq_sine_series`, `oddDerivative_eq_jacobiTheta₂` | `lake.sh build Lib.Analysis.SpecialFunctions.JacobiTheta.Odd` green; ledger signatures identical | ⊆ [propext, Classical.choice, Quot.sound] |
| B02 | see PROGRESS.md | `JacobiTheta.odd_neg`, `odd_add_one`, `odd_add_period` | `lake.sh build Lib.Analysis.SpecialFunctions.JacobiTheta.Odd` green; ledger signatures identical | ⊆ [propext, Classical.choice, Quot.sound] |
| B03 | see PROGRESS.md | `JacobiTheta.qPochhammer`, `qBinomial`, `centeredCoefficient`, `qPochhammer_ne_zero`, `qBinomial_recurrence`, `finite_qBinomial`, `centered_product` | `lake.sh build Lib.Analysis.SpecialFunctions.JacobiTheta.TripleProduct` green; ledger signatures identical | ⊆ [propext, Classical.choice, Quot.sound] |
| B04 | see PROGRESS.md | `JacobiTheta.qPochhammerInfinity`, `centeredCoefficient_bound`, `centeredCoefficient_limit`, `tripleProduct_summable`, `centeredProduct_limit`, `triple_product` | `lake.sh build Lib.Analysis.SpecialFunctions.JacobiTheta.TripleProduct` green; ledger signatures identical | ⊆ [propext, Classical.choice, Quot.sound] |
| B05 | see PROGRESS.md | `JacobiTheta.nome`, `normalizedProduct`, `odd_product`, `normalizedProduct_analytic`, `normalizedProduct_zero` | `lake.sh build Lib.Analysis.SpecialFunctions.JacobiTheta.Product` green; ledger signatures identical | ⊆ [propext, Classical.choice, Quot.sound] |
| B06 | see PROGRESS.md | `JacobiTheta.unitLattice`, `derivativeProduct`, `odd_zero_iff`, `odd_simple_zero`, `oddDerivative_product`, `derivativeProduct_analytic`, `derivativeProduct_ne_zero`, `derivativeProduct_zero`, `oddDerivative_ne_zero` | `lake.sh build Lib.Analysis.SpecialFunctions.JacobiTheta.Product` green; ledger signatures identical | ⊆ [propext, Classical.choice, Quot.sound] |
| B07 | see PROGRESS.md | `JacobiTheta.quotient`, `reciprocal`, `quotient_analytic`, `quotient_product` | `lake.sh build Lib.Analysis.SpecialFunctions.JacobiTheta.Product` green; ledger signatures identical | ⊆ [propext, Classical.choice, Quot.sound] |
| B08 | see PROGRESS.md | `JacobiTheta.fourier`, `gaussian`, `twisted_poisson`, `gaussian_fourier`, `gaussian_schwartz`, `gaussian_derivatives_summable`, `sqrt_branch` | `lake.sh build Lib.Analysis.SpecialFunctions.Gaussian.TwistedPoisson` green; ledger signatures identical | ⊆ [propext, Classical.choice, Quot.sound] |
| B09 | see PROGRESS.md | `JacobiTheta.odd_parameter_add_one`, `odd_inversion` | `lake.sh build Lib.Analysis.SpecialFunctions.JacobiTheta.Modular` green; ledger signatures identical | ⊆ [propext, Classical.choice, Quot.sound] |
| B10 | see PROGRESS.md | `JacobiTheta.oddDerivative_inversion`, `quotient_laws`, `reciprocal_laws` | `lake.sh build Lib.Analysis.SpecialFunctions.JacobiTheta.Modular` green; ledger signatures identical | ⊆ [propext, Classical.choice, Quot.sound] |
| B11 | see PROGRESS.md | `Elliptic.latticePoint`, `independentPeriods`, `summand`, `weierstrass`, `regularPairs`, `weierstrass_eq`, `lattice_lower_bound`, `summand_bound`, `weierstrass_summable`, `weierstrass_joint_analytic`, `weierstrass_deriv`, `weierstrass_poles`, `weierstrass_derivative_summable` | `lake.sh build Lib.Analysis.SpecialFunctions.Elliptic.WeierstrassVariation` green; ledger signatures identical | ⊆ [propext, Classical.choice, Quot.sound] |
| B12 | see PROGRESS.md | `Elliptic.weierstrass_even`, `weierstrass_periodic`, `weierstrass_scale`, `weierstrass_lattice_congr` | `lake.sh build Lib.Analysis.SpecialFunctions.Elliptic.WeierstrassVariation` green; ledger signatures identical | ⊆ [propext, Classical.choice, Quot.sound] |
| B13 | see PROGRESS.md | `Elliptic.cosecant_partial_fractions`, `integer_inverse_square_sum` | `lake.sh build Lib.Analysis.SpecialFunctions.Elliptic.WeierstrassDegeneration` green; ledger signatures identical | ⊆ [propext, Classical.choice, Quot.sound] |
| B14 | see PROGRESS.md | `Elliptic.unitWeierstrass`, `weierstrass_rows` | `lake.sh build Lib.Analysis.SpecialFunctions.Elliptic.WeierstrassDegeneration` green; ledger signatures identical | ⊆ [propext, Classical.choice, Quot.sound] |
| B15 | see PROGRESS.md | `Elliptic.weierstrass_uniform_degeneration`, `weierstrass_row_bound` | `lake.sh build Lib.Analysis.SpecialFunctions.Elliptic.WeierstrassDegeneration` green; ledger signatures identical | ⊆ [propext, Classical.choice, Quot.sound] |
| B16 | see PROGRESS.md | `ComplexGeometry.cyclicAverage`, `ComplexGeometry.finite_germ_linearization` | `lake.sh build Lib.Geometry.Complex.Surface.CyclicDescent` green; ledger signatures identical | ⊆ [propext, Classical.choice, Quot.sound] |
| B17 | see PROGRESS.md | `ComplexGeometry.cyclic_holomorphic_descent` | `lake.sh build Lib.Geometry.Complex.Surface.CyclicDescent` green; ledger signature identical | ⊆ [propext, Classical.choice, Quot.sound] |
| B18 | see PROGRESS.md | `ComplexGeometry.varying_character_order`, `ComplexGeometry.holomorphic_zero_germ` | `lake.sh build Lib.Geometry.Complex.Surface.CyclicDescent` green; ledger signatures identical | ⊆ [propext, Classical.choice, Quot.sound] |
| B19 | see PROGRESS.md | `ComplexGeometry.compact_holomorphic_constancy`, `ComplexGeometry.bounded_puncture_extension` | `lake.sh build Lib.Geometry.Complex.Surface.Compact` green; ledger signatures identical | ⊆ [propext, Classical.choice, Quot.sound] |
| B20 | see PROGRESS.md | `ComplexGeometry.sphere_pole_budget`, `ComplexGeometry.sphere_zero_obstruction` | `lake.sh build Lib.Geometry.Complex.Surface.Compact` green; ledger signatures identical | ⊆ [propext, Classical.choice, Quot.sound] |
| B21 | — (reuse only) | C3 N25 `ComplexGeometry.minimum_of_divergence` | landed source (`Lib/Geometry/Complex/Cusp/Minimum.lean`) matches the ledger signature | landed by C3 |
| B22 | see PROGRESS.md | `ComplexGeometry.AnalyticSphereQuotient` (+ `mk` and 9 fields), `ComplexGeometry.automorphic_vanishing`, `ComplexGeometry.invariant_product_vanishing` | `lake.sh build Lib.Geometry.Complex.Surface.AutomorphicVanishing` green; ledger signatures identical | ⊆ [propext, Classical.choice, Quot.sound] |
| B23 | see PROGRESS.md | `ComplexGeometry.exteriorExponential`, `upperRegion`, `exteriorRegion`, `exteriorExponential_norm`, `exteriorCover`, `exteriorCover_universal`, `exteriorExponential_holomorphic`, `exteriorExponential_fibres`, `exteriorCover_deck`, `exteriorCover_integer_deck`, `exteriorCover_logarithm` | `lake.sh build Lib.Analysis.Complex.ExponentialCover` green; ledger signatures identical | ⊆ [propext, Classical.choice, Quot.sound] |
| B24 | see PROGRESS.md | `ComplexGeometry.exterior_no_section`, `exterior_no_logarithm`, `positive_circle_lift`, `exterior_strip_representative` | `lake.sh build Lib.Analysis.Complex.ExponentialCover` green; ledger signatures identical | ⊆ [propext, Classical.choice, Quot.sound] |
| B25 | see PROGRESS.md | `LinearMap.normalized_kernel_graph`, `LinearMap.normalized_kernel_injective`, `LinearMap.normalized_matrix_kernel_injective` | `lake.sh build Lib.LinearAlgebra.ColumnKernel` green; ledger signatures identical | ⊆ [propext, Classical.choice, Quot.sound] |
| B26 | see PROGRESS.md | `ComplexGeometry.differentialRatio_chain` (new); reuses `ComplexGeometry.DifferentialRatio`, `ComplexGeometry.differentialRatio_exists_unique`, `ComplexGeometry.differentialRatio_order` (C3 N19, landed) | `lake.sh build Lib.Geometry.Complex.Surface.DifferentialRatio` green; ledger signatures identical | ⊆ [propext, Classical.choice, Quot.sound] |
| B27 | — (reuse only) | C3 N24 `ComplexGeometry.imaginary_square_div` | landed source (`Lib/Analysis/Complex/Mobius.lean`) matches the ledger signature | landed by C3 |
| B28 | see PROGRESS.md | `Center.Native.ThetaRecognition.period`, `coarse`, `NativeHol`, `nativeQuotient`, `nativeQuotient_coordinate`, `nativeQuotient_marking`, `scalar_input`, `scalar_finite_input`, `ScalarCuspData` (+ `mk` and 15 fields), `scalarCuspData_exists`, `scalarCuspData` | `lake.sh build Center.Native.Algebra.ThetaRecognition` green; ledger signatures identical | ⊆ [propext, Classical.choice, Quot.sound] |
| B29 | see PROGRESS.md | `Center.Native.ThetaRecognition.firstAffine`, `secondAffine`, `shifted`, `affine_input`, `affine_laws`, `selected_family`, `AffineCuspData` (+ `mk`, `toScalarCuspData` and 6 fields), `affineCuspData_exists`, `cuspData` | `lake.sh build Center.Native.Algebra.ThetaRecognition` green; ledger signatures identical | ⊆ [propext, Classical.choice, Quot.sound] |
| B30 | see PROGRESS.md | `Center.Native.ThetaRecognition.periodMatrix`, `periodPlane`, `periodPlane_eq_supplier`, `selected_plane` | `lake.sh build Center.Native.Algebra.ThetaRecognition` green; ledger signatures identical | ⊆ [propext, Classical.choice, Quot.sound] |
| B31 | see PROGRESS.md | `Center.Native.ThetaRecognition.native_peripheral`, `native_composition` | `lake.sh build Center.Native.Algebra.ThetaRecognition` green; ledger signatures identical | ⊆ [propext, Classical.choice, Quot.sound] |
| B32 | see PROGRESS.md | `Center.Native.ThetaRecognition.derivativeRatio_exists`, `derivativeRatio`, `auxiliary`, `auxiliary_holomorphic`, `auxiliary_generator_laws`, `auxiliary_divisor` | `lake.sh build Center.Native.Algebra.ThetaRecognition` green; ledger signatures identical | ⊆ [propext, Classical.choice, Quot.sound] |
| B33 | see PROGRESS.md | `Center.Native.ThetaRecognition.cuspAuxiliary`, `auxiliary_cusp`, `auxiliary_peripheral`, `cusp_parameter_derivatives` | `lake.sh build Center.Native.Algebra.ThetaRecognition` green; ledger signatures identical | ⊆ [propext, Classical.choice, Quot.sound] |
| B34 | see PROGRESS.md | `Center.Native.ThetaRecognition.native_weight_two_orders` | `lake.sh build Center.Native.Algebra.ThetaRecognition` green; ledger signature identical | ⊆ [propext, Classical.choice, Quot.sound] |
| B35 | see PROGRESS.md | `Center.Native.ThetaRecognition.phi`, `phi_holomorphic`, `phi_invariant` | `lake.sh build Center.Native.Algebra.ThetaRecognition` green; ledger signatures identical | ⊆ [propext, Classical.choice, Quot.sound] |
| B36 | see PROGRESS.md | `Center.Native.ThetaRecognition.cuspPhi`, `phi_cusp`, `phi_sphere_extension` | `lake.sh build Center.Native.Algebra.ThetaRecognition` green; ledger signatures identical | ⊆ [propext, Classical.choice, Quot.sound] |
| B37 | see PROGRESS.md | `Center.Native.ThetaRecognition.phi_constant` | `lake.sh build Center.Native.Algebra.ThetaRecognition` green; ledger signature identical | ⊆ [propext, Classical.choice, Quot.sound] |
| B38 | see PROGRESS.md | `Center.Native.ThetaRecognition.affine_square_point`, `phi_ne_zero`, `native_lattice_avoidance`, `cusp_sine_ne_zero` | `lake.sh build Center.Native.Algebra.ThetaRecognition` green; ledger signatures identical | ⊆ [propext, Classical.choice, Quot.sound] |
| B39 | see PROGRESS.md | `Center.Native.ThetaRecognition.weightTwo`, `weightTwo_holomorphic`, `weightTwo_generator_laws` | `lake.sh build Center.Native.Algebra.ThetaRecognition` green; ledger signatures identical | ⊆ [propext, Classical.choice, Quot.sound] |
| B40 | see PROGRESS.md | `Center.Native.ThetaRecognition.weightTwo_peripheral`, `weightTwo_cusp` | `lake.sh build Center.Native.Algebra.ThetaRecognition` green; ledger signatures identical | ⊆ [propext, Classical.choice, Quot.sound] |
| B41 | see PROGRESS.md | `Center.Native.ThetaRecognition.native_vanishing_hypotheses`, `native_product_invariant`, `native_product_orders` | `lake.sh build Center.Native.Algebra.ThetaRecognition` green; ledger signatures identical | ⊆ [propext, Classical.choice, Quot.sound] |
| B42 | see PROGRESS.md | `Center.Native.ThetaRecognition.native_weierstrass_zero` | `lake.sh build Center.Native.Algebra.ThetaRecognition` green; ledger signature identical | ⊆ [propext, Classical.choice, Quot.sound] |
| B43 | see PROGRESS.md | `Center.Native.ThetaRecognition.scalarFactor`, `psi`, `cusp_sine_square`, `scalarFactor_value`, `scalarFactor_pos`, `psi_formula`, `native_theta_identity` | `lake.sh build Center.Native.Algebra.ThetaRecognition` green; ledger signatures identical | ⊆ [propext, Classical.choice, Quot.sound] |
| B44 | see PROGRESS.md | `Center.Native.ThetaRecognition.discriminant`, `discriminant_shift`, `discriminant_invariant`, `discriminant_coarse` | `lake.sh build Center.Native.Algebra.ThetaRecognition` green; ledger signatures identical | ⊆ [propext, Classical.choice, Quot.sound] |
| B45 | see PROGRESS.md | `Center.Native.ThetaRecognition.discriminant_cusp`, `minimum_exists`, `minimum`, `admissible_iff`, `admissible_supplier_iff` | `lake.sh build Center.Native.Algebra.ThetaRecognition` green; ledger signatures identical | ⊆ [propext, Classical.choice, Quot.sound] |
| B46 | see PROGRESS.md | `Center.Native.ThetaRecognition.scalarRegion`, `logarithmicLift`, `scalar_image`, `scalar_fibres`, `logarithmic_dictionary`, `logarithmic_integer`, `scalar_no_section`, `scalar_universal_cover` | `lake.sh build Center.Native.Algebra.ThetaRecognition` green; ledger signatures identical | ⊆ [propext, Classical.choice, Quot.sound] |
| B47 | see PROGRESS.md | `Center.Native.ThetaRecognition.periodPlane_injective`, `cusp_constant_recovery` | `lake.sh build Center.Native.Algebra.ThetaRecognition` green; ledger signatures identical | ⊆ [propext, Classical.choice, Quot.sound] |
| B48 | see PROGRESS.md | `Center.Native.ThetaRecognition.converted`, `converted_sign`, `converted_weierstrass` | `lake.sh build Center.Native.Algebra.ThetaRecognition` green; ledger signatures identical | ⊆ [propext, Classical.choice, Quot.sound] |
| B49 | see PROGRESS.md | `Center.Native.ThetaRecognition.converted_theta` | `lake.sh build Center.Native.Algebra.ThetaRecognition` green; ledger signature identical | ⊆ [propext, Classical.choice, Quot.sound] |
| B50 | see PROGRESS.md | `Center.Native.ThetaRecognition.converted_eq_dictionary`, `marking_dictionary` | `lake.sh build Center.Native.Algebra.ThetaRecognition` green; ledger signatures identical | ⊆ [propext, Classical.choice, Quot.sound] |
| B51 | see PROGRESS.md | `Center.Native.ThetaRecognition.converted_marked_identities` | `lake.sh build Center.Native.Algebra.ThetaRecognition` green; ledger signature identical | ⊆ [propext, Classical.choice, Quot.sound] |
| B52 | see PROGRESS.md | `Center.Native.ThetaRecognition.selected_marked_period_receipt` | `lake.sh build Center.Native.Algebra.ThetaRecognition` green; ledger signature identical | ⊆ [propext, Classical.choice, Quot.sound] |
| B53 | see PROGRESS.md | `Center.Native.ThetaRecognition.period_function_interface` | `lake.sh build Center.Native.Algebra.ThetaRecognition` green; ledger signature identical | ⊆ [propext, Classical.choice, Quot.sound] |

## Returns and supplier waits

None so far.
