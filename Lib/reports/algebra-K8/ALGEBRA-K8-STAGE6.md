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

Commit hashes per boundary are in `PROGRESS.md`. Every boundary is one commit, built green
(focused module plus `Lib.AxiomAudit` resp. `Center.Proof.AxiomAudit`, where every output is
probed with `#check` and `#print axioms`), in boundary order except that B44, B45, B47 were
committed before B35–B43 and B46 (the blocks were inserted so that the final file is in node
order). Cleanup commit `54c36c9e`: module docstring of the CHARGED file, imports in order of first
use, two redundant tactic steps; no statement changed.

## Returns and supplier waits

None. No node was found false or unprovable, no supplier differs from its quotation, and no K8
record consumes an output of K7's unlanded N47 (N50 uses the landed `conversion` and
`nativePeriodConventionDictionary` only).

## Final check and closure lines

Head `54c36c9e` (52 commits on bfe3ccb8) plus the receipt commit.

- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1` →
  `Build completed successfully (10135 jobs).`; audit lines (across wrapped output):
  9106 × `[propext, Classical.choice, Quot.sound]`, 264 × `[propext, Quot.sound]`, 56 × `[propext]`,
  5 × `[Quot.sound]`, 42 × `does not depend on any axioms`; 0 `sorryAx`.
- chain `lake.sh build Solution S6Shortcuts S6 Challenge` → `Build completed successfully (9730 jobs).`;
  the only `sorry` warning is the sanctioned `Challenge.lean:42:8`.
- `python3 scripts/lib_stock_census.py --check` → `ratchet PASS: 38 <= baseline 1648`.
- isolation greps: no `Lib/` file imports Shared/Hopf/Center/W4W1/Unused; `Shared/` imports no
  Hopf/Center; `Center/` imports no Hopf; `Unused` is imported only inside `Unused/` (and by
  `Unused.lean`); no `sorry`/`axiom`/`opaque`/`native_decide`/`admit` in added `.lean` lines since
  bfe3ccb8; `git diff --check bfe3ccb8 HEAD` → no output.
- closure (`lake.sh env lean --run scripts/closure_count.lean <module> <constant> <prefix>`,
  prefixes `Hopf` and `Shared.Proof.LCP`): `Center.Native.mathoverflow_1973_of_native` (module
  `W4W1.NativeCircuit`) → `103200 constants`, 0 / 0 (unchanged: no output of this packet enters it).
  Main CHARGED output `Center.Native.ThetaRecognition.selected_marked_period_receipt` →
  `86751 constants`, 0 / 0; `period_function_interface` → `82227 constants`, 0 / 0.
- Public outputs: all 239 §3 names resolve (`#check` with `import Lib`, `import Center`), and the
  eight §4 representation `rfl` examples compile. A whitespace-normalized textual comparison of
  every ledger declaration block (208 declarations, `by sorry` placeholders matched as wildcards)
  with the destination sources finds 208/208 present.

## For the ledger

1. **Unrecorded FREE supplier.** Mathlib has no theorem that holomorphy in several variables gives
   analyticity, which the recorded joint `AnalyticOnNhd` outputs need (N01 `odd_analytic`, N05
   `normalizedProduct_analytic`, hence N07 `quotient_analytic`, and N11
   `weierstrass_joint_analytic`). Osgood's lemma in two variables is added as the new public module
   `Lib/Analysis/Complex/Osgood.lean`, `ComplexGeometry.analyticOnNhd_of_separately_holomorphic`
   (continuous and separately holomorphic on an open subset of `ℂ × ℂ` ⇒ analytic; proof by the
   iterated Cauchy formula), imported by `Odd.lean` and `WeierstrassVariation.lean`. N11's joint
   analyticity in `(ω, x)` reduces to two variables by the homogeneity
   `weierstrass ω x = ω₁^{-2} weierstrass (1, ω₂/ω₁) (x/ω₁)`. The textbook's "jointly holomorphic"
   (P003, P004, P008) is unchanged; this is a Lean-library gap, not a mathematical one.
2. **Helpers made public.** `ComplexGeometry.centered_analytic` and
   `ComplexGeometry.descended_analytic` in `Lib/Geometry/Complex/Surface/AutomorphicVanishing.lean`
   (written private for N22) are public since B36, consumed by N36 and N41.
3. **Proof imports beyond the records:** `Odd.lean`: `Mathlib.Analysis.Complex.LocallyUniformLimit`,
   `Lib.Analysis.Complex.Osgood`; `TripleProduct.lean` (N04):
   `Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable`, `Mathlib.Analysis.Normed.Group.Tannery`;
   `Product.lean`: `Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn`; `TwistedPoisson.lean`:
   `Mathlib.Analysis.Calculus.Deriv.Polynomial`; `ExponentialCover.lean`:
   `Mathlib.Analysis.Convex.Contractible`; `WeierstrassVariation.lean`: `Lib.Analysis.Complex.Osgood`;
   `WeierstrassDegeneration.lean`: `Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent`,
   `Mathlib.NumberTheory.ZetaValues`. `CyclicDescent.lean` gained the recorded
   `Lib.Analysis.Complex.RiemannMapping.TriangleQuotient` and
   `Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv`.
4. **Recorded hypotheses the proofs do not need** (each gives an unused-variable lint warning; the
   binders are kept for byte-exact signatures): `hT` of `odd_eq_jacobiTheta₂`, `odd_neg`,
   `odd_add_one`, `odd_add_period`, `odd_parameter_add_one` (identities of the series for every
   `T`); `hQ0` of `centeredCoefficient_bound`, `centeredCoefficient_limit`; six `hx` binders in
   `WeierstrassVariation.lean` (`weierstrass_eq`, `weierstrass_summable`,
   `weierstrass_derivative_summable`, `weierstrass_even`, `weierstrass_periodic`, `weierstrass_scale`);
   `ha0`, `hξ` of `varying_character_order`; `hμ`, `hμ0`, `hGa`, `hWa` of `automorphic_vanishing` and
   `hinv` of `invariant_product_vanishing` (the invariance needed for descent follows from `hF`,
   since `(ξw)^m = w^m`).
5. **Routes that differ from a recorded input** (the recorded statements are unchanged):
   N09 proves the inversion law from Mathlib's `jacobiTheta₂_functional_equation` (listed for N09),
   so the N08 outputs have no consumer inside the packet; N13 differentiates Mathlib's cotangent
   series instead of the Liouville argument (`Differentiable.exists_const_forall_eq_of_bounded`
   unused); N32 identifies `derivativeRatio` with C3's landed `nativeDerivativeRatio` by the
   uniqueness clause of `differentialRatio_exists_unique` (called in its amended form) and takes
   holomorphy, generator laws and divisor from the landed `nativeAuxiliaryG_*`, so N26
   `differentialRatio_chain` has no consumer inside the packet; N44/N45 take invariance, descent,
   divergence and the minimiser from C3's landed `nativeDiscriminant_*` (which use
   `imaginary_square_div` and `minimum_of_divergence`), and `minimum = nativeDiscriminantMinimum`
   by antisymmetry. N47 goes through N25 as recorded; N48 uses `imaginary_square_div` (N27).
6. **Private copies of private lemmas.** N36 contains `theta_sphere_at_of_affine` and
   `theta_sphere_at_infinity`, copies of private lemmas of `Lib/Analysis/Complex/Cousin.lean`
   (holomorphy on the Riemann sphere from an affine chart / from the chart at infinity), which this
   seat may not alter; `Modular.lean`'s `odd_zero` and `Product.lean`'s `odd_zero_value` both state
   `odd 0 T = 0`. A later hygiene pass could make the Cousin lemmas public.
7. **Order inside boundaries.** Where a proof needs a later declaration of the same record, the
   source order follows the proof (e.g. N01 `odd_eq_jacobiTheta₂` before `odd_analytic`; N06
   `oddDerivative_product` before `odd_simple_zero`); N15 and N24 keep the record order with a
   private auxiliary lemma.
8. **Supplier reuse at HEAD (ruling (f)).** The CHARGED file uses landed C3 declarations beyond the
   §4 inventory, e.g. `nativeCoarseCoordinate_*`, `triangleCoordinate_*`, `nativeTriangleCusp`,
   `nativeAuxiliaryG_*`, `nativeDiscriminant_*`, `coarseDiscriminant*`, `secondAffine_constant_freedom`,
   `constructedPeriodInput_kernel`; all are public at bfe3ccb8.

## For the owner

The theta-recognition packet K8 is complete: all 53 records, with the E14 receipt
`Center.Native.ThetaRecognition.selected_marked_period_receipt` and the period-function clause
`period_function_interface` proved from the landed C3/K7 Lean, the scalar
`Ψ(c) = 186624 π⁻⁴ e^{-2πic}` with derivative in the unit-period first argument, the native
lower-half-plane convention and the converted identities exactly as A03 (2.31). The only new
general mathematics beyond the textbook's list is Osgood's lemma in two variables (a standard
theorem Mathlib lacks), which a library would want anyway.

Model: Claude Opus 5.5 (effort high); the seat used Opus 5.5 subagents (forks) for parallel
scratch work on disjoint nodes, with every commit built and made by the seat itself.

## Zero-context review 2026-10-29 — notes for the ledger (coordinator)

The review `/home/goblin/s6-notes/review/stage6-algebra-K8-FABLE-REVIEW.md` returned MERGEABLE with two low,
optional items deferred to the K8 amendment: a duplicated private `odd 0 T = 0` lemma (`Modular.lean:91`
vs `Product.lean:420`); an unused binder `_hC` in the private `norm_cauchyCoeff_le` (`Osgood.lean:33`). Ledger
items it confirms: record `Lib/Analysis/Complex/Osgood.lean` as a FREE supplier (Osgood's lemma — absent from
Mathlib at the pin, honestly proved); under ruling (g) N08 (seven outputs, 321 lines) and N26
`differentialRatio_chain` (170 lines) have no consumer — `Unused/` by amendment, dropping the two dead
recorded imports (`Liouville` in `WeierstrassDegeneration.lean`, `TwistedPoisson` in `Modular.lean`); record
the public helpers `centered_analytic`/`descended_analytic`; make `Cousin.lean`'s two sphere-chart lemmas
public and delete the N36 copies; `cusp_constant_recovery` is trivial as recorded. Its §6: (1) retire N08
(Mathlib's functional equation supplies the inversion law); (2) retire N26's chain rule (N32's uniqueness
identification replaces it); (3) cite Mathlib's cotangent series instead of P008's Liouville argument;
(4) collapse N15's alias.
