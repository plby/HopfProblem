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

## Amendment packet 2026-10-29

Branch `seat/stage6-algebra-K8-amend` from 75971594. Brief
`/home/goblin/seats/briefs/stage6-algebra-K8-amend.md`; inputs verified before editing: K8 ledger
SHA-256 16b3131d2b023237310146266cb4cd69fb3e9f28eb39e24a9b2d3f5b277625fd, textbook e5dbaf55…,
decomposition 7f34c09a…, C3 ledger ae97084d6f366ea8e6fd71e27c2c34bd0e2dead8d4a6d3b843a329c1cede23d5.
Worklist: the brief's items in the order of the author receipt `ALGEBRA_K8_REVIEW_AMENDMENT_RECEIPT.md`.

### Items

1. `ea6fecfc` — done. `ComplexGeometry.sphere_at_of_affine`, `ComplexGeometry.sphere_at_infinity`
   public in `Lib/Analysis/Complex/Cousin.lean` (proofs unchanged, docstrings added; +6/−3); the
   branch-only private copies `theta_sphere_at_of_affine`/`theta_sphere_at_infinity` deleted from
   `ThetaRecognition.lean` (−27 lines plus a blank line), which imports `Lib.Analysis.Complex.Cousin`
   (N36 record); two audit pairs.
2. `5287c60b` — done. `TwistedPoisson.lean` moved by `git mv`, byte-identical (321 lines, SHA-256
   263be104…), to `Unused/Analysis/SpecialFunctions/Gaussian/`; registration and the seven audit
   pairs (14 lines plus the section header) moved from `Lib.lean`/`Lib/AxiomAudit.lean` to
   `Unused.lean`; dead import of `Modular.lean` removed.
3. `acebf8a5` — done. Lines 676–843 of `DifferentialRatio.lean` (168 lines: `chain_analytic`,
   `differentialRatio_chain`; SHA-256 of the block 812b2a6d…) and the separating blank line moved
   verbatim to `Unused/Geometry/Complex/Surface/DifferentialRatio.lean` (copyright header plus
   `import Lib.Geometry.Complex.Surface.DifferentialRatio`); the three retained N26 outputs stay;
   audit pair moved to `Unused.lean`; `ThetaRecognition.lean` imports
   `Center.Native.Complex.CoefficientLine` directly (N32 record).
4. `c30baa0c` — done. `Mathlib.Analysis.Complex.Liouville` import of `WeierstrassDegeneration.lean`
   deleted.
5. `bc78eb34` — done. `Elliptic.weierstrass_row_bound` carries the proof of the former private
   `row_bound_aux` and precedes `weierstrass_uniform_degeneration`; trailing restatement deleted
   (+3/−9); audit pairs reordered.
6. `967c102d` — done. `JacobiTheta.odd_zero (T : ℂ) (hT : 0 < T.im) : odd 0 T = 0` public in
   `Product.lean` (former private `odd_zero_value`); `Modular.lean`'s private duplicate deleted (−5);
   audit pair.
7. `a6e4a5b4` — done; all 20 drops compile, **no return**. Every call in the tree updated (the
   census of the 16 names over all `.lean` files outside `Hopf/`, `Shared/`, `Unused/` and the
   audits found exactly the call sites of the author receipt §8). Docstrings that named a dropped
   hypothesis were reworded (`weierstrass_summable`, `weierstrass_derivative_summable`: "at every
   point"; `varying_character_order`: "holomorphic multiplier"; `automorphic_vanishing`: the
   multiplier is an example). Textual check: the whitespace-normalized new signature of each of the
   16 declarations occurs verbatim in its source file and in the frozen ledger; `#check` output in
   `seats/stage6-algebra-K8-amend/scratch/SigCheck.after.txt`.
8. `4fc9bf93` — done. `_hC` removed from the private `norm_cauchyCoeff_le` and its two calls;
   `#check ComplexGeometry.analyticOnNhd_of_separately_holomorphic` identical before and after.
9. This section — done.

Nothing skipped. Lines leaving the active library: 321 (item 2) + 169 (item 3) moved to `Unused`;
deleted duplicates: 28 (item 1, the sphere copies), 6 net (item 5, alias), 5 (item 6, `odd_zero`);
binder/call edits +51/−56 (item 7), Osgood ±3 (item 8).

### The twenty signatures (old → new; conclusions unchanged)

| Declaration | Old | New |
|---|---|---|
| `odd_eq_jacobiTheta₂` | `theorem odd_eq_jacobiTheta₂ (x T : ℂ) (hT : 0 < T.im) : odd x T = -Complex.I * Complex.exp (Real.pi*Complex.I*T/4+Real.pi*Complex.I*x) * jacobiTheta₂ (x+(T+1)/2) T` | `theorem odd_eq_jacobiTheta₂ (x T : ℂ) : odd x T = -Complex.I * Complex.exp (Real.pi*Complex.I*T/4+Real.pi*Complex.I*x) * jacobiTheta₂ (x+(T+1)/2) T` |
| `odd_neg` | `theorem odd_neg (x T : ℂ) (hT : 0 < T.im) : odd (-x) T = -odd x T` | `theorem odd_neg (x T : ℂ) : odd (-x) T = -odd x T` |
| `odd_add_one` | `theorem odd_add_one (x T : ℂ) (hT : 0 < T.im) : odd (x+1) T = -odd x T` | `theorem odd_add_one (x T : ℂ) : odd (x+1) T = -odd x T` |
| `odd_add_period` | `theorem odd_add_period (x T : ℂ) (hT : 0 < T.im) : odd (x+T) T = -Complex.exp (-Real.pi*Complex.I*T-2*Real.pi*Complex.I*x)*odd x T` | `theorem odd_add_period (x T : ℂ) : odd (x+T) T = -Complex.exp (-Real.pi*Complex.I*T-2*Real.pi*Complex.I*x)*odd x T` |
| `centeredCoefficient_bound` | `theorem centeredCoefficient_bound (Q : ℂ) (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) : ∃ C : ℝ, 0 < C ∧ ∀ N n, ‖centeredCoefficient Q N n‖ ≤ C` | `theorem centeredCoefficient_bound (Q : ℂ) (hQ : ‖Q‖ < 1) : ∃ C : ℝ, 0 < C ∧ ∀ N n, ‖centeredCoefficient Q N n‖ ≤ C` |
| `centeredCoefficient_limit` | `theorem centeredCoefficient_limit (Q : ℂ) (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) (n : ℤ) : Filter.Tendsto (fun N => centeredCoefficient Q N n) Filter.atTop (𝓝 (qPochhammerInfinity Q)⁻¹)` | `theorem centeredCoefficient_limit (Q : ℂ) (hQ : ‖Q‖ < 1) (n : ℤ) : Filter.Tendsto (fun N => centeredCoefficient Q N n) Filter.atTop (𝓝 (qPochhammerInfinity Q)⁻¹)` |
| `odd_parameter_add_one` | `theorem odd_parameter_add_one (x T : ℂ) (hT : 0 < T.im) : odd x (T+1) = Complex.exp (Real.pi*Complex.I/4)*odd x T` | `theorem odd_parameter_add_one (x T : ℂ) : odd x (T+1) = Complex.exp (Real.pi*Complex.I/4)*odd x T` |
| `weierstrass_eq` | `theorem weierstrass_eq (L : PeriodPair) (x : ℂ) (hx : x ∉ L.lattice) : weierstrass (L.ω₁,L.ω₂) x = L.weierstrassP x` | `theorem weierstrass_eq (L : PeriodPair) (x : ℂ) : weierstrass (L.ω₁,L.ω₂) x = L.weierstrassP x` |
| `weierstrass_summable` | `theorem weierstrass_summable (ω : ℂ × ℂ) (hω : independentPeriods ω) (x : ℂ) (hx : ∀ n, x ≠ latticePoint ω n) : Summable (summand ω x)` | `theorem weierstrass_summable (ω : ℂ × ℂ) (hω : independentPeriods ω) (x : ℂ) : Summable (summand ω x)` |
| `weierstrass_derivative_summable` | `theorem weierstrass_derivative_summable (ω : ℂ × ℂ) (hω : independentPeriods ω) (x : ℂ) (hx : ∀ n, x ≠ latticePoint ω n) : Summable (fun n : ℤ × ℤ => (x-latticePoint ω n)^(-3 : ℤ))` | `theorem weierstrass_derivative_summable (ω : ℂ × ℂ) (hω : independentPeriods ω) (x : ℂ) : Summable (fun n : ℤ × ℤ => (x-latticePoint ω n)^(-3 : ℤ))` |
| `weierstrass_even` | `theorem weierstrass_even (L : PeriodPair) (x : ℂ) (hx : x ∉ L.lattice) : L.weierstrassP (-x) = L.weierstrassP x` | `theorem weierstrass_even (L : PeriodPair) (x : ℂ) : L.weierstrassP (-x) = L.weierstrassP x` |
| `weierstrass_periodic` | `theorem weierstrass_periodic (L : PeriodPair) (x : ℂ) (hx : x ∉ L.lattice) (l : L.lattice) : L.weierstrassP (x+l) = L.weierstrassP x` | `theorem weierstrass_periodic (L : PeriodPair) (x : ℂ) (l : L.lattice) : L.weierstrassP (x+l) = L.weierstrassP x` |
| `weierstrass_scale` | `theorem weierstrass_scale (L M : PeriodPair) (a x : ℂ) (ha : a ≠ 0) (hLM : ∀ z : ℂ, z ∈ M.lattice ↔ ∃ l : L.lattice, z = a*l) (hx : x ∉ L.lattice) : M.weierstrassP (a*x) = a^(-2 : ℤ)*L.weierstrassP x` | `theorem weierstrass_scale (L M : PeriodPair) (a x : ℂ) (ha : a ≠ 0) (hLM : ∀ z : ℂ, z ∈ M.lattice ↔ ∃ l : L.lattice, z = a*l) : M.weierstrassP (a*x) = a^(-2 : ℤ)*L.weierstrassP x` |
| `varying_character_order` | `theorem varying_character_order (f a : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (ha : AnalyticAt ℂ a 0) (ha0 : a 0 ≠ 0) (ξ : ℂ) (hξ : ξ ≠ 0) (n : ℕ) (hn : analyticOrderAt f 0 = n) (heq : (fun w => f (ξ*w)) =ᶠ[𝓝 (0 : ℂ)] (fun w => a w*f w)) : ξ^n = a 0` | `theorem varying_character_order (f a : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (ha : AnalyticAt ℂ a 0) (ξ : ℂ) (n : ℕ) (hn : analyticOrderAt f 0 = n) (heq : (fun w => f (ξ*w)) =ᶠ[𝓝 (0 : ℂ)] (fun w => a w*f w)) : ξ^n = a 0` |
| `automorphic_vanishing` | `theorem automorphic_vanishing {X : Type u} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ConnectedSpace X] (a : ComplexGeometry.Atlas ℂ X) (Γ : Type v) [Group Γ] [MulAction Γ X] (Q : AnalyticSphereQuotient X a Γ) (G W : X → ℂ) (hG : ComplexGeometry.Hol a.charts ComplexGeometry.complexCharts G) (hW : ComplexGeometry.Hol a.charts ComplexGeometry.complexCharts W) (μ : Γ → X → ℂ) (hμ : ∀ g, ComplexGeometry.Hol a.charts ComplexGeometry.complexCharts (μ g)) (hμ0 : ∀ g x, μ g x ≠ 0) (hGa : ∀ g x, G (g • x) = μ g x * G x) (hWa : ∀ g x, W (g • x) = (μ g x)⁻¹ * W x) (F : ℂ → ℂ) (hF : ∀ x, F (Q.coordinate x) = G x*W x) (hfinite : ∀ p ∈ Q.punctures, MeromorphicNFAt F p ∧ 0 ≤ meromorphicOrderAt F p) (d : ℕ) (hinfty : MeromorphicAt (fun z : ℂ => F z⁻¹) 0) (hord : -(d : ℤ) ≤ meromorphicOrderAt (fun z : ℂ => F z⁻¹) 0) (s : Finset ℂ) (m : ℂ → ℕ) (hz : ∀ z ∈ s, m z ≤ analyticOrderAt F z) (hm : d < ∑ z ∈ s, m z) : (∀ x, G x*W x = 0) ∧ ((∃ x, G x ≠ 0) → ∀ x, W x = 0)` | `theorem automorphic_vanishing {X : Type u} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ConnectedSpace X] (a : ComplexGeometry.Atlas ℂ X) (Γ : Type v) [Group Γ] [MulAction Γ X] (Q : AnalyticSphereQuotient X a Γ) (G W : X → ℂ) (hG : ComplexGeometry.Hol a.charts ComplexGeometry.complexCharts G) (hW : ComplexGeometry.Hol a.charts ComplexGeometry.complexCharts W) (μ : Γ → X → ℂ) (F : ℂ → ℂ) (hF : ∀ x, F (Q.coordinate x) = G x*W x) (hfinite : ∀ p ∈ Q.punctures, MeromorphicNFAt F p ∧ 0 ≤ meromorphicOrderAt F p) (d : ℕ) (hinfty : MeromorphicAt (fun z : ℂ => F z⁻¹) 0) (hord : -(d : ℤ) ≤ meromorphicOrderAt (fun z : ℂ => F z⁻¹) 0) (s : Finset ℂ) (m : ℂ → ℕ) (hz : ∀ z ∈ s, m z ≤ analyticOrderAt F z) (hm : d < ∑ z ∈ s, m z) : (∀ x, G x*W x = 0) ∧ ((∃ x, G x ≠ 0) → ∀ x, W x = 0)` |
| `invariant_product_vanishing` | `theorem invariant_product_vanishing {X : Type u} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ConnectedSpace X] (a : ComplexGeometry.Atlas ℂ X) (Γ : Type v) [Group Γ] [MulAction Γ X] (Q : AnalyticSphereQuotient X a Γ) (G W : X → ℂ) (hG : ComplexGeometry.Hol a.charts ComplexGeometry.complexCharts G) (hW : ComplexGeometry.Hol a.charts ComplexGeometry.complexCharts W) (hinv : ∀ (g : Γ) (x : X), G (g • x)*W (g • x) = G x*W x) (F : ℂ → ℂ) (hF : ∀ x, F (Q.coordinate x) = G x*W x) (hfinite : ∀ p ∈ Q.punctures, MeromorphicNFAt F p ∧ 0 ≤ meromorphicOrderAt F p) (d : ℕ) (hinfty : MeromorphicAt (fun z : ℂ => F z⁻¹) 0) (hord : -(d : ℤ) ≤ meromorphicOrderAt (fun z : ℂ => F z⁻¹) 0) (s : Finset ℂ) (m : ℂ → ℕ) (hz : ∀ z ∈ s, m z ≤ analyticOrderAt F z) (hm : d < ∑ z ∈ s, m z) (hne : ∃ x, G x ≠ 0) : ∀ x, W x = 0` | `theorem invariant_product_vanishing {X : Type u} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ConnectedSpace X] (a : ComplexGeometry.Atlas ℂ X) (Γ : Type v) [Group Γ] [MulAction Γ X] (Q : AnalyticSphereQuotient X a Γ) (G W : X → ℂ) (hG : ComplexGeometry.Hol a.charts ComplexGeometry.complexCharts G) (hW : ComplexGeometry.Hol a.charts ComplexGeometry.complexCharts W) (F : ℂ → ℂ) (hF : ∀ x, F (Q.coordinate x) = G x*W x) (hfinite : ∀ p ∈ Q.punctures, MeromorphicNFAt F p ∧ 0 ≤ meromorphicOrderAt F p) (d : ℕ) (hinfty : MeromorphicAt (fun z : ℂ => F z⁻¹) 0) (hord : -(d : ℤ) ≤ meromorphicOrderAt (fun z : ℂ => F z⁻¹) 0) (s : Finset ℂ) (m : ℂ → ℕ) (hz : ∀ z ∈ s, m z ≤ analyticOrderAt F z) (hm : d < ∑ z ∈ s, m z) (hne : ∃ x, G x ≠ 0) : ∀ x, W x = 0` |

### Returns

None. No binder drop failed; no ledger record was found wrong.

### Checks (head after this commit)

- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1` →
  `Build completed successfully (10177 jobs).`; axiom lines 9481 × `[propext, Classical.choice,
  Quot.sound]`, 265 × `[propext, Quot.sound]`, 57 × `[propext]`, 5 × `[Quot.sound]`, 42 × no axioms;
  0 `sorryAx`.
- chain `lake.sh build Solution S6Shortcuts S6 Challenge` → `Build completed successfully (9756 jobs).`;
  only `sorry` warning the sanctioned `Challenge.lean:42:8`.
- `python3 scripts/lib_stock_census.py --check` → `ratchet PASS: 38 <= baseline 1648`.
- isolation (`.lean` files): Lib → Shared/Hopf/Center/W4W1/Unused 0, Shared → Hopf/Center 0,
  Center → Hopf 0, `Unused` imported only by `Unused.lean` and `Unused/`; no
  `sorry`/`axiom`/`opaque`/`native_decide`/`admit` in added lines; `git diff --check 75971594 HEAD`
  clean.
- closure (`scripts/closure_count.lean`, prefixes `Hopf` / `Shared.Proof.LCP`):
  `Center.Native.mathoverflow_1973_of_native` → 103200, 0 / 0 (unchanged);
  `selected_marked_period_receipt` → 86747, 0 / 0 (86751 before); `period_function_interface` →
  82223, 0 / 0 (82227 before). The −4 is consistent with the constants removed from the closure:
  the two private sphere copies (their Cousin originals were already in it), `row_bound_aux`
  (alias collapsed) and `Modular.lean`'s private `odd_zero` (its Product twin was already in it).
  The binder drops change types only; the retired N08/N26 declarations were never in these closures.

### Notes

- New unused-variable lint warnings caused by the drops, in declarations outside the brief's scope
  (left unchanged): `hT` of the private `odd_fun_eq` (`Odd.lean`), of the private
  `odd_integer_shift`/`odd_period_shift` (`Product.lean`) and of the public `odd_zero` (retained by
  the record); `hξ` of a private lemma of `ThetaRecognition.lean` (line 1078); `μ` of
  `automorphic_vanishing` (retained by the record); `hx` of `weierstrass_lattice_congr` (retained by
  the record). A later hygiene pass could drop the private ones.

Model: Claude Opus 5.5 (reasoning effort low).

## Zero-context review 2026-10-29 of the amendment packet — notes (coordinator)

`/home/goblin/s6-notes/review/stage6-algebra-K8-amend-FABLE-REVIEW.md`: MERGEABLE, no blocking finding; five
optional hygiene items deferred to the next K8 pass: private `inv_im_pos` (`Modular.lean:52`) dead after the
`hT` drop; dead `have hreg` in `weierstrass_rows` (`WeierstrassDegeneration.lean:256`); dead `have hxL/hxl` in
the private `unitWeierstrass_periodic` (`ThetaRecognition.lean:1674–1680`, its `hx` then droppable); `have
hM0` in `Osgood.lean:92` without explicit use; and the −4 closure narrative above is corrected by the review:
sphere copies −2, `inv_im_pos` −1, the `odd_zero` and row-bound pairs are swaps (Product's `odd_simple_zero`
is outside the closure), plus one Mathlib leaf. §6 (no decision): the records still freeze three unused
binders (`odd_zero`'s `hT`, `automorphic_vanishing`'s `μ`, `weierstrass_lattice_congr`'s `hx`) — one ledger
amendment, −15 lines; N32 could use `nativeDerivativeRatio` directly.

## Hygiene packet 2026-10-30

Seat `seat/stage6-algebra-K8-hygiene`, base `7effc956`. Brief
`/home/goblin/seats/briefs/stage6-algebra-K8-hygiene.md`. Contract: ledger SHA-256 `215b6988…eccb`
(verified at start; textbook `a61d3ddc…`, decomposition `6baebb95…`, GO "Re-freeze of the 2026-10-30
hygiene amendment"), worklist the author receipt `ALGEBRA_K8_HYGIENE_AMENDMENT_RECEIPT.md` §4 and the
GO's §3. The prepared patch (`299e188d…`) was checked (`git apply --check` passes) and its hunks were
applied by item, not as one commit.

### Items

| Item | Commit | Change |
|---|---|---|
| 1 | `6d87e044` | three public binder drops; calls `Product.lean:540`, `Modular.lean:117` updated; the docstring of `automorphic_vanishing` no longer names the removed `μ` |
| 2 | `1b0bc98d` | N32: `derivativeRatio := nativeDerivativeRatio`, `derivativeRatio_exists` witnessed by `differentialRatio_spec`, private `derivativeRatio_eq := rfl` (still consumed by `auxiliary_eq`); the two `choose_spec` projections replaced by `ComplexGeometry.differentialRatio_spec …` |
| 3a | `b9ca3322` | dead `have`s `hM0` (`Osgood.lean`), `hreg` (`weierstrass_rows`), `hxL`/`hxl` (`unitWeierstrass_periodic`); that lemma's private `hx` binder dropped with its docstring corrected, calls updated (three), the generator-law local `hx` and the shifted-lattice argument removed; `converted_weierstrass`'s live `hx` kept; private `JacobiTheta.inv_im_pos` moved verbatim (declaration bytes SHA-256 `589e31e6…f5a1`, as archived) to `Unused/Analysis/SpecialFunctions/JacobiTheta/Modular.lean`, registered in `Unused.lean` only |
| 3b | `971094b0` | the brief's further private binders: `hT` of `odd_fun_eq` (`Odd.lean`, two calls), of `odd_integer_shift` and `odd_period_shift` (`Product.lean`, one call each); `hξ` of `weight_two_order_at` (two calls) |
| 4 | this commit | this section; `PROGRESS.md` |

Item 3b is the brief's list; the GO's §3 had left these four private warnings outside the amendment.
It is a separate commit and touches no public statement, so it can be dropped on its own.

### Signatures (old → new)

| Declaration | Old | New |
|---|---|---|
| `JacobiTheta.odd_zero` | `(T : ℂ) (hT : 0 < T.im) : odd 0 T = 0` | `(T : ℂ) : odd 0 T = 0` |
| `ComplexGeometry.automorphic_vanishing` | `… (hW : …) (μ : Γ → X → ℂ) (F : ℂ → ℂ) …` | `… (hW : …) (F : ℂ → ℂ) …` (rest unchanged) |
| `Elliptic.weierstrass_lattice_congr` | `(L M : PeriodPair) (h : L.lattice = M.lattice) (x : ℂ) (hx : x ∉ L.lattice) : L.weierstrassP x = M.weierstrassP x` | `(L M : PeriodPair) (h : L.lattice = M.lattice) (x : ℂ) : L.weierstrassP x = M.weierstrassP x` |
| `derivativeRatio` (definition body) | `Classical.choose derivativeRatio_exists` | `nativeDerivativeRatio` |
| private `unitWeierstrass_periodic` | `(x T : ℂ) (hT : T.im ≠ 0) (hx : x ∉ JacobiTheta.unitLattice T) (m n : ℤ)` | `(x T : ℂ) (hT : T.im ≠ 0) (m n : ℤ)` |
| private `odd_fun_eq`, `odd_integer_shift`, `odd_period_shift` | `(T : ℂ) (hT : 0 < T.im) …` | `(T : ℂ) …` |
| private `weight_two_order_at` | `… (ξ : ℂ) (hξ : ξ ≠ 0) …` | `… (ξ : ℂ) …` |

A whitespace-normalized comparison of the source with the ledger blocks: `odd_zero`,
`automorphic_vanishing`, `weierstrass_lattice_congr`, `derivativeRatio`, `auxiliary`,
`derivativeRatio_exists`, `auxiliary_holomorphic`, `auxiliary_generator_laws`, `auxiliary_divisor`
all identical.

### Line counts (`git diff --numstat 7effc956 HEAD`, `.lean`)

`ThetaRecognition.lean` +13/−27, `Osgood.lean` −1, `WeierstrassDegeneration.lean` −2,
`WeierstrassVariation.lean` +1/−1, `Modular.lean` +1/−5, `Odd.lean` +3/−3, `Product.lean` +6/−6,
`AutomorphicVanishing.lean` +1/−2: the active files shrink by **22 lines** (as the receipt measured;
item 3b is line-neutral). The archive is 29 lines (copyright header and module docstring in the
`Unused/` style, longer than the patch's 17-line stub) plus one root import.

### Returns

None. Every binder drop compiles; no ledger record was found wrong.

### Checks (head after this commit)

- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1` →
  `Build completed successfully (10191 jobs).`; axiom lines 9586 × `[propext, Classical.choice,
  Quot.sound]`, 266 × `[propext, Quot.sound]`, 57 × `[propext]`, 5 × `[Quot.sound]`, 45 × no axioms;
  0 `sorryAx`.
- chain `lake.sh build Solution S6Shortcuts S6 Challenge` → `Build completed successfully (9763 jobs).`;
  only `sorry` warning the sanctioned `Challenge.lean:42:8`.
- `python3 scripts/lib_stock_census.py --check` → `ratchet PASS: 38 <= baseline 1648`.
- isolation (`.lean` files): Lib → Shared/Hopf/Center/W4W1/Unused 0, Shared → Hopf/Center 0,
  Center → Hopf 0, `Unused` imported only by `Unused.lean` and `Unused/`; no
  `sorry`/`axiom`/`opaque`/`native_decide`/`admit` in added lines; no edits under `Hopf/`, `Shared/`;
  `git diff --check 7effc956 HEAD` clean.
- closure (`scripts/closure_count.lean`, prefixes `Hopf` / `Shared.Proof.LCP`):
  `Center.Native.mathoverflow_1973_of_native` → 103200, 0 / 0 (unchanged);
  `selected_marked_period_receipt` → 86745, 0 / 0 (86747 before); `period_function_interface` →
  82221, 0 / 0 (82223 before). The −2 in both is `derivativeRatio_exists` (formerly reached through
  `Classical.choose` in the body of `derivativeRatio`) and the private `derivativeRatio_eq` (now
  `rfl`, so the `simp only` of `auxiliary_eq` uses it definitionally and its proof term no longer
  mentions it); both checked absent by a membership query with the same traversal.
  `differentialRatio_exists_unique` stays in the closures through other uses. The removed private
  binders change types only.

Model: Claude Opus 5.5 (reasoning effort low).
