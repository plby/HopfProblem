# Cusp fibre — Stage 6 progress (resume file)

Stage 6 of the frozen cusp-fibre Challenge: ledger
`/home/goblin/s6-notes/S6-W1-W4/CENTER_NATIVE_CUSP_FIBRE_LEDGER.md`
(SHA-256 `74151c7237587528aa633966adfba9e13713596082b989e8f5e07aa6d833b118`), 52 boundaries
B01–B52 = nodes N01–N52; receipt `Center/reports/native/CUSP-FIBRE-STAGE6.md` (per boundary:
file, outputs, focused check, axioms, commit). Branch `seat/stage6-cusp-fibre` from
`center/native @ 2bef9476`. Every committed state is green for the modules named below; the
earlier conditional modules of this directory (`Invariants`, `BranchRows`, `Divisor`,
`Topology`, `Specialization`, `Stalk`) are unchanged; CF1/CF2 in `PLACEHOLDERS.md` stay
registered until N46 and N39 are proved.

How to resume: read the ChallengeNode record of the next node id below (grep `### Nxx` in
the ledger; read only that record), write its signatures verbatim into the recorded
destination file, prove them, `lake.sh build <module>`, `#print axioms` of every output,
commit, update this file and the receipt.

## Continuation: seat `stage6-cusp-stalk-2` (2026-11-09T00:50+01:00, Claude Opus 5.5, effort high)

Branch `seat/stage6-cusp-stalk-2` from `seat/stage6-cusp-stalk @ 15ae98ff`; ledger verified at
`e09db2a4…` on start; during the seat the N50 placement amendment was frozen GO (ledger now
`a342ef0d4f3191ee3755bebb8157b001fc3e9032b17dfab234f44ba0fa80e2ba`, review section "Final GO
2026-11-09 - N50 placement after C1-C5").  Probe generator reused; probes and logs in
`/home/goblin/.claude/jobs/06995e68/tmp/stage6-cusp-stalk-2/probe/`.

### Done
- B52 (N52 complete, 12/12) in `Center/Native/CuspFibre/NearbyUnit.lean`, with the helper modules
  `Center/Native/CuspFibre/NearbyChart.lean` (the base map `discBase`, the chart `cuspChart` of the
  native family over the punctured disc of radius 1/2 by the model family) and
  `Center/Native/CuspFibre/NearbySections.lean` (native sector evaluations and sections, local
  constancy, overlaps, sections over the image of the punctured disc), and the FREE helper
  `Lib/CategoryTheory/Sites/Leray/FibreStalkEvaluation/BaseChart.lean` (`singularSection`,
  `BaseChart` with preimage/fibre homeomorphisms and transported cofinal retractions,
  `canonicalFibreEvaluation_point_congr`).  Commits 17199018, 23423504, 9d730829, 0e0b03ba.
  Visibility edits (no statement changed): `monodromy_eq`, `invariantsTransfer`
  (`IntegralSpecialization.lean`) and `nativeCapEquiv_marking` (`Collapse.lean`) are no longer
  private.
- N50 `nearbyUnit_eq_specialization` (the returned output, now placed by the amendment) in the new
  file `Center/Native/CuspFibre/ModelNearbyUnit.lean`; N50 now 9/9.  Commit 47e06836.

### Next
- Nothing of this brief remains.  Receipt: section "Continuation: seat `stage6-cusp-stalk-2`" of
  `Center/reports/native/CUSP-FIBRE-STAGE6.md`.

## Continuation: seat `stage6-cusp-stalk` (2026-11-08T23:01+01:00, Claude Opus 5.5, effort high)

Branch `seat/stage6-cusp-stalk` from `seat/stage6-cone-sheaf-naturality @ c0242c33`; ledger
`e09db2a4ca5ff523de782137cc1469cd1e04534922cbafa27a229231f126a385` (verified). Scope: N32 (rest),
N47, N48, N49, N50, N52, in this order. Signature probe generator:
`/home/goblin/.claude/jobs/06995e68/tmp/stage6-cusp-stalk/probe/gen.py <node> <module>` (builds
`example : ∀ binders, type := @name` and `rfl` checks of verbatim definition bodies from the
census record extracts).

### Done
- B32 (N32 complete, 16/16): `sectorLocalSystemIso`, `sectorLocalSystemIso_stalk`,
  `sectorStalkEvaluation_overlap` in `Lib/Geometry/Toric/A2/LocalSystem.lean` (commit titled
  "prove the sector local system and its circuit monodromy").  FREE helpers:
  `Lib/CategoryTheory/Abelian/Injective/ExtZeroHom.lean` (Ext⁰ = Hom normalization),
  `Lib/Topology/Sheaves/SingularCochainSheaf/ZeroComparison.lean` (degree-zero comparison is the
  value-cocycle map; the two Ext⁰ normalizations agree),
  `Lib/CategoryTheory/Sites/Leray/FibreStalkEvaluation/CofinalComparison.lean` (stalkToFibre on
  germs through singular cohomology, bijectivity under cofinal data / cofinal retractions, actual
  sections representing germs), `Lib/Topology/Homotopy/LocallyContractibleConnected.lean`
  (verbatim move of `locallyConnectedSpace_of_locallyContractible` out of `CofinalSingular`).
  Commit 3ac7cb91.
- B47 (N47 complete, 10/10): `allDegreeComparison_zero_value`, `cofinalEvaluation_existsUnique`,
  `canonicalFibreEvaluation`, `canonicalFibreEvaluation_isIso`,
  `canonicalFibreEvaluation_singular_germ`, `canonicalFibreEvaluation_closed` in
  `Lib/CategoryTheory/Sites/Leray/FibreStalkEvaluation/CofinalSingular.lean` (commit titled
  "prove the canonical stalk evaluation in every degree"); helper
  `stalkToFibre_cofinalSingularGerm`.  The earlier proposed T2/T1 return is moot: the re-frozen
  record carries `[T2Space X] [T1Space Y]`.

  Commit e6355a56.
- B48 (N48 complete, 5/5): `nativeDirectImage`, `nativeStalkEvaluation`, `nativeStalkEquivAll`,
  `nativeStalkEquivAll_evaluation`, `nativeStalkEquivAll_succ` in the new file
  `Center/Native/CuspFibre/StalkEvaluation.lean` (commit titled "identify the native cusp stalk
  in every degree"); instance `nativeStalkEvaluation_isIso`.

  Commit 224d11c0.
- Placement repair for N49 (commit titled "move the monodromy coordinates of the nearby torus
  to their library file"): N38's FREE outputs `torusExteriorCoordinates_zero`,
  `torusExteriorCoordinates_monodromy` and their helpers moved from
  `Center/Native/CuspFibre/IntegralSpecialization.lean` to the recorded N38 destination
  `Lib/Geometry/Toric/A2/IntegralSpecialization.lean`; edits: `value_pullback`,
  `evaluation_pointClass` no longer private (used by the remaining centre proofs); the two uses of
  `Center.Native.exteriorSquare_transpose`/`exteriorCube_transpose` cite the new FREE copies
  `LocalSystemMatrices.exteriorSquare_transpose`/`exteriorCube_transpose` (same statements).

  Commit 0ff8f78e.
- B49 (N49 complete, 13/13) in the new file `Lib/Geometry/Toric/A2/NearbySections.lean` (commit
  titled "compute the sections over the punctured disc and the nearby stalk"): two slit-disc
  sectors; values of sections are locally constant (a sector section of every class,
  `sectorSection`, plus germ comparison); upper half k = 0, lower half k = 1; gluing over the
  cover; coordinates through `torusExteriorCoordinates_monodromy`; nearby stalk by a compatible
  neighbourhood evaluation through discs of chosen radius.

  Commit ee1c577d.
- B50 (N50 partial, 8/9) in the new file `Lib/Geometry/Toric/A2/NearbyUnit.lean` (commit titled
  "identify the stalk at the central fibre"): `modelStalkCoordinates`, `modelPointFibreHomeo`,
  `modelPointFibreHomeo_val`, `modelCofinalRetractions`, `modelStalkEvaluation`,
  `modelStalkCoordinates_evaluation`, `fibreClassGerm`, `fibreClassGerm_evaluation`.  The ninth,
  `nearbyUnit_eq_specialization`, is returned (see below).

  Commit c4c40dd0.
- Receipt continuation and final checks: commits 2e6e12d9 and the following one.

### Next (fresh seat)
- B52 (N52, `Center/Native/CuspFibre/NearbyUnit.lean`, CHARGED, 0/12): plan in the receipt
  section "Not done (deferred for size, no obstacle found)" of
  `Center/reports/native/CUSP-FIBRE-STAGE6.md` (native family = model over `Φ`, `κ`; generic sector
  machinery or open base change; N51 for `nativeNearbyUnitIso`).  The model statement of the
  returned N50 output can be proved in that centre file (where `specializationIso` is visible).

### Returns (this seat)
- N50 `nearbyUnit_eq_specialization` (Stage 5, dependency placement): its statement names N38's
  `specializationIso`, which landed in `Center/Native/CuspFibre/IntegralSpecialization.lean`
  with a CHARGED import closure (collapse formula, `Center.Native.CuspFibre.Geometry`); the
  recorded FREE destination `Lib/Geometry/Toric/A2/NearbyUnit.lean` cannot import it.

### Next
- N49, N50, N52.

## Done (node ids, files, commits)
- N01 `Lib/Geometry/Toric/A2/Model.lean` — 1006a6f3
- N02 `Center/Native/CuspFibre/Geometry.lean` — 4779ffe8
- N03 `Lib/Geometry/Toric/A2/Marking.lean` — 036f17e1
- N04 `Center/Native/CuspFibre/Geometry.lean` — 42a32c91
- N05 `Lib/Geometry/Toric/A2/LocalTopology.lean` — f9151dcb
- N06 `Center/Native/CuspFibre/Geometry.lean` — a0a38a94
- N23 `Lib/Topology/Homotopy/LocalCollapse/Retraction.lean` — eab56752
- N22 `Lib/Topology/Homotopy/NormalCrossingCollapse.lean` — 20a3b62f
- N24 `Lib/Geometry/Toric/A2/Retraction.lean` — 311c7ad3
- N25 `Center/Native/CuspFibre/Geometry.lean` — 0ae8dc16
- N41 `Lib/Topology/Compactification/OnePoint/EndBasis.lean` — bfa93bb4
- N43 `Lib/Topology/Gluing/CompletePreimage.lean` — 7f71146d
- N40 `Center/Native/CuspFibre/Geometry.lean` — f431a421
- N42 `Center/Native/CuspFibre/Geometry.lean` — 4a12efc7
- N44 `Center/Native/CuspFibre/Geometry.lean` — cea90e3b
- N45 `Lib/Topology/Homotopy/CofinalRetraction.lean` — 385f1c6f
- N46 `Center/Native/CuspFibre/Retraction.lean` — 97787cd4; CF1 discharged (the commit titled 'construct the Clemens neighbourhoods of the native cusp')
- N37 `Lib/LinearAlgebra/ExteriorPower/RankFourShear.lean` — 600b1446
- N51 `Lib/Topology/Sheaves/OpenRestriction/SingletonComplement.lean` — (commit titled 'local sheaf isomorphism for a singleton complement')

Second seat (`stage6-cusp-fibre-2`, Claude Opus 5.5, branch `seat/stage6-cusp-fibre-2` from
`center/native @ 75930f3b`; ledger now `0cfc9b00…`, the re-frozen amendment of N47, GO):
- N07 `Lib/Geometry/Toric/A2/Surface.lean` (+ helper module `ChartTransition.lean`) — commits
  90a3a1c5 and the one titled 'parametrize the boundary curves and the generic line
  holomorphically'; all 41 outputs.
- N08 `Lib/Geometry/Toric/A2/Divisors.lean` — PARTIAL, 33 of 55 (commit titled 'record the
  numerical data of the blown-up plane and line bundle clutchings'); RETURN of
  `geometricIntersection_existsUnique` and its five consumers to Stage 1–3 (receipt, B08); the
  normal-bundle clutching block, `boundary_classes` and the canonical forms deferred.
- N09 `Lib/Geometry/Toric/A2/Normalization.lean` — PARTIAL, 27 of 30 (commit titled 'identify the
  normalization of the central fibre'); deferred: `branchRing_normalization`,
  `normalizationAnalyticChart`, `normalization_actual_integralClosure` (convergent power series).
- N10 `Lib/Geometry/Toric/A2/PolarSurface.lean` — all 11 outputs (commits 8cfabe7e and the one
  titled 'identify the positive part of the divisor with a disc').
- N11 `Lib/Geometry/Toric/A2/Collapse.lean` — all 12 outputs (commit titled 'construct the
  collapse of the nearby torus onto the central fibre').
- N12 `Lib/Geometry/Toric/A2/RelativePairs.lean` — PARTIAL, 38 of 39 (commits 146634d4,
  abd26dc7, and the one titled 'cone the polygon over its six edges'); deferred:
  `polygonChain_baseClass` (the class of the polygon in `H₂(T_B)` against `productTorusTopClass 2`).
- N13 `Lib/AlgebraicTopology/SingularHomology/RelativeSuspension.lean` — all 17 outputs (commit
  titled 'compute the relative homology of the cylinder over a compact space').
- N14 `Lib/AlgebraicTopology/SingularHomology/DiscProduct.lean` — PARTIAL, 12 of 15 (commit
  titled 'compute the relative homology of the square times a compact space'); deferred:
  `reducedSuspensionEquiv`, `reducedSuspension_natural`, `squareSuspension_reduced_composite`.
- N15 `Lib/Geometry/Toric/A2/DoubleHomology.lean` (+ helper module `ProjectiveLineHomology.lean`) —
  PARTIAL, 3 of 4 (commit titled 'compute the homology of the double curves'); deferred:
  `thetaHomologyCoordinates`.
- N16 `Lib/Geometry/Toric/A2/RelativeBoundary.lean` — all 6 outputs (commits 3df7159a and the one
  titled 'evaluate the relative homology of the central fibre on the polygon').
- N17 `Lib/Geometry/Toric/A2/CentralHomology.lean` — PARTIAL, 5 of 6 (commits 270896ab and the one
  titled 'identify the cohomology of the central fibre'); deferred: `baseClass_coordinates`
  (equivalent to N12's `polygonChain_baseClass`).
- N18 `Lib/AlgebraicTopology/SingularHomology/ComplexProjectivePlane.lean` — all 14 outputs (commit
  titled 'compute the homology of the projective plane').
- N19 `Lib/AlgebraicTopology/SingularHomology/PuncturedProjectivePlane.lean` — all 10 outputs (commit
  titled 'compute the homology of the projective plane minus three balls').
- N20 `Lib/Geometry/Toric/A2/SurfaceHomology.lean` — PARTIAL, 7 of 11 (commit titled 'compute the
  homology of the blown-up plane'); blocked (not deferred for size): `geometricDivisorClass_existsUnique`,
  `geometricDivisorClass`, `surfaceDivisorCohomology_geometric`, `canonicalDivisorCohomology_geometric`
  name N08's `intersectionForm`, which is under the B08 RETURN.
- N21 `Lib/Geometry/Toric/A2/BranchRows.lean` — PARTIAL, 23 of 36 (commit titled 'prove the exactness
  of the augmented simplex cochains and record the branch rows'); deferred: the sheaf morphisms
  `branchSheafDifference`, `branchSheafTriangle` and everything built on them (`branchSheafObject`,
  `branchSheafDifferential`, `branchSheafComplex`, `branchSheafComplex_stalk`, `branchSheafComplex_exact`,
  `doubleGlobalCoordinates`, `tripleGlobalCoordinates`, `branchZero_actual`, the two `_value` theorems)
  and `branchTwo_actual` (needs the classes of the three non-exceptional boundary curves in N20's basis).

Continuation of the second seat (fresh agent, Claude Fable 5.1, from 85e9d38a; trailer
`Co-Authored-By: Claude Fable 5.1 <noreply@anthropic.com>`):
- N33 `Lib/Geometry/Toric/A2/GraphWinding.lean` — PARTIAL, 4 of 5 (commit 2266d5fd); deferred:
  `theta_inclusion_period` (names N15's deferred `thetaHomologyCoordinates`).
- N34 `Lib/Geometry/Toric/A2/MixedCycles.lean` — PARTIAL, 3 of 4 (commit d62fe5ee);
  `angular_two_killed` proved by the homotopy `collapse_angularIncl_homotopic` (base point moved
  to the vertex `vertexPt 5`, torus-fixed); deferred: `mixedCycle_collapse` (the formula (12)).
- N35 `Lib/Geometry/Toric/A2/CollapseMatrix.lean` — PARTIAL, 4 of 5 (commit 772f2fd7); deferred:
  `collapseMatrix_formula` (needs `mixedCycle_collapse` and `baseClass_coordinates`).
- N36 `Lib/Geometry/Toric/A2/HomologySurjectivity.lean` — PARTIAL, 7 of 9 (commit ebf909c3):
  `collapse_degree_zero`, `collapse_degree_one`, the section `collapseHomologySection` in all
  degrees, `_three`, `_four`, `baseCrossAssembly`, `baseCrossProduct`; deferred:
  `collapseHomologySection_rightInverse`, `baseCrossProduct_relative`.
- N26 `Lib/Geometry/Toric/A2/PositivePart.lean` — PARTIAL, 18 of 21 (commit d2bf3adb):
  `positiveCap`, `Positive`, `positiveDepth`, `positive_compact`, `QuadrantModel`, the structure
  `InwardCornerField`; deferred: `positiveCharts`, `positive_smooth`, `positiveInwardField`
  (manifold-with-corners atlas of the positive part and the inward field).
- N27 `Lib/Geometry/Manifold/Collar/CornerLevel.lean` — PARTIAL, 17 of 19 (commit 7a0f02a9):
  `LevelCollar`, the structure `FirstHitCollar`; deferred: `positive_levelCollar`,
  `firstHitCollar_of_inward` (the boundary-hitting flow of P029).
- N28 `Lib/Geometry/Toric/A2/PolarFamily.lean` — PARTIAL, 9 of 10 (commit f48d0eff): the structure
  `PolarFamily`; deferred: `polarFamily` (needs `positive_levelCollar`).
- N29 `Lib/Geometry/Toric/A2/MarkedHomotopy.lean` — PARTIAL, 1 of 2 (commit ec67b254):
  `fibreIntoTube`; deferred: `collapse_marking_homotopic` (names `polarFamily.bound`).
- N30 `Center/Native/CuspFibre/Collapse.lean` — PARTIAL, 4 of 6 (commit 595c0976):
  `nativeCollapse`, `nativeCollapse_transport`, `nativeMarkingInto`, `nativeMarkingInto_val`;
  deferred: `native_marked_homotopy`, `native_marked_tube_homotopy` (transport of N29's homotopy).
- N31 `Lib/Geometry/Toric/A2/Specialization.lean` — PARTIAL, 2 of 4 (commit bbcf4950): `clemensToW`, `clemensToW_endpoint`;
  deferred: `specialization_eq_collapse` (names `polarFamily.bound`), `collapse_monodromy_fixed`.
- N38 `Lib/Geometry/Toric/A2/IntegralSpecialization.lean` — PARTIAL, 7 of 12 (commit 69ea9191):
  `torusHomologyExteriorCoordinates` (+ `_one`, `_two`, `_three`, `_four`), `torusExteriorCoordinates`,
  `torusExteriorCoordinates_evaluation`; deferred: `torusExteriorCoordinates_zero`,
  `torusExteriorCoordinates_monodromy`, `specializationIso`, `specializationIso_eq_pullback`,
  `specialization_dual_matrix`.
- N39 (CF2): not started; every output needs a deferred predecessor (`nativeDegreeTwoCollapse`
  needs `collapseMatrix_formula` (N35) for its `collapse_formula` field, `nativeSpecialization`
  needs `specializationIso` (N38)).
- Repair 908c7b0b: the B20 helper `shrinkFactor` of `SurfaceHomology.lean` clashed with N22's
  `shrinkFactor` when all of `Lib` is imported; renamed `collarShrinkFactor` (no statement changed).

Standard checks at 908c7b0b (continuation): `build Lib Shared Center Center.Proof.AxiomAudit W4W1`
9806 jobs green (Center audit 443 probes standard, no `sorryAx`); `build Solution S6Shortcuts S6
Challenge` 9560 jobs; `build Lib.AxiomAudit Shared.Proof.AxiomAudit` 9526 jobs, 4438 probes
standard; census `ratchet PASS: 38 <= baseline 1648`; isolation and forbidden-declaration greps
empty; closure count `108600 constants, 0 from modules with prefix Hopf`.

## In progress
- B32 (N32): `Lib/Geometry/Toric/A2/LocalSystem.lean`, green, 13 of 16 outputs (commits
  4c5b773d, d2bd600c, feba71bd, 72c4e498; helpers listed in the receipt). Missing:
  `sectorLocalSystemIso`, `sectorLocalSystemIso_stalk`, `sectorStalkEvaluation_overlap`.
  Plan: (1) show `sectorStalkEvaluation O t n` is an isomorphism — on `Cap → ℂ` the instances
  `T2Space Cap` (`cap_t2`) and `T1Space ℂ` exist, so `stalkToFibre_neighborhoodGerm`,
  `canonicalConstantEvaluation_eq_intrinsicConstantPullback`,
  `constantSheafCohomology_pullback_isIso_of_singular` (degrees `n+1`) and
  `derivedStalkEvaluation_isIso_of_local_lift_kill` apply; the cofinal neighbourhoods of `t`
  are small discs `V ⊂ O.domain` with `q⁻¹V ≅ V × F` (`sectorTrivialization`), retracting onto
  the fibre; degree 0 needs the degree-zero naturality (see N47). (2) local constancy of the
  evaluations in `t` along sections of `Rⁿq_*ℤ|_O` (the fibre inclusions at nearby `t` are
  homotopic inside `q⁻¹V ≅ V × F`), then `PrincipalCoverLocalSystem.Comparison` with the
  trivial cover, or a direct morphism into `TopCat.ConstantSheaf.sheaf`, and
  `TopCat.Presheaf.isIso_of_stalkFunctor_map_iso`. (3) the overlap formula from
  `marking_circuit_homotopic` (N03) and `invariant_degree_two`-style matrices.
- B47 (N47): `Lib/CategoryTheory/Sites/Leray/FibreStalkEvaluation/CofinalSingular.lean`, green,
  4 of 10 outputs (commit 9fc22fe3): `constantSheafZeroValue`, `singularOpenComparison`,
  `singularOpenComparison_value`, `cofinalSingularGerm`. A RETURN to Stage 5 is proposed in the
  receipt: the four `canonicalFibreEvaluation*`/`cofinalEvaluation_existsUnique` signatures
  lack `[T2Space X] [T1Space Y]` (present in `canonicalFibreEvaluation_closed`); every `Lib`
  stalk-to-fibre tool needs them. Independently of the return, the keystone lemma is the
  degree-zero value statement `allDegreeComparison_zero_value`; its chase through the
  construction of `allDegreeComparison X hLC 0 = constantSheafCohomologyIsoSingularZero`:
  (a) `a ↦ a.comp (mk₀ (R.i 0))` (`extZeroEquivKerPostcompG`), `R.i 0` is the augmentation
  `ℤ_X ⟶ sheaf X A 0` of `exactAugmentedComplex`; (b) `h0GlobalIso = H.equiv₀`, naturality
  `H.equiv₀_naturality` turns it into `augmentation.app ⊤ (H.equiv₀ a)`; (c)
  `resolutionGlobalComplexIso` is the identity on sections in degree 0 (check); (d) the
  inverse of `homologyMap (globalCochainComparison X A) 0`: the 0-cocycle `φ` with
  `globalCochainUnit X A 0 φ = augmentation.app ⊤ s`; (e) `zeroCochainEvaluate φ x` equals the
  germ value of `s` at `x` (`globalCochainUnit_germ`, `Augmentation.lean`,
  `DegreeZeroFunctions.lean`); (f) `H.equiv₀ a = extFunctorObjZeroIsoGlobalSections.hom.app _ a`
  (both evaluate the representing morphism on the generator; needs a lemma relating
  `extFunctorObjZeroIsoCoyoneda` to `Ext.addEquiv₀`). With (a)–(f), degree-zero naturality of
  `allDegreeComparison` under any pullback follows from `zeroCochainEvaluate_injective`.
  Then (with T1/T2) `cofinalEvaluation_existsUnique`: existence `E := stalkToFibre ≫
  (allDegreeComparison _ H.fibre_lc n).hom` using `stalkToFibre_neighborhoodGerm`,
  `canonicalConstantEvaluation_eq_intrinsicConstantPullback`,
  `constantSheafCohomologyIsoSingular_naturality` (degrees `n+1`) and the degree-zero
  naturality; uniqueness from `germ_bijective_of_cofinal_restriction` or
  `stalk_hom_ext_of_cofinal` with `H.cofinal`; `_isIso` from
  `canonicalConstantEvaluation_bijective_of_pullback_isIso` and
  `derivedStalkEvaluation_isIso_of_local_lift_kill`; `_closed` by uniqueness.

## Next (in this order; second seat)
- The path to CF2 does not use N08 by name: N09 (`Normalization.lean`; the outputs used later are
  `normalization`, `doubleLocus`, `D`, `doubleSphere`, `tripleP`, `tripleQ`), N10, N11, N12, …,
  N17, N26–N31, N32 (rest), N33–N36, N38, N39; N47 (amended), N48 when reached.
- State after B38: every boundary of the packet except B39, B48, B49, B50, B52 has a green module
  with its statable outputs; what remains is the deferred content listed per node above and in the
  receipt. The two chains that lead to CF2 (N39):
  (i) the collar chain `positiveCharts`/`positive_smooth`/`positiveInwardField` (N26) ⇒
  `firstHitCollar_of_inward`, `positive_levelCollar` (N27) ⇒ `polarFamily` (N28) ⇒
  `collapse_marking_homotopic` (N29) ⇒ `native_marked_homotopy`, `native_marked_tube_homotopy`
  (N30) and `specialization_eq_collapse`, `collapse_monodromy_fixed` (N31);
  (ii) the degree-two chain `mixedCycle_collapse` (N34) ⇒ `collapseMatrix_formula` (N35) ⇒
  `nativeDegreeTwoCollapse` (N39), together with `collapseHomologySection_rightInverse` and
  `baseCrossProduct_relative` (N36), `torusExteriorCoordinates_monodromy`, `_zero` and
  `specializationIso` (N38) ⇒ `nativeSpecialization` (N39).
  The sheaf side (rest of N32, N47, N48, N49, N50, N52) is independent of both chains except that
  N49/N50 name N38's `specializationIso`/`torusExteriorCoordinates` and N31's `clemensToW`
  (available).
- The deferred items that block the degree-two computation, in dependency order:
  `polygonChain_baseClass` (N12) ⇒ `baseClass_coordinates` (N17); `thetaHomologyCoordinates` (N15)
  ⇒ `theta_inclusion_period` (N33) ⇒ degree one of `collapseHomologySection_rightInverse` (N36);
  `mixedCycle_collapse` (N34) ⇒ `collapseMatrix_formula` (N35) ⇒ degree two of the same;
  `baseCrossProduct_relative` (N36) ⇒ degrees three and four.

## Next (first seat's plan, kept for reference)
- N47 keystone (`allDegreeComparison_zero_value`) and the degree-zero naturality, then the rest
  of N47 (under the proposed instances), N48, the rest of B32.
- N26 (`Lib/Geometry/Toric/A2/PositivePart.lean`, 21 outputs, all dependencies available) is the
  only other node ready without N07/N47.
- Then the deferred N07 and the homology half: N08–N21, N26–N31, N33–N36, N38, N39 (CF2),
  then N49–N52.

## Deferred (not returned)
- N26 (B26): partial (see above); the manifold-with-corners atlas `positiveCharts`,
  `positive_smooth` and `positiveInwardField` are open. N27 can be started: `LevelCollar`, the
  structure `FirstHitCollar` and `positive_levelCollar` only name `Positive`, `positiveDepth`,
  `QuadrantModel`, `InwardCornerField`; its `firstHitCollar_of_inward` is the flow of an inward
  field on a manifold with corners (Mathlib's integral curves exist only at interior points, so the
  field has to be extended across the boundary or the boundary faces handled by hand).

## Returns to Stage 5 / Stage 1–3
- Proposed (not yet acknowledged): N47, hypothesis conservation (`[T2Space X] [T1Space Y]`
  missing on four signatures); details in the receipt's B47 entry.

## Notes for a different model
- Legacy headers (no `module`), scope block of the ledger at the top of every new file.
- `Lib.lean` and `Center.lean` list every new module.
- `coordinateShrink` (N22) must stay locally irreducible in composition lemmas, else the
  unifier times out.
- `positivity` cannot use hypotheses: give explicit `div_pos`/`linarith` proofs for `ε`.
