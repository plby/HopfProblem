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

## Next (in this order)
- N47 keystone (`allDegreeComparison_zero_value`) and the degree-zero naturality, then the rest
  of N47 (under the proposed instances), N48, the rest of B32.
- N26 (`Lib/Geometry/Toric/A2/PositivePart.lean`, 21 outputs, all dependencies available) is the
  only other node ready without N07/N47.
- Then the deferred N07 and the homology half: N08–N21, N26–N31, N33–N36, N38, N39 (CF2),
  then N49–N52.

## Deferred (not returned)
- N07 (B07): PARTIAL — `Lib/Geometry/Toric/A2/Surface.lean` (commit titled 'projective spaces,
  blowup transitions and boundary data of the marked divisor') holds 14 of the 41 outputs:
  `CP`, `topologyCP`, `BlowupThree`, `blowupTransition`, `blowupTransitionInv`,
  `blowupTransition_inverse`, `boundaryRay`, `boundaryCurve`, `surfaceCharacter`,
  `boundaryCharacter`, `C2`, `projectiveNorth`, `projectiveSouth`, `projectiveNorthSouth`.
  Not yet done (27): `surfaceBlowupHomeo`, `boundaryParam`, `surfaceBlowupHomeo_torus`,
  `squareProjectiveLine` (needs the nonvanishing of `![…, 1 - max …]` and continuity into the
  coinduced topology), `projectiveLineClass` (the pushed fundamental square chain is a cycle:
  the boundary of the square maps to `[1:0]`), `genericLinePoint`, `genericLineBlowup`,
  `lineParam`, `lineClass`, `boundaryFundamentalClass`, `surfaceGenerator`,
  `boundaryParam_character`, the six chart/manifold instances (`surfaceComplexCharts`,
  `surfaceComplexManifold`, `projectiveLineComplexCharts`, `projectiveLineComplexManifold`,
  `capComplexCharts`, `capComplexManifold`), `surfaceMonomialChart` (+ `_value`, `_atlas`),
  `projectiveLineCharts_standard`, `boundaryCurveMap`, `HolomorphicEmbedding` (must come after
  the chart instances: its signature uses them), `boundaryCurve_holomorphic`,
  `lineParam_holomorphic`, `capCharts_monomial`. No mathematical or interface obstacle found;
  the remaining outputs are the blowup atlas and the analytic structures. All nodes depending
  on N07 wait.
- N26 (B26): not started; 21 outputs (manifold-with-corners structure on the positive part and
  an inward corner field); its ledger imports `Collapse` and `PolarSurface` do not exist yet
  (N11, N10), only `Model` does.

## Returns to Stage 5 / Stage 1–3
- Proposed (not yet acknowledged): N47, hypothesis conservation (`[T2Space X] [T1Space Y]`
  missing on four signatures); details in the receipt's B47 entry.

## Notes for a different model
- Legacy headers (no `module`), scope block of the ledger at the top of every new file.
- `Lib.lean` and `Center.lean` list every new module.
- `coordinateShrink` (N22) must stay locally irreducible in composition lemmas, else the
  unifier times out.
- `positivity` cannot use hypotheses: give explicit `div_pos`/`linarith` proofs for `ε`.
