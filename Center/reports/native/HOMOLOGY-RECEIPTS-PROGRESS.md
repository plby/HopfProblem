# Homology receipts Stage 6 — progress

Branch `seat/stage6-homology-receipts`, base `83efa81164fdc91a848c6bd41be0b10e0bdbfc8a` (center/native,
verified at start). center/native merged in three times: `1640da61` (Poincaré duality) as `70d734b3`,
`6b4a4c2e` (cusp-fibre stalk packet CF N32–N52, K9) as `ca7f1f9f`, and `f68e5459` (forward-page batch 8
`e450bc6c`, batch 9 partial) as `a511967b`. Current supplier base: center/native `f68e5459`.
Ledger `/home/goblin/s6-notes/S6-W1-W4/CENTER_NATIVE_HOMOLOGY_RECEIPTS_LEDGER.md`, SHA-256
`8890f1156a24d1ad23da5f63c4a40d7c35ed7f6ae630fe76f0cd3191c320c3e2` (verified at start,
2026-11-09T00:44+01:00). Signature skeletons (with `sorry`, never committed):
`/home/goblin/seats/align-homology-receipts-2/scratch/*_InterfaceCheck.lean.txt`.
Worklist: ledger §3, boundaries in the §3 `order`; one commit per boundary.

## Done (boundary, node, commit, file)
- H01 (N01): 427db512 — Center/Native/HomologyTopology.lean
- H02 (N01a): 48c4e73d — Center/Native/HomologyTopology.lean (helper `isConnected_fibre_zero`)
- H03 (N03): 941a49b1 — Lib/AlgebraicTopology/SingularHomology/SimplyConnectedCohomology.lean, Lib/Topology/Sheaves/SingularCochainSheaf/SimplyConnected.lean
- H04 (N04): 2912991d — Lib/Algebra/Homology/SpectralObject/FirstQuadrantTotal.lean
- H05 (N05): b5788cde — Lib/Algebra/Homology/DerivedCategory/KInjectiveCohomology.lean, Lib/CategoryTheory/Sites/Leray/ResolutionAbutment.lean
- H06 (N06): 0be68316 — Lib/Algebra/Homology/SpectralSequence/UnitFirstDifferential.lean (Theorem A)
- H07 (N07): de1747e9 — Lib/Algebra/Homology/SpectralSequence/ThreeColumnProducts.lean (Theorem B)
- H08 (N08): d0b6332a — Lib/AlgebraicTopology/SingularHomology/Orientation/DualityConsequences.lean (Theorem C)
- H09-N09aa (N09aa): 15b3026f — Center/Native/HomologyApplication.lean
- H09-N09aba (N09aba): 3a18e9fb — same (helpers `basePoint_zero_ne_one`, `cuspPoint_notMem_regularOpen`, `basePoint_notMem_regularOpen`)
- H09-N09ad (N09ad): 4353523b — same
- H09-N09ae (N09ae): 8354b10d — same
- H09-N09af (N09af): 323e1408 — same
- H09-N09ag (N09ag): 6d39613b — same
- H09-N09ah (N09ah): d9401f11 — same
- H09-N09aha (N09aha): bf330fe1 — same
- H09-N09aj (N09aj): ee040c6e — same
- H09-N09ak (N09ak): dcedbbca — same; Lib/Geometry/Complex/Surface/Covering.lean: `prependAction` made public, new wrapper `RiemannSurface.isQuotientCoveringMap_pathCoverProjection`
- H09-N09al (N09al): 0dd73413 — same
- H09-N09ala (N09ala): af7ea33c — same
- H09-N09alb (N09alb): da18575d — same
- H09-N09an (N09an): e40e6867 — same
- H09-N09aq (N09aq): 40f33ec4 — same
- H09-N09as (N09as): 3dd2c075 — Lib/Topology/Sheaves/PrincipalCoverLocalSystem/Comparison.lean
- H19 (N22): 55ec14f7 — Center/Native/HomologyReceipts.lean
- H23 (N24): 2621da18 — Lib/AlgebraicTopology/SingularHomology/Orientation/DualityConsequences.lean
- H25 (N24b): 186b458f — Center/Native/HomologyReceipts.lean

## In progress
- nothing; every boundary whose suppliers are on this branch is committed.

## Next (for a continuation seat)
- As suppliers land on center/native: merge center/native into this branch (`git merge --no-ff`),
  rebuild, then continue in §3 order with the first waiting boundary below (H09-N09abb once
  FP N09 lands; H09-N09ai/ao once FP N12 lands; …). The fragments of
  `Center/Native/HomologyApplication.lean` and `Center/Native/HomologyReceipts.lean` are plain
  sections appended per node; the skeleton files above give the recorded signatures.
- H26 (N25) and H27 (N26, the final `closedCenter_homologyReceipts`) come last; then add the
  Placeholders-free endpoint wrapper and run the closure counts (brief).

## Blocked (supplier waits; supplier boundaries not complete on this branch at `a511967b`)
Missing or incomplete supplier boundaries: forward-page FP N09 (4/6 outputs missing), N09b, N09c
(2/6 missing), N09d (1/5 missing), N10 (5/6 missing), N10a, N10b, N11, N11a, N12 (9/10 missing),
N21b, N23, N23a, N23b, N23c, N23d, N23e, N25b. Landed since the start and no longer waits:
PD N21 (P-1), CF N48, CF N52, FP N03e, N04, N04a, N05a. No boundary became ready through them alone:
each remaining boundary also waits on an FP node above. Per boundary (computed at `a511967b`):
- H09-N09abb: waiting on supplier Stage 6 (FP:N09); direct FP:N09; via —
- H09-N09ab: waiting on supplier Stage 6 (FP:N09); direct FP:N09; via H09-N09abb
- H09-N09ac: waiting on supplier Stage 6 (FP:N09); direct FP:N09; via H09-N09ab
- H09-N09ai: waiting on supplier Stage 6 (FP:N12); direct FP:N12; via —
- H09-N09ao: waiting on supplier Stage 6 (FP:N12); direct FP:N12; via —
- H09-N09ap: waiting on supplier Stage 6 (FP:N12); direct FP:N12; via H09-N09ao
- H09-N09ar: waiting on supplier Stage 6 (FP:N12); direct —; via H09-N09ai
- H09-N09at: waiting on supplier Stage 6 (FP:N12); direct —; via H09-N09ar
- H09-N09au: waiting on supplier Stage 6 (FP:N12); direct —; via H09-N09at
- H09-N09av: waiting on supplier Stage 6 (FP:N12); direct —; via H09-N09at
- H09-N09aw: waiting on supplier Stage 6 (FP:N12); direct —; via H09-N09ao
- H09-N09ax: waiting on supplier Stage 6 (FP:N12); direct FP:N12; via H09-N09ai, H09-N09ao, H09-N09ap, H09-N09at, H09-N09av, H09-N09aw
- H09-N09ay: waiting on supplier Stage 6 (FP:N12); direct FP:N12; via H09-N09ao, H09-N09at, H09-N09au, H09-N09av, H09-N09ax
- H09-N09az: waiting on supplier Stage 6 (FP:N12); direct FP:N12; via H09-N09ao, H09-N09ap, H09-N09at, H09-N09ax
- H09-N09aaa: waiting on supplier Stage 6 (FP:N12); direct FP:N12; via H09-N09ai, H09-N09ao, H09-N09ap, H09-N09ar, H09-N09at, H09-N09aw
- H10: waiting on supplier Stage 6 (FP:N10, FP:N12); direct FP:N10; via H09-N09at, H09-N09ay
- H11: waiting on supplier Stage 6 (FP:N10, FP:N12); direct FP:N10; via H09-N09at, H09-N09ay
- H12: waiting on supplier Stage 6 (FP:N10, FP:N12); direct —; via H10, H11
- H13: waiting on supplier Stage 6 (FP:N10, FP:N10b, FP:N12); direct FP:N10, FP:N10b; via H10, H11
- H14: waiting on supplier Stage 6 (FP:N10, FP:N11, FP:N12); direct FP:N11; via H10, H11, H12
- H16: waiting on supplier Stage 6 (FP:N10, FP:N12); direct —; via H09-N09aaa, H09-N09ap, H09-N09at, H09-N09az, H10, H11, H12
- H15: waiting on supplier Stage 6 (FP:N09, FP:N10, FP:N10b, FP:N11, FP:N11a, FP:N12, FP:N23); direct FP:N11, FP:N11a, FP:N23; via H09-N09ab, H09-N09ac, H09-N09at, H09-N09av, H12, H13, H14
- H17: waiting on supplier Stage 6 (FP:N12, FP:N23); direct FP:N23; via H09-N09at, H09-N09av
- H18: waiting on supplier Stage 6 (FP:N09, FP:N10, FP:N10b, FP:N11, FP:N11a, FP:N12, FP:N21b, FP:N23); direct FP:N21b, FP:N23; via H12, H13, H15, H17
- H20: waiting on supplier Stage 6 (FP:N09, FP:N10, FP:N10b, FP:N11, FP:N11a, FP:N12, FP:N21b, FP:N23, FP:N25b); direct FP:N10b, FP:N25b; via H12, H13, H14, H15, H16, H17, H18
- H24: waiting on supplier Stage 6 (FP:N09, FP:N10, FP:N10b, FP:N11, FP:N11a, FP:N12, FP:N21b, FP:N23, FP:N25b); direct —; via H20
- H26: waiting on supplier Stage 6 (FP:N09, FP:N10, FP:N10b, FP:N11, FP:N11a, FP:N12, FP:N21b, FP:N23, FP:N25b); direct —; via H24
- H27: waiting on supplier Stage 6 (FP:N09, FP:N10, FP:N10b, FP:N11, FP:N11a, FP:N12, FP:N21b, FP:N23, FP:N25b); direct —; via H26
No boundary was returned to Stage 5 or Stages 1–3.

## Notes
- The recorded preludes carry `set_option maxHeartbeats 4000000`; the seat rules forbid
  `maxHeartbeats` in committed files, so it is omitted (no declaration needs it).
- Universe-parameter order is part of the certificate: where a file's `universe` line differs
  from the recorded `universe u v w uF uG`, the new declarations sit in a reopened namespace with
  the recorded universe line (N05 in KInjectiveCohomology.lean, N09as in Comparison.lean).
- Type certificates were compared with `#check` (pp.universes, pp.proofs) against every recorded
  `destination_type_certificate`, modulo auxiliary `_proof_N` names and `Bool.true`/`true`.
- N09aba: `set_option linter.unusedVariables false in` for the recorded subtype binder `s`.
- N09aj, N24b: the class-valued definitions carry `@[instance_reducible]` (Lean's reducibility
  warning); N09aq likewise.
- N09ak needed the path-cover principal-covering theorem, private in
  `Lib/Geometry/Complex/Surface/Covering.lean`; `prependAction` was made public and a public
  wrapper `RiemannSurface.isQuotientCoveringMap_pathCoverProjection` added (no proof term changed).

## Parabolic finite-cover data — 2026-11-09T08:48:44+01:00

Seat `stage6-homology-parabolic`, branch `seat/stage6-homology-parabolic`, base
`647e3d29` (seat/stage6-parabolic-criterion: center/native `124e5180` + the landed FREE
criterion). Records HR N09aab, N09aac, N09aaa, N18b, N19 (H16). Ledger hashes seen at start:
HR `d431480ff4bc3ffa935eebfe91c27e9a2c605028c7fbee1ba503a71d16c18d2c` (transient mid-amendment state),
FP `2df8bf9560b5cb817466d963305116b79fa23c58cba253bdff98d094302b78ff` (the brief's GO hashes
`c1499f23…`/`dbce6872…` are superseded by the fixed-cut amendment in progress; the records
N09aab/N09aac/N09aaa/N18b/N19 were read in the current files).
Of the first pass's N12-group waits this seat owns H09-N09aaa (now N09aab/N09aac/N09aaa) and H16.

- Done: H09-N09aab — `nativeFiniteCoordinate`, `nativeTwoOpenParabolicGeometry`,
  `nativeTwoOpenParabolicGeometry_piece`, `nativeTwoOpenParabolicGeometry_points`
  (Center/Native/HomologyApplication.lean; private helpers for the square charts, the chart at
  the cusp in `ℂ ∪ {∞}`, the radial sectors at the cone points and the main sectors at the cusp).
- Done: H09-N09aac — `nativeParabolicOneCoordinate`, `nativeParabolicTwoCoordinate`,
  `nativeParabolicOneAction`, `nativeParabolicTwoAction`, `nativeTwoOpenParabolicCoefficients`,
  `nativeParabolicOneAction_matrix`, `nativeParabolicTwoAction_matrix` (same file). Proof route
  and the textbook gap it exposes (the natural gauge gives `1, S₁⁻¹, (S₁S₂)⁻¹`; the recorded
  `1, S₁, S₁S₂` follow by the integral reflection `J`) are in HOMOLOGY-RECEIPTS-STAGE6.md.
- Done: H09-N09aaa — `nativeParabolicFiniteCoverData` (same file).
- Done: N18b registration — the 28 recorded supplier declarations (+3 structure extras; 31 probes) (criterion, `TwoOpenParabolicData` with
  constructor/projections, the retained algebra and marking geometry) probed in
  Center/Proof/AxiomAudit.lean (import of `Lib.Topology.Sheaves.Cohomology.Parabolic` added);
  criterion and constructor signatures checked against the record. No implementation moved.
- Waiting: H16 (N19) on N13a/N14a/N15 (boundaries H10–H12): the full quotient suppliers `hmono`,
  `N04c`, `N04d`, `N05a` at ℓ = 0 are not on this branch; `projectionTopology_zero` is.
- Final gate at `c97cf035`: all green (see HOMOLOGY-RECEIPTS-STAGE6.md, section "Parabolic
  finite-cover data"). Returned for ratification: textbook P018r step (reflection `J`), see receipt.
- Next (continuation seat): H16 once N13a/N14a/N15 land — the checked assembly is in the receipt.

## Parabolic rework — 2026-11-09T11:53:00+01:00

Seat `stage6-parabolic-rework` (Claude Opus 5.5, high), branch `seat/stage6-parabolic-rework`,
base `center/native` `5bed51636`. Amendment "parabolic data fields; piece swap; P018r"
(receipt `~/s6-notes/S6-W1-W4/PARABOLIC_FIELDS_AMENDMENT_RECEIPT.md`). Ledgers verified at start:
HR `b0dc61ab…` (= GO); FP live file `a1b9be38…` (a transient mid-edit state of the consumer-sync amendment, later frozen as 503fdca5…) is a later consumer-sync candidate that does
not touch N12c — the reviewed GO bytes `d4019b4c…` are its `.before.sync` copy, N12c identical.

- Done: (1) FP N12c field drop — `dac6fe95` (15 fields, docstrings, 15 Lib audit probe pairs,
  the 15 native assignments).
- Done: (2)+(3) HR N09aab + N09aac — `a32c32ec` (one commit: the public coefficient type names the
  public geometry). Private `upperTwoOpenParabolicGeometry`; public geometry piece `s` = upper
  piece `1 - s`; coefficients by `coverCoefficients` with `directLift`, `![1, a₁, a₁ * a₂]`.
- Done: Unused moves — `70e30546` (35 private declarations incl. the J route and the eight dead
  helpers → `Unused/Center/Native/HomologyApplication.lean`, `open private` for live helpers).
- Done: (5) registration + polish — Lib audit in `dac6fe95` (Center audit needs no change);
  `2b4ec6bb` (`respectTransparency` scoped to six declarations; `sections_injective` → Unused).
- Done: (4) HR N09aaa — body unchanged, re-elaborated; no commit needed.
- Done: final gate at `2b4ec6bb` (10339 / 9854 jobs, census PASS 38 <= 1648, closure 118944 / 0);
  receipt "Parabolic rework" in HOMOLOGY-RECEIPTS-STAGE6.md.
- Open (coordinator): the square charts keep their consumer (`smallDisc`, `smallDisc_cofinal`,
  `sector_cover`); P018q defers their plane-square rewrite (≈450–600 lines), not commissioned here.
## Continuation — 2026-11-09T10:12:21+01:00
Seat `stage6-homology-continuation`, branch `seat/stage6-homology-continuation`, base `9ae5d0c6`
(verified at start). HR ledger SHA-256 seen at start:
`f1ba0feda825d766512a97f2db2765e695e7e853a750a1c08252835f80afa156` (fixed-cut re-freeze candidate;
the records N09ai–N09az, N10–N13, N19 were read in it). Textbook SHA-256 seen:
`62da18d9321ec3b4bcedea257beb23d37ef4a021ea287bc29ec06f02001ab6ea`.
Worklist (§3 order, restricted to boundaries with suppliers at HEAD): H09-N09ai, ao, ap, ar, at, au,
av, aw, ax, ay, az, H10, H11, H12, H13, H16.
- Done: H09-N09ai — `nativeParabolicEndpoint_puncture` (7757c923).
- Done: H09-N09ao — `nativeThreePunctureMarking` (4f203f01): the geometry discs/charts of
  N09aab, the K7 positive meridian witnesses transported by the coarse coordinate (private
  `PeripheralWitness`), annulus points on the witness circles, `cᵢ` = minus the winding number
  (bijective: `Dᵢ ∩ B°` is homeomorphic to the punctured plane by the chart, so its `π₁` is cyclic,
  and the witness circle winds once).
- Done: H09-N09ap — `nativeParabolicMonodromy_eq` (f659bb13): reduced along the base
  homeomorphism (`deckMonodromyHom_homeomorph_comp`) to the path cover, whose monodromy from the
  base point ends at the path class; for this the private `monodromy_base` of
  Lib/Geometry/Complex/Surface/Covering.lean is exposed by the public wrapper
  `RiemannSurface.pathCover_monodromy_base` (no proof term there changes) (f659bb13).
- Done: H09-N09ar — `nativeParabolicCoefficientAction_eq` (cedfac2e; `rfl`).
- Done: H09-N09at — `nativeParabolicComparisonData`, `nativeParabolicSheafIso` (8a8f1bde): the landed
  regular comparison data pulled back along `q` (landed `StalkComparisonData.pullback`), then
  `hom_isIso` with the landed stalk isomorphisms at `q(v)`.
- Done: H09-N09au — `nativeParabolicSheafIso_stalk` (3c5e2935): the landed
  `stalkFunctorMap_comp_stalkEvaluation` for the pulled-back data.
- Done: H09-N09av — `nativeParabolicSheafIso_restrict` (6d977e07): naturality.
- Done: H09-N09aw — `nativeParabolicPuncturePoints` (9c8e6ac4).
- Done: H09-N09ax — `nativePunctureOpen`, `nativePunctureFixed`, `nativePunctureLift`,
  `nativeParabolicPunctureEvaluation` (ebbfea5f): `ν` = `ε` followed by the landed
  `CyclicComponentData.sectionsEquiv` (import of `Lib.Topology.Sheaves.PrincipalCoverLocalSystem.CyclicComponentSections`
  added); the stabilizer of the component of `vᵢ` is `⟨wᵢ⟩` by the landed local-monodromy criterion,
  conjugation of deck elements (`deck_conj`), N09ap and the marking equation.
- Done: H09-N09ay — `nativeRadialDisc`, `nativeRadialDisc_le`, `nativeRadialDisc_point_mem`,
  `nativePunctureTransportLift`, `nativeParabolicPunctureStalkEvaluation` (+ `_germ`),
  `nativeParabolicPunctureUnit_square` (f6dcca5a). Radial discs `‖χᵢ‖ < ρ` of the N09aab charts
  (cofinal); each `D_ρ ∩ B°` is homeomorphic to the punctured plane (path connected) and carries a
  circle winding once (cone: radius `ρ/(4(1+ρ))`, cusp: radius `4 + 2/ρ`, clockwise), so its
  component at the lift `v'` of `λᵢ τ` has stabilizer `⟨wᵢ⟩` (local monodromy: `deck_conj`,
  winding conjugation, N09ap, the marking). The stalk evaluation is the inverse of the germ map
  `ker(A(aᵢ)-1) → (j_*j^*F)_{pᵢ}`, `m ↦ germ (ν⁻¹ m)`, bijective by cofinality and restriction
  compatibility.
- Done: H09-N09az — `nativeParabolicPeriod`, `nativeParabolicPeriod_eq` (326a26b4): the period
  is the class of `c(wᵢ)` (P018o defines it so; `_eq` is `rfl`, the cocycle hypothesis unused —
  `set_option linter.unusedVariables false in` as for N09aba).
- Done: H10 (N13a) — the twelve finite-point outputs at framing zero (f43fc9b1). Imports
  `Center.Native.FinitePointSpecialization` and `Center.Native.ForwardSections` added (both record
  modules). Route: the presheaf comparison `Γ(V ∖ {bᵢ}) → Γ(V ∩ B°)` (bijective on the CW cone discs)
  gives `finiteNearbyStalkEquiv_zero` and its unit square with the CW `nearbyUnit`; the CW
  `nearbyCoordinates`, `specialization_square/_injective/_range`, `regularRestriction_square`,
  `index_N35_*`, `line_intersection_N18e/f/g` and `cohomology_vanishing_N11` supply the rest; the
  cokernel coordinate is `ZMod.lift` of the integer-germ classes (kernel by the line image,
  bijective by the cokernel order).
- Done: H11 (N14a) — the nine cusp outputs at framing zero (517e0010). Import
  `Center.Native.CuspFibre.NearbyUnit` added (record module). Route: the comparison of the nearby
  extensions of `B°` and `B ∖ {∞}` (bijective on neighbourhoods avoiding the cone points), the CF
  `nativeStalkEquivAll`, `nativeNearbyCoordinates`, `nativeNearbyUnit_eq_specialization`,
  `nativeSpecialization`; vanishing above four from `fibreCohomologyCoordinates` (rank 0); the
  germ of coordinate 1 is nonzero because a regular section vanishing near the cusp (a radial
  punctured disc of N09ay) vanishes on the connected regular locus.
- Done: H12 (N15) — `degreeZeroUnit_zero_isIso`, `directImage_zero_isZero_above_four`,
  `middleZero_zero` (bcfeac65), in Center/Native/HomologyReceipts.lean (import of
  `Center.Native.HomologyApplication` added, a record module). Upper vanishing stalkwise through the
  landed FP `directImage_isZero_above_four`: regular stalks are `H^{n+1}(T⁴) = 0` (dual of the torus
  homology, zero above rank four), finite and cusp stalks by H10/H11; `H¹(B; F₀) = 0` by the unit
  isomorphism and `H¹(S²; ℤ) = 0` (the two small private helpers of ForwardMiddleColumn.lean are
  re-proved locally, being private there).
- Done: H13 (N16a, N16b) — `regularRestriction_zero_injective`, `regularRestriction_zero_range`,
  `sourceCoordinates_zero`, `sourceGenerator_zero` (5106110b): the landed FP
  `regularRestriction_injective/_range` with the stalk units (regular points: landed
  `nearbyStalkUnit_isIso_of_mem`; cone points and cusp: H10/H11, the cokernel coordinate giving the
  divisibility), and the FP `sourceLerayCoordinate`/`sourcePageClass`.
- Done: H16 (N19) — `middleColumn_zero_positive` (86fbf062): the landed FP
  `middleColumn_subsingleton` at framing zero with the previous seat's checked assembly (P6) and
  the four quotient inputs now supplied: `hmono` from the injective stalk units, `N04c`/`N04d` from
  the stalk of the cokernel sheaf (landed `stalkCokernelIso`, `cokernelIsoQuotient`) and the H10
  cokernel coordinate, `N05a` from the surjective stalk units off the cone points. Imports
  `Center.Native.ForwardMiddleColumn`, `Lib.Topology.Sheaves.Cohomology.Parabolic` (record
  amendment suppliers).
- Final gate at `86fbf062`: all green (receipt: HOMOLOGY-RECEIPTS-STAGE6.md, section "Continuation").
- Blocked (recomputed at `86fbf062`; every boundary of this seat's list is done): remaining HR
  boundaries are outside this seat — N09abb/N09ab/N09ac/N17/N18/N18a (fixed-cut re-freeze pending),
  H14/H15/H17/H18 (FP N11, N11a, N21b, N23 not landed), N19a `middleColumn_zero_allThree` (its
  inputs `middleZero_zero`, `middleColumn_zero_positive` are now on this branch), N24a, N25, N26.
  No boundary returned to Stage 5 or Stages 1–3.
- Next (a continuation seat): N19a from `middleZero_zero` and `middleColumn_zero_positive`; then the
  re-frozen fixed-cut nodes and the FP-dependent boundaries as they land.

## N19a — 2026-11-09T13:23:57+01:00
Seat `stage6-homology-N19a` (Claude Opus 5.5, high), branch `seat/stage6-homology-N19a`, base center/native
`950c204b` (verified at start). Ledger SHA-256 seen at start: HR
`b0dc61abc5cd0e9525599fe3b0f8079eade92f689759ae4f7bb0d2539b56fe90` (= frozen GO), FP
`c3f432cb0227aee61e190b754458b091d897ca81efb582e2f76c7651f74c03c2` (re-freeze candidate), textbook
`dff56e4e45ea3a45b47b940aaf70507bf57f87ab7ec21ca8a71353e89e57d68a`.
Readiness recomputed at `950c204b`: H16-N19a ready; H17 (N20a) ready (its suppliers `pageProduct`,
`literal_d2_leibniz` are landed; it does not consume `source_one_cup_two`); H18 (N21) waits on FP
`source_one_cup_two` and N18 `targetGenerator_zero`; H24 (N24a) waits on N23 (H20)
`lowSheafCohomology_zero`.
- Done: H16-N19a — `middleColumn_zero_allThree` (this commit; a `Fin 3` split over `middleZero_zero`
  and `middleColumn_zero_positive`) (f3b0ea4d).
- Done: H17 (N20a) — `literalEdgeLeibniz_zero_1_2`, `literalEdgeLeibniz_zero_2_3` (the landed
  `SingularComparison.literal_d2_leibniz` at `(q, r) = (0, 1), (1, 2)` for the native projection, with
  the C1 instances of `projectionTopology_zero` as in `pageProduct`; import of
  `Center.Native.ForwardProducts` added, a record module); type certificates match verbatim
  (`pp.fullNames`, `pp.universes`, `pp.proofs`) (53620650).
- Final gate at `53620650`: all green (receipt: HOMOLOGY-RECEIPTS-STAGE6.md, section "N19a").
- Blocked (at `53620650`): H18 (N21) on FP `source_one_cup_two` and N18 `targetGenerator_zero`;
  H24 (N24a) on H20 (N23) `lowSheafCohomology_zero`; H20/H26/H27 downstream; the fixed-cut nodes
  N09abb/N09ab/N09ac/N17/N18/N18a and H14/H15 belong to other seats. No boundary returned.
- Next (a continuation seat): H18 once `source_one_cup_two` and N18 land; then H20, H24, H26, H27.

## Fixed cut C — 2026-11-09T12:31:56+01:00

Seat `stage6-fixed-cut-C`, branch `seat/stage6-fixed-cut-C` from center/native `1b92d60b8`. Ledger hashes at start FP
`503fdca5…`, HR `b0dc61ab…` (the brief's joint GO). HR records owned here: N09abb, N09ab, N09ac, N17, N18, N18a (after the
FREE boundaries F4a–F5b and FP N11 in FORWARD-PAGE-PROGRESS.md "Fixed cut C"), then the approved Unused sweep.
- Done: F4a ed993c83b, F4b 1232b3c90, coefficient-map extraction e038fa4f9, F5a f94f44a62, F5b 95d73ec8f, N11 5897ffa6d
  (FORWARD-PAGE-PROGRESS.md); N09abb is the quotation of FP R13-F3a (`puncturedSphereCut`, landed; signature probe
  passes, no code); N09ab `nativeSurfaceCut` (HomologyApplication) + N09ac `nativeCutPaths` (HomologyReceipts): 54a6d4e76;
  N17 is the FREE supplier quotation (199 signatures probe against landed Lib; no code); Unused sweep: c2c02971d;
  receipts and final gate: the receipt commit after it
- Waiting: N18, N18a — predecessors not landed on this base (`ForwardPage.pageProduct`, `sourceGenerator_zero`,
  `restrictionUnit_H2_zero_bijective`, `ForwardPage.targetPageClass`, `ForwardPage.lowerTargetCoordinate`,
  `Center/Native/ForwardProducts.lean` geometric cup identities).
- Next: nothing (seat closed).
# Stage 6 small ready (N17a) — 2026-11-15T22:51:22+01:00
Branch `seat/stage6-small-ready` from center/native @ `9a37c236d` (verified at start). Ledger SHA-256 at start: HR
`b0dc61abc5cd0e9525599fe3b0f8079eade92f689759ae4f7bb0d2539b56fe90`, FP
`c3f432cb0227aee61e190b754458b091d897ca81efb582e2f76c7651f74c03c2` (both equal the brief). Record:
`/home/goblin/seats/p7-census-2/scratch/records/HR-N17a-record.txt` (= ledger `^### N17a`, line 22707, byte-equal).
The FP boundaries of the same seat (R13-F6, N27a) are tracked in FORWARD-PAGE-PROGRESS.md.
## Done
- H14 (N17a, 1/1 output `Center.Native.Homology.restrictionUnit_H2_zero_bijective`, appended to
  `Center/Native/HomologyReceipts.lean`, new import `Center.Native.ForwardTargets`, audited in
  `Center/Proof/AxiomAudit.lean`): 95cd6a946
- receipts (HOMOLOGY-RECEIPTS-STAGE6.md "N17a") and the final gate (all green): this commit
## Waiting
- HR N18, N18a, N21: out of scope for this seat (they wait on FP suppliers)
## Next
- nothing (seat closed)
## Blocked
- nothing
# Stage 6 N18 / N18a / N21 — 2026-11-22T02:02:10+01:00
Seat `stage6-HR-N18-N21`, branch `seat/stage6-HR-N18-N21` from `bc21e62b6` (verified at start). HR ledger SHA-256 at start
`d7c233b459847235403f432485a0694ce1eee3079070099e7cbe4059732e8d74` (= the frozen hash). Records:
`/home/goblin/seats/p7-census-2/scratch/records/HRA-N18-active-record.txt` (ledger line 24790, the first `### N18`),
`HRA-N18a-record.txt`, `HRA-N21-record.txt`; all three byte-substrings of the frozen ledger.
## Done
- N18 (H15): `commonOrientationTargets_zero`, `targetCoordinates_zero`, `targetGenerator_zero`,
  `mixedProductIdentities_zero` in `Center/Native/HomologyReceipts.lean`: 8831e9402
- N18a: `nearbyTargets_zero`: e0ee96c90
- N21: `sixProductIdentities_zero`: 02f542d38
- receipts (HOMOLOGY-RECEIPTS-STAGE6.md "N18 / N18a / N21") and the final gate (all green): the receipt commit
## In progress
- nothing
## Next
- nothing (seat closed); consumer HR N23
## Blocked
- nothing
# Stage 6 N23 / N24a / N25 / N26 — 2026-11-22T02:32:11+01:00
Seat `stage6-HR-N23-N26`, branch `seat/stage6-HR-N23-N26` from `df593bdb1` (verified at start). HR ledger SHA-256 at start
`d7c233b459847235403f432485a0694ce1eee3079070099e7cbe4059732e8d74` (= the frozen hash); during the work the live ledger was
re-marked (landed-marks amendment, SHA-256 `56c83f8e30e3a1b13ebd7dbd2664227bb77e89a93946c5e8e349091013d7b319`, status fields
only, no signature change; re-cut extracts under the seat scratch). Records: `HRA-N23-active-record.txt`, `HRA-N24a-active-record.txt`,
`HRA-N26-active-record.txt`; for N25 the HR-sequence block `### N25` (frozen ledger line 32686, `homologyTwoToFive_zero`,
consumer N26).
## Done
- N23 (H20): `commonUnit_exists_zero`, `commonUnit_zero`, `commonUnit_zero_spec`, `lowerDifferentials_zero_bijective`,
  `lowSheafCohomology_zero` in `Center/Native/HomologyReceipts.lean` (three-column theorem, R = S = 12, T = 2): 740154a17
- N24a: `singularLowCohomology_zero` (recorded body verbatim): 09d4e6b6f
- N25 (H26, HR-sequence block): `homologyTwoToFive_zero`: e5d68d7ea
- N26 (H27): `Center.Native.closedCenter_homologyReceipts`: fc6429964
- endpoint certificate (scratch, exit 0: `closedCenter_homologyReceipts` inhabits `closedCenter.HomologyReceipts`; the
  wrapper with `nativeAnalyticRealization` gives the `Challenge.lean` statement, axioms standard, 0 Hopf/LCP/Unused)
- receipts (HOMOLOGY-RECEIPTS-STAGE6.md "N23 / N24a / N25 / N26") and the final gate (all green): the receipt commit
## In progress
- nothing
## Next
- nothing (seat closed); the H27 wrapper and P7 in PLACEHOLDERS.md are the coordinator's boundary
## Blocked
- nothing
# Stage 6 native endpoint — 2026-11-22T03:12:59+01:00
Seat `stage6-native-endpoint`, branch `seat/stage6-native-endpoint` from `8548cd7f5` (verified at start).
## Done
- step 1: `Center.Native.mathoverflow_1973_native`, `Center.Native.native_w1_zero_native` in `W4W1/NativeEndpoint.lean`: 854211be7
- step 2: root module `NativeSolution.lean` (`Mathoverflow1973.mathoverflow_1973`, Challenge statement), lakefile target: 4527d94de
- step 3: probes in `W4W1/AxiomAudit.lean`, `scripts/native_statement_check.lean`; closures 141089 / 0 Hopf / 0 LCP / 0 Unused / 0 Legacy: f6e25fa6f
- step 4: `Center/Native/PLACEHOLDERS.md` P7 inhabited: 827feb1fb
- step 5: receipt (HOMOLOGY-RECEIPTS-STAGE6.md "Native endpoint") and the final gate (all green): the receipt commit
## In progress
- nothing
## Next
- nothing (seat closed); the coordinator's gate root becomes `Center.Native.mathoverflow_1973_native`; HR ledger H28
## Blocked
- nothing
