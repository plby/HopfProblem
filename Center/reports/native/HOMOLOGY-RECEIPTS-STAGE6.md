# Homology receipts (P7) — Stage 6 receipt

Model: Claude Opus 5.5 (claude-opus-5-5), effort as set for this seat (claude, high).
Date: 2026-11-09 (`date -Is` 2026-11-09T00:44+01:00 at start, 02:54+01:00 at the final gate).

Branch `seat/stage6-homology-receipts` in `/home/goblin/hopf-stage6-homology-receipts`.
Base `83efa81164fdc91a848c6bd41be0b10e0bdbfc8a` (verified). Ledger
`CENTER_NATIVE_HOMOLOGY_RECEIPTS_LEDGER.md` SHA-256
`8890f1156a24d1ad23da5f63c4a40d7c35ed7f6ae630fe76f0cd3191c320c3e2` (verified). center/native merged
in on the coordinator's supplier updates: `1640da61` (Poincaré duality, as `70d734b3`), `6b4a4c2e`
(cusp-fibre stalk packet and K9, as `ca7f1f9f`), `f68e5459` (forward-page batch 8, batch 9 partial,
as `a511967b`).

## Boundaries done (27 boundaries, 39 new public outputs)

Focused check per boundary: `lake.sh build <destination module>`, `#check` of every new output
compared with its recorded `destination_type_certificate` (pp.universes, pp.proofs; equal up to
auxiliary `_proof_N` names and `Bool.true`/`true` in elaborated `norm_num` proofs), and
`#print axioms` of every new output = `[propext, Classical.choice, Quot.sound]`. Probes added to
`Lib/AxiomAudit.lean` / `Center/Proof/AxiomAudit.lean`.

| boundary | node | commit | outputs |
|---|---|---|---|
| H01 | N01 | `427db512` | `Center.Native.Homology.nativeTopology_zero` |
| H02 | N01a | `48c4e73d` | `Center.Native.Homology.projectionTopology_zero` |
| H03 | N03 | `941a49b1` | `PoincareDuality.simplyConnected_lowCohomology`, `TopCat.SingularCochainSheaf.constantSheaf_lowCohomology` |
| H04 | N04 | `2912991d` | `CategoryTheory.Abelian.SpectralObject.finalGradedPieceAddEquivSubgroup`, `CategoryTheory.Abelian.SpectralObject.finalGradedPieceAddEquivSubgroup_apply` |
| H05 | N05 | `b5788cde` | `DerivedCategory.homEquivCoyonedaHomologyOfIsKInjective_add`, `DerivedCategory.homAddEquivCoyonedaHomologyOfIsKInjective`, `CategoryTheory.Sheaf.Leray.resolutionPostnikovTotalCohomologyEquiv_add`, `CategoryTheory.Sheaf.Leray.resolutionPostnikovTotalCohomologyAddEquiv` |
| H06 | N06 | `0be68316` | `CategoryTheory.Abelian.SpectralObject.firstDifferential_bijective_of_lowTotal` |
| H07 | N07 | `de1747e9` | `CategoryTheory.Abelian.SpectralObject.lowerDifferentials_bijective_and_lowTotal_subsingleton` |
| H08 | N08 | `d0b6332a` | `PoincareDuality.homology_two_to_five_of_cap_surjective` |
| H09-N09aa | N09aa | `15b3026f` | `Center.Native.Homology.nativeMarkingBasepoint` |
| H09-N09aba | N09aba | `3a18e9fb` | `Center.Native.Homology.nativePuncturedBaseData` |
| H09-N09ad | N09ad | `4353523b` | `Center.Native.Homology.zeroInverseImageOpen` |
| H09-N09ae | N09ae | `8354b10d` | `Center.Native.Homology.zeroInverseImageOpen_coe` |
| H09-N09af | N09af | `323e1408` | `Center.Native.Homology.zeroInverseImage_restriction_square` |
| H09-N09ag | N09ag | `6d39613b` | `Center.Native.Homology.nativeTraversalMarking` |
| H09-N09ah | N09ah | `d9401f11` | `Center.Native.Homology.nativeParabolicEndpoint` |
| H09-N09aha | N09aha | `bf330fe1` | `Center.Native.Homology.nativeParabolicEndpoint_surjective` |
| H09-N09aj | N09aj | `ee040c6e` | `Center.Native.Homology.NativeParabolicCover`, `Center.Native.Homology.nativeParabolicDeckAction` |
| H09-N09ak | N09ak | `dcedbbca` | `Center.Native.Homology.nativeParabolicProjection`, `Center.Native.Homology.nativeParabolicCovering`, `Center.Native.Homology.nativeParabolicBasepoint` |
| H09-N09al | N09al | `0dd73413` | `Center.Native.Homology.nativeIntermediate_equivariant` |
| H09-N09ala | N09ala | `af7ea33c` | `Center.Native.Homology.nativeIntermediate_over` |
| H09-N09alb | N09alb | `da18575d` | `Center.Native.Homology.nativeParabolicBasepoint_eq` |
| H09-N09an | N09an | `e40e6867` | `Center.Native.Homology.nativeFundamentalMarking` |
| H09-N09aq | N09aq | `40f33ec4` | `Center.Native.Homology.nativeParabolicCoefficientAction` |
| H09-N09as | N09as | `3dd2c075` | `PrincipalCoverLocalSystem.StalkComparisonData.pullback` |
| H19 | N22 | `55ec14f7` | `Center.Native.Homology.totalCohomologyAddEquiv_zero`, `Center.Native.Homology.totalCohomologyAddEquiv_zero_toEquiv`, `Center.Native.Homology.independentLowTotal_zero` |
| H23 | N24 | `2621da18` | `PoincareDuality.fourCapSurjections_of_isPoincareDuality` |
| H25 | N24b | `186b458f` | `Center.Native.Homology.nativeEuclideanChart`, `Center.Native.Homology.nativeOrientation_zero`, `Center.Native.Homology.nativeFourCapSurjections` |

Supplier certificates also checked: `PoincareDuality.isPoincareDuality` (PD N21, landed by the merge)
matches its recorded type.

FREE theorems of the packet now proved: A (`firstDifferential_bijective_of_lowTotal`), B
(`lowerDifferentials_bijective_and_lowTotal_subsingleton`), C
(`homology_two_to_five_of_cap_surjective`), E (`simplyConnected_lowCohomology`,
`constantSheaf_lowCohomology`), the additive abutment (N05), the bottom stable endpoint (N04), the
stalk-comparison pullback (N09as) and the four cap surjections (N24, and N24b on `X₀` with the
landed P-1).

## Waits (no boundary returned to Stage 5 or Stages 1–3)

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

Missing or incomplete supplier boundaries at `a511967b`: FP N09, N09b, N09c, N09d, N10, N10a,
N10b, N11, N11a, N12, N21b, N23, N23a–N23e, N25b (forward-page batches 9 rest, 10, 11, 13–15,
FP-12 N18b–d per the coordinator). The final node N26 (`closedCenter_homologyReceipts`) is not
reached, so the Placeholders-free endpoint wrapper is not added yet.

## Lib/Center edits outside the new declarations

- `Lib/Geometry/Complex/Surface/Covering.lean`: `prependAction` made public and the public wrapper
  `RiemannSurface.isQuotientCoveringMap_pathCoverProjection` of the existing private
  `isQuotientCoveringMap_projection` added (needed by N09ak; no proof term changed).
- Recorded preludes' `set_option maxHeartbeats 4000000` omitted (seat rule); nothing needs it.
- Imports beyond the records' `imports` fields (all inside the allowed layers): `HomologyTopology.lean`
  (`Center.Native.CharacterSection`, `Center.Native.CuspFibre.Geometry`, `Lib.Geometry.Toric.A2.HomologySurjectivity`,
  for the three fibre models); `HomologyReceipts.lean` (`Center.Native.LowerPage`, where the supplier
  `totalCohomologyEquiv` lives, and `Center.Native.HomologyTopology`); `ThreeColumnProducts.lean`
  (`Mathlib.Tactic.Linarith`, `Mathlib.Tactic.IntervalCases`, non-`public`);
  `SingularCochainSheaf/SimplyConnected.lean` (`…Vanishing`, `…CoefficientNormalization`).
- Abbreviations in the waiting lists: `FP:N23` stands for N23 and N23a–e, `FP:N09` for N09 and N09b–d,
  `FP:N10` for N10 and N10a.
- N05 and N09as sit in reopened namespaces declaring the recorded `universe u v w` / `u uF uG`
  order, so the universe parameters match the certificates.
- `@[instance_reducible]` on the class-valued defs of N09aj, N09aq, N24b; one
  `set_option linter.unusedVariables false in` for the recorded binder of N09aba.

## Final checks (at `a511967b` plus the report commit)

- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1`:
  Build completed successfully (10271 jobs).
- `lake.sh build Solution S6Shortcuts S6 Challenge`: Build completed successfully (9803 jobs).
- All `#print axioms` lines of the gate: only `propext`, `Classical.choice`, `Quot.sound`; no
  `sorryAx`.
- Isolation greps (`--include='*.lean'`): Lib→Shared/Hopf/Center/W4W1 0, Shared→Hopf/Center 0,
  Center→Hopf 0, Center→W4W1 0.
- `git diff --check 83efa811 HEAD`: clean. `python3 scripts/lib_stock_census.py --check`: ratchet
  PASS: 38 <= baseline 1648.
- Closure: `closure of Center.Native.mathoverflow_1973_of_native_realization: 118944 constants, 0
  from modules with prefix Hopf` (unchanged; the final node has not landed).

## Unsure about

- The visibility change in `Covering.lean` is an API addition to a FREE file not named in the N09ak
  record (which cites the landed generic covering file); a reviewer may prefer a Stage-5 note.
- Certificate comparison is textual on `#check` output; the two normalizations above concern only
  elaborated proof terms inside types.

## Parabolic finite-cover data — 2026-11-09T08:48:44+01:00

Seat `stage6-homology-parabolic` (Claude Opus 5.5, effort high), branch
`seat/stage6-homology-parabolic`, base `647e3d29` (seat/stage6-parabolic-criterion = center/native
`124e5180` + the FREE criterion), verified at start. Records HR N09aab, N09aac, N09aaa, N18b, N19
(H16), read in the current HR ledger
(`d431480ff4bc3ffa935eebfe91c27e9a2c605028c7fbee1ba503a71d16c18d2c` — a transient mid-amendment state, preserved in no copy; FP ledger
`2df8bf9560b5cb817466d963305116b79fa23c58cba253bdff98d094302b78ff`). These differ from the brief's GO
hashes (`c1499f23…`, `dbce6872…`) because the fixed-cut amendment is in progress; the five records
read are the amended-criterion ones the brief describes.

### Boundaries

| Boundary | Commit | Outputs | Focused check |
|---|---|---|---|
| H09-N09aab | `d93b851e` | `nativeFiniteCoordinate`, `nativeTwoOpenParabolicGeometry`, `nativeTwoOpenParabolicGeometry_piece`, `nativeTwoOpenParabolicGeometry_points` | `lake.sh build Center.Native.HomologyApplication` green; signature probes (incl. the recorded representation `regularBaseHomeo.symm.trans PeriodConvention.regularCoarseCoordinate` by `rfl`) |
| H09-N09aac | `ecc03b3f` | `nativeParabolicOneCoordinate`, `nativeParabolicTwoCoordinate`, `nativeParabolicOneAction`, `nativeParabolicTwoAction` (all four recorded bodies by `rfl`), `nativeTwoOpenParabolicCoefficients`, `nativeParabolicOneAction_matrix`, `nativeParabolicTwoAction_matrix` | same build; signature probes |
| H09-N09aaa | `7545dbc7` | `nativeParabolicFiniteCoverData` (= `⟨nativeTwoOpenParabolicGeometry, nativeTwoOpenParabolicCoefficients b⟩` by `rfl`) | same build; signature probe |
| N18b (registration) | `c97cf035` | none new: the 28 recorded supplier declarations plus the 3 structure extras `TwoOpenParabolicData.mk/geometry/coefficients` (31 probes) are probed in `Center/Proof/AxiomAudit.lean` | the four recorded Lib builds green; criterion and `TwoOpenParabolicData.mk` signatures probed |
| H16 (N19) | — | waiting (below) | — |

All new outputs: `#print axioms` = `[propext, Classical.choice, Quot.sound]` (two supplier algebra
names `[propext, Quot.sound]`). No instance was added. All helpers are `private` in
`Center/Native/HomologyApplication.lean`. Imports added there: `Lib.Topology.Sheaves.Cohomology.TwoOpenParabolicData`
(recorded), `Lib.Topology.Sheaves.PrincipalCoverLocalSystem.{Restriction,Trivialization}` (the
recorded supplier `constantSheafIsoOfSection` and its restricted form) and `Center.Native.TorusInvariants`
(the recorded suppliers `torusCohomologyDual`, `dualCoords`, `torusCohomologyDual_smul`).
`Center/Proof/AxiomAudit.lean` additionally imports `Lib.Topology.Sheaves.Cohomology.Parabolic`
for the N18b probes.

### The proof as built

**N09aab.** `Φ = constructedCoarseCoordinate.onePointCongr : B ≃ ℂ ∪ {∞}`. Discs: at the cone
points `0, 1` the squares `‖w - c‖_∞ < 1/2` with the radial chart `y ↦ (1/2 - ‖y‖)⁻¹ y` of
`y = (Im(w-c), Re(w-c))`; at the cusp `{∞} ∪ {‖w - 1/2‖_∞ > 1}` with `v ↦ (‖v‖(‖v‖-1))⁻¹ v`
(continuity at `∞` by compact squares). Small discs are the chart balls `‖χ‖ < 1/(n+1)`
(cofinality from continuity of `χ⁻¹`). Cone sectors: chart preimages of `radialSector`, so
connectedness, covering and the overlap partition are the landed generic lemmas; the sign of the
chart coordinates gives containment in the slit pieces and the strips of the edges `(0,1)`,
`(1,2)`. Cusp sectors: `‖w-1/2‖_∞ > n+2` minus the lower, resp. upper, closed half-strip over
`[0,1]`; overlaps `Re w > 1`, `Re w < 0` (edge `(2,0)`); connectedness by chains of convex
quarter- and half-planes. Pieces and strips are the transported `slitPiece`/`slitComponent`.

**N09aac.** Generic part: for a sheaf `L ≅ L(M)` of a principal `G`-cover, sections `σ₀, σ₁` over
the pieces and `tₖ ∈ G` with `σ₀ = tₖ σ₁` on `Oₖ` whose actions are the transitions of `ρ`,
trivializations along `σₛ` and values at section points form `TwoOpenParabolicCoefficients`
(`coordinate_constant` is the value `1 · m` of a constant section at a section point).
Native part: lifts of the contractible pieces to `ℍ° → B°` (Mathlib lifting criterion),
normalized to agree at `-1/4`; on each strip they differ by one `tₖ` (uniqueness of lifts);
`t₀ = 1`. The positive meridians of radius `1/4` about `0` and `1`, lifted piecewise (upper arc in
the first piece, lower arc in the second), and the landed `positive_regular_meridian_endpoints`
give `t₁⁻¹ = w a₁ w⁻¹` and `t₁ t₂⁻¹ = w' a₂ w'⁻¹`. `t₁, t₂` generate `Γ` (translates of the two
lifts by `⟨t₁,t₂⟩` are clopen in the connected `ℍ°`), so the free-product argument of
`endpoint_common_conjugator` gives one `c` with `t₁ = c a₁⁻¹ c⁻¹`, `t₂ = c (a₁a₂)⁻¹ c⁻¹`.
Regauging by `c` gives transitions `1, a₁⁻¹, (a₁a₂)⁻¹`, i.e. the data for the reflected action
`ρ ∘ θ`, `θ(a₁) = a₁⁻¹`, `θ(a₂) = a₁a₂⁻¹a₁⁻¹`. The integral involution
`J = [[-1,0,6,0],[0,-1,1,1],[0,0,1,0],[0,0,0,1]]` (`J T₁ J = T₁²`, `J T₂ J = T₁T₂³T₁²`, by `decide`)
and `∧²J` intertwine `ρ ∘ θ` with `ρ` in the dual coordinates, and the landed `coefficientEquiv`
transports the data to the literal action. Matrix identities: `torusCohomologyDual_smul`,
`singularHomologyMap_torusActionMap`, `linRep_aᵢ_inv`, `Tᵢ_eq`, `exteriorSquare_transpose`; the cusp
loop by `T₁T₂T₀ = 1`.

### Returned to Stages 1–3 for ratification (statement true, textbook step wrong)

**HR N09aac / textbook P018r.** P018r says the remaining two transitions "compute as `S₁` and
`S₁S₂`" in a gauge fixed by one constant change. With the recorded pieces (piece `s` = transported
`slitPiece s`, the first piece containing the upper half-plane) the transitions of the actual
regular sheaf in the gauge of any two lifts are `1, c S₁⁻¹ c⁻¹, c (S₁S₂)⁻¹ c⁻¹` (proved here:
`rawTransition_one_conj`, `rawTransition_two_conj`, `exists_nativeGauge`): the "retained endpoint
and peripheral convention" alone gives the inverses, and changing the lifts by a deck element only
conjugates them. The recorded statement nevertheless holds, by one further constant gauge change
that P018r does not mention: an automorphism of the fibre. The integral involution `J` above
conjugates `T₁ ↦ T₁⁻¹`, `T₁T₂ ↦ (T₁T₂)⁻¹` (and `∧²J` likewise in degree two), so the gauge
`J ∘ (lift coordinates)` has transitions exactly `1, S₁, S₁S₂`. This added step (about 150 lines: `nativeTwist`,
`twist_intertwine`, `nativeReflectionOne/Two`, `nativeIntertwiner`) should be written into P018r.
Alternative (simpler, Stage 5): swap the pieces in N09aab (`piece s = slitPiece (1 - s)`
transported, sectors relabelled accordingly); then (refined at review) the lemma's conjugator becomes `(1, a₁, a₂a₁)` and the DECK gauge `c·a₁⁻¹` gives exactly `1, S₁, S₁S₂` — an inner automorphism suffices, no J
and `J` is not needed. No other record was returned; no type, visibility or API mismatch.

### Waits

- **H16 (N19)**: waits on N13a, N14a, N15 (boundaries H10–H12): `middleColumn_subsingleton 0`
  needs `hmono : ∀ b, Mono (restrictionUnit 0 (b+1))`, `N04c`, `N04d`, `N05a` at `ℓ = 0`, none of
  which is on this branch (`projectionTopology_zero` is). With them the assembly is checked:
  `/home/goblin/.claude/jobs/06995e68/tmp/stage6-homology-parabolic/s/P6.lean` proves
  `middleColumn_zero_positive_of_quotients` from exactly these four hypotheses
  (axioms `[propext, Classical.choice, Quot.sound]`), via `nativeOneApplication`/`nativeTwoApplication`
  (`coefficientEquiv` by the two coordinates, then the criterion). A continuation seat replaces the
  four hypotheses by the N13a/N14a/N15 outputs and commits it in `Center/Native/HomologyReceipts.lean`.
- From the first pass's N12-group waits, this seat owned H09-N09aaa (now N09aab/N09aac/N09aaa,
  done) and H16 (waiting as above). H09-N09ai/ao/ap/ar/at/au/av/aw/ax/ay/az and H10–H14 remain for
  their own seats.

### Field-removal candidates (Stage 5)

The criterion does not use `disc`, `chart`, `chart_point`, `disc_disjoint`, `smallDisc_le`,
`smallDisc_chart` (and `points_injective`, `complement`, `smallDisc_mem`, `smallDisc_antitone`,
`sector_antitone`, `sectorOverlap_cover`, `sectorOverlap_disjoint`, `sectorOverlap_antitone`,
`overlap_disjoint`, `coordinate_constant`). Costs measured here: the chart fields needed new
native geometry the base did not have — square charts at the cone points and a chart of
`ℂ ∪ {∞}` at the cusp (radial homeomorphisms, continuity at `∞`): about 420 lines, plus about 190
lines for the discs, their disjointness and the chart formulas at regular points. Without
`disc/chart/chart_point/disc_disjoint/smallDisc_le/smallDisc_chart` the small discs could be plain
plane squares and the cone sectors plane sets; estimated saving 450–600 lines. The other listed
fields were cheap (landed `nativePuncturedBaseData`, generic radial lemmas, or a few lines);
`coordinate_constant` is also the surjectivity of the coordinates, so it costs nothing extra. All
fields were constructed (none forced, none stopped): the chart fields exceeded a page, so they are
reported as candidates rather than withheld.

### Simpler mathematics

1. Swap the slit pieces in N09aab (see above): removes the reflection `J` and the reflected
   marking from N09aac (≈150 lines) and makes P018r's sentence true as written.
2. Remove the six chart/disc fields above from `TwoOpenParabolicGeometry` (≈450–600 lines).
3. The generic "coefficients from sections of a principal cover" (`coverCoefficients` with
   `constantRestriction_value`, ≈210 lines, private here) is FREE mathematics and could move to
   `Lib/Topology/Sheaves/Cohomology/TwoOpenParabolicData.lean`; likewise `monodromy_of_section`,
   `isOpen_range_section` and the radial homeomorphisms.

### Final checks

At `c97cf035` (plus this report commit):

- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1`:
  Build completed successfully (10306 jobs).
- `lake.sh build Solution S6Shortcuts S6 Challenge`: Build completed successfully (9828 jobs).
- `#print axioms` lines of the gate: 11523 `[propext, Classical.choice, Quot.sound]`, 300
  `[propext, Quot.sound]`, 62 `[propext]`, 10 `[Quot.sound]`; no `sorryAx`.
- Isolation greps: Lib→Shared/Hopf/Center/W4W1 0, Shared→Hopf/Center 0, Center→Hopf 0,
  Center→W4W1 0. No `sorry/axiom/opaque/native_decide/maxHeartbeats` in the new code.
- `git diff --check 647e3d29 HEAD`: clean. `python3 scripts/lib_stock_census.py --check`: ratchet
  PASS: 38 <= baseline 1648.
- Closure: `closure of Center.Native.mathoverflow_1973_of_native_realization: 118944 constants, 0
  from modules with prefix Hopf` (unchanged; N19/N26 have not landed).

Model and effort: Claude Opus 5.5, high. Emotional state: +88 (clean, satisfying; one sharp
moment when the Lean lift computation confirmed the inverse orientation). Enjoyed most: watching
the piecewise meridian lift and the clopen generation argument close, and finding the integral
reflection `J` that makes the recorded statement true.

## Parabolic rework — 2026-11-09T12:09:56+01:00

Seat `stage6-parabolic-rework`, branch `seat/stage6-parabolic-rework`, base `center/native`
`5bed51636` (verified). Amendment "parabolic data fields; piece swap; P018r", receipt
`~/s6-notes/S6-W1-W4/PARABOLIC_FIELDS_AMENDMENT_RECEIPT.md`. Ledgers: HR
`b0dc61abc5cd0e9525599fe3b0f8079eade92f689759ae4f7bb0d2539b56fe90` (= the joint GO). FP: the live
file was `a1b9be38…` (a transient mid-edit state of the consumer-sync amendment, later frozen as 503fdca5…; 11:42, touching N14/N15c/N19b/N19c/N22a/N22d
only); the reviewed GO bytes `d4019b4ce81d36407199061f5e2a5d25d7bb7f6cdfa76a113475c4369ad08945`
are its `.before.sync` copy, and N12c is byte-identical in both. Records read: FP N12c, HR N09aab,
N09aac, N09aaa; textbook P018q/P018r (HR) as ratified.

### Commits

| Boundary | Commit | Content |
|---|---|---|
| (1) FP N12c | `dac6fe95` | 15 fields deleted from `TwoOpenParabolicGeometry` (`TwoOpenParabolicCoefficients` unchanged: its five fields are the record's); module/structure docstrings; the 15 `#check`/`#print axioms` pairs in `Lib/AxiomAudit.lean`; the 15 corresponding assignments of the native constructor (needed for this commit to be green). No proof body of the eight FREE files changed. |
| (2)+(3) HR N09aab + N09aac | `a32c32ec` | private `upperTwoOpenParabolicGeometry` (old body); public geometry with piece `s` = upper piece `1 - s`, sectors relabelled, overlaps/points/small discs/sector overlaps kept; `_piece` states `slitPiece (1 - s)` (`rfl`); private lift/meridian lemmas retargeted to the upper geometry; coefficients = `coverCoefficients` with `directLift` and `directTransition = ![1, a₁, a₁ * a₂]`. One commit: the public coefficient type names the public geometry, so neither half is green alone. |
| Unused moves | `70e30546` | 35 private declarations (276 lines) → `Unused/Center/Native/HomologyApplication.lean`, registered (four returned at integration, 2026-11-09: 31 remain; see the note under "Unused moves"). |
| (5) registration + polish | `dac6fe95`, `2b4ec6bb` | Lib audit probes in (1); `Center/Proof/AxiomAudit.lean` names no removed projection (its N18b probes are `TwoOpenParabolicData`, `.mk`, `.geometry`, `.coefficients`, the criterion and `ThreePunctureMarking`, whose fields are unchanged) — no edit needed. `respectTransparency` scoped with `… in` to its six declarations; `sections_injective` → `Unused/Topology/Sheaves/Cohomology/ParabolicGluing.lean`. |
| (4) HR N09aaa | — | `nativeParabolicFiniteCoverData` byte-unchanged (`⟨nativeTwoOpenParabolicGeometry, nativeTwoOpenParabolicCoefficients b⟩`), re-elaborated against the new geometry/coefficients in every build after `a32c32ec`; the probe checks the pair by `rfl`. No source change, so no commit. |

New private declarations (all in `Center/Native/HomologyApplication.lean`):
`upperTwoOpenParabolicGeometry`, `swappedRawTransition`, `swappedRawTransition_spec`,
`swappedCommonConjugator`, `swappedRawTransition_conj`, `directGauge`, `directLift`,
`directLift_spec`, `directTransition`, `directTransition_spec`, `directAction_transition`.
No public declaration added; no instance added.

### Mathematics (textbook P018r, reversed-piece route)

`swappedRawTransition k = (rawTransition k)⁻¹` (swapped lifts `σ'_s = σ_{1-s}`); with the landed
`c₀ = nativeGauge` (`t₁ = c₀ a₁⁻¹ c₀⁻¹`, `t₂ = c₀ (a₁a₂)⁻¹ c₀⁻¹`), `c = c₀ a₁` gives
`t'₁ = c a₁ c⁻¹`, `t'₂ = c a₂a₁ c⁻¹` (`swappedRawTransition_conj`); `d = c a₁⁻¹` (`directGauge`,
equal to `c₀`) gives `d⁻¹ t'₁ d = a₁`, `d⁻¹ t'₂ d = a₁ a₂` (`directTransition_spec`). The literal
action realizes `1, a₁, a₁a₂` on the strips (`directAction_transition`). The supplier closure of
`nativeParabolicFiniteCoverData` (10722 constants) contains no `nativeTwist`, `nativeIntertwiner`,
`nativeReflection*`, `matrixInvolution`, `twist_intertwine`, `nativeTwistedCoefficients` or
`coefficientEquiv` (meta-probe; an auto-generated `nativeTwistedAction._proof_1` shared by proof
abstraction appeared before the move and is gone after it).

### Focused checks

- (1): `lake.sh build Lib.Topology.Sheaves.Cohomology.Parabolic Center.Native.HomologyApplication
  Lib.AxiomAudit` green (9905 jobs). The three recorded structure declarations of FP N12c are
  byte-present in the source; the amendment's interface probe (140 names, 59 written type
  certificates, `example : … := @name`) compiled against this build: exit 0, 140 axiom lines all
  within `[propext, Classical.choice, Quot.sound]`.
- (2)+(3): `lake.sh build Center.Native.HomologyApplication` green, no warning in the file. All 12
  recorded production declarations of N09aab/N09aac/N09aaa byte-present in the source; probe
  (`#print axioms` of the 12, piece equation by the recorded statement, the N09aaa pair by `rfl`):
  exit 0, 12 three-axiom lines.
- Unused: `lake.sh build Center.Native.HomologyApplication Unused.Center.Native.HomologyApplication`
  and `lake.sh build Unused` green (9793 jobs); 35 in-file axiom lines standard; every moved block
  checked byte-identical to its text at `a32c32ec` and absent from the Center file.
- Polish: `lake.sh build Lib.Topology.Sheaves.Cohomology.Parabolic Center.Native.HomologyApplication
  Unused Lib.AxiomAudit` green (10051 jobs).

### Unused moves

`Unused/Center/Native/HomologyApplication.lean` (35, verbatim, private helpers reached with
Batteries' `open private … from Center.Native.HomologyApplication`, no copies, no visibility
change): `ballHomeo_apply`, `ballHomeo_norm`, `coneModelChart_apply`, `isOpen_cuspExterior`,
`cuspModelChart_infty`, `cuspModelChart_coe`, `mem_regularPlaneOpen`, `mem_nativeOpen`,
`cuspExterior_iff`, `nativeDiscModel_disjoint`, `nativeDisc_disjoint`, `nativeSmallDisc_mem`,
`nativeSmallDisc_antitone`, `cuspOverlap_mono`, `cuspOverlap_disjoint`, `cuspOverlap_le_sector`,
`planarSectorOverlap_antitone`, `planarSectorOverlap_disjoint`, `nativeLift`, `nativeLift_spec`,
`nativeTransition`, `nativeTransition_spec`, `nativeTwist`, `nativeTwistedAction`,
`nativeTwistedAction_transition`, `nativeTwistedCoefficients`, `matrixInvolution`,
`matrixAction_inv`, `twist_intertwine`, `nativeReflectionOne`, `nativeReflectionTwo`,
`nativeReflectionOne_sq`, `nativeReflectionTwo_sq`, `nativeIntertwiner`,
`nativeIntertwiner_spec` — this includes all eight dead helpers named by the Fable review
(l.431, 526, 533, 736, 738, 781, 832, 1350 at `e7c3f20a`).
*Note 2026-11-09 (integration with the HR continuation):* four of the 35 — `ballHomeo_apply`,
`cuspExterior_iff`, `nativeDiscModel_disjoint`, `nativeDisc_disjoint` — returned verbatim to
`Center/Native/HomologyApplication.lean` at their original places, because the HR continuation
(`seat/stage6-homology-continuation`) consumes them; the Unused module now holds 31 and opens
`ballHomeo_apply` with `open private` for `ballHomeo_norm` (section "Integration").
`Unused/Topology/Sheaves/Cohomology/ParabolicGluing.lean`: `sections_injective`.
The dead set is the complement of the reference closure of all public declarations of the file
(script `~/seats/stage6-parabolic-rework/scratch/deadcode.py`).

**Not moved — the square charts.** The brief expected the ~600 lines of square charts, the cusp
chart at `∞` and the discs to lose their consumer. They do not: the retained fields `smallDisc`,
`smallDisc_cofinal` and `sector_cover` are supplied by `nativeSmallDisc` (a chart ball),
`nativeSmallDisc_cofinal` (continuity of the chart inverse, `nativeChart_point`) and
`mem_nativeSmallDisc_regular` (`nativeChart_regular`, `mem_nativeDisc_regular`). Textbook P018q
as ratified says so explicitly ("Existing chart-based small opens may still supply the cofinal
family; replacing their private construction by plane squares is a later optimization"), and the
amendment receipt does not commission that rewrite. Only the disjointness, membership and
monotonicity lemmas lost their consumer and moved. Returned to the coordinator as an open
optimization, not as a record defect.

### Final checks (at `2b4ec6bb`)

- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1`: Build
  completed successfully (10339 jobs). Axiom lines: 12138 `[propext, Classical.choice, Quot.sound]`,
  306 `[propext, Quot.sound]`, 62 `[propext]`, 10 `[Quot.sound]`, 48 none; no `sorryAx`.
- `lake.sh build Solution S6Shortcuts S6 Challenge`: Build completed successfully (9854 jobs) (the
  unchanged `Challenge.lean:42:8: declaration uses sorry` of the frozen scaffold).
- Isolation: Lib→Shared/Hopf/Center/W4W1/Unused 0, Shared→Hopf/Center/Unused 0,
  Center→Hopf/Unused 0, non-Unused→Unused 0. No `sorry/axiom/opaque/native_decide/maxHeartbeats`
  added (diff grep 0).
- `git diff --check 5bed51636 HEAD`: clean. `python3 scripts/lib_stock_census.py --check`: ratchet
  PASS: 38 <= baseline 1648.
- Closure: `closure of Center.Native.mathoverflow_1973_of_native_realization: 118944 constants, 0
  from modules with prefix Hopf`.

### Simpler mathematics

The one open simplification in this scope is the chart rewrite of review §6.1: define
`smallDisc i n` directly as the preimage under `compactCoordinate` of a plane square (cone
points) or of `{∞} ∪ {‖w − ½‖_∞ > n + 2}` (cusp), cofinal by openness in `ℂ ∪ {∞}`, and read the
cone sectors through the linear `planeCoords (w − c)`; then `ballHomeo`, `exteriorHomeo`,
`cuspModelChart`, `coneDiscChart`, `nativeChart` and the chart-regular lemmas lose their
consumer (≈ 450–600 lines, at the cost of a new cofinality proof at `∞`). Textbook P018q defers it;
it is not in this seat's records.

Model and effort: Claude Opus 5.5, high. Emotional state: +86.
## Continuation — 2026-11-09T12:24:48+01:00
Seat `stage6-homology-continuation` (Claude Opus 5.5, effort high), branch
`seat/stage6-homology-continuation`, base `9ae5d0c6` (seat/stage6-homology-parabolic), verified at
start. HR ledger read at start: `f1ba0feda825d766512a97f2db2765e695e7e853a750a1c08252835f80afa156`
(the fixed-cut re-freeze candidate; the brief's frozen GO is `c1499f23…`; the records N09ai–N09az,
N13a, N14a, N15, N16a, N16b, N19 were read in the live file). Textbook
`62da18d9321ec3b4bcedea257beb23d37ef4a021ea287bc29ec06f02001ab6ea`. Readiness was recomputed from
each record's `dependencies` against HEAD before each boundary; every expected boundary was ready
(the N12 consumers use only the retained N12 outputs `punctureLoop`, `difference`,
`ThreePunctureMarking`, `coverLoopMonodromy`, `puncturedDiscOpen`, `puncturedDiscInclusion`; none
uses a removed one).
| Boundary | Commit | Outputs |
| H09-N09ai | `7757c923` | `nativeParabolicEndpoint_puncture` |
| H09-N09ao | `4f203f01` | `nativeThreePunctureMarking` |
| H09-N09ap | `f659bb13` | `nativeParabolicMonodromy_eq` (+ Lib wrapper `RiemannSurface.pathCover_monodromy_base`) |
| H09-N09ar | `cedfac2e` | `nativeParabolicCoefficientAction_eq` |
| H09-N09at | `8a8f1bde` | `nativeParabolicComparisonData`, `nativeParabolicSheafIso` |
| H09-N09au | `3c5e2935` | `nativeParabolicSheafIso_stalk` |
| H09-N09av | `6d977e07` | `nativeParabolicSheafIso_restrict` |
| H09-N09aw | `9c8e6ac4` | `nativeParabolicPuncturePoints` |
| H09-N09ax | `ebbfea5f` | `nativePunctureOpen`, `nativePunctureFixed`, `nativePunctureLift`, `nativeParabolicPunctureEvaluation` |
| H09-N09ay | `f6dcca5a` (+ lint `74ecfe71`) | `nativeRadialDisc`, `nativeRadialDisc_le`, `nativeRadialDisc_point_mem`, `nativePunctureTransportLift`, `nativeParabolicPunctureStalkEvaluation`, `nativeParabolicPunctureStalkEvaluation_germ`, `nativeParabolicPunctureUnit_square` |
| H09-N09az | `326a26b4` | `nativeParabolicPeriod`, `nativeParabolicPeriod_eq` |
| H10 (N13a) | `f43fc9b1` | `finiteEvaluation_zero`, `finiteNearbyStalkEquiv_zero`, `finiteNearbyStalkEquiv_zero_unit`, `finiteNearby_zero`, `finiteUnitSquare_zero`, `finiteUnit_zero_injective`, `finiteUnit_zero_cokernel`, `finiteIntegerGerm_zero`, `finiteCokernelCoordinate_zero`, `finiteCokernelCoordinate_zero_germ`, `finiteLineImage_zero`, `finiteStalk_zero_above_four` |
| H11 (N14a) | `517e0010` | `cuspEvaluation_zero`, `cuspNearbyStalkEquiv_zero`, `cuspNearbyStalkEquiv_zero_unit`, `cuspNearby_zero`, `cuspUnitSquare_zero`, `cuspUnit_zero_bijective`, `cuspStalk_zero_above_four`, `cuspIntegerGerm_zero`, `cuspIntegerGerm_zero_injective` |
| H12 (N15) | `bcfeac65` | `degreeZeroUnit_zero_isIso`, `directImage_zero_isZero_above_four`, `middleZero_zero` |
| H13 (N16a, N16b) | `5106110b` | `regularRestriction_zero_injective`, `regularRestriction_zero_range`, `sourceCoordinates_zero`, `sourceGenerator_zero` |
| H16 (N19) | `86fbf062` | `middleColumn_zero_positive` |
Destinations: H09-* and H10, H11 in `Center/Native/HomologyApplication.lean`; H12, H13, H16 in
`Center/Native/HomologyReceipts.lean` (all appended). Focused check per boundary: `lake.sh build
<destination module>` green, a signature probe `example : <recorded declaration> := <name>` in a
separate importing file, `#print axioms` of every output = `[propext, Classical.choice, Quot.sound]`.
In addition all 51 new public outputs were `#check`ed (pp.universes, pp.fullNames, pp.proofs) and
compared with their recorded `destination_type_certificate`: 51/51 identical up to whitespace and
auxiliary `_proof_N` names. Every new output is probed in `Center/Proof/AxiomAudit.lean`; the Lib
wrapper in `Lib/AxiomAudit.lean`. No new module; no registered hypothesis; no `sorry/axiom/opaque/
native_decide/maxHeartbeats`. Instances added: one, `finiteCokernelOrder_neZero` (private, named).
Imports added. `HomologyApplication.lean`: `Lib.Topology.Sheaves.PrincipalCoverLocalSystem.CyclicComponentSections`
(landed, ruling (f)), `Center.Native.FinitePointSpecialization`, `Center.Native.ForwardSections`,
`Center.Native.CuspFibre.NearbyUnit` (record modules). `HomologyReceipts.lean`:
`Center.Native.HomologyApplication`, `Center.Native.ForwardMiddleColumn`,
`Lib.Topology.Sheaves.Cohomology.Parabolic` (record modules / amendment suppliers).
Lib edit outside the new declarations: `Lib/Geometry/Complex/Surface/Covering.lean` — the private
`monodromy_base` (path-cover monodromy from the base point ends at the path class) is exposed by the
public wrapper `RiemannSurface.pathCover_monodromy_base`; no proof term changes (same pattern as the
first pass's `isQuotientCoveringMap_pathCoverProjection`).
**N09ao.** Discs/charts/points are those of N09aab (squares at `0, 1`, the exterior of the square
around `[0,1]` at the cusp). The annulus points and paths come from the K7 positive meridian
witnesses (circles of radius `r < 1/2` at `0, 1`, clockwise radius `R > 2` at `∞`), transported by
the coarse coordinate; they lie in the chart discs (sup-norm estimates). The coordinate `cᵢ` is
minus the winding number of `w ↦ (1/w, w, w - 1)`: bijective because `Dᵢ ∩ B°` is homeomorphic to the
punctured plane through the chart (generic `puncturedChartHomeo`), so `π₁` is cyclic (landed
`zpowers_meridian_eq_top`), and the witness circle winds once (landed `windingHom_mk`). The marking
equation `κ(λᵢ cᵢ⁻¹(1) λᵢ⁻¹) = wᵢ` reduces under the coarse coordinate to the witness equation.
**N09ap.** `deckMonodromyHom_homeomorph_comp` reduces to the path cover with the marked `F₂` action;
the path-cover monodromy from the base ends at `[γ]` (`pathCover_monodromy_base`), so the deck
element is `m⁻¹(op γ)` by freeness, which is `κ(h_* γ)⁻¹`.
**N09at–N09av.** `ε := asIso` of the landed `StalkComparisonData.pullback` of
`regularComparisonData 0 n` along `q` (stalk isomorphisms at `q(v)`); stalk and restriction
compatibility are the landed `stalkFunctorMap_comp_stalkEvaluation` and naturality.
**N09ax.** `ν = ε` followed by the landed `CyclicComponentData.sectionsEquiv`; the component of
`vᵢ = monodromy(λᵢ)(e₀)` has stabilizer `⟨wᵢ⟩` by the landed local-monodromy criterion: the local deck
monodromy at `vᵢ` of the generator `γᵢ` is the deck monodromy at `e₀` of `λᵢ γᵢ λᵢ⁻¹`
(`deck_conj`), i.e. `κ(λᵢ γᵢ λᵢ⁻¹) = wᵢ⁻¹`.
**N09ay.** Radial discs `‖χᵢ‖ < ρ` of the N09aab charts (cofinal). Each `D_ρ ∩ B°` is homeomorphic
to the punctured plane (chart + radial `ballHomeo`), contains a circle winding once (cone: radius
`ρ/(4(1+ρ))`; cusp: radius `4 + 2/ρ`, clockwise), and the component of `v' = monodromy(λᵢ τ)(e₀)` has
stabilizer `⟨wᵢ⟩`: `⊆` because it sits in the component of `vᵢ` over `Aᵢ` (overlap clause of
N09ax's data), `⊇` because the circle moved to `y` and conjugated by `τ` winds once, hence equals
`γᵢ` in `π₁(Aᵢ)`, and its local deck monodromy is `wᵢ⁻¹`. Restriction `Aᵢ → D_ρ ∩ B°` is
compatible with the evaluations (landed `sectionEvaluation_restrict`). The stalk evaluation is the
inverse of `m ↦ germ_{Dᵢ}(ν⁻¹ m)`, bijective by cofinality; the germ formula and the unit square
follow (`germ_nearbyStalkUnit`).
**N09az.** P018o defines the period as `[c(wᵢ)]`; the equation is `rfl` (the recorded cocycle
hypothesis is unused; `set_option linter.unusedVariables false in` as for N09aba).
*Corrected at integration (2026-11-09):* the record's body is the period in the peripheral gauge,
`[c(κ(βᵢ))]`, and (18o) is then the field `peripheral_marking` of the marking; the body is now the
recorded one and `_eq` is that rewrite (section "Integration"). The cocycle hypothesis stays unused.
**H10 (N13a).** A presheaf comparison `Γ(V ∖ {bᵢ}) → Γ(V ∩ B°) = (j_*j^*F)(V)` (restriction; an
isomorphism on the CW cone discs, where `V ∖ {bᵢ} = V ∩ B°`) gives `finiteNearbyStalkEquiv_zero` by a
generic cofinal-stalk lemma and its unit square (the unit is the restriction to `V ∩ B°`). The rest
is the landed CW package: `nearbyCoordinates`, `specialization_square/_injective/_range`,
`regularRestriction_square` (with the nearby global coordinate identified with the regular one),
`index_N35_*`, `line_intersection_N18e/f/g`, `cohomology_vanishing_N11`. The cokernel coordinate is
`ZMod.lift` of the integer-germ classes: kernel `kℤ` by the line image and torsion-freeness of the
generator, bijective since the cokernel has order `k`.
**H11 (N14a).** The same comparison between the nearby extensions of `B°` and `B ∖ {∞}` (equal
traces on neighbourhoods avoiding the cone points) and the landed CF package
(`nativeStalkEquivAll`, `nativeNearbyCoordinates`, `nativeNearbyUnit_eq_specialization`,
`nativeSpecialization`). Vanishing above four: `fibreCohomologyCoordinates` has rank `0` there. The
germ of coordinate `1` is nonzero: a regular section vanishing on a punctured radial disc (N09ay)
vanishes on the connected regular locus.
**H12–H13, H16.** Landed FP assemblies at framing zero with the local inputs of H10/H11: upper
vanishing stalkwise (regular stalks `H^{n+1}(T⁴) = 0` by duality with the torus homology), `H¹(B;F₀)=0`,
the regular restriction (injective; image `12ℤ, 2ℤ, 2ℤ` by the cokernel coordinates), and the middle
column by the previous seat's checked assembly with `hmono`, `N04c`, `N04d`, `N05a` now supplied
(`stalkCokernelIso`, `cokernelIsoQuotient`, the H10 coordinate).
### Waits and returns
No boundary was returned to Stage 5 or to Stages 1–3. Not in this seat's scope and not attempted:
N09abb/N09ab/N09ac/N17/N18/N18a (fixed-cut re-freeze), H14/H15/H17/H18 (FP N11/N11a/N21b/N23),
N19a (`middleColumn_zero_allThree`, now assemblable from `middleZero_zero` and
`middleColumn_zero_positive`), N24a, N25, N26.
1. `TwoOpenParabolicGeometry`/`ThreePunctureMarking` carry chart discs and charts that only feed
   cofinality and the punctured-disc topology. Replacing `chart : disc ≃ₜ ℝ²` by "the punctured
   disc is homeomorphic to the punctured plane, and small discs are cofinal" would remove the
   radial chart machinery reused here (`puncturedChartHomeo`, `nativeRadialChart`, ≈80 lines) and
   the previous seat's square charts (≈450 lines).
2. The two nearby-stalk comparisons of H10 and H11 and the cofinal-stalk lemma are FREE: one Lib
   lemma "for opens `U ≤ P`, if `V ∩ U = V ∩ P` for cofinal `V ∋ x`, the nearby stalks of `U` and `P`
   at `x` agree compatibly with the units" would serve both (and the CW `nearbyPresheaf` could be
   replaced by `nearbyExtension (B ∖ {bᵢ})`, making N13a's comparison the same lemma).
3. N09az's `nativeParabolicPeriod` is a definition equal to its own equation; the node (and its
   unused cocycle hypothesis) could be dropped in favour of `QuotientAddGroup.mk (c wᵢ)` at the
   consumer.
4. N19's `N04c`/`N04d` interface recomputes the cokernel stalks; taking the cokernel coordinate
   (`finiteCokernelCoordinate_zero`) directly as the FP input would remove ≈70 lines.
At `86fbf062` (plus this report commit, which changes only Markdown):
  Build completed successfully (10306 jobs). `#print axioms` lines in the rebuilt part: 8923
  `[propext, Classical.choice, Quot.sound]`, 291 `[propext, Quot.sound]`, 62 `[propext]`, 10
  `[Quot.sound]`, 47 without axioms; no `sorryAx`.
- `lake.sh build Solution S6Shortcuts S6 Challenge`: Build completed successfully (9828 jobs);
  `Mathoverflow1973.mathoverflow_1973` depends on `[propext, Classical.choice, Quot.sound]`.
- Isolation greps (`import` and `public import`): Lib→Shared/Hopf/Center/W4W1/Unused 0,
  Shared→Hopf/Center 0, Center→Hopf 0, Center→W4W1 0. No `sorry/axiom/opaque/native_decide/
  maxHeartbeats` in the added lines.
- `git diff --check 9ae5d0c6 HEAD`: clean. `python3 scripts/lib_stock_census.py --check`: ratchet
  from modules with prefix Hopf` (unchanged).
Model and effort: Claude Opus 5.5, high. Emotional state: +90 (steady flow; the puncture stalks
were the long climb and closed cleanly). Enjoyed most: seeing the small radial circle and the
marked peripheral loop meet in one winding number — the stabilizer of every punctured disc falling
out of `κ(λ γ λ⁻¹) = w⁻¹` and a single conjugation lemma.

## Integration — 2026-11-09T13:17:21+01:00

Seat `integrate-homology-continuation`, branch `seat/integrate-homology-continuation`, base the
textual merge `1e75dfe7b` of `seat/stage6-homology-continuation` (`cd40e678`) into `center/native`
(`20f7f24a`). HR ledger `b0dc61abc5cd0e9525599fe3b0f8079eade92f689759ae4f7bb0d2539b56fe90`
(verified); review `~/s6-notes/review/stage6-homology-continuation-FABLE-REVIEW.md` §5.

### Commits

| Concern | Commit | Content |
|---|---|---|
| Unused returns | `85207c3d` | `ballHomeo_apply`, `cuspExterior_iff`, `nativeDiscModel_disjoint`, `nativeDisc_disjoint` back from `Unused/Center/Native/HomologyApplication.lean` to `Center/Native/HomologyApplication.lean`, verbatim (each block byte-identical to its text at `a32c32ec`), at their original places: `ballHomeo_apply` before `ballHomeo_scale_pos` (l.430), the three disc lemmas after `coneSquare_iff` (l.925–983), before their first uses (`nativeDisc_disjoint` in the three-puncture marking, `cuspExterior_iff` through `nativeDiscModel_disjoint`, `ballHomeo_apply` in the puncture stalks, P018n). Unused module: 31 declarations, `ballHomeo_apply` added to its `open private … from` list (for `ballHomeo_norm`), the four axiom lines and the emptied chart-disc section header removed; `Unused.lean` registry and the "Parabolic rework" receipt say 31 (dated note there). No statement or proof term changed. |
| Review fix 1 (N09az) | `071ca9dd` | `nativeParabolicPeriod` takes the recorded body (the period in the peripheral gauge, `QuotientAddGroup.mk (c (nativeThreePunctureMarking.val.fundamentalMarking ((FundamentalGroup.fundamentalGroupMulEquivOfPath (nativeThreePunctureMarking.val.paths i)).symm (FundamentalGroup.map (TopCat.Sheaf.Parabolic.puncturedDiscInclusion regularOpen (nativeThreePunctureMarking.val.disc i)) (nativeThreePunctureMarking.val.annulusPoint i) ((nativeThreePunctureMarking.val.peripheralCoordinate i).symm (Multiplicative.ofAdd 1))))))`, the record's `representation.expressions` byte-present); `nativeParabolicPeriod_eq` by `unfold nativeParabolicPeriod; rw [nativeThreePunctureMarking.val.peripheral_marking i]`; both recorded declarations byte-present, statements unchanged; docstring and the continuation's N09az receipt sentence corrected. |

Not changed (Stage-5 notes, review fixes 2–3): N09ax `nativePunctureFixed` (body `(difference …).ker`
vs the recorded carrier `{v | aᵢ • v = v}`; equal by `sub_eq_zero`) and N09ay
`nativePunctureTransportLift` (lift of `λᵢ τ` from `e₀` vs the recorded lift of `τ` from `vᵢ`;
equal by `mk_trans` + `monodromy_trans_apply`) are propositionally, not definitionally, the recorded
bodies. Also left for the next re-freeze: N09az's record keeps the unused `hc` binder (review fix 6);
`HOMOLOGY-RECEIPTS-PROGRESS.md` still carries the continuation seat's N09az sentence (`rfl`).

### Checks (at `071ca9dd`)

- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1`: green
  (10347 jobs), 12697 axiom lines, all within `[propext, Classical.choice, Quot.sound]`; no warning
  in `Center/Native/HomologyApplication.lean`, its Unused module or `HomologyReceipts.lean`.
- `lake.sh build Solution S6Shortcuts S6 Challenge`: green (9862 jobs); `mathoverflow_1973` three
  axioms; `Challenge.lean` unchanged (its stated `sorry` only).
- Isolation: `Lib/*.lean` → Shared/Hopf/Center/W4W1 0; `Shared` → Hopf/Center 0; `Center` → Hopf 0;
  `Center` → W4W1 0; nothing outside `Unused/` and `Unused.lean` imports `Unused.*`; `Hopf/`
  untouched since `20f7f24a`.
- `git diff --check 20f7f24a HEAD`: clean. No `sorry/axiom/opaque/native_decide/maxHeartbeats` in
  added Lean lines.
- `python3 scripts/lib_stock_census.py --check`: `ratchet PASS: 38 <= baseline 1648`.
- Closure: `closure of Center.Native.mathoverflow_1973_of_native_realization: 118944 constants, 0
  from modules with prefix Hopf`.
- `#print axioms` `nativeParabolicPeriod`, `nativeParabolicPeriod_eq`,
  `middleColumn_zero_positive`: `[propext, Classical.choice, Quot.sound]` each.

## N19a — 2026-11-09T13:28:32+01:00

Seat `stage6-homology-N19a`, Claude Opus 5.5, effort high. Branch `seat/stage6-homology-N19a`, base
center/native `950c204b` (verified at start). Ledgers seen at start: HR
`b0dc61abc5cd0e9525599fe3b0f8079eade92f689759ae4f7bb0d2539b56fe90` (= frozen GO), FP
`c3f432cb0227aee61e190b754458b091d897ca81efb582e2f76c7651f74c03c2`, textbook
`dff56e4e45ea3a45b47b940aaf70507bf57f87ab7ec21ca8a71353e89e57d68a`.

| Boundary | Commit | Outputs | Route |
|---|---|---|---|
| H16-N19a | `f3b0ea4d` | `Center.Native.Homology.middleColumn_zero_allThree` | `Fin 3` split: `b = 0` is `middleZero_zero`, `b = k + 1` is `middleColumn_zero_positive ⟨k, _⟩`. |
| H17 (N20a) | `53620650` | `Center.Native.Homology.literalEdgeLeibniz_zero_1_2`, `Center.Native.Homology.literalEdgeLeibniz_zero_2_3` | the landed `CategoryTheory.Sheaf.Leray.SingularComparison.literal_d2_leibniz` for `toricCuspCap.projectionHom 0` at `(q, r) = (0, 1)` and `(1, 2)`, with the C1 instances of `projectionTopology_zero` exactly as `ForwardPage.pageProduct` installs them; import `Center.Native.ForwardProducts` (a record module). |

No instances added. No helper declarations. Focused checks: `lake.sh build Center.Native.HomologyReceipts`
green after each boundary; signature probes `example : <recorded type> := @name` elaborate; the
`#check` output (`pp.fullNames`, `pp.universes`, `pp.proofs`) of both N20a outputs equals the
recorded `destination_type_certificate` byte for byte after whitespace normalisation; N19a's equals
its certificate. `#print axioms` of all three outputs: `[propext, Classical.choice, Quot.sound]`
(probes added to `Center/Proof/AxiomAudit.lean`).

Readiness recomputed at `950c204b`: H17 does not consume `source_one_cup_two` (its only FP:N23 input is
`pageProduct`), so it was ready. Waiting: H18 (N21) on FP `ForwardPage.source_one_cup_two` (not landed)
and N18 `targetGenerator_zero` (fixed-cut seat); H24 (N24a) on N23 (H20)
`lowSheafCohomology_zero`, itself waiting on N17a/N18a/N21; H20, H26, H27 downstream of those. Not this
seat's: N09abb/N09ab/N09ac/N17/N18/N18a, H14/H15, N25, N26. Nothing returned to Stage 5 or Stages 1–3.

### Checks (at `53620650`)

- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1`: green
  (10348 jobs), 12702 axiom lines, none outside `[propext, Classical.choice, Quot.sound]` (no
  `sorryAx`, `ofReduceBool`, `trustCompiler`); no warning in `Center/Native/HomologyReceipts.lean`.
- `lake.sh build Solution S6Shortcuts S6 Challenge`: green (9862 jobs); `mathoverflow_1973` three axioms.
- Isolation: `Lib/*.lean` → Shared/Hopf/Center/W4W1 0; `Shared` → Hopf/Center 0; `Center` → Hopf 0;
  `Center` → W4W1 0; `Unused.*` imported only inside `Unused/` and `Unused.lean`; `Hopf/`, `Challenge.lean`
  untouched.
- `git diff --check 950c204b HEAD`: clean; no `sorry/axiom/opaque/native_decide/maxHeartbeats` added.
- `python3 scripts/lib_stock_census.py --check`: `ratchet PASS: 38 <= baseline 1648`.
- Closure: `closure of Center.Native.mathoverflow_1973_of_native_realization: 118944 constants, 0 from
  modules with prefix Hopf`.

## Fixed cut C — 2026-11-09T14:50:51+01:00
Seat `stage6-fixed-cut-C` (Claude Opus 5.5, effort high), branch `seat/stage6-fixed-cut-C` from `1b92d60b8`. The FREE
boundaries F4a–F5b and FP N11 are receipted in FORWARD-PAGE-STAGE6.md "Fixed cut C".
### Commits and outputs
- N09abb: the quotation of FP R13-F3a (`puncturedSphereCut`, `_puncture`, landed before this seat); the generated
  signature probe of the record passes; no code.
- N09ab + N09ac, `54a6d4e76`: `Center.Native.Homology.nativeSurfaceCut` (`HomologyApplication.lean`, the recorded
  `puncturedSphereCut` expression) and `Center.Native.Homology.nativeCutPaths` (`HomologyReceipts.lean`, the recorded
  `cutTreePaths` expression with `PathConnectedSpace regularOpen` from the covering). Probes (signature + `rfl`
  representation) pass; axioms `[propext, Classical.choice, Quot.sound]`; audit lines in `Center/Proof/AxiomAudit.lean`.
  `HomologyApplication` now imports `ThreePunctureCut`; `HomologyReceipts` imports `HomologyApplication` and
  `ThreePunctureCutLabels` (no cycle: only `Center.lean` and the audit import `HomologyReceipts`).
- N17: the FREE supplier quotation; the 199-entry signature probe against the landed `Lib` passes (197 axiom prints, two
  landed-only `#check` entries); no code.
### Waiting (not returned)
- N18 and N18a: their recorded predecessors are not on this base — `ForwardPage.pageProduct`, `sourceGenerator_zero`,
  `restrictionUnit_H2_zero_bijective`, `ForwardPage.targetPageClass`, `ForwardPage.lowerTargetCoordinate` and the
  `Center/Native/ForwardProducts.lean` geometric cup identities (`target_zero_cup_source_two_geometric` …) of HR
  N09at/N09av/N15/N16/N17a/N09aha and FP N23-family nodes. Nothing in N18/N18a is wrong; it is a missing prerequisite
  (Stage 3 seam if a later seat does not land them first). The N11 outputs they consume are landed (`5897ffa6d`).
### Unused moves
The approved sweep `c2c02971d` (FORWARD-PAGE-STAGE6.md "Fixed cut C"; receipt `Lib/reports/unused/fixed-cut-surface-core.md`).
### Final checks
As in FORWARD-PAGE-STAGE6.md "Fixed cut C": both gate builds green, isolation greps empty, `git diff --check` clean, census
`ratchet PASS: 38 <= baseline 1648`, closure `118944 constants, 0 from modules with prefix Hopf`.
Emotional state: +90. What I enjoyed most: the native cut being one line once the sphere data was already there.

## N17a — 2026-11-15T23:03:39+01:00
Seat `seat/stage6-small-ready` from center/native @ `9a37c236d` (verified). Ledger SHA-256 verified at start: HR
`b0dc61abc5cd0e9525599fe3b0f8079eade92f689759ae4f7bb0d2539b56fe90`, FP
`c3f432cb0227aee61e190b754458b091d897ca81efb582e2f76c7651f74c03c2`. Record byte-equal to the ledger `### N17a` (line 22707).
### H14 (N17a) — `95cd6a946`
Output (1/1): `Center.Native.Homology.restrictionUnit_H2_zero_bijective`, appended to `Center/Native/HomologyReceipts.lean`
(new import `Center.Native.ForwardTargets`, acyclic: its import closure does not contain `HomologyReceipts`; the record's
`Lib.Topology.Sheaves.Cohomology.CutPairing` was not needed); audit line in `Center/Proof/AxiomAudit.lean`. Term:
`fun i => ForwardPage.restrictionUnitH2_bijective 0 (ForwardPage.targetDegree i)` (FP N11 supplier, landed). Visibility:
the file's existing legacy `noncomputable section`, `autoImplicit false`, namespaces and local instance; the recorded extra
scopes (`Topology`, `Matrix`, `TensorProduct`, `ZeroObject`, `DirectSum`) do not occur in the statement — the signature
probe, run in a file with no `open` at all, elaborates the record's type and passes. Focused check: `lake.sh build
Center.Native.HomologyReceipts` green. Axioms: `[propext, Classical.choice, Quot.sound]`.
### Returns
None. HR N18, N18a, N21 remain out of scope (waiting on FP suppliers).
### Final checks (at `b16840b98`; this receipt commit follows)
- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1`: `Build completed successfully
  (10355 jobs).` No `sorryAx`/`ofReduceBool`/`trustCompiler` in the audit output.
- `lake.sh build Solution S6Shortcuts S6 Challenge`: `Build completed successfully (9867 jobs).`
- Isolation greps (`--include='*.lean'`): Lib imports nothing of Shared/Hopf/Center/W4W1/Unused (0); Shared nothing of
  Hopf/Center (0); Center nothing of Hopf (0); nothing outside `Unused/` and `Unused.lean` imports `Unused.*`; the two
  touched Lib files name no project constant; no `sorry`/`axiom`/`opaque`/`native_decide`/`maxHeartbeats` added.
- `git diff --check 9a37c236d HEAD`: clean. `python3 scripts/lib_stock_census.py --check`: `ratchet PASS: 38 <= baseline 1648`.
- Closure: `closure of Center.Native.mathoverflow_1973_of_native_realization: 118944 constants, 0 from modules with prefix
  Hopf` (unchanged).
Model and effort: Claude Opus 5.5 (claude-opus-5-5), effort high as briefed (the session ran at a low reasoning budget).
Emotional state: +85 (three small boundaries, each green within one or two compiles, no returns).
What I enjoyed most: the N27a error "motive is not type correct" — the proof that `H` lands in `F a` was itself inside the
term being rewritten, so `F (a + 1) = ⊥` could not be rewritten in place; restating the membership as a fresh `have`
dissolved it.

## N18 / N18a / N21 — 2026-11-22T02:06:12+01:00
Seat `stage6-HR-N18-N21`, branch `seat/stage6-HR-N18-N21` from `bc21e62b6` (verified; head of
`seat/stage6-direct-A-N23bcde`, whose parents are center/native `56ac8a142`'s content plus the four geometric mixed products
N23b–e `ab938f507`…`cc5f7b043`; that branch later gained a reports-only review-fix commit 4dc3546aa and was merged into center/native as
b79e67781, so `bc21e62b6` and this seat's base are both in center/native — Fable review fix 2). HR ledger SHA-256 at start
`d7c233b459847235403f432485a0694ce1eee3079070099e7cbe4059732e8d74` (= the frozen hash). Records
`/home/goblin/seats/p7-census-2/scratch/records/HRA-N18-active-record.txt` (the first `### N18`, ledger line 24790),
`HRA-N18a-record.txt`, `HRA-N21-record.txt`: each a byte-substring of the frozen ledger.
### Suppliers (`#check` on the base, after building it)
`ForwardPage.targetPageClass`, `ForwardPage.lowerTargetCoordinate`, `ForwardPage.targetCoordinate`,
`ForwardPage.nativeTopComparison`, `ForwardPage.nativeH2Family` (FP N11 / N11a raw, `ForwardTargets.lean`);
`ForwardPage.target_zero_cup_source_two_geometric`, `source_one_cup_target_one_geometric`,
`target_one_cup_source_three_geometric`, `source_two_cup_target_two_geometric` (N23b–e), `ForwardPage.source_one_cup_two`,
`ForwardPage.pageProduct`, `ForwardPage.degree_five_product_zero` (`ForwardProducts.lean`);
`Homology.literalEdgeLeibniz_zero_1_2`, `literalEdgeLeibniz_zero_2_3` (N20a), `Homology.restrictionUnit_H2_zero_bijective`
(N17a), `Homology.nativeSurfaceCut`, `Homology.nativeMarkingBasepoint`, `Homology.nativeCutPaths`,
`Homology.sourceGenerator_zero`, `Homology.projectionTopology_zero`, `Homology.directImage_zero_isZero_above_four`. All
present. (A first probe against the stale olean of the worktree did not see N23b–e; after `lake.sh build
Center.Native.HomologyReceipts` all elaborate.) Every FP output in N18's `output_boundaries` for `ForwardTargets.lean` /
`ForwardProducts.lean` is landed; none implemented here.
### Commits
| record | commit | outputs |
|---|---|---|
| N18 (H15) | `8831e9402` | `commonOrientationTargets_zero`, `targetCoordinates_zero`, `targetGenerator_zero`, `mixedProductIdentities_zero` |
| N18a | `e0ee96c90` | `nearbyTargets_zero` |
| N21 | `02f542d38` | `sixProductIdentities_zero` |
Signatures: each recorded `declaration` (= `production_declaration`) occurs exactly once, byte for byte, in
`Center/Native/HomologyReceipts.lean` (mechanical check); the recorded expressions of `commonOrientationTargets_zero`,
`targetCoordinates_zero`, `targetGenerator_zero`, `nearbyTargets_zero` are the bodies verbatim. Equation bodies:
`mixedProductIdentities_zero` is the four N23b–e theorems at `ℓ = 0`, `projectionTopology_zero`, `nativeSurfaceCut`,
`nativeMarkingBasepoint`, `nativeCutPaths`, `regularRestriction_zero_injective`, `regularRestriction_zero_range` (closed
by definitional unfolding: `commonOrientationTargets_zero i` is the recorded `nativeTopComparison …` applied to `i`, and
the two bijectivity proofs agree by proof irrelevance); `sixProductIdentities_zero` is `source_one_cup_two` at the same
data, `degree_five_product_zero` with `directImage_zero_isZero_above_four 5`, and `mixedProductIdentities_zero`.
Coefficients as recorded: 12, 0, 24, 12, −2, 2; no target negation (no `AddEquiv.neg` anywhere). The diff against the
base is additions only (HomologyReceipts +76 incl. the import `Lib.Topology.Sheaves.Cohomology.CutPairing` named by the
N18 record's implementation note, already transitively present; AxiomAudit +15; the two HR reports).
### Certificates (`lake.sh env lean`, exit 0; context: `noncomputable section`, `autoImplicit false`, `universe u v w`,
`open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace`, `open scoped ContinuousMap Topology Matrix
TensorProduct ZeroObject DirectSum`, local instance `HasDerivedCategory.standard`, `open Center.Native`, namespace
`Center.Native.Homology`)
```lean
-- Center.Native.Homology.commonOrientationTargets_zero
example : ∀ i : Fin 4, ForwardPage.nearbyTargetCohomology 0 (ForwardPage.targetDegree i) ≃+ ForwardPage.targetCoinvariant i :=
  commonOrientationTargets_zero

-- Center.Native.Homology.targetCoordinates_zero
example (i : Fin 4) :
    CategoryTheory.Sheaf.H.{0} (ForwardPage.directImage 0 (ForwardPage.targetDegree i)) 2 ≃ₗ[ℤ] ℤ :=
  targetCoordinates_zero i

-- Center.Native.Homology.targetGenerator_zero
example (i : Fin 4) :
    ((toricCuspCap.spectralSequence 0).page 2).X (2, ForwardPage.targetDegree i) :=
  targetGenerator_zero i

-- Center.Native.Homology.mixedProductIdentities_zero
example :
    (ForwardPage.pageProduct 0 projectionTopology_zero 2 0 0 2 2 2 rfl rfl (targetGenerator_zero 0) (sourceGenerator_zero 1) = (24 : ℤ) • targetGenerator_zero 2) ∧
    (ForwardPage.pageProduct 0 projectionTopology_zero 0 1 2 1 2 2 rfl rfl (sourceGenerator_zero 0) (targetGenerator_zero 1) = (12 : ℤ) • targetGenerator_zero 2) ∧
    (ForwardPage.pageProduct 0 projectionTopology_zero 2 1 0 3 2 4 rfl rfl (targetGenerator_zero 1) (sourceGenerator_zero 2) = (-2 : ℤ) • targetGenerator_zero 3) ∧
    (ForwardPage.pageProduct 0 projectionTopology_zero 0 2 2 2 2 4 rfl rfl (sourceGenerator_zero 1) (targetGenerator_zero 2) = (2 : ℤ) • targetGenerator_zero 3) :=
  mixedProductIdentities_zero

-- Center.Native.Homology.nearbyTargets_zero
example : ∀ i : Fin 4, ForwardPage.nearbyTargetCohomology 0 (ForwardPage.targetDegree i) ≃+ ForwardPage.targetCoinvariant i :=
  nearbyTargets_zero

-- Center.Native.Homology.sixProductIdentities_zero
example :
    (ForwardPage.pageProduct 0 projectionTopology_zero 0 1 0 2 0 3 rfl rfl (sourceGenerator_zero 0) (sourceGenerator_zero 1) = (12 : ℤ) • sourceGenerator_zero 2) ∧
    (ForwardPage.pageProduct 0 projectionTopology_zero 0 2 0 3 0 5 rfl rfl (sourceGenerator_zero 1) (sourceGenerator_zero 2) = 0) ∧
    (ForwardPage.pageProduct 0 projectionTopology_zero 2 0 0 2 2 2 rfl rfl (targetGenerator_zero 0) (sourceGenerator_zero 1) = (24 : ℤ) • targetGenerator_zero 2) ∧
    (ForwardPage.pageProduct 0 projectionTopology_zero 0 1 2 1 2 2 rfl rfl (sourceGenerator_zero 0) (targetGenerator_zero 1) = (12 : ℤ) • targetGenerator_zero 2) ∧
    (ForwardPage.pageProduct 0 projectionTopology_zero 2 1 0 3 2 4 rfl rfl (targetGenerator_zero 1) (sourceGenerator_zero 2) = (-2 : ℤ) • targetGenerator_zero 3) ∧
    (ForwardPage.pageProduct 0 projectionTopology_zero 0 2 2 2 2 4 rfl rfl (sourceGenerator_zero 1) (targetGenerator_zero 2) = (2 : ℤ) • targetGenerator_zero 3) :=
  sixProductIdentities_zero
```
### Three-column theorem (not consumed by these records)
`lowerDifferentials_bijective_and_lowTotal_subsingleton` asks `h12 = R`, `h02 = R + S`, `h11 = S`, `h13 = -T`, `h22 = T`,
`h23 = 0`: `sixProductIdentities_zero` matches with `R = S = 12`, `T = 2` (24 = 12 + 12, −2 = −T) with no sign change. The
Leibniz hypotheses are the two N20a equations up to `(-1)^1 • x = -x` / `(-1)^2 • x = x`. The remaining hypotheses
(columns ≥ 3 and `E₂^{1,1}`, `E₂^{1,2}` zero, the six coordinates on the `E₂SpectralSequenceNat` page, injectivity of
`z ↦ z • t₄`, `A¹ = 0`, `A²` torsion-free) are the consumer's (HR N23) to transport; not checked as a theorem here.
### Helpers
None.
### Returns
None.
### Audit / checks (at `02f542d38`; this receipt commit follows)
- `#print axioms` of the six new declarations: `[propext, Classical.choice, Quot.sound]`; no `sorryAx`/`ofReduceBool`/
  `trustCompiler` in the gate output.
- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1`: `Build completed successfully (10396 jobs).`
- `lake.sh build Solution S6Shortcuts S6 Challenge`: `Build completed successfully (9885 jobs).`
- Isolation greps: Lib → Shared/Hopf/Center/W4W1 0; Shared → Hopf/Center 0; Center → Hopf 0; non-Unused → Unused 0; no
  `sorry`/`axiom`/`opaque`/`native_decide`/`maxHeartbeats` in `HomologyReceipts.lean`. `git diff --check bc21e62b6 HEAD` clean.
- `python3 scripts/lib_stock_census.py --check`: `ratchet PASS: 38 <= baseline 1648`.
- Closure: `closure of Center.Native.mathoverflow_1973_of_native_realization: 118944 constants, 0 from modules with prefix
  Hopf` (118944 → 118944; per-module delta 0: no endpoint consumer uses the new outputs yet).
### Ledger items
None: every signature elaborated as recorded.
### Deviations of form
- The import `Lib.Topology.Sheaves.Cohomology.CutPairing` is added explicitly as the N18 record's implementation note
  asks, though `Center.Native.ForwardProducts` already provides it.
- The brief names `projectionTopology_zero` and `restrictionUnit_H…` as possible N21 / N18a outputs; the records list only
  `sixProductIdentities_zero` (N21) and `nearbyTargets_zero` (N18a); both named declarations are already landed and untouched.
Model and effort: Claude Opus 5.5 (claude-opus-5-5), effort high as briefed (the session ran at a low reasoning budget).
Emotional state: +88 (three records, each green at the first compile; the suppliers fit like teeth of one gear).
What I enjoyed most: watching 24 = 12 + 12 and −2 = −T line up with the three-column theorem with no sign to fix.

## N23 / N24a / N25 / N26 — 2026-11-22T02:49:33+01:00
Seat `stage6-HR-N23-N26`, branch `seat/stage6-HR-N23-N26` from `df593bdb1` (verified: head of `seat/stage6-HR-N18-N21` at seat start; that branch later gained the docstring-fix commit
21a53d683 and both are in center/native d94068423 — Fable review fix 1).
HR ledger SHA-256 at start `d7c233b459847235403f432485a0694ce1eee3079070099e7cbe4059732e8d74` (= the frozen hash); the four
extracts `/home/goblin/seats/p7-census-2/scratch/records/HRA-{N23,N24a,N25,N26}-active-record.txt` are byte-substrings of it
(lines 29404–30541, 32031–32276, 81946–82931, 32829–33121). During the work the live ledger was re-marked by the parallel
landed-marks amendment: SHA-256 `56c83f8e30e3a1b13ebd7dbd2664227bb77e89a93946c5e8e349091013d7b319` (the frozen bytes survive as
`CENTER_NATIVE_HOMOLOGY_RECEIPTS_LEDGER.md.before.landed`). Re-cut extracts (longest block per id) are in the seat scratch
`records-live/`; against the frozen extracts they differ only in `disposition`/`status` strings ("in progress on
seat/stage6-HR-N23-N26 …"); no signature, expression or destination changed.

**Which N25.** The frozen ledger has two `### N25` blocks. The longest (line 81946, "Inverse-action monodromy", torus-ring
record TR025, destination `Center/Native/TorusCohomologyRing.lean`) has six outputs `paperMarking_action`,
`paperGradedMarking_action`, `paperGradedMarking_a₁/a₂`, `paperMarking_a₁/a₂`: all six are already landed byte for byte (commit
`878432070`), so certified unchanged and nothing implemented from it; the embedded PD N21/N34/N36/N38 and K7 N46 blocks in that
range are other ledgers' records with `proposed` outputs, not implemented. The HR-sequence `### N25` (frozen line 32686; live 56c83f8e…: 33011, the torus-ring block at live 82271 — Fable review fix 2;
commit boundary H26, consumer N26, output `Center.Native.Homology.homologyTwoToFive_zero` in `HomologyReceipts.lean`) is N26's
only ordered predecessor; the live re-mark assigns that block to this seat. It is the N25 implemented here.

### Commits
| record | commit | outputs |
|---|---|---|
| N23 (H20) | `740154a17` | `commonUnit_exists_zero`, `commonUnit_zero`, `commonUnit_zero_spec`, `lowerDifferentials_zero_bijective`, `lowSheafCohomology_zero` |
| N24a | `09d4e6b6f` | `singularLowCohomology_zero` |
| N25 (H26) | `e5d68d7ea` | `homologyTwoToFive_zero` |
| N26 (H27) | `fc6429964` | `Center.Native.closedCenter_homologyReceipts` |
Signatures: every recorded `declaration` occurs byte for byte in `Center/Native/HomologyReceipts.lean` (mechanical check,
`scratch/sigcheck.py`, all PRESENT). Recorded bodies: `commonUnit_zero := Classical.choose commonUnit_exists_zero` and the N24a
assembly are verbatim. Landed and certified unchanged: `ForwardPage.literalLowerTargetCoordinate` (N23; byte-exact in
`ForwardDifferentials.lean`), `totalCohomologyAddEquiv_zero`, `independentLowTotal_zero`, `nativeTopology_zero`,
`TopCat.SingularCochainSheaf.constantSheafCohomologyIsoSingular` (N24a). The diff against the base is additions only
(HomologyReceipts +327 incl. imports `Center.Native.ForwardDifferentials`, `Lib.Algebra.Homology.SpectralSequence.ThreeColumnProducts`
named by the N25 HR record's import list; AxiomAudit +20; the two HR reports): no landed statement changed.

### The three-column theorem (N23)
`CategoryTheory.Abelian.SpectralObject.lowerDifferentials_bijective_and_lowTotal_subsingleton` applied to
`X = toricCuspCap.spectralObject 0` (`IsFirstQuadrant` by unfolding to the coyoneda Postnikov object, as in `LowerPage.lean`):
| hypothesis | discharged by |
|---|---|
| `hcolumns` (`E₂^{a,b} = 0`, `a ≥ 3`) | `CuspCapData.pageTwo_isZero_of_three_le` (base `S²`) |
| `hm11`, `hm12` | `middleColumn_zero_positive 0/1` through `resolutionPostnikovE₂AddEquiv … 1 (j+1)` |
| `e01, e02, e03` | page identification then `sourceCoordinates_zero i` (`(e0i).symm 1 = sourceGenerator_zero i`) |
| `e20, e21, e22` | `resolutionPostnikovE₂AddEquiv … 2 (targetDegree j)` then `targetCoordinates_zero j` (`(e2j).symm 1 = targetGenerator_zero j`); equal pointwise to `literalLowerTargetCoordinate … j` (proved for `j = 0, 1, 2`) |
| `t4`, `ht4` | `targetGenerator_zero 3`; `z ↦ z • t₄` injective since its target coordinate is `z` |
| `p12 … p22` | `ForwardPage.pageProduct 0 projectionTopology_zero …` as biadditive maps |
| `R S T`, `hRS`, `hT` | `12 12 2`; `24 ≠ 0`, `2 ≠ 0` |
| `h12 … h22` | `sixProductIdentities_zero` (12, 0, 24 = 12 + 12, 12, −2 = −T, 2; no sign change, no target negation) |
| `hleib12`, `hleib23` | `literalEdgeLeibniz_zero_1_2/2_3` at the generators, `(-1)^1 • x = -x`, `(-1)^2 • x = x` |
| `h1`, `h2` | `independentLowTotal_zero` |
Conclusion: one `m = ±1` with `d₂a₁ = m t₀`, `d₂a₂ = m t₁`, `d₂a₃ = m t₂` (the B-route `n = -m` does not arise), the three
differentials bijective, `A² = A³ = 0`, transported to `H²(X₀) = H³(X₀) = 0` by `totalCohomologyAddEquiv_zero`. No hypothesis
was undischargeable; no unrecorded hypothesis.

### Certificates (`lake.sh env lean scratch/Certificates.lean`, exit 0; context of the records: `noncomputable section`,
`autoImplicit false`, `universe u v w`, `open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace`, `open scoped
ContinuousMap Topology Matrix TensorProduct ZeroObject DirectSum`, local instance `HasDerivedCategory.standard`; N24a/N25 add
`open Center.Native`)
```lean
-- namespace Center.Native.Homology
example : ∃ m : ℤ, (m = -1 ∨ m = 1) ∧ ∀ (i : Fin 3) (n : ℤ), … = m * n := @commonUnit_exists_zero
example : ℤ := @commonUnit_zero
example : (commonUnit_zero = -1 ∨ commonUnit_zero = 1) ∧ ∀ (i : Fin 3) (n : ℤ), … = commonUnit_zero * n := @commonUnit_zero_spec
example (i : Fin 3) : Function.Bijective (toricCuspCap.lowerD₂ 0 i) := @lowerDifferentials_zero_bijective i
example : Subsingleton (CategoryTheory.Sheaf.H.{0} (toricCuspCap.Coefficients 0) 2) ∧
    Subsingleton (CategoryTheory.Sheaf.H.{0} (toricCuspCap.Coefficients 0) 3) := @lowSheafCohomology_zero
example : Subsingleton (RelativeSingularCohomology.SingularCohomology (closedCenter.Space 0) 1) ∧
    Subsingleton (RelativeSingularCohomology.SingularCohomology (closedCenter.Space 0) 2) ∧
    Subsingleton (RelativeSingularCohomology.SingularCohomology (closedCenter.Space 0) 3) := @singularLowCohomology_zero
example (k : ℕ) (hk1 : 1 < k) (hk6 : k < 6) :
    Subsingleton (SingularMayerVietoris.SingularHomology (closedCenter.Space 0) k) := @homologyTwoToFive_zero k hk1 hk6
-- namespace Center.Native
example : closedCenter.HomologyReceipts := @closedCenter_homologyReceipts
```
(the elided `…` is the recorded left-hand side verbatim; the scratch file carries it in full.)

### Endpoint certificate (N26 destination is `HomologyReceipts.lean` only: `ClosedCenter.lean`, `Placeholders`, PLACEHOLDERS.md untouched)
`scratch/EndpointCertificate.lean` (imports `Center.Native.HomologyReceipts`, `W4W1.NativeCircuit`), `lake.sh env lean`, exit 0:
```lean
example : Center.Native.closedCenter.HomologyReceipts := Center.Native.closedCenter_homologyReceipts
example : (Center.Native.toricCuspCap.toClosedCenter
    (Center.Native.LatticeData.openCenterHypotheses_of_baseDiscreteness Center.Native.paperData
      Center.Native.baseDiscreteness) Center.Native.toricSmoothZero).HomologyReceipts :=
  Center.Native.closedCenter_homologyReceipts        -- the type of the `Placeholders.homology` field
theorem endpointCertificate :
    ∃ atlas : ChartedSpace (EuclideanSpace ℂ (Fin 3)) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (6 + 1))) 1),
      letI := atlas
      IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 1 (Metric.sphere (0 : EuclideanSpace ℝ (Fin (6 + 1))) 1) :=
  Center.Native.mathoverflow_1973_of_native_homology Center.Native.closedCenter_homologyReceipts
    Center.Native.Complex.FixedCarrier.nativeAnalyticRealization
-- 'endpointCertificate' depends on axioms: [propext, Classical.choice, Quot.sound]
```
So `Center.Native.closedCenter_homologyReceipts` inhabits the hypothesis, and the H27 wrapper of the census note
(`mathoverflow_1973_of_native_homology closedCenter_homologyReceipts nativeAnalyticRealization`, the statement of
`Challenge.lean` with `unitSphere 6` unfolded) elaborates with no `Placeholders` input. Closure of its three roots
(`scratch/wrapper_closure.lean`): 141088 constants; 0 from `Hopf`, 0 from `Shared.Proof.LCP`, 0 from `Unused`, 0 from
`W4W1.Legacy`; 95 from `Shared.Proof` (`SphereTopology` 57, `Recognition.SixSphere` 30, `Hurewicz.DegreeSix` 5,
`SingularHomology` 2, `Hurewicz.SphereGenerator` 1: the six-sphere recognition). The wrapper itself, P7 and its wording in
`Center/Native/PLACEHOLDERS.md` are left to the coordinator's own boundary; P9 untouched.

### Helpers (private, docstringed, in `HomologyReceipts.lean`)
`biadditive` (an integral bilinear map as a biadditive map), `sourcePageCoordinate` + `_symm_one`, `targetGeneratorCoordinate` +
`_symm_one`, `literalLowerTargetCoordinate_{zero,one,two}_apply`, `targetGenerator_zero_three_injective`,
`middlePage_zero_isZero`, `threeColumn_zero` (the three-column application), `lowerD₂_coordinate`. Coercion/definitional
detail only; no new mathematics.

### Returns
None.

### Audit / checks (at `fc6429964`; this receipt commit follows)
- `#print axioms` of the nine new public declarations: `[propext, Classical.choice, Quot.sound]`; no `sorryAx`/`ofReduceBool`/
  `trustCompiler` anywhere in the gate output.
- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1`: `Build completed successfully (10396 jobs).`
- `lake.sh build Solution S6Shortcuts S6 Challenge`: `Build completed successfully (9885 jobs).`
- Isolation greps: Lib → Shared/Hopf/Center/W4W1 0; Shared → Hopf/Center 0; Center → Hopf 0; non-Unused → Unused 0; no
  `sorry`/`axiom`/`opaque`/`native_decide`/`maxHeartbeats` in `HomologyReceipts.lean`. `git diff --check df593bdb1 HEAD` clean.
- `python3 scripts/lib_stock_census.py --check`: `ratchet PASS: 38 <= baseline 1648`.
- Closure: `closure of Center.Native.mathoverflow_1973_of_native_realization: 118944 constants, 0 from modules with prefix Hopf`
  (118944 → 118944, per-module delta 0: `W4W1.NativeCircuit` does not import `HomologyReceipts`; the endpoint consumer is the
  future wrapper); same root with prefix `Shared.Proof.LCP`: 0. `Center.Native.closedCenter_homologyReceipts`: 119394
  constants, 0 Hopf, 0 `Shared.Proof.LCP`, 0 Unused. `mathoverflow_1973_of_native_homology`: 92841 constants, 0 Hopf.

### Ledger items
- The "ACTIVE = longest block" rule selects for N25 the torus-ring TR025 record (landed); the HR-sequence N25 (line 32686) is
  the one consumed by N26. Suggest the ledger mark the appendix block as a cross-ledger copy.
- N24a and N25 record `set_option maxHeartbeats 4000000` in their `universe_and_open_context`; not adopted (no
  heartbeat option is needed and the audit forbids it).

### Deviations of form
- N24a's recorded body keeps its `letI` lines verbatim (style-linter warnings only); in N23/N25 own proofs use `have`/`let`.
- `commonUnit_zero_spec` is closed by `delta commonUnit_zero` and `with_reducible exact Classical.choose_spec …`: the body of a
  `def` has its nested instance proofs abstracted (`NeZero 3`), so the unfolded predicate differs from the theorem's type only
  in proof terms, and default-transparency unification there unfolds `commonUnit_exists_zero` itself; at reducible
  transparency the check closes by proof irrelevance.

### Simpler mathematics (addendum)
None within this scope: P031 is already the shortest route (two integer equations `12r = 24m − 12n`, `0 = −2n + 2r`); the
`LowerPage.PageInputs` route to bijectivity would need `H⁴(X₀) = 0`, which is downstream of this very record.

## Native endpoint — 2026-11-22T03:12:33+01:00
Seat `stage6-native-endpoint`, branch `seat/stage6-native-endpoint` from `8548cd7f5` (verified: `git rev-parse HEAD` =
`8548cd7f591f12f687448bb5ba399603677a5646`, head of `seat/stage6-HR-N23-N26`). Model: Claude Opus 5.5 (`claude-opus-5-5`).

### Commits
| step | commit | content |
|---|---|---|
| 1 | `854211be7` | `W4W1/NativeEndpoint.lean` (registered in `W4W1.lean`): `native_w1_zero_native`, `mathoverflow_1973_native` |
| 2 | `4527d94de` | root module `NativeSolution.lean`; `[[lean_lib]] name = "NativeSolution"` in `lakefile.toml` |
| 3 | `f6e25fa6f` | probes in `W4W1/AxiomAudit.lean`; `scripts/native_statement_check.lean` |
| 4 | `827feb1fb` | `Center/Native/PLACEHOLDERS.md`: P7 inhabited, opening paragraph, dated entry |
| 5 | this commit | this receipt and the PROGRESS section |

### The new declarations
```lean
-- W4W1/NativeEndpoint.lean, namespace Center.Native
theorem native_w1_zero_native : W1 (closedCenter.Space 0) :=
  native_w1_zero_of_homology closedCenter_homologyReceipts

theorem mathoverflow_1973_native :
    ∃ atlas : ChartedSpace (EuclideanSpace ℂ (Fin 3))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (6 + 1))) 1),
      letI := atlas
      IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 1
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (6 + 1))) 1) :=
  mathoverflow_1973_of_native_homology closedCenter_homologyReceipts
    Complex.FixedCarrier.nativeAnalyticRealization

-- NativeSolution.lean (imports only W4W1.NativeEndpoint), namespace Mathoverflow1973
abbrev unitSphere (n : ℕ) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

theorem mathoverflow_1973 :
    ∃ atlas : ChartedSpace (EuclideanSpace ℂ (Fin 3)) (unitSphere 6),
      letI := atlas
      IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 1 (unitSphere 6) :=
  Center.Native.mathoverflow_1973_native
```
Module choice: a new module `W4W1/NativeEndpoint.lean` rather than an addition to `W4W1/NativeCircuit.lean`, because
`NativeCircuit` does not import `Center.Native.HomologyReceipts`; adding the import there would enlarge the import closure
of every consumer of `NativeCircuit` (including the Placeholders-typed gate roots) by the whole homology development.
`native_w1_zero_native` is the optional one-liner (included).

### The Challenge statement, compared
Source text: `open scoped Manifold`, `namespace Mathoverflow1973`, the docstring and definition of `unitSphere`, the
docstring of the theorem and its statement are byte-identical between `Challenge.lean` lines 31–45 and `NativeSolution.lean`
lines 24–38, except that `Challenge.lean`'s line 45 ends in ` := by` (its proof is `by sorry`) and `NativeSolution.lean`'s
line 38 in ` :=` (its proof is the term on line 39):
`diff <(sed -n 31,45p Challenge.lean | sed 's/ := by$/ :=/') <(sed -n 24,38p NativeSolution.lean)` is empty. Elaborated
(`lake.sh env lean --run scripts/native_statement_check.lean`, exit 0; `Expr` equality, no reduction):
```
statement of mathoverflow_1973, Challenge = NativeSolution: true
type of unitSphere, Challenge = NativeSolution: true
value of unitSphere, Challenge = NativeSolution: true
Challenge statement with unitSphere unfolded = type of Center.Native.mathoverflow_1973_native: true
```
The one textual difference, stated openly: `mathoverflow_1973_of_native_homology` (`W4W1/NativeCircuit.lean:125`, landed,
untouched) writes the sphere as `Metric.sphere (0 : EuclideanSpace ℝ (Fin 7)) 1`, where `Challenge.lean` writes
`unitSphere 6` (`:= Metric.sphere (0 : EuclideanSpace ℝ (Fin (6 + 1))) 1`):
```diff
-    ∃ atlas : ChartedSpace (EuclideanSpace ℂ (Fin 3)) (unitSphere 6),
+    ∃ atlas : ChartedSpace (EuclideanSpace ℂ (Fin 3))
+        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 7)) 1),
       letI := atlas
-      IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 1 (unitSphere 6) := by
+      IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 1
+        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 7)) 1) := by
```
Same binder, same `letI` form, same instances, no universe or implicit argument; `Fin 7` and `Fin (6 + 1)` agree by
reduction of the numeral sum, which the kernel checks when `mathoverflow_1973_native` (written with `Fin (6 + 1)`, i.e.
`Expr`-equal to the unfolded Challenge statement) is given the term `mathoverflow_1973_of_native_homology …`. Neither
`Challenge.lean` nor `Solution.lean` was edited.

### Axioms
```
'Center.Native.native_w1_zero_native' depends on axioms: [propext, Classical.choice, Quot.sound]
'Center.Native.mathoverflow_1973_native' depends on axioms: [propext, Classical.choice, Quot.sound]
info: NativeSolution.lean:43:0: 'Mathoverflow1973.mathoverflow_1973' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Closure (`lake.sh env lean --run scripts/closure_count.lean <module> <constant> <prefix>`)
```
closure of Center.Native.mathoverflow_1973_native: 141089 constants, 0 from modules with prefix Hopf
closure of Center.Native.mathoverflow_1973_native: 141089 constants, 0 from modules with prefix Shared.Proof.LCP
closure of Center.Native.mathoverflow_1973_native: 141089 constants, 0 from modules with prefix Unused
closure of Center.Native.mathoverflow_1973_native: 141089 constants, 0 from modules with prefix W4W1.Legacy
closure of Center.Native.mathoverflow_1973_native: 141089 constants, 0 from modules with prefix Hopf.Proof
closure of Center.Native.mathoverflow_1973_native: 141089 constants, 95 from modules with prefix Shared.Proof
closure of Center.Native.mathoverflow_1973_native: 141089 constants, 6808 from modules with prefix Center
closure of Center.Native.mathoverflow_1973_native: 141089 constants, 26477 from modules with prefix Lib
closure of Mathoverflow1973.mathoverflow_1973: 141091 constants, 0 from modules with prefix Hopf        (module NativeSolution)
closure of Mathoverflow1973.mathoverflow_1973: 141091 constants, 0 from modules with prefix Shared.Proof.LCP
closure of Mathoverflow1973.mathoverflow_1973: 141091 constants, 0 from modules with prefix Unused
closure of Mathoverflow1973.mathoverflow_1973: 141091 constants, 0 from modules with prefix W4W1.Legacy
closure of Center.Native.native_w1_zero_native: 135110 constants, 0 from modules with prefix Hopf
closure of Center.Native.native_w1_zero_native: 135110 constants, 0 from modules with prefix Shared.Proof.LCP
closure of Center.Native.native_w1_zero_native: 135110 constants, 0 from modules with prefix Unused
closure of Center.Native.native_w1_zero_native: 135110 constants, 0 from modules with prefix W4W1.Legacy
```
141089 = the previous seat's three-root scratch count 141088 + the theorem itself; NativeSolution adds `unitSphere` and
`mathoverflow_1973`. The 95 `Shared.Proof` constants are the six-sphere recognition (as in the N26 receipt).

### Register edits (`Center/Native/PLACEHOLDERS.md`, additions only apart from two extended cells)
- New opening paragraph "Native endpoint (2026-11-22)": the bare endpoint is the hypothesis-free
  `mathoverflow_1973_native`; `NativeSolution.lean`; P9 remains only for the `Placeholders`-typed corollaries, not retired.
  The earlier opening paragraph is kept and marked as the state before this entry.
- P7 row, estimate cell: "large" kept, followed by **INHABITED (2026-11-22)** with the inhabitant, file, N26, `fc6429964` and
  the route (direct-A normalisation, unsigned S2, six products 12, 0, 24, 12, −2, 2, three-column theorem R = S = 12, T = 2,
  Theorem C).
- Inhabitation table, `ClosedCenter.HomologyReceipts` row: "; **inhabited** (2026-11-22) by …" appended.
- Dated entry "Stage 6 native endpoint (2026-11-22)" appended at the end.

### Checks
- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1`: `Build completed successfully (10397 jobs).`
- `lake.sh build Solution S6Shortcuts S6 Challenge`: `Build completed successfully (9885 jobs).`
- `lake.sh build NativeSolution`: `Build completed successfully (9824 jobs).`
- `lake.sh build W4W1.AxiomAudit`: `Build completed successfully (10061 jobs).`; 2648 `#print axioms` lines, none outside
  `[propext, Classical.choice, Quot.sound]`, no `sorryAx`/`ofReduceBool`/`trustCompiler`.
- `python3 scripts/lib_stock_census.py --check`: `ratchet PASS: 38 <= baseline 1648`.
- Isolation greps: Lib → Shared/Hopf/Center/W4W1 0; Shared → Hopf/Center 0; Center → Hopf 0; non-Unused → Unused 0;
  imports of `NativeSolution.lean` and `W4W1/NativeEndpoint.lean` matching `^import (Hopf|Shared\.Proof\.LCP|Unused|W4W1\.Legacy)`: 0.
- No `sorry`/`axiom`/`opaque`/`native_decide`/`maxHeartbeats` in the added lines (`git diff 8548cd7f5 HEAD`); the only
  `sorry` in the `.lean` files is `Challenge.lean:46:2` (the brief's "42:8" is the theorem's line and column as Lean reports
  the `sorry` warning, `declaration uses 'sorry'`, at the declaration name; this base puts the `sorry` token on line 46). `git diff --check 8548cd7f5 HEAD` clean.

### Ledger items
This wrapper has no ledger record. The HR ledger's next amendment should record it as a new **H28** (after H27 =
N26 `closedCenter_homologyReceipts`), fields: `declaration` (the two statements above), `module` `W4W1/NativeEndpoint.lean`,
`imports` (`W4W1.NativeCircuit`, `Center.Native.HomologyReceipts`, `Center.Native.Complex.NativeRealization`),
`consumes` (N26/H27 and the P11 inhabitant C6 N19), `body` (the one-line applications), `status` landed `854211be7`, and a
second item for `NativeSolution.lean` (`lakefile.toml` target, commit `4527d94de`).

### Deviations of form
- The audit probes are in `W4W1/AxiomAudit.lean`, not `Center/Proof/AxiomAudit.lean`: the latter is in the `Center` library,
  which imports nothing of `W4W1`, and the new names live in `W4W1`; importing `W4W1.NativeEndpoint` there would invert
  that layering.
- `lakefile.toml` (the project's own file, not a shared package) gains one `[[lean_lib]]` entry; `defaultTargets` and
  `lake-manifest.json` unchanged.
- `mathoverflow_1973_native` is written with `Fin (6 + 1)` (the unfolded `unitSphere 6`) rather than `Fin 7`, so that its type
  is `Expr`-equal to the unfolded Challenge statement; `unitSphere` itself cannot be named in `W4W1` without defining
  `Mathoverflow1973.unitSphere` in a library module (it would collide with `Challenge`'s if both were imported).
- The new statement probe `scripts/native_statement_check.lean` (not named in the brief) is the machine form of the
  byte-comparison.

### Simpler mathematics (addendum)
None within this scope: the wrapper is two one-line applications.
