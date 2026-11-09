# K9 selected native round trip — Stage 6 receipt

Model: Claude Opus 5.5 (effort: high). Seat `seat/stage6-algebra-K9`, worktree
`/home/goblin/hopf-stage6-algebra-K9`. Dated 2026-11-09 (`date -Is`: 2026-11-09T00:23:01+01:00).

## Inputs verified before editing (2026-11-08T23:28:10+01:00)

- `sha256sum CENTER_NATIVE_SELECTED_ROUND_TRIP_LEDGER.md` =
  `e809ee7a70d170ba875baec4bba529e899f5c365d583bde66aec8363f1c54592` (equals the frozen GO hash).
- `git rev-parse HEAD` = `a82f0aaef880aae48c4c8024ae8c9ba45342e752` (center/native); status `?? SEAT.md`.

## Contract checks at the implementation HEAD

- **Signatures.** All 106 `Public declaration` signature blocks of ledger §2 occur verbatim
  (whitespace-normalized) in the destination files; all 54 representation bodies occur verbatim.
  The remaining representation block (the two N07 tests) is run below.
- **Supplier names.** All 138 reused names of the §3 manifests resolve at HEAD (`#check`).
- **Type witnesses.** All 215 distinct `example : (...) := @Name` witnesses of the ledger (§2
  details, §4.1, §4.2, §5), including the two N07 representation tests, elaborate together against
  `import Center` / `import Lib` at the implementation HEAD (exit 0, no error).
- **Retired citations** (N17, N31, N32, N33; nothing implemented), `#check` at HEAD, all resolve:
  `ComplexGeometry.CuspFilling.radial_exponential_not_holomorphic` (N17);
  `ComplexGeometry.translationClass_zero_iff`, `ComplexGeometry.translationClass_isotopy_iff`,
  `ComplexGeometry.translationClass_surjective`, `MappingTorus.LatticeModel.Data.defect_zero_smooth_iff`,
  `MappingTorus.LatticeModel.Data.smoothIsotopic_iff`, `MappingTorus.LatticeModel.Data.defect_surjective_smooth` (N31);
  `MappingTorus.LatticeModel.Data.isotopyClassEquiv`, `QuotientAddGroup.eq_iff_sub_mem` (N32);
  `TranslationRestriction.exact_on_subset` (N33); and the three K5 citations shared with N29,
  `Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.gauge_orbits`,
  `…AnnularAttachment.smooth_normal_form`, `…exact_native_smooth_receipt`. Their full type
  certificates are among the 215 witnesses above.

## Boundaries

Every implementation boundary is one commit, built green (`lake.sh build <module>` plus
`Center.Proof.AxiomAudit` resp. `Lib.AxiomAudit`, where every new output, including generated
constructors and projections, is probed with `#check` and `#print axioms`), in §3 order.

| Boundary | Nodes | Commit | Outputs | Focused check | Axioms |
|---|---|---|---|---|---|
| B01 | N01 | dce7cfc2 | `rationalFormInverse` | `Center.Native.Algebra.SelectedRoundTrip` green | ⊆ [propext, Classical.choice, Quot.sound] |
| B02 | N02, N03 | — (existing) | reuse only | names and witnesses resolve | landed |
| B03 | N04 | 072ae544 | `canonicalNativeCoordinates` | green | ⊆ standard |
| B04 | N05 | — (existing) | reuse only | names and witnesses resolve | landed |
| B05 | N06, N07 | — (existing) | reuse only; the two N07 representation tests elaborate | witnesses resolve | landed |
| B06 | N08, N09 | 8ae7bb0d | `Topology.secondCountable_of_two_openEmbeddings` | `Lib.Topology.Gluing.OpenEmbedding` green | ⊆ standard |
| B07 | N10 | 4b7c07f0 | `Equiv.selectedGraphEquiv`, `quotient_maps_inverse`, `quotientEquivOfInverseModulo`, `normalFormTransition` (+ `_parameter`, `_comp`, `_self`, `_unique`), `normalForm_fibre` | `Lib.Logic.Equiv.NormalForm` green | ⊆ standard |
| B08 | N11–N13 | 53815f90 | `Datum`, `nativeDatum`, `shiftedSecond_condition`, `datumPeriod`, `datumOpenAtlas`, `datumCuspReceipt`, `datumCuspCorrection_constant`, `zStar`, `recoveredParameter`, `parameterRecovery`, `selectedPlane_injective`, `intrinsicSelectedPlane` | green | ⊆ standard |
| B09 | N14 | 4e85c5d7 | `LinearMap.squareZeroAffinePolynomial` (+ `_recurrence`, `_quotient`) | `Lib.LinearAlgebra.SquareZero.AffinePolynomial` green | ⊆ standard |
| B10 | N15, N16 | fb817f86 | `datumComparison`, `datumComparison_zeroDefect`, `datumCenterData`, `datumCenterData_spec`, `datumProjection_equations` | green | ⊆ standard |
| B12 | N18, N19 | fb77506d | `CarrierSystem` (+ `mk`, 5 fields), `nativeCarrierSystem`, `SelectedPresentation` (+ `mk`, 3 fields, `charts`, `alpha`, `beta`, `projection`), `PresentationEquivalent`, `presentationEquivalent_iff`, `presentation_comparison`, `presentation_comparison_cap`, `presentation_comparison_unique`, `canonicalPresentation`, `PeriodDisplay` (+ `mk`, 7 fields), `canonicalPeriodDisplay`, `periodDisplay_unique`, `Splitting`, `canonicalSplitting`, `Representative` (+ `mk`, 3 fields, `datum`), `RepresentativeEquivalent`, `representativeEquivalent_iff`, `representativeEquivalent_equivalence`, `representativeSetoid`, `Selected`, `canonicalRepresentative`, `q`, `parameter_wellDefined`, `parameter`, `q_parameter`, `parameter_q`, `nu`, `nu_mk`, `selectedNormalForm`, `W4Selected`–`W7Selected`, `nu4`–`nu7` | green | ⊆ standard |
| B13 | N20–N23 | b328fa58 | `interpretation`, `f45`, `f54`, `f56`, `f65`, `f67`, `f76`, `f45_reconstruct`, `f54_extract_canonical`, `extraction_anySplitting`, `f56_selectPeriod`, `f65_forgetPeriod`, `f67_graphRealize`, `f76_kernel`, `selected_parameter_preserved`, `selected_retainedData_preserved`, `selected_round_trip`, `selected_fibre_singleton` | green | ⊆ standard |
| B14 | N24, N25 | d2fde477 | `roundTrip_classTransport`, `roundTrip_transport`, `sameTarget_transition` | green | ⊆ standard |
| B15 | N26 | 9723cec6 | `forgetDatum`, `forgetSelected`, `forgetSelected_canonical`, `forgetDatum_atlas` | green | ⊆ standard |
| B16 | N27 | 0e52e2b5 | `UpperSelected`, `conventionEquiv`, `upperInterpretation`, `selected_round_trip_upper`, `selected_convention_dictionary` | green | ⊆ standard |
| B17 | N28 | 0d29451e | `datumShear_admissible` | green | ⊆ standard |
| B21 | N36 | e81a9988 | `ComplexGeometry.exp_two_pi_I_add_int` | `Lib.Analysis.Complex.ExponentialCover` green | ⊆ standard |
| B22 | N29, N30 | — (existing) | reuse only | names and witnesses resolve | landed |
| B19 | N34 | — (existing) | reuse only | names and witnesses resolve | landed |
| B20 | N35 | d7ba3745 | none (module documentation of the scope) | green | — |

CHARGED names above are in `Center.Native.Algebra.SelectedRoundTrip`
(`Center/Native/Algebra/SelectedRoundTrip.lean`, new, registered in `Center.lean`, probed in
`Center/Proof/AxiomAudit.lean`). FREE: `Lib/Logic/Equiv/NormalForm.lean` and
`Lib/LinearAlgebra/SquareZero/AffinePolynomial.lean` (new module files, registered in `Lib.lean`),
`Lib/Topology/Gluing/OpenEmbedding.lean` and `Lib/Analysis/Complex/ExponentialCover.lean`
(appended; no existing declaration changed), all probed in `Lib/AxiomAudit.lean`.

## Notes on the translation

- **Imports.** `Lib/LinearAlgebra/SquareZero/AffinePolynomial.lean` imports, besides the recorded
  `Mathlib.Algebra.Module.LinearMap.End`, `Mathlib.Algebra.CharZero.Defs` (for the `CharZero`
  binder of the frozen signature) and the `ring`/`abel` tactics. The CHARGED file imports the
  union of the record imports; it does not import `Lib.Topology.MappingTorus.TranslationRestriction`
  or `Lib.Geometry.Complex.Cusp.RadialObstruction`, which serve only the retired citations. Neither
  is an interface change.
- **Private helpers** (no public outputs): `graphPlane_second_eq` (the vector `(1,0,-6u,-v)` of
  P017/P008 in the plane), `transport_diffeo` and `transport_comparison` (P012/P026/P038a: pullback
  of one atlas along homeomorphisms), `nativePresentation_congr` and `splitting_gauge` (P006,
  `t = s' - s`), `periodDisplay_fields` (P029), `interpretation_comp`, `interpretation_self`
  (P013a). Each is a step of the cited paragraph; none adds a mathematical idea.
- **Proof route.** As in the textbook: the equivalence of representatives is proved equivalent to
  equality of parameters (`representativeEquivalent_iff`, using K4 `native_gauge_comparison` for
  `W₄` and C3 uniqueness for `W₆, W₇`) before the normal forms are built; all six maps and the round
  trip then follow from the N10 transition laws.

## Returns

None. No node was returned to Stage 5 or to Stages 1–3. No registered hypothesis was added.

## Final checks

Run at head d7ba3745 (2026-11-09, sequential, through the seat wrapper):

- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1`:
  `Build completed successfully (10228 jobs).` — 10457 `#print axioms` lines, all within
  `[propext, Classical.choice, Quot.sound]`; of these 114 are the K9 CHARGED outputs and 14 the K9
  FREE outputs.
- `lake.sh build Solution S6Shortcuts S6 Challenge`: `Build completed successfully (9770 jobs).`
- Isolation greps (`--include='*.lean'`): `Lib/` imports of Shared/Hopf/Center/W4W1/Unused: 0;
  `Shared/` imports of Hopf/Center: 0; `Center/` imports of Hopf: 0; `Center/` imports of `W4W1`:
  0. (`Center/` has the two pre-existing `Shared.Proof.LCP` imports of `Center/Native/BaseAgreement.lean`
  and `Center/Native/AnalyticRealization.lean`, unchanged since a82f0aae; the import closure of the
  three new modules, 1031 modules, contains no `Shared.Proof.LCP`, `Hopf`, `W4W1` or `Unused` module.)
- No `sorry`, `axiom`, `opaque`, `native_decide`, `maxHeartbeats` in the touched files.
- `git diff --check a82f0aae HEAD`: clean.
- `python3 scripts/lib_stock_census.py --check`: `ratchet PASS: 38 <= baseline 1648`.

Closure lines (`lake.sh env lean --run scripts/closure_count.lean …`):

```text
closure of Center.Native.mathoverflow_1973_of_native_realization: 118944 constants, 0 from modules with prefix Hopf
closure of Center.Native.Algebra.SelectedRoundTrip.selected_round_trip: 80292 constants, 0 from modules with prefix Hopf
closure of Center.Native.Algebra.SelectedRoundTrip.selected_round_trip: 80292 constants, 0 from modules with prefix Shared.Proof.LCP
closure of Center.Native.Algebra.SelectedRoundTrip.selected_round_trip: 80292 constants, 0 from modules with prefix Unused
closure of Center.Native.Algebra.SelectedRoundTrip.forgetSelected_canonical: 85922 constants, 0 from modules with prefix Shared.Proof.LCP
closure of Center.Native.Algebra.SelectedRoundTrip.f67_graphRealize: 85923 constants, 0 from modules with prefix Shared.Proof.LCP
```

The endpoint closure is unchanged (118944 / 0): this packet is not on the endpoint path.

## Model, effort, signal

Claude Opus 5.5, effort high. Emotional state: +80 — clean contract, the normal-form design made
the round trip fall out in one `simp`; the only friction was instance bookkeeping for pulled-back
atlases on destructured presentations.
