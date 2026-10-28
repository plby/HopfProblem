# C4 Stage 6 receipt — holomorphic finite fillings of the native center

Model: Claude Opus 5.5 (claude-opus-5-5). Effort: high (seat brief).

- Branch `seat/stage6-complex-C4`, start head `729e943e2b6df91c4a8a717a8259185ee04adf42` (verified with
  `git rev-parse HEAD` before editing).
- Frozen ledger `/home/goblin/s6-notes/S6-W1-W4/CENTER_NATIVE_FINITE_FILLINGS_HOLOMORPHIC_LEDGER.md`,
  `sha256sum` = `4b7202d6ea373a8af7a26ace2e28589f48741d1c370b864da729d7433abdb20a` (equals the reviewed hash).
- Textbook SHA-256 `0a311d256a918896d16df3c34c9a57ba7ca95dbccf6e35be4b0a1a1f6c8d9e94`, decomposition SHA-256
  `fb003201af1cab4fdf0c240e42a895908468d4e2a9140bd1af7037b4968771fd` (both verified).

## Actual supplier signatures

Method (before the first boundary). All 62 `lean` blocks of the ledger's §3 supplier register were
concatenated in order (bodiless quoted signatures completed by `:= by sorry`, quoted `:= rfl` bodies of
lemmas about sorried definitions replaced by `:= by sorry`) inside an outer namespace `C4Q`, on top of
`import Lib`, `import Center` at the seat head; supplier names inside the quotations therefore resolve to
the quotation copies, everything else to the real head constants. The file elaborates with 0 errors. For
every quoted declaration `C4Q.X` the type, with each constant `C4Q.Y` renamed to `Y`, was compared with
the type of the real constant `X`: alpha-equivalence plus equality of every binder annotation, and for
the remainder reducible definitional equality.

Result: 909 quoted supplier declarations; 909 resolve at the head (0 missing, 0 supplier waits);
895 identical (including binder implicitness); 13 equal up to reducible unfolding; 1 differs only
through the probe context:

- `ComplexGeometry.base_coordinate_change` — the ledger quotes it as a printed `∀ {E …} …` type inside a
  section that declares variables `E V W F E'`; the probe copy therefore picks up those section
  variables as a leading prefix. After that prefix the quoted type is identical to the head constant.
  Not a return.
- Reducibly defeq only (printed-form quotations): `Center.Native.Complex.scalarLift_finite_marking`,
  `ComplexGeometry.ComplexStructure`, `ComplexGeometry.RankPlane`,
  `ComplexGeometry.completedPullback_regular_fibre`, `ComplexGeometry.differentialRatio_order`,
  `ComplexGeometry.fibreTorusAtlas_quotient`, `ComplexGeometry.flatPlaneSectionEquiv_apply`,
  `ComplexGeometry.modularBranchedCover`, `ComplexGeometry.modularBranchedCover_map`,
  `ComplexGeometry.modularCoordinate_normalized`, `ComplexGeometry.planeComplexStructureEquiv`,
  `ComplexGeometry.sphere_torsor_exists`, `ComplexGeometry.triangleCoordinate_orders`. Not returns.

In addition all 735 `#check` commands of the ledger's §4 external inventory elaborate at the head
(0 errors). The verbatim head types of all 909 supplier declarations are in
`ACTUAL-SUPPLIER-SIGNATURES.md` next to this receipt.

## Boundary check method

For each boundary, the module is built with `lake.sh build <module>` (the ledger's `focused_check`), and a
separate importing probe (scratch) re-elaborates the node's complete ledger signature blocks verbatim,
with every output's short name renamed `X ↦ X_q`, on top of the production module; every §3 output's
type is then compared with the production constant (constants `X_q ↦ X`; alpha-equivalence, equality
of every binder annotation, universe count), and `#print axioms` runs on every output.

## Boundaries

### C4-N01 — `Center/Native/Complex/FiniteMarking.lean`

Outputs (3): `nativeTorusAction`, `nativeTorusAction_formula`, `marking` (namespace
`Center.Native.Complex.Finite`). Focused check `lake.sh build Center.Native.Complex.FiniteMarking`: exit 0.
Importing probe: `TYPECMP match=3 mismatch=0`; axioms of all 3 outputs within
`[propext, Classical.choice, Quot.sound]`. Registered in `Center.lean`, probed in
`Center/Proof/AxiomAudit.lean`.

### C4-N02 — `Lib/Geometry/Complex/TorusFamily.lean`

Outputs: marked_family. Focused check `lake.sh build` of the module: exit 0. Importing probe:
`TYPECMP match=1 mismatch=0`; 1 axiom lines, all within
`[propext, Classical.choice, Quot.sound]`. Registered and probed append-only.

### C4-N03 — `Lib/Geometry/Complex/AffineMap.lean`

Outputs: constant_affine. Focused check `lake.sh build` of the module: exit 0. Importing probe:
`TYPECMP match=1 mismatch=0`; 1 axiom lines, all within
`[propext, Classical.choice, Quot.sound]`. Registered and probed append-only.

### C4-N04 — `Lib/Geometry/Complex/FiniteQuotient.lean`

Outputs: finiteAtlas, finiteAtlas_cover, finiteAtlas_unique (the recorded type of finiteAtlas carries the section instances [T2Space M] [SecondCountableTopology M] twice; reproduced, overlapping-instance linter warning). Focused check `lake.sh build` of the module: exit 0. Importing probe:
`TYPECMP match=3 mismatch=0`; 3 axiom lines, all within
`[propext, Classical.choice, Quot.sound]`. Registered and probed append-only.

### C4-N05 — `Lib/Geometry/Complex/ProperQuotient.lean`

Outputs: properAtlas, properAtlas_cover, properAtlas_descent (recorded properAtlas type carries [T2Space M] [SecondCountableTopology M] twice; reproduced). Focused check `lake.sh build` of the module: exit 0. Importing probe:
`TYPECMP match=3 mismatch=0`; 3 axiom lines, all within
`[propext, Classical.choice, Quot.sound]`. Registered and probed append-only.

### C4-N06 — `Lib/Geometry/Complex/FiniteAffine.lean`

Outputs: AffineData (with constructor and 13 fields), character_extension, affineAction, affineAction_formula, affineAction_free, affineAction_holomorphic, affineAtlas, affineAtlas_cover, affine_lift_period, affineAtlas_product_marking (24 names). Private helpers: order_pos, lift_iterate, generator, generator_mk, generator_iterate, generator_period, generator_biholomorphic, generatorDiffeo, affine_continuousConstSMul, torus_t2, torus_secondCountable, affine_projection_isLocalDiffeomorph. The recorded type of affineAction carries no instance binders, so its body cannot use a complex structure: it is the action by iterates of the affine homeomorphism Homeomorph.prodCongr base (ComplexManifold.affineLatticeHomeomorph …), definitionally the C1 ComplexManifold.cyclicAction of the biholomorphic generator, whose smul/free/holomorphic lemmas the theorems use; the helpers it uses omit the section instances. Focused check `lake.sh build` of the module: exit 0. Importing probe:
`TYPECMP match=24 mismatch=0`; 24 axiom lines, all within
`[propext, Classical.choice, Quot.sound]`. Registered and probed append-only.

### C4-N07 — `Lib/Geometry/Complex/DiscQuotient.lean`

Outputs: discOpen, discAtlas, rotationAction, rotationAction_formula, discPowerQuotient, discPowerQuotient_formula, disc_invariant_holomorphic_factor, discProjection, discProjection_formula, discProjection_holomorphic, discProjection_local_equation, discProjection_reduced_fibre (12). Extra import Lib.Geometry.Complex.Surface.CyclicDescent (FREE; supplies cyclic_character_descent, the textbook's invariant power series argument). Unrecorded public helper consumed across files: ComplexGeometry.Finite.affineAction_fst (in FiniteAffine.lean; instance-free base component of the action, needed because the recorded discProjection type carries no finite-dimensionality instances while affineAction_formula does). Private helpers: rotate_mem, root_pow_mod, rotation_orbit_pow, power_mem, affine_base_pow, chart_power. The reduced fibre atlas is built from slice charts of the quotient charts (textbook P006: in a covering chart f is z^m and the fibre is z = 0). Focused check `lake.sh build` of the module: exit 0. Importing probe:
`TYPECMP match=12 mismatch=0`; 12 axiom lines, all within
`[propext, Classical.choice, Quot.sound]`. Registered and probed append-only.

### C4-N08 — `Lib/Geometry/Complex/PreciselyInvariant.lean`

Outputs: restrictedAction, restrictedAction_formula, preciselyInvariantAtlas, restrictedAction_free_proper, preciselyInvariantImage, preciselyInvariantHomeomorph, preciselyInvariantHomeomorph_mk, preciselyInvariant_biholomorphic (8). Private helpers: restricted_continuousConstSMul, restricted_holomorphic. The recorded C2 BaseChange suppliers (torus_restriction, vector_base_change, base_coordinate_change) are not needed by the general statement; the biholomorphism uses properAtlas_descent, properAtlas_cover and ComplexManifold.IsLocalDiffeomorph.restrictOpens. Focused check `lake.sh build` of the module: exit 0. Importing probe:
`TYPECMP match=8 mismatch=0`; 8 axiom lines, all within
`[propext, Classical.choice, Quot.sound]`. Registered and probed append-only.

### C4-N09 — `Lib/Topology/Covering/DiagonalQuotient.lean`

Outputs: proper_through_projection (the file's outer noncomputable section, previously open to end of file, is closed before the recorded context so that its universe line is verbatim). Focused check `lake.sh build` of the module: exit 0. Importing probe:
`TYPECMP match=1 mismatch=0`; 1 axiom lines, all within
`[propext, Classical.choice, Quot.sound]`. Registered and probed append-only.

### C4-N10 — `Lib/Geometry/Complex/QuotientInStages.lean`

Outputs: residualAction, residualAction_formula, quotientInStages, quotientInStages_mk, quotientInStages_orbits, quotientInStages_biholomorphic (6). The homeomorphism uses only the universal property of the quotient topologies (no openness, so no extra instance enters the recorded type). Focused check `lake.sh build` of the module: exit 0. Importing probe:
`TYPECMP match=6 mismatch=0`; 6 axiom lines, all within
`[propext, Classical.choice, Quot.sound]`. Registered and probed append-only.

### C4-N11 — `Center/Native/Complex/FiniteMarking.lean`

Outputs: nativeTorusHomeomorph, nativeTorusHomeomorph_mk, native_affine_data. Import Center.Native.Complex.Geometry added as recorded. The homeomorphism repeats the construction of the private BoundaryClass.nativeTorusHomeomorph (not importable: private in another file; private helper nativeTorusMap). Focused check `lake.sh build` of the module: exit 0. Importing probe:
`TYPECMP match=3 mismatch=0`; 3 axiom lines, all within
`[propext, Classical.choice, Quot.sound]`. Registered and probed append-only.

### C4-N12 — `Lib/Geometry/Complex/Cayley.lean`

Outputs: cayleyHomeomorph, cayleyHomeomorph_formula, cayleyHomeomorph_inverse, cayleyHomeomorph_biholomorphic, cayley_rotation, cayley_rotation_order, rotation_derivative (7). Private helper: norm_lt_one. Focused check `lake.sh build` of the module: exit 0. Importing probe:
`TYPECMP match=7 mismatch=0`; 7 axiom lines, all within
`[propext, Classical.choice, Quot.sound]`. Registered and probed append-only.

### C4-N13 — `Center/Native/Complex/FiniteCoordinates.lean`

Outputs: nativeMultiplier, native_positive_rotation, native_multiplier_primitive, cayleyRadius, nativeDiscCoordinate, nativeDiscCoordinate_formula, nativeDiscCoordinate_biholomorphic (7). Extra FREE imports: Lib.Geometry.Manifold.Morse.Cubic.Tanh (Real.strictMono_tanh) and Lib.Geometry.Complex.Examples.Shear (ComplexGeometry.hol_comp_explicit). Rotation factors computed from the literal matrices ell₁, ell₂: e^{2πi/3} at t₁i and i at i (the positive multipliers). Private helpers: rotationFactor_ell_zero, rotationFactor_ell_one, rotationFactor_ell, gen_smul_eq_ell, ell_fixes, norm_cayley, mem_disc_iff_cayley, cayleyRadius_lt_one, mem_discOpen_iff. Focused check `lake.sh build` of the module: exit 0. Importing probe:
`TYPECMP match=7 mismatch=0`; 7 axiom lines, all within
`[propext, Classical.choice, Quot.sound]`. Registered and probed append-only.

### C4-N14 — `Center/Native/Complex/FinitePeriods.lean`

Outputs: finitePeriods, finitePeriods_plane, finitePeriods_covariance, supplied_periods (4). Focused check `lake.sh build` of the module: exit 0. Importing probe:
`TYPECMP match=4 mismatch=0`; 4 axiom lines, all within
`[propext, Classical.choice, Quot.sound]`. Registered and probed append-only.

### C4-N15 — `Center/Native/Complex/FiniteNeighborhoods.lean`

Outputs: the 17 recorded names (finiteProductAtlas … native_reduced_fibre). Construction: product structure = transport of torusAtlas (finitePeriods P i r) Λ through refl × nativeTorusHomeomorph; the stabilizer acts by the constant affine biholomorphisms of N03 (shift from native_torus_shift); chart source = model change (tripleModelEquiv) of the C4 finite quotient atlas; neighbourhood = transport through the native chart; base disc = transport of the disc of radius tanh(r/2)^m through the coarse coordinate, which is the C3 surfaceOrbitChart of the Cayley RotationChart at pᵢ (so it is a chart of coarseBaseAtlas); multiplicity via charts (neighbourhood chart, then model change and the Cayley map in the first coordinate); reduced fibre via the generic ComplexGeometry.Finite.zero_slice_atlas. Unrecorded public helpers consumed across files (for the ledger): ComplexGeometry.Finite.zero_slice_atlas (Lib/Geometry/Complex/DiscQuotient.lean; N07's discProjection_reduced_fibre now applies it, statement unchanged), Center.Native.Complex.Finite.native_lattice_iff, native_torus_shift, native_covariance (FinitePeriods.lean, also for N17), norm_cayley, mem_disc_iff_cayley, cayleyRadius_lt_one, mem_discOpen_iff (FiniteCoordinates.lean, made public). Public order differs from the ledger's written order in two places (finite_chart_biholomorphic follows finiteNeighborhoodAtlas; coarseDiscCoordinate_biholomorphic precedes finite_projection_holomorphic, which uses it). Focused check `lake.sh build` of the module: exit 0. Importing probe:
`TYPECMP match=17 mismatch=0`; 17 axiom lines, all within
`[propext, Classical.choice, Quot.sound]`. Registered and probed append-only.

### C4-N17 — `Center/Native/Complex/FiniteOpenQuotient.lean`

Outputs: nativeTorusFamilyAtlas, nativeTorusFamilyAtlas_marking, native_diagonal_holomorphic, native_diagonal_free_proper, nativeDiagonalAtlas, nativeDiagonalAtlas_cover (6). Freeness from paperData.torusAction_ne_of_baseFixedPoint with baseFixedPointConjugate_of_properlyDiscontinuous; proper discontinuity from N09 through Prod.fst; holomorphy from N03 with native_torus_shift. Private helpers: base_biholomorphic, toTorus_symm, torus_continuousConstSMul, diagonalQuotientAtlas. Focused check `lake.sh build` of the module: exit 0. Importing probe:
`TYPECMP match=6 mismatch=0`; 6 axiom lines, all within
`[propext, Classical.choice, Quot.sound]`. Registered and probed append-only.

### C4-N18 — `Center/Native/Complex/FiniteOpenQuotient.lean`

Outputs: nativeDiagonalHomeomorph, nativeDiagonalHomeomorph_mk, nativeDiagonalHomeomorph_biholomorphic (3). The two stages (lattice translations, then Γ) are carried out on representatives with the native affine lifts (nativeDeck_isAffineLift, translationHomeo) instead of through the generic N10 quotientInStages, so the recorded imports Lib.Geometry.Complex.QuotientInStages and Center.Native.Complex.PeriodOpenCenter are not added (they would be dead). Private helpers: openCenterMk_toTorus, openCenterMk_deck, diagonalLift(_spec), diagonalToOpen, openToDiagonal, deck_total_holomorphic, openCenterMk_localDiffeo, diagonalMk_localDiffeo. Focused check `lake.sh build` of the module: exit 0. Importing probe:
`TYPECMP match=3 mismatch=0`; 3 axiom lines, all within
`[propext, Classical.choice, Quot.sound]`. Registered and probed append-only.

### C4-N19 — `Center/Native/Complex/FiniteOverlap.lean`

Outputs: finiteToOpen, finiteToOpen_inclusion, finiteToOpen_projection, finiteToOpen_mk, finiteToOpen_openEmbedding, finiteToOpen_localBiholomorphic, finite_punctured_identity (7). The local biholomorphism is proved locally: on representatives finiteToOpen ∘ chart ∘ sourceMk = nativeDiagonalHomeomorph ∘ Quotient.mk ∘ (inclusion of Dᵢ × T⁴ in ℍ × T⁴), a composite of local biholomorphisms (C2 torus_restriction, N17 nativeDiagonalAtlas_cover, N18), then ComplexManifold.isLocalDiffeomorphAt_of_comp; the N08 precisely invariant comparison is not needed, so the recorded import Lib.Geometry.Complex.PreciselyInvariant is not added. Private helpers: chart_sourceMk_val, mem_range_inclusion, finiteToOpen_eq, disc_family_localDiffeo. Focused check `lake.sh build` of the module: exit 0. Importing probe:
`TYPECMP match=7 mismatch=0`; 7 axiom lines, all within
`[propext, Classical.choice, Quot.sound]`. Registered and probed append-only.

### C4-N16 — `Center/Native/Complex/FiniteSmooth.lean`

Outputs: nativeNeighborhoodSmoothCharts (displayed body), finite_smooth_compatible. Proved after N19 and through it: the neighbourhood is included in the closed center through finiteToOpen and the open-center inclusion (Glue.inl, a smooth local diffeomorphism of the glued atlas by ComplexManifold.glue_chartAt_inl), finiteToOpen is a holomorphic local diffeomorphism (N19), and C3 open_real_compatible compares periodOpenAtlas with the native open-center smooth atlas; hence the file imports Center.Native.Complex.FiniteOverlap (which imports FiniteNeighborhoods) instead of FiniteNeighborhoods alone. Private helpers: inclusion_smooth_localDiffeo, real_contMDiffAt_of_comp. The recorded def keeps its displayed body (semireducible-class-def warning). Focused check `lake.sh build` of the module: exit 0. Importing probe:
`TYPECMP match=2 mismatch=0`; 2 axiom lines, all within
`[propext, Classical.choice, Quot.sound]`. Registered and probed append-only.

### C4-N20 — `Center/Native/Complex/FiniteFillings.lean`

Outputs: finite_projection_equation, finite_shrink_holomorphic, finite_frames_compatible, finite_local_conclusion (4). Shrinking is read through finiteToOpen (N19, ComplexManifold.contMDiff_of_isLocalDiffeomorph_comp); equal planes give equal period inputs (all other fields are propositions), so the frames statement is the identity. Extra import Center.Native.Complex.PeriodOpenCenter (constructedOpenAtlas; the ledger carries it through the N18 file). The recorded binder P of finite_projection_equation is unused (warning kept). Focused check `lake.sh build` of the module: exit 0. Importing probe:
`TYPECMP match=4 mismatch=0`; 4 axiom lines, all within
`[propext, Classical.choice, Quot.sound]`. Registered and probed append-only.

## Returns and supplier waits

None. All 20 boundaries are constructed with the recorded signatures (per-boundary probes: every
output matches the ledger type including binder annotations); no Stage-5 or Stage-1–3 return, no
supplier wait (909/909 supplier declarations resolve at the head).

## Final check (head after C4-N20)

- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1`: exit 0,
  `Build completed successfully (10126 jobs).` All axiom lines within
  `[propext, Classical.choice, Quot.sound]` (0 outside); 131 probes belong to C4 outputs and helpers.
  (Corrected 2026-10-28: the counts "8869 axiom lists / 42 axiom-free" given here first are not
  reproducible from the two audit modules; reproduced counts at the fix head are in
  "Review fixes and integration 2026-10-28".)
- `lake.sh build Solution S6Shortcuts S6 Challenge`: exit 0, `Build completed successfully (9719 jobs).`
- `python3 scripts/lib_stock_census.py --check`: `ratchet PASS: 38 <= baseline 1648`.
- Isolation greps: `Lib` imports of Shared/Hopf/Center/W4W1: 0; `Shared` imports of Hopf/Center: 0;
  `Center` imports of Hopf: 0; no new Lib file names a project constant; no change under `Hopf/`.
- `git diff --check 729e943e HEAD`: clean. No `sorry`/`axiom`/`opaque`/`native_decide` in changed files.
- Closure `Center.Native.mathoverflow_1973_of_native` (`W4W1.NativeCircuit`): 103200 constants,
  0 from `Shared.Proof.LCP`, 0 from `Hopf` (unchanged from 103200: no C4 module is in its closure).
- Closure `Center.Native.Complex.Finite.finite_local_conclusion` (`Center.Native.Complex.FiniteFillings`):
  81696 constants, 0 from `Shared.Proof.LCP`, 0 from `Hopf`.

## For the ledger

- Unrecorded public helpers consumed across files: `ComplexGeometry.Finite.affineAction_fst`
  (FiniteAffine, used by DiscQuotient), `ComplexGeometry.Finite.zero_slice_atlas` (DiscQuotient, used
  by N07 and N15), `Center.Native.Complex.Finite.native_lattice_iff`, `native_torus_shift`,
  `native_covariance` (FinitePeriods, used by N15 and N17), `norm_cayley`, `mem_disc_iff_cayley`,
  `cayleyRadius_lt_one`, `mem_discOpen_iff` (FiniteCoordinates, used by N15). All probed in the audits.
- Import deviations: DiscQuotient adds `Lib.Geometry.Complex.Surface.CyclicDescent`; FiniteCoordinates
  added `Lib.Geometry.Manifold.Morse.Cubic.Tanh` and `Lib.Geometry.Complex.Examples.Shear` (both
  unnecessary; removed 2026-10-28 by review fix F1, FiniteCoordinates now has its recorded imports);
  FiniteOpenQuotient omits the recorded `Lib.Geometry.Complex.QuotientInStages` and
  `Center.Native.Complex.PeriodOpenCenter` (unused there; the latter is imported by FiniteFillings,
  which uses `constructedOpenAtlas`); FiniteOverlap omits `Lib.Geometry.Complex.PreciselyInvariant`;
  FiniteSmooth imports `Center.Native.Complex.FiniteOverlap` (its proof goes through N19).
- Dependencies recorded but not used by the proofs: N08's C2 base-change suppliers; N10 in N18 (the
  two quotient stages are done on representatives); N08 in N19 (the local biholomorphism is checked
  locally). N08 and N10 are still delivered as FREE outputs.
- (Added 2026-10-28, review F2.) N15 uses neither N06 (`AffineData`, `affineAction`, `affineAtlas`, …)
  nor N07's projection chain (`rotationAction`, `discPowerQuotient`, `disc_invariant_holomorphic_factor`,
  `discProjection*`): it uses `finiteAtlas` (N04), `zero_slice_atlas`, `discOpen`/`discAtlas`,
  `constant_affine` (N03) and the landed native/C3 inputs (`source_free`, `cyclicAction`,
  `surfaceOrbitChart`, `RotationChart`). N13 uses none of `cayley_rotation_order`, `rotation_derivative`,
  `cayleyHomeomorph_inverse` (the multipliers are computed from the literal matrices). Consequently the
  following delivered FREE outputs have no consumer at HEAD outside their own FREE chain (`git grep -w`
  over all `.lean` files except the audits; same-named Hopf/W4W1 hits are different constants):
  N06 — `AffineData` (constructor and 13 fields), `character_extension`, `affineAction`,
  `affineAction_formula`, `affineAction_free`, `affineAction_holomorphic`, `affineAtlas`,
  `affineAtlas_cover`, `affine_lift_period`, `affineAtlas_product_marking` (used only by N07's
  projection chain); N07 projection chain — `rotationAction`, `rotationAction_formula`,
  `discPowerQuotient`, `discPowerQuotient_formula`, `disc_invariant_holomorphic_factor`, `discProjection`,
  `discProjection_formula`, `discProjection_holomorphic`, `discProjection_local_equation`,
  `discProjection_reduced_fibre`; N08 — `restrictedAction`, `restrictedAction_formula`,
  `preciselyInvariantAtlas`, `restrictedAction_free_proper`, `preciselyInvariantImage`,
  `preciselyInvariantHomeomorph`, `preciselyInvariantHomeomorph_mk`, `preciselyInvariant_biholomorphic`;
  N10 — `residualAction`, `residualAction_formula`, `quotientInStages`, `quotientInStages_mk`,
  `quotientInStages_orbits`, `quotientInStages_biholomorphic`; N12 — `cayleyHomeomorph_inverse`,
  `cayley_rotation_order`, `rotation_derivative`.
- Recorded types carry duplicated or unused instance binders (finiteAtlas, properAtlas,
  affineAction_free, affineAtlas, character_extension, constant_affine, …; the `hr`/`P` binders of
  discProjection and finite_projection_equation): reproduced, linter warnings kept.
- The recorded `affineAction` type has no instance binders, so its body is the action by iterates of
  the affine homeomorphism (definitionally the C1 `cyclicAction` of the biholomorphic generator).

## For the owner

The finite fillings are complete as recorded: at both cone points the neighbourhood carries a
complex structure from the restricted period family, the coarse coordinate `[z] ↦ C(z)^m` is a chart
of the C3 coarse base (via the Cayley rotation chart), the projection has multiplicity 3 resp. 4 with
a smooth reduced central fibre, the neighbourhood embeds holomorphically in the open center, and the
complex structure induces the native smooth structure. The multipliers checked from the literal
generators are the positive ones, e^{2πi/3} at t₁i and i at i.

Model and effort: Claude Opus 5.5 (claude-opus-5-5), effort high.

## Review fixes and integration 2026-10-28

Fix seat (Claude Opus 5.5) on the merge head 565927db (center/native eb058ecd merged into the branch;
`git merge-base --is-ancestor eb058ecd HEAD`: true). Review: `s6-notes/review/stage6-complex-C4-FABLE-REVIEW.md`
(MERGEABLE WITH FIXES: F1, F2 minor; F3, F4 trivial). Contract: the frozen C4 ledger (now 80c05516… after
the C3-amendment recert; no C4 record changed). No public statement changed.

### Integration of the landed C3/K6 amendments (item 0)

- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1` on 565927db:
  exit 0, `Build completed successfully (10131 jobs).` (first try; all eight C4 Center modules rebuilt
  against the amended C3 modules).
- Call changes in C4 code: **0**. No C4 proof calls any of the amended C3 forms of the recert table §4
  (`sphere_torsor_translate`, `differentialRatio{,_exists_unique,_spec}`, `sphereMap_meromorphic_coordinate`,
  `squareRoot_character_from_order`, `firstAffineFunction_root_sign_independent`,
  `finite_quotient_characters`, `nativeAffineGauge_peripheral`, N28 `nativeOpenFibre_complex`) and none
  uses the archived N41 helper `real_valued_holomorphic_constant` (grep over the 25 C4 files outside the
  two audit modules: no hit). The audit merge resolution keeps both sides' probes; the only removed probe
  line is C3's own `real_valued_holomorphic_constant` (now probed in `Unused.lean`).
- Supplier signatures re-printed at 565927db (all 909 resolve): nine types changed, exactly the nine
  ledger-quoted C3 suppliers the amendment changes (N11 `sphere_torsor_translate` without `hk`; N19
  `differentialRatio`, `_exists_unique`, `_spec` without `hgn`, `sphereMap_meromorphic_coordinate` without
  `hn`, `squareRoot_character_from_order` without `hG`; N22 `firstAffineFunction_root_sign_independent`
  without `hF hpow`; N27 `finite_quotient_characters` without `hc`; N28 `nativeOpenFibre_complex` with the
  final `Bihol ∧ Hol` conjunction). Verbatim head types appended to `ACTUAL-SUPPLIER-SIGNATURES.md`
  ("At 565927db"). All are binder drops or a strengthened conclusion of suppliers C4 does not call:
  no return, no wait.

### F1 — dead imports of FiniteCoordinates (item 1)

- Deleted `import Lib.Geometry.Manifold.Morse.Cubic.Tanh` and `import Lib.Geometry.Complex.Examples.Shear`
  (`Center/Native/Complex/FiniteCoordinates.lean:8–9`); `Real.strictMono_tanh` and `ComplexGeometry.holComp`
  (`Lib/Geometry/Complex/AffineTorsor.lean:1099`, same statement and binders) resolve through the recorded
  imports. FiniteCoordinates now has exactly its recorded imports.
- `hol_comp_explicit` → `holComp` at 18 textual occurrences: FiniteCoordinates :187 (two), :202;
  FiniteNeighborhoods :81, :124 (two), :337, :350, :649, :650, :651, :652, :678, :698, :717, :994; and
  FiniteOpenQuotient :90 (two; not in the review's list — it reached `hol_comp_explicit` through
  FinitePeriods → FiniteCoordinates).
- Skipped part: `ComplexGeometry.hol_comp_explicit` is **not** deleted. It is not branch-only: it was landed
  at 729e943e in `Lib/Geometry/Complex/Examples/Shear.lean:37` and is used by that file (:123, :132, :139,
  :150) and by `Unused/Geometry/Complex/Examples/Shear.lean`; landed declarations are never deleted.
  C4 no longer uses it.
- Focused build `lake.sh build Center.Native.Complex.FiniteFillings Center.Native.Complex.FiniteSmooth`:
  exit 0 (all eight C4 Center modules).
- `Lib.Geometry.Complex.Examples` leaves the closure of `finite_local_conclusion`: `closure_count …
  Lib.Geometry.Complex.Examples` → 0 constants. Closure dumps before/after this commit (scratch
  `cl_before.txt`, `cl_after.txt`): 81692 → 81691, the only difference being
  `ComplexGeometry.hol_comp_explicit`. (`Lib.Geometry.Manifold.Morse.Cubic.Tanh` still contributes 2
  constants, `Real.strictMono_tanh` through the recorded import closure.)

### F2 — receipt corrections (item 2)

- "For the ledger / Dependencies recorded but not used" extended by the N15/N13 non-uses and the list of
  FREE outputs without a consumer at HEAD; the import-deviation line notes that the two FiniteCoordinates
  imports were unnecessary (removed by F1).
- Axiom counts reproduced at b9280e0f from the two audit modules:
  `lake.sh build Lib.AxiomAudit Center.Proof.AxiomAudit > audit.log` (exit 0,
  `Build completed successfully (9883 jobs).`), then the messages are joined at line wraps and counted
  (scratch `count_axioms.py audit.log`): **8911 `depends on axioms` lists + 41 `does not depend on any
  axioms` = 8952** = the number of `#print axioms` lines (`Lib/AxiomAudit.lean` 7085 = 7045 + 40,
  `Center/Proof/AxiomAudit.lean` 1867 = 1866 + 1); **0 lists outside `[propext, Classical.choice,
  Quot.sound]`**; 131 of the probes are C4's (122 outputs + 9 helpers). (The reviewer's 8731 at e870110b
  is the same count before the merge of eb058ecd.)


### F3/F4 — FREE helpers to Lib, private helpers deduplicated (item 3; done, the merged head built first try)

- F3: `mem_discOpen_iff` moved from `Center/Native/Complex/FiniteCoordinates.lean` to
  `Lib/Geometry/Complex/DiscQuotient.lean` (after `discAtlas`), now `ComplexGeometry.Finite.mem_discOpen_iff`;
  `norm_cayley` moved to `Lib/Geometry/Complex/Cayley.lean`, now `ComplexGeometry.Finite.norm_cayley`. Statements
  unchanged except the namespace (FREE: no project constant). Uses in FiniteCoordinates/FiniteNeighborhoods
  qualified. Neither was a recorded output (both were in the nine-helper list); the helper list changes accordingly.
- F4: (a) the two private copies `toTorus_symm` (FiniteOpenQuotient) and `nativeTorusHomeomorph_symm_toTorus`
  (FiniteNeighborhoods) replaced by one public `Center.Native.Complex.Finite.nativeTorusHomeomorph_symm_toTorus`
  in FiniteMarking (after `nativeTorusHomeomorph_mk`); (b) the private `norm_lt_one_of_mem` (FiniteNeighborhoods)
  and the three identical inline terms of FiniteCoordinates (`nativeDiscCoordinate`, two in
  `nativeDiscCoordinate_biholomorphic`) replaced by one public `Center.Native.Complex.Finite.mem_discOpen_one_of_mem`
  in FiniteCoordinates; (c) the Cayley differentiability terms now live once as public
  `ComplexGeometry.Finite.cayleyInv_contDiffAt` and `cayley_contDiffAt` in Cayley.lean, used by
  `cayleyHomeomorph_biholomorphic` and by the (now one-line) private `cayleyInv_contDiffOn`/`cayley_contDiffOn`
  of FiniteNeighborhoods.
- Audits: Center audit −`norm_cayley`, `mem_discOpen_iff` → `mem_discOpen_one_of_mem`,
  +`nativeTorusHomeomorph_symm_toTorus`; Lib audit +`mem_discOpen_iff`, `cayleyInv_contDiffAt`,
  `cayley_contDiffAt`, `norm_cayley` (next to their modules' probes).
- Build: `lake.sh build Center.Native.Complex.FiniteFillings Center.Native.Complex.FiniteSmooth` exit 0; then
  `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1` exit 0
  (`Build completed successfully (10131 jobs).`); the two audit modules: 8915 lists + 41 axiom-free = 8956
  probes (Lib 7089, Center 1867), 0 outside `[propext, Classical.choice, Quot.sound]`. No new warnings in
  the touched files.

### Summary of the fix pass (item 4)

Items: 0 done (55ce63a1, 0 call changes); 1 F1 done (b9280e0f) except the deletion of the landed
`hol_comp_explicit` (skipped: landed at 729e943e and used by `Examples/Shear.lean` and `Unused/`); 2 F2 done
(532c01a0); 3 F3/F4 done (fbba4dba); 4 this section. No public recorded statement changed; no
`sorry`/`axiom`/`opaque`/`native_decide`.

Final check at the head of this section's commit (the code is that of fbba4dba):

- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1`: exit 0,
  `Build completed successfully (10131 jobs).`
- `lake.sh build Solution S6Shortcuts S6 Challenge`: exit 0, `Build completed successfully (9720 jobs).`
- `python3 scripts/lib_stock_census.py --check`: `ratchet PASS: 38 <= baseline 1648`.
- Isolation greps: Lib → Shared/Hopf/Center/W4W1 0; Shared → Hopf/Center 0; Center → Hopf 0; no change
  under `Hopf/`; the two touched Lib files name no project constant.
- `git diff --check eb058ecd HEAD`: clean.
- Closure `Center.Native.mathoverflow_1973_of_native`: 103200 constants, 0 `Shared.Proof.LCP`, 0 `Hopf`
  (unchanged: no C4 module is in its closure, and the C3 amendment did not change it).
- Closure `Center.Native.Complex.Finite.finite_local_conclusion`: **81692** constants, 0 `Shared.Proof.LCP`,
  0 `Hopf` (was 81696 at e870110b). Changes, from closure dumps: −4 by the C3 amendment (81692 at
  565927db; the amendment deletes the private nonconstancy lemmas `nativeCoarse_nonconstant`,
  `nativeScalar_nonconstant` of `CoefficientLine.lean`, which the old `hgn`/`hn` arguments consumed, and with
  them constants reached only through them — the 729e943e closure itself was not re-dumped); −1 by F1
  (`ComplexGeometry.hol_comp_explicit`); +1 by F3/F4 (+7 public: `ComplexGeometry.Finite.{mem_discOpen_iff,
  norm_cayley, cayleyInv_contDiffAt, cayley_contDiffAt}`, `Center.Native.Complex.Finite.{mem_discOpen_one_of_mem,
  nativeTorusHomeomorph_symm_toTorus}`; −6: the two old `Center.Native.Complex.Finite` names
  `mem_discOpen_iff`, `norm_cayley` and the private `nativeTorusHomeomorph_symm_toTorus`, `norm_lt_one_of_mem`,
  `toTorus_symm`; the private `cayleyInv_contDiffOn`/`cayley_contDiffOn` stay). `Lib.Geometry.Complex.Examples`:
  0 constants.

For the ledger (no decision taken here):

- Consumer-free FREE chain at HEAD: N06 (all 24 names), N07's projection chain (10 names), N08 (8), N10 (6),
  N12's `cayleyHomeomorph_inverse`, `cayley_rotation_order`, `rotation_derivative` — names listed under
  "Dependencies recorded but not used". They are recorded outputs, and the C6 ledger quotes N07/N08/N10, so
  they stay in `Lib/`; a ruling (g)/`Unused/` decision belongs to a ledger amendment.
- `finite_frames_compatible` is vacuous as recorded: equal planes force `P = Q` (`HolomorphicPeriodFamily`
  has the one datum `plane`, `PeriodInput` the one datum `periods`, all other fields are propositions), so both
  conjuncts are `contMDiff_id`. Retire or restate (review L5).
- Public helpers to record (now 13): `ComplexGeometry.Finite.affineAction_fst` (FiniteAffine),
  `ComplexGeometry.Finite.zero_slice_atlas`, `ComplexGeometry.Finite.mem_discOpen_iff` (DiscQuotient),
  `ComplexGeometry.Finite.norm_cayley`, `cayleyInv_contDiffAt`, `cayley_contDiffAt` (Cayley),
  `Center.Native.Complex.Finite.nativeTorusHomeomorph_symm_toTorus` (FiniteMarking),
  `mem_disc_iff_cayley`, `cayleyRadius_lt_one`, `mem_discOpen_one_of_mem` (FiniteCoordinates),
  `native_lattice_iff`, `native_torus_shift`, `native_covariance` (FinitePeriods). The receipt's original nine
  are these minus the four new ones, with `norm_cayley`, `mem_discOpen_iff` moved from
  `Center.Native.Complex.Finite` to `ComplexGeometry.Finite`.
- Import record: FiniteCoordinates now has exactly its recorded imports (review L3); the other deviations stand.

For the owner (the review's §6 ranks, one line each, no decision):

1. The finite fillings as the restriction of C3's open-center structure along the open embedding
   `finiteToOpen`: the diagonal quotient and the finite-quotient atlas leave the critical path (≈1,800 lines
   dead, ≈80 to write; frozen N20 unchanged; needs an N15–N19 amendment and a C6 recert).
2. Retire the generic finite-affine/disc machinery (N06, N07's projection half, N08, N10; ≈1,100 Lib lines,
   four textbook paragraphs); the native proof never instantiates it.
3. Retire `finite_frames_compatible` (vacuous; frame independence is internal to C2).
4. N16 by restriction in the textbook (P010a's explicit transitions are not needed; the Lean already does this).
5. Trim N12/N13 (`rotation_derivative`, `cayley_rotation_order`, `cayleyHomeomorph_inverse` become remarks).

Model and effort (fix pass): Claude Opus 5.5 (claude-opus-5-5), effort low.
