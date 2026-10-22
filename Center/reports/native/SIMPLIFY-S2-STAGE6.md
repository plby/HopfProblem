# S2 — Stage 6 receipt: the circuit-character Challenge

Model: Claude Fable 5.1 (seat `stage6-simplify-S2`, effort high). Date: 2026-10-22.

Worktree `/home/goblin/hopf-stage6-simplify-S2`, branch `seat/stage6-simplify-S2` from
`center/native`. Verified before editing: `git rev-parse HEAD` =
`a176d42dfae114ac1449557619d4c10fcb50d9e6` (the brief's head `a176d42d`); `sha256sum` of the
ledger `/home/goblin/s6-notes/S6-W1-W4/CENTER_NATIVE_CIRCUIT_CHARACTER_LEDGER.md` =
`e99e8f8363af5ecd278323997362910ed0738e3ae18f7854ac21c7ab04d92e41` (the reviewed hash).
Toolchain Lean v4.33.0, Lake 5, through `/home/goblin/seats/stage6-simplify-S2/lake.sh` only
(every call on cores 8–11); the shared package checkout never changed.

One commit per node in the ledger's order N01 … N25; at every boundary the focused check of the
node, `#print axioms` of its outputs (all within `[propext, Classical.choice, Quot.sound]`) and
the chain `lake.sh build W4W1 Solution S6Shortcuts S6 Challenge` were green. `Challenge.lean`,
`Hopf/Proof`, `Shared/Proof` untouched; no registered hypothesis added; nothing deleted that the
§1 replacement manifest does not retire (the only retirement is `Center.FamilyCarrier.lowerTransfer_iff`
/ `w3_of_lowerTransfer` at N25; `Placeholders.notTransfer`, `Placeholders.lowerTransfer_iff`,
`NoTransfer.lean` stay).

## Boundaries

### N01 — `Center/Native/EulerClass.lean`, `Center/Native/Carrier.lean`

- outputs: `Center.Native.p_ne_zero` (new: `p ℓ₀ = 12 ℓ₀ - 1` is odd); `p_eq`, `det_R`, `w4_iff`,
  `w3_iff` exist unchanged at the recorded types.
- focused check: `lake.sh build Center.Native.Carrier Center.Native.EulerClass` (with the chain) →
  `Build completed successfully (9815 jobs).`
- axioms: `p_eq`, `p_ne_zero` `[propext, Quot.sound]`; `det_R`, `w4_iff`, `w3_iff`
  `[propext, Classical.choice, Quot.sound]`.
- commit: `aced87b9`.

### N02 — `Lib/AlgebraicTopology/FundamentalGroup/CyclicQuotient.lean` (new FREE module)

- output: `FundamentalGroup.modulus_eq_one_of_simplyConnected_surjective` (module header,
  `public import`, `@[expose] public noncomputable section`, as recorded). Registered in
  `Lib.lean`, probed in `Lib/AxiomAudit.lean`. Proof: the fundamental group of a simply
  connected space is a singleton, its surjective image is a singleton, `ZMod.subsingleton_iff`.
- focused check: `lake.sh build Lib.AlgebraicTopology.FundamentalGroup.CyclicQuotient` →
  `Build completed successfully (1745 jobs).`; `lake.sh build Lib Lib.AxiomAudit` →
  `Build completed successfully (9532 jobs).`
- axioms: `[propext, Classical.choice, Quot.sound]`.
- commit: `223e1935`.

### N03 — `Center/Native/ToricClosed.lean`

- output: `Center.Native.toric_simplyConnected_iff`.
- focused check: `lake.sh build Center.Native.ToricClosed` → `Build completed successfully (8995 jobs).`
- axioms: `[propext, Classical.choice, Quot.sound]`.
- commit: `73dc0ac0`.

### N04 — `W4W1/NativeCircuit.lean`, `W4W1/CarrierCircuit.lean`

- outputs: `Center.Native.native_w1_iff_of_homology` (new);
  `Center.CarrierData.w1_of_simplyConnected` exists unchanged.
- focused check: `lake.sh build W4W1.CarrierCircuit W4W1.NativeCircuit` →
  `Build completed successfully (9350 jobs).`; chain `Build completed successfully (9816 jobs).`
- axioms: both `[propext, Classical.choice, Quot.sound]`.
- commit: `13d26f60`.

### N05 — `W4W1/CarrierCircuit.lean`

- outputs: `Center.CarrierData.circuit_of_zero_condition`,
  `Center.CarrierData.simplyConnected_and_iff_zero` (signatures as recorded; `W2 → W3` through
  `ell_eq_zero_of_simplyConnected`, `W3 → W2` through the zero member, `W2 → W1` through
  `w1_of_simplyConnected`).
- focused check: as N04 (same build).
- axioms: both `[propext, Classical.choice, Quot.sound]`.
- commit: `788f037d`.

### N06 — `Center/Native/RawLowerPage.lean` (new module)

- outputs: `Center.Native.native_singularChains_free`, `native_homologyZeroEquiv`,
  `native_homology_subsingleton`, `native_homologyZero_projective` (signatures as recorded).
  Imports `Center.Native.ClosedCenterData` (for `closedCenter`) and
  `Lib.AlgebraicTopology.SingularCochains.CoverTransfer`. Registered in `Center.lean`, probed in
  `Center/Proof/AxiomAudit.lean`.
- focused check: `lake.sh build Center.Native.RawLowerPage` → `Build completed successfully (9035 jobs).`
- axioms: all four `[propext, Classical.choice, Quot.sound]`.
- commit: `96bec312`.

### N07 — `Center/Native/RawLowerPage.lean`

- output: `Center.Native.native_singularCohomology_subsingleton`
  (`ClosedCenter.Receipts.singularCohomology_subsingleton` through `Receipts.of_homology`).
- focused check: `Build completed successfully (9035 jobs).` — axioms as above. — commit: `215b0e0c`.

### N08 — `Center/Native/RawLowerPage.lean`

- outputs: `Center.Native.native_locallyContractibleSpace_zero`
  (`ClosedCenter.locallyContractibleSpace_zero`), `Center.Native.native_metrizableSpace_zero`
  (`metrizableSpace_of_t3_secondCountable`; the `T3` instance from compact Hausdorff through
  `NormalSpace.of_compactSpace_r1Space`, the Hausdorff instance being `closedCenter.t2Space 0`).
- focused check: `Build completed successfully (9035 jobs).` — axioms as above. — commit: `bc65fad4`.

### N09 — `Center/Native/RawLowerPage.lean`

- output: `Center.Native.native_total_subsingleton` (`totalCohomologyEquiv` composed with
  `Receipts.sheafCohomology_subsingleton`).
- focused check: `Build completed successfully (9035 jobs).` — axioms as above. — commit: `2cd9f91c`.

### N10 — `Lib/Algebra/Homology/SpectralSequence/NatLowerEdge.lean` (reuse only)

- the four outputs `CategoryTheory.SpectralSequence.NatLowerEdge.mono_d₂_zeroOne_twoZero_of_isZero_pageFour`,
  `epi_d₂_zeroOne_twoZero_of_isZero_pageFour`, `isIso_d₂_zeroTwo_twoOne_of_isZero_pageFour`,
  `mono_d₂_zeroThree_twoTwo_of_isZero_pageFive` exist at HEAD and are probed in
  `Lib/AxiomAudit.lean`; nothing redeclared, no commit. Axioms: all
  `[propext, Classical.choice, Quot.sound]`.

### N11 — `Center/Native/RawLowerPage.lean`

- outputs: `Center.Native.CuspCapData.RawLowerTransfer` (body as recorded),
  `rawLowerTransfer_of_total_vanishing` (`page_isZero_of_total` at `(4;0,1), (4;2,0), (4;0,2),
  (4;2,1), (5;0,3)`, `pageTwo_isZero_of_three_le` at `(3,0), (4,0), (3,1)`, the four N10 theorems,
  `ConcreteCategory.isIso_iff_bijective`, `AddCommGrpCat.mono_iff_injective`,
  `LinearMap.ne_zero_of_injective` with `h03`), `Center.Native.native_rawLowerTransfer_zero`.
- focused check: `Build completed successfully (9035 jobs).` — axioms: all three
  `[propext, Classical.choice, Quot.sound]`. — commit: `2fbf68ca`.

### N12 — `Center/Native/RawLowerPage.lean`, `W4W1/NativeCircuit.lean`

- outputs: `Center.Native.CuspCapData.RawW2` (body as recorded);
  `Center.Native.native_raw_threeStepCircuit`, `native_raw_w2_iff` (N05 applied to
  `nativeCarrierDataOfHomology H` with `Q := toricCuspCap.RawLowerTransfer` and
  `native_rawLowerTransfer_zero H h03`). `W4W1/NativeCircuit.lean` now imports
  `Center.Native.RawLowerPage`.
- focused check: `lake.sh build Center.Native.RawLowerPage W4W1.NativeCircuit` →
  `Build completed successfully (9364 jobs).`; chain `Build completed successfully (9817 jobs).`
- axioms: all three `[propext, Classical.choice, Quot.sound]`. — commit: `ea002dc5`.

### N13 — `Center/Native/RawLowerPage.lean`

- outputs: `Center.Native.CuspCapData.rawLowerTransfer_iff_packaging` (`Iff.rfl`, as recorded),
  `pageTwo_zeroThree_nontrivial_of_sections` (`Equiv.nontrivial` through
  `pageTwoTermEquivLeray`); `native_threeStepCircuit`, `native_w2_iff` exist unchanged.
- focused check: `Build completed successfully (9364 jobs).` — axioms: all four
  `[propext, Classical.choice, Quot.sound]`. — commit: `622db0a0`.

### N14 — `W4W1/NativeCircuit.lean` (existing)

- `Center.Native.native_w1_zero`, `mathoverflow_1973_of_native_homology`,
  `mathoverflow_1973_of_native` exist unchanged at the recorded types; nothing to commit.
  Axioms: all `[propext, Classical.choice, Quot.sound]` (verified at N13 and again at N25).

### N15 — `Lib/Topology/Sheaves/FiniteComplementExtension.lean` (new FREE module)

- output: `TopCat.Sheaf.exists_nonzero_multiple_extension` (signature as recorded; module
  header). Helpers (Lean details of P018a's "the unit restricts sections and applies the chosen
  isomorphism"): `TopCat.Presheaf.lanUnit_app_comp_pullbackObjObjOfImageOpen_hom` (the
  Kan-extension unit of the presheaf pullback followed by the open-image identification is the
  restriction map), `TopCat.Sheaf.OpenRestriction.nearbyExtensionObjIso_hom_eq`,
  `nearbyExtensionObjIso_hom` (the identification `(j_*j^*F)(V) ≅ F(V ∩ U)` is the restriction
  along `j(j⁻¹V) = V ∩ U`), `nearbyExtensionObjIso_hom_naturality`, `nearbyExtensionObjIso_hom_map`
  (natural in `V`), `nearbyRestrictionUnit_app_comp_nearbyExtensionObjIso_hom`,
  `nearbyExtensionObjIso_hom_nearbyRestrictionUnit_app` (unit then identification is
  `F(V) → F(V ∩ U)`), `restrict_restrict`. Proof (P018b): the lift `(N / m_z) • a_z` has unit
  `N • s̄_z`, is a germ of a section `c` on `W₀`, whose unit agrees with `N • t` on a smaller
  `W₁` (`germ_eq`), hence `c|_{W₁ ∩ U} = (N • s)|_{W₁ ∩ U}`; removing the other points of `Z`
  (`Set.Finite.isClosed`, T₁) the opens meet pairwise only inside `U`, and
  `existsUnique_gluing'` glues them with `N • s`; `σ ≠ 0` since `N • s ≠ 0`. Registered in
  `Lib.lean`, probed in `Lib/AxiomAudit.lean`.
- focused check: `lake.sh build Lib.Topology.Sheaves.FiniteComplementExtension` →
  `Build completed successfully (1850 jobs).`; `lake.sh build Lib Lib.AxiomAudit` →
  `Build completed successfully (9533 jobs).`
- axioms: the output and all helpers `[propext, Classical.choice, Quot.sound]`.
- commit: `c1b491f2`.

### N16 — `Center/Native/CharacterSection.lean` (new module)

- outputs: `Center.Native.CharacterSection.regularSection`, `regularSection_infiniteOrder`,
  `regularSection_invariantCoordinate`, `regularSectionOnOpen`, `nearbySection`, `nearbyGerm`,
  `regularFibreClass`, `finiteValue`, `exceptionalValues` (bodies as recorded),
  `exceptionalValues_distinct`, `regularOpen_complement`. Helpers (P018c's topological facts):
  `card_stabilizer_point` (`stabilizerEquiv`, `Nat.card_zmod`), `baseMk_point_ne` (the
  stabilisers of `p₁`, `p₂` have orders `3 ≠ 4`; `stabilizer_smul_eq_stabilizer_map_conj`),
  `smul_point_notMem_regularLocus`, `exists_eq_smul_point_of_notMem_regularLocus`
  (`baseFixedPointConjugate_of_properlyDiscontinuous`: a stabilising element is conjugate to a
  nontrivial power of `a₁` or `a₂`, whose only fixed point is `p₁` resp. `p₂`,
  `gen_pow_smul_eq_self`), `notMem_regularLocus_iff`, `coe_baseMk_mem_regularOpen_iff`.
  Imports as the ledger's aggregate (`FinitePointCharts`, `TorusInvariants`,
  `CoefficientComparison`, `CoverTransfer`, `OpenRestriction.StalkUnit`,
  `FiniteComplementExtension`, `AcyclicResolutionH1`). Registered in `Center.lean`, probed in
  `Center/Proof/AxiomAudit.lean`.
- focused check: `lake.sh build Center.Native.CharacterSection` →
  `Build completed successfully (9197 jobs).`
- axioms: all outputs and helpers `[propext, Classical.choice, Quot.sound]`.
- commit: `b0bdcf6f`.

### N17 — `Lib/AlgebraicTopology/SingularCochains/CoverTransfer.lean`

- output: `SingularCohomologyCoverTransfer.pullback_transfer_of_invariant` (`transfer_norm`
  evaluated at the class, `Finset.sum_const`, `hcard`). Probed in `Lib/AxiomAudit.lean`.
- focused check: `lake.sh build Lib.AlgebraicTopology.SingularCochains.CoverTransfer` →
  `Build completed successfully (8805 jobs).`; `lake.sh build Lib.AxiomAudit` →
  `Build completed successfully (9532 jobs).`
- axioms: `[propext, Classical.choice, Quot.sound]`. — commit: `a1e48a61`.

### N18 — `Center/Native/CharacterSection.lean`

- outputs: `Center.Native.CharacterSection.finiteInvariantClasses`, the structure
  `FiniteComparison` (fields `alpha`, `beta`, `square`, `section_eq`, `action_invariant`, as
  recorded; `mk` and the projections are the generated outputs), `finiteLift` (body as
  recorded). Helpers: `pullback_transfer_regularFibreClass` (N17 with `G = C_{mᵢ}`, the actual
  cover `orbitMap_cover`, `Fintype.card_multiplicative`, `ZMod.card`),
  `nearbyStalkUnit_finiteLift` (`u_{zᵢ}(aᵢ) = mᵢ s̄_{zᵢ}` for both points at once: `beta`
  injective, `Subtype.ext`, `F.square`, `F.section_eq`).
- focused check: `Build completed successfully (9197 jobs).` — axioms: all
  `[propext, Classical.choice, Quot.sound]`. — commit: `0b4d6917`.

### N19, N20 — `Center/Native/CharacterSection.lean`

- outputs: `finiteLift_three` (`nearbyStalkUnit_finiteLift 0`), `finiteLift_four`
  (`nearbyStalkUnit_finiteLift 1`); the coefficients `3`, `4` are `FinitePoint.order 0/1` by
  definitional unfolding.
- focused checks: `Build completed successfully (9197 jobs).` each — axioms
  `[propext, Classical.choice, Quot.sound]`. — commits: `aea5a4ed` (N19), `26e52514` (N20).

### N21 — `Center/Native/CharacterSection.lean`

- output: `Center.Native.CharacterSection.CuspLift` (body as recorded).
- focused check: `Build completed successfully (9197 jobs).` — commit: `7f481f24`.

### N22 — `Center/Native/CharacterSection.lean`

- output: `Center.Native.CharacterSection.exists_globalSection_of_localLifts` (N15 with
  `Z = exceptionalValues`, `U = regularOpen`, `hU = regularOpen_complement`,
  `s = regularSectionOnOpen` (infinite order through the injective restriction along
  `isOpenEmbedding_obj_top`), `t = nearbySection`, multipliers `m₀, 3, 4` at the cusp and the two
  finite values with the lifts `a₀`, `finiteLift_three`, `finiteLift_four`; the product is
  `12 * m₀` by `exceptionalValues_distinct`).
- focused check: `Build completed successfully (9197 jobs).` — axioms
  `[propext, Classical.choice, Quot.sound]`. — commit: `c8353127`.

### N23 — `Center/Native/CharacterSection.lean`

- outputs: `Center.Native.pageTwo_zeroThree_equiv_globalSections` (body as recorded),
  `Center.Native.pageTwo_zeroThree_nontrivial_of_globalSection`.
- focused check: `Build completed successfully (9197 jobs).` — axioms
  `[propext, Classical.choice, Quot.sound]`. — commit: `be444d38`.

### N24 — `W4W1/NativeCircuit.lean`

- output: `Center.Native.native_raw_threeStepCircuit_of_localLifts` (eliminate `C`, N22, N23,
  N12). `W4W1/NativeCircuit.lean` now imports `Center.Native.CharacterSection`. Probes for the
  W4W1-destined declarations of the packet (N04, N05, N12, N24) appended to
  `W4W1/AxiomAudit.lean`.
- focused check: `lake.sh build W4W1.NativeCircuit` → `Build completed successfully (9435 jobs).`;
  chain `Build completed successfully (9836 jobs).`; `lake.sh build W4W1.AxiomAudit` →
  `Build completed successfully (9723 jobs).`; `lake.sh build Center.Proof.AxiomAudit` →
  `Build completed successfully (9472 jobs).`
- axioms: `[propext, Classical.choice, Quot.sound]`. — commit: `cf319f6b`.

### N25 — `Center/Native/Carrier.lean`, `Center/Native/Placeholders.lean`, `W4W1/CarrierCircuit.lean`, `Center/Native/PLACEHOLDERS.md`

- outputs: the amended `Center.FamilyCarrier` (field `lowerTransferAtZero` replacing
  `lowerTransfer_iff`; `mk`, `toCarrierData`, `page`, `lowerTransferAtZero` generated),
  `FamilyCarrier.W2`, `lowerTransfer_zero` (`:= C.lowerTransferAtZero`), `toCarrier`,
  `w3_to_w2`, `w2_to_w3` (through `ell_eq_zero_of_simplyConnected`), `w1_to_w2`, `w2_to_w1`,
  `threeStepCircuit`, `w2_iff` (through the residual character), `w1_zero`,
  `Center.Native.nativeCarrier` (body as recorded), `nativeCarrier_Space`, `nativeCarrier_page`
  (`rfl`). `w3_of_lowerTransfer` retired (§1 manifest). The register records (S), (F), (C).
- focused check: `lake.sh build Center.Native.Carrier Center.Native.Placeholders W4W1.CarrierCircuit W4W1.NativeCircuit`
  → `Build completed successfully (9435 jobs).`; chain `Build completed successfully (9836 jobs).`
- axioms: all 23 outputs (the eleven explicit `FamilyCarrier` declarations, the four generated
  ones, the three native constructor declarations, and the five consumers
  `native_threeStepCircuit`, `native_w2_iff`, `native_w1_zero`,
  `mathoverflow_1973_of_native_homology`, `mathoverflow_1973_of_native`)
  `[propext, Classical.choice, Quot.sound]`.
- audit root: `Center/Proof/AxiomAudit.lean` probed the retired `w3_of_lowerTransfer`; the two
  lines now probe `Center.FamilyCarrier.lowerTransferAtZero` (the ledger's §1: audit roots for
  the retired field/theorem are adjusted at B14). The boundary commit was amended, before any
  further commit, to include this adjustment; the hashes `21d37a87` and `068f14ad` recorded
  during the run are superseded.
- commit: `0ece24d7`.

## Returns and supplier waits

- none: every node was implemented at the recorded signature; no Stage-5 mismatch, no Stage 1–3
  obstacle, no missing supplier declaration. The accepted conditional premises (H), (S), (F),
  (C) stay hypotheses of the CHARGED nodes exactly as recorded (`closedCenter.HomologyReceipts`,
  `Nontrivial (toricCuspCap.PageTwoTerm 0 0 3)`, `CharacterSection.FiniteComparison 0/1`,
  `CharacterSection.CuspLift`); no inhabitation is claimed.

## Standard checks (head `0ece24d7`, run sequentially through `lake.sh`, 2026-10-22)

- Ledger hash at the end: `e99e8f8363af5ecd278323997362910ed0738e3ae18f7854ac21c7ab04d92e41` (unchanged).
- `lake.sh build Lib Shared Center Center.Proof.AxiomAudit W4W1` — exit 0,
  `Build completed successfully (9849 jobs).`
- `lake.sh build Solution S6Shortcuts S6 Challenge` — exit 0,
  `Build completed successfully (9588 jobs).`
  (`Mathoverflow1973.mathoverflow_1973` depends on axioms `[propext, Classical.choice, Quot.sound]`).
- `lake.sh build Lib.AxiomAudit Shared.Proof.AxiomAudit S6.AxiomAudit W4W1.AxiomAudit` — exit 0,
  `Build completed successfully (9832 jobs).`
- Audit re-elaboration (`lake.sh env lean <file>`): `Lib/AxiomAudit.lean` 4597 axiom lines,
  `Center/Proof/AxiomAudit.lean` 527, `W4W1/AxiomAudit.lean` 2645; `sorryAx` 0 in each; every
  line within `[propext, Classical.choice, Quot.sound]`; no errors.
- `python3 scripts/lib_stock_census.py --check` — exit 0, `ratchet PASS: 38 <= baseline 1648`.
- Isolation greps (`--include='*.lean'`, `^import`): `Lib/` imports nothing of
  Shared/Hopf/Center/W4W1; `Shared/` nothing of Hopf/Center; `Center/` nothing of Hopf — all 0.
- Closure checks (`lake.sh env lean --run scripts/closure_count.lean W4W1.NativeCircuit Center.Native.mathoverflow_1973_of_native <prefix>`):
  - prefix `Shared.Proof.LCP` → `closure of Center.Native.mathoverflow_1973_of_native: 103200
    constants, 0 from modules with prefix Shared.Proof.LCP`;
  - prefix `Hopf` → `103200 constants, 0 from modules with prefix Hopf`.
- No `sorry` / `axiom` / `opaque` / `native_decide` in any file of the packet (the eleven touched
  or new `.lean` files). `Hopf/Proof`, `Shared/Proof`, `Challenge.lean` untouched
  (`git diff a176d42d..HEAD --stat -- Hopf/Proof Shared/Proof Challenge.lean` empty). No
  registered hypothesis added. The ledger is unchanged.
- `git diff --check` clean before every commit. Nothing pushed, nothing merged. Scratch files only
  under `/home/goblin/.claude/jobs/06995e68/tmp/s2/` (probes, staging scripts and logs); the
  shared package checkout never changed (the wrapper's exit 99 never fired).

## Final state

- Branch `seat/stage6-simplify-S2`, head `0ece24d7` (S2-N25) plus the receipt commit; 25 of 25
  boundaries implemented, 23 commits (N10 is reuse only, N14 exists unchanged); no returns, no
  supplier waits.
- Agent: Claude Fable 5.1, effort high, for all boundaries and the standard checks, in one run.
