# P11 — the analytic realization (seat `p11`, branch `seat/p11`, worktree `/home/goblin/hopf-p11`)

Base: `center/native@1892542b`.  Receipt: `Center/reports/native/P11-RECEIPT.md`.

## Done
- Stage 0 (this commit): `W4W1/LegacyAnalyticRealization.lean` — `legacyAnalyticRealization P :
  AnalyticRealization P.closed` (the old complex atlas transported along `X_0 ≃ₜ S⁶ ≃ₜ CenterSpace 0`),
  `mathoverflow_1973_of_legacyRealization P` (the theorem of `Challenge.lean` under `Placeholders`
  alone); closure 14,697 `Hopf.*` constants (= the legacy `W1`; the complex atlas alone is 5,078).
  P11 row of `PLACEHOLDERS.md` marked inhabited.

- Stage 1 (two commits): `Glue.lift`/`Glue.homeomorphOfLift` in `Lib/Topology/Gluing/OpenEmbedding.lean`;
  `W4W1/LegacyZeroIdentification.lean` — the register `ZeroIdentification` (P11a: the open center inside
  the old threefold, P11b: the toric cap inside it, agreeing along the cusp end, covering, meeting only
  there), `ZeroIdentification.homeomorph`, `analyticRealization I P` (conditional closure 5,091 `Hopf.*`,
  of which 4,959 is the definition of the old threefold); `W4W1/CenterNativeBaseBridge.lean` — the base
  identification `CompactBase ≃ₜ TriangleCompactifiedOrbitSpace` proved by the explicit conjugator
  (closure 39).

- Stage 2 (`f2dbe7d7` … `fbf17585`, docs `d7041733`): the declaration-level closure of the old
  complex atlas (4,124 declarations of ten `Hopf/Proof` modules) moved verbatim to `Shared/Proof/`
  (`LatticeMatrices`, `Shortcuts`, `Analysis/Complex/RiemannMapping/{CornerRoots,DiscTriangle}`,
  `LCP/{LocalModels,EllipticPeriods,PeriodConstruction,AnalyticFillings,GlobalAssembly,CuspSpecialData}`),
  one commit per module, the kept remainders importing the moved parts; receipts per unit under
  `Center/reports/native/p11/`.  Closure of the conditional realization: 5,091 → 0 `Hopf.*`.
- Stage 3 (this commit): `Center/Native/AnalyticRealization.lean` — `closedCenter`, the old threefold
  `LegacyThreefold` with its complex atlas from `Shared`, the register `ZeroIdentification` (P11a, P11b)
  and `ZeroIdentification.analyticRealization I : AnalyticRealization closedCenter` stated in `Center/Native/`
  with 0 `Hopf.*` constants; `mathoverflow_1973_of_identification` now in
  `W4W1/LegacyIdentificationEndpoint.lean`; agreement theorems `Center/Native/LatticeAgreement.lean` (the lattice matrices, by `decide`) and
  `Center/Native/BaseAgreement.lean` (the base identification, moved from `W4W1`).  The `W4W1`
  identification module is retired (superseded by the `Center` statement).

## In progress
- None.

## Next
- P11a, P11b (the open center against the old period family plus elliptic fillings; the toric cap
  against the old analytic cusp filling): several seat-weeks each, see `PLACEHOLDERS.md`.
- The unconditional inhabitant `legacyAnalyticRealization` (through the six-sphere) still carries the
  legacy `W1` (9,589 `Hopf.*` constants: `BoundaryTopology`, `IntegralHomology`, `CuspFilling`, the kept
  parts); it disappears only with P11a/P11b.
- Native twins inside the moved material (the old triangle group and lattice data are used by the old
  threefold's definition in `Shared/`, which may not import `Center/`): only agreement theorems, no
  retirement.

## Blocked
- None (P11a, P11b are registered items, not blockers: the native theorem is green with them as
  hypotheses and unconditionally through the six-sphere).

## Check lines (head of this commit)
`lake build Lib Shared Center Center.Proof.AxiomAudit W4W1` → `Build completed successfully (9733 jobs)`,
411 probes, all within `[propext, Classical.choice, Quot.sound]`, no `sorryAx`;
`lake build Solution S6Shortcuts S6 Challenge` → `Build completed successfully (9490 jobs)`,
`Mathoverflow1973.mathoverflow_1973` within the three axioms;
`lake build Lib.AxiomAudit Shared.Proof.AxiomAudit Unused W4W1.AxiomAudit S6.AxiomAudit` →
`Build completed successfully (9716 jobs)`, 6,886 probes, all within the three axioms, no `sorryAx`;
`closure_count Center.Native.AnalyticRealization Center.Native.ZeroIdentification.analyticRealization Hopf`
→ `93801 constants, 0 from modules with prefix Hopf`;
Historical `closure_count W4W1.NativeCircuit Center.Native.mathoverflow_1973_of_identification Hopf`
→ `131913 constants, 0` (the theorem now imports through `W4W1.LegacyIdentificationEndpoint`);
`scripts/lib_stock_census.py --check` → `ratchet PASS: 38 <= baseline 1648`; isolation greps empty.

---

# Documentation corrections — 2026-10-20

## Done
- F1: `7943868a`; contragredient action wording corrected.
- Dated integration status in ITEM-27 and ITEM-29: `3f40ffca`.
- F2: this commit (parent `3f40ffca`); mathematical docstrings throughout Center/Native,
  43 Lean files, with declarations and proofs byte-for-byte unchanged outside docstrings.
- Guarded Center build/audit: `Build completed successfully (9110 jobs).`
- Full standing build/audit targets: `Build completed successfully (9738 jobs).`
- All axiom probes allowed; shared packages unchanged; isolation, census and diff checks pass.
- Receipt and full file list: `Center/reports/native/ITEM-32.md`.

## In progress
- None.

## Next
- Coordinator integration; no push or merge performed by this seat.

## Blocked
- None.

---

# Center/Native — progress (seat Claude Fable 5.1, branch `center/native`, worktree `/home/goblin/hopf-center`)

Source head of `W4W1`: `center-solution@84a62a02`.  Base: `lib/integration@bf6688c0`.

## Done
- Stage 0 (`83c8daad`): `W4W1` imported and green on this branch (`Center/reports/native/STAGE-0.md`).
- Stage 1: `Center/Native/{Lattice,TriangleGroup,Torus,EulerClass,LatticeTable}.lean`, fully proved
  (`Center/reports/native/STAGE-1.md`, includes the check of the reframing against the paper).

- Stage 2: carrier interface `Center.Carrier` (`Center/Native/Carrier.lean`), generic circuit
  `W4W1/CarrierCircuit.lean`, bridge `W4W1/CenterNativeBridge.lean`, old-threefold instance
  `W4W1/LegacyCarrier.lean`; root theorem through the carrier (`Center/reports/native/STAGE-2.md`).

- Stage 3: `Center/Native/{HomeomorphAction,HyperbolicBase,OpenCenter,CuspShear,ClosedCenter}.lean`,
  `W4W1/NativeCircuit.lean`: the open center `(ℍ × ℝ⁴)/DeckGroup` with the explicit `(3,4,∞)`
  matrices and the deck relations, the cusp mapping torus and framing shear, the closed center and
  its receipts as placeholders, the native carrier, the final theorems
  `native_threeStepCircuit` and `mathoverflow_1973_of_native` (`Center/reports/native/STAGE-3.md`,
  register `Center/Native/PLACEHOLDERS.md`, 11 entries).

- Stage 4 (arithmetic part): `Center/Native/{LatticeTableHigher,CyclicCohomology,RankOne}.lean` —
  Lemma 4.3 in degrees 2, 3; the orders 3, 4 of the extension classes and the `12`; the clutching
  sum; the rank-one shadow `RankOneGroup ℓ₀ ≅ ℤ/|12ℓ₀-1|` (`Center/reports/native/STAGE-4.md`).

- Round 2, item 1 (`2e55c403`): the recognition stock out of `Hopf/` → `Shared/Proof/`; closure of
  the native theorems has 0 `Hopf.*` constants (`Center/reports/native/ITEM-1.md`, envdiff PASS).
- Round 2, item 2: `W2` reads the page of `X_ℓ` (`Center.FamilyCarrier`, `native_w2_iff`;
  `Center/reports/native/ITEM-2.md`).

- Round 2, item 3: rank-`n` refactor (`LatticeData n`, generic `Torus`/`OpenCenter`, instances
  `paperData`, `rankOneData`; `Center/reports/native/ITEM-3.md`).

- Round 2, items 4–5: `DeckGroupStructure.lean` — `DeckGroup ≤ AffineLift`, freeness of the deck
  action for every rank from the base statement P1′ (`BaseFixedPointConjugate`); the rank-one
  instance goes through the same generic statements (`Center/reports/native/ITEM-5.md`).

- Round 2, item 6: `BaseProjection.lean` — the projection `X° → ℍ/Γ`, continuous, surjective,
  fibres `Tⁿ/Stab(h)` (`Center/reports/native/ITEM-6.md`).

- Round 2, item 6b: `DeckGroupProper.lean` — proper discontinuity of the deck action for every rank
  from `BaseDiscreteness` (P2 → P2′); the open-center placeholders are now base statements only.

- Round 2, item 7: `OpenCenterFundamentalGroup.lean` — `π₁(X°) ≅ DeckGroupᵐᵒᵖ` under P1′, P2′
  (`Center/reports/native/ITEM-7.md`).

- Round 2, item 8: `ClosedCenterGluing.lean`, `Placeholders.lean` — `X_ℓ = X° ∪_{φ₀∘s_ℓ} N₀` defined
  from the cusp-cap data, compactness proved, P3 split into P3/P3′ (`Center/reports/native/ITEM-8.md`).

- Round 2 summary: `Center/reports/native/ROUND-2.md`.

- Round 3, item 9 (faithfulness): `BaseFaithful.lean` — `Γ` acts faithfully on `ℍ` by ping-pong
  (`Center/reports/native/ITEM-9.md`); P2′ is discreteness only.

- Round 3, item 10: `FreeProductTorsion.lean`, `BaseFixedPoint.lean` — torsion in a free product is
  conjugate into a factor; P1′ follows from P2′ (`Center/reports/native/ITEM-10.md`).

- Round 3, item 11: `CuspLift.lean` — the cusp lift `ã₀` and its charge `-1/12`; the cusp end
  itself stays a placeholder (isotopy affine→linear, horoball embeddedness from P2′)
  (`Center/reports/native/ITEM-11.md`).

- Round 4, item 12: `MappingTorus` on the affine cusp map `g₀` (`Center/reports/native/ITEM-12.md`).

- Round 4, item 13: `CuspCoordinate.lean`, `CuspEnd.lean` — the horocyclic coordinate at
  `c₁ = 1 + √2` in which `a₀` is `w ↦ w + 1/2`; the cusp end `(B_R × ℝ⁴)/⟨ã₀, Λ⟩` of `X°`,
  identified with `MT(g₀) × (0,1)` (proved), continuous and open into `X°`; its injectivity is
  the base statement P3a (precise invariance of the horoball); P3 = P3a + cap + compact core
  (`Center/reports/native/ITEM-13.md`).

- Round 4, item 14: `OpenGluing.lean` (the gluing lemma for two spaces along a common open
  subset, generic) and `ClosedCenterGluing.lean` rewritten on it — the topology of
  `X_ℓ = Glue cuspEnd (collar ∘ s_ℓ)` is proved (compact, Hausdorff from P2′, second countable,
  `X°` openly embedded with compact complement); **P3′ discharged**.  The old compact-cap form of P3
  was jointly unsatisfiable with P3′; the cap is now the open cap with a closed outer collar and
  compact inner cap, and the cusp end has a closed inner half (P3a′)
  (`Center/reports/native/ITEM-14.md`).

- Round 5, item 15: `CuspEndProper.lean` — the `Γ`-saturation of the closed horoball `B̄_{2R}` is
  closed (shell of width `log 2`, isometry of `baseAction`, precise invariance), so the inner half
  of the cusp end is closed in `X°`: P3a′ discharged from P3a alone (`Center/reports/native/ITEM-15.md`).
  Register discipline: an inhabitation table for every placeholder structure (`1fa9eb82`).

- Round 5, item 16: `BaseCuspEnd.lean` (the cusp end `(ℝ/ℤ) × (0,1) → ℍ/Γ` of the base, an open
  embedding under P3a, over which the cusp end of `X°` lies; the shear covers the identity),
  the compactified base `CompactBase = OnePoint (ℍ/Γ)` and the continuous projection
  `X_ℓ → ℍ/Γ ∪ {cusp}` (`ClosedCenterGluing.lean`, the cap projection added to P3b), and
  `LerayPage.lean`: the literal Leray spectral sequence of that projection with its page two;
  P9 is now its packaging (`Center/reports/native/ITEM-16.md`).

- Round 6, item 17: `BaseDiscrete.lean` — **P2′ proved**: the ping-pong has a free open region
  (`pingRegion ∋ 2i`), every nontrivial `g ∈ Γ` moves it into `pingX₁ ∪ pingX₂`, and a group of
  isometries of a proper metric space with such a region acts properly discontinuously; the open
  center is unconditional (`Center/reports/native/ITEM-17.md`).

- Round 6, item 18: `CuspStabilizer.lean` — **P3a proved**: Shimizu's lemma (the conjugates
  `g_{n+1} = g_n a₀ g_n⁻¹` converge against proper discontinuity), elements of the cusp stabiliser
  are translations, the translation subgroup is `(1/2)ℤ` (free-region strip of width `1/4`,
  `Γ → ℤ/4`), precise invariance of `B_R` for `R ≥ 1/2`; `CuspData` keeps only `R ≥ 1/2`
  (`Center/reports/native/ITEM-18.md`).

- Round 7, item 19: `Covering.lean` — **the quadrilateral is a fundamental domain**: its
  translates cover `ℍ` (Dirichlet argument from `2i`: an orbit point of minimal distance exists by
  proper discontinuity, and the four sides are the perpendicular bisectors to `a₂^{±1}·2i`,
  `a₁^{±1}·2i`); `CompactCore.lean` — **P3c proved**: a point of the quadrilateral with
  `im < 1/(6R)` lies in a horoball of radius `2R`, so the core is the image of a compact set
  (`Center/reports/native/ITEM-19.md`).  `CuspData` is now the cap data P3b only.

## In progress
- round 11, item 28: P9 step (i) part 3 (see Next); everything committed is green.

## Done in round 8
- Item 20 (`7d2c3b41`, next commit): **`ℍ/Γ ∪ {cusp} ≃ₜ S²`** — `TileBoundary.lean` (the boundary
  identifications of the quadrilateral: `z, g z ∈ tile, g ≠ 1 ⟹ z ∈ ∂tile ∧ g z = σ z`, by the
  coincidence of each side pairing with the reflection `σ : z ↦ -z̄` and local coverings by the
  adjacent translates), `BasePlane.lean` (the half-quadrilateral onto the closed upper half-plane by
  `-cos` of the straightened horocyclic coordinate; the plane map `ℍ → ℂ`), `BaseSphere.lean`
  (`ℍ/Γ ≃ₜ ℂ` as a proper continuous bijection, `CompactBase ≃ₜ OnePoint ℂ ≃ₜ S²`)
  (`Center/reports/native/ITEM-20.md`).
- Item 21 (`3ec34f7f` → next commit): **P9 and P10 at `ℓ = 0` reduced to the abutment** —
  `BaseCohomology.lean` (the base is the two-sphere: projective dimension `< 3` of its unit sheaf,
  every Leray term `E₂^{a,b}` with `a ≥ 3` vanishes for every `ℓ`; `H²(B; ℤ) ≅ ℤ`), `LowerPage.lean`
  (`PageInputs ℓ` = three left-edge coordinates + `Hⁿ(X_ℓ; ℤ) = 0`, `1 ≤ n ≤ 4`; the three lower `d₂`
  bijective and the middle groups zero by first-quadrant stabilisation, `Packaging ℓ` and the
  lower transfer derived), `ZeroCohomology.lean` (`Hⁿ(X_0; ℤ) = 0` from P4, P5, P7); `Placeholders`
  now has `sections`, `packagingNonzero`, `notTransfer` and `lowerTransfer_iff` is a theorem (`Center/reports/native/ITEM-21.md`).
- Item 22 (no code): P3b analysed and registered precisely — the cap is Mumford's toroidal (Type III)
  degeneration `Y_{<ε}/Λ̄` of the paper's Construction 2.5; toric varieties are not in Mathlib or
  `Lib`; the cheap fillings make P4, P5 false and are rejected; routes and estimates in
  `Center/reports/native/ITEM-22.md`, with a recommendation (next: van Kampen reductions of P5, P6
  against the abstract cap with Lemma 2.6 as fields).

## Done in round 9
- Item 23 (`ITEM-23.md`): **P5 and P6 discharged** against the abstract cap.  `CoveringNaturality.lean`
  (naturality of Mathlib's monodromy identification `π₁ ≃ Gᵐᵒᵖ`; promoted to `Lib/Topology/Covering/Naturality.lean` 2026-10-14),
  `CuspEndFundamentalGroup.lean` (`π₁(MT(g₀) × (0,1)) ≅ ⟨ã₀, Λ⟩ᵐᵒᵖ` by the covering `B_R × ℝ⁴ → CuspEnd R`,
  `π₁(X°) ≅ Γ̃ᵐᵒᵖ` unconditional, naturality along the horoball embedding, the shear lift `S_ℓ` with
  `S_ℓ ã₀ S_ℓ⁻¹ = t_{ℓγ̃} ã₀`, `(s_ℓ)_* = shearConj ℓ`), `DeckGroupCharacter.lean` (the charge character
  `Γ̃ ↠ ℤ`, `e ↦ 12γ(c(e))`, the cusp relations `⟨⟨t_{w̃}, t_{δ̃}, t_{ℓγ̃} ã₀⟩⟩` with relator charge
  `p = 12ℓ - 1`, and `relationSubgroup 0 = ⊤`), `ClosedCenterFundamentalGroup.lean` (the two-open cover
  `X_ℓ = X° ∪ N₀` with `Lib`'s van Kampen: `π₁(X_ℓ) ↠ ℤ/|12ℓ - 1|`, `π₁(X_0) = 1`).  `CuspData` carries
  Lemma 2.6 as fields (`pathConnectedSpace`, `collar_surjective`, `collar_ker`), which give
  `π₁(N₀) ≅ ℤ²` (`CapFundamentalGroup.lean`, the bar character `ã₀^k t_m ↦ (m₀, m₁)`); `H₁(X_0) = 0` from P5
  by Hurewicz (P7 is now degrees `2`–`5`); the shear moved to the cap side of the gluing (the paper's
  `φ₀ ∘ s_ℓ`; the old side was `X_{-ℓ}`).  (d) and (f) assessed and registered, not built
  (`ITEM-23.md`: (f) needs the Ext half of the universal coefficient theorem; (d) is three large
  pieces, one of them a cap statement).

## Done in round 10
- The toric cap landed (`c7088098`, `Center/Native/ToricCap/`, `Center/reports/native/CAP-1.md`:
  `toricCuspData R hR : CuspData` for every `R ≥ 1/2`, fully proved).
- Item 24 (`ITEM-24.md`): **P3 retired** — `Placeholders` loses the field `cusp`; the cusp data is
  `toricCusp := ToricCap.toricCuspDataHalf` (`R = 1/2`), `toricCuspCap` its cap data; the toric
  closed center `ToricClosed ℓ`, its projection, `π₁(X_ℓ) ↠ ℤ/|12ℓ - 1|`, `π₁(X_0) = 1`,
  `π₁(X_ℓ) = 1 → ℓ = 0` are stated with no hypothesis.  Conventions of CAP-1 and ITEM-23 reconciled
  (one automorphism of `ℤ²` in the identification of `π₁(N₀)`, invisible to every statement).

- Item 25 (`ITEM-25.md`): **P4 discharged** — `Center/Native/Smooth/`: `QuotientManifold.lean`
  (the quotient manifold of a smooth quotient covering over any field; merged into `Lib/Topology/Covering/Quotient.lean` 2026-10-14),
  `Gluing.lean` (`Glue e f` is a manifold when both sides and both transitions are; now
  `Lib/Geometry/Manifold/Gluing/OpenEmbedding.lean`), `OpenCenter.lean` (`ℍ × ℝ⁴ ⊆ ℂ³` by one chart, Möbius maps smooth, the affine deck
  group smooth, `X°` a manifold), `ToricCap.lean` (`Y` charted by `coordChart σ` with the monomial
  transitions holomorphic on `Dom`, the tube and `N₀ = Y_{<1}/Λ̄` manifolds), `Overlap.lean` (the
  lift `torusMk ∘ affineParam ∘ horoParam` of `collar ∘ cuspEnd⁻¹` is smooth; descent),
  `OverlapInverse.lean` (local sections through a branch of `log` and `logInv`; the inverse
  transition is smooth), `ClosedCenter.lean` (`toricSmoothZero`).  `Placeholders` loses `smooth`;
  four fields remain (`homology`, `sections`, `packagingNonzero`, `notTransfer`).

- Item 26 (`ITEM-26.md`): the "if time remains" item — (i) the stalk formula over the regular
  locus, (ii)/(iii) and `cuspSpecialization` (Lemma 4.4) stated precisely against the concrete
  cap with the `Lib` tools named (`PrincipalCoverLocalSystem`, `ConstantProductPositiveFibreIndependence`,
  `FibreStalkEvaluation`) and estimates (about two seat-weeks each); built: the central fibre
  `W = centralFibre = {capHeight = 0}` (`Center/Native/ToricCap/CentralFibre.lean`), the fibre of the
  projection over the cusp point, closed, compact, the complement of the torus part, nonempty.

## Promotions to `Lib` (2026-10-14, owner's decision (a); `Lib/reports/center-promotions/RECEIPT.md`)
- File moves: `FreeProductTorsion` → `Lib/GroupTheory/FreeProduct/Torsion.lean`; `OpenGluing` →
  `Lib/Topology/Gluing/OpenEmbedding.lean` (`Center.Native.Glue` is now `Glue`); `Smooth/Gluing` →
  `Lib/Geometry/Manifold/Gluing/OpenEmbedding.lean`; `CoveringNaturality` → `Lib/Topology/Covering/Naturality.lean`;
  the 12 Morse pieces and `MorseCancellation` of `Shared/Proof/` → `Lib/Geometry/Manifold/Morse/Recognition/`.
- `Smooth/QuotientManifold` deleted: `Lib/Topology/Covering/Quotient.lean` states the six quotient-manifold
  theorems over any nontrivially normed field and gained `CoveringQuotient.contMDiffOn_of_comp_of_image`.
- Block moves (names without the `Center.Native` prefix): `properlyDiscontinuousSMul_of_free_open`,
  `UpperHalfPlane.dist_lt_dist_iff`, the `FundamentalGroup.mapOfEq` transport lemmas, `MonoidHom.ofOp`,
  `Subgroup.unop_normal`, `SingularMayerVietoris.singularHomology_one_subsingleton_of_simplyConnected`,
  `isOpen_prod_discrete_iff`/`isClosed_prod_discrete_iff`, `Complex.exp_eq_exp_real_imag`,
  `contDiffAt_zpow_complex`, `contDiff_ofReal_comp`, the `UpperHalfPlane.mobius` block; generalised:
  `glueHomeo_zpow_invariant` → `Homeomorph.zpow_invariant`.
- Left in `Center`: `inv_mem_of_smul_mem_closedTile` (generalising needs new typeclass context), the
  `PageInputs` abutment argument (stated for the page of `X_ℓ`), the singleton-chart criteria of `OpenCenter`
  (restatement needed), `continuous_if_le` (Mathlib's).
- Checks at the head of the pass: `lake build Lib Shared Center Center.Proof.AxiomAudit W4W1` → 9697 jobs, 322 Center
  probes standard; `lake build Solution S6Shortcuts S6 Challenge` → 9478 jobs; `lake build Lib.AxiomAudit
  Shared.Proof.AxiomAudit Unused` → 9443 jobs, 4136 probes standard, no `sorryAx`; closure of
  `mathoverflow_1973_of_native` → `108422 constants, 0 from modules with prefix Hopf`; census `ratchet PASS: 38 <= 1648`;
  isolation greps empty; envdiff: lost 6 (the deleted `QuotientManifold` copies), added 0, 29 module moves = the moves,
  the field generalisation and `Homeomorph.zpow_invariant` the only type changes (receipt).

## Done in round 11
- Item 28 (`ITEM-28.md`, commits `24761f8c`, `ea3f0e34`): **P9 step (i), parts 1–2** —
  `RegularLocus.lean` (the regular locus of `ℍ` is open, free open neighbourhoods, the principal
  `Γ`-cover `ℍ° → B°`, `U × T⁴ ≃ₜ baseProjection⁻¹(baseMk '' U)` over every free open `U`),
  `RegularFibre.lean` (the same for `X_ℓ → S²`, every `ℓ`; the fibre over a regular point is `T⁴`;
  `ℝ⁴ → T⁴` is a local homeomorphism so `T⁴` is strongly locally contractible),
  `RegularStalk.lean` (**the stalk formula** `(Rᵇ f_* ℤ)_{[z]} ≅ Hᵇ(f⁻¹[z]; ℤ)`, `b ≥ 1`, for every
  regular `[z]` and every `ℓ`, by `Lib`'s cofinal criterion on the images of free contractible
  Euclidean discs); third commit: the fibre map `fibreAt ℓ z : T⁴ → X_ℓ` with its equivariance
  `fibreAt (g • z) (torusAction g x) = fibreAt z x` (the geometric input of part 3's
  `section_equivariant`).  P7/P8/orientability assessed, not built (direction of the abutment is
  forward only; no duality/orientation theory in `Lib`).  Register unchanged (four fields).

- Promotion (`Lib/reports/center-promotions/RECEIPT-2.md`, owner's decision via the coordinator): the
  exterior-power action on the homology of the four-torus moved verbatim from `Hopf/Proof/LCP/Specialization.lean`
  and `Hopf/Proof/FiniteCore.lean` to `Lib/AlgebraicTopology/SingularHomology/TorusExterior.lean` (98 source
  declarations, 1-to-1 module moves); the five lemmas the old proof stated through its period domain are
  proved generically for every rank (`coordinateH1_apply`, `coordinateH1_bijective`, `coordinateH1_matrix_natural`,
  …; envdiff lost 0, changed type 5 accepted, added 13 in `Lib`); importers rerouted (three call sites);
  `basedProductHomotopyEquiv` needed no `omit` (its signature never had the compactness instances, dump hash
  unchanged) and `RegularStalk.lean` uses it directly.  Chain `lake build Solution S6Shortcuts S6 Challenge` →
  9479 jobs; `Lib.AxiomAudit Shared.Proof.AxiomAudit Unused` → 9444 jobs, 4146 probes standard, no `sorryAx`.
- The merge of `center/uct` was denied to this seat by its permission system and done by the coordinator
  (`284ed19c`); the retirement of `notTransfer` followed (below).

- Item 29 (`ITEM-29.md`, commits `ff470735`, `1aedf98a`, this commit): **P9 step (i) complete** —
  `RegularConnected.lean` (ℍ° path connected: the singular locus is the `Γ`-orbit of the two cone points,
  countable; `ℍ ≃ₜ ℂ`), `TorusCohomologyAction.lean` (`Γ` acts on `Hᵇ(T⁴; ℤ)` by the contragredient pullback),
  `RegularStalkMap.lean` (the principal cover `ℍ° → B° ⊆ S²`; the stalk maps, isomorphisms, deck-equivariant),
  `RegularLocalConstancy.lean` (locally constant along sections: local representatives, the slice pullbacks over a
  contractible disc are homotopic), `RegularLocalSystem.lean` (`Rᵇ f_* ℤ|_{B°} ≅ L(Hᵇ(T⁴))`, `Γ(B°, Rᵇ f_* ℤ) ≃ Hᵇ(T⁴)^Γ`),
  `TorusInvariants.lean` (UCT + `TorusExterior` + lattice tables: `Hᵇ(T⁴; ℤ)^Γ ≃ ℤ`, `b = 1, 2, 3`;
  `regularSectionsEquivInt ℓ i : H⁰(B°, R^{i+1} f_* ℤ) ≃+ ℤ` for every `ℓ`).  Register unchanged (four fields);
  `sections` needs (ii) and (iii) only.

- Merge of `center/uct` (`284ed19c`, by the coordinator) and **P10 retired** (this commit): the field
  `notTransfer` of `Placeholders` is now the theorem `Placeholders.notTransfer := toric_notTransfer_field
  packagingNonzero` (`Center/Native/NoTransfer.lean`, ITEM-27, backward route: torsion in `H₁(X_ℓ)` from the
  group relations, `H²(X_ℓ) ≠ 0` by the `Ext` half of the UCT against the forward abutment of a transfer; the
  forward `d₂ = ×p` of Props. 4.8–4.9 is not claimed).  `Placeholders.lean` split: the family, projection and
  `π₁` receipts are `Center/Native/ToricClosed.lean` (imported by `NoTransfer`, `RegularFibre`), the structure
  stays in `Placeholders.lean` (now importing `NoTransfer`).  Three fields remain: `homology`, `sections`,
  `packagingNonzero`.  Merged tree: `lake build Center Center.Proof.AxiomAudit Lib.AxiomAudit W4W1` → 9713 jobs,
  4411 probes standard, no `sorryAx`.

## Next (owner's choice, `ITEM-23.md`, `ITEM-26.md`, `ITEM-29.md`)
- P9 at `ℓ = 0`, steps (ii), (iii): registered precisely against the paper in `ITEM-30.md` and the P9
  row — cone-point stalks (a seat-week), torsion-freeness of `Hᵇ(S_i; ℤ)` and the index table (Poincaré
  duality or the cellular Cartan–Leray computation: several seat-weeks of `Lib`), the cusp stalk through the
  toric collapse onto the central fibre (CW/relative cohomology, toric del Pezzo, branch spectral sequence:
  several seat-weeks of `Lib`), the assembly (a seat-week).  **Blocked on these registered items.**
- (superseded) step (i) part 3: done.
- P9 at `ℓ = 0`, step (i) part 3: `Rᵇ f_* ℤ|_{B°}` is the local system of `ℍ° → B°` with
  coefficients `Hᵇ(T⁴)` (`StalkComparisonData`: the stalk maps from `regularStalkToFibre_isIso`,
  equivariance under the deck lifts, local constancy on the product charts), then `Hᵇ(T⁴) ≅ ∧ᵇ ℤ⁴`
  equivariantly (the exterior-power action formula of `Hopf/Proof/LCP/Specialization.lean` is the
  `Lib` candidate), then the invariants of `LatticeTable*.lean` (about one seat-week).
- `cuspSpecialization`: the retraction of `{|t| < ε}/Λ̄` onto `W` and `Hᵇ(W) ≅ (∧ᵇV)^{T₀}`.
- The Ext half of the universal coefficient theorem in `Lib` would make P10 for `ℓ ≠ 0` a theorem
  given P9 for `ℓ ≠ 0` (`ITEM-23.md`).

## Blocked
- P7 in degrees `2`–`5`, P8 (homology of `X_0`): Lemma 4.11 / Poincaré duality, not in `Lib`.

## Check lines (round 11, head of this commit)
`lake build Center Center.Proof.AxiomAudit W4W1` → `Build completed successfully (9664 jobs)`; 369 probes,
all within `[propext, Classical.choice, Quot.sound]`, no `sorryAx`;
`closure_count W4W1.NativeCircuit Center.Native.mathoverflow_1973_of_native Hopf` → `108600 constants, 0 from modules with prefix Hopf`
(the closure now contains the backward route of `NoTransfer`);
`scripts/lib_stock_census.py --check` → `ratchet PASS: 38 <= baseline 1648`; isolation greps empty.
(Earlier in round 11: `9648 jobs`; 337 probes,
all within `[propext, Classical.choice, Quot.sound]`, no `sorryAx` (15 new: `isOpen_regularLocus`,
`exists_isFreeOpen_subset`, `isQuotientCoveringMap_regularMk`, `localTrivHomeo`, `localTriv_image_slice`,
`isLocalHomeomorph_toTorus`, `torus_stronglyLocallyContractibleSpace`, `mem_range_inclusion_of_toricProjection_eq_coe`,
`closedLocalTrivHomeo`, `regularFibreHomeo`, `contractibleSpace_disc`, `cofinalEvaluation_bijective`, `regularStalkToFibre_isIso`,
`fibreAt_smul`, `fibreAt_injective`).)
