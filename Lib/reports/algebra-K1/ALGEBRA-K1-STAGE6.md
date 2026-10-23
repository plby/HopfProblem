# K1 — Stage 6 receipt: marked lattice extensions

Model: Claude Opus 5.5 (seat `stage6-algebra-K1`, effort high). Date: 2026-10-23.

Worktree `/home/goblin/hopf-stage6-algebra-K1`, branch `seat/stage6-algebra-K1`.
Verified before editing: `git rev-parse HEAD` = `304a1391c1f813eb9ed630699f5f8b620fae007e`
(the brief's head, `center/native`); `sha256sum` of the ledger
`/home/goblin/s6-notes/S6-W1-W4/LIB_MARKED_LATTICE_EXTENSIONS_LEDGER.md` =
`ee2061ea270f4ea27a9715a8c905ca605a1b98417acbd133b26d8562ebc74365` (the reviewed hash).
Toolchain Lean v4.33.0, Lake 5, through `/home/goblin/seats/stage6-algebra-K1/lake.sh` only.

Signature check: every recorded declaration of a boundary's node records (`signature` blocks of
ledger §2) is found verbatim, modulo whitespace, in the destination file (docstrings ignored);
the namespace/universe/variable context of every record is reproduced verbatim per node.

## Actual supplier signatures

All 150 already-green external APIs named in the `dependencies` fields of the 47 records were
`#check`ed at `304a1391` in one file importing the existing modules of the records' import lists
(`lake.sh env lean`, exit 0, no error). The project-side files that define them
(`Lib/Algebra/Module/FreeIntSubmodule.lean`, `Lib/GroupTheory/FreeProduct/Torsion.lean`,
`Lib/LinearAlgebra/ExteriorPower/ExteriorProductCoordinates.lean`, `Lib/LinearAlgebra/SquareZero.lean`,
`Lib/RepresentationTheory/CyclicIntegralAlgebra.lean`, `Center/Native/{BaseFaithful,
DeckGroupCharacter,FinitePointLattices,LatticeTableHigher,OpenCenter,TriangleGroup,Lattice,
LatticeTable}.lean`) differ from the frozen `e001c3bc` only by insertions (in
`FinitePointLattices` and `CyclicIntegralAlgebra`); no recorded type changed, so no Stage-5
return arises from the head move. The verbatim `#check` output is `Lib/reports/algebra-K1/SUPPLIER-SIGNATURES.md`.

## Boundaries

### B01 — N01–N05, `Lib/Algebra/MarkedLatticeExtensions/Basic.lean`

- header `module` / `public import` / `@[expose] public noncomputable section`; new module
  registered in `Lib.lean`, all 22 outputs probed in `Lib/AxiomAudit.lean`.
- outputs: the 22 names of ledger §3 B01, signatures as recorded; constructor data as in the
  representation tables (`extract`, `triangular`, `reconstruct`, `reconstructionIso`).
  `splitEquiv` is `AddEquiv.ofBijective` of `(k, n) ↦ inl k + n • s`, so `splitEquiv_apply` is `rfl`.
- focused check: `lake.sh build Lib.Algebra.MarkedLatticeExtensions.Basic` →
  `Build completed successfully (2410 jobs).`
- axioms: 22 outputs printed, all within `[propext, Classical.choice, Quot.sound]`.
- commit: `9e341e40`.

### B02 — N06–N08, `Lib/Algebra/MarkedLatticeExtensions/Gauge.lean`

- header `module` / `public import` / `@[expose] public noncomputable section`; registered in
  `Lib.lean`, probes in `Lib/AxiomAudit.lean`.
- constructor data as in the representation tables (`gauge`, `gaugeMap`, `gaugeIso`,
  `comparisonMap`, `comparisonIso`, both groupoids' `Hom`, `reconstructionFunctor`,
  `restrictPresentation`). `reconstructionEquivalence` is `reconstructionFunctor.asEquivalence`
  (faithful, full, essentially surjective via `reconstructionIso` along a chosen charge-one vector).
- public helper declarations (Lean details, no new mathematics; public because exposed definition
  bodies of the module system cannot refer to private declarations): `presentation_ext`,
  `presentationIso_ext`, `markedIso_ext`, `presentationIsoRefl`, `presentationIsoTrans`,
  `presentationIsoSymm`, `markedIsoRefl`, `markedIsoTrans`, `markedIsoSymm` (the groupoid
  structures), `markedIso_reconstruct_totalEquiv`, `presentationIsoOfMarkedIso` and its two
  inverse laws, the inverse of `all_isomorphisms`.
- outputs: the 30 names of ledger §3 B02, signatures as recorded (whitespace-normalized
  containment check of every recorded declaration: 0 missing).
- focused check: `lake.sh build Lib.Algebra.MarkedLatticeExtensions.Gauge` → `Build completed successfully (2412 jobs).`
- axioms: 30 outputs printed, all within `[propext, Classical.choice, Quot.sound]`.
- commit: `9919fc8a`.

### B03 — N09–N12, `Lib/Algebra/MarkedLatticeExtensions/Normalization.lean`

- header `module` / `public import` / `@[expose] public noncomputable section`; registered in
  `Lib.lean`, probes in `Lib/AxiomAudit.lean`.
- constructor data as recorded (`cocycles` carrier, `unmarkedPresentation`, `signPresentation`,
  `signWrongPresentation`). `automorphismParameters` sends an automorphism to the shift of
  `presentationIsoOfMarkedIso` (so that `automorphismParameters_action` reads `gaugeMap t`).
- public helpers: `stabilizerPresentationIso` (the presentation automorphism of a stabilizer
  shift) and `shift_mem_markedStabilizer`.
- outputs: the 27 names of ledger §3 B03, signatures as recorded (whitespace-normalized
  containment check of every recorded declaration: 0 missing).
- focused check: `lake.sh build Lib.Algebra.MarkedLatticeExtensions.Normalization` → `Build completed successfully (2413 jobs).`
- axioms: 27 outputs printed, all within `[propext, Classical.choice, Quot.sound]`.
- commit: `ef90736c`.

### B04 — N13–N15, `Lib/RepresentationTheory/CyclicFreeProduct.lean`

- header `module` / `public import` / `@[expose] public noncomputable section`; registered in
  `Lib.lean`, probes in `Lib/AxiomAudit.lean`.
- `norm_apply` is placed before `triangular_pow` (which uses it); otherwise record order.
- public helpers: `cyclicLift` (the homomorphism `ℤ/n → H` with generator `↦ h`, `h^n = 1`, via
  `ZMod.lift`), `cyclicLift_generator`, `cyclic_hom_ext`, `cyclicGenerator_pow`.
  `binaryCyclicEquiv` is `MonoidHom.toMulEquiv` of the two universal lifts.
- outputs: the 16 names of ledger §3 B04, signatures as recorded (whitespace-normalized
  containment check of every recorded declaration: 0 missing).
- focused check: `lake.sh build Lib.RepresentationTheory.CyclicFreeProduct` → `Build completed successfully (2416 jobs).`
- axioms: 16 outputs printed, all within `[propext, Classical.choice, Quot.sound]`.
- commit: `9b6de8e6`.

### B05 — N16–N20, `Lib/GroupTheory/AffineLatticeExtension/Basic.lean`

- header `module` / `public import` / `@[expose] public noncomputable section` (the recorded seven imports
  exactly); registered in `Lib.lean`, probes in `Lib/AxiomAudit.lean`.
- constructor data as recorded (`deckProjection` `toFun x := x.base`; `deckExtension`
  `inl := translation D`, `rightHom := deckProjection D`). `latticeAction` and `affineTorusAction`
  are `Monoid.CoprodI.lift` of `cyclicLift`; `torusLinearAction` is the induced torus automorphism
  (`QuotientAddGroup.congr` of `realEquiv`) composed with `latticeAction`. `deckPresentation` is
  `MulEquiv.ofBijective` of `PresentedGroup.toGroup` (injective because the translations form a
  normal subgroup whose quotient receives the free product); `finiteDeckPresentation` composes
  `deckPresentation` with an explicit isomorphism of the two presented groups.
  `deckRealization` is `MulAction.toPermHom` of the action `(g,c)·(h,x) = (gh, A_g x + c)`.
- `affineShift` is placed before `affineTorusAction`, and `deck_power`, `liftedReducedWord`,
  `deck_normal_form` before `deckPresentation` (which use them); otherwise record order.
- public helpers (Lean details): `realEquiv_apply_tmul`, `realEquiv_latticeInclusion`,
  `realEquiv_mul_apply`, `realEquiv_one_apply`, `range_map_realEquiv`, `torusAut`, `torusAut_mk`,
  `torusMk_surjective`, `torusAutHom`, `realMap_apply_tmul`, `latticeInclusion_apply`,
  `torusMk_latticeInclusion`, `of_eq_cyclicGenerator_pow`, `cyclicFreeProduct_induction`,
  `affineGenerator` (+`_apply`, `_pow_mk`, `_pow_order`), `realEquiv_affineShift`,
  `latticeAction_generator`, `affineTorusAction_generator`, `torusLinearAction_mk`,
  `affineTorusAction_apply`, `affineCocycle_mul`, `affineCocycle_one`, `affineCocycle_inv`,
  `deck_ext`, `realAction_mul_apply`, `realAction_one_apply`, `realAction_latticeInclusion`,
  `realAction_generator`, `finiteLift_pow`, `liftedReducedWord_base`, `deck_translation_of_base`,
  `deck_normal_form_exists`, `deckGenerators`, `deckGenerators_relators`, `deckLift`,
  `presentedTranslation`, `presented_conjugation`, `presented_power`, the instance
  `presentedTranslation_range_normal`, `presentedBase`, `presentedBase_comp`,
  `deckLift_translation`, `deckLift_injective`, `deckLift_surjective`,
  `hom_basisTranslationWord`, `ofFn_hom_zpow`, `ofFn_zpow_add`, `ofFn_zpow_single`,
  `finite_relator_one`, `finite_commute`, `finite_conjugation`, `finite_power`,
  `finiteTranslation` (+`_apply`, `_conjugation`), `presented_basisTranslation`, `finiteToDeck`,
  `deckToFinite`, `finiteDeckEquiv`, `deckMulAction`.
- outputs: the 49 names of ledger §3 B05, signatures as recorded (whitespace-normalized
  containment check of every recorded declaration: 0 missing).
- focused check: `lake.sh build Lib.GroupTheory.AffineLatticeExtension.Basic` → `Build completed successfully (2626 jobs).`
- axioms: 49 outputs printed, all within `[propext, Classical.choice, Quot.sound]`.
- commit: `58e0500d`.

### B06 — N21–N25, `Lib/GroupTheory/AffineLatticeExtension/Classification.lean`

- header legacy (ordinary `import` of the two recorded modules, `noncomputable section`);
  registered in `Lib.lean`, probes in `Lib/AxiomAudit.lean`.
- constructor data as recorded (`fixedExtensionSetoid` `r E E' := Nonempty (E.extension.Equiv E'.extension)`,
  `fixedSubgroup` `carrier := {k | A k = k}`, `orbitRelation` `r x y := ∃ g, rho g x = y`,
  `AffineDataIso.refl`/`.trans` lattice and order fields as recorded; `deckCharge`
  `toFun x := Multiplicative.ofAdd (realCharacter gamma x.shift)`).
  `extensionClassEquiv` sends a class to the classes of the power vectors of chosen lifts; its
  inverse is the deck-group extension of chosen representatives. Injectivity rests on the fact
  that every extension with lifts `r_i`, `r_i^{m_i} = t_{v_i}`, is presented by the deck
  relations of `(m, R(a_i), v)` (`extensionLift_bijective`). `deckMap` transports the base along
  `order_eq` (`cyclicCongr`) and the shift by `realEquiv`.
- public helpers (Lean details): `norm_fixed`, `fixedExtension_ker`, `fixedExtension_conj`,
  `fixedExtension_lift_change`, `extensionData` (reducible), `extensionLift` (+`_inl`, `_inr`,
  `_bijective`), `cyclicFreeProduct_closure`, `extension_equiv_of_vectors`, `chosenLift`
  (+`_spec`), `chosenVector` (+`_spec`), `extensionClass` (+`_eq`), `deckFixedExtension`,
  `cyclicCongr` (+`_generator`, `_heq`, `_symm_apply`, `_trans_apply`), `AffineDataIso.symm`,
  `realEquiv_trans_apply`, `realEquiv_refl_apply`, `realEquiv_symm_apply_apply`,
  `AffineDataIso.latticeAction_comm`, `.realAction_comm`, `.affineShift_comm`,
  `.affineCocycle_comm`, `torusEquivMap` (+`_mk`), `affineCocycle_generator`, `deckMapFun`, the
  instances `realSpace_isModuleTopology`, `realSpace_continuousAdd`, `realCharacter_realEquiv`,
  `gamma_pow_invariant`, `gamma_latticeAction`, `deckCharge_apply`, `nsmul_eq_zero_of_free`.
- outputs: the 35 names of ledger §3 B06, signatures as recorded (whitespace-normalized
  containment check of every recorded declaration: 0 missing).
- focused check: `lake.sh build Lib.GroupTheory.AffineLatticeExtension.Classification` → `Build completed successfully (2628 jobs).`
- axioms: 35 outputs printed, all within `[propext, Classical.choice, Quot.sound]`.
- commit: `ce746688`.

### B07 — N26–N29, `Lib/Algebra/MarkedLatticeExtensions/Quotients.lean`

- header legacy (ordinary `import` of the three recorded modules, `noncomputable section`);
  registered in `Lib.lean`, probes in `Lib/AxiomAudit.lean`.
- constructor data as recorded (`torusExactSequence` `inl := torusMap E.inl`,
  `rightHom := torusCharacter E.rightHom`). `torusProductHomeomorph` is
  `([y],[r]) ↦ torusMap E.inl [y] + [r s]` with inverse `(torusMap p, torusCharacter E.rightHom)`
  for the retraction `p` of `splitEquiv`; the exact sequence and the quotient homeomorphism are
  read off from it along a chosen vector of charge one. `torus_topology` uses the coordinates of
  a chosen basis (compact image of the unit cube; closed lattice). `nonprimitive_kernel_components`
  identifies the components of `ker(dγ)` with the fibres of `γ` (cosets of the connected
  `ker γ`), indexed by `Fin d`. `centralPresentation` is `MulEquiv.ofBijective` of
  `PresentedGroup.toGroup`, injective by the central cyclic subgroup argument.
- the frozen signature of `characterKernelTranslations` carries an unused `hinv` (linter warning,
  kept verbatim).
- public helpers (Lean details): `realMap_latticeInclusion`, `realMap_comp_apply`,
  `realMap_id_apply`, `realMap_continuous`, `torusMk_continuous`, `realCharacter_continuous`,
  `realCharacter_realMap`, `realCharacter_zero`, `realCharacter_latticeInclusion`,
  `addCircle_one_t2Space`, the instances `realSpace_isTopologicalAddGroup`,
  `realSpace_connectedSpace`, `torusMap_continuous`, `torusCharacter_continuous'`, `circleLift`
  (+`_mk`, `_continuous`), `splitRetraction` (+`_spec`, `_inl`, `_self`),
  `realMap_splitRetraction`, `torusProductHomeomorph_zero`,
  `torusCharacter_torusProductHomeomorph`, `torusProductHomeomorph_symm_snd`, `chargeOne`
  (+`_spec`), `torusMap_inl_eq`, `realCharacter_zsmul`, `torusCharacter_natSmul`,
  `realCharacter_realMap_ker`, `torusCharacter_ker_connected`, `quotientAddAction`,
  `mk_translation_eq`, `characterOne` (+`_spec`), `centralCharge_mk`, `centralGenerators`
  (+`_relators`).
- outputs: the 31 names of ledger §3 B07, signatures as recorded (whitespace-normalized
  containment check of every recorded declaration: 0 missing).
- focused check: `lake.sh build Lib.Algebra.MarkedLatticeExtensions.Quotients` → `Build completed successfully (2649 jobs).`
- axioms: 31 outputs printed, all within `[propext, Classical.choice, Quot.sound]`.
- commit: `43ba6075`.

### B08 — N30–N34, `Lib/LinearAlgebra/SquareZero/Quotient.lean`

- header legacy (ordinary `import` of the two recorded modules, `noncomputable section`);
  registered in `Lib.lean`, probes in `Lib/AxiomAudit.lean`.
- constructor data as recorded (`doubledSquareZero` `toFun x := (0,2*x.1)`). `squareZeroDesc` is
  `liftQ` of `D.rangeRestrict`; the kernel/quotient/image maps are `mapQ`/`codRestrict` of `F`;
  the equivalences are `LinearEquiv.ofLinearMap` of the maps of `F` and `F.symm`.
  `squareZero_integral_criterion` follows the textbook: rank-nullity via
  `Submodule.finrank_quotient_add_finrank`, finiteness of `ker D / im D` from equal ranks
  (`Submodule.finiteQuotient_iff`), and saturation; freeness of the quotient from
  `Module.free_iff_isTorsionFree`. `squareZeroBlockEquiv` is `LinearEquiv.ofBijective` of
  `(x, y) ↦ ∑ xᵢ liftsᵢ + ∑ yᵢ blᵢ`.
- frozen signatures with unused hypotheses (`hD` of `squareZeroKernelInclusion`, the equivalences
  and the kernel-quotient maps; `h` of `squareZeroCharacterInclusion`) give linter warnings, kept
  verbatim.
- public helpers (Lean details): `squareZero_apply_apply`, `squareZero_symm_comm`.
- outputs: the 37 names of ledger §3 B08, signatures as recorded (whitespace-normalized
  containment check of every recorded declaration: 0 missing).
- focused check: `lake.sh build Lib.LinearAlgebra.SquareZero.Quotient` → `Build completed successfully (2651 jobs).`
- axioms: 37 outputs printed, all within `[propext, Classical.choice, Quot.sound]`.
- commit: `dbffef43`.

### B09 — N35–N40, `Lib/LinearAlgebra/ExteriorPower/VolumeDuality.lean`

- header `module` / `public import` (the recorded six imports) / `@[expose] public noncomputable section`;
  registered in `Lib.lean`, probes in `Lib/AxiomAudit.lean`. The recorded node context opens
  nothing, so the file has no `open` lines.
- `exteriorForm` is `alternatingMapLinearEquiv.symm` composed with the pairing
  `q ↦ (w ↦ ω-coordinate of w ∧ q)`; `exteriorFormEquiv` is `LinearEquiv.ofBijective` of it, the
  pairing being bijective because on the bases `b.exteriorPower` it sends `e_S` to a unit multiple
  (shuffle sign times the `ω`-coordinate of the top basis vector) of the dual of the complementary
  pair. The top exterior power is identified with `R` by the determinant of the basis
  (`volumeEquiv`), giving `⋀ᵈ F = det F` (`map_top_eq_det_smul`). `volumeBasisFour` is the image
  of `Basis.singleton` under `volumeEquiv.symm`; `negVolume` is `omega.map (LinearEquiv.neg R)`;
  `scaledInverse` chooses the integral entries; `scaledInverseDualForm` is the alternating form of
  the bilinear form `∑ φ(bᵢ) Sᵢⱼ ψ(bⱼ)`.
- frozen signatures with unused hypotheses (`hM` of `exteriorForm`, `negVolume`; `hdiag`, `hdet`
  of `scaledInverse_alternating`) give linter warnings, kept verbatim.
- public helpers (Lean details): `exteriorPower_mul_mem`, `topMul`, `coe_topMul`, `coe_ιMulti_two`,
  `basis_fin_one_smul`, `basis_fin_one_coord_smul`, `exteriorForm_apply`, `volumeFunctional`
  (+`_ιMulti`), `topIndex` (+`_unique`), `eq_smul_topVector`, `volume_repr`, `volumeEquiv`,
  `map_top_eq_det_smul`, `coe_exteriorPower_map`, `volumePairing`, `exteriorForm_eq_pairing`,
  `pairCompl` (+`_disjoint`), `pairSign`, `eq_pairCompl_of_disjoint`, `topMul_basis_of_ne`,
  `topMul_basis_compl`, `volumePairing_basis`, `isUnit_coord_top`, `volumePairing_bijective`,
  `exteriorAlgebra_map_ι_ι_mul`, `volumeBasisFour_coord`, `det_fin_four`, `det_basis_four`,
  `topMul_ιMulti_two`, `wedge_ιMulti_two`, `neg_nonsing_inv`, `alternatingMatrix_transpose`,
  `alternatingMatrix_diag`, `alternatingOfBilin`, `dualBilin` (+`_apply`, `_self`),
  `alternatingBilin` (+`_apply`), `alternating_expand`.
- outputs: the 28 names of ledger §3 B09, signatures as recorded (whitespace-normalized
  containment check of every recorded declaration: 0 missing).
- focused check: `lake.sh build Lib.LinearAlgebra.ExteriorPower.VolumeDuality` → `Build completed successfully (1871 jobs).`
- axioms: 28 outputs printed, all within `[propext, Classical.choice, Quot.sound]`.
- commit: `8002b0e2`.

### B10 — N41, `Lib/RepresentationTheory/MarkedExtensionCohomology.lean`

- header `module` / `public import` (the two recorded imports) / `@[expose] public noncomputable section`;
  registered in `Lib.lean`, probes in `Lib/AxiomAudit.lean`.
- `repAut` is `AddEquiv.toIntLinearEquiv` of `A.ρ g` with inverse `A.ρ g⁻¹` (the module instance
  of the representation is passed explicitly, since instance search on `ULift ℤ`-modules finds
  `ULift.module` first); `cocycleDictionary` keeps the function and swaps the two sides of the
  cocycle identity; `cohomologyDictionary` is `quotientKerEquivOfSurjective` of the class map
  `H1π ∘ cocycleDictionary` after identifying its kernel with the coboundaries.
- public helpers (Lean details): `mem_coboundaries₁_iff'`, `cocycleClass` (+`_surjective`, `_ker`).
- outputs: the 7 names of ledger §3 B10, signatures as recorded (whitespace-normalized
  containment check of every recorded declaration: 0 missing).
- focused check: `lake.sh build Lib.RepresentationTheory.MarkedExtensionCohomology` → `Build completed successfully (2414 jobs).`
- axioms: 7 outputs printed, all within `[propext, Classical.choice, Quot.sound]`.
- commit: `11e8090f`.

### B11 — N42–N43, `Center/Native/Algebra/MarkedExtension.lean`

- header legacy (ordinary `import` of the four recorded modules, `noncomputable section`);
  registered in `Center.lean`, probes (and the import) in `Center/Proof/AxiomAudit.lean`.
- constructor data as recorded (`nativeExtension` `inl`, `rightHom`, `inl_injective`, `A`, `mark`;
  `nativeAffineData` `order`, `linear`, `vector`). `nativeAction` is
  `generalLinearEquiv ∘ GeneralLinearGroup.toLin ∘ homologyRep`; the kernel action `R` restricts it
  to `ker γ`; `nativeRealEquiv` is `TensorProduct.piScalarRight ℤ ℝ ℝ (Fin 4)`. The cocycle values
  `η(a₁) = (0,6,-6,-2)`, `η(a₂) = (0,0,-6,3)` are `A₁ γ̃ - γ̃`, `A₂ γ̃ - γ̃`; the normalized view is
  the gauge change by the first mark `v₁ - γ̃` (`splitting_change`).
- public helpers (Lean details): `γ_nativeAction`, `nativeKernelAction`, `latticeAction_native`,
  `extract_congr`.
- outputs: the 16 names of ledger §3 B11, signatures as recorded (whitespace-normalized
  containment check of every recorded declaration: 0 missing).
- focused check: `lake.sh build Center.Native.Algebra.MarkedExtension` → `Build completed successfully (8726 jobs).`
- axioms: 16 outputs printed, all within `[propext, Classical.choice, Quot.sound]`.
- commit: `825cced0`.

### B12 — N44–N45, `Center/Native/Algebra/AffineDeckComparison.lean`

- header legacy (ordinary `import` of the four recorded modules, `noncomputable section`);
  registered in `Center.lean`, probes (and the import) in `Center/Proof/AxiomAudit.lean`.
- constructor data as recorded (`nativeProductHomeomorph`; `nativeSplitAffineData` `order`, `linear`,
  `vector`; `nativeSplitAffineIso` `lattice`, `order_eq`). `nativeDeckEquiv` realizes a deck element
  as `baseAction × affineHomeo` on `ℍ × ℝ⁴` (`nativeRealize`), injective by faithfulness of the base
  action, with range the deck group `⟨Λ, ã₁, ã₂⟩` (normal form and `Subgroup.closure_le`); then
  `MonoidHom.ofInjective` and `MulEquiv.subgroupCongr`. `nativeOrbitHomeomorph` is `Quotient.map'`
  of `nativeProductHomeomorph`, equivariant by the deck comparison; the split version composes
  `equivariantOrbitHomeomorph` of `deckMap (nativeSplitAffineIso)` with it.
- public helpers (Lean details): `homeomorphToPerm`, `nativeCFPEquiv` (+`_apply`, `_gen_zero`,
  `_gen_one`; the free product of `nativeAffineData` with its order kept syntactic, so that
  rewriting is type-correct), `nativeMatrix`, `nativeRealEquiv_realAction`, `nativeRealizeHomeo`
  (+`_apply`), `nativeRealize` (+`_translation`, `_finiteLift_zero`, `_finiteLift_one`,
  `_injective`, `_range`), `nativeRealEquiv_affineShift`, `coe_nativeDeckEquiv`,
  `nativeProduct_equivariant`.
- outputs: the 13 names of ledger §3 B12, signatures as recorded (whitespace-normalized
  containment check of every recorded declaration: 0 missing).
- focused check: `lake.sh build Center.Native.Algebra.AffineDeckComparison` → `Build completed successfully (8739 jobs).`
- axioms: 13 outputs printed, all within `[propext, Classical.choice, Quot.sound]`.
- commit: `f7b5af3a`.

### B13 — N46, `Center/Native/Algebra/ExteriorForm.lean`

- header legacy (ordinary `import` of the three recorded modules, `noncomputable section`);
  registered in `Center.lean`, probes (and the import) in `Center/Proof/AxiomAudit.lean`.
- `nativeCohomologyAction` is built like `nativeAction` from `cohomologyRep`; `nativePairIndexEquiv`
  is `ofFinEmbEquiv` of the increasing enumerations of `pairIndex` (bijective by injectivity and
  `Set.powersetCard.card`). The bivector coordinates and the `wedge2` action come from
  `finCoordinates_map` (matrix of minors); invariance of the bivector, of the volume
  (`det = 1`), of `Q₀` and of `Q_Λ` is proved on `a₁, a₂` (integer matrix identities by `decide`)
  and propagated by `gamma_induction`; `Q_Λ = -6 Q₀⁻¹` from an explicit right inverse over `ℚ`.
- public helpers (Lean details): `nativeCohomologyAction_apply`, `_toLinearMap`, `nativeQ0_eq`,
  `gamma_induction`, `pairEmb` (+`_injective`), `pairIndex_injective`, `nativePairIndexEquiv_emb`,
  `finBasis_pair`, `nativeBivector_eq`, `nativeBivector_fixed`.
- outputs: the 10 names of ledger §3 B13, signatures as recorded (whitespace-normalized
  containment check of every recorded declaration: 0 missing).
- focused check: `lake.sh build Center.Native.Algebra.ExteriorForm` → `Build completed successfully (8732 jobs).`
- axioms: 10 outputs printed, all within `[propext, Classical.choice, Quot.sound]`.
- commit: `f5cb6715`.

### B14 — N47, `Center/Native/Algebra/SquareZeroQuotient.lean`

- header legacy (ordinary `import` of the two recorded modules, `noncomputable section`);
  registered in `Center.lean`, probes (and the import) in `Center/Proof/AxiomAudit.lean`.
- `nativeQuotientCoordinates` is `quotKerEquivOfSurjective` of `x ↦ (x₀, x₁)` after identifying
  `im N` with its kernel; `nativeImageCoordinates` is `y ↦ (y₂, y₃)` with inverse
  `(a, b) ↦ (0, 0, a, b)`; the exchange matrix is checked entrywise from `N(x) = (0, 0, x₁, -x₀)`.
- public helpers (Lean details): `nativeNLambda_apply`, `mem_range_nativeNLambda`,
  `firstCoordinates` (+`_surjective`), `range_nativeNLambda_eq_ker`.
- outputs: the 8 names of ledger §3 B14, signatures as recorded (whitespace-normalized
  containment check of every recorded declaration: 0 missing).
- focused check: `lake.sh build Center.Native.Algebra.SquareZeroQuotient` → `Build completed successfully (8732 jobs).`
- axioms: 8 outputs printed, all within `[propext, Classical.choice, Quot.sound]`.
- commit: `824ab09e`.

## Returns and supplier waits

None. All 47 nodes (329 outputs) were implemented with the recorded signatures; no node was
returned to Stage 5 or Stage 1–3, and no supplier wait arose.

Notes: the helper `torusMap` of B06 was renamed `torusEquivMap` before the B07 commit (B06 commit
amended), since `torusMap` is a recorded output of N26. Frozen signatures with unused hypotheses
give unused-variable linter warnings (listed per boundary); they are kept verbatim.

## Final standard checks (head `824ab09e`)

- `lake.sh build Lib Shared Center Center.Proof.AxiomAudit W4W1` → `Build completed successfully (9931 jobs).`;
  853 `#print axioms` lists in the log, none outside `[propext, Classical.choice, Quot.sound]`.
- chain `lake.sh build Solution S6Shortcuts S6 Challenge` → `Build completed successfully (9644 jobs).`
  (only the sanctioned `sorry` warning of `Challenge.lean:42`).
- `lake.sh env lean Lib/AxiomAudit.lean` → exit 0; 5525 axiom lists, none outside the three; 0 errors.
- `python3 scripts/lib_stock_census.py --check` → `ratchet PASS: 38 <= baseline 1648`.
- isolation greps over `*.lean`: `Lib` imports of `Shared|Hopf|Center|W4W1`: 0; `Shared` imports of
  `Hopf|Center`: 0; `Center` imports of `Hopf`: 0; no `sorry`/`axiom`/`opaque`/`native_decide` in the
  new files; the new `Lib` files name no project constant.

## Closure lines

- `W4W1.NativeCircuit Center.Native.mathoverflow_1973_of_native Shared.Proof.LCP` → 103200 constants, 0 from `Shared.Proof.LCP`.
- same with prefix `Hopf` → 0.
- `Center.Native.Algebra.AffineDeckComparison Center.Native.Algebra.nativeSplitOrbitHomeomorph` → 41307 constants, 0 from `Shared.Proof.LCP`, 0 from `Hopf`.
- `Center.Native.Algebra.ExteriorForm Center.Native.Algebra.native_exterior_comparisons` → 19598, 0 / 0.
- `Center.Native.Algebra.SquareZeroQuotient Center.Native.Algebra.native_squareZero_character_exact` → 15326, 0 / 0.
- `Center.Native.Algebra.MarkedExtension Center.Native.Algebra.native_normalized_view` → 9043, 0 / 0.

## For the owner

Nothing in the packet required a change of convention; the native values (`η(a₁) = (0,6,-6,-2)`,
`η(a₂) = (0,0,-6,3)`, `Q₀(γ,δ) = 1`, `Q_Λ = -6 Q₀⁻¹`, `B₀` as the cusp exchange) are proved as frozen.
