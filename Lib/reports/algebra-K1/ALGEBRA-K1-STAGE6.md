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

## Review fixes (2026-10-24)

Fix seat: Claude Opus 5.5 (effort high), worktree and branch as above, from head `26b3fa85`.
Task list: the zero-context review `/home/goblin/s6-notes/review/stage6-algebra-K1-FABLE-REVIEW.md`
(MERGEABLE WITH FIXES), findings H1–H4, M1–M9 as scoped by the coordinator brief
`/home/goblin/seats/briefs/fix-stage6-algebra-K1.md`. Ledger SHA-256 re-verified
(`ee2061ea…4365`). No recorded output changed name, statement, destination file or visibility:
after every commit an environment dump (`pp.all` types, module and privacy of every declaration of
the 14 packet modules) was diffed against the previous one, and the review's `conform.py` re-run
(0 missing / 0 continuing / 0 context / 0 import findings; only its 27 known `module`-first-line
false positives).

| item | commit | what |
|---|---|---|
| H1 | `bbc8b2b5` | nine trailing-whitespace lines stripped (`Quotients.lean`, `Classification.lean`) |
| H2 | `f13e01fb` | `open CategoryTheory Topology` → the recorded `open CategoryTheory` (×4); `Topology` scope was unused |
| H4 + M8 | `5afacc7e` | no-op `change` ×2 (Gauge), unreachable `<;> ring` and `simpa` (VolumeDuality), spurious binder `b` of the helper `topMul_ιMulti_two`, unused simp arguments (SquareZero/Quotient, MarkedExtension, ExteriorForm), `letI`→`let`, `haveI`→`have` ×2, `ext x`→`ext`; one namespace/universe/variable header per file instead of one per node group (the recorded header lines kept once) |
| M1 | `1c78b9be` | `extract_congr` moved verbatim from `Center/Native/Algebra/MarkedExtension.lean` to `Lib/Algebra/MarkedLatticeExtensions/Basic.lean` (now `MarkedLatticeExtension.extract_congr`) |
| M6 | `89f1a723`, `b935ca44`, `ea825df8`, `976aa60a`, `c918eaf4` | wrong-file helpers moved, see "Moves and deletions" |
| M7 | `8bf533f9` | 30 proof-only helpers of `Classification.lean` made `private`, see the helper table |
| H3 | `d741e21b` | the four dead `rfl` lemmas (none recorded) moved verbatim to `Unused/` |
| M4 (deletion) | `3da4655d` | `wedge_ιMulti_two` deleted, its use rewritten through `topMul_ιMulti_two` (`exteriorPower.wedge R 2 2 = topMul 2` by `rfl`) |
| M2 + M9 | `7123ca77` | docstring of `nativeKernelAction` relates it to `kernelAction`; the transport/pullback remark in `ExteriorForm.lean` (module docstring and `nativeCohomologyAction`) |

Warnings left in the 14 packet modules: only the unused-variable warnings of recorded hypotheses
(`reconstruct_lattice` `P`; `primitive_invariant_characters` and `characterKernelTranslations`
`hinv`; `exteriorForm`, `negVolume` `hM`; `scaledInverse_alternating` `hdiag`, `hdet`; the
square-zero quotient maps `hD`, `hD'`, `hexact`, `h`). They are part of the frozen statements and
stay (see the ledger-amendment candidates below).

### Moves and deletions

- `extract_congr`: `Center/Native/Algebra/MarkedExtension.lean` (`Center.Native.Algebra.`) →
  `Lib/Algebra/MarkedLatticeExtensions/Basic.lean` (`MarkedLatticeExtension.extract_congr`), M1.
- `of_eq_cyclicGenerator_pow`, `cyclicFreeProduct_induction`: `Lib/GroupTheory/AffineLatticeExtension/Basic.lean`
  → `Lib/RepresentationTheory/CyclicFreeProduct.lean`, M6.
- `affineCocycle_generator`: `Lib/GroupTheory/AffineLatticeExtension/Classification.lean` →
  `Lib/GroupTheory/AffineLatticeExtension/Basic.lean` (beside `affineCocycle_one`), M6.
- `realSpace_isTopologicalAddGroup`, `realSpace_connectedSpace`: `Lib/Algebra/MarkedLatticeExtensions/Quotients.lean`
  → `Lib/GroupTheory/AffineLatticeExtension/Classification.lean` (beside `realSpace_continuousAdd`), M6.
- `squareZero_apply_apply`: `Lib/LinearAlgebra/SquareZero/Quotient.lean` (`MarkedLatticeExtension.`) →
  the landed `Lib/LinearAlgebra/SquareZero.lean` as `Module.End.squareZero_apply_apply`; its four uses
  call the new name, M6.
- `gamma_induction`: `Center/Native/Algebra/ExteriorForm.lean` (`Center.Native.Algebra.`) → the landed
  `Center/Native/TriangleGroup.lean` beside `Γ.hom_ext` (`Center.Native.gamma_induction`), M6.
- `circleLift_mk`, `torusProductHomeomorph_symm_snd` → `Unused/Algebra/MarkedLatticeExtensions/Quotients.lean`;
  `nativeCFPEquiv_apply`, `nativeRealizeHomeo_apply` → `Unused/Center/Native/Algebra/AffineDeckComparison.lean`
  (both registered in `Unused.lean`, in-file `#print axioms` within the three), H3.
- Deleted (exists only on this branch, replaced by an identical sibling): `wedge_ιMulti_two`
  (`VolumeDuality.lean`), replaced by `topMul_ιMulti_two`, M4.
- Not moved (M6): `ofFn_hom_zpow`, `ofFn_zpow_add`, `ofFn_zpow_single` — generic list-product facts
  whose natural home (a big-operator file) is outside the import list of
  `AffineLatticeExtension/Basic.lean`, which is frozen; `homeomorphToPerm` — the review names no
  destination, and a generic `(X ≃ₜ X) →* Equiv.Perm X` in `Lib` would need a new import in the
  frozen import list of `AffineDeckComparison.lean`; `raw_mark_counterexample` — a recorded B03
  output, its destination is frozen.

### Helper table of `Classification.lean` (M7)

Made `private` (30): `AffineDataIso.affineCocycle_comm`, `.affineShift_comm`, `.latticeAction_comm`,
`.realAction_comm`, `.symm`, `chosenLift`, `chosenLift_spec`, `chosenVector`, `chosenVector_spec`,
`cyclicFreeProduct_closure`, `deckCharge_apply`, `deckMapFun`, `extensionClass`, `extensionClass_eq`,
`extensionData`, `extensionLift`, `extensionLift_bijective`, `extensionLift_inl`, `extensionLift_inr`,
`extension_equiv_of_vectors`, `fixedExtension_conj`, `fixedExtension_ker`, `fixedExtension_lift_change`,
`gamma_pow_invariant`, `norm_fixed`, `nsmul_eq_zero_of_free`, `realEquiv_refl_apply`,
`realEquiv_symm_apply_apply`, `torusEquivMap`, `torusEquivMap_mk`.

Public helpers that remain, with reasons:

| helper | reason |
|---|---|
| `realCharacter_realEquiv` | consumed by `Lib/Algebra/MarkedLatticeExtensions/Quotients.lean` |
| `gamma_latticeAction` | consumed by `Lib/Algebra/MarkedLatticeExtensions/Quotients.lean` (normality of the character-kernel translations) |
| `realEquiv_trans_apply` | consumed by `Center/Native/Algebra/AffineDeckComparison.lean` |
| `cyclicCongr`, `cyclicCongr_generator`, `cyclicCongr_heq`, `cyclicCongr_symm_apply`, `cyclicCongr_trans_apply` | consumer-facing: `(deckMap f x).base = cyclicCongr f.order_eq x.base` is the usable form of `deckMap_base` (consumer note C1); duplicate of `MulEquiv.cast` (M4, amendment candidate) |
| `deckFixedExtension` | consumer-facing: `(extensionClassEquiv …).symm c = ⟦deckFixedExtension …⟧` by `rfl` (consumer note C1) |
| `realSpace_isModuleTopology`, `realSpace_continuousAdd`, `realSpace_isTopologicalAddGroup`, `realSpace_connectedSpace` | instances, used by instance resolution in later files |

### M5 — suppliers of N46

`Center/Native/Algebra/ExteriorForm.lean` (N46, `native_exterior_comparisons`, invariance of the
volume) consumes the FREE helper `MarkedLatticeExtension.map_top_eq_det_smul`
(`Lib/LinearAlgebra/ExteriorPower/VolumeDuality.lean`), which is built on the helper
`MarkedLatticeExtension.volumeEquiv`. Neither is a recorded B09 output nor in N46's supplier list
(`exteriorForm`, `bivectorFour`, `complementaryMatrix`, `volumeBasisFour`). Both are landed at this
head with a consumer (ruling (f)); their verbatim types:

```lean
def volumeEquiv {d : ℕ} (b : Module.Basis (Fin d) R M) : ⋀[R]^d M ≃ₗ[R] R
theorem map_top_eq_det_smul {d : ℕ} (b : Module.Basis (Fin d) R M) (F : M →ₗ[R] M)
    (z : ⋀[R]^d M) : exteriorPower.map d F z = LinearMap.det F • z
```

For the ledger: record `map_top_eq_det_smul` and `volumeEquiv` as N46 dependencies (and, since a
general-rank consumer has no recorded volume constructor, as B09 outputs at the next amendment);
K4's ledger should not quote `map_top_eq_det_smul` before K1 records it.

### M3 — `norm` and the landed `powerNorm` (frozen row, owner/Stage-5 decision)

`MarkedLatticeExtension.norm` (`CyclicFreeProduct.lean`, `K →+ K`) is `∑_{j<m} C^j`, the same
operator as the landed `CyclicIntegralAlgebra.powerNorm` (`A →ₗ[ℤ] A`); `norm_gauge` is
`powerNorm_sub_eq_zero`. Under `open MarkedLatticeExtension` the name also shadows `Norm.norm`.
The body is a frozen row, so nothing changed here; the amendment is either a public bridge lemma
`norm_eq_powerNorm` (cheap, additive) or redefining `norm` through `powerNorm` (and a rename away
from `norm`), so that consumers quote one norm.

### M4 — remaining duplicates (frozen rows; amendment candidates)

`cyclicCongr` with its four lemmas (`Classification.lean`) is `MulEquiv.cast` along `order_eq`;
`nsmul_eq_zero_of_free` (now private) is `smul_eq_zero` with `natCast_zsmul`; `Saturated`
(`SquareZero/Quotient.lean`) is `AddSubgroup.NSMulSaturated` via `saturated_iff_zsmul` (an import
outside the frozen list); conjuncts 1–2 of `squareZero_factorization` are the landed
`Module.End.oneAddSMul_mul_oneAddSMul`; the recorded N16 outputs `realMap_tmul`/`realEquiv_tmul`
are Mathlib's `TensorProduct.AlgebraTensorModule.map_tmul`/`congr_tmul`. Each is a recorded output
or consumed by one, so each waits for a ledger amendment; only the branch-only
`wedge_ιMulti_two` was deleted (above).

### Unused hypotheses (ledger-amendment candidates, lowest priority)

All are textbook standing assumptions that the particular declaration does not consume; none hides
a weaker statement, and all stay in the recorded statements: `characterKernelTranslations` and
`_mem` `hinv` (needed by `_normal`); `exteriorForm`, `negVolume` `hM` (and its pass-through
elsewhere); `scaledInverse_alternating` `hdiag`, `hdet` (so `scaledInverseDualForm`'s `hdet` is
mathematically unused); `squareZeroKernelInclusion`, `squareZero{Image,Quotient,Kernel,KernelQuotient}Equiv`/`Map`,
`squareZeroCharacterInclusion` `hD`, `hD'`, `h`; `squareZeroBlockEquiv` `hD`, `hexact`;
`squareZero_character_exact` `hD`; `primitive_invariant_characters` `hinv`; `reconstruct_lattice`
`P`; `fixed_ends_iso_iff` `hR`; `finite_presentation_criterion` `hm` (only `NeZero` is used);
`cyclic_hom_ext` `[NeZero n]`; `signed_character_unique` `hchi`; `extensionClassEquiv(_power)`
`hpow`; the lattice instances on pure group-theoretic statements (deliberate, ledger review item
6); the instances of `norm_change`, `realMap_tmul`, `realEquiv_tmul`, `latticeInclusion_injective`.

### For K3/K4/K5/K8 ledgers

Consumer notes of the review, verbatim:

C1 `comparison_coherence.2.2` for `C_0 = 1`; `deckMap_coordinates` rather than the `HEq` `deckMap_base`;
   the `rfl` facts `(deckMap f x).base = cyclicCongr f.order_eq x.base` and
   `(extensionClassEquiv …).symm c = ⟦deckFixedExtension …⟧` are unrecorded (K4 N03).
C2 `torus_topology` is `CompactSpace ∧ T2Space`, not instances — consumers write `haveI :=
   (torus_topology (K := _)).1`; amendment candidate: Prop instances. No `T2Space (RealSpace K)` exists.
C3 `squareZero_character_exact` conjuncts 4–5 plus a FREE `range (squareZeroCharacterInclusion …) =
   (ker γ).map mkQ` (8 lines) would make N47's hand proof (`SquareZeroQuotient.lean:157–168`) one line.
C4 K3/K4/K5: quote `torusProductHomeomorph_mk`, `torusCharacter_torusProductHomeomorph`,
   `torusProductHomeomorph_zero`, `torus_splitting_shear`, `(torusCharacter_continuous γ).1/.2`,
   `centralPresentation_generators` with their own charge-one `s` (never `characterOne`).
C5 K8: `scaledInverseDualForm b Q 6 hdet hint`, `_apply`, `_contragredient`, `scaledInverse_spec`; consumers
   reason only through `_spec` (the value is a choice). Every `Nonempty (Basis …)` argument is a Prop that
   `exteriorForm` ignores definitionally; pass `⟨b⟩`.

(After the fixes `extract_congr` is `MarkedLatticeExtension.extract_congr`, `gamma_induction` is
`Center.Native.gamma_induction`; neither is quoted by a downstream ledger.)

### Final checks after the fixes (head `3ab73c46`)

- focused: `lake.sh build` of the 14 packet modules, `Lib.LinearAlgebra.SquareZero`,
  `Center.Native.TriangleGroup` and the two new `Unused` modules → `Build completed successfully (8751 jobs).`
- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1` →
  `Build completed successfully (9960 jobs).`; 6485 axiom lists + 24 axiom-free, none outside
  `[propext, Classical.choice, Quot.sound]`.
- chain `lake.sh build Solution S6Shortcuts S6 Challenge` → `Build completed successfully (9644 jobs).`
  (only the sanctioned `sorry` of `Challenge.lean:42`).
- `lake.sh env lean Lib/AxiomAudit.lean` → exit 0; 5525 lists + 23 axiom-free, none outside the three; 0 errors.
- `#print axioms` of the 329 recorded outputs (names equal to the §3 list) → 326 within the three, 3 axiom-free.
- signature check: `conform.py` → 329/329 outputs in their recorded files, 0 mismatches (only the 27
  known `module`-first-line false positives); environment dump: no recorded output changed type,
  module or visibility.
- isolation: `Lib` imports of `Shared|Hopf|Center|W4W1` 0; `Shared` of `Hopf|Center` 0; `Center` of
  `Hopf` 0; nothing imports `Unused`; no `sorry`/`axiom`/`opaque`/`native_decide` in touched files;
  no edit under `Shared/Proof` or `Hopf/Proof`.
- `git diff --check 304a1391 HEAD` clean; ledger SHA-256 `ee2061ea…4365` re-verified.
- closures: `W4W1.NativeCircuit Center.Native.mathoverflow_1973_of_native` → 103200 constants, 0 from
  `Shared.Proof.LCP`, 0 from `Hopf`; `nativeSplitOrbitHomeomorph` 41307 (0/0);
  `native_exterior_comparisons` 19307 (0/0, was 19598: `gamma_induction` now lives in `TriangleGroup`);
  `native_squareZero_character_exact` 15326 (0/0); `native_normalized_view` 9043 (0/0).

## Amendment packet 2026-10-26 (ledger 8239aa08…)

Seat: Claude Opus 5.5 (high), branch `seat/stage6-algebra-K1-amend` from `center/native` @
`dda1dd64`. Ledger `LIB_MARKED_LATTICE_EXTENSIONS_LEDGER.md` SHA-256
`8239aa08e4eeacd0bc3cd773e645d124c86b4f16c7503ae328f24c9417f541e4`, textbook `bea125f8…`,
decomposition `6e7c65de…`, all verified before the first edit. Packet: the amendment receipt's
"Stage-6 re-implementation list" (N04, N08, N12–N14, N16, N20–N22, N24, N29–N40, N46–N47). One
commit per affected boundary, in ledger §3 order; the N47 consumer edit lands with B08 because the
B08 signature change breaks it, so B14 has no commit of its own.

Per boundary: focused check = `lake.sh build` of the boundary module and every K1 module
downstream of it (all `Build completed successfully`); signatures = whitespace-normalized
containment of every amended §2 record in the source (`check_sig`); axioms = `#print axioms` of
the boundary's §3 output list (wrapped lines joined), all within
`[propext, Classical.choice, Quot.sound]`.

### B01 — N04 — `ea288121`
- `reconstruct_lattice` without the presentation argument.
- signatures 22/22, axioms 22/22 within the three.

### B02 — N08 — `09528674`
- `fixed_ends_iso_iff` without `hR`: the equality of actions follows from `action_comm` of the
  presentation isomorphism with identity kernel map. Consumer `undecorated_classification`
  (Normalization) drops the `rfl` argument.
- signatures 30/30, axioms 30/30.

### B03 — N12 — `ea8ee69a`
- `signed_character_unique` without `hchi` (the signed generator takes the value `y` at `y • v`);
  `primitive_invariant_characters` without `hinv`.
- signatures 27/27, axioms 27/27.

### B04 — N13–N14 — `510b6d8a`
- `norm R m := (CyclicIntegralAlgebra.powerNorm R.toLinearMap m).toAddMonoidHom` (recorded body);
  `norm_apply` re-proved from it. `cyclic_hom_ext` without `[NeZero n]` (every residue is an
  integer power of the generator: `ZMod.intCast_surjective`, `map_zpow`);
  `finite_presentation_criterion` without `hm`. Consumer: `norm_change` (`simp [norm]` →
  `simp [norm_apply]`). The `NeZero` local instances before `cyclic_hom_ext` in
  `Center/Native/Algebra/MarkedExtension.lean` (unaffected N43) are left untouched; they are now
  merely unnecessary.
- signatures 17/17, axioms 17/17.

### B05 — N16, N20 — `9b0c806a`
- `latticeInclusion_injective` without `[Module.Finite ℤ K]`; `norm_change` without lattice
  instances.
- Retired: `realMap_tmul`, `realEquiv_tmul` (no consumers) → `Unused/GroupTheory/AffineLatticeExtension/Basic.lean`
  verbatim; their `Lib/AxiomAudit.lean` probes are dropped (the Unused module prints their axioms).
- signatures 47/47, axioms 47/47.

### B06 — N21, N22, N24 (+ N25 consumer) — `9fc2002f`
- N21: `fixedSubgroup`, `normToFixed`, `normToFixed_value`, `fixedSubgroup_mem` without lattice
  instances; `extensionClassEquiv`, `extensionClassEquiv_power` without `hpow` (the recorded
  `by rw [← map_pow, cyclicGenerator_pow, map_one]`); the private `extensionClass(_eq)` lose `hpow`.
- N22: `MulEquiv.cast (M := CyclicFreeProduct) f.order_eq` in `latticeAction_comm`,
  `realAction_comm`, `affineCocycle_comm`, `deckMapFun`, `deckMap`, `deckMap_coordinates`,
  `deckMap_coherence`, `deckMap_product_equivariant`, `deckMap_base`; inverse/composition
  coherence by `MulEquiv.cast_apply`, `cast_cast`, `cast_eq`; generator transport by one private
  helper `AffineDataIso.cast_generator` (`cast_heq` and `congr_arg_heq`, used three times).
- N25 (consumer edit; the retired helper is listed under N24 by the ledger): `deck_torsion_free`, an
  N25 output, cancels `n • k = 0` by `natCast_zsmul` and `smul_eq_zero`; its type is unchanged, only
  its proof (it was the sole user of `nsmul_eq_zero_of_free`).
- Retired: `cyclicCongr` and its four lemmas, the private `nsmul_eq_zero_of_free` →
  `Unused/GroupTheory/AffineLatticeExtension/Classification.lean` verbatim (no audit probes existed).
- signatures 35/35, axioms 35/35.

### B07 — N29 — `e87b6d9f`
- `characterKernelTranslations`, `_mem` without `hinv`; `characterKernelTranslations_normal` is a
  theorem (not an instance) and is installed by `letI` in the recorded statements of
  `centralDeckExtension`, `centralPresentation`, `centralDeck_central`,
  `centralPresentation_generators` and of the helpers `centralCharge_mk`,
  `centralGenerators_relators` (by `have` inside proofs). Helpers `mk_translation_eq`,
  `centralGenerators` lose their now unused `hinv`.
- signatures 31/31, axioms 31/31.

### B08 — N30–N34 (+ N47 consumer) — `558cba1c`
- N30/N31: `squareZeroKernelInclusion(_mk)`, the kernel-quotient map with `_mk`, `_id`, `_comp`,
  inclusion naturality, `squareZero_maps_id`, the four induced equivalences and
  `squareZero_equivs_toLinearMap` without `hD`/`hD'`/`hD''`; `squareZero_factorization` keeps its
  last four conjuncts (the inverse `1 - D` is `Module.End.oneAddSMul_mul_oneAddSMul`).
- N32/N33: `AddSubmonoid.NSMulSaturated (…).toAddSubgroup.toAddSubmonoid` in
  `squareZero_integral_criterion` and `doubledSquareZero_counterexample` (via
  `AddSubgroup.saturated_iff_zsmul`; import `Mathlib.GroupTheory.Subgroup.Saturated` added as in
  the record); `squareZeroBlockEquiv(_apply)` without `hD`/`hexact`.
- N34: `squareZeroCharacterInclusion(_mk)` without `h`; `squareZero_character_exact` without `hD`.
- N47: `native_squareZero_character_exact` calls `squareZero_character_exact nativeNLambda
  Center.Native.γ …` (implementation-only; public N47 contracts unchanged, 8/8 signatures,
  8/8 axioms).
- Retired: `Saturated` → `Unused/LinearAlgebra/SquareZero/Quotient.lean` verbatim; its
  `Lib/AxiomAudit.lean` probe is dropped.
- signatures 36/36, axioms 36/36.

### B09 — N35–N40 — `097289f5` (+ `e385be99`)
- N35–N39: `exteriorForm`, `exteriorForm_spec/_unique/_alternating`, `negVolume(_value)`,
  `exteriorForm_signs` without `hM`; naturality without `hM`, `hM'`; determinant, invariance,
  `exteriorFormEquiv_toLinearMap`, `exteriorForm_coordinates_four` without the `⟨b⟩` witness;
  `exterior_generator_sign` without `hK`. `volumeEquiv` and `map_top_eq_det_smul` were already
  landed with the recorded signatures (newly recorded, not re-proved).
- N40, rank-four route: `bivectorMatrix` (= S(q)), `bivectorMatrix_alternating`,
  `complementaryMatrix_mul_bivectorMatrix`, `bivectorMatrix_mul_complementaryMatrix` (entrywise
  polynomial identities, `fin_cases`/`ring`), `bivectorMatrix_invariant` (from
  `C (T⁻¹ S T⁻ᵀ) = Tᵀ C (T T⁻¹) S T⁻ᵀ = -Pf · (T⁻¹T)ᵀ = C S`, multiply by `S` and cancel the nonzero
  integer `-Pf` with `smul_right_injective`; no inverse over ℤ), `bivectorMatrix_scaled_inverse`
  (`Matrix.inv_eq_right_inv` over ℚ). General rank: `scaledInverse_alternating` without
  `hdiag`/`hdet`; `scaledInverseDualForm`, `_apply`, `_contragredient` without `hdet`.
- Newly dead after the trim: `alternatingMatrix_diag` → `Unused/LinearAlgebra/ExteriorPower/VolumeDuality.lean`
  verbatim (`e385be99`).
- N46 consumer: `exteriorForm 2 nativeVolume …`.
- audit: probes appended to `Lib/AxiomAudit.lean` for the nine newly recorded Lib outputs
  (`cyclic_hom_ext`, `volumeEquiv`, `map_top_eq_det_smul`, the six N40 additions).
- signatures 36/36, axioms 36/36.

### B13 — N46 — `f830e721`
- `native_pfaffian : pfaffianFour Center.Native.q = 6` and `nativeQLambda_eq_bivectorMatrix` by
  `decide`. In `native_exterior_comparisons` (statement as amended) the rational conjunct is
  `bivectorMatrix_scaled_inverse` at `c = 6` (`6/6 = 1`); the homology invariance of `Q_Λ` is
  `bivectorMatrix_invariant` for `T = cohomologyRep g`, with `homologyRep g = (T⁻¹)ᵀ` from
  `homologyRep_transpose_mul_cohomologyRep`. Cohomology invariance of `Q₀` unchanged (now a `have`).
- audit: probes for the two new outputs appended to `Center/Proof/AxiomAudit.lean`.
- signatures 12/12, axioms 12/12.

### B14 — N47
- no commit of its own: the only change (dropping `hD`) is in `558cba1c`.

### Unaffected nodes and the environment
`pp.all` dump of all K1 modules and K1 names in `Unused` at `dda1dd64` against HEAD: every `TYPE`
change is a declaration of an affected node or an unrecorded helper in an affected file
(`centralCharge_mk`, `centralGenerators(_relators)`, `mk_translation_eq`, `exteriorForm_apply`,
`exteriorForm_eq_pairing`, generated `eq_1`/`congr_simp`); no declaration of the 24 unaffected
nodes changed type, module or visibility. `MOVED` lines are exactly the nine retirements plus
`alternatingMatrix_diag`; `ADDED` lines are the eight new outputs (+ generated `eq_1`,
`MulEquiv.cast.congr_simp`); the generated equation lemma `nativeQLambda.eq_1` is no longer
generated (the definition is unchanged). All 337 recorded outputs present.
Full signature check: 337/337 recorded declarations contained, 0 missing.

### Consumer edits and audit files
- in-tree consumers of changed or retired names (grep of `Lib/`, `Center/`, `Unused/`, `W4W1/`):
  `undecorated_classification` (B02), `norm_change` (B04), `deckFixedExtension` (B06, unused `NeZero`
  instance removed), the N29 helpers (B07), `native_squareZero_character_exact` (B08),
  `native_exterior_comparisons` (B09, B13). K2 and the C-lanes do not consume K1; no other file
  mentions a changed name. The unrelated `cyclic_hom_ext` of `Lib.Algebra.ProjectorExchange.GroupImage`
  (root namespace, `[NeZero n]`) is untouched.
- `Lib/AxiomAudit.lean`: probes of `realMap_tmul`, `realEquiv_tmul`, `Saturated` dropped (retired;
  the Unused modules print their axioms, `lake build Unused`); probes for `cyclic_hom_ext`,
  `volumeEquiv`, `map_top_eq_det_smul` and the six N40 additions appended.
  `Center/Proof/AxiomAudit.lean`: probes for `native_pfaffian`, `nativeQLambda_eq_bivectorMatrix`
  appended. Every one of the 337 recorded outputs now has a probe.
- Unused modules (registered in `Unused.lean` with a README line each):
  `Unused.GroupTheory.AffineLatticeExtension.Basic`, `….Classification`,
  `Unused.LinearAlgebra.SquareZero.Quotient`, `Unused.LinearAlgebra.ExteriorPower.VolumeDuality`.
- size: `git diff --stat dda1dd64 HEAD` over `Lib`/`Center` without reports and audits:
  11 files, +396 −320 (the N40 rank-four block adds about 90 lines; the native rational and homology
  conjuncts shrink); `Unused`: +201.

### Returns
None. Every amended record elaborated and was proved as stated.

### For the ledger
- N24/N25 (owner correction pending): the ledger's N24 "Amendment dependencies" (line 3830) places
  the integer cancellation "in affine_coprime_free" and names `Nat.cast_ne_zero`, and §6 (line 7901)
  lists the retirement of `nsmul_eq_zero_of_free` under N24. The cancellation is in
  `deck_torsion_free`, an N25 output (its only user; proof changed, type unchanged), and
  `Nat.cast_ne_zero` is not used (the positivity step is `exact_mod_cast hn.ne'`).

### Final checks (head `e385be99`)
- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1` → exit 0,
  `Build completed successfully (9999 jobs).`; 7366 axiom lists, none outside
  `[propext, Classical.choice, Quot.sound]`; 0 errors.
- chain `lake.sh build Solution S6Shortcuts S6 Challenge` → exit 0, `Build completed successfully (9672 jobs).`
  (only the sanctioned `sorry` of `Challenge.lean:42`).
- `#print axioms` of the 337 recorded outputs (§3 names, `import Lib`, `import Center`) → 337 printed,
  332 within the three, 5 axiom-free, 0 outside.
- `python3 scripts/lib_stock_census.py --check` → `ratchet PASS: 38 <= baseline 1648`.
- isolation: `Lib` imports of `Shared|Hopf|Center|W4W1` 0; `Shared` of `Hopf|Center` 0; `Center` of
  `Hopf` 0; nothing imports `Unused`; no `sorry`/`axiom`/`opaque`/`native_decide` added; no edit under
  `Shared/Proof` or `Hopf/Proof`.
- `git diff --check dda1dd64 HEAD` → clean; ledger SHA-256 `8239aa08…41e4` re-verified at the end.

### Closure lines (head `e385be99`)
- `W4W1.NativeCircuit Center.Native.mathoverflow_1973_of_native` → 103200 constants, 0 from
  `Shared.Proof.LCP`, 0 from `Hopf` (unchanged: K1 is not in this closure).
- `Center.Native.Algebra.nativeSplitOrbitHomeomorph` → 41315 (0/0; was 41307: `deckMap` now
  transports along `MulEquiv.cast` and the `cast` lemmas instead of `cyclicCongr`).
- `Center.Native.Algebra.native_exterior_comparisons` → 19373 (0/0; was 19307: the rank-four
  identities, `bivectorMatrix_invariant` with `smul_right_injective`, `bivectorMatrix_scaled_inverse`).
- `Center.Native.Algebra.native_squareZero_character_exact` → 15334 (0/0; was 15326: the
  re-elaborated `squareZeroCharacterInclusion` with a new auxiliary `_proof_1` and the re-proved
  `squareZero_character_exact` pull in a few more Mathlib constants; no `Saturated`,
  `NSMulSaturated` or `squareZero_integral_criterion` constant is in the closure).

## Review fixes 2026-10-26 (amendment packet)

Fix seat: Claude Opus 5.5 (high), from `0762cabc`, after the zero-context review
`s6-notes/review/stage6-algebra-K1-amend-FABLE-REVIEW.md` (MERGEABLE WITH FIXES). One commit per item;
no recorded statement changed (statements of the 337 outputs identical modulo whitespace).

- L1 — done, `60c7d506`: `extensionClassEquiv` result colon joined onto the `(R : …)` line, blank line
  inside the binders of `extensionClassEquiv_power` removed.
- L2 — done, `aa630aea`: `#print axioms MarkedLatticeExtension.nsmul_eq_zero_of_free` in
  `Unused/GroupTheory/AffineLatticeExtension/Classification.lean` (within the three).
- M1 (receipt half) — done, `f2a51b64`: B06 attributes `deck_torsion_free` to N25; the +8 of the
  `native_squareZero_character_exact` closure is explained under "Closure lines"; ledger note under
  "For the ledger" of the amendment packet.
- L3 — done, `31de7ad7`: `mk_translation_eq`, `characterOne`, `characterOne_spec`, `centralCharge_mk`,
  `centralGenerators`, `centralGenerators_relators` are `private` (grep: no use outside
  `Quotients.lean`, no audit probe, not named in the ledger).
- L4 — done, `6d903312` (all three green on the first try): `norm_apply` by `simp` with
  `CyclicIntegralAlgebra.pow_toLinearMap`; `norm_gauge` by `CyclicIntegralAlgebra.powerNorm_sub_eq_zero`;
  kernel saturation in `squareZero_integral_criterion` from `AddSubmonoid.ker_saturated` after
  `Module.isTorsionFree_int_iff_isAddTorsionFree`.
- L5 — done, `9997f2c0` (green on the first try): private `cast_cyclicGenerator` (`subst h; rfl`)
  applied at `f.order_eq` replaces `AffineDataIso.cast_generator` and its `cast_heq`/`congr_arg_heq`
  detour.

### For the ledger
- M1 (ledger half): N24 "Amendment dependencies" (line 3830) and §6 (line 7901) should name N25 /
  `deck_torsion_free` and drop `Nat.cast_ne_zero`; add the proof-change note to N25.
- L6: `squareZeroBlockEquiv`, `squareZeroBlockEquiv_apply`, `squareZero_block` carry vacuous
  `[Module.Free ℤ K] [Module.Finite ℤ K]`; strike in an amendment.
- L7: `reconstruct_lattice` has no consumer but its audit probe; retirement candidate.
- Review §6 (3): the general-rank scaled-inverse API (8 counted outputs) is outside the native
  closure; retirement candidate to `Unused/`.

### For the owner
- M2: whether N29 keeps the `letI`-in-type form (every consumer re-installs normality) or adopts
  review §6 (1) (central quotient as the deck group of the pushed-forward data) or §6 (2)
  (restore `hinv` / an `abbrev` quotient with its instance).
- Review §6 ranks (1)–(7) are proposals of the reviewer; none is implemented here.

### Final checks (head after `9997f2c0`)
- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1` → exit 0,
  `Build completed successfully (9999 jobs).`; 0 errors, 0 `sorry`; 7327 axiom lists, none outside
  `[propext, Classical.choice, Quot.sound]`.
- `#print axioms` of the 337 recorded outputs → 332 within the three, 5 axiom-free, 0 outside.
- textual signature check (the review's `conform_amend.py`): 337/337 outputs present in their
  recorded files, 0 missing statements, 0 representation or context mismatches; the remaining
  findings are the 27 known header false positives and one `DECL CONTINUES` for
  `extensionClassEquiv_power`, caused by the blank line inside the ledger's own record (the full
  whitespace-normalised record is contained in the source; checked separately).
- closure lines: `Center.Native.mathoverflow_1973_of_native` 103200, `nativeSplitOrbitHomeomorph`
  41315, `native_exterior_comparisons` 19373, `native_squareZero_character_exact` 15334 — all
  unchanged, all 0 `Shared.Proof.LCP` / 0 `Hopf`.
- isolation greps empty; no `sorry`/`axiom`/`opaque`/`native_decide` added; `git diff --check
  dda1dd64 HEAD` clean; ledger SHA-256 `8239aa08…41e4` re-verified.

## Amendment packet 2 2026-10-27 (ledger f45b007b…)

Seat: Claude Opus 5.5 (effort high), worktree `/home/goblin/hopf-stage6-algebra-K1-amend-2`, branch
`seat/stage6-algebra-K1-amend-2`, base `center/native` @ `736d89df`. Ledger SHA-256
`f45b007b7035f171dfe502d9390e8bc728c7889b690f9ac56e40dce5ba646e8e`, textbook `6394eb56…13c5`,
decomposition `076fe83b…9f23` verified before editing (GO: ledger review §"Final GO 2026-10-27");
ledger hash re-verified at the end. Packet: amendment receipt
`ALGEBRA_K1_SIMPLIFY_2_AMENDMENT_RECEIPT.md` §"Stage-6 re-implementation / revalidation list".
Signatures: every record block of ledger §2 re-extracted and checked textually (whitespace-normalised,
docstrings ignored) against the 14 packet files: 338/338 contained, 0 missing. Environment: `pp.all`
dump (type, module, privacy) of all K1 modules and K1 Unused modules at `736d89df` and after every
commit.

### B01 — N04 — `2df74a38`
- `reconstruct_lattice` moved verbatim (statement, proof, namespace, name) to
  `Unused/Algebra/MarkedLatticeExtensions/Basic.lean` (`module`, `public import` of its source module,
  `@[expose] public noncomputable section`, in-file `#print axioms`), registered in `Unused.lean` with a
  docstring line; its two probe lines removed from `Lib/AxiomAudit.lean`.
- dump: the only change is the module of `reconstruct_lattice` (type and visibility identical).
- signatures 6/6 (N04), B01 outputs 21; `#print axioms` 21 printed, 20 within the three, 1 axiom-free
  (`Presentation`); `reconstruct_lattice` in Unused: `[propext, Classical.choice, Quot.sound]`.

### B07 — N29 — `f63f313a`
- `CentralQuotient` (abbrev, carrier-unused index `_hinv`) and `instGroupCentralQuotient` with the
  recorded bodies; `centralDeckExtension`, `centralPresentation`, `centralDeck_central`,
  `centralPresentation_generators` stated over `CentralQuotient D gamma hinv` without `letI`.
- the six normality installations (two `letI` in definition bodies, four `have :=` in proofs) are gone.
  In their place: private `centralMk : Deck D →* CentralQuotient D gamma hinv` (`QuotientGroup.mk`,
  `map_one'`/`map_mul'` by `rfl` through the instance), `centralMk_apply` (`rfl`),
  `centralMk_eq_one_iff` (from `QuotientGroup.eq`, no normality); `inl` is `centralMk` composed with
  the charge-one translations; `rightHom` is `QuotientGroup.lift` with the normality proof passed
  explicitly as its `nN` argument. Rewrites `QuotientGroup.mk_mul`/`mk_pow`/`mk'_apply` became
  `map_mul`/`map_pow`/`centralMk_apply`; `QuotientGroup.eq_one_iff` became `centralMk_eq_one_iff`.
  The private `centralGenerators` takes `hinv` and lands in `CentralQuotient`. No other proof step
  changed.
- dump: type changes only in N29 declarations and their private helpers / generated auxiliaries
  (`centralDeckExtension(._proof_2..4)`, `centralPresentation(._proof_1,2, .eq_1)`,
  `centralDeck_central`, `centralPresentation_generators`, `centralCharge_mk`, `centralGenerators(.congr_simp)`,
  `centralGenerators_relators`); added `CentralQuotient`, `instGroupCentralQuotient` (+ its 14 generated
  `_proof_i`), private `centralMk(._proof_1,2)`, `centralMk_apply`, `centralMk_eq_one_iff`.
- audit: probes for `CentralQuotient`, `instGroupCentralQuotient` appended to `Lib/AxiomAudit.lean`.
- signatures 10/10 (N29); B07 33 outputs, 33 axiom lists within the three.

### B08 — N33 — `e1cd88cc`
- `squareZeroBlockEquiv`, `squareZeroBlockEquiv_apply`, `squareZero_block` without
  `[Module.Free ℤ K] [Module.Finite ℤ K]`; proofs unchanged (green first try). N30–N32, N34 unchanged.
- dump: type changes only in the three and the generated `squareZeroBlockEquiv.congr_simp`.
- signatures 36/36 (N30–N34); B08 36 outputs, 36 axiom lists within the three.

### B14 — N47 — `465bbdc2`
- no contract change; green against B08 without edits (8/8 signatures, 8/8 axiom lists within the three).
- optional polish (review suggestion, green first try): the kernel conjunct of
  `native_squareZero_character_exact` is `Submodule.ker_liftQ _ _ _` (`nativeSquareZeroCharacter` is
  `squareZeroCharacter`, a `liftQ` of `γ`), replacing a 12-line `ext`/`mem_map` proof. Statement
  unchanged; dump: no type change.

### Unaffected nodes and the environment
Dump at `736d89df` against HEAD: every changed row is a declaration named above (N04 module move, N29,
N33 and their helpers/auxiliaries); no declaration of an unaffected node changed type, module or
visibility. The N40 general-rank API stays (quotation exception). N24/N25 and the textbook cleanup
need no Lean.

### Consumer edits and audit files
- grep of `Lib/`, `Center/`, `Shared/`, `W4W1/`, `Unused/` for `reconstruct_lattice`,
  `characterKernelTranslations_normal`, `centralDeckExtension`, `centralPresentation`,
  `centralDeck_central`, `centralPresentation_generators`, `squareZeroBlockEquiv`, `squareZero_block`:
  no consumer outside their defining modules and the audit (Quotients.lean's own uses are the
  rewritten proofs). K4 is not touched.
- `Lib/AxiomAudit.lean`: two `reconstruct_lattice` lines removed (retirement), two N29 probes
  appended. `Center/Proof/AxiomAudit.lean` unchanged.

### Returns
None. Every amended record elaborated and was proved as stated.

### Final checks (head `465bbdc2`)
- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1` → exit 0,
  `Build completed successfully (10016 jobs).`; 7598 axiom lists, none outside
  `[propext, Classical.choice, Quot.sound]`; 0 errors, 0 `sorry`.
- chain `lake.sh build Solution S6Shortcuts S6 Challenge` → exit 0,
  `Build completed successfully (9683 jobs).` (only the sanctioned `sorry` of `Challenge.lean:42`;
  its axiom list within the three).
- `#print axioms` of the 338 recorded outputs (§3 names, `import Lib`, `import Center`) → 338 printed,
  333 within the three, 5 axiom-free, 0 outside.
- `python3 scripts/lib_stock_census.py --check` → `ratchet PASS: 38 <= baseline 1648`.
- isolation: `Lib` imports of `Shared|Hopf|Center|W4W1` 0; `Shared` of `Hopf|Center` 0; `Center` of
  `Hopf` 0; nothing outside `Unused.lean`/`Unused/` imports `Unused`; no
  `sorry`/`axiom`/`opaque`/`native_decide` added; no edit under `Shared/Proof` or `Hopf/Proof`.
- `git diff --check 736d89df HEAD` → clean.

### Closure lines (head `465bbdc2`)
- `W4W1.NativeCircuit Center.Native.mathoverflow_1973_of_native` → 103200 constants, 0 from
  `Shared.Proof.LCP`, 0 from `Hopf` (unchanged).
- `Center.Native.Algebra.nativeSplitOrbitHomeomorph` → 41315 (0/0; unchanged).
- `Center.Native.Algebra.native_exterior_comparisons` → 19373 (0 `Hopf`; unchanged).
- `Center.Native.Algebra.native_squareZero_character_exact` → 15332 (0/0; was 15334: the kernel
  conjunct by `Submodule.ker_liftQ` no longer uses the constants of the elementwise proof).
