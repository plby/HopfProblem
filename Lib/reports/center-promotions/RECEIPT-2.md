# Receipt 2 — the torus exterior-power action promoted out of the frozen tree (2026-10-14)

Seat: Claude Fable 5.1 (model ID `claude-fable-5-1`), branch `center/native`, worktree
`/home/goblin/hopf-center`.  Owner's decision (coordinator, 2026-10-14): the exterior-power action
formula on the homology of the four-torus is textbook material (the homology of a torus as an exterior
algebra, functorial in the lattice map) and moves verbatim to `Lib/`, names unchanged, importers in
`Hopf/` rerouted — the same sanctioned reason to touch the frozen tree as ITEM-1 (material the native
theorem needs); where the old proof stated a fact through its period domain, the general statement is
proved in `Lib` and stated next to the specific one only if proved.

## New module `Lib/AlgebraicTopology/SingularHomology/TorusExterior.lean`

### Verbatim moves (text unchanged except the shim layer, see below)

From `Hopf/Proof/FiniteCore.lean`: `PeriodLattice`, `LatticeMatrix` (the two abbrevs `Fin 4 → ℤ`,
`Matrix (Fin 4) (Fin 4) ℤ`), `LocalSystemMatrices.pairIndices`, `LocalSystemMatrices.exteriorSquare`,
`LocalSystemMatrices.tripleIndices`, `LocalSystemMatrices.exteriorCube` (the `2 × 2` and `3 × 3` minor
matrices).

From `Hopf/Proof/LCP/Specialization.lean` (line numbers of `64da09a2`):
`torusMatrixMap_coordinateProjection` (2525–2538); `coordinateCircleMap_positiveLoop_apply` …
`coordinateTorusMap_eq_torusMatrixMap` (3168–3518: the period loops under `torusMatrixMap`, the
product/tail splittings, `productTorusTopClass_{succ_product,one,two,three}`, the Pontryagin maps
`latticeWedgeTwo`/`latticeWedgeThree` with `_apply_ιMulti`, `_natural`, `product11_mem_range_latticeWedgeTwo`,
`tripleProduct_mem_range_latticeWedgeThree`, `productTorusTopClass_two_is_product`,
`_three_is_tripleProduct`, `map_topClass_{two,three}_mem_range_…`, `torusMatrixMap_{omit,take}HeadMatrix`);
`coordinateTorusMap_add` … `cubeCoordinates_map` (3571–3812: `coordinateTorusMapAlong_add`, the exterior
lattice `latticeExterior`, `latticeBasis`, the pair/triple subset bookkeeping, `squareBasis`, `cubeBasis`,
`squareCoordinates`, `cubeCoordinates`, `latticeExterior_finrank`, `coordinateTorusClassAlong_mem_range_…`,
`latticeWedge{Two,Three}_surjective_of_torusHomeomorph`, `exteriorMap`, `{square,cube}Map_coefficient`,
`{square,cube}Map_toMatrix`, `{square,cube}Coordinates_map`); `coordinateTorusWedgeTwo`,
`coordinateTorusWedgeThree` with `_apply_ιMulti` (3848–3885); `coordinateTorusWedge{Two,Three}_surjective`,
`_bijective`, `coordinateTorusWedge{Two,Three}Equiv`, `coordinateTorusH{2,3}ExteriorEquiv`, `_wedge`
(3938–4001); `coordinateTorusH{2,3}Coordinates`, `coordinateTorusH{2,3}Coordinates_matrix` (4037–4071).

Shim layer: the old file reads `Lib` through `Shared/Proof/LibShims.lean` (`export`s of `Lib` constants
into the old namespaces), so `FirstHurewicz.loopHomologyClass`, `FirstHurewicz.inducedHomology`,
`PeriodTorusHigherHomology.CircleTopology.Circle`, `PeriodTorusHigherHomology.integerLinearMapModule`,
`PeriodTorusHigherHomology.integerTensorModule` in the moved text are spelled with their real names
`SingularChains.*`, `SingularHomology.*` — the same constants, so type hashes are unchanged.

### Generalised (new proofs in `Lib`, same names, the `PeriodDomain` argument gone)

The old proof identified `H₁((S¹)⁴) ≅ ℤ⁴` through its period domain (`PeriodDomain.singularH1Equiv`, a
covering-space argument on `ℂ²/lattice`) and derived from it `coordinateH1_four_apply (p)`,
`coordinateH1_four_bijective (p)`, `coordinateH1_matrix_natural (p)`, `coordinateTorusWedgeTwo_matrix (p)`,
`coordinateTorusWedgeThree_matrix (p)`, `coordinateTorusWedge{Two,Three}_apply_ιMulti_periodLoops (p)`,
`coordinateH1_four_surjective` (through `Elliptic.examplePeriod`), and the three `_matrix`/`_symm_ιMulti`
lemmas of the exterior equivalences.  `Lib` now proves, for every rank `n`:

* `pathClass_segment_map_add`, `pathClass_segment_map_translate`,
  `loopHomologyClass_coordinatePeriodLoop_add`: the period loop of `v + w` is, in `H₁`, the sum of the
  period loops — the projected segments `0 → v`, `v → v + w` concatenate to a path homotopic in the simply
  connected `ℝⁿ` to the segment `0 → v + w`, and the translate of a segment by an integer vector projects
  to the same path;
* `coordinatePeriodLoopLinear`, **`coordinateH1_apply`** (`coordinateH1 n v = [coordinatePeriodLoop n v]`
  for every `v`), **`coordinateH1_matrix_natural`** (`{m n}`, any `A : Matrix (Fin m) (Fin n) ℤ`),
  **`coordinateH1_surjective`** (the coordinate circle classes spanning `H₁` are period-loop classes),
  **`coordinateH1_bijective`** (rank count), `coordinateH1Equiv : ℤⁿ ≃ₗ H₁((S¹)ⁿ)`;
* `coordinateH1_four_surjective`, `coordinateTorusWedge{Two,Three}_apply_ιMulti_periodLoops`,
  `coordinateTorusWedge{Two,Three}_matrix`, `coordinateTorusH3ExteriorEquiv_symm_ιMulti`,
  **`coordinateTorusH2ExteriorEquiv_matrix`**, **`coordinateTorusH3ExteriorEquiv_matrix`**: the old
  statements with the `(p : PeriodDomain)` argument dropped, proofs through the generic lemmas.

Kept in `Hopf/Proof/LCP/Specialization.lean` (period-domain statements): `flatTorusCircleHomeomorph_add`,
`periodTorusCircle_inducedHomology_periodLoop`, the `RealTorus₄` homology block (3519–3570),
`coordinateH1_four_eq_periodMarking`, `coordinateH1_four_apply (p)`, `coordinateH1_four_bijective (p)`,
`coordinateH1FourEquiv (p)`, and everything after 4072.  Deleted there: the moved text and the seven
`(p)`-lemmas replaced under the same name.

### Importers rerouted

`Hopf/Proof/FiniteCore.lean` and `Hopf/Proof/LCP/Specialization.lean` import the new module; the three
call sites of the generalised lemmas drop the `(Elliptic.examplePeriod .four)` argument:
`Hopf/Proof/LCP/Specialization.lean` (`coordinateTorusH1Coordinates_matrix`),
`Hopf/Proof/LCP/IntegralHomology.lean` (one `rw` with `coordinateTorusWedgeTwo_apply_ιMulti_periodLoops`),
`W4W1/CenterFiniteH1ExtensionRange.lean` (one `rw` with `coordinateH1_matrix_natural`).  No other
consumer (grep over `Hopf`, `Shared`, `W4W1`, `Center`, `S6*`, root files).

## The `omit` of `basedProductHomotopyEquiv`: a no-op, not applied

The coordinator asked for an `omit` of the section's `[CompactSpace S] [T2Space S] [CompactSpace X]
[T2Space X]` on `basedProductHomotopyEquiv` (`Lib/Topology/Sheaves/ConstantProductH1.lean`).  ITEM-28's
claim that the definition "carries unused compactness hypotheses" was wrong: the dump shows the
signature never contained them (`typeHashPublic 692012891` before and after an `omit`, which Lean's
variable-inclusion rule had already applied), so the `omit` was reverted and `Lib` is unchanged there.
`Center/Native/RegularStalk.lean` now uses `TopCat.ConstantProductH1.basedProductHomotopyEquiv` directly
and its local restatement `productHomotopyEquiv`/`const_homotopic_id` is dropped.

## Checks

See the check lines in `Center/Native/PROGRESS.md` (round 11, promotion commit) and the envdiff section
below.

## envdiff (`~/lean-agent-ide/tools/envdiff.py`; base dump `promote/dump_after.jsonl` of `64da09a2`, after-dump of the head under the same rename map `rename_map.txt` of 140 names, roots `Solution Lib Shared Center W4W1 Unused S6 S6Shortcuts`, prefixes `Hopf,Lib,Shared,Center,Unused,S6,S6Shortcuts,Solution,W4W1`)

`envdiff.py dump_after.jsonl dump_after2.jsonl --accept <the five generalised names>` (`envdiff2.txt`,
`envdiff2.json` in the seat's scratch directory):

* `constants before 47651 after 47772`; **lost 0** source declarations; **changed type 5**, all ACCEPTED:
  `coordinateH1_matrix_natural`, `coordinateTorusWedgeTwo_matrix`, `coordinateTorusWedgeThree_matrix`,
  `coordinateTorusWedgeTwo_apply_ιMulti_periodLoops`, `coordinateTorusWedgeThree_apply_ιMulti_periodLoops`
  (the `(p : PeriodDomain)` argument dropped — the generalisation the owner asked for);
* **added 92** source declarations: 79 `Center.Native.*` (the round-11 modules `RegularLocus`,
  `RegularFibre`, `RegularStalk`, which the base dump predates) and 13 in `Lib`:
  `pathClass_segment_map_add`, `pathClass_segment_map_translate`, `loopHomologyClass_coordinatePeriodLoop_add`,
  `coordinatePeriodLoopLinear`, `coordinateH1_apply`, `coordinateH1_surjective`, `coordinateH1_bijective`,
  `coordinateH1Equiv` (the new generic proofs) and the five accepted names re-added with their new types;
* **module moves (source declarations, 1-to-1)**: `Hopf.Proof.FiniteCore → Lib.…TorusExterior` 6,
  `Hopf.Proof.LCP.Specialization → Lib.…TorusExterior` 92; `ambiguous module changes: 0`;
  auxiliary lost/added/changed 7/36/2 (`_proof_n`, `eq_n`), `auxiliary constants that changed module: 19`;
* the tool's verdict is `FAIL` for exactly the 92 additions (new material, not moves) — no source
  declaration was lost and nothing changed type except the five accepted generalisations.
