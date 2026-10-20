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
- N37 `Lib/LinearAlgebra/ExteriorPower/RankFourShear.lean` — (commit titled 'fixed lattices of the rank-four shear')

## In progress
- B32 (N32): `Lib/Geometry/Toric/A2/LocalSystem.lean` exists, green, with 10 of the 16 outputs
  (`resolutionHomologyExtIsoAll`, `allDegreeNormalization`, `zeroCohomologyValue`,
  `modelDirectImage`, `sectorFibreHomeo`, `sectorFibreHomeo_val`, `sectorFibre_metric`,
  `sectorFibre_lc`, `circuitMatrix`, plus the helper `torus_locallyContractible`). Missing, in
  the order to do them: `allDegreeComparison` (needs a degree-zero comparison
  `H⁰(X; ℤ_X) ≅ H⁰_sing(X; ℤ)` for locally contractible metrizable `X`, to be built from
  `extFunctorObjIsoDerivedGlobalSections_zero`, the global sections of the constant sheaf and
  `zeroCochainEvaluate`; degrees `n+1` are `constantSheafCohomologyIsoSingular`),
  `allDegreeComparison_succ` (rfl once `allDegreeComparison` is defined by cases),
  `allDegreeNormalization_succ` (needs `(I.extHomologyIso P (n+1)).symm = positiveHomologyExtIso I P n`,
  provable on cycle classes: `extHomologyIso_hom_extMk`, `positiveHomologyExtIso_hom_cycleClass`,
  `positiveCycleClass_surjective`; relate `K.homologyπ`/`abCyclesIso` with
  `homologyIsoSc'`/`shortCycleClass`), then `sectorStalkEvaluation` (a definition, once the
  previous exist), `sectorLocalSystemIso` (the hard one: `Rⁿq_*ℤ|_O ≅ ℤ_O ⊗ Hⁿ(F)` on a
  contractible sector through `sectorTrivialization` and the product/fibre-independence
  modules `Lib/Topology/Sheaves/ConstantProduct*`), `sectorLocalSystemIso_stalk`,
  `sectorStalkEvaluation_overlap` (circuit monodromy `∧ᵇT₀`).

## Next (in this order)
- N47, N48 (stalk evaluation).
- Then the deferred N07 and the homology half: N08–N21, N26–N31, N33–N36, N38, N39 (CF2),
  then N49–N52.

## Deferred (not returned)
- N07 (B07): deferred for size only (41 outputs: blowup atlas of the divisor, analytic
  manifold structures on `S`, `CP 1`, `Cap`, holomorphic embeddings with injective
  `mfderiv`). No mathematical or interface obstacle found. All nodes depending on N07 wait.

## Returns to Stage 5 / Stage 1–3
- None so far.

## Notes for a different model
- Legacy headers (no `module`), scope block of the ledger at the top of every new file.
- `Lib.lean` and `Center.lean` list every new module.
- `coordinateShrink` (N22) must stay locally irreducible in composition lemmas, else the
  unifier times out.
- `positivity` cannot use hypotheses: give explicit `div_pos`/`linarith` proofs for `ε`.
