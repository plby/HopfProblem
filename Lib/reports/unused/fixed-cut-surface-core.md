# Unused receipt: `fixed-cut-surface-core` (the triangulated surface core of `SurfaceTop`)

Agent: Claude Opus 5.5 (model ID `claude-opus-5-5`), seat `stage6-fixed-cut-C`, branch
`seat/stage6-fixed-cut-C` (from center/native `1b92d60b8`), 2026-11-09.
Owner approval: the Stage-5 fixed-cut amendment's census
`~/s6-notes/S6-W1-W4/N09_FIXED_CUT_UNUSED_CENSUS.md/.json` (HEAD `63643ab2`, source SHA-256
`e78b90b6…` of `Lib/Topology/Sheaves/Cohomology/SurfaceTop.lean`), executed only after F5
(CutTop/CutPairing) landed, as the census requires.

## What moved

- Before the move, `principalCoefficientMap` and `principalCoefficientMap_value` were extracted
  verbatim to the live `Lib/Topology/Sheaves/Cohomology/SurfaceCoefficients.lean` (commit
  `e038fa4f9`); their audit lines stay in `Lib/AxiomAudit.lean` under that module.
- The remaining file, exactly the census's 110 source declarations (19 recorded geometric
  outputs, the `SurfaceCore` constructor and its 23 fields, 11 public helpers, 56 private
  declarations; their generated auxiliaries travel with them), moved verbatim by `git mv` to
  `Unused/Lib/Topology/Sheaves/Cohomology/SurfaceTop.lean`. Only the module docstring gained
  one sentence naming the source module.
- The 46 audit lines of the census moved from `Lib/AxiomAudit.lean` to the end of the `Unused`
  file; the two emptied `SurfaceTop` section headers were dropped.
- `Lib.lean` no longer imports `SurfaceTop`; `Unused.lean` imports the new module.
- The eight direct importers of `SurfaceTop` (`OpenClosedSequence`, `ShortExactTopCokernel`,
  `CutCellModels`, `CutCellCohomology`, `CutFaceEdge`, `CutIncidence`, `CutTop`, `CutPairing`)
  now import `SurfaceTop`'s own imports instead (including `SurfaceCoefficients`), so their
  import closure is unchanged apart from the moved declarations.
- Kept live as the census requires: the transport/quotient/re-twist algebra
  (`SurfaceCoinvariants.lean`), the section pairings (`SurfacePairing.lean`),
  `extensionTopEquiv`, and the coefficient maps.

## Checks

- No live consumer: for each of the 110 source names, a regex search for the name not preceded
  by a word character, `'` or `.` and not followed by a word character or `'`, plus the qualified
  `OrientedSurface.<name>`, over `Lib Center Shared W4W1 Hopf Unused` and the root files, outside
  the moved file and `Lib/AxiomAudit.lean`: `names 110 hits 0`.
- `lake build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1`: green after
  the move.
