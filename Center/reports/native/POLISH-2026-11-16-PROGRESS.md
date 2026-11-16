# Hygiene pass 3 (polish-2026-11-16): progress

Branch `seat/polish-2026-11-16`, base center/native `f554683dd`. Receipt: `POLISH-2026-11-16.md`.

## Done
- Item 1 (Unused path convention): 70 files renamed (69 to `Unused/Lib/...`, `CuspAnalyticRealization` to
  `Unused/Center/Native/Complex/`), import lines and module names updated; `lake.sh build Unused` green. Commit `9144b4c72`.
- Item 2: `Unused.Lib.Analysis.Complex.StripCompactification`,
  `Unused.Lib.Geometry.Complex.Uniformization.ModularHalfStrip`, `Unused.Center.Native.Complex.Geometry` registered in
  `Unused/Further.lean`; build green. Commit `9c16102f8`.
- Item 3: SPDX line added to 77 Unused files, full header block to 2 headerless `module` files; build green. Commit `9dc659ca0`.
- Items 4, 5, 6: listed (excluded files / plan only / note only), see receipt.
- Item 7: `ComplexBasic` is a `module` with narrowed imports; the two Osgood lemmas moved verbatim (public) to
  `Lib/Analysis/Complex/Osgood.lean`; audit probes added; gate green. Commit `94dc4c989`.
- Item 8: receipt `POLISH-2026-11-16.md`; final checks green (see receipt).

## In progress
- none (seat finished)

## Next
- Coordinator: merge; item 4 after N15cd; Stage-5 items listed in the receipt.

## Blocked
- none
