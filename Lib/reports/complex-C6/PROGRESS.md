# C6 (analytic center on the fixed carrier): Stage 6 progress

Model: Claude Opus 5.5, effort high. Branch `seat/stage6-complex-C6` from `75971594`.
Ledger SHA-256 `713d1d2653f99e91360f8b3d6d231334182a24e821cfab81953b5ecc7f37bef0`.
Receipt: `COMPLEX-C6-STAGE6.md` beside this file; supplier types: `SUPPLIER-SIGNATURES.md`.
Each boundary is one commit whose subject names it; `git log --oneline` gives the hash.

## Done

- C6-N01 (`Center/Native/Complex/FixedCarrierTopology.lean`): commit "feat(Center): topology and literal projection of the fixed carrier".
- C6-N02, C6-N03: adopted (C1 outputs landed verbatim), receipt only.
- C6-N04 (`Lib/Topology/Gluing/OpenEmbedding.lean`): commit "feat(Lib): restrict one member of an open-embedding cover".
- C6-N06 (`Lib/Geometry/Complex/Atlas.lean`): commit "feat(Lib): complex structure of a two-member open-embedding cover".
- C6-N12 (`Lib/Topology/MappingTorus/Basic.lean`): commit "feat(Lib): mapping tori presented by a positive generator".
- C6-N13 (`Lib/Topology/MappingTorus/CovariantTranslation.lean`): commit "feat(Lib): covariant translations of an affine mapping torus".
- C6-N14 (`Lib/Geometry/Complex/Cusp/FrameResidual.lean`): commit "feat(Lib): negative gauge polynomial and covariant frame residuals".
- C6-N20 (`Lib/Geometry/Complex/RadialObstruction.lean`): commit "feat(Lib): flat radial map and a rank obstruction to local diffeomorphisms".
- C6-N07 (`Lib/Geometry/Complex/LogarithmicBound.lean`, `Center/Native/Complex/MarkedPeriods.lean`): commit "feat(Center): constructed marked periods and one common small radius".
- C6-N08 (`Center/Native/Complex/PeriodicFan.lean`): commit "feat(Center): the native fan as a periodic fan with block -B₀".
- C6-N09 (`Center/Native/Complex/MarkedOpenCenter.lean`): commit "feat(Center): the constructed open center".
- C6-N05 (`Center/Native/Complex/RestrictedCover.lean`): commit "feat(Center): the restricted native cover".
- C6-N10 (`Center/Native/Complex/MarkedCompactBase.lean`): commit "feat(Center): the fixed complex compactified base".

## Next

All boundaries whose inputs are real at 75971594 are done (N01–N10, N12–N14, N20; N02/N03 adopted).
A fresh seat, after the coordinator merges the C5 tail (`seat/stage6-complex-C5-5`) into this branch:
re-run the supplier census (method in `SUPPLIER-SIGNATURES.md`; the 17 C5-tail names must now
resolve with the ledger's quoted types), then implement in ledger order N11, N15, N16, N17, N18,
N19, N21, N22, using the ledger's provider archive
`/home/goblin/seats/amend-complex-C5-C6-common-height/scratch/C6Provider.lean.txt` (lines 565–883) as
the signature template. Inputs already landed here for them: N05 (small cover), N06 (two-cover atlas
and locality), N07 (marked periods, `marked_common_radius`), N08 (`signedNativePeriodicFan`), N09, N10
(`markedCompactBaseAtlas`, uniqueness), N12–N14 (positive-generator bridge, covariant translation,
frame residual), N20 (flat radial map, rank obstruction). Then the final gate and the closure of
`nativeAnalyticRealization` (expected 0 `Shared.Proof.LCP`, 0 `Hopf`).

## Blocked / waiting

Supplier waits (ruling (a)) on the C5 tail, `seat/stage6-complex-C5-5`:
- C6-N11: `CuspFilling.NativeFilledComparison`, `.attachment`, `CuspFilling.NativeAttachment`,
  `CuspFilling.native_filled_comparison_exists`, `CuspFilling.native_attachment_exists`.
- C6-N15: `NativeFilledComparison` (`.annulus`, `.attachment`, `.comparison`), `NativeAttachment`
  (`.filling`, `.map`, `.radius`), `commonHeightCollarRadius`, `nativeEndOpen`,
  `native_filled_comparison_exists`; and C6-N11.
- C6-N16: the N15 names and `NativeAttachment.projection`, `commonHeightRadius`,
  `commonHeightRadius_inv_limit`, `commonHeightScalar_exists`, `native_regluing`; and C6-N11, N15.
- C6-N17: `NativeFilledComparison`; and C6-N11, N16.
- C6-N18, C6-N19, C6-N22: transitively through C6-N16/N17.
- C6-N21: `NativeFilledComparison`, `.attachment`, `NativeAttachment.filling`, `.radius`,
  `nativeEndOpen`; and C6-N11, N15, N16, N17, N18.
(all names in namespace `Center.Native.Complex.CuspFilling`.)

## Review fixes 2026-10-29 (fix seat, Claude Opus 5.5; review `stage6-complex-C6-FABLE-REVIEW.md`)

- F1 done: the six C5 imports of `Center.lean` moved out of the module docstring into the import block.
- F2 done: `ComplexManifold.norm_flatRadial` (N20) is private; receipt corrected (N13, N20, "For the ledger").
- F3 done: receipt census 587 = 568 + 17 + 2, "(and the helper)" removed, N03 head-file section disclosed.
- F4 skipped (not a pure reuse): C1's `openEmbeddingCover_isManifold` concludes for
  `openEmbeddingCoverAtlas e he hcov` (charts indexed by `Sigma P`, one family `P : ι → Type v`);
  N06 needs local diffeomorphisms for `coverAtlas (twoCoverCharts a b ha hb) _` (charts indexed by
  `P ⊕ Q`, `P`, `Q` in different universes). Calling C1 would need a `ULift` family and a proof that
  the two chart families give the same structure; the review's alternative (hoist the private lemma
  and re-prove C1's theorem from it) changes a landed proof and adds a public name — ledger item.
- F5 and §6 done: recorded under "For the ledger" (no Lean change).
- Item 6 done: receipt section "Review fixes 2026-10-29 (partial packet)"; final gate green, closure 103200/0/0. The hand-off for the resumption seat (Next, Blocked) is unchanged.
