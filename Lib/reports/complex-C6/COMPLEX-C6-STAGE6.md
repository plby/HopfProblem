# C6 Stage 6 receipt — the analytic center on the fixed carrier

Model: Claude Opus 5.5 (claude-opus-5-5). Effort: high (seat brief).

- Branch `seat/stage6-complex-C6`, start head `75971594d0c71d9e7ab147e9003997bebbdb5311`
  (verified with `git rev-parse HEAD` before editing).
- Frozen ledger `/home/goblin/s6-notes/S6-W1-W4/CENTER_NATIVE_ANALYTIC_CENTER_LEDGER.md`,
  `sha256sum` = `713d1d2653f99e91360f8b3d6d231334182a24e821cfab81953b5ecc7f37bef0` (equals the reviewed hash).
- Toolchain Lean v4.33.0 through `/home/goblin/seats/stage6-complex-C6/lake.sh` only.

## Actual supplier signatures

Method and verbatim output: `SUPPLIER-SIGNATURES.md` beside this file. 587 supplier names of the 22
records' `dependencies` fields checked at the head; 570 resolve. Every implemented boundary's exact
signature elaborates against them (the focused check of the boundary).

Missing at the head — all owned by the C5 tail (`seat/stage6-complex-C5-5`, no commits beyond
75971594 when checked), hence SUPPLIER WAITS under ruling (a):
`Center.Native.Complex.CuspFilling.NativeAttachment` (and its fields `.filling`, `.map`, `.projection`,
`.radius`), `Center.Native.Complex.CuspFilling.NativeFilledComparison` (and `.annulus`, `.attachment`,
`.comparison`), `Center.Native.Complex.CuspFilling.commonHeightCollarRadius`,
`Center.Native.Complex.CuspFilling.commonHeightRadius`,
`Center.Native.Complex.CuspFilling.commonHeightRadius_inv_limit`,
`Center.Native.Complex.CuspFilling.commonHeightScalar_exists`,
`Center.Native.Complex.CuspFilling.nativeEndOpen`,
`Center.Native.Complex.CuspFilling.native_attachment_exists`,
`Center.Native.Complex.CuspFilling.native_filled_comparison_exists`,
`Center.Native.Complex.CuspFilling.native_regluing`.

Finding at the head (not a C6 return): in `Center.lean` the six imports
`Center.Native.Complex.{CuspTopology,NaturalCusp,CuspIntegralPlane,CuspBase,ClosedCuspEnd,CuspObstruction}`
stand inside the module docstring (lines 214–219 at 75971594), so `import Center` does not contain
`compactBaseAtlas`, `naturalCapAtlas`, …; the modules themselves build. C6 modules import them
directly; this seat does not edit those lines.

## Boundaries

### C6-N01 — `Center/Native/Complex/FixedCarrierTopology.lean`

Outputs `Center.Native.Complex.FixedCarrier.E₃`, `Center.Native.Complex.FixedCarrier.native_topology_projection`;
signatures as recorded. Import `Center.Native.ClosedCenterData` only. The record's context line
`open ComplexGeometry` is omitted: that namespace does not exist in the recorded import closure (an
`open` of it is an error), and no recorded type uses it. Focused check
`lake.sh build Center.Native.Complex.FixedCarrierTopology Center.Proof.AxiomAudit`: exit 0;
`#print axioms` of both outputs within `[propext, Classical.choice, Quot.sound]`.
