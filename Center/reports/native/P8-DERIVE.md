# Top integral homology of the zero member

Model and effort: codex (xhigh).
Base: `center/native` at `70ab15774c7ad60e45ca31da8dbba75c9c258977`.
Implementation: `d3425cd7470ec5f67d8a3202cc6f8831a3795ec5`.

## Statement and proof

Previously `ClosedCenter.HomologyReceipts.homologySix` assumed
`Nonempty (SingularMayerVietoris.SingularHomology (X.Space 0) 6 ≃ₗ[ℤ] ℤ)`.

For a simply connected zero member, this follows from
`ManifoldOrientation.exists_homology_equiv_int_of_simplyConnectedSpace` in
`Lib/AlgebraicTopology/SingularHomology/Orientation/FundamentalClass.lean`.
The six-dimensional real model is identified with `EuclideanSpace ℝ (Fin 6)` using
`ContinuousLinearEquiv.ofFinrankEq`; its homeomorphism gives a singleton charted space,
and `ChartedSpace.comp` transports the atlas of the zero member.
For `closedCenter`, simple connectivity is `toric_simplyConnectedSpace_zero`.

The general theorem is `ClosedCenter.homologySix_of_simplyConnectedSpace`; its unconditional
native specialization is `closedCenter_homologySix` in `ClosedCenterData.lean`.
`HomologyReceipts` now has only `homology_subsingleton`. Its former `homologySix` field is a
compatibility theorem taking an explicit simple-connectivity proof, and
`Receipts.of_homology` passes its existing argument to that theorem.
The `Receipts.homologySix` projection and all carrier consumers keep their existing signatures.
The only call-site change is `H.homologySix h₁` inside `Receipts.of_homology`.

The degree-2–5 homology hypothesis P7 is unchanged. The conclusion specifies no signed
generator. The existing orientation theory supplies the proof.

## Verification

All Lake commands use `taskset -c 16-19 /home/goblin/seats/p8-derive/lake.sh`, with the
required `GIT_CONFIG_COUNT=1`, `GIT_CONFIG_KEY_0=safe.directory`, and
`GIT_CONFIG_VALUE_0='*'` exported. Scratch and build logs are confined to
`/home/goblin/seats/p8-derive/scratch/`.

The final focused build of `Center.Native.ClosedCenter`, `Center.Native.Placeholders`,
`Center.Native.ClosedCenterData`, and `Center.Proof.AxiomAudit` passed:
`Build completed successfully (9436 jobs).` (`focused-final.log`, exit 0).
All 466 axiom reports were within `[propext, Classical.choice, Quot.sound]`.
The separate `p8-axioms.lean` check passed all 17 reports (`p8-axioms-final.log`, exit 0),
including the new theorems,
the changed structure and its constructor/recursors/projection, `Receipts.of_homology`,
and the unchanged consumers. `#print ClosedCenter.HomologyReceipts` confirmed exactly
one field: `homology_subsingleton` in degrees `2` through `5`.

The changed Lean modules have no new linter warnings. A textual comparison confirms that
the P7 field and register row are unchanged. No files under `Lib/`, `Shared/`, or `Hopf/`
were edited, and no forbidden declarations or proof stand-ins were added.

The standard checks on `d3425cd7` passed:

| Check (Lake arguments after the wrapper) | Output |
|---|---|
| `build Lib Shared Center Center.Proof.AxiomAudit W4W1` | `Build completed successfully (9834 jobs).` |
| `build Solution S6Shortcuts S6 Challenge` | `Build completed successfully (9580 jobs).` |
| `build Lib.AxiomAudit Shared.Proof.AxiomAudit Center.Proof.AxiomAudit W4W1.AxiomAudit S6.AxiomAudit` | `Build completed successfully (9830 jobs).` |
| `python3 scripts/lib_stock_census.py --check` | `ratchet PASS: 38 <= baseline 1648` |
| Import isolation greps for `Lib/`, `Shared/`, and `Center/` | Empty |

The standard-build log contains 466 axiom reports, the solution-chain log contains one,
and the audit log contains 7792; every report is within
`[propext, Classical.choice, Quot.sound]`. The machine-checked summary is
`/home/goblin/seats/p8-derive/scratch/axiom-summary.log`.

The requested closure command was run literally:

```text
env lean --run scripts/closure_count.lean Center.Native.ClosedCenterData closedCenter Shared.Proof.LCP
closure of closedCenter: 1 constants, 0 from modules with prefix Shared.Proof.LCP
```

That script accepts a literal fully qualified constant name; the bare `closedCenter`
does not resolve to the declaration. The meaningful check uses its qualified name:

```text
env lean --run scripts/closure_count.lean Center.Native.ClosedCenterData Center.Native.closedCenter Shared.Proof.LCP
closure of Center.Native.closedCenter: 53139 constants, 0 from modules with prefix Shared.Proof.LCP
```

The new theorem also has no dependence on `Shared.Proof.LCP`:

```text
env lean --run scripts/closure_count.lean Center.Native.ClosedCenterData Center.Native.closedCenter_homologySix Shared.Proof.LCP
closure of Center.Native.closedCenter_homologySix: 64707 constants, 0 from modules with prefix Shared.Proof.LCP
```

Every guarded Lake call exited 0; no shared-package change was reported. The complete
sequence ended with `standard checks: PASS` in `standard-checks.log`.
Only this receipt and its adjacent `PROGRESS.md` changed after the checked implementation.
`SEAT.md` remains untracked and is not part of either commit. Nothing was pushed or merged.

## Open items

None for P8. P7 remains the same degree-2–5 homology hypothesis, and no comparison with
a prescribed signed generator is asserted.
