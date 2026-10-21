# Top integral homology of the zero member

Model and effort: codex (xhigh).
Base: `center/native` at `70ab15774c7ad60e45ca31da8dbba75c9c258977`.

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

Standard builds, audits, census, isolation, and closure counts remain to run.
