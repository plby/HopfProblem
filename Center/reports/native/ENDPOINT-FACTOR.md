# Six-sphere recognition from native homology

Model and effort: codex (xhigh). Worktree: `/home/goblin/hopf-endpoint-factor`.
Branch: `seat/endpoint-factor`. Base: `ab39a9df` (including the P8 derivation).
Implementation commit: `2f94d058b3945b5086bcf4670ff365ea65fad538`.

## Inputs and proof

Previously `native_w1_zero` used `nativeCarrier P` and the six-arrow family circuit.
The atlas endpoint therefore took the full `Placeholders` bundle: P7 homology vanishing,
P9 zero-page sections, and P9 packaging at every nonzero framing, plus an analytic realization.

`nativeCarrierDataOfHomology H` now builds `Center.CarrierData` directly from
`H : closedCenter.HomologyReceipts`. This receipt has only the P7 field: integral homology
vanishing in degrees two to five. Native van Kampen supplies simple connectivity;
`ClosedCenter.Receipts.of_homology` adds degree-one vanishing by Hurewicz;
`closedCenter_homologySix`, through `ClosedCenter.homologySix_of_simplyConnectedSpace`
and the fundamental-class theorem, supplies the derived P8 isomorphism.
The carrier retains its existing family interface, including the proved zero-framing
criterion; it has no Leray page or section input. The analytic realization is needed
only for atlas transport, not to construct this carrier.

`native_w1_zero_of_homology H` applies
`Center.CarrierData.w1_zero_of_simplyConnected` directly.
`mathoverflow_1973_of_native_homology H A`, with
`A : AnalyticRealization closedCenter`, transports the complex atlas along that
homeomorphism and has exactly the conclusion of `Challenge.lean`.
The existing `native_w1_zero P` and `mathoverflow_1973_of_native P A` are corollaries
with their original signatures, passing only `P.homology` and `A`.

P9 remains in the family circuit, world-2 characterization, and packaged/marked page
exports. P7 and P9 remain assumed where registered. P11 remains a supplied complex atlas;
its legacy witness is conditional on `P`, and `ZeroIdentification` is a stronger sufficient
construction route. Holomorphicity of the fixed projection is separate from P11.
No new hypothesis is registered. No declaration is moved between files.

## Register and statement descriptions

The register retains P8 as derived, states the bare endpoint's P7/P11 inputs, and distinguishes
P11's type from conditional legacy inhabitation and historical closure counts.
The backward abutment claims only `H² = 0`; the packaging does not control `E₂^{1,0}`.
The descriptions of `FamilyCarrier.lowerTransfer_iff` and `FamilyCarrier.w3_to_w2`
state bijectivity of the first two maps and nonvanishing of the third, without a prescribed
coefficient claim. Zero-page target coordinates are transported through inverse differentials;
the formula `d₂ = ×p` in prescribed markings remains unproved.

## Closure measurements

All measurements use `scripts/closure_count.lean`, importing `W4W1.NativeCircuit`.

| Revision / root in `Center.Native` | Total constants | `Hopf` | `Shared.Proof.LCP` |
|---|---:|---:|---:|
| Before, `ab39a9df`: `mathoverflow_1973_of_native` | 109168 | 0 | 0 |
| After, `2f94d058`: `mathoverflow_1973_of_native_homology` | 92841 | 0 | 0 |

**Before/after: 109168 → 92841 constants, 16327 fewer; both required prefixes remain 0.**
These measurements include the merged P8 derivation and supersede V03's older totals
for this comparison. The compatibility wrapper `mathoverflow_1973_of_native` has
**103200 constants, 0 from Hopf**. Its unchanged `Placeholders` parameter still contributes
the page hypotheses' types to that closure, although its proof passes only `P.homology`.

Reproduction (with the guarded environment described below):

```text
taskset -c 16-19 /home/goblin/seats/endpoint-factor/lake.sh env lean --run scripts/closure_count.lean W4W1.NativeCircuit Center.Native.mathoverflow_1973_of_native_homology Hopf
taskset -c 16-19 /home/goblin/seats/endpoint-factor/lake.sh env lean --run scripts/closure_count.lean W4W1.NativeCircuit Center.Native.mathoverflow_1973_of_native_homology Shared.Proof.LCP
```

The before runs use the same commands with root `Center.Native.mathoverflow_1973_of_native`
at `ab39a9df`. The after wrapper check also uses that root, with prefix `Hopf` (exit 0).
Both before runs and both new bare-endpoint runs exited 0.
These are proof-term dependency counts, not module-import counts. The existing module
still imports the identification route, as required to keep all public statements in place.

## Validation

Every Lake invocation uses `taskset -c 16-19 /home/goblin/seats/endpoint-factor/lake.sh`
with `GIT_CONFIG_COUNT=1`, `GIT_CONFIG_KEY_0=safe.directory`, and
`GIT_CONFIG_VALUE_0='*'` exported. Scratch and logs are under
`/home/goblin/seats/endpoint-factor/scratch/`.

- Baseline: `build W4W1.NativeCircuit` — `Build completed successfully (9376 jobs).`
- Direct source check and exact Challenge-shaped examples: exit 0. The five new/changed
  public declarations each report exactly `[propext, Classical.choice, Quot.sound]`.
- Isolation and forbidden-term scans: pass.
- Focused: `build Center.Native.Carrier Center.Native.Placeholders W4W1.NativeCircuit
  W4W1.AxiomAudit` — `Build completed successfully (9672 jobs).`
- Compiled `EndpointAudit.lean`: exit 0; all five declarations report exactly
  `[propext, Classical.choice, Quot.sound]`; exact Challenge-shaped examples pass.
  The focused log has 2656 allowed axiom reports and no `sorryAx`.
- All five existing `NativeCircuit` theorem statements are unchanged; the edits to
  `Carrier.lean` and `Placeholders.lean` are verified to be comment-only.

| Standard check (through the wrapper above) | Result |
|---|---|
| `build Lib Shared Center Center.Proof.AxiomAudit W4W1` | `Build completed successfully (9844 jobs).` |
| `build Solution S6Shortcuts S6 Challenge` | `Build completed successfully (9586 jobs).` |
| `build Lib.AxiomAudit Shared.Proof.AxiomAudit S6.AxiomAudit W4W1.AxiomAudit` | `Build completed successfully (9810 jobs).` |
| `python3 scripts/lib_stock_census.py --check` | `ratchet PASS: 38 <= baseline 1648` |
| Isolation greps: Lib → Shared/Hopf/Center/W4W1; Shared → Hopf/Center; Center → Hopf | All empty |
| Changed Lean source scan | No `axiom`, `sorry`, `opaque`, or `native_decide` stand-ins |
| Frozen paths and all `Challenge.lean` files | Unchanged |
| `git diff --check` | Passed |

The standard build printed 487 axiom reports; the solution chain printed one; the four-module
audit printed 7414. Every report is within `[propext, Classical.choice, Quot.sound]`, and
none of these logs contains `sorryAx`. All guarded Lake invocations exited 0; no shared-package
change was reported.

Preserved logs: `baseline-build.log`, `closure-before.log`, `focused.log`, `standard-build.log`,
`solution-chain.log`, `audits.log`, `census.log`, `isolation.log`, and
`closure-after-{bare-Hopf,bare-LCP,wrapper-Hopf}.log` in the scratch directory above.

`Challenge.lean`, the C-lane Challenge signatures, `Hopf/`, and `Shared/` are unchanged.
The work supplies no unconditional native atlas and discharges neither P7 nor P9.

No requested work remains. Nothing was pushed or merged. The pre-existing untracked
`SEAT.md` is left uncommitted.
