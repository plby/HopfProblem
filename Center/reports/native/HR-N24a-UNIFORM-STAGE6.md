# HR N24a: uniform sheaf-to-singular transport for `singularLowCohomology_zero` (Stage 6)

Model: claude-opus-5-5 (Opus 5.5), effort high. Base `94234b052277ddd4e500f708cc4e51c2eb39fb28` (center/native).
Branch `seat/stage6-N24a-uniform`. Ledger `CENTER_NATIVE_HOMOLOGY_RECEIPTS_LEDGER.md` sha256
`92b53629ebf09a4a58ad182f6c7d3786dd2af09b4a0d920da26e836dcb0a4444` (verified, unchanged).

## What changed
`Center.Native.Homology.singularLowCohomology_zero` (`Center/Native/HomologyReceipts.lean`): proof body
replaced by the recorded N24a body. The inserted bytes were taken programmatically from the ledger's
`representation.expressions.0.expression` (text after `:= by`) and compared equal to the AXIS-6 handoff
block of `LANDED_2026-11-22d_AMENDMENT_RECEIPT.md`. Statement unchanged. Docstring: the sentence naming
simple connectivity as the source of `H¹` now says that every degree comes from the constant-sheaf
vanishing through the sheaf/singular comparison (same three-line footprint). No import removed:
`simplyConnected_lowCohomology` lives in `Lib/AlgebraicTopology/SingularHomology/SimplyConnectedCohomology.lean`,
which this file never imported directly; `Lib.Topology.Sheaves.SingularCochainSheaf.SimplyConnected`
still supplies `constantSheaf_lowCohomology` (N22). No other declaration or file changed; the audit
file is untouched (its probe line for the theorem still prints the three axioms).

Line delta: body 19 → 17 physical lines (including `by`); file +5 / −7, net −2.

```diff
diff --git a/Center/Native/HomologyReceipts.lean b/Center/Native/HomologyReceipts.lean
index 5e390e1a3..39cf8c7e4 100644
--- a/Center/Native/HomologyReceipts.lean
+++ b/Center/Native/HomologyReceipts.lean
@@ -811,17 +811,15 @@ namespace Center.Native.Homology
 /-! ### The low singular cohomology of the zero member (textbook P007, P030, P032) -/
 
 /-- `H¹(X₀; ℤ) = H²(X₀; ℤ) = H³(X₀; ℤ) = 0` in singular cohomology with integer coefficients:
-`H¹` from simple connectivity, `H²` and `H³` from the constant-sheaf vanishing through the
+each degree from the vanishing of the constant-sheaf cohomology in that degree through the
 comparison of sheaf and singular cohomology of the locally contractible metrizable space `X₀`. -/
 theorem singularLowCohomology_zero :
     Subsingleton (RelativeSingularCohomology.SingularCohomology (closedCenter.Space 0) 1) ∧
     Subsingleton (RelativeSingularCohomology.SingularCohomology (closedCenter.Space 0) 2) ∧
     Subsingleton (RelativeSingularCohomology.SingularCohomology (closedCenter.Space 0) 3) := by
   let Y := closedCenter.Space 0
-  letI : SimplyConnectedSpace Y := nativeTopology_zero.2.2.2.1
   letI : MetrizableSpace Y := nativeTopology_zero.2.2.2.2.2
   have hLC : LocallyContractibleSpace Y := nativeTopology_zero.2.2.2.2.1
-  have h1 := (PoincareDuality.simplyConnected_lowCohomology Y).1
   have transport (n : ℕ)
       (h : Subsingleton (CategoryTheory.Sheaf.H.{0} (toricCuspCap.Coefficients 0) (n+1))) :
       Subsingleton (RelativeSingularCohomology.SingularCohomology Y (n+1)) := by
@@ -829,12 +827,12 @@ theorem singularLowCohomology_zero :
         (TopCat.ConstantSheaf.sheaf (TopCat.of Y) (AddCommGrpCat.of (ULift.{0} ℤ))) (n+1)) := h
     let E := _root_.TopCat.SingularCochainSheaf.constantSheafCohomologyIsoSingular
       (TopCat.of Y) (AddCommGrpCat.of (ULift.{0} ℤ)) hLC n
-    have hinj : Function.Injective E.inv :=
-      ((ConcreteCategory.isIso_iff_bijective E.inv).mp (by infer_instance)).1
     letI : Subsingleton (SingularIntegralCohomology.LiftedCoh (TopCat.of Y) (n+1)) :=
-      hinj.subsingleton
+      ((ConcreteCategory.isIso_iff_bijective E.inv).mp (by infer_instance)).1.subsingleton
     exact (SingularIntegralCohomology.coefficientNormalization (TopCat.of Y) (n+1)).symm.injective.subsingleton
-  exact ⟨h1, transport 1 lowSheafCohomology_zero.1, transport 2 lowSheafCohomology_zero.2⟩
+  haveI := independentLowTotal_zero.1
+  exact ⟨transport 0 (totalCohomologyAddEquiv_zero 1).symm.injective.subsingleton,
+    transport 1 lowSheafCohomology_zero.1, transport 2 lowSheafCohomology_zero.2⟩
 
 end Center.Native.Homology
 
```

## Checks (all through `lake.sh`, cores 0-7)
- `build Lib Shared Center Center.Proof.AxiomAudit W4W1`: Build completed successfully (10302 jobs).
- `build Solution S6Shortcuts S6 Challenge NativeSolution Hopf.Proof.Final`: Build completed successfully (10064 jobs).
- `build Lib.AxiomAudit Shared.Proof.AxiomAudit W4W1.AxiomAudit Unused`: Build completed successfully (10316 jobs).
- Axiom lines: 3494 + 2 + 13223 printed; the union of named axioms is exactly `[propext, Classical.choice, Quot.sound]`; 0 errors.
  `'Center.Native.Homology.singularLowCohomology_zero' depends on axioms: [propext, Classical.choice, Quot.sound]`.
- `scripts/native_statement_check.lean`: ten lines `true`, exit 0.
- `scripts/closure_count.lean W4W1.NativeEndpoint Center.Native.mathoverflow_1973_native Hopf`:
  `141086 constants, 0 from modules with prefix Hopf` (was 141089).
- `scripts/import_closure_check.lean NativeSolution Center.Native.Placeholders`: 11611 modules, `absent`, exit 0.
- Isolation greps (`^import` in `*.lean`): Lib → Shared/Hopf/Center/W4W1: 0; Shared → Hopf/Center: 0; Center → Hopf: 0; no change under `Hopf/`.
- `python3 scripts/lib_stock_census.py --check`: `ratchet PASS: 38 <= baseline 1648`, exit 0.
- Forbidden tokens (`sorry`, `axiom`, `opaque`, `native_decide`, `admit`) added: 0. `git diff --check` clean.

## Closure move (141089 → 141086, −3)
Constants of the closure of `PoincareDuality.simplyConnected_lowCohomology` that are no longer reachable
from the endpoint (computed in the built environment with a scratch closure probe):
`PoincareDuality.simplyConnected_lowCohomology`, `PoincareDuality.cohomology_succ_isTorsionFree` and its
private `_proof_1_1` (`Lib/AlgebraicTopology/SingularHomology/Orientation/DualityConsequences.lean`). No
constant entered: `independentLowTotal_zero` and `totalCohomologyAddEquiv_zero` were already in the
closure through N22/N23. So `simplyConnected_lowCohomology` has left the endpoint closure; it stays in
Lib (audited) and is not retired.

## Notes
- The recorded body triggers the style linter (`letI`/`haveI` in a proof goal, lines 821, 826, 830, 833);
  warnings only, as for the old body's `letI` lines. Left verbatim because the body is frozen.

## Ledger items
- HR N24a: landed at `cc2aecef2` (`refactor(Center): low singular cohomology of the zero member by one transport`).

## Progress
Done: body replacement `cc2aecef2`; all checks above; this receipt. In progress: none. Next: coordinator
merge. Blocked: none.
