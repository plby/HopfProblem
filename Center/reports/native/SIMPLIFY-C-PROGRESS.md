# SIMPLIFY-C progress (Stage 6, 2026-11-22c simplifications)

Base `86b5ee0911a56ad215eaa0c62d1bdb225f5907b1` (branch `seat/stage6-simplify-c`). Ledgers verified:
FP `944071db…0373c6`, HR `45f734eb…50ac4`.

## Done
- Step 1 (HR N17a/N18a/N18/N23): aliases `restrictionUnit_H2_zero_bijective`, `nearbyTargets_zero` retired;
  uses renamed; declarations moved verbatim to `Unused/Center/Native/HomologyReceipts.lean`. Commit `2f4f74370`.
- Step 2 (FP R14B-F1 unit): `constantCycle`, `preUnit` private; `singularUnit` exposes the inlined body;
  `constantBaseUnit_one` re-stated with `preUnit` unfolded. (this commit)

## In progress
- Step 3: all-degree `sheafCup_constantBaseUnit`.

## Next
- Step 4: audits, receipt `SIMPLIFY-C-STAGE6.md`, full gates.

## Blocked
- nothing.
