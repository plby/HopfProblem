# Item 15 — the cusp end is proper: P3a′ from P3a (round 5, step (1))

Seat: Claude Fable 5.1 (model ID `claude-fable-5-1`).  Branch `center/native`, base of the item `1fa9eb82`.

## What was built

`Center/Native/CuspEndProper.lean` (new, fully proved):

* `baseAction_dist`: `Γ` acts on `ℍ` by isometries (Coprod induction, `dist_smul` for `SL(2,ℝ)`);
  `cuspCoord_dist`: the horocyclic coordinate is an isometry.
* `closedHoroball R = {im w ≥ R}`, closed, `⟨a₀⟩`-invariant.
* `log_two_le_dist_of_mem` (the shell): a point of `B̄_{2R}` is at hyperbolic distance `≥ log 2`
  from every point outside `B_R`, from Mathlib's `im_le_im_mul_exp_dist`.
* `isClosed_iUnion_preimage_closedHoroball`: under `HoroballPreciselyInvariant R` (P3a), for every
  set `T ⊆ Γ` the union `⋃_{γ∈T} γ⁻¹ B̄_{2R}` is closed.  Proof: a convergent sequence
  `z_n → z` with `γ_n z_n ∈ B̄_{2R}` has `dist(γ_n z_n, γ_n z) = dist(z_n, z) < log 2` for large `n`,
  so `γ_n z ∈ B_R`; precise invariance applied to `γ_n γ_N⁻¹` puts every `γ_n` in the coset
  `⟨a₀⟩ γ_N`; by `⟨a₀⟩`-invariance of `B̄_{2R}` the tail lies in the single closed set
  `γ_N⁻¹ B̄_{2R}`.  **Proper discontinuity (P2′) is not needed** — the register's estimate had
  assumed it.
* `isClosed_image_closedHoroball`: the image in `X°` of the closed horoball is closed (the preimage
  under the quotient map is the pull-back of the saturation above, with `T` the base elements of
  the deck group; `deckBase`, `deckGroup_smul_fst`).

`CuspData` loses the field `isClosed_inner` (P3a′); `CuspData.toCuspCapData` derives it from
`preciselyInvariant`.  P3 is now P3a + P3b + P3c.

## Old and new forms

Old (`608483b8`): `CuspData.isClosed_inner : IsClosed (openCenterMk '' {p | 2R ≤ cuspHeight p})`
assumed (P3a′).  New: the same statement is the theorem `isClosed_image_closedHoroball hR hP`.

## Check lines

Guarded wrapper `~/.claude/jobs/06995e68/tmp/center-native/lake.sh` (refuses without the git env
triple; snapshots the shared package checkout before and after and fails loudly on any change).
`lake build Center Center.Proof.AxiomAudit W4W1` → `Build completed successfully (9597 jobs)`;
175 probes, all standard, no `sorryAx`.
`scripts/lib_stock_census.py --check` → `ratchet PASS: 38 <= baseline 1648`.  Isolation greps empty.
