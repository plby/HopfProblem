# Center/Native — progress (seat Claude Fable 5.1, branch `center/native`, worktree `/home/goblin/hopf-center`)

Source head of `W4W1`: `center-solution@84a62a02`.  Base: `lib/integration@bf6688c0`.

## Done
- Stage 0 (`83c8daad`): `W4W1` imported and green on this branch (`Center/reports/native/STAGE-0.md`).
- Stage 1: `Center/Native/{Lattice,TriangleGroup,Torus,EulerClass,LatticeTable}.lean`, fully proved
  (`Center/reports/native/STAGE-1.md`, includes the check of the reframing against the paper).

- Stage 2: carrier interface `Center.Carrier` (`Center/Native/Carrier.lean`), generic circuit
  `W4W1/CarrierCircuit.lean`, bridge `W4W1/CenterNativeBridge.lean`, old-threefold instance
  `W4W1/LegacyCarrier.lean`; root theorem through the carrier (`Center/reports/native/STAGE-2.md`).

- Stage 3: `Center/Native/{HomeomorphAction,HyperbolicBase,OpenCenter,CuspShear,ClosedCenter}.lean`,
  `W4W1/NativeCircuit.lean`: the open center `(ℍ × ℝ⁴)/DeckGroup` with the explicit `(3,4,∞)`
  matrices and the deck relations, the cusp mapping torus and framing shear, the closed center and
  its receipts as placeholders, the native carrier, the final theorems
  `native_threeStepCircuit` and `mathoverflow_1973_of_native` (`Center/reports/native/STAGE-3.md`,
  register `Center/Native/PLACEHOLDERS.md`, 11 entries).

- Stage 4 (arithmetic part): `Center/Native/{LatticeTableHigher,CyclicCohomology,RankOne}.lean` —
  Lemma 4.3 in degrees 2, 3; the orders 3, 4 of the extension classes and the `12`; the clutching
  sum; the rank-one shadow `RankOneGroup ℓ₀ ≅ ℤ/|12ℓ₀-1|` (`Center/reports/native/STAGE-4.md`).

## In progress
- nothing; the seat stopped here (hand-back).

## Next
- Shrinking the register (`Center/Native/PLACEHOLDERS.md`): rank-`n` refactor of `Torus`/`OpenCenter`
  so the rank-one instance runs first; then P1 (freeness: free-product torsion + Lemma 2.4), P9 (the
  native projection and its Leray page), P5 (`π₁(X°) = DeckGroup` from the covering).
- Owner decisions: `Center/Proof/Compat/` (keep or migrate to Mathlib twins); the `ℓ`-dependent page
  for a non-vacuous `W2`; moving the generic recognition stock (`Hopf.Recognition`,
  `Hopf.Proof.Recognition`, `Hopf.SphereTopology`, the Morse pieces: the 437 constants) to `Lib`.

## Blocked
- nothing yet.
