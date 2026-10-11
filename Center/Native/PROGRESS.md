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

## In progress
- Stage 4: the forward lower page (cyclic-group cohomology of the lattice, the degree-2/3 tables).

## Next
- Shrinking the register: P1 (freeness) is the nearest; P9/P10 (page) are Stage 4.

## Blocked
- nothing yet.
