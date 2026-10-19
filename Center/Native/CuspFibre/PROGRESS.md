# Cusp fibre

## Done
- `3e550d8b`: invariant lattices, branch rows, concrete fibre and divisor maps, CF1 stalk reduction.
- `e7c3f06e`: degree-two specialization from marked collapse homology, natural UCT,
  actual pullback identification, and the CF2 register.
- Read the collaboration protocol, ITEM-26/29/30, CAP-1, and both paper proofs.
- Checked existing singular homology, cohomology, torus coordinates and stalk APIs.
- Explicit bases and ranks `(1,2,4,2,1)` of the **target invariant lattices**.
- Integral kernels/cokernels of both branch rows and the mixed minor of determinant one.
- The central fibre is homeomorphic to the actual projection fibre for every framing;
  six coordinate faces cover it. The marked toric divisor maps onto it continuously.
- Conditional positive-degree stalk theorem from the geometric conditions CF1.
- Guarded `build Center Center.Proof.AxiomAudit`: 9109 jobs, successful.
- Degree-two collapse matrix, integral section, and natural UCT reduction checked:
  `cuspSpecializationTwo` is actual pullback under CF2; injectivity, full invariant image,
  and the conditional source basis/freeness/rank are proved.
- Full `Lib Shared Center Center.Proof.AxiomAudit W4W1` build: 9722 jobs, successful;
  399 Center probes, all standard. Chain: 9483 jobs, successful. Library audits: 9445
  jobs, 4135 probes, all standard. Census PASS, isolation and forbidden-declaration greps empty.
- Closure: `108600 constants, 0 from modules with prefix Hopf`.
- Final per-commit `Center Center.Proof.AxiomAudit`: 9110 jobs, successful.

## In progress
- None. Stopped on the registered geometric inputs CF1 and CF2.

## Next
- Construct the normalisation geometry and branch-to-singular comparison to obtain
  the geometric homology basis for CF2; construct the marked collapse and its formula.
- Construct cofinal Clemens retractions for CF1 and their compatibility with nearby
  restriction; prove the remaining degree-one and cup-product calculations.

## Blocked
- The toric collapse, normalisation and branch-to-singular comparison, and the Clemens
  retraction remain unproved. See PLACEHOLDERS.md. In particular no cohomology ranks of
  the actual `W`, or specialization, have been obtained unconditionally. The five-degree
  statement and the sheaf assembly therefore remain open. Receipt: `Center/reports/native/ITEM-31.md`.
