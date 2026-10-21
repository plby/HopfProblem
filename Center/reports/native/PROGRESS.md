# Endpoint factoring

Model and effort: codex (xhigh). Base: `ab39a9df` on `seat/endpoint-factor`.

- Done: read the seat rules and V03 proof; baseline `W4W1.NativeCircuit` build passed
  (9376 jobs). The adapter and bare endpoint use P7, derived P8, and the analytic realization.
- Done: the edited endpoint source elaborates; isolation and forbidden-term scans pass.
  Baseline endpoint closure: 109168 constants, 0 from Hopf and Shared.Proof.LCP.
  All five source axiom probes and exact Challenge-shaped examples pass.
- Done: focused build passed (9672 jobs), including the compiled W4W1 audit and the
  five endpoint probes. All 2656 axiom reports are within the allowed three.
- In progress: after-closure measurements; the green implementation is ready to commit.
- Next: commit the green implementation, run the standard checks, finish `ENDPOINT-FACTOR.md`.
- Blocked: nothing.

## P8: top integral homology

Model and effort: codex (xhigh).

- Done: read the seat rules, the V02 witness, the fundamental-class theorem, and all
  `homologySix` consumers. Starting commit: `70ab15774c7ad60e45ca31da8dbba75c9c258977`.
- Done: added the general theorem and native specialization, replaced the assumed field
  with a derived compatibility theorem, and corrected the register and docstrings.
- Done: final focused build (9436 jobs), 466 standard axiom reports, and 17 focused
  axiom reports. The new structure has one field, `homology_subsingleton`.
- Done: implementation committed as `d3425cd7470ec5f67d8a3202cc6f8831a3795ec5`.
- Done: standard build (9834 jobs), solution chain (9580 jobs), audits (9830 jobs;
  7792 axiom reports within the allowed three), census (`38 <= 1648`), empty isolation
  greps, and `closedCenter` closure (53139 constants, 0 from `Shared.Proof.LCP`).
- Done: native top-homology closure (64707 constants, 0 from `Shared.Proof.LCP`);
  every guarded Lake call exited 0. Full results are in `P8-DERIVE.md`.
- In progress: nothing.
- Next: nothing.
- Blocked: nothing.
