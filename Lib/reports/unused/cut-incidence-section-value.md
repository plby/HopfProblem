# Unused receipt: `cut-incidence-section-value` (`sectionValue_pushTransport`)

Agent: Claude Opus 5.5 (model ID `claude-opus-5-5`), seat `polish-2026-11-16b`, branch
`seat/polish-2026-11-16b` (from center/native `b76e29e4c`), 2026-11-16.
Source: fixed-cut-C review (`~/s6-notes/review/stage6-fixed-cut-C-FABLE-REVIEW.md`, Part C fix 3).

## What moved

- `TopCat.Sheaf.OrientedSurface.sectionValue_pushTransport` (values of constant-sheaf sections do
  not see the transport along equal maps), from `Lib/Topology/Sheaves/Cohomology/CutIncidence.lean`
  (:169 at the base) verbatim to `Unused/Lib/Topology/Sheaves/Cohomology/CutIncidence.lean`, with
  the source file's prelude (opens, local instances, universes, namespace) repeated there.
- It had no audit probe in `Lib/AxiomAudit.lean`; the `Unused` file carries its `#check` and
  `#print axioms` lines (`[propext, Classical.choice, Quot.sound]`).
- `Unused.lean` imports the new module.

## Why

`git grep` finds no use of the name outside its own declaration; its companion
`sectionValue_pushTransport_inv` stays live (used in `CutIncidence.lean`).

Full pass receipt: `Center/reports/native/POLISH-2026-11-16b.md`.
