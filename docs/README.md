# Documents accompanying the formalization

- `textbooks/` — the write-ups of the mathematics, one per packet (`<NAME>_TEXTBOOK.md`), written and independently
  reviewed before the corresponding Lean was written. The paper "The Center Is Cooler, Part I" cites them by file
  stem and paragraph label.

These files were written during the project and keep its working vocabulary (seats, stages, ledgers, gates) and
references to working directories (`~/…`), which are not part of this repository. Some describe a route that was
later simplified: where a write-up and the Lean disagree, the Lean is authoritative.

The checks whose result the paper quotes are run by `scripts/gate.sh` (see its header).
