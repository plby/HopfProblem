# Unused

Proved declarations that no other declaration of the project uses: neither for Mathlib nor anything else, they just exist.
A declaration gets here by a verbatim move out of `Lib` (statement, proof, docstring, attributes unchanged; at most a visibility modifier), checked by an environment diff that shows module moves only.
A moved declaration keeps its original path behind the prefix `Unused/`: a declaration of `Lib/X/Y.lean` goes to `Unused/Lib/X/Y.lean` (module `Unused.Lib.X.Y`), one of `Center/X/Y.lean` to `Unused/Center/X/Y.lean`, one of `W4W1/X/Y.lean` to `Unused/W4W1/X/Y.lean`.
Material that never existed in a merged tree (declarations developed in a seat's scratch area and archived directly, e.g. the C5 files `RadialField`, `RadialTransport`, `PositiveMetric`, `TruncatedMetric`) is filed under the prefix it would have had (`Unused/Lib/…`).
Modules here may import `Lib` (also `import all` of a `Lib` module for its private helpers) and, for declarations moved out of `Center`, the `Center` module they came from; nothing imports `Unused`.
`Unused` is not a default target: build it with `lake build Unused`; its axiom probes are the in-file `#print axioms` lines of each module.
Each move has a receipt under `Lib/reports/unused/` (moves out of `Center`: in the receipt of the packet that made them dead).
