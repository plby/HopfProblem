# Six-dimensional Morse-cancellation recognition

The Morse-cancellation theory of the six-dimensional recognition argument (Smale 1961, Theorem A:
a simply connected closed six-manifold with the homology of the six-sphere is homeomorphic to it),
promoted from `Shared/Proof/` on 2026-10-14 (owner's decision: material used by both proofs is
library stock).  Declarations verbatim; every statement is pinned to dimension six or to the
indices `2`, `3` of the argument.

* `MinimalSystem` — the round six-sphere: simply connected, homology vanishing;
* `SurgeryHomology` — the upper level of a surgery window;
* `BeltCancellation` — lower transport and the radial parameter chart;
* `Rearrangement/MiddleLevel`, `Rearrangement/SheetArc` — the middle level and sheet arcs;
* `CutTransport` — cut transport for adapted windows, the Whitney-trick sheet passage;
* `MiddleBlocks` — middle blocks of adapted windows;
* `OrderedCancellation/MiddleIndexBlocks` — the index-2 prefix / index-3 block decomposition;
* `SurgeryCollapse/BeltIntersections`, `MiddleFamilies`, `MiddlePresentation`, `OuterIndexMinimal` —
  the belt intersections, the families of attaching two-spheres, the presentation of `H₂`, the
  outer-index-minimal system;
* `MorseCancellation` — the cancellation endgame (the former Morse part of `Hopf/Recognition.lean`).

The `Fin 7` endgame `Shared/Proof/Recognition/SixSphere.lean` consumes this tree.
