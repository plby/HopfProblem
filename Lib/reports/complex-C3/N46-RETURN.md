# N46: frozen import visibility

Returned to **Stage 5**. Model: GPT-6 (Codex), effort xhigh.
Verified at mathematical head `95024b40`, branch `seat/stage6-complex-C3-6`.
Frozen ledger SHA-256:
`33a44f16799ceb9ecb0168282ef1ba13e39bb803bccc2b2a042d17b3b11bedea`.

The N46 import field contains only:

```lean
import Center.Native.Complex.AnnularComparison
```

That exact import does not expose the N42 translation declarations used by
N46's frozen public types. The first affected public declaration is
`nativeRealCoinvariantEquiv`, whose type contains `TranslationCoinvariants`.
This is an import/visibility mismatch, not a missing supplier implementation
or a mathematical objection.

The exact production-import probe is:

```lean
import Center.Native.Complex.AnnularComparison
#check @ComplexGeometry.AffineMappingTorus
#check @ComplexGeometry.TranslationCoinvariants
#check @ComplexGeometry.latticeDifference
#check @ComplexGeometry.TranslationSection
#check @ComplexGeometry.TranslationLift
#check @ComplexGeometry.translationDefect
#check @ComplexGeometry.translationClass
#check @ComplexGeometry.translation_family_isotopy
```

Through the guarded sixth-seat wrapper, with the required git environment,
this exits **1**, with eight `error(lean.unknownIdentifier)` diagnostics.
The same probe with the following additional import exits **0** and checks
all eight names:

```lean
import Lib.Topology.MappingTorus.TranslationDefect
```

The additional import was used only in a scratch diagnostic. No production
import, frozen record, or supplier module was changed.

N43's frozen import field includes `Lib.Topology.MappingTorus.TranslationDefect`.
The landed `Lib/Geometry/Complex/Cusp/RealGauge.lean` instead imports
`PeriodChart`, `LinearCovariance`, and `Cusp.AffineGauge`. This is consistent
with the recorded 2026-10-26 review's import narrowing, but N46 still relies
on the former transitive visibility. Stage 5 must reconcile the import
contract and independently freeze the correction. A direct N42 import in
N46 is the demonstrated minimal repair; the implementation seat has not
applied it.

N47 directly imports `Center.Native.Complex.BoundaryClass` (N46). N48 directly
imports `Center.Native.Complex.CuspReceipt` (N47). Both are blocked by this
return; no remaining whole boundary is independent. No new hypothesis is
registered, and no mathematical statement is returned to Stages 1–3.

The eleven-output algebraic prefix was separately checked with exit 0 and
permitted axioms. It is preserved verbatim in [N46-PREFIX.md](N46-PREFIX.md).
It constructs the peripheral linear automorphism, proves preservation of the
original lattice, computes the integral relation plane, and identifies its
coinvariant quotient with the first two integer coordinates. It is not a
completed N46 boundary and has no production registration.

Diagnostic evidence in `/home/goblin/seats/stage6-complex-C3-6/scratch/`:

- `N46Visibility.lean` / `.log`: exact frozen import, eight unknown names.
- `N46VisibilityWithSupplier.lean` / `.log`: one supplier import added, exit 0.
- `N46CheckedPrefix.lean` / `.log`: the saved eleven-output prefix, exit 0.
- `N46CheckedPrefixAudit.lean` / `.log`: its eleven permitted axiom sets.
- `N46Prefix.lean`: further uncommitted candidate calculations; incomplete,
  not green, and not a production module. The real-lattice coinvariant
  comparison needs the unavailable N42 types. The coordinate expansion
  still needs its finite-vector simplifications checked.

A fresh agent should first obtain the amended, independently frozen import
contract. Then restore the checked prefix, finish the other fourteen N46
outputs, commit that whole green boundary, continue N47 and N48, and rerun
the comprehensive gates. Preserve all 48 completed boundaries through N45.
