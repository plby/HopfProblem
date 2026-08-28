import HopfProblem.CuspNormalizationSheafCurvesEndpoints

/-!
# The actual double-curve lifts in the normalization resolution

The component projection restricts to a bijection on each boundary curve.
Its inverse lifts from the actual double curves are holomorphic, are
embeddings, and have exactly the six boundary curves as their ranges.

The source's clockwise ordering is recorded explicitly. Its point `P` is
the upper triple point and `Q` the lower one. The actual toric endpoint table
proves that the restriction difference and the common signs `+,-,+` compose
to zero at both triple points. No boundary bijection, analytic inverse, or
incidence identification is supplied as a hypothesis.
-/
