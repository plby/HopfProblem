# Cusp fibre hypotheses

The results in this directory do not discharge Lemma 4.4 or the cusp part of `sections`.
No unconditional specialization or central-fibre cohomology ranks are asserted.

## CF1 — Clemens neighbourhoods

Lean statement: `ClemensNeighbourhoods ℓ` in `Stalk.lean` has two fields:

- `fibre_locallyContractible`: local contractibility of the literal fibre of
  `toricCuspCap.projectionHom ℓ` over `cuspPoint`.
- `cofinal`: every open neighbourhood `U` of `cuspPoint` contains an open neighbourhood
  `V` and a homotopy equivalence `f⁻¹(V) ≃ₕ f⁻¹({cuspPoint})` whose inverse continuous map
  equals the actual fibre inclusion into `f⁻¹(V)`.

Consumed by `cofinalEvaluation_bijective`, `cuspStalkToFibre_isIso`, and `cuspStalkEquiv`.
The latter identifies the actual higher-direct-image stalk with **singular** cohomology
of `W`, in every positive degree, using the proved `projectionFibreHomeo ℓ`.

Inhabitation: expected from the compatible moment/Clemens retractions on small cusp
tubes, together with the normal-crossing local charts of the central fibre. No inhabitant
is constructed, even at `ℓ = 0`. A homotopy equivalence with an arbitrary inverse does not
suffice: the inverse must be the displayed inclusion. Size estimate: several days to a
seat-week for the geometric construction, compatibility, and cofinality.

## Remaining geometric constructions

These are not silently assumed by the unconditional algebra/topology theorems:

- Identify the marked divisor `Divisor` with the degree-six toric del Pezzo surface;
  prove the opposite-boundary identifications and normalisation properties of
  `divisorToCentral`. The continuous surjection alone does not establish these properties.
- Construct the marked collapse `Torus 4 → W` and prove its fan-stratum description,
  the CW-pair quotient comparison, and the mixed-cycle formula.
- Construct the branch resolution and compare its cohomology with singular cohomology
  of the actual `W`. The proved row kernels and cokernels do not establish the ranks of
  `Hᵇ(W)` without that comparison and the filtration argument.
- Supply product naturality and the marked degree-one calculation to extend degree-two
  specialization to degrees zero, one, three, and four.

Expected objects: the divisor of the ray `(0,0,1)` in the already constructed periodic
fan threefold, the hexagonal moment collapse, and its finite branch diagram. Estimates:
several seat-weeks jointly, including the missing generic relative/CW and branch-complex
cohomology material. These estimates are not impossibility claims.

## CF2 — degree-two geometric collapse data

Lean statement: `DegreeTwoCollapse` in `Specialization.lean` contains:

- `collapse : C(Torus 4, W)`, an actual continuous map to the concrete central fibre.
- `homologyCoordinates : SingularHomology W 2 ≃ₗ[ℤ] (Fin 4 → ℤ)`.
- `firstHomology_projective : Module.Projective ℤ (SingularHomology W 1)`.
- `collapse_formula`: for every torus homology class `a`, its image in the displayed
  coordinates is `collapseHomologyTwo (coordinateTorusH2Coordinates a)`, where
  `collapseHomologyTwo x = (x₀, −x₂, −x₁−x₂+x₃+x₄, x₃)`.

Consumed by `centralCohomologyDualTwo`, `cuspSpecializationTwo`, its theorem identifying
it with actual pullback, and the ensuing injectivity, full invariant-image, basis,
freeness, and rank-four theorems. No inhabitant is constructed. In particular the
homology-coordinate field assumes the rank-four geometric basis; the conditional
cohomology-rank theorem does not discharge the branch calculation.

Inhabitation: expected from the marked moment collapse and the homology basis
`(z_B,[C₁],[C₂],[C₃])`, with the torus exterior coordinates
`(γu,γw,γδ,uw,uδ,wδ)`. For `B₀γ = −δ` and `B₀u = w`, the mixed-cycle formula gives
the displayed four-by-six matrix. The degree-six surface branch calculation and
the relative pair argument must construct the coordinates; UCT in the paper gives
free `H₁(W)`, hence projectivity. CAP-1's exchange/sign convention must be reconciled
with this marking when constructing `collapse`; no compatibility with the nearby
specialization or the retractions in CF1 is presently proved. Estimate: several
seat-weeks, overlapping the geometric constructions above.

CF1 and CF2 are **independent inputs** in the current code. The remaining identification
of collapse pullback with the nearby restriction of the higher-direct-image sheaf is
also required for the `sections` assembly. Neither conditional theorem asserts it.
