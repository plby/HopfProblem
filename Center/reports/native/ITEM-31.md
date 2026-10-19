# ITEM-31 — cusp fibre: integral calculations and geometric reductions

Seat: codex (high); model GPT-6 Astra, high reasoning effort. Branch `seat/cusp-fibre`,
worktree `/home/goblin/hopf-cusp-fibre`. One agent, no delegation.

## Status

Lemma 4.4 is **not proved**. The central-fibre cohomology calculation and the construction
of the collapse and Clemens retractions remain open. The following are proved without
new hypotheses:

- `Invariants.lean`: `invariantsEquiv b`, `invariantBasis b`, and `invariants_finrank b`
  identify the full integral fixed lattice of the `b`th exterior power of `T₀` with
  `ℤ^(1,2,4,2,1)`, for `b : Fin 5`. These are target ranks, not ranks of `Hᵇ(W)`.
  The matrices use `Lib`'s `TorusExterior` coordinates; `T₀_eq_inverse_transpose` checks
  the marked contragredient convention. Explicit positive-degree bases are
  `(γ,u)`, `(γu,γδ,uw,γw−uδ)`, `(γuw,γuδ)`, and the volume generator.
- `BranchRows.lean`: the kernels of `A_br` and `B_br` are explicitly `ℤ²` and `ℤ³`;
  their cokernels are explicitly `ℤ` and `ℤ²`. `det_mixedCertificate = 1` and
  `mixedCertificateEquiv` gives the integral inverse of the selected three-column minor.
- `Topology.lean`: `projectionFibreHomeo ℓ : W ≃ₜ Fibre (projectionHom ℓ) cuspPoint`
  for every framing, using the actual cap inclusion; `exists_coordinateFace` covers
  `W` by the six zero-coordinate faces of the two base-cone polydiscs.
- `Divisor.lean`: the chart zero-ray set descends to the threefold and is equivariant
  for deck translations; height zero is exactly nonemptiness of that set. The divisor
  of `(0,0,1)` has a continuous surjection `divisorToCentral : Divisor → W`. This does
  not yet identify that divisor with `Bl₃ℙ²` or establish its normalisation properties.

`Stalk.lean` proves, **under CF1 (`ClemensNeighbourhoods ℓ`)**, that the actual map
`canonicalStalkToFibrePositive (projectionHom ℓ) cuspPoint IntCoeff (Resolution ℓ) n`
is an isomorphism. `cuspStalkEquiv` composes it with sheaf/singular comparison and
`projectionFibreHomeo ℓ` to obtain the actual stalk additively equivalent to
`Cohomology (n+1)` of `W`. This is valid for every positive degree and framing, conditional
on CF1; CF1 has not been constructed at zero framing.

## Paper comparison

Read `/home/goblin/S6-three-steps-V8.tex` directly: Lemma 4.4 at 1133, the exported cusp
theorem at 1827, and its proof from 1979 through its final local-sheaf identification.

| Paper step | Lean status |
| --- | --- |
| Fan strata and toric normalisation | Zero rays, coordinate-face cover, marked divisor surjection proved; normalisation geometry open |
| Moment collapse and good CW pairs | Open |
| Branch resolution and incidence spectral sequence | Open |
| Integer branch rows | Kernels/cokernels proved, including integral torsion-freeness |
| Source ranks and geometric homology basis | Open; no inference from target ranks |
| Mixed-cycle selected determinant | Integer certificate and its inverse proved; geometric identification open |
| Full monodromy invariant lattices | Explicit integral bases proved in all five degrees |
| Higher generators by cup products | Open for the actual collapse |
| Stalk by compatible tube retractions | Canonical stalk theorem proved from CF1; retractions open |

The missing generic relative/CW and branch-resolution machinery was checked against
`Lib` (including `CellAttachment`, Mayer–Vietoris, and UCT). Existing cell-attachment
material does not supply the paper's branch-to-singular comparison.

## Register and checks

The local register is `Center/Native/CuspFibre/PLACEHOLDERS.md`, including mathematical
inhabitation notes and estimates. The owner's `Placeholders.lean`, `PLACEHOLDERS.md`,
and `PROGRESS.md` were not edited. Existing lines of `Center.lean` and the audit are
unchanged; new imports extend their import blocks and new probes extend the audit.
No `Lib` or `Hopf` file was changed.

First guarded check: `build Center Center.Proof.AxiomAudit` →
`Build completed successfully (9109 jobs).` 386 probes, all standard; no `sorryAx`.
First commit: `3e550d8b`. Full-chain checks follow in the final update.

## Degree-two specialization reduction

`Specialization.lean` additionally defines the full four-by-six marked collapse matrix
and an integral section. Its dual `collapseDualEquiv : ℤ⁴ ≃+ Invariants 2` is an
unconditional integer calculation; the pairing identity is proved.

Under **CF2 (`DegreeTwoCollapse`)**, which supplies an actual continuous collapse,
the geometric `H₂(W)` coordinates, projectivity of `H₁(W)`, and the mixed-cycle formula,
natural UCT gives:

```
cuspSpecializationTwo (D : DegreeTwoCollapse) : Cohomology 2 ≃+ Invariants 2
```

`cuspSpecializationTwo_eq_pullback` proves that its underlying vector is
`dualCoords coordinateTorusH2Coordinates
  (torusCohomologyDual 1 (collapsePullbackTwo D m))`.
Thus the conditional isomorphism is the actual pullback of the displayed continuous map,
not an arbitrary rank comparison. Actual pullback is injective and reaches every
integral invariant; `centralBasisTwo`, `cohomologyTwo_free`, and `cohomologyTwo_finrank`
give its source basis and rank four **conditional on CF2**.

CF2's rank-four homology basis and mixed-cycle formula have not been obtained for the
concrete geometry. There is no unconditional `cuspSpecialization b`, and no complete
five-degree specialization theorem even conditional on these two structures. CF1 and
CF2 are not yet connected by the nearby-restriction compatibility required by the
sheaf assembly. Their exact statements, expected inhabitants, estimates, and marking
issue are in the local register.

## Full validation of the degree-two reduction

All Lake commands used `/home/goblin/seats/cusp-fibre/lake.sh` with the required git
environment triple. The package-checkout guard did not report any change.

- `build Lib Shared Center Center.Proof.AxiomAudit W4W1`:
  `Build completed successfully (9722 jobs).` 399 Center probes, each within
  `[propext, Classical.choice, Quot.sound]`; no `sorryAx`.
- `build Solution S6Shortcuts S6 Challenge`:
  `Build completed successfully (9483 jobs).`
- `build Lib.AxiomAudit Shared.Proof.AxiomAudit`:
  `Build completed successfully (9445 jobs).` 4135 probes, all standard; no `sorryAx`.
- `python3 scripts/lib_stock_census.py --check`: `ratchet PASS: 38 <= baseline 1648`.
- Isolation greps for Lib, Shared, and Center: empty. Forbidden-declaration grep in the
  six new Lean modules: empty. `git diff --check`: empty.
- `env lean --run scripts/closure_count.lean W4W1.NativeCircuit
  Center.Native.mathoverflow_1973_of_native Hopf`:
  `closure of Center.Native.mathoverflow_1973_of_native: 108600 constants, 0 from modules with prefix Hopf`.

Code commits: `3e550d8b` and `e7c3f06e`. The final receipt commit changes documentation only.
Final per-commit `build Center Center.Proof.AxiomAudit`:
`Build completed successfully (9110 jobs).`
The worktree retains the pre-existing untracked `SEAT.md`; it was not committed.

Stopped on the registered CF1/CF2 geometric inputs and the remaining degrees. No owner
decision is required to interpret the reductions, and no package change or approval
rejection occurred. The full Lemma 4.4, its five source ranks, and its cusp local-sheaf
identification remain open.
