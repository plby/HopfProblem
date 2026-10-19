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
`Build completed successfully (9109 jobs).` Full-chain checks follow in the final update.
