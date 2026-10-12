# Item 6 — the native projection to the base orbifold (P9, first half)

Seat: Claude Fable 5.1 (model ID `claude-fable-5-1`).  Branch `center/native`, base of the item `a963948d`.

`Center/Native/BaseProjection.lean` (all proved, any rank): `BaseOrbifold := ℍ/Γ` with the quotient
topology, `baseMk` continuous, open, surjective; **`LatticeData.baseProjection : D.OpenCenter → BaseOrbifold`**
descending `Prod.fst` (well defined because every deck transformation is an affine lift, item 5),
continuous and surjective, with `baseProjection ∘ openCenterMk = baseMk ∘ fst`; the fibre description
`exists_stabilizer_of_openCenterMk_eq`: two points `(h, x)`, `(h, y)` identified in `X°` have
`[x] = torusAction g [y]` for some `g` in the stabiliser of `h` — the fibre over `[h]` is
`Tⁿ / Stab_Γ(h)` (the torus over a regular point, `Tⁿ/⟨g_i⟩ = S_i` over a cone point).

What remains of P9: the compactified base `S² = ℍ/Γ ∪ {cusp}` and the extension of the projection
over the cusp cap (both inside P3), then the Leray page of that map with the
`Lib.CategoryTheory.Sites.Leray` machinery (`higherDirectImageSheaf`, `E₂`, as
`W4W1/CenterPageEntrance.lean` does for the old carrier) for every `ℓ`.

Check lines: `lake build Center Center.Proof.AxiomAudit` → `Build completed successfully (8883 jobs).`;
5 probes added, all standard.

# Item 6b — proper discontinuity of the deck group from the base (P2 → P2′)

`Center/Native/DeckGroupProper.lean` (all proved, any rank): `BaseDiscreteness` (P2′: `Γ` acts
properly discontinuously and faithfully on `ℍ`); `exists_int_of_toTorus_eq` (two real vectors with the
same image in the torus differ by an integer vector); `finite_coset_inter_of_isBounded` (a coset of
`ℤⁿ` meets a bounded set in finitely many points, through the sup norm); two affine lifts of the same
`g` differ by a lattice translation; an affine lift is determined by `(g, c)`, and `g` by the lift under
faithfulness; **`LatticeData.properlyDiscontinuousSMul_of_base`**: for compact `K, L ⊆ ℍ × ℝⁿ` the deck
transformations with `e K ∩ L ≠ ∅` inject into `Γ × ℝⁿ` with image in the finite set
`⋃_{g ∈ S} {g} × ((c₀(g) + ℤⁿ) ∩ (L₂ - A_g K₂))`, `S` the finite set of `g` with `g K₁ ∩ L₁ ≠ ∅`;
`OpenCenterHypotheses.ofBaseStatements`.  `Placeholders` carries `baseDiscreteness : BaseDiscreteness`
instead of proper discontinuity of the deck group; register updated (P2 → P2′).

After items 5 and 6b the two open-center placeholders are statements about `Δ(3,4,∞)` on `ℍ` only
(`BaseFixedPointConjugate`, `BaseDiscreteness`); the whole fibre side of the open center is proved.

Check lines: `lake build Center Center.Proof.AxiomAudit W4W1` → `Build completed successfully (9586 jobs).`;
112 probes, all standard (102 full, 8 `[propext, Quot.sound]`, 2 `[propext]`); the native theorems standard.
