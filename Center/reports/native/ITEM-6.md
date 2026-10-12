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
