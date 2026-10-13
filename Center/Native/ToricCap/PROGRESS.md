# Center/Native/ToricCap — progress (seat Claude Fable 5.1, branch `center/cap`, worktree `/home/goblin/hopf-cap`)

Base: `center/native@ceab7edb`.  Goal: the toric cusp cap `N₀` and `toricCuspData : CuspData R`
(placeholder P3b of `Center/Native/PLACEHOLDERS.md`; analysis in `Center/reports/native/ITEM-22.md`).

## Design (fixed in this seat)
- `Y` is built from its affine charts: `Y = (Tri × ℂ³)/~`, `Tri = ℤ × ℤ × Bool` the triangles
  `up(a,b)`, `down(a,b)` of the periodic `A₂` triangulation, `~` the kernel of the complete invariant
  `chartInv = (zero rays, character values m ↦ ∏ᵢ xᵢ^{⟨m,vᵢ⟩})`; the transition lemma
  `chartInv_eq_iff` identifies `~` with the monomial transition maps on their domains.
- Hausdorffness of `Y`: the gluing relation is closed, cut out by polynomial equations (transition
  identities with denominators cleared, and `χ^{-m}(x)χ^{m}(x') = 1` for a separating character `m`
  of the two triangles, `exists_separating`).
- The cap is `N₀ = Y_{<1}/Λ̄` (no `ε`: the action is free and properly discontinuous on `|t| < 1`);
  the collar coordinate is `r = |t|`, the circle coordinate `s = arg t / 2π`.
- The collar `MT(g₀) × (0,1) → N₀` is the log-polar parametrisation of the torus part composed with
  the affine isotopy `MT(g₀) ≅ MT(M₀)`, `(x, s) ↦ (x + f(s), s)`,
  `f(s) = -s c₀ - (s(s-1)/2)(M₀ - I)c₀` (the pattern of the paper's framing shear).

## Done
- `Fan.lean` (the fan: rays, dual bases, unimodularity, the translation action of `ℤ²`, the
  separation lemma), `Charts.lean` (chart invariants, transition maps, the transition lemma,
  continuity on the domain), `Threefold.lean` (`Y`, open quotient map, charts are open embeddings,
  `T2Space`, `LocallyCompactSpace`, `SecondCountableTopology`, the height map, the dense torus).

- `Action.lean` (the `Λ̄`-action on `Y` by chart translation, its twist on the torus, the tube
  `Y_{<1}`, proper discontinuity by the tropical estimate `deck_bound`, `N₀ = Y_{<1}/Λ̄` Hausdorff
  and second countable, the height `capHeight`).

## In progress
- `Collar.lean` (the collar open embedding, image = torus part, closed outer half).

## Next
- `InnerCap.lean` (compactness of `{|t| ≤ 1/2}/Λ̄`), `Projection.lean` (`N₀ → ℍ/Γ ∪ {cusp}`),
  `CuspData.lean` (`toricCuspData`), receipts `Center/reports/native/CAP-1.md`.

## Blocked
- nothing.
