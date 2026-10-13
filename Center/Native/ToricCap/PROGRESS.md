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

- `CollarParam.lean` (the log-polar parametrisation `param = exp ∘ logParam` of the torus part,
  monodromy `M₀` after one turn, integer translations act by `Λ̄`, the affine isotopy
  `MT(g₀) ≅ MT(M₀)`, the explicit inverse `logInv` so that `param` is open and onto the torus
  part, the injectivity lemma), `Collar.lean` (`collar : MT(g₀) × (0,1) → N₀`, an open embedding
  with image `{t ≠ 0}`, `|t ∘ collar| = r`, closed outer half `{|t| ≥ 1/2}`, complement of the
  open outer half `= {|t| ≤ 1/2}`), `InnerCap.lean` (`{|t| ≤ 1/2}/Λ̄` is compact: the two
  polydiscs of the base charts cover it, by the tropical covering of torus points and density).

## In progress
- Merge of `center/native@8fd49882` (three new `CuspData` fields stating Lemma 2.6:
  `pathConnectedSpace`, `collar_surjective`, `collar_ker`).

## Next
- `Projection.lean` (`N₀ → ℍ/Γ ∪ {cusp}`), `CuspData.lean` (`toricCuspData`), the Lemma 2.6
  fields, receipts `Center/reports/native/CAP-1.md`.

## Blocked
- nothing.
