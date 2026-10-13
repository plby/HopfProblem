# Center/Native/ToricCap — progress (seat Claude Fable 5.1, branch `center/cap`, worktree `/home/goblin/hopf-cap`)

Base: `center/native@ceab7edb`, merged `center/native@8fd49882` (the Lemma 2.6 fields).  Goal: the
toric cusp cap `N₀` and `toricCuspData : CuspData R` (placeholder P3b of
`Center/Native/PLACEHOLDERS.md`; analysis in `Center/reports/native/ITEM-22.md`).  Receipt:
`Center/reports/native/CAP-1.md`.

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
  `f(s) = -s c₀ - (s(s-1)/2)(M₀ - I)c₀` (the pattern of the paper's framing shear); the exchange
  `-B₀` is used so that one turn of `t` is `M₀` in the convention `(x, s) ∼ (M₀ x, s + 1)`.
- `π₁(Y_{<1}) = 0` by `Lib`'s open-cover criterion (star-shaped charts, common torus base point,
  path-connected overlaps); `π₁(N₀) ≅ Λ̄ᵐᵒᵖ` by the quotient covering; the collar on `π₁` is the
  exchange of the bar character by covering naturality.

## Done (all proved; sub-register empty)
- `Fan.lean`, `Charts.lean`, `Threefold.lean` (`78fa8023`): the fan, the charts, `Y` Hausdorff,
  locally compact, second countable, the height, the dense torus.
- `Action.lean` (`ea18607d`): the `Λ̄`-action, the tube, proper discontinuity, `N₀` Hausdorff and
  second countable.
- `CollarParam.lean`, `Collar.lean`, `InnerCap.lean` (`0301497e`): the collar is an open embedding
  with image `{t ≠ 0}`, closed outer half, compact inner cap.
- Merge of `center/native@8fd49882` (`1fa88f13`).
- `Projection.lean`, `Freeness.lean`, `SimplyConnected.lean`, `FundamentalGroup.lean`,
  `CuspData.lean` (this commit): the projection to `ℍ/Γ ∪ {cusp}`, freeness and the quotient
  covering, `π₁(Y_{<1}) = 0`, Lemma 2.6 (`collar_surjective`, `collar_ker`), and
  **`toricCuspData R hR : CuspData`** for every `R ≥ 1/2`.

## In progress
- nothing.

## Next (owner's choice)
- The smooth structure of `N₀` (towards P4): charts `ℂ³` with monomial transitions, quotient by the
  free properly discontinuous `Λ̄` (`Lib`'s `CoveringQuotient.chartedSpace`).
- The central fibre (the degree-six toric surface with opposite boundary curves identified) and
  the cusp specialisation `H^b(W) ≅ (∧^b V)^{T₀}` of ITEM-23, if P9 needs it.

## Blocked
- nothing.
