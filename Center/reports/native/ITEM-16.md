# Item 16 — the compactified base `ℍ/Γ ∪ {cusp}` and the Leray page of `X_ℓ → ℍ/Γ ∪ {cusp}` (round 5, steps (2)–(3))

Seat: Claude Fable 5.1 (model ID `claude-fable-5-1`).  Branch `center/native`, base of the item `dc782fed`.

## What was built

`Center/Native/BaseCuspEnd.lean` (new, fully proved; P3a an explicit hypothesis where used):

* `mtProj : MT(g₀) → ℝ/ℤ`, the circle direction of the mapping torus (well defined because the
  gluing map adds `1` to `s`, `glueHomeo_zpow_snd`), continuous; `mtProj_cuspShear`: the framing
  shear covers the identity of the circle.
* `horoBaseCoord R : B_R ≃ₜ ℝ × (0,1)` (horocyclic coordinates on the horoball of the base) and
  `horoPoint_add_int`: shifting `s` by `k` is the action of `a₀^k`.
* `baseCuspEnd R : (ℝ/ℤ) × (0,1) → ℍ/Γ`, `(s, t) ↦ [horoPoint s t]`, descended along the open
  quotient `ℝ × (0,1) → (ℝ/ℤ) × (0,1)`: continuous, open, and **injective under P3a**
  (`baseCuspEnd_injective`: a `γ` carrying one horoball point to another is `a₀^k`, which shifts `s`
  by `k`), hence an open embedding (`baseCuspEnd_isOpenEmbedding`).
* `baseProjection_cuspEnd`: the cusp end of `X°` lies over the cusp end of the base,
  `baseProjection ∘ cuspEnd R = baseCuspEnd R ∘ (mtProj × id)`.

`Center/Native/ClosedCenterGluing.lean`: `CompactBase := OnePoint BaseOrbifold` (the one-point
compactification `ℍ/Γ ∪ {cusp}`, compact), `cuspPoint`; `CuspCapData` gains `baseEnd` with
`baseProjection_cuspEnd` and `baseEnd_shear` (proved for the horoball quotient in
`CuspData.toCuspCapData`), and the cap projection `capProjection : Cap → CompactBase` (continuous,
equal to the base cusp end on the collar) — a new part of P3b, also a field of `CuspData`.
`CuspCapData.projection ℓ : X_ℓ → CompactBase` is defined by gluing the base projection of `X°` with
the cap projection (they agree on the overlap because the shear covers the identity of the base),
and is continuous (`continuous_projection`); it is onto `ℍ/Γ` (`projection_coe_surjective`).

`Center/Native/LerayPage.lean` (new): for every `ℓ`, `projectionHom ℓ : TopCat.of X_ℓ ⟶ TopCat.of
CompactBase`, the constant integral sheaf, Mathlib's injective resolution, and `Lib`'s resolution
Postnikov spectral sequence `spectralSequence ℓ`; `PageTwoTerm ℓ a b` (page two), `lowerD₂ ℓ i`
(the literal `d₂ : E₂^{0,i+1} → E₂^{2,i}`), `pageTwoTermEquivLeray` (page two = the Leray terms
`Hᵃ(ℍ/Γ ∪ {cusp}, Rᵇ(projection ℓ)_* ℤ)`), the `Packaging ℓ` structure (rank-one coordinates on the
six outer groups, vanishing of the two middle groups) and `Packaging.page : ThreeColumnPage.Data ℤ`
whose entries and differentials are the literal page-two objects.  This is the native, every-`ℓ`
analogue of `W4W1/CenterPageEntrance.lean` and `W4W1/CenterLowerPage.lean`.

`Center/Native/Placeholders.lean`: the field `page : ℤ → Data` (P9 as free data) is replaced by
`packaging : ∀ ℓ, cusp.toCuspCapData.Packaging ℓ`; `Placeholders.page ℓ := (packaging ℓ).page` and
`Placeholders.projection ℓ`; P10 (`lowerTransfer_iff`) is now a statement about the literal Leray
page.  `W4W1/NativeCircuit.lean` is unchanged (it reads `P.page`).

## Old and new forms

Old P9: `page : ℤ → ThreeColumnPage.Data ℤ`, an arbitrary three-column page per `ℓ` (nothing tied it
to `X_ℓ`).  New P9: the packaging of page two of the Leray spectral sequence of the actual continuous
map `projection ℓ : X_ℓ → OnePoint (ℍ/Γ)`; the identification of the base with `S²` (the fundamental
domain) is part of its mathematical content and is not a separate hypothesis (nothing would consume
it yet).

## Check lines

`lake build Center Center.Proof.AxiomAudit W4W1` (guarded wrapper) → `Build completed successfully (9599 jobs)`;
183 probes, all standard, no `sorryAx`.
`closure_count W4W1.NativeCircuit Center.Native.mathoverflow_1973_of_native Hopf` → `98855 constants, 0 from modules with prefix Hopf`.
`scripts/lib_stock_census.py --check` → `ratchet PASS: 38 <= baseline 1648`.  Isolation greps empty.
