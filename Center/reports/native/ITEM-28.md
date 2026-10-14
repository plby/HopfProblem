# Item 28 — the stalk formula of `X_ℓ → S²` over the regular locus (P9, step (i), parts 1–2); the homology and orientation items assessed (round 11)

Seat: Claude Fable 5.1 (model ID `claude-fable-5-1`).  Branch `center/native`, worktree
`/home/goblin/hopf-center`, base of the item `64da09a2` (the promotions receipt).  The other seat
works on `center/uct` (`Ext` half of the universal coefficient theorem, `notTransfer` for `ℓ ≠ 0`);
nothing here touches its files.  Lines added to `Center.lean` and `Center/Proof/AxiomAudit.lean`
are appended at the end.

## What was asked, and the order chosen

The brief: the remaining receipts at `ℓ = 0` — P9 `sections` (the three left-edge coordinates
`E₂^{0,b}(X_0) ≅ ℤ`, `b = 1, 2, 3`, split in `ITEM-23.md`/`ITEM-26.md` into (i) the stalk formula
over the regular locus and the local system `∧ᵇV`, (ii) no extra sections at the three special
points, (iii) extension of the generators) and P7/P8 `homology`; take them in the order that retires
register rows soonest.  No row retires in one session: `sections` needs all of (i)–(iii) (the
register estimated about two seat-weeks each), `homology` needs Poincaré duality or a Mayer–Vietoris
computation of `H_*(X_0)` that `Lib` does not have (see §Homology below).  The seat therefore built
the first two parts of (i), which every later piece of the left edge rests on, as fully proved
modules, and registers the rest precisely (§Register).

## What was built (all proved; no placeholder added or changed)

### `Center/Native/RegularLocus.lean` — the regular locus and the local triviality of `X° → ℍ/Γ`

* `regularLocus ⊆ ℍ`: the points with trivial stabiliser in `Γ`; **open** (`isOpen_regularLocus`)
  and `Γ`-invariant.  `IsFreeOpen U`: an open `U` with `gU ∩ U = ∅` for all `g ≠ 1`; a free open
  lies in the regular locus, open subsets of free opens are free, and every neighbourhood of a
  regular point contains a free open neighbourhood (`exists_isFreeOpen_subset`, from Mathlib's
  `ProperlyDiscontinuousSMul.exists_nhds_disjoint_image` and the discreteness of `Γ`,
  `Center/Native/BaseDiscrete.lean`).
* The regular base `B° = baseMk '' ℍ°` (open) and the principal cover: `regularMk : ℍ° → B°` is a
  quotient covering map with group `Γ` (`isQuotientCoveringMap_regularMk`) — the object `Lib`'s
  `PrincipalCoverLocalSystem` takes.
* The local trivialisation over a free open `U`: `localTriv U : U × T⁴ → X°`, `(u, [x]) ↦ [(u, x)]`
  (descended through `ℝ⁴ → T⁴`, which is an open surjection), continuous, open, with
  `baseProjection ∘ localTriv = baseMk ∘ fst`, **injective** (a deck transformation identifying two
  points over `U` lies over a `g ∈ Γ` with `gU ∩ U ≠ ∅`, so `g = 1`, and the affine lifts of `1` are
  the integer translations), with image **exactly** `baseProjection⁻¹(baseMk '' U)` (every `g ∈ Γ`
  lifts to the deck group, `Center/Native/CompactCore.lean`), hence
  `localTrivHomeo hU : U × T⁴ ≃ₜ baseProjection ⁻¹' (baseMk '' U)`; the slice `{u} × T⁴` is the fibre
  over `baseMk u` (`localTriv_image_slice`).

### `Center/Native/RegularFibre.lean` — the same in `X_ℓ`, and the torus

* `ℝ⁴ → T⁴` is a local homeomorphism (injective on unit cubes), so **`T⁴` is strongly locally
  contractible** (`torus_stronglyLocallyContractibleSpace`); `ℍ` likewise (open in `ℂ`); `X_ℓ` is
  Hausdorff as an instance (`toricClosed_t2Space`).
* A point of `X_ℓ` whose projection is a point of `ℍ/Γ` (not the cusp point) lies in `X°`
  (`mem_range_inclusion_of_toricProjection_eq_coe`: a cap point with such a projection has nonzero
  height, so it is in the collar, `Center/Native/ToricCap/CentralFibre.lean`).  Hence, for every
  framing `ℓ` and free open `U`: `closedLocalTrivHomeo ℓ hU : U × T⁴ ≃ₜ projection ℓ ⁻¹' (baseMk '' U)`
  over the base, and the fibre over a regular point `[u]` is the torus,
  `regularFibreHomeo ℓ hU u : T⁴ ≃ₜ projection ℓ ⁻¹' {[u]}` (`x ↦ [(u, x)]`; a continuous bijection
  from a compact space to a Hausdorff one).

### `Center/Native/RegularStalk.lean` — the stalk formula

* Euclidean discs `disc z r ⊆ ℍ`: open, a basis of neighbourhoods, **contractible** for
  `r ≤ im z` (the image in `ℂ` is the convex ball); the projection `S × X → X` from a contractible
  factor is a homotopy equivalence with inverse the slice at a point (`productHomotopyEquiv`;
  `Lib`'s `basedProductHomotopyEquiv` carries unused compactness hypotheses, so it is restated).
* `cofinalEvaluation_bijective`: for a regular point `[z]` and every neighbourhood `U ∋ [z]` in
  `S²` there is a smaller neighbourhood `V` — the image of a free contractible disc `U₁ ∋ z` — on
  which the restriction `Hᵇ(f⁻¹V; ℤ) → Hᵇ(f⁻¹[z]; ℤ)` (Ext-defined constant-sheaf cohomology,
  `b ≥ 1`) is bijective: `f⁻¹V ≅ U₁ × T⁴`, the fibre inclusion is the inverse of the homotopy
  equivalence `U₁ × T⁴ ≃ₕ T⁴`, singular cohomology is homotopy invariant, and the sheaf–singular
  comparison applies on the strongly locally contractible metrizable spaces `f⁻¹V` and `T⁴`
  (`Lib/Topology/Sheaves/SingularCochainSheaf/Pullback/FiniteClosedPositive.lean`,
  `Lib/CategoryTheory/Sites/Leray/FibreStalkEvaluation/ConstantEvaluationBijective.lean`).
* **`regularStalkToFibre_isIso ℓ hz n`**: the canonical map
  `(R^{n+1}(projection ℓ)_* ℤ)_{[z]} → H^{n+1}(f⁻¹[z]; ℤ)` of `Lib`'s `canonicalStalkToFibrePositive`
  is an isomorphism, by the cofinal criterion
  (`Lib/CategoryTheory/Sites/Leray/FibreStalkEvaluation/CofinalCriterion.lean`, Godement II.4.11).
  This is for every framing `ℓ` and every `n`; the resolution is the one of `LerayPage.lean`
  (`toricCuspCap.Resolution ℓ`), so the stalk is literally that of the sheaf whose cohomology is the
  page's `E₂`.

This is the native form of the old carrier's `W4W1/CenterRegularLocalProductZero`,
`CenterRegularOpenBallZero`, `CenterRegularCompactBallZero`, `CenterZeroOpenBallHomotopyEquiv`,
`CenterRegularPositiveCofinalEvaluation` (about 900 lines there; here 3 modules, 650 lines, and the
old carrier's compact-ball sandwich is unnecessary because `Lib`'s criterion takes open
neighbourhoods directly).

## What (i) still needs (part 3), stated precisely

With `p = regularMk : ℍ° → B°` and `M := H^b(T⁴; ℤ)` (Ext-defined, through `regularFibreHomeo`),
`Lib`'s `PrincipalCoverLocalSystem.StalkComparisonData p hp F` for
`F := (R^b f_* ℤ)|_{B°}` (open restriction, `Lib/Topology/Sheaves/OpenRestriction*.lean`) asks for

1. `stalkMap z : F_{[z]} → M` for every `z ∈ ℍ°`: the stalk-to-fibre isomorphism of this item
   composed with `(regularFibreHomeo ℓ hU ⟨z, _⟩)^*` (independent of the free open `U`: the fibre
   map is `x ↦ [(z, x)]`), after the open-restriction stalk compatibility
   (`Lib/Topology/Sheaves/OpenRestrictionStalk.lean`);
2. `section_equivariant`: `stalkMap (g • z) = g • stalkMap z` on germs, with `Γ` acting on `M` by
   the contragredient of the torus action (`torusAction`, `DeckGroupStructure.lean`).  **The
   geometric input is built** (`RegularFibre.lean`, third commit): the fibre map
   `fibreAt ℓ z : T⁴ → X_ℓ`, `x ↦ [(z, x)]` (the slice of every trivialisation through `z`,
   `closedLocalTriv_eq_fibreAt`, `regularFibreHomeo_apply_val'`), injective at regular points, and
   **`fibreAt_smul : fibreAt (g • z) (torusAction g x) = fibreAt z x`** — the identifications at `z`
   and `g z` differ by `torusAction g`.  What remains is the cohomological reading (pullback along
   `torusAction g` on `Hᵇ(T⁴)` and its compatibility with the stalk-to-fibre map);
3. `section_isLocallyConstant`: on a product chart `U₁ × T⁴` the fibre inclusions at nearby base
   points are homotopic through the product, so the germwise values agree — the content of the old
   `W4W1/CenterRegularHigherLocalConstancy.lean` and `CenterRegularHigherProductConstancy.lean`
   (about 570 lines), to be redone natively on `closedLocalTrivHomeo`.

Then `hom_isIso` (every `stalkMap` is an isomorphism, by `regularStalkToFibre_isIso`) identifies
`F` with the local system, and `globalSectionsEquivInvariantCoefficients` gives
`Γ(B°, R^b f_* ℤ) ≃ M^Γ`.  Finally `M = H^b(T⁴; ℤ) ≅ ∧^b ℤ⁴` **equivariantly** (the action of an
integer matrix on `H_b(T⁴)` is its `b`-th exterior power in the coordinate basis): `Lib` has the
coordinate basis of `H_b((S¹)^r)` (`Lib/AlgebraicTopology/SingularHomology/Torus.lean`,
`TorusCoordinates.lean`) but the exterior-power formula for the action lives only in the frozen old
proof (`Hopf/Proof/LCP/Specialization.lean`, `coordinateTorusH2ExteriorEquiv_matrix`,
`coordinateTorusH3ExteriorEquiv_matrix`, tied to the old period family); its generic form is a
`Lib` candidate (owner's decision), after which `wedge2_invariant_iff`/`wedge3_invariant_iff`
(`LatticeTableHigher.lean`) and `invariant_iff` (`LatticeTable.lean`) compute `M^Γ = ℤq`, `ℤγuw`,
`ℤγ`.  Estimate for part 3: one seat-week as the register said, plus the `Lib` promotion.

## Homology (P7, P8) and orientability: assessed, not built

* **Direction.**  `LowerPage.lean` derives the page (all three lower `d₂` bijective, middle groups
  zero) *from* `Hⁿ(X_0; ℤ) = 0`, `1 ≤ n ≤ 4`, which `ZeroCohomology.lean` derives from P7.  The
  converse — `Hⁿ(X_0) = 0` from the page — needs the three `d₂` to be known bijective first, i.e.
  Props. 4.8–4.9 at `ℓ = 0` (`d₂ = ×p` with `p = -1`), the multiplicative/clutching computation
  registered as research-level under P10.  So **nothing of P7 follows from the left-edge
  coordinates**; the receipt stays honest: forward (P7 ⇒ page) is what is built, backward is not
  available.  Alternative routes for `H_k(X_0) = 0`, `2 ≤ k ≤ 5`: Mayer–Vietoris on
  `X_0 = X° ∪ N₀` with `H_*(X°) = H_*(Γ̃)` (Hochschild–Serre for `Λ → Γ̃ → Γ`) and `H_*(N₀)`,
  `H_*(MT(g₀))` — several seat-weeks, none of the pieces in `Lib`.
* **P8, `H₆(X_0) ≅ ℤ`.**  `Lib` has no orientation theory of topological or smooth manifolds, no
  fundamental class and no Poincaré duality (grep: nothing under `Lib/AlgebraicTopology`,
  `Lib/Geometry/Manifold` beyond the Morse sphere-orientation lemmas); Mathlib has none either (its
  `ChartedSpace` docstring mentions orientable manifolds as an example of a groupoid, nothing is
  defined).  The old carrier's `H₆` came from the old proof's cell computation
  (`Hopf/Proof/LCP/IntegralHomology.lean`, frozen).  Registered unchanged.
* **Orientability of `X_0`.**  Without a definition in Mathlib or `Lib` there is nothing to state; a
  definition (an atlas with orientation-preserving transitions, or `H_6(X_0, X_0 - x) ≅ ℤ`
  coherently) would be new `Lib` material with no consumer until P8 is attacked through duality.
  Not built; the natural statement once a definition exists: `X°` is oriented by `ℍ × ℝ⁴ ⊆ ℂ³`
  (the deck group acts by orientation-preserving affine maps: `det A_g = ±1` has to be checked
  against the base orientation), `N₀` by its complex structure, and the gluing transition is the
  holomorphic-after-isotopy `collar ∘ cuspEnd⁻¹`.

## Register

`Placeholders` unchanged (four fields: `homology`, `sections`, `packagingNonzero`, `notTransfer`).
`Center/Native/PLACEHOLDERS.md`: the P9 row's `ℓ = 0` entry now records (i) parts 1–2 as proved
and part 3 as the remaining stalk/local-system identification with the `Lib` candidate above.

## Check lines (head of this item)

* `lake build Center Center.Proof.AxiomAudit W4W1` (guarded wrapper, `taskset -c 0-11`) →
  see `PROGRESS.md` (the values at the final commit); all probes within
  `[propext, Classical.choice, Quot.sound]`, no `sorryAx`; the 15 new probes listed there.
* `closure_count W4W1.NativeCircuit Center.Native.mathoverflow_1973_of_native Hopf` →
  `108422 constants, 0 from modules with prefix Hopf` (unchanged: the new modules are not in the
  closure of the final theorem — they feed `sections`, still a hypothesis).
* `scripts/lib_stock_census.py --check` → `ratchet PASS: 38 <= baseline 1648`; isolation greps empty;
  `grep -rn "sorry\|axiom \|opaque \|native_decide" Center/Native/Regular*.lean` → empty.
