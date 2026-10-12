# Center/Native — progress (seat Claude Fable 5.1, branch `center/native`, worktree `/home/goblin/hopf-center`)

Source head of `W4W1`: `center-solution@84a62a02`.  Base: `lib/integration@bf6688c0`.

## Done
- Stage 0 (`83c8daad`): `W4W1` imported and green on this branch (`Center/reports/native/STAGE-0.md`).
- Stage 1: `Center/Native/{Lattice,TriangleGroup,Torus,EulerClass,LatticeTable}.lean`, fully proved
  (`Center/reports/native/STAGE-1.md`, includes the check of the reframing against the paper).

- Stage 2: carrier interface `Center.Carrier` (`Center/Native/Carrier.lean`), generic circuit
  `W4W1/CarrierCircuit.lean`, bridge `W4W1/CenterNativeBridge.lean`, old-threefold instance
  `W4W1/LegacyCarrier.lean`; root theorem through the carrier (`Center/reports/native/STAGE-2.md`).

- Stage 3: `Center/Native/{HomeomorphAction,HyperbolicBase,OpenCenter,CuspShear,ClosedCenter}.lean`,
  `W4W1/NativeCircuit.lean`: the open center `(ℍ × ℝ⁴)/DeckGroup` with the explicit `(3,4,∞)`
  matrices and the deck relations, the cusp mapping torus and framing shear, the closed center and
  its receipts as placeholders, the native carrier, the final theorems
  `native_threeStepCircuit` and `mathoverflow_1973_of_native` (`Center/reports/native/STAGE-3.md`,
  register `Center/Native/PLACEHOLDERS.md`, 11 entries).

- Stage 4 (arithmetic part): `Center/Native/{LatticeTableHigher,CyclicCohomology,RankOne}.lean` —
  Lemma 4.3 in degrees 2, 3; the orders 3, 4 of the extension classes and the `12`; the clutching
  sum; the rank-one shadow `RankOneGroup ℓ₀ ≅ ℤ/|12ℓ₀-1|` (`Center/reports/native/STAGE-4.md`).

- Round 2, item 1 (`2e55c403`): the recognition stock out of `Hopf/` → `Shared/Proof/`; closure of
  the native theorems has 0 `Hopf.*` constants (`Center/reports/native/ITEM-1.md`, envdiff PASS).
- Round 2, item 2: `W2` reads the page of `X_ℓ` (`Center.FamilyCarrier`, `native_w2_iff`;
  `Center/reports/native/ITEM-2.md`).

- Round 2, item 3: rank-`n` refactor (`LatticeData n`, generic `Torus`/`OpenCenter`, instances
  `paperData`, `rankOneData`; `Center/reports/native/ITEM-3.md`).

- Round 2, items 4–5: `DeckGroupStructure.lean` — `DeckGroup ≤ AffineLift`, freeness of the deck
  action for every rank from the base statement P1′ (`BaseFixedPointConjugate`); the rank-one
  instance goes through the same generic statements (`Center/reports/native/ITEM-5.md`).

- Round 2, item 6: `BaseProjection.lean` — the projection `X° → ℍ/Γ`, continuous, surjective,
  fibres `Tⁿ/Stab(h)` (`Center/reports/native/ITEM-6.md`).

- Round 2, item 6b: `DeckGroupProper.lean` — proper discontinuity of the deck action for every rank
  from `BaseDiscreteness` (P2 → P2′); the open-center placeholders are now base statements only.

- Round 2, item 7: `OpenCenterFundamentalGroup.lean` — `π₁(X°) ≅ DeckGroupᵐᵒᵖ` under P1′, P2′
  (`Center/reports/native/ITEM-7.md`).

- Round 2, item 8: `ClosedCenterGluing.lean`, `Placeholders.lean` — `X_ℓ = X° ∪_{φ₀∘s_ℓ} N₀` defined
  from the cusp-cap data, compactness proved, P3 split into P3/P3′ (`Center/reports/native/ITEM-8.md`).

- Round 2 summary: `Center/reports/native/ROUND-2.md`.

- Round 3, item 9 (faithfulness): `BaseFaithful.lean` — `Γ` acts faithfully on `ℍ` by ping-pong
  (`Center/reports/native/ITEM-9.md`); P2′ is discreteness only.

- Round 3, item 10: `FreeProductTorsion.lean`, `BaseFixedPoint.lean` — torsion in a free product is
  conjugate into a factor; P1′ follows from P2′ (`Center/reports/native/ITEM-10.md`).

- Round 3, item 11: `CuspLift.lean` — the cusp lift `ã₀` and its charge `-1/12`; the cusp end
  itself stays a placeholder (isotopy affine→linear, horoball embeddedness from P2′)
  (`Center/reports/native/ITEM-11.md`).

- Round 4, item 12: `MappingTorus` on the affine cusp map `g₀` (`Center/reports/native/ITEM-12.md`).

- Round 4, item 13: `CuspCoordinate.lean`, `CuspEnd.lean` — the horocyclic coordinate at
  `c₁ = 1 + √2` in which `a₀` is `w ↦ w + 1/2`; the cusp end `(B_R × ℝ⁴)/⟨ã₀, Λ⟩` of `X°`,
  identified with `MT(g₀) × (0,1)` (proved), continuous and open into `X°`; its injectivity is
  the base statement P3a (precise invariance of the horoball); P3 = P3a + cap + compact core
  (`Center/reports/native/ITEM-13.md`).

- Round 4, item 14: `OpenGluing.lean` (the gluing lemma for two spaces along a common open
  subset, generic) and `ClosedCenterGluing.lean` rewritten on it — the topology of
  `X_ℓ = Glue cuspEnd (collar ∘ s_ℓ)` is proved (compact, Hausdorff from P2′, second countable,
  `X°` openly embedded with compact complement); **P3′ discharged**.  The old compact-cap form of P3
  was jointly unsatisfiable with P3′; the cap is now the open cap with a closed outer collar and
  compact inner cap, and the cusp end has a closed inner half (P3a′)
  (`Center/reports/native/ITEM-14.md`).

- Round 5, item 15: `CuspEndProper.lean` — the `Γ`-saturation of the closed horoball `B̄_{2R}` is
  closed (shell of width `log 2`, isometry of `baseAction`, precise invariance), so the inner half
  of the cusp end is closed in `X°`: P3a′ discharged from P3a alone (`Center/reports/native/ITEM-15.md`).
  Register discipline: an inhabitation table for every placeholder structure (`1fa9eb82`).

- Round 5, item 16: `BaseCuspEnd.lean` (the cusp end `(ℝ/ℤ) × (0,1) → ℍ/Γ` of the base, an open
  embedding under P3a, over which the cusp end of `X°` lies; the shear covers the identity),
  the compactified base `CompactBase = OnePoint (ℍ/Γ)` and the continuous projection
  `X_ℓ → ℍ/Γ ∪ {cusp}` (`ClosedCenterGluing.lean`, the cap projection added to P3b), and
  `LerayPage.lean`: the literal Leray spectral sequence of that projection with its page two;
  P9 is now its packaging (`Center/reports/native/ITEM-16.md`).

- Round 6, item 17: `BaseDiscrete.lean` — **P2′ proved**: the ping-pong has a free open region
  (`pingRegion ∋ 2i`), every nontrivial `g ∈ Γ` moves it into `pingX₁ ∪ pingX₂`, and a group of
  isometries of a proper metric space with such a region acts properly discontinuously; the open
  center is unconditional (`Center/reports/native/ITEM-17.md`).

- Round 6, item 18: `CuspStabilizer.lean` — **P3a proved**: Shimizu's lemma (the conjugates
  `g_{n+1} = g_n a₀ g_n⁻¹` converge against proper discontinuity), elements of the cusp stabiliser
  are translations, the translation subgroup is `(1/2)ℤ` (free-region strip of width `1/4`,
  `Γ → ℤ/4`), precise invariance of `B_R` for `R ≥ 1/2`; `CuspData` keeps only `R ≥ 1/2`
  (`Center/reports/native/ITEM-18.md`).

## In progress
- Report to the owner after this batch (items 17, 18).

## Plan for the covering half of the fundamental domain (next)
- `U = ⋃_g g Q̄` with `Q = pingRegion`: (A) `U` closed in `ℍ` by local finiteness — the truncated
  tile `Q̄ ∖ (B_{2R} ∪ B'_{2R})` is compact (its closure in `ℂ` meets `ℝ` only at `±c₁`), proper
  discontinuity bounds the tiles meeting a compact set through their truncated parts, and the
  shell argument of `CuspEndProper.lean` bounds the cosets whose horoballs meet it, with finitely
  many strips of width `1/4` per coset; (B) local tiling at every point of `Q̄`: interior points,
  edge points (the adjacent tiles `a₂^{±1} Q̄`, `a₁^{±1} Q̄` through the four circle equivalences
  `|a₂ z ∓ 1| ≷ √2 ↔ |z ± 1| ≷ √2`, `|a₁ z ± c₁| ≤ 2c₁ ↔ …`; the third geodesic at `t₁ i` is the
  imaginary axis), the vertices `i` (four sectors) and `t₁ i` (three sectors); (C) a geodesic from a
  point of `Q` to a point outside `U` would leave `U` at a point of `U` with a tiled neighbourhood.
  Then P3c (the core is the image of the compact truncated tile times the torus) and, further,
  `ℍ/Γ ≃ ℝ²`.

## Next
- P9's packaging at `ℓ = 0` along the lines of `W4W1/CenterLowerPage.lean` (needs
  `OnePoint (ℍ/Γ) ≃ S²`); P3b (the open toric cap).
- Owner: whether to promote the generic Morse-cancellation theory from `Shared/Proof/` to `Lib/`,
  and `FreeProductTorsion.lean` to `Lib/`.

## Blocked
- nothing yet.
