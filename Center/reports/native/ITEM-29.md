# Item 29 — P9 step (i) complete: `Γ(B°, Rᵇ f_* ℤ) ≃ ℤ` for `b = 1, 2, 3`, every `ℓ` (round 11)

Status (2026-10-20): `center/uct` is merged; `toric_notTransfer_field` is consumed by `Placeholders.notTransfer`. The integration remarks below describe the historical state.

Seat: Claude Fable 5.1 (model ID `claude-fable-5-1`).  Branch `center/native`, worktree
`/home/goblin/hopf-center`, base of the item `d03d87c7` (ITEM-28), with the `Lib` promotion
`8e17cfeb` (`Lib/reports/center-promotions/RECEIPT-2.md`) in between.  Coordinator's instruction:
promote the torus exterior-power action to `Lib`, then (i) part 3 in full, then (ii), (iii).

## Result

**Step (i) of the left-edge coordinates is a theorem** (`Center/Native/TorusInvariants.lean`,
`regularSectionsEquivInt ℓ i : RegularSections ℓ i ≃+ ℤ`, `i : Fin 3`): for every framing `ℓ` the
global sections of `R^{i+1}(projection ℓ)_* ℤ` over the regular open `B° ⊆ S²` form `ℤ` — Lemma 4.7
over the regular locus (`ℤγ`, `ℤq`, `ℤγuw`).  The chain, all proved, no placeholder touched:

1. `Center/Native/RegularConnected.lean` — **`ℍ°` is path connected**: the singular locus is the
   `Γ`-orbit of the two cone points `t₁ i`, `i` (a nontrivial element with a fixed point is conjugate
   to a power of `a₁` or `a₂`, `BaseFixedPoint.lean`; their only fixed points, from the explicit
   Möbius formulas, are these), `Γ` is countable, and the complement of a countable set in
   `ℍ ≃ₜ ℂ` (`z ↦ re z + i log im z`) is path connected (Mathlib).
2. `Center/Native/TorusCohomologyAction.lean` — `torusAction g` is continuous (an affine lift
   descends); `Γ` acts on `Hᵇ(T⁴; ℤ)` (singular cohomology, `IntCoeff`) by the contragredient
   pullback `g • m = (torusAction g⁻¹)^* m` (`torusCohomologyAction`).
3. `Center/Native/RegularStalkMap.lean` — the regular open `regularOpen : Opens S²` and the principal
   cover `regularMkOpen : ℍ° → B°` (`isQuotientCoveringMap_regularMkOpen`); the stalk maps
   `stalkMap z : (Rᵇ f_* ℤ|_{B°})_{[z]} ⟶ Hᵇ(T⁴; ℤ)` = restriction stalk iso ∘ stalk-to-fibre
   (ITEM-28) ∘ sheaf–singular comparison ∘ pullback along `fibreAt z`; **isomorphisms**
   (`stalkMap_isIso`) and **deck-equivariant** (`stalkMap_smul`, from `fibreAt_smul`).
4. `Center/Native/RegularLocalConstancy.lean` — **local constancy along sections**
   (`stalkMap_germ_isLocallyConstant`): a section of `Rᵇ f_* ℤ` is locally the image of a class
   `a ∈ Hᵇ(f⁻¹V)` (`Lib`'s `exists_local_representative`, `derivedNeighborhoodGerm_eq_germ_of_localRepresentative`);
   on the germ the stalk map is the evaluation of `a` on the fibre
   (`canonicalStalkToFibre_neighborhoodGermPositive`), which after restriction to the preimage `W₁` of a
   free contractible disc `U₁` factors as the intrinsic class followed by the fibre pullback
   (`canonicalConstantEvaluation_eq_intrinsicConstantPullback`), and through the sheaf–singular
   naturality the whole value at `z' ∈ U₁` is the singular pullback along the slice `T⁴ → W₁`,
   `x ↦ [(z', x)]`, of one fixed class (`stalkMap_germ_eq_slice`); the slices over `U₁` are homotopic
   (`sliceMap_homotopic`).
5. `Center/Native/RegularLocalSystem.lean` — `Lib`'s `StalkComparisonData` assembled
   (`regularComparisonData`), **`Rᵇ f_* ℤ|_{B°} ≅ L(Hᵇ(T⁴; ℤ))`** (`comparisonHom_isIso`,
   `regularSheafIso`), and with `ℍ°` connected **`Γ(B°, Rᵇ f_* ℤ) ≃+ Hᵇ(T⁴; ℤ)^Γ`**
   (`regularSectionsEquivInvariants`).
6. `Center/Native/TorusInvariants.lean` — **`Hᵇ(T⁴; ℤ)^Γ ≃+ ℤ`, `b = 1, 2, 3`**: the universal
   coefficient theorem of `Lib` (`uliftIntCohomologyEvaluation`, an isomorphism since the torus
   homology is free, natural: the action is the dual of the pushforward along `torusAction g⁻¹`),
   translations act trivially on homology so the pushforward is that of `torusMatrixMap A_g`, the
   promoted `TorusExterior.lean` gives the action by minors in the coordinates `H_b ≅ ∧ᵇℤ⁴`, in dual
   coordinates the pullback along aᵢ⁻¹, hence the Γ-action of aᵢ, is `(∧ᵇ A_i⁻¹)ᵗ = ∧ᵇ T_i` (`T₁ = (A₁²)ᵗ`, `T₂ = (A₂³)ᵗ` by
   `decide`; minors commute with transposition), invariance under `Γ` is invariance under the two
   generators (`Monoid.Coprod.induction_on`), and `invariant_iff`, `wedge2_invariant_iff`,
   `wedge3_invariant_iff` of `LatticeTable*.lean` give the lines `ℤγ`, `ℤq`, `ℤγuw`
   (`torusInvariantsEquivInt`).

The whole of (i) holds for every `ℓ` (nothing used `ℓ = 0`).  Old-carrier analogue: the forty
`W4W1/CenterRegular*`, `CenterZero*`, `CenterHigherNearby*` files; here eleven modules under
`Center/Native/Regular*`, `TorusCohomologyAction`, `TorusInvariants` (about 2,000 lines).

## Still open for `sections` (P9 at `ℓ = 0`): steps (ii) and (iii)

`Placeholders.sections : ∀ i : Fin 3, toricCuspCap.E₂ 0 0 i.succ ≃ₗ[ℤ] ℤ` is `H⁰(S², Rᵇ f_* ℤ) ≅ ℤ`,
and (i) gives `H⁰(B°, Rᵇ f_* ℤ) ≅ ℤ`.  What remains is the comparison of the two through the
three special points `[t₁ i]`, `[i]` (cone points) and the cusp point:

* **(ii) restriction is injective**, `H⁰(S², Rᵇ) → H⁰(B°, Rᵇ)`: a global section vanishing on `B°`
  vanishes — its germs at the three special points vanish because the stalk there injects into the
  nearby stalk.  At a cone point `[p]` with stabiliser `C_m` (`m = 3, 4`): the fibre is `T⁴/C_m`,
  the stalk is `Hᵇ(T⁴/C_m; ℤ)` (the cofinal criterion of ITEM-28 with the quotient of a free disc
  product `U × T⁴` by `C_m`), and `Hᵇ(T⁴/C_m; ℤ) → Hᵇ(T⁴; ℤ)` is injective (Lemma 4.5: transfer
  `Hᵇ(T⁴/C_m) → Hᵇ(T⁴)^{C_m}` composed with the norm is multiplication by `m` on the torsion-free
  group — `Lib` has no transfer for finite quotients; this is the substantial new `Lib` piece,
  textbook: Bredon, *Sheaf Theory* II.19 / Hatcher 3.G).  At the cusp point: the stalk is
  `Hᵇ(W; ℤ)` of the central fibre `W = centralFibre` (ITEM-26's `cuspSpecialization`, the Clemens
  retraction of `{|t| < ε}/Λ̄` onto `W` — not yet built) and `Hᵇ(W) ≅ (∧ᵇV)^{T₀}` injects into
  `∧ᵇV` (Lemma 4.4).
* **(iii) extension of the generators** `12γ`, `2q`, `2γuw` across the three points, i.e. the image
  of the restriction is the index-`12`, `2`, `2` sublattice: Lemma 4.5's index table at the cone
  points (`H^1(T⁴)^{C_3} ∩ H^1(T⁴)^{C_4}`-indices `3` and `4`, `lcm = 12`) and the cusp.

Both are registered under P9 unchanged; the register row records (i) as proved.  Estimate: (ii) a
seat-week (the finite-quotient stalk at the cone points and the central-fibre retraction are each
several days), (iii) several days.

## Not executed: the merge of `center/uct`

The coordinator's second message asked for `git merge center/uct` and the retirement of
`notTransfer`.  The permission system of this seat denied the merge (`Modify Shared Resources`),
and the denial forbids pursuing the same outcome by other means; `toric_notTransfer_field` exists only
on `center/uct`, so the retirement waits for the owner/coordinator to merge.  Recorded in
`PROGRESS.md`.

## Check lines (head of this item)

See `PROGRESS.md` (round 11): `lake build Center Center.Proof.AxiomAudit W4W1` green, all probes
within `[propext, Classical.choice, Quot.sound]`, no `sorryAx`; closure of
`mathoverflow_1973_of_native` `108422 constants, 0 from modules with prefix Hopf` (unchanged — the
new modules feed `sections`, still a hypothesis); census `ratchet PASS: 38 <= baseline 1648`;
isolation greps empty; `grep -rn "sorry\|axiom \|opaque \|native_decide" Center/Native/{Regular*,Torus*}.lean`
empty.  `Lib` touched only by the promotion (RECEIPT-2: chain and audits green).
