# Stage 4 — the forward lower page: what is proved, what is open

Seat: Claude Fable 5.1 (model ID `claude-fable-5-1`).  Branch `center/native`, after Stage 3 (`6e39da5d`).

## Proved (finite arithmetic, nothing assumed)

| module | content | paper |
|---|---|---|
| `Center/Native/LatticeTableHigher.lean` | `wedge2 T`, `wedge3 T` (the `2 × 2` and `3 × 3` minors in the bases `(γu, γw, γδ, uw, uδ, wδ)`, `(γuw, γuδ, γwδ, uwδ)`); the explicit matrices `∧²T₁`, `∧²T₂`, `∧²T₀`, `∧³T₁`, `∧³T₂` (`decide`); `(∧²T₁)³ = 1`, `(∧²T₂)⁴ = 1`, `∧²(T₁T₂) = ∧²T₁ ∧²T₂`; **`wedge2_invariant_iff`: `(∧²V)^G = ℤ q`**, `q = uw + 6γδ`; **`wedge3_invariant_iff`: `(∧³V)^G = ℤ(γuw)`**; the coinvariant functional `φ(z) = z_{γδ} + 6 z_{uw}` kills `(∧²T₁-1)∧²V + (∧²T₂-1)∧²V` and **its kernel is exactly that sum** (`mem_wedge2CoinvariantRelations_iff`, explicit integer witnesses found by a search over column combinations), so `(∧²V)_G = ℤ[γδ]` with `[uw] = 6[γδ]`, `[q] = 12[γδ]` | Lemma 4.3 (`b = 2, 3`), eqs (4.6)–(4.7) |
| `Center/Native/CyclicCohomology.lean` | the norms `N₁ = 1 + A₁ + A₁²`, `N₂ = 1 + … + A₂³`; `γ(N_i λ) = m_i γ(λ)`; `3 v₁ ∈ N₁Λ`, `4 v₂ ∈ N₂Λ`, and **`k v_i ∉ N_i Λ` for `0 < k < m_i`**: the classes `[v₁] ∈ Λ^{A₁}/N₁Λ = Ĥ⁰(ℤ/3; Λ)`, `[v₂] ∈ Ĥ⁰(ℤ/4; Λ)` have orders exactly 3 and 4, so the extension `Λ → DeckGroup → Γ` splits over neither factor; the degree-one ledger on the `γ`-line: `nγ` extends over the order-`m_i` cap iff `m_i ∣ n`, over both iff **`12 ∣ n`**; the clutching sum `(4ℓ₁ - α₁) + (3ℓ₂ - α₂) - (12ℓ₀ - α₁ - α₂) = -p` | Lemma 4.5 (degree one), Lemma 4.7 (`E₂^{0,1} = ℤ(12γ)`, the arithmetic part), Prop. 4.8 (the sum) |
| `Center/Native/RankOne.lean` | the rank-one shadow (below) | §4.1 with `K = 0` |

Together with Stage 1's `LatticeTable.lean` (degree one, the hidden-kernel closure) this is the paper's
Lemma 4.3 in full and the arithmetic of Lemmas 4.5/4.7 on the invariant lines.

## Open (placeholders P9, P10 of `Center/Native/PLACEHOLDERS.md`)

The *page* itself: `R^b f_* ℤ` of the native projection `X_0 → S²`, its stalks at the three special
points (Lemmas 4.4, 4.5 as statements about cohomology of `N₀`, `S₁`, `S₂`), `E₂^{a,b}` and the
differentials.  The group-cohomology reading of the brief (`E₂^{a,b} = H^a(Γ; ∧^b V)`) was checked in
Stage 1's receipt and is the Hochschild–Serre page of `DeckGroup`, i.e. of the open center, not the
Leray page of the closed one; the two agree over the pair of pants.  A native route that uses what is
proved here: `H^*(X°) = H^*(DeckGroup)` (Hochschild–Serre, whose `E₂` is exactly the cyclic-group
cohomology of `∧^bV` computed above in degrees `0` and (on the `γ`-line) `2`), then Mayer–Vietoris of
`X_ℓ = X° ∪ N₀` along `MappingTorus`.  Neither Mathlib's `groupCohomology` (no cyclic-group periodic
resolution, no Hochschild–Serre) nor `Lib` has the spectral-sequence pieces; this is research-level
formalisation, as the review said of Props 4.8/4.9.

## The rank-one shadow (owner's suggestion, checked)

`Center/Native/RankOne.lean`: fibre `S¹` (`Λ = ℤ`, trivial monodromy), charges `(1, -1)`, cusp
framing `ℓ₀`.  The residual presentation
`⟨c, x, y | c central, x³ = c, y⁴ = c⁻¹, xy = c^{ℓ₀}⟩` (`RankOneGroup ℓ₀`, a `PresentedGroup`) is
proved to be **`ℤ/|12ℓ₀ - 1|`** (`rankOnePresentedGroup_equiv`, through the surjective character
`x ↦ 1`, `c ↦ 3`, `y ↦ 3ℓ₀ - 1` and the elimination `y = x⁻¹c^{ℓ₀}`, `c = x³`, `x^{12ℓ₀-1} = 1`), hence
trivial iff `ℓ₀ = 0` (`rankOnePresentedGroup_subsingleton_iff`).  This is the paper's Prop. 4.2
computation with the hidden kernel already zero; in rank four the same computation applies after
`hiddenKernelRelation_iff` (Lemma 4.1, proved in Stage 1).

**Correction to the suggestion.**  The three-manifold with the paper's cusp relation
(`ρ₁ρ₂ = t_{ℓ₀γ̃}`, i.e. the base meridian is killed up to `ℓ₀` fibres) is the Seifert manifold over
`S²` with the two exceptional fibres `(3, 1)`, `(4, -1)` and obstruction `ℓ₀`: a **lens space**
`L(12ℓ₀ - 1, ·)` with `π₁ = H₁ = ℤ/|12ℓ₀ - 1|` (Moser's case `|12q - p| = 1`), `S³` for `ℓ₀ = 0` —
the paper's own "weighted Hopf sphere `S³(3,4)`" of §2.7.  The Brieskorn spheres `Σ(3,4,|12ℓ₀-1|)`
come from the filling with a *third* exceptional fibre of order `|12ℓ₀ - 1|`; they have `H₁ = 0` for
every `ℓ₀` and infinite `π₁` for `ℓ₀ ≠ 0`, so on them "`p` unit ⇔ `H₁ = 0`" fails while
"`p` unit ⇔ `π₁ = 1`" holds.  The rank-one shadow of the center is therefore the lens-space family,
on which `|p| = 1 ⇔ R ∈ GL₂(ℤ) ⇔ π₁ = 1 ⇔ H₁ = 0 ⇔ S³` is literally the circuit.

**What the shadow does and does not buy.**  It confirms the algebraic half of `W3 ⇔ W2` (the
residual character, `ell_eq_zero_of_simplyConnected`) at a fraction of the cost and pins the sign
conventions (`R = !![3, -1; 4, -1 - 4ℓ₀]`).  It does not shortcut the geometric placeholders: the
identification of the lens space's `π₁` with `RankOneGroup` is van Kampen on the pieces (the rank-one
P5), and the filling is the rank-one P3.  Making Stages 1/3 generic in the rank was not done: the
constructions are written for `Fin 4` concretely (`M4`, `Λ`, `Torus`, `realMat`), and a rank-`n`
refactor is a mechanical but separate change (an estimated day), recommended before P1/P2 are
attacked so that the rank-one instance can be run through the covering-space placeholders first.

## Check lines

* `lake build Center Center.Proof.AxiomAudit W4W1` → `Build completed successfully (9580 jobs).`
* 84 probes in `Center/Proof/AxiomAudit.lean`, all `⊆ [propext, Classical.choice, Quot.sound]`.
* `grep -rnE '^(public )?import (Hopf|W4W1)' Center/ Center.lean` → 0; no `sorry`/`axiom`/`opaque` in `Center/Native/`.

## Final check lines (head `3d466ff2`, 2026-10-12)

* `lake build Lib Shared Center` → `Build completed successfully (9433 jobs).`
* `lake build Solution S6Shortcuts S6 Challenge` → `Build completed successfully (9462 jobs).`;
  `#print axioms Mathoverflow1973.mathoverflow_1973` → standard.
* `lake build W4W1` → `Build completed successfully (9573 jobs).`; `lake env lean W4-W1-Solution.lean`
  silent; `#print axioms W4W1.threeStepCircuit`, `W4W1.CenterBaseCohomologicalDimension.fullCircuit`,
  `W4W1.CenterNativeComplexAtlas.mathoverflow_1973_native`, `Center.Native.native_threeStepCircuit`,
  `Center.Native.mathoverflow_1973_of_native` → all `[propext, Classical.choice, Quot.sound]`.
* `lake build Center.Proof.AxiomAudit Lib.AxiomAudit Shared.Proof.AxiomAudit Unused` → green; the 84
  Center probes: 74 `[propext, Classical.choice, Quot.sound]`, 8 `[propext, Quot.sound]`, 2 `[propext]`.
* `python3 scripts/lib_stock_census.py --check` → `ratchet PASS: 123 <= baseline 1648`.
* Isolation greps (`Lib` ↛ `Shared|Hopf|Center|W4W1`; `Shared` ↛ `Hopf|Center|W4W1`; `Hopf`/`S6`/roots ↛
  `Center|W4W1`; `Center` ↛ `Hopf|W4W1`) → all 0.
* `W4W1` files importing `Hopf`: **22** = the 21 inherited ones + `W4W1/CarrierCircuit.lean`
  (`Hopf.Proof.Recognition`, the generic six-dimensional recognition theorem).
* No `sorry`/`axiom`/`opaque`/`native_decide` in `Center/` or the new `W4W1` modules.
* Closure counts (`scripts/closure_count.lean`, `Hopf.*` modules): `W4W1.threeStepCircuit` 15,248 (Stage 0,
  unchanged by Stage 2); `Center.Carrier.threeStepCircuit` 437; `Center.Native.native_threeStepCircuit`
  437; `Center.Native.mathoverflow_1973_of_native` 437 — all 437 are the generic recognition stock.
