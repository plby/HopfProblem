# Item 2 — `W2` depends on `ℓ` (owner decision 4)

Seat: Claude Fable 5.1 (model ID `claude-fable-5-1`).  Branch `center/native`, base of the item `2e55c403`.

## The inherited vacuity

`W4W1.W2 X P := SimplyConnectedSpace X ∧ LowerTransferCondition P` with `P` the Leray page of the
**zero** member for every `ℓ`; `LowerTransferCondition P` is proved unconditionally, so
`W2 (CenterSpace ℓ) P ↔ SimplyConnectedSpace (CenterSpace ℓ)`, and no arrow ever reads the transfer
conjunct (review §C.3).  The paper's world 2 is a statement about the page of `X_ℓ`:
`π₁(X_ℓ) = 1`, `d₂^{0,1}, d₂^{0,2}` isomorphisms, `d₂^{0,3} ≠ 0` **on `E₂(X_ℓ)`**, and its
Corollary 4.10 says this holds iff `R_ℓ` is unimodular, through `d₂ = ×p`.

## The change (`Center/Native/Carrier.lean`, `W4W1/CarrierCircuit.lean`)

The carrier is split into `CarrierData` (spaces, smooth structure, `π₁`, homology — no page) and two
page layers:

* `Center.Carrier extends CarrierData`: one `page` with `lowerTransfer` (the old form; kept because the
  old threefold instance has nothing else: `W4W1` computes `E₂` only at `ℓ = 0`, and even its groups at
  `ℓ ≠ 0` are unknown there — the abutment route needs `H^*(X_ℓ)`);
* `Center.FamilyCarrier extends CarrierData`: `page : ℤ → ThreeColumnPage.Data ℤ` and the paper's
  Corollary 4.10 as the receipt, `lowerTransfer_iff : ∀ ℓ, LowerDifferentialsBijectiveAndNeZero (page ℓ) ↔ ℓ = 0`;
  world 2 is `FamilyCarrier.W2 ℓ := SimplyConnectedSpace (Space ℓ) ∧ LowerDifferentialsBijectiveAndNeZero (page ℓ)`.

Arrows for a `FamilyCarrier` (all proved; `W2 → W1` in `W4W1/CarrierCircuit.lean`):
`W3 → W2` = forward Cor. 4.10 (`ℓ = 0`, then `π₁(X_0) = 1` and the transfer on `page 0`);
**`W2 → W3` reads the transfer conjunct** (`w3_of_lowerTransfer`: `transfer (page ℓ) → ℓ = 0 → R_ℓ` unimodular),
the paper's backward step 2; `W2 → W1` through `π₁`; `W1 → W2` through `π₁`, the residual character and
`page 0`.  Also `FamilyCarrier.w2_iff : W2 ℓ ↔ ℓ = 0`: world 2 is now a genuine test of `ℓ`.

The native center is a `FamilyCarrier` (`Center.Native.nativeCarrier`); P9 and P10 of the register are
restated accordingly (an `ℓ`-family of pages; Cor. 4.10 as the receipt, which is **not** derivable from
`H^*(X_0)` alone — the `ℓ ≠ 0` direction needs `d₂^{0,1} = ×p` with `p ≠ ±1`).  The old threefold stays a
`Carrier` through `legacyCarrierData`.

## Old and new statements

Old (`W4W1.threeStepCircuit`, unchanged, still proved through `Center.Carrier.threeStepCircuit`; `P₀ := lowerPage …`
is the page of `X_0`):
```
∀ ell, (W4 ell → W3 ell) ∧ (W3 ell → W2 (CenterSpace ell) P₀) ∧ (W2 (CenterSpace ell) P₀ → W1 (CenterSpace ell)) ∧
       (W1 (CenterSpace ell) → W2 (CenterSpace ell) P₀) ∧ (W2 (CenterSpace ell) P₀ → W3 ell) ∧ (W3 ell → W4 ell)
```
New (`Center.Native.native_threeStepCircuit`, the native center, `P.page ℓ` the page of `X_ℓ`):
```
∀ (P : Placeholders) ℓ, (W4 ℓ → W3 ℓ) ∧ (W3 ℓ → W2 (P.closed.Space ℓ) (P.page ℓ)) ∧
  (W2 (P.closed.Space ℓ) (P.page ℓ) → W1 (P.closed.Space ℓ)) ∧ (W1 (P.closed.Space ℓ) → W2 (P.closed.Space ℓ) (P.page ℓ)) ∧
  (W2 (P.closed.Space ℓ) (P.page ℓ) → W3 ℓ) ∧ (W3 ℓ → W4 ℓ)
```
plus `native_w2_iff : W2 (P.closed.Space ℓ) (P.page ℓ) ↔ ℓ = 0`.  The old statement is kept for the legacy
instance; a `FamilyCarrier` instance for the old threefold would need the Leray pages of `X_ℓ` for all `ℓ`
with `d₂ = ×p` — exactly P9/P10, which no branch has.  `mathoverflow_1973_of_native` is unchanged.

## Check lines (head of this item)

* `lake build Center Center.Proof.AxiomAudit W4W1` → `Build completed successfully (9582 jobs).`
* `#print axioms` of `native_threeStepCircuit`, `native_w2_iff`, `mathoverflow_1973_of_native`, `W4W1.threeStepCircuit` → standard;
  closure of `native_threeStepCircuit`: 0 `Hopf.*`.
* `Center/Proof/AxiomAudit.lean`: 6 probes added (`CarrierData`, `FamilyCarrier`, its three arrows), all standard.
