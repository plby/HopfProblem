# Progress — seat `center/uct` (round 11, item 27: P10 `notTransfer` for `ℓ ≠ 0`)

Seat: Claude Fable 5.1 (model ID `claude-fable-5-1`).  Branch `center/uct` from `center/native`
at `64da09a2`, worktree `/home/goblin/hopf-uct`.  Owned files: `Lib/Algebra/Homology/SpectralObject/FirstQuadrantTotal.lean`,
`Lib/Algebra/Homology/SpectralSequence/NatLowerEdgeConverse.lean`,
`Lib/AlgebraicTopology/SingularCochains/DualEvaluation/ExtTerm.lean`,
`Lib/AlgebraicTopology/SingularHomology/FirstHomologyTorsion.lean`, `Center/Native/NoTransfer/*`,
`Center/Native/NoTransfer.lean`, this file, `Center/Native/NoTransfer/PLACEHOLDERS.md`,
`Center/reports/native/ITEM-27.md`; append-only lines in `Lib.lean`, `Center.lean`,
`Lib/AxiomAudit.lean`, `Center/Proof/AxiomAudit.lean`.  Not touched: `Center/Native/Placeholders.lean`,
`PLACEHOLDERS.md`, `PROGRESS.md`, `LowerPage.lean`, `LerayPage.lean`, `ZeroCohomology.lean`.

## Done

1. **`Lib`, the `Ext` half of the universal coefficient theorem** at the chain level
   (`DualEvaluation/ExtTerm.lean`): `ExtTerm A J n` = coker(`Hom(Z_n, A) → Hom(B_n, A)`), the
   `Ext¹(H_n(J), A)` of the resolution `0 → B_n → Z_n → H_n → 0`; `extToCohomology : ExtTerm → H^{n+1}(J; A)`,
   `[ψ₀] ↦ [ψ₀ ∘ ∂]`; `uct_ext_exact`: injective, image = kernel of the Kronecker evaluation,
   evaluation onto — for a chain complex of free integral modules.  Torsion criterion:
   `nontrivial_cohomology_of_torsion`, `singular_nontrivial_cohomology_of_torsion`
   (`H_n(X)` has a nonzero element killed by `m ≠ 0` ⇒ `H^{n+1}(X; ULift ℤ) ≠ 0`).
2. **`Lib`, `π₁`-torsion to `H²`** (`SingularHomology/FirstHomologyTorsion.lean`):
   `hurewiczFunction_torsion` (`g^m ∈ [π₁,π₁]`, `χ g ≠ 1` ⇒ Hurewicz image nonzero, killed by `m`),
   `singularCohomology_two_nontrivial_of_torsion`.
3. **`Lib`, the abutment backward** (`SpectralObject/FirstQuadrantTotal.lean`,
   `SpectralSequence/NatLowerEdgeConverse.lean`): a first-quadrant spectral object whose stable
   endpoints in total degree `n` vanish has vanishing total group; epic `d₂^{0,1}`, monic
   `d₂^{0,2}`, `E₂^{1,1} = 0` kill `E₄^{2,0}`, `E₄^{0,2}`, `E₄^{1,1}`.
4. **`Center`**: `CuspCapData.sheafCohomology_two_subsingleton_of_lowerTransfer` (packaging +
   transfer ⇒ `H²(X_ℓ; ℤ) = 0`); `CuspData.torsionLoop`, `abelianization_torsionLoop_zpow`
   (`t_{γ̃}^p ∈ [π₁(X_ℓ), π₁(X_ℓ)]`), `fundamentalGroupCharacter_torsionLoop_ne_one`,
   `singularCohomology_two_nontrivial` (`ℓ ≠ 0` ⇒ `H²(X_ℓ; ULift ℤ) ≠ 0`);
   `ToricCap.locallyContractibleSpace_glued` (every `X_ℓ`);
   **`toric_notTransfer ℓ (hℓ : ℓ ≠ 0) (P : toricCuspCap.Packaging ℓ) : ¬ transfer P.page`** and
   `toric_notTransfer_field`, of the exact type of the field `Placeholders.notTransfer`.

## Findings

* The sketch of `ITEM-23.md` (f) ("`π₁(X_ℓ) ↠ ℤ/|p|` with `π₁` finitely generated gives `H₁` with
  a cyclic torsion quotient, so `Ext(H₁, ℤ) ≠ 0`") does not go through as written: a surjection
  onto `ℤ/m` gives no torsion (`π₁(S¹) = ℤ ↠ ℤ/m`, `H²(S¹) = 0`), and `H¹(X_ℓ) = 0` (which with
  finite generation would force `H₁` finite) is not available from `Packaging ℓ`: the packaging
  says nothing about `E₂^{1,0} = H¹(B, f_* ℤ)`.  The torsion is instead exhibited: in `Γ̃` modulo
  the cusp relations, `x = ã₁`, `y = ã₂`, `c = t_{γ̃}` satisfy `x³ = c`, `y⁴ = c⁻¹`, `xy = c^ℓ`, so in
  every abelian quotient `c = (xy)^{12} = c^{12ℓ}`, i.e. `c^p = 1`; and `χ̄(c) = 12 ≢ 0 (mod |p|)`
  for `ℓ ≠ 0`.  Only `H² = 0` is used from the transfer.
* `H¹` is therefore not touched; nothing is claimed about `H¹(X_ℓ)`.

## Not done / left

* The forward Prop. 4.8 (`d₂ = ×p`) is untouched; `toric_notTransfer` is backward, as the
  receipt's distinction asks.  P9 for `ℓ ≠ 0` (`packagingNonzero`) remains a placeholder.
* The identification of `ExtTerm` with Mathlib's derived-functor `Ext` is not asserted.
* The coordinator replaces the field `notTransfer` of `Placeholders` by `toric_notTransfer_field`
  (and may drop the field) — `Placeholders.lean` is owned by the other seat.

## Check lines

See `Center/reports/native/ITEM-27.md`.
