# Item 27 — P10 `notTransfer` discharged for `ℓ ≠ 0` by the backward route: the `Ext` half of the universal coefficient theorem (round 11)

Status (2026-10-20): `center/uct` is merged; `toric_notTransfer_field` is consumed by `Placeholders.notTransfer`. The integration remarks below describe the historical state.

Seat: Claude Fable 5.1 (model ID `claude-fable-5-1`).  Branch `center/uct`, worktree
`/home/goblin/hopf-uct`, base `center/native` at `64da09a2`.  Owned files are listed in
`Center/Native/NoTransfer/PROGRESS.md`; the other seat's files (`Placeholders.lean`,
`PLACEHOLDERS.md`, `PROGRESS.md`, `LowerPage.lean`, `LerayPage.lean`, `ZeroCohomology.lean`) are
untouched; `Lib.lean`, `Center.lean`, `Lib/AxiomAudit.lean`, `Center/Proof/AxiomAudit.lean` got
appended lines only.

## The statement delivered

```
theorem Center.Native.toric_notTransfer (ℓ : ℤ) (hℓ : ℓ ≠ 0) (P : toricCuspCap.Packaging ℓ) :
    ¬ ThreeColumnPage.LowerDifferentialsBijectiveAndNeZero P.page

theorem Center.Native.toric_notTransfer_field
    (packagingNonzero : ∀ ℓ, ℓ ≠ 0 → toricCuspCap.Packaging ℓ) :
    ∀ ℓ (h : ℓ ≠ 0),
      ¬ ThreeColumnPage.LowerDifferentialsBijectiveAndNeZero (packagingNonzero ℓ h).page
```

(`Center/Native/NoTransfer.lean`).  The second has exactly the type of the field
`Placeholders.notTransfer` given the field `packagingNonzero`, so the coordinator can replace the
field by `toric_notTransfer_field P.packagingNonzero` (the generic form
`CuspData.notTransfer C ℓ H hLC hℓ P` takes the Hausdorffness and local contractibility of
`X_ℓ` as arguments; both are proved for the toric family).  This is the **backward** direction
of Corollary 4.10 for `ℓ ≠ 0`: the transfer is refuted from the topology of `X_ℓ`; the forward
identification `d₂ = ×p` (Prop. 4.8, the clutching computation) is not touched and stays
research-level, as registered.

## The route

1. **Packaging + transfer ⇒ `H²(X_ℓ; ℤ) = 0`** (`Center/Native/NoTransfer/PageAbutment.lean`,
   `CuspCapData.sheafCohomology_two_subsingleton_of_lowerTransfer`).  `d₂^{0,1}` bijective makes
   `E₄^{2,0} = 0` (`E₃^{2,0}` is its cokernel), `d₂^{0,2}` injective makes `E₄^{0,2} = 0` (`E₃^{0,2}`
   is its kernel; the incoming `d₂` is zero), `E₂^{1,1} = 0` (the packaging's `middle 0`) makes
   `E₄^{1,1} = 0` (`Lib/Algebra/Homology/SpectralSequence/NatLowerEdgeConverse.lean`).  Page four
   is stable in these three bidegrees (`pageEquivStableEndpoint`, already in `LowerPage.lean`),
   so the three stable endpoints of total degree two vanish, and the total filtration of the
   first-quadrant spectral object, which is `⊥` in level `0` and `⊤` in level `3`, has all its
   successive quotients zero: `H²(X_ℓ; ℤ) = 0`
   (`Lib/Algebra/Homology/SpectralObject/FirstQuadrantTotal.lean`,
   `subsingleton_total_of_isZero_stableE`).  The packaging says nothing about
   `E₂^{1,0} = H¹(B, f_* ℤ)`, so `H¹(X_ℓ) = 0` is **not** derived and not used.
2. **Sheaf = singular on `X_ℓ`** for every `ℓ`: `X_ℓ = Glue cuspEnd (collar ∘ s_ℓ⁻¹)` is charted on
   `ℂ³` by `Glue.chartedSpace` (the charts of `X°` and `N₀`; only the open embeddings are needed,
   not the smoothness of the transitions, which is proved for `ℓ = 0` only), hence locally
   contractible (`Center/Native/NoTransfer/LocallyContractible.lean`); it is Hausdorff
   (`glued_t2Space` with the proved `OpenCenterHypotheses`) and second countable, hence
   metrizable, so `Lib`'s comparison `constantSheafCohomology_subsingleton_iff_singular` applies.
3. **Torsion in `H₁(X_ℓ; ℤ)` for `ℓ ≠ 0`** (`Center/Native/NoTransfer/FirstHomologyTorsion.lean`).
   `π₁(X_ℓ)` receives `Γ̃` through `π₁(X°) ≃ Γ̃ᵐᵒᵖ` and the chart inclusion, killing
   `relationSubgroup ℓ` (`relationSubgroup_le_inclusionKernel`, ITEM-23).  For any homomorphism
   `φ` from `Γ̃` to a commutative group killing the relations, with `x = φ(ã₁)`, `y = φ(ã₂)`,
   `c = φ(t_{γ̃})`: `x³ = c` and `y⁴ = c⁻¹` (`dLift₁_pow_three`, `dLift₂_pow_four`, the charge-zero
   translations die by the hidden-kernel closure `dTrans_mem_of_charge_zero`), and the meridian
   relation `t_{ℓγ̃} ã₀ = 1` with `ã₀ = (ã₁ ã₂)⁻¹` gives `xy = c^ℓ`; so
   `c = c⁴ c⁻³ = (x³)⁴ (y⁴)³ = (xy)^{12} = c^{12ℓ}` and `c^p = 1`, `p = 12ℓ − 1`
   (`deckHom_dTrans_eγ_zpow_p_eq_one`).  Applied to `Abelianization.of`: the image `torsionLoop`
   of `t_{γ̃}` in `π₁(X_ℓ)` has `p`-th power in the commutator subgroup.  The charge character
   `π₁(X_ℓ) ↠ ℤ/|p|` of ITEM-23 restricts along `Γ̃` to `χ̄` (`fundamentalGroupCharacter_deckToClosed`,
   from `characterLift_comp_inclusionHomU`) and `χ̄(t_{γ̃}) = 12 ≢ 0 (mod |p|)` for `ℓ ≠ 0`
   (`|12ℓ − 1| ∣ 12` forces `ℓ = 1` and `11 ∤ 12`).  By the first Hurewicz theorem the Hurewicz
   image of `torsionLoop` is a nonzero element of `H₁(X_ℓ; ℤ)` killed by `p`
   (`Lib/AlgebraicTopology/SingularHomology/FirstHomologyTorsion.lean`, `hurewiczFunction_torsion`).
4. **`Ext` half of the universal coefficient theorem**
   (`Lib/AlgebraicTopology/SingularCochains/DualEvaluation/ExtTerm.lean`): for a chain complex
   `J` of free integral modules, `0 → ExtTerm A J n → H^{n+1}(J; A) → Hom(H_{n+1}(J), A) → 0` is
   exact (`uct_ext_exact`: `extToCohomology` injective with image the kernel of `Lib`'s Kronecker
   evaluation `cohomologyEvaluation`, which is onto — the dual-evaluation half already in `Lib`),
   where `ExtTerm A J n = coker(Hom(Z_n, A) → Hom(B_n, A))` is `Ext¹(H_n(J), A)` computed by the
   resolution `0 → B_n → Z_n → H_n(J) → 0` (Hatcher §3.1); the identification with Mathlib's
   derived-functor `Ext` is not asserted, and no splitting is stated.  Torsion criterion
   (`nontrivial_cohomology_of_torsion`): a nonzero `a ∈ H_n(J)` with `m • a = 0`, `m ≠ 0`, gives a
   functional on `B_n` not extending to `Z_n` — a coordinate of a basis of `B_n` (free, as a
   submodule of the free `J_n`, `Lib/Algebra/Module/FreeIntSubmodule.lean`) at which `m z` has a
   coefficient not divisible by `m`; such a coordinate exists since `m z ∈ m B_n` would make `z`
   a boundary, `J_n` being torsion free — so `H^{n+1}(J; ℤ) ≠ 0`.  Singular form
   `singular_nontrivial_cohomology_of_torsion` with the coefficient group `ULift ℤ` of
   `SingularCochains/Vanishing.lean`.  Hence `H²(X_ℓ; ULift ℤ) ≠ 0`
   (`CuspData.singularCohomology_two_nontrivial`), contradicting 1 through 2.

## A correction to ITEM-23 (f)

The sketch there read torsion off `π₁(X_ℓ) ↠ ℤ/|p|` with `π₁(X_ℓ)` finitely generated: "`H₁(X_ℓ)`
finitely generated with a cyclic torsion quotient, so `Ext(H₁(X_ℓ), ℤ) ≠ 0`".  As written this
does not follow: `ℤ ↠ ℤ/m` and `Ext(ℤ, ℤ) = 0` (`X = S¹`).  It would follow with `H¹(X_ℓ) = 0`
(then a finitely generated `H₁` is finite, hence torsion), but `H¹ = 0` is not available from
`Packaging ℓ` (no `E₂^{1,0}` in the packaging), and finite generation of `π₁(X_ℓ)` is not in the
tree either.  The torsion is therefore exhibited directly from the group relations (step 3),
which needs neither.  The `Lib` theorem `singularCohomology_two_nontrivial_of_torsion` is stated
with the hypothesis that does the work (`g^m ∈ [π₁, π₁]`, `χ g ≠ 1`), not with a surjection.

## What is honest about the direction

`toric_notTransfer` is a theorem of the form "transfer ⇒ false" for `ℓ ≠ 0`, with the packaging
`P` as an argument: it says the page of `X_ℓ` cannot have all three lower differentials
bijective.  It does not compute `d₂`, does not identify `coker d₂^{0,1}` with `ℤ/p`, and does not
say which of the three differentials fails (the contradiction uses the first two).  Together with
`Placeholders.lowerTransfer_iff` it gives Corollary 4.10 as an equivalence `transfer ↔ ℓ = 0`,
the `⇐` direction still resting on P7 (the homology of `X_0`) and P9 at `ℓ = 0`.

## Check lines

* `lake build Lib Center Center.Proof.AxiomAudit Lib.AxiomAudit` (guarded wrapper, `taskset -c 12-19`)
  → `Build completed successfully` (9434 jobs for `Lib Lib.AxiomAudit`, 9052 for `Center Center.Proof.AxiomAudit`);
  4033 `Lib` probes and 338 `Center` probes, all within `[propext, Classical.choice, Quot.sound]`,
  no `sorryAx`.
* `lake build Shared W4W1 Solution S6Shortcuts S6 Challenge` → `Build completed successfully (9704 jobs)`.
* `closure_count W4W1.NativeCircuit Center.Native.mathoverflow_1973_of_native Hopf` →
  `108422 constants, 0 from modules with prefix Hopf` (unchanged in substance: `NoTransfer` is
  not yet consumed by `Placeholders`, which the other seat owns).
* `python3 scripts/lib_stock_census.py --check` → `ratchet PASS: 38 <= baseline 1648`.
* Isolation greps (`^import Hopf` in `Center/`; `^(public )?import (Shared|Hopf|Center|W4W1)` in `Lib/`) → empty.
* `grep -rn "sorry\|axiom \|opaque \|native_decide"` over the new modules → empty.
* The shared package checkout unchanged (the wrapper checks).
