# Item 21 — P9's packaging and the lower transfer at `ℓ = 0` from the abutment (round 8)

Seat: Claude Fable 5.1 (model ID `claude-fable-5-1`).  Branch `center/native`, base of the item `3ec34f7f`.

## What was built

`Center/Native/BaseCohomology.lean` (new, fully proved): the compactified base is the two-sphere,
so its constant integral sheaf has projective dimension `< 3`
(`baseUnitSheaf_hasProjectiveDimensionLT_three`, Godement's covering-dimension theorem through
`Center.Proof.Topology.Sheaves.Cohomology.SphereTwo`); every abelian sheaf on the base has
trivial cohomology in degrees `≥ 3` (`baseSheafCohomology_subsingleton`), hence every Leray term
`E₂^{a,b}` of `projection ℓ : X_ℓ → ℍ/Γ ∪ {cusp}` with `a ≥ 3` and every page-two group of its
spectral sequence in such a column vanish, for every `ℓ` (`CuspCapData.pageTwo_isZero_of_three_le`).
Also `H²(ℍ/Γ ∪ {cusp}; ℤ) ≅ ℤ` for the constant sheaf (`baseConstantH2EquivInt`: singular
homology of the sphere transported along the homeomorphism, the local universal coefficient
theorem, the sheaf–singular comparison on the locally contractible metrizable base).

`Center/Native/LowerPage.lean` (new, fully proved) — the abutment argument on the native Leray
spectral sequence of `projection ℓ`, for every `ℓ`: the spectral object, its total groups
`Total ℓ n ≃ Hⁿ(X_ℓ; ℤ)` (`totalCohomologyEquiv`), the first-quadrant stabilisation of
`E_r^{p,q}` for `r ≥ max p q + 2` to a successive quotient of the filtered total group
(`pageEquivStableEndpoint`, `stableEndpointEquivAssociatedGraded`), so that a vanishing total
group kills the late pages (`page_isZero_of_total`).  The structure `PageInputs ℓ` holds the two
inputs: `sections` (rank-one coordinates on `E₂^{0,b} = H⁰(B, Rᵇ f_* ℤ)`, `b = 1, 2, 3`) and
`totalVanishing` (`Hⁿ(X_ℓ; ℤ) = 0` for `1 ≤ n ≤ 4`).  From them: the bottom `d₂ : E₂^{0,1} → E₂^{2,0}`
is an isomorphism (`E₄^{0,1} = E₄^{2,0} = 0`), the second `d₂ : E₂^{0,2} → E₂^{2,1}` is an isomorphism
(`E₂^{3,0} = E₂^{4,0} = 0` from the sphere, `E₄^{0,2} = E₄^{2,1} = 0`), the third `d₂ : E₂^{0,3} → E₂^{2,2}` is
an isomorphism (`E₂^{3,1} = E₂^{4,0} = E₂^{4,1} = E₂^{5,0} = 0`, `E₅^{0,3} = E₄^{2,2} = 0`), and
`E₂^{1,1} = E₂^{1,2} = 0` (they reach pages three and four unchanged, where the total vanishing
kills them) — `Lib`'s `NatLowerEdge` lemmas; `PageInputs.packaging : Packaging ℓ` (right-edge
coordinates transported through the bijective differentials) and
`PageInputs.lowerTransfer : LowerDifferentialsBijectiveAndNeZero packaging.page`.

`Center/Native/ZeroCohomology.lean` (new, fully proved): `Hⁿ(X_0; ℤ) = 0` for `1 ≤ n ≤ 5`, constant-sheaf
cohomology, from the receipts — `H_k(X_0; ℤ) = 0` (P7) through the universal coefficient theorem (in
degree one with `H_0 = ℤ` from the path-connectedness given by P5), and the sheaf–singular comparison
on the zero member, locally contractible as a manifold (P4).

`Center/Native/Placeholders.lean`: the fields `packaging : ∀ ℓ, Packaging ℓ` and
`lowerTransfer_iff` are replaced by `sections : ∀ b ∈ {1,2,3}, E₂^{0,b}(X_0) ≃ₗ[ℤ] ℤ`
(`Placeholders.zeroInputs : PageInputs 0` is derived from it and the receipts),
`packagingNonzero : ∀ ℓ ≠ 0, Packaging ℓ` and `notTransfer : ∀ ℓ ≠ 0, ¬ transfer (packagingNonzero ℓ).page`;
`Placeholders.packaging ℓ` is derived at `ℓ = 0` and the placeholder otherwise, and
`Placeholders.lowerTransfer_iff : ∀ ℓ, transfer (packaging ℓ).page ↔ ℓ = 0` is a **theorem**
(`PageInputs.lowerTransfer` at `ℓ = 0`, `notTransfer` otherwise).  `W4W1/NativeCircuit.lean` is
unchanged.

## Old and new forms

Old P9: `packaging : ∀ ℓ, Packaging ℓ` (six coordinates and two vanishings per `ℓ`, all assumed).
New P9: for `ℓ = 0` the three left-edge coordinates only (`sections`); for `ℓ ≠ 0` as before
(`packagingNonzero`).  Old P10: `lowerTransfer_iff : ∀ ℓ, transfer ↔ ℓ = 0`.  New P10: `notTransfer`
for `ℓ ≠ 0` only; the `ℓ = 0` direction is proved.  The cohomological vanishing `Hⁿ(X_0; ℤ) = 0`,
`1 ≤ n ≤ 4`, that the abutment uses is derived from P4, P5, P7, so no new register entry.  Compared with
the old carrier's `W4W1/CenterLowerPage.lean` pattern: the independent `E₂^{2,0}` coordinate
(`R⁰ f_* ℤ = ℤ` and `H²(S²; ℤ) = ℤ`) is not needed — it is transported from `E₂^{0,1}` through the
bijective bottom differential — so no connected-fibre hypothesis on the cap enters; the sphere's
cohomological dimension replaces the two off-axis vanishings `H³(B, R¹)`, `H⁴(B, R¹)` and the
`R⁰`-column vanishings `E₂^{3,0}`, `E₂^{4,0}`, `E₂^{5,0}` of the old carrier at once.

## Check lines

`lake build Center Center.Proof.AxiomAudit W4W1` (guarded wrapper) → `Build completed successfully (9608 jobs)`
(after `ZeroCohomology.lean`: `9609 jobs`); 232 (then 235) probes, all standard, no `sorryAx`.
`closure_count W4W1.NativeCircuit Center.Native.mathoverflow_1973_of_native Hopf` → `104274 constants, 0 from modules with prefix Hopf`
(after `ZeroCohomology.lean`: `105888 constants, 0`; the closure now contains the abutment, sphere and comparison material).
`scripts/lib_stock_census.py --check` → `ratchet PASS: 38 <= baseline 1648`.  Isolation greps empty.
