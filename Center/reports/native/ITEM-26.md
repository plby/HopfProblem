# Item 26 — the left-edge coordinates at `ℓ = 0` and the cusp specialisation: statements, the central fibre, estimates (round 10)

Seat: Claude Fable 5.1 (model ID `claude-fable-5-1`).  Branch `center/native`, worktree
`/home/goblin/hopf-center`, base of the item `05bc0f94` (item 25).  This item is the "if time
remains" part of the brief: the pieces are large (the register says seat-weeks), so this receipt
fixes the statements precisely against the now concrete cap, builds the one thing that is cheap
and consumed by the statements (the central fibre, `Center/Native/ToricCap/CentralFibre.lean`),
and registers the rest with estimates.  No placeholder was added; `Placeholders` keeps its four
fields.

## What the field `sections` says

`Placeholders.sections : ∀ i : Fin 3, toricCuspCap.E₂ 0 0 i.succ ≃ₗ[ℤ] ℤ`, where
`E₂ 0 a b = Hᵃ(ℍ/Γ ∪ {cusp}, Rᵇ(projection 0)_* ℤ)` is the literal Leray term of `Lib`'s
resolution Postnikov construction (`LerayPage.lean`): `H⁰(S², R^b f_* ℤ) ≅ ℤ` for `b = 1, 2, 3`
(the paper's Lemma 4.7: `ℤ(12γ)`, `ℤ(2q)`, `ℤ(2γuw)`).  ITEM-23 split it into

* **(i)** over the regular locus `B° = (ℍ \ cone points)/Γ ⊆ S²`, `R^b f_* ℤ` is the local system
  `∧^b V` of the principal `Γ`-cover (monodromy `∧^b T_i`), whose global sections are the
  invariants `ℤγ, ℤq, ℤγuw` (proved: `LatticeTable.lean`, `LatticeTableHigher.lean`);
* **(ii)** no sections supported at the three special points, i.e. `R^b f_* ℤ ↪ j_* L^b`: at the
  cone points `H^b(T⁴/C_m) ↪ H^b(T⁴)` (Lemma 4.5, torsion-freeness), at the cusp the
  specialisation `H^b(W) ≅ (∧^b V)^{T₀}` (Lemma 4.4, `cuspSpecialization`);
* **(iii)** the extension of `12γ, 2q, 2γuw` across the three special points (Lemma 4.5's index
  table).

## (i) The stalk formula over the regular locus, as a Lean statement

For `x ∈ B°` lifting to `z ∈ ℍ` with trivial stabiliser, the stalk of `R^b(projection 0)_* ℤ`
at `x` is `H^b(T⁴; ℤ) ≅ ∧^b ℤ⁴`, and the sheaf restricted to `B°` is the local system of the
principal cover `ℍ° → B°` with the `Γ`-module `∧^b V` (`Lib/Topology/Sheaves/PrincipalCoverLocalSystem.lean`,
whose `globalSectionsEquivInvariantCoefficients` then gives `Γ(B°, L^b) ≃ (∧^b V)^Γ`).  The route
the old carrier took (`W4W1/CenterRegularH1Monodromy.lean` and neighbours, some forty files) and
which `Lib` supports:

1. **Local triviality.**  For `z ∈ ℍ` with `Stab_Γ(z) = 1` there is an open `V ∋ z` with
   `gV ∩ V = ∅` for `g ≠ 1` (proper discontinuity, `BaseDiscrete.lean`, plus freeness at `z`), and
   `openCenterMk` induces a homeomorphism `V × T⁴ ≃ₜ projection⁻¹(baseMk '' V)` over `baseMk '' V`
   (injectivity: a deck element identifying two points over `V` lies over `1 ∈ Γ`, hence is a
   translation, `DeckGroupStructure.lean`; the fibre description `Tⁿ/Stab(h)` of
   `BaseProjection.lean` is the pointwise form).  Not in the tree; one seat-day.
2. **Fibre independence.**  `H^b(V × T⁴; ℤ) ≅ H^b(T⁴; ℤ)` for contractible `V` (homotopy
   invariance of constant-sheaf cohomology): `Lib/Topology/Sheaves/ConstantProductPositiveFibreIndependence.lean`
   has it under compactness, Hausdorffness, metrisability and local contractibility of the factors
   — for a closed disc `V` and `T⁴`; the stalk is the colimit over the open discs, where
   `Lib/CategoryTheory/Sites/Leray/FibreStalkEvaluation/Stalk.lean` (`derivedStalkEvaluation_isIso_of_local_lift_kill`)
   gives the criterion.  Two to three seat-days of adaptation.
3. **The local system and its monodromy.**  Identify `R^b f_* ℤ|_{B°}` with
   `PrincipalCoverLocalSystem.sheaf` of `ℍ° → B°` and `M = ∧^b V` with `Γ` acting by `∧^b T_i`
   (`cohomologyRep`), through `H^b(T⁴; ℤ) ≅ ∧^b ℤ⁴` (`Lib/AlgebraicTopology/SingularHomology/Torus.lean`
   for homology; the cohomology side through `Lib`'s universal coefficients) and the naturality of
   the deck translations (`PrincipalCoverLocalSystem/DeckTranslate.lean`).  One seat-week.

Then `Γ(B°, L^b) ≃ (∧^b V)^Γ`, and `LatticeTable*.lean` computes the invariants.  Total for (i):
about two seat-weeks; (ii) and (iii) are of the same order each.

## `cuspSpecialization` (Lemma 4.4), with the concrete cap

The central fibre is now a definition: `ToricCap.centralFibre = {p : Cap ∣ capHeight p = 0}`
(`Center/Native/ToricCap/CentralFibre.lean`), with

* `capProjection_preimage_cuspPoint : capProjection R hR ⁻¹' {cuspPoint} = centralFibre` — the
  fibre of `projection 0 : X_0 → S²` over the cusp point is `W` (through `capInclusion`);
* `centralFibre_eq_compl_range_collar` — `W` is the complement of the torus part;
* `isClosed_centralFibre`, `isCompact_centralFibre` (inside the compact inner cap),
  `centralFibre_nonempty`.

The statement of Lemma 4.4 for the Lean objects: for `b = 1, 2, 3`,

```
(R^b (projection 0)_* ℤ)_{cuspPoint} ≅ H^b(W; ℤ) ≅ (∧^b V)^{T₀}
```

where `(R^b f_* ℤ)_{cusp} = colim_{ε} H^b(capProjection⁻¹ {|t| < ε}; ℤ)` (the neighbourhood
basis `{|t| < ε}/Λ̄ ∪ (the cusp end of X° of depth < ε)` of the cusp point, `FibreStalkEvaluation`),
the first isomorphism is the restriction to the fibre, and `T₀ = cohomologyRep a₀` is the
unipotent cusp monodromy.  The first isomorphism is the geometric content: the neighbourhoods
`{|t| < ε}/Λ̄` deformation-retract onto `W` (Clemens's retraction for the semistable degeneration;
in the toric charts the retraction is not the radial scaling, which is not chart-compatible — it
must be built from the moment-map / the `|t|`-flow, which is where the work is), and then
`H^b` of the retract is `H^b(W)`.  The second is the computation of `H^b(W)` for the degree-six
toric surface with opposite boundary curves identified — a cell computation on the fan (the
invariants of `T₀` on `∧^b V`, with `γ ∈ (∧^1)^{T₀}`, are in `LatticeTable*.lean` already).
Both halves are several seat-days to a week each; nothing consumes them before (i), so this item
builds only the object `W` and records the statement.

## What was built

`Center/Native/ToricCap/CentralFibre.lean` (fully proved, 90 lines).  `Center.lean` and
`Center/Proof/AxiomAudit.lean` updated.  No change to `Placeholders`.

## Check lines

* `lake build Center Center.Proof.AxiomAudit W4W1` (guarded wrapper, `taskset -c 0-11`) →
  `Build completed successfully (9636 jobs)`; 343 probes, all within
  `[propext, Classical.choice, Quot.sound]`, no `sorryAx`.
* `closure_count W4W1.NativeCircuit Center.Native.mathoverflow_1973_of_native Hopf` →
  `108407 constants, 0 from modules with prefix Hopf`; `scripts/lib_stock_census.py --check` →
  `ratchet PASS: 38 <= baseline 1648`.
* `grep -rn "sorry\|axiom \|opaque \|native_decide" Center/Native/ToricCap/CentralFibre.lean` → empty.
* Isolation greps, census and closure count as in `ITEM-25.md` (`PROGRESS.md` has the head's values).
