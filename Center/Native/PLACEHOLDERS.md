# Placeholder register of the native center

Every hypothesis of the final theorems `Center.Native.native_threeStepCircuit` and
`Center.Native.mathoverflow_1973_of_native` (`W4W1/NativeCircuit.lean`) is a field of
`Center.Native.Placeholders` or of `Center.Native.AnalyticRealization`
(`Center/Native/ClosedCenter.lean`).  No `sorry`, `axiom` or `opaque` stands in anywhere; the
placeholders are visible in the statements.  This register lists each one with its mathematical
content, where it is consumed, and a size estimate (seat-weeks of a single Lean seat at the pace
of the `W4W1` development).  Shrinking this list is the work of Stages 3 and 4 and after.

| # | field | statement | paper | consumed by | estimate |
|---|---|---|---|---|---|
| P1′ | `Placeholders.baseFixedPointConjugate : BaseFixedPointConjugate` | a nontrivial `g ∈ Γ = ℤ/3 * ℤ/4` with a fixed point in `ℍ` is conjugate to `a₁^k` (`0<k<3`) or `a₂^k` (`0<k<4`) | the stabiliser of a point of `ℍ` in `Δ(3,4,∞)`: discreteness (elliptic elements of a discrete group have finite order) + the torsion theorem for free products (every element of finite order of `A * B` is conjugate into `A` or `B`; not in Mathlib — `Monoid.CoprodI` normal forms are) | `LatticeData.isCancelSMul_of_baseFixedPointConjugate` (freeness of the deck action for **every** rank, `Center/Native/DeckGroupStructure.lean`), hence the covering-map structure of `X° ← ℍ × ℝⁿ` | 2–4 weeks given P2 (the discreteness half is P2's content); the free-product half is 1–2 weeks of normal-form work. **Replaces P1**: the fibre side (Lemma 2.4, the structure of the deck group as affine lifts) is proved |
| P2 | `Placeholders.openCenter.properlyDiscontinuous` | `ProperlyDiscontinuousSMul DeckGroup (ℍ × ℝ⁴)` | discreteness of `Δ(3,4,∞)` in `PSL₂(ℝ)` (Poincaré's polygon theorem for one explicit triangle; the `Lib/Geometry/Hyperbolic` and `W4W1/Native*` work of Sep–Oct 2026 aims at this) and the lift to the extension by the cocompact `Λ` | `OpenCenterHypotheses.t2Space`, `isCoveringMap` | months; the single largest unformalised input |
| P3 | `Placeholders.closed : ClosedCenter` (the data fields `Space`, `inclusion`, `inclusion_isOpenEmbedding`, `isCompact_compl_range`, compactness, Hausdorffness, second countability) | the cusp-capped family `X_ℓ = X° ∪_{φ₀ ∘ s_ℓ} N₀` | Constr. 2.5 (the toric cap `N₀`), Lemma 2.6, Constr. 2.7 (the gluing; the shear `s_ℓ` itself is done: `cuspShear`, `shearVector_succ`); the identification of the cusp end of `X°` with `MT(M₀) × (0, ε)` | everything about `X_ℓ` | months (the old proof's `CuspFilling` is 2,300 constants, `GlobalAssembly` 491) |
| P4 | `ClosedCenter.Model`, `chartedSpace`, `isManifold`, `finrank_model` | `X_0` is a closed smooth six-manifold | Constr. 2.7 ("closed oriented smooth six-manifold") | `W2 → W1` (`MorseCells.built_of_compact_smooth_manifold`, `homeomorphic_sixSphere_of_homotopySixSphere`) | medium once P3 exists: the smooth structure on `X°` is Lib's `CoveringQuotient.chartedSpace` from P1–P2, the cap's is toric |
| P5 | `ClosedCenter.Receipts.simplyConnected_zero` | `SimplyConnectedSpace (X_0)` | Prop. 4.2 at `ℓ₀ = 0`: `π₁(X°) = DeckGroup` (covering with contractible total space), van Kampen with Lemma 2.6, the presentation (4.5), `coker R₀ = 0` (done: `R_isUnit_iff`) | `W3 → W2` | large (the native van Kampen of `W4W1/CenterNativeFundamentalGroup.lean` for the old carrier took ~40 modules) |
| P6 | `ClosedCenter.Receipts.ell_eq_zero_of_simplyConnected` | `SimplyConnectedSpace (X_ℓ) → ℓ = 0` | Prop. 4.2: `π₁(X_ℓ) ↠ coker R_ℓ = ℤ/|p|` | `W2 → W3`, `W2 → W1` | large-medium (`W4W1/CenterResidualCharacter.lean` is the old-carrier analogue) |
| P7 | `ClosedCenter.Receipts.homology_subsingleton` | `H_k(X_0; ℤ) = 0`, `0 < k < 6` | `k ≤ 3`: Lemma 4.11 forward from P10, or Hochschild–Serre for `DeckGroup` plus Mayer–Vietoris with the cap; `k = 4, 5`: Poincaré duality (not in `Lib`) or the native cell computation of `W4W1/CenterChargedAssembly.lean` | `W2 → W1` (Hurewicz) | large |
| P8 | `ClosedCenter.Receipts.homologySix` | `H₆(X_0; ℤ) ≅ ℤ` | orientation | `W2 → W1` | medium |
| P9 | `Placeholders.page : ℤ → Data` | the three-column lower page of `X_ℓ`, for every `ℓ` | the Leray page of `f : X_ℓ → S²` (Lemma 4.7: the groups are `ℓ`-independent, `ℤ(12γ), ℤ(2q), ℤ(2γuw)` and `ℤω, ℤωδ̄, ℤω[γδ]`, the middle column zero); the native projection `X° → ℍ/Γ` is definable now, its compactification to `S²` is part of P3 | `W2` | medium-large (the `Lib.CategoryTheory.Sites.Leray` machinery and `W4W1/CenterPageEntrance`–`CenterLerayAbutment` show the shape, at `ℓ = 0` only) |
| P10 | `Placeholders.lowerTransfer_iff : ∀ ℓ, transfer (page ℓ) ↔ ℓ = 0` | Corollary 4.10: the lower differentials of the page of `X_ℓ` are bijective (and `d₂^{0,3} ≠ 0`) iff `p = 12ℓ - 1` is a unit | Props. 4.8, 4.9 (`d₂ = ×p` on all three lines, for every `ℓ`); forward needs the multiplicative structure of the Leray spectral sequence, absent from Mathlib and `Lib` | `W2`, `W3 → W2`, `W2 → W3`, `W1 → W2` | research-level; **not** derivable backward from `H^*(X_0)` alone (the `ℓ ≠ 0` direction needs `d₂^{0,1} = ×p` with `p ≠ ±1`) |
| P11 | `AnalyticRealization P.closed` | a complex atlas with `C¹` transitions on `X_0` | Interface 2.3 (the paper imports it; the old proof's `Hopf/Proof/LCP` constructs it) | `mathoverflow_1973_of_native` only | not a target of this programme: it *is* the old analytic proof |

Dependencies among placeholders: P1′, P2 → (smooth structure of `X°`); P3 → P4, P9; P5–P8 need P3;
P10 needs P9.  Discharged, hence **not** in the register: Lemma 2.4's arithmetic in any rank
(`Torus.lean`), the relations of the deck group and its description as affine lifts
(`OpenCenter.lean`, `DeckGroupStructure.lean`: `DeckGroup ≤ AffineLift`, the torus action of `Γ`,
the monodromy representation `linRep`), the explicit `(3,4,∞)` matrices with their orders and the
parabolic product (`HyperbolicBase.lean`), the shear and its equivariance (`CuspShear.lean`).
Round 2 (2026-10-12): P1 → P1′; P9, P10 restated for the `ℓ`-family of pages.
