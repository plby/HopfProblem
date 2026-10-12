# Item 13 — the cusp end of `X°` as a horoball quotient (round 4, step (b))

Seat: Claude Fable 5.1 (model ID `claude-fable-5-1`).  Branch `center/native`, base of the item `23c66ff6`.

## What was built

`Center/Native/CuspCoordinate.lean` (new, fully proved):

* `ell₁_mul_ell₂_val`: the product `ell₁ ell₂` as the explicit matrix
  `[[-(√2+3)/2, (2√2+3)/2], [-1/2, (√2-1)/2]]` (trace `-2`, as in `trace_ell₁_mul_ell₂`);
  `ell₀ := (ell₁ ell₂)⁻¹` is the action of the cusp loop `a₀` (`baseAction_a₀`).
* The horocyclic coordinate `cuspCoord : ℍ ≃ₜ ℍ`, `z ↦ -1/(z - c₁)` with `c₁ = 1 + √2` the
  parabolic fixed point (`cuspCoordMat = [[0, -1], [1, -c₁]]`), and the conjugation
  `cuspCoordMat * ell₀ = -halfTranslation * cuspCoordMat` (`cuspCoordMat_mul_ell₀`, proved as the
  matrix identity `-T_{1/2} · cuspCoordMat · (ell₁ ell₂) = cuspCoordMat`, no inverses).  Hence
  **`a₀` is the translation `w ↦ w + 1/2` in the coordinate `w`** (`cuspCoord_ell₀`,
  `cuspCoord_a₀_zpow` for all powers; `sl_neg_smul`: `-g` acts as `g`).
* Horoballs `horoball R = {im w > R}`, open, invariant under `⟨a₀⟩`
  (`baseAction_a₀_zpow_mem_horoball_iff`).
* The hypothesis `HoroballPreciselyInvariant R : ∀ g z, z ∈ B_R → g z ∈ B_R → g ∈ ⟨a₀⟩` (P3a).

`Center/Native/CuspEnd.lean` (new, fully proved except where `HoroballPreciselyInvariant` is an
explicit hypothesis):

* `liftHomeo₀_apply`: `ã₀ (z, v) = (a₀ z, M₀ v + c₀)` with `paperData.linRepReal a₀ = M₀ℝ`.
* The horocyclic data `cuspData (z, v) = ([v], 2 re w)` and height `cuspHeight = im w`;
  `cuspData_liftHomeo₀ : cuspData ∘ ã₀ = glueHomeo ∘ cuspData` — **the cusp lift is the gluing map
  of the mapping torus `MT(g₀)` in these coordinates** — and `Λ` fixes the data; both are
  height-preserving.  `cuspData_liftHomeo₀_zpow` for all powers.
* The cusp subgroup `cuspSubgroup = ⟨ã₀, Λ⟩ ≤ DeckGroup`; invariance of the class of the data and of
  the height under it by closure induction (`cuspData_mk_eq_of_mem`).
* `HoroTotal R = B_R × ℝ⁴` with the action of `⟨ã₀, Λ⟩`, the quotient `CuspEnd R`, the induced
  continuous open map `cuspEndToOpen R : CuspEnd R → X°`.
* The fibre half of embeddedness, proved: an affine lift of `1` is a lattice translation
  (`LatticeData.eq_translationHomeo_of_isAffineLift_one`), powers of affine lifts are affine lifts
  (`LatticeData.isAffineLift_zpow`), hence a deck transformation over `a₀^k` lies in `⟨ã₀, Λ⟩`
  (`mem_cuspSubgroup_of_isAffineLift_a₀_zpow`).  With P3a: `cuspEndToOpen_injective`.
* Horocyclic coordinates `horoCoord R : B_R × ℝ⁴ ≃ₜ (ℝ⁴ × ℝ) × (0,1)`,
  `(z, v) ↦ ((v, 2 re w), R / im w)` (deep in the cusp is `t → 0`).
* **The identification `cuspEndHomeo R : CuspEnd R ≃ₜ MT(g₀) × (0,1)`**, proved: the parametrisation
  descends (invariance), is continuous and open (`toTorus` and the orbit quotients are open maps),
  surjective, and injective — if two points have the same data class and height then
  `ã₀^k` carries one to the other up to a lattice translation (`cuspEndParamQuot_injective`).
* `cuspEnd R : MT(g₀) × (0,1) → X°`, continuous and **open** (proved); an open embedding under P3a
  (`cuspEnd_isOpenEmbedding`); `cuspEnd_image_inner`: its inner half `t < 1/2` is the image of the
  deeper horoball `B_{2R}`.

`Center/Native/ClosedCenterGluing.lean`: new structure `CuspData` (P3 sharpened) with fields
`R`, `R_pos`, `preciselyInvariant` (P3a), the cap with collar (P3b), `isCompact_core :
IsCompact (openCenterMk '' {p | p.1 ∈ horoball (2R)})ᶜ` (P3c); `CuspData.toCuspCapData` builds the old
`CuspCapData` from it, with `cuspEnd := cuspEnd R` — the `cuspEnd` field is no longer assumed.
`Placeholders.cusp : CuspData`; `Placeholders.closed` goes through `toCuspCapData`.  `Collar` moved
to `CuspEnd.lean`.  `HomeomorphAction.lean`: every subgroup of `X ≃ₜ X` acts continuously
(instance).

## Old and new forms of P3

Old (`Placeholders.cusp : CuspCapData`): an *assumed* open embedding `cuspEnd : MT(g₀) × (0,1) → X°`,
the cap with collar, compactness of the complement of `cuspEnd '' {t < 1/2}`.

New (`Placeholders.cusp : CuspData`): a radius `R > 0` with precise invariance of `B_R` under `⟨a₀⟩`
in `Γ` (P3a), the cap with collar (P3b), compactness of the complement of the image of `B_{2R}` in
`X°` (P3c).  The cusp end is now the definition `cuspEnd R = (B_R × ℝ⁴)/⟨ã₀, Λ⟩ ≅ MT(g₀) × (0,1)`;
its continuity, openness and the identification are proved; injectivity is exactly P3a.

## Mathematical content of what remains (P3a, P3c)

P3a follows from P2′ (discreteness of `Γ`): in the coordinate `w` the group contains the translation
`w ↦ w + 1/2`; by Shimizu's lemma every `[[a, b], [c, d]] ∈ Γ` with `c ≠ 0` has `|c| · 1/2 ≥ 1`, so
`im (g w) · im w = im w² / |c w + d|² ≤ 1/c² ≤ 1/4`, and `B_R` for `R ≥ 1/2` meets its translate under
such `g` in nothing.  The elements with `c = 0` form `Stab_Γ(∞)`, which equals `⟨a₀⟩` because the two
ideal vertices `±c₁` of the fundamental quadrilateral form one cusp cycle with cycle transformation
`a₀` (this is the part of Poincaré's theorem that identifies cusp stabilisers; a discrete group
containing a parabolic cannot contain a hyperbolic with the same fixed point).  Neither Shimizu's
lemma nor the stabiliser identification is in Mathlib; both are estimates in `SL(2,ℝ)` and belong
with P2′.

P3c (the compact core) is the compactness of `(ℍ ∖ Γ·B_{2R})/Γ`, i.e. of the truncated fundamental
domain, again from the fundamental domain.

The isotopy of the affine cusp map to the linear `M₀` of the paper's Lemma 2.6 is no longer needed:
`MappingTorus` is `MT(g₀)` (item 12) and the cusp end is identified with it on the nose.

## Check lines

`lake build Center Center.Proof.AxiomAudit W4W1` → `Build completed successfully (9595 jobs)`;
all probes standard (`[propext, Classical.choice, Quot.sound]`), no `sorry`.
`scripts/lib_stock_census.py --check` → `ratchet PASS: 38 <= baseline 1648`.
Isolation greps (`import Shared|Hopf|Center|W4W1` in `Lib/*.lean`, `import Hopf|Center` in `Shared`,
`import Hopf` in `Center`): empty.
`closure_count W4W1.NativeCircuit Center.Native.mathoverflow_1973_of_native Hopf` → `88305 constants, 0 from modules with prefix Hopf`.
