# Item 17 — discreteness of `Δ(3,4,∞)`: P2′ proved (round 6, the fundamental-domain cluster, first step)

Seat: Claude Fable 5.1 (model ID `claude-fable-5-1`).  Branch `center/native`, base of the item `34c521f0`.

## What was built

`Center/Native/BaseFaithful.lean`: the five inclusion lemmas are restated with the single circle
inequality each proof actually used (`ell₁_smul_mem_of_lt : |z - c₁| < r₁ → ell₁ z ∈ pingX₁`,
`ell₁_sq_smul_mem_of_lt : |z + c₁| < r₁ → …`, `ell₂_smul_mem_of_lt : |z - 1| > √2 → ell₂ z ∈ pingX₂`,
`ell₂_cube_smul_mem_of_lt : |z + 1| > √2 → …`, `ell₂_sq_smul_mem_of_lt` with both); the old
statements are corollaries.

`Center/Native/BaseDiscrete.lean` (new, fully proved):

* `pingRegion`: strictly inside both large circles and strictly outside both small circles — open,
  contains `2i`, disjoint from `pingX₁ ∪ pingX₂`; the generators move it into the ping-pong sets
  (`pingPong_region`), so the ping-pong word lemma (Mathlib's `lift_word_ping_pong` for the rest of
  the word) gives `lift_word_region : w.prod · pingRegion ⊆ pingSet w.head` for every nonempty
  reduced word, hence `disjoint_smul_pingRegion : g ≠ 1 → g · pingRegion ∩ pingRegion = ∅` in `Γ`.
* `properlyDiscontinuousSMul_of_free_open` (generic): a group of isometries of a proper metric space
  with a nonempty open set `F` of pairwise disjoint translates acts properly discontinuously.  For
  `x₀ ∈ F` and `ε` with `B(x₀, ε) ⊆ F`: the orbit points `g x₀` are `ε`-separated (two within `ε`
  put `g'⁻¹ g x₀` in `F ∩ g'⁻¹g F`), the `g` with `gK ∩ L ≠ ∅` send `x₀` into the closed ball of
  radius `r_K + r_L`, which is compact, and a finite `ε/2`-net of it injects the set of such `g`.
* `instProperlyDiscontinuousSMulΓ : ProperlyDiscontinuousSMul Γ ℍ` (ℍ is a proper metric space in
  Mathlib, `Γ` acts by isometries — `baseAction_dist`), and `baseDiscreteness : BaseDiscreteness`.

`Placeholders` loses the field `baseDiscreteness`; `Placeholders.openCenter` is now unconditional.
Consequences already in the tree, now theorems without hypothesis: freeness of the deck action,
`X° → X°/…` a covering map and `X°` Hausdorff, `π₁(X°) ≅ Γ̃`, Hausdorffness of every `X_ℓ`.

## Old and new forms

Old: `Placeholders.baseDiscreteness : BaseDiscreteness` (P2′, "Poincaré's polygon theorem for the
`(3,4,∞)` quadrilateral, months").  New: the theorem `Center.Native.baseDiscreteness`, by the free
region of the ping-pong — no fundamental domain, no polygon theorem.  What the polygon theorem would
add beyond discreteness (the fundamental domain itself: `Stab(c₁) = ⟨a₀⟩` for P3a, the truncated
quotient compact for P3c, `ℍ/Γ ≃ ℝ²`) remains.

## Check lines

`lake build Center Center.Proof.AxiomAudit W4W1` (guarded wrapper) → `Build completed successfully (9600 jobs)`;
188 probes, all standard, no `sorryAx`.
`closure_count W4W1.NativeCircuit Center.Native.mathoverflow_1973_of_native Hopf` → `98991 constants, 0 from modules with prefix Hopf`.
`scripts/lib_stock_census.py --check` → `ratchet PASS: 38 <= baseline 1648`.  Isolation greps empty.
