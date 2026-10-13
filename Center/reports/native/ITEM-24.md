# Item 24 — P3 retired: the toric cap is the cusp data of the native center (round 10)

Seat: Claude Fable 5.1 (model ID `claude-fable-5-1`).  Branch `center/native`, worktree
`/home/goblin/hopf-center`, base of the item `c7088098` (the toric cap `toricCuspData`, `CAP-1.md`).

## What changed

`Center/Native/Placeholders.lean`: the field `cusp : CuspData` is gone.  The cusp data of the
native center is the definition

```
def toricCusp : CuspData := ToricCap.toricCuspDataHalf        -- R = 1/2
abbrev toricCuspCap : CuspCapData := toricCusp.toCuspCapData
```

and every remaining field of `Placeholders` (`smooth`, `homology`, `sections`, `packagingNonzero`,
`notTransfer`) is stated on `toricCuspCap`.  The radius: nothing downstream needs a particular `R`
(`ClosedCenterGluing`, `Projection`, `LowerPage`, `ZeroCohomology`, `ClosedCenterFundamentalGroup`
are all generic in `C : CuspData` and use only `C.R_pos`, `C.half_le_R`); `1/2` is the smallest
radius with precise invariance proved, and `toricCuspDataHalf` was the instance CAP-1 named.

New unconditional statements (no `Placeholders` argument):

* `ToricClosed ℓ := toricCuspCap.Glued ℓ` — the toric closed center `X_ℓ = X° ∪_{φ₀ ∘ s_ℓ} N₀`,
  compact, Hausdorff, second countable (instances of `ClosedCenterGluing.lean` apply);
* `toricProjection ℓ : ToricClosed ℓ → CompactBase`, `continuous_toricProjection`;
* `toric_fundamentalGroupCharacter_surjective ℓ : Function.Surjective (CuspData.fundamentalGroupCharacter toricCusp ℓ)`
  — `π₁(X_ℓ) ↠ ℤ/|12ℓ - 1|`;
* `toric_simplyConnectedSpace_zero : SimplyConnectedSpace (ToricClosed 0)` (the former P5);
* `toric_ell_eq_zero_of_simplyConnected ℓ : SimplyConnectedSpace (ToricClosed ℓ) → ℓ = 0` (the former P6).

`W4W1/NativeCircuit.lean` is unchanged: its statements are in terms of `P.closed.Space ℓ` and
`P.page ℓ`, and `P.closed.Space ℓ = toricCuspCap.Glued ℓ` by `rfl` (`Placeholders.closed_Space`).
Before/after of the final theorem: textually identical,
`mathoverflow_1973_of_native (P : Placeholders) (A : AnalyticRealization P.closed) : ∃ atlas …`;
the type `Placeholders` has one field fewer.

`Center/Native/PLACEHOLDERS.md`: the P3 row is gone, the inhabitation row of `CuspData` says
"inhabited" with the instance, P4's estimate is updated, the dependency paragraph says that the
cap and `X_ℓ` with its `π₁` receipts are unconditional.  `Center/Proof/AxiomAudit.lean` probes the
seven new declarations.

## Conventions: CAP-1 against ITEM-23

The two seats' conventions were compared on every point where a choice was made.  The fields of
`CuspData` force agreement wherever a statement could be affected; the rest is one automorphism
of `ℤ²` which no statement sees.

1. **Mapping torus.**  Both use the code's `MappingTorus = (T⁴ × ℝ)/⟨glueHomeo⟩` with
   `glueHomeo (x, s) = (g₀ x, s + 1)`, `g₀ = x ↦ M₀ x + c₀` (`CuspShear.lean`).  The cap's
   `collar` descends through it because `affineParam (g₀ x, s + 1, r) = affineParam (x, s, r)`
   (`affineParam_glue`), i.e. the exchange `-B₀` and the affine isotopy were chosen precisely so
   that one turn of the height argument is `g₀` in this convention.  No difference.
2. **Collar coordinate and orientation of the end.**  ITEM-23/`CuspCapData`: in the cusp end of
   `X°` the depth is `t = R / im w`, `t → 0` is the cusp, the inner half `t ≤ 1/2` is closed in
   `X°`; in the cap the outer half `t ≥ 1/2` is closed and `t → 0` is the core.  CAP-1: the collar
   coordinate is `r = |t_height|`, the central fibre is `r = 0`, the inner cap `{|t| ≤ 1/2}`.  The
   fields `isClosed_outer`, `isCompact_innerCap` are proved for this `r`, so the orientations
   agree (`collar_image_outer`, `collar_image_compl`).  CAP-1's note that the depth is matched
   "directly, not through `e^{-4πR/r}`" is a choice of parametrisation of `(0,1)` only; the field
   `capProjection_collar : capProjection (collar q) = baseCuspEnd R (mtProj q.1, q.2)` fixes it,
   and the projection `X_ℓ → ℍ/Γ ∪ {cusp}` of ITEM-16 is the one built from this field.  For P4
   the choice matters only through the smoothness of the overlap, which holds for `r = R / im w`
   (real-analytic in `im w`).
3. **Angle.**  The cap's `s = arg t / 2π` is the mapping-torus coordinate `mtProj q.1` by
   `capProjection_collar`, and the base cusp end `baseCuspEnd R (s, t) = baseMk (horoPoint R s t)`
   with `re w = s/2` matches the cusp end of `X°` (`baseProjection_cuspEnd`).  No difference.
4. **Shear side.**  ITEM-23 put the shear on the cap side, `Glued ℓ = Glue cuspEnd (collar ∘ s_ℓ⁻¹)`
   (the paper's `φ₀ ∘ s_ℓ`), after `center/native@8fd49882`; CAP-1 merged that commit and its
   `collar` is the unsheared collar, as `CuspData.collar` asks.  No difference.
5. **The identification `π₁(N₀) ≅ ℤ²` — the one genuine difference.**  ITEM-23 reads
   `π₁(N₀) ≅ ⟨ã₀, Λ⟩ / torusMeridianClosure ≅ ℤ²` through the bar character
   `ã₀^k t_m ↦ (m₀, m₁)` (`CapFundamentalGroup.lean`, `barCharacter`); CAP-1 computes the collar
   on `π₁` as `collarChar = exchange ∘ barCharacter : t_l ↦ (-l₁, l₀)`, the deck group `Λ̄` of
   `Y_{<1} → N₀` in its own coordinates (the exchange is the `-B₀` of item 1).  The two differ by
   the automorphism `(a, b) ↦ (-b, a)` of `ℤ²`.  `CuspData` does **not** carry an identification
   of `π₁(N₀)` with `ℤ²`: its fields are `collar_surjective` and `collar_ker` (kernel =
   `torusMeridianClosure`), both invariant under automorphisms of the target, and
   `ker_collarChar = torusMeridianClosure` is what CAP-1 proves.  Hence
   `CuspData.capFundamentalGroupEquiv` (built from the fields through `barCharacter`) and CAP-1's
   `capEquiv` (built from the covering) are two isomorphisms `π₁(N₀) ≃* ℤ²` differing by that
   automorphism; nothing downstream (van Kampen in `ClosedCenterFundamentalGroup.lean`, the
   charge character) uses either beyond the kernel and surjectivity.  No statement is affected;
   nothing to fix.
6. **Radius.**  CAP-1 provides every `R ≥ 1/2`; ITEM-23's `CuspData` has the field `half_le_R`.
   The instance fixes `R = 1/2`; `cuspEnd R` and `baseCuspEnd R` are the ones at that radius
   throughout the glued family.

## Check lines

* `lake build Center Center.Proof.AxiomAudit W4W1` (guarded wrapper, `taskset -c 0-11`) →
  `Build completed successfully (9627 jobs)`; 321 probes, all within
  `[propext, Classical.choice, Quot.sound]`, no `sorryAx`.
* `closure_count W4W1.NativeCircuit Center.Native.mathoverflow_1973_of_native Hopf` →
  `107840 constants, 0 from modules with prefix Hopf`.
* `python3 scripts/lib_stock_census.py --check` → `ratchet PASS: 38 <= baseline 1648`.
* Isolation greps (`^import Hopf` in `Center/`; `^import Shared|Hopf|Center|W4W1` in `Lib/`) → empty.
* `grep -rn "sorry\|axiom \|opaque \|native_decide" Center/Native/Placeholders.lean` → empty.
* The shared package checkout unchanged (the wrapper checks).
