# Item 25 — P4 discharged: `X_0 = X° ∪ N₀` is a smooth six-manifold (round 10)

Seat: Claude Fable 5.1 (model ID `claude-fable-5-1`).  Branch `center/native`, worktree
`/home/goblin/hopf-center`, base of the item `11b513c7` (item 24).  Everything under
`Center/Native/Smooth/` is proved; `Placeholders` loses the field `smooth`.

## Deliverable

`Center.Native.ToricCap.toricSmoothZero (R : ℝ) (hR : 1/2 ≤ R) :
(toricCuspData R hR).toCuspCapData.SmoothZero` and its instance
`Center.Native.toricSmoothZero` at `R = 1/2` (`Center/Native/Smooth/ClosedCenter.lean`): a
`ChartedSpace ModelSpace (Glued 0)` with `ModelSpace = ℂ³` (`Module.finrank ℝ ℂ³ = 6`,
`finrank_V`) and `IsManifold 𝓘(ℝ, ℂ³) ∞ (Glued 0)`.  The structure `SmoothZero` of
`ClosedCenterGluing.lean` was not changed.  `Placeholders` now has the four fields `homology`,
`sections`, `packagingNonzero`, `notTransfer`; `Placeholders.closed` uses `toricSmoothZero`.
`W4W1/NativeCircuit.lean` is unchanged (its statements are in terms of `P.closed.Space ℓ`).

## The modules (all in `Center/Native/Smooth/`)

* `QuotientManifold.lean` — the quotient of a manifold by a smooth quotient covering is a
  manifold, over any nontrivially normed field: `Lib`'s `CoveringQuotient.chartedSpace` is
  field-free, its `isManifold`, `contMDiff_project`, `contMDiff_of_comp`, `contMDiffOn_of_comp`
  are stated over `ℂ`; this module restates them with `𝕜` (proofs verbatim) and adds
  `contMDiffOn_of_comp_of_image`: a map out of the quotient is smooth on `q '' S` when its lift
  is smooth on the open `S`, the deck transformations carrying smoothness to the rest of the
  preimage.  **`Lib` candidate** (generalise the field in `Lib/Topology/Covering/Quotient.lean`
  and delete).
* `Gluing.lean` — `Glue e f = X ∪_{f ∘ e⁻¹} Y` of `OpenGluing.lean` is charted by the charts of
  both sides read through the open embeddings `inl`, `inr` (`Glue.chartedSpace`), and it is a
  `C^n` manifold when `X`, `Y` are and the two transitions `transitionLR = f ∘ e⁻¹` (on
  `range e`) and `transitionRL = e ∘ f⁻¹` (on `range f`) are `C^n` (`Glue.isManifold`, for
  `I = 𝓘(𝕜, E)`; the four chart transitions are the given ones of `X`, of `Y`, and the two
  transitions conjugated by charts).  **`Lib` candidate.**
* `OpenCenter.lean` — `ℍ × ℝ⁴ ⊆ ℂ³` by the single chart `totalChart : (z, v) ↦ (z, v₀ + i v₁,
  v₂ + i v₃)` (an open embedding, `singletonChartedSpace`, `isManifold_singleton`); the
  criteria `contMDiff_into_total_iff`, `contMDiffAt_into_total_iff`, `contMDiff_of_total`;
  Möbius transformations of `SL(2, ℝ)` are smooth on `{im > 0}` (`contDiffOn_mobius`, over `ℂ`
  then restricted; the denominator is nonzero by the determinant); every `g ∈ Γ` acts through
  some `m ∈ SL(2, ℝ)` (`exists_sl_baseAction`, by `Monoid.Coprod.induction_on`); every deck
  transformation is an affine lift `(g · z, A v + c)` (`deckGroup_le_affineLift`), hence
  smooth (`contMDiff_deck_smul`); `X°` is a manifold (`instIsManifoldOpenCenter`) with
  `openCenterMk` smooth.
* `ToricCap.lean` — `x ↦ x^m` is smooth at `x ≠ 0` (`contDiffAt_zpow_complex`; Mathlib has
  no `ContDiff` lemma for `zpow`), so the monomial transitions are holomorphic on `Dom`
  (`contDiffOn_transition`); `Y` is charted by the inverses of the chart embeddings
  (`coordChart σ`, `Threefold.instChartedSpace`), the transition `(coordChart σ).symm ≫ₕ
  coordChart σ'` is `transition σ σ'` on `Dom σ σ'` (`chart_mem_range_chart_iff`,
  `transition_source`, from `chart_eq_chart_iff`), hence `Threefold.instIsManifold`; the chart
  maps are smooth (`contMDiff_chart`), a map out of `Y` is smooth when it is in every chart
  (`contMDiff_of_chart`), the deck translations are the identity in charts
  (`contMDiff_deckAct`); the tube is an open subset (`tubeOpens`), the deck action on it is
  smooth, and `Cap = Tube/Λ̄` is the quotient manifold (`Cap.instIsManifold`, `contMDiff_capMk`).
* `Overlap.lean` — `cuspShear 0 = id`, so the glued collar at `ℓ = 0` is `collar`; the
  parametrisation is smooth on `{r > 0}` (`contDiffOn_logParam`, `contDiffOn_param`,
  `contDiff_isotopy`, `contDiffOn_affineParam`); `torusMk` is smooth on `(ℂ^*)³`
  (`contMDiffOn_torusMk`); the lift `overlapLift R = torusMk ∘ affineParam ∘ horoParam R` with
  `horoParam R (z, v) = (v, 2 re w, R / im w)`, `w = cuspCoord z`, is smooth on all of `ℍ × ℝ⁴`
  (`contMDiff_overlapLift`, through the chart: `horoParamChart`), and equals the collar lift on
  `B_R × ℝ⁴` (`overlapLift_eq`, definitional); the forward transition on
  `openCenterMk p` is `capMk (collarLiftHoro p)` (`transitionLR_openCenterMk`), so by descent
  (`contMDiffOn_of_comp_of_image` with `S = B_R × ℝ⁴`, `q '' S = range cuspEnd`) and `Lib`'s
  `contMDiffOn_of_contMDiff_restriction` it is smooth on the cusp end
  (`contMDiffOn_transitionLR`).
* `OverlapInverse.lean` — the torus coordinates as a map `torusCoordMap : Y → ℂ³`
  (`Quotient.lift torusCoord`, smooth where the height is nonzero); near a torus point
  `y₀ = torusMk u₀` with a logarithm `w₀` of `u₀` (`exp (w₀ k) = u₀ k`, from
  `exists_affineParam_eq`), the branch `branch u₀ w₀ u = w₀ + log (u / u₀)` is holomorphic on
  `branchDom u₀ = {u ∣ u / u₀ ∈ slitPlane}` (`Complex.contDiffAt_log`) with `exp ∘ branch = id`
  (`exp_branch`) and `Re (branch u 2) = log ‖u 2‖` (`branch_two_re`); `localParam u₀ w₀ u =
  (logInv (branch u) − isotopy, s, r)` is a local section of `affineParam`
  (`affineParam_localParam`, from `logParam_logInv`), smooth (`contDiffAt_logInv`,
  `contDiffAt_localParam`); the local section `localPoint R u₀ w₀ u = (horoPoint s r, x)` of
  the collar lift (`collarLiftHoro_localPoint`, through `horoCoordFun_horoCoordInv`) is smooth
  into `ℍ × ℝ⁴` (`contMDiffAt_localPoint`, through `localChart` and `coe_horoPoint` =
  `mobius cuspCoordMat⁻¹`); on the torus part the inverse transition is
  `openCenterMk ∘ localPoint ∘ torusCoordMap` (`transitionRL_capMk`), hence smooth
  (`contMDiffOn_transitionRL`, by descent through `capMk` with `S` the torus part of the tube).
* `ClosedCenter.lean` — `Glue.chartedSpace`, `Glue.isManifold` applied: `gluedIsManifold`,
  `toricSmoothZero`.

## What was not done (not needed for P4)

* The smooth structure is built for `ℓ = 0` only (`SmoothZero` asks for the zero member).  For
  `ℓ ≠ 0` the shear enters: its lift `S_ℓ : (z, v) ↦ (z, v + a_ℓ(2 re w))` is smooth
  (`shearLiftHomeo` of `CuspEndFundamentalGroup.lean`), so `X_ℓ` is smooth by the same proof
  with `overlapLift ∘ S_{-ℓ}` and `S_ℓ ∘ localPoint`; a few hours if a consumer appears.
* The inclusions `X° → X_0`, `N₀ → X_0` are not recorded as smooth maps (immediate from
  `Glue.chartedSpace`: they are charts), and `X_0` is not shown orientable (P8 territory).
* The smooth structure is real `C^∞`; the pieces are real-analytic and the toric side is
  holomorphic, but `ω` was not tracked.

## `Lib` candidates (listed, not moved)

* `QuotientManifold.lean` entire (the field generalisation of `CoveringQuotient.*`, plus
  `contMDiffOn_of_comp_of_image`);
* `Gluing.lean` entire (with `OpenGluing.lean`, already listed);
* `contDiffAt_zpow_complex` (a `ContDiffAt` lemma for `zpow` on a field, missing from Mathlib);
* `contDiffOn_mobius`, `mobius_denom_ne_zero`, `coe_sl_smul` (`UpperHalfPlane` over `ℝ`);
* `contDiff_ofReal_comp`; the singleton-chart criteria `contMDiff_into_total_iff` etc. hold for
  any `IsOpenEmbedding.singletonChartedSpace` and could be stated so.

## Check lines

* `lake build Center Center.Proof.AxiomAudit W4W1` (guarded wrapper, `taskset -c 0-11`) →
  `Build completed successfully (9635 jobs)`; 339 probes, all within
  `[propext, Classical.choice, Quot.sound]`, no `sorryAx`.
* `closure_count W4W1.NativeCircuit Center.Native.mathoverflow_1973_of_native Hopf` →
  `108407 constants, 0 from modules with prefix Hopf`.
* `python3 scripts/lib_stock_census.py --check` → `ratchet PASS: 38 <= baseline 1648`.
* `grep -rn "sorry\|axiom \|opaque \|native_decide" Center/Native/Smooth/` → empty.
* Isolation greps and census as in `ITEM-24.md`.
