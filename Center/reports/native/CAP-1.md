# CAP-1 — the toric cusp cap `N₀` and `toricCuspData : CuspData` (placeholder P3b discharged)

Seat: Claude Fable 5.1 (model ID `claude-fable-5-1`).  Branch `center/cap`, worktree
`/home/goblin/hopf-cap`, base `center/native@ceab7edb`, merged `center/native@8fd49882` (the three
Lemma 2.6 fields of `CuspData`).  Everything under `Center/Native/ToricCap/` is proved; the
sub-register `Center/Native/ToricCap/PLACEHOLDERS.md` is empty.

## Deliverable

`Center.Native.ToricCap.toricCuspData (R : ℝ) (hR : 1/2 ≤ R) : CuspData`
(`Center/Native/ToricCap/CuspData.lean`), and `toricCuspDataHalf := toricCuspData (1/2) le_rfl`.
All fields of `CuspData` are supplied, including the Lemma 2.6 fields `pathConnectedSpace`,
`collar_surjective`, `collar_ker` of `center/native@8fd49882`; no field was bent.

## What `N₀` is (paper Construction 2.5, honest route 1 of ITEM-22)

* `Fan.lean`: the periodic `A₂` fan — maximal cones `Tri = ℤ × ℤ × Bool` (`up(a,b)` with vertices
  `(a,b), (a+1,b), (a,b+1)`; `down(a,b)` with `(a+1,b), (a,b+1), (a+1,b+1)`; edge directions
  `(1,0), (-1,1), (0,-1) = w̃, d̃ - w̃, -d̃`), rays at height one, unimodular dual bases
  (`pair_dual_ray`, `sum_pair_smul_dual`), the translation action of `ℤ²` (`shift`,
  `latticeShift : (y,k) ↦ (y + kμ, k)`, `dualShift`), and the **separation lemma**
  `exists_separating`: for a ray `v` of `σ'` not in `σ`, a character `≤ 0` on `σ`, `≥ 0` on `σ'`,
  `> 0` at `v` (one of the three lines `x = a`, `y = b`, `x + y = c` separates the triangles).
* `Charts.lean`: a chart point `(σ, x) ∈ Tri × ℂ³` has the invariant `chartInv = (zero rays,
  character values m ↦ ∏ᵢ xᵢ^{⟨m, vᵢ⟩})`; the monomial transition maps `transition σ' σ` on
  `Dom σ' σ` (zero coordinates only at rays of `σ`); **the transition lemma** `chartInv_eq_iff`:
  same invariant iff `x' ∈ Dom ∧ x = transition x'`; continuity on the domain.
* `Threefold.lean`: `Y = (Tri × ℂ³)/ker chartInv` with the quotient topology; the quotient map is
  open (`isOpenMap_toric`), the charts are open embeddings (`chart_isOpenEmbedding`); **`Y` is
  Hausdorff** — the gluing relation is closed, cut out for each pair of cones by the transition
  identities with denominators cleared and the separating equation `χ^{-m}(x)·χ^{m}(x') = 1`
  (`relation_slice_eq`, `isClosed_relation`); locally compact, second countable; the height
  `height : Y → ℂ` (`x₀x₁x₂` in every chart); the dense torus `torusMk`, with
  `chart_eq_torusMk`, `exists_torus_mem`.
* `Action.lean`: `Λ̄ = Multiplicative (ℤ × ℤ)` acts by chart translation (`deckAct μ (chart σ x) =
  chart (shift μ σ) x`), on the torus by `(u₀, u₁, t) ↦ (u₀ t^{μ₁}, u₁ t^{μ₂}, t)`
  (`deckAct_torusMk`); the tube `Tube = {|t| < 1}`; **proper discontinuity** by the tropical
  estimate `deck_bound` (a compact set lies in finitely many chart balls of height `≤ ε < 1`; two
  expansions of a common torus point in two unit triangles bound the translation by
  `1 + 6 log(2c)/(-log ε')`); `Cap = Tube/Λ̄` Hausdorff and second countable; `capHeight`.
* `CollarParam.lean`: the log-polar parametrisation `param (x, s, r) = exp ∘ (2πi y₂ - z₁ L,
  2πi y₃ + z₀ L, L)`, `L = log r + 2πi s`, `x = (z₀, z₁, y₂, y₃)` in the lattice basis
  `(γ̃, ũ, w̃, d̃)`; `param (M₀ x, s + 1, r) = param (x, s, r)` (`param_M₀`): one turn of `t` is the
  monodromy `M₀` in the convention `(x, s) ∼ (M₀ x, s + 1)`; integer translations of `x` act by
  `Λ̄` (`param_add_int`); the affine isotopy `isotopy s = -s c₀ - (s(s-1)/2)(M₀ - I)c₀` makes the
  affine cusp map `g₀ = x ↦ M₀ x + c₀` the gluing (`affineParam_glue`, the identity
  `isotopy (s+1) = M₀ (isotopy s) - c₀` from `(M₀ - I)² = 0`); the explicit inverse `logInv` on
  `{Re w₂ < 0}` makes `param` open and onto the torus part; the injectivity lemma
  `affineParam_twist_eq_same`.
* `Collar.lean`: `collar : MT(g₀) × (0,1) → N₀` by descent through `ℝ⁴ → T⁴` and
  `T⁴ × ℝ → MT(g₀)`; **an open embedding** (`collar_isOpenEmbedding`); image the torus part
  `{t ≠ 0}`, `|t ∘ collar| = r`, `arg t = 2πs`; outer half `{|t| ≥ 1/2}` closed, complement of the
  open outer half `= {|t| ≤ 1/2}`.
* `InnerCap.lean`: **`{|t| ≤ 1/2}/Λ̄` is compact** — the polydiscs `{|xᵢ| ≤ 1, |x₀x₁x₂| ≤ 1/2}` of
  `up(0,0)` and `down(0,0)` cover it: a torus point of height `≤ 1/2` lies in the polydisc of the
  chart of the triangle containing its tropical point (`exists_chart_mem_polydisc`), the image
  of the two polydiscs is compact hence closed, and the torus points are dense.
* `Projection.lean`: `capProjection R p = baseCuspEnd R (arg t / 2π, |t|)` for `t ≠ 0`, the cusp
  point for `t = 0`; continuous (`continuous_capProjection`; at the central fibre: every compact
  subset of `ℍ/Γ` misses the horoball end of some depth, `exists_depth_of_isCompact`, from the
  closedness of the images of the closed horoballs, `CuspEndProper.lean`, and the injectivity of
  `baseCuspEnd`); `capProjection_collar` is the field.
* `Freeness.lean`: the action is free on the tube (torus points: `t^{μ} = 1` with `|t| < 1`; the
  central fibre: a nonempty finite set of zero rays translated onto itself); `IsCancelSMul`, so
  `Tube → N₀` is a quotient covering map (`isQuotientCoveringMap_capMk`).
* `SimplyConnected.lean`: **`π₁(Y_{<1}) = 0`** (the "standard toric computation" of Lemma 2.6) by
  `Lib`'s `simplyConnectedSpace_of_open_cover`: the charts `{|x₀x₁x₂| < 1}` are star-shaped, all
  contain the torus point `(1, 1, 1/2)`, and any two meet in the image of the domain ball
  `{x' ∈ Dom σ' σ, |t| < 1}`, which is path connected (`isPathConnected_domBall`: shrink the common
  coordinates to `0`, move the others to `1/2` exponentially, grow the common ones; or, without
  common rays, scale down and interpolate exponentially).  `Cap` is path connected;
  `capFundamentalGroupEquiv : π₁(N₀) ≃* Λ̄ᵐᵒᵖ`.
* `FundamentalGroup.lean`: the collar lifts to `F : B_R × ℝ⁴ → Y_{<1}` through the horocyclic
  coordinates, equivariant along `collarChar = exchange ∘ barCharacter : ⟨ã₀, Λ⟩ →* Λ̄`,
  `t_l ↦ (-l₁, l₀)`, `ã₀ ↦ 1` (`collarLiftHoro_smul`); by the naturality of the monodromy
  identifications (`CoveringNaturality.lean`) the collar on `π₁` is `collarChar`
  (`capEquiv_map_collar`); hence **`collar_surjective`** (the bar character is onto `ℤ²`) and
  **`collar_ker`** (its kernel is the torus–meridian closure, `ker_barCharacter`).

## Conventions (for the coordinator)

* The paper's "`(log t) B₀ λ`" with `arg t = 2πs` descends to `MT(M₀⁻¹)` in the code's convention
  `(x, s) ∼ (g x, s + 1)`; the parametrisation uses the exchange `-B₀ : (z₀, z₁) ↦ (-z₁, z₀)` so
  that it descends to `MT(M₀)` (`param_M₀`), i.e. to the code's `MappingTorus` after the affine
  isotopy.  The two choices differ by the fibre automorphism `-1 ⊕ 1` of `Λ̄ ⊕ Λ_tor`.
  Consequently `collarChar (t_l) = (-l₁, l₀)`, the exchange of the coordinator's bar character
  `(l₀, l₁)`; kernels and surjectivity agree (`ker_collarChar`).
* `N₀ = Y_{<1}/Λ̄` (no `ε`): the action is free and properly discontinuous on the whole tube
  `|t| < 1`; the collar coordinate is `r = |t|`, the inner cap `{|t| ≤ 1/2}`.
* The projection sends `t ↦ baseCuspEnd R (arg t/2π, |t|)`: the depth `r = |t|` is identified with
  the horoball depth `R / im w` directly (not through `e^{-4πR/r}`); any homeomorphism of `(0,1)`
  fixing the collar coordinate would do, and this one makes `capProjection_collar` definitional.

## `Lib` candidates (listed, not moved)

* `isOpen_prod_discrete_iff`, `isClosed_prod_discrete_iff` (`Threefold.lean`);
* `glueHomeo_zpow_invariant`-type lemma: a function invariant under a homeomorphism is invariant
  under its powers (`Collar.lean`, stated for `glueHomeo`);
* `exp_eq_exp_real_imag` (`CollarParam.lean`);
* the Boolean coordinate motions and `coordPath` (`SimplyConnected.lean`) are local.

## Check lines

* `lake build Center Center.Proof.AxiomAudit W4W1` (guarded wrapper, `taskset -c 12-19`) →
  `Build completed successfully (9627 jobs)`; 314 probes, all `Center.Native.ToricCap.*` probes
  within `[propext, Classical.choice, Quot.sound]`, no `sorryAx` anywhere.
* `grep -rn "sorry\|axiom \|opaque \|native_decide" Center/Native/ToricCap/` → empty.
* Isolation greps (`import Hopf` in `Center`; `import Shared|Hopf|Center|W4W1` in `Lib/*.lean`) → empty.
* The shared package checkout `/home/goblin/hopf/.lake/packages` unchanged (the wrapper checks).

## Not done

* The smooth structure of `N₀` (part of P4): the charts are `ℂ³` with monomial transitions, so it
  is within reach (`CoveringQuotient.chartedSpace` of `Lib` for the quotient by `Λ̄`, after a charted
  structure on `Y`), but it is not a `CuspData` field and was not attempted.
* The central fibre as the degree-six toric surface with opposite boundary curves identified is
  not stated (nothing consumes it yet; `cuspSpecialization` of ITEM-23 would).
