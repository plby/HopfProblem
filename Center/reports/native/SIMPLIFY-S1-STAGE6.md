# S1 — Stage 6 receipt: cone points by the Wang sequence

Model: Claude Opus 5.5 (effort high) for N03 onward; N01–N02 by the previous agent of this seat.
Worktree `/home/goblin/hopf-stage6-simplify-S1`, branch `seat/stage6-simplify-S1`.

Verified before editing (fresh agent, 2026-10-22): `git rev-parse HEAD` = `00b537d5`
(`00b537d56bab96b9e4296dd2797f50a108b97484`, the N02 commit), `git merge-base HEAD center/native`
= `62194e219deeffad10e0cfeda9fb4e58e48cec73` (the brief's base head); `sha256sum` of the ledger
`/home/goblin/s6-notes/S6-W1-W4/CENTER_NATIVE_CONE_POINTS_WANG_LEDGER.md` =
`dda517b6876f5913f017cebe318b71362b81b9b71142c8a0cdcd9a90fbe6efd5` (the reviewed hash).
Toolchain Lean v4.33.0, Lake 5, through `/home/goblin/seats/stage6-simplify-S1/lake.sh` only.

Signature conformance: for every boundary a scratch probe states each recorded signature as
`example : ∀ <recorded binders>, <recorded type> := @<name>` in the recorded namespace and shared
declaration context, plus `rfl` checks of every recorded representation body; it elaborates with
no error.

## Boundaries

### S1-N01 — retained quotient, splitting and covering square

- reuse-only boundary, no commit; 13 retained declarations checked against the recorded types.
- focused check: `lake.sh build Center.Native.FinitePointQuotients Center.Native.FinitePointMappingTori`
  → `Build completed successfully (8821 jobs).`
- axioms: within `[propext, Classical.choice, Quot.sound]`.

### S1-N02 — `Lib/RepresentationTheory/CyclicIntegralAlgebra.lean`

- output: `CyclicIntegralAlgebra.positive_nsmul_injective`.
- commit: `00b537d5`. Audit probe added to `Lib/AxiomAudit.lean` with the N03 commit.

### S1-N03 — `Lib/AlgebraicTopology/SingularCochains/RelativeCup.lean`, `Lib/Topology/MappingTorus/RelativeCohomology.lean` (new modules)

- outputs (31, signatures as recorded, legacy headers): `RelativeSingularCohomology.relativeCupCocycle`,
  `relativeCupCocycle_lift`, `relativeCup`, `relativeCup_class`, `relativeCup_natural`,
  `relativeCup_forget`, `relativePullback_homotopy`; `MappingTorusCohomology.cylinder`, `endpoints`,
  `endpoint`, `endpoint_val`, `endpointsEquiv`, `endpointsEquiv_apply`, `suspension`,
  `suspension_apply`, `connecting_endpoints`, `cylinder_zero`, `cylinderUnit`, `suspension_cup`,
  `cylinderMap`, `cylinderMap_endpoints`, `suspension_natural`, `fibre`, `cut`, `cut_apply`,
  `cut_endpoints`, `cut_bijective`, `cutEquiv`, `mappingTorus_relative_zero`, `fibreHomeomorph`,
  `fibreHomeomorph_val`.
- textbook correspondence (P052–P054): the relative cup is the cochain-level cup of a cochain
  vanishing on `A` with an absolute cochain (front faces of simplices in `A` lie in `A`), descended
  by the Leibniz formula (P052, Hatcher Lemma 3.6). Homotopy invariance for pairs (P052) is
  proved through the cylinder: both maps factor through `[0,1] × X`, the projection induces an
  isomorphism on relative cohomology by the five lemma (`quasiIso_τ₁` on the dual pair sequences),
  so the two end inclusions agree. P053: the cohomology of `{0,1} × X` is a product
  (`sum_cohomology_bijective`, from the chain isomorphism of a binary sum), restriction is the
  diagonal, and exactness gives `S_X` and `H^0(D,E) = 0`; `S_X(v) = ε ∪ pr₂^* v` is the cochain
  argument of P053 (`pairCoconnecting_cupProduct`: `∂(y ∪ w|_A) = ∂y ∪ w`, via the connecting
  homomorphism on representatives, `connectingHom_cocycleClass`). P054: the collar `V f` of the
  fibre retracts onto it (chart `chartV`), the end collars `{t ≠ 1/2}` retract onto the ends
  (`endpointsCollarEquiv`), excision removes `F` and `E`, and the interiors are homeomorphic by
  the restriction of `c` (`interiorHomeomorph`); every map is a restriction of `c`.
- helpers (Lean details, no new mathematics): relative cochains as cochains vanishing on `A`
  (`relativeCochainOf`, `relativeCochain_ext`), functoriality of relative cohomology
  (`relativeCohomologyMap_congr/_comp/_id`), the five lemma (`relativeCohomologyMap_bijective`),
  homotopy equivalences give cochain quasi-isomorphisms, the identity forgetful functor of abelian
  groups used locally to read `δ` on elements, cup naturality and unit for `cupProduct`.
- registered in `Lib.lean`; probes in `Lib/AxiomAudit.lean`.
- focused check: `lake.sh build Lib.AlgebraicTopology.SingularCochains.RelativeCup Lib.Topology.MappingTorus.RelativeCohomology`
  → `Build completed successfully (8799 jobs).`
- axioms: all 31 outputs `[propext, Classical.choice, Quot.sound]`.
- commit: see git log `(S1-N03)`.

### S1-N04 — `Lib/Topology/MappingTorus/Cohomology.lean` (new module)

- outputs (15, signatures and representation bodies as recorded, legacy header):
  `MappingTorusCohomology.difference`, `cut_connecting`, `invariants`, `coinvariants`,
  `restriction`, `connecting`, `wang_exact`, `restriction_zero_injective`, `coinvariantInclusion`,
  `invariantRestriction`, `wang_shortExact`, `map`, `map_mk`, `connecting_natural`,
  `restriction_natural`.
- textbook correspondence (P055): `cut_connecting` is `c^* ∂ v = S_X(f^* v - v)` (naturality of the
  pair connecting map, the endpoint map `(x ↦ x, x ↦ f x)` of the cut, and `∂(a, b) = S_X(b - a)`);
  `wang_exact` is the pair sequence of `(M_f, F)` transported through `cutEquiv`, `S_X` and
  `F ≅ X`; `wang_shortExact` is (W7); naturality from `map ∘ c = c ∘ (id × h)`,
  `suspension_natural` and the naturality of the pair projection.
- registered in `Lib.lean`; probes in `Lib/AxiomAudit.lean`.
- focused check: `lake.sh build Lib.Topology.MappingTorus.Cohomology` → `Build completed successfully (8800 jobs).`
- axioms: all 15 outputs `[propext, Classical.choice, Quot.sound]`.
- commit: see git log `(S1-N04)`.

### S1-N05 — `Lib/RepresentationTheory/CyclicIntegralAlgebra.lean`, `Lib/Topology/MappingTorus/UnrollingCohomology.lean` (new module)

- outputs (22, signatures and representation bodies as recorded): `CyclicIntegralAlgebra.powerNorm`
  (module file, public section); `MappingTorusCohomology.circleProduct`, `timeClass`, `vertical`,
  `vertical_apply`, `productEquiv`, `productEquiv_symm`, `unrolling`, `unrolling_real`, `norm`,
  `cuts`, `strip`, `strip_apply`, `strip_endpoints`, `stripsEquiv`, `stripsEquiv_apply`,
  `strips_forget`, `unrolling_cuts`, `unrolling_strips`, `unrolling_connecting`, `zeroSection`,
  `unrolling_restriction` (legacy header).
- textbook correspondence (P056–P057): the strip coordinates (P057, "the proof of P054 with the
  finitely many cuts") are obtained by identifying `(𝕋 × X, E_m)` with the pair (mapping torus,
  fibre) of the cyclic shift of `Fin m × X` (`shiftTorusHomeomorph`; its cut is P054) and the
  cohomology of a finite disjoint union (`finProd_cohomology_bijective`); the relative class with
  coordinates `(v_j)` is `∑ ε_j ∪ pr^* v_j` (`stripsEquiv_symm_eq`); `forget ε_j = t`
  (`stripClass_forget`) is P057's evaluation argument: for `X` a point the absolute image of `ε_j`
  evaluates to `1` on the positive loop, which is the sum of the `m` positively parametrized arcs
  modulo boundaries, and `ε_j` has relative value `δ_jk` on arc `k` (`cylinderUnit_unitPath`:
  `ε` evaluates to `1 - 0` on the interval); general `X` by naturality. `unrolling_strips` is
  `[j + s, x] = [s, f^j x]` with P053's naturality. P056's splitting (`productEquiv`) is the Wang
  sequence of `f = 1` (`M_1 ≅ 𝕋 × X` by the unrolling with `m = 1`, `J = t ∪ pr^*`), split by the
  projection.
- declaration order: `productEquiv` and `productEquiv_symm` are placed after `unrolling_restriction`
  (their proof uses the unrolling with `m = 1`); every other output follows the recorded order.
  Signatures, namespaces and the legacy header are unchanged.
- registered in `Lib.lean`; probes in `Lib/AxiomAudit.lean`.
- focused check: `lake.sh build Lib.RepresentationTheory.CyclicIntegralAlgebra Lib.Topology.MappingTorus.UnrollingCohomology`
  → `Build completed successfully (8803 jobs).`
- axioms: all 22 outputs `[propext, Classical.choice, Quot.sound]`.
- commit: see git log `(S1-N05)`.

### S1-N06 — `Lib/AlgebraicTopology/SingularCochains/LatticeTorus.lean`, `Lib/Topology/MappingTorus/RestrictionCohomology.lean` (new module)

- outputs (8, signatures as recorded): `SingularIntegralCohomology.primitiveKernelHomeomorph`,
  `primitiveKernelHomeomorph_val`, `kernelAutomorphism`, `kernelAutomorphism_val`,
  `kernelAutomorphism_det`, `primitiveKernel_invariant` (existing legacy file, recorded import
  `Lib.RepresentationTheory.CyclicIntegralAlgebra` added); `MappingTorusCohomology.unrolling_natural`,
  `top_unrolling` (new legacy module).
- textbook correspondence: P061 (the inverse of the kernel torus is the torus map of
  `x ↦ x - χ(x) v`; on the character kernel `χ_ℝ(y) ∈ ℤ` so the correction is a lattice vector;
  determinant via `LinearMap.det_eq_det_mul_det` with the identity on `L / ker χ ≅ ℤ`), P058
  (`unrolling_natural` on representatives), P061a (`H^{k+1}(T^k) = 0`, `H^k(T^k) = ℤ ω`,
  `g^* ω = det B · ω = ω`, the Wang sequence and `unrolling_connecting`).
- registered in `Lib.lean`; probes in `Lib/AxiomAudit.lean`.
- focused check: `lake.sh build Lib.AlgebraicTopology.SingularCochains.LatticeTorus Lib.Topology.MappingTorus.RestrictionCohomology`
  → `Build completed successfully (8807 jobs).`
- axioms: six outputs `[propext, Classical.choice, Quot.sound]`, `kernelAutomorphism` and
  `kernelAutomorphism_val` `[propext, Quot.sound]` (within the allowed set).
- commit: see git log `(S1-N06)`.

### S1-N07 — `Lib/RepresentationTheory/CyclicIntegralAlgebra.lean`, `Lib/Topology/MappingTorus/ImageCohomology.lean` (new module)

- outputs (20, signatures and the `productImage` body as recorded): `CyclicIntegralAlgebra.normOnCoinvariants`,
  `normOnCoinvariants_mk`, `normOnCoinvariants_quotient`, `normOnCoinvariants_injective`,
  `norm_multiple_in_range`, `freeExtensionEquiv`, `freeExtensionEquiv_left`,
  `freeExtensionEquiv_right`, `imageIndexEquiv`, `imageIndexEquiv_vertical`, `remove_offset`
  (module file); `MappingTorusCohomology.productImage`, `deckSource`, `deckSource_apply`,
  `unrolling_deckSource`, `productEquiv_deckSource`, `image_invariants`, `image_horizontal`,
  `image_vertical`, `unrolling_injective` (new legacy module).
- textbook correspondence: P059 (`(C - 1)N = N(C - 1) = C^m - 1 = 0`, `[N v] = m[v]`, cancellation
  of `m`, `N x = m x` on invariants; the free extension splits by a section of `r`, which exists
  because a free module is projective), P060 (`p D = p`, translation homotopic to the identity so
  `D^*` acts by `f^* ⊕ f^*`; the horizontal projection is the restriction to the fibre; the
  vertical intersection and injectivity via (W7) and (W9); (W13) as `imageIndexEquiv`), P062
  (`remove_offset`).
- registered in `Lib.lean`; probes in `Lib/AxiomAudit.lean`.
- focused check: `lake.sh build Lib.RepresentationTheory.CyclicIntegralAlgebra Lib.Topology.MappingTorus.ImageCohomology`
  → `Build completed successfully (8804 jobs).`
- axioms: all 20 outputs `[propext, Classical.choice, Quot.sound]`.
- commit: see git log `(S1-N07)`.

### S1-N08 — `Center/Native/FinitePointWang.lean` (new), retained `FinitePointCohomology.lean`, `FinitePointLattices.lean`

- new outputs (signatures as recorded, legacy header, `open Center.Native Center.Native.FinitePoint`):
  `Center.Native.FinitePoint.Wang.monodromy_period`, `norm_z`, `norm_minus_alpha_z`.
- retained outputs (unchanged, types checked against the record): `Cohomology.action_one`,
  `action_two`, `action_zero`, `action_three`; `Lattice.exteriorOne`, `exteriorTwo`,
  `kernel_exteriorOne`, `kernel_exteriorTwo`, `range_exteriorOne`, `range_exteriorTwo`,
  `cokernelOne`, `cokernelOne_mk`, `cokernelTwo`, `cokernelTwo_mk`, `norm_1_1`, `norm_1_2`,
  `norm_2_1`, `norm_2_2`.
- textbook correspondence (P063–P065): `Bᵢ^{mᵢ} = 1` (`monodromy_apply`), the exterior actions
  are `Bᵢᵀ` and `∧²Bᵢᵀ` in the coordinate bases, and the signed norms are the recorded norm
  matrices applied to `z = e_2` and `-α ∪ z = -(u ∪ δ)`.
- `Center/Native/FinitePointWang.lean` registered in `Center.lean`; probes in `Center/Proof/AxiomAudit.lean`.
- focused check: `lake.sh build Center.Native.FinitePointWang Center.Native.FinitePointCohomology Center.Native.FinitePointLattices`
  → `Build completed successfully (8830 jobs).`
- axioms: 19 outputs `[propext, Classical.choice, Quot.sound]`, `exteriorOne`, `exteriorTwo`
  `[propext, Quot.sound]`.
- commit: see git log `(S1-N08)`.

### S1-N09 — `Center/Native/FinitePointWang.lean`

- outputs (18, signatures as recorded): `Center.Native.FinitePoint.Wang.unrolling_eq_wang`;
  `Center.Native.FinitePoint.Cohomology.cohomology_finite_wang`, `cohomology_free_N11`,
  `cohomology_rank_N11_0` … `_4`, `cohomology_vanishing_N11`, `coverPullback_injective_manifold`,
  `cohomology_free_N32`, `cohomology_rank_N32_0` … `_4`, `cohomology_vanishing_N32`,
  `coverPullback_injective_cellular` (the N32 forms are the N11 statements, proved by them).
- textbook correspondence (P066): (W7) for `Bᵢ` with the free invariants and coinvariants of
  ranks `1, 1, 1, 1, 0, …` (read off the retained kernel/cokernel data through the coordinate bases,
  `invariantsEquiv`/`coinvariantsEquiv`); the free extensions split (P059) and give the ranks
  `1, 2, 2, 2, 1, 0`; the coinvariants are torsion-free, so the norm kernel lies in `(f^* - 1)H`
  and P060 (`unrolling_injective`, degree zero by the fibre restriction) makes `pᵢ^*` injective;
  transport through `mappingEquiv` and the covering square.
- focused check: `lake.sh build Center.Native.FinitePointWang` → `Build completed successfully (8830 jobs).`
- axioms: all 18 outputs `[propext, Classical.choice, Quot.sound]`.
- commit: see git log `(S1-N09)`.

### S1-N10 — `Center/Native/FinitePointWang.lean`

- outputs (24, signatures and representation bodies as recorded): `Center.Native.FinitePoint.Wang.k`,
  `d`, `e`, `order_eq_de`, `alphaFibre`, `betaFibre`, `zFibre`, `etaFibre`, `aFibre`, `thetaFibre`,
  `axis`, `axis_fixed`, `axis_restrictions`, `planeMatrix`, `plane`, `planeKernel`,
  `planeKernel_val`, `planeAction`, `planeMonodromy`, `planeMonodromy_apply`, `plane_intertwines`,
  `plane_period`, `plane_det`, `plane_restrictions`.
- textbook correspondence (P067): `Z₀` is fixed by both matrices with restrictions `0` and `dᵢ z`;
  `Zᵢ = ker ηᵢ` has the kernel basis (W21) (`ηᵢ` has coefficient `1` at `β`, inverse
  coordinates `(x₀, -x₂)`), the restricted monodromy is `planeAction` (`P A = B P`, period `mᵢ`,
  determinant `1`), and the restrictions of `α, β, z, a, θ` are the recorded classes.
- focused check: `lake.sh build Center.Native.FinitePointWang` → `Build completed successfully (8830 jobs).`
- axioms: all 24 outputs within `[propext, Classical.choice, Quot.sound]` (`k`, `d`, `e`:
  `[propext]`; `planeMatrix`, `planeAction`: `[propext, Quot.sound]`).
- commit: see git log `(S1-N10)`.

### S1-N11 — `Center/Native/FinitePointWang.lean`

- outputs (8, signatures and representation bodies as recorded): `Center.Native.FinitePoint.Wang.product`,
  `horizontal`, `cover`, `product_image_zero`, `product_image_one`, `product_image_two`,
  `product_image_three`, `product_image_four`.
- textbook correspondence (P068–P070): the images are determined by the invariants, the norm
  images (W9)/(W19) (`range_unrolling_eq_span`) and one horizontal class without offset in each
  degree: degree one by the descended character `[s, y] ↦ ηᵢ(y)` (`etaBar`), degrees two and three
  by restriction to `𝕋 × Z₀` resp. `𝕋 × Zᵢ` (`restrict_mem_range`, (W11)) whose unrolling images
  are `mᵢ ℤ t z` resp. `mᵢ ℤ t r s` (`top_unrolling`, (W14)), so `mᵢ = dᵢ eᵢ ∣ dᵢ k` gives `eᵢ ∣ k`
  (the argument of P062); degree four directly by `top_unrolling` on `T³`; degree zero by the unit.
- focused check: `lake.sh build Center.Native.FinitePointWang` → `Build completed successfully (8830 jobs).`
- axioms: all 8 outputs `[propext, Classical.choice, Quot.sound]`.
- commit: see git log `(S1-N11)`.

### S1-N12 — `Center/Native/FinitePointWang.lean`

- outputs (6, signatures as recorded): `Center.Native.FinitePoint.Wang.splitting_marking`,
  `Center.Native.FinitePoint.Cohomology.image_0`, `image_1`, `image_2`, `image_3`, `image_4`.
- textbook correspondence (P071): the splitting homeomorphism `T⁴ ≅ 𝕋 × T³` pulls `t` back to
  `-σᵢ γ` and the fibre classes `pr^* α, pr^* β, pr^* z, pr^* a, pr^* θ` back to the marked
  classes (`splitting_marking`); the cover square identifies `range (coverPullback i r)` with the
  pullback of the product image (`range_coverPullback_splitting`), and the five spans of N11 are
  carried to the recorded spans by `a_three`/`a_four`, `gamma_a`, `theta_zeta`, `gamma_theta`
  (unit changes of generators, `σᵢ = ±1`).
- focused check: `lake.sh build Center.Native.FinitePointWang` → `Build completed successfully (8830 jobs).`
- axioms: all 6 outputs `[propext, Classical.choice, Quot.sound]`.
- commit: see git log `(S1-N12)`.

### S1-N13 — `Center/Native/FinitePointWang.lean`

- outputs (18, signatures and the representation body of `imageInvariants` as recorded):
  `Center.Native.FinitePoint.Cohomology.imageInvariants`, `common_lines`, `index_N18_1`–`index_N18_4`,
  `line_intersection_N18e`–`line_intersection_N18h`, `index_N35_1`–`index_N35_4`,
  `line_intersection_N35k`–`line_intersection_N35n` (the N35 names restate the N18 results).
- textbook correspondence (P072–P074): the common lines are computed in the coordinate bases from
  the two invariance conditions (`common_line_one`–`common_line_four`); the indices come from the
  invariant bases `invariantBasis1`–`invariantBasis4` and the N12 spans, the image being
  `⟨k w₁, s w₁ + w₂⟩` with `(k, s) = (mᵢ, 0)`, `(1, 0)`/`(2, -3)`, `(eᵢ, 0)`, so the quotient is
  `ℤ/k` through `(a, b) ↦ a - s b` (`index_pair`, `index_single`); the line intersections follow
  from independence (`line_pair`).
- focused check: `lake.sh build Center.Native.FinitePointWang` → `Build completed successfully (8830 jobs).`
- axioms: all 18 outputs `[propext, Classical.choice, Quot.sound]`.
- commit: see git log `(S1-N13)`.

### S1-N17 — `Lib/AlgebraicTopology/SingularCochains/CoverTransfer.lean` (reuse only)

- outputs (4, existing declarations reused unchanged): `SingularCohomologyCoverTransfer.uctInjection`,
  `uct_exact`, `uct_zero`, `evaluation_positive`; each checked against its recorded full type, the
  module header (legacy, four recorded imports) unchanged.
- focused check: `lake.sh build Lib.AlgebraicTopology.SingularCochains.CoverTransfer` → `Build completed successfully (8805 jobs).`
- axioms: all 4 `[propext, Classical.choice, Quot.sound]`.
- commit: none (reuse-only boundary W17).

## Returns and supplier waits

Returns to Stage 5 or Stages 1–3: none.

The frozen external suppliers (`Lib/Topology/Sheaves/ConstantCohomologyNaturality.lean`, 37
declarations, and `EquivariantSliceComparison.centralSheafIso`, `centralSheafIso_hom`,
`sheaf_slice_comparison`) do not exist at this HEAD (the file is absent; no declaration of either
namespace is present). Hence, per the supplier ruling, these boundaries are not implemented:

- N14 (W14): waiting on supplier Stage 6 (cone-points N42f, N42h, N43c, N43e).
- N15 (W15): waiting on supplier Stage 6 (cone-points N42h, N43c).
- N16 (W16): waiting on supplier Stage 6 (cone-points N42h, N43c), through its predecessor N15.
- N18 (W18): waiting on supplier Stage 6 (cone-points N42h, N43c), through its predecessor N15.
- N19 (W19): waiting on supplier Stage 6 (cone-points N42a–N42j, N43a–N43e, N44, N46h), directly
  and through N16, N18.

## Final checks (at the N13 commit plus this receipt)

All through `/home/goblin/seats/stage6-simplify-S1/lake.sh` with the git env triple exported.

- `lake build Lib Shared Center Center.Proof.AxiomAudit W4W1` → `Build completed successfully (9857 jobs).`
- `lake build Solution S6Shortcuts S6 Challenge` → `Build completed successfully (9594 jobs).`
- axiom audits (`lake env lean` on each audit file, wrapped lists joined), every list within
  `[propext, Classical.choice, Quot.sound]`, no errors:
  `Lib.AxiomAudit` 4693 lists (4541 full, 135 `[propext, Quot.sound]`, 16 `[propext]`, 1 `[Quot.sound]`);
  `Shared.Proof.AxiomAudit` 125; `S6.AxiomAudit` 33; `W4W1.AxiomAudit` 2645 (one
  `[propext, Classical.choice]`); `Center.Proof.AxiomAudit` 622.
- `python3 scripts/lib_stock_census.py --check` → `ratchet PASS: 38 <= baseline 1648`.
- isolation: no `.lean` file under `Lib/` imports `Shared`, `Hopf`, `Center` or `W4W1`; the eight
  touched FREE modules name no `Center.`/`Hopf.`/`Shared.`/`W4W1.`/`S6.` constant; no
  `sorry`/`axiom`/`opaque`/`native_decide` in any touched file.
- closure (`lake env lean --run scripts/closure_count.lean Center.Native.FinitePointWang <c> <prefix>`):
  for `c` = `Center.Native.FinitePoint.Cohomology.common_lines` (46157 constants),
  `index_N18_2` (50823), `image_2` (50645): 0 from `Shared.Proof.LCP` and 0 from `Hopf`.

## Review fixes (2026-10-22)

Review: `/home/goblin/s6-notes/review/stage6-simplify-S1-FABLE-REVIEW.md` (verdict MERGEABLE WITH
FIXES). Findings 1, 2, 3, 5, 6 addressed; 4 and 7–10 need no change in Lean. Model: Claude
Opus 5.5 (fix agent, finishing an interrupted predecessor's uncommitted edits). Commit `dfaaef5d`
(code) plus the commit carrying this section.

- **Finding 1 (consumer edges).**
  - N09 → N07/N02 realized: `unrolling_pullback_injective`
    (`Center/Native/FinitePointWang.lean:332`) now consumes
    `CyclicIntegralAlgebra.normOnCoinvariants_injective` and `normOnCoinvariants_mk` (hence
    `normOnCoinvariants`, `normOnCoinvariants_quotient`, `positive_nsmul_injective`) through the
    automorphism `monodromyEquiv` (`:203`) with `monodromyEquiv_pow` (`:208`); the inline copies
    `mk_pow_apply`, `mk_powerNorm` are deleted.
  - N11 → N07 `remove_offset` realized: the shared lemma `offset_of_dvd` (`:1036`) transports the
    image to `ℤ × ℤ` by `(a, b) ↦ (a xh, b g)` and applies `CyclicIntegralAlgebra.remove_offset`;
    `offset_two` (`:1086`) and `offset_three` (`:1114`) supply only the divisibility
    `dᵢ eᵢ ∣ dᵢ b` from the restriction (helpers `e_pos`, `etaFibre_smul_injective`,
    `aFibre_smul_injective`, `:1019–1028`). The inline `hce`/`mul_right_cancel₀` cancellations are gone.
  - **Not realized** (no genuine simplification available without touching frozen statements):
    N10 → N06: `planeKernel` (`:491`) is still built from the explicit left inverse; the N06
    outputs `primitiveKernelHomeomorph`, `primitiveKernelHomeomorph_val`, `kernelAutomorphism`,
    `kernelAutomorphism_val`, `kernelAutomorphism_det`, `primitiveKernel_invariant` remain
    unconsumed. N11 → N07 (W13): `imageIndexEquiv`, `imageIndexEquiv_vertical`,
    `norm_multiple_in_range`, `freeExtensionEquiv_left`, `freeExtensionEquiv_right` remain
    unconsumed (`remove_offset` already does the work of W13 for the two offsets). These eleven
    outputs are for the coordinator: either retire them from the ledger (review §6 proposals 1/2)
    or route them in a later seat.
- **Finding 2 (root namespace / FREE placement).** No declaration of
  `FinitePointWang.lean` is in the root namespace any more. Moved verbatim to FREE modules (names
  unchanged, now namespaced, probed in `Lib/AxiomAudit.lean:10923–10956`):
  `basis_conj`, `basis_conj_sub`, `invariantsEquiv`, `coinvariantsEquiv`, `mem_ker_sub_iff`
  (`Lib/RepresentationTheory/CyclicIntegralAlgebra.lean:587`, section `Matrices`); `pair_coords`,
  `index_pair`, `index_single`, `line_pair`, `span_pair_eq` (same file `:647`, section `Indices`);
  `torusMap_comp_apply`, `character_torusMap`, `orderedCup_one`, `orderedCup_one_single`,
  `orderedCup_two_single` (`Lib/AlgebraicTopology/SingularCochains/LatticeTorus.lean:261–305`,
  namespace `SingularIntegralCohomology`); `cupProduct_one_right`
  (`Lib/Topology/MappingTorus/UnrollingCohomology.lean:1129`, namespace `MappingTorusCohomology`).
  Still in the CHARGED file but namespaced in `Center.Native.FinitePoint.Wang`: `refl_pow`,
  `characterClass_one_smul_injective`, `topCup_two_smul_injective` (small, left in place).
- **Finding 3.** `git diff --check 62194e21 HEAD` → clean (no output).
- **Finding 5.** Deleted: `RelativeCup.lean` `liftedCochain_neg`, `relativeCup_apply`;
  `RelativeCohomology.lean` `endpointsHomeomorph_inl/_inr`; `UnrollingCohomology.lean`
  `circleLift_coe`; `FinitePointWang.lean` `torus_coh_subsingleton` (its two users call
  `torusCoh_subsingleton 3 r` directly). None of them had a user or a ledger record.
- **Finding 6.** Module docstring of `FinitePointWang.lean:11–33` extended by one paragraph each
  for ranks/injectivity, invariant subtori, product images, marked images, indices/common lines.

Signature preservation: a textual comparison of every declaration in the seven touched files
(HEAD `143ba199` vs the fix) reports 0 changed signatures; the removed/added names are exactly the
helpers above, none of which occurs in the ledger (grep of the ledger, 0 hits each). Ledger
SHA-256 re-verified `dda517b6…efd5`.

Checks at `dfaaef5d` (all through `lake.sh`, git env triple exported, `taskset -c 12-15`):

- focused: `lake.sh build` of the five touched Lib modules → `Build completed successfully (8806 jobs).`;
  `lake.sh build Center.Native.FinitePointWang …ImageCohomology …RestrictionCohomology …Cohomology`
  → `Build completed successfully (8830 jobs).`
- recorded types: the per-node probes (`example : <recorded type> := @name`, recorded bodies by
  `rfl`) re-run by `lake.sh env lean`: N01 13, N03 36, N04 20, N05 27, N06 8, N07 21, N08 21,
  N09 18, N10 37, N11 10, N12 6, N13 19, N17 4 — all exit 0, 0 errors.
- `lake build Lib Shared Center Center.Proof.AxiomAudit W4W1` → `Build completed successfully (9857 jobs).`
- `lake build Solution S6Shortcuts S6 Challenge` → `Build completed successfully (9594 jobs).`
- `lake build Lib.AxiomAudit Shared.Proof.AxiomAudit S6.AxiomAudit W4W1.AxiomAudit -v` →
  `Build completed successfully (9838 jobs).`; axiom lines (wrapped lines joined, counted per
  printed declaration): `Lib/AxiomAudit` 4724, `Shared/Proof/AxiomAudit` 125, `S6/AxiomAudit` 35,
  `W4W1/AxiomAudit` 2657, `Center/Proof/AxiomAudit` 622; 0 outside
  `[propext, Classical.choice, Quot.sound]`, 0 `sorryAx`, 0 errors.
- `python3 scripts/lib_stock_census.py --check` → `ratchet PASS: 38 <= baseline 1648`.
- isolation: 0 `.lean` files under `Lib/` import `Shared|Hopf|Center|W4W1|S6`; 0 under `Shared/`
  import `Hopf|Center`; 0 under `Center/` import `Hopf`; the touched Lib modules name no
  `Center.|Hopf.|Shared.|W4W1.|S6.` constant; no `sorry|axiom|opaque|native_decide|admit` in any
  file touched since `62194e21`.
- `git diff --check 62194e21 HEAD` → clean.
- closure (`lake env lean --run scripts/closure_count.lean Center.Native.FinitePointWang <c> <prefix>`):
  `common_lines` 46157 constants, `index_N18_2` 50828, `image_2` 50676,
  `coverPullback_injective_manifold` 50626 — each 0 from `Shared.Proof.LCP`, `Hopf`,
  `Shared.Proof`, `W4W1`.

## B1 move (2026-10-23)

Owner decision B1 ("just move, for now"): the eleven declarations retired by the amended ledger
(SHA-256 `6080464cd0212c9dc8bbd89eac195ad28281ec4e0fb5ecec5937c74862823a0b`, verified at start and
end; GO in the last section of `CENTER_NATIVE_CONE_POINTS_WANG_LEDGER_REVIEW.md`) are moved
verbatim out of `Lib` into `Unused`, following the Stage-6 instruction table of
`/home/goblin/s6-notes/S6-W1-W4/CONE_POINTS_WANG_B1_RETIREMENT_RECEIPT.md`. Branch
`seat/move-simplify-S1-retire` from `center/native @ 792736b3`. Commits `46629e3f` (LatticeTorus),
`ffb0fa1a` (CyclicIntegralAlgebra) and the commit of this section.

Consumer search at `792736b3` (`git grep` of the eleven names outside the two source files and
`Lib/AxiomAudit.lean`): hits only in this receipt and `SIMPLIFY-S1-PROGRESS.md`; no landed
consumer. Neither source file has a `private` declaration; both Unused modules use an ordinary
import of their source module, no `import all`, no visibility change.

### Moves (old file:line at `792736b3` → new file:line)

| Declaration | Old | New |
|---|---|---|
| `SingularIntegralCohomology.primitiveKernelHomeomorph` | `Lib/AlgebraicTopology/SingularCochains/LatticeTorus.lean:569` (block 568–605) | `Unused/AlgebraicTopology/SingularCochains/LatticeTorus.lean:36` |
| `SingularIntegralCohomology.primitiveKernelHomeomorph_val` | same file `:607` (607–610) | same Unused file `:74` |
| `SingularIntegralCohomology.kernelAutomorphism` | `:618` (617–628) | `:80` |
| `SingularIntegralCohomology.kernelAutomorphism_val` | `:630` (630–633) | `:92` |
| `SingularIntegralCohomology.kernelAutomorphism_det` | `:635` (635–650) | `:97` |
| `SingularIntegralCohomology.primitiveKernel_invariant` | `:652` (652–655) | `:114` |
| `CyclicIntegralAlgebra.norm_multiple_in_range` | `Lib/RepresentationTheory/CyclicIntegralAlgebra.lean:413` (413–429) | `Unused/RepresentationTheory/CyclicIntegralAlgebra.lean:38` |
| `CyclicIntegralAlgebra.freeExtensionEquiv_left` | same file `:480` (480–487) | same Unused file `:62` |
| `CyclicIntegralAlgebra.freeExtensionEquiv_right` | `:489` (489–493) | `:71` |
| `CyclicIntegralAlgebra.imageIndexEquiv` | `:528` (527–531) | `:86` |
| `CyclicIntegralAlgebra.imageIndexEquiv_vertical` | `:533` (533–537) | `:91` |

Verbatim: each old block (docstring, statement, proof) is a byte-identical substring of its Unused
file and no longer occurs in the Lib file (scripted check, 11/11). The Unused modules reproduce the
source context: LatticeTorus — legacy (non-`module`) file, `noncomputable section`, `universe u v w`,
the source `open`s, `namespace SingularIntegralCohomology` with its `open`, `section
PrimitiveKernel` with `variable {L : Type} [AddCommGroup L]`; CyclicIntegralAlgebra — `module`,
`public import`, `@[expose] public section`, `noncomputable section`, `universe u v w`,
`open CategoryTheory`, `attribute [local instance] Classical.propDecidable`, `open scoped
BigOperators Matrix`, `namespace CyclicIntegralAlgebra`, sections `Norm` (with its `variable`),
`Extension`, `ImageQuotient` (with its `variable`). Source order kept; the retained helpers
(`mem_ker_of_comp_eq`, `kernelProjection*`, `latticeTorusMap_*`, `latticeCharacter_latticeTorusMap`,
`freeExtensionEquiv`, `ofInjective_symm_apply'`, `inr_quotient_bijective`, `normOnCoinvariants*`,
`powerNorm`) stay in Lib. The only other Lib text change: the module docstring of
`LatticeTorus.lean` no longer describes the moved statements (its old paragraph now opens the
Unused module's docstring, rephrased to name the moved declarations). Both modules are registered
in `Unused.lean` (import + docstring line citing this section).

### Audit lines

`Lib/AxiomAudit.lean` at `792736b3`: 11790–11803 (heading `LatticeTorus (N06)` + six
`#check`/`#print axioms` pairs, heading removed with them as it had no other entry) and the five
pairs 11822–11823, 11826–11833 (the `freeExtensionEquiv` pair 11824–11825 and the other N07 pairs
stay). They become the in-file probes
`Unused/AlgebraicTopology/SingularCochains/LatticeTorus.lean:125–130` and
`Unused/RepresentationTheory/CyclicIntegralAlgebra.lean:105–109`, as `#print axioms` lines only,
following the convention of the existing Unused modules (e.g.
`Unused/Topology/Dimension/CubeBoundaryThreeCells.lean`); the `#check` halves are not carried over.
Printed: `kernelAutomorphism`, `kernelAutomorphism_val` → `[propext, Quot.sound]`; the other nine →
`[propext, Classical.choice, Quot.sound]` — identical to the Lib audit before the move.

### Environment diff

Probe (scratch, `/home/goblin/.claude/jobs/06995e68/tmp/move-S1/envdiff2-{lib,unused}.lean`): for
each of the eleven names, the defining module, universe parameters, `Expr.hash` of type and (when
loaded) value, and `collectAxioms`. Before = importing the two Lib modules at `792736b3`; after =
importing the two Unused modules at the move head; plus importing the two Lib modules at the move
head.

```text
before (Lib @ 792736b3)                                              after (Unused @ head)
primitiveKernelHomeomorph       univs [] type 1808876689 value 2330591378   identical, module Unused.…LatticeTorus
primitiveKernelHomeomorph_val   univs [] type 2672367588                    identical
kernelAutomorphism              univs [] type 1297443150 value 4107358098   type identical, value 2612372456 (see below)
kernelAutomorphism_val          univs [] type 2419905348                    identical
kernelAutomorphism_det          univs [] type 3717984616                    identical
primitiveKernel_invariant       univs [] type 420354211                     identical
norm_multiple_in_range          univs [u] type 979410336                    identical, module Unused.…CyclicIntegralAlgebra
freeExtensionEquiv_left         univs [u] type 2577018826                   identical
freeExtensionEquiv_right        univs [u] type 132736116                    identical
imageIndexEquiv                 univs [u] type 3164040561 value 2536103874  identical
imageIndexEquiv_vertical        univs [u] type 2131774033                   identical
axioms: identical for all eleven
Lib modules at head: all eleven ABSENT
```

The full pretty-printed types are also identical (diff of the probe outputs modulo the module
name). The one value difference is an auxiliary proof name: in the Lib module the elaborator
reused the earlier, identical auxiliary lemma `latticeChartCoh._proof_1`
(`RingHomCompTriple.ids …`) inside `kernelAutomorphism`; in the Unused module there is no earlier
one, so it creates `kernelAutomorphism._proof_1` with the same statement and value, shifting the
other auxiliary names by one (`_proof_1…5` → `_proof_2…6`). With auxiliary proof names and the
module's hygiene scope normalized, the raw `toString` of the two values is identical.
The theorem values are not loaded by the probe (`valueHash -`); their types and axioms agree.

### Spot-check of active outputs

`#check` of the 52 active destinations of N06 (`unrolling_natural`, `top_unrolling`), N09 (18),
N10 (24) and N11 (8), names taken from the amended ledger's destination fields: exit 0, 52
signatures, 0 errors (`spotcheck.lean` in scratch). No file containing an active output changed.

### Checks at the move head (all through the seat's `lake.sh`, cores 0–7)

- per step: `build Unused.<module>` then `build Lib Center Lib.AxiomAudit Unused` →
  `Build completed successfully (9751 jobs).` (step 1), `(9752 jobs).` (step 2).
- `build Lib Shared Center Center.Proof.AxiomAudit W4W1` → `Build completed successfully (9917 jobs).`
- `build Solution S6Shortcuts S6 Challenge` → `Build completed successfully (9634 jobs).`; the only
  `sorry` warning is `Challenge.lean:42:8`.
- `build Lib.AxiomAudit Shared.Proof.AxiomAudit S6.AxiomAudit W4W1.AxiomAudit Unused -v` →
  `Build completed successfully (9927 jobs).`; 8141 printed axiom lists, 0 outside
  `[propext, Classical.choice, Quot.sound]`, no `sorryAx`.
- `python3 scripts/lib_stock_census.py --check` → `ratchet PASS: 38 <= baseline 1648`.
- isolation: 0 `.lean` files under `Lib/` import `Shared|Hopf|Center|W4W1|Unused`; no file outside
  `Unused/` and `Unused.lean` imports `Unused`; 0 `Shared/` imports of `Hopf|Center`; 0 `Center/`
  imports of `Hopf`; no `sorry|admit|native_decide|axiom|opaque` in the new files.
- closure (`env lean --run scripts/closure_count.lean W4W1.NativeCircuit
  Center.Native.mathoverflow_1973_of_native <prefix>`): `103200 constants, 0 from modules with
  prefix Shared.Proof.LCP`; `103200 constants, 0 from modules with prefix Hopf`.
- `git diff --check 792736b3 HEAD` → clean.

Order note: the brief's "build the Unused file, then delete the Lib text" cannot be run literally
(the same names in both modules collide once `Unused.<module>` imports the Lib module), so per
module the Unused file was written, the Lib text deleted, and then both built.

## Continuation: seat `stage6-simplify-S1-2` (2026-11-08)

Model: Claude Opus 5.5 (effort high). Worktree `/home/goblin/hopf-stage6-simplify-S1-2`, branch
`seat/stage6-simplify-S1-2`, from `seat/stage6-cone-sheaf-naturality @ c0242c33` (whose base is
`center/native @ a3544ccf`).

Verified before editing: `git rev-parse HEAD` = `c0242c330e83b349d3fa6f9fb2059726329dfea4`;
`sha256sum CENTER_NATIVE_CONE_POINTS_WANG_LEDGER.md` =
`6080464cd0212c9dc8bbd89eac195ad28281ec4e0fb5ecec5937c74862823a0b` (the frozen GO hash). The
cone-points supplier records are quoted in the S1 records at the cone-points ledger's old hash
`eb598e20…`; that ledger is now at `a00e01106754e843d1703bf96b0ceafdca45cad6690df92d6c73ab2db6717121`
(the 2026-11-08 signature synchronisation, which did not touch N42–N46h). The landed supplier
declarations at `c0242c33` are consumed as they are (ruling (f)).

Destination of all five nodes: the new legacy-header CHARGED file
`Center/Native/FinitePointSpecialization.lean` with exactly the recorded imports
(`Center.Native.FinitePointCharts`, `Center.Native.FinitePointWang`,
`Lib.Topology.Sheaves.ConstantCohomologyNaturality`, `Lib.Topology.Sheaves.EquivariantSliceComparison`)
and openings; registered in `Center.lean`; every output probed in `Center/Proof/AxiomAudit.lean`.
Focused check per boundary: `lake.sh build Center.Native.FinitePointSpecialization`, the signature
probe generated from the ledger record (`example : ∀ <binders>, <type> := @<name>` and `rfl` checks
of recorded bodies, in the recorded openings), and `#print axioms` of every output.

### Boundaries

| Node | Commit | Outputs | Focused check | Axioms |
|---|---|---|---|---|
| N14 | see git log `(S1-N14)` | `directImage`, `Stalk`, `cofinal_evaluation`, `positive_evaluation_isIso`, `zero_evaluation_isIso`, `integerCoefficients`, `integerCohomology`, `integerCohomology_apply`, `epsilon`, `epsilon_apply` | build ✔ (9206 jobs), probe ✔ (12 checks; the recorded body of `integerCoefficients` copied verbatim) | within `[propext, Classical.choice, Quot.sound]` (`integerCoefficients`: `[propext, Quot.sound]`) |

| N15 | see git log `(S1-N15)` | `puncture`, `puncture_le`, `puncture_mono`, `PuncturedSections`, `nu`, `nu_fibre_evaluation`, `nu_restrict`, `nearbyPresheaf`, `nearbyUnit`, `nearbyCoordinates`, `nearbyCoordinates_germ`, `specialization`, `specialization_square`, `specialization_unique`, `sliceEvaluation`, `sliceEvaluation_nu`, `sliceEvaluation_change` | build ✔ (9206 jobs), probe ✔ (22 checks, including `rfl` against the recorded bodies of `puncture`, `PuncturedSections`, `nearbyPresheaf`, `nearbyUnit`, `specialization`; the recorded `by sorry` proof fields of `nearbyPresheaf`/`nearbyUnit` are filled by proofs) | within `[propext, Classical.choice, Quot.sound]` |
| N16 | see git log `(S1-N16)` | `specialization_injective`, `specialization_range` | build ✔ (9206 jobs), probe ✔ (2 checks) | within `[propext, Classical.choice, Quot.sound]` |
| N18 | see git log `(S1-N18)` | `regularGenerator`, `regularGenerator_one`, `regularGenerator_two`, `regularGenerator_three`, `tau`, `tau_regularEvaluation`, `extensionSubgroup`, `regularRestriction`, `regularRestriction_square` | build ✔ (9206 jobs), probe ✔ (11 checks, `rfl` against the recorded bodies of `tau`, `extensionSubgroup`) | within `[propext, Classical.choice, Quot.sound]` |
| N19 | see git log `(S1-N19)` | `extends_iff`, `both_finite_conditions_1`, `both_finite_conditions_2`, `both_finite_conditions_3` | build ✔ (9206 jobs), probe ✔ (4 checks) | within `[propext, Classical.choice, Quot.sound]` |

N14 notes: the inclusion of the central fibre into the preimage of a disc is a homotopy equivalence
with inverse the retraction (`fibreHomotopyEquiv`, from the landed `contraction`,
`retraction_inclusion`); with `comparison_naturality` the neighbourhood evaluation is an isomorphism
over every disc (`neighborhoodEvaluation_isIso`), and `cofinalEvaluation_isIso` makes the canonical
evaluation an isomorphism in every degree (`canonicalEvaluation_isIso`); the positive-degree
statement follows by `canonicalEvaluation_positive`. `integerCohomology` is the homology of the
coefficient isomorphism of cochain complexes (`coefficientIso`), `epsilon` the composite of
evaluation, comparison, `integerCohomology` and pullback along `fibreHomeo`; both `_apply` lemmas
are `rfl`.

N15 notes. `sliceEvaluation z` is the slice formula of `nu_fibre_evaluation` (germ at `[z]`,
canonical evaluation, comparison, pullback along `fibreAtMap z`). Near any point a section of
`Rʳf_*ℤ` is represented by a class on a preimage (`exists_localClass`: degree zero by
`R⁰f_* = f_*`, `zeroClass`; positive degree by `exists_localRepresentative` and
`neighborhoodEvaluation_openComparison`), and at such points the evaluation is the singular
pullback of the comparison of that class along the slice (`pointEvaluation_eq_of_class`). Slices
over a small free disc are homotopic (`sliceMap_homotopic`), so the evaluation is locally constant
in `z`; the punctured disc is connected (image of `ℂ ∖ {0}` under a radial map and the hyperbolic
exponential, `isPreconnected_punctured`), so it is independent of `z` (`sliceEvaluation_eq`).
Translating `z` by the stabiliser pulls back along the cyclic action (`sliceEvaluation_change`,
from `fibreAt_smul`), so the value is invariant. `nu` is the evaluation at a chosen punctured point;
bijective onto the invariants: positive degree through the landed local-system isomorphism
`regularComparisonData`/`comparisonHom_isIso` restricted to the trace of the punctured disc on the
regular locus (`toLocalSystem`) and a cyclic-component argument (evaluation on the lifted disc,
whose stabiliser is generated by `gen i`: `section_eq_zero`, `translateSection`); degree zero
through `zeroClass` and the constancy of locally constant functions on the connected preimage
(`liftMap_surjective`, `constantClass`). `nearbyCoordinates` is the stalk map of the compatible
evaluations `nearbyEvaluation` (through any disc inside the neighbourhood, `nu_res_eq`), an
isomorphism by `cofinalEvaluation_isIso`. `specialization_square`: represent the germ by a class on
the preimage of a disc; the slice through the chosen punctured point and the central slice
`x ↦ [(pᵢ, x)] = fibreHomeo (orbitMap x)` are homotopic in that preimage by the radial contraction
of the disc (`sliceHomotopy`). This uses neither the cellular comparison nor the sheaf-level
`EquivariantSliceComparison.sheaf_slice_comparison` (the direct homotopy is shorter).

N16 notes: injectivity from `specialization_square`, the manifold-route injectivity
`Cohomology.coverPullback_injective_manifold` (P066) and `epsilon`; the range equality from
`specialization_square` and surjectivity of `epsilon`.

N18 notes (the period identity of P075c). `regularGenerator b` is the integral class of the
generator `(torusInvariantsEquivInt b).symm 1` of `Hᵇ(T⁴; ℤ)^Γ`. The universal-coefficient
evaluation `torusCohomologyDual` of a `ULift ℤ` class is the integral evaluation of its integral
class (`torusCohomologyDual_eq_evaluation`, on representatives, with the retained N17 input
`SingularCohomologyCoverTransfer.evaluation_positive`); the dual coordinates of the generator are
the fixed vectors `vγ`, `q`, `γuw` (`torusInvariantsEquivVectors_symm_dual`); the periods of `γ`, `q`,
`h` on the coordinate homology classes are the same vectors (`gamma_period`, `q_period`,
`h_period`, from `characterClass_period`, `wedgeTwo_period`, `wedgeThree_period`); a class of the
torus is determined by its periods (`coh_eq_of_periods`). `tau_regularEvaluation` is the
expansion of an invariant in the generator. `regularRestriction` is the restriction from the regular
open; `regularRestriction_square` evaluates the restricted section at the chosen punctured point as
the stalk map of the regular comparison data there, which is the invariant coordinate of the
global regular section (`regularSectionsEquivInvariants_val`).

N19 notes. `extends_iff`: a germ at `bᵢ` is the germ of a section over a disc
(`exists_germ_eq`, `radius_cofinal`); by `specialization_germ` and `regularRestriction_square` the
two `ν`-coordinates agree, and `ν` is injective. `both_finite_conditions_*`: `map τ (comap τ L₀ ⊓
comap τ L₁) = range τ ⊓ L₀ ⊓ L₁` with `range τ` the generator line (`range_tau`) and
`Lᵢ = invariantsᵢ ⊓ range coverPullbackᵢ` (`specialization_range`); the generator line lies in both
invariant lattices (`common_lines`), so the result is the intersection of the two line images
(`line_intersection_N18e/f/g`: `3ℤγ ∩ 4ℤγ`, `ℤq ∩ 2ℤq`, `ℤh ∩ 2ℤh`), computed by
`span_smul_inf_span_smul` in the torsion-free directions `γ, q, h`.

### Returns

None. No type, visibility, API or dependency mismatch with the frozen records; no statement found
false. The only deviations from the recorded text are permitted fills: the `by sorry` proof fields
of the recorded bodies of `nearbyPresheaf` (`map_id`, `map_comp`) and `nearbyUnit` (`naturality`)
are proved; the bodies' data are verbatim.

### Mirror-record aliasing (cone-points ledger, SHA-256 `a00e0110…6717121`)

Every signature of the eighteen cone-points mirror records was elaborated, in that record's own
`open`/namespace header, as `example : ∀ <binders>, <type> := @<name>` against the declarations of
this file (`/home/goblin/.claude/jobs/06995e68/tmp/stage6-simplify-S1-2/cpmirror.lean`, generated
by `mkcpprobe.py`; 42 checks, exit 0). Each mirror record is therefore realised by the same-named
declaration with the same statement:

| Mirror record | Realising declarations (`Center.Native.FinitePoint.Specialization.*`) | S1 node |
|---|---|---|
| N45a | `directImage`, `Stalk`, `cofinal_evaluation` | N14 |
| N45b | `positive_evaluation_isIso` | N14 |
| N45c | `zero_evaluation_isIso` | N14 |
| N45e | `integerCoefficients`, `integerCohomology`, `integerCohomology_apply`, `epsilon`, `epsilon_apply` | N14 |
| N47a | `puncture`, `puncture_le`, `puncture_mono`, `PuncturedSections`, `nu`, `nu_fibre_evaluation` | N15 |
| N47b | `nu_restrict` | N15 |
| N47c | `nearbyPresheaf`, `nearbyUnit`, `nearbyCoordinates`, `nearbyCoordinates_germ`, `specialization` | N15 |
| N47d | `specialization_square` | N15 |
| N47e | `specialization_unique` | N15 |
| N47f | `sliceEvaluation`, `sliceEvaluation_nu`, `sliceEvaluation_change` | N15 |
| N47g | `specialization_injective` | N16 |
| N47h | `specialization_range` | N16 |
| N48a | `regularGenerator`, `regularGenerator_one`, `regularGenerator_two`, `regularGenerator_three`, `tau`, `tau_regularEvaluation`, `extensionSubgroup` | N18 |
| N48f | `regularRestriction`, `regularRestriction_square` | N18 |
| N48b | `extends_iff` | N19 |
| N48c | `both_finite_conditions_1` | N19 |
| N48d | `both_finite_conditions_2` | N19 |
| N48e | `both_finite_conditions_3` | N19 |

The predecessor lists differ from the mirror records as the Wang textbook says (P075a): N47d does not
use the cellular N26h, N47g uses P066 (`coverPullback_injective_manifold`), N47h uses the Wang image
tables; in addition this realisation of N47d uses neither N46h nor N41a/N41c but the direct radial
homotopy of slices (`sliceHomotopy`).

### Final checks (seat `stage6-simplify-S1-2`, at the N19 commit)

All through `/home/goblin/seats/stage6-simplify-S1-2/lake.sh` with the git env triple exported.

- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1` — exit 0,
  `Build completed successfully (10222 jobs).`; 10284 `#print axioms` lists in the build output,
  every one within `[propext, Classical.choice, Quot.sound]` (9956 full, 266 `[propext, Quot.sound]`,
  57 `[propext]`, 5 `[Quot.sound]`; 44 declarations without axioms; no `sorryAx`); the 42 new
  outputs among them.
- `lake.sh build Solution S6Shortcuts S6 Challenge` — exit 0, `Build completed successfully (9765 jobs).`
- Isolation greps (`--include='*.lean'`): nothing in `Lib/` imports Shared/Hopf/Center/W4W1/Unused;
  nothing in `Shared/` imports Hopf/Center; nothing in `Center/` imports Hopf — all empty. No new
  FREE file. No `sorry`/`axiom`/`opaque`/`native_decide`/`maxHeartbeats` in the new file.
- `python3 scripts/lib_stock_census.py --check` — `ratchet PASS: 38 <= baseline 1648`.
- `git diff --check c0242c33 HEAD` — clean.
- Closure (`lake.sh env lean --run scripts/closure_count.lean Center.Native.FinitePointSpecialization <c> <prefix>`;
  the module is the one holding the outputs — `Center.Native.FinitePointWang` does not contain them):
  - `both_finite_conditions_1`: 79002 constants, 0 from `Shared.Proof.LCP`, 0 from `Hopf`;
  - `both_finite_conditions_2`: 79075 constants, 0 / 0;
  - `both_finite_conditions_3`: 79095 constants, 0 / 0;
  - `specialization_square`: 71491 constants, 0 / 0;
  - `extends_iff`: 76426 constants, 0 / 0.

### Simpler mathematics

1. **Positive degrees only for `nu` and the specialization** (best). The consumers N18/N19 use
   `nu`, `specialization` and `sliceEvaluation` only in degrees `b + 1 = 1, 2, 3`. The frozen
   signatures quantify over every `r`, which forces a separate degree-zero argument
   (`zeroClass`, `liftMap`, `constantClass`, `sliceEvaluation_zero_eq`, about 180 lines) because the
   landed local-system comparison `regularComparisonData` exists only in positive degree. Restating
   N15–N16 for `r + 1` (or for `b : Fin 3`) deletes that branch with no loss downstream.
2. **Cyclic components by the landed Lib lemma.** `section_eq_zero` and `translateSection` (about
   120 lines) are the special case of `PrincipalCoverLocalSystem.CyclicComponentData.sectionsEquiv`
   (`Lib/Topology/Sheaves/PrincipalCoverLocalSystem/CyclicComponentSections.lean`, landed); it is
   not in the recorded import closure of this file. A Stage-5 import amendment would let `nu` be
   `toLocalSystem ≫ sectionsEquiv` directly.
3. **No sheaf-level slice comparison.** The specialization equality needs only that the slice through
   a punctured point and the central slice are homotopic inside the preimage of the disc (radial
   contraction) and singular-cohomology homotopy invariance, combined with a local representative of
   the germ; the sheaf-level `EquivariantSliceComparison` (N46h) and the central-slice homotopy
   equivalence are not needed for S1. They remain correct landed inputs; for this packet they could
   be dropped from the dependency list.
4. **Period identity from `TorusCohomologyRing`.** `regularGenerator_one/two/three` (the P004a period
   identity, about 150 lines with `torusCohomologyDual_eq_evaluation`) would be a few lines from the
   landed `Center/Native/TorusCohomologyRing.lean` (`paperGradedMarking_dual_two/three`,
   `coefficientNormalization_evaluation`), again outside the recorded import closure.

Model and effort: Claude Opus 5.5, effort high (stated also in the final message).
