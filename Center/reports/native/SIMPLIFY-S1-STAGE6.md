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

## Returns and supplier waits

- none so far.
