# K5 — Stage 6 receipt: the smooth filling gauge

Model: Claude Opus 5.5, effort high. Started 2026-10-27.

Worktree `/home/goblin/hopf-stage6-algebra-K5`, branch `seat/stage6-algebra-K5`, created from
`center/native` at `7c957af8a7b926a9b36fcb5ffe1cc6b7d1a737b7` (verified with `git rev-parse HEAD` before
the first edit). Ledger `/home/goblin/s6-notes/S6-W1-W4/CENTER_NATIVE_SMOOTH_FILLING_GAUGE_LEDGER.md`,
SHA-256 `bc0fed0192b5991f571a55df44398bc8b91993696279378c70ff60d3117e7132` (verified, equal to the reviewed
hash). Textbook SHA-256 `af402e670eed3001e3d5a8db4be784e0393e8fe49d845c3c0953a3eb884d2c8d` (verified).
Toolchain Lean v4.33.0, Lake 5, through `/home/goblin/seats/stage6-algebra-K5/lake.sh` (cores 8-15).
Progress and resume notes: `PROGRESS.md` next to this file.

Ledger re-freeze (recorded by the fresh agent that resumed the branch at `64cc1aa4`, 2026-10-28): the
K5 ledger was recertified against the amended K4 ledger and is frozen GO at SHA-256
`824c58cd54e9ccec4c355f55bb391b8e11efc3413d7de47fe6eb9400fde4ef85` (verified with `sha256sum`; section
"Re-freeze 2026-10-27 — targeted recertification against amended K4" of
`CENTER_NATIVE_SMOOTH_FILLING_GAUGE_LEDGER_REVIEW.md`, receipt `RECERT_K5_VS_K4_AMEND_2026-10-27.md`).
The boundaries up to B02 were built against the previous hash
`bc0fed0192b5991f571a55df44398bc8b91993696279378c70ff60d3117e7132`; the only edits are the two K4 N18
quotations (`ZMod.signed_crt`, `ZMod.signed_bezout_normalizer` without the binders `hm`/`hr`) and the K4
supplier fingerprint — CHARGED supplier records that are supplier waits at this head (K4 not merged), so
no implemented boundary is affected. Boundaries from B29 on are built against `824c58cd…`.

## Actual supplier signatures

`SUPPLIER-SIGNATURES.md` next to this file: every declaration quoted in the ledger §4.3 supplier
blocks, looked up at head `7c957af8` (905 resolve, with their actual types; 343 do not exist at head).
Summary of the missing ones:

- K3: all landed (the three N14 names listed as missing are an extraction artifact; they exist under
  `MappingTorus.LatticeModel.Data`).
- K4 N18 `ZMod.signed_crt`, `ZMod.signed_bezout_normalizer`; K4 N60
  `Center.Native.Algebra.NoetherComplement.geometric_charge`,
  `Center.Native.Algebra.NoetherComplement.signed_unit_framing` — not at head (K4 Stage 6 on
  `seat/stage6-algebra-K4`, not merged): supplier wait.
- C5 N01, N03–N07, N20 (54 names) — C5 Stage 6 has not landed: supplier wait.
- C3 N11, N18–N23, N26–N30, N33, N35, N38, N40, N41, N44–N48, N50, N51 — not at head (C3 Stage 6 on
  `seat/stage6-complex-C3-6`): supplier wait wherever a K5 node consumes them.

## Boundaries

| Boundary | Commit | Outputs | Focused check | Axioms |
|---|---|---|---|---|
| B01 | (this commit) | 7/7 | `lake.sh build Lib.Topology.Toric.LogarithmicShear` exit 0 | all 7 within `[propext, Classical.choice, Quot.sound]` |
| B04 | (commit `B04` subject in `git log`) | 2/2 | `lake.sh build Lib.Geometry.Manifold.SmoothLocalization` exit 0 | all 2 within `[propext, Classical.choice, Quot.sound]` |
| B05 | (commit `B05` subject in `git log`) | 2/2 | `lake.sh build Lib.Geometry.Manifold.Flow.Continuation` exit 0 | all 2 within `[propext, Classical.choice, Quot.sound]` |
| B11 | (adoption; commit `B11` subject in `git log`) | 2/2 landed (K3) | name check at head, no new declaration | landed K3 outputs, audited in `Lib/AxiomAudit.lean` |
| B12 | (adoption; commit `B12` subject in `git log`) | 12/12 landed (K3) | name check at head, no new declaration | landed K3 outputs, audited in `Lib/AxiomAudit.lean` |
| B13 | (adoption; commit `B13` subject in `git log`) | 81/81 landed (K3) | name check at head, no new declaration | landed K3 outputs, audited in `Lib/AxiomAudit.lean` |
| B14 | (adoption; commit `B14` subject in `git log`) | 10/10 landed (K3) | name check at head, no new declaration | landed K3 outputs, audited in `Lib/AxiomAudit.lean` |
| B15 | (adoption; commit `B15` subject in `git log`) | 30/30 landed (K3) | name check at head, no new declaration | landed K3 outputs, audited in `Lib/AxiomAudit.lean` |
| B16 | (adoption; commit `B16` subject in `git log`) | 27/27 landed (K3) | name check at head, no new declaration | landed K3 outputs, audited in `Lib/AxiomAudit.lean` |
| B23 | (adoption; commit `B23` subject in `git log`) | 2/2 landed (K3) | name check at head, no new declaration | landed K3 outputs, audited in `Lib/AxiomAudit.lean` |
| B28 | (adoption; commit `B28` subject in `git log`) | 40/40 landed (K3) | name check at head, no new declaration | landed K3 outputs, audited in `Lib/AxiomAudit.lean` |
| B20 | (commit `B20` subject in `git log`) | 1/1 | `lake.sh build Lib.Topology.Covering.CyclicAffine` exit 0 | all 1 within `[propext, Classical.choice, Quot.sound]` |
| B21 | (commit `B21` subject in `git log`) | 1/1 | `lake.sh build Lib.GroupTheory.FreeProduct.Torsion` exit 0 | all 1 within `[propext, Classical.choice, Quot.sound]` |
| B22 | (commit `B22` subject in `git log`) | 2/2 | `lake.sh build Lib.Topology.Covering.FreeProductDiagonal` exit 0 | all 2 within `[propext, Classical.choice, Quot.sound]` |
| B26 | (commit `B26` subject in `git log`) | 5/5 | `lake.sh build Lib.LinearAlgebra.InvariantTransvection` exit 0 | all 5 within `[propext, Classical.choice, Quot.sound]` |
| B35 | (commit `B35` subject in `git log`) | 1/1 | `lake.sh build Lib.RepresentationTheory.CyclicFreeProductCocycle` exit 0 | all 1 within `[propext, Classical.choice, Quot.sound]` |
| B41 | (commit `B41` subject in `git log`) | 1/1 | `lake.sh build Lib.GroupTheory.AffineCharge` exit 0 | all 1 within `[propext, Classical.choice, Quot.sound]` |
| B47 | (commit `B47` subject in `git log`) | 5/5 | `lake.sh build Lib.LinearAlgebra.Matrix.GraphShear` exit 0 | all 5 within `[propext, Classical.choice, Quot.sound]` |
| B03 | (commit `B03` subject in `git log`) | 1/1 | `lake.sh build Lib.Data.ZMod.SignedChineseRemainder` exit 0 | all 1 within `[propext, Classical.choice, Quot.sound]` |
| B34 | (commit `B34` subject in `git log`) | 1/1 | `lake.sh build Lib.Topology.Equivariant.TranslationCocycles` exit 0 | all 1 within `[propext, Classical.choice, Quot.sound]` |
| B36 | (commit `B36` subject in `git log`) | 1/1 | `lake.sh build Lib.Topology.Covering.Quotient` exit 0 | all 1 within `[propext, Classical.choice, Quot.sound]` |
| B32 | (commit `B32` subject in `git log`) | 1/1 | `lake.sh build Lib.Topology.MappingTorus.AffineUntwisting` exit 0 | all 1 within `[propext, Classical.choice, Quot.sound]` |
| B38 | (commit `B38` subject in `git log`) | 1/1 | `lake.sh build Lib.Topology.MappingTorus.TranslationRestriction` exit 0 | all 1 within `[propext, Classical.choice, Quot.sound]` |
| B42 | (commit `B42` subject in `git log`) | 1/1 | `lake.sh build Lib.Topology.MappingTorus.TranslatedMeridian` exit 0 | all 1 within `[propext, Classical.choice, Quot.sound]` |
| B18 | (commit `B18` subject in `git log`) | 6/6 | `lake.sh build Center.Native.Algebra.SmoothFillingGauge` exit 0 | all 6 within `[propext, Classical.choice, Quot.sound]` |
| B19 | (commit `B19` subject in `git log`) | 5/5 | `lake.sh build Center.Native.Algebra.SmoothFillingGauge` exit 0 | all 5 within `[propext, Classical.choice, Quot.sound]` |
| B24 | (commit `B24` subject in `git log`) | 6/6 | `lake.sh build Center.Native.Algebra.SmoothFillingGauge` exit 0 | all 6 within `[propext, Classical.choice, Quot.sound]` |
| B25 | (commit `B25` subject in `git log`) | 4/4 | `lake.sh build Center.Native.Algebra.SmoothFillingGauge` exit 0 | all 4 within `[propext, Classical.choice, Quot.sound]` |
| B27 | (commit `B27` subject in `git log`) | 7/7 | `lake.sh build Center.Native.Algebra.SmoothFillingGauge` exit 0 | all 7 within `[propext, Classical.choice, Quot.sound]` |
| B48 | (commit `B48` subject in `git log`) | 4/4 | `lake.sh build Center.Native.Algebra.SmoothFillingGauge` exit 0 | all 4 within `[propext, Classical.choice, Quot.sound]` |
| B40 | (commit `B40` subject in `git log`) | 1/1 | `lake.sh build Center.Native.Algebra.SmoothFillingGauge` exit 0 | all 1 within `[propext, Classical.choice, Quot.sound]` |
| B17 | (commit `B17` subject in `git log`) | 2/2 | `lake.sh build Lib.Geometry.Manifold.Gluing.Annular` exit 0 | all 2 within `[propext, Classical.choice, Quot.sound]` |
| B45 | (commit `B45` subject in `git log`) | 3/3 | `lake.sh build Lib.Geometry.Manifold.Gluing.TranslationReduction` exit 0 | all 3 within `[propext, Classical.choice, Quot.sound]` |
| B02 | (commit `B02` subject in `git log`) | 2/2 | `lake.sh build Center.Native.Algebra.SmoothFillingGauge` exit 0 | all 2 within `[propext, Classical.choice, Quot.sound]` |
| B29 | (commit `B29` subject in `git log`) | 13/13 | `lake.sh build Center.Native.Algebra.SmoothFillingGauge` exit 0 | all 13 within `[propext, Classical.choice, Quot.sound]` |
| B30 | (commit `B30` subject in `git log`) | 8/8 | `lake.sh build Center.Native.Algebra.SmoothFillingGauge` exit 0 | all 8 within `[propext, Classical.choice, Quot.sound]` |
| B33 | (commit `B33` subject in `git log`) | 7/7 | `lake.sh build Center.Native.Algebra.SmoothFillingGauge` exit 0 | all 7 within `[propext, Classical.choice, Quot.sound]` |
| B37 | (commit `B37` subject in `git log`) | 17/17 | `lake.sh build Center.Native.Algebra.SmoothFillingGauge` exit 0 | all 17 within `[propext, Classical.choice, Quot.sound]` |
| B39 | (commit `B39` subject in `git log`) | 1/1 | `lake.sh build Center.Native.Algebra.SmoothFillingGauge` exit 0 | all 1 within `[propext, Classical.choice, Quot.sound]` |
| B44 | (commit `B44` subject in `git log`) | 43/43 | `lake.sh build Center.Native.Algebra.SmoothFillingGauge` exit 0 | all 43 within `[propext, Classical.choice, Quot.sound]` |
| B06 | (commit `B06` subject in `git log`) | 14/14 | `lake.sh build Lib.Geometry.Manifold.Flow.NormalCrossingDeformation` exit 0 | all 14 within `[propext, Classical.choice, Quot.sound]` |
| B07 | (commit `B07` subject in `git log`) | 10/10 | `lake.sh build Lib.Geometry.Manifold.Flow.NormalCrossingDeformation` exit 0 | all 10 within `[propext, Classical.choice, Quot.sound]` |

## Notes on the recorded contexts

- B01: the recorded visibility line `open scoped ContDiff Manifold BigOperators Matrix` does not elaborate
  with the recorded imports (the namespaces `ContDiff`, `Manifold` do not exist there); the file opens
  `BigOperators Matrix` only. `Mathlib.Analysis.SpecialFunctions.Pow.Continuity` replaces
  `Pow.Real` (it imports it) because the limit `r^a → 0` uses `Real.continuousAt_rpow_const`. No public
  output changes.
- B20: the recorded imports do not provide `NormedSpace` or `≃L`; `Mathlib.Analysis.Normed.Module.Basic` and `Mathlib.Topology.Algebra.Module.Equiv` are added. `hA`, `hM`, `hv` are recorded hypotheses the proof does not need (`linter.unusedVariables` off for the declaration).
- B26: the recorded `open Set Function Filter Topology` does not elaborate with the recorded import (no `Topology` namespace); the file opens `Set Function Filter`.
- B35: the recorded `open Set Function Filter Topology` does not elaborate with the recorded imports; the file opens `Set Function`. Imports `Mathlib.LinearAlgebra.AffineSpace.AffineEquiv` and `Mathlib.Data.ZMod.Basic` are added (the affine action, `ZMod.lift`). The recorded `hm` is not needed by the proof.
- B41: the recorded `open Set Function Filter Topology` does not elaborate with the recorded imports; the file opens `Set Function`; `Mathlib.Algebra.Group.Subgroup.Lattice` is added for `Subgroup.closure`.
- B47: the recorded `open scoped ContDiff Manifold …` does not elaborate with the recorded imports; the file opens `BigOperators Matrix`.
- B03: own output `ZMod.signed_residue_bijective` only. The other two recorded outputs `ZMod.signed_crt`, `ZMod.signed_bezout_normalizer` are the frozen K4 N18 contract (destination: this same file), not at head: SUPPLIER WAIT on K4 Stage 6 (`seat/stage6-algebra-K4` creates this file too — merging the two branches needs the two file contents concatenated).
- B19: `Lib.Topology.Equivariant.AffineSections` is added to the imports (the recorded `EquivariantAffine.PreciseSlices` lives there). Closed smaller ends: for b ≤ 1/2 the end of radius b is the closed inner half minus the open image of radii > b; for b > 1/2 it is the inner half union the compact image of radii in [1/2, b].
- B25: the freeness input is the recorded body of `residueHypotheses` (the native `openCenterHypotheses_of_baseDiscreteness`); the FREE N20/N22/N23 statements are not needed by this proof.
- B27: the two residue statements are proved directly by integer divisibility (`ZMod.intCast_zmod_eq_zero_iff_dvd`, `omega`); the K4 N18 interface `ZMod.signed_crt`/`signed_bezout_normalizer` (not at head) is not used. No statement depends on it.
- B48: the frame identity is proved by direct multiplication; the FREE N47 block lemma is not needed for the literal 2 × 4 frame.
- B02: `Lib.Topology.Toric.LogarithmicShear` is imported (N01). The deck translation is excluded by enumerating the rays of the base cone rather than through `finite_translation_stabilizer`.

- B29: `residueCollar` is `collar ∘ (Θ × id)` for the homeomorphism `Θ : A_{M₀,c(r₁,r₂)} ≃ₜ MT(g₀)`,
  `[x, s] ↦ [x - p_c(s) + p_{c₀}(s), s]`, composed of the two landed K3 untwistings and
  `nativeHomeomorph`; open embedding and range come from the landed `ToricCap.collar` results. The
  local-diffeomorphism clause: the collar is smooth through its lift `capMk ∘ torusMk ∘ affineParam` on
  `ℝ⁴ × ℝ × (0,1)` and the local inverses of the covering `ℝ⁴ × ℝ → A_{M₀,c}`; its inverse on the torus
  part is smooth through `CoveringQuotient.contMDiffOn_of_comp_of_image` and the local logarithmic section
  `ToricCap.localParam` (branch / `logInv` / `torusCoordMap`). Private helpers (not consumed by later
  nodes): `realMat_A₁_mulVec`, `residueCuspShift_eq`, `paper_cuspShift_eq`, `cuspPolynomial_add_one`,
  `contDiff_cuspPolynomial`, `cuspPath`, `isotopy_eq`, `boundaryHomeomorph`, `range_collar`,
  `tubeLift`, `contMDiff_tubeLift`, `residueCollar_projection`, `contMDiff_residueCollar`,
  `residueCollar_isOpenEmbedding`, `range_residueCollar`, `localBoundary`, `contDiffAt_localBoundary`,
  `residueCollar_localBoundary`, `capMk_torusTube`. The FREE N01 and the N18/N19 outputs are not needed by
  the proof.
- B30: `openShear`/`normalizeOpen` are the maps of open centers induced by the fibrewise shear `(b, x) ↦ (b, S x)`, which conjugates `t_λ ↦ t_{Sλ}`, `ã_i ↦ t_{l_i} ã_i'` (`S v_i = v_i' + ord_i · l_i`); smooth through the covering-quotient charts. `residueEnd` is `normalizeOpen⁻¹ ∘ φ₀ ∘ (Ψ × id)` with `Ψ = nativeHomeomorph ∘ affineConjugacy` of the K3 intertwiner `S_{4r₁+3r₂}` (which moves `c(r₁, r₂)` to `c₀`), `φ₀ = toricCusp.cuspEnd`; embedding and closed smaller ends are transported from the landed `cuspEnd_isOpenEmbedding` and `native_geometric_inputs`, compactness is the K3 `total_topology`, the local-diffeomorphism clause comes from the lift `(horoPoint s r, x)` and the horocyclic coordinates `ToricCap.horoParam`. The B29 proof now shares the private helpers `isLocalDiffeomorph_of_isOpenEmbedding` and `contMDiff_boundary_of_lift` (B29 outputs unchanged). Further private helpers: `totalLinear` (+ apply lemmas), `realMat_mulVec_cancel`, `realVec_nsmul`, `conj_mem_deckGroup`, `openMap`, `openMap_mk`, `openHomeo`, `contMDiff_totalLinear`, `contMDiff_openMap`, `shearMatrix_mul_neg`, `shearMatrix_neg_mul`, `fillingVector_add_mul`, `shear_conj`, `shear_conj_symm`, `normalize_conj`, `normalize_conj_symm`, `realMat_shear_mulVec`, `shearIntertwiner`, `shear_residueCuspShift`, `boundaryShear_mem`, `boundaryShear`, `cuspEnd_mk`, `endLift`, `contMDiff_endLift`, `residueEnd_isOpenEmbedding`, `residueEnd_horoParam`.
- B33: `finiteLiftChange` reuses the B30 open-center machinery with `S = T = 1` (the two deck groups coincide: `ã_i' = t_{n_i e_δ} ã_i`). `boundaryLiftChange` is the descent `[x, s] ↦ [x + s t, s]`, `t = (n₁+n₂) e_δ`, of K3's `descend` (exact on real lifts since `c(r₁+3n₁, r₂+4n₂) = c(r₁, r₂) - t` and `M₀ t = t`); the K3 N32 output `integral_fixed_shift_comparison` is existential over a type `Total (d - t)` that is only propositionally the residue boundary, so the descent is built directly (same construction). `finite_lift_exact_annulus`: `H` is the extension by the identity (`Collar.extendHomeomorph`) along `residueEnd` of the K3 `cutoff` of the exactly covariant lift `s ↦ s t - (n₁+n₂) e_γ` (a lift of `s ↦ [s t]`, covariant because `N_Λ(-e_γ) = e_δ`) with a `ContDiffBump` radial profile; its smoothness is a private single-map version of the K3 `Collar.smooth_extension`, which is stated for a common model space `F` on both sides and so does not apply to `residueEnd` (models `(ℝ⁴ × ℝ) × ℝ` and `ℂ³`) — for the ledger: `Collar.smooth_extension` could take two model spaces. Private helpers: `one_mulVec_filling`, `lift_conj`, `lift_conj_symm`, `liftShift`, `liftShift_fixed`, `residueCuspShift_lift`, `continuous_liftShift_mk`, `boundaryLiftHomeo`, `boundaryLiftHomeo_mk`, `boundaryLiftHomeo_symm_mk`, `contMDiff_extendMap_of_smooth`, `liftOffset`, `liftSection`, `liftSection_covariant`, `liftSection_mk`.
- B37: imports `Lib.Topology.Equivariant.TranslationCocycles` (recorded; it provides `EquivariantAffine.smooth_section`); the recorded `Lib.RepresentationTheory.CyclicFreeProductCocycle` and `Lib.Topology.Covering.Quotient` imports are not added (the first unused, the second already transitive). The lift of `lift_smooth_torus_translation` is the K3 `lift_unique`/`lift_smooth` of `nativeData` on the simply connected `ℍ`; the cocycle is the constant lattice defect. `global_boundary_image` (⊆): `g ↦ γ(λ_g)` is a character of `Γ` (by `γ_homologyRep`), trivial on the finite-order generators, so `γ(λ_{a₀}) = 0` — proved directly instead of through the recorded N34 `invariant_character_cocycle` (whose `ℤ`-linear representation argument would need a separate packaging of `homologyRep`); (⊇): integer multiples of the generator. `boundary_generator`: the cocycle is the orbit of `0` under `Γ.lift` of the affine permutations `x ↦ A₁x + (0,1,-2,0)` (order 3: `(1 + A₁ + A₁²)w₁ = 0`) and `x ↦ A₂x`, instead of the recorded N35 `exists_prescribed_cocycle` (stated for `Monoid.CoprodI`, while `Γ` is the binary `Monoid.Coprod`); the smooth lift is `EquivariantAffine.smooth_section` (K3 N12). `globalTranslation` descends `liftedTranslation` through the generic covering-quotient map `quotMap` (the B30 `openMap` is now `quotMap` of `totalLinear`, outputs unchanged); the recorded N36 `smooth_descended_homeomorph` is not needed. The action smoothness `contMDiff_baseSmul` and the real manifold structure of `ℍ` are re-derived locally (the same facts are `Center.Native.FinitePoint.Charts.action_smooth`/`upperHalfPlane_isManifold_real`, not imported here because `FinitePointCharts` pulls singular homology). Private helpers: `lattice_const`, `intCast_vec_injective`, `SmoothTranslationLift.zsmul`, `contMDiff_baseSmul`, `realRep`, `realRep_apply`, `generatorValue`, `generatorPerm₁`, `generatorPerm₂`, `generatorPerm₁_pow`, `generatorPerm₂_pow`, `generatorAction`, `generatorAction_apply`, `liftedTranslation_symm`, `liftedTranslation_translation`, `liftedTranslation_conj`, `contMDiff_total_fst`, `contMDiff_liftedTranslation`, `quotMap`, `continuous_quotMap`, `contMDiff_quotMap`.
- B39: the recorded import `Lib.Topology.MappingTorus.TranslationRestriction` (N38 `exact_on_subset`) is not needed and not added. Proof: a global lift `h` of class `(0, λ₁)` (B37); the difference `v(s, r) - h(b(s, r))` has defect `δ = λ - λ_{a₀}` with `δ₀ = δ₁ = 0`, made exactly covariant by the lattice vector `u = (-δ₃, δ₂, 0, 0)` (`N_Λ u = δ`); its radial cutoff `ψ` on `ℍ` (in the horocyclic coordinates `s = 2 re w`, `r = (1/2)/im w`) is cusp-covariant and supported in a closed horoball `B̄_H`, `H > 1/2`; it extends by `Γ`-equivariance from `B_{1/2}` (precise invariance) to a smooth equivariant map with zero cocycle — smooth because the translates of `B̄_H` form a closed set (a private generalization `isClosed_iUnion_closedHoroball` of the landed `isClosed_iUnion_preimage_closedHoroball` from `B̄_{2R}` to any `B̄_H`, `H > R`, needed since the collar annulus may reach `H < 1`). The global lift is `h` plus that extension. Private helpers: `log_le_dist_of_mem`, `isClosed_iUnion_closedHoroball`, `contMDiff_cuspCoord`, `horoS`, `horoR`, `contMDiff_horoS`, `contMDiff_horoR`, `horoS_a₀`, `horoR_a₀`, `equivariant_extension`.
- B44: the translated end is `residueEnd` after the shift `([x, s], r) ↦ ([x + v(s, r)], s], r)` (the K3 translation by the section `s ↦ [v(s, r)]`, a section because `λ` is integral). Open embeddings via the shift homeomorphism of the annulus; transitions smooth through the local inverses of `residueEnd` (B30) and `residueCollar` (B29). The Hausdorff property is proved by a direct `Glue.Separated` argument with the radius `(lo+hi)/2` (the recorded N17 `separated_by_full_base_fibres`/`separated_truncation_topology` are not needed); second countability is `Glue.secondCountableTopology`; the manifold structure is `Glue.isManifold` after identifying `gluingCharts` with `Glue.chartedSpace` (nonempty annulus). The local-diffeomorphism clauses use `Glue.smoothCharts`, which needs charts on the annulus with the same model: they are pulled back from the open piece along the open embedding `left` (a homeomorphism onto an open subset), `left` is then a local diffeomorphism and `right` is `left` followed by the transition partial diffeomorphism. `restrictionDiffeomorph` is `IsLocalDiffeomorph.diffeomorphOfBijective` of the map induced by the inclusions of the smaller pieces (bijective because points of the removed bands are identified across the annulus). Private helpers: `contMDiffAt_boundary_of_lift`, `isOpenEmbedding_codRestrict`, `lift_continuous`, `annSection`, `annSection_apply`, `shift`, `shift_snd`, `shift_point`, `shift_neg_shift`, `contMDiffAt_shift`, `mem_Ioo_of_overlap`, `isOpen_overlap`, `norm_capHeight_residueCollar`, `continuous_shift`, `overlapHomeo`, `overlap_nonempty`, `contMDiffOn_transitionLR`, `contMDiffOn_transitionRL`, `mtProj_boundaryHomeomorph`, `isLocalDiffeomorphAt_of_comp`, `isLocalDiffeomorph_inclusion`, `restrict_openPart`, `restrict_capPart`, `restrictMap`, `restrictMap_bijective`, `restrict_openInclusion`, `restrictMap_isLocalDiffeomorph`.
- B06: new module `Lib/Geometry/Manifold/Flow/NormalCrossingDeformation.lean` (registered in `Lib.lean`, audited in `Lib/AxiomAudit.lean`). The field is glued by Mathlib's `exists_contMDiffSection_forall_mem_convex_of_local` (the conditions `dp = 1`, `dh = 0`, `= W` over the closure of a thickening of the annulus are convex) from `W` and the chart coordinate fields `∂ₜ` (pullbacks of the constant field by the charts); the recorded N04 `SmoothLocalization.partition/cutoff` are not needed. Tangency to the branches holds for every smooth field with `dh = 0` (private `tangentToBranches_of_height`: in a chart `dh = (∏_{l≠i} zₗ) dzᵢ` on the branch where the other coordinates do not vanish, and these points are dense), via the Lib coordinate field `MorseCancellation.coordinateField`. The recorded hypotheses `hr₀`, `hr₁`, `hzero` are not needed (`linter.unusedVariables` off for the declaration). Private helpers: `mfderiv_chart_comp`, `mfderiv_parameter`, `mfderiv_coordinate`, `mfderiv_height`, `tangentToBranches_of_height`, `mfderiv_chart_isInvertible`, `timeField`, `mfderiv_timeField`, `contMDiffOn_timeField`.
- B07: same file. The fibre chart is the complex part of the chart of `M` (its inverse uses `Classical` decidability of the target); `fibreChartedSpace` carries `@[instance_reducible]` (no type change; it silences the class-definition reducibility warning, as in earlier Lib charted-space definitions). `endpoint_transport`: the endpoint map is built locally as a composite of finitely many local flows of the recorded N05 `FlowConstruction.exists_smooth_local_flow` with a uniform time step over a finite flow-box cover of the compact set `{p ∈ [0,1], h = h x}` (the trajectories stay there since `p` grows with slope 1 and `h` is constant along integral curves); integral curves live on open intervals around `[0,1]`, glued at the junction by Mathlib's local uniqueness, and agree by `isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless`. The inverse is the same construction for `-V` (Mathlib `ContMDiff.const_smul_section`, time reversal by `IsMIntegralCurveOn.comp_mul`/`comp_add`). Branch preservation: in a chart the branch coordinate `zᵢ` along the curve solves `ζ' = v(t, ζ)` with `v(t, ζ)` the `i`-th component of the coordinate field at the point with `i`-th coordinate replaced by `ζ`, locally Lipschitz in `ζ`, and `ζ ≡ 0` is a solution by tangency; Mathlib `ODE_solution_unique_of_mem_Ioo` gives local propagation of `zᵢ = 0`, and connectedness of `[a, b]` the iff. The recorded N05 `compact_trajectory_continuation` is not needed; `J`, `hJ`, `hI`, `hpJ`, `hrho` are recorded hypotheses the proof does not need (`linter.unusedVariables` off for the declaration). Private helpers: `isMIntegralCurveAt_congr`, `isMIntegralCurveOn_concat`, `curve_unique`, `sub_smul_along`, `transport_core`, `contMDiff_fibre_val`, `contMDiffAt_to_fibre`, `branch_along`, `reverse_curve`.

## Returns and supplier waits

Returns: none. Every implemented record elaborated as stated (recorded-but-unneeded hypotheses noted per
boundary above); no Stage-5 return.

Supplier waits (ruling (a); the names are not at head `7c957af8`):

- B03 (N03, partial): own output `ZMod.signed_residue_bijective` committed; `ZMod.signed_crt`,
  `ZMod.signed_bezout_normalizer` are K4 N18 (on `seat/stage6-algebra-K4`, not merged).
- B08, B09, B10, B31 (N08, N09, N10, N31): C5 records `ComplexGeometry.CuspFilling.*`,
  `Center.Native.Complex.CuspFilling.*`, `Center.Native.Complex.nativeSmoothFan`,
  `Center.Native.Complex.NativeFanIndex` (C5 Stage 6 not landed).
- B43 (N43): K4 N60 `Center.Native.Algebra.NoetherComplement.geometric_charge`,
  `Center.Native.Algebra.NoetherComplement.signed_unit_framing`.
- B46 (N46): needs B31 and B43. B49 (N49): needs B43 and B46.

## Final check (head `ddec630e` + this receipt)

- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1` →
  `Build completed successfully (10035 jobs).` 7889 axiom lines (wrapped lists joined): 7564 ×
  `[propext, Classical.choice, Quot.sound]`, 225 × `[propext, Quot.sound]`, 53 × `[propext]`, 5 ×
  `[Quot.sound]`, 42 × none; nothing outside the allowed three, no `sorryAx`.
- chain `lake.sh build Solution S6Shortcuts S6 Challenge` → `Build completed successfully (9698 jobs).`;
  only the sanctioned `Challenge.lean:42:8` `sorry` warning.
- `python3 scripts/lib_stock_census.py --check` → `ratchet PASS: 38 <= baseline 1648`.
- isolation greps empty (`Lib` → Shared/Hopf/Center/W4W1, `Shared` → Hopf/Center, `Center` → Hopf;
  only `Unused/` and `Unused.lean` import Unused); no `sorry`/`axiom`/`opaque`/`native_decide` in the
  changed `.lean` files; `git diff --check 7c957af8 HEAD` empty.
- closure (`scripts/closure_count.lean`): `Center.Native.mathoverflow_1973_of_native` → `103200 constants,
  0 from modules with prefix Shared.Proof.LCP` / `0 … Hopf` (unchanged; K5 adds no input to it). The
  packet's main CHARGED output (N49) is a supplier wait; the largest implemented CHARGED outputs:
  `Center.Native.Algebra.SmoothFillingGauge.AnnularAttachment.restrictionDiffeomorph` (B44) → 52894 / 0 /
  0; `Center.Native.Algebra.SmoothFillingGauge.global_translation_finite_lifts` (B37) → 31407 / 0 / 0.

## For the ledger

- Recorded hypotheses the proofs do not need (kept, `linter.unusedVariables` off per declaration): B06
  `hr₀`, `hr₁`, `hzero`; B07 `J`, `hJ`, `hI`, `hpJ`, `hrho`; B20 `hA`, `hM`, `hv`; B35 `hm`.
- Recorded N04 (`SmoothLocalization.partition`, `cutoff`) is not used by N06, and N05
  `compact_trajectory_continuation` is not used by N07 (N07 uses only `exists_smooth_local_flow`).
- Recorded `open` lines that do not elaborate with the recorded imports: B01, B26, B35, B41, B47 (notes
  above); added imports for B01, B19, B20, B35, B37, B41.
- `fibreChartedSpace` carries `@[instance_reducible]`.

## For the owner

- Nothing to decide. Six boundaries wait on K4 (N18, N60) and C5; when K4 merges, its N18 file and this
  branch's `Lib/Data/ZMod/SignedChineseRemainder.lean` must be concatenated.

Model and effort: Claude Opus 5.5 (implementation, high effort), including the fresh agent that resumed
at `64cc1aa4` on 2026-10-28.

## Resumed 2026-10-28 (second seat, K4 landed)

Fresh Opus agent (brief `/home/goblin/seats/briefs/stage6-algebra-K5-2.md`). Head at resumption
`5089f148` (coordinator merge of `center/native` `896ca931`, K4 packet landed incl. its 2026-10-27
amendment, into `a3ebce3a`), verified with `git rev-parse HEAD`. Ledger SHA-256
`824c58cd54e9ccec4c355f55bb391b8e11efc3413d7de47fe6eb9400fde4ef85` (verified; differs from the earlier
`bc0fed0192b5991f571a55df44398bc8b91993696279378c70ff60d3117e7132` only in the two K4 N18 quotations, which
lost `hm`/`hr`). Textbook `af402e67…884d2c8d`, decomposition `d535c3a1…1256a0` verified unchanged.

Item 0: `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1` on `5089f148`
→ `Build completed successfully (10088 jobs).` The concatenated `Lib/Data/ZMod/SignedChineseRemainder.lean`
elaborates unchanged; no fix commit was needed.

### Actual supplier signatures (K4, at `5089f148`)

`#check @…` verbatim (`lake.sh env lean`):

```text
ZMod.signed_crt : ∀ (m r : ℕ),
  m.Coprime r →
    ∀ (a : ZMod m) (b : ZMod r),
      (∃ (z : ℤ), a - ↑z = 0 ∧ b + ↑z = 0) ∧ ∀ (z : ℤ), a - ↑z = a ∧ b + ↑z = b ↔ ↑(m * r) ∣ z
ZMod.signed_bezout_normalizer : ∀ (m r : ℕ) (u v a b : ℤ),
  u * ↑m + v * ↑r = 1 → ↑a - ↑(v * ↑r * a - u * ↑m * b) = 0 ∧ ↑b + ↑(v * ↑r * a - u * ↑m * b) = 0
Center.Native.Algebra.NoetherComplement.geometric_charge : ∀ (ell : ℤ),
  Center.Native.deckCharacter (Center.Native.meridianRelator ell) = Multiplicative.ofAdd (Center.Native.p ell) ∧
    Center.Native.p ell = 12 * ell - 1 ∧
      Center.Native.p ell = 12 * ell - 4 * Center.Native.ℓ₁ - 3 * Center.Native.ℓ₂ ∧
        (Center.Native.R ell).det = -Center.Native.p ell
Center.Native.Algebra.NoetherComplement.signed_unit_framing : Center.Native.ℓ₁ = 1 ∧
  Center.Native.ℓ₂ = -1 ∧
    Center.Native.p 0 = -1 ∧
      ∀ (ell : ℤ),
        ((Center.Native.p ell).natAbs = 1 ↔ ell = 0) ∧ (ell = 0 ↔ Center.Native.p ell = -1) ∧ Center.Native.p ell ≠ 1
```

The source text of all four (`Lib/Data/ZMod/SignedChineseRemainder.lean`,
`Center/Native/Algebra/NoetherComplement/SignedCharge.lean`) equals the ledger quotations byte for byte
modulo whitespace, binders included (no `hm`/`hr`). No Stage-5 return. Axioms: `signed_crt`,
`geometric_charge`, `signed_unit_framing` `[propext, Classical.choice, Quot.sound]`;
`signed_bezout_normalizer` `[propext, Quot.sound]`.

### Boundaries completed in this resumption

| Boundary | Commit | Outputs | Focused check | Axioms |
|---|---|---|---|---|
| B03 (rest) | (commit "B03 … K4 N18 adopted" in `git log`) | 3/3 (`signed_residue_bijective` own; `signed_crt`, `signed_bezout_normalizer` landed K4 N18 in the same file) | `lake.sh build Lib.Data.ZMod.SignedChineseRemainder` exit 0 | `[propext, Classical.choice, Quot.sound]` ×2, `[propext, Quot.sound]` ×1; all three already probed in `Lib/AxiomAudit.lean` |
| B43 | (commit "feat(Center): the signed charge of every admitted attachment" in `git log`) | 11/11 | `lake.sh build Center.Native.Algebra.SmoothFillingGauge` exit 0 (signatures compared line by line with the ledger record) | all 11 within `[propext, Classical.choice, Quot.sound]` (probed in `Center/Proof/AxiomAudit.lean`) |

B43 notes. New section "The signed charge of every admitted attachment" before the B44 assembly; adds the
recorded import `Lib.GroupTheory.AffineCharge`. `residueCharacter` is the character of the recorded N41
`AffineCharge.integer_character_on_generators` applied to `d(g) = c_g 0` (the `γ`-coordinate of the affine
part, additive on residue affine lifts by `chargeReal_linRepReal`, trivial linear action on `ℝ`), scale
`12`, generating set the preimage of the residue generators (`Subgroup.closure_closure_coe_preimage`),
integral values `12 λ₀`, `4`, `-3` (charges `γ(v₁(r₁)) = 1`, `γ(v₂(r₂)) = -1` from B24
`filling_fixed_charge`). `positive_meridian_endpoints`: the residue `ã₀` is the affine lift of `a₀` with
linear part `M₀` and affine part `residueCuspShift` (B29 `residue_lift_word`), the base point moves by
`horoPoint_add_int`; the recorded N42 `MappingTorus.TranslatedMeridian.endpoints` (stated on the mapping
torus, not on `ℍ × ℝ⁴`) is not needed, and its import `Lib.Topology.MappingTorus.TranslatedMeridian` is
not added. `native_meridian_character` uses `deckCharacter_meridianRelator` and `p_eq` of
`Center.Native.DeckGroupCharacter`/`EulerClass` (already imported), which are exactly the inputs of the
recorded K4 N60 `geometric_charge`; importing `Center.Native.Algebra.NoetherComplement.SignedCharge`
(not among the recorded imports) is therefore not needed. Private helpers: `affinePart_zero_mul`,
`residue_character_exists`, `residueCharacter_eq`.

### Returns and supplier waits after this resumption

Returns: none (the K4 N18/N60 types equal their ledger quotations; N43 elaborated as recorded).
Supplier waits (ruling (a); still not at head `89e97671`, checked by grep of the tree):

- B08, B09, B10, B31 (N08, N09, N10, N31): C5 records `ComplexGeometry.CuspFilling.*`,
  `Center.Native.Complex.CuspFilling.*`, `Center.Native.Complex.nativeSmoothFan`,
  `Center.Native.Complex.NativeFanIndex` (C5 Stage 6 not started). Nothing of the C5 textbook was
  implemented here.
- B46 (N46): backward edge N31 (C5 wait); its other inputs (N14, N27, N33, N39, N40, N43, N44, N45) are at
  head. B49 (N49): needs B46.

### Final check (head `89e97671` + this receipt)

- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1` →
  `Build completed successfully (10088 jobs).` 8363 axiom lines (wrapped lists joined): 8015 ×
  `[propext, Classical.choice, Quot.sound]`, 246 × `[propext, Quot.sound]`, 55 × `[propext]`, 5 ×
  `[Quot.sound]`, 42 × none; nothing outside the allowed three, no `sorryAx`.
- chain `lake.sh build Solution S6Shortcuts S6 Challenge` → `Build completed successfully (9709 jobs).`;
  only the sanctioned `Challenge.lean:42:8` `sorry` warning.
- `python3 scripts/lib_stock_census.py --check` → `ratchet PASS: 38 <= baseline 1648`.
- isolation greps on `.lean` files empty (`Lib` → Shared/Hopf/Center/W4W1, `Shared` → Hopf/Center,
  `Center` → Hopf; only `Unused/` and `Unused.lean` import Unused); no `sorry`/`axiom`/`opaque`/
  `native_decide` in the `.lean` files changed since `896ca931`; `git diff --check 896ca931 HEAD` empty.
- closure (`scripts/closure_count.lean`, prefixes `Shared.Proof.LCP` / `Hopf`):
  `Center.Native.mathoverflow_1973_of_native` (module `W4W1.NativeCircuit`) → 103200 / 0 / 0 (unchanged);
  new CHARGED `Center.Native.Algebra.SmoothFillingGauge.positive_meridian_endpoints` → 31856 / 0 / 0,
  `…native_meridian_character` → 31580 / 0 / 0; largest implemented CHARGED output
  `…AnnularAttachment.restrictionDiffeomorph` (B44) → 52894 / 0 / 0.

### For the ledger (this resumption)

- N43: recorded dependencies N42 (`MappingTorus.TranslatedMeridian.endpoints`) and K4 N60 are not used
  (N60's own inputs `deckCharacter_meridianRelator`, `p_eq` give the clause directly); recorded import
  `Lib.Topology.MappingTorus.TranslatedMeridian` not added. Private helpers `affinePart_zero_mul`,
  `residue_character_exists`, `residueCharacter_eq`.
- B17 (`Glue.Annular.separated_by_full_base_fibres`): the recorded hypotheses `hVO hVC hrC` are unused by
  the proof (decorative; found by the zero-context review of 2026-10-28, which also lists the
  consumer-free FREE outputs N03-own, N04, N05-continuation, N17, N20–N23, N26, N32, N34–N36, N38, N42,
  N47 for a ruling (g)/Unused decision at the next amendment).
- Deferred cosmetic items from that review for the next resumption: extend the module docstring of
  `Center/Native/Algebra/SmoothFillingGauge.lean` beyond the N18 section; move `universe u v` in
  `Lib/GroupTheory/FreeProduct/Torsion.lean` below the module docstring.

### For the owner (this resumption)

- Nothing to decide. 43 of 49 boundaries done; the remaining six (B08–B10, B31, B46, B49) all wait on C5.

Model and effort (this resumption): Claude Opus 5.5, implementation.

## Resumed 2026-10-29 (third seat: endpoint_transport packet + B08–B10/B31/B46/B49)

Base `75971594` (center/native with C5 N01–N20 landed); branch `seat/stage6-algebra-K5-3`.
Ledger `CENTER_NATIVE_SMOOTH_FILLING_GAUGE_LEDGER.md` SHA-256
`87decc542fd1c8ca9fef27b413a0db22e5e143cc89544438fcdaeb6cc8ca2027` (verified before the first edit;
GO: "Final GO 2026-10-29 — endpoint_transport amendment after Correction 1").

### Item 0 — the endpoint_transport amendment packet

The author's patch `seats/amend-algebra-K5-endpoint-transport/STAGE6.patch` applied with `git apply`,
except for its two `-- Model: …` first lines (attribution metadata, not mathematics; not added to the
`.lean` files). Concurrent seats `hopf-stage6-complex-C5-5` and `hopf-stage6-complex-C6` have both files
byte-identical to `75971594` (`git diff 75971594 -- <both files>` empty; their PROGRESS files name no edit).

- N07 `NormalCrossingDeformation.endpoint_transport`: conclusion now
  `∃ (g : ℝ → M) (η : ℝ), 0 < η ∧ g 0=x.1 ∧ g 1=(F x).1 ∧ IsMIntegralCurveOn g V (Set.Ioo (-η) (1 + η)) ∧ …`
  — byte match (modulo whitespace) with the frozen N07 record; all hypotheses and other conclusions
  unchanged; the proof already had the open-interval curve (`hγ x`) and only stops weakening it.
- C5 N20 `Lib/Geometry/Complex/Cusp/RelativeDeformation.lean`: the private `endpoint_comparison` forwards
  the margin, and `relative_filled_deformation` uses Mathlib's
  `isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless` on `Ioo (-min η ε) (1 + min η ε)` directly; the
  branch-only private helper `curve_eq_one` is deleted. Public statement of `relative_filled_deformation`
  unchanged (`#check` compared).
- focused check: `lake.sh build Lib.Geometry.Complex.Cusp.RelativeDeformation` (builds
  `Lib.Geometry.Manifold.Flow.NormalCrossingDeformation` first) → `Build completed successfully (8793 jobs).`,
  no warning in either file; the only other importer is `Lib.lean` (full `Lib` build in the gate).
- `#print axioms`: both `[propext, Classical.choice, Quot.sound]`.

### Boundaries completed in this resumption (third seat)

| boundary | commit | outputs | focused check | axioms |
|---|---|---|---|---|
| B08 | (commit "feat(Lib): the filled parameter quotient of an integral block shear" in `git log`) | 9/9 | `lake.sh build Lib.Geometry.Manifold.Toric.ParameterQuotient` → `Build completed successfully (8769 jobs).` | all 9 `[propext, Classical.choice, Quot.sound]` (probed in `Lib/AxiomAudit.lean`) |
| B10 | commits "feat(Lib): orientations of manifolds as chart signs" + "feat(Lib): the filled block shear of an integral matrix" | 21/21 (15 `SmoothOrientation.*` incl. generated `Data.*`, 6 `ToricBlockShear.*`) | `lake.sh build Lib.Geometry.Manifold.Orientation Lib.Geometry.Manifold.Toric.BlockShear` → `Build completed successfully (8796 jobs).` | all 22 probes (incl. `isClopen_preserving_points`) `[propext, Classical.choice, Quot.sound]` |
| B09 | (commit "feat(Lib): real-period transport on the filled annulus" in `git log`) | 14/14 | `lake.sh build Lib.Geometry.Manifold.Toric.ParameterQuotient` → `Build completed successfully (8794 jobs).` | all 14 + `realPeriod_field` `[propext, Classical.choice, Quot.sound]` (probed) |

B08 notes. New legacy module `Lib/Geometry/Manifold/Toric/ParameterQuotient.lean` (recorded imports
`Lib.Geometry.Complex.Cusp.Filling`, `…PeriodLattice`), registered in `Lib.lean`. Suppliers used:
`ComplexGeometry.CuspFilling.correctedAction_dense_formula` (`PeriodicFan.lean:186`),
`filling_exists` (`Filling.lean:2167`), `periodMatrix` (`SmallDrift.lean:29`), `scaledCorrection`
(`Filling.lean:30`), `Correction`, `PeriodicFan` (`PeriodicFan.lean:35,49`) — types as at `75971594`.
No private helper.

B09 notes. Recorded imports `Lib.Geometry.Complex.Cusp.RelativeDeformation`,
`Mathlib.Geometry.Manifold.IntegralCurve.Basic` added. The descended field is the annular field of C5 N20,
which is private in `RelativeDeformation.lean` (`annular_field`, `torusProjection`, `realCover_derivative`,
…). Instead of re-proving it, `RelativeDeformation.lean` gains ONE public FREE theorem
`ComplexGeometry.CuspFilling.realPeriod_field` (general correction `C`, margin `ε`; smooth structure
`(A.coherent_joint …).choose`; field smooth on positive height, `dp = 1`, `dh = 0`, every curve which on
`Ioo (-ε) (1+ε)` equals `a ↦ jointProjection (denseTorusPoint e^{2πi(n + Q_a m)}, a)` is an integral curve
there), proved from the private `annular_field` exactly as N20's own curve step. `descended_period_field`
takes `{A₀ with joint_charts := (A₀.coherent_joint …).choose, …}` and applies it with `ε = 1`,
`(n, m) = (y, x)`. The record has no `[Countable ι]` binder while `coherent_joint` needs it: the private
helper `periodicFan_countable` proves `Countable ι` from the fan (cones are determined by their real cones,
`SmoothFan.injective`, and a real cone by dimension and integral basis — countably many). Private helpers:
`periodicFan_countable`, `realPoint_eq`.

B10 notes. Two new legacy modules as the record's destinations: `Lib/Geometry/Manifold/Orientation.lean`
(`SmoothOrientation`) and `Lib/Geometry/Manifold/Toric/BlockShear.lean` (`ToricBlockShear`), registered in
`Lib.lean`. `gluedOrientation` is declared with exactly the recorded binders `[hX] [hY]`: the section
instances `[IsManifold X] [IsManifold Y]` are `omit`ted for it (otherwise the def carries both copies) and
the overlapping-instance linter is switched off for that one declaration only.
- `filled_integral_shear`: `D = endpointIdentification ∘ D₁` with `D₁` from C5 N20
  `relative_filled_deformation` (annulus `[r/2, (s+ρ)/2]`, `U = Ioo (r/2) ((s+ρ)/2)`); the N07/N09 flow is
  therefore not re-run here (N20 already contains it). N20 says nothing about orientation, so the
  orientation clause is proved here: the set of points where a diffeomorphism preserves orientation is
  clopen (new public FREE lemma `SmoothOrientation.isClopen_preserving_points`, consumed in the same node
  — for the ledger); the positive-height part of the cap is preconnected (image of
  `(ℂ^*)^g × {0<|q|<ρ}`) and dense (normal-crossing charts); at the axis point `realPoint 0 ζ₀ 0 0` the
  map is fixed and its chart Jacobian is conjugate, by the injective derivative of the real-period
  parametrization (exp ∘ logarithmic coordinates, through the holomorphic local diffeomorphism
  `filledMk ∘ denseTorusPoint`), to the shear `(x,y,ζ) ↦ (x, y+Lx, ζ)`, of determinant `> 0`.
- Private helpers (BlockShear): `correctionUnits_endpoints`, `endpointIdentification_symm_mk`,
  `hol_of_comp`, `endpointIdentification_hol`, `smooth_of_hol`, `torusExp`, `torusExp_hasFDerivAt`,
  `periodCoord`, `periodCoord_hasFDerivAt`, `localDiffeo_chart_hasFDerivAt`, `realShear`,
  `realShear_apply`, `realShear_det_pos`, `det_eq_of_intertwine`, `finrank_period_space`,
  `isPreconnected_toricOpen`, `isPreconnected_positive`, `dense_positive`, `crossingAt_of_bihol`,
  `endpointIdentification_height`, `realPoint_eq_coord`, `preserving_at_axis`; (Orientation):
  `eq_of_mul_pos`, `det_eq_one`, `sign_eq_of_eventuallyEq`, `sign_eq_of_symm_eq`, `signedJacobian`,
  `signedJacobian_change`, `pos_of_chartAt`, `det_ne_zero_of_diffeomorph`, `restrictSign`,
  `restrictSign_atlas`, `complex_det_pos`, `transition_pos`, `transition_pos'`, `transitionRL_LR`,
  `transitionLR_RL`, `transitionLR_mem`, `transitionRL_mem`, `gluedSign`, `chartL_eq_symm`,
  `chartR_eq_symm`, `gluedSign_chartL`, `gluedSign_chartR`.

### Stopped before B31 (coordination point)

B31 (N31) is the first CHARGED boundary of the tail. Its inputs are all at head, but it needs, besides the
gluing with the collar shear on the whole torus part of the cap, (i) a `PeriodicFan` structure on the
native fan (completeness, local finiteness, purity, finitely many translation orbits of the cones) and
(ii) the zero-correction comparison of the filled quotient with the native cap neighbourhood (equivariance
of `nativeFanHomeomorph`, quotient homeomorphism, smoothness, crossing orders). At `75971594` the
native-fan lemmas these need (`nativeRayCone`, `nativeRayCone_isFace`, `nativeRayCone_shear`, …) are
private in `Center/Native/Complex/Fan.lean`. The concurrent C5 tail seat `seat/stage6-complex-C5-5`
(read-only check, head `a5c49053`) makes exactly these public and builds
`Center.Native.Complex.CuspFilling.nativePeriodicFan` and the zero-correction filled↔cap comparison
(`FilledCuspComparison.lean`, incl. a crossing-transport lemma). Two points for the coordinator:
1. Implementing (i)–(ii) now duplicates ≈1000 lines of that seat and re-proves private C5 lemmas.
2. Conventions differ: C5-5's `nativePeriodicFan` has block `B₀`; the frozen K5 N31 record has
   `nativePeriodicFan_block : nativePeriodicFan.block = -B₀` (needed by N10's `P.block = -B` with
   `B = B₀`, i.e. pure periods `[-ζB₀, I₂]`). The two filled quotients have the same orbits, but the
   Lean types differ, so C5-5's comparison is not directly reusable for the K5 record.
Recommendation: land C5-5 first, then a fresh K5 seat implements B31 → B46 → B49 against it, after a
Stage-5 decision whether N31 keeps its own `-B₀` periodic fan (then its comparison is a re-run of C5-5's
proof with `m ↦ -m`) or is aligned to C5's `B₀` fan.

### Final check (head `a8525235` + this receipt)

- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1` →
  `Build completed successfully (10179 jobs).`; axiom lines: 7390 × `[propext, Classical.choice, Quot.sound]`,
  256 × `[propext, Quot.sound]`, 57 × `[propext]`, 5 × `[Quot.sound]` (single-line lists; wrapped lists
  not counted), no `sorryAx`.
- chain `lake.sh build Solution S6Shortcuts S6 Challenge` → `Build completed successfully (9760 jobs).`;
  only the sanctioned `Challenge.lean:42:8` `sorry` warning.
- `python3 scripts/lib_stock_census.py --check` → `ratchet PASS: 38 <= baseline 1648`.
- isolation greps empty; no `sorry`/`axiom`/`opaque`/`native_decide` in changed `.lean` files;
  `git diff --check 75971594 HEAD` empty.
- closure: `Center.Native.mathoverflow_1973_of_native` → 103200 / 0 Shared.Proof.LCP / 0 Hopf (unchanged);
  `ToricBlockShear.filled_integral_shear` → 70120 / 0 / 0. N31/N49 (K5's main CHARGED outputs) not implemented.

### For the ledger (third seat)

- New public FREE declarations consumed inside this packet: `ComplexGeometry.CuspFilling.realPeriod_field`
  (C5 module `RelativeDeformation.lean`, consumed by N09) and `SmoothOrientation.isClopen_preserving_points`
  (consumed by N10).
- N09: `[Countable ι]` is derived (private `periodicFan_countable`), so the record's binders stand.
- N10: `filled_integral_shear` uses N20 directly; the recorded N07/N09 inputs are not called by N10.
- N07 amendment applied with the author's patch minus its two `-- Model:` header lines.

Model and effort (third seat): Claude Opus 5.5, implementation.

## Zero-context review 2026-10-30 of the third-seat partial (item 0 + B08–B10) — notes (coordinator)

`/home/goblin/s6-notes/review/stage6-algebra-K5-3-FABLE-REVIEW.md`: MERGEABLE; two optional lows deferred: dead
private `SmoothOrientation.transitionLR_mem` (`Lib/Geometry/Manifold/Orientation.lean:533–537`); the wrapped
axiom lists counted (2134 + 9; totals 9524/265/57/5, all permitted). Ledger items confirmed: `realPeriod_field`
(public, added to the C5-owned `RelativeDeformation.lean` — the C5 ledger must record it) and
`isClopen_preserving_points`; no recorded `[Countable ι]` binder was dropped (N09 never had one; it is
redundant everywhere). Ledger-level observation (no decision): N10 reaches the block shear through C5 N20
directly, so the N09 descended-field layer and `realPeriod_field` have no consumer in the K5 ledger — §6.1
proposes stating `filled_integral_shear` for `A₀` directly and retiring ≈230 lines (Stage-5 re-freeze of two
records). §6.3: the B31 route via a FREE `m ↦ −m` re-indexing lemma between periodic fans over the same fan
(block sign flip also flips the correction sign `L ↔ −L` and `x ↦ −x` in real period coordinates; 150–300
lines through `toricUnitShear`).

## Resumed 2026-10-30 (fourth seat: N30a, B31, B46, B49)

Base `c936d738` (center/native: K5 46/49 incl. B08–B10 and the `endpoint_transport` packet; C5 complete
incl. the post-tail record; C6 `signedNativePeriodicFan` landed); branch `seat/stage6-algebra-K5-4`.
Ledger `CENTER_NATIVE_SMOOTH_FILLING_GAUGE_LEDGER.md` SHA-256
`c540eddded7a9560e2fe2fdf544af36131ba02e20999eb1e94ec219b792b9e15`, verified before the first edit (GO:
"Re-freeze of the 2026-10-30 re-indexing amendment" of the ledger review). Scope N30a → B31 → B46 → B49.

### Boundaries completed in this resumption (fourth seat)

| boundary | commit | outputs | focused check | axioms |
|---|---|---|---|---|
| B30a | (commit "feat(Lib): negating the block of a periodic fan" in `git log`) | 19/19 | `lake.sh build Lib.Geometry.Complex.Cusp.BlockSignReindex` → `Build completed successfully` | all 19 `[propext, Classical.choice, Quot.sound]` (probed in `Lib/AxiomAudit.lean`, run against the module) |
| B31 | (commit "feat(Center): the relative native cap shear" in `git log`) | 17/17 | `lake.sh build Center.Native.Algebra.SmoothFillingGauge` → `Build completed successfully (9166 jobs).` | all 17 + 2 new `SmoothOrientation` lemmas `[propext, Classical.choice, Quot.sound]` (probed in `Center/Proof/AxiomAudit.lean`, `Lib/AxiomAudit.lean`) |
| B46 | (commit "feat(Center): the native smooth LR normal form" in `git log`) | 22/22 | `lake.sh build Center.Native.Algebra.SmoothFillingGauge` → `Build completed successfully (9168 jobs).` | all 22 `[propext, Classical.choice, Quot.sound]` (probed in `Center/Proof/AxiomAudit.lean`) |
| B49 | (commit "feat(Center): the exact native smooth receipt" in `git log`) | 11/11 | `lake.sh build Center.Native.Algebra.SmoothFillingGauge` → `Build completed successfully (9168 jobs).` | all 11 `[propext, Classical.choice, Quot.sound]` (probed in `Center/Proof/AxiomAudit.lean`) |

B30a notes. New legacy module `Lib/Geometry/Complex/Cusp/BlockSignReindex.lean` with exactly the recorded
import `Lib.Geometry.Complex.Cusp.RelativeDeformation`, registered in `Lib.lean`. The four constructor
bodies (`negShears`, `negBlock`, `negCorrection` as `abbrev`, `filledNegBlock`) are the recorded ones
verbatim; the fourteen closed proofs of the amendment scratch are reused (two unused `simp` arguments
dropped). The five obligations are proved:
- `fillingData_neg`: every field transported along `filledNegBlock` (fibres) and along the analogous
  identity-on-representatives homeomorphism of the open joint quotients; atlases carried back with
  `ManifoldAtlasTransport.chartedSpace` (the Lib `pullbackAtlas` of `Lib.Geometry.Complex.Transport` is
  outside the recorded import closure, so a private three-line `transportAtlas` is used); freeness and
  proper discontinuity through generic "actions differing by `m ↦ m⁻¹`" lemmas; nondegeneracy from
  `periodMatrix_neg` and `det(-M) = (-1)^g det M`.
- `filledNegBlock_bihol`: both quotient maps are holomorphic local diffeomorphisms of the same tube
  (`ComplexManifold.contMDiffAt_of_comp_isLocalDiffeomorphAt`), for any two filling data.
- `filledNegBlock_crossings`: `crossingAt_bihol_iff` with `filledNegBlock_height`.
- `crossingAt_bihol_iff`, `crossingAt_restricted_iff`: the statements and proofs of the private C5 lemmas
  (`FilledCuspComparison.lean`), at their FREE home.
Kernel note: definitional unfolding between types over `negBlock P` and over `P` (e.g. `x ∈ J ⁻¹' S` vs.
`J x ∈ S`) makes the kernel compare the two quotient types and time out; the proofs use
`Set.mem_preimage`, `trans_source`, `coe_trans` and `subset_rfl` instead of such definitional steps.
Private helpers: `crossingAt_of_bihol`, `normalCrossings_iff`, `orbitRel_of_inv`, `isCancelSMul_of_inv`,
`properlyDiscontinuous_of_inv`, `transportAtlas`, `transportAtlas_bihol`, `jointActions_neg`,
`jointNegBlock`, `jointNegBlock_heightParameter`, `jointOpenNegBlock`, `filledMk_neg`, `filledHeight_neg`,
`nondegenerate_neg`, `free_neg`, `proper_action_neg`, `atlasNeg`, `quotient_holomorphic_neg`,
`quotient_local_neg`, `height_holomorphic_neg`, `normal_crossings_neg`, `proper_height_neg`,
`joint_proper_neg`, `jointChartsNeg`, `joint_smooth_neg`, `joint_product_neg`. Remaining linter
warnings come only from the recorded text (`letI` in the normative `filledNegBlock` body; unused binder
names `hf`, `hh` in the recorded `∀`-type of `crossingAt_bihol_iff`).

B31 notes. Imports added to `Center/Native/Algebra/SmoothFillingGauge.lean` exactly as recorded
(`Lib.Geometry.Manifold.Toric.BlockShear`, `Center.Native.Complex.NaturalCusp`, `…Complex.Fan`,
`…Complex.PeriodicFan`, `Lib.Geometry.Complex.Cusp.BlockSignReindex`, `…Complex.FilledCuspComparison`;
the other recorded imports were present). The N31 block is a `section` with the recorded opens; all 17
signatures compared textually with the record (whitespace-normalised: identical).
- Representation as recorded: `nativePeriodicFan := FixedCarrier.signedNativePeriodicFan` (block `-B₀`,
  `_fan`/`_block` by `rfl`); `nativeFilledComparison := (filledNegBlock P C ρ hρ 0).symm ≫ (cast along
  negBlock P = C5 nativePeriodicFan) ≫ zeroHomeomorph (negCorrection C) ρ hρ hsmall.le`, landing in
  `NativeFilledNeighborhood ρ` = `capNeighborhood ρ` definitionally. `negBlock P = C5 fan` by
  `fan_block_ext`; the cast is a private `subst` homeomorphism (`filledCast`) with its value, height and
  biholomorphy lemmas. `_mk` holds by the representative equations.
- `_smooth`: the Family is transported by `fillingData_neg` and the fan equality; `nativeZeroFilled`'s
  existential `Z` is identified with `zeroHomeomorph` by the representative formula (private
  `zeroFilled_eq`); the composite is biholomorphic (`filledNegBlock_bihol`, cast, `Z`), hence smooth both
  ways (`contMDiffAt_real_of_holomorphic`), orientation preserving (new FREE
  `SmoothOrientation.complexOrientation_preserving`; the restricted cap orientation has sign `+1` by
  `restrict_sign`), and preserves crossings (`crossingAt_bihol_iff`, `crossingAt_restricted_iff`).
- `native_relative_cap_shear`: `filling_exists` gives `A₀` (radius `ρ < 1/2`); with `m = min a ρ`,
  `filled_integral_shear` on `coherentFamily A₀` for `[m/5, 4m/5]`. The cap map is
  `Φ ∘ D_f ∘ Φ⁻¹` on `‖t‖ < 3m/5` and the explicit collar shear beyond (private `collarShear`:
  `residueCollar (0-z) (0+z) ∘ (S_z × id) ∘ (residueCollar 0 0)⁻¹`, `S_z` the affine conjugacy of the
  private `shearIntertwiner z`). Real-period dictionary: with `2πiζ = log r + 2πis`,
  `Φ(realPoint ((v₀,v₁),(v₂,v₃))) = collarLift (v - isotopy s) s r` — sign-free because K5 keeps `-B₀`
  (C5's `+B₀` dictionary is `((v₂,v₃), -(v₀,v₁))`); `L_z x = (0, -z x₀)` is `S_z`, so the two maps agree on
  `(2m/5, 4m/5)`. Height, inverse and smoothness follow piecewise. Orientation: preserving on `‖t‖ < 3m/5`
  by the new FREE chain-rule lemma `SmoothOrientation.preserving_comp_iff_at` (through `Φ` and the open
  inclusion), and everywhere by `isClopen_preserving_points` on the preconnected collar region
  `{‖t‖ > 2m/5}` (continuous image of `ℝ⁴ × ℝ × (2m/5, 1)`). Strata: on the divisor the map is the
  filled one; off it both sides are false (a crossing point is a zero of the height). Formula on
  `J = (3m/5, 1)` for all residues, by `residueCollarLift_shift` and `S_z p_c = p_{S_z c}`.
- New public FREE declarations consumed by N31 (for the ledger), in `Lib/Geometry/Manifold/Orientation.lean`:
  `SmoothOrientation.preserving_comp_iff_at`, `SmoothOrientation.complexOrientation_preserving`.
- Private helpers (SmoothFillingGauge, N31): `negBlock_nativePeriodicFan`, `filledCast`, `filledCast_mk`,
  `filledCast_height`, `filledCast_bihol`, `zeroFilled_eq`, `crossingAt_zero`, `cuspPolynomial_shear`,
  `residueCollarLift_shift`, `shearBoundary_mem`, `shearBoundary`, `shearBoundary_point`,
  `shearBoundary_symm_point`, `contMDiff_shearBoundary`, `contMDiff_shearBoundary_symm`, `collarChart`,
  `collarChart_left`, `collarChart_right`, `contMDiffOn_collarChart_symm`, `exists_residueCollarLift`,
  `norm_capHeight_residueCollarLift`, `collarShear`, `collarShearInv`, `collarShear_lift`,
  `capHeight_collarShear`, `collarShearInv_collarShear`, `collarShear_collarShearInv`,
  `collarShearInv_mem`, `capHeight_collarShearInv`, `contMDiffOn_collarShear`,
  `contMDiffOn_collarShearInv`, `nativeFanHomeomorph_dense` (the statement of C5's private lemma of the
  same name, for the signed fan), `nativeFilledComparison_collar`, `preservingAt_congr`,
  `shear_period_coords`, `collar_logHeight`, `norm_collar_height`, `filled_shear_collar`,
  `isOpen_torusPart`.

B46 notes (implemented by two delegated Opus sub-agents under this seat's brief, checked here: build,
signature comparison with the record, `#print axioms`, no `sorry`/`axiom`/`opaque`/`native_decide`).
- Import `Lib.Geometry.Manifold.Gluing.TranslationReduction` added (recorded N46 import).
- Orientation part (`section Orientation`): residue/native open orientations have sign −1; their atlases are oriented
  because chart transitions are deck maps, in `totalChart` coordinates a Möbius block (holomorphic) times a linear
  block of det 1 (`det A₁ = det A₂ = 1`). `AnnularAttachment.orientation` is `gluedOrientation` of the restricted
  open (−1) and cap (+1) orientations; its sign hypothesis: the collar transition is, locally, holomorphic factors ∘ a
  block-triangular log-chart with period block of determinant `−4π²(Re L)² ≤ 0`, nonzero since the transition has a
  smooth left inverse. `D.charts` equals `Glue.chartedSpace …` only propositionally (`gluingCharts` is an `if`),
  so the glued Data is transported (private `transportData`, `charts_eq`). `overlapNonempty` (a `def` of a Prop in the
  record) carries `set_option linter.defProp false in` and `@[instance_reducible]`; signature unchanged.
- Normal form part (`section Gauge`): with `z = 4r₁+3r₂`, `n₁ = -(r₁+r₂)`, `n₂ = r₁+r₂` one has `n₁+n₂ = 0`, so the finite
  lift change is trivial on representatives (`finite_lift_exact_annulus` not needed). `F` is one
  `Glue.pieceDiffeomorph`: open piece `[b,x] ↦ [b, S_z x + h(b)]` (shear then `globalTranslation 0 0 h`), cap piece the
  restriction of `native_relative_cap_shear z lo hi`, overlap `([x,s],r) ↦ ([S_z x, s], r)`. Orientation on the open
  side by connectedness of the open center and one preserving overlap point. `U` = complement of the Γ-orbit of a
  closed horoball. `gauge_orbits ←` through normal forms and a common larger window (two restriction steps).
- `second_coordinate_exact_annulus` (N39, landed): statement unchanged; its proof moved into a private
  `second_coordinate_lift` that also exports `boundaryClass h = (0, λ₁)` and the horocycle formula, from which the
  public theorem is derived (for the ledger: proof-only change of a landed CHARGED node).
- About 100 private helpers (names in the file's `section Orientation` / `section Gauge`).

B49 notes (delegated Opus sub-agent, checked here as for B46). `section Receipt`: `nativeOrientation` = `gluedOrientation`
of `nativeOpenOrientation` (−1) and `nativeCapOrientation` (+1) on the unchanged `toricSmoothZero.chartedSpace`; its
sign hypothesis is obtained at each `cuspEnd w` from the annular `orientation_transition` of an auxiliary zero-lift,
zero-residue attachment, transferred through `nativeZeroOpen` and the subtype inclusions. `nativeZeroOpen :=
normalizeOpen 0 0` (`S_0 = 1`). `zeroAssemblyComparison` = `Glue.lift` of `inl p ↦ inclusion 0 (nativeZeroOpen p)`,
`inr p ↦ capInclusion 0 p`, made a diffeomorphism by `IsLocalDiffeomorph.diffeomorphOfBijective` (as
`restrictionDiffeomorph`). `exact_native_smooth_receipt` = `smooth_normal_form` (class `(0,b)` ⇒ `λ₀ = 0`) composed with
it; `signed_minus_one_full_defect` from `signed_attachment_charge`. In proofs `ToricCap.Cap.instChartedSpace` is used
directly (type-class search does not see through the eta-expanded `inferInstanceAs` of the frozen statement, which
itself is kept verbatim). 18 private helpers (`section Receipt`).

### Final check (fourth seat, head `17b8b07d` + this receipt)

- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1` → `Build completed successfully (10209 jobs).`;
  single-line axiom lists: 9765 × `[propext, Classical.choice, Quot.sound]`, 265 × `[propext, Quot.sound]`, 57 × `[propext]`,
  5 × `[Quot.sound]`; no `sorryAx`.
- chain `lake.sh build Solution S6Shortcuts S6 Challenge` → `Build completed successfully (9765 jobs).`; only the sanctioned
  `Challenge.lean:42:8` `sorry` warning.
- `python3 scripts/lib_stock_census.py --check` → `ratchet PASS: 38 <= baseline 1648`.
- isolation greps empty; no `sorry`/`axiom`/`opaque`/`native_decide` added in `.lean` files; `git diff --check c936d738 HEAD` empty.
- closure (`scripts/closure_count.lean`): `Center.Native.mathoverflow_1973_of_native` → 103200 / 0 Shared.Proof.LCP / 0 Hopf
  (unchanged); `Center.Native.mathoverflow_1973_of_native_realization` → 118861 / 0 / 0 (unchanged);
  N31 `native_relative_cap_shear` → 72890 / 0 / 0; N49 `exact_native_smooth_receipt` → 77080 / 0 / 0.

**K5 is complete: 49/49 boundaries (plus the amendment node B30a).**

### For the ledger (fourth seat)
- New public FREE declarations consumed by N31: `SmoothOrientation.preserving_comp_iff_at`,
  `SmoothOrientation.complexOrientation_preserving` (`Lib/Geometry/Manifold/Orientation.lean`).
- Proof-only change of landed N39 `second_coordinate_exact_annulus` (statement unchanged).
- Duplicates for a later hygiene pass: C5's private `crossingAt_bihol_iff`/`crossingAt_restricted_iff`
  (`FilledCuspComparison.lean`) and BlockShear's private `crossingAt_of_bihol` are now FREE in N30a.
- `overlapNonempty` (record: `def` of a Prop) needs `set_option linter.defProp false in`; `D.orientation` is the glued
  orientation transported along `D.charts = Glue.chartedSpace …` (only propositionally equal).

### For the owner (fourth seat)
- K5 keeps block −B₀; with it the filled real-period coordinates and the collar coordinates agree without sign
  (`((v₀,v₁),(v₂,v₃))`), and the cap shear is the explicit collar shear beyond the filled radius.

Model and effort (fourth seat): Claude Opus 5.5 (seat; B46 and B49 by delegated Opus 5.5 sub-agents, checked here).

## Hygiene packet 2026-11-01

Ledger `CENTER_NATIVE_SMOOTH_FILLING_GAUGE_LEDGER.md` SHA-256 `ad91f139af9863d3bb42bb0451bc90db87a3a93345c277b318d9a8967be74b49`
(verified), §6.2 items (v), (iv), (iii) and the BlockShear half of (i). Branch `seat/stage6-algebra-K5-hygiene` from
`568648e9`. Old line numbers are at `568648e9` (they coincide with the ledger's `b79ebdf4` numbers); new ones at the head.
No recorded statement changed: the `#check @` output of all 251 audited names of `SmoothFillingGauge`,
`SmoothOrientation`, `ToricBlockShear` and `BlockSignReindex` (all 185 K5 `SmoothFillingGauge` records among them,
`preserving_comp_iff_at` and `complexOrientation_preserving` included) is textually identical before and after.

| Item | Commit | Change (file:line old → new) |
|---|---|---|
| (v) docstrings | `af1a8540` | `SmoothFillingGauge.lean:4301–4304 → 4254–4258` "textbook P015 (15)" replaced by the collar formula `[x, s, r] ↦ [S_z x, s, r]`, i.e. `(r₁, r₂, x, s, r) ↦ (r₁ - z, r₂ + z, S_z x, s, r)` on collar lifts; `:6411 → 6221` "the paper's `c₀`" → "the native cusp shift `c₀`" |
| (iv) generic helpers | `89fa8c4d` | moved out of `SmoothFillingGauge.lean` (`4655–4691`, `5848–5871`, `6490–6501`, and the open-embedding criterion at `895–918` that `isLocalDiffeomorph_subtypeVal` uses) |
| (iii) signed determinant | `94f017bc` | new `SmoothOrientation.signed_det_comp`; `preserving_comp_iff_at` re-proved from it; K5 private `preservingAt_congr` (`4176–4197`), `preserving_of_comp_left` (`5881–5936`), wrapper `preserving_comp_at` (`5939–5955`) deleted |
| (i) BlockShear half | `b0449ffb` | `BlockShear.lean` imports `Lib.Geometry.Complex.Cusp.BlockSignReindex`; private `crossingAt_of_bihol` (`504–538`, with its docstring) deleted; the stratum clause of `filled_integral_shear` (`797–811 → 761–763`) is `BlockSignReindex.crossingAt_bihol_iff … E₁ ⟨hEh, hEhi⟩ …` |

Moved / new public Lib names (each with a `#check`/`#print axioms` probe in `Lib/AxiomAudit.lean`, all
`[propext, Classical.choice, Quot.sound]`):

- `Lib/Geometry/Manifold/Orientation.lean`: `SmoothOrientation.det_ne_zero_of_leftInverse` (:248, moved verbatim),
  `SmoothOrientation.signed_det_comp` (:366, new FREE: `sZ · det D(g ∘ f) · sX = (sZ · det Dg · sY) · (sY · det Df · sX)`,
  chain rule and `sY² = 1`; first attempt), `preserving_comp_iff_at` (:417, statement unchanged, proof now two lines),
  `SmoothOrientation.preserving_comp_at` (:434, the former K5 wrapper), `SmoothOrientation.preserving_of_comp_left`
  (:451, two lines from `signed_det_comp`), `SmoothOrientation.preservingAt_congr` (:469, germ invariance) — for these three
  the hypotheses and conclusion are verbatim; the binders `{E} [..] {X} [..] {Y} [..] {Z}` now come from the section
  `variable` lines instead of the K5 privates' own `{E X Y Z : Type*} [..]` (review fix 1, 2026-11-01).
- `Lib/Geometry/Manifold/Gluing/OpenEmbedding.lean` (namespace `Glue`, new section `OpenSubsets`; chosen because it imports all of
  Mathlib and is not a `module` file, so the anonymous `PartialDiffeomorph`/`IsLocalDiffeomorphAt` constructors used by the
  proofs are available; `Lib.Geometry.Manifold.LocalDiffeomorph` is a `module` file and does not expose them):
  `Glue.isLocalDiffeomorph_of_isOpenEmbedding` (:800), `Glue.restrictDiffeo` (:825), `Glue.restrictDiffeo_val` (:838),
  `Glue.restrictDiffeo_symm_val` (:844), `Glue.isLocalDiffeomorph_subtypeVal` (:851). Statements verbatim, except that
  `isLocalDiffeomorph_subtypeVal` is stated for any real normed model space `E` instead of the project constant `ModelSpace`
  (one K5 call site gives `(E := ModelSpace)`). The namespace avoids the root-level `isLocalDiffeomorph_subtypeVal` of
  `Shared/Proof/LCP/LocalModels.lean`. `isLocalDiffeomorph_of_isOpenEmbedding` was not on the ledger list; it is the generic
  private dependency of `isLocalDiffeomorph_subtypeVal` and moves with it (its five K5 callers re-pointed).
- K5 re-points its callers by `open Glue (…)` and `open SmoothOrientation (preservingAt_congr preserving_comp_at
  preserving_of_comp_left)` (`SmoothFillingGauge.lean:39–41`); the six `AnnularAttachment.preserving_comp_at` call sites
  now read `preserving_comp_at`.
- Deleted private duplicates: K5 `preservingAt_congr`, `preserving_of_comp_left`, `preserving_comp_at` (branch-private
  helpers); `ToricBlockShear.crossingAt_of_bihol` (branch-only private helper of a Lib module; N30a's private
  `crossingAt_of_bihol` in `BlockSignReindex.lean` stays as the proof of its public iff). Nothing public was deleted.
- Not touched: `Center/Native/Complex/FilledCuspComparison.lean` and every other C5/C6 file (items (i)-C5 and (ii) held for
  the C5 visibility decision); `Hopf/`, `Shared/`, `W4W1/`.

Line counts (`568648e9` → head): `SmoothFillingGauge.lean` 7059 → 6856 (−203); `Orientation.lean` 1018 → 1126 (+108);
`Gluing/OpenEmbedding.lean` 798 → 868 (+70); `Toric/BlockShear.lean` 813 → 765 (−48); `Lib/AxiomAudit.lean` +22.
Lean total over the four source files −73.

### Finish gate (hygiene seat)

- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1` → `Build completed successfully (10217 jobs).`;
  10183 `#print axioms` lines, every one within `[propext, Classical.choice, Quot.sound]` (single-line forms: 7569 × all three,
  256 × `[propext, Quot.sound]`, 57 × `[propext]`, 5 × `[Quot.sound]`; the rest wrapped), 44 × no axioms; no `sorryAx`.
- chain `lake.sh build Solution S6Shortcuts S6 Challenge` → `Build completed successfully (9765 jobs).`; only the sanctioned
  `Challenge.lean:42:8` `sorry` warning.
- `python3 scripts/lib_stock_census.py --check` → `ratchet PASS: 38 <= baseline 1648`.
- isolation greps (`--include='*.lean'`, `import` and `public import`) empty; no `sorry`/`axiom`/`opaque`/`native_decide`/
  `maxHeartbeats` added; `git diff --check 568648e9 HEAD` empty; no diff under `Hopf/`, `Shared/`, `W4W1/`, `Center/Native/Complex/`.
- closure (`scripts/closure_count.lean`, prefixes `Shared.Proof.LCP` / `Hopf`):
  `Center.Native.mathoverflow_1973_of_native` (module `W4W1.NativeCircuit`) → 103200 / 0 / 0 (unchanged);
  `Center.Native.Algebra.SmoothFillingGauge.exact_native_smooth_receipt` → 77079 / 0 / 0 (was 77080);
  `Center.Native.Algebra.SmoothFillingGauge.native_relative_cap_shear` → 72890 / 0 / 0 (unchanged).
- `exact_native_smooth_receipt`, constant by constant (21 out, 20 in): 18 renames private K5 → public Lib
  (`restrictDiffeo` with its `_proof_1…8`, `restrictDiffeo_val`, `restrictDiffeo_symm_val` → `Glue.*`;
  `det_ne_zero_of_leftInverse` and its `._simp_1_1` → `SmoothOrientation.*`; `isLocalDiffeomorph_of_isOpenEmbedding`,
  `isLocalDiffeomorph_subtypeVal` → `Glue.*`; `preservingAt_congr`, `AnnularAttachment.preserving_comp_at`,
  `AnnularAttachment.preserving_of_comp_left` → `SmoothOrientation.*`); out: `AnnularAttachment.preserving_of_comp_left._simp_1_1`,
  `SmoothOrientation.preserving_comp_iff_at._simp_1_1` (the two chain-rule proofs), `ToricBlockShear.crossingAt_of_bihol`
  (BlockShear now uses `crossingAt_bihol_iff`, already in the closure through N30a); in: `SmoothOrientation.signed_det_comp`
  and its `._simp_1_1` (the one chain-rule proof). Net −1.
- `native_relative_cap_shear` (4 out, 4 in): K5 `isLocalDiffeomorph_of_isOpenEmbedding`, K5 `preservingAt_congr` →
  `Glue.isLocalDiffeomorph_of_isOpenEmbedding`, `SmoothOrientation.preservingAt_congr`; `preserving_comp_iff_at._simp_1_1` →
  `signed_det_comp`, `signed_det_comp._simp_1_1`; `ToricBlockShear.crossingAt_of_bihol` out. Net 0.

Model and effort (hygiene seat): Claude Opus 5.5, effort low.

## Simplification packet 1 — 2026-11-01 (§6.2 (i)-C5 half and (ii))

Applied by seat `seat/stage6-complex-simplification-1` (Claude Opus 5.5, effort high) as item A of the
2026-11-01 C5/C6 simplification amendment; full receipt in `Lib/reports/complex-C6/COMPLEX-C6-STAGE6.md`,
section "Simplification packet 1 — 2026-11-01 (A, D, E)". K5 change: the private
`nativeFanHomeomorph_dense` of `SmoothFillingGauge.lean` is deleted; `nativeFilledComparison_collar`
calls the public fan-generic C5 lemma as `nativeFanHomeomorph_dense nativePeriodicFan
nativePeriodicFan_fan` (signed fan, block −B₀ unchanged; the preceding `change`, which erased the `cast` by K-reduction for the
cast-free private lemma, is removed because the generic lemma's left side carries the cast). The C5
half of (i) (FilledCuspComparison's private crossing twins → N30a's public lemmas) is done in C5.
Item B is not applied: both fans, `negBlock_nativePeriodicFan`, `filledCast` and its lemmas stay.
Closure of `exact_native_smooth_receipt`: 77079 / 0 / 0 → 77079 / 0 / 0 (private copy out, public C5
lemma in). No K5 public statement changed.

## Hygiene packet 2 — 2026-11-02

Ledger `CENTER_NATIVE_SMOOTH_FILLING_GAUGE_LEDGER.md` SHA-256 `88716f41de0252226d140dccd7a4aad601eabf7f153196496a25e8a59d12e4a2`
(verified; GO "Re-freeze of the 2026-11-01 hygiene-record amendment"), §6.2 later item (vi). Branch
`seat/stage6-algebra-K5-hygiene-2` from `67ee9a76`.

| Item | Commit | Change (file:line old → new) |
|---|---|---|
| (vi) diffeomorphism determinant corollary | `3a6e03dc` | private `det_ne_zero_of_diffeomorph` (`Orientation.lean:207–245`, 37-line chain-rule proof) → `:246–254`, placed after `det_ne_zero_of_leftInverse` (`:248 → 208`) and before `isClopen_preserving_points` (`:288 → 257`, sole use `:328 → 297`); proof `det_ne_zero_of_leftInverse f.contMDiff.contMDiffAt f.symm.contMDiff.contMDiffAt (Filter.Eventually.of_forall f.symm_apply_apply) x y hx hy` (term mode); statement unchanged, still private; its `omit [FiniteDimensional ℝ E] in` dropped (the supplier needs the instance and the sole consumer has it) |

Signatures: `#check @` of all 33 public constants of `Lib.Geometry.Manifold.Orientation` (the 18 source-level
declarations with the structure's generated constants), 452 output lines, before and after: `diff` empty,
both SHA-256 `b6efe3b497b7c30a52e01ab84825b791373a77e073cd0d5082f21c75f0e6f9ae`. The public name set is identical.
Nothing public deleted or changed.

Line counts (`67ee9a76` → head): `Orientation.lean` 1126 → 1095 (−31; 9 insertions, 40 deletions).

### Finish gate (hygiene seat 2)

- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1` → `Build completed successfully (10217 jobs).`;
  10198 `#print axioms` lines, every one within `[propext, Classical.choice, Quot.sound]`; 44 × no axioms; no `sorryAx`.
- chain `lake.sh build Solution S6Shortcuts S6 Challenge` → `Build completed successfully (9764 jobs).`; only the sanctioned
  `Challenge.lean:42:8` `sorry` warning.
- `python3 scripts/lib_stock_census.py --check` → `ratchet PASS: 38 <= baseline 1648`.
- isolation greps (`--include='*.lean'`, `import` and `public import`) empty; no `sorry`/`axiom`/`opaque`/`native_decide`/
  `maxHeartbeats` added; `git diff --check 67ee9a76 HEAD` empty; only `Orientation.lean` and this report directory changed.
- closure (`scripts/closure_count.lean`, prefixes `Shared.Proof.LCP` / `Hopf`):
  `Center.Native.Algebra.SmoothFillingGauge.exact_native_smooth_receipt` → 77078 / 0 / 0 (was 77079).
  Constant by constant (1 out, 0 in): out is the private simp auxiliary `det_ne_zero_of_diffeomorph._simp_1_1` of the old
  proof. The private lemma itself stays in the closure (through `isClopen_preserving_points`) and now uses only
  `SmoothOrientation.det_ne_zero_of_leftInverse`, which was already in the closure; every other constant the old proof used
  is still in the closure at the head (checked against the full closure listing).

Model and effort (hygiene seat 2): Claude Opus 5.5, effort low.
