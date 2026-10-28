# C4 Stage 6 progress (seat/stage6-complex-C4, from 729e943e)

Receipt: `COMPLEX-C4-STAGE6.md`. Supplier check done before B01 (909/909 resolve; no waits).
Node check tool: re-elaborate the node's ledger blocks with outputs renamed `X_q` and compare types
with the production constants (see receipt, "Boundary check method").

## Done
- C4-N01 (FiniteMarking: nativeTorusAction, nativeTorusAction_formula, marking) — 7b612c4e
- C4-N02 (Lib/Geometry/Complex/TorusFamily.lean: marked_family)
- C4-N03 (Lib/Geometry/Complex/AffineMap.lean: constant_affine)
- C4-N04 (Lib/Geometry/Complex/FiniteQuotient.lean: finiteAtlas, finiteAtlas_cover, finiteAtlas_unique (the recorded type of finiteAtlas carries the section instances [T2Space M] [SecondCountableTopology M] twice; reproduced, overlapping-instance linter warning))
- C4-N05 (Lib/Geometry/Complex/ProperQuotient.lean: properAtlas, properAtlas_cover, properAtlas_descent (recorded properAtlas type carries [T2Space M] [SecondCountableTopology M] twice; reproduced))
- C4-N06 (Lib/Geometry/Complex/FiniteAffine.lean: AffineData (with constructor and 13 fields), character_extension, affineAction, affineAction_formula, affineAction_free, affineAction_holomorphic, affineAtlas, affineAtlas_cover, affine_lift_period, affineAtlas_product_marking (24 names). Private helpers: order_pos, lift_iterate, generator, generator_mk, generator_iterate, generator_period, generator_biholomorphic, generatorDiffeo, affine_continuousConstSMul, torus_t2, torus_secondCountable, affine_projection_isLocalDiffeomorph. The recorded type of affineAction carries no instance binders, so its body cannot use a complex structure: it is the action by iterates of the affine homeomorphism Homeomorph.prodCongr base (ComplexManifold.affineLatticeHomeomorph …), definitionally the C1 ComplexManifold.cyclicAction of the biholomorphic generator, whose smul/free/holomorphic lemmas the theorems use; the helpers it uses omit the section instances)
- C4-N07 (Lib/Geometry/Complex/DiscQuotient.lean: discOpen, discAtlas, rotationAction, rotationAction_formula, discPowerQuotient, discPowerQuotient_formula, disc_invariant_holomorphic_factor, discProjection, discProjection_formula, discProjection_holomorphic, discProjection_local_equation, discProjection_reduced_fibre (12). Extra import Lib.Geometry.Complex.Surface.CyclicDescent (FREE; supplies cyclic_character_descent, the textbook's invariant power series argument). Unrecorded public helper consumed across files: ComplexGeometry.Finite.affineAction_fst (in FiniteAffine.lean; instance-free base component of the action, needed because the recorded discProjection type carries no finite-dimensionality instances while affineAction_formula does). Private helpers: rotate_mem, root_pow_mod, rotation_orbit_pow, power_mem, affine_base_pow, chart_power. The reduced fibre atlas is built from slice charts of the quotient charts (textbook P006: in a covering chart f is z^m and the fibre is z = 0))
- C4-N08 (Lib/Geometry/Complex/PreciselyInvariant.lean: restrictedAction, restrictedAction_formula, preciselyInvariantAtlas, restrictedAction_free_proper, preciselyInvariantImage, preciselyInvariantHomeomorph, preciselyInvariantHomeomorph_mk, preciselyInvariant_biholomorphic (8). Private helpers: restricted_continuousConstSMul, restricted_holomorphic. The recorded C2 BaseChange suppliers (torus_restriction, vector_base_change, base_coordinate_change) are not needed by the general statement; the biholomorphism uses properAtlas_descent, properAtlas_cover and ComplexManifold.IsLocalDiffeomorph.restrictOpens)
- C4-N09 (Lib/Topology/Covering/DiagonalQuotient.lean: proper_through_projection (the file's outer noncomputable section, previously open to end of file, is closed before the recorded context so that its universe line is verbatim))
- C4-N10 (Lib/Geometry/Complex/QuotientInStages.lean: residualAction, residualAction_formula, quotientInStages, quotientInStages_mk, quotientInStages_orbits, quotientInStages_biholomorphic (6). The homeomorphism uses only the universal property of the quotient topologies (no openness, so no extra instance enters the recorded type))
- C4-N11 (Center/Native/Complex/FiniteMarking.lean: nativeTorusHomeomorph, nativeTorusHomeomorph_mk, native_affine_data. Import Center.Native.Complex.Geometry added as recorded. The homeomorphism repeats the construction of the private BoundaryClass.nativeTorusHomeomorph (not importable: private in another file; private helper nativeTorusMap))
- C4-N12 (Lib/Geometry/Complex/Cayley.lean: cayleyHomeomorph, cayleyHomeomorph_formula, cayleyHomeomorph_inverse, cayleyHomeomorph_biholomorphic, cayley_rotation, cayley_rotation_order, rotation_derivative (7). Private helper: norm_lt_one)

## Next
- C4-N13 Center/Native/Complex/FiniteCoordinates.lean (7 names)

## Blocked / waiting
- none
