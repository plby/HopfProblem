/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Unused.AlgebraicTopology.SingularCochains.H1Character
import Unused.AlgebraicTopology.SingularHomology.Orientation.CompactSupportMayerVietoris
import Unused.AlgebraicTopology.SingularHomology.Orientation.DualityUnions
import Unused.Topology.Sheaves.ConstantCohomologyNaturality
import Unused.Topology.Sheaves.Cohomology.Cech.FullAlternation
import Unused.CategoryTheory.Sites.Leray.MultiplicativeD2
import Unused.CategoryTheory.Sites.Leray.RefinedCupDerivation
import Unused.Geometry.Manifold.Toric.MarkedRealization
import Unused.Geometry.Complex.Cusp.MarkedAssembly

/-!
# Further modules of the `Unused` tree

This file registers further modules of `Unused` (same rules as `Unused.lean`, which imports it).

## Modules

* `Unused.AlgebraicTopology.SingularCochains.H1Character`: the unfolding lemma
  `h1EvaluationIso_hom` of `Lib.AlgebraicTopology.SingularCochains.H1Character`.
* `Unused.AlgebraicTopology.SingularHomology.Orientation.CompactSupportMayerVietoris`:
  `compactPull_apply`, `pullbackOrientation_cls`, `eq_pullbackOrientation`.
* `Unused.AlgebraicTopology.SingularHomology.Orientation.DualityUnions`: `intersectionLeft_eq`,
  `intersectionRight_eq`, `exists_compactSupport_stage_eq_zero`.
* `Unused.Topology.Sheaves.ConstantCohomologyNaturality`: the private
  `pushforwardHom_id_app_bijective`, helper of the former proof of `pushforwardHom_id_isIso`.
* `Unused.Topology.Sheaves.Cohomology.Cech.FullAlternation`: the degree-zero case
  `TupleFunction.homotopy_spec_zero` of the cone-homotopy formula.
* `Unused.CategoryTheory.Sites.Leray.MultiplicativeD2`: six private transport lemmas
  (`cast_add_cech`, `cast_zsmul_cech`, `cechCupTo_eq_cast`, `verticalClass_castS`,
  `castS_isVerticalCocycle`, `classToRefined_castS`).
* `Unused.CategoryTheory.Sites.Leray.RefinedCupDerivation`: `castC_rfl`.
* `Unused.Geometry.Manifold.Toric.MarkedRealization`: the private `realMap_eq_realEquiv`.
* `Unused.Geometry.Complex.Cusp.MarkedAssembly`: the private `endOpen_isOpen`.

The private charted structure `RealizationFunctor.Glue.emptyCharts` was added to the existing
module `Unused.Geometry.Manifold.Gluing.OpenEmbedding`.
-/
