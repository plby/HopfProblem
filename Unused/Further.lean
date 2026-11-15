/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Unused.Lib.AlgebraicTopology.SingularCochains.H1Character
import Unused.Lib.AlgebraicTopology.SingularHomology.Orientation.CompactSupportMayerVietoris
import Unused.Lib.AlgebraicTopology.SingularHomology.Orientation.DualityUnions
import Unused.Lib.Topology.Sheaves.ConstantCohomologyNaturality
import Unused.Lib.Topology.Sheaves.Cohomology.Cech.FullAlternation
import Unused.Lib.CategoryTheory.Sites.Leray.MultiplicativeD2
import Unused.Lib.CategoryTheory.Sites.Leray.RefinedCupDerivation
import Unused.Lib.Geometry.Manifold.Toric.MarkedRealization
import Unused.Lib.Geometry.Complex.Cusp.MarkedAssembly

/-!
# Further modules of the `Unused` tree

This file registers further modules of `Unused` (same rules as `Unused.lean`, which imports it).

## Modules

* `Unused.Lib.AlgebraicTopology.SingularCochains.H1Character`: the unfolding lemma
  `h1EvaluationIso_hom` of `Lib.AlgebraicTopology.SingularCochains.H1Character`.
* `Unused.Lib.AlgebraicTopology.SingularHomology.Orientation.CompactSupportMayerVietoris`:
  `compactPull_apply`, `pullbackOrientation_cls`, `eq_pullbackOrientation`.
* `Unused.Lib.AlgebraicTopology.SingularHomology.Orientation.DualityUnions`: `intersectionLeft_eq`,
  `intersectionRight_eq`, `exists_compactSupport_stage_eq_zero`.
* `Unused.Lib.Topology.Sheaves.ConstantCohomologyNaturality`: the private
  `pushforwardHom_id_app_bijective`, helper of the former proof of `pushforwardHom_id_isIso`.
* `Unused.Lib.Topology.Sheaves.Cohomology.Cech.FullAlternation`: the degree-zero case
  `TupleFunction.homotopy_spec_zero` of the cone-homotopy formula.
* `Unused.Lib.CategoryTheory.Sites.Leray.MultiplicativeD2`: six private transport lemmas
  (`cast_add_cech`, `cast_zsmul_cech`, `cechCupTo_eq_cast`, `verticalClass_castS`,
  `castS_isVerticalCocycle`, `classToRefined_castS`).
* `Unused.Lib.CategoryTheory.Sites.Leray.RefinedCupDerivation`: `castC_rfl`.
* `Unused.Lib.Geometry.Manifold.Toric.MarkedRealization`: the private `realMap_eq_realEquiv`.
* `Unused.Lib.Geometry.Complex.Cusp.MarkedAssembly`: the private `endOpen_isOpen`.

The private charted structure `RealizationFunctor.Glue.emptyCharts` was added to the existing
module `Unused.Lib.Geometry.Manifold.Gluing.OpenEmbedding`.
-/
