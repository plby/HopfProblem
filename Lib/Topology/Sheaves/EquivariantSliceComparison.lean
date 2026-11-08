/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.Topology.Covering.FiniteQuotientGeometry
import Lib.Topology.Sheaves.ConstantCohomologyNaturality

/-!
# Sheaf restriction along the slices of an equivariant product quotient

Let `G` act on `U` and `F`, let `p ∈ U` be fixed by `G`, and let `U` contract equivariantly onto
`p`.  The central slice `F/G → (U × F)/G` is then a homotopy equivalence, so pullback along it is
an isomorphism on constant-sheaf cohomology of locally contractible metrizable quotients.  Under
the comparison with singular cohomology, the inverse of this isomorphism followed by restriction to
the slice through any point `z ∈ U` is pullback along the orbit map `F → F/G`.
-/

set_option warningAsError true
set_option autoImplicit false

noncomputable section

universe u v w

open CategoryTheory
attribute [local instance] Classical.propDecidable
open scoped BigOperators Matrix
open EquivariantQuotientGeometry TopologicalSpace
open AlgebraicTopology
open scoped ContinuousMap

namespace EquivariantSliceComparison

set_option linter.unusedVariables false in
/-- Pullback along the central slice `F/G → (U × F)/G` as an isomorphism on constant-sheaf
cohomology: the comparison with singular cohomology turns it into the singular homotopy
invariance isomorphism of the central slice. -/
def centralSheafIso (G : Type) [Group G] {U F : Type} [TopologicalSpace U] [TopologicalSpace F]
    [MulAction G U] [MulAction G F] [ContinuousConstSMul G U] [ContinuousConstSMul G F]
    (p : U) (hp : ∀ g : G, g • p=p) (r : C(unitInterval × U,U))
    (heq : ∀ (g : G) (t : unitInterval) (u : U), r (t,g • u)=g • r (t,u))
    (hzero : ∀ u : U, r (0,u)=u) (hone : ∀ u : U, r (1,u)=p)
    [MetrizableSpace F] [MetrizableSpace (MulAction.orbitRel.Quotient G F)]
    [MetrizableSpace (MulAction.orbitRel.Quotient G (U × F))]
    (hF : LocallyContractibleSpace F) (hQF : LocallyContractibleSpace (MulAction.orbitRel.Quotient G F))
    (hQU : LocallyContractibleSpace (MulAction.orbitRel.Quotient G (U × F)))
    (A : AddCommGrpCat.{0}) (n : ℕ) :
    ConstantCohomologyNaturality.constantCohomology (TopCat.of (MulAction.orbitRel.Quotient G (U × F))) A n ≅
      ConstantCohomologyNaturality.constantCohomology (TopCat.of (MulAction.orbitRel.Quotient G F)) A n :=
  ConstantCohomologyNaturality.comparison
      (TopCat.of (MulAction.orbitRel.Quotient G (U × F))) A hQU n ≪≫
    centralSliceCohomologyIso G (F := F) p hp r heq hzero hone A n ≪≫
      (ConstantCohomologyNaturality.comparison
        (TopCat.of (MulAction.orbitRel.Quotient G F)) A hQF n).symm

/-- The isomorphism is pullback along the central slice. -/
theorem centralSheafIso_hom (G : Type) [Group G] {U F : Type} [TopologicalSpace U] [TopologicalSpace F]
    [MulAction G U] [MulAction G F] [ContinuousConstSMul G U] [ContinuousConstSMul G F]
    (p : U) (hp : ∀ g : G, g • p=p) (r : C(unitInterval × U,U))
    (heq : ∀ (g : G) (t : unitInterval) (u : U), r (t,g • u)=g • r (t,u))
    (hzero : ∀ u : U, r (0,u)=u) (hone : ∀ u : U, r (1,u)=p)
    [MetrizableSpace F] [MetrizableSpace (MulAction.orbitRel.Quotient G F)]
    [MetrizableSpace (MulAction.orbitRel.Quotient G (U × F))]
    (hF : LocallyContractibleSpace F) (hQF : LocallyContractibleSpace (MulAction.orbitRel.Quotient G F))
    (hQU : LocallyContractibleSpace (MulAction.orbitRel.Quotient G (U × F)))
    (A : AddCommGrpCat.{0}) (n : ℕ) :
    (centralSheafIso G p hp r heq hzero hone hF hQF hQU A n).hom =
      ConstantCohomologyNaturality.pullback (TopCat.ofHom (centralSlice G (F := F) p hp)) A n := by
  have h := ConstantCohomologyNaturality.comparison_naturality
    (TopCat.ofHom (centralSlice G (F := F) p hp)) A hQF hQU n
  rw [← Iso.eq_comp_inv] at h
  rw [h]
  simp only [centralSheafIso, Iso.trans_hom, Iso.symm_hom, centralSliceCohomologyIso_hom,
    Category.assoc]
  rfl

/-- Sheaf restriction comparison of the equivariant slice: the inverse of pullback along the
central slice, followed by restriction to the slice through `z`, is pullback along the orbit map,
under the comparison with singular cohomology. -/
theorem sheaf_slice_comparison (G : Type) [Group G] {U F : Type} [TopologicalSpace U] [TopologicalSpace F]
    [MulAction G U] [MulAction G F] [ContinuousConstSMul G U] [ContinuousConstSMul G F]
    (p : U) (hp : ∀ g : G, g • p=p) (r : C(unitInterval × U,U))
    (heq : ∀ (g : G) (t : unitInterval) (u : U), r (t,g • u)=g • r (t,u))
    (hzero : ∀ u : U, r (0,u)=u) (hone : ∀ u : U, r (1,u)=p)
    [MetrizableSpace F] [MetrizableSpace (MulAction.orbitRel.Quotient G F)]
    [MetrizableSpace (MulAction.orbitRel.Quotient G (U × F))]
    (hF : LocallyContractibleSpace F) (hQF : LocallyContractibleSpace (MulAction.orbitRel.Quotient G F))
    (hQU : LocallyContractibleSpace (MulAction.orbitRel.Quotient G (U × F)))
    (A : AddCommGrpCat.{0}) (n : ℕ) (z : U) :
    (centralSheafIso G p hp r heq hzero hone hF hQF hQU A n).inv ≫
      ConstantCohomologyNaturality.pullback (TopCat.ofHom (slice G (F := F) z)) A n ≫
        (ConstantCohomologyNaturality.comparison (TopCat.of F) A hF n).hom =
    (ConstantCohomologyNaturality.comparison (TopCat.of (MulAction.orbitRel.Quotient G F)) A hQF n).hom ≫
      HomologicalComplex.homologyMap (SingularCochains.pullback A
        ⟨Quotient.mk (MulAction.orbitRel G F),continuous_quotient_mk'⟩) n := by
  have h := ConstantCohomologyNaturality.comparison_naturality
    (TopCat.ofHom (slice G (F := F) z)) A hF hQU n
  rw [h]
  simp only [centralSheafIso, Iso.trans_inv, Iso.symm_inv, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← slice_cohomology G (F := F) p hp r heq hzero hone z A n]
  rfl

end EquivariantSliceComparison

end
