/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Topology.Sheaves.Cohomology.Cech.ColimitCoefficients
public import Lib.Topology.Sheaves.Cohomology.Cech.LocalLifting
public import Lib.Topology.Sheaves.Cohomology.Cech.LongExact
public import Lib.Topology.Sheaves.Sheafification
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder

/-!
# Refinement-directed Čech cohomology depends only on the sheafification

On a compact Hausdorff space, a morphism of presheaves of abelian groups which becomes an
isomorphism after sheafification induces an isomorphism on refinement-directed Čech cohomology
in every degree (Godement, *Topologie algébrique et théorie des faisceaux*, II.5.10; Bredon,
*Sheaf Theory*, III.4).  Such a morphism is locally injective and locally surjective, so its
sectionwise kernel and sectionwise cokernel presheaves are locally zero; on a paracompact
Hausdorff space every normalized Čech cochain with values in a locally zero presheaf vanishes
after passing to a refinement.  Local surjectivity lifts a target-valued cochain to a
source-valued cochain on one common refinement, and local injectivity kills the resulting
kernel-valued discrepancies on a further refinement.  Both presheaves are assumed to vanish on
the empty open, as the normalized complex requires.

## Main result

* `TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyCoefficientMap_isIso_of_sheafification`
-/

@[expose] public noncomputable section

set_option warningAsError true
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u v w

namespace TopologicalSpace.OpenCover.SetOpenCover

variable {X : TopCat.{u}}

/-! ## Sectionwise kernel and cokernel presheaves of a morphism of presheaves -/

section Presheaves

variable {P Q : TopCat.Presheaf AddCommGrpCat.{u} X} (f : P ⟶ Q)

/-- The sectionwise kernel presheaf of a morphism of presheaves of abelian groups. -/
private def kernelPresheaf : TopCat.Presheaf AddCommGrpCat.{u} X where
  obj U := AddCommGrpCat.of (f.app U).hom.ker
  map {U V} i := AddCommGrpCat.ofHom <|
    ((P.map i).hom.comp (AddSubgroup.subtype _)).codRestrict _ (fun s =>
      AddMonoidHom.mem_ker.2 (by
        change f.app V (P.map i s.1) = 0
        rw [f.naturality_apply i s.1, AddMonoidHom.mem_ker.1 s.2, map_zero]))
  map_id U := by
    ext s
    simp
  map_comp i j := by
    ext s
    simp

/-- The inclusion of the sectionwise kernel presheaf. -/
private def kernelPresheafInclusion : kernelPresheaf f ⟶ P where
  app U := AddCommGrpCat.ofHom (AddSubgroup.subtype _)
  naturality _ _ _ := by
    ext s
    rfl

/-- The sectionwise cokernel presheaf of a morphism of presheaves of abelian groups: on an open
`U` its sections are `Q(U)` modulo the image of `P(U) ⟶ Q(U)`. -/
private def quotientPresheaf : TopCat.Presheaf AddCommGrpCat.{u} X where
  obj U := AddCommGrpCat.of (Q.obj U ⧸ AddMonoidHom.range (f.app U).hom)
  map {U V} i := AddCommGrpCat.ofHom <|
    QuotientAddGroup.map _ _ (Q.map i).hom (by
      rintro _ ⟨s, rfl⟩
      exact ⟨P.map i s, f.naturality_apply i s⟩)
  map_id U := by
    ext c
    simp
  map_comp i j := by
    ext c
    simp

/-- The componentwise quotient projection onto the sectionwise cokernel presheaf. -/
private def quotientPresheafProjection : Q ⟶ quotientPresheaf f where
  app U := AddCommGrpCat.ofHom (QuotientAddGroup.mk' (AddMonoidHom.range (f.app U).hom))
  naturality _ _ _ := by
    ext c
    rfl

/-- The sectionwise kernel presheaf of a locally injective morphism is locally zero. -/
private theorem kernelPresheaf_isLocallyZero
    [Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) f] :
    (kernelPresheaf f).IsLocallyZero := by
  intro U s x hx
  have hmem := Presheaf.equalizerSieve_mem (Opens.grothendieckTopology X) f s.1 0 (by
    change f.app (op U) s.1 = f.app (op U) 0
    rw [map_zero]
    exact AddMonoidHom.mem_ker.1 s.2)
  rw [Opens.mem_grothendieckTopology] at hmem
  obtain ⟨V, i, hi, hxV⟩ := hmem x hx
  refine ⟨V, leOfHom i, hxV, ?_⟩
  apply Subtype.ext
  change P.map (homOfLE (leOfHom i)).op s.1 = 0
  have h : P.map i.op s.1 = P.map i.op 0 := hi
  rw [map_zero] at h
  exact h

/-- The sectionwise cokernel presheaf of a locally surjective morphism is locally zero. -/
private theorem quotientPresheaf_isLocallyZero
    [Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) f] :
    (quotientPresheaf f).IsLocallyZero := by
  intro U q x hx
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
  have hmem := Presheaf.imageSieve_mem (Opens.grothendieckTopology X) f t
  rw [Opens.mem_grothendieckTopology] at hmem
  obtain ⟨V, i, ⟨s, hs⟩, hxV⟩ := hmem x hx
  refine ⟨V, leOfHom i, hxV, ?_⟩
  change QuotientAddGroup.mk' (AddMonoidHom.range (f.app (op V)).hom)
    (Q.map (homOfLE (leOfHom i)).op t) = 0
  exact (QuotientAddGroup.eq_zero_iff _).2 ⟨s, hs⟩

/-- The sectionwise kernel presheaf vanishes on the empty open when the source does. -/
private theorem kernelPresheaf_empty_isZero (hP : IsZero (P.obj (op (⊥ : Opens X)))) :
    IsZero ((kernelPresheaf f).obj (op (⊥ : Opens X))) := by
  have : Subsingleton (P.obj (op (⊥ : Opens X))) := AddCommGrpCat.subsingleton_of_isZero hP
  have hK : Subsingleton ((kernelPresheaf f).obj (op (⊥ : Opens X))) :=
    ⟨fun s t => Subtype.ext (Subsingleton.elim _ _)⟩
  exact @AddCommGrpCat.isZero_of_subsingleton _ hK

/-- The sectionwise cokernel presheaf vanishes on the empty open when the target does. -/
private theorem quotientPresheaf_empty_isZero (hQ : IsZero (Q.obj (op (⊥ : Opens X)))) :
    IsZero ((quotientPresheaf f).obj (op (⊥ : Opens X))) := by
  have : Subsingleton (Q.obj (op (⊥ : Opens X))) := AddCommGrpCat.subsingleton_of_isZero hQ
  have hC : Subsingleton ((quotientPresheaf f).obj (op (⊥ : Opens X))) :=
    ⟨by
      intro q r
      obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
      obtain ⟨d, rfl⟩ := QuotientAddGroup.mk'_surjective _ r
      congr
      exact Subsingleton.elim _ _⟩
  exact @AddCommGrpCat.isZero_of_subsingleton _ hC

end Presheaves

/-! ## Cochain lemmas on a paracompact Hausdorff space -/

section Cochains

variable [ParacompactSpace X] [T2Space X]
variable {P Q : TopCat.Presheaf AddCommGrpCat.{u} X} (f : P ⟶ Q)

omit [ParacompactSpace X] [T2Space X] in
/-- Changing coefficients commutes with pullback along a chosen refinement, on elements. -/
private theorem coefficientMapDegree_refinementMapDegree_apply'
    {I J : Type u} [LinearOrder I] [LinearOrder J]
    {U : I → Opens X} {V : J → Opens X} (r : Refinement V U) (q : ℕ)
    (a : OrderedCech.object (A := AddCommGrpCat.{u}) (X := X) P U q) :
    OrderedCech.coefficientMapDegree f V q (OrderedCech.refinementMapDegree P r q a) =
      OrderedCech.refinementMapDegree Q r q (OrderedCech.coefficientMapDegree f U q a) := by
  have h := congrArg (fun k ↦ k.f q) (OrderedCech.coefficientMap_comp_refinementMap f r)
  simpa only [OrderedCech.coefficientMap_f, OrderedCech.refinementMap_f,
    HomologicalComplex.comp_f, ConcreteCategory.comp_apply] using
      (ConcreteCategory.congr_hom h a).symm

omit [ParacompactSpace X] [T2Space X] in
/-- Changing coefficients commutes with the normalized Čech differential, on elements. -/
private theorem coefficientMapDegree_differential_apply {I : Type u} [LinearOrder I]
    (U : I → Opens X) (q : ℕ) (a : OrderedCech.object (A := AddCommGrpCat.{u}) (X := X) P U q) :
    OrderedCech.coefficientMapDegree f U (q + 1) (OrderedCech.differential P U q a) =
      OrderedCech.differential Q U q (OrderedCech.coefficientMapDegree f U q a) := by
  have h := OrderedCech.coefficientMapDegree_comp_differential f U q
  simpa only [ConcreteCategory.comp_apply] using (ConcreteCategory.congr_hom h a).symm

omit [ParacompactSpace X] [T2Space X] in
/-- Pullback along a refinement commutes with the normalized Čech differential, on elements. -/
private theorem refinementMapDegree_differential_apply
    {I J : Type u} [LinearOrder I] [LinearOrder J]
    {U : I → Opens X} {V : J → Opens X} (r : Refinement V U) (q : ℕ)
    (a : OrderedCech.object (A := AddCommGrpCat.{u}) (X := X) P U q) :
    OrderedCech.refinementMapDegree P r (q + 1) (OrderedCech.differential P U q a) =
      OrderedCech.differential P V q (OrderedCech.refinementMapDegree P r q a) := by
  have h := OrderedCech.refinementMapDegree_comp_differential P r q
  simpa only [ConcreteCategory.comp_apply] using (ConcreteCategory.congr_hom h a).symm

/-- A target-valued normalized cochain lifts to a source-valued cochain along a locally
surjective morphism after passage to one refinement: the quotient presheaf is locally zero, so
the image of the cochain in it dies on a refinement, and preimages are then chosen componentwise
(Godement II.5.10). -/
private theorem exists_refinement_lift
    [Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) f]
    (hQ : IsZero (Q.obj (op (⊥ : Opens X)))) (U : SetOpenCover X) (q : ℕ)
    (c : OrderedCech.object (A := AddCommGrpCat.{u}) (X := X) Q U.family q) :
    ∃ (V : SetOpenCover X) (r : Refinement V.family U.family)
      (b : OrderedCech.object (A := AddCommGrpCat.{u}) (X := X) P V.family q),
      OrderedCech.coefficientMapDegree f V.family q b =
        OrderedCech.refinementMapDegree Q r q c := by
  let C := quotientPresheaf f
  let p : Q ⟶ C := quotientPresheafProjection f
  obtain ⟨V, r, hzero⟩ :=
    exists_refinement_pullback_eq_zero_of_isLocallyZero_of_isZero_empty C
      (quotientPresheaf_isLocallyZero f) (quotientPresheaf_empty_isZero f hQ) U q
      (OrderedCech.coefficientMapDegree p U.family q c)
  have hquotient : OrderedCech.coefficientMapDegree p V.family q
      (OrderedCech.refinementMapDegree Q r q c) = 0 := by
    rw [coefficientMapDegree_refinementMapDegree_apply']
    exact hzero
  have hcomponent : ∀ σ : OrderedSimplex V.Index q,
      p.app (op (σ.intersection V.family))
        (OrderedCech.π Q V.family q σ (OrderedCech.refinementMapDegree Q r q c)) = 0 := by
    intro σ
    have hσ := congrArg (fun z ↦ OrderedCech.π C V.family q σ z) hquotient
    calc
      p.app (op (σ.intersection V.family))
          (OrderedCech.π Q V.family q σ (OrderedCech.refinementMapDegree Q r q c)) =
        OrderedCech.π C V.family q σ
          (OrderedCech.coefficientMapDegree p V.family q
            (OrderedCech.refinementMapDegree Q r q c)) := by
              exact (ConcreteCategory.congr_hom
                (OrderedCech.coefficientMapDegree_π p V.family q σ)
                (OrderedCech.refinementMapDegree Q r q c)).symm
      _ = 0 := by simpa only [map_zero] using hσ
  have hpre : ∀ σ : OrderedSimplex V.Index q,
      ∃ b : P.obj (op (σ.intersection V.family)),
        f.app (op (σ.intersection V.family)) b =
          OrderedCech.π Q V.family q σ (OrderedCech.refinementMapDegree Q r q c) := by
    intro σ
    have h := hcomponent σ
    change QuotientAddGroup.mk' (AddMonoidHom.range (f.app (op (σ.intersection V.family))).hom)
      (OrderedCech.π Q V.family q σ (OrderedCech.refinementMapDegree Q r q c)) = 0 at h
    exact (QuotientAddGroup.eq_zero_iff _).1 h
  choose b hb using hpre
  let lift : OrderedCech.object (A := AddCommGrpCat.{u}) (X := X) P V.family q :=
    (Limits.Concrete.productEquiv
      (fun σ : OrderedSimplex V.Index q ↦ P.obj (op (σ.intersection V.family)))).symm b
  refine ⟨V, r, lift, ?_⟩
  apply (Limits.Concrete.productEquiv
    (fun σ : OrderedSimplex V.Index q ↦ Q.obj (op (σ.intersection V.family)))).injective
  funext σ
  simp only [Limits.Concrete.productEquiv_apply_apply]
  calc
    OrderedCech.π Q V.family q σ (OrderedCech.coefficientMapDegree f V.family q lift) =
      f.app (op (σ.intersection V.family)) (OrderedCech.π P V.family q σ lift) := by
        exact ConcreteCategory.congr_hom (OrderedCech.coefficientMapDegree_π f V.family q σ) lift
    _ = OrderedCech.π Q V.family q σ (OrderedCech.refinementMapDegree Q r q c) := by
      rw [show OrderedCech.π P V.family q σ lift = b σ by
        simpa only [OrderedCech.π, lift] using
          (Limits.Concrete.productEquiv_symm_apply_π
            (fun τ : OrderedSimplex V.Index q ↦ P.obj (op (τ.intersection V.family))) b σ)]
      exact hb σ

/-- A source-valued normalized cochain killed componentwise by a locally injective morphism
vanishes after passage to one refinement: it is a cochain with values in the locally zero kernel
presheaf (Godement II.5.10). -/
private theorem exists_refinement_eq_zero_of_coefficientMapDegree_eq_zero
    [Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) f]
    (hP : IsZero (P.obj (op (⊥ : Opens X)))) (U : SetOpenCover X) (q : ℕ)
    (a : OrderedCech.object (A := AddCommGrpCat.{u}) (X := X) P U.family q)
    (ha : OrderedCech.coefficientMapDegree f U.family q a = 0) :
    ∃ (V : SetOpenCover X) (r : Refinement V.family U.family),
      OrderedCech.refinementMapDegree P r q a = 0 := by
  let K := kernelPresheaf f
  let ι : K ⟶ P := kernelPresheafInclusion f
  have hker : ∀ σ : OrderedSimplex U.Index q,
      OrderedCech.π P U.family q σ a ∈ (f.app (op (σ.intersection U.family))).hom.ker := by
    intro σ
    rw [AddMonoidHom.mem_ker]
    calc
      f.app (op (σ.intersection U.family)) (OrderedCech.π P U.family q σ a) =
          OrderedCech.π Q U.family q σ (OrderedCech.coefficientMapDegree f U.family q a) :=
        (ConcreteCategory.congr_hom (OrderedCech.coefficientMapDegree_π f U.family q σ) a).symm
      _ = 0 := by rw [ha]; exact map_zero _
  let a' : OrderedCech.object (A := AddCommGrpCat.{u}) (X := X) K U.family q :=
    (Limits.Concrete.productEquiv
      (fun σ : OrderedSimplex U.Index q ↦ K.obj (op (σ.intersection U.family)))).symm
        fun σ => ⟨OrderedCech.π P U.family q σ a, hker σ⟩
  have ha' : OrderedCech.coefficientMapDegree ι U.family q a' = a := by
    apply (Limits.Concrete.productEquiv
      (fun σ : OrderedSimplex U.Index q ↦ P.obj (op (σ.intersection U.family)))).injective
    funext σ
    simp only [Limits.Concrete.productEquiv_apply_apply]
    calc
      OrderedCech.π P U.family q σ (OrderedCech.coefficientMapDegree ι U.family q a') =
          ι.app (op (σ.intersection U.family)) (OrderedCech.π K U.family q σ a') :=
        ConcreteCategory.congr_hom (OrderedCech.coefficientMapDegree_π ι U.family q σ) a'
      _ = OrderedCech.π P U.family q σ a := by
        rw [show OrderedCech.π K U.family q σ a' = ⟨OrderedCech.π P U.family q σ a, hker σ⟩ by
          simpa only [OrderedCech.π, a'] using
            (Limits.Concrete.productEquiv_symm_apply_π
              (fun τ : OrderedSimplex U.Index q ↦ K.obj (op (τ.intersection U.family)))
              (fun τ => ⟨OrderedCech.π P U.family q τ a, hker τ⟩) σ)]
        rfl
  obtain ⟨V, r, hV⟩ :=
    exists_refinement_pullback_eq_zero_of_isLocallyZero_of_isZero_empty K
      (kernelPresheaf_isLocallyZero f) (kernelPresheaf_empty_isZero f hP) U q a'
  refine ⟨V, r, ?_⟩
  rw [← ha', ← coefficientMapDegree_refinementMapDegree_apply', hV]
  exact map_zero _

end Cochains

/-! ## The comparison theorem -/

section Comparison

variable [CompactSpace X] [T2Space X]
variable {P Q : TopCat.Presheaf AddCommGrpCat.{u} X} (f : P ⟶ Q)

omit [CompactSpace X] [T2Space X] in
/-- The class of a concrete cocycle is unchanged by pullback along a chosen refinement. -/
private theorem toCechCohomology_cocycleClass_refine (F : TopCat.Presheaf AddCommGrpCat.{u} X)
    {U V : SetOpenCover X} (r : Refinement V.family U.family) (q : ℕ) (c : CechCocycle F U q) :
    toCechCohomology F q U (cocycleClass F U q c) =
      toCechCohomology F q V (cocycleClass F V q (refineCocycle F r q c)) := by
  have h : U ≤ V := ⟨r⟩
  rw [← normalizedCechCohomologyMap_cocycleClass F h r q c, ← ConcreteCategory.comp_apply,
    normalizedCechCohomologyMap_comp_toCechCohomology]

/-- A locally surjective and locally injective morphism of presheaves vanishing on the empty
open is surjective on refinement-directed Čech cohomology. -/
private theorem coefficientMap_surjective
    [Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) f]
    [Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) f]
    (hP : IsZero (P.obj (op (⊥ : Opens X)))) (hQ : IsZero (Q.obj (op (⊥ : Opens X)))) (q : ℕ) :
    Function.Surjective (cechCohomologyCoefficientMap f q) := by
  intro y
  obtain ⟨U, c, hc⟩ := cechCohomology_exists_cocycle_rep Q q y
  obtain ⟨V, r, b, hb⟩ := exists_refinement_lift f hQ U q c.1
  have hdb : OrderedCech.coefficientMapDegree f V.family (q + 1)
      (OrderedCech.differential P V.family q b) = 0 := by
    rw [coefficientMapDegree_differential_apply, hb, ← refinementMapDegree_differential_apply,
      c.2]
    exact map_zero _
  obtain ⟨W, r', hW⟩ :=
    exists_refinement_eq_zero_of_coefficientMapDegree_eq_zero f hP V (q + 1)
      (OrderedCech.differential P V.family q b) hdb
  let a : CechCocycle P W q := ⟨OrderedCech.refinementMapDegree P r' q b, by
    rw [AddMonoidHom.mem_ker]
    change OrderedCech.differential P W.family q (OrderedCech.refinementMapDegree P r' q b) = 0
    rw [← refinementMapDegree_differential_apply]
    exact hW⟩
  refine ⟨toCechCohomology P q W (cocycleClass P W q a), ?_⟩
  rw [cechCohomologyCoefficientMap_cocycleClass, ← hc,
    toCechCohomology_cocycleClass_refine Q r q c, toCechCohomology_cocycleClass_refine Q r' q]
  congr 2
  apply Subtype.ext
  change OrderedCech.coefficientMapDegree f W.family q (OrderedCech.refinementMapDegree P r' q b) =
    OrderedCech.refinementMapDegree Q r' q (OrderedCech.refinementMapDegree Q r q c.1)
  rw [coefficientMapDegree_refinementMapDegree_apply', hb]

/-- A locally surjective and locally injective morphism of presheaves vanishing on the empty
open is injective on refinement-directed Čech cohomology. -/
private theorem coefficientMap_injective
    [Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) f]
    [Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) f]
    (hP : IsZero (P.obj (op (⊥ : Opens X)))) (hQ : IsZero (Q.obj (op (⊥ : Opens X)))) (q : ℕ) :
    Function.Injective (cechCohomologyCoefficientMap f q) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨U, c, hc⟩ := cechCohomology_exists_cocycle_rep P q x
  rw [← hc] at hx ⊢
  cases q with
  | zero =>
      obtain ⟨V, r, hV⟩ := exists_refinement_coefficientCocycle_eq_zero_degree_zero f U c hx
      obtain ⟨W, r', hW⟩ :=
        exists_refinement_eq_zero_of_coefficientMapDegree_eq_zero f hP V 0
          (refineCocycle P r 0 c).1 hV
      rw [toCechCohomology_cocycleClass_refine P r 0 c, toCechCohomology_cocycleClass_refine P r' 0]
      have hzero : refineCocycle P r' 0 (refineCocycle P r 0 c) = 0 := Subtype.ext hW
      rw [hzero, map_zero, map_zero]
  | succ n =>
      obtain ⟨V, r, z, hz⟩ := exists_refinement_coefficientCocycle_eq_differential f U n c hx
      obtain ⟨W, r', b, hb⟩ := exists_refinement_lift f hQ V n z
      have hdiff : OrderedCech.coefficientMapDegree f W.family (n + 1)
          (OrderedCech.refinementMapDegree P r' (n + 1) (refineCocycle P r (n + 1) c).1 -
            OrderedCech.differential P W.family n b) = 0 := by
        rw [map_sub, coefficientMapDegree_differential_apply, hb,
          coefficientMapDegree_refinementMapDegree_apply', hz,
          refinementMapDegree_differential_apply, sub_self]
      obtain ⟨W', r'', hW'⟩ :=
        exists_refinement_eq_zero_of_coefficientMapDegree_eq_zero f hP W (n + 1) _ hdiff
      rw [toCechCohomology_cocycleClass_refine P r (n + 1) c,
        toCechCohomology_cocycleClass_refine P r' (n + 1),
        toCechCohomology_cocycleClass_refine P r'' (n + 1)]
      have hclass : cocycleClass P W' (n + 1)
          (refineCocycle P r'' (n + 1) (refineCocycle P r' (n + 1) (refineCocycle P r (n + 1) c)))
            = 0 := by
        rw [← map_zero (cocycleClass P W' (n + 1))]
        apply cocycleClass_eq_of_sub_eq_differential P W' n _ 0
          (OrderedCech.refinementMapDegree P r'' n b)
        rw [map_sub, sub_eq_zero] at hW'
        change OrderedCech.refinementMapDegree P r'' (n + 1)
          (OrderedCech.refinementMapDegree P r' (n + 1) (refineCocycle P r (n + 1) c).1) -
            (0 : OrderedCech.object (A := AddCommGrpCat.{u}) (X := X) P W'.family (n + 1)) = _
        rw [sub_zero, hW', refinementMapDegree_differential_apply]
      rw [hclass, map_zero]

/-- On a compact Hausdorff space, a morphism of presheaves of abelian groups vanishing on the
empty open which becomes an isomorphism after sheafification induces an isomorphism on
refinement-directed Čech cohomology in every degree (Godement II.5.10): it is locally bijective,
so its sectionwise kernel and cokernel are locally zero and die on refinements. -/
theorem cechCohomologyCoefficientMap_isIso_of_sheafification
    {X : TopCat.{u}} [CompactSpace X] [T2Space X]
    {P Q : TopCat.Presheaf AddCommGrpCat.{u} X} (f : P ⟶ Q)
    (hP : IsZero (P.obj (op (⊥ : Opens X)))) (hQ : IsZero (Q.obj (op (⊥ : Opens X))))
    [IsIso ((TopCat.Sheaf.sheafification X).map f)] (n : ℕ) :
    IsIso (TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyCoefficientMap f n) := by
  have hiso : IsIso ((presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map f) :=
    ‹IsIso ((TopCat.Sheaf.sheafification X).map f)›
  have hW : (Opens.grothendieckTopology X).W f :=
    ((Opens.grothendieckTopology X).W_iff f).2 hiso
  have hinj : Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) f :=
    hW.isLocallyInjective
  have hsurj : Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) f :=
    hW.isLocallySurjective
  rw [ConcreteCategory.isIso_iff_bijective]
  exact ⟨coefficientMap_injective f hP hQ n, coefficientMap_surjective f hP hQ n⟩

end Comparison

end TopologicalSpace.OpenCover.SetOpenCover
