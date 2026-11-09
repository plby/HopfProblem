/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Topology.Sheaves.Cohomology.Cech.DirectedSystem
public import Lib.Topology.Sheaves.Cohomology.Cech.FullNerve
public import Lib.Topology.Sheaves.Sheafification
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Data.Int.ConditionallyCompleteOrder
public import Mathlib.Order.CompletePartialOrder

/-!
# The refined total Čech cohomology of a complex of presheaves

For a complex `K` of presheaves of abelian groups the total complexes of the full Čech double
complexes `C(𝒰, K)` of the set-valued covers form a functor on the refinement preorder: the
refinement maps are well defined on cohomology because two refinements induce homotopic maps.
Its colimit is the refined total cohomology `H^n_ref(K)`.

For a complex `J` of sheaves the augmentation `Γ(X, J) → Tot C(𝒰, J)` sends a global section to
its restrictions to the members of the cover. A morphism `g : K^sh → J` from the degreewise
sheafification of `K` gives, on each cover, the map
`H^n(Tot C(𝒰, K)) → H^n(Tot C(𝒰, J))` induced by `g ∘ η_K`
(Godement, *Topologie algébrique et théorie des faisceaux*, II.5.2–5.3; Stacks Project,
Tag 01FP).

## Main definitions

* `cohomologySystem`, `refinedTotalCohomology`, `toRefinedTotal`
* `sheafifiedComplex`, `underlyingComplex`, `sheafificationUnit`
* `sectionsIntegerComplex`, `sectionsIntegerMap`, `totalCoefficientMap`, `sectionAugmentation`
-/

@[expose] public noncomputable section

set_option warningAsError true
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped DirectSum

universe u v w

namespace TopologicalSpace.OpenCover.FullCech

/-! ## The refinement system of total cohomology groups -/

/-- Two refinements with the same source and target induce the same map on total cohomology. -/
theorem homologyMap_refinementMap_eq {X : TopCat.{u}} {ι κ : Type u} {U : ι → Opens X}
    {V : κ → Opens X} (r s : TopologicalSpace.OpenCover.Refinement V U)
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) (n : ℤ) :
    HomologicalComplex.homologyMap (refinementMap r K) n =
      HomologicalComplex.homologyMap (refinementMap s K) n :=
  (refinementHomotopy r K s).homologyMap_eq n

/-- The total cohomology groups of the full Čech double complexes of the set-valued covers, as a
functor on the refinement preorder. -/
def cohomologySystem {X : TopCat.{u}} (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) (n : ℤ) :
    TopologicalSpace.OpenCover.SetOpenCover X ⥤ AddCommGrpCat.{u} where
  obj U := (totalComplex U.family K).homology n
  map f := HomologicalComplex.homologyMap
    (refinementMap (TopologicalSpace.OpenCover.SetOpenCover.refinementOfLE f.le) K) n
  map_id U := by
    rw [homologyMap_refinementMap_eq _ (TopologicalSpace.OpenCover.Refinement.refl U.family),
      refinementMap_id, HomologicalComplex.homologyMap_id]
  map_comp f g := by
    rw [← HomologicalComplex.homologyMap_comp, refinementMap_comp]
    exact homologyMap_refinementMap_eq _ _ K n

/-- The refined total cohomology: the colimit over the refinement preorder of the total
cohomology groups of the full Čech double complexes. -/
abbrev refinedTotalCohomology {X : TopCat.{u}} (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) (n : ℤ) : AddCommGrpCat.{u} :=
  colimit (cohomologySystem K n)

/-- The map from the total cohomology of one cover to the refined total cohomology. -/
def toRefinedTotal {X : TopCat.{u}} (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) (n : ℤ)
    (U : TopologicalSpace.OpenCover.SetOpenCover X) :
    (totalComplex U.family K).homology n ⟶ refinedTotalCohomology K n :=
  colimit.ι (cohomologySystem K n) U

/-! ## Sheafification and sections of complexes -/

/-- The degreewise sheafification of a complex of presheaves. -/
def sheafifiedComplex {X : TopCat.{u}} (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ :=
  ((TopCat.Sheaf.sheafification X).mapHomologicalComplex (ComplexShape.up ℤ)).obj K

/-- The underlying complex of presheaves of a complex of sheaves. -/
def underlyingComplex {X : TopCat.{u}} (K : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ) : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ :=
  ((TopCat.Sheaf.forget AddCommGrpCat.{u} X).mapHomologicalComplex (ComplexShape.up ℤ)).obj K

/-- The degreewise unit of sheafification, a morphism of complexes of presheaves. -/
def sheafificationUnit {X : TopCat.{u}} (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) :
    K ⟶ underlyingComplex (sheafifiedComplex K) where
  f n := CategoryTheory.toSheafify (Opens.grothendieckTopology X) (K.X n)
  comm' i j _ := (toSheafify_naturality (Opens.grothendieckTopology X) (K.d i j)).symm

/-- The components of the unit of sheafification. -/
theorem sheafificationUnit_component {X : TopCat.{u}} (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) (n : ℤ) :
    (sheafificationUnit K).f n = CategoryTheory.toSheafify (Opens.grothendieckTopology X) (K.X n) :=
  rfl

/-- The complex of sections over an open of a complex of sheaves. -/
def sectionsIntegerComplex {X : TopCat.{u}} (J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ) (V : Opens X) :
    CochainComplex AddCommGrpCat.{u} ℤ :=
  { X := fun n => (J.X n).obj.obj (op V)
    d := fun i j => (J.d i j).hom.app (op V)
    shape := fun i j hij => congrArg (fun f => f.hom.app (op V)) (J.shape i j hij)
    d_comp_d' := fun i j k _ _ => congrArg (fun f => f.hom.app (op V)) (J.d_comp_d i j k) }

/-- The morphism of section complexes induced by a morphism of complexes of sheaves. -/
def sectionsIntegerMap {X : TopCat.{u}} {J J' : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ} (g : J ⟶ J') (V : Opens X) :
    sectionsIntegerComplex J V ⟶ sectionsIntegerComplex J' V :=
  { f := fun n => (g.f n).hom.app (op V)
    comm' := fun i j _ => congrArg (fun f => f.hom.app (op V)) (g.comm i j) }

/-! ## Change of coefficients on total complexes -/

/-- Change of coefficients commutes with the transport of cochains along an equality of
degrees. -/
private theorem coefficientMap_degreeCast {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)
    {K L : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ} (g : K ⟶ L) (a : ℕ)
    {i j : ℤ} (h : i = j) (z : cochains U (K.X i) a) :
    coefficientMap U (g.f j) a (degreeCast U K a h z) =
      degreeCast U L a h (coefficientMap U (g.f i) a z) := by
  subst h
  rfl

/-- The degree-`n` component of the change of coefficients of total complexes. -/
def totalCoefficient {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)
    {K L : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ} (g : K ⟶ L) (n : ℤ) :
    totalTerm U K n →+ totalTerm U L n :=
  DirectSum.toAddMonoid fun a =>
    (DirectSum.of (fun i : ℕ => cochains U (L.X (n - i)) i) a).comp
      (coefficientMap U (g.f (n - a)) a)

/-- Change of coefficients commutes with the total differential. -/
theorem totalCoefficient_totalDifferential {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)
    {K L : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ} (g : K ⟶ L) (n : ℤ) :
    (totalCoefficient U g (n + 1)).comp (totalDifferential U K n) =
      (totalDifferential U L n).comp (totalCoefficient U g n) := by
  apply DirectSum.addHom_ext'
  intro a
  refine AddMonoidHom.ext fun z => ?_
  simp only [AddMonoidHom.comp_apply, totalDifferential, totalCoefficient,
    DirectSum.toAddMonoid_of]
  change totalCoefficient U g (n + 1) (totalComponent U K n a z) =
    totalComponent U L n a (coefficientMap U (g.f (n - a)) a z)
  simp only [totalComponent, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_add, map_zsmul,
    totalCoefficient, DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply]
  rw [coefficientMap_degreeCast, coefficientMap_differential, ← coefficientMap_comp,
    ← coefficientMap_comp, g.comm]

/-- The morphism of total complexes induced by a morphism of complexes of presheaves. -/
def totalCoefficientMap {X : TopCat.{u}} {K L : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ} (g : K ⟶ L)
    (U : TopologicalSpace.OpenCover.SetOpenCover X) : totalComplex U.family K ⟶ totalComplex U.family L :=
  CochainComplex.ofHom (fun n => AddCommGrpCat.ofHom (totalCoefficient U.family g n)) (fun n => by
    rw [totalComplex_d, totalComplex_d]
    apply AddCommGrpCat.hom_ext
    exact (totalCoefficient_totalDifferential U.family g n).symm)

/-- The change of coefficients of total complexes acts by change of coefficients on every
summand. -/
theorem totalCoefficientMap_component {X : TopCat.{u}} {K L : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ} (g : K ⟶ L)
    (U : TopologicalSpace.OpenCover.SetOpenCover X) (n : ℤ) (a : ℕ)
    (z : cochains U.family (K.X (n - a)) a) :
    (totalCoefficientMap g U).f n (DirectSum.of (fun i : ℕ => cochains U.family (K.X (n - i)) i) a z) =
      DirectSum.of (fun i : ℕ => cochains U.family (L.X (n - i)) i) a
        (coefficientMap U.family (g.f (n - a)) a z) := by
  change totalCoefficient U.family g n
    (DirectSum.of (fun i : ℕ => cochains U.family (K.X (n - i)) i) a z) = _
  rw [totalCoefficient, DirectSum.toAddMonoid_of]
  rfl

/-! ## The augmentation of the total complex of a complex of sheaves -/

/-- The restrictions of a global section to the members of a cover, as a Čech `0`-cochain. -/
def sectionRestriction {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)
    (F : TopCat.Presheaf AddCommGrpCat.{u} X) : F.obj (op ⊤) →+ cochains U F 0 where
  toFun x i := F.map (homOfLE (show IndexTuple.intersection U i ≤ ⊤ from le_top)).op x
  map_zero' := by
    funext i
    exact map_zero _
  map_add' x y := by
    funext i
    exact map_add _ _ _

/-- The Čech differential of the restrictions of a global section vanishes. -/
theorem differential_sectionRestriction {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)
    (F : TopCat.Presheaf AddCommGrpCat.{u} X) (x : F.obj (op ⊤)) :
    differential U F 0 (sectionRestriction U F x) = 0 := by
  funext i
  have key : ∀ k : Fin 2, F.map (IndexTuple.faceHom U i k).op
      (sectionRestriction U F x (IndexTuple.face i k)) =
        F.map (homOfLE (le_top : IndexTuple.intersection U i ≤ ⊤)).op x := fun k => by
    change F.map (IndexTuple.faceHom U i k).op (F.map _ x) = _
    rw [← ConcreteCategory.comp_apply, ← F.map_comp, ← op_comp]
    exact congrArg (fun f : IndexTuple.intersection U i ⟶ ⊤ => F.map f.op x) (Subsingleton.elim _ _)
  rw [differential_apply]
  simp only [key]
  simp

/-- Restriction of global sections commutes with a morphism of presheaves. -/
theorem coefficientMap_sectionRestriction {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)
    {F G : TopCat.Presheaf AddCommGrpCat.{u} X} (η : F ⟶ G) (x : F.obj (op ⊤)) :
    coefficientMap U η 0 (sectionRestriction U F x) = sectionRestriction U G (η.app (op ⊤) x) := by
  funext i
  exact η.naturality_apply _ x

/-- Change of coefficients along a differential of the complex, with its target degree
transported along an equality of degrees. -/
private theorem coefficientMap_d_degreeCast_right {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) (a : ℕ) (i : ℤ) {j j' : ℤ}
    (h : j = j') (z : cochains U (K.X i) a) :
    coefficientMap U (K.d i j') a z = degreeCast U K a h (coefficientMap U (K.d i j) a z) := by
  subst h
  rfl

/-- The total differential of a Čech `0`-cocycle placed in Čech degree zero is the differential of
the complex applied to it. -/
theorem totalDifferential_of_zero {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) (n m : ℤ)
    (h : m = n - (0 : ℕ)) (h' : m + 1 = n + 1 - (0 : ℕ)) (c : cochains U (K.X m) 0)
    (hc : differential U (K.X m) 0 c = 0) :
    totalDifferential U K n
        (DirectSum.of (fun i : ℕ => cochains U (K.X (n - i)) i) 0 (degreeCast U K 0 h c)) =
      DirectSum.of (fun i : ℕ => cochains U (K.X (n + 1 - i)) i) 0
        (degreeCast U K 0 h' (coefficientMap U (K.d m (m + 1)) 0 c)) := by
  subst h
  rw [totalDifferential, DirectSum.toAddMonoid_of]
  change DirectSum.of (fun i : ℕ => cochains U (K.X (n + 1 - i)) i) (0 + 1)
      (degreeCast U K (0 + 1) _ (differential U (K.X (n - (0 : ℕ))) 0 c)) +
    (-1 : ℤ) ^ (0 : ℕ) • DirectSum.of (fun i : ℕ => cochains U (K.X (n + 1 - i)) i) 0
      (coefficientMap U (K.d (n - (0 : ℕ)) (n + 1 - (0 : ℕ))) 0 c) = _
  rw [hc, map_zero, map_zero, zero_add, pow_zero, one_smul,
    coefficientMap_d_degreeCast_right U K 0 (n - (0 : ℕ)) h']

/-- The degree-`n` component of the augmentation `Γ(X, J) → Tot C(𝒰, J)`. -/
def augmentationComponent {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)
    (J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ) (n : ℤ) :
    (J.X n).obj.obj (op ⊤) →+ totalTerm U (underlyingComplex J) n :=
  (DirectSum.of (fun i : ℕ => cochains U ((underlyingComplex J).X (n - i)) i) 0).comp
    ((degreeCast U (underlyingComplex J) 0 (sub_zero n).symm).toAddMonoidHom.comp
      (sectionRestriction U (J.X n).obj))

/-- The augmentation commutes with the differentials. -/
theorem augmentationComponent_differential {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)
    (J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ) (n : ℤ) (x : (J.X n).obj.obj (op ⊤)) :
    totalDifferential U (underlyingComplex J) n (augmentationComponent U J n x) =
      augmentationComponent U J (n + 1) ((J.d n (n + 1)).hom.app (op ⊤) x) := by
  refine (totalDifferential_of_zero U (underlyingComplex J) n n (sub_zero n).symm
    (sub_zero (n + 1)).symm (sectionRestriction U (J.X n).obj x)
    (differential_sectionRestriction U _ x)).trans ?_
  exact congrArg (fun c => DirectSum.of (fun i : ℕ => cochains U ((underlyingComplex J).X (n + 1 - i)) i)
    0 (degreeCast U (underlyingComplex J) 0 (sub_zero (n + 1)).symm c))
    (coefficientMap_sectionRestriction U ((underlyingComplex J).d n (n + 1)) x)

/-- The augmentation `Γ(X, J) → Tot C(𝒰, J)` of the total complex of a complex of sheaves: a
global section goes to its restrictions to the members of the cover, in Čech degree zero. -/
def sectionAugmentation {X : TopCat.{u}} (J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ) (U : TopologicalSpace.OpenCover.SetOpenCover X) :
    sectionsIntegerComplex J ⊤ ⟶ totalComplex U.family (underlyingComplex J) where
  f n := AddCommGrpCat.ofHom (augmentationComponent U.family J n)
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    rw [totalComplex_d]
    apply AddCommGrpCat.hom_ext
    refine AddMonoidHom.ext fun x => ?_
    change totalDifferential U.family _ i (augmentationComponent U.family J i x) =
      augmentationComponent U.family J (i + 1) ((J.d i (i + 1)).hom.app (op ⊤) x)
    exact augmentationComponent_differential U.family J i x

/-- Transport along an equality of degrees is a cast. -/
private theorem degreeCast_eq_cast {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) (a : ℕ) {i j : ℤ} (h : i = j)
    (z : cochains U (K.X i) a) :
    degreeCast U K a h z = cast (congrArg (fun j => cochains U (K.X j) a) h) z := by
  subst h
  rfl

/-- The augmentation places the restrictions of a global section in Čech degree zero. -/
theorem sectionAugmentation_component {X : TopCat.{u}} (J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ)
    (U : TopologicalSpace.OpenCover.SetOpenCover X) (n : ℤ)
    (x : (J.X n).obj.obj (op ⊤)) :
    (sectionAugmentation J U).f n x =
      DirectSum.of (fun i : ℕ => cochains U.family ((underlyingComplex J).X (n - i)) i) 0
        (cast ((congrArg (fun b : ℤ => cochains U.family ((underlyingComplex J).X b) 0) (sub_zero n)).symm)
          (fun i : Fin 1 → U.Index => (J.X n).obj.map
            (homOfLE (show TopologicalSpace.OpenCover.IndexTuple.intersection U.family i ≤ ⊤ from le_top)).op x)) := by
  change augmentationComponent U.family J n x = _
  exact congrArg (DirectSum.of _ 0) (degreeCast_eq_cast U.family (underlyingComplex J) 0
    (sub_zero n).symm (sectionRestriction U.family (J.X n).obj x))

end TopologicalSpace.OpenCover.FullCech
