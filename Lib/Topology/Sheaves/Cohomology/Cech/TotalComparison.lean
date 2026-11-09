/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Algebra.Homology.HomologicalComplex.CycleLift
public import Lib.Topology.Sheaves.Cohomology.Cech.DirectedSystem
public import Lib.Topology.Sheaves.Cohomology.Cech.FlasqueAcyclic
public import Lib.Topology.Sheaves.Cohomology.Cech.FullNerve
public import Lib.Topology.Sheaves.Cohomology.Cech.FullNormalization
public import Lib.Topology.Sheaves.Cohomology.FlasqueAcyclic
public import Lib.Topology.Sheaves.LocalExactness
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

## Main results

* `sectionAugmentation_isIso`: for a complex of injective sheaves the augmentation induces
  isomorphisms on cohomology, since the rows of the full Čech double complex of flasque sheaves
  are exact with kernel the global sections in Čech degree zero.
* `cone_locally_exact`: for a quasi-isomorphism `g : K^sh → J` the mapping cone of `g ∘ η_K` is
  locally exact on sections.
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

/-! ## The augmentation induces isomorphisms on cohomology -/

/-- Every positive-degree full Čech cocycle of a set-valued cover with values in a flasque sheaf
is a coboundary. -/
theorem exists_differential_eq_of_isFlasque {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    [F.IsFlasque] (U : TopologicalSpace.OpenCover.SetOpenCover X) (m : ℕ)
    (c : cochains U.family F.obj (m + 1)) (hc : differential U.family F.obj (m + 1) c = 0) :
    ∃ y : cochains U.family F.obj m, differential U.family F.obj m y = c := by
  have hord : OrderedCech.differential F.presheaf U.family (m + 1)
      (Limits.Pi.lift (evaluate F.obj U (m + 1)) c) = 0 := by
    have h := ConcreteCategory.congr_hom (evaluate_differential F.obj U (m + 1)) c
    refine h.trans ?_
    change Limits.Pi.lift (evaluate F.obj U (m + 1 + 1)) (differential U.family F.obj (m + 1) c) = 0
    rw [hc, map_zero]
  obtain ⟨b, hb⟩ := OrderedCech.cocycle_boundary_of_isFlasque F U.family U.isOpenCover m _ hord
  refine ⟨alternationHomotopy U.family F.obj m c + fromOrderedDegree F.obj U m b, ?_⟩
  have hspec := alternationHomotopy_spec U.family F.obj m c
  rw [hc, map_zero, zero_add] at hspec
  have halt : alternation U.family F.obj (m + 1) c =
      fromOrderedDegree F.obj U (m + 1) (Limits.Pi.lift (evaluate F.obj U (m + 1)) c) :=
    (ConcreteCategory.congr_hom (toOrdered_fromOrdered_f F.obj U (m + 1)) c).symm
  have hfrom : differential U.family F.obj m (fromOrderedDegree F.obj U m b) =
      fromOrderedDegree F.obj U (m + 1) (OrderedCech.differential F.presheaf U.family m b) :=
    ConcreteCategory.congr_hom (fromOrderedDegree_differential F.obj U m) b
  rw [map_add, hspec, hfrom, hb, ← halt]
  abel

/-- The value of a cochain on a tuple, restricted along any inclusion, depends only on the tuple. -/
private theorem map_apply_congr' {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)
    (P : TopCat.Presheaf AddCommGrpCat.{u} X)
    {a : ℕ} (z : cochains U P a) {A : Opens X} {τ τ' : Fin (a + 1) → ι} (h : τ = τ')
    (f : A ⟶ IndexTuple.intersection U τ) (g : A ⟶ IndexTuple.intersection U τ') :
    P.map f.op (z τ) = P.map g.op (z τ') := by
  subst h
  rw [Subsingleton.elim f g]

/-- Two successive restrictions of a presheaf agree with any restriction along the composite. -/
private theorem map_map_apply' {X : TopCat.{u}} (P : TopCat.Presheaf AddCommGrpCat.{u} X)
    {A B C : Opens X} (f : A ⟶ B) (g : B ⟶ C) (h : A ⟶ C) (x : P.obj (op C)) :
    P.map f.op (P.map g.op x) = P.map h.op x := by
  rw [← ConcreteCategory.comp_apply, ← P.map_comp, ← op_comp, Subsingleton.elim (f ≫ g) h]

/-- A member of a family of opens lies in the intersection of the constant tuple at it. -/
private theorem le_intersection_const {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X) {a : ℕ}
    (i : ι) : U i ≤ IndexTuple.intersection U (fun _ : Fin (a + 1) => i) :=
  le_iInf fun _ => le_rfl

/-- The intersection of a one-element tuple lies in its member. -/
private theorem intersection_le_zero {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)
    (f : Fin 1 → ι) : IndexTuple.intersection U f ≤ U (f 0) :=
  iInf_le _ 0

/-- A global section of a sheaf whose restrictions to the members of a cover vanish is zero. -/
theorem sectionRestriction_injective {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (U : TopologicalSpace.OpenCover.SetOpenCover X) :
    Function.Injective (sectionRestriction U.family F.obj) := by
  intro s t hst
  apply F.eq_of_locally_eq' U.family ⊤ (fun _ => homOfLE le_top)
    (by rw [U.isOpenCover.iSup_eq_top])
  intro i
  have hi := congrArg (fun c : cochains U.family F.obj 0 =>
    F.obj.map (homOfLE (le_intersection_const U.family (a := 0) i)).op (c fun _ => i)) hst
  simp only [sectionRestriction, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hi
  rwa [map_map_apply', map_map_apply' (h := homOfLE le_top)] at hi

/-- Every full Čech `0`-cocycle with values in a sheaf is the family of restrictions of a global
section. -/
theorem exists_sectionRestriction_eq {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (U : TopologicalSpace.OpenCover.SetOpenCover X) (c : cochains U.family F.obj 0)
    (hc : differential U.family F.obj 0 c = 0) :
    ∃ x : F.obj.obj (op ⊤), sectionRestriction U.family F.obj x = c := by
  let s : ∀ i : U.Index, F.obj.obj (op (U.family i)) := fun i =>
    F.obj.map (homOfLE (le_intersection_const U.family (a := 0) i)).op (c fun _ => i)
  have hcompat : TopCat.Presheaf.IsCompatible F.obj U.family s := by
    intro i j
    let g : Fin 2 → U.Index := ![i, j]
    have hle : U.family i ⊓ U.family j ≤ IndexTuple.intersection U.family g := by
      refine le_iInf fun k => ?_
      fin_cases k
      · exact inf_le_left
      · exact inf_le_right
    have h := congrArg (F.obj.map (homOfLE hle).op) (congrFun hc g)
    rw [differential_apply, Pi.zero_apply, map_zero, map_sum, Fin.sum_univ_two] at h
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, map_neg] at h
    rw [← sub_eq_add_neg, sub_eq_zero] at h
    have hface0 : IndexTuple.face g 0 = fun _ => j := by
      funext k
      fin_cases k
      rfl
    have hface1 : IndexTuple.face g 1 = fun _ => i := by
      funext k
      fin_cases k
      rfl
    change F.obj.map _ (F.obj.map _ _) = F.obj.map _ (F.obj.map _ _)
    rw [map_map_apply' (h := homOfLE ((inf_le_left).trans
        (le_intersection_const U.family (a := 0) i))),
      map_map_apply' (h := homOfLE ((inf_le_right).trans
        (le_intersection_const U.family (a := 0) j))),
      map_apply_congr' U.family F.obj c hface1.symm _
        (homOfLE hle ≫ IndexTuple.faceHom U.family g 1),
      map_apply_congr' U.family F.obj c hface0.symm _
        (homOfLE hle ≫ IndexTuple.faceHom U.family g 0),
      op_comp, op_comp, F.obj.map_comp, F.obj.map_comp, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply]
    exact h.symm
  obtain ⟨x, hx, _⟩ := F.existsUnique_gluing' U.family ⊤ (fun _ => homOfLE le_top)
    (by rw [U.isOpenCover.iSup_eq_top]) s hcompat
  refine ⟨x, funext fun f => ?_⟩
  have hf : f = fun _ => f 0 := funext fun k => congrArg f (Subsingleton.elim (α := Fin 1) k 0)
  change F.obj.map (homOfLE le_top).op x = c f
  rw [← map_map_apply' F.obj (homOfLE (intersection_le_zero U.family f)) (homOfLE le_top), hx]
  change F.obj.map _ (F.obj.map _ _) = _
  rw [map_map_apply' (h := homOfLE (le_of_eq (congrArg (IndexTuple.intersection U.family) hf)))]
  rw [map_apply_congr' U.family F.obj c hf.symm _ (𝟙 _), op_id, F.obj.map_id]
  rfl

/-- Two successive transports along equalities of degrees compose to a transport. -/
private theorem degreeCast_degreeCast {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) (a : ℕ) {i j k : ℤ}
    (h : i = j) (h' : j = k) (h'' : i = k) (z : cochains U (K.X i) a) :
    degreeCast U K a h' (degreeCast U K a h z) = degreeCast U K a h'' z := by
  subst h h'
  rfl

/-- Transport along a reflexive equality of degrees is the identity. -/
private theorem degreeCast_rfl {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) (a : ℕ) {i : ℤ}
    (h : i = i) (z : cochains U (K.X i) a) : degreeCast U K a h z = z :=
  rfl

/-- The Čech differential commutes with transport along an equality of degrees. -/
private theorem differential_degreeCast' {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) (a : ℕ) {i j : ℤ} (h : i = j)
    (z : cochains U (K.X i) a) :
    differential U (K.X j) a (degreeCast U K a h z) =
      degreeCast U K (a + 1) h (differential U (K.X i) a z) := by
  subst h
  rfl

/-- Change of coefficients along a differential of the complex commutes with transport along
equalities of degrees. -/
private theorem coefficientMap_d_degreeCast' {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) (a : ℕ)
    {i i' j j' : ℤ} (h : i = j) (h' : i' = j') (z : cochains U (K.X i) a) :
    coefficientMap U (K.d j j') a (degreeCast U K a h z) =
      degreeCast U K a h' (coefficientMap U (K.d i i') a z) := by
  subst h h'
  rfl

/-- The total differential on a summand of Čech degree `b`, with the Čech differential transported
along an equality of degrees. -/
private theorem totalDifferential_of_apply {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) (n : ℤ) (b : ℕ)
    (z : cochains U (K.X (n - b)) b) :
    totalDifferential U K n (DirectSum.of (fun i : ℕ => cochains U (K.X (n - i)) i) b z) =
      DirectSum.of (fun i : ℕ => cochains U (K.X (n + 1 - i)) i) (b + 1)
        (degreeCast U K (b + 1) (by omega) (differential U (K.X (n - b)) b z)) +
      (-1 : ℤ) ^ b • DirectSum.of (fun i : ℕ => cochains U (K.X (n + 1 - i)) i) b
        (coefficientMap U (K.d (n - b) (n + 1 - b)) b z) := by
  rw [totalDifferential, DirectSum.toAddMonoid_of]
  rfl

/-- Integer multiples in a direct sum are computed componentwise. -/
private theorem zsmul_apply' {β : ℕ → Type u} [∀ i, AddCommGroup (β i)] (k : ℤ)
    (z : ⨁ i, β i) (a : ℕ) : (k • z) a = k • z a :=
  map_zsmul (DFinsupp.evalAddMonoidHom a) k z

/-- The Čech-degree-zero component of the total differential is the differential of the complex
applied to the Čech-degree-zero component. -/
theorem totalDifferential_apply_zero {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) (n : ℤ) (z : totalTerm U K n) :
    totalDifferential U K n z 0 =
      coefficientMap U (K.d (n - (0 : ℕ)) (n + 1 - (0 : ℕ))) 0 (z 0) := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | of b v =>
    rw [totalDifferential_of_apply, DirectSum.add_apply,
      zsmul_apply',
      DirectSum.of_eq_of_ne _ _ _ (by omega), zero_add]
    rcases b with _ | b
    · rw [DirectSum.of_eq_same, DirectSum.of_eq_same, pow_zero, one_smul]
    · rw [DirectSum.of_eq_of_ne _ _ _ (by omega),
        DirectSum.of_eq_of_ne _ _ _ (by omega), smul_zero, map_zero]
  | add x y hx hy =>
    rw [map_add, DirectSum.add_apply, hx, hy, DirectSum.add_apply, map_add]


/-- The component in Čech degree `a + 1` of the total differential: the transported Čech
differential of the component in Čech degree `a` plus `(-1)^(a + 1)` times the differential of the
complex applied to the component in Čech degree `a + 1`. -/
theorem totalDifferential_apply_succ {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) (n : ℤ) (z : totalTerm U K n)
    (a : ℕ) :
    totalDifferential U K n z (a + 1) =
      degreeCast U K (a + 1) (by omega) (differential U (K.X (n - a)) a (z a)) +
      (-1 : ℤ) ^ (a + 1) • coefficientMap U (K.d (n - ((a + 1 : ℕ) : ℤ))
        (n + 1 - ((a + 1 : ℕ) : ℤ))) (a + 1) (z (a + 1)) := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | of b v =>
    rw [totalDifferential_of_apply, DirectSum.add_apply, zsmul_apply']
    obtain rfl | hba := eq_or_ne b a
    · rw [DirectSum.of_eq_same, DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ (by omega),
        DirectSum.of_eq_of_ne _ _ _ (by omega), map_zero, smul_zero, smul_zero, add_zero]
    obtain rfl | hba' := eq_or_ne b (a + 1)
    · rw [DirectSum.of_eq_of_ne _ _ _ (by omega), DirectSum.of_eq_same,
        DirectSum.of_eq_of_ne _ _ _ (by omega), DirectSum.of_eq_same, map_zero, map_zero,
        zero_add]
    · rw [DirectSum.of_eq_of_ne _ _ _ (by omega), DirectSum.of_eq_of_ne _ _ _ (by omega),
        DirectSum.of_eq_of_ne _ _ _ (by omega), DirectSum.of_eq_of_ne _ _ _ (by omega),
        map_zero, map_zero, map_zero, smul_zero, smul_zero, add_zero]
  | add x y hx hy =>
    rw [map_add, DirectSum.add_apply, hx, hy, DirectSum.add_apply, DirectSum.add_apply, map_add,
      map_add, map_add, smul_add]
    abel

/-- If the component in Čech degree `a + 1` of a total cochain vanishes, the component in Čech
degree `a + 1` of its total differential is the transported Čech differential of the component in
Čech degree `a`; in particular, if the latter vanishes, so does that Čech differential. -/
private theorem differential_eq_zero_of_totalDifferential {X : TopCat.{u}} {ι : Type u}
    (U : ι → Opens X) (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) (n : ℤ)
    (z : totalTerm U K n) (a : ℕ) (h1 : z (a + 1) = 0)
    (h2 : totalDifferential U K n z (a + 1) = 0) :
    differential U (K.X (n - a)) a (z a) = 0 := by
  rw [totalDifferential_apply_succ, h1, map_zero, smul_zero, add_zero] at h2
  exact (AddEquiv.map_eq_zero_iff _).mp h2

/-- Subtracting the total differential of a Čech primitive of the top component lowers the top
Čech degree of a total cochain. -/
private theorem sub_totalDifferential_apply {X : TopCat.{u}} {ι : Type u}
    (U : ι → Opens X) (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) (n : ℤ)
    (m : ℕ) (z : totalTerm U K (n + 1)) (hz : ∀ a, m + 1 < a → z a = 0)
    (y : cochains U (K.X (n + 1 - ((m + 1 : ℕ) : ℤ))) m)
    (hy : differential U (K.X (n + 1 - ((m + 1 : ℕ) : ℤ))) m y = z (m + 1)) (a : ℕ)
    (ha : m < a) :
    (z - totalDifferential U K n (DirectSum.of (fun i : ℕ => cochains U (K.X (n - i)) i) m
      (degreeCast U K m (show n + 1 - ((m + 1 : ℕ) : ℤ) = n - (m : ℤ) by omega) y))) a = 0 := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  rw [DirectSum.sub_apply, totalDifferential_apply_succ,
    DirectSum.of_eq_of_ne m (b + 1) _ (by omega), map_zero, smul_zero, add_zero]
  obtain rfl | hbm := eq_or_ne b m
  · rw [DirectSum.of_eq_same, differential_degreeCast', degreeCast_degreeCast _ _ _ _ _ rfl,
      degreeCast_rfl, hy, sub_self]
  · rw [DirectSum.of_eq_of_ne _ _ _ hbm, map_zero, map_zero, hz _ (by omega), sub_self]

/-- The component in Čech degree zero of the augmentation. -/
private theorem augmentationComponent_apply_zero {X : TopCat.{u}} {ι : Type u}
    (U : ι → Opens X) (J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ) (n : ℤ)
    (x : (J.X n).obj.obj (op ⊤)) :
    augmentationComponent U J n x 0 =
      degreeCast U (underlyingComplex J) 0 (sub_zero n).symm (sectionRestriction U (J.X n).obj x) :=
  DirectSum.of_eq_same _ _

/-- The components in positive Čech degree of the augmentation vanish. -/
private theorem augmentationComponent_apply_succ {X : TopCat.{u}} {ι : Type u}
    (U : ι → Opens X) (J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ) (n : ℤ)
    (x : (J.X n).obj.obj (op ⊤)) (a : ℕ) :
    augmentationComponent U J n x (a + 1) = 0 :=
  DirectSum.of_eq_of_ne _ _ _ (by omega)

/-- A total cochain has a top Čech degree. -/
private theorem exists_bound_totalTerm {X : TopCat.{u}} {ι : Type u}
    (U : ι → Opens X) (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) (n : ℤ)
    (z : totalTerm U K n) : ∃ m : ℕ, ∀ a, m < a → z a = 0 := by
  classical
  refine ⟨z.support.sup id, fun a ha => ?_⟩
  by_contra h
  have := Finset.le_sup (f := id) (DFinsupp.mem_support_iff.mpr h)
  exact absurd ha (not_lt.mpr this)

/-- Every total cocycle of the full Čech double complex of a complex of injective sheaves is the
augmentation of a cocycle of global sections plus a total coboundary. -/
theorem exists_augmentation_add_totalDifferential {X : TopCat.{u}}
    (J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ)
    (hinjective : ∀ n, Injective (J.X n)) (U : TopologicalSpace.OpenCover.SetOpenCover X) (n : ℤ)
    (z : totalTerm U.family (underlyingComplex J) (n + 1))
    (hz : totalDifferential U.family (underlyingComplex J) (n + 1) z = 0) :
    ∃ x : (J.X (n + 1)).obj.obj (op ⊤), (J.d (n + 1) (n + 1 + 1)).hom.app (op ⊤) x = 0 ∧
      ∃ w : totalTerm U.family (underlyingComplex J) n,
        augmentationComponent U.family J (n + 1) x +
          totalDifferential U.family (underlyingComplex J) n w = z := by
  let K := underlyingComplex J
  suffices H : ∀ m : ℕ, ∀ z : totalTerm U.family K (n + 1),
      totalDifferential U.family K (n + 1) z = 0 → (∀ a, m < a → z a = 0) →
      ∃ x : (J.X (n + 1)).obj.obj (op ⊤), (J.d (n + 1) (n + 1 + 1)).hom.app (op ⊤) x = 0 ∧
        ∃ w : totalTerm U.family K n,
          augmentationComponent U.family J (n + 1) x + totalDifferential U.family K n w = z by
    obtain ⟨m, hm⟩ := exists_bound_totalTerm U.family K (n + 1) z
    exact H m z hz hm
  intro m
  induction m with
  | zero =>
    intro z hz hsupp
    have hδ := differential_eq_zero_of_totalDifferential U.family K (n + 1) z 0
      (hsupp 1 (by omega)) (by rw [hz]; rfl)
    have h0 : n + 1 - ((0 : ℕ) : ℤ) = n + 1 := by omega
    let c := degreeCast U.family K 0 h0 (z 0)
    have hc : differential U.family (K.X (n + 1)) 0 c = 0 := by
      change differential U.family (K.X (n + 1)) 0 (degreeCast U.family K 0 h0 (z 0)) = 0
      rw [differential_degreeCast', hδ, map_zero]
    obtain ⟨x, hx⟩ := exists_sectionRestriction_eq (J.X (n + 1)) U c hc
    replace hx : sectionRestriction U.family (K.X (n + 1)) x = c := hx
    refine ⟨x, ?_, 0, ?_⟩
    · apply sectionRestriction_injective (J.X (n + 1 + 1)) U
      rw [map_zero]
      have hD0 : totalDifferential U.family K (n + 1) z 0 = 0 := by rw [hz]; rfl
      rw [totalDifferential_apply_zero] at hD0
      have e := coefficientMap_sectionRestriction U.family (K.d (n + 1) (n + 1 + 1)) x
      change sectionRestriction U.family (K.X (n + 1 + 1))
        ((K.d (n + 1) (n + 1 + 1)).app (op ⊤) x) = 0
      rw [← e]
      rw [hx, coefficientMap_d_degreeCast' U.family K 0 h0
        (show n + 1 + 1 - ((0 : ℕ) : ℤ) = n + 1 + 1 by omega), hD0, map_zero]
    · rw [map_zero, add_zero]
      refine DFinsupp.ext fun a => ?_
      rcases a with _ | a
      · rw [augmentationComponent_apply_zero]
        change degreeCast U.family K 0 _ (sectionRestriction U.family (K.X (n + 1)) x) = z 0
        rw [hx, degreeCast_degreeCast _ _ _ _ _ rfl, degreeCast_rfl]
      · rw [augmentationComponent_apply_succ, hsupp _ (by omega)]
  | succ m ih =>
    intro z hz hsupp
    have hδ := differential_eq_zero_of_totalDifferential U.family K (n + 1) z (m + 1)
      (hsupp _ (by omega)) (by rw [hz]; rfl)
    have := hinjective (n + 1 - ((m + 1 : ℕ) : ℤ))
    have := TopCat.Sheaf.IsFlasque.of_injective (J.X (n + 1 - ((m + 1 : ℕ) : ℤ)))
    obtain ⟨y, hy⟩ := exists_differential_eq_of_isFlasque (J.X (n + 1 - ((m + 1 : ℕ) : ℤ))) U m
      (z (m + 1)) hδ
    let v := DirectSum.of (fun i : ℕ => cochains U.family (K.X (n - i)) i) m
      (degreeCast U.family K m (show n + 1 - ((m + 1 : ℕ) : ℤ) = n - (m : ℤ) by omega) y)
    have hv := sub_totalDifferential_apply U.family K n m z hsupp y hy
    obtain ⟨x, hx, w, hw⟩ := ih (z - totalDifferential U.family K n v) (by
      rw [map_sub, hz, zero_sub, neg_eq_zero]
      exact congrArg (fun φ => φ v) (totalDifferential_totalDifferential U.family K n)) hv
    refine ⟨x, hx, w + v, ?_⟩
    rw [map_add, ← add_assoc, hw, sub_add_cancel]

/-- A cocycle of global sections of a complex of injective sheaves whose augmentation is a total
coboundary is a coboundary. -/
theorem exists_eq_of_augmentation_eq_totalDifferential {X : TopCat.{u}}
    (J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ)
    (hinjective : ∀ n, Injective (J.X n)) (U : TopologicalSpace.OpenCover.SetOpenCover X) (p : ℤ)
    (x : (J.X (p + 1 + 1)).obj.obj (op ⊤)) (w : totalTerm U.family (underlyingComplex J) (p + 1))
    (hw : totalDifferential U.family (underlyingComplex J) (p + 1) w =
      augmentationComponent U.family J (p + 1 + 1) x) :
    ∃ y : (J.X (p + 1)).obj.obj (op ⊤), (J.d (p + 1) (p + 1 + 1)).hom.app (op ⊤) y = x := by
  let K := underlyingComplex J
  suffices H : ∀ m : ℕ, ∀ w : totalTerm U.family K (p + 1), (∀ a, m < a → w a = 0) →
      totalDifferential U.family K (p + 1) w = augmentationComponent U.family J (p + 1 + 1) x →
      ∃ y : (J.X (p + 1)).obj.obj (op ⊤), (J.d (p + 1) (p + 1 + 1)).hom.app (op ⊤) y = x by
    obtain ⟨m, hm⟩ := exists_bound_totalTerm U.family K (p + 1) w
    exact H m w hm hw
  intro m
  induction m with
  | zero =>
    intro w hsupp hw
    have hδ := differential_eq_zero_of_totalDifferential U.family K (p + 1) w 0
      (hsupp 1 (by omega)) (by rw [hw]; exact augmentationComponent_apply_succ _ _ _ _ 0)
    have h0 : p + 1 - ((0 : ℕ) : ℤ) = p + 1 := by omega
    let c := degreeCast U.family K 0 h0 (w 0)
    have hc : differential U.family (K.X (p + 1)) 0 c = 0 := by
      change differential U.family (K.X (p + 1)) 0 (degreeCast U.family K 0 h0 (w 0)) = 0
      rw [differential_degreeCast', hδ, map_zero]
    obtain ⟨y, hy⟩ := exists_sectionRestriction_eq (J.X (p + 1)) U c hc
    replace hy : sectionRestriction U.family (K.X (p + 1)) y = c := hy
    refine ⟨y, ?_⟩
    apply sectionRestriction_injective (J.X (p + 1 + 1)) U
    have hD0 : totalDifferential U.family K (p + 1) w 0 =
        augmentationComponent U.family J (p + 1 + 1) x 0 := by rw [hw]
    rw [totalDifferential_apply_zero, augmentationComponent_apply_zero] at hD0
    have e := coefficientMap_sectionRestriction U.family (K.d (p + 1) (p + 1 + 1)) y
    change sectionRestriction U.family (K.X (p + 1 + 1)) ((K.d (p + 1) (p + 1 + 1)).app (op ⊤) y) =
      sectionRestriction U.family (K.X (p + 1 + 1)) x
    rw [← e]
    rw [hy, coefficientMap_d_degreeCast' U.family K 0 h0
      (show p + 1 + 1 - ((0 : ℕ) : ℤ) = p + 1 + 1 by omega), hD0]
    exact degreeCast_degreeCast U.family K 0 _ _ rfl _
  | succ m ih =>
    intro w hsupp hw
    have hδ := differential_eq_zero_of_totalDifferential U.family K (p + 1) w (m + 1)
      (hsupp _ (by omega)) (by rw [hw]; exact augmentationComponent_apply_succ _ _ _ _ _)
    have := hinjective (p + 1 - ((m + 1 : ℕ) : ℤ))
    have := TopCat.Sheaf.IsFlasque.of_injective (J.X (p + 1 - ((m + 1 : ℕ) : ℤ)))
    obtain ⟨y, hy⟩ := exists_differential_eq_of_isFlasque (J.X (p + 1 - ((m + 1 : ℕ) : ℤ))) U m
      (w (m + 1)) hδ
    let v := DirectSum.of (fun i : ℕ => cochains U.family (K.X (p - i)) i) m
      (degreeCast U.family K m (show p + 1 - ((m + 1 : ℕ) : ℤ) = p - (m : ℤ) by omega) y)
    have hv := sub_totalDifferential_apply U.family K p m w hsupp y hy
    refine ih (w - totalDifferential U.family K p v) hv ?_
    rw [map_sub, hw, sub_eq_self]
    exact congrArg (fun φ => φ v) (totalDifferential_totalDifferential U.family K p)

set_option linter.unusedVariables false in
/-- For a complex `J` of injective sheaves the augmentation `Γ(X, J) → Tot C(𝒰, J)` induces
isomorphisms on cohomology: the rows of the full Čech double complex of injective, hence flasque,
sheaves are exact, with kernel in Čech degree zero the global sections. -/
theorem sectionAugmentation_isIso {X : TopCat.{u}} (J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ)
    (bound : ℤ) (hbound : ∀ n, n < bound → IsZero (J.X n))
    (hinjective : ∀ n, Injective (J.X n)) (U : TopologicalSpace.OpenCover.SetOpenCover X) (n : ℤ) :
    IsIso (HomologicalComplex.homologyMap (sectionAugmentation J U) n) := by
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 1 + 1 := ⟨n - 2, by omega⟩
  refine CategoryTheory.HomologicalComplex.isIso_homologyMap_of_cycle_lifts_up_to_boundary
    (sectionAugmentation J U) (q + 1) ?_ ?_
  · intro z hz
    rw [totalComplex_d] at hz
    obtain ⟨x, hx, w, hw⟩ :=
      exists_augmentation_add_totalDifferential J hinjective U (q + 1) z hz
    refine ⟨x, hx, w, ?_⟩
    rw [totalComplex_d]
    exact hw
  · intro x _ ⟨w, hw⟩
    rw [totalComplex_d] at hw
    exact exists_eq_of_augmentation_eq_totalDifferential J hinjective U q x w hw

/-! ## The comparison with the sections of a resolution -/

/-- Change of coefficients of total complexes is functorial. -/
theorem totalCoefficientMap_comp {X : TopCat.{u}}
    {K L M : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ} (g : K ⟶ L) (h : L ⟶ M)
    (U : TopologicalSpace.OpenCover.SetOpenCover X) :
    totalCoefficientMap (g ≫ h) U = totalCoefficientMap g U ≫ totalCoefficientMap h U := by
  apply HomologicalComplex.hom_ext
  intro n
  apply AddCommGrpCat.hom_ext
  apply DirectSum.addHom_ext'
  intro a
  refine AddMonoidHom.ext fun z => ?_
  change (totalCoefficientMap (g ≫ h) U).f n
      (DirectSum.of (fun i : ℕ => cochains U.family (K.X (n - i)) i) a z) =
    (totalCoefficientMap h U).f n ((totalCoefficientMap g U).f n
      (DirectSum.of (fun i : ℕ => cochains U.family (K.X (n - i)) i) a z))
  rw [totalCoefficientMap_component, totalCoefficientMap_component, totalCoefficientMap_component]
  rfl

/-- Refinement maps of total complexes commute with change of coefficients. -/
theorem refinementMap_totalCoefficientMap {X : TopCat.{u}}
    {K L : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ} (g : K ⟶ L)
    {U V : TopologicalSpace.OpenCover.SetOpenCover X}
    (r : TopologicalSpace.OpenCover.Refinement V.family U.family) :
    refinementMap r K ≫ totalCoefficientMap g V = totalCoefficientMap g U ≫ refinementMap r L := by
  apply HomologicalComplex.hom_ext
  intro n
  apply AddCommGrpCat.hom_ext
  apply DirectSum.addHom_ext'
  intro a
  refine AddMonoidHom.ext fun z => ?_
  change (totalCoefficientMap g V).f n ((refinementMap r K).f n
      (DirectSum.of (fun i : ℕ => cochains U.family (K.X (n - i)) i) a z)) =
    (refinementMap r L).f n ((totalCoefficientMap g U).f n
      (DirectSum.of (fun i : ℕ => cochains U.family (K.X (n - i)) i) a z))
  rw [refinementMap_component, totalCoefficientMap_component, totalCoefficientMap_component,
    refinementMap_component]
  exact congrArg (DirectSum.of (fun i : ℕ => cochains V.family (L.X (n - i)) i) a)
    (congrArg (fun φ : cochains U.family (K.X (n - a)) a →+ cochains V.family (L.X (n - a)) a => φ z)
      (refine_coefficientMap r (K.X (n - a)) a (L.X (n - a)) (g.f (n - a)))).symm

/-- Pullback along a refinement commutes with the transport of cochains along an equality of
degrees. -/
private theorem refine_degreeCast_zero {X : TopCat.{u}} {ι κ : Type u} {U : ι → Opens X}
    {V : κ → Opens X} (r : TopologicalSpace.OpenCover.Refinement V U)
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) (a : ℕ) {i j : ℤ} (h : i = j)
    (z : cochains U (K.X i) a) :
    refine r (K.X j) a (degreeCast U K a h z) = degreeCast V K a h (refine r (K.X i) a z) := by
  subst h
  rfl

/-- Refinement of the augmentation of one cover is the augmentation of the refining cover. -/
theorem sectionAugmentation_refinementMap {X : TopCat.{u}}
    (J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ)
    {U V : TopologicalSpace.OpenCover.SetOpenCover X}
    (r : TopologicalSpace.OpenCover.Refinement V.family U.family) :
    sectionAugmentation J U ≫ refinementMap r (underlyingComplex J) = sectionAugmentation J V := by
  apply HomologicalComplex.hom_ext
  intro n
  apply AddCommGrpCat.hom_ext
  refine AddMonoidHom.ext fun x => ?_
  change (refinementMap r (underlyingComplex J)).f n
      (DirectSum.of (fun i : ℕ => cochains U.family ((underlyingComplex J).X (n - i)) i) 0
      (degreeCast U.family (underlyingComplex J) 0 (sub_zero n).symm
        (sectionRestriction U.family (J.X n).obj x))) =
    DirectSum.of (fun i : ℕ => cochains V.family ((underlyingComplex J).X (n - i)) i) 0
      (degreeCast V.family (underlyingComplex J) 0 (sub_zero n).symm
        (sectionRestriction V.family (J.X n).obj x))
  rw [refinementMap_component]
  refine congrArg (DirectSum.of _ 0)
    ((refine_degreeCast_zero r (underlyingComplex J) 0 (sub_zero n).symm _).trans ?_)
  refine congrArg _ ?_
  funext i
  exact map_map_apply' (J.X n).obj _ _ _ x

/-- The augmentation is natural in the complex of sheaves. -/
theorem sectionAugmentation_naturality {X : TopCat.{u}}
    {J J' : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ} (φ : J ⟶ J')
    (U : TopologicalSpace.OpenCover.SetOpenCover X) :
    sectionAugmentation J U ≫ totalCoefficientMap
        (((TopCat.Sheaf.forget AddCommGrpCat.{u} X).mapHomologicalComplex (ComplexShape.up ℤ)).map φ) U =
      sectionsIntegerMap φ ⊤ ≫ sectionAugmentation J' U := by
  apply HomologicalComplex.hom_ext
  intro n
  apply AddCommGrpCat.hom_ext
  refine AddMonoidHom.ext fun x => ?_
  change (totalCoefficientMap _ U).f n
      (DirectSum.of (fun i : ℕ => cochains U.family ((underlyingComplex J).X (n - i)) i) 0
      (degreeCast U.family (underlyingComplex J) 0 (sub_zero n).symm
        (sectionRestriction U.family (J.X n).obj x))) =
    DirectSum.of (fun i : ℕ => cochains U.family ((underlyingComplex J').X (n - i)) i) 0
      (degreeCast U.family (underlyingComplex J') 0 (sub_zero n).symm
        (sectionRestriction U.family (J'.X n).obj ((φ.f n).hom.app (op ⊤) x)))
  refine (totalCoefficientMap_component _ U n 0 _).trans ?_
  refine congrArg (DirectSum.of _ 0)
    ((coefficientMap_degreeCast U.family _ 0 (sub_zero n).symm _).trans ?_)
  exact congrArg _ (coefficientMap_sectionRestriction U.family (φ.f n).hom x)

/-- The comparison on one cover: the map on total cohomology induced by `g ∘ η_K`, followed by the
inverse of the augmentation isomorphism of the injective resolution. -/
def coverComparison {X : TopCat.{u}} (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ)
    (J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ) (g : sheafifiedComplex K ⟶ J)
    (Jbound : ℤ) (hJbound : ∀ n, n < Jbound → IsZero (J.X n))
    (hinjective : ∀ n, Injective (J.X n)) (n : ℤ) (U : TopologicalSpace.OpenCover.SetOpenCover X) :
    (totalComplex U.family K).homology n ⟶ (sectionsIntegerComplex J ⊤).homology n :=
  HomologicalComplex.homologyMap
      (totalCoefficientMap
        (sheafificationUnit K ≫
          ((TopCat.Sheaf.forget AddCommGrpCat.{u} X).mapHomologicalComplex (ComplexShape.up ℤ)).map g) U) n ≫
    @CategoryTheory.inv _ _ _ _ (HomologicalComplex.homologyMap (sectionAugmentation J U) n)
      (sectionAugmentation_isIso J Jbound hJbound hinjective U n)

/-- The comparisons on the covers are compatible with the refinement maps. -/
theorem coverComparison_naturality {X : TopCat.{u}}
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ)
    (J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ) (g : sheafifiedComplex K ⟶ J)
    (Jbound : ℤ) (hJbound : ∀ n, n < Jbound → IsZero (J.X n))
    (hinjective : ∀ n, Injective (J.X n)) (n : ℤ)
    {U V : TopologicalSpace.OpenCover.SetOpenCover X}
    (r : TopologicalSpace.OpenCover.Refinement V.family U.family) :
    HomologicalComplex.homologyMap (refinementMap r K) n ≫
        coverComparison K J g Jbound hJbound hinjective n V =
      coverComparison K J g Jbound hJbound hinjective n U := by
  have := sectionAugmentation_isIso J Jbound hJbound hinjective U n
  have := sectionAugmentation_isIso J Jbound hJbound hinjective V n
  have haug : HomologicalComplex.homologyMap (sectionAugmentation J U) n ≫
      HomologicalComplex.homologyMap (refinementMap r (underlyingComplex J)) n =
        HomologicalComplex.homologyMap (sectionAugmentation J V) n := by
    rw [← HomologicalComplex.homologyMap_comp, sectionAugmentation_refinementMap]
  have hinv : HomologicalComplex.homologyMap (refinementMap r (underlyingComplex J)) n ≫
      inv (HomologicalComplex.homologyMap (sectionAugmentation J V) n) =
        inv (HomologicalComplex.homologyMap (sectionAugmentation J U) n) := by
    rw [IsIso.comp_inv_eq, IsIso.eq_inv_comp]
    exact haug
  unfold coverComparison
  rw [← Category.assoc, ← HomologicalComplex.homologyMap_comp, refinementMap_totalCoefficientMap,
    HomologicalComplex.homologyMap_comp, Category.assoc]
  exact congrArg (fun t => _ ≫ t) hinv

/-- The comparison cocone on the refinement system. -/
def coverComparisonCocone {X : TopCat.{u}}
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ)
    (J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ) (g : sheafifiedComplex K ⟶ J)
    (Jbound : ℤ) (hJbound : ∀ n, n < Jbound → IsZero (J.X n))
    (hinjective : ∀ n, Injective (J.X n)) (n : ℤ) : Cocone (cohomologySystem K n) where
  pt := (sectionsIntegerComplex J ⊤).homology n
  ι :=
    { app := fun U => coverComparison K J g Jbound hJbound hinjective n U
      naturality := fun U V f => by
        exact (coverComparison_naturality K J g Jbound hJbound hinjective n _).trans
          (Category.comp_id _).symm }

set_option linter.unusedVariables false in
/-- The comparison `λ_K : H^n_ref(K) → H^n(Γ(X, J))` of refined total Čech cohomology with the
cohomology of the sections of a bounded below injective resolution `g : K^sh → J`, induced on each
cover by `H^n(aug_J)⁻¹ ∘ H^n(C(𝒰, g η_K))`. -/
def totalComparison {X : TopCat.{u}} [CompactSpace X] [T2Space X] (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ)
    (bound : ℤ) (hbound : ∀ n, n < bound → IsZero (K.X n))
    (hreduced : ∀ n, IsZero ((K.X n).obj (op ⊥)))
    (J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ) (g : sheafifiedComplex K ⟶ J) [QuasiIso g]
    (Jbound : ℤ) (hJbound : ∀ n, n < Jbound → IsZero (J.X n))
    (hinjective : ∀ n, Injective (J.X n)) (n : ℤ) :
    refinedTotalCohomology K n ⟶ (sectionsIntegerComplex J ⊤).homology n :=
  colimit.desc (cohomologySystem K n) (coverComparisonCocone K J g Jbound hJbound hinjective n)

/-- On one cover the comparison is `H^n(aug_J)⁻¹ ∘ H^n(C(𝒰, g η_K))`. -/
theorem totalComparison_on_cover {X : TopCat.{u}} [CompactSpace X] [T2Space X] (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ)
    (bound : ℤ) (hbound : ∀ n, n < bound → IsZero (K.X n))
    (hreduced : ∀ n, IsZero ((K.X n).obj (op ⊥)))
    (J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ) (g : sheafifiedComplex K ⟶ J) [QuasiIso g]
    (Jbound : ℤ) (hJbound : ∀ n, n < Jbound → IsZero (J.X n))
    (hinjective : ∀ n, Injective (J.X n)) (n : ℤ)
    (U : TopologicalSpace.OpenCover.SetOpenCover X) :
    toRefinedTotal K n U ≫ totalComparison K bound hbound hreduced J g Jbound hJbound hinjective n =
      HomologicalComplex.homologyMap
        (totalCoefficientMap
          (sheafificationUnit K ≫
            ((TopCat.Sheaf.forget AddCommGrpCat.{u} X).mapHomologicalComplex (ComplexShape.up ℤ)).map g) U) n ≫
      @CategoryTheory.inv _ _ _ _ (HomologicalComplex.homologyMap (sectionAugmentation J U) n) (sectionAugmentation_isIso J Jbound hJbound hinjective U n) :=
  colimit.ι_desc _ _

/-- A comparison of resolutions under `K^sh` intertwines the two comparisons. -/
theorem totalComparison_independent {X : TopCat.{u}} [CompactSpace X] [T2Space X] (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ)
    (bound : ℤ) (hbound : ∀ n, n < bound → IsZero (K.X n))
    (hreduced : ∀ n, IsZero ((K.X n).obj (op ⊥)))
    (J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ) (g : sheafifiedComplex K ⟶ J) [QuasiIso g]
    (Jbound : ℤ) (hJbound : ∀ n, n < Jbound → IsZero (J.X n))
    (hinjective : ∀ n, Injective (J.X n)) (n : ℤ)
    (J' : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ) (g' : sheafifiedComplex K ⟶ J') [QuasiIso g']
    (J'bound : ℤ) (hJ'bound : ∀ i, i < J'bound → IsZero (J'.X i))
    (hinjective' : ∀ i, Injective (J'.X i))
    (φ : J ⟶ J') (hφ : g ≫ φ = g') :
    totalComparison K bound hbound hreduced J g Jbound hJbound hinjective n ≫
      HomologicalComplex.homologyMap (sectionsIntegerMap φ ⊤) n =
        totalComparison K bound hbound hreduced J' g' J'bound hJ'bound hinjective' n := by
  apply colimit.hom_ext
  intro U
  change toRefinedTotal K n U ≫ _ ≫ _ = toRefinedTotal K n U ≫ _
  rw [← Category.assoc, totalComparison_on_cover, totalComparison_on_cover]
  have hnat : HomologicalComplex.homologyMap (sectionAugmentation J U) n ≫
      HomologicalComplex.homologyMap (totalCoefficientMap
        (((TopCat.Sheaf.forget AddCommGrpCat.{u} X).mapHomologicalComplex (ComplexShape.up ℤ)).map φ) U) n =
      HomologicalComplex.homologyMap (sectionsIntegerMap φ ⊤) n ≫
        HomologicalComplex.homologyMap (sectionAugmentation J' U) n := by
    exact (HomologicalComplex.homologyMap_comp _ _ n).symm.trans
      ((congrArg (fun ψ => HomologicalComplex.homologyMap ψ n)
        (sectionAugmentation_naturality φ U)).trans (HomologicalComplex.homologyMap_comp _ _ n))
  have hinv : @CategoryTheory.inv _ _ _ _ (HomologicalComplex.homologyMap (sectionAugmentation J U) n)
        (sectionAugmentation_isIso J Jbound hJbound hinjective U n) ≫
      HomologicalComplex.homologyMap (sectionsIntegerMap φ ⊤) n =
        HomologicalComplex.homologyMap (totalCoefficientMap
          (((TopCat.Sheaf.forget AddCommGrpCat.{u} X).mapHomologicalComplex (ComplexShape.up ℤ)).map φ) U) n ≫
        @CategoryTheory.inv _ _ _ _ (HomologicalComplex.homologyMap (sectionAugmentation J' U) n)
          (sectionAugmentation_isIso J' J'bound hJ'bound hinjective' U n) := by
    have hJ : IsIso (HomologicalComplex.homologyMap (sectionAugmentation J U) n) :=
      sectionAugmentation_isIso J Jbound hJbound hinjective U n
    apply (cancel_epi (HomologicalComplex.homologyMap (sectionAugmentation J U) n)).mp
    rw [IsIso.hom_inv_id_assoc]
    have h2 := congrArg (fun t => t ≫ @CategoryTheory.inv _ _ _ _
      (HomologicalComplex.homologyMap (sectionAugmentation J' U) n)
      (sectionAugmentation_isIso J' J'bound hJ'bound hinjective' U n)) hnat
    simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id] at h2
    exact h2.symm
  have hcomp : totalCoefficientMap (sheafificationUnit K ≫
        ((TopCat.Sheaf.forget AddCommGrpCat.{u} X).mapHomologicalComplex (ComplexShape.up ℤ)).map g) U ≫
      totalCoefficientMap
        (((TopCat.Sheaf.forget AddCommGrpCat.{u} X).mapHomologicalComplex (ComplexShape.up ℤ)).map φ) U =
      totalCoefficientMap (sheafificationUnit K ≫
        ((TopCat.Sheaf.forget AddCommGrpCat.{u} X).mapHomologicalComplex (ComplexShape.up ℤ)).map g') U := by
    rw [← totalCoefficientMap_comp, ← hφ, Functor.map_comp]
    exact congrArg (fun ψ => totalCoefficientMap ψ U) (Category.assoc _ _ _)
  exact (congrArg (fun t => _ ≫ t) hinv).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (fun t => t ≫ _) (HomologicalComplex.homologyMap_comp _ _ n).symm).trans
      (congrArg (fun t => HomologicalComplex.homologyMap t n ≫ _) hcomp)))

/-! ## Local exactness of the mapping cone -/

/-- Local exactness of the mapping cone of `f = g ∘ η_K : K → J` on sections, where
`g : K^sh → J` is a quasi-isomorphism and `η_K` the unit of sheafification: if
`k ∈ K^{q+1}(V)` and `l ∈ J^q(V)` satisfy `d k = 0` and `f k + d l = 0`, then near every point
of `V` there are `k'` and `l'` with `k = -d k'` and `l = f k' + d l'`. The cone of `g` is locally
exact, and `η_K` is locally surjective and locally injective on sections. -/
theorem cone_locally_exact {X : TopCat.{u}} (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ)
    (J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ) (g : sheafifiedComplex K ⟶ J) [QuasiIso g]
    (q : ℤ) (V : Opens X) (k : (K.X (q + 1)).obj (op V)) (l : (J.X q).obj.obj (op V))
    (hk : (K.d (q + 1) (q + 2)).app (op V) k = 0)
    (hkl : (show (J.X (q + 1)).obj.obj (op V) from ((sheafificationUnit K ≫
        ((TopCat.Sheaf.forget AddCommGrpCat.{u} X).mapHomologicalComplex
        (ComplexShape.up ℤ)).map g).f (q + 1)).app (op V) k) +
          (J.d q (q + 1)).hom.app (op V) l = 0)
    (x : X) (hx : x ∈ V) :
    ∃ (W : Opens X) (hWV : W ≤ V), x ∈ W ∧
      ∃ (k' : (K.X q).obj (op W)) (l' : (J.X (q - 1)).obj.obj (op W)),
        (K.X (q + 1)).map (homOfLE hWV).op k = -((K.d q (q + 1)).app (op W) k') ∧
        (J.X q).obj.map (homOfLE hWV).op l =
          (show (J.X q).obj.obj (op W) from ((sheafificationUnit K ≫
            ((TopCat.Sheaf.forget AddCommGrpCat.{u} X).mapHomologicalComplex
            (ComplexShape.up ℤ)).map g).f q).app (op W) k') +
              (J.d (q - 1) q).hom.app (op W) l' := by
  let A := sheafifiedComplex K
  let η := sheafificationUnit K
  have ha : (A.d (q + 1) (q + 2)).hom.app (op V) ((η.f (q + 1)).app (op V) k) = 0 := by
    have e := congrArg (fun φ => φ.app (op V) k) (η.comm (q + 1) (q + 2))
    refine e.trans ?_
    change (η.f (q + 2)).app (op V) ((K.d (q + 1) (q + 2)).app (op V) k) = 0
    rw [hk, map_zero]
  obtain ⟨W₁, h₁, hx₁, a', l', ha', hl'⟩ :=
    TopCat.Sheaf.exists_local_cone_primitive g q V _ l ha hkl x hx
  obtain ⟨W₂, h₂, hx₂, k', hk'⟩ := TopCat.Presheaf.exists_toSheafify_eq_map (K.X q) a' x hx₁
  change (η.f q).app (op W₂) k' = (A.X q).obj.map (homOfLE h₂).op a' at hk'
  have e₁ : (η.f (q + 1)).app (op W₂) ((K.X (q + 1)).map (homOfLE (h₂.trans h₁)).op k) =
      -((A.d q (q + 1)).hom.app (op W₂) ((A.X q).obj.map (homOfLE h₂).op a')) := by
    refine (NatTrans.naturality_apply (η.f (q + 1)) _ k).trans ?_
    refine (map_map_apply' (A.X (q + 1)).obj (homOfLE h₂) (homOfLE h₁) _ _).symm.trans ?_
    refine (congrArg ((A.X (q + 1)).obj.map (homOfLE h₂).op) ha').trans ?_
    refine (map_neg _ _).trans ?_
    exact congrArg Neg.neg (NatTrans.naturality_apply (A.d q (q + 1)).hom _ a').symm
  have e₂ : (η.f (q + 1)).app (op W₂) ((K.d q (q + 1)).app (op W₂) k') =
      (A.d q (q + 1)).hom.app (op W₂) ((A.X q).obj.map (homOfLE h₂).op a') := by
    rw [← hk']
    exact (congrArg (fun φ => φ.app (op W₂) k') (η.comm q (q + 1))).symm
  obtain ⟨W₃, h₃, hx₃, hs⟩ := TopCat.Presheaf.exists_map_eq_zero_of_toSheafify (K.X (q + 1))
    ((K.X (q + 1)).map (homOfLE (h₂.trans h₁)).op k + (K.d q (q + 1)).app (op W₂) k')
    ((map_add _ _ _).trans ((congrArg₂ (· + ·) e₁ e₂).trans (neg_add_cancel _))) x hx₂
  refine ⟨W₃, h₃.trans (h₂.trans h₁), hx₃, (K.X q).map (homOfLE h₃).op k',
    (J.X (q - 1)).obj.map (homOfLE (h₃.trans h₂)).op l', ?_, ?_⟩
  · rw [map_add, map_map_apply' _ _ _ (homOfLE (h₃.trans (h₂.trans h₁))),
      ← NatTrans.naturality_apply] at hs
    exact eq_neg_of_add_eq_zero_left hs
  · refine (map_map_apply' (J.X q).obj (homOfLE (h₃.trans h₂)) (homOfLE h₁) _ l).symm.trans ?_
    refine (congrArg ((J.X q).obj.map (homOfLE (h₃.trans h₂)).op) hl').trans ?_
    refine (map_add _ _ _).trans ?_
    refine congrArg₂ (· + ·) ?_ (NatTrans.naturality_apply (J.d (q - 1) q).hom _ l').symm
    refine (NatTrans.naturality_apply (g.f q).hom _ a').symm.trans ?_
    change (g.f q).hom.app (op W₃) _ =
      (g.f q).hom.app (op W₃) ((η.f q).app (op W₃) ((K.X q).map (homOfLE h₃).op k'))
    refine congrArg ((g.f q).hom.app (op W₃)) ?_
    refine (map_map_apply' _ (homOfLE h₃) (homOfLE h₂) _ a').symm.trans ?_
    refine (congrArg ((A.X q).obj.map (homOfLE h₃).op) hk'.symm).trans ?_
    exact (NatTrans.naturality_apply (η.f q) _ k').symm

end TopologicalSpace.OpenCover.FullCech
