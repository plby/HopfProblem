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
public import Lib.Topology.Sheaves.Cohomology.Cech.FullLocalRefinement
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
* `IsConeLocallyExact`, `totalCycleClass`

## Main results

* `sectionAugmentation_isIso`: for a complex of injective sheaves the augmentation induces
  isomorphisms on cohomology, since the rows of the full Čech double complex of flasque sheaves
  are exact with kernel the global sections in Čech degree zero.
* `cone_locally_exact`: for a quasi-isomorphism `g : K^sh → J` the mapping cone of `g ∘ η_K` is
  locally exact on sections.
* `exists_refinement_cone_coboundary`: on a paracompact Hausdorff space, for a morphism `f : K → L`
  of bounded below complexes vanishing on the empty open with locally exact mapping cone, every
  cocycle of the cone of `Tot C(𝒰, f)` becomes a cone coboundary after refinement.
* `totalComparison_isIso`: on a compact Hausdorff space the comparison
  `H^n_ref(K) → H^n(Γ(X, J))` is an isomorphism.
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

/-! ## Components of total cochains -/

/-- The Čech-degree-`b` component of a change of coefficients of total cochains. -/
theorem totalCoefficient_apply {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)
    {K L : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ} (f : K ⟶ L) (n : ℤ)
    (z : totalTerm U K n) (b : ℕ) :
    totalCoefficient U f n z b = coefficientMap U (f.f (n - b)) b (z b) := by
  induction z using DirectSum.induction_on with
  | zero => rw [map_zero, DirectSum.zero_apply, DirectSum.zero_apply, map_zero]
  | of a v =>
    rw [totalCoefficient, DirectSum.toAddMonoid_of]
    change DirectSum.of (fun i : ℕ => cochains U (L.X (n - i)) i) a
      (coefficientMap U (f.f (n - a)) a v) b = _
    obtain rfl | hab := eq_or_ne a b
    · rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ hab.symm, DirectSum.of_eq_of_ne _ _ _ hab.symm, map_zero]
  | add x y hx hy => rw [map_add, DirectSum.add_apply, hx, hy, DirectSum.add_apply, map_add]

/-- The Čech-degree-`b` component of the pullback of a total cochain along a refinement. -/
theorem refineTotal_apply {X : TopCat.{u}} {ι κ : Type u} {U : ι → Opens X} {V : κ → Opens X}
    (r : TopologicalSpace.OpenCover.Refinement V U)
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) (n : ℤ)
    (z : totalTerm U K n) (b : ℕ) :
    refineTotal r K n z b = refine r (K.X (n - b)) b (z b) := by
  induction z using DirectSum.induction_on with
  | zero => rw [map_zero, DirectSum.zero_apply, DirectSum.zero_apply, map_zero]
  | of a v =>
    rw [refineTotal, DirectSum.toAddMonoid_of]
    change DirectSum.of (fun i : ℕ => cochains V (K.X (n - i)) i) a
      (refine r (K.X (n - a)) a v) b = _
    obtain rfl | hab := eq_or_ne a b
    · rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ hab.symm, DirectSum.of_eq_of_ne _ _ _ hab.symm, map_zero]
  | add x y hx hy => rw [map_add, DirectSum.add_apply, hx, hy, DirectSum.add_apply, map_add]

/-- If the components of a total cochain vanish below Čech degree `b`, the Čech-degree-`b`
component of its total differential is `(-1)^b` times the differential of the complex applied to
its Čech-degree-`b` component. -/
theorem totalDifferential_apply_of_forall_lt {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) (n : ℤ) (z : totalTerm U K n)
    (b : ℕ) (hz : ∀ c, c < b → z c = 0) :
    totalDifferential U K n z b =
      (-1 : ℤ) ^ b • coefficientMap U (K.d (n - b) (n + 1 - b)) b (z b) := by
  rcases b with _ | b
  · rw [totalDifferential_apply_zero, pow_zero, one_smul]
  · rw [totalDifferential_apply_succ, hz b (by omega), map_zero, map_zero, zero_add]

/-- The total differential squares to zero, on elements. -/
theorem totalDifferential_totalDifferential_apply {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) (n : ℤ) (z : totalTerm U K n) :
    totalDifferential U K (n + 1) (totalDifferential U K n z) = 0 :=
  DFunLike.congr_fun (totalDifferential_totalDifferential U K n) z

/-- Pullback along a refinement commutes with the total differential, on elements. -/
theorem refineTotal_totalDifferential_apply {X : TopCat.{u}} {ι κ : Type u} {U : ι → Opens X}
    {V : κ → Opens X} (r : TopologicalSpace.OpenCover.Refinement V U)
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) (n : ℤ) (z : totalTerm U K n) :
    refineTotal r K (n + 1) (totalDifferential U K n z) =
      totalDifferential V K n (refineTotal r K n z) :=
  DFunLike.congr_fun (refineTotal_totalDifferential r K n) z

/-- Change of coefficients commutes with the total differential, on elements. -/
theorem totalCoefficient_totalDifferential_apply {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)
    {K L : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ} (f : K ⟶ L) (n : ℤ)
    (z : totalTerm U K n) :
    totalCoefficient U f (n + 1) (totalDifferential U K n z) =
      totalDifferential U L n (totalCoefficient U f n z) :=
  DFunLike.congr_fun (totalCoefficient_totalDifferential U f n) z

/-- Pullback along a refinement commutes with change of coefficients of total cochains. -/
theorem refineTotal_totalCoefficient {X : TopCat.{u}} {ι κ : Type u} {U : ι → Opens X}
    {V : κ → Opens X} (r : TopologicalSpace.OpenCover.Refinement V U)
    {K L : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ} (f : K ⟶ L) (n : ℤ)
    (z : totalTerm U K n) :
    refineTotal r L n (totalCoefficient U f n z) = totalCoefficient V f n (refineTotal r K n z) := by
  refine DFinsupp.ext fun b => ?_
  rw [refineTotal_apply, totalCoefficient_apply, totalCoefficient_apply, refineTotal_apply]
  exact DFunLike.congr_fun (refine_coefficientMap r (K.X (n - b)) b (L.X (n - b)) (f.f (n - b)))
    (z b)

/-- Pullback of total cochains along a composite refinement is the composite of the pullbacks. -/
theorem refineTotal_comp {X : TopCat.{u}} {ι κ ν : Type u} {U : ι → Opens X} {V : κ → Opens X}
    {W : ν → Opens X} (r : TopologicalSpace.OpenCover.Refinement V U)
    (s : TopologicalSpace.OpenCover.Refinement W V)
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) (n : ℤ) (z : totalTerm U K n) :
    refineTotal (r.comp s) K n z = refineTotal s K n (refineTotal r K n z) := by
  refine DFinsupp.ext fun b => ?_
  rw [refineTotal_apply, refineTotal_apply, refineTotal_apply]
  exact (DFunLike.congr_fun (refine_comp r s (K.X (n - b)) b) (z b)).symm

/-- `(-1)^a • (-1)^a • g = g`. -/
private theorem neg_one_pow_smul_smul {G : Type*} [AddCommGroup G] (a : ℕ) (g : G) :
    (-1 : ℤ) ^ a • (-1 : ℤ) ^ a • g = g := by
  rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

/-! ## The staircase -/

/-- Local exactness on sections of the mapping cone of a morphism `f : K → L` of complexes of
presheaves: if `k ∈ K^p(V)` and `l ∈ L^q(V)`, `p = q + 1`, satisfy `d k = 0` and `f k + d l = 0`,
then near every point of `V` there are `k' ∈ K^q` and `l' ∈ L^{q-1}` with `k = -d k'` and
`l = f k' + d l'`. -/
def IsConeLocallyExact {X : TopCat.{u}}
    {K L : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ} (f : K ⟶ L) : Prop :=
  ∀ (p q r t : ℤ), p = q + 1 → r = p + 1 → q = t + 1 →
    ∀ (V : Opens X) (k : (K.X p).obj (op V)) (l : (L.X q).obj (op V)),
      (K.d p r).app (op V) k = 0 → (f.f p).app (op V) k + (L.d q p).app (op V) l = 0 →
      ∀ x : X, x ∈ V → ∃ (W : Opens X) (hWV : W ≤ V), x ∈ W ∧
        ∃ (k' : (K.X q).obj (op W)) (l' : (L.X t).obj (op W)),
          (K.X p).map (homOfLE hWV).op k = -((K.d q p).app (op W) k') ∧
          (L.X q).map (homOfLE hWV).op l = (f.f q).app (op W) k' + (L.d t q).app (op W) l'

/-- One step of the staircase: a cone cocycle vanishing below Čech degree `a` is, after one
refinement, the sum of a cone coboundary placed in Čech degree `a` and a cone cocycle vanishing
below Čech degree `a + 1`. -/
private theorem staircase_step {X : TopCat.{u}} [ParacompactSpace X] [T2Space X]
    {K L : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ} (f : K ⟶ L)
    (hf : IsConeLocallyExact f)
    (hKbot : ∀ i (x : (K.X i).obj (op ⊥)), x = 0) (hLbot : ∀ i (x : (L.X i).obj (op ⊥)), x = 0)
    (m : ℤ) (a : ℕ)
    (ih : ∀ (U : TopologicalSpace.OpenCover.SetOpenCover X)
      (y : totalTerm U.family K (m + 1 + 1)) (z : totalTerm U.family L (m + 1)),
      totalDifferential U.family K (m + 1 + 1) y = 0 →
      totalCoefficient U.family f (m + 1 + 1) y + totalDifferential U.family L (m + 1) z = 0 →
      (∀ b, b < a + 1 → y b = 0) → (∀ b, b < a + 1 → z b = 0) →
      ∃ (V : TopologicalSpace.OpenCover.SetOpenCover X)
        (r : TopologicalSpace.OpenCover.Refinement V.family U.family)
        (y' : totalTerm V.family K (m + 1)) (z' : totalTerm V.family L m),
        refineTotal r K (m + 1 + 1) y = -totalDifferential V.family K (m + 1) y' ∧
        refineTotal r L (m + 1) z =
          totalCoefficient V.family f (m + 1) y' + totalDifferential V.family L m z')
    (U : TopologicalSpace.OpenCover.SetOpenCover X)
    (y : totalTerm U.family K (m + 1 + 1)) (z : totalTerm U.family L (m + 1))
    (hy : totalDifferential U.family K (m + 1 + 1) y = 0)
    (hyz : totalCoefficient U.family f (m + 1 + 1) y + totalDifferential U.family L (m + 1) z = 0)
    (hya : ∀ b, b < a → y b = 0) (hza : ∀ b, b < a → z b = 0) :
    ∃ (V : TopologicalSpace.OpenCover.SetOpenCover X)
      (r : TopologicalSpace.OpenCover.Refinement V.family U.family)
      (y' : totalTerm V.family K (m + 1)) (z' : totalTerm V.family L m),
      refineTotal r K (m + 1 + 1) y = -totalDifferential V.family K (m + 1) y' ∧
      refineTotal r L (m + 1) z =
        totalCoefficient V.family f (m + 1) y' + totalDifferential V.family L m z' := by
  have h1 : coefficientMap U.family (K.d (m + 1 + 1 - a) (m + 1 + 1 + 1 - a)) a (y a) = 0 := by
    have e := totalDifferential_apply_of_forall_lt U.family K (m + 1 + 1) y a hya
    rw [hy, DirectSum.zero_apply] at e
    rw [← neg_one_pow_smul_smul a (coefficientMap _ _ a (y a)), ← e, smul_zero]
  have h2 : coefficientMap U.family (f.f (m + 1 + 1 - a)) a (y a) +
      (-1 : ℤ) ^ a • coefficientMap U.family (L.d (m + 1 - a) (m + 1 + 1 - a)) a (z a) = 0 := by
    have e : (totalCoefficient U.family f (m + 1 + 1) y +
        totalDifferential U.family L (m + 1) z) a = (0 : totalTerm U.family L (m + 1 + 1)) a := by
      rw [hyz]
    rwa [DirectSum.add_apply, totalCoefficient_apply,
      totalDifferential_apply_of_forall_lt U.family L (m + 1) z a hza, DirectSum.zero_apply] at e
  obtain ⟨V, r, hV⟩ := TopologicalSpace.OpenCover.SetOpenCover.exists_refinement_forall_tuple U a
    (fun i W => ∃ h : W ≤ IndexTuple.intersection U.family i,
      ∃ (k' : (K.X (m + 1 - a)).obj (op W)) (l' : (L.X (m - a)).obj (op W)),
        (K.X (m + 1 + 1 - a)).map (homOfLE h).op (y a i) =
          -((K.d (m + 1 - a) (m + 1 + 1 - a)).app (op W) k') ∧
        (L.X (m + 1 - a)).map (homOfLE h).op ((-1 : ℤ) ^ a • z a i) =
          (f.f (m + 1 - a)).app (op W) k' + (L.d (m - a) (m + 1 - a)).app (op W) l')
    (by
      rintro i W W' hW'W ⟨h, k', l', e1, e2⟩
      refine ⟨hW'W.trans h, (K.X _).map (homOfLE hW'W).op k',
        (L.X _).map (homOfLE hW'W).op l', ?_, ?_⟩
      · refine (map_map_apply' _ (homOfLE hW'W) (homOfLE h) _ _).symm.trans ?_
        rw [e1, map_neg, NatTrans.naturality_apply]
      · refine (map_map_apply' _ (homOfLE hW'W) (homOfLE h) _ _).symm.trans ?_
        rw [e2, map_add, NatTrans.naturality_apply, NatTrans.naturality_apply])
    (by
      intro i x hx
      obtain ⟨W, hWV, hxW, k', l', e1, e2⟩ := hf (m + 1 + 1 - a) (m + 1 - a)
        (m + 1 + 1 + 1 - a) (m - a) (by omega) (by omega) (by omega) _ (y a i)
        ((-1 : ℤ) ^ a • z a i) (congrFun h1 i) (by rw [map_zsmul]; exact congrFun h2 i) x hx
      exact ⟨W, hxW, hWV, hWV, k', l', e1, e2⟩)
    (by
      intro i
      refine ⟨bot_le, 0, 0, ?_, ?_⟩
      · rw [map_zero, neg_zero]
        exact hKbot _ _
      · rw [map_zero, map_zero, add_zero]
        exact hLbot _ _)
  choose hle k' l' e1 e2 using hV
  obtain ⟨ya, hyadef⟩ : ∃ w : totalTerm V.family K (m + 1),
      w = DirectSum.of (fun i : ℕ => cochains V.family (K.X (m + 1 - i)) i) a
        ((-1 : ℤ) ^ a • k') := ⟨_, rfl⟩
  obtain ⟨za, hzadef⟩ : ∃ w : totalTerm V.family L m,
      w = DirectSum.of (fun i : ℕ => cochains V.family (L.X (m - i)) i) a l' := ⟨_, rfl⟩
  have hya_a : ya a = (-1 : ℤ) ^ a • k' := by rw [hyadef, DirectSum.of_eq_same]
  have hya_ne : ∀ b, b ≠ a → ya b = 0 := fun b hb => by rw [hyadef, DirectSum.of_eq_of_ne _ _ _ hb]
  have hza_a : za a = l' := by rw [hzadef, DirectSum.of_eq_same]
  have hza_ne : ∀ b, b ≠ a → za b = 0 := fun b hb => by rw [hzadef, DirectSum.of_eq_of_ne _ _ _ hb]
  obtain ⟨y1, hy1def⟩ : ∃ w : totalTerm V.family K (m + 1 + 1),
      w = refineTotal r K (m + 1 + 1) y + totalDifferential V.family K (m + 1) ya := ⟨_, rfl⟩
  obtain ⟨z1, hz1def⟩ : ∃ w : totalTerm V.family L (m + 1),
      w = refineTotal r L (m + 1) z - totalCoefficient V.family f (m + 1) ya -
        totalDifferential V.family L m za := ⟨_, rfl⟩
  have hy1 : totalDifferential V.family K (m + 1 + 1) y1 = 0 := by
    rw [hy1def, map_add, ← refineTotal_totalDifferential_apply, hy, map_zero, zero_add]
    exact totalDifferential_totalDifferential_apply _ _ _ _
  have hyz1 : totalCoefficient V.family f (m + 1 + 1) y1 +
      totalDifferential V.family L (m + 1) z1 = 0 := by
    have e : refineTotal r L (m + 1 + 1) (totalCoefficient U.family f (m + 1 + 1) y) +
        refineTotal r L (m + 1 + 1) (totalDifferential U.family L (m + 1) z) = 0 := by
      rw [← map_add, hyz, map_zero]
    rw [refineTotal_totalCoefficient, refineTotal_totalDifferential_apply] at e
    rw [hy1def, hz1def, map_add, map_sub, map_sub, totalCoefficient_totalDifferential_apply,
      totalDifferential_totalDifferential_apply, sub_zero]
    refine Eq.trans ?_ e
    abel
  have hy1a : y1 a = 0 := by
    rw [hy1def, DirectSum.add_apply, refineTotal_apply,
      totalDifferential_apply_of_forall_lt V.family K (m + 1) ya a
        (fun c hc => hya_ne c (by omega)), hya_a]
    funext j
    change (K.X _).map (homOfLE (hle j)).op (y a (r.index ∘ j)) +
      (-1 : ℤ) ^ a • (K.d _ _).app _ (((-1 : ℤ) ^ a • k') j) = 0
    rw [Pi.smul_apply, map_zsmul, neg_one_pow_smul_smul, e1 j, neg_add_cancel]
  have hz1a : z1 a = 0 := by
    rw [hz1def, DirectSum.sub_apply, DirectSum.sub_apply, refineTotal_apply,
      totalCoefficient_apply, hya_a,
      totalDifferential_apply_of_forall_lt V.family L m za a (fun c hc => hza_ne c (by omega)),
      hza_a]
    funext j
    change (L.X _).map (homOfLE (hle j)).op (z a (r.index ∘ j)) -
      (f.f _).app _ (((-1 : ℤ) ^ a • k') j) - (-1 : ℤ) ^ a • (L.d _ _).app _ (l' j) = 0
    have e := e2 j
    rw [map_zsmul] at e
    rw [Pi.smul_apply, map_zsmul,
      ← neg_one_pow_smul_smul a ((L.X _).map (homOfLE (hle j)).op (z a (r.index ∘ j))), e,
      smul_add]
    abel
  have hy1b : ∀ b, b < a + 1 → y1 b = 0 := by
    intro b hb
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb | hb
    · rw [hy1def, DirectSum.add_apply, refineTotal_apply, hya b hb, map_zero, zero_add,
        totalDifferential_apply_of_forall_lt V.family K (m + 1) ya b
          (fun c hc => hya_ne c (by omega)), hya_ne b (by omega), map_zero, smul_zero]
    · rw [hb]
      exact hy1a
  have hz1b : ∀ b, b < a + 1 → z1 b = 0 := by
    intro b hb
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb | hb
    · rw [hz1def, DirectSum.sub_apply, DirectSum.sub_apply, refineTotal_apply, hza b hb,
        map_zero, totalCoefficient_apply, hya_ne b (by omega), map_zero,
        totalDifferential_apply_of_forall_lt V.family L m za b
          (fun c hc => hza_ne c (by omega)), hza_ne b (by omega), map_zero, smul_zero,
        sub_zero, sub_zero]
    · rw [hb]
      exact hz1a
  obtain ⟨W, s, y', z', f1, f2⟩ := ih V y1 z1 hy1 hyz1 hy1b hz1b
  refine ⟨W, r.comp s, refineTotal s K (m + 1) ya + y', refineTotal s L m za + z', ?_, ?_⟩
  · have hr : refineTotal r K (m + 1 + 1) y = y1 - totalDifferential V.family K (m + 1) ya := by
      rw [hy1def, add_sub_cancel_right]
    rw [refineTotal_comp, hr, map_sub, f1, refineTotal_totalDifferential_apply, map_add]
    abel
  · have hr : refineTotal r L (m + 1) z = z1 + totalCoefficient V.family f (m + 1) ya +
        totalDifferential V.family L m za := by
      rw [hz1def]
      abel
    rw [refineTotal_comp, hr, map_add, map_add, f2, refineTotal_totalCoefficient,
      refineTotal_totalDifferential_apply, map_add, map_add]
    abel

/-- A full Čech cochain with values in a presheaf all of whose sections vanish is zero. -/
private theorem cochains_eq_zero {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)
    (P : TopCat.Presheaf AddCommGrpCat.{u} X) (a : ℕ)
    (hP : ∀ (W : Opens X) (x : P.obj (op W)), x = 0) (z : cochains U P a) : z = 0 :=
  funext fun _ => hP _ _

/-- **The staircase.** Let `f : K → L` be a morphism of bounded below complexes of presheaves on a
paracompact Hausdorff space, vanishing on the empty open, whose mapping cone is locally exact on
sections. For every cocycle `(y, z) ∈ Tot^{m+2}(𝒰, K) × Tot^{m+1}(𝒰, L)` of the cone of the total
complexes (`D y = 0`, `f y + D z = 0`) there are a refinement `r : 𝒱 → 𝒰` and
`(y', z') ∈ Tot^{m+1}(𝒱, K) × Tot^m(𝒱, L)` with `r^* y = -D y'` and `r^* z = f y' + D z'`.
The proof is an ascending induction on the lowest Čech degree, which is bounded since the complexes
are bounded below. -/
theorem exists_refinement_cone_coboundary {X : TopCat.{u}} [ParacompactSpace X] [T2Space X]
    {K L : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ} (f : K ⟶ L)
    (hf : IsConeLocallyExact f) (bK bL : ℤ)
    (hK : ∀ i, i < bK → ∀ (W : Opens X) (x : (K.X i).obj (op W)), x = 0)
    (hL : ∀ i, i < bL → ∀ (W : Opens X) (x : (L.X i).obj (op W)), x = 0)
    (hKbot : ∀ i (x : (K.X i).obj (op ⊥)), x = 0) (hLbot : ∀ i (x : (L.X i).obj (op ⊥)), x = 0)
    (m : ℤ) (U : TopologicalSpace.OpenCover.SetOpenCover X)
    (y : totalTerm U.family K (m + 1 + 1)) (z : totalTerm U.family L (m + 1))
    (hy : totalDifferential U.family K (m + 1 + 1) y = 0)
    (hyz : totalCoefficient U.family f (m + 1 + 1) y + totalDifferential U.family L (m + 1) z = 0) :
    ∃ (V : TopologicalSpace.OpenCover.SetOpenCover X)
      (r : TopologicalSpace.OpenCover.Refinement V.family U.family)
      (y' : totalTerm V.family K (m + 1)) (z' : totalTerm V.family L m),
      refineTotal r K (m + 1 + 1) y = -totalDifferential V.family K (m + 1) y' ∧
      refineTotal r L (m + 1) z =
        totalCoefficient V.family f (m + 1) y' + totalDifferential V.family L m z' := by
  have key : ∀ k a : ℕ, (m + 2 - min bK bL).toNat < a + k →
      ∀ (U : TopologicalSpace.OpenCover.SetOpenCover X)
        (y : totalTerm U.family K (m + 1 + 1)) (z : totalTerm U.family L (m + 1)),
        totalDifferential U.family K (m + 1 + 1) y = 0 →
        totalCoefficient U.family f (m + 1 + 1) y + totalDifferential U.family L (m + 1) z = 0 →
        (∀ b, b < a → y b = 0) → (∀ b, b < a → z b = 0) →
        ∃ (V : TopologicalSpace.OpenCover.SetOpenCover X)
          (r : TopologicalSpace.OpenCover.Refinement V.family U.family)
          (y' : totalTerm V.family K (m + 1)) (z' : totalTerm V.family L m),
          refineTotal r K (m + 1 + 1) y = -totalDifferential V.family K (m + 1) y' ∧
          refineTotal r L (m + 1) z =
            totalCoefficient V.family f (m + 1) y' + totalDifferential V.family L m z' := by
    intro k
    induction k with
    | zero =>
      intro a ha U y z _ _ hya hza
      have hy0 : y = 0 := by
        refine DFinsupp.ext fun b => ?_
        by_cases hb : b < a
        · exact hya b hb
        · exact cochains_eq_zero _ _ _ (hK _ (by omega)) _
      have hz0 : z = 0 := by
        refine DFinsupp.ext fun b => ?_
        by_cases hb : b < a
        · exact hza b hb
        · exact cochains_eq_zero _ _ _ (hL _ (by omega)) _
      refine ⟨U, TopologicalSpace.OpenCover.Refinement.refl U.family, 0, 0, ?_, ?_⟩
      · rw [hy0, map_zero, map_zero, neg_zero]
      · rw [hz0, map_zero, map_zero, map_zero, add_zero]
    | succ k ih =>
      intro a ha
      exact staircase_step f hf hKbot hLbot m a (ih (a + 1) (by omega))
  exact key ((m + 2 - min bK bL).toNat + 1) 0 (by omega) U y z hy hyz
    (fun b hb => absurd hb (Nat.not_lt_zero _)) (fun b hb => absurd hb (Nat.not_lt_zero _))

/-! ## Cycle classes in total cohomology -/

/-- The difference of two cocycle classes is the class of the difference. -/
private theorem shortCycleClass_sub' (S : ShortComplex AddCommGrpCat.{u}) (z z' : S.X₂)
    (hz : S.g z = 0) (hz' : S.g z' = 0) (hzz' : S.g (z - z') = 0) :
    ShortComplex.shortCycleClass S z hz - ShortComplex.shortCycleClass S z' hz' =
      ShortComplex.shortCycleClass S (z - z') hzz' := by
  unfold ShortComplex.shortCycleClass
  rw [← map_sub, ← map_sub]
  rfl

/-- The class of a total cocycle in the total cohomology. -/
def totalCycleClass {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) (q : ℤ)
    (x : totalTerm U K (q + 1)) (hx : totalDifferential U K (q + 1) x = 0) :
    (totalComplex U K).homology (q + 1) :=
  ShortComplex.shortCycleClass ((totalComplex U K).sc (q + 1)) x (by
    change (totalComplex U K).d (q + 1) ((ComplexShape.up ℤ).next (q + 1)) x = 0
    rw [CochainComplex.next, totalComplex_d]
    exact hx)

/-- Every total cohomology class is the class of a total cocycle. -/
theorem totalCycleClass_surjective {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) (q : ℤ)
    (w : (totalComplex U K).homology (q + 1)) :
    ∃ (x : totalTerm U K (q + 1)) (hx : totalDifferential U K (q + 1) x = 0),
      totalCycleClass U K q x hx = w := by
  obtain ⟨x, hx, rfl⟩ := ShortComplex.shortCycleClass_surjective _ w
  have hx' : totalDifferential U K (q + 1) x = 0 := by
    change (totalComplex U K).d (q + 1) ((ComplexShape.up ℤ).next (q + 1)) x = 0 at hx
    rw [CochainComplex.next, totalComplex_d] at hx
    exact hx
  exact ⟨x, hx', rfl⟩

/-- The class of a total cocycle vanishes exactly when it is a total coboundary. -/
theorem totalCycleClass_eq_zero_iff {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) (q : ℤ)
    (x : totalTerm U K (q + 1)) (hx : totalDifferential U K (q + 1) x = 0) :
    totalCycleClass U K q x hx = 0 ↔ ∃ b : totalTerm U K q, totalDifferential U K q b = x := by
  refine (ShortComplex.shortCycleClass_eq_zero_iff _ _ _).trans ?_
  change (∃ a : (totalComplex U K).X ((ComplexShape.up ℤ).prev (q + 1)),
    (totalComplex U K).d ((ComplexShape.up ℤ).prev (q + 1)) (q + 1) a = x) ↔ _
  rw [CochainComplex.prev, add_sub_cancel_right, totalComplex_d]
  rfl

/-- Two total cocycles differing by a total coboundary have the same class. -/
theorem totalCycleClass_eq_of_sub {X : TopCat.{u}} {ι : Type u} (U : ι → Opens X)
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) (q : ℤ)
    (x x' : totalTerm U K (q + 1)) (hx : totalDifferential U K (q + 1) x = 0)
    (hx' : totalDifferential U K (q + 1) x' = 0) (b : totalTerm U K q)
    (hb : totalDifferential U K q b = x - x') :
    totalCycleClass U K q x hx = totalCycleClass U K q x' hx' := by
  rw [← sub_eq_zero]
  have hsub : totalCycleClass U K q x hx - totalCycleClass U K q x' hx' =
      totalCycleClass U K q (x - x') (by rw [map_sub, hx, hx', sub_zero]) := by
    exact shortCycleClass_sub' _ _ _ _ _ _
  rw [hsub, totalCycleClass_eq_zero_iff]
  exact ⟨b, hb⟩

/-- A morphism of total complexes sends the class of a total cocycle to the class of its image. -/
theorem homologyMap_totalCycleClass {X : TopCat.{u}} {ι κ : Type u} {U : ι → Opens X}
    {V : κ → Opens X} {K L : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ}
    (φ : totalComplex U K ⟶ totalComplex V L) (q : ℤ)
    (x : totalTerm U K (q + 1)) (hx : totalDifferential U K (q + 1) x = 0)
    (hφx : totalDifferential V L (q + 1) (φ.f (q + 1) x) = 0) :
    HomologicalComplex.homologyMap φ (q + 1) (totalCycleClass U K q x hx) =
      totalCycleClass V L q (φ.f (q + 1) x) hφx :=
  ShortComplex.shortHomologyMap_cycleClass
    ((HomologicalComplex.shortComplexFunctor _ _ (q + 1)).map φ) x _ _

/-! ## Consequences of the staircase on total cohomology -/

/-- Every total cohomology class with values in `L` becomes, after refinement, the image of a
total cohomology class with values in `K`. -/
theorem exists_refinement_lift {X : TopCat.{u}} [ParacompactSpace X] [T2Space X]
    {K L : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ} (f : K ⟶ L)
    (hf : IsConeLocallyExact f) (bK bL : ℤ)
    (hK : ∀ i, i < bK → ∀ (W : Opens X) (x : (K.X i).obj (op W)), x = 0)
    (hL : ∀ i, i < bL → ∀ (W : Opens X) (x : (L.X i).obj (op W)), x = 0)
    (hKbot : ∀ i (x : (K.X i).obj (op ⊥)), x = 0) (hLbot : ∀ i (x : (L.X i).obj (op ⊥)), x = 0)
    (q : ℤ) (U : TopologicalSpace.OpenCover.SetOpenCover X)
    (w : (totalComplex U.family L).homology (q + 1)) :
    ∃ (V : TopologicalSpace.OpenCover.SetOpenCover X)
      (r : TopologicalSpace.OpenCover.Refinement V.family U.family)
      (c : (totalComplex V.family K).homology (q + 1)),
      HomologicalComplex.homologyMap (totalCoefficientMap f V) (q + 1) c =
        HomologicalComplex.homologyMap (refinementMap r L) (q + 1) w := by
  obtain ⟨z, hz, rfl⟩ := totalCycleClass_surjective U.family L q w
  obtain ⟨V, r, y', z', e1, e2⟩ := exists_refinement_cone_coboundary f hf bK bL hK hL hKbot hLbot
    q U 0 z (map_zero _) (by rw [map_zero, zero_add]; exact hz)
  have hy' : totalDifferential V.family K (q + 1) y' = 0 := by
    rw [map_zero] at e1
    exact neg_eq_zero.mp e1.symm
  have hFy : totalDifferential V.family L (q + 1) ((totalCoefficientMap f V).f (q + 1) y') = 0 := by
    change totalDifferential V.family L (q + 1) (totalCoefficient V.family f (q + 1) y') = 0
    rw [← totalCoefficient_totalDifferential_apply, hy', map_zero]
  have hRz : totalDifferential V.family L (q + 1) ((refinementMap r L).f (q + 1) z) = 0 := by
    change totalDifferential V.family L (q + 1) (refineTotal r L (q + 1) z) = 0
    rw [← refineTotal_totalDifferential_apply, hz, map_zero]
  refine ⟨V, r, totalCycleClass V.family K q y' hy', ?_⟩
  rw [homologyMap_totalCycleClass _ _ _ _ hFy, homologyMap_totalCycleClass _ _ _ _ hRz]
  refine totalCycleClass_eq_of_sub _ _ _ _ _ _ _ (-z') ?_
  change totalDifferential V.family L q (-z') =
    totalCoefficient V.family f (q + 1) y' - refineTotal r L (q + 1) z
  rw [e2, map_neg]
  abel

/-- A total cohomology class with values in `K` whose image with values in `L` vanishes becomes
zero after refinement. -/
theorem exists_refinement_eq_zero {X : TopCat.{u}} [ParacompactSpace X] [T2Space X]
    {K L : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ} (f : K ⟶ L)
    (hf : IsConeLocallyExact f) (bK bL : ℤ)
    (hK : ∀ i, i < bK → ∀ (W : Opens X) (x : (K.X i).obj (op W)), x = 0)
    (hL : ∀ i, i < bL → ∀ (W : Opens X) (x : (L.X i).obj (op W)), x = 0)
    (hKbot : ∀ i (x : (K.X i).obj (op ⊥)), x = 0) (hLbot : ∀ i (x : (L.X i).obj (op ⊥)), x = 0)
    (m : ℤ) (U : TopologicalSpace.OpenCover.SetOpenCover X)
    (c : (totalComplex U.family K).homology (m + 1 + 1))
    (hc : HomologicalComplex.homologyMap (totalCoefficientMap f U) (m + 1 + 1) c = 0) :
    ∃ (V : TopologicalSpace.OpenCover.SetOpenCover X)
      (r : TopologicalSpace.OpenCover.Refinement V.family U.family),
      HomologicalComplex.homologyMap (refinementMap r K) (m + 1 + 1) c = 0 := by
  obtain ⟨x, hx, rfl⟩ := totalCycleClass_surjective U.family K (m + 1) c
  have hFx : totalDifferential U.family L (m + 1 + 1)
      ((totalCoefficientMap f U).f (m + 1 + 1) x) = 0 := by
    change totalDifferential U.family L (m + 1 + 1) (totalCoefficient U.family f (m + 1 + 1) x) = 0
    rw [← totalCoefficient_totalDifferential_apply, hx, map_zero]
  rw [homologyMap_totalCycleClass _ _ _ _ hFx] at hc
  obtain ⟨b, hb⟩ := (totalCycleClass_eq_zero_iff _ _ _ _ _).mp hc
  obtain ⟨V, r, y', z', e1, -⟩ := exists_refinement_cone_coboundary f hf bK bL hK hL hKbot hLbot
    m U x (-b) hx (by
      rw [map_neg, hb]
      exact add_neg_cancel _)
  have hRx : totalDifferential V.family K (m + 1 + 1) ((refinementMap r K).f (m + 1 + 1) x) = 0 := by
    change totalDifferential V.family K (m + 1 + 1) (refineTotal r K (m + 1 + 1) x) = 0
    rw [← refineTotal_totalDifferential_apply, hx, map_zero]
  refine ⟨V, r, (homologyMap_totalCycleClass _ _ _ _ hRx).trans
    ((totalCycleClass_eq_zero_iff _ _ _ _ _).mpr ⟨-y', ?_⟩)⟩
  change totalDifferential V.family K (m + 1) (-y') = refineTotal r K (m + 1 + 1) x
  rw [e1, map_neg]

/-- An element of a zero abelian group is zero. -/
private theorem eq_zero_of_isZero' {G : AddCommGrpCat.{u}} (h : IsZero G) (x : G) : x = 0 := by
  have e := ConcreteCategory.congr_hom (h.eq_of_src (𝟙 G) 0) x
  simpa using e

/-- The mapping cone of `g ∘ η_K` is locally exact on sections. -/
theorem isConeLocallyExact {X : TopCat.{u}} (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ)
    (J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ) (g : sheafifiedComplex K ⟶ J)
    [QuasiIso g] :
    IsConeLocallyExact (sheafificationUnit K ≫
      ((TopCat.Sheaf.forget AddCommGrpCat.{u} X).mapHomologicalComplex (ComplexShape.up ℤ)).map g) := by
  intro p q r t hp hr ht V k l hk hkl x hx
  obtain rfl : p = q + 1 := hp
  obtain rfl : r = q + 2 := by omega
  obtain rfl : t = q - 1 := by omega
  exact cone_locally_exact K J g q V k l hk hkl x hx

/-- For a bounded below complex `K` of presheaves vanishing on the empty open, on a compact
Hausdorff space, and a bounded below injective resolution `g : K^sh → J`, the comparison
`H^n_ref(K) → H^n(Γ(X, J))` is an isomorphism. Surjectivity: the augmentation of a cocycle of global
sections becomes, after refinement, the image of a total cocycle of `K` up to a total coboundary.
Injectivity: a total cocycle of `K` whose image is a coboundary becomes a coboundary after
refinement. Both follow from the staircase `exists_refinement_cone_coboundary` applied to
`g ∘ η_K`, whose mapping cone is locally exact. -/
theorem totalComparison_isIso {X : TopCat.{u}} [CompactSpace X] [T2Space X] (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ)
    (bound : ℤ) (hbound : ∀ n, n < bound → IsZero (K.X n))
    (hreduced : ∀ n, IsZero ((K.X n).obj (op ⊥)))
    (J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ) (g : sheafifiedComplex K ⟶ J) [QuasiIso g]
    (Jbound : ℤ) (hJbound : ∀ n, n < Jbound → IsZero (J.X n))
    (hinjective : ∀ n, Injective (J.X n)) (n : ℤ) :
    IsIso (totalComparison K bound hbound hreduced J g Jbound hJbound hinjective n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 := ⟨n - 2, by omega⟩
  have hf := isConeLocallyExact K J g
  have hK : ∀ i, i < bound → ∀ (W : Opens X) (x : (K.X i).obj (op W)), x = 0 :=
    fun i hi W x => eq_zero_of_isZero' ((hbound i hi).obj (op W)) x
  have hL : ∀ i, i < Jbound → ∀ (W : Opens X)
      (x : ((((TopCat.Sheaf.forget AddCommGrpCat.{u} X).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj J).X i).obj (op W)), x = 0 :=
    fun i hi W x => eq_zero_of_isZero'
      (((TopCat.Sheaf.forget AddCommGrpCat.{u} X).map_isZero (hJbound i hi)).obj (op W)) x
  have hKbot : ∀ i (x : (K.X i).obj (op ⊥)), x = 0 := fun i x => eq_zero_of_isZero' (hreduced i) x
  have hLbot : ∀ i (x : ((((TopCat.Sheaf.forget AddCommGrpCat.{u} X).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj J).X i).obj (op ⊥)), x = 0 :=
    fun i x => eq_zero_of_isZero' (TopCat.Sheaf.isTerminalOfEmpty (J.X i)).isZero x
  have hcover : ∀ (U : TopologicalSpace.OpenCover.SetOpenCover X)
      (c : (totalComplex U.family K).homology (m + 1 + 1)),
      totalComparison K bound hbound hreduced J g Jbound hJbound hinjective (m + 1 + 1)
        (colimit.ι (cohomologySystem K (m + 1 + 1)) U c) =
      @CategoryTheory.inv _ _ _ _ (HomologicalComplex.homologyMap (sectionAugmentation J U) (m + 1 + 1))
        (sectionAugmentation_isIso J Jbound hJbound hinjective U (m + 1 + 1))
        (HomologicalComplex.homologyMap (totalCoefficientMap (sheafificationUnit K ≫
          ((TopCat.Sheaf.forget AddCommGrpCat.{u} X).mapHomologicalComplex
            (ComplexShape.up ℤ)).map g) U) (m + 1 + 1) c) := fun U c =>
    ConcreteCategory.congr_hom (totalComparison_on_cover K bound hbound hreduced J g Jbound
      hJbound hinjective (m + 1 + 1) U) c
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · apply (injective_iff_map_eq_zero
      (totalComparison K bound hbound hreduced J g Jbound hJbound hinjective (m + 1 + 1)).hom).mpr
    intro e he
    obtain ⟨U, c, rfl⟩ := Concrete.colimit_exists_rep (cohomologySystem K (m + 1 + 1)) e
    have hiso := sectionAugmentation_isIso J Jbound hJbound hinjective U (m + 1 + 1)
    have hFc : HomologicalComplex.homologyMap (totalCoefficientMap (sheafificationUnit K ≫
        ((TopCat.Sheaf.forget AddCommGrpCat.{u} X).mapHomologicalComplex
          (ComplexShape.up ℤ)).map g) U) (m + 1 + 1) c = 0 := by
      have e := congrArg (HomologicalComplex.homologyMap (sectionAugmentation J U) (m + 1 + 1))
        ((hcover U c).symm.trans he)
      have key : ∀ y, HomologicalComplex.homologyMap (sectionAugmentation J U) (m + 1 + 1)
          (inv (HomologicalComplex.homologyMap (sectionAugmentation J U) (m + 1 + 1)) y) = y :=
        fun y => by rw [← ConcreteCategory.comp_apply, IsIso.inv_hom_id, ConcreteCategory.id_apply]
      rw [map_zero] at e
      exact (key _).symm.trans e
    obtain ⟨V, r, hr⟩ := exists_refinement_eq_zero _ hf bound Jbound hK hL hKbot hLbot m U c hFc
    have hUV : U ≤ V := ⟨r⟩
    rw [← colimit.w_apply (cohomologySystem K (m + 1 + 1)) (homOfLE hUV) c]
    change colimit.ι (cohomologySystem K (m + 1 + 1)) V (HomologicalComplex.homologyMap
      (refinementMap (TopologicalSpace.OpenCover.SetOpenCover.refinementOfLE
        (homOfLE hUV).le) K) (m + 1 + 1) c) = 0
    rw [homologyMap_refinementMap_eq _ r, hr]
    exact map_zero _
  · intro c
    let U : TopologicalSpace.OpenCover.SetOpenCover X :=
      TopologicalSpace.OpenCover.SetOpenCover.singletonTop
    obtain ⟨V, r, d, hd⟩ := exists_refinement_lift _ hf bound Jbound hK hL hKbot hLbot (m + 1) U
      (HomologicalComplex.homologyMap (sectionAugmentation J U) (m + 1 + 1) c)
    have haug : HomologicalComplex.homologyMap (refinementMap r (underlyingComplex J)) (m + 1 + 1)
        (HomologicalComplex.homologyMap (sectionAugmentation J U) (m + 1 + 1) c) =
        HomologicalComplex.homologyMap (sectionAugmentation J V) (m + 1 + 1) c := by
      rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.homologyMap_comp,
        sectionAugmentation_refinementMap]
    refine ⟨colimit.ι (cohomologySystem K (m + 1 + 1)) V d, ?_⟩
    have hiso := sectionAugmentation_isIso J Jbound hJbound hinjective V (m + 1 + 1)
    have key : ∀ y, inv (HomologicalComplex.homologyMap (sectionAugmentation J V) (m + 1 + 1))
        (HomologicalComplex.homologyMap (sectionAugmentation J V) (m + 1 + 1) y) = y :=
      fun y => by rw [← ConcreteCategory.comp_apply, IsIso.hom_inv_id, ConcreteCategory.id_apply]
    refine (hcover V d).trans ?_
    refine Eq.trans ?_ (key c)
    exact congrArg _ (hd.trans haug)

end TopologicalSpace.OpenCover.FullCech
