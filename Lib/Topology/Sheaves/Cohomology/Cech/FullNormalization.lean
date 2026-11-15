/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Algebra.Homology.CocycleClass
public import Lib.Topology.Sheaves.Cohomology.Cech.CohomologySystem
public import Lib.Topology.Sheaves.Cohomology.Cech.Coefficients
public import Lib.Topology.Sheaves.Cohomology.Cech.Colimit
public import Lib.Topology.Sheaves.Cohomology.Cech.ConnectingHom
public import Lib.Topology.Sheaves.Cohomology.Cech.FullAlternation
public import Lib.Topology.Sheaves.Cohomology.Cech.FullRefinement
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# The full Čech complex of a set-valued cover and its projection to the ordered complex

For a set-valued open cover the full Čech complex is indexed by all tuples of members, while the
normalized alternating complex is indexed by the strictly increasing tuples with respect to the
chosen well-order on the members.  Evaluating a full cochain on the strictly increasing tuples
is a morphism of complexes from the full to the normalized alternating complex (Godement,
*Topologie algébrique et théorie des faisceaux*, II.5.2; Stacks Project, Tag 01FG).

## Main definitions

* `complex`: the full Čech complex of a set-valued cover.
* `toOrdered`: the projection to the normalized alternating complex.
* `fromOrdered`: the alternating extension of normalized cochains to all tuples.
* `toOrderedHomotopyEquiv`: the projection is a homotopy equivalence with inverse the
  alternating extension; the homotopy is the alternation homotopy `alternationHomotopy`.
* `toOrderedRefinementHomotopy`: the projection intertwines the refinement maps of the full and
  of the normalized complexes up to homotopy.
-/

@[expose] public noncomputable section

set_option warningAsError true
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u v w

namespace TopologicalSpace.OpenCover.FullCech

variable {X : TopCat.{u}}

/-- The full Čech complex of a set-valued open cover with values in a presheaf. -/
def complex (P : TopCat.Presheaf AddCommGrpCat.{u} X) (U : TopologicalSpace.OpenCover.SetOpenCover X) : CochainComplex AddCommGrpCat.{u} ℕ :=
  CochainComplex.of (fun a => AddCommGrpCat.of (cochains U.family P a))
    (fun a => AddCommGrpCat.ofHom (differential U.family P a)) (fun a => by
      apply AddCommGrpCat.hom_ext
      exact AddMonoidHom.ext fun z => differential_differential U.family P a z)

/-- The terms of the full Čech complex. -/
@[simp]
theorem complex_X (P : TopCat.Presheaf AddCommGrpCat.{u} X)
    (U : TopologicalSpace.OpenCover.SetOpenCover X) (a : ℕ) :
    (complex P U).X a = AddCommGrpCat.of (cochains U.family P a) :=
  rfl

/-- The differential of the full Čech complex. -/
@[simp]
theorem complex_d (P : TopCat.Presheaf AddCommGrpCat.{u} X)
    (U : TopologicalSpace.OpenCover.SetOpenCover X) (a : ℕ) :
    (complex P U).d a (a + 1) = AddCommGrpCat.ofHom (differential U.family P a) := by
  dsimp only [complex]
  exact CochainComplex.of_d _ _ a

/-- A finite sum of morphisms of abelian groups evaluates termwise. -/
private theorem sum_apply {M N : AddCommGrpCat.{u}} {κ : Type v} (s : Finset κ) (f : κ → (M ⟶ N))
    (x : M) : (∑ k ∈ s, f k) x = ∑ k ∈ s, f k x := by
  change (AddCommGrpCat.homAddEquiv (∑ k ∈ s, f k)) x = _
  rw [map_sum, AddMonoidHom.finsetSum_apply]
  rfl

/-- Evaluation of a full cochain on a strictly increasing tuple, as a morphism of abelian
groups. -/
def evaluate (P : TopCat.Presheaf AddCommGrpCat.{u} X)
    (U : TopologicalSpace.OpenCover.SetOpenCover X) (a : ℕ)
    (σ : TopologicalSpace.OpenCover.OrderedSimplex U.Index a) :
    AddCommGrpCat.of (cochains U.family P a) ⟶ P.obj (op (σ.intersection U.family)) :=
  AddCommGrpCat.ofHom
    { toFun := fun z : cochains U.family P a => z σ
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

/-- The evaluations assemble into the map to the normalized cochain object. -/
private theorem lift_π (P : TopCat.Presheaf AddCommGrpCat.{u} X)
    (U : TopologicalSpace.OpenCover.SetOpenCover X) (a : ℕ)
    (σ : TopologicalSpace.OpenCover.OrderedSimplex U.Index a) :
    Limits.Pi.lift (evaluate P U a) ≫ OrderedCech.π P U.family a σ = evaluate P U a σ :=
  Limits.Pi.lift_π _ _

/-- The face of a strictly increasing tuple is its face as an index tuple, so the two restricted
evaluations agree. -/
private theorem evaluate_face (P : TopCat.Presheaf AddCommGrpCat.{u} X)
    (U : TopologicalSpace.OpenCover.SetOpenCover X) (a : ℕ)
    (σ : TopologicalSpace.OpenCover.OrderedSimplex U.Index (a + 1)) (k : Fin (a + 2))
    (z : cochains U.family P a) :
    P.map (σ.faceHom U.family k).op (z (σ.face k)) =
      P.map (IndexTuple.faceHom U.family σ k).op (z (IndexTuple.face σ k)) :=
  congrArg (fun h : σ.intersection U.family ⟶ (σ.face k).intersection U.family =>
    P.map h.op (z (σ.face k))) (Subsingleton.elim _ _)

/-- Evaluation on strictly increasing tuples intertwines the full and the normalized Čech
differentials. -/
theorem evaluate_differential (P : TopCat.Presheaf AddCommGrpCat.{u} X)
    (U : TopologicalSpace.OpenCover.SetOpenCover X) (a : ℕ) :
    Limits.Pi.lift (evaluate P U a) ≫ OrderedCech.differential P U.family a =
      AddCommGrpCat.ofHom (differential U.family P a) ≫ Limits.Pi.lift (evaluate P U (a + 1)) := by
  apply Limits.Pi.hom_ext
  intro σ
  rw [Category.assoc, Category.assoc, Limits.Pi.lift_π]
  change Limits.Pi.lift (evaluate P U a) ≫ OrderedCech.differential P U.family a ≫
    OrderedCech.π P U.family (a + 1) σ = AddCommGrpCat.ofHom (differential U.family P a) ≫
      evaluate P U (a + 1) σ
  rw [OrderedCech.differential_π, Preadditive.comp_sum]
  simp only [Preadditive.comp_zsmul, ← Category.assoc, lift_π]
  apply AddCommGrpCat.hom_ext
  refine AddMonoidHom.ext fun z => ?_
  change (∑ k : Fin (a + 2), (-1 : ℤ) ^ (k : ℕ) •
      (evaluate P U a (σ.face k) ≫ P.map (σ.faceHom U.family k).op)) z =
    differential U.family P a z σ
  rw [sum_apply, differential_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact congrArg (fun y => (-1 : ℤ) ^ (k : ℕ) • y) (evaluate_face P U a σ k z)

/-- The projection from the full Čech complex of a set-valued cover to its normalized alternating
complex: evaluation on the strictly increasing tuples. -/
def toOrdered (P : TopCat.Presheaf AddCommGrpCat.{u} X) (U : TopologicalSpace.OpenCover.SetOpenCover X) : complex P U ⟶ TopologicalSpace.OpenCover.SetOpenCover.normalizedCechComplex P U :=
  CochainComplex.ofHom (fun a => Limits.Pi.lift (evaluate P U a)) (fun a => by
    rw [complex_d]
    change Limits.Pi.lift (evaluate P U a) ≫ (OrderedCech.complex P U.family).d a (a + 1) = _
    rw [OrderedCech.complex_d]
    exact evaluate_differential P U a)

/-- The projection to the normalized alternating complex evaluates a full cochain on each
strictly increasing tuple. -/
theorem toOrdered_component (P : TopCat.Presheaf AddCommGrpCat.{u} X) (U : TopologicalSpace.OpenCover.SetOpenCover X) (a : ℕ)
    (z : cochains U.family P a) (i : TopologicalSpace.OpenCover.OrderedSimplex U.Index a) :
    (TopologicalSpace.OpenCover.OrderedCech.π P U.family a i) ((toOrdered P U).f a z) = z i := by
  change (Limits.Pi.lift (evaluate P U a) ≫ OrderedCech.π P U.family a i) z = z i
  exact ConcreteCategory.congr_hom (lift_π P U a i) z

/-! ## Refinement of full complexes and classes in the refinement limit -/

/-- The morphism of full Čech complexes induced by a refinement of set-valued covers: pullback
of cochains along the chosen indices. -/
def coefficientRefinementMap (P : TopCat.Presheaf AddCommGrpCat.{u} X) {U V : TopologicalSpace.OpenCover.SetOpenCover X} (r : TopologicalSpace.OpenCover.Refinement V.family U.family) : complex P U ⟶ complex P V :=
  CochainComplex.ofHom (fun a => AddCommGrpCat.ofHom (refine r P a)) (fun a => by
    rw [complex_d, complex_d]
    apply AddCommGrpCat.hom_ext
    exact (refine_differential r P a).symm)

/-- The class in the refinement limit of Čech cohomology represented by a full cocycle on a
set-valued cover: project to the normalized alternating complex and pass to the limit. -/
def classToRefined {X : TopCat.{0}} (P : TopCat.Presheaf AddCommGrpCat.{0} X) (U : TopologicalSpace.OpenCover.SetOpenCover X) (a : ℕ)
    (z : cochains U.family P a) (hz : differential U.family P a z = 0) :
    TopologicalSpace.OpenCover.SetOpenCover.cechCohomology (A := AddCommGrpCat.{0}) P a :=
  TopologicalSpace.OpenCover.SetOpenCover.toCechCohomology P a U
    (HomologicalComplex.homologyMap (toOrdered P U) a
      (CochainCocycle.cocycleClass (complex P U) a
        (CochainCocycle.mkCocycle (complex P U) a z (by
          rw [complex_d]
          exact hz))))

/-! ## The alternating extension and the homotopy equivalence -/

/-- An integer multiple of a morphism of abelian groups evaluates pointwise. -/
private theorem zsmul_apply {M N : AddCommGrpCat.{u}} (n : ℤ) (f : M ⟶ N) (x : M) :
    (n • f) x = n • f x :=
  rfl

/-- The alternating extension of a normalized cochain to all tuples, in one degree. -/
def fromOrderedDegree (P : TopCat.Presheaf AddCommGrpCat.{u} X)
    (U : TopologicalSpace.OpenCover.SetOpenCover X) (a : ℕ) :
    (TopologicalSpace.OpenCover.SetOpenCover.normalizedCechComplex P U).X a ⟶
      AddCommGrpCat.of (cochains U.family P a) :=
  AddCommGrpCat.ofHom
    { toFun := fun c f => OrderedCech.alternatingEvaluation P U.family a f c
      map_zero' := by
        funext f
        exact map_zero _
      map_add' := fun c c' => by
        funext f
        exact map_add _ _ _ }

/-- The alternating extension evaluates by the alternating evaluation. -/
theorem fromOrderedDegree_apply (P : TopCat.Presheaf AddCommGrpCat.{u} X)
    (U : TopologicalSpace.OpenCover.SetOpenCover X) (a : ℕ)
    (c : (TopologicalSpace.OpenCover.SetOpenCover.normalizedCechComplex P U).X a)
    (f : Fin (a + 1) → U.Index) :
    fromOrderedDegree P U a c f = OrderedCech.alternatingEvaluation P U.family a f c :=
  rfl

/-- The alternating extension intertwines the normalized and the full Čech differentials. -/
theorem fromOrderedDegree_differential (P : TopCat.Presheaf AddCommGrpCat.{u} X)
    (U : TopologicalSpace.OpenCover.SetOpenCover X) (a : ℕ) :
    fromOrderedDegree P U a ≫ AddCommGrpCat.ofHom (differential U.family P a) =
      OrderedCech.differential P U.family a ≫ fromOrderedDegree P U (a + 1) := by
  apply AddCommGrpCat.hom_ext
  refine AddMonoidHom.ext fun c => funext fun f => ?_
  change differential U.family P a (fromOrderedDegree P U a c) f =
    (OrderedCech.differential P U.family a ≫ OrderedCech.alternatingEvaluation P U.family (a + 1) f) c
  rw [OrderedCech.differential_comp_alternatingEvaluation, sum_apply, differential_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [zsmul_apply]
  rfl

/-- The alternating extension of normalized cochains to all tuples, a morphism from the normalized
alternating complex to the full Čech complex. -/
def fromOrdered (P : TopCat.Presheaf AddCommGrpCat.{u} X)
    (U : TopologicalSpace.OpenCover.SetOpenCover X) :
    TopologicalSpace.OpenCover.SetOpenCover.normalizedCechComplex P U ⟶ complex P U :=
  CochainComplex.ofHom (fun a => fromOrderedDegree P U a) (fun a => by
    rw [complex_d]
    change _ = (OrderedCech.complex P U.family).d a (a + 1) ≫ _
    rw [OrderedCech.complex_d]
    exact fromOrderedDegree_differential P U a)

/-- The projection of the alternating extension of a normalized cochain is the cochain. -/
theorem fromOrdered_toOrdered (P : TopCat.Presheaf AddCommGrpCat.{u} X)
    (U : TopologicalSpace.OpenCover.SetOpenCover X) :
    fromOrdered P U ≫ toOrdered P U = 𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro a
  apply Limits.Pi.hom_ext
  intro σ
  apply AddCommGrpCat.hom_ext
  refine AddMonoidHom.ext fun c => ?_
  change OrderedCech.π P U.family a σ ((toOrdered P U).f a (fromOrderedDegree P U a c)) =
    OrderedCech.π P U.family a σ c
  rw [toOrdered_component, fromOrderedDegree_apply]
  exact ConcreteCategory.congr_hom (OrderedCech.alternatingEvaluation_ordered P U.family a σ) c

/-- The alternating extension of the projection of a full cochain is its alternation. -/
theorem toOrdered_fromOrdered_f (P : TopCat.Presheaf AddCommGrpCat.{u} X)
    (U : TopologicalSpace.OpenCover.SetOpenCover X) (a : ℕ) :
    (toOrdered P U ≫ fromOrdered P U).f a = AddCommGrpCat.ofHom (alternation U.family P a) := by
  apply AddCommGrpCat.hom_ext
  refine AddMonoidHom.ext fun (z : cochains U.family P a) => funext fun f => ?_
  change OrderedCech.alternatingEvaluation P U.family a f ((toOrdered P U).f a z) =
    alternation U.family P a z f
  by_cases hf : Function.Injective f
  · have h : IndexTuple.intersection U.family f ≤
        IndexTuple.intersection U.family (f ∘ Tuple.sort f) :=
      intersection_le_of_mem_range U.family f _ fun j => ⟨_, rfl⟩
    rw [OrderedCech.alternatingEvaluation_of_injective P U.family a f hf,
      alternation_apply_of_injective U.family P z f hf h, zsmul_apply]
    congr 1
    change P.map _ (OrderedCech.π P U.family a (IndexTuple.sortedSimplex f hf)
      ((toOrdered P U).f a z)) = _
    rw [toOrdered_component]
    exact congrArg (fun g => (P.map g) (z (f ∘ Tuple.sort f)))
      (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
  · rw [OrderedCech.alternatingEvaluation_of_not_injective P U.family a f hf,
      alternation_apply_of_not_injective U.family P z f hf]
    rfl

/-- The degree-lowering maps of the alternation homotopy on the full Čech complex. -/
def alternationHom (P : TopCat.Presheaf AddCommGrpCat.{u} X)
    (U : TopologicalSpace.OpenCover.SetOpenCover X) :
    ∀ i j, (ComplexShape.up ℕ).Rel j i → ((complex P U).X i ⟶ (complex P U).X j) :=
  fun i j hji => match i, hji with
    | _, rfl => AddCommGrpCat.ofHom (alternationHomotopy U.family P j)

/-- The identity minus the alternation of the full Čech complex is null-homotopic through the
alternation homotopy. -/
theorem id_sub_alternation (P : TopCat.Presheaf AddCommGrpCat.{u} X)
    (U : TopologicalSpace.OpenCover.SetOpenCover X) :
    𝟙 (complex P U) - toOrdered P U ≫ fromOrdered P U =
      Homotopy.nullHomotopicMap' (alternationHom P U) := by
  apply HomologicalComplex.hom_ext
  intro a
  rw [HomologicalComplex.sub_f_apply, HomologicalComplex.id_f, toOrdered_fromOrdered_f]
  cases a with
  | zero =>
    rw [Homotopy.nullHomotopicMap'_f_of_not_rel_right (show (ComplexShape.up ℕ).Rel 0 1 from rfl)
      (fun l hl => Nat.succ_ne_zero l hl), complex_d]
    apply AddCommGrpCat.hom_ext
    refine AddMonoidHom.ext fun (z : cochains U.family P 0) => ?_
    change z - alternation U.family P 0 z = alternationHomotopy U.family P 0 (differential U.family P 0 z)
    rw [alternation_zero, alternationHomotopy_zero]
    exact sub_self z
  | succ a =>
    rw [Homotopy.nullHomotopicMap'_f (show (ComplexShape.up ℕ).Rel a (a + 1) from rfl)
      (show (ComplexShape.up ℕ).Rel (a + 1) (a + 2) from rfl), complex_d, complex_d]
    apply AddCommGrpCat.hom_ext
    refine AddMonoidHom.ext fun (z : cochains U.family P (a + 1)) => ?_
    change z - alternation U.family P (a + 1) z =
      alternationHomotopy U.family P (a + 1) (differential U.family P (a + 1) z) +
        differential U.family P a (alternationHomotopy U.family P a z)
    rw [alternationHomotopy_spec]

/-- The identity of the full Čech complex is homotopic to its alternation, the composite of the
projection to the normalized complex with the alternating extension (Stacks Project,
Tag 01FG). -/
def toOrderedHomotopy (P : TopCat.Presheaf AddCommGrpCat.{u} X)
    (U : TopologicalSpace.OpenCover.SetOpenCover X) :
    _root_.Homotopy (𝟙 (complex P U)) (toOrdered P U ≫ fromOrdered P U) :=
  Homotopy.equivSubZero.symm
    ((Homotopy.ofEq (id_sub_alternation P U)).trans (Homotopy.nullHomotopy' _))

/-- The projection from the full Čech complex to the normalized alternating complex is a homotopy
equivalence with inverse the alternating extension. -/
def toOrderedHomotopyEquiv (P : TopCat.Presheaf AddCommGrpCat.{u} X)
    (U : TopologicalSpace.OpenCover.SetOpenCover X) :
    HomotopyEquiv (complex P U) (TopologicalSpace.OpenCover.SetOpenCover.normalizedCechComplex P U) where
  hom := toOrdered P U
  inv := fromOrdered P U
  homotopyHomInvId := (toOrderedHomotopy P U).symm
  homotopyInvHomId := Homotopy.ofEq (fromOrdered_toOrdered P U)

/-- The projection from the full Čech complex to the normalized alternating complex is a
quasi-isomorphism. -/
theorem toOrdered_quasiIso {X : TopCat.{u}} (P : TopCat.Presheaf AddCommGrpCat.{u} X) (U : TopologicalSpace.OpenCover.SetOpenCover X) : QuasiIso (toOrdered P U) :=
  HomotopyEquiv.quasiIso_hom (toOrderedHomotopyEquiv P U)

/-- The refinement map of normalized complexes is the alternating extension, followed by the
refinement map of full complexes and the projection. -/
theorem refinementMap_eq_fromOrdered (P : TopCat.Presheaf AddCommGrpCat.{u} X)
    {U V : TopologicalSpace.OpenCover.SetOpenCover X}
    (r : TopologicalSpace.OpenCover.Refinement V.family U.family) :
    TopologicalSpace.OpenCover.OrderedCech.refinementMap P r =
      fromOrdered P U ≫ coefficientRefinementMap P r ≫ toOrdered P V := by
  apply HomologicalComplex.hom_ext
  intro a
  apply Limits.Pi.hom_ext
  intro σ
  change (OrderedCech.refinementMap P r).f a ≫ OrderedCech.π P V.family a σ =
    _ ≫ OrderedCech.π P V.family a σ
  rw [OrderedCech.refinementMap_f_π]
  apply AddCommGrpCat.hom_ext
  refine AddMonoidHom.ext fun c => ?_
  change P.map (r.orderedIntersectionHom σ).op (OrderedCech.alternatingEvaluation P U.family a
      (r.index ∘ σ) c) =
    OrderedCech.π P V.family a σ ((toOrdered P V).f a
      (refine r P a (fromOrderedDegree P U a c)))
  rw [toOrdered_component]
  rfl

/-- The projections to the normalized complexes intertwine the refinement maps of the full and
of the normalized Čech complexes up to homotopy. -/
def toOrderedRefinementHomotopy {X : TopCat.{u}} (P : TopCat.Presheaf AddCommGrpCat.{u} X) {U V : TopologicalSpace.OpenCover.SetOpenCover X} (r : TopologicalSpace.OpenCover.Refinement V.family U.family) :
    _root_.Homotopy (coefficientRefinementMap P r ≫ toOrdered P V)
      (toOrdered P U ≫ TopologicalSpace.OpenCover.OrderedCech.refinementMap P r) :=
  (Homotopy.ofEq (Category.id_comp _).symm).trans
    (((toOrderedHomotopy P U).compRight (coefficientRefinementMap P r ≫ toOrdered P V)).trans
      (Homotopy.ofEq (by rw [refinementMap_eq_fromOrdered, Category.assoc])))

/-- On cohomology, the projections to the normalized complexes intertwine the refinement maps of
the full and of the normalized Čech complexes. -/
theorem toOrdered_refinement_homology {X : TopCat.{u}} (P : TopCat.Presheaf AddCommGrpCat.{u} X) {U V : TopologicalSpace.OpenCover.SetOpenCover X} (r : TopologicalSpace.OpenCover.Refinement V.family U.family) (a : ℕ) :
    HomologicalComplex.homologyMap (coefficientRefinementMap P r) a ≫
      HomologicalComplex.homologyMap (toOrdered P V) a =
    HomologicalComplex.homologyMap (toOrdered P U) a ≫
      HomologicalComplex.homologyMap (TopologicalSpace.OpenCover.OrderedCech.refinementMap P r) a := by
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
  exact (toOrderedRefinementHomotopy P r).homologyMap_eq a

/-! ## Elementwise formulas for the projection to the normalized complex -/

/-- The projection of full cochains to normalized cochains commutes with the differentials. -/
theorem toOrdered_differential_apply (P : TopCat.Presheaf AddCommGrpCat.{u} X)
    (U : TopologicalSpace.OpenCover.SetOpenCover X) (a : ℕ) (z : cochains U.family P a) :
    OrderedCech.differential P U.family a ((toOrdered P U).f a z) =
      (toOrdered P U).f (a + 1) (differential U.family P a z) :=
  ConcreteCategory.congr_hom (evaluate_differential P U a) z

/-- The projection of full cochains to normalized cochains commutes with change of
coefficients. -/
theorem toOrdered_coefficientMap_apply {P Q : TopCat.Presheaf AddCommGrpCat.{u} X} (η : P ⟶ Q)
    (U : TopologicalSpace.OpenCover.SetOpenCover X) (a : ℕ) (z : cochains U.family P a) :
    OrderedCech.coefficientMapDegree η U.family a ((toOrdered P U).f a z) =
      (toOrdered Q U).f a (coefficientMap U.family η a z) := by
  apply (Limits.Concrete.productEquiv
    (fun σ : OrderedSimplex U.Index a => Q.obj (op (σ.intersection U.family)))).injective
  funext σ
  simp only [Limits.Concrete.productEquiv_apply_apply]
  change OrderedCech.π Q U.family a σ _ = OrderedCech.π Q U.family a σ _
  rw [toOrdered_component]
  refine (ConcreteCategory.congr_hom (OrderedCech.coefficientMapDegree_π η U.family a σ)
    ((toOrdered P U).f a z)).trans ?_
  change η.app _ (OrderedCech.π P U.family a σ ((toOrdered P U).f a z)) = _
  rw [toOrdered_component]
  rfl

/-- The projection of a full cocycle is a normalized cocycle. -/
theorem toOrdered_isCocycle (P : TopCat.Presheaf AddCommGrpCat.{u} X)
    (U : TopologicalSpace.OpenCover.SetOpenCover X) (a : ℕ) (z : cochains U.family P a)
    (hz : differential U.family P a z = 0) :
    (toOrdered P U).f a z ∈ AddMonoidHom.ker (OrderedCech.differential P U.family a).hom := by
  rw [AddMonoidHom.mem_ker]
  refine (toOrdered_differential_apply P U a z).trans ?_
  rw [hz]
  exact map_zero _

/-! ## Classes in the refinement limit -/

section ClassToRefined

variable {X : TopCat.{0}}

/-- The class in the refinement limit of a full cocycle is the class of its projection to the
normalized complex. -/
theorem classToRefined_eq (P : TopCat.Presheaf AddCommGrpCat.{0} X)
    (U : TopologicalSpace.OpenCover.SetOpenCover X) (a : ℕ) (z : cochains U.family P a)
    (hz : differential U.family P a z = 0) :
    classToRefined P U a z hz =
      TopologicalSpace.OpenCover.SetOpenCover.toCechCohomology P a U
        (TopologicalSpace.OpenCover.SetOpenCover.cocycleClass P U a
          ⟨(toOrdered P U).f a z, toOrdered_isCocycle P U a z hz⟩) := by
  unfold classToRefined
  congr 1
  change CohomologyLongExact.cohomologyHom (toOrdered P U) a _ = _
  rw [CochainCocycle.cohomologyHom_cocycleClass]
  rfl

/-- The class in the refinement limit of a full cocycle depends only on the cochain. -/
theorem classToRefined_congr (P : TopCat.Presheaf AddCommGrpCat.{0} X)
    (U : TopologicalSpace.OpenCover.SetOpenCover X) (a : ℕ) {z z' : cochains U.family P a}
    (h : z = z') (hz : differential U.family P a z = 0) (hz' : differential U.family P a z' = 0) :
    classToRefined P U a z hz = classToRefined P U a z' hz' := by
  subst h
  rfl

/-- Pulling a full cocycle back along a refinement does not change its class in the refinement
limit. -/
theorem classToRefined_refine (P : TopCat.Presheaf AddCommGrpCat.{0} X)
    {U V : TopologicalSpace.OpenCover.SetOpenCover X}
    (ρ : TopologicalSpace.OpenCover.Refinement V.family U.family) (a : ℕ)
    (z : cochains U.family P a) (hz : differential U.family P a z = 0)
    (hz' : differential V.family P a (refine ρ P a z) = 0) :
    classToRefined P V a (refine ρ P a z) hz' = classToRefined P U a z hz := by
  unfold classToRefined
  have e1 : CochainCocycle.cocycleClass (complex P V) a
      (CochainCocycle.mkCocycle (complex P V) a (refine ρ P a z) (by rw [complex_d]; exact hz')) =
      HomologicalComplex.homologyMap (coefficientRefinementMap P ρ) a
        (CochainCocycle.cocycleClass (complex P U) a
          (CochainCocycle.mkCocycle (complex P U) a z (by rw [complex_d]; exact hz))) := by
    change _ = CohomologyLongExact.cohomologyHom (coefficientRefinementMap P ρ) a _
    rw [CochainCocycle.cohomologyHom_cocycleClass]
    rfl
  have key : ∀ y : (complex P U).homology a,
      TopologicalSpace.OpenCover.SetOpenCover.toCechCohomology P a V
          (HomologicalComplex.homologyMap (toOrdered P V) a
            (HomologicalComplex.homologyMap (coefficientRefinementMap P ρ) a y)) =
        TopologicalSpace.OpenCover.SetOpenCover.toCechCohomology P a U
          (HomologicalComplex.homologyMap (toOrdered P U) a y) := by
    intro y
    have e2 := ConcreteCategory.congr_hom (toOrdered_refinement_homology P ρ a) y
    have e3 := ConcreteCategory.congr_hom
      (TopologicalSpace.OpenCover.SetOpenCover.normalizedCechCohomologyMap_comp_toCechCohomology
        P a (show U ≤ V from ⟨ρ⟩)) (HomologicalComplex.homologyMap (toOrdered P U) a y)
    rw [TopologicalSpace.OpenCover.SetOpenCover.normalizedCechCohomologyMap_eq P _ ρ a] at e3
    exact (congrArg (TopologicalSpace.OpenCover.SetOpenCover.toCechCohomology P a V) e2).trans e3
  rw [e1]
  exact key _

end ClassToRefined

end TopologicalSpace.OpenCover.FullCech
