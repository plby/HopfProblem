/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Algebra.Homology.CocycleClass
public import Lib.Topology.Sheaves.Cohomology.Cech.CohomologySystem
public import Lib.Topology.Sheaves.Cohomology.Cech.Colimit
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

end TopologicalSpace.OpenCover.FullCech
