/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Algebra.Homology.CocycleClass

/-!
# The mapping fibre of a coupling and its sections

For cochain complexes `J` and `A` of abelian groups and a family `k : Aⁿ → Jⁿ⁺¹` with
`d k + k d = 0`, the mapping fibre `E = J ⊕_k A` has terms `Jⁿ × Aⁿ` and differential
`D(j, a) = (d j + k a, d a)`. The inclusion `j ↦ (j, 0)` is a cochain map; when `A⁰ = 0` the
induced map `H¹(J) → H¹(E)` is injective, since a boundary `(z, 0) = D(j, a)` has `a = 0` and
then `z = d j`.

For complexes of abelian sheaves the same construction is applied to the complexes of sections
over an open set, and it is compatible with restriction. The shift `Q[-1]` of an injective
resolution, with `0` in degree `0` and differential `-d`, has zero sections in degree `0`.

## Main results

* `CategoryTheory.CochainComplex.MappingFibre.edge_injective`: the edge `H¹(J) → H¹(E)` is
  injective when `A⁰ = 0`.
* `CategoryTheory.CochainComplex.MappingFibre.liftDifference`: two lifts `(j, a)`, `(j', a)` of
  the same `a` differ by the edge image of `[j - j']`.
* `CategoryTheory.CochainComplex.MappingFibre.localLiftDifference`: the same on the sections of
  two open sets, restricted to their intersection.

## References

* [C. A. Weibel, *An introduction to homological algebra*][weibel94], §1.5 (mapping cones).
-/

@[expose] public noncomputable section

set_option warningAsError true
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped ZeroObject

universe u v w

namespace CategoryTheory.CochainComplex.MappingFibre

/-- The differential `D(j, a) = (d j + k a, d a)` of the mapping fibre of a coupling
`k : Aⁿ → Jⁿ⁺¹`. -/
def differential (J A : CochainComplex AddCommGrpCat.{0} ℕ) (k : ∀ n : ℕ, A.X n ⟶ J.X (n + 1)) (n : ℕ) :
    (J.X n × A.X n) →+ (J.X (n + 1) × A.X (n + 1)) :=
  { toFun := fun z => (J.d n (n + 1) z.1 + k n z.2, A.d n (n + 1) z.2)
    map_zero' := by simp
    map_add' := by intros; ext <;> simp [add_add_add_comm] }

/-- The differential of the mapping fibre squares to zero when `d k + k d = 0`. -/
private theorem differential_differential (J A : CochainComplex AddCommGrpCat.{0} ℕ)
    (k : ∀ n : ℕ, A.X n ⟶ J.X (n + 1))
    (hk : ∀ n : ℕ, k n ≫ J.d (n + 1) (n + 2) + A.d n (n + 1) ≫ k (n + 1) = 0) (n : ℕ)
    (z : J.X n × A.X n) :
    differential J A k (n + 1) (differential J A k n z) = 0 := by
  have e := ConcreteCategory.congr_hom (hk n) z.2
  have hJ := ConcreteCategory.congr_hom (J.d_comp_d n (n + 1) (n + 2)) z.1
  have hA := ConcreteCategory.congr_hom (A.d_comp_d n (n + 1) (n + 2)) z.2
  simp only [ConcreteCategory.comp_apply, AddCommGrpCat.hom_add, AddMonoidHom.add_apply,
    AddCommGrpCat.hom_zero, AddMonoidHom.zero_apply] at e hJ hA
  ext
  · change J.d (n + 1) (n + 2) (J.d n (n + 1) z.1 + k n z.2) + k (n + 1) (A.d n (n + 1) z.2) = 0
    rw [map_add, hJ, zero_add, e]
  · exact hA

/-- The mapping fibre `J ⊕_k A` of a coupling `k` with `d k + k d = 0`. -/
def complex (J A : CochainComplex AddCommGrpCat.{0} ℕ) (k : ∀ n : ℕ, A.X n ⟶ J.X (n + 1)) (hk : ∀ n : ℕ, k n ≫ J.d (n + 1) (n + 2) + A.d n (n + 1) ≫ k (n + 1) = 0) : CochainComplex AddCommGrpCat.{0} ℕ :=
  CochainComplex.of (fun n => AddCommGrpCat.of (J.X n × A.X n))
    (fun n => AddCommGrpCat.ofHom (differential J A k n)) (by
      intro n
      apply AddCommGrpCat.hom_ext
      exact AddMonoidHom.ext fun z => differential_differential J A k hk n z)

/-- The differential of the mapping fibre, on pairs. -/
theorem complex_d_apply (J A : CochainComplex AddCommGrpCat.{0} ℕ)
    (k : ∀ n : ℕ, A.X n ⟶ J.X (n + 1))
    (hk : ∀ n : ℕ, k n ≫ J.d (n + 1) (n + 2) + A.d n (n + 1) ≫ k (n + 1) = 0) (n : ℕ)
    (j : J.X n) (a : A.X n) :
    (complex J A k hk).d n (n + 1) (j, a) = (J.d n (n + 1) j + k n a, A.d n (n + 1) a) := by
  have e : (complex J A k hk).d n (n + 1) = AddCommGrpCat.ofHom (differential J A k n) := by
    unfold complex
    exact CochainComplex.of_d (fun n => AddCommGrpCat.of (J.X n × A.X n))
      (fun n => AddCommGrpCat.ofHom (differential J A k n)) n
  rw [e]
  rfl

/-- The inclusion `j ↦ (j, 0)` of `J` into the mapping fibre. -/
def inclusion (J A : CochainComplex AddCommGrpCat.{0} ℕ) (k : ∀ n : ℕ, A.X n ⟶ J.X (n + 1)) (hk : ∀ n : ℕ, k n ≫ J.d (n + 1) (n + 2) + A.d n (n + 1) ≫ k (n + 1) = 0) : J ⟶ complex J A k hk :=
  { f := fun n => AddCommGrpCat.ofHom (AddMonoidHom.inl (J.X n) (A.X n))
    comm' := by
      rintro i _ rfl
      apply AddCommGrpCat.hom_ext
      refine AddMonoidHom.ext fun x => ?_
      change (complex J A k hk).d i (i + 1) (x, 0) =
        AddMonoidHom.inl (J.X (i + 1)) (A.X (i + 1)) (J.d i (i + 1) x)
      rw [complex_d_apply, map_zero, map_zero, add_zero]
      rfl }

/-- The edge map `H¹(J) → H¹(J ⊕_k A)` induced by the inclusion. -/
def edge (J A : CochainComplex AddCommGrpCat.{0} ℕ) (k : ∀ n : ℕ, A.X n ⟶ J.X (n + 1)) (hk : ∀ n : ℕ, k n ≫ J.d (n + 1) (n + 2) + A.d n (n + 1) ≫ k (n + 1) = 0) : J.homology 1 →+ (complex J A k hk).homology 1 :=
  (HomologicalComplex.homologyMap (inclusion J A k hk) 1).hom

/-- The pair `(z, 0)` of a `1`-cocycle `z` of `J` is a cocycle of the mapping fibre. -/
theorem inclusion_isCocycle (J A : CochainComplex AddCommGrpCat.{0} ℕ) (k : ∀ n : ℕ, A.X n ⟶ J.X (n + 1)) (hk : ∀ n : ℕ, k n ≫ J.d (n + 1) (n + 2) + A.d n (n + 1) ≫ k (n + 1) = 0) (z : CochainCocycle.Cocycle J 1) :
    (complex J A k hk).d 1 2 (z.val, 0) = 0 := by
  have hz : J.d 1 2 z.val = 0 := z.property
  rw [complex_d_apply, hz, map_zero, map_zero, zero_add]
  rfl

/-- The edge map sends the class of a cocycle `z` to the class of `(z, 0)`. -/
theorem edge_cocycleClass (J A : CochainComplex AddCommGrpCat.{0} ℕ) (k : ∀ n : ℕ, A.X n ⟶ J.X (n + 1)) (hk : ∀ n : ℕ, k n ≫ J.d (n + 1) (n + 2) + A.d n (n + 1) ≫ k (n + 1) = 0) (z : CochainCocycle.Cocycle J 1) :
    edge J A k hk (CochainCocycle.cocycleClass J 1 z) =
    CochainCocycle.cocycleClass (complex J A k hk) 1
      (CochainCocycle.mkCocycle (complex J A k hk) 1 (z.val, 0) (inclusion_isCocycle J A k hk z)) := by
  change CohomologyLongExact.cohomologyHom (inclusion J A k hk) 1 _ = _
  rw [CochainCocycle.cohomologyHom_cocycleClass]
  rfl

/-- When `A⁰ = 0`, the edge map `H¹(J) → H¹(J ⊕_k A)` is injective: a boundary
`(z, 0) = D(j, a)` has `a = 0`, so `z = d j`. -/
theorem edge_injective (J A : CochainComplex AddCommGrpCat.{0} ℕ) (k : ∀ n : ℕ, A.X n ⟶ J.X (n + 1)) (hk : ∀ n : ℕ, k n ≫ J.d (n + 1) (n + 2) + A.d n (n + 1) ≫ k (n + 1) = 0) [Subsingleton (A.X 0)] :
    Function.Injective (edge J A k hk) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨z, rfl⟩ := CochainCocycle.cocycleClass_surjective J 1 x
  rw [edge_cocycleClass] at hx
  obtain ⟨⟨j, a⟩, hb⟩ := (CochainCocycle.cocycleClass_eq_zero_iff_succ _ 0 _).1 hx
  rw [Subsingleton.elim a 0, complex_d_apply, map_zero, add_zero] at hb
  exact (CochainCocycle.cocycleClass_eq_zero_iff_succ J 0 z).2 ⟨j, congrArg _root_.Prod.fst hb⟩

/-- The complex of sections over an open set of a complex of abelian sheaves. -/
def sections {X : TopCat.{0}} (J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} X) ℕ) (U : Opens X) : CochainComplex AddCommGrpCat.{0} ℕ :=
  { X := fun n => (J.X n).obj.obj (op U)
    d := fun i j => (J.d i j).hom.app (op U)
    shape := fun i j hij => congrArg (fun f => f.hom.app (op U)) (J.shape i j hij)
    d_comp_d' := fun i j k _ _ => congrArg (fun f => f.hom.app (op U)) (J.d_comp_d i j k) }

/-- Restriction of sections along an inclusion of open sets, as a cochain map. -/
def restriction {X : TopCat.{0}} (J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} X) ℕ) {U V : Opens X} (h : U ≤ V) : sections J V ⟶ sections J U :=
  { f := fun n => (J.X n).obj.map (homOfLE h).op
    comm' := by
      intro i j _
      exact (J.d i j).hom.naturality (homOfLE h).op }

set_option linter.unusedVariables false in
/-- The coupling on sections over an open set. -/
def sectionCoupling {X : TopCat.{0}} (J A : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} X) ℕ)
    (k : ∀ n : ℕ, A.X n ⟶ J.X (n + 1))
    (hk : ∀ n : ℕ, k n ≫ J.d (n + 1) (n + 2) + A.d n (n + 1) ≫ k (n + 1) = 0) (U : Opens X) (n : ℕ) :
    (sections A U).X n ⟶ (sections J U).X (n + 1) :=
  (k n).hom.app (op U)

/-- The coupling on sections satisfies `d k + k d = 0`. -/
theorem sectionCoupling_square {X : TopCat.{0}} (J A : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} X) ℕ)
    (k : ∀ n : ℕ, A.X n ⟶ J.X (n + 1))
    (hk : ∀ n : ℕ, k n ≫ J.d (n + 1) (n + 2) + A.d n (n + 1) ≫ k (n + 1) = 0) (U : Opens X) (n : ℕ) :
    sectionCoupling J A k hk U n ≫ (sections J U).d (n + 1) (n + 2) +
      (sections A U).d n (n + 1) ≫ sectionCoupling J A k hk U (n + 1) = 0 :=
  congrArg (fun f => f.hom.app (op U)) (hk n)

/-- The mapping fibre of the coupling on sections over an open set. -/
def sectionFibreComplex {X : TopCat.{0}} (J A : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} X) ℕ)
    (k : ∀ n : ℕ, A.X n ⟶ J.X (n + 1))
    (hk : ∀ n : ℕ, k n ≫ J.d (n + 1) (n + 2) + A.d n (n + 1) ≫ k (n + 1) = 0) (U : Opens X) : CochainComplex AddCommGrpCat.{0} ℕ :=
  complex (sections J U) (sections A U) (sectionCoupling J A k hk U) (sectionCoupling_square J A k hk U)

/-- Restriction of the mapping fibre on sections along an inclusion of open sets. -/
def sectionFibreRestriction {X : TopCat.{0}} (J A : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} X) ℕ)
    (k : ∀ n : ℕ, A.X n ⟶ J.X (n + 1))
    (hk : ∀ n : ℕ, k n ≫ J.d (n + 1) (n + 2) + A.d n (n + 1) ≫ k (n + 1) = 0) {U V : Opens X} (h : U ≤ V) :
    sectionFibreComplex J A k hk V ⟶ sectionFibreComplex J A k hk U :=
  { f := fun n => AddCommGrpCat.ofHom
      (((restriction J h).f n).hom.prodMap ((restriction A h).f n).hom)
    comm' := by
      rintro i _ rfl
      apply AddCommGrpCat.hom_ext
      refine AddMonoidHom.ext fun ⟨j, a⟩ => ?_
      change (complex (sections J U) (sections A U) (sectionCoupling J A k hk U)
          (sectionCoupling_square J A k hk U)).d i (i + 1)
            ((restriction J h).f i j, (restriction A h).f i a) =
        (((restriction J h).f (i + 1)).hom.prodMap ((restriction A h).f (i + 1)).hom)
          ((complex (sections J V) (sections A V) (sectionCoupling J A k hk V)
            (sectionCoupling_square J A k hk V)).d i (i + 1) (j, a))
      rw [complex_d_apply, complex_d_apply]
      have hJ := ConcreteCategory.congr_hom ((restriction J h).comm i (i + 1)) j
      have hA := ConcreteCategory.congr_hom ((restriction A h).comm i (i + 1)) a
      have hkr := (k i).hom.naturality_apply (homOfLE h).op a
      simp only [ConcreteCategory.comp_apply] at hJ hA
      refine _root_.Prod.ext ?_ ?_
      · change (sections J U).d i (i + 1) ((restriction J h).f i j) +
            sectionCoupling J A k hk U i ((restriction A h).f i a) =
          (restriction J h).f (i + 1)
            ((sections J V).d i (i + 1) j + sectionCoupling J A k hk V i a)
        rw [map_add, hJ]
        congr 1
      · exact hA }

/-- Restriction of the mapping fibre on sections acts on pairs componentwise. -/
theorem sectionFibreRestriction_pair {X : TopCat.{0}} (J A : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} X) ℕ)
    (k : ∀ n : ℕ, A.X n ⟶ J.X (n + 1))
    (hk : ∀ n : ℕ, k n ≫ J.d (n + 1) (n + 2) + A.d n (n + 1) ≫ k (n + 1) = 0) {U V : Opens X} (h : U ≤ V) (n : ℕ)
    (j : (sections J V).X n) (a : (sections A V).X n) :
    (sectionFibreRestriction J A k hk h).f n (j, a) =
      ((restriction J h).f n j, (restriction A h).f n a) :=
  rfl

/-- The shift `Q[-1]` of an injective resolution: `0` in degree `0`, `Qⁿ` in degree `n + 1`, with
differential `-d`. -/
def shiftedResolution {X : TopCat.{0}} {F : TopCat.Sheaf AddCommGrpCat.{0} X} (Q : InjectiveResolution F) : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} X) ℕ :=
  CochainComplex.of
    (fun n => match n with | 0 => 0 | n + 1 => Q.cocomplex.X n)
    (fun n => match n with | 0 => 0 | n + 1 => -Q.cocomplex.d n (n + 1))
    (by
      intro n
      cases n with
      | zero => exact zero_comp
      | succ n =>
        change (-Q.cocomplex.d n (n + 1)) ≫ (-Q.cocomplex.d (n + 1) (n + 1 + 1)) = 0
        rw [Preadditive.neg_comp_neg, Q.cocomplex.d_comp_d])

/-- The shifted resolution is zero in degree `0`. -/
theorem shiftedResolution_zero {X : TopCat.{0}} {F : TopCat.Sheaf AddCommGrpCat.{0} X} (Q : InjectiveResolution F) :
    (shiftedResolution Q).X 0 = 0 :=
  rfl

/-- The shifted resolution in degree `n + 1` is `Qⁿ`. -/
theorem shiftedResolution_succ {X : TopCat.{0}} {F : TopCat.Sheaf AddCommGrpCat.{0} X} (Q : InjectiveResolution F) (n : ℕ) :
    (shiftedResolution Q).X (n + 1) = Q.cocomplex.X n :=
  rfl

/-- The differential of the shifted resolution in positive degree is `-d`. -/
theorem shiftedResolution_d_succ {X : TopCat.{0}} {F : TopCat.Sheaf AddCommGrpCat.{0} X} (Q : InjectiveResolution F) (n : ℕ) :
    (shiftedResolution Q).d (n + 1) (n + 2) = -Q.cocomplex.d n (n + 1) := by
  unfold shiftedResolution
  exact CochainComplex.of_d (V := TopCat.Sheaf AddCommGrpCat.{0} X)
    (fun n => match n with | 0 => 0 | n + 1 => Q.cocomplex.X n)
    (fun n => match n with | 0 => 0 | n + 1 => -Q.cocomplex.d n (n + 1)) (n + 1)

/-- The shifted resolution has zero sections in degree `0`. -/
theorem shiftedSections_zero {X : TopCat.{0}} {F : TopCat.Sheaf AddCommGrpCat.{0} X} (Q : InjectiveResolution F) (U : Opens X) :
    Subsingleton ((sections (shiftedResolution Q) U).X 0) :=
  AddCommGrpCat.subsingleton_of_isZero
    (((TopCat.Sheaf.forget AddCommGrpCat.{0} X).map_isZero
      (isZero_zero (TopCat.Sheaf AddCommGrpCat.{0} X))).obj (op U))

/-- The edge map `H¹(Γ(U, J)) → H¹(Γ(U, J ⊕_k Q[-1]))` on sections. -/
def shiftedSectionEdge {X : TopCat.{0}} {F : TopCat.Sheaf AddCommGrpCat.{0} X} (Q : InjectiveResolution F) (J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} X) ℕ)
    (k : ∀ n : ℕ, (shiftedResolution Q).X n ⟶ J.X (n + 1))
    (hk : ∀ n : ℕ, k n ≫ J.d (n + 1) (n + 2) + (shiftedResolution Q).d n (n + 1) ≫ k (n + 1) = 0)
    (U : Opens X) :
    (sections J U).homology 1 →+ (sectionFibreComplex J (shiftedResolution Q) k hk U).homology 1 :=
  edge (sections J U) (sections (shiftedResolution Q) U)
    (sectionCoupling J (shiftedResolution Q) k hk U)
    (sectionCoupling_square J (shiftedResolution Q) k hk U)

/-- The edge map on sections of the mapping fibre of a shifted resolution is injective. -/
theorem shiftedSectionEdge_injective {X : TopCat.{0}} {F : TopCat.Sheaf AddCommGrpCat.{0} X} (Q : InjectiveResolution F) (J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} X) ℕ)
    (k : ∀ n : ℕ, (shiftedResolution Q).X n ⟶ J.X (n + 1))
    (hk : ∀ n : ℕ, k n ≫ J.d (n + 1) (n + 2) + (shiftedResolution Q).d n (n + 1) ≫ k (n + 1) = 0)
    (U : Opens X) :
    Function.Injective (shiftedSectionEdge Q J k hk U) := by
  have := shiftedSections_zero Q U
  exact edge_injective _ _ _ _

/-! ## Lifts in the mapping fibre -/

/-- Two cocycles `(j, a)` and `(j', a)` of the mapping fibre with the same second component differ
by the edge image of the class of `j - j'`. -/
theorem liftDifference (J A : CochainComplex AddCommGrpCat.{0} ℕ) (k : ∀ n : ℕ, A.X n ⟶ J.X (n + 1)) (hk : ∀ n : ℕ, k n ≫ J.d (n + 1) (n + 2) + A.d n (n + 1) ≫ k (n + 1) = 0)
    (a : A.X 1) (j j' : J.X 1)
    (h : (complex J A k hk).d 1 2 (j, a) = 0)
    (h' : (complex J A k hk).d 1 2 (j', a) = 0) :
    ∃ hz : J.d 1 2 (j - j') = 0,
      CochainCocycle.cocycleClass (complex J A k hk) 1
        (CochainCocycle.mkCocycle (complex J A k hk) 1 (j, a) h) -
      CochainCocycle.cocycleClass (complex J A k hk) 1
        (CochainCocycle.mkCocycle (complex J A k hk) 1 (j', a) h') =
      edge J A k hk (CochainCocycle.cocycleClass J 1 (CochainCocycle.mkCocycle J 1 (j - j') hz)) := by
  have h₁ : J.d 1 2 j + k 1 a = 0 :=
    congrArg _root_.Prod.fst ((complex_d_apply J A k hk 1 j a).symm.trans h)
  have h₁' : J.d 1 2 j' + k 1 a = 0 :=
    congrArg _root_.Prod.fst ((complex_d_apply J A k hk 1 j' a).symm.trans h')
  have hz : J.d 1 2 (j - j') = 0 := by
    rw [map_sub, eq_neg_of_add_eq_zero_left h₁, eq_neg_of_add_eq_zero_left h₁', sub_self]
  refine ⟨hz, ?_⟩
  rw [edge_cocycleClass, ← map_sub]
  congr 1
  apply Subtype.ext
  change (j, a) - (j', a) = (j - j', 0)
  rw [Prod.mk_sub_mk, sub_self]

/-- A cocycle `(j, a)` of the mapping fibre has `d j = -k a`. -/
theorem liftFirstDifferential (J A : CochainComplex AddCommGrpCat.{0} ℕ) (k : ∀ n : ℕ, A.X n ⟶ J.X (n + 1)) (hk : ∀ n : ℕ, k n ≫ J.d (n + 1) (n + 2) + A.d n (n + 1) ≫ k (n + 1) = 0)
    (a : A.X 1) (j : J.X 1) (h : (complex J A k hk).d 1 2 (j, a) = 0) :
    J.d 1 2 j = -(k 1 a) :=
  eq_neg_of_add_eq_zero_left
    (congrArg _root_.Prod.fst ((complex_d_apply J A k hk 1 j a).symm.trans h))

/-- The second component of a cocycle of the mapping fibre is a cocycle. -/
theorem projection_isCocycle (J A : CochainComplex AddCommGrpCat.{0} ℕ) (k : ∀ n : ℕ, A.X n ⟶ J.X (n + 1)) (hk : ∀ n : ℕ, k n ≫ J.d (n + 1) (n + 2) + A.d n (n + 1) ≫ k (n + 1) = 0) (z : CochainCocycle.Cocycle (complex J A k hk) 1) :
    A.d 1 2 z.val.2 = 0 := by
  have hz : (complex J A k hk).d 1 2 z.val = 0 := z.property
  exact congrArg _root_.Prod.snd ((complex_d_apply J A k hk 1 z.val.1 z.val.2).symm.trans hz)

/-- When `A⁰ = 0`, a cocycle `(j, b)` of the mapping fibre whose second component has the class of
the cocycle `a` has `b = a` and `d j = -k a`. -/
theorem liftRepresentative (J A : CochainComplex AddCommGrpCat.{0} ℕ) (k : ∀ n : ℕ, A.X n ⟶ J.X (n + 1)) (hk : ∀ n : ℕ, k n ≫ J.d (n + 1) (n + 2) + A.d n (n + 1) ≫ k (n + 1) = 0) [Subsingleton (A.X 0)]
    (z : CochainCocycle.Cocycle (complex J A k hk) 1) (a : CochainCocycle.Cocycle A 1)
    (ha : CochainCocycle.cocycleClass A 1
      (CochainCocycle.mkCocycle A 1 z.val.2 (projection_isCocycle J A k hk z)) = CochainCocycle.cocycleClass A 1 a) :
    z.val.2 = a.val ∧ J.d 1 2 z.val.1 = -(k 1 a.val) := by
  obtain ⟨b, hb⟩ := (CochainCocycle.cocycleClass_eq_iff_succ A 0 _ _).1 ha
  rw [Subsingleton.elim b 0, map_zero] at hb
  have h₂ : z.val.2 = a.val := sub_eq_zero.1 hb.symm
  refine ⟨h₂, ?_⟩
  rw [← h₂]
  exact liftFirstDifferential J A k hk z.val.2 z.val.1 z.property

/-- Restriction of sections along two successive inclusions is restriction along the composite. -/
private theorem restriction_restriction_apply {X : TopCat.{0}}
    (J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} X) ℕ) {U V W : Opens X} (h₁ : U ≤ V)
    (h₂ : V ≤ W) (n : ℕ) (x : (sections J W).X n) :
    (restriction J h₁).f n ((restriction J h₂).f n x) = (restriction J (h₁.trans h₂)).f n x := by
  change (J.X n).obj.map (homOfLE h₁).op ((J.X n).obj.map (homOfLE h₂).op x) =
    (J.X n).obj.map (homOfLE (h₁.trans h₂)).op x
  exact (ConcreteCategory.congr_hom ((J.X n).obj.map_comp (homOfLE h₂).op (homOfLE h₁).op) x).symm

/-- A cocycle of the mapping fibre on the sections over `U` whose second component is restricted
from `a` over the whole space restricts, on `W ≤ U`, to the class of the pair with second
component the restriction of `a`. -/
private theorem homologyMap_sectionFibreRestriction {X : TopCat.{0}}
    (J A : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} X) ℕ)
    (k : ∀ n : ℕ, A.X n ⟶ J.X (n + 1))
    (hk : ∀ n : ℕ, k n ≫ J.d (n + 1) (n + 2) + A.d n (n + 1) ≫ k (n + 1) = 0) {U W : Opens X}
    (hWU : W ≤ U) (a : (sections A ⊤).X 1)
    (α : CochainCocycle.Cocycle (sectionFibreComplex J A k hk U) 1)
    (hα : α.val.2 = (restriction A (U := U) le_top).f 1 a) :
    ∃ hc : (sectionFibreComplex J A k hk W).d 1 2
        ((restriction J hWU).f 1 α.val.1, (restriction A (U := W) le_top).f 1 a) = 0,
      HomologicalComplex.homologyMap (sectionFibreRestriction J A k hk hWU) 1
          (CochainCocycle.cocycleClass (sectionFibreComplex J A k hk U) 1 α) =
        CochainCocycle.cocycleClass (sectionFibreComplex J A k hk W) 1
          (CochainCocycle.mkCocycle _ 1
            ((restriction J hWU).f 1 α.val.1, (restriction A (U := W) le_top).f 1 a) hc) := by
  have hval : (sectionFibreRestriction J A k hk hWU).f 1 α.val =
      ((restriction J hWU).f 1 α.val.1, (restriction A (U := W) le_top).f 1 a) := by
    change ((restriction J hWU).f 1 α.val.1, (restriction A hWU).f 1 α.val.2) = _
    rw [hα, restriction_restriction_apply]
  have hc : (sectionFibreComplex J A k hk W).d 1 2
      ((restriction J hWU).f 1 α.val.1, (restriction A (U := W) le_top).f 1 a) = 0 := by
    rw [← hval]
    exact (CochainCocycle.mapCocycle 1 (sectionFibreRestriction J A k hk hWU) α).property
  refine ⟨hc, ?_⟩
  change CohomologyLongExact.cohomologyHom (sectionFibreRestriction J A k hk hWU) 1 _ = _
  rw [CochainCocycle.cohomologyHom_cocycleClass]
  congr 1
  exact Subtype.ext hval

/-- Two local lifts over `U` and `V` of the same global `a`, restricted to `U ⊓ V`, differ by the
edge image of the class of the difference of their first components. -/
theorem localLiftDifference {X : TopCat.{0}} (J A : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} X) ℕ)
    (k : ∀ n : ℕ, A.X n ⟶ J.X (n + 1))
    (hk : ∀ n : ℕ, k n ≫ J.d (n + 1) (n + 2) + A.d n (n + 1) ≫ k (n + 1) = 0) (U V : Opens X)
    (a : (sections A ⊤).X 1)
    (α : CochainCocycle.Cocycle (sectionFibreComplex J A k hk U) 1)
    (β : CochainCocycle.Cocycle (sectionFibreComplex J A k hk V) 1)
    (hα : α.val.2 = (restriction A (U := U) le_top).f 1 a)
    (hβ : β.val.2 = (restriction A (U := V) le_top).f 1 a) :
    ∃ hz : (sections J (U ⊓ V)).d 1 2
      ((restriction J inf_le_left).f 1 α.val.1 - (restriction J inf_le_right).f 1 β.val.1) = 0,
    HomologicalComplex.homologyMap (sectionFibreRestriction J A k hk inf_le_left) 1
      (CochainCocycle.cocycleClass (sectionFibreComplex J A k hk U) 1 α) -
    HomologicalComplex.homologyMap (sectionFibreRestriction J A k hk inf_le_right) 1
      (CochainCocycle.cocycleClass (sectionFibreComplex J A k hk V) 1 β) =
    edge (sections J (U ⊓ V)) (sections A (U ⊓ V))
      (sectionCoupling J A k hk (U ⊓ V)) (sectionCoupling_square J A k hk (U ⊓ V))
      (CochainCocycle.cocycleClass (sections J (U ⊓ V)) 1
        (CochainCocycle.mkCocycle (sections J (U ⊓ V)) 1
          ((restriction J inf_le_left).f 1 α.val.1 - (restriction J inf_le_right).f 1 β.val.1) hz)) := by
  obtain ⟨hcα, eα⟩ := homologyMap_sectionFibreRestriction J A k hk inf_le_left a α hα
  obtain ⟨hcβ, eβ⟩ := homologyMap_sectionFibreRestriction J A k hk inf_le_right a β hβ
  obtain ⟨hz, e⟩ := liftDifference (sections J (U ⊓ V)) (sections A (U ⊓ V))
    (sectionCoupling J A k hk (U ⊓ V)) (sectionCoupling_square J A k hk (U ⊓ V))
    ((restriction A (U := U ⊓ V) le_top).f 1 a) _ _ hcα hcβ
  refine ⟨hz, ?_⟩
  rw [eα, eβ]
  exact e

/-- A local lift over `U` of a global `a` has first differential `-k a` on `U`. -/
theorem localLiftFirstDifferential {X : TopCat.{0}} (J A : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} X) ℕ)
    (k : ∀ n : ℕ, A.X n ⟶ J.X (n + 1))
    (hk : ∀ n : ℕ, k n ≫ J.d (n + 1) (n + 2) + A.d n (n + 1) ≫ k (n + 1) = 0) (U : Opens X)
    (a : (sections A ⊤).X 1)
    (α : CochainCocycle.Cocycle (sectionFibreComplex J A k hk U) 1)
    (hα : α.val.2 = (restriction A (U := U) le_top).f 1 a) :
    (sections J U).d 1 2 α.val.1 =
      -(sectionCoupling J A k hk U 1 ((restriction A (U := U) le_top).f 1 a)) := by
  rw [← hα]
  exact liftFirstDifferential _ _ _ _ α.val.2 α.val.1 α.property

end CategoryTheory.CochainComplex.MappingFibre
