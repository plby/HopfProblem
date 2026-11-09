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

end CategoryTheory.CochainComplex.MappingFibre
