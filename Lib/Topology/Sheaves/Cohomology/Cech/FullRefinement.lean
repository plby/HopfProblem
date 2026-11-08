/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Topology.Sheaves.Cohomology.Cech.Refinement
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Tactic.Ext
public import Mathlib.Topology.Sheaves.Abelian

/-!
# The full Čech nerve complex and its refinement maps

For an indexed open family `U` and a presheaf `P` of abelian groups, the full (non-alternating)
Čech cochains of degree `a` are the families of sections of `P` over the intersections
`U_{i₀} ∩ ⋯ ∩ U_{iₐ}` indexed by all `(a + 1)`-tuples of indices, with the usual alternating sum
of restrictions as differential.  A chosen refinement `r` of `U` by `V` pulls cochains back by
precomposition with its index function followed by restriction; this commutes with the
differential and with change of coefficients.

For a complex `K` of presheaves the total complex `Tot^n = ⨁_a C^a(U, K^{n-a})` carries the
differential `D = d_Čech + (-1)^a d_K`, and the refinement maps assemble into a morphism of
total complexes (Godement, *Topologie algébrique et théorie des faisceaux*, II.5.2–5.3; Stacks
Project, Tag 01FM).

## Main definitions

* `cochains`, `differential`, `coefficientMap`, `refine`
* `totalTerm`, `totalDifferential`, `totalComplex`, `refinementMap`
-/

@[expose] public noncomputable section

set_option warningAsError true
set_option autoImplicit false

open CategoryTheory Opposite TopologicalSpace
open scoped DirectSum

universe u v w

namespace TopologicalSpace.OpenCover.FullCech

variable {X : TopCat.{u}} {ι : Type u}

/-! ## Cochains, differential, coefficient and refinement maps -/

/-- Full Čech `a`-cochains of an indexed open family with values in a presheaf: sections over
the intersection indexed by each `(a + 1)`-tuple of indices. -/
abbrev cochains (U : ι → Opens X) (P : TopCat.Presheaf AddCommGrpCat.{u} X) (a : ℕ) : Type u :=
  (i : Fin (a + 1) → ι) → P.obj (op (TopologicalSpace.OpenCover.IndexTuple.intersection U i))

/-- The full Čech differential: the alternating sum over the deleted position of the
restrictions from the face intersections. -/
def differential (U : ι → Opens X) (P : TopCat.Presheaf AddCommGrpCat.{u} X) (a : ℕ) :
    cochains U P a →+ cochains U P (a + 1) where
  toFun z i := ∑ k : Fin (a + 2), (-1 : ℤ) ^ k.val •
    P.map (TopologicalSpace.OpenCover.IndexTuple.faceHom U i k).op
      (z (TopologicalSpace.OpenCover.IndexTuple.face i k))
  map_zero' := by
    funext i
    simp
  map_add' z w := by
    funext i
    simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]

/-- The component formula for the full Čech differential. -/
theorem differential_apply (U : ι → Opens X) (P : TopCat.Presheaf AddCommGrpCat.{u} X)
    (a : ℕ) (z : cochains U P a) (i : Fin (a + 2) → ι) :
    differential U P a z i = ∑ k : Fin (a + 2), (-1 : ℤ) ^ k.val •
      P.map (TopologicalSpace.OpenCover.IndexTuple.faceHom U i k).op
        (z (TopologicalSpace.OpenCover.IndexTuple.face i k)) :=
  rfl

/-- Change of coefficients along a morphism of presheaves, applied componentwise. -/
def coefficientMap (U : ι → Opens X) {P Q : TopCat.Presheaf AddCommGrpCat.{u} X}
    (η : P ⟶ Q) (a : ℕ) : cochains U P a →+ cochains U Q a where
  toFun z i := η.app (op (TopologicalSpace.OpenCover.IndexTuple.intersection U i)) (z i)
  map_zero' := by ext i; exact map_zero _
  map_add' := by intros; ext i; exact map_add _ _ _

/-- Two restrictions of a presheaf of abelian groups along inclusions of opens with the same
source and target agree. -/
private theorem map_congr_hom (P : TopCat.Presheaf AddCommGrpCat.{u} X) {A B : Opens X}
    (f g : A ⟶ B) (x : P.obj (op B)) : P.map f.op x = P.map g.op x := by
  rw [Subsingleton.elim f g]

/-- Two successive restrictions of a presheaf compose to the restriction along the composite
inclusion. -/
private theorem map_map_apply (P : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (f : A ⟶ B) (g : B ⟶ C) (x : P.obj (op C)) :
    P.map f.op (P.map g.op x) = P.map (f ≫ g).op x := by
  rw [← ConcreteCategory.comp_apply, ← P.map_comp, ← op_comp]

/-- The value of a cochain on a tuple, restricted along any inclusion, depends only on the
tuple, not on the presentation of the tuple or of the inclusion. -/
private theorem map_apply_congr (U : ι → Opens X) (P : TopCat.Presheaf AddCommGrpCat.{u} X)
    {a : ℕ} (z : cochains U P a) {A : Opens X} {τ τ' : Fin (a + 1) → ι} (h : τ = τ')
    (f : A ⟶ IndexTuple.intersection U τ) (g : A ⟶ IndexTuple.intersection U τ') :
    P.map f.op (z τ) = P.map g.op (z τ') := by
  subst h
  exact map_congr_hom P f g (z τ)

/-- Pullback of full Čech cochains along a chosen refinement: evaluate on the coarse tuple
selected by the index function, then restrict to the fine intersection. -/
def refine {κ : Type u} {U : ι → Opens X} {V : κ → Opens X}
    (r : TopologicalSpace.OpenCover.Refinement V U)
    (P : TopCat.Presheaf AddCommGrpCat.{u} X) (a : ℕ) : cochains U P a →+ cochains V P a where
  toFun z i := P.map (r.intersectionHom i).op (z (r.index ∘ i))
  map_zero' := by ext i; exact map_zero _
  map_add' := by intros; ext i; exact map_add _ _ _

/-- Pullback along a refinement commutes with the full Čech differential. -/
theorem refine_differential {κ : Type u} {U : ι → Opens X} {V : κ → Opens X}
    (r : TopologicalSpace.OpenCover.Refinement V U)
    (P : TopCat.Presheaf AddCommGrpCat.{u} X) (a : ℕ) :
    (refine r P (a + 1)).comp (differential U P a) =
      (differential V P a).comp (refine r P a) := by
  refine AddMonoidHom.ext fun z => funext fun i => ?_
  change P.map (r.intersectionHom i).op (differential U P a z (r.index ∘ i)) =
    differential V P a (refine r P a z) i
  rw [differential_apply, differential_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul]
  congr 1
  change P.map (r.intersectionHom i).op
      (P.map (IndexTuple.faceHom U (r.index ∘ i) k).op
        (z (IndexTuple.face (r.index ∘ i) k))) =
    P.map (IndexTuple.faceHom V i k).op
      (P.map (r.intersectionHom (IndexTuple.face i k)).op (z (r.index ∘ IndexTuple.face i k)))
  rw [map_map_apply, map_map_apply]
  exact map_apply_congr U P z rfl _ _

/-- Pullback along a refinement commutes with change of coefficients. -/
theorem refine_coefficientMap {κ : Type u} {U : ι → Opens X} {V : κ → Opens X}
    (r : TopologicalSpace.OpenCover.Refinement V U)
    (P : TopCat.Presheaf AddCommGrpCat.{u} X) (a : ℕ)
    (Q : TopCat.Presheaf AddCommGrpCat.{u} X) (η : P ⟶ Q) :
    (refine r Q a).comp (coefficientMap U η a) =
      (coefficientMap V η a).comp (refine r P a) := by
  refine AddMonoidHom.ext fun z => funext fun i => ?_
  exact (η.naturality_apply (r.intersectionHom i).op (z (r.index ∘ i))).symm

/-- Change of coefficients commutes with the full Čech differential. -/
theorem coefficientMap_differential (U : ι → Opens X)
    {P Q : TopCat.Presheaf AddCommGrpCat.{u} X} (η : P ⟶ Q) (a : ℕ) (z : cochains U P a) :
    coefficientMap U η (a + 1) (differential U P a z) =
      differential U Q a (coefficientMap U η a z) := by
  funext i
  change η.app _ (differential U P a z i) = _
  rw [differential_apply, differential_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul]
  congr 1
  exact η.naturality_apply (IndexTuple.faceHom U i k).op _

/-- Change of coefficients along a composite is the composite of the changes of
coefficients. -/
theorem coefficientMap_comp (U : ι → Opens X)
    {P Q R : TopCat.Presheaf AddCommGrpCat.{u} X} (η : P ⟶ Q) (θ : Q ⟶ R) (a : ℕ)
    (z : cochains U P a) :
    coefficientMap U (η ≫ θ) a z = coefficientMap U θ a (coefficientMap U η a z) :=
  rfl

/-- Change of coefficients along the zero morphism is zero. -/
theorem coefficientMap_zero (U : ι → Opens X)
    {P Q : TopCat.Presheaf AddCommGrpCat.{u} X} (a : ℕ) (z : cochains U P a) :
    coefficientMap U (0 : P ⟶ Q) a z = 0 := by
  funext i
  change ((0 : P ⟶ Q).app _) (z i) = 0
  simp

/-! ## The full Čech differential squares to zero -/

/-- Deleting two positions of an index tuple in either order gives the same tuple, after the
usual adjustment of the two positions. -/
private theorem face_face_swap {a : ℕ} (σ : Fin (a + 3) → ι) (i : Fin (a + 2)) (j : Fin (a + 3)) :
    IndexTuple.face (IndexTuple.face σ j) i =
      IndexTuple.face (IndexTuple.face σ (j.succAbove i)) (i.predAbove j) :=
  Fin.removeNth_removeNth_eq_swap σ i j

/-- Consecutive full Čech differentials compose to zero: the two deletions of each pair of
positions cancel against the deletions in the opposite order. -/
theorem differential_differential (U : ι → Opens X) (P : TopCat.Presheaf AddCommGrpCat.{u} X)
    (a : ℕ) (z : cochains U P a) :
    differential U P (a + 1) (differential U P a z) = 0 := by
  funext σ
  change ∑ j : Fin (a + 3), (-1 : ℤ) ^ j.val •
    P.map (IndexTuple.faceHom U σ j).op (differential U P a z (IndexTuple.face σ j)) = 0
  simp only [differential_apply, map_sum, map_zsmul, Finset.smul_sum, smul_smul]
  rw [← Finset.sum_product' (f := fun j i => ((-1 : ℤ) ^ j.val * (-1 : ℤ) ^ i.val) •
    P.map (IndexTuple.faceHom U σ j).op
      (P.map (IndexTuple.faceHom U (IndexTuple.face σ j) i).op
        (z (IndexTuple.face (IndexTuple.face σ j) i))))]
  let Q := Fin (a + 3) × Fin (a + 2)
  let S : Finset Q := {ji : Q | (ji.1 : ℕ) ≤ (ji.2 : ℕ)}
  rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero,
    ← Finset.sum_neg_distrib]
  let φ : ∀ ji : Q, ji ∈ S → Q := fun ji hji =>
    (ji.2.succ, Fin.castLT ji.1 (lt_of_le_of_lt (Finset.mem_filter.mp hji).right (Fin.is_lt ji.2)))
  apply Finset.sum_bij φ
  · intro ji hji
    simp_rw [S, φ, Finset.compl_filter, Finset.mem_filter_univ, Fin.val_succ,
      Fin.val_castLT] at hji ⊢
    omega
  · rintro ⟨j, i⟩ hji ⟨j', i'⟩ hji' h
    rw [Prod.mk_inj]
    exact ⟨by simpa [φ, Fin.castSucc_castLT] using!
        congr_arg Fin.castSucc (congr_arg Prod.snd h),
      by simpa [φ] using! congr_arg Prod.fst h⟩
  · rintro ⟨j', i'⟩ hji'
    simp_rw [S, Finset.compl_filter, Finset.mem_filter_univ, not_le] at hji'
    refine ⟨(Fin.castSucc i', j'.pred ?_), ?_, ?_⟩
    · rintro rfl
      simp only [Fin.val_zero, not_lt_zero] at hji'
    · simpa [S] using! Nat.le_sub_one_of_lt hji'
    · simp only [φ, Fin.castLT_castSucc, Fin.succ_pred]
  · rintro ⟨j, i⟩ hji
    have hji' : j ≤ Fin.castSucc i := Fin.le_iff_val_le_val.mpr (Finset.mem_filter.mp hji).right
    simp only [φ, ← neg_smul]
    congr 1
    · simp [pow_succ, mul_comm]
    · rw [map_map_apply, map_map_apply]
      have hswap := face_face_swap σ i j
      rw [Fin.predAbove_of_le_castSucc _ _ hji', Fin.succAbove_of_le_castSucc _ _ hji'] at hswap
      exact map_apply_congr U P z hswap _ _

/-! ## The total complex of a complex of presheaves -/

/-- The degree-`n` term of the total complex: the direct sum over the Čech degree `a` of the
full Čech `a`-cochains with values in the degree-`(n - a)` term of the complex. -/
abbrev totalTerm (U : ι → Opens X) (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ)
    (n : ℤ) : Type u :=
  ⨁ a : ℕ, cochains U (K.X (n - a)) a

/-- Transport of full Čech cochains along an equality of degrees of the complex. -/
def degreeCast (U : ι → Opens X) (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ)
    (a : ℕ) {i j : ℤ} (h : i = j) : cochains U (K.X i) a ≃+ cochains U (K.X j) a := by
  subst h
  exact AddEquiv.refl _

private theorem degreeCast_apply (U : ι → Opens X)
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) (a : ℕ) {i j : ℤ} (h : i = j)
    (z : cochains U (K.X i) a) :
    degreeCast U K a h z = cast (congrArg (fun j => cochains U (K.X j) a) h) z := by
  subst h
  rfl

private theorem differential_degreeCast (U : ι → Opens X)
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) (a : ℕ) {i j : ℤ} (h : i = j)
    (z : cochains U (K.X i) a) :
    differential U (K.X j) a (degreeCast U K a h z) =
      degreeCast U K (a + 1) h (differential U (K.X i) a z) := by
  subst h
  rfl

private theorem coefficientMap_d_degreeCast (U : ι → Opens X)
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) (a : ℕ)
    {i i' j j' : ℤ} (h : i = j) (h' : i' = j') (z : cochains U (K.X i) a) :
    coefficientMap U (K.d j j') a (degreeCast U K a h z) =
      degreeCast U K a h' (coefficientMap U (K.d i i') a z) := by
  subst h
  subst h'
  rfl

private theorem refine_degreeCast {κ : Type u} {U : ι → Opens X} {V : κ → Opens X}
    (r : TopologicalSpace.OpenCover.Refinement V U)
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) (a : ℕ) {i j : ℤ} (h : i = j)
    (z : cochains U (K.X i) a) :
    refine r (K.X j) a (degreeCast U K a h z) = degreeCast V K a h (refine r (K.X i) a z) := by
  subst h
  rfl

/-- The summand of the total differential starting in Čech degree `a`: the Čech differential,
transported to the next total degree, plus the signed differential of the complex. -/
def totalComponent (U : ι → Opens X)
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) (n : ℤ) (a : ℕ) :
    cochains U (K.X (n - a)) a →+ totalTerm U K (n + 1) where
  toFun z :=
    DirectSum.of (fun i : ℕ => cochains U (K.X (n + 1 - i)) i) (a + 1)
      (degreeCast U K (a + 1) (by omega) (differential U (K.X (n - a)) a z)) +
    (-1 : ℤ) ^ a • DirectSum.of (fun i : ℕ => cochains U (K.X (n + 1 - i)) i) a
      (coefficientMap U (K.d (n - a) (n + 1 - a)) a z)
  map_zero' := by simp
  map_add' z w := by
    simp only [map_add, smul_add]
    abel

/-- The total differential `D = d_Čech + (-1)^a d_K` on the total complex. -/
def totalDifferential (U : ι → Opens X) (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ)
    (n : ℤ) : totalTerm U K n →+ totalTerm U K (n + 1) :=
  DirectSum.toAddMonoid (totalComponent U K n)

set_option linter.unnecessarySeqFocus false in
/-- The total differential on a summand of Čech degree `a`: the transported Čech differential in
Čech degree `a + 1` plus `(-1)^a` times the differential of the complex in Čech degree `a`. -/
theorem totalDifferential_component (U : ι → Opens X)
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) (n : ℤ) (a : ℕ)
    (z : cochains U (K.X (n - a)) a) :
    totalDifferential U K n (DirectSum.of (fun i : ℕ => cochains U (K.X (n - i)) i) a z) =
      DirectSum.of (fun i : ℕ => cochains U (K.X (n + 1 - i)) i) (a + 1)
        (cast (by congr 2 <;> omega) (differential U (K.X (n - a)) a z)) +
      (-1 : ℤ) ^ a • DirectSum.of (fun i : ℕ => cochains U (K.X (n + 1 - i)) i) a
        (coefficientMap U (K.d (n - a) (n + 1 - a)) a z) := by
  rw [totalDifferential, DirectSum.toAddMonoid_of]
  change DirectSum.of (fun i : ℕ => cochains U (K.X (n + 1 - i)) i) (a + 1)
      (degreeCast U K (a + 1) _ (differential U (K.X (n - a)) a z)) + _ = _
  rw [degreeCast_apply]

/-- The total differential squares to zero. -/
theorem totalDifferential_totalDifferential (U : ι → Opens X)
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) (n : ℤ) :
    (totalDifferential U K (n + 1)).comp (totalDifferential U K n) = 0 := by
  apply DirectSum.addHom_ext'
  intro a
  refine AddMonoidHom.ext fun z => ?_
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply, totalDifferential,
    DirectSum.toAddMonoid_of]
  change totalDifferential U K (n + 1) (totalComponent U K n a z) = 0
  simp only [totalComponent, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_add, map_zsmul,
    totalDifferential, DirectSum.toAddMonoid_of]
  change DirectSum.of (fun i : ℕ => cochains U (K.X (n + 1 + 1 - i)) i) (a + 1 + 1)
        (degreeCast U K (a + 1 + 1) _ (differential U (K.X (n + 1 - (a + 1 : ℕ))) (a + 1)
          (degreeCast U K (a + 1) _ (differential U (K.X (n - a)) a z)))) +
      (-1 : ℤ) ^ (a + 1) • DirectSum.of (fun i : ℕ => cochains U (K.X (n + 1 + 1 - i)) i) (a + 1)
        (coefficientMap U (K.d (n + 1 - (a + 1 : ℕ)) (n + 1 + 1 - (a + 1 : ℕ))) (a + 1)
          (degreeCast U K (a + 1) _ (differential U (K.X (n - a)) a z))) +
      (-1 : ℤ) ^ a • (DirectSum.of (fun i : ℕ => cochains U (K.X (n + 1 + 1 - i)) i) (a + 1)
        (degreeCast U K (a + 1) _ (differential U (K.X (n + 1 - a)) a
          (coefficientMap U (K.d (n - a) (n + 1 - a)) a z))) +
      (-1 : ℤ) ^ a • DirectSum.of (fun i : ℕ => cochains U (K.X (n + 1 + 1 - i)) i) a
        (coefficientMap U (K.d (n + 1 - a) (n + 1 + 1 - a)) a
          (coefficientMap U (K.d (n - a) (n + 1 - a)) a z))) = 0
  rw [differential_degreeCast, differential_differential,
    coefficientMap_d_degreeCast U K (a + 1) (by omega : n - a = n + 1 - (a + 1 : ℕ))
      (by omega : n + 1 - a = n + 1 + 1 - (a + 1 : ℕ)),
    coefficientMap_differential, ← coefficientMap_comp, K.d_comp_d, coefficientMap_zero]
  simp only [map_zero, smul_zero, add_zero, zero_add, pow_succ, mul_neg_one, neg_smul]
  abel

/-- The total complex of a complex of presheaves with respect to an indexed open family. -/
def totalComplex (U : ι → Opens X) (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) :
    CochainComplex AddCommGrpCat.{u} ℤ :=
  CochainComplex.of (fun n => AddCommGrpCat.of (totalTerm U K n))
    (fun n => AddCommGrpCat.ofHom (totalDifferential U K n)) (fun n => by
      apply AddCommGrpCat.hom_ext
      exact totalDifferential_totalDifferential U K n)

/-- The terms of the total complex. -/
@[simp]
theorem totalComplex_X (U : ι → Opens X) (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ)
    (n : ℤ) : (totalComplex U K).X n = AddCommGrpCat.of (totalTerm U K n) :=
  rfl

/-- The differential of the total complex. -/
@[simp]
theorem totalComplex_d (U : ι → Opens X) (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ)
    (n : ℤ) : (totalComplex U K).d n (n + 1) = AddCommGrpCat.ofHom (totalDifferential U K n) := by
  dsimp only [totalComplex]
  exact CochainComplex.of_d _ _ n

/-- The degree-`n` component of the refinement map of total complexes: pullback along the
refinement on every summand. -/
def refineTotal {κ : Type u} {U : ι → Opens X} {V : κ → Opens X}
    (r : TopologicalSpace.OpenCover.Refinement V U)
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) (n : ℤ) :
    totalTerm U K n →+ totalTerm V K n :=
  DirectSum.toAddMonoid fun a =>
    (DirectSum.of (fun i : ℕ => cochains V (K.X (n - i)) i) a).comp (refine r (K.X (n - a)) a)

/-- Pullback along a refinement commutes with the total differential. -/
theorem refineTotal_totalDifferential {κ : Type u} {U : ι → Opens X} {V : κ → Opens X}
    (r : TopologicalSpace.OpenCover.Refinement V U)
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) (n : ℤ) :
    (refineTotal r K (n + 1)).comp (totalDifferential U K n) =
      (totalDifferential V K n).comp (refineTotal r K n) := by
  apply DirectSum.addHom_ext'
  intro a
  refine AddMonoidHom.ext fun z => ?_
  simp only [AddMonoidHom.comp_apply, totalDifferential, refineTotal, DirectSum.toAddMonoid_of]
  change refineTotal r K (n + 1) (totalComponent U K n a z) =
    totalComponent V K n a (refine r (K.X (n - a)) a z)
  simp only [totalComponent, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_add, map_zsmul,
    refineTotal, DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply]
  have h1 : refine r (K.X (n - a)) (a + 1) (differential U (K.X (n - a)) a z) =
      differential V (K.X (n - a)) a (refine r (K.X (n - a)) a z) :=
    congrArg (fun φ : cochains U (K.X (n - a)) a →+ cochains V (K.X (n - a)) (a + 1) => φ z)
      (refine_differential r (K.X (n - a)) a)
  have h2 : refine r (K.X (n + 1 - a)) a (coefficientMap U (K.d (n - a) (n + 1 - a)) a z) =
      coefficientMap V (K.d (n - a) (n + 1 - a)) a (refine r (K.X (n - a)) a z) :=
    congrArg (fun φ : cochains U (K.X (n - a)) a →+ cochains V (K.X (n + 1 - a)) a => φ z)
      (refine_coefficientMap r (K.X (n - a)) a (K.X (n + 1 - a)) (K.d (n - a) (n + 1 - a)))
  rw [refine_degreeCast, h1, h2]

/-- The morphism of total complexes induced by a chosen refinement. -/
def refinementMap {κ : Type u} {U : ι → Opens X} {V : κ → Opens X}
    (r : TopologicalSpace.OpenCover.Refinement V U)
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) : totalComplex U K ⟶ totalComplex V K :=
  CochainComplex.ofHom (fun n => AddCommGrpCat.ofHom (refineTotal r K n)) (fun n => by
    rw [totalComplex_d, totalComplex_d]
    apply AddCommGrpCat.hom_ext
    exact (refineTotal_totalDifferential r K n).symm)

/-- The refinement map of total complexes acts by pullback on every summand. -/
theorem refinementMap_component {κ : Type u} {U : ι → Opens X} {V : κ → Opens X}
    (r : TopologicalSpace.OpenCover.Refinement V U)
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) (n : ℤ) (a : ℕ)
    (z : cochains U (K.X (n - a)) a) :
    (refinementMap r K).f n (DirectSum.of (fun i : ℕ => cochains U (K.X (n - i)) i) a z) =
      DirectSum.of (fun i : ℕ => cochains V (K.X (n - i)) i) a (refine r (K.X (n - a)) a z) := by
  change refineTotal r K n (DirectSum.of (fun i : ℕ => cochains U (K.X (n - i)) i) a z) = _
  rw [refineTotal, DirectSum.toAddMonoid_of]
  rfl

end TopologicalSpace.OpenCover.FullCech
