/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Topology.Sheaves.Cohomology.Cech.Refinement
public import Lib.Topology.Sheaves.Cohomology.Cech.RefinementHomotopy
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

Two refinements with the same source and target induce homotopic pullbacks: the prism operator
lists the coarse tuple selected by the first refinement up to a pivot position and the one
selected by the second from the pivot on, and the alternating sum over the pivot satisfies the
prism identity `R_s - R_r = d H + H d`.

## Main definitions

* `cochains`, `differential`, `coefficientMap`, `refine`
* `totalTerm`, `totalDifferential`, `totalComplex`, `refinementMap`
* `prism`, `prism_identity`, `refinementHomotopy`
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

/-! ## Coherence of refinement maps and the prism homotopy -/

/-- Pullback along the identity refinement is the identity. -/
theorem refine_id (U : ι → Opens X) (P : TopCat.Presheaf AddCommGrpCat.{u} X) (a : ℕ) :
    refine (TopologicalSpace.OpenCover.Refinement.refl U) P a = AddMonoidHom.id _ := by
  refine AddMonoidHom.ext fun z => funext fun i => ?_
  show P.map (𝟙 (IndexTuple.intersection U i)).op (z i) = z i
  rw [op_id, P.map_id]
  rfl

/-- Pullback along a composite refinement is the composite of the pullbacks. -/
theorem refine_comp {κ ν : Type u}
    {U : ι → Opens X} {V : κ → Opens X} {W : ν → Opens X}
    (r : TopologicalSpace.OpenCover.Refinement V U) (s : TopologicalSpace.OpenCover.Refinement W V)
    (P : TopCat.Presheaf AddCommGrpCat.{u} X) (a : ℕ) :
    (refine s P a).comp (refine r P a) = refine (r.comp s) P a := by
  refine AddMonoidHom.ext fun z => funext fun i => ?_
  change P.map (s.intersectionHom i).op
      (P.map (r.intersectionHom (s.index ∘ i)).op (z (r.index ∘ (s.index ∘ i)))) =
    P.map ((r.comp s).intersectionHom i).op (z ((r.comp s).index ∘ i))
  rw [map_map_apply]
  exact map_apply_congr U P z rfl _ _

/-- The `k`th prism tuple of two refinements along a fine tuple: the coarse tuple selected by the
first refinement through position `k`, then the one selected by the second from position `k`. -/
def prismIndex {κ : Type u} {U : ι → Opens X} {V : κ → Opens X}
    (r s : TopologicalSpace.OpenCover.Refinement V U) (a : ℕ) (k : Fin (a + 1)) (i : Fin (a + 1) → κ) : Fin (a + 2) → ι :=
  IndexTuple.prism (r.index ∘ i) (s.index ∘ i) k

/-- The fine intersection is contained in the intersection of every prism tuple. -/
theorem prismIntersection_le {κ : Type u} {U : ι → Opens X} {V : κ → Opens X}
    (r s : TopologicalSpace.OpenCover.Refinement V U) (a : ℕ) (k : Fin (a + 1)) (i : Fin (a + 1) → κ) :
    TopologicalSpace.OpenCover.IndexTuple.intersection V i ≤
      TopologicalSpace.OpenCover.IndexTuple.intersection U (prismIndex r s a k i) :=
  (IndexTuple.Subordinate.prism (U := U) (W := IndexTuple.intersection V i)
    (fun j => (iInf_le _ j).trans (r.le (i j))) (fun j => (iInf_le _ j).trans (s.le (i j))) k).intersection_le

/-- The prism operator of two refinements: the alternating sum over the pivot of the restrictions
of the values on the prism tuples. -/
def prism {κ : Type u} {U : ι → Opens X} {V : κ → Opens X}
    (r s : TopologicalSpace.OpenCover.Refinement V U)
    (P : TopCat.Presheaf AddCommGrpCat.{u} X) (a : ℕ) :
    cochains U P (a + 1) →+ cochains V P a where
  toFun z i := ∑ k : Fin (a + 1), (-1 : ℤ) ^ k.val •
    P.map (homOfLE (prismIntersection_le r s a k i)).op (z (prismIndex r s a k i))
  map_zero' := by
    funext i
    simp
  map_add' z w := by
    funext i
    simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]

/-- The component formula for the prism operator. -/
theorem prism_apply {κ : Type u} {U : ι → Opens X} {V : κ → Opens X}
    (r s : TopologicalSpace.OpenCover.Refinement V U) (a : ℕ)
    (P : TopCat.Presheaf AddCommGrpCat.{u} X) (z : cochains U P (a + 1)) (i : Fin (a + 1) → κ) :
    prism r s P a z i = ∑ k : Fin (a + 1), (-1 : ℤ) ^ k.val •
      P.map (homOfLE (prismIntersection_le r s a k i)).op (z (prismIndex r s a k i)) :=
  rfl

section PrismSum

variable {M : Type v} [AddCommGroup M]

/-- The diagonal faces of the prism tuples: deleting the first copy of the pivot. -/
private abbrev prismLeftFace {a : ℕ} (f g : Fin (a + 2) → ι) (k : Fin (a + 2)) : Fin (a + 2) → ι :=
  IndexTuple.face (IndexTuple.prism f g k) k.castSucc

/-- The diagonal faces of the prism tuples: deleting the second copy of the pivot. -/
private abbrev prismRightFace {a : ℕ} (f g : Fin (a + 2) → ι) (k : Fin (a + 2)) : Fin (a + 2) → ι :=
  IndexTuple.face (IndexTuple.prism f g k) k.succ

private theorem prismRightFace_castSucc {a : ℕ} (f g : Fin (a + 2) → ι) (j : Fin (a + 1)) :
    prismRightFace f g j.castSucc = prismLeftFace f g j.succ := by
  change IndexTuple.face (IndexTuple.prism f g j.castSucc) j.castSucc.succ =
    IndexTuple.face (IndexTuple.prism f g j.succ) j.succ.castSucc
  rw [← Fin.succ_castSucc, IndexTuple.face_prism_succ_eq_face_prism_castSucc]

/-- The off-diagonal faces of the prism tuples are the prism tuples of the faces: the sum over
the off-diagonal pairs is the sum over all pairs of a face index and a pivot. -/
private theorem prism_offDiagonal_sum {a : ℕ} (E : (Fin (a + 2) → ι) → M) (f g : Fin (a + 2) → ι) :
    ∑ p ∈ (Finset.univ : Finset (Fin (a + 2) × Fin (a + 3))).filter
        (fun p => ¬ ((p.2 : ℕ) = p.1) ∧ ¬ ((p.2 : ℕ) = p.1 + 1)),
      (-1 : ℤ) ^ ((p.1 : ℕ) + p.2) • E (IndexTuple.face (IndexTuple.prism f g p.1) p.2) =
    ∑ q : Fin (a + 2) × Fin (a + 1),
      -((-1 : ℤ) ^ ((q.1 : ℕ) + q.2) •
        E (IndexTuple.prism (IndexTuple.face f q.1) (IndexTuple.face g q.1) q.2)) := by
  symm
  apply Finset.sum_bij (fun (q : Fin (a + 2) × Fin (a + 1)) _ =>
    if (q.1 : ℕ) ≤ q.2 then (q.2.succ, q.1.castSucc) else (q.2.castSucc, q.1.succ))
  · rintro ⟨j, k⟩ -
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h <;> simp only [Fin.val_succ, Fin.val_castSucc] <;> omega
  · rintro ⟨j, k⟩ - ⟨j', k'⟩ - h
    simp only at h
    rw [Prod.mk_inj]
    split_ifs at h with h₁ h₂ h₂ <;> simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_succ,
      Fin.val_castSucc] at h ⊢ <;> omega
  · rintro ⟨k, l⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨hp1, hp2⟩ := hp
    have hk := k.isLt
    have hl := l.isLt
    by_cases hlk : (l : ℕ) < k
    · refine ⟨(⟨l, by omega⟩, ⟨k - 1, by omega⟩), Finset.mem_univ _, ?_⟩
      rw [if_pos (show (l : ℕ) ≤ k - 1 by omega)]
      exact Prod.ext (Fin.ext (by simp only [Fin.val_succ]; omega))
        (Fin.ext (by simp only [Fin.val_castSucc]))
    · refine ⟨(⟨l - 1, by omega⟩, ⟨k, by omega⟩), Finset.mem_univ _, ?_⟩
      rw [if_neg (show ¬ ((l : ℕ) - 1 ≤ k) by omega)]
      exact Prod.ext (Fin.ext (by simp only [Fin.val_castSucc]))
        (Fin.ext (by simp only [Fin.val_succ]; omega))
  · rintro ⟨j, k⟩ -
    simp only
    split_ifs with h
    · rw [IndexTuple.face_prism_succ_of_le f g j k (Fin.le_iff_val_le_val.mpr (by simpa using h))]
      simp only [Fin.val_succ, Fin.val_castSucc, ← neg_smul]
      congr 1
      rw [show (k : ℕ) + 1 + j = (j + k) + 1 by omega, pow_succ]
      simp
    · rw [IndexTuple.face_prism_castSucc_of_lt f g j k
        (Fin.lt_def.mpr (by simp; omega))]
      simp only [Fin.val_succ, Fin.val_castSucc, ← neg_smul]
      congr 1
      rw [show (k : ℕ) + (j + 1) = (j + k) + 1 by omega, pow_succ]
      simp

/-- The sum over the first diagonal pairs is the sum of the left diagonal faces. -/
private theorem prism_leftDiagonal_sum {a : ℕ} (E : (Fin (a + 2) → ι) → M) (f g : Fin (a + 2) → ι) :
    ∑ p ∈ (Finset.univ : Finset (Fin (a + 2) × Fin (a + 3))).filter (fun p => (p.2 : ℕ) = p.1),
      (-1 : ℤ) ^ ((p.1 : ℕ) + p.2) • E (IndexTuple.face (IndexTuple.prism f g p.1) p.2) =
    ∑ k : Fin (a + 2), E (prismLeftFace f g k) := by
  symm
  apply Finset.sum_bij (fun (k : Fin (a + 2)) _ => (k, k.castSucc))
  · intro k _
    simp
  · intro k _ k' _ h
    simpa using congrArg Prod.fst h
  · rintro ⟨k, l⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact ⟨k, Finset.mem_univ _, by ext <;> simp [hp]⟩
  · intro k _
    simp only [Fin.val_castSucc, ← two_mul, pow_mul]
    simp [prismLeftFace]

/-- The sum over the second diagonal pairs is minus the sum of the right diagonal faces. -/
private theorem prism_rightDiagonal_sum {a : ℕ} (E : (Fin (a + 2) → ι) → M) (f g : Fin (a + 2) → ι) :
    ∑ p ∈ ((Finset.univ : Finset (Fin (a + 2) × Fin (a + 3))).filter
        (fun p => ¬ ((p.2 : ℕ) = p.1))).filter (fun p => (p.2 : ℕ) = p.1 + 1),
      (-1 : ℤ) ^ ((p.1 : ℕ) + p.2) • E (IndexTuple.face (IndexTuple.prism f g p.1) p.2) =
    -∑ k : Fin (a + 2), E (prismRightFace f g k) := by
  rw [← Finset.sum_neg_distrib]
  symm
  apply Finset.sum_bij (fun (k : Fin (a + 2)) _ => (k, k.succ))
  · intro k _
    simp
  · intro k _ k' _ h
    simpa using congrArg Prod.fst h
  · rintro ⟨k, l⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact ⟨k, Finset.mem_univ _, by ext <;> simp [hp]⟩
  · intro k _
    simp only [Fin.val_succ]
    rw [show (k : ℕ) + (k + 1) = 2 * k + 1 by omega, pow_succ, pow_mul]
    simp [prismRightFace]

/-- The telescoping sum of the diagonal faces: the first left face is the second endpoint tuple,
the last right face the first endpoint tuple, and consecutive diagonal faces agree. -/
private theorem prism_diagonal_telescope {a : ℕ} (E : (Fin (a + 2) → ι) → M) (f g : Fin (a + 2) → ι) :
    ∑ k : Fin (a + 2), E (prismLeftFace f g k) - ∑ k : Fin (a + 2), E (prismRightFace f g k) =
      E g - E f := by
  rw [Fin.sum_univ_succ (fun k => E (prismLeftFace f g k)),
    Fin.sum_univ_castSucc (fun k => E (prismRightFace f g k))]
  simp only [prismRightFace_castSucc]
  have h0 : prismLeftFace f g 0 = g := by
    change IndexTuple.face (IndexTuple.prism f g 0) (Fin.castSucc 0) = g
    rw [Fin.castSucc_zero]
    exact IndexTuple.face_prism_zero_zero f g
  have hlast : prismRightFace f g (Fin.last (a + 1)) = f := by
    change IndexTuple.face (IndexTuple.prism f g (Fin.last (a + 1))) (Fin.last (a + 1)).succ = f
    rw [Fin.succ_last]
    exact IndexTuple.face_prism_last_last f g
  rw [h0, hlast]
  abel

/-- The prism identity for an arbitrary function of tuples: the sum over faces of prism tuples
and prism tuples of faces telescopes to the difference of the two endpoint tuples. -/
private theorem prism_sum_identity {a : ℕ} (E : (Fin (a + 2) → ι) → M) (f g : Fin (a + 2) → ι) :
    (∑ j : Fin (a + 2), ∑ k : Fin (a + 1), (-1 : ℤ) ^ ((j : ℕ) + k) •
        E (IndexTuple.prism (IndexTuple.face f j) (IndexTuple.face g j) k)) +
      ∑ k : Fin (a + 2), ∑ l : Fin (a + 3), (-1 : ℤ) ^ ((k : ℕ) + l) •
        E (IndexTuple.face (IndexTuple.prism f g k) l) = E g - E f := by
  rw [← Finset.sum_product' (f := fun (j : Fin (a + 2)) (k : Fin (a + 1)) =>
      (-1 : ℤ) ^ ((j : ℕ) + k) • E (IndexTuple.prism (IndexTuple.face f j) (IndexTuple.face g j) k)),
    ← Finset.sum_product' (f := fun (k : Fin (a + 2)) (l : Fin (a + 3)) =>
      (-1 : ℤ) ^ ((k : ℕ) + l) • E (IndexTuple.face (IndexTuple.prism f g k) l)),
    Finset.univ_product_univ, Finset.univ_product_univ,
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (a + 2) × Fin (a + 3)))
      (fun p => (p.2 : ℕ) = p.1),
    ← Finset.sum_filter_add_sum_filter_not
      ((Finset.univ : Finset (Fin (a + 2) × Fin (a + 3))).filter (fun p => ¬ ((p.2 : ℕ) = p.1)))
      (fun p => (p.2 : ℕ) = p.1 + 1),
    prism_leftDiagonal_sum, prism_rightDiagonal_sum, Finset.filter_filter,
    prism_offDiagonal_sum, Finset.sum_neg_distrib]
  have := prism_diagonal_telescope E f g
  rw [sub_eq_add_neg] at this
  rw [← this]
  abel

end PrismSum

/-- The value of a cochain on a tuple, restricted in two steps to a fine intersection, is the
value recorded by any function agreeing with the restricted values. -/
private theorem prism_apply_as (U : ι → Opens X) (P : TopCat.Presheaf AddCommGrpCat.{u} X) {a : ℕ}
    (z : cochains U P a) {W : Opens X} (E : (Fin (a + 1) → ι) → P.obj (op W))
    (hE : ∀ τ (h : W ≤ IndexTuple.intersection U τ), E τ = P.map (homOfLE h).op (z τ))
    (τ τ' : Fin (a + 1) → ι) (hτ : τ = τ') (h : W ≤ IndexTuple.intersection U τ') {A : Opens X}
    (h₁ : W ≤ A) (h₂ : A ≤ IndexTuple.intersection U τ) :
    P.map (homOfLE h₁).op (P.map (homOfLE h₂).op (z τ)) = E τ' := by
  subst hτ
  rw [hE τ h, map_map_apply]
  exact map_congr_hom P _ _ _

/-- The prism identity in positive degree: the difference of the pullbacks along two refinements
is the anticommutator of the prism operator with the differentials (Godement II.5.3, Stacks
Project Tag 01FM). -/
theorem prism_identity {κ : Type u} {U : ι → Opens X} {V : κ → Opens X}
    (r s : TopologicalSpace.OpenCover.Refinement V U)
    (P : TopCat.Presheaf AddCommGrpCat.{u} X) (a : ℕ) :
    refine s P (a + 1) - refine r P (a + 1) =
      (differential V P a).comp (prism r s P a) +
      (prism r s P (a + 1)).comp (differential U P (a + 1)) := by
  refine AddMonoidHom.ext fun z => funext fun i => ?_
  let W := IndexTuple.intersection V i
  let E : (Fin (a + 2) → ι) → P.obj (op W) := fun τ =>
    @dite _ (W ≤ IndexTuple.intersection U τ) (Classical.propDecidable _)
      (fun h => P.map (homOfLE h).op (z τ)) (fun _ => 0)
  have hE : ∀ τ (h : W ≤ IndexTuple.intersection U τ), E τ = P.map (homOfLE h).op (z τ) :=
    fun τ h => dif_pos h
  have hsub : ∀ τ : Fin (a + 2) → ι, IndexTuple.Subordinate U W τ → W ≤ IndexTuple.intersection U τ :=
    fun τ hτ => hτ.intersection_le
  have hf : IndexTuple.Subordinate U W (r.index ∘ i) := fun j => (iInf_le _ j).trans (r.le (i j))
  have hg : IndexTuple.Subordinate U W (s.index ∘ i) := fun j => (iInf_le _ j).trans (s.le (i j))
  have key := prism_sum_identity E (r.index ∘ i) (s.index ∘ i)
  have h1 : differential V P a (prism r s P a z) i =
      ∑ j : Fin (a + 2), ∑ k : Fin (a + 1), (-1 : ℤ) ^ ((j : ℕ) + k) •
        E (IndexTuple.prism (IndexTuple.face (r.index ∘ i) j) (IndexTuple.face (s.index ∘ i) j) k) := by
    rw [differential_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [prism_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_zsmul, smul_smul, ← pow_add]
    congr 1
    exact prism_apply_as U P z E hE _ _ rfl (hsub _ ((hf.face j).prism (hg.face j) k)) _ _
  have h2 : prism r s P (a + 1) (differential U P (a + 1) z) i =
      ∑ k : Fin (a + 2), ∑ l : Fin (a + 3), (-1 : ℤ) ^ ((k : ℕ) + l) •
        E (IndexTuple.face (IndexTuple.prism (r.index ∘ i) (s.index ∘ i) k) l) := by
    rw [prism_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [differential_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_zsmul, smul_smul, ← pow_add]
    congr 1
    exact prism_apply_as U P z E hE _ _ rfl (hsub _ ((hf.prism hg k).face l)) _ _
  have h3 : P.map (s.intersectionHom i).op (z (s.index ∘ i)) = E (s.index ∘ i) :=
    (hE _ (hsub _ hg)).symm
  have h4 : P.map (r.intersectionHom i).op (z (r.index ∘ i)) = E (r.index ∘ i) :=
    (hE _ (hsub _ hf)).symm
  change P.map (s.intersectionHom i).op (z (s.index ∘ i)) -
      P.map (r.intersectionHom i).op (z (r.index ∘ i)) =
    differential V P a (prism r s P a z) i + prism r s P (a + 1) (differential U P (a + 1) z) i
  rw [h1, h2, h3, h4, key]

/-- The prism identity in degree zero: there the prism operator has no target below, and the
difference of the pullbacks is the prism operator applied after the differential. -/
theorem prism_identity_zero {κ : Type u} {U : ι → Opens X} {V : κ → Opens X}
    (r s : TopologicalSpace.OpenCover.Refinement V U)
    (P : TopCat.Presheaf AddCommGrpCat.{u} X) :
    refine s P 0 - refine r P 0 = (prism r s P 0).comp (differential U P 0) := by
  refine AddMonoidHom.ext fun z => funext fun i => ?_
  change P.map (s.intersectionHom i).op (z (s.index ∘ i)) -
      P.map (r.intersectionHom i).op (z (r.index ∘ i)) =
    prism r s P 0 (differential U P 0 z) i
  rw [prism_apply, Fin.sum_univ_one, differential_apply, Fin.sum_univ_two, map_add, map_zsmul,
    map_zsmul]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul,
    ← sub_eq_add_neg]
  rw [map_map_apply, map_map_apply]
  exact congrArg₂ (fun x y : P.obj (op (IndexTuple.intersection V i)) => x - y)
    (map_apply_congr U P z (IndexTuple.face_prism_zero_zero (r.index ∘ i) (s.index ∘ i)).symm _ _)
    (map_apply_congr U P z (show IndexTuple.face (IndexTuple.prism (r.index ∘ i) (s.index ∘ i) 0) 1 =
      r.index ∘ i from IndexTuple.face_prism_last_last (r.index ∘ i) (s.index ∘ i)).symm _ _)

/-- The prism operator commutes with change of coefficients. -/
theorem prism_coefficientMap {κ : Type u} {U : ι → Opens X} {V : κ → Opens X}
    (r s : TopologicalSpace.OpenCover.Refinement V U)
    {P Q : TopCat.Presheaf AddCommGrpCat.{u} X} (η : P ⟶ Q) (a : ℕ) (z : cochains U P (a + 1)) :
    prism r s Q a (coefficientMap U η (a + 1) z) = coefficientMap V η a (prism r s P a z) := by
  funext i
  change _ = η.app _ (prism r s P a z i)
  rw [prism_apply, prism_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul]
  congr 1
  exact (η.naturality_apply (homOfLE (prismIntersection_le r s a k i)).op _).symm

/-! ## The homotopy between the refinement maps of total complexes -/

private theorem prism_degreeCast {κ : Type u} {U : ι → Opens X} {V : κ → Opens X}
    (r s : TopologicalSpace.OpenCover.Refinement V U)
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) (a : ℕ) {i j : ℤ} (h : i = j)
    (z : cochains U (K.X i) (a + 1)) :
    prism r s (K.X j) a (degreeCast U K (a + 1) h z) = degreeCast V K a h (prism r s (K.X i) a z) := by
  subst h
  rfl

private theorem degreeCast_degreeCast (U : ι → Opens X)
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) (a : ℕ) {i j k : ℤ} (h : i = j)
    (h' : j = k) (z : cochains U (K.X i) a) :
    degreeCast U K a h' (degreeCast U K a h z) = degreeCast U K a (h.trans h') z := by
  subst h
  subst h'
  rfl

private theorem degreeCast_self (U : ι → Opens X)
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) (a : ℕ) {i : ℤ} (h : i = i)
    (z : cochains U (K.X i) a) : degreeCast U K a h z = z :=
  rfl

/-- The prism operator on the total complex: on the summand of Čech degree `a + 1` it is the
prism operator, transported to the total degree one below; on Čech degree `0` it vanishes. -/
def homotopyPrism {κ : Type u} {U : ι → Opens X} {V : κ → Opens X}
    (r s : TopologicalSpace.OpenCover.Refinement V U)
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) (n : ℤ) :
    totalTerm U K n →+ totalTerm V K (n - 1) :=
  DirectSum.toAddMonoid fun a => match a with
    | 0 => 0
    | a + 1 =>
        (DirectSum.of (fun i : ℕ => cochains V (K.X (n - 1 - i)) i) a).comp
          ((degreeCast V K a (by omega : n - (a + 1 : ℕ) = n - 1 - a)).toAddMonoidHom.comp
            (prism r s (K.X (n - (a + 1 : ℕ))) a))

/-- Transport of the total term along an equality of total degrees. -/
def totalDegreeCast (U : ι → Opens X) (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ)
    {m n : ℤ} (h : m = n) : totalTerm U K m ≃+ totalTerm U K n := by
  subst h
  exact AddEquiv.refl _

private theorem totalDegreeCast_of (U : ι → Opens X)
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) {m n : ℤ} (h : m = n) (a : ℕ)
    (z : cochains U (K.X (m - a)) a) :
    totalDegreeCast U K h (DirectSum.of (fun i : ℕ => cochains U (K.X (m - i)) i) a z) =
      DirectSum.of (fun i : ℕ => cochains U (K.X (n - i)) i) a
        (degreeCast U K a (by rw [h]) z) := by
  subst h
  rfl

/-- The sparse family of degree-lowering maps underlying the refinement homotopy. -/
def prismHom {κ : Type u} {U : ι → Opens X} {V : κ → Opens X}
    (r s : TopologicalSpace.OpenCover.Refinement V U)
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) (i j : ℤ) :
    (totalComplex U K).X i ⟶ (totalComplex V K).X j :=
  if h : j + 1 = i then
    AddCommGrpCat.ofHom
      ((totalDegreeCast V K (by omega : i - 1 = j)).toAddMonoidHom.comp (-(homotopyPrism r s K i)))
  else 0

theorem prismHom_zero {κ : Type u} {U : ι → Opens X} {V : κ → Opens X}
    (r s : TopologicalSpace.OpenCover.Refinement V U)
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) (i j : ℤ)
    (hij : ¬ (ComplexShape.up ℤ).Rel j i) : prismHom r s K i j = 0 := by
  rw [prismHom]
  exact dif_neg hij

private theorem refineTotal_of {κ : Type u} {U : ι → Opens X} {V : κ → Opens X}
    (r : TopologicalSpace.OpenCover.Refinement V U)
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) (n : ℤ) (a : ℕ)
    (z : cochains U (K.X (n - a)) a) :
    refineTotal r K n (DirectSum.of (fun i : ℕ => cochains U (K.X (n - i)) i) a z) =
      DirectSum.of (fun i : ℕ => cochains V (K.X (n - i)) i) a (refine r (K.X (n - a)) a z) := by
  rw [refineTotal, DirectSum.toAddMonoid_of]
  rfl

private theorem totalDifferential_of (U : ι → Opens X)
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) (n : ℤ) (a : ℕ)
    (z : cochains U (K.X (n - a)) a) :
    totalDifferential U K n (DirectSum.of (fun i : ℕ => cochains U (K.X (n - i)) i) a z) =
      DirectSum.of (fun i : ℕ => cochains U (K.X (n + 1 - i)) i) (a + 1)
        (degreeCast U K (a + 1) (by omega) (differential U (K.X (n - a)) a z)) +
      (-1 : ℤ) ^ a • DirectSum.of (fun i : ℕ => cochains U (K.X (n + 1 - i)) i) a
        (coefficientMap U (K.d (n - a) (n + 1 - a)) a z) := by
  rw [totalDifferential, DirectSum.toAddMonoid_of]
  rfl

private theorem homotopyPrism_of_zero {κ : Type u} {U : ι → Opens X} {V : κ → Opens X}
    (r s : TopologicalSpace.OpenCover.Refinement V U)
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) (n : ℤ)
    (z : cochains U (K.X (n - (0 : ℕ))) 0) :
    homotopyPrism r s K n (DirectSum.of (fun i : ℕ => cochains U (K.X (n - i)) i) 0 z) = 0 := by
  rw [homotopyPrism, DirectSum.toAddMonoid_of]
  rfl

private theorem homotopyPrism_of_succ {κ : Type u} {U : ι → Opens X} {V : κ → Opens X}
    (r s : TopologicalSpace.OpenCover.Refinement V U)
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) (n : ℤ) (b : ℕ)
    (z : cochains U (K.X (n - (b + 1 : ℕ))) (b + 1)) :
    homotopyPrism r s K n (DirectSum.of (fun i : ℕ => cochains U (K.X (n - i)) i) (b + 1) z) =
      DirectSum.of (fun i : ℕ => cochains V (K.X (n - 1 - i)) i) b
        (degreeCast V K b (by omega) (prism r s (K.X (n - (b + 1 : ℕ))) b z)) := by
  rw [homotopyPrism, DirectSum.toAddMonoid_of]
  rfl

/-- The homotopy identity on a summand of Čech degree zero. -/
theorem prismHom_comm_zero {κ : Type u} {U : ι → Opens X} {V : κ → Opens X}
    (r s : TopologicalSpace.OpenCover.Refinement V U)
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) (m : ℤ)
    (z : cochains U (K.X (m + 1 - (0 : ℕ))) 0) :
    refineTotal r K (m + 1) (DirectSum.of (fun i : ℕ => cochains U (K.X (m + 1 - i)) i) 0 z) =
      totalDegreeCast V K (by omega : m + 1 + 1 - 1 = m + 1)
        (-(homotopyPrism r s K (m + 1 + 1) (totalDifferential U K (m + 1)
          (DirectSum.of (fun i : ℕ => cochains U (K.X (m + 1 - i)) i) 0 z)))) +
      totalDifferential V K m (totalDegreeCast V K (by omega : m + 1 - 1 = m)
        (-(homotopyPrism r s K (m + 1)
          (DirectSum.of (fun i : ℕ => cochains U (K.X (m + 1 - i)) i) 0 z)))) +
      refineTotal s K (m + 1) (DirectSum.of (fun i : ℕ => cochains U (K.X (m + 1 - i)) i) 0 z) := by
  have hz := congrArg (fun φ : cochains U (K.X (m + 1 - (0 : ℕ))) 0 →+
      cochains V (K.X (m + 1 - (0 : ℕ))) 0 => φ z) (prism_identity_zero r s (K.X (m + 1 - (0 : ℕ))))
  change refine s (K.X (m + 1 - (0 : ℕ))) 0 z - refine r (K.X (m + 1 - (0 : ℕ))) 0 z =
    prism r s (K.X (m + 1 - (0 : ℕ))) 0 (differential U (K.X (m + 1 - (0 : ℕ))) 0 z) at hz
  have hr : refine r (K.X (m + 1 - (0 : ℕ))) 0 z = refine s (K.X (m + 1 - (0 : ℕ))) 0 z -
      prism r s (K.X (m + 1 - (0 : ℕ))) 0 (differential U (K.X (m + 1 - (0 : ℕ))) 0 z) := by
    rw [← hz]
    abel
  simp only [refineTotal_of, homotopyPrism_of_zero, neg_zero, map_zero, totalDifferential_of,
    map_add, homotopyPrism_of_succ, map_neg, totalDegreeCast_of,
    prism_degreeCast, degreeCast_degreeCast, degreeCast_self, pow_zero, one_smul]
  rw [hr, map_sub]
  abel

/-- The homotopy identity on a summand of positive Čech degree. -/
theorem prismHom_comm_succ {κ : Type u} {U : ι → Opens X} {V : κ → Opens X}
    (r s : TopologicalSpace.OpenCover.Refinement V U)
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) (m : ℤ) (b : ℕ)
    (z : cochains U (K.X (m + 1 - (b + 1 : ℕ))) (b + 1)) :
    refineTotal r K (m + 1) (DirectSum.of (fun i : ℕ => cochains U (K.X (m + 1 - i)) i) (b + 1) z) =
      totalDegreeCast V K (by omega : m + 1 + 1 - 1 = m + 1)
        (-(homotopyPrism r s K (m + 1 + 1) (totalDifferential U K (m + 1)
          (DirectSum.of (fun i : ℕ => cochains U (K.X (m + 1 - i)) i) (b + 1) z)))) +
      totalDifferential V K m (totalDegreeCast V K (by omega : m + 1 - 1 = m)
        (-(homotopyPrism r s K (m + 1)
          (DirectSum.of (fun i : ℕ => cochains U (K.X (m + 1 - i)) i) (b + 1) z)))) +
      refineTotal s K (m + 1) (DirectSum.of (fun i : ℕ => cochains U (K.X (m + 1 - i)) i) (b + 1) z) := by
  have hz := congrArg (fun φ : cochains U (K.X (m + 1 - (b + 1 : ℕ))) (b + 1) →+
      cochains V (K.X (m + 1 - (b + 1 : ℕ))) (b + 1) => φ z)
    (prism_identity r s (K.X (m + 1 - (b + 1 : ℕ))) b)
  change refine s (K.X (m + 1 - (b + 1 : ℕ))) (b + 1) z - refine r (K.X (m + 1 - (b + 1 : ℕ))) (b + 1) z =
    differential V (K.X (m + 1 - (b + 1 : ℕ))) b (prism r s (K.X (m + 1 - (b + 1 : ℕ))) b z) +
      prism r s (K.X (m + 1 - (b + 1 : ℕ))) (b + 1)
        (differential U (K.X (m + 1 - (b + 1 : ℕ))) (b + 1) z) at hz
  have hr : refine r (K.X (m + 1 - (b + 1 : ℕ))) (b + 1) z =
      refine s (K.X (m + 1 - (b + 1 : ℕ))) (b + 1) z -
      (differential V (K.X (m + 1 - (b + 1 : ℕ))) b (prism r s (K.X (m + 1 - (b + 1 : ℕ))) b z) +
        prism r s (K.X (m + 1 - (b + 1 : ℕ))) (b + 1)
          (differential U (K.X (m + 1 - (b + 1 : ℕ))) (b + 1) z)) := by
    rw [← hz]
    abel
  simp only [refineTotal_of, homotopyPrism_of_succ, map_neg, totalDegreeCast_of,
    totalDifferential_of, map_add, map_zsmul, prism_degreeCast, differential_degreeCast,
    prism_coefficientMap, degreeCast_degreeCast, degreeCast_self]
  rw [coefficientMap_d_degreeCast V K b (by omega : m + 1 - (b + 1 : ℕ) = m - b)
    (by omega : m + 1 + 1 - (b + 1 : ℕ) = m + 1 - b)]
  rw [hr, map_sub, map_add]
  simp only [pow_succ, mul_neg_one, neg_smul]
  abel

/-- Two refinements with the same source and target induce homotopic morphisms of total
complexes: the homotopy is the negative of the prism operator (Godement II.5.3). -/
def refinementHomotopy {κ : Type u} {U : ι → Opens X} {V : κ → Opens X}
    (r : TopologicalSpace.OpenCover.Refinement V U)
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ)
    (s : TopologicalSpace.OpenCover.Refinement V U) :
    _root_.Homotopy (refinementMap r K) (refinementMap s K) where
  hom i j := prismHom r s K i j
  zero i j hij := prismHom_zero r s K i j hij
  comm n := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (sub_add_cancel n 1).symm⟩
    rw [dNext_eq (prismHom r s K) (show (ComplexShape.up ℤ).Rel (m + 1) (m + 1 + 1) from rfl),
      prevD_eq (prismHom r s K) (show (ComplexShape.up ℤ).Rel m (m + 1) from rfl),
      totalComplex_d, totalComplex_d]
    change AddCommGrpCat.ofHom (refineTotal r K (m + 1)) = _ + _ + AddCommGrpCat.ofHom (refineTotal s K (m + 1))
    simp only [prismHom, ↓reduceDIte]
    apply AddCommGrpCat.hom_ext
    apply DirectSum.addHom_ext'
    intro a
    refine AddMonoidHom.ext fun z => ?_
    cases a with
    | zero => exact prismHom_comm_zero r s K m z
    | succ b => exact prismHom_comm_succ r s K m b z

end TopologicalSpace.OpenCover.FullCech
