/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.CategoryTheory.Sites.Leray.RefinedRepresentatives
public import Lib.Topology.Sheaves.Cohomology.Cech.DirectedSystem
public import Lib.Topology.Sheaves.Cohomology.Cech.FullRefinement
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.Sheaves.Abelian

/-!
# The singular transgression on classes of refined representatives

Two refined representatives `(z, h)`, `(z', h')` of degree `q + 1` are related when, after a common
refinement, `z - z'` is a vertical boundary.  This is exactly equality of their classes in the
singular page-two term `Ȟ⁰(Y; Hᑫ⁺¹)`: in degree zero a Čech class determines its cocycle after
refinement, and componentwise equality of singular classes means that the cocycles differ by a
boundary.  The class map therefore identifies the quotient by this relation with the page-two
term, and the obstruction `[[δh]]` descends to the quotient, where it is the singular two-lift
map.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory Opposite TopologicalSpace
universe u v w

namespace CategoryTheory.Sheaf.Leray.SingularComparison

/-- Two refined representatives are related when, on a common refinement, their first lifts
differ by a vertical boundary. -/
def RepresentativeRelated {X Y : TopCat.{0}} (f : X ⟶ Y) (q : ℕ) (r s : RefinedRepresentative f q) : Prop :=
  ∃ (W : TopologicalSpace.OpenCover.SetOpenCover Y)
    (i : TopologicalSpace.OpenCover.Refinement W.family r.1.family)
    (j : TopologicalSpace.OpenCover.Refinement W.family s.1.family)
    (t : TopologicalSpace.OpenCover.FullCech.cochains W.family ((singularPresheafComplex f).X q) 0),
    TopologicalSpace.OpenCover.FullCech.refine i ((singularPresheafComplex f).X (q + 1)) 0 r.2.val.1 -
      TopologicalSpace.OpenCover.FullCech.refine j ((singularPresheafComplex f).X (q + 1)) 0 s.2.val.1 =
      TopologicalSpace.OpenCover.FullCech.coefficientMap W.family ((singularPresheafComplex f).d q (q + 1)) 0 t

section Helpers

variable {X Y : TopCat.{0}} (f : X ⟶ Y) (q : ℕ)

/-- Pullback along a refinement preserves cochains of singular cocycles. -/
private theorem refine_isVerticalCocycle {ι κ : Type} {U : ι → Opens Y} {V : κ → Opens Y}
    (ρ : TopologicalSpace.OpenCover.Refinement V U) {a b : ℕ}
    (z : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X b) a)
    (hz : TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d b (b + 1)) a z = 0) :
    TopologicalSpace.OpenCover.FullCech.coefficientMap V ((singularPresheafComplex f).d b (b + 1)) a
      (TopologicalSpace.OpenCover.FullCech.refine ρ ((singularPresheafComplex f).X b) a z) = 0 := by
  have e := DFunLike.congr_fun (TopologicalSpace.OpenCover.FullCech.refine_coefficientMap ρ
    ((singularPresheafComplex f).X b) a ((singularPresheafComplex f).X (b + 1))
    ((singularPresheafComplex f).d b (b + 1))) z
  refine e.symm.trans ?_
  change TopologicalSpace.OpenCover.FullCech.refine ρ ((singularPresheafComplex f).X (b + 1)) a
    (TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d b (b + 1)) a z) = 0
  rw [hz, map_zero]

/-- The class of a refined representative is computed on any refinement of its cover. -/
private theorem representativeClass_eq_refine (r : RefinedRepresentative f q)
    (W : TopologicalSpace.OpenCover.SetOpenCover Y)
    (i : TopologicalSpace.OpenCover.Refinement W.family r.1.family)
    (hW : TopologicalSpace.OpenCover.FullCech.differential W.family (preCohomology f (q + 1)) 0
      (verticalClass f W.family 0 (q + 1)
        (TopologicalSpace.OpenCover.FullCech.refine i ((singularPresheafComplex f).X (q + 1)) 0 r.2.val.1)
        (refine_isVerticalCocycle f i r.2.val.1 r.2.property.1)) = 0) :
    representativeClass f q r =
      TopologicalSpace.OpenCover.FullCech.classToRefined (preCohomology f (q + 1)) W 0
        (verticalClass f W.family 0 (q + 1)
          (TopologicalSpace.OpenCover.FullCech.refine i ((singularPresheafComplex f).X (q + 1)) 0 r.2.val.1)
          (refine_isVerticalCocycle f i r.2.val.1 r.2.property.1)) hW := by
  have hv := verticalClass_refine f r.1.family i r.2.val.1 r.2.property.1
    (refine_isVerticalCocycle f i r.2.val.1 r.2.property.1)
  have hW' := hW
  rw [hv] at hW'
  refine ((TopologicalSpace.OpenCover.FullCech.classToRefined_refine _ i 0 _ _ hW').symm).trans ?_
  exact TopologicalSpace.OpenCover.FullCech.classToRefined_congr _ W 0 hv.symm hW' hW

/-- Cochains of singular cocycles differing by a vertical boundary have the same vertical
class. -/
private theorem verticalClass_eq_of_sub {ι : Type} {U : ι → Opens Y} {a : ℕ}
    (z z' : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X (q + 1)) a)
    (hz : TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d (q + 1) (q + 1 + 1)) a z = 0)
    (hz' : TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d (q + 1) (q + 1 + 1)) a z' = 0)
    (t : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X q) a)
    (ht : z - z' = TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d q (q + 1)) a t) :
    verticalClass f U a (q + 1) z hz = verticalClass f U a (q + 1) z' hz' := by
  apply verticalClass_eq_of
  intro k
  let P := singularPresheafComplex f
  obtain ⟨w', hw'⟩ := exists_iCycles_app P (q + 1) _ _ (congrFun hz' k)
  refine ⟨w' + (P.toCycles q (q + 1)).app _ (t k), ?_, ?_⟩
  · rw [map_add, hw']
    change z' k + ((P.toCycles q (q + 1) ≫ P.iCycles (q + 1)).app _) (t k) = z k
    rw [HomologicalComplex.toCycles_i]
    have := congrFun ht k
    change z k - z' k = (P.d q (q + 1)).app _ (t k) at this
    rw [← this]
    abel
  · rw [map_add, verticalClass_component f U a (q + 1) z' hz' k w' hw']
    change _ + ((P.toCycles q (q + 1) ≫ P.homologyπ (q + 1)).app _) (t k) = _
    rw [HomologicalComplex.toCycles_comp_homologyπ]
    change _ + 0 = _
    rw [add_zero]

/-- In degree zero, two full Čech cocycles with the same class in the refinement limit agree
after a refinement. -/
private theorem exists_refine_eq_of_classToRefined_eq {P : TopCat.Presheaf AddCommGrpCat.{0} Y}
    {U : TopologicalSpace.OpenCover.SetOpenCover Y}
    (a b : TopologicalSpace.OpenCover.FullCech.cochains U.family P 0)
    (ha : TopologicalSpace.OpenCover.FullCech.differential U.family P 0 a = 0)
    (hb : TopologicalSpace.OpenCover.FullCech.differential U.family P 0 b = 0)
    (h : TopologicalSpace.OpenCover.FullCech.classToRefined P U 0 a ha =
      TopologicalSpace.OpenCover.FullCech.classToRefined P U 0 b hb) :
    ∃ (W : TopologicalSpace.OpenCover.SetOpenCover Y)
      (ρ : TopologicalSpace.OpenCover.Refinement W.family U.family),
      TopologicalSpace.OpenCover.FullCech.refine ρ P 0 a =
        TopologicalSpace.OpenCover.FullCech.refine ρ P 0 b := by
  unfold TopologicalSpace.OpenCover.FullCech.classToRefined at h
  rw [TopologicalSpace.OpenCover.SetOpenCover.toCechCohomology_apply_eq_iff_exists_refinement] at h
  obtain ⟨W, hUW, hW⟩ := h
  let ρ := TopologicalSpace.OpenCover.SetOpenCover.refinementOfLE hUW
  refine ⟨W, ρ, ?_⟩
  rw [TopologicalSpace.OpenCover.SetOpenCover.normalizedCechCohomologyMap_eq P hUW ρ 0] at hW
  have key := TopologicalSpace.OpenCover.FullCech.toOrdered_refinement_homology P ρ 0
  have hW' := (ConcreteCategory.congr_hom key _).trans (hW.trans (ConcreteCategory.congr_hom key _).symm)
  simp only [ConcreteCategory.comp_apply] at hW'
  have hinj : Function.Injective (HomologicalComplex.homologyMap
      (TopologicalSpace.OpenCover.FullCech.toOrdered P W) 0) := by
    have := TopologicalSpace.OpenCover.FullCech.toOrdered_quasiIso P W
    exact (ConcreteCategory.bijective_of_isIso _).1
  have hc := hinj hW'
  change CohomologyLongExact.cohomologyHom _ 0 _ = CohomologyLongExact.cohomologyHom _ 0 _ at hc
  rw [CochainCocycle.cohomologyHom_cocycleClass, CochainCocycle.cohomologyHom_cocycleClass,
    CochainCocycle.cocycleClass_eq_iff_zero] at hc
  exact hc

/-- The vertical class of a refined first lift is a Čech cocycle. -/
private theorem refined_isCocycle (r : RefinedRepresentative f q)
    {W : TopologicalSpace.OpenCover.SetOpenCover Y}
    (i : TopologicalSpace.OpenCover.Refinement W.family r.1.family) :
    TopologicalSpace.OpenCover.FullCech.differential W.family (preCohomology f (q + 1)) 0
      (verticalClass f W.family 0 (q + 1)
        (TopologicalSpace.OpenCover.FullCech.refine i ((singularPresheafComplex f).X (q + 1)) 0 r.2.val.1)
        (refine_isVerticalCocycle f i r.2.val.1 r.2.property.1)) = 0 := by
  rw [verticalClass_refine f r.1.family i r.2.val.1 r.2.property.1]
  have e := DFunLike.congr_fun (TopologicalSpace.OpenCover.FullCech.refine_differential i
    (preCohomology f (q + 1)) 0) (verticalClass f r.1.family 0 (q + 1) r.2.val.1 r.2.property.1)
  refine e.symm.trans ?_
  change TopologicalSpace.OpenCover.FullCech.refine i (preCohomology f (q + 1)) 1
    (TopologicalSpace.OpenCover.FullCech.differential r.1.family (preCohomology f (q + 1)) 0
      (verticalClass f r.1.family 0 (q + 1) r.2.val.1 r.2.property.1)) = 0
  rw [representative_isCocycle, map_zero]

/-- Cochains of singular cocycles with the same vertical class differ by a vertical boundary. -/
private theorem exists_sub_eq_boundary {ι : Type} {U : ι → Opens Y}
    (z z' : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X (q + 1)) 0)
    (hz : TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d (q + 1) (q + 1 + 1)) 0 z = 0)
    (hz' : TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d (q + 1) (q + 1 + 1)) 0 z' = 0)
    (h : verticalClass f U 0 (q + 1) z hz = verticalClass f U 0 (q + 1) z' hz') :
    ∃ t : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X q) 0,
      z - z' = TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d q (q + 1)) 0 t := by
  let P := singularPresheafComplex f
  have ht : ∀ k : Fin 1 → ι, ∃ t, (P.d q (q + 1)).app _ t = z k - z' k := by
    intro k
    obtain ⟨wr, hwr⟩ := exists_iCycles_app P (q + 1) _ _ (congrFun hz k)
    obtain ⟨ws, hws⟩ := exists_iCycles_app P (q + 1) _ _ (congrFun hz' k)
    have hπ : (P.homologyπ (q + 1)).app _ (wr - ws) = 0 := by
      rw [map_sub, ← verticalClass_component f U 0 (q + 1) z hz k wr hwr,
        ← verticalClass_component f U 0 (q + 1) z' hz' k ws hws, h, sub_self]
    obtain ⟨t, ht⟩ := (homologyπ_app_eq_zero_iff P q _ (wr - ws)).1 hπ
    exact ⟨t, ht.trans (by rw [map_sub, hwr, hws])⟩
  choose t ht using ht
  exact ⟨t, funext fun k => (ht k).symm⟩

end Helpers

/-- Two refined representatives are related exactly when they have the same class in the
singular page-two term. -/
theorem representativeRelated_iff {X Y : TopCat.{0}} (f : X ⟶ Y) (q : ℕ) (r s : RefinedRepresentative f q) :
    RepresentativeRelated f q r s ↔ representativeClass f q r = representativeClass f q s := by
  let P := singularPresheafComplex f
  constructor
  · rintro ⟨W, i, j, t, ht⟩
    rw [representativeClass_eq_refine f q r W i (refined_isCocycle f q r i),
      representativeClass_eq_refine f q s W j (refined_isCocycle f q s j)]
    exact TopologicalSpace.OpenCover.FullCech.classToRefined_congr _ W 0
      (verticalClass_eq_of_sub f q _ _ _ _ t ht) _ _
  · intro hcl
    let W0 := TopologicalSpace.OpenCover.SetOpenCover.commonRefinement r.1 s.1
    let i0 : TopologicalSpace.OpenCover.Refinement W0.family r.1.family :=
      TopologicalSpace.OpenCover.SetOpenCover.commonRefinementLeft r.1 s.1
    let j0 : TopologicalSpace.OpenCover.Refinement W0.family s.1.family :=
      TopologicalSpace.OpenCover.SetOpenCover.commonRefinementRight r.1 s.1
    have e1 := representativeClass_eq_refine f q r W0 i0 (refined_isCocycle f q r i0)
    have e2 := representativeClass_eq_refine f q s W0 j0 (refined_isCocycle f q s j0)
    obtain ⟨W, ρ, hρ⟩ := exists_refine_eq_of_classToRefined_eq _ _ _ _ (e1.symm.trans (hcl.trans e2))
    have hv : verticalClass f W.family 0 (q + 1)
        (TopologicalSpace.OpenCover.FullCech.refine ρ (P.X (q + 1)) 0
          (TopologicalSpace.OpenCover.FullCech.refine i0 (P.X (q + 1)) 0 r.2.val.1))
        (refine_isVerticalCocycle f ρ _ (refine_isVerticalCocycle f i0 r.2.val.1 r.2.property.1)) =
      verticalClass f W.family 0 (q + 1)
        (TopologicalSpace.OpenCover.FullCech.refine ρ (P.X (q + 1)) 0
          (TopologicalSpace.OpenCover.FullCech.refine j0 (P.X (q + 1)) 0 s.2.val.1))
        (refine_isVerticalCocycle f ρ _ (refine_isVerticalCocycle f j0 s.2.val.1 s.2.property.1)) :=
      (verticalClass_refine f W0.family ρ _ (refine_isVerticalCocycle f i0 r.2.val.1 r.2.property.1) _).trans
        (hρ.trans (verticalClass_refine f W0.family ρ _
          (refine_isVerticalCocycle f j0 s.2.val.1 s.2.property.1) _).symm)
    obtain ⟨t, ht⟩ := exists_sub_eq_boundary f q _ _ _ _ hv
    have hcr := DFunLike.congr_fun (TopologicalSpace.OpenCover.FullCech.refine_comp i0 ρ (P.X (q + 1)) 0) r.2.val.1
    have hcs := DFunLike.congr_fun (TopologicalSpace.OpenCover.FullCech.refine_comp j0 ρ (P.X (q + 1)) 0) s.2.val.1
    exact ⟨W, i0.comp ρ, j0.comp ρ, t, (congrArg₂ (· - ·) hcr hcs).symm.trans ht⟩

/-- The relation of having the same class. -/
def representativeSetoid {X Y : TopCat.{0}} (f : X ⟶ Y) (q : ℕ) : Setoid (RefinedRepresentative f q) :=
  { r := RepresentativeRelated f q
    iseqv := by
      constructor
      · intro r; exact (representativeRelated_iff f q r r).mpr rfl
      · intro r s h; exact (representativeRelated_iff f q s r).mpr
          ((representativeRelated_iff f q r s).mp h).symm
      · intro r s t h k; exact (representativeRelated_iff f q r t).mpr
          (((representativeRelated_iff f q r s).mp h).trans
            ((representativeRelated_iff f q s t).mp k)) }

/-- The class map on the quotient by the relation. -/
def quotientRepresentativeClass {X Y : TopCat.{0}} (f : X ⟶ Y) (q : ℕ) :
    _root_.Quotient (representativeSetoid f q) → singularPageTwo f 0 (q + 1) :=
  _root_.Quotient.lift (representativeClass f q)
    (fun r s h => (representativeRelated_iff f q r s).mp h)

/-- The class map identifies the quotient with the singular page-two term. -/
theorem quotientRepresentativeClass_bijective {X Y : TopCat.{0}} (f : X ⟶ Y) (q : ℕ) [CompactSpace Y] [T2Space Y] :
    Function.Bijective (quotientRepresentativeClass f q) := by
  constructor
  · intro a b hab
    induction a using _root_.Quotient.inductionOn with
    | h r =>
      induction b using _root_.Quotient.inductionOn with
      | h s => exact _root_.Quotient.sound ((representativeRelated_iff f q r s).mpr hab)
  · intro x
    obtain ⟨r, rfl⟩ := representativeClass_surjective f q x
    exact ⟨_root_.Quotient.mk _ r, rfl⟩

/-- The quotient of refined representatives is the singular page-two term. -/
def quotientRepresentativeEquiv {X Y : TopCat.{0}} (f : X ⟶ Y) (q : ℕ) [CompactSpace Y] [T2Space Y] :
    _root_.Quotient (representativeSetoid f q) ≃ singularPageTwo f 0 (q + 1) :=
  Equiv.ofBijective (quotientRepresentativeClass f q) (quotientRepresentativeClass_bijective f q)

/-- Related refined representatives have the same obstruction. -/
theorem representativeObstruction_congr {X Y : TopCat.{0}} (f : X ⟶ Y) (q : ℕ) [CompactSpace Y] [T2Space Y]
    (r s : RefinedRepresentative f q) (h : RepresentativeRelated f q r s) :
    representativeObstruction f q r = representativeObstruction f q s := by
  rw [representativeObstruction_eq_lift, representativeObstruction_eq_lift,
    (representativeRelated_iff f q r s).mp h]

/-- The obstruction on the quotient of refined representatives. -/
def quotientRepresentativeObstruction {X Y : TopCat.{0}} (f : X ⟶ Y) (q : ℕ) [CompactSpace Y] [T2Space Y] :
    _root_.Quotient (representativeSetoid f q) → singularPageTwo f 2 q :=
  _root_.Quotient.lift (representativeObstruction f q)
    (fun r s h => representativeObstruction_congr f q r s h)

/-- On the quotient, the obstruction is the singular two-lift map of the class:
`o_b = d₂ c_b`. -/
theorem quotientRepresentativeObstruction_eq_lift {X Y : TopCat.{0}} (f : X ⟶ Y) (q : ℕ) [CompactSpace Y] [T2Space Y]
    (r : _root_.Quotient (representativeSetoid f q)) :
    quotientRepresentativeObstruction f q r = singularLift f q (quotientRepresentativeEquiv f q r) := by
  induction r using _root_.Quotient.inductionOn with
  | h r => exact representativeObstruction_eq_lift f q r

end CategoryTheory.Sheaf.Leray.SingularComparison
