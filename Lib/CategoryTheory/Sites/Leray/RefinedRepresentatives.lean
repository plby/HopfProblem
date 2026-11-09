/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.CategoryTheory.Sites.Leray.SingularComparison
public import Lib.Topology.Sheaves.Cohomology.Cech.DirectedSystem
public import Lib.Topology.Sheaves.Cohomology.Cech.FullNormalization
public import Lib.Topology.Sheaves.Cohomology.Cech.FullRefinement
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.Sheaves.Abelian

/-!
# Refined representatives of the singular transgression

Let `f : X → Y` be continuous and `q ∈ ℕ`.  A refined representative of degree `q + 1` is a
set-valued open cover `U` of the base together with a Čech `0`-cochain `z` of singular
`(q + 1)`-cochains on the inverse images and a Čech `1`-cochain `h` of singular `q`-cochains with
`dz = 0` and `δz = dh`.  Its vertical class `[z]` is a Čech `0`-cocycle of the singular
cohomology presheaf `U ↦ Hᑫ⁺¹(f⁻¹U; ℤ)`, and `[δh]` is a Čech `2`-cocycle of
`U ↦ Hᑫ(f⁻¹U; ℤ)`.

The class map `(z, h) ↦ [[z]]` onto the singular page-two term `Ȟ⁰(Y; Hᑫ⁺¹)` is surjective, and
the obstruction `(z, h) ↦ [[δh]]` is the singular two-lift map applied to the class: this is the
two-lift argument, read through the sheafification of the singular cochains.

## References

* [R. Godement, *Topologie algébrique et théorie des faisceaux*][godement58], II.5.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory Opposite TopologicalSpace
universe u v w

namespace CategoryTheory.Sheaf.Leray.SingularComparison

/-! ## Cycles, boundaries and classes of sections -/

section Sections

variable {Y : TopCat.{0}} (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} Y) ℕ)

/-- A section of a presheaf complex killed by the differential is the image of a section of the
cycles presheaf. -/
private theorem exists_iCycles_app (n : ℕ) (V : Opens Y) (x : (K.X n).obj (op V))
    (hx : (K.d n (n + 1)).app (op V) x = 0) :
    ∃ w : (K.cycles n).obj (op V), (K.iCycles n).app (op V) w = x := by
  have := _root_.CategoryTheory.Sheaf.Leray.presheafEvaluation_additive (X := Y) V
  have := _root_.CategoryTheory.Sheaf.Leray.presheafEvaluation_preservesFiniteLimits (X := Y) V
  have := _root_.CategoryTheory.Sheaf.Leray.presheafEvaluation_preservesFiniteColimits (X := Y) V
  have hS : (ShortComplex.mk (K.iCycles n) (K.d n (n + 1)) (K.iCycles_d n (n + 1))).Exact :=
    ShortComplex.exact_of_f_is_kernel _ (K.cyclesIsKernel n (n + 1) (by simp))
  exact ((ShortComplex.mk (K.iCycles n) (K.d n (n + 1)) (K.iCycles_d n (n + 1))).map
    (_root_.CategoryTheory.Sheaf.Leray.presheafEvaluation (X := Y) V)).ab_exact_iff.1
      (hS.map _) x hx

/-- On sections, the inclusion of cycles is injective. -/
private theorem iCycles_app_injective (n : ℕ) (V : Opens Y) :
    Function.Injective ((K.iCycles n).app (op V)) := by
  have := _root_.CategoryTheory.Sheaf.Leray.presheafEvaluation_preservesFiniteLimits (X := Y) V
  exact (AddCommGrpCat.mono_iff_injective _).1
    ((_root_.CategoryTheory.Sheaf.Leray.presheafEvaluation (X := Y) V).map_mono (K.iCycles n))

/-- On sections, the projection from cycles to homology is surjective. -/
private theorem homologyπ_app_surjective (n : ℕ) (V : Opens Y) :
    Function.Surjective ((K.homologyπ n).app (op V)) := by
  have := _root_.CategoryTheory.Sheaf.Leray.presheafEvaluation_preservesFiniteColimits (X := Y) V
  exact (AddCommGrpCat.epi_iff_surjective _).1
    ((_root_.CategoryTheory.Sheaf.Leray.presheafEvaluation (X := Y) V).map_epi (K.homologyπ n))

/-- A section of the cycles presheaf in positive degree has zero homology class exactly when it
is a boundary. -/
private theorem homologyπ_app_eq_zero_iff (m : ℕ) (V : Opens Y)
    (w : (K.cycles (m + 1)).obj (op V)) :
    (K.homologyπ (m + 1)).app (op V) w = 0 ↔
      ∃ t : (K.X m).obj (op V), (K.d m (m + 1)).app (op V) t = (K.iCycles (m + 1)).app (op V) w := by
  have := _root_.CategoryTheory.Sheaf.Leray.presheafEvaluation_additive (X := Y) V
  have := _root_.CategoryTheory.Sheaf.Leray.presheafEvaluation_preservesFiniteLimits (X := Y) V
  have := _root_.CategoryTheory.Sheaf.Leray.presheafEvaluation_preservesFiniteColimits (X := Y) V
  have hS : (ShortComplex.mk (K.toCycles m (m + 1)) (K.homologyπ (m + 1))
      (K.toCycles_comp_homologyπ m (m + 1))).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (K.homologyIsCokernel m (m + 1) (by simp))
  constructor
  · intro hw
    obtain ⟨t, ht⟩ := ((ShortComplex.mk (K.toCycles m (m + 1)) (K.homologyπ (m + 1))
      (K.toCycles_comp_homologyπ m (m + 1))).map
        (_root_.CategoryTheory.Sheaf.Leray.presheafEvaluation (X := Y) V)).ab_exact_iff.1
          (hS.map _) w hw
    refine ⟨t, ?_⟩
    rw [← ht]
    change _ = ((K.toCycles m (m + 1) ≫ K.iCycles (m + 1)).app (op V)) t
    rw [HomologicalComplex.toCycles_i]
  · rintro ⟨t, ht⟩
    have hw : (K.toCycles m (m + 1)).app (op V) t = w := by
      apply iCycles_app_injective K (m + 1) V
      rw [← ht]
      change ((K.toCycles m (m + 1) ≫ K.iCycles (m + 1)).app (op V)) t = _
      rw [HomologicalComplex.toCycles_i]
    rw [← hw]
    change ((K.toCycles m (m + 1) ≫ K.homologyπ (m + 1)).app (op V)) t = 0
    rw [HomologicalComplex.toCycles_comp_homologyπ]
    rfl

end Sections

/-! ## Vertical classes -/

/-- The vertical class of a Čech cochain of singular cocycles: on each intersection, the singular
cohomology class of the component. -/
def verticalClass {X Y : TopCat.{0}} (f : X ⟶ Y) {ι : Type} (U : ι → Opens Y) (a b : ℕ)
    (z : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X b) a)
    (hz : TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d b (b + 1)) a z = 0) :
    TopologicalSpace.OpenCover.FullCech.cochains U (preCohomology f b) a :=
  fun i => ((singularPresheafComplex f).homologyπ b).app _ (Classical.choose (show
    ∃ w : ((singularPresheafComplex f).cycles b).obj
        (op (TopologicalSpace.OpenCover.IndexTuple.intersection U i)),
      ((singularPresheafComplex f).iCycles b).app _ w = z i by
    have := _root_.CategoryTheory.Sheaf.Leray.presheafEvaluation_additive (X := Y)
      (TopologicalSpace.OpenCover.IndexTuple.intersection U i)
    have := _root_.CategoryTheory.Sheaf.Leray.presheafEvaluation_preservesFiniteLimits (X := Y)
      (TopologicalSpace.OpenCover.IndexTuple.intersection U i)
    have := _root_.CategoryTheory.Sheaf.Leray.presheafEvaluation_preservesFiniteColimits (X := Y)
      (TopologicalSpace.OpenCover.IndexTuple.intersection U i)
    have hS : (ShortComplex.mk ((singularPresheafComplex f).iCycles b)
        ((singularPresheafComplex f).d b (b + 1))
        ((singularPresheafComplex f).iCycles_d b (b + 1))).Exact :=
      ShortComplex.exact_of_f_is_kernel _
        ((singularPresheafComplex f).cyclesIsKernel b (b + 1) (by simp))
    exact ((ShortComplex.mk ((singularPresheafComplex f).iCycles b)
        ((singularPresheafComplex f).d b (b + 1))
        ((singularPresheafComplex f).iCycles_d b (b + 1))).map
      (_root_.CategoryTheory.Sheaf.Leray.presheafEvaluation (X := Y)
        (TopologicalSpace.OpenCover.IndexTuple.intersection U i))).ab_exact_iff.1
      (hS.map _) (z i) (congrFun hz i)))

/-- A component of the vertical class is the class of any cycle lifting the component. -/
theorem verticalClass_component {X Y : TopCat.{0}} (f : X ⟶ Y) {ι : Type} (U : ι → Opens Y) (a b : ℕ)
    (z : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X b) a)
    (hz : TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d b (b + 1)) a z = 0)
    (i : Fin (a + 1) → ι)
    (w : ((singularPresheafComplex f).cycles b).obj (op (TopologicalSpace.OpenCover.IndexTuple.intersection U i)))
    (hw : ((singularPresheafComplex f).iCycles b).app (op (TopologicalSpace.OpenCover.IndexTuple.intersection U i)) w = z i) :
    verticalClass f U a b z hz i =
      ((singularPresheafComplex f).homologyπ b).app (op (TopologicalSpace.OpenCover.IndexTuple.intersection U i)) w := by
  unfold verticalClass
  congr 1
  apply iCycles_app_injective
  rw [hw]
  exact Classical.choose_spec (p := fun w => ((singularPresheafComplex f).iCycles b).app
    (op (TopologicalSpace.OpenCover.IndexTuple.intersection U i)) w = z i) _

section VerticalClass

variable {X Y : TopCat.{0}} (f : X ⟶ Y) {ι : Type} (U : ι → Opens Y)

/-- A cochain of classes equal on each component to the class of a cycle lifting `z` is the
vertical class of `z`. -/
private theorem verticalClass_eq_of {a b : ℕ}
    (z : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X b) a)
    (hz : TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d b (b + 1)) a z = 0)
    (c : TopologicalSpace.OpenCover.FullCech.cochains U (preCohomology f b) a)
    (hc : ∀ i, ∃ w, ((singularPresheafComplex f).iCycles b).app _ w = z i ∧
      ((singularPresheafComplex f).homologyπ b).app _ w = c i) :
    verticalClass f U a b z hz = c := by
  funext i
  obtain ⟨w, hw, hwc⟩ := hc i
  exact (verticalClass_component f U a b z hz i w hw).trans hwc

/-- The vertical class is compatible with the Čech differential. -/
private theorem verticalClass_differential {a b : ℕ}
    (z : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X b) a)
    (hz : TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d b (b + 1)) a z = 0)
    (hz' : TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d b (b + 1)) (a + 1)
      (TopologicalSpace.OpenCover.FullCech.differential U ((singularPresheafComplex f).X b) a z) = 0) :
    TopologicalSpace.OpenCover.FullCech.differential U (preCohomology f b) a (verticalClass f U a b z hz) =
      verticalClass f U (a + 1) b
        (TopologicalSpace.OpenCover.FullCech.differential U ((singularPresheafComplex f).X b) a z) hz' := by
  symm
  apply verticalClass_eq_of
  intro i
  let P := singularPresheafComplex f
  have hlift : ∀ k : Fin (a + 2), ∃ w, (P.iCycles b).app _ w =
      z (TopologicalSpace.OpenCover.IndexTuple.face i k) := fun k =>
    exists_iCycles_app P b _ _ (congrFun hz _)
  choose w hw using hlift
  refine ⟨∑ k : Fin (a + 2), (-1 : ℤ) ^ k.val •
    (P.cycles b).map (TopologicalSpace.OpenCover.IndexTuple.faceHom U i k).op (w k), ?_, ?_⟩
  · rw [map_sum, TopologicalSpace.OpenCover.FullCech.differential_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_zsmul, ← hw k]
    congr 1
    exact NatTrans.naturality_apply (P.iCycles b) _ (w k)
  · rw [map_sum, TopologicalSpace.OpenCover.FullCech.differential_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_zsmul, verticalClass_component f U a b z hz _ (w k) (hw k)]
    congr 1
    exact NatTrans.naturality_apply (P.homologyπ b) _ (w k)

/-- The vertical class is compatible with refinement. -/
private theorem verticalClass_refine {κ : Type} {V : κ → Opens Y}
    (ρ : TopologicalSpace.OpenCover.Refinement V U) {a b : ℕ}
    (z : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X b) a)
    (hz : TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d b (b + 1)) a z = 0)
    (hz' : TopologicalSpace.OpenCover.FullCech.coefficientMap V ((singularPresheafComplex f).d b (b + 1)) a
      (TopologicalSpace.OpenCover.FullCech.refine ρ ((singularPresheafComplex f).X b) a z) = 0) :
    verticalClass f V a b (TopologicalSpace.OpenCover.FullCech.refine ρ ((singularPresheafComplex f).X b) a z) hz' =
      TopologicalSpace.OpenCover.FullCech.refine ρ (preCohomology f b) a (verticalClass f U a b z hz) := by
  apply verticalClass_eq_of
  intro i
  let P := singularPresheafComplex f
  obtain ⟨w, hw⟩ := exists_iCycles_app P b _ _ (congrFun hz (ρ.index ∘ i))
  refine ⟨(P.cycles b).map (ρ.intersectionHom i).op w, ?_, ?_⟩
  · rw [NatTrans.naturality_apply, hw]
    rfl
  · rw [NatTrans.naturality_apply, ← verticalClass_component f U a b z hz _ w hw]
    rfl

/-- The vertical class of a vertical boundary in positive degree vanishes. -/
private theorem verticalClass_boundary {a m : ℕ}
    (t : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X m) a)
    (ht : TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d (m + 1) (m + 1 + 1)) a
      (TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d m (m + 1)) a t) = 0) :
    verticalClass f U a (m + 1)
      (TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d m (m + 1)) a t) ht = 0 := by
  apply verticalClass_eq_of
  intro i
  let P := singularPresheafComplex f
  obtain ⟨w, hw⟩ := exists_iCycles_app P (m + 1) _ _ (congrFun ht i)
  exact ⟨w, hw, (homologyπ_app_eq_zero_iff P m _ w).2 ⟨t i, hw.symm⟩⟩

end VerticalClass

section VerticalClassMore

variable {X Y : TopCat.{0}} (f : X ⟶ Y) {ι : Type} (U : ι → Opens Y)

/-- The vertical class depends only on the cochain. -/
private theorem verticalClass_congr {a b : ℕ}
    {z z' : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X b) a}
    (h : z = z')
    (hz : TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d b (b + 1)) a z = 0)
    (hz' : TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d b (b + 1)) a z' = 0) :
    verticalClass f U a b z hz = verticalClass f U a b z' hz' := by
  subst h
  rfl

/-- The vertical class of the zero cochain vanishes. -/
private theorem verticalClass_zero {a b : ℕ}
    (hz : TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d b (b + 1)) a 0 = 0) :
    verticalClass f U a b 0 hz = 0 := by
  apply verticalClass_eq_of
  intro i
  exact ⟨0, map_zero _, map_zero _⟩

/-- The Čech differential of a cochain of singular cocycles is a cochain of singular
cocycles. -/
private theorem coefficientMap_d_differential {a b : ℕ}
    (z : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X b) a)
    (hz : TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d b (b + 1)) a z = 0) :
    TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d b (b + 1)) (a + 1)
      (TopologicalSpace.OpenCover.FullCech.differential U ((singularPresheafComplex f).X b) a z) = 0 := by
  rw [TopologicalSpace.OpenCover.FullCech.coefficientMap_differential, hz, map_zero]

/-- The coefficient map of the vertical differential of a vertical differential vanishes. -/
private theorem coefficientMap_d_d {a m : ℕ}
    (t : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X m) a) :
    TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d (m + 1) (m + 1 + 1)) a
      (TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d m (m + 1)) a t) = 0 := by
  rw [← TopologicalSpace.OpenCover.FullCech.coefficientMap_comp, HomologicalComplex.d_comp_d,
    TopologicalSpace.OpenCover.FullCech.coefficientMap_zero]

end VerticalClassMore

/-- The class in the refinement limit of a full cocycle, pushed along a change of coefficients,
is the class of the pushed cocycle. -/
private theorem classToRefined_coefficientMap {Y : TopCat.{0}}
    {P Q : TopCat.Presheaf AddCommGrpCat.{0} Y} (η : P ⟶ Q)
    (U : TopologicalSpace.OpenCover.SetOpenCover Y) (a : ℕ)
    (z : TopologicalSpace.OpenCover.FullCech.cochains U.family P a)
    (hz : TopologicalSpace.OpenCover.FullCech.differential U.family P a z = 0)
    (hz' : TopologicalSpace.OpenCover.FullCech.differential U.family Q a
      (TopologicalSpace.OpenCover.FullCech.coefficientMap U.family η a z) = 0) :
    TopologicalSpace.OpenCover.FullCech.classToRefined Q U a
        (TopologicalSpace.OpenCover.FullCech.coefficientMap U.family η a z) hz' =
      TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyCoefficientMap η a
        (TopologicalSpace.OpenCover.FullCech.classToRefined P U a z hz) := by
  rw [TopologicalSpace.OpenCover.FullCech.classToRefined_eq,
    TopologicalSpace.OpenCover.FullCech.classToRefined_eq,
    TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyCoefficientMap_cocycleClass]
  congr 2
  apply Subtype.ext
  exact (TopologicalSpace.OpenCover.FullCech.toOrdered_coefficientMap_apply η U a z).symm

/-! ## Refined representatives and their classes -/

/-- Refined representatives of degree `q + 1`: a set-valued cover of the base with a Čech
`0`-cochain `z` of singular `(q + 1)`-cocycles and a Čech `1`-cochain `h` of singular
`q`-cochains such that `δz = dh`. -/
def RefinedRepresentative {X Y : TopCat.{0}} (f : X ⟶ Y) (q : ℕ) : Type :=
  Σ U : TopologicalSpace.OpenCover.SetOpenCover Y,
  { zh : TopologicalSpace.OpenCover.FullCech.cochains U.family ((singularPresheafComplex f).X (q + 1)) 0 × TopologicalSpace.OpenCover.FullCech.cochains U.family ((singularPresheafComplex f).X q) 1 //
    TopologicalSpace.OpenCover.FullCech.coefficientMap U.family ((singularPresheafComplex f).d (q + 1) (q + 2)) 0 zh.1 = 0 ∧
    TopologicalSpace.OpenCover.FullCech.differential U.family ((singularPresheafComplex f).X (q + 1)) 0 zh.1 =
      TopologicalSpace.OpenCover.FullCech.coefficientMap U.family ((singularPresheafComplex f).d q (q + 1)) 1 zh.2 }

section Representative

variable {X Y : TopCat.{0}} (f : X ⟶ Y) (q : ℕ)

/-- The vertical class of the first lift of a refined representative is a Čech cocycle. -/
private theorem representative_isCocycle (r : RefinedRepresentative f q) :
    TopologicalSpace.OpenCover.FullCech.differential r.1.family (preCohomology f (q + 1)) 0
      (verticalClass f r.1.family 0 (q + 1) r.2.val.1 r.2.property.1) = 0 := by
  rw [verticalClass_differential f r.1.family r.2.val.1 r.2.property.1
      (coefficientMap_d_differential f r.1.family r.2.val.1 r.2.property.1),
    verticalClass_congr f r.1.family r.2.property.2 _ (coefficientMap_d_d f r.1.family r.2.val.2)]
  exact verticalClass_boundary f r.1.family r.2.val.2 _

/-- The Čech differential of the second lift of a refined representative is a cochain of singular
cocycles. -/
private theorem representative_boundary_closed (r : RefinedRepresentative f q) :
    TopologicalSpace.OpenCover.FullCech.coefficientMap r.1.family ((singularPresheafComplex f).d q (q + 1)) 2
      (TopologicalSpace.OpenCover.FullCech.differential r.1.family ((singularPresheafComplex f).X q) 1 r.2.val.2) = 0 := by
  rw [TopologicalSpace.OpenCover.FullCech.coefficientMap_differential, ← r.2.property.2,
    TopologicalSpace.OpenCover.FullCech.differential_differential]

/-- The vertical class of the Čech differential of the second lift is a Čech cocycle. -/
private theorem representative_obstruction_isCocycle (r : RefinedRepresentative f q) :
    TopologicalSpace.OpenCover.FullCech.differential r.1.family (preCohomology f q) 2
      (verticalClass f r.1.family 2 q
        (TopologicalSpace.OpenCover.FullCech.differential r.1.family ((singularPresheafComplex f).X q) 1 r.2.val.2)
        (representative_boundary_closed f q r)) = 0 := by
  rw [verticalClass_differential f r.1.family _ (representative_boundary_closed f q r)
      (coefficientMap_d_differential f r.1.family _ (representative_boundary_closed f q r)),
    verticalClass_congr f r.1.family
      (TopologicalSpace.OpenCover.FullCech.differential_differential _ _ 1 r.2.val.2) _
      (by rw [map_zero])]
  exact verticalClass_zero f r.1.family _

end Representative

/-- The class `c_b(z, h) = [[z]]` of a refined representative in the singular page-two term. -/
def representativeClass {X Y : TopCat.{0}} (f : X ⟶ Y) (q : ℕ) (r : RefinedRepresentative f q) :
    singularPageTwo f 0 (q + 1) :=
  TopologicalSpace.OpenCover.FullCech.classToRefined (preCohomology f (q + 1)) r.1 0
    (verticalClass f r.1.family 0 (q + 1) r.2.val.1 r.2.property.1) (by exact representative_isCocycle f q r)

/-- The obstruction `o_b(z, h) = [[δh]]` of a refined representative in the singular page-two
term. -/
def representativeObstruction {X Y : TopCat.{0}} (f : X ⟶ Y) (q : ℕ) (r : RefinedRepresentative f q) :
    singularPageTwo f 2 q :=
  TopologicalSpace.OpenCover.FullCech.classToRefined (preCohomology f q) r.1 2
    (verticalClass f r.1.family 2 q
      (TopologicalSpace.OpenCover.FullCech.differential r.1.family ((singularPresheafComplex f).X q) 1 r.2.val.2)
      (by exact representative_boundary_closed f q r))
    (by exact representative_obstruction_isCocycle f q r)

/-! ## The class map is surjective -/

/-- Every class of the singular page-two term `Ȟ⁰(Y; Hᑫ⁺¹)` is the class of a refined
representative: lift the components of a Čech `0`-cocycle of classes to singular cocycles on the
same cover; their Čech differential then has vanishing classes, so it is a vertical boundary. -/
theorem representativeClass_surjective {X Y : TopCat.{0}} (f : X ⟶ Y) [CompactSpace Y] [T2Space Y] (q : ℕ) :
    Function.Surjective (representativeClass f q) := by
  intro x
  let P := singularPresheafComplex f
  obtain ⟨U, c, rfl⟩ :=
    TopologicalSpace.OpenCover.SetOpenCover.cechCohomology_exists_cocycle_rep (preCohomology f (q + 1)) 0 x
  let c' : TopologicalSpace.OpenCover.FullCech.cochains U.family (preCohomology f (q + 1)) 0 :=
    (TopologicalSpace.OpenCover.FullCech.fromOrdered (preCohomology f (q + 1)) U).f 0 c.1
  have hc' : TopologicalSpace.OpenCover.FullCech.differential U.family (preCohomology f (q + 1)) 0 c' = 0 :=
    (ConcreteCategory.congr_hom
      (TopologicalSpace.OpenCover.FullCech.fromOrderedDegree_differential (preCohomology f (q + 1)) U 0) c.1).trans
      ((congrArg (fun y => TopologicalSpace.OpenCover.FullCech.fromOrderedDegree (preCohomology f (q + 1)) U 1 y)
        (AddMonoidHom.mem_ker.1 c.2)).trans (map_zero _))
  choose w hw using fun i => homologyπ_app_surjective P (q + 1) _ (c' i)
  let z : TopologicalSpace.OpenCover.FullCech.cochains U.family (P.X (q + 1)) 0 :=
    fun i => (P.iCycles (q + 1)).app _ (w i)
  have hz : TopologicalSpace.OpenCover.FullCech.coefficientMap U.family (P.d (q + 1) (q + 2)) 0 z = 0 := by
    funext i
    change ((P.iCycles (q + 1) ≫ P.d (q + 1) (q + 2)).app _) (w i) = 0
    rw [HomologicalComplex.iCycles_d]
    rfl
  have hvz : verticalClass f U.family 0 (q + 1) z hz = c' :=
    verticalClass_eq_of f U.family z hz c' fun i => ⟨w i, rfl, hw i⟩
  have hδ : ∀ j : Fin 2 → U.Index, ∃ t, (P.d q (q + 1)).app _ t =
      TopologicalSpace.OpenCover.FullCech.differential U.family (P.X (q + 1)) 0 z j := by
    intro j
    obtain ⟨w', hw'⟩ := exists_iCycles_app P (q + 1) _ _
      (congrFun (coefficientMap_d_differential f U.family z hz) j)
    have h0 : (P.homologyπ (q + 1)).app _ w' = 0 := by
      rw [← verticalClass_component f U.family 1 (q + 1) _
        (coefficientMap_d_differential f U.family z hz) j w' hw',
        ← verticalClass_differential f U.family z hz, hvz, hc']
      rfl
    obtain ⟨t, ht⟩ := (homologyπ_app_eq_zero_iff P q _ w').1 h0
    exact ⟨t, ht.trans hw'⟩
  choose h hh using hδ
  refine ⟨⟨U, ⟨(z, h), hz, funext fun j => (hh j).symm⟩⟩, ?_⟩
  change TopologicalSpace.OpenCover.FullCech.classToRefined (preCohomology f (q + 1)) U 0
    (verticalClass f U.family 0 (q + 1) z hz) _ = _
  rw [TopologicalSpace.OpenCover.FullCech.classToRefined_congr _ U 0 hvz _ hc',
    TopologicalSpace.OpenCover.FullCech.classToRefined_eq]
  congr 2
  apply Subtype.ext
  exact ConcreteCategory.congr_hom
    (congrArg (fun φ => φ.f 0) (TopologicalSpace.OpenCover.FullCech.fromOrdered_toOrdered (preCohomology f (q + 1)) U)) c.1

/-! ## Comparison with the sheafified singular complex -/

set_option backward.isDefEq.respectTransparency false in
/-- For a left homology data preserved by a functor, the homology projection of the mapped short
complex is the mapped homology projection, under the identifications given by the data. -/
private theorem homologyπ_map_homologyIso_hom {C D : Type*} [Category C] [Category D]
    [Abelian C] [Abelian D] (S : ShortComplex C) (F : C ⥤ D) [F.Additive] [F.PreservesHomology]
    (hl : S.LeftHomologyData) :
    (S.map F).homologyπ ≫ ((hl.map F).homologyIso ≪≫ F.mapIso hl.homologyIso.symm).hom =
      ((hl.map F).cyclesIso ≪≫ F.mapIso hl.cyclesIso.symm).hom ≫ F.map S.homologyπ := by
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom_assoc,
    ShortComplex.LeftHomologyData.map_π, ← F.map_comp,
    ShortComplex.LeftHomologyData.π_comp_homologyIso_inv]
  rw [F.map_comp, Category.assoc]

/-- For a functor preserving homology, the homology projection of the mapped short complex is
the mapped homology projection, under the canonical identifications. -/
private theorem homologyπ_mapHomologyIso_hom {C D : Type*} [Category C] [Category D]
    [Abelian C] [Abelian D] (S : ShortComplex C) (F : C ⥤ D) [F.Additive] [F.PreservesHomology] :
    (S.map F).homologyπ ≫ (S.mapHomologyIso F).hom = (S.mapCyclesIso F).hom ≫ F.map S.homologyπ := by
  rw [ShortComplex.LeftHomologyData.mapHomologyIso_eq S.leftHomologyData F,
    ShortComplex.LeftHomologyData.mapCyclesIso_eq S.leftHomologyData F]
  exact homologyπ_map_homologyIso_hom S F S.leftHomologyData

section SheafComparison

variable {X Y : TopCat.{0}} (f : X ⟶ Y)

/-- The map from singular cycles on inverse images to sections of the cycles of the sheafified
singular complex. -/
private def cyclesUnit (n : ℕ) :
    (singularPresheafComplex f).cycles n ⟶ ((singularSheafComplex f).cycles n).obj :=
  CategoryTheory.toSheafify (Opens.grothendieckTopology Y) ((singularPresheafComplex f).cycles n) ≫
    (((singularPresheafComplex f).sc n).mapCyclesIso (TopCat.Sheaf.sheafification Y)).inv.hom

set_option backward.isDefEq.respectTransparency false in
/-- The cycles unit followed by the inclusion of cycles is the sheafification unit on cochains. -/
private theorem cyclesUnit_iCycles (n : ℕ) :
    cyclesUnit f n ≫ ((singularSheafComplex f).iCycles n).hom =
      (singularPresheafComplex f).iCycles n ≫
        CategoryTheory.toSheafify (Opens.grothendieckTopology Y) ((singularPresheafComplex f).X n) := by
  have e : (((singularPresheafComplex f).sc n).mapCyclesIso (TopCat.Sheaf.sheafification Y)).inv ≫
      (((singularPresheafComplex f).sc n).map (TopCat.Sheaf.sheafification Y)).iCycles =
      (TopCat.Sheaf.sheafification Y).map ((singularPresheafComplex f).sc n).iCycles := by
    rw [Iso.inv_comp_eq, ShortComplex.mapCyclesIso_hom_iCycles]
  have e' := congrArg (fun φ => φ.hom) e
  rw [cyclesUnit, Category.assoc]
  change _ ≫ ((((singularPresheafComplex f).sc n).mapCyclesIso (TopCat.Sheaf.sheafification Y)).inv ≫
      (((singularPresheafComplex f).sc n).map (TopCat.Sheaf.sheafification Y)).iCycles).hom = _
  rw [e']
  exact (CategoryTheory.toSheafify_naturality _ _).symm

set_option backward.isDefEq.respectTransparency false in
/-- The singular homology sheaf unit on classes of cycles is the class of the cycles unit. -/
private theorem homologyπ_singularHomologySheafUnit (n : ℕ) :
    (singularPresheafComplex f).homologyπ n ≫ singularHomologySheafUnit f n =
      cyclesUnit f n ≫ ((singularSheafComplex f).homologyπ n).hom := by
  have e : (((singularPresheafComplex f).sc n).mapCyclesIso (TopCat.Sheaf.sheafification Y)).inv ≫
      (((singularPresheafComplex f).sc n).map (TopCat.Sheaf.sheafification Y)).homologyπ =
      (TopCat.Sheaf.sheafification Y).map ((singularPresheafComplex f).sc n).homologyπ ≫
        (((singularPresheafComplex f).sc n).mapHomologyIso (TopCat.Sheaf.sheafification Y)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact homologyπ_mapHomologyIso_hom _ _
  have e' := congrArg (fun φ => φ.hom) e
  rw [cyclesUnit, Category.assoc]
  change _ = _ ≫ ((((singularPresheafComplex f).sc n).mapCyclesIso (TopCat.Sheaf.sheafification Y)).inv ≫
      (((singularPresheafComplex f).sc n).map (TopCat.Sheaf.sheafification Y)).homologyπ).hom
  rw [e']
  change _ = _ ≫ CategoryTheory.sheafifyMap _ _ ≫ _
  rw [← Category.assoc, ← CategoryTheory.toSheafify_naturality, Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The class of a cycle in degree `n`, pushed to the homology sheaf and included into the
opcycles, is the sheafified cochain projected to the opcycles. -/
private theorem homologyπ_singularHomologySheafUnit_homologyι (n : ℕ) :
    (singularPresheafComplex f).homologyπ n ≫ singularHomologySheafUnit f n ≫
        ((singularSheafComplex f).homologyι n).hom =
      (singularPresheafComplex f).iCycles n ≫
        CategoryTheory.toSheafify (Opens.grothendieckTopology Y) ((singularPresheafComplex f).X n) ≫
          ((singularSheafComplex f).pOpcycles n).hom := by
  have e := congrArg (fun φ => φ.hom) ((singularSheafComplex f).homology_π_ι n)
  rw [← Category.assoc, homologyπ_singularHomologySheafUnit, Category.assoc]
  change cyclesUnit f n ≫ ((singularSheafComplex f).homologyπ n ≫
    (singularSheafComplex f).homologyι n).hom = _
  rw [e]
  change cyclesUnit f n ≫ ((singularSheafComplex f).iCycles n).hom ≫
    ((singularSheafComplex f).pOpcycles n).hom = _
  rw [← Category.assoc, cyclesUnit_iCycles, Category.assoc]

/-- The sheafification unit on cochains commutes with the differentials. -/
private theorem toSheafify_d (n m : ℕ) :
    CategoryTheory.toSheafify (Opens.grothendieckTopology Y) ((singularPresheafComplex f).X n) ≫
        ((singularSheafComplex f).d n m).hom =
      (singularPresheafComplex f).d n m ≫
        CategoryTheory.toSheafify (Opens.grothendieckTopology Y) ((singularPresheafComplex f).X m) :=
  (CategoryTheory.toSheafify_naturality _ _).symm

/-- Sections of the inclusion of cycles of a complex of sheaves are injective. -/
private theorem sheaf_iCycles_app_injective (K : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ)
    (n : ℕ) (V : Opens Y) : Function.Injective ((K.iCycles n).hom.app (op V)) := by
  have : Mono (K.iCycles n).hom :=
    (CategoryTheory.Sheaf.Hom.mono_iff_presheaf_mono (Opens.grothendieckTopology Y) AddCommGrpCat
      (K.iCycles n)).mp (inferInstanceAs (Mono (K.sc n).iCycles))
  exact (AddCommGrpCat.mono_iff_injective _).1 inferInstance

end SheafComparison

/-- Change of coefficients along a morphism injective on all sections is injective on full
Čech cochains. -/
private theorem coefficientMap_injective {Y : TopCat.{0}} {ι : Type} (U : ι → Opens Y)
    {P Q : TopCat.Presheaf AddCommGrpCat.{0} Y} (η : P ⟶ Q)
    (hη : ∀ V : Opens Y, Function.Injective (η.app (op V))) (a : ℕ) :
    Function.Injective (TopologicalSpace.OpenCover.FullCech.coefficientMap U η a) :=
  fun _ _ h => funext fun i => hη _ (congrFun h i)

/-! ## The obstruction is the two-lift map of the class -/

set_option backward.isDefEq.respectTransparency false in
/-- The two-lift argument: the obstruction `[[δh]]` of a refined representative is the singular
two-lift map applied to its class `[[z]]`.  Sheafifying `z`, `h` and the class of `δh` gives a
refined two-lift representative of the canonical four-term sequence of the sheafified singular
complex. -/
theorem representativeObstruction_eq_lift {X Y : TopCat.{0}} (f : X ⟶ Y) [CompactSpace Y] [T2Space Y] (q : ℕ)
    (r : RefinedRepresentative f q) :
    representativeObstruction f q r = singularLift f q (representativeClass f q r) := by
  let P := singularPresheafComplex f
  let S := singularSheafComplex f
  let J := Opens.grothendieckTopology Y
  let R := CategoryTheory.Abelian.ExtTransgression.homologyTwoStepResolution S q
  obtain ⟨U, ⟨⟨z, h⟩, hz, hzh⟩⟩ := r
  choose w hw using fun i => exists_iCycles_app P (q + 1) _ (z i) (congrFun hz i)
  let z' : TopologicalSpace.OpenCover.FullCech.cochains U.family R.complex.X₂.presheaf 0 :=
    TopologicalSpace.OpenCover.FullCech.coefficientMap U.family (cyclesUnit f (q + 1)) 0 w
  let h' : TopologicalSpace.OpenCover.FullCech.cochains U.family R.complex.X₁.presheaf 1 :=
    TopologicalSpace.OpenCover.FullCech.coefficientMap U.family
      (CategoryTheory.toSheafify J (P.X q) ≫ (S.pOpcycles q).hom) 1 h
  have hδh := representative_boundary_closed f q ⟨U, ⟨(z, h), hz, hzh⟩⟩
  let w' : TopologicalSpace.OpenCover.FullCech.cochains U.family R.F.presheaf 2 :=
    TopologicalSpace.OpenCover.FullCech.coefficientMap U.family (singularHomologySheafUnit f q) 2
      (verticalClass f U.family 2 q
        (TopologicalSpace.OpenCover.FullCech.differential U.family (P.X q) 1 h) hδh)
  have hvz : verticalClass f U.family 0 (q + 1) z hz =
      TopologicalSpace.OpenCover.FullCech.coefficientMap U.family (P.homologyπ (q + 1)) 0 w :=
    verticalClass_eq_of f U.family z hz _ fun i => ⟨w i, hw i, rfl⟩
  have hgz : TopologicalSpace.OpenCover.FullCech.coefficientMap U.family R.complex.g.hom 0 z' =
      TopologicalSpace.OpenCover.FullCech.coefficientMap U.family (singularHomologySheafUnit f (q + 1)) 0
        (verticalClass f U.family 0 (q + 1) z hz) := by
    rw [hvz]
    change TopologicalSpace.OpenCover.FullCech.coefficientMap U.family
        (cyclesUnit f (q + 1) ≫ (S.homologyπ (q + 1)).hom) 0 w =
      TopologicalSpace.OpenCover.FullCech.coefficientMap U.family
        (P.homologyπ (q + 1) ≫ singularHomologySheafUnit f (q + 1)) 0 w
    rw [homologyπ_singularHomologySheafUnit]
  have hpd := congrArg (fun φ => φ.hom) (S.pOpcycles_opcyclesToCycles_iCycles q (q + 1))
  have hfh : TopologicalSpace.OpenCover.FullCech.coefficientMap U.family R.complex.f.hom 1 h' =
      TopologicalSpace.OpenCover.FullCech.differential U.family R.complex.X₂.presheaf 0 z' := by
    apply coefficientMap_injective U.family (S.iCycles (q + 1)).hom
      (sheaf_iCycles_app_injective S (q + 1)) 1
    calc TopologicalSpace.OpenCover.FullCech.coefficientMap U.family (S.iCycles (q + 1)).hom 1
          (TopologicalSpace.OpenCover.FullCech.coefficientMap U.family R.complex.f.hom 1 h')
        = TopologicalSpace.OpenCover.FullCech.coefficientMap U.family
            (CategoryTheory.toSheafify J (P.X q) ≫ ((S.pOpcycles q).hom ≫
              (S.opcyclesToCycles q (q + 1)).hom ≫ (S.iCycles (q + 1)).hom)) 1 h := rfl
      _ = TopologicalSpace.OpenCover.FullCech.coefficientMap U.family
            (CategoryTheory.toSheafify J (P.X q) ≫ (S.d q (q + 1)).hom) 1 h := by
          exact congrArg (fun φ => TopologicalSpace.OpenCover.FullCech.coefficientMap U.family
            (CategoryTheory.toSheafify J (P.X q) ≫ φ) 1 h) hpd
      _ = TopologicalSpace.OpenCover.FullCech.coefficientMap U.family
            (P.d q (q + 1) ≫ CategoryTheory.toSheafify J (P.X (q + 1))) 1 h := by
          rw [toSheafify_d]
          rfl
      _ = TopologicalSpace.OpenCover.FullCech.coefficientMap U.family
            (CategoryTheory.toSheafify J (P.X (q + 1))) 1
            (TopologicalSpace.OpenCover.FullCech.differential U.family (P.X (q + 1)) 0 z) := by
          rw [hzh]
          rfl
      _ = TopologicalSpace.OpenCover.FullCech.differential U.family (S.X (q + 1)).obj 0
            (TopologicalSpace.OpenCover.FullCech.coefficientMap U.family
              (CategoryTheory.toSheafify J (P.X (q + 1))) 0 z) :=
          TopologicalSpace.OpenCover.FullCech.coefficientMap_differential _ _ _ _
      _ = TopologicalSpace.OpenCover.FullCech.differential U.family (S.X (q + 1)).obj 0
            (TopologicalSpace.OpenCover.FullCech.coefficientMap U.family
              (cyclesUnit f (q + 1) ≫ (S.iCycles (q + 1)).hom) 0 w) := by
          rw [cyclesUnit_iCycles]
          congr 1
          funext i
          exact congrArg _ (hw i).symm
      _ = TopologicalSpace.OpenCover.FullCech.coefficientMap U.family (S.iCycles (q + 1)).hom 1
            (TopologicalSpace.OpenCover.FullCech.differential U.family R.complex.X₂.presheaf 0 z') :=
          (TopologicalSpace.OpenCover.FullCech.coefficientMap_differential U.family
            (S.iCycles (q + 1)).hom 0 z').symm
  have hιw : TopologicalSpace.OpenCover.FullCech.coefficientMap U.family R.ι.hom 2 w' =
      TopologicalSpace.OpenCover.FullCech.differential U.family R.complex.X₁.presheaf 1 h' := by
    have e : TopologicalSpace.OpenCover.FullCech.coefficientMap U.family R.ι.hom 2 w' =
        TopologicalSpace.OpenCover.FullCech.coefficientMap U.family
          (CategoryTheory.toSheafify J (P.X q) ≫ (S.pOpcycles q).hom) 2
          (TopologicalSpace.OpenCover.FullCech.differential U.family (P.X q) 1 h) := by
      funext i
      obtain ⟨w2, hw2⟩ := exists_iCycles_app P q _ _ (congrFun hδh i)
      change (singularHomologySheafUnit f q ≫ (S.homologyι q).hom).app _
          (verticalClass f U.family 2 q _ hδh i) =
        (CategoryTheory.toSheafify J (P.X q) ≫ (S.pOpcycles q).hom).app _
          (TopologicalSpace.OpenCover.FullCech.differential U.family (P.X q) 1 h i)
      rw [verticalClass_component f U.family 2 q _ hδh i w2 hw2, ← hw2]
      change ((P.homologyπ q ≫ singularHomologySheafUnit f q ≫ (S.homologyι q).hom).app _) w2 =
        ((P.iCycles q ≫ CategoryTheory.toSheafify J (P.X q) ≫ (S.pOpcycles q).hom).app _) w2
      rw [homologyπ_singularHomologySheafUnit_homologyι]
    rw [e]
    exact TopologicalSpace.OpenCover.FullCech.coefficientMap_differential _ _ _ _
  have hδg : TopologicalSpace.OpenCover.FullCech.differential U.family R.complex.X₃.presheaf 0
      (TopologicalSpace.OpenCover.FullCech.coefficientMap U.family R.complex.g.hom 0 z') = 0 := by
    rw [hgz]
    refine (TopologicalSpace.OpenCover.FullCech.coefficientMap_differential U.family _ 0 _).symm.trans ?_
    have hc := representative_isCocycle f q ⟨U, ⟨(z, h), hz, hzh⟩⟩
    change TopologicalSpace.OpenCover.FullCech.coefficientMap U.family _ 1
      (TopologicalSpace.OpenCover.FullCech.differential U.family (preCohomology f (q + 1)) 0
        (verticalClass f U.family 0 (q + 1) z hz)) = 0
    rw [hc, map_zero]
  have hδw : TopologicalSpace.OpenCover.FullCech.differential U.family R.F.presheaf 2 w' = 0 := by
    change TopologicalSpace.OpenCover.FullCech.differential U.family _ 2
      (TopologicalSpace.OpenCover.FullCech.coefficientMap U.family (singularHomologySheafUnit f q) 2 _) = 0
    refine (TopologicalSpace.OpenCover.FullCech.coefficientMap_differential U.family _ 2 _).symm.trans ?_
    have hc := representative_obstruction_isCocycle f q ⟨U, ⟨(z, h), hz, hzh⟩⟩
    change TopologicalSpace.OpenCover.FullCech.coefficientMap U.family _ 3
      (TopologicalSpace.OpenCover.FullCech.differential U.family (preCohomology f q) 2
        (verticalClass f U.family 2 q _ hδh)) = 0
    rw [hc, map_zero]
  let rep : TopologicalSpace.OpenCover.SetOpenCover.TwoLiftRepresentative R :=
    ⟨U, ⟨(z', h', w'), hfh, hιw, hδg, hδw⟩⟩
  have key := TopologicalSpace.OpenCover.SetOpenCover.twoLiftObstruction_eq_refinedLift R rep
  have hsrc : TopologicalSpace.OpenCover.SetOpenCover.twoLiftSource R rep =
      singularHomologySheafCechEquiv f 0 (q + 1) (representativeClass f q ⟨U, ⟨(z, h), hz, hzh⟩⟩) := by
    change TopologicalSpace.OpenCover.FullCech.classToRefined _ U 0
        (TopologicalSpace.OpenCover.FullCech.coefficientMap U.family R.complex.g.hom 0 z') hδg =
      TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyCoefficientMap
        (singularHomologySheafUnit f (q + 1)) 0
        (TopologicalSpace.OpenCover.FullCech.classToRefined (preCohomology f (q + 1)) U 0
          (verticalClass f U.family 0 (q + 1) z hz) _)
    have hδg' := hδg
    rw [hgz] at hδg'
    exact (TopologicalSpace.OpenCover.FullCech.classToRefined_congr _ U 0 hgz _ hδg').trans
      (classToRefined_coefficientMap _ U 0 _ (representative_isCocycle f q ⟨U, ⟨(z, h), hz, hzh⟩⟩) hδg')
  have hobs : TopologicalSpace.OpenCover.SetOpenCover.twoLiftObstruction R rep =
      singularHomologySheafCechEquiv f 2 q (representativeObstruction f q ⟨U, ⟨(z, h), hz, hzh⟩⟩) :=
    classToRefined_coefficientMap _ U 2 _ _ _
  apply (singularHomologySheafCechEquiv f 2 q).injective
  rw [← hobs, key, hsrc]
  change _ = singularHomologySheafCechEquiv f 2 q ((singularHomologySheafCechEquiv f 2 q).symm _)
  rw [AddEquiv.apply_symm_apply]
  rfl

end CategoryTheory.Sheaf.Leray.SingularComparison
