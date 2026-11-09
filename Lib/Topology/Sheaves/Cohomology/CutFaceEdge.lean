/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Topology.Sheaves.Cohomology.AddCommGroup
public import Lib.Topology.Sheaves.Cohomology.SurfaceCoefficients
public import Lib.Topology.Sheaves.Cohomology.SurfaceCoinvariants
public import Lib.Topology.Sheaves.OpenRestriction
public import Lib.Topology.Sheaves.PrincipalCoverLocalSystem
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Tactic.Group
public import Mathlib.Topology.Homotopy.Lifting
public import Lib.Topology.Sheaves.Cohomology.SurfacePairing
public import Lib.Topology.Sheaves.FiniteClosedPushforward.Cohomology
public import Lib.Topology.Sheaves.Cohomology.ShortExactAcyclicQuotient
public import Lib.Topology.Sheaves.Cohomology.MayerVietorisVanishing
public import Lib.Topology.Sheaves.SingularCochainSheaf.Pullback.FiniteClosedPositive
public import Lib.AlgebraicTopology.SingularCochains.Vanishing
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Lib.Topology.Sheaves.Cohomology.OpenClosedSequence
public import Lib.Topology.Sheaves.Cohomology.ShortExactTopCokernel
public import Lib.Topology.Sheaves.Cohomology.CutCellCohomology
public import Lib.Topology.Sheaves.Cohomology.ThreePunctureCutCover
public import Lib.Topology.Sheaves.PrincipalCoverLocalSystem.Restriction
public import Lib.Topology.Sheaves.PrincipalCoverLocalSystem.Stalk
public import Lib.Topology.Sheaves.OpenRestriction.StalkCriterion
public import Lib.Topology.Sheaves.OpenEmbeddingCohomology

/-!
# The face and edge sheaves of a three-puncture cut

Let `D` be a three-puncture cut of `X` with deleted points `X ∖ U`, let `L` be a sheaf on `U`
and `F = j_! L` its extension by zero.  Removing the closed seam circle `C` leaves the open faces
`W = X ∖ C`; the open/closed sequence of `W` is the short exact sequence
`0 → A → F → E → 0` with `A = k_! k⁻¹ F` and `E = i_* i⁻¹ F`.

When `L` is the local system of a principal cover `E → U` with coefficients `M`, marked by
paths from a base point to the two face centres, each closed face `Dᵢ` carries the map
`F → (kᵢ)_* M_{Dᵢ}`: on the sheet of `U` around the cap `Dᵢ ∖ S` a section of the cover
trivializes `L`, and the trivialization followed by the inclusion of constant sheaves is
extended back over `U` and by zero over `X`.  Its value at a cap point is the value of a section
of `L` at the lift chosen by the cap section.  These maps identify the face sheaf with the sum
of the two closed-face pushforwards of the interior extensions, and the edge sheaf with the sum
of the three closed-arc pushforwards of the interval interior extensions; on the arcs the
coefficient is read in the first face, so that the second face sees it moved by the label of
the arc.  The second cohomology of the face sheaf is therefore `M²`, the first cohomology of the
edge sheaf is `M³`, and the second cohomology of the edge sheaf vanishes, naturally in
equivariant coefficient homomorphisms.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped ContinuousMap Topology Matrix TensorProduct ZeroObject DirectSum

attribute [local instance] HasDerivedCategory.standard

attribute [local instance] TopCat.Sheaf.OrientedSurface.sheafHasFiniteBiproducts

universe u v w

namespace TopCat.Sheaf.OrientedSurface

open TopCat.Sheaf.OpenRestriction

/-! ## The open faces and the face/edge sequence -/

/-- The open faces of the cut: the union of the images of the open triangle. -/
def cutFaceOpen {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U) : Opens X :=
  ⟨⋃ i : Fin 2, (D.face i) '' (cutDiscInterior : Set CutDisc), isOpen_iUnion D.face_interior_open⟩

/-- The open/closed sequence `0 → A → j_! L → E → 0` of the open faces. -/
def faceEdgeSequence {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U)) :
    ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} X) :=
  closedComplementSequence (cutFaceOpen U D) ((TopCat.Sheaf.OpenRestriction.extension U).obj L)

/-- The face sheaf `A = k_! k⁻¹ (j_! L)`. -/
def faceSheaf {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U)) : TopCat.Sheaf AddCommGrpCat.{0} X :=
  (faceEdgeSequence U D L).X₁

/-- The edge sheaf `E = i_* i⁻¹ (j_! L)` on the seam. -/
def edgeSheaf {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U)) : TopCat.Sheaf AddCommGrpCat.{0} X :=
  (faceEdgeSequence U D L).X₃

/-- The face/edge sequence is short exact. -/
theorem faceEdgeSequence_shortExact {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U)) : (faceEdgeSequence U D L).ShortExact :=
  closedComplementSequence_shortExact (cutFaceOpen U D)
    ((TopCat.Sheaf.OpenRestriction.extension U).obj L)

/-- The middle term of the face/edge sequence is the extension by zero. -/
theorem faceEdgeSequence_middle {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U)) :
    (faceEdgeSequence U D L).X₂ = (TopCat.Sheaf.OpenRestriction.extension U).obj L :=
  rfl

/-- The face/edge sequence is functorial in the sheaf on `U`. -/
def faceEdgeSequenceMap {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    {L L' : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U)} (f : L ⟶ L') :
    faceEdgeSequence U D L ⟶ faceEdgeSequence U D L' :=
  closedComplementSequenceMap (cutFaceOpen U D) ((TopCat.Sheaf.OpenRestriction.extension U).map f)

/-- The pushforward along face `i` of the interior extension of the constant sheaf `M`. -/
def faceCellSheaf {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U) (M : AddCommGrpCat.{0})
    (i : Fin 2) : TopCat.Sheaf AddCommGrpCat.{0} X :=
  (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom (D.face i))).obj
    (cellInteriorExtension cutDiscInterior M)

/-- The pushforward along arc `e` of the interval interior extension of the constant sheaf
`M`. -/
def edgeCellSheaf {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U) (M : AddCommGrpCat.{0})
    (e : Fin 3) : TopCat.Sheaf AddCommGrpCat.{0} X :=
  (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom (D.arc U e))).obj
    (cellInteriorExtension cutIntervalInterior M)

/-! ## Sections of the cover over the sheets -/

theorem fin2_add_one_ne (i : Fin 2) : i ≠ i + 1 := by fin_cases i <;> decide

/-- The sheet of `U` around cap `i`: the complement of the closed tripod of the other cap. -/
def cutSheetOpen {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U) (i : Fin 2) :
    Opens (TopCat.of U) :=
  ⟨cutSheet D (i + 1), isOpen_cutSheet D (i + 1)⟩

/-- Cap `i` lies in its sheet. -/
theorem cutCap_mem_cutSheetOpen {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    (i : Fin 2) (z : CutCap U D i) : cutCapInclusion U D i z ∈ cutSheetOpen U D i :=
  cutCap_mem_cutSheet D (fin2_add_one_ne i) z

/-- The contraction of the sheet of cap `i` to the centre of cap `i`. -/
def cutSheetHomotopy {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U) (i : Fin 2) :
    (ContinuousMap.id (cutSheet D (i + 1))).Homotopy
      (ContinuousMap.const _ ⟨D.faceCentre U i,
        cutCap_mem_cutSheet D (fin2_add_one_ne i) (cutCapCentre U D i)⟩) :=
  (cutSheetPush D (fin2_add_one_ne i)).trans (cutSheetContract D (fin2_add_one_ne i))

/-- The contraction of the sheet fixes the centre of cap `i`. -/
theorem cutSheetHomotopy_centre {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    (i : Fin 2) (t : unitInterval) :
    (cutSheetHomotopy U D i (t, ⟨D.faceCentre U i,
      cutCap_mem_cutSheet D (fin2_add_one_ne i) (cutCapCentre U D i)⟩)).val = D.faceCentre U i := by
  rw [cutSheetHomotopy, ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · exact cutSheetPushFun_left D (fin2_add_one_ne i) _ (cutCapCentre U D i)
  · refine (cutSheetContractFun_left D (fin2_add_one_ne i) _ (cutCapCentre U D i)).trans ?_
    refine (congrArg (cutCapInclusion U D i) (?_ : _ = cutCapCentre U D i)).trans rfl
    apply Subtype.ext
    exact cutDiscLine_self _ cutDiscCentre

/-- A cap is contractible, by the linear contraction to its centre. -/
instance cutCap_contractibleSpace {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    (i : Fin 2) : ContractibleSpace (CutCap U D i) :=
  (contractible_iff_id_nullhomotopic _).mpr ⟨cutCapCentre U D i, ⟨cutCapContraction U D i⟩⟩

/-- The contraction of the sheet of cap `i` read backwards, from the centre of cap `i` to the
inclusion of the sheet, as a homotopy in `U`. -/
def cutSheetExpansion {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U) (i : Fin 2) :
    C(unitInterval × cutSheet D (i + 1), U) :=
  ⟨fun q => (cutSheetHomotopy U D i (unitInterval.symm q.1, q.2)).val,
    continuous_subtype_val.comp ((cutSheetHomotopy U D i).continuous.comp
      ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd))⟩

theorem cutSheetExpansion_zero {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    (i : Fin 2) (w : cutSheet D (i + 1)) : cutSheetExpansion U D i (0, w) = D.faceCentre U i := by
  change (cutSheetHomotopy U D i (unitInterval.symm 0, w)).val = _
  rw [unitInterval.symm_zero, (cutSheetHomotopy U D i).apply_one]
  rfl

theorem cutSheetExpansion_one {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    (i : Fin 2) (w : cutSheet D (i + 1)) : cutSheetExpansion U D i (1, w) = w.val := by
  change (cutSheetHomotopy U D i (unitInterval.symm 1, w)).val = _
  rw [unitInterval.symm_one, (cutSheetHomotopy U D i).apply_zero]
  rfl

section SheetSection

variable {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
  {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
  (p : E → U) (hp : IsQuotientCoveringMap p G) (e₀ : E)
  (paths : ∀ i : Fin 2, Path (p e₀) (D.faceCentre U i))

/-- The lift of the expansion of the sheet of cap `i` through the end of the lifted face path. -/
def cutSheetLift (i : Fin 2) : C(unitInterval × cutSheet D (i + 1), E) :=
  hp.isCoveringMap.liftHomotopy (cutSheetExpansion U D i)
    (ContinuousMap.const _ (hp.isCoveringMap.liftPath (paths i) e₀ (by simp) 1))
    (fun w => by
      rw [cutSheetExpansion_zero, ContinuousMap.const_apply, liftPath_apply_one' hp.isCoveringMap])

theorem cutSheetLift_lifts (i : Fin 2) (q : unitInterval × cutSheet D (i + 1)) :
    p (cutSheetLift U D p hp e₀ paths i q) = cutSheetExpansion U D i q :=
  congrFun (hp.isCoveringMap.liftHomotopy_lifts _ _ _) q

/-- A section of the principal cover over the sheet of cap `i`: the lift of the reversed sheet
contraction through the end of the lift of the face path `paths i`. -/
def cutSheetSection (i : Fin 2) : C(cutSheetOpen U D i, E) :=
  (cutSheetLift U D p hp e₀ paths i).comp ⟨fun w => (1, ⟨w.1, w.2⟩), by fun_prop⟩

/-- The sheet section is a section. -/
theorem cutSheetSection_lifts (i : Fin 2) (w : cutSheetOpen U D i) :
    p (cutSheetSection U D p hp e₀ paths i w) = w.1 := by
  change p (cutSheetLift U D p hp e₀ paths i (1, ⟨w.1, w.2⟩)) = _
  rw [cutSheetLift_lifts U D p hp e₀ paths i, cutSheetExpansion_one]

/-- The sheet section takes the centre of cap `i` to the end of the lifted face path. -/
theorem cutSheetSection_centre (i : Fin 2) :
    cutSheetSection U D p hp e₀ paths i ⟨D.faceCentre U i, cutCap_mem_cutSheetOpen U D i
      (cutCapCentre U D i)⟩ = hp.isCoveringMap.liftPath (paths i) e₀ (by simp) 1 := by
  set L := cutSheetLift U D p hp e₀ paths i
  let c : cutSheet D (i + 1) := ⟨D.faceCentre U i,
    cutCap_mem_cutSheet D (fin2_add_one_ne i) (cutCapCentre U D i)⟩
  have key : (fun t : unitInterval => L (t, c)) =
      fun _ => hp.isCoveringMap.liftPath (paths i) e₀ (by simp) 1 := by
    refine hp.isCoveringMap.eq_of_comp_eq (L.continuous.comp
      (continuous_id.prodMk continuous_const)) continuous_const ?_ 0 ?_
    · funext t
      simp only [Function.comp_apply]
      rw [cutSheetLift_lifts U D p hp e₀ paths i, liftPath_apply_one' hp.isCoveringMap]
      change (cutSheetHomotopy U D i (unitInterval.symm t, c)).val = _
      exact cutSheetHomotopy_centre U D i _
    · exact hp.isCoveringMap.liftHomotopy_zero _ _ _ _
  exact congrFun key 1

/-- On cap `i` the sheet section is the cap section. -/
theorem cutSheetSection_cap [PathConnectedSpace E] (i : Fin 2) (z : CutCap U D i) :
    cutSheetSection U D p hp e₀ paths i ⟨cutCapInclusion U D i z, cutCap_mem_cutSheetOpen U D i z⟩ =
      cutCapSection U D p hp e₀ paths i z := by
  have key : (fun z : CutCap U D i => cutSheetSection U D p hp e₀ paths i
      ⟨cutCapInclusion U D i z, cutCap_mem_cutSheetOpen U D i z⟩) =
      cutCapSection U D p hp e₀ paths i := by
    refine hp.isCoveringMap.eq_of_comp_eq
      ((cutSheetSection U D p hp e₀ paths i).continuous.comp
        ((cutCapInclusion U D i).continuous.subtype_mk _))
      (cutCapSection U D p hp e₀ paths i).continuous ?_ (cutCapCentre U D i) ?_
    · funext z
      simp only [Function.comp_apply]
      rw [cutSheetSection_lifts U D p hp e₀ paths i, cutCapSection_lifts U D p hp e₀ paths i]
    · exact (cutSheetSection_centre U D p hp e₀ paths i).trans
        (cutCapSection_centre U D p hp e₀ paths i).symm
  exact congrFun key z

end SheetSection

/-! ## Values of sections of constant sheaves -/

section Values

variable {G E Y M : Type} [Group G] [TopologicalSpace E] [TopologicalSpace Y] [MulAction G E]
  [AddCommGroup M] [DistribMulAction G M]

/-- The deck coordinate of a value of the section itself is trivial. -/
theorem sectionCoordinate_section (p : E → Y) (hp : IsQuotientCoveringMap p G)
    (s : C(Y, E)) (hs : ∀ y, p (s y) = y) (y : Y) :
    PrincipalCoverLocalSystem.sectionCoordinate p hp s hs (s y) = 1 := by
  have h := PrincipalCoverLocalSystem.sectionCoordinate_smul_section p hp s hs (s y)
  rw [hs y] at h
  have := hp.isCancelSMul
  exact IsCancelSMul.right_cancel _ _ (s y) (h.trans (one_smul G (s y)).symm)

/-- The trivialization of a principal-cover local system by a global section: at the value of
the section, the equivariant function attached to a constant-sheaf section is the value of that
section. -/
theorem constantSheafHomOfSection_value (p : E → Y) (hp : IsQuotientCoveringMap p G)
    (s : C(Y, E)) (hs : ∀ y, p (s y) = y) (W : Opens (TopCat.of Y))
    (a : (TopCat.ConstantSheaf.sheaf (TopCat.of Y) (AddCommGrpCat.of M)).obj.obj (op W))
    (y : Y) (hy : y ∈ W) :
    ((PrincipalCoverLocalSystem.constantSheafHomOfSection (M := M) p hp s hs).hom.app
        (op W) a).val ⟨s y, by rw [hs y]; exact hy⟩ =
      TopCat.ConstantSheaf.sectionValue W a ⟨y, hy⟩ := by
  have key : ∀ (y' : Y) (h' : y' = y) (hy' : y' ∈ W),
      TopCat.ConstantSheaf.sectionValue W a ⟨y', hy'⟩ =
        TopCat.ConstantSheaf.sectionValue W a ⟨y, hy⟩ := by
    rintro y' rfl hy'; rfl
  change PrincipalCoverLocalSystem.sectionCoordinate p hp s hs (s y) •
      TopCat.ConstantSheaf.sectionValue W a ⟨p (s y), by rw [hs y]; exact hy⟩ = _
  rw [sectionCoordinate_section, one_smul]
  exact key _ (hs y) _

/-- The trivialization of a principal-cover local system by a section over an open set: at the
value of the section, the equivariant function attached to a constant-sheaf section is the
value of that section. -/
theorem constantSheafRestrictionIsoOfSection_value (p : E → Y)
    (hp : IsQuotientCoveringMap p G) (O : Opens Y) (s : C(O, E)) (hs : ∀ x, p (s x) = x.1)
    (W : Opens (TopCat.of O))
    (a : (TopCat.ConstantSheaf.sheaf (TopCat.of O) (AddCommGrpCat.of M)).obj.obj (op W))
    (x : O) (hx : x ∈ W) :
    ((PrincipalCoverLocalSystem.constantSheafRestrictionIsoOfSection (M := M) p hp O s hs).hom.hom.app
        (op W) a).val ⟨s x, by rw [hs x]; exact ⟨x, hx, rfl⟩⟩ =
      TopCat.ConstantSheaf.sectionValue W a ⟨x, hx⟩ := by
  let _ := PrincipalCoverLocalSystem.restrictedMulAction p hp O
  let hpO := PrincipalCoverLocalSystem.restrictedProjection_isQuotientCoveringMap p hp O
  let sO := PrincipalCoverLocalSystem.restrictedCoverSection p O s hs
  exact constantSheafHomOfSection_value (PrincipalCoverLocalSystem.restrictedProjection p O) hpO sO
    (PrincipalCoverLocalSystem.restrictedProjection_restrictedCoverSection p O s hs) W a x hx

end Values

section ConstantValues

variable {T Y : TopCat.{0}} {A : AddCommGrpCat.{0}}

/-- A section of a constant sheaf is constant near every point of its domain. -/
theorem constantSection_exists_unit (W : Opens T)
    (a : (TopCat.ConstantSheaf.sheaf T A).obj.obj (op W)) (x : T) (hx : x ∈ W) :
    ∃ (V : Opens T) (hVW : V ≤ W), x ∈ V ∧
      (TopCat.ConstantSheaf.unit T A).app (op V) (TopCat.ConstantSheaf.sectionValue W a ⟨x, hx⟩) =
        (TopCat.ConstantSheaf.sheaf T A).obj.map (homOfLE hVW).op a := by
  have hloc : TopCat.Presheaf.IsLocallySurjective (TopCat.ConstantSheaf.unit T A) := by
    change CategoryTheory.Presheaf.IsLocallySurjective (Opens.grothendieckTopology T)
      (CategoryTheory.toSheafify (Opens.grothendieckTopology T) (TopCat.ConstantSheaf.presheaf T A))
    infer_instance
  obtain ⟨V, hVW, ⟨m, hm⟩, hxV⟩ :=
    (TopCat.Presheaf.isLocallySurjective_iff (TopCat.ConstantSheaf.unit T A)).mp hloc W a x hx
  refine ⟨V, hVW, hxV, ?_⟩
  have hv : TopCat.ConstantSheaf.sectionValue W a ⟨x, hx⟩ = m :=
    (TopCat.ConstantSheaf.sectionValue_restrict (homOfLE hVW) a ⟨x, hxV⟩).symm.trans
      ((congrArg (fun t => TopCat.ConstantSheaf.sectionValue V t ⟨x, hxV⟩) hm.symm).trans
        (TopCat.ConstantSheaf.sectionValue_unit V m ⟨x, hxV⟩))
  exact (congrArg ((TopCat.ConstantSheaf.unit T A).app (op V)) hv).trans hm

/-- Sections of a constant sheaf are determined by their values. -/
theorem constantSection_ext (W : Opens T)
    {a b : (TopCat.ConstantSheaf.sheaf T A).obj.obj (op W)}
    (h : ∀ x : W, TopCat.ConstantSheaf.sectionValue W a x =
      TopCat.ConstantSheaf.sectionValue W b x) : a = b := by
  apply TopCat.Presheaf.section_ext (TopCat.ConstantSheaf.sheaf T A) W a b
  intro x hx
  apply (TopCat.ConstantSheaf.stalkEquiv T A x).injective
  exact h ⟨x, hx⟩

/-- The comparison of constant sheaves along an open embedding preserves values. -/
theorem restrictionHom_value (f : T ⟶ Y) (hf : Topology.IsOpenEmbedding f) (W : Opens T)
    (a : (TopCat.ConstantSheaf.sheaf T A).obj.obj (op W)) (x : T) (hx : x ∈ W) :
    TopCat.ConstantSheaf.sectionValue ((TopCat.Sheaf.OpenEmbeddingCohomology.openImage f hf).obj W)
      ((TopCat.Sheaf.OpenEmbeddingCohomology.restrictionHom f hf A).hom.app (op W) a)
        ⟨f x, ⟨x, hx, rfl⟩⟩ = TopCat.ConstantSheaf.sectionValue W a ⟨x, hx⟩ := by
  obtain ⟨V, hVW, hxV, hm⟩ := constantSection_exists_unit W a x hx
  let R := TopCat.Sheaf.OpenEmbeddingCohomology.restrictionHom f hf A
  have hnat : (TopCat.ConstantSheaf.sheaf Y A).obj.map
      ((TopCat.Sheaf.OpenEmbeddingCohomology.openImage f hf).map (homOfLE hVW)).op
        (R.hom.app (op W) a) =
      R.hom.app (op V) ((TopCat.ConstantSheaf.sheaf T A).obj.map (homOfLE hVW).op a) :=
    (ConcreteCategory.congr_hom (R.hom.naturality (homOfLE hVW).op) a).symm
  refine (TopCat.ConstantSheaf.sectionValue_restrict
    ((TopCat.Sheaf.OpenEmbeddingCohomology.openImage f hf).map (homOfLE hVW))
    (R.hom.app (op W) a) ⟨f x, ⟨x, hxV, rfl⟩⟩).symm.trans ?_
  refine (congrArg (fun t => TopCat.ConstantSheaf.sectionValue
    ((TopCat.Sheaf.OpenEmbeddingCohomology.openImage f hf).obj V) t ⟨f x, ⟨x, hxV, rfl⟩⟩)
    (hnat.trans (congrArg (R.hom.app (op V)) hm.symm))).trans ?_
  exact (congrArg (fun t => TopCat.ConstantSheaf.sectionValue
    ((TopCat.Sheaf.OpenEmbeddingCohomology.openImage f hf).obj V) t ⟨f x, ⟨x, hxV, rfl⟩⟩)
    (TopCat.Sheaf.OpenEmbeddingCohomology.restrictionHom_app_unit f hf A V _)).trans
      (TopCat.ConstantSheaf.sectionValue_unit _ _ _)

/-- The comparison of a constant sheaf with the pushforward of a constant sheaf preserves
values. -/
theorem pushforwardHom_value (k : T ⟶ Y) (W : Opens Y)
    (a : (TopCat.ConstantSheaf.sheaf Y A).obj.obj (op W)) (z : T) (hz : k z ∈ W) :
    TopCat.ConstantSheaf.sectionValue ((Opens.map k).obj W)
      ((TopCat.ConstantSheaf.pushforwardHom A k).hom.app (op W) a) ⟨z, hz⟩ =
        TopCat.ConstantSheaf.sectionValue W a ⟨k z, hz⟩ := by
  obtain ⟨V, hVW, hzV, hm⟩ := constantSection_exists_unit W a (k z) hz
  let R := TopCat.ConstantSheaf.pushforwardHom A k
  have hnat : (TopCat.ConstantSheaf.sheaf T A).obj.map ((Opens.map k).map (homOfLE hVW)).op
        (R.hom.app (op W) a) =
      R.hom.app (op V) ((TopCat.ConstantSheaf.sheaf Y A).obj.map (homOfLE hVW).op a) :=
    (ConcreteCategory.congr_hom (R.hom.naturality (homOfLE hVW).op) a).symm
  refine (TopCat.ConstantSheaf.sectionValue_restrict ((Opens.map k).map (homOfLE hVW))
    (R.hom.app (op W) a) ⟨z, hzV⟩).symm.trans ?_
  refine (congrArg (fun t => TopCat.ConstantSheaf.sectionValue ((Opens.map k).obj V) t ⟨z, hzV⟩)
    (hnat.trans (congrArg (R.hom.app (op V)) hm.symm))).trans ?_
  exact (congrArg (fun t => TopCat.ConstantSheaf.sectionValue ((Opens.map k).obj V) t ⟨z, hzV⟩)
    (TopCat.ConstantSheaf.pushforwardHom_app_unit A k V _)).trans
      (TopCat.ConstantSheaf.sectionValue_unit _ _ _)

/-- Values of a constant-sheaf section at equal points agree. -/
theorem sectionValue_congr_point (W : Opens T)
    (a : (TopCat.ConstantSheaf.sheaf T A).obj.obj (op W)) {x y : T} (h : x = y) (hx : x ∈ W)
    (hy : y ∈ W) :
    TopCat.ConstantSheaf.sectionValue W a ⟨x, hx⟩ = TopCat.ConstantSheaf.sectionValue W a ⟨y, hy⟩ := by
  subst h; rfl

/-- A coefficient homomorphism acts on the values of constant-sheaf sections. -/
theorem cellConstantMap_value {B : AddCommGrpCat.{0}} (f : A ⟶ B) (W : Opens T)
    (a : (TopCat.ConstantSheaf.sheaf T A).obj.obj (op W)) (x : W) :
    TopCat.ConstantSheaf.sectionValue W ((cellConstantMap T f).hom.app (op W) a) x =
      f (TopCat.ConstantSheaf.sectionValue W a x) := by
  exact (congrArg (TopCat.ConstantSheaf.stalkEquiv T B x.1)
    (TopCat.Presheaf.stalkFunctor_map_germ_apply W x.1 x.2 (cellConstantMap T f).hom a).symm).trans
      (cellConstantMap_stalkEquiv T f x.1 _)

/-- Transport of germs along an equality of points. -/
theorem germ_eqToHom {Z : TopCat.{0}} (P : TopCat.Presheaf AddCommGrpCat.{0} Z) {y y' : Z}
    (h : y = y') (V : Opens Z) (hy : y ∈ V) (t : P.obj (op V)) :
    eqToHom (congrArg P.stalk h) (P.germ V y hy t) = P.germ V y' (h ▸ hy) t := by
  subst h; rfl

end ConstantValues

/-! ## The map to a closed face -/

/-- The adjunction between restriction to an open subset and pushforward from it. -/
def openRestrictionAdjunction {Y : TopCat.{0}} (O : Opens Y) :
    TopCat.Sheaf.OpenRestriction.restriction O ⊣
      TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.Sheaf.OpenRestriction.inclusion O) :=
  (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0}
    (TopCat.Sheaf.OpenRestriction.inclusion O)).ofNatIsoLeft
      (TopCat.Sheaf.OpenRestriction.pullbackRestrictionIso O)

/-- The adjunction between extension by zero from an open subset and restriction to it. -/
def openExtensionAdjunction {Y : TopCat.{0}} (O : Opens Y) :
    TopCat.Sheaf.OpenRestriction.extension O ⊣ TopCat.Sheaf.OpenRestriction.restriction O :=
  Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
    (TopCat.Sheaf.OpenRestriction.openImage O) AddCommGrpCat.{0}
    (Opens.grothendieckTopology O) (Opens.grothendieckTopology Y)

/-- Morphisms out of an extension by zero are determined by their composite with the extension
unit. -/
theorem extension_hom_ext {Y : TopCat.{0}} (O : Opens Y)
    {L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of O)} {Q : TopCat.Sheaf AddCommGrpCat.{0} Y}
    {φ ψ : (TopCat.Sheaf.OpenRestriction.extension O).obj L ⟶ Q}
    (h : extensionUnit O L ≫ (TopCat.Sheaf.OpenRestriction.restriction O).map φ =
      extensionUnit O L ≫ (TopCat.Sheaf.OpenRestriction.restriction O).map ψ) : φ = ψ := by
  apply ((openExtensionAdjunction O).homEquiv L Q).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  exact h

/-- The pushforward along face `i` of the constant sheaf on the closed triangle. -/
abbrev cutDiscTarget {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    (M : AddCommGrpCat.{0}) (i : Fin 2) : TopCat.Sheaf AddCommGrpCat.{0} X :=
  (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom (D.face i))).obj
    (cellConstant (TopCat.of CutDisc) M)

/-- The constant sheaf on the sheet of cap `i` maps to the restriction of the closed-face
pushforward of the constant sheaf, keeping the coefficient value. -/
def cutSheetConstantMap {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    (M : AddCommGrpCat.{0}) (i : Fin 2) :
    TopCat.ConstantSheaf.sheaf (TopCat.of (cutSheetOpen U D i)) M ⟶
      (TopCat.Sheaf.OpenRestriction.restriction (cutSheetOpen U D i)).obj
        ((TopCat.Sheaf.OpenRestriction.restriction U).obj (cutDiscTarget U D M i)) :=
  TopCat.Sheaf.OpenEmbeddingCohomology.restrictionHom
      (TopCat.Sheaf.OpenRestriction.inclusion (cutSheetOpen U D i))
      (TopCat.Sheaf.OpenRestriction.inclusion_isOpenEmbedding (cutSheetOpen U D i)) M ≫
    (TopCat.Sheaf.OpenRestriction.restriction (cutSheetOpen U D i)).map
      (TopCat.Sheaf.OpenEmbeddingCohomology.restrictionHom
          (TopCat.Sheaf.OpenRestriction.inclusion U)
          (TopCat.Sheaf.OpenRestriction.inclusion_isOpenEmbedding U) M ≫
        (TopCat.Sheaf.OpenRestriction.restriction U).map
          (TopCat.ConstantSheaf.pushforwardHom M (TopCat.ofHom (D.face i))))

/-- A point of `U` off the sheet of cap `i` is off the closed face `i`. -/
theorem not_mem_range_face_of_not_mem_cutSheetOpen {X : TopCat.{0}} (U : Opens X)
    (D : ThreePunctureCut X U) (i : Fin 2) (y : U) (hy : y ∉ cutSheetOpen U D i) :
    y.1 ∉ Set.range (D.face i) := by
  rintro ⟨z, hz⟩
  have hzU : D.face i z ∈ U := hz ▸ y.2
  exact hy ((congrArg (· ∈ cutSheetOpen U D i) (Subtype.ext hz :
    cutCapInclusion U D i ⟨z, hzU⟩ = y)).mp (cutCap_mem_cutSheetOpen U D i ⟨z, hzU⟩))

/-- The restriction to `U` of a closed-face pushforward is recovered from its restriction to the
sheet of the cap: the unit of restriction to the sheet is an isomorphism. -/
theorem cutSheetUnit_isIso {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    (M : AddCommGrpCat.{0}) (i : Fin 2) :
    IsIso ((openRestrictionAdjunction (cutSheetOpen U D i)).unit.app
      ((TopCat.Sheaf.OpenRestriction.restriction U).obj (cutDiscTarget U D M i))) := by
  let O := cutSheetOpen U D i
  let H := cutDiscTarget U D M i
  let G := (TopCat.Sheaf.OpenRestriction.restriction U).obj H
  change IsIso ((TopCat.Sheaf.OpenRestriction.nearbyRestrictionUnit O).app G)
  apply TopCat.Sheaf.OpenRestriction.nearbyRestrictionUnit_app_isIso_of_isIso_outside
  intro y hy
  have hrange := not_mem_range_face_of_not_mem_cutSheetOpen U D i y hy
  -- the stalk of `G` at `y` vanishes
  have h₁ : IsZero (TopCat.Presheaf.stalk G.obj y) :=
    (pushforward_stalk_isZero_of_not_mem_range (TopCat.ofHom (D.face i))
      (D.face_closedEmbedding i) _ y.1 hrange).of_iso
      (TopCat.Sheaf.OpenRestriction.stalkIso U H y).symm
  -- the nearby stalk at `y` vanishes
  let Wc : Opens (TopCat.of U) :=
    ⟨(Set.range (cutCapInclusion U D i))ᶜ,
      (cutCapInclusion_isClosedEmbedding D i).isClosed_range.isOpen_compl⟩
  have hyW : y ∈ Wc := fun ⟨z, hz⟩ => hrange ⟨z.val, congrArg Subtype.val hz⟩
  have h₂ : IsZero (TopCat.Sheaf.OpenRestriction.nearbySectionsStalk O G y) := by
    apply presheafStalk_isZero_of_nhds _ y Wc hyW
    intro V hVW _
    change IsZero ((cellConstant (TopCat.of CutDisc) M).obj.obj (op ((Opens.map
      (TopCat.ofHom (D.face i))).obj ((TopCat.Sheaf.OpenRestriction.openImage U).obj
        ((TopCat.Sheaf.OpenRestriction.openImage O).obj
          (TopCat.Sheaf.OpenRestriction.preimageOpen O V))))))
    apply sheaf_obj_isZero_of_empty
    apply Set.eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨u, ⟨w, hw, rfl⟩, hu⟩ := hz
    have hu' : (w.1 : U).1 = D.face i z := hu
    have hzU : D.face i z ∈ U := hu' ▸ (w.1).2
    have hmem : (w.1 : U) ∈ Wc := hVW hw
    exact hmem ⟨⟨z, hzU⟩, Subtype.ext hu'.symm⟩
  exact isIso_of_source_target_iso_zero _ h₁.isoZero h₂.isoZero

/-- The constant-sheaf map from the sheet keeps the values. -/
theorem cutSheetConstantMap_value {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    (M : AddCommGrpCat.{0}) (i : Fin 2) (W : Opens (TopCat.of (cutSheetOpen U D i)))
    (a : (TopCat.ConstantSheaf.sheaf (TopCat.of (cutSheetOpen U D i)) M).obj.obj (op W))
    (w : cutSheetOpen U D i) (hw : w ∈ W) (z : CutDisc) (hz : D.face i z = (w.1 : X)) :
    TopCat.ConstantSheaf.sectionValue ((Opens.map (TopCat.ofHom (D.face i))).obj
        ((TopCat.Sheaf.OpenRestriction.openImage U).obj
          ((TopCat.Sheaf.OpenRestriction.openImage (cutSheetOpen U D i)).obj W)))
      ((cutSheetConstantMap U D M i).hom.app (op W) a)
        ⟨z, ⟨w.1, ⟨w, hw, rfl⟩, hz.symm⟩⟩ = TopCat.ConstantSheaf.sectionValue W a ⟨w, hw⟩ := by
  let O := cutSheetOpen U D i
  let a₁ := (TopCat.Sheaf.OpenEmbeddingCohomology.restrictionHom
    (TopCat.Sheaf.OpenRestriction.inclusion O)
    (TopCat.Sheaf.OpenRestriction.inclusion_isOpenEmbedding O) M).hom.app (op W) a
  let a₂ := (TopCat.Sheaf.OpenEmbeddingCohomology.restrictionHom
    (TopCat.Sheaf.OpenRestriction.inclusion U)
    (TopCat.Sheaf.OpenRestriction.inclusion_isOpenEmbedding U) M).hom.app
      (op ((TopCat.Sheaf.OpenRestriction.openImage O).obj W)) a₁
  change TopCat.ConstantSheaf.sectionValue _ ((TopCat.ConstantSheaf.pushforwardHom M
    (TopCat.ofHom (D.face i))).hom.app (op ((TopCat.Sheaf.OpenRestriction.openImage U).obj
      ((TopCat.Sheaf.OpenRestriction.openImage O).obj W))) a₂) _ = _
  refine (pushforwardHom_value (TopCat.ofHom (D.face i)) _ a₂ z _).trans ?_
  refine (sectionValue_congr_point _ a₂ hz _ ⟨w.1, ⟨w, hw, rfl⟩, rfl⟩).trans ?_
  refine (restrictionHom_value (TopCat.Sheaf.OpenRestriction.inclusion U)
    (TopCat.Sheaf.OpenRestriction.inclusion_isOpenEmbedding U) _ a₁ w.1 ⟨w, hw, rfl⟩).trans ?_
  exact restrictionHom_value (TopCat.Sheaf.OpenRestriction.inclusion O)
    (TopCat.Sheaf.OpenRestriction.inclusion_isOpenEmbedding O) W a w hw

/-! ## Geometry of the open faces -/

/-- A point of the open triangle has all coordinates below one. -/
theorem cutDiscInterior_lt_one {z : CutDisc} (hz : z ∈ cutDiscInterior) (k : Fin 3) :
    z.val k < 1 := by
  have hs := z.property.2
  rw [Fin.sum_univ_three] at hs
  have h := hz
  change ∀ j, 0 < z.val j at h
  fin_cases k <;> simp <;> linarith [h 0, h 1, h 2]

/-- The open faces lie in `U`. -/
theorem face_interior_mem {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U) (i : Fin 2)
    {z : CutDisc} (hz : z ∈ cutDiscInterior) : D.face i z ∈ U :=
  (D.face_mem_iff i z).mpr (cutDiscInterior_lt_one hz)

/-- An interior point of one face is not on the other face. -/
theorem face_interior_not_mem_range {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    {i j : Fin 2} (hij : i ≠ j) {z : CutDisc} (hz : z ∈ cutDiscInterior) :
    D.face i z ∉ Set.range (D.face j) := by
  rintro ⟨z', hz'⟩
  obtain ⟨h1, k, hk⟩ := (face_eq_face_iff D i j hij z z').mp hz'.symm
  have := hz (-k)
  rw [h1] at this
  simp only [neg_neg] at this
  exact lt_irrefl _ (hk ▸ this)

/-- Membership in the open faces. -/
theorem mem_cutFaceOpen_iff {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U) (x : X) :
    x ∈ cutFaceOpen U D ↔ ∃ (i : Fin 2) (z : CutDisc), z ∈ cutDiscInterior ∧ D.face i z = x := by
  change x ∈ ⋃ i : Fin 2, (D.face i) '' (cutDiscInterior : Set CutDisc) ↔ _
  simp only [Set.mem_iUnion, Set.mem_image, SetLike.mem_coe]

/-- A point of face `i` lies in the open faces exactly when it is an interior point. -/
theorem face_mem_cutFaceOpen_iff {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    (i : Fin 2) (z : CutDisc) : D.face i z ∈ cutFaceOpen U D ↔ z ∈ cutDiscInterior := by
  rw [mem_cutFaceOpen_iff]
  constructor
  · rintro ⟨j, z', hz', h⟩
    by_cases hji : j = i
    · subst hji
      rw [D.face_injective j h] at hz'
      exact hz'
    · exact absurd ⟨z, h.symm⟩ (face_interior_not_mem_range U D hji hz')
  · intro hz
    exact ⟨i, z, hz, rfl⟩

/-! ## Stalks of closed-face pushforwards -/

/-- The stalk of a closed-face pushforward at an image point vanishes when the stalk does. -/
theorem facePushforward_stalk_isZero {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    (i : Fin 2) (G : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of CutDisc)) (z : CutDisc)
    (hz : IsZero ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} z).obj G.obj)) :
    IsZero ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (D.face i z)).obj
      ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom (D.face i))).obj G).obj) :=
  pushforward_stalk_isZero_of_image (TopCat.ofHom (D.face i)) (D.face_closedEmbedding i) G z hz

/-- The pushforward along a closed face of a morphism which is an isomorphism on the stalk at a
point is an isomorphism on the stalk at its image. -/
theorem facePushforward_stalk_isIso {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    (i : Fin 2) {G G' : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of CutDisc)} (φ : G ⟶ G')
    (z : CutDisc) (hz : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} z).map φ.hom)) :
    IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (D.face i z)).map
      ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom (D.face i))).map φ).hom) := by
  have hnat := stalkPushforward_natural (TopCat.ofHom (D.face i)) φ.hom z
  have hP₁ := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
    (C := AddCommGrpCat.{0}) (f := TopCat.ofHom (D.face i)) (D.face_closedEmbedding i).isInducing
    G.obj z
  have hP₂ := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
    (C := AddCommGrpCat.{0}) (f := TopCat.ofHom (D.face i)) (D.face_closedEmbedding i).isInducing
    G'.obj z
  have hcomp : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (D.face i z)).map
      ((TopCat.Presheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom (D.face i))).map φ.hom) ≫
      TopCat.Presheaf.stalkPushforward AddCommGrpCat.{0} (TopCat.ofHom (D.face i)) G'.obj z) := by
    erw [hnat]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hP₁ hz
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hP₂ hcomp

/-- The face cell sheaf is supported on the open face. -/
theorem faceCellSheaf_stalk_isZero {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    (M : AddCommGrpCat.{0}) (i : Fin 2) (y : X) (hy : ∀ z, z ∈ cutDiscInterior → D.face i z ≠ y) :
    IsZero ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).obj (faceCellSheaf U D M i).obj) := by
  by_cases hr : y ∈ Set.range (D.face i)
  · obtain ⟨z, rfl⟩ := hr
    exact facePushforward_stalk_isZero U D i _ z
      (openExtension_stalk_outside cutDiscInterior _ z fun h => hy z h rfl)
  · exact pushforward_stalk_isZero_of_not_mem_range (TopCat.ofHom (D.face i))
      (D.face_closedEmbedding i) _ y hr

/-- The boundary sequence of the closed triangle pushed forward along face `i` is short exact. -/
theorem cutDiscPushed_shortExact {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    (M : AddCommGrpCat.{0}) (i : Fin 2) :
    ((closedComplementSequence cutDiscInterior (cellConstant (TopCat.of CutDisc) M)).map
      (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom (D.face i)))).ShortExact :=
  TopCat.FiniteClosedPushforward.pushforward_shortExact (TopCat.ofHom (D.face i))
    (D.face_closedEmbedding i).isClosedMap
    (closedEmbedding_finite_fibres _ (D.face_closedEmbedding i)) _
    (closedComplementSequence_shortExact cutDiscInterior _)

/-- The cohomology of a finite biproduct of sheaves is the product of the cohomology of the
summands. -/
def biproductCohomologyEquiv {Y : TopCat.{0}} {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : ι → TopCat.Sheaf AddCommGrpCat.{0} Y) (n : ℕ) :
    CategoryTheory.Sheaf.H.{0} (show TopCat.Sheaf AddCommGrpCat.{0} Y from ⨁ A) n ≃+
      ((i : ι) → CategoryTheory.Sheaf.H.{0} (A i) n) where
  toFun z i := CategoryTheory.Sheaf.H.map (biproduct.π A i) n z
  invFun w := ∑ i, CategoryTheory.Sheaf.H.map (biproduct.ι A i) n (w i)
  left_inv z := (cohomology_biproduct_eq_sum A n z).symm
  right_inv w := by
    funext j
    change CategoryTheory.Sheaf.H.map (biproduct.π A j) n
      (∑ i, CategoryTheory.Sheaf.H.map (biproduct.ι A i) n (w i)) = w j
    rw [map_sum, Finset.sum_eq_single j]
    · exact cohomologyMap_ι_π_self A j n (w j)
    · intro i _ hij
      exact cohomologyMap_ι_π_ne A hij n (w i)
    · intro h; exact absurd (Finset.mem_univ j) h
  map_add' z z' := by
    funext i
    exact map_add (CategoryTheory.Sheaf.H.map (biproduct.π A i) n) z z'

/-- The second cohomology of a face cell is that of the interior extension on the triangle. -/
def faceCellCohomology {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U) (M : AddCommGrpCat.{0})
    (i : Fin 2) :
    CategoryTheory.Sheaf.H.{0} (faceCellSheaf U D M i) 2 ≃+
      CategoryTheory.Sheaf.H.{0} (cellInteriorExtension cutDiscInterior M) 2 :=
  TopCat.FiniteClosedPushforward.cohomologyEquiv (TopCat.ofHom (D.face i))
    (D.face_closedEmbedding i).isClosedMap
    (closedEmbedding_finite_fibres _ (D.face_closedEmbedding i)) _ 2

/-! ## The seam -/

/-- The perimeter of the second face is the seam. -/
theorem face_one_boundary_hom {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U) :
    cutBoundaryInclusion ≫ TopCat.ofHom (D.face 1) = TopCat.ofHom D.seam := by
  ext z
  change D.face 1 (cutBoundaryInclusion z) = D.seam z
  rw [D.face_boundary]
  rfl

/-- The seam misses the open faces. -/
theorem seam_not_mem_cutFaceOpen {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    (c : CutCircle) : D.seam c ∉ cutFaceOpen U D := by
  rw [D.seam_eq_face 1, face_mem_cutFaceOpen_iff]
  exact fun h => cutDiscInterior_not_mem_range _ h ⟨_, rfl⟩

/-- A point off the open faces lies on the seam. -/
theorem mem_range_seam_of_not_mem_cutFaceOpen {X : TopCat.{0}} (U : Opens X)
    (D : ThreePunctureCut X U) (y : X) (hy : y ∉ cutFaceOpen U D) : y ∈ Set.range D.seam := by
  obtain ⟨j, z, rfl⟩ := D.face_cover y
  have hz : z ∉ cutDiscInterior := fun h => hy ((face_mem_cutFaceOpen_iff U D j z).mpr h)
  obtain ⟨k, hk⟩ := cutDisc_mem_boundary z hz
  let c : CutCircle := ⟨z, k, hk⟩
  refine ⟨if j = 0 then cutReflection c else c, ?_⟩
  have := D.face_boundary j c
  exact this.symm

/-- A seam point is either a deleted point or lies on an open arc and in `U`. -/
theorem seam_vertex_or_edge {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    (c : CutCircle) :
    (D.seam c ∉ U ∧ ∀ e, c ∉ cutArcInterior e) ∨ (D.seam c ∈ U ∧ ∃ e, c ∈ cutArcInterior e) := by
  rcases cutCircle_vertex_or_edge c with ⟨i, rfl⟩ | ⟨e, he⟩
  · left
    exact ⟨fun h => (D.seam_mem_iff _).mp h i rfl, fun e => cutVertex_not_mem i e⟩
  · right
    refine ⟨(D.seam_mem_iff c).mpr ?_, e, he⟩
    rintro i rfl
    exact cutVertex_not_mem i e he

/-- The pushforward along a closed embedding of a morphism which is an isomorphism on the stalk
at a point is an isomorphism on the stalk at its image. -/
theorem pushforward_stalk_isIso_of_isInducing {Y Z : TopCat.{0}} (k : Y ⟶ Z)
    (hk : Topology.IsInducing k) {G G' : TopCat.Sheaf AddCommGrpCat.{0} Y} (φ : G ⟶ G') (y : Y)
    (hy : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map φ.hom)) :
    IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (k y)).map
      ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} k).map φ).hom) := by
  have hnat := stalkPushforward_natural k φ.hom y
  have hP₁ := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
    (C := AddCommGrpCat.{0}) (f := k) hk G.obj y
  have hP₂ := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
    (C := AddCommGrpCat.{0}) (f := k) hk G'.obj y
  have hcomp : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (k y)).map
      ((TopCat.Presheaf.pushforward AddCommGrpCat.{0} k).map φ.hom) ≫
      TopCat.Presheaf.stalkPushforward AddCommGrpCat.{0} k G'.obj y) := by
    erw [hnat]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hP₁ hy
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hP₂ hcomp

/-- The perimeter sequence pushed forward to the seam is short exact. -/
theorem seamCircleSequence_shortExact {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    (M : AddCommGrpCat.{0}) :
    ((circleSequence M).map (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom D.seam))).ShortExact :=
  TopCat.FiniteClosedPushforward.pushforward_shortExact (TopCat.ofHom D.seam)
    D.seam_closedEmbedding.isClosedMap (closedEmbedding_finite_fibres _ D.seam_closedEmbedding) _
    (circleSequence_shortExact M)

/-- On an open edge the sum of the arc counits is an isomorphism on stalks. -/
theorem circleArcMap_stalk_isIso (M : AddCommGrpCat.{0}) (c : CutCircle) (e : Fin 3)
    (he : c ∈ cutArcInterior e) :
    IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} c).map (circleArcMap M).hom) := by
  have hz : ∀ j, j ≠ e → IsZero ((stalkAt c).obj (arcInteriorSheaf j true M)) :=
    fun j hj => arcInteriorSheaf_stalk_outside j true M c
      (fun hc => hj (cutArcInterior_disjoint c hc he))
  have h := biproduct_stalk_desc (fun j => arcInteriorSheaf j true M)
    (fun e => arcToCircle e true M) c e hz
  have h2 := @IsIso.comp_isIso _ _ _ _ _ _ _
    (biproduct_stalk_π_isIso (fun j => arcInteriorSheaf j true M) c e hz)
    (arcToCircle_stalk_isIso e true M c he)
  exact (congrArg IsIso h).mpr h2

/-- At a vertex the sum of the arc sheaves has zero stalk. -/
theorem circleArcs_stalk_isZero (M : AddCommGrpCat.{0}) (c : CutCircle)
    (hc : ∀ e, c ∉ cutArcInterior e) : IsZero ((stalkAt c).obj (circleArcs M)) :=
  biproduct_stalk_isZero _ _ fun e => arcInteriorSheaf_stalk_outside e true M c (hc e)

/-! ## The edge sheaf as a sum of edge cells -/

/-- Arc `e` of the cut is a closed embedding. -/
theorem arc_closedEmbedding {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U) (e : Fin 3) :
    Topology.IsClosedEmbedding (D.arc U e) :=
  D.seam_closedEmbedding.comp (cutArc_closedEmbedding e)

/-- The first cohomology of an edge cell, with the endpoint-difference coordinate. -/
def edgeCellCohomology {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    (M : AddCommGrpCat.{0}) (e : Fin 3) :
    CategoryTheory.Sheaf.H.{0} (edgeCellSheaf U D M e) 1 ≃+ M :=
  (TopCat.FiniteClosedPushforward.cohomologyEquiv (TopCat.ofHom (D.arc U e))
    (arc_closedEmbedding U D e).isClosedMap
    (closedEmbedding_finite_fibres _ (arc_closedEmbedding U D e)) _ 1).trans
    (intervalInteriorCohomology M)

/-- An edge cell has no second cohomology. -/
theorem edgeCell_two_vanishes {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    (M : AddCommGrpCat.{0}) (e : Fin 3) :
    Subsingleton (CategoryTheory.Sheaf.H.{0} (edgeCellSheaf U D M e) 2) := by
  have := intervalInterior_vanishing M 2 (by decide)
  exact (TopCat.FiniteClosedPushforward.cohomologyEquiv (TopCat.ofHom (D.arc U e))
    (arc_closedEmbedding U D e).isClosedMap
    (closedEmbedding_finite_fibres _ (arc_closedEmbedding U D e)) _ 2).injective.subsingleton

/-- The action of a deck element on the coefficients of an edge cell. -/
def edgeCellScale {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    {G : Type} [Group G] {M : Type} [AddCommGroup M] [DistribMulAction G M] (e : Fin 3) (g : G) :
    edgeCellSheaf U D (AddCommGrpCat.of M) e ≅ edgeCellSheaf U D (AddCommGrpCat.of M) e :=
  (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom (D.arc U e))).mapIso
    ((TopCat.Sheaf.OpenRestriction.extension cutIntervalInterior).mapIso
      ((TopCat.Sheaf.OpenRestriction.restriction cutIntervalInterior).mapIso
        ((constantSheaf (Opens.grothendieckTopology (TopCat.of CutInterval)) AddCommGrpCat.{0}).mapIso
          (DistribMulAction.toAddEquiv M g).toAddCommGrpIso)))

section DiscMap

variable {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
  {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
  (p : E → U) (hp : IsQuotientCoveringMap p G) (e₀ : E)
  {M : Type} [AddCommGroup M] [DistribMulAction G M]
  (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U))
  (marking : L ≅ PrincipalCoverLocalSystem.sheaf (M := M) p hp)
  (paths : ∀ i : Fin 2, Path (p e₀) (D.faceCentre U i))

/-- The trivialization of the local system over the sheet of cap `i` by the sheet section. -/
def cutSheetTrivialization (i : Fin 2) :
    TopCat.ConstantSheaf.sheaf (TopCat.of (cutSheetOpen U D i)) (AddCommGrpCat.of M) ≅
      (TopCat.Sheaf.OpenRestriction.restriction (cutSheetOpen U D i)).obj
        (PrincipalCoverLocalSystem.sheaf (M := M) p hp) :=
  PrincipalCoverLocalSystem.constantSheafRestrictionIsoOfSection p hp (cutSheetOpen U D i)
    (cutSheetSection U D p hp e₀ paths i) (cutSheetSection_lifts U D p hp e₀ paths i)

/-- On the sheet of cap `i`: the trivialization of `L` followed by the constant-sheaf map to the
closed face. -/
def cutSheetMap (i : Fin 2) :
    (TopCat.Sheaf.OpenRestriction.restriction (cutSheetOpen U D i)).obj L ⟶
      (TopCat.Sheaf.OpenRestriction.restriction (cutSheetOpen U D i)).obj
        ((TopCat.Sheaf.OpenRestriction.restriction U).obj (cutDiscTarget U D (AddCommGrpCat.of M) i)) :=
  (TopCat.Sheaf.OpenRestriction.restriction (cutSheetOpen U D i)).map marking.hom ≫
    (cutSheetTrivialization U D p hp e₀ paths i).inv ≫
      cutSheetConstantMap U D (AddCommGrpCat.of M) i

/-- The map from `L` to the restriction to `U` of the closed-face pushforward of the constant
sheaf: the trivialization over the sheet of cap `i`, transported back over `U`. -/
def cutCapMap (i : Fin 2) :
    L ⟶ (TopCat.Sheaf.OpenRestriction.restriction U).obj (cutDiscTarget U D (AddCommGrpCat.of M) i) :=
  (openRestrictionAdjunction (cutSheetOpen U D i)).homEquiv _ _
      (cutSheetMap U D p hp e₀ L marking paths i) ≫
    @inv _ _ _ _ _ (cutSheetUnit_isIso U D (AddCommGrpCat.of M) i)

/-- On the sheet of cap `i` the map is the trivialization followed by the constant-sheaf map. -/
theorem restriction_map_cutCapMap (i : Fin 2) :
    (TopCat.Sheaf.OpenRestriction.restriction (cutSheetOpen U D i)).map
      (cutCapMap U D p hp e₀ L marking paths i) = cutSheetMap U D p hp e₀ L marking paths i := by
  let adj := openRestrictionAdjunction (cutSheetOpen U D i)
  let G := (TopCat.Sheaf.OpenRestriction.restriction U).obj (cutDiscTarget U D (AddCommGrpCat.of M) i)
  have hu := cutSheetUnit_isIso U D (AddCommGrpCat.of M) i
  have h1 : cutCapMap U D p hp e₀ L marking paths i ≫ adj.unit.app G =
      adj.homEquiv _ _ (cutSheetMap U D p hp e₀ L marking paths i) := by
    rw [cutCapMap, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have h2 := congrArg (adj.homEquiv _ _).symm h1
  rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc,
    adj.left_triangle_components, Category.comp_id] at h2
  exact h2

/-- The map from the extension by zero of `L` to the closed-face pushforward of the constant
sheaf on face `i`: the transpose of `cutCapMap` under extension by zero. -/
def cutDiscMap (i : Fin 2) :
    (TopCat.Sheaf.OpenRestriction.extension U).obj L ⟶ cutDiscTarget U D (AddCommGrpCat.of M) i :=
  ((openExtensionAdjunction U).homEquiv _ _).symm (cutCapMap U D p hp e₀ L marking paths i)

/-- Restricted back to `U` along the extension unit, the closed-face map is `cutCapMap`. -/
theorem extensionUnit_comp_cutDiscMap (i : Fin 2) :
    extensionUnit U L ≫ (TopCat.Sheaf.OpenRestriction.restriction U).map
      (cutDiscMap U D p hp e₀ L marking paths i) = cutCapMap U D p hp e₀ L marking paths i := by
  have h := ((openExtensionAdjunction U).homEquiv _ _).apply_symm_apply
    (cutCapMap U D p hp e₀ L marking paths i)
  rw [Adjunction.homEquiv_unit] at h
  exact h

/-- A point of `U` on face `i` lies in the sheet of cap `i`. -/
theorem mem_cutSheetOpen_of_face (i : Fin 2) (z : CutDisc) (x : U) (hzx : D.face i z = x.1) :
    x ∈ cutSheetOpen U D i := by
  have hzU : D.face i z ∈ U := hzx ▸ x.2
  have h : cutCapInclusion U D i ⟨z, hzU⟩ = x := Subtype.ext hzx
  exact h ▸ cutCap_mem_cutSheetOpen U D i ⟨z, hzU⟩

/-- The value of the map to the closed face at a cap point: the value of the section of `L` at the
lift chosen by the sheet section. -/
theorem cutCapMap_value (i : Fin 2) (V : Opens (TopCat.of U)) (t : L.obj.obj (op V))
    (z : CutDisc) (x : U) (hx : x ∈ V) (hzx : D.face i z = x.1) :
    TopCat.ConstantSheaf.sectionValue
        ((Opens.map (TopCat.ofHom (D.face i))).obj ((TopCat.Sheaf.OpenRestriction.openImage U).obj V))
        ((cutCapMap U D p hp e₀ L marking paths i).hom.app (op V) t) ⟨z, ⟨x, hx, hzx.symm⟩⟩ =
      (marking.hom.hom.app (op V) t).val ⟨cutSheetSection U D p hp e₀ paths i
        ⟨x, mem_cutSheetOpen_of_face U D i z x hzx⟩, by
          rw [cutSheetSection_lifts U D p hp e₀ paths i]; exact hx⟩ := by
  let O := cutSheetOpen U D i
  let G := (TopCat.Sheaf.OpenRestriction.restriction U).obj (cutDiscTarget U D (AddCommGrpCat.of M) i)
  let w : O := ⟨x, mem_cutSheetOpen_of_face U D i z x hzx⟩
  let W : Opens (TopCat.of O) := TopCat.Sheaf.OpenRestriction.preimageOpen O V
  have hw : w ∈ W := hx
  let ι : (TopCat.Sheaf.OpenRestriction.openImage O).obj W ⟶ V :=
    homOfLE (by rintro _ ⟨y, hy, rfl⟩; exact hy)
  -- step B: restrict to the sheet
  have hB : G.obj.map ι.op ((cutCapMap U D p hp e₀ L marking paths i).hom.app (op V) t) =
      (cutSheetMap U D p hp e₀ L marking paths i).hom.app (op W) (L.obj.map ι.op t) := by
    refine (ConcreteCategory.congr_hom
      ((cutCapMap U D p hp e₀ L marking paths i).hom.naturality ι.op) t).symm.trans ?_
    exact ConcreteCategory.congr_hom (congrArg (fun φ => φ.hom.app (op W))
      (restriction_map_cutCapMap U D p hp e₀ L marking paths i)) _
  let triv := cutSheetTrivialization (M := M) U D p hp e₀ paths i
  let u := marking.hom.hom.app (op ((TopCat.Sheaf.OpenRestriction.openImage O).obj W))
    (L.obj.map ι.op t)
  let a := triv.inv.hom.app (op W) u
  have hC : (cutSheetMap U D p hp e₀ L marking paths i).hom.app (op W) (L.obj.map ι.op t) =
      (cutSheetConstantMap U D (AddCommGrpCat.of M) i).hom.app (op W) a := rfl
  have hzW : D.face i z ∈ (TopCat.Sheaf.OpenRestriction.openImage U).obj
      ((TopCat.Sheaf.OpenRestriction.openImage O).obj W) := ⟨x, ⟨w, hw, rfl⟩, hzx.symm⟩
  let V₀ : Opens (TopCat.of CutDisc) :=
    (Opens.map (TopCat.ofHom (D.face i))).obj ((TopCat.Sheaf.OpenRestriction.openImage U).obj V)
  let V₁ : Opens (TopCat.of CutDisc) :=
    (Opens.map (TopCat.ofHom (D.face i))).obj ((TopCat.Sheaf.OpenRestriction.openImage U).obj
      ((TopCat.Sheaf.OpenRestriction.openImage O).obj W))
  let pt₀ : V₀ := ⟨z, ⟨x, hx, hzx.symm⟩⟩
  let pt₁ : V₁ := ⟨z, hzW⟩
  have h2 : TopCat.ConstantSheaf.sectionValue V₀
      ((cutCapMap U D p hp e₀ L marking paths i).hom.app (op V) t) pt₀ =
      TopCat.ConstantSheaf.sectionValue V₁
        ((cutSheetConstantMap U D (AddCommGrpCat.of M) i).hom.app (op W) a) pt₁ :=
    (TopCat.ConstantSheaf.sectionValue_restrict
      ((Opens.map (TopCat.ofHom (D.face i))).map ((TopCat.Sheaf.OpenRestriction.openImage U).map ι))
      ((cutCapMap U D p hp e₀ L marking paths i).hom.app (op V) t) pt₁).symm.trans
        (congrArg (fun b => TopCat.ConstantSheaf.sectionValue V₁ b pt₁) (hB.trans hC))
  have h3 := cutSheetConstantMap_value U D (AddCommGrpCat.of M) i W a w hw z hzx
  have h4 := (constantSheafRestrictionIsoOfSection_value (M := M) p hp O
    (cutSheetSection U D p hp e₀ paths i) (cutSheetSection_lifts U D p hp e₀ paths i) W a w hw).symm
  have hinv : triv.hom.hom.app (op W) a = u :=
    ConcreteCategory.congr_hom (congrArg (fun φ => φ.hom.app (op W)) triv.inv_hom_id) u
  have hnat : u = (PrincipalCoverLocalSystem.sheaf (M := M) p hp).obj.map ι.op
      (marking.hom.hom.app (op V) t) :=
    ConcreteCategory.congr_hom (marking.hom.hom.naturality ι.op) t
  refine h2.trans (h3.trans (h4.trans ?_))
  let ew : PrincipalCoverLocalSystem.LiftedOpen p ((TopCat.Sheaf.OpenRestriction.openImage O).obj W) :=
    ⟨cutSheetSection U D p hp e₀ paths i w, by
      rw [cutSheetSection_lifts U D p hp e₀ paths i]; exact ⟨w, hw, rfl⟩⟩
  have h5 := congrArg (fun b : (PrincipalCoverLocalSystem.sheaf (M := M) p hp).obj.obj
    (op ((TopCat.Sheaf.OpenRestriction.openImage O).obj W)) => b.val ew) (hinv.trans hnat)
  exact h5

/-- The value of the closed-face map at a cap point: the value of the section of `L` at the lift
chosen by the sheet section. -/
theorem cutDiscMap_value (i : Fin 2) (V : Opens (TopCat.of U)) (t : L.obj.obj (op V))
    (z : CutDisc) (x : U) (hx : x ∈ V) (hzx : D.face i z = x.1) :
    TopCat.ConstantSheaf.sectionValue
        ((Opens.map (TopCat.ofHom (D.face i))).obj ((TopCat.Sheaf.OpenRestriction.openImage U).obj V))
        ((cutDiscMap U D p hp e₀ L marking paths i).hom.app
          (op ((TopCat.Sheaf.OpenRestriction.openImage U).obj V)) ((extensionUnit U L).hom.app (op V) t))
        ⟨z, ⟨x, hx, hzx.symm⟩⟩ =
      (marking.hom.hom.app (op V) t).val ⟨cutSheetSection U D p hp e₀ paths i
        ⟨x, mem_cutSheetOpen_of_face U D i z x hzx⟩, by
          rw [cutSheetSection_lifts U D p hp e₀ paths i]; exact hx⟩ := by
  have hA : (cutDiscMap U D p hp e₀ L marking paths i).hom.app
      (op ((TopCat.Sheaf.OpenRestriction.openImage U).obj V)) ((extensionUnit U L).hom.app (op V) t) =
      (cutCapMap U D p hp e₀ L marking paths i).hom.app (op V) t :=
    ConcreteCategory.congr_hom (congrArg (fun φ => φ.hom.app (op V))
      (extensionUnit_comp_cutDiscMap U D p hp e₀ L marking paths i)) t
  refine (congrArg (fun b => TopCat.ConstantSheaf.sectionValue
    ((Opens.map (TopCat.ofHom (D.face i))).obj ((TopCat.Sheaf.OpenRestriction.openImage U).obj V)) b
      ⟨z, ⟨x, hx, hzx.symm⟩⟩) hA).trans ?_
  exact cutCapMap_value U D p hp e₀ L marking paths i V t z x hx hzx

/-- The closed-face map is natural for morphisms of marked local systems induced by an
equivariant coefficient homomorphism. -/
theorem cutDiscMap_natural (i : Fin 2)
    {N : Type} [AddCommGroup N] [DistribMulAction G N]
    (L' : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U))
    (marking' : L' ≅ PrincipalCoverLocalSystem.sheaf (M := N) p hp)
    (φ : M →+ N) (hφ : ∀ (g : G) (a : M), φ (g • a) = g • φ a)
    (f : L ⟶ L') (hmark : f ≫ marking'.hom = marking.hom ≫ principalCoefficientMap p hp φ hφ) :
    (TopCat.Sheaf.OpenRestriction.extension U).map f ≫ cutDiscMap U D p hp e₀ L' marking' paths i =
      cutDiscMap U D p hp e₀ L marking paths i ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom (D.face i))).map
          (cellConstantMap (TopCat.of CutDisc) (AddCommGrpCat.ofHom φ)) := by
  apply extension_hom_ext
  have hunit : extensionUnit U L ≫ (TopCat.Sheaf.OpenRestriction.restriction U).map
      ((TopCat.Sheaf.OpenRestriction.extension U).map f) = f ≫ extensionUnit U L' :=
    ((openExtensionAdjunction U).unit.naturality f).symm
  rw [Functor.map_comp, ← Category.assoc, hunit, Category.assoc,
    extensionUnit_comp_cutDiscMap, Functor.map_comp, ← Category.assoc,
    extensionUnit_comp_cutDiscMap]
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  obtain ⟨V⟩ := V
  apply ConcreteCategory.hom_ext
  intro t
  apply constantSection_ext
  rintro ⟨z, x, hx, hzx⟩
  have hzx' : D.face i z = x.1 := hzx.symm
  have h1 := cutCapMap_value U D p hp e₀ L' marking' paths i V (f.hom.app (op V) t) z x hx hzx'
  have h2 : marking'.hom.hom.app (op V) (f.hom.app (op V) t) =
      (principalCoefficientMap p hp φ hφ).hom.app (op V) (marking.hom.hom.app (op V) t) :=
    ConcreteCategory.congr_hom (congrArg (fun g => g.hom.app (op V)) hmark) t
  have h3 := cutCapMap_value U D p hp e₀ L marking paths i V t z x hx hzx'
  refine h1.trans ?_
  refine (congrArg (fun b : (PrincipalCoverLocalSystem.sheaf (M := N) p hp).obj.obj (op V) =>
    b.val ⟨cutSheetSection U D p hp e₀ paths i ⟨x, mem_cutSheetOpen_of_face U D i z x hzx'⟩, by
      rw [cutSheetSection_lifts U D p hp e₀ paths i]; exact hx⟩) h2).trans ?_
  refine (principalCoefficientMap_value p hp φ hφ V _ _).trans ?_
  refine Eq.trans ?_ (cellConstantMap_value (AddCommGrpCat.ofHom φ) _ _ _).symm
  exact congrArg φ h3.symm

/-- At a cap point the closed-face map is an isomorphism on stalks: through the stalk
identifications it is evaluation at the lift chosen by the sheet section. -/
theorem cutDiscMap_stalk_isIso (i : Fin 2) (z : CutDisc) (hz : D.face i z ∈ U) :
    IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (D.face i z)).map
      (cutDiscMap U D p hp e₀ L marking paths i).hom) := by
  let x : U := ⟨D.face i z, hz⟩
  let F := (TopCat.Sheaf.OpenRestriction.extension U).obj L
  let e := cutSheetSection U D p hp e₀ paths i ⟨x, mem_cutSheetOpen_of_face U D i z x rfl⟩
  have he : p e = x := cutSheetSection_lifts U D p hp e₀ paths i _
  let φ : L.presheaf.stalk x ⟶ F.presheaf.stalk (D.face i z) :=
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map (extensionUnit U L).hom ≫
      (TopCat.Sheaf.OpenRestriction.stalkIso U F x).inv
  let ψ : (cutDiscTarget U D (AddCommGrpCat.of M) i).presheaf.stalk (D.face i z) ⟶
      AddCommGrpCat.of M :=
    TopCat.Presheaf.stalkPushforward AddCommGrpCat.{0} (TopCat.ofHom (D.face i))
        (cellConstant (TopCat.of CutDisc) (AddCommGrpCat.of M)).obj z ≫
      (TopCat.ConstantSheaf.stalkIso (TopCat.of CutDisc) (AddCommGrpCat.of M) z).hom
  let T : (PrincipalCoverLocalSystem.sheaf (M := M) p hp).presheaf.stalk x ⟶ AddCommGrpCat.of M :=
    eqToHom (congrArg (PrincipalCoverLocalSystem.sheaf (M := M) p hp).presheaf.stalk he.symm) ≫
      PrincipalCoverLocalSystem.stalkEvaluation (M := M) p hp e
  have hφ : IsIso φ := by
    have h0 : IsIso (extensionUnit U L).hom := by
      have := extensionUnit_isIso U L
      exact (inferInstance : IsIso ((Sheaf.forget AddCommGrpCat.{0} (TopCat.of U)).map
        (extensionUnit U L)))
    have h1 : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map
        (extensionUnit U L).hom) := Functor.map_isIso _ _
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 (Iso.isIso_inv _)
  have hψ : IsIso ψ := by
    have h1 := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
      (C := AddCommGrpCat.{0}) (f := TopCat.ofHom (D.face i)) (D.face_closedEmbedding i).isInducing
      (cellConstant (TopCat.of CutDisc) (AddCommGrpCat.of M)).obj z
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 (Iso.isIso_hom _)
  have hT : IsIso T := IsIso.comp_isIso
  have hμ : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map marking.hom.hom) := by
    have h0 : IsIso marking.hom.hom :=
      (inferInstance : IsIso ((Sheaf.forget AddCommGrpCat.{0} (TopCat.of U)).map marking.hom))
    exact Functor.map_isIso _ _
  have key : φ ≫ (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (D.face i z)).map
      (cutDiscMap U D p hp e₀ L marking paths i).hom ≫ ψ =
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map marking.hom.hom ≫ T := by
    apply TopCat.Presheaf.stalk_hom_ext
    intro V hxV
    apply ConcreteCategory.hom_ext
    intro t
    let H := cutDiscTarget U D (AddCommGrpCat.of M) i
    let τ := cutDiscMap U D p hp e₀ L marking paths i
    let s₁ := (extensionUnit U L).hom.app (op V) t
    have hx' : D.face i z ∈ (TopCat.Sheaf.OpenRestriction.openImage U).obj V := ⟨x, hxV, rfl⟩
    have e1 : φ (L.presheaf.germ V x hxV t) =
        F.presheaf.germ ((TopCat.Sheaf.OpenRestriction.openImage U).obj V) (D.face i z) hx' s₁ := by
      change (TopCat.Sheaf.OpenRestriction.stalkIso U F x).inv
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map (extensionUnit U L).hom
          (L.presheaf.germ V x hxV t)) = _
      rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
      exact TopCat.Sheaf.OpenRestriction.stalkIso_inv_germ U F V x hxV s₁
    have e2 : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (D.face i z)).map τ.hom
        (F.presheaf.germ ((TopCat.Sheaf.OpenRestriction.openImage U).obj V) (D.face i z) hx' s₁) =
        H.presheaf.germ ((TopCat.Sheaf.OpenRestriction.openImage U).obj V) (D.face i z) hx'
          (τ.hom.app (op ((TopCat.Sheaf.OpenRestriction.openImage U).obj V)) s₁) :=
      TopCat.Presheaf.stalkFunctor_map_germ_apply _ _ _ τ.hom s₁
    have e3 : ψ (H.presheaf.germ ((TopCat.Sheaf.OpenRestriction.openImage U).obj V) (D.face i z) hx'
          (τ.hom.app (op ((TopCat.Sheaf.OpenRestriction.openImage U).obj V)) s₁)) =
        TopCat.ConstantSheaf.sectionValue
          ((Opens.map (TopCat.ofHom (D.face i))).obj ((TopCat.Sheaf.OpenRestriction.openImage U).obj V))
          (τ.hom.app (op ((TopCat.Sheaf.OpenRestriction.openImage U).obj V)) s₁) ⟨z, hx'⟩ := by
      change (TopCat.ConstantSheaf.stalkIso (TopCat.of CutDisc) (AddCommGrpCat.of M) z).hom
        (TopCat.Presheaf.stalkPushforward AddCommGrpCat.{0} (TopCat.ofHom (D.face i))
          (cellConstant (TopCat.of CutDisc) (AddCommGrpCat.of M)).obj z
          (H.presheaf.germ _ _ hx' _)) = _
      have g := ConcreteCategory.congr_hom (TopCat.Presheaf.stalkPushforward_germ AddCommGrpCat.{0}
        (TopCat.ofHom (D.face i)) (cellConstant (TopCat.of CutDisc) (AddCommGrpCat.of M)).obj
        ((TopCat.Sheaf.OpenRestriction.openImage U).obj V) z hx')
        (τ.hom.app (op ((TopCat.Sheaf.OpenRestriction.openImage U).obj V)) s₁)
      exact congrArg (TopCat.ConstantSheaf.stalkIso (TopCat.of CutDisc) (AddCommGrpCat.of M) z).hom g
    have e4 := cutDiscMap_value U D p hp e₀ L marking paths i V t z x hxV rfl
    have r1 : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map marking.hom.hom
        (L.presheaf.germ V x hxV t) = (PrincipalCoverLocalSystem.sheaf (M := M) p hp).presheaf.germ
          V x hxV (marking.hom.hom.app (op V) t) :=
      TopCat.Presheaf.stalkFunctor_map_germ_apply _ _ _ marking.hom.hom t
    have r2 : T ((PrincipalCoverLocalSystem.sheaf (M := M) p hp).presheaf.germ
          V x hxV (marking.hom.hom.app (op V) t)) =
        (marking.hom.hom.app (op V) t).val ⟨e, he ▸ hxV⟩ := by
      have g1 := germ_eqToHom (PrincipalCoverLocalSystem.sheaf (M := M) p hp).presheaf he.symm V hxV
        (marking.hom.hom.app (op V) t)
      exact (congrArg (PrincipalCoverLocalSystem.stalkEvaluation (M := M) p hp e) g1).trans
        (PrincipalCoverLocalSystem.stalkEvaluation_germ p hp e V _ _)
    change ψ ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (D.face i z)).map τ.hom
      (φ (L.presheaf.germ V x hxV t))) = T ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map
        marking.hom.hom (L.presheaf.germ V x hxV t))
    rw [e1, e2, e3, r1, r2]
    exact e4
  have hcomp : IsIso (φ ≫ (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (D.face i z)).map
      (cutDiscMap U D p hp e₀ L marking paths i).hom ≫ ψ) := by
    rw [key]; exact @IsIso.comp_isIso _ _ _ _ _ _ _ hμ hT
  have h2 : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (D.face i z)).map
      (cutDiscMap U D p hp e₀ L marking paths i).hom ≫ ψ) :=
    @IsIso.of_isIso_comp_left _ _ _ _ _ φ _ hφ hcomp
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ ψ hψ h2

/-- The face sheaf followed by the closed-face map lands in the pushed interior extension. -/
theorem faceProjection_condition (i : Fin 2) :
    ((faceEdgeSequence U D L).f ≫ cutDiscMap U D p hp e₀ L marking paths i) ≫
      (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom (D.face i))).map
        (closedComplementUnit cutDiscInterior (cellConstant (TopCat.of CutDisc) (AddCommGrpCat.of M))) =
      0 := by
  apply sheafHom_eq_zero_of_stalk
  intro y
  by_cases hy : y ∈ cutFaceOpen U D
  · obtain ⟨j, z, hz, rfl⟩ := (mem_cutFaceOpen_iff U D y).mp hy
    by_cases hji : j = i
    · subst hji
      exact (facePushforward_stalk_isZero U D j _ z
        (closedComplement_pushforward_stalk_inside cutDiscInterior _ z hz)).eq_of_tgt _ _
    · exact (pushforward_stalk_isZero_of_not_mem_range (TopCat.ofHom (D.face i))
        (D.face_closedEmbedding i) _ _ (face_interior_not_mem_range U D hji hz)).eq_of_tgt _ _
  · exact (openExtension_stalk_outside (cutFaceOpen U D) _ y hy).eq_of_src _ _

/-- The projection of the face sheaf to the face cell `i`: the closed-face map restricted to the
face sheaf, through the pushed interior extension. -/
def faceProjection (i : Fin 2) : faceSheaf U D L ⟶ faceCellSheaf U D (AddCommGrpCat.of M) i :=
  (cutDiscPushed_shortExact U D (AddCommGrpCat.of M) i).fIsKernel.lift
    (KernelFork.ofι _ (faceProjection_condition U D p hp e₀ L marking paths i))

theorem faceProjection_comm (i : Fin 2) :
    faceProjection U D p hp e₀ L marking paths i ≫
      (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom (D.face i))).map
        (openExtensionCounit cutDiscInterior (cellConstant (TopCat.of CutDisc) (AddCommGrpCat.of M))) =
      (faceEdgeSequence U D L).f ≫ cutDiscMap U D p hp e₀ L marking paths i :=
  (cutDiscPushed_shortExact U D (AddCommGrpCat.of M) i).fIsKernel.fac _ WalkingParallelPair.zero

/-- At an interior point of face `i` the face projection is an isomorphism on stalks. -/
theorem faceProjection_stalk_isIso (i : Fin 2) (z : CutDisc) (hz : z ∈ cutDiscInterior) :
    IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (D.face i z)).map
      (faceProjection U D p hp e₀ L marking paths i).hom) := by
  have h₁ := facePushforward_stalk_isIso U D i
    (openExtensionCounit cutDiscInterior (cellConstant (TopCat.of CutDisc) (AddCommGrpCat.of M))) z
    (openExtensionCounit_stalk_inside cutDiscInterior _ z hz)
  have h₂ := openExtensionCounit_stalk_inside (cutFaceOpen U D)
    ((TopCat.Sheaf.OpenRestriction.extension U).obj L) (D.face i z)
    ((face_mem_cutFaceOpen_iff U D i z).mpr hz)
  have h₃ := cutDiscMap_stalk_isIso U D p hp e₀ L marking paths i z (face_interior_mem U D i hz)
  let K := stalkAt (X := X) (D.face i z)
  have e : K.map (faceProjection U D p hp e₀ L marking paths i) ≫
      K.map ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom (D.face i))).map
        (openExtensionCounit cutDiscInterior
          (cellConstant (TopCat.of CutDisc) (AddCommGrpCat.of M)))) =
      K.map (faceEdgeSequence U D L).f ≫ K.map (cutDiscMap U D p hp e₀ L marking paths i) :=
    (K.map_comp _ _).symm.trans ((congrArg K.map
      (faceProjection_comm U D p hp e₀ L marking paths i)).trans (K.map_comp _ _))
  have hc : IsIso (K.map (faceProjection U D p hp e₀ L marking paths i) ≫
      K.map ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom (D.face i))).map
        (openExtensionCounit cutDiscInterior
          (cellConstant (TopCat.of CutDisc) (AddCommGrpCat.of M))))) := by
    rw [e]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h₂ h₃
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ h₁ hc

/-- The face projections identify the face sheaf with the sum of the two face cells: on an open
face the stalk is carried isomorphically to the corresponding cell, and off the open faces both
sides vanish. -/
theorem faceProjections_isIso :
    IsIso (biproduct.lift fun i => faceProjection U D p hp e₀ L marking paths i) := by
  have hst : ∀ y : X, IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map
      (biproduct.lift fun i => faceProjection U D p hp e₀ L marking paths i).hom) := by
    intro y
    by_cases hy : y ∈ cutFaceOpen U D
    · obtain ⟨i, z, hz, rfl⟩ := (mem_cutFaceOpen_iff U D y).mp hy
      have hz' : ∀ j, j ≠ i → IsZero ((stalkAt (D.face i z)).obj
          (faceCellSheaf U D (AddCommGrpCat.of M) j)) := fun j hj =>
        faceCellSheaf_stalk_isZero U D _ j _ fun z' _ h =>
          face_interior_not_mem_range U D (Ne.symm hj) hz ⟨z', h⟩
      have hπ := biproduct_stalk_π_isIso (fun j => faceCellSheaf U D (AddCommGrpCat.of M) j)
        (D.face i z) i hz'
      have e : (stalkAt (D.face i z)).map
          (biproduct.lift fun i => faceProjection U D p hp e₀ L marking paths i) ≫
          (stalkAt (D.face i z)).map (biproduct.π (fun j => faceCellSheaf U D (AddCommGrpCat.of M) j) i) =
          (stalkAt (D.face i z)).map (faceProjection U D p hp e₀ L marking paths i) :=
        ((stalkAt (D.face i z)).map_comp _ _).symm.trans
          (congrArg (stalkAt (D.face i z)).map (biproduct.lift_π _ i))
      have hc : IsIso ((stalkAt (D.face i z)).map
          (biproduct.lift fun i => faceProjection U D p hp e₀ L marking paths i) ≫
          (stalkAt (D.face i z)).map (biproduct.π (fun j => faceCellSheaf U D (AddCommGrpCat.of M) j) i)) := by
        rw [e]
        exact faceProjection_stalk_isIso U D p hp e₀ L marking paths i z hz
      exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hπ hc
    · have h₁ : IsZero ((stalkAt y).obj (faceSheaf U D L)) :=
        openExtension_stalk_outside (cutFaceOpen U D) _ y hy
      have h₂ : IsZero ((stalkAt y).obj
          (⨁ fun j => faceCellSheaf U D (AddCommGrpCat.of M) j)) :=
        biproduct_stalk_isZero _ y fun j => faceCellSheaf_stalk_isZero U D _ j y fun z hz h =>
          hy ((mem_cutFaceOpen_iff U D y).mpr ⟨j, z, hz, h⟩)
      exact isIso_of_source_target_iso_zero _ h₁.isoZero h₂.isoZero
  exact @TopCat.Presheaf.isIso_of_stalkFunctor_map_iso _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hst

/-- The face projections are natural for morphisms of marked local systems induced by an
equivariant coefficient homomorphism. -/
theorem faceProjection_natural (i : Fin 2)
    {N : Type} [AddCommGroup N] [DistribMulAction G N]
    (L' : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U))
    (marking' : L' ≅ PrincipalCoverLocalSystem.sheaf (M := N) p hp)
    (φ : M →+ N) (hφ : ∀ (g : G) (a : M), φ (g • a) = g • φ a)
    (f : L ⟶ L') (hmark : f ≫ marking'.hom = marking.hom ≫ principalCoefficientMap p hp φ hφ) :
    (faceEdgeSequenceMap U D f).τ₁ ≫ faceProjection U D p hp e₀ L' marking' paths i =
      faceProjection U D p hp e₀ L marking paths i ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom (D.face i))).map
          (cellInteriorMap cutDiscInterior (AddCommGrpCat.ofHom φ)) := by
  have hmono : Mono ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom (D.face i))).map
      (openExtensionCounit cutDiscInterior (cellConstant (TopCat.of CutDisc) (AddCommGrpCat.of N)))) :=
    (cutDiscPushed_shortExact U D (AddCommGrpCat.of N) i).mono_f
  apply (cancel_mono ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom (D.face i))).map
    (openExtensionCounit cutDiscInterior (cellConstant (TopCat.of CutDisc) (AddCommGrpCat.of N))))).mp
  have h1 := (faceEdgeSequenceMap U D f).comm₁₂
  have h2 := (closedComplementSequenceMap cutDiscInterior
    (cellConstantMap (TopCat.of CutDisc) (AddCommGrpCat.ofHom φ))).comm₁₂
  let P := TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom (D.face i))
  let c := openExtensionCounit cutDiscInterior (cellConstant (TopCat.of CutDisc) (AddCommGrpCat.of M))
  let c' := openExtensionCounit cutDiscInterior (cellConstant (TopCat.of CutDisc) (AddCommGrpCat.of N))
  let cφ := cellConstantMap (TopCat.of CutDisc) (AddCommGrpCat.ofHom φ)
  let cim := cellInteriorMap cutDiscInterior (AddCommGrpCat.ofHom φ)
  have h2' : cim ≫ c' = c ≫ cφ := h2
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg ((faceEdgeSequenceMap U D f).τ₁ ≫ ·)
    (faceProjection_comm U D p hp e₀ L' marking' paths i)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ cutDiscMap U D p hp e₀ L' marking' paths i) h1).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg ((faceEdgeSequence U D L).f ≫ ·)
    (cutDiscMap_natural U D p hp e₀ L marking paths i L' marking' φ hφ f hmark)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ P.map cφ) (faceProjection_comm U D p hp e₀ L marking paths i).symm).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (faceProjection U D p hp e₀ L marking paths i ≫ ·) (P.map_comp _ _).symm).trans ?_
  refine (congrArg (fun g => faceProjection U D p hp e₀ L marking paths i ≫ P.map g) h2'.symm).trans ?_
  exact (congrArg (faceProjection U D p hp e₀ L marking paths i ≫ ·) (P.map_comp _ _)).trans
    (Category.assoc _ _ _).symm

/-- The quotient of the closed-face map: the edge sheaf maps to the pushed closed complement
of the open triangle on face `i`. -/
def edgeDiscMap (i : Fin 2) :
    edgeSheaf U D L ⟶ (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom (D.face i))).obj
      (closedComplementSequence cutDiscInterior (cellConstant (TopCat.of CutDisc) (AddCommGrpCat.of M))).X₃ :=
  (CokernelCofork.IsColimit.desc' (faceEdgeSequence_shortExact U D L).gIsCokernel
    (cutDiscMap U D p hp e₀ L marking paths i ≫
      (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom (D.face i))).map
        (closedComplementUnit cutDiscInterior (cellConstant (TopCat.of CutDisc) (AddCommGrpCat.of M))))
    ((Category.assoc _ _ _).symm.trans (faceProjection_condition U D p hp e₀ L marking paths i))).1

theorem edgeDiscMap_comm (i : Fin 2) :
    (faceEdgeSequence U D L).g ≫ edgeDiscMap U D p hp e₀ L marking paths i =
      cutDiscMap U D p hp e₀ L marking paths i ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom (D.face i))).map
          (closedComplementUnit cutDiscInterior (cellConstant (TopCat.of CutDisc) (AddCommGrpCat.of M))) :=
  (CokernelCofork.IsColimit.desc' (faceEdgeSequence_shortExact U D L).gIsCokernel
    (cutDiscMap U D p hp e₀ L marking paths i ≫
      (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom (D.face i))).map
        (closedComplementUnit cutDiscInterior (cellConstant (TopCat.of CutDisc) (AddCommGrpCat.of M))))
    ((Category.assoc _ _ _).symm.trans (faceProjection_condition U D p hp e₀ L marking paths i))).2

/-- The edge sheaf vanishes at the deleted points and off the seam. -/
theorem edgeSheaf_stalk_isZero (y : X) (hy : y ∉ U ∨ y ∈ cutFaceOpen U D) :
    IsZero ((stalkAt y).obj (edgeSheaf U D L)) := by
  rcases hy with hy | hy
  · by_cases hW : y ∈ cutFaceOpen U D
    · exact closedComplement_pushforward_stalk_inside (cutFaceOpen U D) _ y hW
    · have hF := openExtension_stalk_outside U L y hy
      have hu := closedComplementUnit_stalk_outside (cutFaceOpen U D)
        ((TopCat.Sheaf.OpenRestriction.extension U).obj L) y hW
      exact hF.of_iso (@asIso _ _ _ _ _ hu).symm
  · exact closedComplement_pushforward_stalk_inside (cutFaceOpen U D) _ y hy

/-- At a point of the seam in `U` the edge map of face `i` is an isomorphism on stalks. -/
theorem edgeDiscMap_stalk_isIso (i : Fin 2) (z : CutDisc) (hz : z ∉ cutDiscInterior)
    (hzU : D.face i z ∈ U) :
    IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (D.face i z)).map
      (edgeDiscMap U D p hp e₀ L marking paths i).hom) := by
  let K := stalkAt (X := X) (D.face i z)
  have hW : D.face i z ∉ cutFaceOpen U D := fun h => hz ((face_mem_cutFaceOpen_iff U D i z).mp h)
  have h₁ : IsIso (K.map (faceEdgeSequence U D L).g) :=
    closedComplementUnit_stalk_outside (cutFaceOpen U D) _ _ hW
  have h₂ : IsIso (K.map (cutDiscMap U D p hp e₀ L marking paths i)) :=
    cutDiscMap_stalk_isIso U D p hp e₀ L marking paths i z hzU
  have h₃ : IsIso (K.map ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom (D.face i))).map
      (closedComplementUnit cutDiscInterior (cellConstant (TopCat.of CutDisc) (AddCommGrpCat.of M))))) :=
    pushforward_stalk_isIso_of_isInducing (TopCat.ofHom (D.face i)) (D.face_closedEmbedding i).isInducing
      _ z (closedComplementUnit_stalk_outside cutDiscInterior _ z hz)
  have e : K.map (faceEdgeSequence U D L).g ≫ K.map (edgeDiscMap U D p hp e₀ L marking paths i) =
      K.map (cutDiscMap U D p hp e₀ L marking paths i) ≫
        K.map ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom (D.face i))).map
          (closedComplementUnit cutDiscInterior (cellConstant (TopCat.of CutDisc) (AddCommGrpCat.of M)))) :=
    (K.map_comp _ _).symm.trans ((congrArg K.map
      (edgeDiscMap_comm U D p hp e₀ L marking paths i)).trans (K.map_comp _ _))
  have hc : IsIso (K.map (faceEdgeSequence U D L).g ≫
      K.map (edgeDiscMap U D p hp e₀ L marking paths i)) := by
    rw [e]; exact @IsIso.comp_isIso _ _ _ _ _ _ _ h₂ h₃
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ h₁ hc

/-- The edge map of the second face, read on the seam: the pushed closed complement of the
triangle is the pushforward of the constant perimeter sheaf. -/
def seamMap :
    edgeSheaf U D L ⟶ (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom D.seam)).obj
      (cellConstant (TopCat.of CutCircle) (AddCommGrpCat.of M)) :=
  edgeDiscMap U D p hp e₀ L marking paths 1 ≫
    (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom (D.face 1))).map
      (discBoundaryMap (AddCommGrpCat.of M)) ≫
    eqToHom (congrArg (fun k => (TopCat.Sheaf.pushforward AddCommGrpCat.{0} k).obj
      (cellConstant (TopCat.of CutCircle) (AddCommGrpCat.of M))) (face_one_boundary_hom U D))

theorem seamMap_condition :
    seamMap U D p hp e₀ L marking paths ≫
      (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom D.seam)).map
        (circleVertexUnit (AddCommGrpCat.of M)) = 0 := by
  apply sheafHom_eq_zero_of_stalk
  intro y
  by_cases hW : y ∈ cutFaceOpen U D
  · exact (edgeSheaf_stalk_isZero U D L y (Or.inr hW)).eq_of_src _ _
  · obtain ⟨c, rfl⟩ := mem_range_seam_of_not_mem_cutFaceOpen U D y hW
    rcases seam_vertex_or_edge U D c with ⟨hU, _⟩ | ⟨_, e, he⟩
    · exact (edgeSheaf_stalk_isZero U D L _ (Or.inl hU)).eq_of_src _ _
    · exact (pushforward_stalk_isZero_of_image (TopCat.ofHom D.seam) D.seam_closedEmbedding _ c
        (circleVertexSheaf_stalk _ c ((mem_cutCircleOpenEdges_iff c).mpr ⟨e, he⟩))).eq_of_tgt _ _

/-- The lift of the seam map to the pushed sum of the arc sheaves. -/
def edgeLift :
    edgeSheaf U D L ⟶ (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom D.seam)).obj
      (circleArcs (AddCommGrpCat.of M)) :=
  (seamCircleSequence_shortExact U D (AddCommGrpCat.of M)).fIsKernel.lift
    (KernelFork.ofι _ (seamMap_condition U D p hp e₀ L marking paths))

theorem edgeLift_comm :
    edgeLift U D p hp e₀ L marking paths ≫
      (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom D.seam)).map
        (circleArcMap (AddCommGrpCat.of M)) = seamMap U D p hp e₀ L marking paths :=
  (seamCircleSequence_shortExact U D (AddCommGrpCat.of M)).fIsKernel.fac _ WalkingParallelPair.zero

/-- The lift identifies the edge sheaf with the pushed sum of the arc sheaves. -/
theorem edgeLift_isIso : IsIso (edgeLift U D p hp e₀ L marking paths) := by
  have hst : ∀ y : X, IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map
      (edgeLift U D p hp e₀ L marking paths).hom) := by
    intro y
    by_cases hW : y ∈ cutFaceOpen U D
    · have h₂ : IsZero ((stalkAt y).obj ((TopCat.Sheaf.pushforward AddCommGrpCat.{0}
          (TopCat.ofHom D.seam)).obj (circleArcs (AddCommGrpCat.of M)))) :=
        pushforward_stalk_isZero_of_not_mem_range (TopCat.ofHom D.seam) D.seam_closedEmbedding _ y
          (by rintro ⟨c, rfl⟩; exact seam_not_mem_cutFaceOpen U D c hW)
      exact isIso_of_source_target_iso_zero _ (edgeSheaf_stalk_isZero U D L y (Or.inr hW)).isoZero
        h₂.isoZero
    · obtain ⟨c, rfl⟩ := mem_range_seam_of_not_mem_cutFaceOpen U D y hW
      rcases seam_vertex_or_edge U D c with ⟨hU, hc⟩ | ⟨hU, e, he⟩
      · exact isIso_of_source_target_iso_zero _ (edgeSheaf_stalk_isZero U D L _ (Or.inl hU)).isoZero
          (pushforward_stalk_isZero_of_image (TopCat.ofHom D.seam) D.seam_closedEmbedding _ c
            (circleArcs_stalk_isZero _ c hc)).isoZero
      · have hpt : D.face 1 (cutBoundaryInclusion c) = D.seam c := by
          rw [D.face_boundary]; rfl
        have hz : cutBoundaryInclusion c ∉ cutDiscInterior := fun h =>
          cutDiscInterior_not_mem_range _ h ⟨c, rfl⟩
        have hzU : D.face 1 (cutBoundaryInclusion c) ∈ U := hpt ▸ hU
        let K := stalkAt (X := X) (D.seam c)
        have hc₁ : IsIso (K.map ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom D.seam)).map
            (circleArcMap (AddCommGrpCat.of M)))) :=
          pushforward_stalk_isIso_of_isInducing (TopCat.ofHom D.seam) D.seam_closedEmbedding.isInducing
            _ c (circleArcMap_stalk_isIso _ c e he)
        have hd : IsIso (K.map (edgeDiscMap U D p hp e₀ L marking paths 1)) := by
          change IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (D.seam c)).map _)
          rw [← hpt]
          exact edgeDiscMap_stalk_isIso U D p hp e₀ L marking paths 1 _ hz hzU
        have hb : IsIso (K.map ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom (D.face 1))).map
            (discBoundaryMap (AddCommGrpCat.of M)))) := by
          have := discBoundaryMap_isIso (AddCommGrpCat.of M)
          exact Functor.map_isIso _ _
        have hs : IsIso (K.map (seamMap U D p hp e₀ L marking paths)) := by
          change IsIso (K.map (_ ≫ _ ≫ _))
          rw [K.map_comp, K.map_comp]
          exact @IsIso.comp_isIso _ _ _ _ _ _ _ hd (@IsIso.comp_isIso _ _ _ _ _ _ _ hb
            (Iso.isIso_hom (K.mapIso (eqToIso (congrArg (fun k =>
              (TopCat.Sheaf.pushforward AddCommGrpCat.{0} k).obj
                (cellConstant (TopCat.of CutCircle) (AddCommGrpCat.of M))) (face_one_boundary_hom U D))))))
        have e : K.map (edgeLift U D p hp e₀ L marking paths) ≫
            K.map ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom D.seam)).map
              (circleArcMap (AddCommGrpCat.of M))) = K.map (seamMap U D p hp e₀ L marking paths) :=
          (K.map_comp _ _).symm.trans (congrArg K.map (edgeLift_comm U D p hp e₀ L marking paths))
        have hc : IsIso (K.map (edgeLift U D p hp e₀ L marking paths) ≫
            K.map ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom D.seam)).map
              (circleArcMap (AddCommGrpCat.of M)))) := by
          rw [e]; exact hs
        exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hc₁ hc
  exact @TopCat.Presheaf.isIso_of_stalkFunctor_map_iso _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hst

/-- The edge maps are natural for morphisms of marked local systems induced by an equivariant
coefficient homomorphism. -/
theorem edgeDiscMap_natural (i : Fin 2)
    {N : Type} [AddCommGroup N] [DistribMulAction G N]
    (L' : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U))
    (marking' : L' ≅ PrincipalCoverLocalSystem.sheaf (M := N) p hp)
    (φ : M →+ N) (hφ : ∀ (g : G) (a : M), φ (g • a) = g • φ a)
    (f : L ⟶ L') (hmark : f ≫ marking'.hom = marking.hom ≫ principalCoefficientMap p hp φ hφ) :
    (faceEdgeSequenceMap U D f).τ₃ ≫ edgeDiscMap U D p hp e₀ L' marking' paths i =
      edgeDiscMap U D p hp e₀ L marking paths i ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom (D.face i))).map
          (discEndpointMap (AddCommGrpCat.ofHom φ)) := by
  have hepi := (faceEdgeSequence_shortExact U D L).epi_g
  apply (cancel_epi (faceEdgeSequence U D L).g).mp
  let P := TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom (D.face i))
  let uM := closedComplementUnit cutDiscInterior (cellConstant (TopCat.of CutDisc) (AddCommGrpCat.of M))
  let uN := closedComplementUnit cutDiscInterior (cellConstant (TopCat.of CutDisc) (AddCommGrpCat.of N))
  let cφ := cellConstantMap (TopCat.of CutDisc) (AddCommGrpCat.ofHom φ)
  have h1 := (faceEdgeSequenceMap U D f).comm₂₃
  have h2 : uM ≫ discEndpointMap (AddCommGrpCat.ofHom φ) = cφ ≫ uN :=
    (closedComplementSequenceMap cutDiscInterior cφ).comm₂₃.symm
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ edgeDiscMap U D p hp e₀ L' marking' paths i) h1.symm).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg ((TopCat.Sheaf.OpenRestriction.extension U).map f ≫ ·)
    (edgeDiscMap_comm U D p hp e₀ L' marking' paths i)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ P.map uN)
    (cutDiscMap_natural U D p hp e₀ L marking paths i L' marking' φ hφ f hmark)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (cutDiscMap U D p hp e₀ L marking paths i ≫ ·) (P.map_comp _ _).symm).trans ?_
  refine (congrArg (fun g => cutDiscMap U D p hp e₀ L marking paths i ≫ P.map g) h2.symm).trans ?_
  refine (congrArg (cutDiscMap U D p hp e₀ L marking paths i ≫ ·) (P.map_comp _ _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ P.map (discEndpointMap (AddCommGrpCat.ofHom φ)))
    (edgeDiscMap_comm U D p hp e₀ L marking paths i).symm).trans ?_
  exact Category.assoc _ _ _

/-- Pushforwards along equal maps commute with pushed morphisms through the transport. -/
theorem pushforward_map_eqToHom {A B : TopCat.{0}} {k k' : A ⟶ B} (h : k = k')
    {P Q : TopCat.Sheaf AddCommGrpCat.{0} A} (ψ : P ⟶ Q) :
    (TopCat.Sheaf.pushforward AddCommGrpCat.{0} k).map ψ ≫
        eqToHom (congrArg (fun k => (TopCat.Sheaf.pushforward AddCommGrpCat.{0} k).obj Q) h) =
      eqToHom (congrArg (fun k => (TopCat.Sheaf.pushforward AddCommGrpCat.{0} k).obj P) h) ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat.{0} k').map ψ := by
  subst h
  simp

/-- The seam map is natural for morphisms of marked local systems. -/
theorem seamMap_natural
    {N : Type} [AddCommGroup N] [DistribMulAction G N]
    (L' : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U))
    (marking' : L' ≅ PrincipalCoverLocalSystem.sheaf (M := N) p hp)
    (φ : M →+ N) (hφ : ∀ (g : G) (a : M), φ (g • a) = g • φ a)
    (f : L ⟶ L') (hmark : f ≫ marking'.hom = marking.hom ≫ principalCoefficientMap p hp φ hφ) :
    (faceEdgeSequenceMap U D f).τ₃ ≫ seamMap U D p hp e₀ L' marking' paths =
      seamMap U D p hp e₀ L marking paths ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom D.seam)).map
          (cellConstantMap (TopCat.of CutCircle) (AddCommGrpCat.ofHom φ)) := by
  let P := TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom (D.face 1))
  have hb := discBoundaryMap_natural (AddCommGrpCat.ofHom φ)
  have he := pushforward_map_eqToHom (face_one_boundary_hom U D)
    (cellConstantMap (TopCat.of CutCircle) (AddCommGrpCat.ofHom φ))
  change (faceEdgeSequenceMap U D f).τ₃ ≫ (edgeDiscMap U D p hp e₀ L' marking' paths 1 ≫
      P.map (discBoundaryMap (AddCommGrpCat.of N)) ≫ eqToHom _) =
    (edgeDiscMap U D p hp e₀ L marking paths 1 ≫ P.map (discBoundaryMap (AddCommGrpCat.of M)) ≫
      eqToHom _) ≫ _
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ P.map (discBoundaryMap (AddCommGrpCat.of N)) ≫ eqToHom _)
    (edgeDiscMap_natural U D p hp e₀ L marking paths 1 L' marking' φ hφ f hmark)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (edgeDiscMap U D p hp e₀ L marking paths 1 ≫ ·)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ eqToHom _)
      ((P.map_comp _ _).symm.trans ((congrArg P.map hb).trans (P.map_comp _ _)))).trans
        ((Category.assoc _ _ _).trans (congrArg (P.map (discBoundaryMap (AddCommGrpCat.of M)) ≫ ·)
          he))))).trans ?_
  rfl

/-- The lift of the seam map is natural for morphisms of marked local systems. -/
theorem edgeLift_natural
    {N : Type} [AddCommGroup N] [DistribMulAction G N]
    (L' : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U))
    (marking' : L' ≅ PrincipalCoverLocalSystem.sheaf (M := N) p hp)
    (φ : M →+ N) (hφ : ∀ (g : G) (a : M), φ (g • a) = g • φ a)
    (f : L ⟶ L') (hmark : f ≫ marking'.hom = marking.hom ≫ principalCoefficientMap p hp φ hφ) :
    (faceEdgeSequenceMap U D f).τ₃ ≫ edgeLift U D p hp e₀ L' marking' paths =
      edgeLift U D p hp e₀ L marking paths ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom D.seam)).map
          (circleArcsMap (AddCommGrpCat.ofHom φ)) := by
  let P := TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom D.seam)
  have hmono : Mono (P.map (circleArcMap (AddCommGrpCat.of N))) :=
    (seamCircleSequence_shortExact U D (AddCommGrpCat.of N)).mono_f
  apply (cancel_mono (P.map (circleArcMap (AddCommGrpCat.of N)))).mp
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg ((faceEdgeSequenceMap U D f).τ₃ ≫ ·)
    (edgeLift_comm U D p hp e₀ L' marking' paths)).trans ?_
  refine (seamMap_natural U D p hp e₀ L marking paths L' marking' φ hφ f hmark).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (edgeLift U D p hp e₀ L marking paths ≫ ·) (P.map_comp _ _))
  refine Eq.trans ?_ (congrArg (fun g => edgeLift U D p hp e₀ L marking paths ≫ P.map g)
    (circleArcsMap_comp (AddCommGrpCat.ofHom φ)).symm)
  refine Eq.trans ?_ (congrArg (edgeLift U D p hp e₀ L marking paths ≫ ·) (P.map_comp _ _).symm)
  refine Eq.trans ?_ (Category.assoc _ _ _)
  exact congrArg (· ≫ P.map (cellConstantMap (TopCat.of CutCircle) (AddCommGrpCat.ofHom φ)))
    (edgeLift_comm U D p hp e₀ L marking paths).symm

end DiscMap

/-! ## The face sheaf as a sum of face cells -/

/-- The face sheaf is the sum of the two face cells: the inverse of the two face projections. -/
def faceSheafIso {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
    {M : Type} [AddCommGroup M] [DistribMulAction G M]
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U))
    (marking : L ≅ PrincipalCoverLocalSystem.sheaf (M := M) p hp)
    (paths : ∀ i : Fin 2, Path (p e₀) (D.faceCentre U i)) :
    (∐ fun i : Fin 2 => faceCellSheaf U D (AddCommGrpCat.of M) i) ≅ faceSheaf U D L :=
  (biproduct.isoCoproduct _).symm ≪≫
    (@asIso _ _ _ _ (biproduct.lift fun i => faceProjection U D p hp e₀ L marking paths i)
      (faceProjections_isIso U D p hp e₀ L marking paths)).symm

/-- A face cell, included in the face sheaf and projected to a face cell, is the inclusion and
projection of the sum. -/
theorem faceSheafIso_comp_faceProjection {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
    {M : Type} [AddCommGroup M] [DistribMulAction G M]
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U))
    (marking : L ≅ PrincipalCoverLocalSystem.sheaf (M := M) p hp)
    (paths : ∀ i : Fin 2, Path (p e₀) (D.faceCentre U i)) (i j : Fin 2) :
    (Sigma.ι (fun k : Fin 2 => faceCellSheaf U D (AddCommGrpCat.of M) k) i ≫
      (faceSheafIso U D p hp e₀ L marking paths).hom) ≫ faceProjection U D p hp e₀ L marking paths j =
      biproduct.ι (fun k : Fin 2 => faceCellSheaf U D (AddCommGrpCat.of M) k) i ≫
        biproduct.π (fun k : Fin 2 => faceCellSheaf U D (AddCommGrpCat.of M) k) j := by
  have := faceProjections_isIso U D p hp e₀ L marking paths
  rw [← biproduct.lift_π (fun k => faceProjection U D p hp e₀ L marking paths k) j]
  simp only [faceSheafIso, Iso.trans_hom, Iso.symm_hom, asIso_inv, Category.assoc,
    IsIso.inv_hom_id_assoc, biproduct.isoCoproduct_inv, Sigma.ι_desc_assoc]


/-- The disc coordinate inverts the disc coefficient class naturally in the coefficients. -/
theorem discInteriorCohomology_natural {M N : AddCommGrpCat.{0}} (f : M ⟶ N)
    (y : CategoryTheory.Sheaf.H.{0} (cellInteriorExtension cutDiscInterior M) 2) :
    discInteriorCohomology N (CategoryTheory.Sheaf.H.map (cellInteriorMap cutDiscInterior f) 2 y) =
      f (discInteriorCohomology M y) := by
  have hy : discCoefficientClass M (discInteriorCohomology M y) = y :=
    (AddEquiv.ofBijective (discCoefficientClass M) (discCoefficientClass_bijective M)).apply_symm_apply y
  refine (congrArg (fun y' => discInteriorCohomology N
    (CategoryTheory.Sheaf.H.map (cellInteriorMap cutDiscInterior f) 2 y')) hy.symm).trans ?_
  exact (congrArg (discInteriorCohomology N) (discCoefficientClass_natural f _)).trans
    (discInteriorCohomology_class N _)

/-- The face sheaf as the sum of the face cells, through the face projections. -/
def faceProjectionsIso {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
    {M : Type} [AddCommGroup M] [DistribMulAction G M]
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U))
    (marking : L ≅ PrincipalCoverLocalSystem.sheaf (M := M) p hp)
    (paths : ∀ i : Fin 2, Path (p e₀) (D.faceCentre U i)) :
    faceSheaf U D L ≅ ⨁ fun i : Fin 2 => faceCellSheaf U D (AddCommGrpCat.of M) i :=
  @asIso _ _ _ _ (biproduct.lift fun i => faceProjection U D p hp e₀ L marking paths i)
    (faceProjections_isIso U D p hp e₀ L marking paths)

/-- The face projections are the components of the face isomorphism. -/
theorem faceProjectionsIso_hom_π {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
    {M : Type} [AddCommGroup M] [DistribMulAction G M]
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U))
    (marking : L ≅ PrincipalCoverLocalSystem.sheaf (M := M) p hp)
    (paths : ∀ i : Fin 2, Path (p e₀) (D.faceCentre U i)) (i : Fin 2) :
    (faceProjectionsIso U D p hp e₀ L marking paths).hom ≫
      biproduct.π (fun j : Fin 2 => faceCellSheaf U D (AddCommGrpCat.of M) j) i =
      faceProjection U D p hp e₀ L marking paths i :=
  biproduct.lift_π _ i

/-- The face coordinates of the sum of the face cells. -/
def faceCellsCohomology (M : Type) [AddCommGroup M] {X : TopCat.{0}} (U : Opens X)
    (D : ThreePunctureCut X U) :
    CategoryTheory.Sheaf.H.{0} (show TopCat.Sheaf AddCommGrpCat.{0} X from
      ⨁ fun i : Fin 2 => faceCellSheaf U D (AddCommGrpCat.of M) i) 2 ≃+ (Fin 2 → M) :=
  (biproductCohomologyEquiv (fun i : Fin 2 => faceCellSheaf U D (AddCommGrpCat.of M) i) 2).trans
    (AddEquiv.piCongrRight fun i =>
      (faceCellCohomology U D (AddCommGrpCat.of M) i).trans (discInteriorCohomology (AddCommGrpCat.of M)))

/-- The second cohomology of the face sheaf: the disc coordinates of its two face
projections. -/
def faceCohomology {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
    {M : Type} [AddCommGroup M] [DistribMulAction G M]
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U))
    (marking : L ≅ PrincipalCoverLocalSystem.sheaf (M := M) p hp)
    (paths : ∀ i : Fin 2, Path (p e₀) (D.faceCentre U i)) :
    CategoryTheory.Sheaf.H.{0} (faceSheaf U D L) 2 ≃+ (Fin 2 → M) :=
  (cohomologyIsoEquiv (faceProjectionsIso U D p hp e₀ L marking paths) 2).trans
    (faceCellsCohomology M U D)

/-- The coordinates of the face cohomology are the disc coordinates of the face projections. -/
theorem faceCohomology_apply {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
    {M : Type} [AddCommGroup M] [DistribMulAction G M]
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U))
    (marking : L ≅ PrincipalCoverLocalSystem.sheaf (M := M) p hp)
    (paths : ∀ i : Fin 2, Path (p e₀) (D.faceCentre U i))
    (z : CategoryTheory.Sheaf.H.{0} (faceSheaf U D L) 2) (i : Fin 2) :
    faceCohomology U D p hp e₀ L marking paths z i =
      discInteriorCohomology (AddCommGrpCat.of M) (faceCellCohomology U D (AddCommGrpCat.of M) i
        (CategoryTheory.Sheaf.H.map (faceProjection U D p hp e₀ L marking paths i) 2 z)) := by
  have h : CategoryTheory.Sheaf.H.map
      (biproduct.π (fun j : Fin 2 => faceCellSheaf U D (AddCommGrpCat.of M) j) i) 2
      (CategoryTheory.Sheaf.H.map (faceProjectionsIso U D p hp e₀ L marking paths).hom 2 z) =
      CategoryTheory.Sheaf.H.map (faceProjection U D p hp e₀ L marking paths i) 2 z :=
    (cohomologyMap_comp _ _ 2 z).symm.trans
      (congrArg (fun φ => CategoryTheory.Sheaf.H.map φ 2 z)
        (faceProjectionsIso_hom_π U D p hp e₀ L marking paths i))
  exact congrArg (fun y => discInteriorCohomology (AddCommGrpCat.of M)
    (faceCellCohomology U D (AddCommGrpCat.of M) i y)) h

/-- The inclusion of face cell `i` into the extension by zero, through the face sheaf. -/
def faceCellToExtension {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
    {M : Type} [AddCommGroup M] [DistribMulAction G M]
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U))
    (marking : L ≅ PrincipalCoverLocalSystem.sheaf (M := M) p hp)
    (paths : ∀ i : Fin 2, Path (p e₀) (D.faceCentre U i)) (i : Fin 2) :
    faceCellSheaf U D (AddCommGrpCat.of M) i ⟶ (TopCat.Sheaf.OpenRestriction.extension U).obj L :=
  (Sigma.ι (fun j : Fin 2 => faceCellSheaf U D (AddCommGrpCat.of M) j) i) ≫
    (faceSheafIso U D p hp e₀ L marking paths).hom ≫ (faceEdgeSequence U D L).f

/-- The oriented disc class of face cell `i` has face coordinates `single i m`. -/
theorem faceCohomology_single {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
    {M : Type} [AddCommGroup M] [DistribMulAction G M]
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U))
    (marking : L ≅ PrincipalCoverLocalSystem.sheaf (M := M) p hp)
    (paths : ∀ i : Fin 2, Path (p e₀) (D.faceCentre U i)) (i : Fin 2) (m : M) :
    CategoryTheory.Sheaf.H.map
      (Sigma.ι (fun j : Fin 2 => faceCellSheaf U D (AddCommGrpCat.of M) j) i ≫
        (faceSheafIso U D p hp e₀ L marking paths).hom) 2
      ((faceCellCohomology U D (AddCommGrpCat.of M) i).symm
        (discCoefficientClass (AddCommGrpCat.of M) m)) =
      (faceCohomology U D p hp e₀ L marking paths).symm (Pi.single i m) := by
  apply (faceCohomology U D p hp e₀ L marking paths).injective
  rw [AddEquiv.apply_symm_apply]
  funext j
  let A := fun k : Fin 2 => faceCellSheaf U D (AddCommGrpCat.of M) k
  let w := (faceCellCohomology U D (AddCommGrpCat.of M) i).symm
    (discCoefficientClass (AddCommGrpCat.of M) m)
  have h : CategoryTheory.Sheaf.H.map (faceProjection U D p hp e₀ L marking paths j) 2
      (CategoryTheory.Sheaf.H.map (Sigma.ι A i ≫ (faceSheafIso U D p hp e₀ L marking paths).hom) 2 w) =
      CategoryTheory.Sheaf.H.map (biproduct.π A j) 2 (CategoryTheory.Sheaf.H.map (biproduct.ι A i) 2 w) :=
    (cohomologyMap_comp _ _ 2 w).symm.trans ((congrArg (fun φ => CategoryTheory.Sheaf.H.map φ 2 w)
      (faceSheafIso_comp_faceProjection U D p hp e₀ L marking paths i j)).trans
        (cohomologyMap_comp _ _ 2 w))
  refine (faceCohomology_apply U D p hp e₀ L marking paths _ j).trans ?_
  refine (congrArg (fun y => discInteriorCohomology (AddCommGrpCat.of M)
    (faceCellCohomology U D (AddCommGrpCat.of M) j y)) h).trans ?_
  by_cases hji : j = i
  · subst hji
    refine (congrArg (fun y => discInteriorCohomology (AddCommGrpCat.of M)
      (faceCellCohomology U D (AddCommGrpCat.of M) j y)) (cohomologyMap_ι_π_self A j 2 w)).trans ?_
    refine (congrArg (discInteriorCohomology (AddCommGrpCat.of M))
      ((faceCellCohomology U D (AddCommGrpCat.of M) j).apply_symm_apply _)).trans ?_
    have e1 : discInteriorCohomology (AddCommGrpCat.of M)
        (discCoefficientClass (AddCommGrpCat.of M) m) = m := discInteriorCohomology_class (AddCommGrpCat.of M) m
    have e2 : (Pi.single j m : Fin 2 → M) j = m := Pi.single_eq_same (M := fun _ : Fin 2 => M) j m
    exact e1.trans e2.symm
  · refine (congrArg (fun y => discInteriorCohomology (AddCommGrpCat.of M)
      (faceCellCohomology U D (AddCommGrpCat.of M) j y))
        (cohomologyMap_ι_π_ne A (Ne.symm hji) 2 w)).trans ?_
    refine (congrArg (discInteriorCohomology (AddCommGrpCat.of M))
      (map_zero (faceCellCohomology U D (AddCommGrpCat.of M) j))).trans ?_
    exact (map_zero _).trans (Pi.single_eq_of_ne (M := fun _ : Fin 2 => M) hji m).symm

/-- The face cohomology is natural for morphisms of marked local systems induced by an
equivariant coefficient homomorphism. -/
theorem faceCohomology_natural {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
    (paths : ∀ i : Fin 2, Path (p e₀) (D.faceCentre U i))
    {M N : Type} [AddCommGroup M] [AddCommGroup N] [DistribMulAction G M] [DistribMulAction G N]
    (L L' : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U))
    (marking : L ≅ PrincipalCoverLocalSystem.sheaf (M := M) p hp)
    (marking' : L' ≅ PrincipalCoverLocalSystem.sheaf (M := N) p hp)
    (φ : M →+ N) (hφ : ∀ (g : G) (a : M), φ (g • a) = g • φ a)
    (f : L ⟶ L') (hmark : f ≫ marking'.hom = marking.hom ≫ principalCoefficientMap p hp φ hφ)
    (z : CategoryTheory.Sheaf.H.{0} (faceSheaf U D L) 2) :
    faceCohomology U D p hp e₀ L' marking' paths
      (CategoryTheory.Sheaf.H.map (faceEdgeSequenceMap U D f).τ₁ 2 z) =
        fun i : Fin 2 => φ (faceCohomology U D p hp e₀ L marking paths z i) := by
  funext i
  have h1 : CategoryTheory.Sheaf.H.map (faceProjection U D p hp e₀ L' marking' paths i) 2
      (CategoryTheory.Sheaf.H.map (faceEdgeSequenceMap U D f).τ₁ 2 z) =
      CategoryTheory.Sheaf.H.map ((TopCat.Sheaf.pushforward AddCommGrpCat.{0}
        (TopCat.ofHom (D.face i))).map (cellInteriorMap cutDiscInterior (AddCommGrpCat.ofHom φ))) 2
        (CategoryTheory.Sheaf.H.map (faceProjection U D p hp e₀ L marking paths i) 2 z) :=
    (cohomologyMap_comp _ _ 2 z).symm.trans ((congrArg (fun φ => CategoryTheory.Sheaf.H.map φ 2 z)
      (faceProjection_natural U D p hp e₀ L marking paths i L' marking' φ hφ f hmark)).trans
        (cohomologyMap_comp _ _ 2 z))
  refine (faceCohomology_apply U D p hp e₀ L' marking' paths _ i).trans ?_
  refine (congrArg (fun y => discInteriorCohomology (AddCommGrpCat.of N)
    (faceCellCohomology U D (AddCommGrpCat.of N) i y)) h1).trans ?_
  refine (congrArg (discInteriorCohomology (AddCommGrpCat.of N))
    (TopCat.FiniteClosedPushforward.cohomologyEquiv_naturality (TopCat.ofHom (D.face i))
      (D.face_closedEmbedding i).isClosedMap
      (closedEmbedding_finite_fibres _ (D.face_closedEmbedding i))
      (cellInteriorMap cutDiscInterior (AddCommGrpCat.ofHom φ)) 2 _)).trans ?_
  refine (discInteriorCohomology_natural (AddCommGrpCat.ofHom φ) _).trans ?_
  exact congrArg φ (faceCohomology_apply U D p hp e₀ L marking paths z i).symm

/-- The edge sheaf is the sum of the three edge cells: the coefficient of arc `e` is read in the
first face, moved by the label of the arc into the second face, and the lift of the second
face's edge map is inverted. -/
def edgeSheafIso {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
    {M : Type} [AddCommGroup M] [DistribMulAction G M]
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U))
    (marking : L ≅ PrincipalCoverLocalSystem.sheaf (M := M) p hp)
    (paths : ∀ i : Fin 2, Path (p e₀) (D.faceCentre U i)) :
    (∐ fun e : Fin 3 => edgeCellSheaf U D (AddCommGrpCat.of M) e) ≅ edgeSheaf U D L :=
  letI := TopCat.Sheaf.pushforwardAdditive (TopCat.ofHom D.seam)
  (biproduct.isoCoproduct _).symm ≪≫
    biproduct.mapIso (fun e => edgeCellScale U D e (cutLabel U D p hp e₀ paths e)) ≪≫
    ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom D.seam)).mapBiproduct
      (fun e => arcInteriorSheaf e true (AddCommGrpCat.of M))).symm ≪≫
    (@asIso _ _ _ _ (edgeLift U D p hp e₀ L marking paths)
      (edgeLift_isIso U D p hp e₀ L marking paths)).symm

/-- The projection of the edge sheaf to edge cell `e`. -/
def edgeProjection {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
    {M : Type} [AddCommGroup M] [DistribMulAction G M]
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U))
    (marking : L ≅ PrincipalCoverLocalSystem.sheaf (M := M) p hp)
    (paths : ∀ i : Fin 2, Path (p e₀) (D.faceCentre U i)) (e : Fin 3) :
    edgeSheaf U D L ⟶ edgeCellSheaf U D (AddCommGrpCat.of M) e :=
  (edgeSheafIso U D p hp e₀ L marking paths).inv ≫ (biproduct.isoCoproduct _).inv ≫
    biproduct.π (fun e : Fin 3 => edgeCellSheaf U D (AddCommGrpCat.of M) e) e

/-- The first cohomology of the edge sheaf: the endpoint-difference coordinates of its three
edge projections. -/
def edgeCohomology {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
    {M : Type} [AddCommGroup M] [DistribMulAction G M]
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U))
    (marking : L ≅ PrincipalCoverLocalSystem.sheaf (M := M) p hp)
    (paths : ∀ i : Fin 2, Path (p e₀) (D.faceCentre U i)) :
    CategoryTheory.Sheaf.H.{0} (edgeSheaf U D L) 1 ≃+ (Fin 3 → M) :=
  (cohomologyIsoEquiv ((edgeSheafIso U D p hp e₀ L marking paths).symm ≪≫
      (biproduct.isoCoproduct _).symm) 1).trans
    ((biproductCohomologyEquiv (fun e : Fin 3 => edgeCellSheaf U D (AddCommGrpCat.of M) e) 1).trans
      (AddEquiv.piCongrRight fun e => edgeCellCohomology U D (AddCommGrpCat.of M) e))

/-- The edge sheaf has no second cohomology. -/
theorem edgeCohomology_two_vanishes {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
    {M : Type} [AddCommGroup M] [DistribMulAction G M]
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U))
    (marking : L ≅ PrincipalCoverLocalSystem.sheaf (M := M) p hp)
    (paths : ∀ i : Fin 2, Path (p e₀) (D.faceCentre U i)) :
    Subsingleton (CategoryTheory.Sheaf.H.{0} (edgeSheaf U D L) 2) := by
  have : ∀ e : Fin 3, Subsingleton (CategoryTheory.Sheaf.H.{0}
      (edgeCellSheaf U D (AddCommGrpCat.of M) e) 2) := fun e => edgeCell_two_vanishes U D _ e
  exact ((cohomologyIsoEquiv ((edgeSheafIso U D p hp e₀ L marking paths).symm ≪≫
      (biproduct.isoCoproduct _).symm) 2).trans
    (biproductCohomologyEquiv (fun e : Fin 3 => edgeCellSheaf U D (AddCommGrpCat.of M) e) 2)).injective.subsingleton

/-- The edge projection: the lift of the seam map, the arc component, and the inverse label. -/
theorem edgeProjection_eq {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
    {M : Type} [AddCommGroup M] [DistribMulAction G M]
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U))
    (marking : L ≅ PrincipalCoverLocalSystem.sheaf (M := M) p hp)
    (paths : ∀ i : Fin 2, Path (p e₀) (D.faceCentre U i)) (e : Fin 3) :
    edgeProjection U D p hp e₀ L marking paths e =
      edgeLift U D p hp e₀ L marking paths ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom D.seam)).map
          (circleArcπ (AddCommGrpCat.of M) e) ≫
        (edgeCellScale U D e (cutLabel U D p hp e₀ paths e)).inv := by
  let := TopCat.Sheaf.pushforwardAdditive (TopCat.ofHom D.seam)
  simp only [edgeProjection, edgeSheafIso, Iso.trans_inv, Iso.symm_inv,
    Category.assoc, Iso.hom_inv_id_assoc, biproduct.mapIso_inv, biproduct.map_π]
  change edgeLift U D p hp e₀ L marking paths ≫
    ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom D.seam)).mapBiproduct
      (fun e => arcInteriorSheaf e true (AddCommGrpCat.of M))).hom ≫
      biproduct.π (edgeCellSheaf U D (AddCommGrpCat.of M)) e ≫
        (edgeCellScale U D e (cutLabel U D p hp e₀ paths e)).inv = _
  rw [Functor.mapBiproduct_hom]
  exact congrArg (fun k => edgeLift U D p hp e₀ L marking paths ≫ k)
    (biproduct.lift_π_assoc (fun j => (TopCat.Sheaf.pushforward AddCommGrpCat.{0}
      (TopCat.ofHom D.seam)).map (biproduct.π (fun e => arcInteriorSheaf e true (AddCommGrpCat.of M)) j))
      e (edgeCellScale U D e (cutLabel U D p hp e₀ paths e)).inv)

/-- Scaling an edge cell by a deck element commutes with equivariant coefficient maps. -/
theorem edgeCellScale_natural {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    {G : Type} [Group G] {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [DistribMulAction G M] [DistribMulAction G N]
    (φ : M →+ N) (hφ : ∀ (g : G) (a : M), φ (g • a) = g • φ a) (e : Fin 3) (g : G) :
    (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom (D.arc U e))).map
        (cellInteriorMap cutIntervalInterior (AddCommGrpCat.ofHom φ)) ≫
      (edgeCellScale U D e g).inv =
      (edgeCellScale U D e g).inv ≫ (TopCat.Sheaf.pushforward AddCommGrpCat.{0}
        (TopCat.ofHom (D.arc U e))).map (cellInteriorMap cutIntervalInterior (AddCommGrpCat.ofHom φ)) := by
  have h : AddCommGrpCat.ofHom φ ≫ (DistribMulAction.toAddEquiv N g).toAddCommGrpIso.inv =
      (DistribMulAction.toAddEquiv M g).toAddCommGrpIso.inv ≫ AddCommGrpCat.ofHom φ := by
    ext m
    simp [hφ]
  let P := TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom (D.arc U e))
  let Ex := TopCat.Sheaf.OpenRestriction.extension cutIntervalInterior
  let R := TopCat.Sheaf.OpenRestriction.restriction cutIntervalInterior
  let C := constantSheaf (Opens.grothendieckTopology (TopCat.of CutInterval)) AddCommGrpCat.{0}
  have split : ∀ {A B Z : AddCommGrpCat.{0}} (a : A ⟶ B) (b : B ⟶ Z),
      P.map (Ex.map (R.map (C.map (a ≫ b)))) =
        P.map (Ex.map (R.map (C.map a))) ≫ P.map (Ex.map (R.map (C.map b))) := fun a b =>
    (congrArg (fun k => P.map (Ex.map (R.map k))) (C.map_comp a b)).trans
      ((congrArg (fun k => P.map (Ex.map k)) (R.map_comp _ _)).trans
        ((congrArg P.map (Ex.map_comp _ _)).trans (P.map_comp _ _)))
  exact (split _ _).symm.trans ((congrArg (fun k => P.map (Ex.map (R.map (C.map k)))) h).trans
    (split _ _))

/-- The coordinates of the edge cohomology are the endpoint-difference coordinates of the edge
projections. -/
theorem edgeCohomology_apply {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
    {M : Type} [AddCommGroup M] [DistribMulAction G M]
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U))
    (marking : L ≅ PrincipalCoverLocalSystem.sheaf (M := M) p hp)
    (paths : ∀ i : Fin 2, Path (p e₀) (D.faceCentre U i))
    (z : CategoryTheory.Sheaf.H.{0} (edgeSheaf U D L) 1) (e : Fin 3) :
    edgeCohomology U D p hp e₀ L marking paths z e =
      edgeCellCohomology U D (AddCommGrpCat.of M) e
        (CategoryTheory.Sheaf.H.map (edgeProjection U D p hp e₀ L marking paths e) 1 z) := by
  refine congrArg (edgeCellCohomology U D (AddCommGrpCat.of M) e) ?_
  exact (cohomologyMap_comp _ _ 1 z).symm.trans (congrArg (fun φ => CategoryTheory.Sheaf.H.map φ 1 z)
    (Category.assoc _ _ _))

/-- The endpoint-difference coordinate of an edge cell is natural in the coefficients. -/
theorem edgeCellCohomology_natural {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    {M N : AddCommGrpCat.{0}} (f : M ⟶ N) (e : Fin 3)
    (w : CategoryTheory.Sheaf.H.{0} (edgeCellSheaf U D M e) 1) :
    edgeCellCohomology U D N e (CategoryTheory.Sheaf.H.map
      ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom (D.arc U e))).map
        (cellInteriorMap cutIntervalInterior f)) 1 w) = f (edgeCellCohomology U D M e w) :=
  (congrArg (intervalInteriorCohomology N)
    (TopCat.FiniteClosedPushforward.cohomologyEquiv_naturality (TopCat.ofHom (D.arc U e))
      (arc_closedEmbedding U D e).isClosedMap
      (closedEmbedding_finite_fibres _ (arc_closedEmbedding U D e))
      (cellInteriorMap cutIntervalInterior f) 1 w)).trans (intervalInteriorCohomology_natural f _)

/-- The edge projections are natural for morphisms of marked local systems. -/
theorem edgeProjection_natural {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
    (paths : ∀ i : Fin 2, Path (p e₀) (D.faceCentre U i))
    {M N : Type} [AddCommGroup M] [AddCommGroup N] [DistribMulAction G M] [DistribMulAction G N]
    (L L' : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U))
    (marking : L ≅ PrincipalCoverLocalSystem.sheaf (M := M) p hp)
    (marking' : L' ≅ PrincipalCoverLocalSystem.sheaf (M := N) p hp)
    (φ : M →+ N) (hφ : ∀ (g : G) (a : M), φ (g • a) = g • φ a)
    (f : L ⟶ L') (hmark : f ≫ marking'.hom = marking.hom ≫ principalCoefficientMap p hp φ hφ)
    (e : Fin 3) :
    (faceEdgeSequenceMap U D f).τ₃ ≫ edgeProjection U D p hp e₀ L' marking' paths e =
      edgeProjection U D p hp e₀ L marking paths e ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom (D.arc U e))).map
          (cellInteriorMap cutIntervalInterior (AddCommGrpCat.ofHom φ)) := by
  let P := TopCat.Sheaf.pushforward AddCommGrpCat.{0} (TopCat.ofHom D.seam)
  rw [edgeProjection_eq, edgeProjection_eq]
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ P.map (circleArcπ (AddCommGrpCat.of N) e) ≫
    (edgeCellScale U D e (cutLabel U D p hp e₀ paths e)).inv)
    (edgeLift_natural U D p hp e₀ L marking paths L' marking' φ hφ f hmark)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (edgeLift U D p hp e₀ L marking paths ≫ ·)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (edgeCellScale U D e
      (cutLabel U D p hp e₀ paths e)).inv) ((P.map_comp _ _).symm.trans
        ((congrArg P.map (circleArcsMap_comp_circleArcπ (AddCommGrpCat.ofHom φ) e)).trans
          (P.map_comp _ _)))).trans (Category.assoc _ _ _)))).trans ?_
  refine (congrArg (fun k => edgeLift U D p hp e₀ L marking paths ≫
    P.map (circleArcπ (AddCommGrpCat.of M) e) ≫ k)
    (edgeCellScale_natural U D φ hφ e (cutLabel U D p hp e₀ paths e))).trans ?_
  rfl

/-- The edge cohomology is natural for morphisms of marked local systems induced by an
equivariant coefficient homomorphism. -/
theorem edgeCohomology_natural {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
    (paths : ∀ i : Fin 2, Path (p e₀) (D.faceCentre U i))
    {M N : Type} [AddCommGroup M] [AddCommGroup N] [DistribMulAction G M] [DistribMulAction G N]
    (L L' : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U))
    (marking : L ≅ PrincipalCoverLocalSystem.sheaf (M := M) p hp)
    (marking' : L' ≅ PrincipalCoverLocalSystem.sheaf (M := N) p hp)
    (φ : M →+ N) (hφ : ∀ (g : G) (a : M), φ (g • a) = g • φ a)
    (f : L ⟶ L') (hmark : f ≫ marking'.hom = marking.hom ≫ principalCoefficientMap p hp φ hφ)
    (z : CategoryTheory.Sheaf.H.{0} (edgeSheaf U D L) 1) :
    edgeCohomology U D p hp e₀ L' marking' paths
      (CategoryTheory.Sheaf.H.map (faceEdgeSequenceMap U D f).τ₃ 1 z) =
        fun i : Fin 3 => φ (edgeCohomology U D p hp e₀ L marking paths z i) := by
  funext i
  have h1 : CategoryTheory.Sheaf.H.map (edgeProjection U D p hp e₀ L' marking' paths i) 1
      (CategoryTheory.Sheaf.H.map (faceEdgeSequenceMap U D f).τ₃ 1 z) =
      CategoryTheory.Sheaf.H.map ((TopCat.Sheaf.pushforward AddCommGrpCat.{0}
        (TopCat.ofHom (D.arc U i))).map (cellInteriorMap cutIntervalInterior (AddCommGrpCat.ofHom φ))) 1
        (CategoryTheory.Sheaf.H.map (edgeProjection U D p hp e₀ L marking paths i) 1 z) :=
    (cohomologyMap_comp _ _ 1 z).symm.trans ((congrArg (fun φ => CategoryTheory.Sheaf.H.map φ 1 z)
      (edgeProjection_natural U D p hp e₀ paths L L' marking marking' φ hφ f hmark i)).trans
        (cohomologyMap_comp _ _ 1 z))
  refine (edgeCohomology_apply U D p hp e₀ L' marking' paths _ i).trans ?_
  refine (congrArg (edgeCellCohomology U D (AddCommGrpCat.of N) i) h1).trans ?_
  refine (edgeCellCohomology_natural U D (AddCommGrpCat.ofHom φ) i _).trans ?_
  exact congrArg φ (edgeCohomology_apply U D p hp e₀ L marking paths z i).symm

end TopCat.Sheaf.OrientedSurface
