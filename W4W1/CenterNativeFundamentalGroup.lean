/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import W4W1.CenterChargedAssembly
import Lib.AlgebraicTopology.FundamentalGroup.VanKampen.Surjectivity
import Lib.AlgebraicTopology.FundamentalGroup.HomotopyEquiv
import Center.Proof.AlgebraicTopology.FundamentalGroup.VanKampen.FiniteStarCharacter
import Lib.Topology.Homotopy.ConvexContraction
import Shared.Proof.Algebra.Group.LatticeImageCollapse
import Lib.Algebra.Group.DeterminingFamily
import Center.Proof.Algebra.Group.ResidualRelations

/-!
# Native local filling and regular-piece fundamental-group surjectivity

The actual zero-framed overlap source maps onto the fundamental group of its
local filling. Elliptic sources use the retained punctured-piece covering
calculation; the cusp uses a small nonzero fibre and its literal factorization
through the native source. Native overlap connectedness transports the cusp
basepoint. This is the local step, not native global simple connectivity.
The actual chart squares carry this local result into the native open cover.
Successive van Kampen surjections, transported to each regular basepoint,
show that the actual regular-piece inclusion generates the native group.
This asserts surjectivity, not triviality or simple connectivity.
Canonical source: CENTER_NATIVE_PI1_SURJECTIVITY_TEXTBOOK.md, PS0–PS7.

The local cusp integer-period contraction also maps into the native quotient.
Actual source/period identities identify its loop and endpoints with the
regular lattice image at every admissible cusp parameter. This is only the
projection-kernel relation there, not the later fixed marked transfer or
all-lattice triviality. Source: CENTER_NATIVE_CUSP_KERNEL_TEXTBOOK.md, CK0–CK5.
-/

noncomputable section
open Set Function Topology
namespace W4W1.CenterNativeFundamentalGroup
open W4W1 W4W1.CenterChargedAssembly
open SpecialPeriods.Threefold.CuspAttaching

/-- Every based loop in a local filling lifts through its actual zero-native
overlap inclusion. Retained local elliptic/cusp geometry supplies the lift;
native source path connectedness permits every source basepoint. -/
theorem localOverlapToFilling_fundamentalGroup_surjective (i : Puncture)
    (x : LocalOverlap 0 i) :
    Function.Surjective (FundamentalGroup.map (localOverlapToFillingPiece 0 i) x) := by
  let _ : PathConnectedSpace (LocalOverlap 0 i) := by
    let _ : PathConnectedSpace (RegularOverlapLifted 0 i) :=
      isPathConnected_iff_pathConnectedSpace.mp (liftedPatch_regular_inter_isPathConnected 0 i)
    exact (localOverlapToLiftedHomeomorph 0 i).symm.surjective.pathConnectedSpace
      (localOverlapToLiftedHomeomorph 0 i).symm.continuous
  cases i with
  | none =>
    obtain ⟨s, hs⟩ := exists_small_exponential
    have hmem (z : NonzeroFibre s) :
        z.val ∈ (CenterFamily.localOverlap 0 Option.none).source := by
      rw [CenterFamily.localOverlap_source]
      change SpecialPeriods.Threefold.CuspPiece.projectionToBase SpecialPeriods.specialCuspData
        SpecialPeriods.Threefold.specialBaseCover z.val ∈ SpecialPeriods.Threefold.regularPatch
      apply (SpecialPeriods.Threefold.CuspPiece.projectionToBase_mem_regular_iff
        SpecialPeriods.specialCuspData SpecialPeriods.Threefold.specialBaseCover z.val).mpr
      have hz : CuspQuotient.projection data.correction radius z.val =
          CuspUniformization.exponential s := z.property
      exact hz.trans_ne (CuspUniformization.exponential_ne_zero s)
    let f : C(NonzeroFibre s, LocalOverlap 0 Option.none) :=
      ⟨fun z => ⟨z.val, hmem z⟩, continuous_subtype_val.subtype_mk _⟩
    have hpos := norm_pos_iff.mpr (CuspUniformization.exponential_ne_zero s)
    have hlog := Real.log_neg hpos (hs.trans data.radius_lt_one)
    have hRp := data.smallDrift _ hpos hs
    let z : NonzeroFibre s :=
      CuspUniformization.fibreBasePoint data.correction radius s hs hlog hRp
    have hf : Function.Surjective (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(NonzeroFibre s,
          SpecialPeriods.Threefold.localPiece (Option.some Option.none))) z) :=
      CuspUniformization.fibreInclusionFundamentalGroupMap_surjective data.correction radius s hs
        hlog hRp data.radius_pos data.radius_lt_one data.holomorphic data.smallDrift
    have hcomp (g : FundamentalGroup (NonzeroFibre s) z) :
        FundamentalGroup.map (localOverlapToFillingPiece 0 Option.none) (f z)
          (FundamentalGroup.map f z g) =
        FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(NonzeroFibre s,
          SpecialPeriods.Threefold.localPiece (Option.some Option.none))) z g := by
      obtain ⟨p⟩ := g
      apply congrArg Path.Homotopic.Quotient.mk
      ext t
      rfl
    have hsource : Function.Surjective
        (FundamentalGroup.map (localOverlapToFillingPiece 0 Option.none) (f z)) := by
      intro g
      obtain ⟨h, hh⟩ := hf g
      exact ⟨FundamentalGroup.map f z h, (hcomp h).trans hh⟩
    exact FundamentalGroup.map_surjective_at_of_pathConnected
      (localOverlapToFillingPiece 0 Option.none) (f z) x hsource
  | some j =>
    have hsource : (CenterFamily.localOverlap 0 (Option.some j)).source =
        SpecialPeriods.Threefold.ellipticPuncturedPiece j := by
      ext z
      rw [CenterFamily.localOverlap_source]
      exact ThreefoldOverlapMappingTorus.Elliptic.specialPiece_regular_iff j z
    let e : LocalOverlap 0 (Option.some j) ≃ₜ SpecialPeriods.Threefold.ellipticPuncturedPiece j :=
      Homeomorph.setCongr hsource
    have he := (FundamentalGroup.map_bijective_of_homotopyEquiv e.toHomotopyEquiv x).2
    have hf := SpecialPeriods.Threefold.ellipticPuncturedPieceInclusion_fundamentalGroup_surjective
      j (e x)
    have hcomp (g : FundamentalGroup (LocalOverlap 0 (Option.some j)) x) :
        FundamentalGroup.map (SpecialPeriods.Threefold.ellipticPuncturedPieceInclusion j) (e x)
          (FundamentalGroup.map e.toHomotopyEquiv.toFun x g) =
        FundamentalGroup.map (localOverlapToFillingPiece 0 (Option.some j)) x g := by
      obtain ⟨p⟩ := g
      apply congrArg Path.Homotopic.Quotient.mk
      ext t
      rfl
    intro g
    obtain ⟨h, hh⟩ := hf g
    obtain ⟨k, hk⟩ := he h
    exact ⟨k, (hcomp k).symm.trans
      ((congrArg (FundamentalGroup.map
        (SpecialPeriods.Threefold.ellipticPuncturedPieceInclusion j) (e x)) hk).trans hh)⟩

/-- The actual regular-piece inclusion into the zero-native quotient. -/
def regularPieceInclusion : C(SpecialPeriods.Threefold.localPiece Option.none, Space 0) :=
  ⟨(D 0).inclusion Option.none, ((D 0).inclusion_openEmbedding Option.none).continuous⟩

/-- Every native based loop comes from the regular piece. Local filling
surjectivity passes through the actual chart squares; van Kampen gives each
attachment step, and finite composition preserves the arbitrary regular
basepoint. This is a generation result, with no relator or triviality claim. -/
theorem regularPieceInclusion_fundamentalGroup_surjective
    (x : SpecialPeriods.Threefold.localPiece Option.none) :
    Function.Surjective (FundamentalGroup.map regularPieceInclusion x) := by
  have liftedOnto (i : Puncture) (w : RegularOverlapLifted 0 i) :
      Function.Surjective (FundamentalGroup.map (overlapFillingLiftedInclusion 0 i) w) := by
    obtain ⟨o, rfl⟩ := (localOverlapToLiftedHomeomorph 0 i).surjective w
    have hs := localOverlapToFilling_fundamentalGroup_surjective i o
    have hc := (FundamentalGroup.map_bijective_of_homotopyEquiv
      ((D 0).patchHomeomorph (Option.some i)).toHomotopyEquiv
      (localOverlapToFillingPiece 0 i o)).2
    have square (g : FundamentalGroup (LocalOverlap 0 i) o) :
        FundamentalGroup.map ((D 0).patchHomeomorph (Option.some i)).toHomotopyEquiv.toFun
          (localOverlapToFillingPiece 0 i o)
          (FundamentalGroup.map (localOverlapToFillingPiece 0 i) o g) =
        FundamentalGroup.map (overlapFillingLiftedInclusion 0 i)
          (localOverlapToLiftedHomeomorph 0 i o)
          (FundamentalGroup.map (localOverlapToLiftedHomeomorph 0 i).toHomotopyEquiv.toFun o g) := by
      obtain ⟨p⟩ := g
      apply congrArg Path.Homotopic.Quotient.mk
      ext t
      rfl
    intro g
    obtain ⟨h, hh⟩ := hc g
    obtain ⟨k, hk⟩ := hs h
    exact ⟨FundamentalGroup.map (localOverlapToLiftedHomeomorph 0 i).toHomotopyEquiv.toFun o k,
      (square k).symm.trans ((congrArg (FundamentalGroup.map
        ((D 0).patchHomeomorph (Option.some i)).toHomotopyEquiv.toFun
        (localOverlapToFillingPiece 0 i o)) hk).trans hh)⟩
  have stepOnto (s : Finset Puncture) (i : Puncture) (hi : i ∉ s) :
      Function.Surjective (previousStageHom 0 s i) := by
    have hl : Function.Surjective (overlapFillingLiftedHom 0 i) :=
      liftedOnto i (regularOverlapLiftedPoint 0 i)
    have hcomp := hl.comp (attachmentOverlapGroupEquiv 0 s i hi).surjective
    have hright : Function.Surjective ((attachmentRightGroupEquiv 0 s i hi).toMonoidHom.comp
        (attachmentCover 0 s i hi).overlapHomV) := by
      rw [attachmentRightGroupEquiv_overlap]
      exact hcomp
    change Function.Surjective ((attachmentRightGroupEquiv 0 s i hi) ∘
      (attachmentCover 0 s i hi).overlapHomV) at hright
    have hover := hright.of_comp_left (attachmentRightGroupEquiv 0 s i hi).injective
    have hcover :=
      (attachmentCover 0 s i hi).inclusionHomU_surjective_of_overlapHomV_surjective hover
    rw [← attachmentLeftGroupEquiv_inclusion 0 s i hi] at hcover
    change Function.Surjective ((previousStageHom 0 s i) ∘
      (attachmentLeftGroupEquiv 0 s i hi)) at hcover
    exact hcover.of_comp
  let stageMap (s : Finset Puncture) :
      C(liftedPatch 0 Option.none, partialPatch 0 s) :=
    ⟨fun y => ⟨y.val, regular_le_partialPatch 0 s y.property⟩,
      continuous_subtype_val.subtype_mk _⟩
  let emptyChart : liftedPatch 0 Option.none ≃ₜ partialPatch 0 ∅ :=
    Homeomorph.setCongr (congrArg (fun U : TopologicalSpace.Opens (Space 0) =>
      (U : Set (Space 0))) (partialPatch_empty 0).symm)
  have hempty (y : liftedPatch 0 Option.none) :
      Function.Surjective (FundamentalGroup.map (stageMap ∅) y) :=
    (FundamentalGroup.map_bijective_of_homotopyEquiv emptyChart.toHomotopyEquiv y).2
  have hattach (s : Finset Puncture) (i : Puncture) (hi : i ∉ s)
      (hs : ∀ y : liftedPatch 0 Option.none,
        Function.Surjective (FundamentalGroup.map (stageMap s) y))
      (y : liftedPatch 0 Option.none) :
      Function.Surjective (FundamentalGroup.map (stageMap (insert i s)) y) := by
    let _ := partialPatch_pathConnectedSpace 0 s
    have hstep := FundamentalGroup.map_surjective_at_of_pathConnected
      (previousStageInclusion 0 s i)
      ⟨attachmentPoint 0 i, attachmentPoint_mem_partialPatch 0 s i⟩
      (stageMap s y) (stepOnto s i hi)
    have square (g : FundamentalGroup (liftedPatch 0 Option.none) y) :
        FundamentalGroup.map (previousStageInclusion 0 s i) (stageMap s y)
          (FundamentalGroup.map (stageMap s) y g) =
        FundamentalGroup.map (stageMap (insert i s)) y g := by
      obtain ⟨p⟩ := g
      apply congrArg Path.Homotopic.Quotient.mk
      ext t
      rfl
    intro g
    obtain ⟨h, hh⟩ := hstep g
    obtain ⟨k, hk⟩ := hs y h
    exact ⟨k, (square k).symm.trans ((congrArg
      (FundamentalGroup.map (previousStageInclusion 0 s i) (stageMap s y)) hk).trans hh)⟩
  have hstage (s : Finset Puncture) (y : liftedPatch 0 Option.none) :
      Function.Surjective (FundamentalGroup.map (stageMap s) y) :=
    FundamentalGroup.VanKampen.exists_stageCharacter (fun _ : Finset Puncture => Unit)
      (fun t _ => ∀ z : liftedPatch 0 Option.none,
        Function.Surjective (FundamentalGroup.map (stageMap t) z))
      (fun _ => hempty) (fun _ _ => ())
      (fun t i hi _ h => hattach t i hi h) s () y
  have hchart := (FundamentalGroup.map_bijective_of_homotopyEquiv
    ((D 0).patchHomeomorph Option.none).toHomotopyEquiv x).2
  have hfull := (FundamentalGroup.map_bijective_of_homotopyEquiv
    (fullStageHomeomorph 0).toHomotopyEquiv
    (stageMap Finset.univ ((D 0).patchHomeomorph Option.none x))).2
  have square (g : FundamentalGroup (SpecialPeriods.Threefold.localPiece Option.none) x) :
      FundamentalGroup.map (fullStageHomeomorph 0).toHomotopyEquiv.toFun
        (stageMap Finset.univ ((D 0).patchHomeomorph Option.none x))
        (FundamentalGroup.map (stageMap Finset.univ) ((D 0).patchHomeomorph Option.none x)
          (FundamentalGroup.map ((D 0).patchHomeomorph Option.none).toHomotopyEquiv.toFun x g)) =
      FundamentalGroup.map regularPieceInclusion x g := by
    obtain ⟨p⟩ := g
    apply congrArg Path.Homotopic.Quotient.mk
    ext t
    rfl
  intro g
  obtain ⟨h, hh⟩ := hfull g
  obtain ⟨k, hk⟩ := hstage Finset.univ ((D 0).patchHomeomorph Option.none x) h
  obtain ⟨l, hl⟩ := hchart k
  refine ⟨l, (square l).symm.trans ?_⟩
  rw [hl, hk, hh]

/-- The actual cusp-piece inclusion, shared by native cusp relations. -/
def cuspPieceInclusion : C(SpecialPeriods.Threefold.SpecialCuspPiece, Space 0) :=
  ⟨(D 0).inclusion (Option.some Option.none),
    ((D 0).inclusion_openEmbedding (Option.some Option.none)).continuous⟩

/-- The retained regular lattice marking mapped into the native Center at
its actual prequotient parameter and zero-section basepoint. -/
def regularLatticeImage (b : SpecialPeriods.TriangleRegularPoint) :
    Multiplicative PeriodLattice →*
      FundamentalGroup (Space 0) (regularPieceInclusion (regularData.fundamentalGroupBasepoint b)) :=
  (FundamentalGroup.map regularPieceInclusion (regularData.fundamentalGroupBasepoint b)).comp
    (regularData.latticeFundamentalGroupHom b)

/-- A lattice vector in the cusp projection kernel has trivial native image
at every admissible cusp parameter. Map the retained local contraction by
the actual cusp inclusion, then identify the whole regular loop and the
same endpoints using the native attachment and period coordinates. This
does not yet transport to the fixed normalized marked parameter. -/
theorem cuspKernel_image_eq_one (s : SpecialPeriods.CuspFamily.LogBase radius)
    (v : PeriodLattice) (hv : CuspUniformization.cuspLatticeProjection v = 0) :
    regularLatticeImage (cuspLift s) (Multiplicative.ofAdd v) = 1 := by
  have sourceMembership (z : ComplexPlane₂) :
      CuspUniformization.fibreCover data.correction radius s (cuspParameter_norm_lt s) z ∈
        (CenterFamily.localOverlap 0 Option.none).source := by
    rw [(CenterFamily.localOverlap_zero_eqOnSource Option.none).1]
    exact fibreCover_mem_overlap s z
  have sourceEquation (z : ComplexPlane₂) :
      CenterFamily.localOverlap 0 Option.none
        (CuspUniformization.fibreCover data.correction radius s (cuspParameter_norm_lt s) z) =
      regularData.quotient (regularData.periods.quotientMap (cuspLift s, z)) := by
    rw [(CenterFamily.localOverlap_zero_eqOnSource Option.none).2 (sourceMembership z)]
    exact overlap_fibreCover s z
  have insertionEquation (z : ComplexPlane₂) :
      cuspPieceInclusion
        (CuspUniformization.fibreCover data.correction radius s (cuspParameter_norm_lt s) z) =
      regularPieceInclusion (regularData.quotient (regularData.periods.quotientMap (cuspLift s, z))) := by
    apply ((D 0).inclusion_eq_iff (Option.some Option.none) Option.none _ _).mpr
    exact ⟨sourceMembership z, sourceEquation z⟩
  have endpointEquation : cuspPieceInclusion (nativeFibreMap s 0) =
      regularPieceInclusion (regularData.fundamentalGroupBasepoint (cuspLift s)) := by
    have hz : nativeFibreMap s 0 =
        CuspUniformization.fibreCover data.correction radius s (cuspParameter_norm_lt s) 0 := by
      simpa only [map_zero] using nativeFibreMap_mkQ s 0
    rw [hz, insertionEquation]
    change regularPieceInclusion
      (regularData.quotient (regularData.periods.quotientMap (cuspLift s, 0))) =
      regularPieceInclusion (regularData.quotient (cuspLift s, 0))
    simp only [HolomorphicPeriodMap.quotientMap, map_zero]
  let cuspLoop :
      Path (cuspPieceInclusion (nativeFibreMap s 0)) (cuspPieceInclusion (nativeFibreMap s 0)) :=
    (((nativePeriodData s).periodLoop (CuspUniformization.sourcePeriodCoordinates v)).map
      (nativeFibreMap_continuous s)).map cuspPieceInclusion.continuous
  let regularLoop :
      Path (regularPieceInclusion (regularData.fundamentalGroupBasepoint (cuspLift s)))
        (regularPieceInclusion (regularData.fundamentalGroupBasepoint (cuspLift s))) :=
    (regularLatticeLoop (cuspLift s) v).map regularPieceInclusion.continuous
  have cuspLoopValue (t : unitInterval) :
      cuspLoop t = cuspPieceInclusion
        (CuspUniformization.fibreCover data.correction radius s (cuspParameter_norm_lt s)
          ((t : ℝ) • (nativePeriodData s).periodVector (CuspUniformization.sourcePeriodCoordinates v))) := by
    exact (congrArg (fun a : (nativePeriodData s).Torus => cuspPieceInclusion (nativeFibreMap s a))
      ((nativePeriodData s).periodLoop_apply (CuspUniformization.sourcePeriodCoordinates v) t)).trans
      (congrArg cuspPieceInclusion (nativeFibreMap_mkQ s _))
  have regularLoopValue (t : unitInterval) :
      regularLoop t = regularPieceInclusion
        (regularData.quotient (cuspLift s, standardLattice.mkQ ((t : ℝ) • Elliptic.realCast v))) :=
    congrArg (fun a : RealTorus₄ => regularPieceInclusion (regularData.quotient (cuspLift s, a)))
      (PeriodFamily.FlatTorus.periodLoop_apply v t)
  have loopEquation : cuspLoop.cast endpointEquation.symm endpointEquation.symm = regularLoop := by
    apply Path.ext
    funext t
    change cuspLoop t = regularLoop t
    rw [cuspLoopValue, insertionEquation, quotientMap_nativePeriodVector, regularLoopValue]
  have imageLoopEquation : regularLatticeImage (cuspLift s) (Multiplicative.ofAdd v) =
      Path.Homotopic.Quotient.mk regularLoop := by
    change FundamentalGroup.map regularPieceInclusion (regularData.fundamentalGroupBasepoint (cuspLift s))
      (regularData.latticeFundamentalGroupHom (cuspLift s) (Multiplicative.ofAdd v)) = _
    rw [regularData.latticeFundamentalGroupHom_periodLoop]
    rfl
  have hlocal := nativeFibre_periodLoop_nullhomotopic_of_projection_zero s v hv
  have hnative : Path.Homotopic cuspLoop (Path.refl (cuspPieceInclusion (nativeFibreMap s 0))) :=
    hlocal.map cuspPieceInclusion
  have hc := hnative.pathCast endpointEquation.symm endpointEquation.symm
  rw [loopEquation] at hc
  have he : (Path.refl (cuspPieceInclusion (nativeFibreMap s 0))).cast
      endpointEquation.symm endpointEquation.symm =
      Path.refl (regularPieceInclusion (regularData.fundamentalGroupBasepoint (cuspLift s))) := by
    apply Path.ext
    funext t
    exact endpointEquation
  rw [he] at hc
  rw [imageLoopEquation]
  exact Path.Homotopic.Quotient.eq.mpr hc

/-- The native image of the normalized regular marked point, shared by
the marked fundamental-group relations. -/
def markedPoint : Space 0 :=
  regularPieceInclusion SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint

/-- A vector in the cusp projection kernel has trivial native image at the
fixed marked point. Choose an admissible normalized cusp logarithm and move
to the marked parameter along the regular zero section. The moving-fibre
square and naturality along that same native path transport the local cusp
identity to the marked fundamental group. -/
theorem markedCuspKernel_image_eq_one (v : PeriodLattice)
    (hv : CuspUniformization.cuspLatticeProjection v = 0) :
    regularLatticeImage PeriodFamily.Meridians.normalizedRegularMeridianBasepoint
      (Multiplicative.ofAdd v) = 1 := by
  let s : SpecialPeriods.CuspFamily.LogBase radius := by
    have hr : 0 < radius := data.radius_pos
    have hh : 0 < radius / 2 := half_pos hr
    have hn : (((radius / 2 : ℝ) : ℂ)) ≠ 0 := by
      exact_mod_cast ne_of_gt hh
    refine ⟨CuspUniformization.logarithm ((radius / 2 : ℝ) : ℂ), ?_⟩
    rw [SpecialPeriods.CuspFamily.mem_logBase, CuspUniformization.exponential_logarithm hn]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
    linarith
  let p : Path (cuspLift s) PeriodFamily.Meridians.normalizedRegularMeridianBasepoint :=
    PathConnectedSpace.somePath _ _
  let q := regularData.zeroSectionPath p
  let nativePath := q.map regularPieceInclusion.continuous
  have localTransport := regularData.latticeFundamentalGroupHom_baseChange p
    (Multiplicative.ofAdd v)
  have nativeTransport :
      FundamentalGroup.fundamentalGroupMulEquivOfPath nativePath
        (regularLatticeImage (cuspLift s) (Multiplicative.ofAdd v)) =
      FundamentalGroup.map regularPieceInclusion
        (regularData.fundamentalGroupBasepoint PeriodFamily.Meridians.normalizedRegularMeridianBasepoint)
        (FundamentalGroup.fundamentalGroupMulEquivOfPath q
          (regularData.latticeFundamentalGroupHom (cuspLift s) (Multiplicative.ofAdd v))) :=
    FundamentalGroup.basepointChange_naturality_apply regularPieceInclusion q
      (regularData.latticeFundamentalGroupHom (cuspLift s) (Multiplicative.ofAdd v))
  rw [localTransport] at nativeTransport
  change FundamentalGroup.fundamentalGroupMulEquivOfPath nativePath
    (regularLatticeImage (cuspLift s) (Multiplicative.ofAdd v)) =
    regularLatticeImage PeriodFamily.Meridians.normalizedRegularMeridianBasepoint
      (Multiplicative.ofAdd v) at nativeTransport
  rw [cuspKernel_image_eq_one s v hv, map_one] at nativeTransport
  exact nativeTransport.symm

/-- The actual native images of the compatibly normalized regular meridians.
The literal endpoint is the existing marked point and the lattice-image endpoint. -/
def markedMeridian (b : Bool) : FundamentalGroup (Space 0)
    (regularPieceInclusion (SpecialPeriods.Threefold.CuspAttaching.regularData.fundamentalGroupBasepoint
      PeriodFamily.Meridians.normalizedRegularMeridianBasepoint)) :=
  FundamentalGroup.map regularPieceInclusion SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint
    (SpecialPeriods.Threefold.specialRegularFamilyMarkedMeridianClass b)

open scoped Matrix in
/-- Map the first retained regular conjugation through the actual native inclusion.
Multiplication and inverse preservation retain the first matrix's column action. -/
theorem markedMeridian_first_conjugation (v : PeriodLattice) :
    markedMeridian false *
        (regularLatticeImage PeriodFamily.Meridians.normalizedRegularMeridianBasepoint
          (Multiplicative.ofAdd v) : FundamentalGroup (Space 0) markedPoint) * (markedMeridian false)⁻¹ =
      regularLatticeImage PeriodFamily.Meridians.normalizedRegularMeridianBasepoint
        (Multiplicative.ofAdd (A₁ *ᵥ v)) := by
  let f : FundamentalGroup SpecialPeriods.Threefold.SpecialRegularFamily
      SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint →*
      FundamentalGroup (Space 0) markedPoint :=
    FundamentalGroup.map regularPieceInclusion SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint
  have h := congrArg f (SpecialPeriods.Threefold.specialRegularFamilyMarkedMeridian_first_conjugation v)
  have coherence :
      f (SpecialPeriods.Threefold.specialRegularFamilyMarkedMeridianClass false *
        SpecialPeriods.Threefold.specialRegularFamilyMarkedLatticeHom (Multiplicative.ofAdd v) *
        (SpecialPeriods.Threefold.specialRegularFamilyMarkedMeridianClass false)⁻¹) =
      markedMeridian false *
        (regularLatticeImage PeriodFamily.Meridians.normalizedRegularMeridianBasepoint
          (Multiplicative.ofAdd v) : FundamentalGroup (Space 0) markedPoint) * (markedMeridian false)⁻¹ := by
    change f (_ * _ * _⁻¹) = f _ * f _ * (f _)⁻¹
    rw [map_mul, map_mul, map_inv]
    rfl
  exact coherence.symm.trans h

open scoped Matrix in
/-- The second retained regular conjugation maps through the same native based map.
The compatible true label keeps the second matrix and the same algebraic order. -/
theorem markedMeridian_second_conjugation (v : PeriodLattice) :
    markedMeridian true *
        (regularLatticeImage PeriodFamily.Meridians.normalizedRegularMeridianBasepoint
          (Multiplicative.ofAdd v) : FundamentalGroup (Space 0) markedPoint) * (markedMeridian true)⁻¹ =
      regularLatticeImage PeriodFamily.Meridians.normalizedRegularMeridianBasepoint
        (Multiplicative.ofAdd (A₂ *ᵥ v)) := by
  let f : FundamentalGroup SpecialPeriods.Threefold.SpecialRegularFamily
      SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint →*
      FundamentalGroup (Space 0) markedPoint :=
    FundamentalGroup.map regularPieceInclusion SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint
  have h := congrArg f (SpecialPeriods.Threefold.specialRegularFamilyMarkedMeridian_second_conjugation v)
  have coherence :
      f (SpecialPeriods.Threefold.specialRegularFamilyMarkedMeridianClass true *
        SpecialPeriods.Threefold.specialRegularFamilyMarkedLatticeHom (Multiplicative.ofAdd v) *
        (SpecialPeriods.Threefold.specialRegularFamilyMarkedMeridianClass true)⁻¹) =
      markedMeridian true *
        (regularLatticeImage PeriodFamily.Meridians.normalizedRegularMeridianBasepoint
          (Multiplicative.ofAdd v) : FundamentalGroup (Space 0) markedPoint) * (markedMeridian true)⁻¹ := by
    change f (_ * _ * _⁻¹) = f _ * f _ * (f _)⁻¹
    rw [map_mul, map_mul, map_inv]
    rfl
  exact coherence.symm.trans h


section NativeCuspProduct
open scoped unitInterval
open SpecialPeriods.Triangle SpecialPeriods.Threefold.CuspPeripheral
attribute [local instance] SpecialPeriods.triangleRegularQuotientChartedSpace
attribute [local instance] SpecialPeriods.triangleCompactifiedChartedSpace

/-- The actual normalized native meridians have ordered product one. Contract
an outer base circle through the full cusp disc, insert it by the native cusp
map, and whisker by the same regular tail. The retained BASE outer relation
has FREE historical ownership; its native image is identified with the marked
meridians using their common reversal flag. No ambient commutativity is used.
Source: CENTER_NATIVE_CUSP_PRODUCT_TEXTBOOK.md, CP0–CP10. -/
theorem markedMeridian_product_eq_one :
    (markedMeridian false : FundamentalGroup (Space 0) markedPoint) * markedMeridian true = 1 := by
  have sourceMembership (z : Disc) (hz : (z : ℂ) ≠ 0) :
      cuspZeroSection z ∈ (CenterFamily.localOverlap 0 Option.none).source := by
    rw [(CenterFamily.localOverlap_zero_eqOnSource Option.none).1]
    exact cuspZeroSection_mem_overlap z hz
  have sourceEquation (z : Disc) (hz : (z : ℂ) ≠ 0) :
      CenterFamily.localOverlap 0 Option.none (cuspZeroSection z) =
        regularZeroSection (regularBase z hz) := by
    rw [(CenterFamily.localOverlap_zero_eqOnSource Option.none).2 (sourceMembership z hz)]
    exact overlap_cuspZeroSection z hz
  have insertionEquation (z : Disc) (hz : (z : ℂ) ≠ 0) :
      cuspPieceInclusion (cuspZeroSection z) =
        regularPieceInclusion (regularZeroSection (regularBase z hz)) := by
    apply ((D 0).inclusion_eq_iff (Option.some Option.none) Option.none _ _).mpr
    exact ⟨sourceMembership z hz, sourceEquation z hz⟩
  -- The marked base map uses the actual regular zero section and native inclusion.
  let S : C(TwicePuncturedPlane, Space 0) :=
    regularPieceInclusion.comp
      ((⟨regularZeroSection, regularZeroSection_continuous⟩ :
        C(SpecialPeriods.Threefold.regularPatch,
          SpecialPeriods.Threefold.SpecialRegularFamily)).comp
        ⟨planeToRegularBase, planeToRegularBase_continuous⟩)
  let q : SpecialPeriods.TriangleRegularQuotient :=
    SpecialPeriods.triangleRegularProject
      PeriodFamily.Meridians.normalizedRegularMeridianBasepoint
  have coordinateMap (w : SpecialPeriods.TriangleRegularQuotient) :
      S (triangleRegularPlaneHomeomorph w) =
        regularPieceInclusion (regularData.zeroSection w) := by
    change regularPieceInclusion (regularData.zeroSection
      (SpecialPeriods.Threefold.regularBiholomorph.symm
        (SpecialPeriods.Threefold.regularBiholomorph
          (triangleRegularPlaneHomeomorph.symm (triangleRegularPlaneHomeomorph w))))) = _
    rw [triangleRegularPlaneHomeomorph.symm_apply_apply,
      SpecialPeriods.Threefold.regularBiholomorph.symm_apply_apply]
  have hmarked : S meridianBasepoint = markedPoint := by
    rw [← PeriodFamily.Meridians.normalizedRegularMeridianBasepoint_coordinate]
    rw [coordinateMap]
    rfl
  let F : FundamentalGroup TwicePuncturedPlane meridianBasepoint →*
      FundamentalGroup (Space 0) markedPoint := FundamentalGroup.mapOfEq S hmarked
  let epsilon : Bool := PeriodFamily.Meridians.normalizationReversesMeridians
  have coordinateClass (b : Bool) :
      PeriodFamily.Meridians.compatibleBasePlaneEquiv
        (PeriodFamily.Meridians.compatibleRegularMeridianClass b) =
        FreeMeridianMarking.orientedClass epsilon b :=
    PeriodFamily.Meridians.compatibleBasePlaneEquiv_meridianClass b
  have baseOuter (R : ℝ) (hR : 2 ≤ R) :
      (Path.Homotopic.Quotient.mk (positiveOuterMeridian R hR) :
        FundamentalGroup TwicePuncturedPlane meridianBasepoint) =
        meridianClass false * meridianClass true := positiveOuterMeridian_class_eq R hR
  -- Only the outer circle must lie in the cusp patch; the tail stays in the regular piece.
  obtain ⟨A, hA, hExt⟩ := exists_cusp_exterior_bound
  let R : ℝ := max 2 (A + 1)
  have hR : 2 ≤ R := le_max_left _ _
  let o : TwicePuncturedPlane := outerCircleBasepoint R hR
  let a : Path meridianBasepoint o := outerMeridianTail R hR
  let ell : Path o o := outerPositiveCircle R hR
  have circleMembership (t : unitInterval) :
      (planeToRegularBase (ell t) : SpecialPeriods.TriangleCompactifiedOrbitSpace) ∈
        SpecialPeriods.Threefold.specialBaseCover.fillingPatch Option.none := by
    apply hExt (ell t)
    have hnorm := outerPositiveCircle_norm_lower_bound R hR t
    have hlarge : A + 1 ≤ R := le_max_right _ _
    change A ≤ ‖(outerPositiveCircle R hR t : ℂ)‖
    linarith
  have endpointMembership :
      (planeToRegularBase o : SpecialPeriods.TriangleCompactifiedOrbitSpace) ∈
        SpecialPeriods.Threefold.specialBaseCover.fillingPatch Option.none := by
    have h := circleMembership 0
    rw [ell.source] at h
    exact h
  let ob : OverlapBase := ⟨planeToRegularBase o, endpointMembership⟩
  let z0 : Disc := overlapCoordinate ob
  let Z : unitInterval → Disc := fun t =>
    overlapCoordinate ⟨planeToRegularBase (ell t), circleMembership t⟩
  have hZ : Continuous Z :=
    overlapCoordinate_continuous.comp
      ((planeToRegularBase_continuous.comp ell.continuous).subtype_mk _)
  have Zsource : Z 0 = z0 := by
    apply congrArg overlapCoordinate
    apply Subtype.ext
    exact congrArg planeToRegularBase ell.source
  have Ztarget : Z 1 = z0 := by
    apply congrArg overlapCoordinate
    apply Subtype.ext
    exact congrArg planeToRegularBase ell.target
  let zloop : Path z0 z0 :=
    { toFun := Z, continuous_toFun := hZ, source' := Zsource, target' := Ztarget }
  have zNonzero (t : unitInterval) : (zloop t : ℂ) ≠ 0 :=
    overlapCoordinate_ne_zero ⟨planeToRegularBase (ell t), circleMembership t⟩
  have inverseCoordinate (t : unitInterval) :
      regularBase (zloop t) (zNonzero t) = planeToRegularBase (ell t) :=
    regularBase_overlapCoordinate ⟨planeToRegularBase (ell t), circleMembership t⟩
  -- Contract in the full disc: intermediate values may pass through its center.
  let H : zloop.Homotopy (Path.refl z0) :=
    Convex.basedLoopContraction (convex_ball (0 : ℂ) radius) zloop
  have Hformula (u t : unitInterval) :
      ((H (u,t) : Disc) : ℂ) =
        (1 - (u : ℝ)) • (zloop t : ℂ) + (u : ℝ) • (z0 : ℂ) :=
    Convex.basedLoopContraction_apply (convex_ball (0 : ℂ) radius) zloop u t
  let Cmap : C(Disc, Space 0) :=
    cuspPieceInclusion.comp ⟨cuspZeroSection, cuspZeroSection_continuous⟩
  have nativeCoordinate (t : unitInterval) : Cmap (zloop t) = S (ell t) := by
    change cuspPieceInclusion (cuspZeroSection (zloop t)) = _
    rw [insertionEquation _ (zNonzero t), inverseCoordinate]
    rfl
  have endpointEquation : Cmap z0 = S o := by
    have h := nativeCoordinate 0
    rw [zloop.source, ell.source] at h
    exact h
  let regularLoop : Path (S o) (S o) := ell.map S.continuous
  have initialEquation :
      (zloop.map Cmap.continuous).cast endpointEquation.symm endpointEquation.symm =
        regularLoop := by
    apply Path.ext
    funext t
    exact nativeCoordinate t
  have terminalEquation :
      ((Path.refl z0).map Cmap.continuous).cast
        endpointEquation.symm endpointEquation.symm = Path.refl (S o) := by
    apply Path.ext
    funext t
    exact endpointEquation
  let mappedH : (zloop.map Cmap.continuous).Homotopy
      ((Path.refl z0).map Cmap.continuous) := H.map Cmap
  let castH := mappedH.pathCast endpointEquation.symm endpointEquation.symm
  have nativeCircleNull : Path.Homotopic regularLoop (Path.refl (S o)) := by
    have h : Path.Homotopic
        ((zloop.map Cmap.continuous).cast endpointEquation.symm endpointEquation.symm)
        (((Path.refl z0).map Cmap.continuous).cast
          endpointEquation.symm endpointEquation.symm) := ⟨castH⟩
    simpa only [initialEquation, terminalEquation] using h
  -- Whisker by the image of the same specified base tail, then cancel it with its reverse.
  let tail : Path (S meridianBasepoint) (S o) := a.map S.continuous
  have mappedWhisker :
      (positiveOuterMeridian R hR).map S.continuous =
        (tail.trans regularLoop).trans tail.symm := by
    simp only [positiveOuterMeridian, Path.map_trans]
    rfl
  have whiskeredType : Path.Homotopic ((tail.trans regularLoop).trans tail.symm)
      ((tail.trans (Path.refl (S o))).trans tail.symm) :=
    ((Path.Homotopic.refl tail).hcomp nativeCircleNull).hcomp
      (Path.Homotopic.refl tail.symm)
  have cancellationType : Path.Homotopic
      ((tail.trans (Path.refl (S o))).trans tail.symm) (Path.refl (S meridianBasepoint)) :=
    ((Path.Homotopic.trans_refl tail).hcomp (Path.Homotopic.refl tail.symm)).trans
      (Path.Homotopic.trans_symm tail)
  have outerNull : Path.Homotopic
      ((positiveOuterMeridian R hR).map S.continuous)
      (Path.refl (S meridianBasepoint)) := by
    rw [mappedWhisker]
    exact whiskeredType.trans cancellationType
  have markedConstant :
      (Path.refl (S meridianBasepoint)).cast hmarked.symm hmarked.symm =
        Path.refl markedPoint := by
    apply Path.ext
    funext t
    exact hmarked
  have markedOuterNull := outerNull.pathCast hmarked.symm hmarked.symm
  have outerImageCast :
      F (Path.Homotopic.Quotient.mk (positiveOuterMeridian R hR)) =
        Path.Homotopic.Quotient.mk
          (((positiveOuterMeridian R hR).map S.continuous).cast
            hmarked.symm hmarked.symm) :=
    FundamentalGroup.mapOfEq_apply S hmarked _
  have castNullReceipt :
      (Path.Homotopic.Quotient.mk
        (((positiveOuterMeridian R hR).map S.continuous).cast
          hmarked.symm hmarked.symm) : FundamentalGroup (Space 0) markedPoint) =
          (1 : FundamentalGroup (Space 0) markedPoint) := by
    rw [FundamentalGroup.one_def, ← Path.Homotopic.Quotient.mk_refl]
    apply Path.Homotopic.Quotient.eq.mpr
    simpa only [markedConstant] using markedOuterNull
  have outerImage : F (Path.Homotopic.Quotient.mk (positiveOuterMeridian R hR)) = 1 :=
    outerImageCast.trans castNullReceipt
  -- Map the retained BASE equation in its algebraic false-times-true order.
  have mappedOuterRelation := congrArg F (baseOuter R hR)
  have orderedMap : F (meridianClass false * meridianClass true) =
      F (meridianClass false) * F (meridianClass true) := map_mul F _ _
  let U : FundamentalGroup (Space 0) markedPoint := F (meridianClass false)
  let V : FundamentalGroup (Space 0) markedPoint := F (meridianClass true)
  have positiveProduct : U * V = 1 :=
    (mappedOuterRelation.trans orderedMap).symm.trans outerImage
  have classMap (g : FundamentalGroup SpecialPeriods.TriangleRegularQuotient q) :
      F (PeriodFamily.Meridians.compatibleBasePlaneEquiv g) =
        FundamentalGroup.map regularPieceInclusion
          SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint
          (SpecialPeriods.Threefold.specialRegularFamilyMarkedSectionHom g) := by
    change FundamentalGroup.mapOfEq S hmarked
      (PeriodFamily.Meridians.compatibleBasePlaneEquiv g) = _
    rw [PeriodFamily.Meridians.compatibleBasePlaneEquiv_apply,
      FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply]
    obtain ⟨p⟩ := g
    apply congrArg Path.Homotopic.Quotient.mk
    apply Path.ext
    funext t
    exact coordinateMap (p t)
  have markedPathEquation (b : Bool) :
      ((((PeriodFamily.Meridians.compatibleRegularMeridian b).map
          triangleRegularPlaneHomeomorph.continuous).cast
        PeriodFamily.Meridians.normalizedRegularMeridianBasepoint_coordinate.symm
        PeriodFamily.Meridians.normalizedRegularMeridianBasepoint_coordinate.symm).map
          S.continuous).cast hmarked.symm hmarked.symm =
        (SpecialPeriods.Threefold.specialRegularFamilyMarkedMeridianPath b).map
          regularPieceInclusion.continuous := by
    apply Path.ext
    funext t
    exact coordinateMap (PeriodFamily.Meridians.compatibleRegularMeridian b t)
  have markedCoordinate (b : Bool) :
      (markedMeridian b : FundamentalGroup (Space 0) markedPoint) =
        F (FreeMeridianMarking.orientedClass epsilon b) := by
    rw [← coordinateClass, classMap]
    change FundamentalGroup.map regularPieceInclusion _
      (SpecialPeriods.Threefold.specialRegularFamilyMarkedMeridianClass b) = _
    rw [SpecialPeriods.Threefold.specialRegularFamilyMarkedMeridianClass_eq_section]
  have markedCases (b : Bool) :
      (markedMeridian b : FundamentalGroup (Space 0) markedPoint) =
        if epsilon then (F (meridianClass b))⁻¹ else F (meridianClass b) := by
    rw [markedCoordinate]
    change F (if epsilon then (meridianClass b)⁻¹ else meridianClass b) = _
    split_ifs <;> simp only [map_inv]
  -- The common flag reverses both classes, without exchanging their labels.
  have reversalLeftMultiply : U⁻¹ * (U * V) = U⁻¹ * 1 :=
    congrArg (fun g : FundamentalGroup (Space 0) markedPoint => U⁻¹ * g) positiveProduct
  have reversalCancellation (hV : V = U⁻¹) : U⁻¹ * V⁻¹ = 1 := by
    rw [hV, inv_inv, inv_mul_cancel]
  rw [markedCases false, markedCases true]
  by_cases he : epsilon = true
  · simp only [he, if_true]
    change U⁻¹ * V⁻¹ = 1
    have hV : V = U⁻¹ := by
      simpa only [← mul_assoc, inv_mul_cancel, one_mul, mul_one] using reversalLeftMultiply
    exact reversalCancellation hV
  · simp only [he, if_false]
    exact positiveProduct

end NativeCuspProduct

section NativeLatticeApplication

open scoped Matrix

/-- The actual marked lattice image is the integer power of its positive ε image.
The reviewed kernel-collapse and ordered decomposition argument (LC2–LC3 of
`CENTER_NATIVE_LATTICE_COLLAPSE_TEXTBOOK.md`) is supplied by the FREE theorem;
the native first conjugation and cusp kernel provide its hypotheses. -/
theorem markedLatticeImage_eq_zpow_gamma (v : PeriodLattice) :
    (regularLatticeImage PeriodFamily.Meridians.normalizedRegularMeridianBasepoint
      (Multiplicative.ofAdd v) : FundamentalGroup (Space 0) markedPoint) =
      (regularLatticeImage PeriodFamily.Meridians.normalizedRegularMeridianBasepoint
        (Multiplicative.ofAdd ε) : FundamentalGroup (Space 0) markedPoint) ^ γ v := by
  let φ : Multiplicative (Fin 4 → ℤ) →* FundamentalGroup (Space 0) markedPoint :=
    regularLatticeImage PeriodFamily.Meridians.normalizedRegularMeridianBasepoint
  let x : FundamentalGroup (Space 0) markedPoint := markedMeridian false
  have hx (v : Fin 4 → ℤ) :
      x * φ (Multiplicative.ofAdd v) * x⁻¹ =
        φ (Multiplicative.ofAdd (LatticeImageCollapse.A1 *ᵥ v)) :=
    markedMeridian_first_conjugation v
  have hc (v : Fin 4 → ℤ) (h0 : v 0 = 0) (h1 : v 1 = 0) :
      φ (Multiplicative.ofAdd v) = 1 := by
    apply markedCuspKernel_image_eq_one v
    change (![v 0, v 1] : Fin 2 → ℤ) = 0
    ext i
    fin_cases i <;> simp [h0, h1]
  exact LatticeImageCollapse.image_eq_zpow_gamma φ x hx hc v

/-- The positive ε image commutes with the first marked meridian because ε is
fixed by its action (reviewed LC4). Only the first conjugation is required. -/
theorem markedLatticeEpsilon_commute_first :
    Commute
      (regularLatticeImage PeriodFamily.Meridians.normalizedRegularMeridianBasepoint
        (Multiplicative.ofAdd ε) : FundamentalGroup (Space 0) markedPoint)
      (markedMeridian false) := by
  let φ : Multiplicative (Fin 4 → ℤ) →* FundamentalGroup (Space 0) markedPoint :=
    regularLatticeImage PeriodFamily.Meridians.normalizedRegularMeridianBasepoint
  let x : FundamentalGroup (Space 0) markedPoint := markedMeridian false
  have hx (v : Fin 4 → ℤ) :
      x * φ (Multiplicative.ofAdd v) * x⁻¹ =
        φ (Multiplicative.ofAdd (LatticeImageCollapse.A1 *ᵥ v)) :=
    markedMeridian_first_conjugation v
  exact LatticeImageCollapse.image_epsilon_commute_first φ x hx

/-- The same positive ε image commutes with the second marked meridian:
the FREE LC3–LC4 argument identifies the ε′ image with it and uses the
second fixed-vector equation. This is not ambient centrality. -/
theorem markedLatticeEpsilon_commute_second :
    Commute
      (regularLatticeImage PeriodFamily.Meridians.normalizedRegularMeridianBasepoint
        (Multiplicative.ofAdd ε) : FundamentalGroup (Space 0) markedPoint)
      (markedMeridian true) := by
  let φ : Multiplicative (Fin 4 → ℤ) →* FundamentalGroup (Space 0) markedPoint :=
    regularLatticeImage PeriodFamily.Meridians.normalizedRegularMeridianBasepoint
  let x : FundamentalGroup (Space 0) markedPoint := markedMeridian false
  let y : FundamentalGroup (Space 0) markedPoint := markedMeridian true
  have hx (v : Fin 4 → ℤ) :
      x * φ (Multiplicative.ofAdd v) * x⁻¹ =
        φ (Multiplicative.ofAdd (LatticeImageCollapse.A1 *ᵥ v)) :=
    markedMeridian_first_conjugation v
  have hy (v : Fin 4 → ℤ) :
      y * φ (Multiplicative.ofAdd v) * y⁻¹ =
        φ (Multiplicative.ofAdd (LatticeImageCollapse.A2 *ᵥ v)) :=
    markedMeridian_second_conjugation v
  have hc (v : Fin 4 → ℤ) (h0 : v 0 = 0) (h1 : v 1 = 0) :
      φ (Multiplicative.ofAdd v) = 1 := by
    apply markedCuspKernel_image_eq_one v
    change (![v 0, v 1] : Fin 2 → ℤ) = 0
    ext i
    fin_cases i <;> simp [h0, h1]
  exact LatticeImageCollapse.image_epsilon_commute_second φ x y hx hy hc

end NativeLatticeApplication

section NativeMarkedDetermination

universe u

/-- Homomorphisms from the native marked fundamental group are determined by
its actual lattice and meridians. Compose with the surjective regular inclusion,
apply retained REGULAR determination, and cancel that surjection (NG0–NG2 of
`CENTER_NATIVE_GENERATION_TEXTBOOK.md`). The target need only be a monoid. -/
theorem markedHom_ext {H : Type u} [Monoid H]
    (f g : FundamentalGroup (Space 0) markedPoint →* H)
    (hL : ∀ w : Multiplicative PeriodLattice,
      f (regularLatticeImage
        PeriodFamily.Meridians.normalizedRegularMeridianBasepoint w) =
      g (regularLatticeImage
        PeriodFamily.Meridians.normalizedRegularMeridianBasepoint w))
    (hM : ∀ b : Bool, f (markedMeridian b) = g (markedMeridian b)) :
    f = g := by
  let q : FundamentalGroup SpecialPeriods.Threefold.SpecialRegularFamily
      SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint →*
      FundamentalGroup (Space 0) markedPoint :=
    FundamentalGroup.map regularPieceInclusion
      SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint
  have hq : Function.Surjective q :=
    regularPieceInclusion_fundamentalGroup_surjective
      SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint
  have hqL_apply (w : Multiplicative PeriodLattice) :
      q (SpecialPeriods.Threefold.specialRegularFamilyMarkedLatticeHom w) =
        regularLatticeImage PeriodFamily.Meridians.normalizedRegularMeridianBasepoint w := rfl
  have hqM (b : Bool) :
      q (SpecialPeriods.Threefold.specialRegularFamilyMarkedSectionHom
        (PeriodFamily.Meridians.compatibleRegularMeridianClass b)) = markedMeridian b := by
    rw [← SpecialPeriods.Threefold.specialRegularFamilyMarkedMeridianClass_eq_section]
    rfl
  have hcomp : f.comp q = g.comp q := by
    apply PeriodFamily.markedRegularFundamentalGroupHom_ext SpecialPeriods.specialPeriodMap
      SpecialPeriods.specialPeriodMap_generator₁ SpecialPeriods.specialPeriodMap_generator₂
    · intro w
      change f (q (SpecialPeriods.Threefold.specialRegularFamilyMarkedLatticeHom w)) =
        g (q (SpecialPeriods.Threefold.specialRegularFamilyMarkedLatticeHom w))
      rw [hqL_apply]
      exact hL w
    · intro b
      change f (q (SpecialPeriods.Threefold.specialRegularFamilyMarkedSectionHom
          (PeriodFamily.Meridians.compatibleRegularMeridianClass b))) =
        g (q (SpecialPeriods.Threefold.specialRegularFamilyMarkedSectionHom
          (PeriodFamily.Meridians.compatibleRegularMeridianClass b)))
      rw [hqM]
      exact hM b
  exact (MonoidHom.cancel_right hq).mp hcomp

/-- A homomorphism killing the native marked lattice and meridians is the
constant-one homomorphism (reviewed NG3), not the identity endomorphism.
This conditional consequence does not assert triviality of the native group. -/
theorem markedHom_eq_one {H : Type u} [Monoid H]
    (f : FundamentalGroup (Space 0) markedPoint →* H)
    (hL : ∀ w : Multiplicative PeriodLattice,
      f (regularLatticeImage
        PeriodFamily.Meridians.normalizedRegularMeridianBasepoint w) = 1)
    (hM : ∀ b : Bool, f (markedMeridian b) = 1) :
    f = 1 := by
  apply markedHom_ext f (1 : FundamentalGroup (Space 0) markedPoint →* H)
  · intro w
    exact hL w
  · intro b
    exact hM b

end NativeMarkedDetermination

section NativeAmbientCommutativity

open scoped Matrix

/-- Any two elements of the actual marked native fundamental group commute.
The marked lattice formula, first ε commutation, ordered meridian product
and marked determination supply the FREE determining-family theorem.
Its reviewed argument makes the positive lattice generator central, then
the first meridian, then every element (NG0/NG2 and NG8–NG10 of
`CENTER_NATIVE_GENERATION_TEXTBOOK.md`). This does not assert triviality. -/
theorem marked_all_commute
    (a b : FundamentalGroup (Space 0) markedPoint) : Commute a b := by
  let φ : Multiplicative (Fin 4 → ℤ) →* FundamentalGroup (Space 0) markedPoint :=
    regularLatticeImage PeriodFamily.Meridians.normalizedRegularMeridianBasepoint
  let x : FundamentalGroup (Space 0) markedPoint := markedMeridian false
  let y : FundamentalGroup (Space 0) markedPoint := markedMeridian true
  have hext : ∀ f g : FundamentalGroup (Space 0) markedPoint →*
      FundamentalGroup (Space 0) markedPoint,
      (∀ w : Multiplicative (Fin 4 → ℤ), f (φ w) = g (φ w)) →
      f x = g x → f y = g y → f = g := by
    intro f g hL hx hy
    apply markedHom_ext f g hL
    intro b
    cases b with
    | false => exact hx
    | true => exact hy
  have hpow : ∀ z : Fin 4 → ℤ,
      φ (Multiplicative.ofAdd z) =
        φ (Multiplicative.ofAdd (![1, 2, -4, 0] : Fin 4 → ℤ)) ^ z 0 := by
    intro z
    exact markedLatticeImage_eq_zpow_gamma z
  have hcx : Commute
      (φ (Multiplicative.ofAdd (![1, 2, -4, 0] : Fin 4 → ℤ))) x :=
    markedLatticeEpsilon_commute_first
  have hxy : x * y = 1 := markedMeridian_product_eq_one
  exact DeterminingFamily.commute_all_of_lattice_image_eq_zpow φ x y hext hpow hcx hxy a b

end NativeAmbientCommutativity

section NativeEllipticInsertion

open SpecialPeriods.Threefold.CuspAttaching
open SpecialPeriods.Threefold.EllipticGeometry

attribute [local instance]
  SpecialPeriods.Threefold.specialRegularFamilyChartedSpace
  SpecialPeriods.Threefold.specialEllipticPieceChartedSpace

/-- The actual finite-cap insertion into the zero-framed native quotient.
This is the native insertion of EP8 in CENTER_NATIVE_ELLIPTIC_POWERS_TEXTBOOK.md. -/
def ellipticPieceInclusion (j : Elliptic.Kind) :
    C(SpecialPeriods.Threefold.EllipticGeometry.LocalSpace j, Space 0) :=
  ⟨(D 0).inclusion (Option.some (Option.some j)),
    ((D 0).inclusion_openEmbedding (Option.some (Option.some j))).continuous⟩

/-- The local attaching point and regular zero-section point have the same native image.
This is the common-point identity of EP8–EP10, using the retained local overlap gauge. -/
theorem ellipticAttachingBasepoint_eq
    (j : Elliptic.Kind) (s₀ : ℂ) (hs₀ : 0 < s₀.im)
    (hr : ‖CuspUniformization.exponential s₀‖ ^ j.order <
      SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j)) :
    ellipticPieceInclusion j (attachingBasepoint j s₀ hs₀ hr) =
      regularPieceInclusion
        (regularData.fundamentalGroupBasepoint (attachingUpstairsPoint j s₀ hs₀ 0)) := by
  calc
    _ = regularPieceInclusion
        (SpecialPeriods.Threefold.specialEllipticOverlap j (attachingLoop j s₀ hs₀ hr 0)) :=
      ((D 0).inclusion_eq_iff (Option.some (Option.some j)) Option.none
        (attachingLoop j s₀ hs₀ hr 0) _).mpr
        ⟨attachingLoop_mem_overlap j s₀ hs₀ hr 0, rfl⟩
    _ = _ := congrArg regularPieceInclusion
      (specialEllipticOverlap_attachingLoop j s₀ hs₀ hr 0)

/-- The native inserted attaching loop is the regular attaching loop at the common point.
EP8–EP10 use pointwise overlap membership and gauge cancellation, with no ambient
commutativity or assertion that the upstairs parameter path closes. -/
theorem ellipticAttachingLoop_eq_regular
    (j : Elliptic.Kind) (s₀ : ℂ) (hs₀ : 0 < s₀.im)
    (hr : ‖CuspUniformization.exponential s₀‖ ^ j.order <
      SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j)) :
    ((attachingLoop j s₀ hs₀ hr).map (ellipticPieceInclusion j).continuous).cast
        (ellipticAttachingBasepoint_eq j s₀ hs₀ hr).symm
        (ellipticAttachingBasepoint_eq j s₀ hs₀ hr).symm =
      (attachingRegularLoop j s₀ hs₀ hr).map regularPieceInclusion.continuous := by
  ext t
  change ellipticPieceInclusion j (attachingLoop j s₀ hs₀ hr t) =
    regularPieceInclusion (regularData.quotient (attachingUpstairsPoint j s₀ hs₀ t, 0))
  calc
    _ = regularPieceInclusion
        (SpecialPeriods.Threefold.specialEllipticOverlap j (attachingLoop j s₀ hs₀ hr t)) :=
      ((D 0).inclusion_eq_iff (Option.some (Option.some j)) Option.none
        (attachingLoop j s₀ hs₀ hr t) _).mpr
        ⟨attachingLoop_mem_overlap j s₀ hs₀ hr t, rfl⟩
    _ = _ := congrArg regularPieceInclusion
      (specialEllipticOverlap_attachingLoop j s₀ hs₀ hr t)

/-- Every local labelled fibre loop inserts as the same regular labelled column loop.
This is the arbitrary-lattice-vector overlap identity of EP8–EP10 at the SAME
common point; subsequent marked transport and finite powers are separate statements. -/
theorem ellipticAttachingFibreLoop_eq_regularColumn
    (j : Elliptic.Kind) (s₀ : ℂ) (hs₀ : 0 < s₀.im)
    (hr : ‖CuspUniformization.exponential s₀‖ ^ j.order <
      SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
    (w : PeriodLattice) :
    ((attachingFibreLoop j s₀ hs₀ hr w).map (ellipticPieceInclusion j).continuous).cast
        (ellipticAttachingBasepoint_eq j s₀ hs₀ hr).symm
        (ellipticAttachingBasepoint_eq j s₀ hs₀ hr).symm =
      (regularColumnLoop (attachingUpstairsPoint j s₀ hs₀ 0) w).map
        regularPieceInclusion.continuous := by
  ext t
  change ellipticPieceInclusion j (attachingFibreLoop j s₀ hs₀ hr w t) =
    regularPieceInclusion (regularColumnLoop (attachingUpstairsPoint j s₀ hs₀ 0) w t)
  rw [regularColumnLoop_apply]
  calc
    _ = regularPieceInclusion
        (SpecialPeriods.Threefold.specialEllipticOverlap j (attachingFibreLoop j s₀ hs₀ hr w t)) :=
      ((D 0).inclusion_eq_iff (Option.some (Option.some j)) Option.none
        (attachingFibreLoop j s₀ hs₀ hr w t) _).mpr
        ⟨attachingFibreLoop_mem_overlap j s₀ hs₀ hr w t, rfl⟩
    _ = _ := congrArg regularPieceInclusion
      (specialEllipticOverlap_attachingFibreLoop j s₀ hs₀ hr w t)

end NativeEllipticInsertion

section NativeEllipticTransport

open SpecialPeriods.Threefold.CuspAttaching
open SpecialPeriods.Threefold.EllipticGeometry

attribute [local instance]
  SpecialPeriods.Threefold.specialRegularFamilyChartedSpace
  SpecialPeriods.Threefold.specialEllipticPieceChartedSpace

/-- The actual attaching class transported to the fixed native marked point.
EP11 uses the retained upstairs tail, actual insertion and its common-point identity. -/
def ellipticTransportedAttachingClass
    (j : Elliptic.Kind) (s₀ : ℂ) (hs₀ : 0 < s₀.im)
    (hr : ‖CuspUniformization.exponential s₀‖ ^ j.order <
      SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j)) :
    FundamentalGroup (Space 0) markedPoint :=
  let p := attachingUpstairsTail j s₀ hs₀
  let q := regularData.zeroSectionPath p
  let η := q.map regularPieceInclusion.continuous
  let T :
      FundamentalGroup (LocalSpace j) (attachingBasepoint j s₀ hs₀ hr) →*
        FundamentalGroup (Space 0) markedPoint :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPath η.symm).toMonoidHom.comp
      (FundamentalGroup.mapOfEq (ellipticPieceInclusion j)
        (ellipticAttachingBasepoint_eq j s₀ hs₀ hr))
  T (FundamentalGroup.fromPath ⟦attachingLoop j s₀ hs₀ hr⟧)


/-- The native transported local cap relation has positive labelled twist.
EP11–EP12 transport every fibre vector through the same upstairs marking before
applying the retained local cap power; no ambient commutativity is required. -/
theorem ellipticTransportedAttachingClass_pow_order
    (j : Elliptic.Kind) (s₀ : ℂ) (hs₀ : 0 < s₀.im)
    (hr : ‖CuspUniformization.exponential s₀‖ ^ j.order <
      SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j)) :
    ellipticTransportedAttachingClass j s₀ hs₀ hr ^ j.order =
      regularLatticeImage PeriodFamily.Meridians.normalizedRegularMeridianBasepoint
        (Multiplicative.ofAdd j.twist)
 := by
  let p := attachingUpstairsTail j s₀ hs₀
  let q := regularData.zeroSectionPath p
  let η := q.map regularPieceInclusion.continuous
  let T :
      FundamentalGroup (LocalSpace j) (attachingBasepoint j s₀ hs₀ hr) →*
        FundamentalGroup (Space 0) markedPoint :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPath η.symm).toMonoidHom.comp
      (FundamentalGroup.mapOfEq (ellipticPieceInclusion j)
        (ellipticAttachingBasepoint_eq j s₀ hs₀ hr))
  have hfibre : ∀ w : PeriodLattice,
      T (FundamentalGroup.fromPath ⟦attachingFibreLoop j s₀ hs₀ hr w⟧) =
        regularLatticeImage PeriodFamily.Meridians.normalizedRegularMeridianBasepoint
          (Multiplicative.ofAdd w) := by
    intro w
    have hlocal :
        FundamentalGroup.mapOfEq (ellipticPieceInclusion j)
            (ellipticAttachingBasepoint_eq j s₀ hs₀ hr)
            (FundamentalGroup.fromPath ⟦attachingFibreLoop j s₀ hs₀ hr w⟧) =
          FundamentalGroup.map regularPieceInclusion
            (regularData.fundamentalGroupBasepoint (attachingUpstairsPoint j s₀ hs₀ 0))
            (regularData.latticeFundamentalGroupHom (attachingUpstairsPoint j s₀ hs₀ 0)
              (Multiplicative.ofAdd w)) := by
      calc
        _ = FundamentalGroup.fromPath
            ⟦((attachingFibreLoop j s₀ hs₀ hr w).map
              (ellipticPieceInclusion j).continuous).cast
              (ellipticAttachingBasepoint_eq j s₀ hs₀ hr).symm
              (ellipticAttachingBasepoint_eq j s₀ hs₀ hr).symm⟧ :=
          FundamentalGroup.mapOfEq_apply (ellipticPieceInclusion j)
            (ellipticAttachingBasepoint_eq j s₀ hs₀ hr)
            (FundamentalGroup.fromPath ⟦attachingFibreLoop j s₀ hs₀ hr w⟧)
        _ = FundamentalGroup.fromPath
            ⟦(regularColumnLoop (attachingUpstairsPoint j s₀ hs₀ 0) w).map
              regularPieceInclusion.continuous⟧ :=
          congrArg (fun γ => FundamentalGroup.fromPath ⟦γ⟧)
            (ellipticAttachingFibreLoop_eq_regularColumn j s₀ hs₀ hr w)
        _ = FundamentalGroup.map regularPieceInclusion
            (regularData.fundamentalGroupBasepoint (attachingUpstairsPoint j s₀ hs₀ 0))
            (FundamentalGroup.fromPath
              ⟦regularColumnLoop (attachingUpstairsPoint j s₀ hs₀ 0) w⟧) := rfl
        _ = _ := congrArg
          (FundamentalGroup.map regularPieceInclusion
            (regularData.fundamentalGroupBasepoint (attachingUpstairsPoint j s₀ hs₀ 0)))
          (regularColumnLoop_class (attachingUpstairsPoint j s₀ hs₀ 0) w)
    have hreverse : regularData.zeroSectionPath p.symm = q.symm := by
      ext t
      rfl
    have hmark :
        FundamentalGroup.fundamentalGroupMulEquivOfPath q.symm
          (regularData.latticeFundamentalGroupHom (attachingUpstairsPoint j s₀ hs₀ 0)
            (Multiplicative.ofAdd w)) =
          regularData.latticeFundamentalGroupHom
            PeriodFamily.Meridians.normalizedRegularMeridianBasepoint (Multiplicative.ofAdd w) := by
      rw [← hreverse]
      exact regularData.latticeFundamentalGroupHom_baseChange p.symm (Multiplicative.ofAdd w)
    have hnatural := FundamentalGroup.basepointChange_naturality_apply
      regularPieceInclusion q.symm
      (regularData.latticeFundamentalGroupHom (attachingUpstairsPoint j s₀ hs₀ 0)
        (Multiplicative.ofAdd w))
    change FundamentalGroup.fundamentalGroupMulEquivOfPath η.symm
      (FundamentalGroup.mapOfEq (ellipticPieceInclusion j)
        (ellipticAttachingBasepoint_eq j s₀ hs₀ hr)
        (FundamentalGroup.fromPath ⟦attachingFibreLoop j s₀ hs₀ hr w⟧)) = _
    rw [hlocal]
    change FundamentalGroup.fundamentalGroupMulEquivOfPath
      (q.map regularPieceInclusion.continuous).symm _ = _
    exact hnatural.trans (congrArg
      (FundamentalGroup.map regularPieceInclusion
        (regularData.fundamentalGroupBasepoint
          PeriodFamily.Meridians.normalizedRegularMeridianBasepoint)) hmark)
  change T (FundamentalGroup.fromPath ⟦attachingLoop j s₀ hs₀ hr⟧) ^ j.order = _
  rw [← map_pow, attachingLoop_pow_order]
  exact hfibre j.twist

/-- The same transported attaching class is the actual base zero-section image.
EP13 preserves the upstairs tail and its written whisker order, using the native
overlap identity rather than a global comparison or marked-meridian equation. -/
theorem ellipticTransportedAttachingClass_eq_baseSection
    (j : Elliptic.Kind) (s₀ : ℂ) (hs₀ : 0 < s₀.im)
    (hr : ‖CuspUniformization.exponential s₀‖ ^ j.order <
      SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j)) :
    ellipticTransportedAttachingClass j s₀ hs₀ hr =
      ((FundamentalGroup.map regularPieceInclusion
          SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint).comp
        (FundamentalGroup.map
          (⟨regularData.zeroSection, regularData.zeroSection_continuous⟩ :
            C(SpecialPeriods.TriangleRegularQuotient,
              SpecialPeriods.Threefold.SpecialRegularFamily))
          (SpecialPeriods.triangleRegularProject
            PeriodFamily.Meridians.normalizedRegularMeridianBasepoint)))
        (FundamentalGroup.fromPath
          ⟦(attachingBaseTail j s₀ hs₀).trans
            ((attachingRegularBaseLoop j s₀ hs₀ hr).trans
              (attachingBaseTail j s₀ hs₀).symm)⟧) := by
  let p := attachingUpstairsTail j s₀ hs₀
  let q := regularData.zeroSectionPath p
  let η := q.map regularPieceInclusion.continuous
  let T :
      FundamentalGroup (LocalSpace j) (attachingBasepoint j s₀ hs₀ hr) →*
        FundamentalGroup (Space 0) markedPoint :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPath η.symm).toMonoidHom.comp
      (FundamentalGroup.mapOfEq (ellipticPieceInclusion j)
        (ellipticAttachingBasepoint_eq j s₀ hs₀ hr))
  have hlocal :
      FundamentalGroup.mapOfEq (ellipticPieceInclusion j)
          (ellipticAttachingBasepoint_eq j s₀ hs₀ hr)
          (FundamentalGroup.fromPath ⟦attachingLoop j s₀ hs₀ hr⟧) =
        FundamentalGroup.fromPath
          ⟦(attachingRegularLoop j s₀ hs₀ hr).map regularPieceInclusion.continuous⟧ := by
    calc
      _ = FundamentalGroup.fromPath
          ⟦((attachingLoop j s₀ hs₀ hr).map (ellipticPieceInclusion j).continuous).cast
            (ellipticAttachingBasepoint_eq j s₀ hs₀ hr).symm
            (ellipticAttachingBasepoint_eq j s₀ hs₀ hr).symm⟧ :=
        FundamentalGroup.mapOfEq_apply (ellipticPieceInclusion j)
          (ellipticAttachingBasepoint_eq j s₀ hs₀ hr)
          (FundamentalGroup.fromPath ⟦attachingLoop j s₀ hs₀ hr⟧)
      _ = _ := congrArg (fun γ => FundamentalGroup.fromPath ⟦γ⟧)
        (ellipticAttachingLoop_eq_regular j s₀ hs₀ hr)
  have hbase : q = (attachingBaseTail j s₀ hs₀).map regularData.zeroSection_continuous := by
    ext t
    rfl
  have hwhisker (γ : Path
      (regularPieceInclusion (regularData.fundamentalGroupBasepoint (attachingUpstairsPoint j s₀ hs₀ 0)))
      (regularPieceInclusion (regularData.fundamentalGroupBasepoint (attachingUpstairsPoint j s₀ hs₀ 0)))) :
      FundamentalGroup.fundamentalGroupMulEquivOfPath η.symm (FundamentalGroup.fromPath ⟦γ⟧) =
        FundamentalGroup.fromPath ⟦η.trans (γ.trans η.symm)⟧ := by
    change FundamentalGroup.fromPath ⟦η.symm.symm.trans (γ.trans η.symm)⟧ = _
    rw [Path.symm_symm]
  have hregularWhisker :
      q.trans ((attachingRegularLoop j s₀ hs₀ hr).trans q.symm) =
        ((attachingBaseTail j s₀ hs₀).trans
            ((attachingRegularBaseLoop j s₀ hs₀ hr).trans
              (attachingBaseTail j s₀ hs₀).symm)).map regularData.zeroSection_continuous := by
    let σ : C(SpecialPeriods.TriangleRegularQuotient,
        SpecialPeriods.Threefold.SpecialRegularFamily) :=
      ⟨regularData.zeroSection, regularData.zeroSection_continuous⟩
    have hbase' : q = (attachingBaseTail j s₀ hs₀).map σ.continuous := hbase
    have hloop' : attachingRegularLoop j s₀ hs₀ hr =
        (attachingRegularBaseLoop j s₀ hs₀ hr).map σ.continuous :=
      attachingRegularLoop_eq_zeroSection j s₀ hs₀ hr
    change q.trans ((attachingRegularLoop j s₀ hs₀ hr).trans q.symm) =
      ((attachingBaseTail j s₀ hs₀).trans
        ((attachingRegularBaseLoop j s₀ hs₀ hr).trans
          (attachingBaseTail j s₀ hs₀).symm)).map σ.continuous
    rw [hbase', hloop']
    simp only [Path.map_trans]
    rfl
  change FundamentalGroup.fundamentalGroupMulEquivOfPath η.symm
    (FundamentalGroup.mapOfEq (ellipticPieceInclusion j)
      (ellipticAttachingBasepoint_eq j s₀ hs₀ hr)
      (FundamentalGroup.fromPath ⟦attachingLoop j s₀ hs₀ hr⟧)) = _
  rw [hlocal, hwhisker]
  change FundamentalGroup.fromPath
    ⟦η.trans (((attachingRegularLoop j s₀ hs₀ hr).map
      regularPieceInclusion.continuous).trans η.symm)⟧ =
    FundamentalGroup.fromPath
      ⟦(((attachingBaseTail j s₀ hs₀).trans
        ((attachingRegularBaseLoop j s₀ hs₀ hr).trans
          (attachingBaseTail j s₀ hs₀).symm)).map
            regularData.zeroSection_continuous).map regularPieceInclusion.continuous⟧
  apply congrArg (fun γ => FundamentalGroup.fromPath ⟦γ⟧)
  rw [← hregularWhisker]
  exact (Path.map_trans q ((attachingRegularLoop j s₀ hs₀ hr).trans q.symm)
    regularPieceInclusion.continuous).trans
    (congrArg (fun γ => (q.map regularPieceInclusion.continuous).trans γ)
      (Path.map_trans (attachingRegularLoop j s₀ hs₀ hr) q.symm
        regularPieceInclusion.continuous)) |>.symm

end NativeEllipticTransport

section NativeEllipticMarkedPowers

open SpecialPeriods.Threefold.CuspAttaching
open SpecialPeriods.Threefold.EllipticGeometry

attribute [local instance]
  SpecialPeriods.Threefold.specialRegularFamilyChartedSpace
  SpecialPeriods.Threefold.specialEllipticPieceChartedSpace

/-- The two actual marked finite-cap powers share the existing normalization flag.
EP14–EP17 of CENTER_NATIVE_ELLIPTIC_POWERS_TEXTBOOK.md apply the retained
controlled free-loop comparison to the native base-section map and full native
commutativity, then specialize the positive local twists and both flag cases. -/
theorem markedMeridian_finite_powers :
  let c : FundamentalGroup (Space 0) markedPoint :=
    regularLatticeImage PeriodFamily.Meridians.normalizedRegularMeridianBasepoint
      (Multiplicative.ofAdd (![1, 2, -4, 0] : Fin 4 → ℤ))
  let c₀ := if PeriodFamily.Meridians.normalizationReversesMeridians then c else c⁻¹
  markedMeridian false ^ (3 : ℕ) = c₀ ∧ markedMeridian true ^ (4 : ℕ) = c₀⁻¹ := by
  intro c c₀
  have hclass (j : Elliptic.Kind) (s₀ : ℂ) (hs₀ : 0 < s₀.im)
      (hr : ‖CuspUniformization.exponential s₀‖ ^ j.order <
        SpecialPeriods.Threefold.specialBaseCover.radius (Option.some j))
      (hsmall : ‖CuspUniformization.exponential s₀‖ ^ j.order < attachingMeridianRadius j) :
      ellipticTransportedAttachingClass j s₀ hs₀ hr =
        if PeriodFamily.Meridians.normalizationReversesMeridians then
          markedMeridian (attachingMeridianIndex j)
        else (markedMeridian (attachingMeridianIndex j))⁻¹ := by
    let Φ : FundamentalGroup SpecialPeriods.TriangleRegularQuotient
        (SpecialPeriods.triangleRegularProject
          PeriodFamily.Meridians.normalizedRegularMeridianBasepoint) →*
        FundamentalGroup (Space 0) markedPoint :=
      (FundamentalGroup.map regularPieceInclusion
        SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint).comp
        (FundamentalGroup.map
          (⟨regularData.zeroSection, regularData.zeroSection_continuous⟩ :
            C(SpecialPeriods.TriangleRegularQuotient,
              SpecialPeriods.Threefold.SpecialRegularFamily))
          (SpecialPeriods.triangleRegularProject
            PeriodFamily.Meridians.normalizedRegularMeridianBasepoint))
    have hcomm : ∀ g h : FundamentalGroup (Space 0) markedPoint, Commute g h :=
      marked_all_commute
    have hsection (b : Bool) :
        Φ (PeriodFamily.Meridians.compatibleRegularMeridianClass b) = markedMeridian b := rfl
    have hbase : ellipticTransportedAttachingClass j s₀ hs₀ hr =
        Φ (FundamentalGroup.fromPath
          ⟦(attachingBaseTail j s₀ hs₀).trans
            ((attachingRegularBaseLoop j s₀ hs₀ hr).trans
              (attachingBaseTail j s₀ hs₀).symm)⟧) :=
      ellipticTransportedAttachingClass_eq_baseSection j s₀ hs₀ hr
    have hwhisker :
        Φ (FundamentalGroup.fromPath
          ⟦(attachingBaseTail j s₀ hs₀).trans
            ((attachingRegularBaseLoop j s₀ hs₀ hr).trans
              (attachingBaseTail j s₀ hs₀).symm)⟧) =
        if PeriodFamily.Meridians.normalizationReversesMeridians then
          Φ (PeriodFamily.Meridians.compatibleRegularMeridianClass (attachingMeridianIndex j))
        else (Φ (PeriodFamily.Meridians.compatibleRegularMeridianClass
          (attachingMeridianIndex j)))⁻¹ :=
      attachingMeridian_map_whisker j s₀ hs₀ hr hsmall
        (attachingBaseTail j s₀ hs₀) Φ hcomm
    exact (hbase.trans hwhisker).trans
      (congrArg (fun g : FundamentalGroup (Space 0) markedPoint =>
        if PeriodFamily.Meridians.normalizationReversesMeridians then g else g⁻¹)
        (hsection (attachingMeridianIndex j)))
  have hpower (j : Elliptic.Kind) :
      (if PeriodFamily.Meridians.normalizationReversesMeridians then
        markedMeridian (attachingMeridianIndex j)
      else (markedMeridian (attachingMeridianIndex j))⁻¹) ^ j.order =
        regularLatticeImage PeriodFamily.Meridians.normalizedRegularMeridianBasepoint
          (Multiplicative.ofAdd j.twist) := by
    have hA := hclass j (chosenAttachingParameter j) (chosenAttachingParameter_im_pos j)
      (chosenAttachingParameter_filling_bound j) (chosenAttachingParameter_bound j)
    have hP := ellipticTransportedAttachingClass_pow_order j (chosenAttachingParameter j)
      (chosenAttachingParameter_im_pos j) (chosenAttachingParameter_filling_bound j)
    exact (congrArg (fun g : FundamentalGroup (Space 0) markedPoint =>
      g ^ j.order) hA).symm.trans hP
  have hthree :
      (if PeriodFamily.Meridians.normalizationReversesMeridians then
        markedMeridian false else (markedMeridian false)⁻¹) ^ (3 : ℕ) = c :=
    hpower .three
  have hfourLattice :
      regularLatticeImage PeriodFamily.Meridians.normalizedRegularMeridianBasepoint
        (Multiplicative.ofAdd Elliptic.Kind.four.twist) = c ^ (-1 : ℤ) :=
    markedLatticeImage_eq_zpow_gamma Elliptic.Kind.four.twist
  have hfour :
      (if PeriodFamily.Meridians.normalizationReversesMeridians then
        markedMeridian true else (markedMeridian true)⁻¹) ^ (4 : ℕ) = c⁻¹ :=
    (hpower .four).trans (hfourLattice.trans (zpow_neg_one c))
  cases hflag : PeriodFamily.Meridians.normalizationReversesMeridians with
  | false =>
    simp only [hflag, Bool.false_eq_true, ↓reduceIte, inv_pow] at hthree hfour
    have hx : markedMeridian false ^ (3 : ℕ) = c⁻¹ := by
      exact (inv_inv (markedMeridian false ^ (3 : ℕ))).symm.trans
        (congrArg (fun g : FundamentalGroup (Space 0) markedPoint => g⁻¹) hthree)
    have hy : markedMeridian true ^ (4 : ℕ) = c := by
      exact ((inv_inv (markedMeridian true ^ (4 : ℕ))).symm.trans
        (congrArg (fun g : FundamentalGroup (Space 0) markedPoint => g⁻¹) hfour)).trans
        (inv_inv c)
    simpa only [c₀, hflag, Bool.false_eq_true, ↓reduceIte, inv_inv] using And.intro hx hy
  | true =>
    simp only [hflag, ↓reduceIte] at hthree hfour
    simpa only [c₀, hflag, ↓reduceIte] using And.intro hthree hfour

end NativeEllipticMarkedPowers

section NativeMarkedTriviality

open scoped Matrix

/-- Every element of the actual zero-framing marked fundamental group is the
identity. The native residual relations kill both meridians and the positive
lattice generator, hence all integer lattice images; marked determination
then identifies the identity endomorphism with the constant-one map.
Source: CENTER_NATIVE_TRIVIALITY_TEXTBOOK.md, reviewed NT2–NT5. -/
theorem markedFundamentalGroup_eq_one
    (a : FundamentalGroup (Space 0) markedPoint) : a = 1 := by
  let G := FundamentalGroup (Space 0) markedPoint
  let c : G :=
    regularLatticeImage PeriodFamily.Meridians.normalizedRegularMeridianBasepoint
      (Multiplicative.ofAdd (![1, 2, -4, 0] : Fin 4 → ℤ))
  let c₀ : G :=
    if PeriodFamily.Meridians.normalizationReversesMeridians then c else c⁻¹
  have hpowers : markedMeridian false ^ (3 : ℕ) = c₀ ∧
      markedMeridian true ^ (4 : ℕ) = c₀⁻¹ := markedMeridian_finite_powers
  have horiented : c₀ = 1 ∧ markedMeridian false = 1 ∧ markedMeridian true = 1 :=
    ResidualRelations.eq_one_of_mul_eq_one_cube_fourth c₀
      (markedMeridian false) (markedMeridian true)
      markedMeridian_product_eq_one hpowers.1 hpowers.2
  have hc : c = 1 := by
    have hc₀ := horiented.1
    cases hflag : PeriodFamily.Meridians.normalizationReversesMeridians with
    | false =>
      have hinv : c⁻¹ = 1 := by
        simpa only [c₀, hflag, Bool.false_eq_true, ↓reduceIte] using hc₀
      exact inv_eq_one.mp hinv
    | true =>
      simpa only [c₀, hflag, ↓reduceIte] using hc₀
  have hL (v : PeriodLattice) :
      (regularLatticeImage PeriodFamily.Meridians.normalizedRegularMeridianBasepoint
        (Multiplicative.ofAdd v) : G) = 1 := by
    have hformula :
        (regularLatticeImage PeriodFamily.Meridians.normalizedRegularMeridianBasepoint
          (Multiplicative.ofAdd v) : G) = c ^ γ v :=
      markedLatticeImage_eq_zpow_gamma v
    rw [hc, one_zpow] at hformula
    exact hformula
  have hid : MonoidHom.id G = (1 : G →* G) := by
    apply markedHom_eq_one (MonoidHom.id G)
    · intro w
      exact hL (Multiplicative.toAdd w)
    · intro b
      cases b with
      | false => exact horiented.2.1
      | true => exact horiented.2.2
  exact DFunLike.congr_fun hid a

end NativeMarkedTriviality

/-- The actual zero-framing native Center is simply connected: its full native
cover gives path connectedness, and its fundamental group at the same marked
point is trivial. Apply the FREE based-group criterion (reviewed SC0–SC2 of
CENTER_NATIVE_SIMPLE_CONNECTIVITY_TEXTBOOK.md). -/
theorem zero_simplyConnectedSpace : SimplyConnectedSpace (Space 0) := by
  let _ : PathConnectedSpace (Space 0) := by
    apply pathConnectedSpace_iff_univ.mpr
    have h := partialPatch_isPathConnected 0 Finset.univ
    rw [partialPatch_univ] at h
    exact h
  exact FundamentalGroup.simplyConnectedSpace_of_eq_one markedPoint
    markedFundamentalGroup_eq_one

end W4W1.CenterNativeFundamentalGroup
