/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/

import Hopf.Proof.LCP.BoundaryTopology
import Hopf.Proof.LCP.GlobalAssembly
import Hopf.Proof.LCP.LocalModels
import W4W1.ConcreteGammaConsumer

/-!
# The first honest topological center family

This charged module changes the cusp-to-regular transition by the faithful primitive-gamma shear.
It constructs the shear on the actual punctured cusp piece and does not package any unproved
realization claim into a structure field.  The result is a topological quotient family with a
charted-space atlas and continuous projection, not a smooth or complex-manifold realization.
-/

open Set Function Topology

noncomputable section

namespace W4W1.CenterFamily



attribute [local instance] SpecialPeriods.triangleCompactifiedChartedSpace
  SpecialPeriods.Threefold.specialCuspPieceChartedSpace
  SpecialPeriods.Threefold.specialRegularFamilyChartedSpace
  SpecialPeriods.Threefold.specialEllipticPieceChartedSpace
  SpecialPeriods.Threefold.localPieceChartedSpace
  SpecialPeriods.Threefold.localPiece_nonempty
  SpecialPeriods.Threefold.localPiece_t2Space
  SpecialPeriods.Threefold.localPiece_secondCountable
  SpecialPeriods.Threefold.localPiece_isManifold

abbrev CuspData : SpecialPeriods.CuspFamily.Data :=
  ThreefoldOverlapMappingTorus.Cusp.specialData

abbrev CuspBoundary := ThreefoldOverlapMappingTorus.Cusp.Boundary

abbrev CuspPuncturedPiece :=
  ThreefoldOverlapMappingTorus.Cusp.SpecialPuncturedPiece

/-- The primitive-gamma shear, constant in the existing cusp-height coordinate. -/
def heightBoundaryShear (ell : ℤ) :
    ThreefoldOverlapMappingTorus.Cusp.Height CuspData.radius × CuspBoundary ≃ₜ
      ThreefoldOverlapMappingTorus.Cusp.Height CuspData.radius × CuspBoundary :=
  (Homeomorph.refl _).prodCongr (W4W1.CuspGammaFraming.gammaShear ell)

/-- The height-product shear conjugated to the actual punctured analytic cusp quotient. -/
def puncturedQuotientShear (ell : ℤ) :
    CuspUniformization.PuncturedQuotient CuspData.correction CuspData.radius ≃ₜ
      CuspUniformization.PuncturedQuotient CuspData.correction CuspData.radius :=
  ((ThreefoldOverlapMappingTorus.Cusp.puncturedProductHomeomorph CuspData).trans
      (heightBoundaryShear ell)).trans
    (ThreefoldOverlapMappingTorus.Cusp.puncturedProductHomeomorph CuspData).symm

/-- The same shear on the exact punctured local piece used by `GlobalAssembly`. -/
def puncturedPieceShear (ell : ℤ) : CuspPuncturedPiece ≃ₜ CuspPuncturedPiece :=
  (ThreefoldOverlapMappingTorus.Cusp.specialPuncturedHomeomorph.trans
      (puncturedQuotientShear ell)).trans
    ThreefoldOverlapMappingTorus.Cusp.specialPuncturedHomeomorph.symm

/-- At zero framing, conjugating the gamma shear gives the identity on the punctured piece. -/
theorem puncturedPieceShear_zero : puncturedPieceShear 0 = Homeomorph.refl _ := by
  ext x
  simp [puncturedPieceShear, puncturedQuotientShear, heightBoundaryShear]

theorem puncturedProduct_projection_symm_mk
    (h : ThreefoldOverlapMappingTorus.Cusp.Height CuspData.radius)
    (t : ℝ) (x : RealTorus₄) :
    CuspQuotient.projection CuspData.correction CuspData.radius
        ((ThreefoldOverlapMappingTorus.Cusp.puncturedProductHomeomorph CuspData).symm
          (h, MappingTorus.mk
            ThreefoldOverlapMappingTorus.Cusp.monodromy (t, x))) =
      CuspUniformization.exponential
        (ThreefoldOverlapMappingTorus.Cusp.logPoint
          CuspData.radius CuspData.radius_pos t h) := by
  change
    CuspQuotient.projection CuspData.correction CuspData.radius
        (ThreefoldOverlapMappingTorus.Cusp.puncturedFamilyHomeomorph CuspData
          ((ThreefoldOverlapMappingTorus.Cusp.familyProductHomeomorph CuspData).symm
            (h, MappingTorus.mk
              ThreefoldOverlapMappingTorus.Cusp.monodromy (t, x)))) = _
  rw [ThreefoldOverlapMappingTorus.Cusp.familyProductHomeomorph_symm_mk,
    ThreefoldOverlapMappingTorus.Cusp.puncturedFamilyHomeomorph_base,
    SpecialPeriods.CuspFamily.Data.projection_quotient]
  rfl

theorem puncturedQuotientShear_projection (ell : ℤ)
    (q : CuspUniformization.PuncturedQuotient CuspData.correction CuspData.radius) :
    CuspQuotient.projection CuspData.correction CuspData.radius
        (puncturedQuotientShear ell q) =
      CuspQuotient.projection CuspData.correction CuspData.radius q := by
  let E := ThreefoldOverlapMappingTorus.Cusp.puncturedProductHomeomorph CuspData
  obtain ⟨p, rfl⟩ := E.symm.surjective q
  rcases p with ⟨h, b⟩
  obtain ⟨p, hp⟩ := MappingTorus.mk_surjective
    ThreefoldOverlapMappingTorus.Cusp.monodromy b
  rcases p with ⟨t, x⟩
  subst b
  rw [show puncturedQuotientShear ell
      (E.symm (h, MappingTorus.mk
        ThreefoldOverlapMappingTorus.Cusp.monodromy (t, x))) =
      E.symm (h, W4W1.CuspGammaFraming.gammaShear ell
        (MappingTorus.mk
          ThreefoldOverlapMappingTorus.Cusp.monodromy (t, x))) by
        simp [puncturedQuotientShear, heightBoundaryShear, E]]
  rw [W4W1.CuspGammaFraming.gammaShear_mk, puncturedProduct_projection_symm_mk,
    puncturedProduct_projection_symm_mk]

theorem puncturedPieceShear_projection (ell : ℤ) (x : CuspPuncturedPiece) :
    CuspQuotient.projection CuspData.correction CuspData.radius
        (puncturedPieceShear ell x).val =
      CuspQuotient.projection CuspData.correction CuspData.radius x.val := by
  change
    CuspQuotient.projection CuspData.correction CuspData.radius
        (puncturedQuotientShear ell
          (ThreefoldOverlapMappingTorus.Cusp.specialPuncturedHomeomorph x)).val =
      CuspQuotient.projection CuspData.correction CuspData.radius
        (ThreefoldOverlapMappingTorus.Cusp.specialPuncturedHomeomorph x).val
  exact puncturedQuotientShear_projection ell _

theorem puncturedPieceShear_preserves_base (ell : ℤ) (x : CuspPuncturedPiece) :
    SpecialPeriods.Threefold.specialCuspPieceProjectionToBase
        (puncturedPieceShear ell x).val =
      SpecialPeriods.Threefold.specialCuspPieceProjectionToBase x.val := by
  change
    (SpecialPeriods.Threefold.punctureChart Option.none).symm
        (CuspQuotient.projection CuspData.correction CuspData.radius
          (puncturedPieceShear ell x).val) =
      (SpecialPeriods.Threefold.punctureChart Option.none).symm
        (CuspQuotient.projection CuspData.correction CuspData.radius x.val)
  rw [puncturedPieceShear_projection]

/-- Conjugating to the exact punctured piece does not lose faithfulness of the gamma index. -/
theorem puncturedPieceShear_injective : Function.Injective puncturedPieceShear := by
  intro m n hmn
  apply W4W1.CuspGammaFraming.gammaShear_injective
  apply Homeomorph.ext
  intro b
  let q : CuspPuncturedPiece :=
    ThreefoldOverlapMappingTorus.Cusp.specialPuncturedHomeomorph.symm
      ((ThreefoldOverlapMappingTorus.Cusp.puncturedProductHomeomorph CuspData).symm
        (ThreefoldOverlapMappingTorus.Cusp.specialHeight, b))
  have hq := congrArg
    (fun e : CuspPuncturedPiece ≃ₜ CuspPuncturedPiece =>
      (ThreefoldOverlapMappingTorus.Cusp.puncturedProductHomeomorph CuspData)
        (ThreefoldOverlapMappingTorus.Cusp.specialPuncturedHomeomorph (e q))) hmn
  simpa [q, puncturedPieceShear, puncturedQuotientShear, heightBoundaryShear] using
    congrArg Prod.snd hq

theorem cuspPuncturedPiece_open :
    IsOpen {x : SpecialPeriods.Threefold.SpecialCuspPiece |
      SpecialPeriods.Threefold.specialCuspPieceProjectionToBase x ∈
        SpecialPeriods.Threefold.regularPatch} := by
  change IsOpen
    (SpecialPeriods.Threefold.specialCuspPieceProjectionToBase ⁻¹'
      (SpecialPeriods.Threefold.regularPatch :
        Set SpecialPeriods.TriangleCompactifiedOrbitSpace))
  rw [← SpecialPeriods.Threefold.specialCuspOverlap_source]
  exact SpecialPeriods.Threefold.specialCuspOverlap.open_source

def cuspPuncturedPieceVal :
    CuspPuncturedPiece → SpecialPeriods.Threefold.SpecialCuspPiece :=
  Subtype.val

theorem cuspPuncturedPieceVal_isOpenEmbedding :
    IsOpenEmbedding cuspPuncturedPieceVal :=
  cuspPuncturedPiece_open.isOpenEmbedding_subtypeVal

theorem cuspPuncturedPiece_nonempty : Nonempty CuspPuncturedPiece := by
  let b : CuspBoundary :=
    MappingTorus.mk ThreefoldOverlapMappingTorus.Cusp.monodromy (0, 0)
  exact ⟨ThreefoldOverlapMappingTorus.Cusp.specialBoundaryInclusion b⟩

/-- The punctured-piece shear as an open partial homeomorphism of the ambient cusp piece. -/
def cuspSourceShear (ell : ℤ) :
    OpenPartialHomeomorph SpecialPeriods.Threefold.SpecialCuspPiece
      SpecialPeriods.Threefold.SpecialCuspPiece := by
  letI : Nonempty CuspPuncturedPiece := cuspPuncturedPiece_nonempty
  letI : Nonempty SpecialPeriods.Threefold.SpecialCuspPiece :=
    SpecialPeriods.Threefold.specialCuspPiece_nonempty
  let e : OpenPartialHomeomorph CuspPuncturedPiece
      SpecialPeriods.Threefold.SpecialCuspPiece :=
    (puncturedPieceShear ell).toOpenPartialHomeomorph.trans
      (cuspPuncturedPieceVal_isOpenEmbedding.toOpenPartialHomeomorph cuspPuncturedPieceVal)
  exact e.lift_openEmbedding cuspPuncturedPieceVal_isOpenEmbedding

theorem cuspSourceShear_source (ell : ℤ) :
    (cuspSourceShear ell).source = SpecialPeriods.Threefold.specialCuspOverlap.source := by
  ext x
  simp [cuspSourceShear, cuspPuncturedPieceVal,
    SpecialPeriods.Threefold.specialCuspOverlap_source]

theorem cuspSourceShear_target (ell : ℤ) :
    (cuspSourceShear ell).target = SpecialPeriods.Threefold.specialCuspOverlap.source := by
  ext x
  simp [cuspSourceShear, cuspPuncturedPieceVal,
    SpecialPeriods.Threefold.specialCuspOverlap_source]

theorem cuspSourceShear_apply (ell : ℤ)
    (x : SpecialPeriods.Threefold.SpecialCuspPiece)
    (hx : x ∈ SpecialPeriods.Threefold.specialCuspOverlap.source) :
    cuspSourceShear ell x =
      (puncturedPieceShear ell
        ⟨x, by
          rw [SpecialPeriods.Threefold.specialCuspOverlap_source] at hx
          exact hx⟩).val := by
  let px : CuspPuncturedPiece :=
    ⟨x, by
      rw [SpecialPeriods.Threefold.specialCuspOverlap_source] at hx
      exact hx⟩
  change cuspSourceShear ell (cuspPuncturedPieceVal px) = (puncturedPieceShear ell px).val
  change
    Function.extend cuspPuncturedPieceVal
        (cuspPuncturedPieceVal ∘ (puncturedPieceShear ell))
        (fun _ => SpecialPeriods.Threefold.specialCuspPiece_nonempty.some)
        (cuspPuncturedPieceVal px) =
      cuspPuncturedPieceVal (puncturedPieceShear ell px)
  rw [cuspPuncturedPieceVal_isOpenEmbedding.injective.extend_apply]
  rfl

/-- The ambient zero shear is identity on its source; no off-source assertion is made. -/
theorem cuspSourceShear_zero_apply
    (x : SpecialPeriods.Threefold.SpecialCuspPiece)
    (hx : x ∈ SpecialPeriods.Threefold.specialCuspOverlap.source) :
    cuspSourceShear 0 x = x := by
  rw [cuspSourceShear_apply 0 x hx, puncturedPieceShear_zero]
  rfl

theorem cuspSourceShear_preserves_base (ell : ℤ)
    (x : SpecialPeriods.Threefold.SpecialCuspPiece)
    (hx : x ∈ (cuspSourceShear ell).source) :
    SpecialPeriods.Threefold.specialCuspPieceProjectionToBase (cuspSourceShear ell x) =
      SpecialPeriods.Threefold.specialCuspPieceProjectionToBase x := by
  have hx' : x ∈ SpecialPeriods.Threefold.specialCuspOverlap.source := by
    rw [← cuspSourceShear_source ell]
    exact hx
  rw [cuspSourceShear_apply ell x hx']
  exact puncturedPieceShear_preserves_base ell _

/-- The actual cusp-to-regular transition precomposed by the ambient open gamma shear. -/
def cuspOverlap (ell : ℤ) :
    OpenPartialHomeomorph SpecialPeriods.Threefold.SpecialCuspPiece
      SpecialPeriods.Threefold.SpecialRegularFamily :=
  OpenPartialHomeomorph.trans' (cuspSourceShear ell)
    SpecialPeriods.Threefold.specialCuspOverlap.toOpenPartialHomeomorph
    (cuspSourceShear_target ell)

theorem cuspOverlap_source (ell : ℤ) :
    (cuspOverlap ell).source = SpecialPeriods.Threefold.specialCuspOverlap.source :=
  cuspSourceShear_source ell

theorem cuspOverlap_target (ell : ℤ) :
    (cuspOverlap ell).target = SpecialPeriods.Threefold.specialCuspOverlap.target :=
  rfl

theorem cuspOverlap_preserves_base (ell : ℤ)
    (x : SpecialPeriods.Threefold.SpecialCuspPiece) (hx : x ∈ (cuspOverlap ell).source) :
    SpecialPeriods.Threefold.specialRegularFamilyProjectionToBase (cuspOverlap ell x) =
      SpecialPeriods.Threefold.specialCuspPieceProjectionToBase x := by
  have hs : x ∈ (cuspSourceShear ell).source := hx
  have ht : cuspSourceShear ell x ∈ SpecialPeriods.Threefold.specialCuspOverlap.source := by
    rw [← cuspSourceShear_target ell]
    exact (cuspSourceShear ell).map_source hs
  calc
    SpecialPeriods.Threefold.specialRegularFamilyProjectionToBase (cuspOverlap ell x) =
        SpecialPeriods.Threefold.specialCuspPieceProjectionToBase (cuspSourceShear ell x) :=
      SpecialPeriods.Threefold.specialCuspOverlap_base _ ht
    _ = SpecialPeriods.Threefold.specialCuspPieceProjectionToBase x :=
      cuspSourceShear_preserves_base ell x hs

attribute [local instance] SpecialPeriods.triangleRegularQuotientChartedSpace
  SpecialPeriods.triangleOrbitChartedSpace in
/-- The Center's local base map, assembled from the three concrete piece projections.
Regular and cusp continuity use their quotient receipts directly; the existing elliptic
continuity receipt still depends on properness. -/
def localBaseMap (i : SpecialPeriods.Threefold.Index) :
    C(SpecialPeriods.Threefold.localPiece i,
      SpecialPeriods.TriangleCompactifiedOrbitSpace) where
  toFun x :=
    let projection : (k : SpecialPeriods.Threefold.Index) →
        SpecialPeriods.Threefold.localPiece k →
          SpecialPeriods.Threefold.specialBaseCover.patch k
      | none => SpecialPeriods.Threefold.specialRegularFamilyProjection
      | some none => SpecialPeriods.Threefold.specialCuspPieceProjection
      | some (some j) => SpecialPeriods.Threefold.specialEllipticPieceProjection j
    (projection i x : SpecialPeriods.TriangleCompactifiedOrbitSpace)
  continuous_toFun := by
    cases i with
    | none =>
      exact continuous_subtype_val.comp
        (SpecialPeriods.Threefold.regularBiholomorph.toHomeomorph.continuous.comp
          (SpecialPeriods.Threefold.regularFamilyData SpecialPeriods.specialPeriodMap
            SpecialPeriods.specialPeriodMap_generator₁
            SpecialPeriods.specialPeriodMap_generator₂).projection_continuous)
    | some i => cases i with
      | none =>
        exact continuous_subtype_val.comp
          ((SpecialPeriods.Threefold.specialBaseCover.fillingChart Option.none).symm.toHomeomorph.continuous.comp
            (CuspQuotient.baseMap_continuous SpecialPeriods.specialCuspData.correction
              (SpecialPeriods.Threefold.specialBaseCover.radius Option.none)))
      | some j =>
        apply continuous_subtype_val.comp
        apply (SpecialPeriods.Threefold.specialBaseCover.fillingChart
          (Option.some j)).symm.toHomeomorph.continuous.comp
        exact (continuous_subtype_val.comp
          ((SpecialPeriods.EllipticFilling.fillingProjection_continuous
            SpecialPeriods.specialPeriodMap SpecialPeriods.specialPeriodMap_generator₁
            SpecialPeriods.specialPeriodMap_generator₂ j).comp continuous_subtype_val)).subtype_mk _

/-- The direct Center map preserves the original projection, including its continuous-map type. -/
theorem localBaseMap_eq (i : SpecialPeriods.Threefold.Index) :
    localBaseMap i = SpecialPeriods.Threefold.localBaseMap i := rfl

/-- The exact local overlap family: only the cusp branch changes. -/
def localOverlap (ell : ℤ) :
    (i : SpecialPeriods.Threefold.Puncture) →
      OpenPartialHomeomorph
        (SpecialPeriods.Threefold.localPiece (Option.some i))
        (SpecialPeriods.Threefold.localPiece Option.none)
  | none => cuspOverlap ell
  | some j => (SpecialPeriods.Threefold.specialEllipticOverlap j).toOpenPartialHomeomorph

/-- Zero framing agrees with the original local overlap on its source.
The partial maps' arbitrary off-source extensions are not compared. -/
theorem localOverlap_zero_eqOnSource (i : SpecialPeriods.Threefold.Puncture) :
    (localOverlap 0 i).EqOnSource
      (SpecialPeriods.Threefold.localOverlap i).toOpenPartialHomeomorph := by
  cases i with
  | none =>
      refine ⟨cuspOverlap_source 0, ?_⟩
      intro x hx
      have hx' : x ∈ SpecialPeriods.Threefold.specialCuspOverlap.source := by
        rw [← cuspOverlap_source 0]
        exact hx
      change SpecialPeriods.Threefold.specialCuspOverlap (cuspSourceShear 0 x) =
        SpecialPeriods.Threefold.specialCuspOverlap x
      rw [cuspSourceShear_zero_apply x hx']
  | some j => exact ⟨rfl, fun _ _ => rfl⟩

theorem localOverlap_source_native (ell : ℤ) (i : SpecialPeriods.Threefold.Puncture) :
    (localOverlap ell i).source =
      localBaseMap (Option.some i) ⁻¹'
        (SpecialPeriods.Threefold.specialBaseCover.patch Option.none :
          Set SpecialPeriods.TriangleCompactifiedOrbitSpace) := by
  cases i with
  | none =>
      exact (cuspOverlap_source ell).trans
        SpecialPeriods.Threefold.specialCuspOverlap_source
  | some j =>
      change
        (SpecialPeriods.Threefold.specialEllipticOverlap j).source =
          SpecialPeriods.Threefold.specialEllipticPieceProjectionToBase j ⁻¹'
            (SpecialPeriods.Threefold.regularPatch :
              Set SpecialPeriods.TriangleCompactifiedOrbitSpace)
      exact SpecialPeriods.Threefold.specialEllipticOverlap_source j

/-- Preserve the original rewrite interface for existing overlap consumers. -/
theorem localOverlap_source (ell : ℤ) (i : SpecialPeriods.Threefold.Puncture) :
    (localOverlap ell i).source =
      SpecialPeriods.Threefold.localBaseMap (Option.some i) ⁻¹'
        (SpecialPeriods.Threefold.specialBaseCover.patch Option.none :
          Set SpecialPeriods.TriangleCompactifiedOrbitSpace) :=
  localOverlap_source_native ell i

theorem localOverlap_target (ell : ℤ) (i : SpecialPeriods.Threefold.Puncture) :
    (localOverlap ell i).target =
      localBaseMap Option.none ⁻¹'
        (SpecialPeriods.Threefold.specialBaseCover.patch (Option.some i) :
          Set SpecialPeriods.TriangleCompactifiedOrbitSpace) := by
  cases i with
  | none =>
      exact (cuspOverlap_target ell).trans
        SpecialPeriods.Threefold.specialCuspOverlap_target
  | some j =>
      change
        (SpecialPeriods.Threefold.specialEllipticOverlap j).target =
          SpecialPeriods.Threefold.specialRegularFamilyProjectionToBase ⁻¹'
            (SpecialPeriods.Threefold.specialBaseCover.fillingPatch (Option.some j) :
              Set SpecialPeriods.TriangleCompactifiedOrbitSpace)
      exact SpecialPeriods.Threefold.specialEllipticOverlap_target j

theorem localOverlap_preserves_base (ell : ℤ) (i : SpecialPeriods.Threefold.Puncture)
    (x : SpecialPeriods.Threefold.localPiece (Option.some i))
    (hx : x ∈ (localOverlap ell i).source) :
    localBaseMap Option.none (localOverlap ell i x) =
      localBaseMap (Option.some i) x := by
  cases i with
  | none => exact cuspOverlap_preserves_base ell x hx
  | some j =>
      change
        SpecialPeriods.Threefold.specialRegularFamilyProjectionToBase
            (SpecialPeriods.Threefold.specialEllipticOverlap j x) =
          SpecialPeriods.Threefold.specialEllipticPieceProjectionToBase j x
      exact SpecialPeriods.Threefold.specialEllipticOverlap_base j x hx

/-- Assemble the star directly from its base cover, local pieces, and sheared cusp overlap. -/
def twistedStar (ell : ℤ) :
    SpecialPeriods.Threefold.Star.Input
      SpecialPeriods.TriangleCompactifiedOrbitSpace SpecialPeriods.Threefold.Puncture where
  patch := SpecialPeriods.Threefold.specialBaseCover.patch
  cover := SpecialPeriods.Threefold.specialBaseCover.isOpenCover
  disjoint := SpecialPeriods.Threefold.specialBaseCover.pairwise_disjoint
  piece := SpecialPeriods.Threefold.localPiece
  toBase := localBaseMap
  toBase_mem := SpecialPeriods.Threefold.localProjectionToBase_mem
  overlap := localOverlap ell
  source_eq := localOverlap_source_native ell
  target_eq := localOverlap_target ell
  preserves_base := localOverlap_preserves_base ell

/-- The quotient rebuilt from the sheared transition. -/
abbrev TwistedSpace (ell : ℤ) :=
  (twistedStar ell).toData.Space

section ZeroComparison

open CategoryTheory CategoryTheory.Limits

-- Align the shared piece/index representations when elaborating the two diagrams.
set_option backward.isDefEq.respectTransparency false

/-- The zero-framing transitions agree with the original transitions on their sources. -/
theorem zeroTransition_eqOnSource (i j : SpecialPeriods.Threefold.Index) :
    ((twistedStar 0).toData.transition i j).EqOnSource (SpecialPeriods.Threefold.gluingData.transition i j) := by
  change ((twistedStar 0).transition i j).EqOnSource
    (SpecialPeriods.Threefold.gluingStar.transition i j)
  cases i with
  | none => cases j with
    | none => exact ⟨rfl, fun _ _ => rfl⟩
    | some j => exact (localOverlap_zero_eqOnSource j).symm'
  | some i => cases j with
    | none => exact localOverlap_zero_eqOnSource i
    | some j =>
      by_cases h : i = j
      · subst j
        rw [SpecialPeriods.Threefold.Star.Input.transition_some_self,
          SpecialPeriods.Threefold.Star.Input.transition_some_self]
        exact ⟨rfl, fun _ _ => rfl⟩
      · rw [SpecialPeriods.Threefold.Star.Input.transition_some_some_of_ne _ h,
          SpecialPeriods.Threefold.Star.Input.transition_some_some_of_ne _ h]
        exact (localOverlap_zero_eqOnSource i).trans'
          (localOverlap_zero_eqOnSource j).symm'

/-- Identity on the shared pieces and source-set congruence identify the two gluing diagrams. -/
def zeroDiagramIso : (twistedStar 0).toData.gluing.toGlueData.diagram.multispan ≅
    SpecialPeriods.Threefold.gluingData.gluing.toGlueData.diagram.multispan :=
  NatIso.ofComponents
    (fun k => match k with
      | .left ⟨i, j⟩ => TopCat.isoOfHomeo (Homeomorph.setCongr (zeroTransition_eqOnSource i j).1)
      | .right i => Iso.refl _)
    (by
      intro i j f
      change WalkingMultispan.Hom i j at f
      cases f with
      | id => cases i <;> rfl
      | fst ij => ext x; rfl
      | snd ij =>
        ext x
        exact (zeroTransition_eqOnSource ij.1 ij.2).2 x.property)

/-- The native zero-framing quotient agrees with the original carrier by its local gluing data. -/
def zeroComparison : TwistedSpace 0 ≃ₜ SpecialPeriods.Threefold.Space :=
  TopCat.homeoOfIso (HasColimit.isoOfNatIso zeroDiagramIso)

/-- The zero comparison is the identity on every shared local piece. -/
theorem zeroComparison_inclusion (i : SpecialPeriods.Threefold.Index)
    (x : SpecialPeriods.Threefold.localPiece i) :
    zeroComparison ((twistedStar 0).toData.inclusion i x) = SpecialPeriods.Threefold.gluingData.inclusion i x := by
  have h := HasColimit.isoOfNatIso_ι_hom zeroDiagramIso (.right i)
  exact ConcreteCategory.congr_hom h x

/-- The zero comparison preserves the actual projection to the base. -/
theorem zeroComparison_projection (x : TwistedSpace 0) :
    SpecialPeriods.Threefold.gluingData.projection (zeroComparison x) = (twistedStar 0).toData.projection x := by
  obtain ⟨i, y, rfl⟩ := (twistedStar 0).toData.inclusion_jointly_surjective x
  rw [zeroComparison_inclusion, SpecialPeriods.Threefold.gluingData.projection_inclusion i y,
    (twistedStar 0).toData.projection_inclusion i y]
  rfl

end ZeroComparison

instance instTwistedPieceNonempty (ell : ℤ) (i : (twistedStar ell).toData.J) :
    Nonempty ((twistedStar ell).toData.piece i) := by
  change Nonempty (SpecialPeriods.Threefold.localPiece i)
  exact SpecialPeriods.Threefold.localPiece_nonempty i

instance instTwistedPieceChartedSpace (ell : ℤ) (i : (twistedStar ell).toData.J) :
    ChartedSpace (ℂ × ComplexPlane₂) ((twistedStar ell).toData.piece i) := by
  change ChartedSpace (ℂ × ComplexPlane₂) (SpecialPeriods.Threefold.localPiece i)
  exact SpecialPeriods.Threefold.localPieceChartedSpace i

@[instance_reducible]
def twistedChartedSpace (ell : ℤ) : ChartedSpace (ℂ × ComplexPlane₂) (TwistedSpace ell) :=
  (twistedStar ell).toData.chartedSpace

/--
The native carrier family, rebuilt from the primitive-gamma-sheared cusp transition at every
framing. At zero, `zeroComparison` identifies it with the original gluing construction.
-/
abbrev CenterSpace (ell : ℤ) : TopCat :=
  TopCat.of (TwistedSpace ell)

@[instance_reducible]
def chartedSpace (ell : ℤ) :
    ChartedSpace (ℂ × ComplexPlane₂) (CenterSpace ell) :=
  twistedChartedSpace ell

theorem centerSpace_zero : CenterSpace 0 = TopCat.of (TwistedSpace 0) := rfl

theorem chartedSpace_zero : chartedSpace 0 = twistedChartedSpace 0 := rfl

/-- The native quotient projection at every framing, including zero. -/
def projectionHom (ell : ℤ) :
    CenterSpace ell ⟶ TopCat.of SpecialPeriods.TriangleCompactifiedOrbitSpace :=
  TopCat.ofHom
    ⟨(twistedStar ell).toData.projection,
      (twistedStar ell).toData.projection_continuous⟩

def projection (ell : ℤ) :
    CenterSpace ell → SpecialPeriods.TriangleCompactifiedOrbitSpace :=
  projectionHom ell

/-- Zero comparison preserves the projection; the two carriers are not asserted equal. -/
theorem projection_zero (x : CenterSpace 0) :
    SpecialPeriods.Threefold.projection (zeroComparison x) = projection 0 x :=
  zeroComparison_projection x

theorem projection_continuous (ell : ℤ) : Continuous (projection ell) :=
  (projectionHom ell).hom.continuous

end W4W1.CenterFamily
