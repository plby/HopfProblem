/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import W4W1.CenterProjectionFibres
import Hopf.Proof.LCP.Specialization

/-!
# Coordinate-radius neighborhoods of the actual zero-center cusp fibre

This CHARGED owner transports the variable-radius cusp filling deformation through the cusp patch
of the literal zero-center gluing quotient. Its endpoint is a cofinal family of actual
inverse-image opens homotopy equivalent to the literal cusp fibre, with forward map equal to fibre
inclusion. It makes no sheaf-cohomology, stalk, nearby-cycle, or world-arrow claim.
-/

set_option warningAsError true
set_option autoImplicit false

noncomputable section

open Set Topology
open scoped ContinuousMap

namespace W4W1.CenterCuspRadiusPreimage

open W4W1.CenterFamily

abbrev Base := SpecialPeriods.TriangleCompactifiedOrbitSpace

abbrev cuspPoint : Base := SpecialPeriods.Threefold.puncturePoint none

abbrev cuspIndex : SpecialPeriods.Threefold.Index := Option.some Option.none

abbrev cuspPatch : TopologicalSpace.Opens Base :=
  SpecialPeriods.Threefold.specialBaseCover.fillingPatch none

abbrev cuspPreimage := projection 0 ⁻¹' (cuspPatch : Set Base)

/-- The cusp local-piece chart is the literal cusp-patch preimage in the zero-center family. -/
def cuspPatchPreimageHomeomorph :
    ThreefoldHomologyFinitenessCusp.FullSpace
        ThreefoldOverlapMappingTorus.Cusp.specialData ≃ₜ cuspPreimage :=
  (Homeomorph.refl _ :
      ThreefoldHomologyFinitenessCusp.FullSpace
          ThreefoldOverlapMappingTorus.Cusp.specialData ≃ₜ
        SpecialPeriods.Threefold.localPiece cuspIndex).trans
    ((twistedStar 0).toData.patchHomeomorph cuspIndex)

/-- Projection through the cusp patch chart is the native cusp-piece projection. -/
theorem cuspPatchPreimageHomeomorph_projection
    (x : ThreefoldHomologyFinitenessCusp.FullSpace
      ThreefoldOverlapMappingTorus.Cusp.specialData) :
    projection 0 (cuspPatchPreimageHomeomorph x).1 =
      SpecialPeriods.Threefold.specialCuspPieceProjectionToBase x :=
  (twistedStar 0).toData.projection_inclusion cuspIndex x

abbrev cuspCoordinateDisc (r : ℝ) : TopologicalSpace.Opens Base :=
  SpecialPeriods.Threefold.coordinateDisc
    (SpecialPeriods.Threefold.punctureChart none) r

/-- Native cusp parameter in the special cusp piece agrees with the compactified-base puncture
chart. -/
theorem punctureChart_specialCuspPieceProjectionToBase
    (x : ThreefoldHomologyFinitenessCusp.FullSpace
      ThreefoldOverlapMappingTorus.Cusp.specialData) :
    SpecialPeriods.Threefold.punctureChart none
        (SpecialPeriods.Threefold.specialCuspPieceProjectionToBase x) =
      CuspQuotient.projection ThreefoldOverlapMappingTorus.Cusp.specialData.correction
        ThreefoldOverlapMappingTorus.Cusp.specialData.radius x := by
  change
    SpecialPeriods.Threefold.punctureChart none
        ((SpecialPeriods.Threefold.punctureChart none).symm
          (CuspQuotient.projection ThreefoldOverlapMappingTorus.Cusp.specialData.correction
            ThreefoldOverlapMappingTorus.Cusp.specialData.radius x)) = _
  apply (SpecialPeriods.Threefold.punctureChart none).right_inv
  exact SpecialPeriods.Threefold.specialBaseCover.coordinateBall_subset_target none
    (CuspQuotient.projection_mem_disc
      ThreefoldOverlapMappingTorus.Cusp.specialData.correction
      ThreefoldOverlapMappingTorus.Cusp.specialData.radius x)

theorem specialCuspPieceProjection_mem_coordinateDisc_iff
    (r : ℝ) (x : ThreefoldHomologyFinitenessCusp.FullSpace
      ThreefoldOverlapMappingTorus.Cusp.specialData) :
    SpecialPeriods.Threefold.specialCuspPieceProjectionToBase x ∈
        cuspCoordinateDisc r ↔
      ‖CuspQuotient.projection ThreefoldOverlapMappingTorus.Cusp.specialData.correction
          ThreefoldOverlapMappingTorus.Cusp.specialData.radius x‖ < r := by
  rw [SpecialPeriods.Threefold.mem_coordinateDisc]
  constructor
  · intro hx
    simpa only [Metric.mem_ball, dist_zero_right,
      punctureChart_specialCuspPieceProjectionToBase] using hx.2
  · intro hx
    refine ⟨?_, ?_⟩
    · exact SpecialPeriods.Threefold.specialBaseCover.fillingPatch_subset_chart none
        (SpecialPeriods.Threefold.specialCuspPieceProjection x).property
    · simpa only [Metric.mem_ball, dist_zero_right,
        punctureChart_specialCuspPieceProjectionToBase] using hx

theorem cuspCoordinateDisc_subset_cuspPatch {r : ℝ}
    (hr : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none) :
    cuspCoordinateDisc r ≤ cuspPatch := by
  intro x hx
  change x ∈ SpecialPeriods.Threefold.coordinateDisc
    (SpecialPeriods.Threefold.punctureChart none) r at hx
  change x ∈ SpecialPeriods.Threefold.coordinateDisc
    (SpecialPeriods.Threefold.punctureChart none)
      (SpecialPeriods.Threefold.specialBaseCover.radius none)
  exact ⟨hx.1, Metric.ball_subset_ball hr hx.2⟩

/-- The actual coordinate-disc preimage, displayed inside the full cusp patch. -/
abbrev cuspCoordinatePreimageInPatch (r : ℝ) :=
  {x : cuspPreimage // projection 0 x.1 ∈ cuspCoordinateDisc r}

/-- The literal actual-center preimage of a cusp coordinate disc. -/
abbrev cuspCoordinatePreimage (r : ℝ) :=
  projection 0 ⁻¹' (cuspCoordinateDisc r : Set Base)

def cuspCoordinatePreimageInPatchHomeomorph {r : ℝ}
    (hr : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none) :
    cuspCoordinatePreimageInPatch r ≃ₜ cuspCoordinatePreimage r where
  toFun x := ⟨x.1.1, x.property⟩
  invFun x := ⟨⟨x.1, cuspCoordinateDisc_subset_cuspPatch hr x.property⟩, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- A smaller native cusp quotient is the corresponding coordinate-disc preimage inside the
literal cusp patch. -/
def smallerQuotientPreimageHomeomorph {r : ℝ}
    (hr : r ≤ ThreefoldOverlapMappingTorus.Cusp.specialData.radius) :
    CuspQuotient.QuotientSpace
        ThreefoldOverlapMappingTorus.Cusp.specialData.correction r ≃ₜ
      cuspCoordinatePreimageInPatch r :=
  (CuspCentralHomology.openQuotientRadiusHomeomorph
      ThreefoldOverlapMappingTorus.Cusp.specialData.correction
      hr
      ThreefoldOverlapMappingTorus.Cusp.specialData.holomorphic).trans
    ((cuspPatchPreimageHomeomorph.subtype
      (p := fun x =>
        ‖CuspQuotient.projection ThreefoldOverlapMappingTorus.Cusp.specialData.correction
          ThreefoldOverlapMappingTorus.Cusp.specialData.radius x‖ < r)
      (q := fun x => projection 0 x.1 ∈ cuspCoordinateDisc r)
      (fun x => by
        rw [cuspPatchPreimageHomeomorph_projection]
        exact (specialCuspPieceProjection_mem_coordinateDisc_iff r x).symm)))

/-- A smaller native cusp quotient is the literal zero-center inverse image of the corresponding
base coordinate disc. -/
def smallerQuotientActualPreimageHomeomorph {r : ℝ}
    (hr : r ≤ ThreefoldOverlapMappingTorus.Cusp.specialData.radius) :
    CuspQuotient.QuotientSpace
        ThreefoldOverlapMappingTorus.Cusp.specialData.correction r ≃ₜ
      cuspCoordinatePreimage r :=
  (smallerQuotientPreimageHomeomorph hr).trans
    (cuspCoordinatePreimageInPatchHomeomorph
      (show r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none from hr))

/-! ## The literal cusp fibre -/

abbrev cuspFibre := projection 0 ⁻¹' {cuspPoint}

abbrev cuspPieceZeroFibre :=
  CuspRetraction.QuotientCentralFibre
    ThreefoldOverlapMappingTorus.Cusp.specialData.correction
    ThreefoldOverlapMappingTorus.Cusp.specialData.radius

theorem specialCuspPieceProjection_eq_cuspPoint_iff
    (x : ThreefoldHomologyFinitenessCusp.FullSpace
      ThreefoldOverlapMappingTorus.Cusp.specialData) :
    SpecialPeriods.Threefold.specialCuspPieceProjectionToBase x = cuspPoint ↔
      CuspQuotient.projection ThreefoldOverlapMappingTorus.Cusp.specialData.correction
        ThreefoldOverlapMappingTorus.Cusp.specialData.radius x = 0 := by
  constructor
  · intro h
    have h' := congrArg (SpecialPeriods.Threefold.punctureChart none) h
    simpa only [punctureChart_specialCuspPieceProjectionToBase,
      SpecialPeriods.Threefold.punctureChart_point] using h'
  · intro h
    apply (SpecialPeriods.Threefold.specialBaseCover.chart_eq_zero_iff none
      (SpecialPeriods.Threefold.specialCuspPieceProjection x).property).mp
    change SpecialPeriods.Threefold.punctureChart none
      (SpecialPeriods.Threefold.specialCuspPieceProjectionToBase x) = 0
    rw [punctureChart_specialCuspPieceProjectionToBase]
    exact h

abbrev cuspFibreInPatch :=
  {x : cuspPreimage // projection 0 x.1 = cuspPoint}

def cuspPieceZeroFibreInPatchHomeomorph :
    cuspPieceZeroFibre ≃ₜ cuspFibreInPatch :=
  cuspPatchPreimageHomeomorph.subtype
    (p := fun x =>
      CuspQuotient.projection ThreefoldOverlapMappingTorus.Cusp.specialData.correction
        ThreefoldOverlapMappingTorus.Cusp.specialData.radius x = 0)
    (q := fun x => projection 0 x.1 = cuspPoint)
    (fun x => by
      rw [cuspPatchPreimageHomeomorph_projection]
      exact (specialCuspPieceProjection_eq_cuspPoint_iff x).symm)

def cuspFibreInPatchHomeomorph : cuspFibreInPatch ≃ₜ cuspFibre where
  toFun x := ⟨x.1.1, x.property⟩
  invFun x :=
    ⟨⟨x.1, by
      change projection 0 x.1 ∈ cuspPatch
      rw [x.property]
      exact SpecialPeriods.Threefold.specialBaseCover.point_mem_fillingPatch none⟩,
      x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk continuous_subtype_val

/-- The native central cusp fibre is homeomorphic to the literal global zero-center fibre. -/
def cuspPieceZeroFibreHomeomorph : cuspPieceZeroFibre ≃ₜ cuspFibre :=
  cuspPieceZeroFibreInPatchHomeomorph.trans cuspFibreInPatchHomeomorph

theorem exists_cuspCoordinateDisc_subset
    (U : TopologicalSpace.Opens Base) (hcU : cuspPoint ∈ U) :
    ∃ r : ℝ,
      0 < r ∧
      r < SpecialPeriods.Threefold.specialBaseCover.radius none ∧
      cuspCoordinateDisc r ≤ U := by
  obtain ⟨r, hrpos, hr, _hball, hrU⟩ :=
    SpecialPeriods.Threefold.exists_coordinateDisc_subset
      (SpecialPeriods.Threefold.punctureChart none)
      (SpecialPeriods.Threefold.puncturePoint_mem_source none)
      (SpecialPeriods.Threefold.punctureChart_point none) U hcU
      (SpecialPeriods.Threefold.specialBaseCover.radius_pos none)
  exact ⟨r, hrpos, hr, hrU⟩

theorem cuspPoint_mem_cuspCoordinateDisc {r : ℝ} (hr : 0 < r) :
    cuspPoint ∈ cuspCoordinateDisc r :=
  SpecialPeriods.Threefold.center_mem_coordinateDisc
    (SpecialPeriods.Threefold.punctureChart none)
    (SpecialPeriods.Threefold.puncturePoint_mem_source none)
    (SpecialPeriods.Threefold.punctureChart_point none) hr

/-- Literal inclusion of the cusp fibre into a positive coordinate-disc preimage. -/
def cuspFibreIntoCoordinatePreimage {r : ℝ} (hr : 0 < r) :
    C(cuspFibre, cuspCoordinatePreimage r) where
  toFun x := ⟨x.1, by
    change projection 0 x.1 ∈ cuspCoordinateDisc r
    rw [x.property]
    exact cuspPoint_mem_cuspCoordinateDisc hr⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

/-- The literal cusp fibre is homotopy equivalent to every sufficiently small actual
coordinate-disc preimage. -/
def cuspFibreCoordinatePreimageHomotopyEquiv {r : ℝ} (_hrpos : 0 < r)
    (hr : r ≤ ThreefoldOverlapMappingTorus.Cusp.specialData.radius)
    (e : cuspPieceZeroFibre ≃ₕ
      CuspQuotient.QuotientSpace
        ThreefoldOverlapMappingTorus.Cusp.specialData.correction r) :
    cuspFibre ≃ₕ cuspCoordinatePreimage r :=
  cuspPieceZeroFibreHomeomorph.symm.toHomotopyEquiv.trans
    (e.trans (smallerQuotientActualPreimageHomeomorph hr).toHomotopyEquiv)

theorem cuspFibreCoordinatePreimageHomotopyEquiv_toFun {r : ℝ} (hrpos : 0 < r)
    (hr : r ≤ ThreefoldOverlapMappingTorus.Cusp.specialData.radius)
    (e : cuspPieceZeroFibre ≃ₕ
      CuspQuotient.QuotientSpace
        ThreefoldOverlapMappingTorus.Cusp.specialData.correction r)
    (he : e.toFun = CuspCentralHomology.centralIntoSmallerQuotient
      ThreefoldOverlapMappingTorus.Cusp.specialData.correction
      ThreefoldOverlapMappingTorus.Cusp.specialData.radius r hrpos hr
      ThreefoldOverlapMappingTorus.Cusp.specialData.holomorphic) :
    (cuspFibreCoordinatePreimageHomotopyEquiv hrpos hr e).toFun =
      cuspFibreIntoCoordinatePreimage hrpos := by
  ext x
  let z := cuspPieceZeroFibreHomeomorph.symm x
  let H := CuspCentralHomology.openQuotientRadiusHomeomorph
    ThreefoldOverlapMappingTorus.Cusp.specialData.correction hr
    ThreefoldOverlapMappingTorus.Cusp.specialData.holomorphic
  let P := cuspPatchPreimageHomeomorph.subtype
    (p := fun y =>
      ‖CuspQuotient.projection ThreefoldOverlapMappingTorus.Cusp.specialData.correction
        ThreefoldOverlapMappingTorus.Cusp.specialData.radius y‖ < r)
    (q := fun y => projection 0 y.1 ∈ cuspCoordinateDisc r)
    (fun y => by
      rw [cuspPatchPreimageHomeomorph_projection]
      exact (specialCuspPieceProjection_mem_coordinateDisc_iff r y).symm)
  let F := cuspCoordinatePreimageInPatchHomeomorph
    (show r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none from hr)
  have hcancel := H.apply_symm_apply
    (CuspCentralHomology.centralIntoOpen
      ThreefoldOverlapMappingTorus.Cusp.specialData.correction
      ThreefoldOverlapMappingTorus.Cusp.specialData.radius r hrpos z)
  have hcentral :
      CuspCentralHomology.centralIntoSmallerQuotient
          ThreefoldOverlapMappingTorus.Cusp.specialData.correction
          ThreefoldOverlapMappingTorus.Cusp.specialData.radius r hrpos hr
          ThreefoldOverlapMappingTorus.Cusp.specialData.holomorphic z =
        H.symm (CuspCentralHomology.centralIntoOpen
          ThreefoldOverlapMappingTorus.Cusp.specialData.correction
          ThreefoldOverlapMappingTorus.Cusp.specialData.radius r hrpos z) :=
    rfl
  have hgeom :
      ((smallerQuotientActualPreimageHomeomorph hr)
        (CuspCentralHomology.centralIntoSmallerQuotient
          ThreefoldOverlapMappingTorus.Cusp.specialData.correction
          ThreefoldOverlapMappingTorus.Cusp.specialData.radius r hrpos hr
          ThreefoldOverlapMappingTorus.Cusp.specialData.holomorphic z)).1 =
        (cuspPatchPreimageHomeomorph z).1 := by
    rw [hcentral]
    change (F (P (H (H.symm _)))).1 = _
    rw [hcancel]
    rfl
  change
    ((smallerQuotientActualPreimageHomeomorph hr)
      (e (cuspPieceZeroFibreHomeomorph.symm x))).1 = x.1
  rw [he]
  calc
    _ = (cuspPatchPreimageHomeomorph z).1 := hgeom
    _ = (cuspPieceZeroFibreHomeomorph z).1 := rfl
    _ = x.1 := congrArg Subtype.val (cuspPieceZeroFibreHomeomorph.apply_symm_apply x)

/-- Cofinal geometric endpoint at the actual cusp. -/
theorem exists_cuspCoordinatePreimage_homotopyEquiv
    (U : TopologicalSpace.Opens Base) (hcU : cuspPoint ∈ U) :
    ∃ (r : ℝ) (hrpos : 0 < r)
      (_hr : r < SpecialPeriods.Threefold.specialBaseCover.radius none),
      cuspCoordinateDisc r ≤ U ∧
      ∃ e : cuspFibre ≃ₕ cuspCoordinatePreimage r,
        e.toFun = cuspFibreIntoCoordinatePreimage hrpos := by
  obtain ⟨δ₀, hδ₀, hδ₀r, _hδ₀1, hex⟩ :=
    CuspCentralHomology.exists_centralHomotopyEquiv
      ThreefoldOverlapMappingTorus.Cusp.specialData.correction
      ThreefoldOverlapMappingTorus.Cusp.specialData.radius
      ThreefoldOverlapMappingTorus.Cusp.specialData.radius_pos
      ThreefoldOverlapMappingTorus.Cusp.specialData.holomorphic
  obtain ⟨r, hrpos, hrδ₀, _hball, hrU⟩ :=
    SpecialPeriods.Threefold.exists_coordinateDisc_subset
      (SpecialPeriods.Threefold.punctureChart none)
      (SpecialPeriods.Threefold.puncturePoint_mem_source none)
      (SpecialPeriods.Threefold.punctureChart_point none) U hcU hδ₀
  have hradius : r ≤ ThreefoldOverlapMappingTorus.Cusp.specialData.radius :=
    hrδ₀.le.trans hδ₀r.le
  obtain ⟨e, he⟩ := hex r hrpos hrδ₀.le hradius
  refine ⟨r, hrpos, hrδ₀.trans hδ₀r, hrU,
    cuspFibreCoordinatePreimageHomotopyEquiv hrpos hradius e, ?_⟩
  exact cuspFibreCoordinatePreimageHomotopyEquiv_toFun hrpos hradius e he

end W4W1.CenterCuspRadiusPreimage
