/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import W4W1.CenterCuspRadiusSections

/-!
# A small regular cusp fibre inside the actual center cusp patch

This CHARGED geometric adapter reads the native cusp parameter of the distinguished lifted point
used by cusp-radius section evaluation.  Its norm is strictly smaller than the displayed radius
and it is nonzero.  Transporting the corresponding native regular-fibre inclusion through the
literal center cusp-patch chart therefore preserves the released small-fibre surjectivity on
integral singular homology.

This file makes no sheaf, open-restriction, stalk, extension, Leray-page, spectral-sequence,
abutment, differential, filtration, or world-arrow claim.
-/

set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

open TopologicalSpace
open scoped ContinuousMap

namespace W4W1.CenterCuspH1PatchFibre

open W4W1.CenterCuspPuncturedMonodromy
open W4W1.CenterCuspRadiusPreimage
open W4W1.CenterCuspRadiusSections
open W4W1.CenterRegularHigherComparison

attribute [local instance]
  SpecialPeriods.triangleCompactifiedChartedSpace

abbrev CuspData := ThreefoldOverlapMappingTorus.Cusp.specialData

/-- The regular base point underlying the distinguished lifted cusp-radius point. -/
abbrev cuspRadiusRegularBase (r : ℝ) (hr : 0 < r) :
    SpecialPeriods.Threefold.regularPatch :=
  W4W1.CenterRegularHigherComparison.coverProjection (cuspRadiusBase r hr).1

/-- Native cusp parameter of the distinguished regular cusp-radius point. -/
def cuspRadiusParameter (r : ℝ) (hr : 0 < r) : ℂ :=
  SpecialPeriods.Threefold.punctureChart none (cuspRadiusRegularBase r hr).1

/-- The distinguished parameter lies strictly inside the displayed coordinate radius. -/
theorem cuspRadiusParameter_norm_lt (r : ℝ) (hr : 0 < r) :
    ‖cuspRadiusParameter r hr‖ < r := by
  have hb : (cuspRadiusRegularBase r hr).1 ∈ cuspCoordinateDisc r := by
    exact (cuspRadiusBase r hr).2
  have hball := hb.2
  change SpecialPeriods.Threefold.punctureChart none
      (cuspRadiusRegularBase r hr).1 ∈ Metric.ball 0 r at hball
  simpa only [cuspRadiusParameter, Metric.mem_ball, dist_zero_right] using hball

/-- The distinguished parameter is nonzero on the regular locus. -/
theorem cuspRadiusParameter_ne_zero
    (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none) :
    cuspRadiusParameter r hr ≠ 0 := by
  have hb : (cuspRadiusRegularBase r hr).1 ∈ cuspCoordinateDisc r := by
    exact (cuspRadiusBase r hr).2
  have hbpatch : (cuspRadiusRegularBase r hr).1 ∈ cuspPatch :=
    cuspCoordinateDisc_subset_cuspPatch hrsmall hb
  exact
    (SpecialPeriods.Threefold.specialBaseCover.fillingPatch_regular_iff_coordinate_ne_zero
      none hbpatch).mp (cuspRadiusRegularBase r hr).2

/-- The distinguished regular base lies in the actual cusp patch. -/
theorem cuspRadiusRegularBase_mem_cuspPatch
    (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none) :
    (cuspRadiusRegularBase r hr).1 ∈ cuspPatch := by
  apply cuspCoordinateDisc_subset_cuspPatch hrsmall
  exact (cuspRadiusBase r hr).2

/-- The native regular fibre over the distinguished cusp-radius parameter. -/
abbrev NativeCuspRadiusFibre (r : ℝ) (hr : 0 < r) :=
  CuspControlledRetraction.ActualQuotientFibre CuspData.correction CuspData.radius
    (cuspRadiusParameter r hr)

/-- Include the corresponding native regular fibre in the literal global center cusp patch. -/
def nativeCuspRadiusFibreIntoPatch (r : ℝ) (hr : 0 < r) :
    C(NativeCuspRadiusFibre r hr, cuspPreimage) :=
  (cuspPatchPreimageHomeomorph :
      C(ThreefoldHomologyFinitenessCusp.FullSpace CuspData, cuspPreimage)).comp
    (ThreefoldHomologyCuspFibre.actualFibreInclusion CuspData
      (cuspRadiusParameter r hr))

/-- Once the displayed radius is below a native small-fibre threshold, the transported literal
cusp-patch inclusion is onto in every integral singular-homology degree. -/
theorem nativeCuspRadiusFibreIntoPatch_homology_surjective
    {r δ : ℝ} (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none)
    (hrδ : r ≤ δ)
    (hδ : ∀ (t : ℂ), t ≠ 0 → ‖t‖ ≤ δ → ∀ n : ℕ,
      Function.Surjective
        (SingularMayerVietoris.singularHomologyMap
          (ThreefoldHomologyCuspFibre.actualFibreInclusion CuspData t) n))
    (n : ℕ) :
    Function.Surjective
      (SingularMayerVietoris.singularHomologyMap
        (nativeCuspRadiusFibreIntoPatch r hr) n) := by
  rw [nativeCuspRadiusFibreIntoPatch,
    PeriodTorusHigherHomology.singularHomologyMap_comp]
  exact
    (PeriodTorusHigherHomology.homeomorphHomologyEquiv
      cuspPatchPreimageHomeomorph n).surjective.comp
      (hδ (cuspRadiusParameter r hr)
        (cuspRadiusParameter_ne_zero r hr hrsmall)
        ((cuspRadiusParameter_norm_lt r hr).le.trans hrδ) n)

/-- There is a positive cusp-radius scale on which every distinguished literal cusp-patch fibre
inclusion is onto on integral singular homology. -/
theorem exists_uniform_cuspRadiusFibreIntoPatch_homology_surjective :
    ∃ δ : ℝ, 0 < δ ∧
      δ ≤ SpecialPeriods.Threefold.specialBaseCover.radius none ∧
      ∀ (r : ℝ) (hr : 0 < r), r ≤ δ → ∀ n : ℕ,
        Function.Surjective
          (SingularMayerVietoris.singularHomologyMap
            (nativeCuspRadiusFibreIntoPatch r hr) n) := by
  obtain ⟨δ₀, hδ₀, _hδ₀radius, hsmall⟩ :=
    ThreefoldHomologyCuspFibre.exists_smallFibreInclusion_homology_surjective CuspData
  let δ := min δ₀ (SpecialPeriods.Threefold.specialBaseCover.radius none)
  have hδ : 0 < δ :=
    lt_min hδ₀ (SpecialPeriods.Threefold.specialBaseCover.radius_pos none)
  refine ⟨δ, hδ, min_le_right _ _, ?_⟩
  intro r hr hrδ n
  exact nativeCuspRadiusFibreIntoPatch_homology_surjective hr
    (hrδ.trans (min_le_right _ _)) (hrδ.trans (min_le_left _ _)) hsmall n

end W4W1.CenterCuspH1PatchFibre
