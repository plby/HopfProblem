/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Center.Native.BasePlane
import Center.Native.ClosedCenterGluing

/-!
# The base orbifold is a plane; its one-point compactification is the two-sphere

`ℍ/Γ ≃ₜ ℂ` (`baseOrbifoldHomeomorphPlane`) and hence
`ℍ/Γ ∪ {cusp} = OnePoint (ℍ/Γ) ≃ₜ OnePoint ℂ ≃ₜ S²` (`compactBaseHomeomorphOnePoint`,
`compactBaseHomeomorphSphere`).

The plane map `plane : ℍ → ℂ` of `Center/Native/BasePlane.lean` is injective on the closed
quadrilateral modulo the boundary reflection `σ`, maps it onto `ℂ`, and grows without bound at
the ideal vertices.  Since the quadrilateral is a fundamental domain whose boundary
identifications are exactly `z ~ σ z` (`Center/Native/TileBoundary.lean`), the function
`orbitPlane z = plane (g z)`, `g` any element moving `z` into the quadrilateral, is well defined
and `Γ`-invariant (`orbitPlane_smul`); it is continuous because near every point of the
quadrilateral finitely many explicit translates cover a neighbourhood and on each of them
`orbitPlane` is `plane` composed with the inverse translation (`continuousAt_orbitPlane`).  It
descends to a continuous bijection `ℍ/Γ → ℂ` (`orbitPlaneQuot`) which is proper, since the
preimage of a bounded set lies in the image of the compact core of the quadrilateral
(`tendsto_orbitPlaneQuot_cocompact`); a proper continuous bijection is a homeomorphism.

Everything in this module is proved.
-/

open Complex UpperHalfPlane Topology Set Filter
open scoped MatrixGroups Pointwise

noncomputable section

namespace Center.Native

/-! ## The orbit's plane coordinate -/

/-- A chosen element of `Γ` moving `z` into the quadrilateral. -/
def tileRep (z : ℍ) : Γ := Classical.choose (exists_baseAction_mem_closedTile z)

theorem tileRep_smul_mem (z : ℍ) : tileRep z • z ∈ closedTile :=
  Classical.choose_spec (exists_baseAction_mem_closedTile z)

/-- The plane coordinate of the orbit of `z`: the plane coordinate of its representative in the
quadrilateral. -/
def orbitPlane (z : ℍ) : ℂ := plane (tileRep z • z)

/-- Two points of the quadrilateral in the same orbit have the same plane coordinate: they are
equal, or mirror images on the boundary. -/
theorem plane_eq_of_smul_eq {z w : ℍ} (hz : z ∈ closedTile) (hw : w ∈ closedTile) {g : Γ}
    (h : g • z = w) : plane z = plane w := by
  rcases smul_eq_reflect_of_mem_closedTile hz (h ▸ hw) with rfl | ⟨hU, hr⟩
  · rw [← h, one_smul]
  · rw [← h, hr, plane_reflect hz hU]

theorem orbitPlane_eq_plane {z : ℍ} (hz : z ∈ closedTile) : orbitPlane z = plane z :=
  plane_eq_of_smul_eq (tileRep_smul_mem z) hz (g := (tileRep z)⁻¹)
    (by rw [smul_smul, inv_mul_cancel, one_smul])

/-- `orbitPlane` is `Γ`-invariant. -/
theorem orbitPlane_smul (g : Γ) (z : ℍ) : orbitPlane (g • z) = orbitPlane z := by
  apply plane_eq_of_smul_eq (tileRep_smul_mem _) (tileRep_smul_mem _)
    (g := tileRep z * g⁻¹ * (tileRep (g • z))⁻¹)
  simp only [smul_smul]
  congr 1
  group

/-! ## Continuity of `orbitPlane` -/

/-- Near every point of the quadrilateral, finitely many translates of the quadrilateral cover a
neighbourhood (the quadrilateral itself inside; two along an open side; four around `i`; three
around `t₁ i`). -/
theorem exists_finset_eventually_cover {z : ℍ} (hz : z ∈ closedTile) :
    ∃ S : Finset Γ, ∀ᶠ y in 𝓝 z, ∃ s ∈ S, s⁻¹ • y ∈ closedTile := by
  classical
  by_cases hU : z ∈ pingRegion
  · refine ⟨{1}, ?_⟩
    filter_upwards [isOpen_pingRegion.mem_nhds hU] with y hy
    exact ⟨1, Finset.mem_singleton_self _,
      (by rw [inv_one, one_smul]; exact pingRegion_subset_closedTile hy)⟩
  obtain ⟨h1, h2, h3, h4⟩ := hz
  by_cases t3 : normSq ((z : ℂ) - 1) = 2
  · by_cases t4 : normSq ((z : ℂ) + 1) = 2
    · refine ⟨{1, a₂⁻¹, (a₂ ^ 2)⁻¹, (a₂ ^ 3)⁻¹}, ?_⟩
      filter_upwards [eventually_cover_vertex_four t3 t4] with y hy
      rcases hy with hy | hy | hy | hy
      · exact ⟨1, by simp, by rw [inv_one, one_smul]; exact hy⟩
      · exact ⟨a₂⁻¹, by simp, by rw [inv_inv]; exact hy⟩
      · exact ⟨(a₂ ^ 2)⁻¹, by simp, by rw [inv_inv]; exact hy⟩
      · exact ⟨(a₂ ^ 3)⁻¹, by simp, by rw [inv_inv]; exact hy⟩
    · have t4' : 2 < normSq ((z : ℂ) + 1) := lt_of_le_of_ne h4 (Ne.symm t4)
      refine ⟨{1, a₂⁻¹}, ?_⟩
      filter_upwards [eventually_cover_side_one t3 t4'] with y hy
      rcases hy with hy | hy
      · exact ⟨1, by simp, by rw [inv_one, one_smul]; exact hy⟩
      · exact ⟨a₂⁻¹, by simp, by rw [inv_inv]; exact hy⟩
  · have t3' : 2 < normSq ((z : ℂ) - 1) := lt_of_le_of_ne h3 (Ne.symm t3)
    by_cases t4 : normSq ((z : ℂ) + 1) = 2
    · refine ⟨{1, a₂}, ?_⟩
      filter_upwards [eventually_cover_side_neg_one t4 t3'] with y hy
      rcases hy with hy | hy
      · exact ⟨1, by simp, by rw [inv_one, one_smul]; exact hy⟩
      · exact ⟨a₂, by simp, by rw [a₂_inv_eq]; exact hy⟩
    · have t4' : 2 < normSq ((z : ℂ) + 1) := lt_of_le_of_ne h4 (Ne.symm t4)
      by_cases t2 : normSq ((z : ℂ) + c₁) = r₁ ^ 2
      · by_cases t1 : normSq ((z : ℂ) - c₁) = r₁ ^ 2
        · refine ⟨{1, a₁⁻¹, (a₁ ^ 2)⁻¹}, ?_⟩
          filter_upwards [eventually_cover_vertex_three t1 t2] with y hy
          rcases hy with hy | hy | hy
          · exact ⟨1, by simp, by rw [inv_one, one_smul]; exact hy⟩
          · exact ⟨a₁⁻¹, by simp, by rw [inv_inv]; exact hy⟩
          · exact ⟨(a₁ ^ 2)⁻¹, by simp, by rw [inv_inv]; exact hy⟩
        · have t1' : normSq ((z : ℂ) - c₁) < r₁ ^ 2 := lt_of_le_of_ne h1 t1
          refine ⟨{1, a₁}, ?_⟩
          filter_upwards [eventually_cover_side_large_neg t2 t1'] with y hy
          rcases hy with hy | hy
          · exact ⟨1, by simp, by rw [inv_one, one_smul]; exact hy⟩
          · exact ⟨a₁, by simp, by rw [a₁_inv_eq]; exact hy⟩
      · have t2' : normSq ((z : ℂ) + c₁) < r₁ ^ 2 := lt_of_le_of_ne h2 t2
        have t1 : normSq ((z : ℂ) - c₁) = r₁ ^ 2 := by
          by_contra t1
          exact hU ⟨lt_of_le_of_ne h1 t1, t2', t3', t4'⟩
        refine ⟨{1, a₁⁻¹}, ?_⟩
        filter_upwards [eventually_cover_side_large_pos t1 t2'] with y hy
        rcases hy with hy | hy
        · exact ⟨1, by simp, by rw [inv_one, one_smul]; exact hy⟩
        · exact ⟨a₁⁻¹, by simp, by rw [inv_inv]; exact hy⟩

theorem isClosed_smul_closedTile (s : Γ) : IsClosed (s • closedTile) :=
  isClosed_closedTile.smul s

/-- `orbitPlane` is continuous at a point of the quadrilateral covered by finitely many
translates: on each translate it is `plane` after the inverse translation. -/
theorem continuousAt_orbitPlane_of_cover {z : ℍ} (S : Finset Γ)
    (hS : ∀ᶠ y in 𝓝 z, ∃ s ∈ S, s⁻¹ • y ∈ closedTile) : ContinuousAt orbitPlane z := by
  rw [ContinuousAt, Filter.tendsto_def]
  intro U hU
  -- for each `s ∈ S`: either `z ∉ s • T` and then eventually `y ∉ s • T`, or `z ∈ s • T` and then
  -- eventually `plane (s⁻¹ • y) ∈ U`
  have hs : ∀ s ∈ S, ∀ᶠ y in 𝓝 z,
      (z ∈ s • closedTile → plane (s⁻¹ • y) ∈ U) ∧ (z ∉ s • closedTile → y ∉ s • closedTile) := by
    intro s _
    by_cases hzs : z ∈ s • closedTile
    · have hc : ContinuousAt (fun y : ℍ => plane (s⁻¹ • y)) z :=
        (continuous_plane.comp (continuous_const_smul s⁻¹)).continuousAt
      have hval : plane (s⁻¹ • z) = orbitPlane z := by
        rw [← orbitPlane_eq_plane (Set.mem_smul_set_iff_inv_smul_mem.mp hzs), orbitPlane_smul]
      have := hc.preimage_mem_nhds (by show U ∈ 𝓝 (plane (s⁻¹ • z)); rw [hval]; exact hU)
      filter_upwards [this] with y hy
      exact ⟨fun _ => hy, fun h => absurd hzs h⟩
    · have : ∀ᶠ y in 𝓝 z, y ∉ s • closedTile :=
        (isClosed_smul_closedTile s).isOpen_compl.mem_nhds hzs
      filter_upwards [this] with y hy
      exact ⟨fun h => absurd h hzs, fun _ => hy⟩
  rw [← Finset.eventually_all] at hs
  filter_upwards [hS, hs] with y ⟨s, hsS, hsy⟩ hy
  obtain ⟨h1, h2⟩ := hy s hsS
  have hys : y ∈ s • closedTile := Set.mem_smul_set_iff_inv_smul_mem.mpr hsy
  have hzs : z ∈ s • closedTile := by
    by_contra h; exact h2 h hys
  show orbitPlane y ∈ U
  rw [← orbitPlane_smul s⁻¹ y, orbitPlane_eq_plane hsy]
  exact h1 hzs

theorem continuousAt_orbitPlane_of_mem {z : ℍ} (hz : z ∈ closedTile) :
    ContinuousAt orbitPlane z := by
  obtain ⟨S, hS⟩ := exists_finset_eventually_cover hz
  exact continuousAt_orbitPlane_of_cover S hS

/-- `orbitPlane` is continuous. -/
theorem continuous_orbitPlane : Continuous orbitPlane := by
  rw [continuous_iff_continuousAt]
  intro z
  have h : orbitPlane = orbitPlane ∘ (fun y : ℍ => tileRep z • y) := by
    ext y; simp [orbitPlane_smul]
  rw [h]
  exact (continuousAt_orbitPlane_of_mem (tileRep_smul_mem z)).comp
    (continuous_const_smul (tileRep z)).continuousAt

/-! ## The descended map `ℍ/Γ → ℂ` -/

/-- The plane coordinate on the base orbifold. -/
def orbitPlaneQuot : BaseOrbifold → ℂ :=
  Quotient.lift orbitPlane (fun a b h => by
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
    rw [← hg, orbitPlane_smul])

@[simp] theorem orbitPlaneQuot_baseMk (z : ℍ) : orbitPlaneQuot (baseMk z) = orbitPlane z := rfl

theorem continuous_orbitPlaneQuot : Continuous orbitPlaneQuot :=
  continuous_orbitPlane.quotient_lift _

theorem orbitPlaneQuot_injective : Function.Injective orbitPlaneQuot := by
  intro a b
  induction a using Quotient.inductionOn with | h z => ?_
  induction b using Quotient.inductionOn with | h w => ?_
  intro h
  change orbitPlane z = orbitPlane w at h
  rw [orbitPlane, orbitPlane] at h
  -- the representatives in the quadrilateral are equal or mirror images: in the same orbit
  have key : ∃ g : Γ, g • (tileRep z • z) = tileRep w • w := by
    rcases eq_or_reflect_of_plane_eq (tileRep_smul_mem z) (tileRep_smul_mem w) h with
      h' | ⟨h', hU⟩
    · exact ⟨1, by rw [one_smul, h']⟩
    · obtain ⟨g, hg⟩ := exists_smul_eq_reflect (tileRep_smul_mem z) hU
      exact ⟨g, by rw [hg, h']⟩
  obtain ⟨g, hg⟩ := key
  apply Quotient.sound
  refine MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr
    ⟨(tileRep z)⁻¹ * g⁻¹ * tileRep w, ?_⟩)
  rw [mul_smul, mul_smul, ← hg, smul_smul, smul_smul, smul_smul]
  simp

theorem orbitPlaneQuot_surjective : Function.Surjective orbitPlaneQuot := by
  intro η
  obtain ⟨z, hz, hzη⟩ := exists_plane_eq η
  exact ⟨baseMk z, by rw [orbitPlaneQuot_baseMk, orbitPlane_eq_plane hz, hzη]⟩

/-- The preimage of a bounded set lies in the image of a compact part of the quadrilateral:
`orbitPlaneQuot` is proper. -/
theorem tendsto_orbitPlaneQuot_cocompact :
    Tendsto orbitPlaneQuot (cocompact BaseOrbifold) (cocompact ℂ) := by
  rw [hasBasis_cocompact.tendsto_iff hasBasis_cocompact]
  intro K hK
  obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
  obtain ⟨ε, hε, hεM⟩ := norm_plane_large M
  refine ⟨baseMk '' coreTile ε, (isCompact_coreTile hε).image continuous_baseMk, ?_⟩
  intro b hb
  induction b using Quotient.inductionOn with | h z => ?_
  change orbitPlane z ∉ K
  intro hzK
  have hle := hM _ hzK
  apply hb
  -- the representative `tileRep z • z` of the orbit lies in the compact core
  refine ⟨tileRep z • z, ⟨tileRep_smul_mem z, ?_⟩, ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    have := hεM _ (tileRep_smul_mem z) hlt
    rw [orbitPlane] at hle
    linarith
  · exact baseMk_smul _ _

theorem isProperMap_orbitPlaneQuot : IsProperMap orbitPlaneQuot :=
  isProperMap_iff_tendsto_cocompact.mpr ⟨continuous_orbitPlaneQuot, tendsto_orbitPlaneQuot_cocompact⟩

/-! ## The homeomorphisms -/

/-- The base orbifold `ℍ/Γ` is a plane. -/
def baseOrbifoldHomeomorphPlane : BaseOrbifold ≃ₜ ℂ :=
  (Equiv.ofBijective orbitPlaneQuot ⟨orbitPlaneQuot_injective, orbitPlaneQuot_surjective⟩)
    |>.toHomeomorphOfContinuousClosed continuous_orbitPlaneQuot
      isProperMap_orbitPlaneQuot.isClosedMap

@[simp] theorem baseOrbifoldHomeomorphPlane_apply (b : BaseOrbifold) :
    baseOrbifoldHomeomorphPlane b = orbitPlaneQuot b := rfl

/-- The compactified base `ℍ/Γ ∪ {cusp}` is the Riemann sphere `ℂ ∪ {∞}`, the cusp point going
to `∞`. -/
def compactBaseHomeomorphOnePoint : CompactBase ≃ₜ OnePoint ℂ :=
  baseOrbifoldHomeomorphPlane.onePointCongr

theorem compactBaseHomeomorphOnePoint_cuspPoint :
    compactBaseHomeomorphOnePoint cuspPoint = OnePoint.infty := rfl

theorem compactBaseHomeomorphOnePoint_coe (b : BaseOrbifold) :
    compactBaseHomeomorphOnePoint (b : CompactBase) = (orbitPlaneQuot b : OnePoint ℂ) := rfl

/-- **The compactified base is the two-sphere**: `ℍ/Γ ∪ {cusp} ≃ₜ S²`. -/
def compactBaseHomeomorphSphere :
    CompactBase ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  compactBaseHomeomorphOnePoint.trans
    (onePointEquivSphereOfFinrankEq (V := ℂ) (ι := Fin 3) (by simp [Complex.finrank_real_complex]))

end Center.Native
