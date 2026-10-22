/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.PeriodInput
import Lib.Geometry.Manifold.ChartedSpace.Transport

/-!
# Native acting group, quotient identification, and open smooth comparison

For period input `P` the deck transformations `(z, x) ↦ (g · z, ρ(g) x + c)` of `ℍ × ℝ⁴` are
holomorphic for the period structure (`deck_holomorphic`): `g` acts holomorphically on `ℍ`, the
monodromy is covariant and the translation is constant. The open center therefore carries the
quotient complex structure (`periodOpenAtlas`, modelled on `ℂ³` through the linear identification
`ℂ × ℂ² ≅ ℂ³`), for which the quotient map is holomorphic (`openCenterMk_holomorphic`) and which
is real smoothly compatible with the native smooth structure of the open center
(`open_real_compatible`). The coarse base `ℍ / Γ` is a Riemann surface (`coarseBaseAtlas`), and
the projections to it are holomorphic (`baseMk_holomorphic`, `open_projection_holomorphic`).
-/

noncomputable section
universe u v w uB uE uV uW uF
open Set Function Topology Manifold
open scoped ContDiff ComplexConjugate
set_option autoImplicit false

open ComplexGeometry

namespace Center.Native.Complex

section Helpers
open Center.Native
open scoped UpperHalfPlane

/-- The linear identification `ℂ × ℂ² ≅ ℂ³`. -/
def tripleModelEquiv : (ℂ × (Fin 2 → ℂ)) ≃L[ℂ] EuclideanSpace ℂ (Fin 3) :=
  (LinearEquiv.toContinuousLinearEquiv
    ({ toFun := fun p => ![p.1, p.2 0, p.2 1]
       invFun := fun w => (w 0, ![w 1, w 2])
       map_add' := fun p q => by
         funext i
         fin_cases i <;> rfl
       map_smul' := fun c p => by
         funext i
         fin_cases i <;> rfl
       left_inv := fun p => by
         refine Prod.ext rfl ?_
         funext i
         fin_cases i <;> rfl
       right_inv := fun w => by
         funext i
         fin_cases i <;> rfl } : (ℂ × (Fin 2 → ℂ)) ≃ₗ[ℂ] (Fin 3 → ℂ))).trans
    (EuclideanSpace.equiv (Fin 3) ℂ).symm

/-- Every element of `Γ` acts holomorphically on `ℍ`. -/
theorem gamma_holomorphic (g : Γ) :
    Hol baseAtlas.charts baseAtlas.charts (fun z : ℍ => g • z) := by
  obtain ⟨m, hm⟩ := exists_sl_baseAction g
  have hfun : (fun z : ℍ => g • z) =
      fun z : ℍ => (Matrix.SpecialLinearGroup.mapGL ℝ m) • z := by
    funext z
    rw [Γ_smul_def, hm, slToHomeo_apply]
    rfl
  rw [hfun]
  exact UpperHalfPlane.contMDiff_smul (by simp)

/-- Changing the model preserves holomorphy of self-maps. -/
theorem hol_modelChange {X : Type uE} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {Y : Type uV} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {M : Type u} [TopologicalSpace M]
    (c : Atlas X M) (L : X ≃L[ℂ] Y) :
    Hol c.charts (letI := c.charts; ComplexManifold.modelChange (M := M) L) id ∧
    Hol (letI := c.charts; ComplexManifold.modelChange (M := M) L) c.charts id := by
  let _c := c.charts
  have _cj := c.manifold
  obtain ⟨e, he⟩ := ComplexManifold.modelChange_identity (M := M) L
  let _m := ComplexManifold.modelChange (M := M) (E := X) L
  have hfun : ∀ x, e x = x := fun x => by
    rw [← Diffeomorph.coe_toHomeomorph, he]
    rfl
  have hfun' : ∀ x, e.symm x = x := fun x => by
    rw [← Diffeomorph.coe_toHomeomorph_symm, he]
    rfl
  refine ⟨?_, ?_⟩
  · show ContMDiff 𝓘(ℂ, X) 𝓘(ℂ, Y) 1 id
    exact e.contMDiff.congr fun x => (hfun x).symm
  · show ContMDiff 𝓘(ℂ, Y) 𝓘(ℂ, X) 1 id
    exact e.symm.contMDiff.congr fun x => (hfun' x).symm

/-- The period structure of `ℍ × ℝ⁴` modelled on `ℂ³`. -/
def periodTotalAtlas (P : PeriodInput) : Atlas (EuclideanSpace ℂ (Fin 3)) (Total 4) :=
  letI := (vectorAtlas P.periods).charts
  haveI := (vectorAtlas P.periods).manifold
  { charts := ComplexManifold.modelChange (M := Total 4) tripleModelEquiv
    manifold := ComplexManifold.modelChange_isManifold tripleModelEquiv }


/-- A holomorphic map is real smooth at a point. -/
theorem hol_real_at {X : Type uE} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    {Y : Type uV} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [FiniteDimensional ℂ Y]
    {M : Type u} [TopologicalSpace M] [ChartedSpace X M]
    {N : Type v} [TopologicalSpace N] [ChartedSpace Y N]
    {f : M → N} {x : M} (hf : ContMDiffAt 𝓘(ℂ, X) 𝓘(ℂ, Y) 1 f x) :
    ContMDiffAt 𝓘(ℝ, X) 𝓘(ℝ, Y) ∞ f x := by
  have h1 : ContDiffAt ℂ 1 (chartAt Y (f x) ∘ f ∘ (chartAt X x).symm) (chartAt X x x) :=
    contDiffAt_chartRep_of_contMDiffAt_hol hf
  obtain ⟨u, hu, hu'⟩ := h1.contDiffOn le_rfl (by simp)
  obtain ⟨v, hvu, hv, hxv⟩ := mem_nhds_iff.1 hu
  have h2 : ContDiffOn ℂ ∞ (chartAt Y (f x) ∘ f ∘ (chartAt X x).symm) v :=
    ComplexManifold.contDiffOn_infty_of_one hv (hu'.mono hvu)
  exact contMDiffAt_real_of_chartRep hf.continuousAt
    ((h2.restrict_scalars ℝ).contDiffAt (hv.mem_nhds hxv))

/-- A holomorphic map is real smooth. -/
theorem hol_real {X : Type uE} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    {Y : Type uV} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [FiniteDimensional ℂ Y]
    {M : Type u} [TopologicalSpace M] {N : Type v} [TopologicalSpace N]
    (cM : ChartedSpace X M) (cN : ChartedSpace Y N) {f : M → N} (hf : Hol cM cN f) :
    Smooth cM cN f := by
  let _m := cM
  let _n := cN
  exact fun x => hol_real_at (hf x)

/-- The real product structure and the native chart of `ℍ × ℝ⁴` are smoothly compatible. -/
theorem realProduct_total_compatible :
    Smooth (realProductCharts (V := E 4) baseAtlas)
      (instChartedSpaceTotal : ChartedSpace ModelSpace (Total 4)) id ∧
    Smooth (instChartedSpaceTotal : ChartedSpace ModelSpace (Total 4))
      (realProductCharts (V := E 4) baseAtlas) id := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ ℍ := UpperHalfPlane.isOpenEmbedding_coe.isManifold_singleton
  have hcoe : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ((↑) : ℍ → ℂ) := fun x => contMDiffAt_extChartAt
  constructor
  · have h : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E 4)) 𝓘(ℝ, ModelSpace) ∞
        (fun p : ℍ × E 4 => tripleEquiv ((p.1 : ℂ), fibreEquiv p.2)) :=
      tripleEquiv.contDiff.contMDiff.comp ((hcoe.comp contMDiff_fst).prodMk_space
        (fibreEquiv.contDiff.contMDiff.comp contMDiff_snd))
    rw [← modelWithCornersSelf_prod] at h
    let _r := realProductCharts (V := E 4) baseAtlas
    show ContMDiff 𝓘(ℝ, ℂ × E 4) 𝓘(ℝ, ModelSpace) ∞ (id : Total 4 → Total 4)
    rw [contMDiff_into_total_iff]
    exact h
  · have hfst : ContMDiff 𝓘(ℝ, ModelSpace) 𝓘(ℝ, ℂ) ∞ (Prod.fst : Total 4 → ℍ) := by
      refine contMDiff_of_total 𝓘(ℝ, ℂ) (G := fun w => UpperHalfPlane.ofComplex (w 0)) ?_
        fun p => ?_
      · intro w hw
        have hw' : 0 < (w 0).im := by
          rw [range_totalChart] at hw
          exact hw
        have h1 := hol_real_at (UpperHalfPlane.contMDiffAt_ofComplex (n := 1) hw')
        exact (h1.comp w ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ)
          0).contDiff.contMDiff.contMDiffAt)).contMDiffWithinAt
      · show p.1 = UpperHalfPlane.ofComplex (totalChart p 0)
        rw [totalChart_zero, UpperHalfPlane.ofComplex_apply]
    have hsnd : ContMDiff 𝓘(ℝ, ModelSpace) 𝓘(ℝ, E 4) ∞ (Prod.snd : Total 4 → E 4) := by
      refine contMDiff_of_total 𝓘(ℝ, E 4) (G := fun w => fibreEquiv.symm (w 1, w 2)) ?_
        fun p => ?_
      · exact (fibreEquiv.symm.contDiff.comp
          (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) 1).contDiff).prodMk
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) 2).contDiff))).contMDiff.contMDiffOn
      · show p.2 = fibreEquiv.symm (totalChart p 1, totalChart p 2)
        have : (totalChart p 1, totalChart p 2) = fibreEquiv p.2 := rfl
        rw [this, ContinuousLinearEquiv.symm_apply_apply]
    have h : ContMDiff 𝓘(ℝ, ModelSpace) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E 4)) ∞
        (fun p : Total 4 => (p.1, p.2) : Total 4 → ℍ × E 4) := hfst.prodMk hsnd
    rw [← modelWithCornersSelf_prod] at h
    exact h

end Helpers

section
open Center.Native
open scoped UpperHalfPlane

theorem deck_holomorphic (P : PeriodInput) (g : Center.Native.DeckGroup) :
    Hol (vectorAtlas P.periods).charts (vectorAtlas P.periods).charts
      (fun p : Center.Native.Total 4 => g • p) := by
  obtain ⟨γ, c, he⟩ := paperData.deckGroup_le_affineLift g.2
  have hγ := gamma_holomorphic γ
  have ht : ∀ Q' : QuotientFrame P.periods, HolOn baseAtlas.charts
      (inferInstance : ChartedSpace (Fin 2 → ℂ) (Fin 2 → ℂ))
      (fun b => Q'.matrix (γ • b) (realForm.embed ((fun _ => c) b)))
      (univ ∩ (fun z : ℍ => γ • z) ⁻¹' Q'.domain) := by
    intro Q'
    let _i := baseAtlas.charts
    have hQ : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, (Fin 4 → ℂ) →L[ℂ] (Fin 2 → ℂ)) 1 Q'.matrix Q'.domain :=
      Q'.holomorphic
    have hh' : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 (fun z : ℍ => γ • z) := hγ
    exact (hQ.clm_apply contMDiffOn_const).comp hh'.contMDiffOn fun b hb => hb.2
  have hfun : (fun p : Total 4 => g • p) =
      fun p : Total 4 => (γ • p.1, monodromy γ p.2 + (fun _ => c) p.1) := by
    funext p
    rw [LatticeData.deckGroup_smul_def, he.1 p]
    rfl
  let _v := (vectorAtlas P.periods).charts
  show ContMDiff 𝓘(ℂ, ℂ × (Fin 2 → ℂ)) 𝓘(ℂ, ℂ × (Fin 2 → ℂ)) 1 (fun p : Total 4 => g • p)
  rw [hfun]
  intro p
  exact affine_contMDiffAt P.periods P.periods (fun z : ℍ => γ • z) hγ (monodromy γ)
    (P.covariance γ) (fun _ => c) univ isOpen_univ ht p trivial

/-- The period complex structure of the open center. -/
def periodOpenAtlas (P : PeriodInput) : Atlas (EuclideanSpace ℂ (Fin 3)) Center.Native.OpenCenter :=
  quotientAtlas (periodTotalAtlas P) isQuotientCoveringMap_openCenterMk (fun g => by
    have h := deck_holomorphic P g
    have h₁ := (hol_modelChange (vectorAtlas P.periods) tripleModelEquiv).1
    have h₂ := (hol_modelChange (vectorAtlas P.periods) tripleModelEquiv).2
    show Hol (periodTotalAtlas P).charts (periodTotalAtlas P).charts
      (id ∘ ((fun p : Total 4 => g • p) ∘ id))
    exact holComp _ _ _ h₁ (holComp _ _ _ h h₂))

theorem openCenterMk_holomorphic (P : PeriodInput) :
    Hol (vectorAtlas P.periods).charts (periodOpenAtlas P).charts Center.Native.openCenterMk :=
  holComp _ (periodTotalAtlas P).charts _
    (quotient_locally_biholomorphic (periodTotalAtlas P) isQuotientCoveringMap_openCenterMk _).1
    (hol_modelChange (vectorAtlas P.periods) tripleModelEquiv).1

theorem open_real_compatible (P : PeriodInput) :
    Smooth (periodOpenAtlas P).charts Center.Native.instChartedSpaceOpenCenter id ∧
    Smooth Center.Native.instChartedSpaceOpenCenter (periodOpenAtlas P).charts id := by
  -- the comparison on `ℍ × ℝ⁴`
  have hmv := hol_modelChange (vectorAtlas P.periods) tripleModelEquiv
  have hvr := vectorAtlas_real_compatible P.periods
  have hrt := realProduct_total_compatible
  have hmt : Smooth (periodTotalAtlas P).charts
      (instChartedSpaceTotal : ChartedSpace ModelSpace (Total 4)) id := by
    let _m := (periodTotalAtlas P).charts
    let _v := (vectorAtlas P.periods).charts
    let _r := realProductCharts (V := E 4) baseAtlas
    have h1 : ContMDiff 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) 𝓘(ℝ, ℂ × (Fin 2 → ℂ)) ∞
        (id : Total 4 → Total 4) := hol_real _ _ hmv.2
    have h2 : ContMDiff 𝓘(ℝ, ℂ × (Fin 2 → ℂ)) 𝓘(ℝ, ℂ × E 4) ∞ (id : Total 4 → Total 4) := hvr.1
    have h3 : ContMDiff 𝓘(ℝ, ℂ × E 4) 𝓘(ℝ, ModelSpace) ∞ (id : Total 4 → Total 4) := hrt.1
    exact h3.comp (h2.comp h1)
  have htm : Smooth (instChartedSpaceTotal : ChartedSpace ModelSpace (Total 4))
      (periodTotalAtlas P).charts id := by
    let _m := (periodTotalAtlas P).charts
    let _v := (vectorAtlas P.periods).charts
    let _r := realProductCharts (V := E 4) baseAtlas
    have h1 : ContMDiff 𝓘(ℝ, ℂ × (Fin 2 → ℂ)) 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) ∞
        (id : Total 4 → Total 4) := hol_real _ _ hmv.1
    have h2 : ContMDiff 𝓘(ℝ, ℂ × E 4) 𝓘(ℝ, ℂ × (Fin 2 → ℂ)) ∞ (id : Total 4 → Total 4) := hvr.2
    have h3 : ContMDiff 𝓘(ℝ, ModelSpace) 𝓘(ℝ, ℂ × E 4) ∞ (id : Total 4 → Total 4) := hrt.2
    exact h1.comp (h2.comp h3)
  have hq := quotient_locally_biholomorphic (periodTotalAtlas P) isQuotientCoveringMap_openCenterMk
    (fun g => by
      have h := deck_holomorphic P g
      show Hol (periodTotalAtlas P).charts (periodTotalAtlas P).charts
        (id ∘ ((fun p : Total 4 => g • p) ∘ id))
      exact holComp _ _ _ hmv.1 (holComp _ _ _ h hmv.2))
  constructor
  · let _m := (periodTotalAtlas P).charts
    have _mj : IsManifold 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) ∞ (Total 4) :=
      atlas_real_isManifold (periodTotalAtlas P)
    have hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) 𝓘(ℝ, ModelSpace) ∞
        ((id : OpenCenter → OpenCenter) ∘ openCenterMk) :=
      contMDiff_openCenterMk.comp (hmt : ContMDiff _ _ ∞ (id : Total 4 → Total 4))
    exact CoveringQuotient.contMDiff_of_comp (𝕜 := ℝ) (E := EuclideanSpace ℂ (Fin 3))
      isQuotientCoveringMap_openCenterMk 𝓘(ℝ, ModelSpace) ∞ hf
  · let _q := (periodOpenAtlas P).charts
    let _m := (periodTotalAtlas P).charts
    have h1 : ContMDiff 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) ∞
        (@openCenterMk) := hol_real (periodTotalAtlas P).charts (periodOpenAtlas P).charts hq.1
    have hf : ContMDiff 𝓘(ℝ, ModelSpace) 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) ∞
        ((id : OpenCenter → OpenCenter) ∘ openCenterMk) := by
      have h2 : ContMDiff 𝓘(ℝ, ModelSpace) 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) ∞
          (id : Total 4 → Total 4) := htm
      exact h1.comp h2
    exact CoveringQuotient.contMDiff_of_comp (𝕜 := ℝ) (E := ModelSpace)
      isQuotientCoveringMap_openCenterMk 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) ∞ hf

/-- The Riemann surface `ℍ / Γ`. -/
def coarseBaseAtlas : Atlas ℂ Center.Native.BaseOrbifold :=
  surfaceQuotientAtlas baseAtlas gamma_holomorphic

theorem baseMk_holomorphic : Hol baseAtlas.charts coarseBaseAtlas.charts Center.Native.baseMk :=
  surface_quotient_holomorphic baseAtlas gamma_holomorphic

theorem open_projection_holomorphic (P : PeriodInput) :
    Hol (periodOpenAtlas P).charts coarseBaseAtlas.charts Center.Native.baseProjection := by
  refine (quotient_hol_iff (periodTotalAtlas P) isQuotientCoveringMap_openCenterMk _ _ _).2 ?_
  have h₁ := (hol_modelChange (vectorAtlas P.periods) tripleModelEquiv).2
  have h₂ := (vector_projection P.periods).1
  show Hol (periodTotalAtlas P).charts coarseBaseAtlas.charts
    (Center.Native.baseMk ∘ (Prod.fst ∘ id))
  exact holComp _ _ _ baseMk_holomorphic (holComp _ _ _ h₂ h₁)

end

end Center.Native.Complex

end
