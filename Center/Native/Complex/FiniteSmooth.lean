/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.FiniteOverlap
import Center.Native.Smooth.ClosedCenter

/-!
# Comparison with the native smooth structure of the closed center

On the closed neighbourhood `Nᵢ` of a finite cone point the native smooth structure of the closed
center is the restriction of its glued atlas (`nativeNeighborhoodSmoothCharts`). The complex
structure of `Nᵢ` induces this smooth structure (`finite_smooth_compatible`): through the open
embedding into the open center, the period structure of the open center is real smoothly compatible
with the native smooth structure of the open center, which is the glued structure on the image of
the open center.
-/

noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace
open scoped ContDiff ComplexConjugate Matrix MatrixGroups
set_option autoImplicit false
universe u v w uB uE uV uW uF uG
namespace Center.Native.Complex.Finite
open ComplexGeometry
open Center.Native.FinitePoint Center.Native.FinitePoint.Charts
/-- The native smooth structure on the neighbourhood: the restriction of the glued smooth atlas of
the closed center. -/
def nativeNeighborhoodSmoothCharts (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i) :
    ChartedSpace Center.Native.ModelSpace (Center.Native.FinitePoint.Charts.Neighborhood 0 i r) := by
  letI : ChartedSpace Center.Native.ModelSpace (Center.Native.ToricClosed 0) :=
    Center.Native.ToricCap.gluedChartedSpace (1/2) (by norm_num)
  exact (⟨_,(Center.Native.FinitePoint.Charts.baseDisc i r).isOpen.preimage (Center.Native.continuous_toricProjection 0)⟩ :
    Opens (Center.Native.ToricClosed 0)).instChartedSpace

/-- The inclusion of the open center in the closed center is a smooth local diffeomorphism for the
native smooth structures. -/
private theorem inclusion_smooth_localDiffeo :
    letI : ChartedSpace Center.Native.ModelSpace (Center.Native.ToricClosed 0) :=
      Center.Native.ToricCap.gluedChartedSpace (1/2) (by norm_num)
    IsLocalDiffeomorph 𝓘(ℝ, Center.Native.ModelSpace) 𝓘(ℝ, Center.Native.ModelSpace) ∞
      (Center.Native.toricCuspCap.inclusion 0) := by
  let D := (Center.Native.ToricCap.toricCuspData (1/2) le_rfl).toCuspCapData
  have he := D.cuspEnd_isOpenEmbedding
  have hf := D.shearedCollar_isOpenEmbedding 0
  let _g : ChartedSpace Center.Native.ModelSpace (D.Glued 0) :=
    Glue.chartedSpace (E := Center.Native.ModelSpace) he hf
  show IsLocalDiffeomorph 𝓘(ℝ, Center.Native.ModelSpace) 𝓘(ℝ, Center.Native.ModelSpace) ∞
    (Glue.inl D.cuspEnd (D.shearedCollar 0))
  refine Glue.isLocalDiffeomorph_of_openEmbedding _ (Glue.isOpenEmbedding_inl he hf)
    (fun x => ?_) (fun x => ?_)
  · apply Glue.contMDiffAt_extChartAt_comp_of_eventuallyEq
    refine Filter.Eventually.of_forall fun x' => ?_
    show (𝓘(ℝ, Center.Native.ModelSpace)) ((chartAt Center.Native.ModelSpace
      (Glue.inl D.cuspEnd (D.shearedCollar 0) x)) (Glue.inl D.cuspEnd (D.shearedCollar 0) x')) =
      𝓘(ℝ, Center.Native.ModelSpace) (chartAt Center.Native.ModelSpace x x')
    rw [ComplexManifold.glue_chartAt_inl he hf x]
    exact congrArg _ (congrArg (chartAt Center.Native.ModelSpace x) (Glue.inlHomeo_symm_inl he hf x'))
  · apply (contMDiffAt_extChartAt (I := 𝓘(ℝ, Center.Native.ModelSpace))
      (x := Glue.inl D.cuspEnd (D.shearedCollar 0) x)).congr_of_eventuallyEq
    refine Filter.Eventually.of_forall fun z => ?_
    show 𝓘(ℝ, Center.Native.ModelSpace) (chartAt Center.Native.ModelSpace x
      (((Glue.isOpenEmbedding_inl he hf).toOpenPartialHomeomorph
        (Glue.inl D.cuspEnd (D.shearedCollar 0))).symm z)) =
      𝓘(ℝ, Center.Native.ModelSpace) (chartAt Center.Native.ModelSpace
        (Glue.inl D.cuspEnd (D.shearedCollar 0) x) z)
    rw [ComplexManifold.glue_chartAt_inl he hf x]
    rfl

/-- A map whose composite with a smooth local diffeomorphism is smooth at a point is smooth
there. -/
private theorem real_contMDiffAt_of_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {M N X : Type*} [TopologicalSpace M]
    [TopologicalSpace N] [TopologicalSpace X] [ChartedSpace E M] [ChartedSpace F N]
    [ChartedSpace F X] {φ : N → X} {g : M → N} {x : M}
    (hφ : IsLocalDiffeomorphAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ φ (g x)) (hg : ContinuousAt g x)
    (h : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (φ ∘ g) x) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g x := by
  have hinv := hφ.localInverse_contMDiffAt
  have hcomp := hinv.comp x h
  refine hcomp.congr_of_eventuallyEq ?_
  have hsrc : ∀ᶠ y in 𝓝 x, g y ∈ hφ.localInverse.target :=
    hg.preimage_mem_nhds (hφ.localInverse.open_target.mem_nhds hφ.localInverse_mem_target)
  filter_upwards [hsrc] with y hy
  exact (hφ.localInverse_left_inv hy).symm

/-- The complex structure of the neighbourhood induces its native smooth structure. -/
theorem finite_smooth_compatible (P : PeriodInput) (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i) :
    Smooth (finiteNeighborhoodAtlas P i r).charts (nativeNeighborhoodSmoothCharts i r) id ∧
    Smooth (nativeNeighborhoodSmoothCharts i r) (finiteNeighborhoodAtlas P i r).charts id := by
  let _g : ChartedSpace Center.Native.ModelSpace (Center.Native.ToricClosed 0) :=
    Center.Native.ToricCap.gluedChartedSpace (1/2) (by norm_num)
  have hinc := inclusion_smooth_localDiffeo
  have hloc := finiteToOpen_localBiholomorphic P i r
  have hor := open_real_compatible P
  have hval : ∀ q, Center.Native.toricCuspCap.inclusion 0 (finiteToOpen i r q) = q.val :=
    finiteToOpen_inclusion i r
  have hcont := (finiteToOpen_openEmbedding i r).continuous
  let cn := (finiteNeighborhoodAtlas P i r).charts
  let co := (periodOpenAtlas P).charts
  let cs := nativeNeighborhoodSmoothCharts i r
  -- the map to the open center is real smooth for the complex structure
  have hF : @ContMDiff ℝ _ (EuclideanSpace ℂ (Fin 3)) _ _ (EuclideanSpace ℂ (Fin 3)) _
      𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) _ _ cn Center.Native.ModelSpace _ _ Center.Native.ModelSpace _
      𝓘(ℝ, Center.Native.ModelSpace) _ _ Center.Native.instChartedSpaceOpenCenter ∞
      (finiteToOpen i r) :=
    ComplexManifold.real_contMDiff_comp cn co _ hor.1 (hol_real cn co (by
      let _n := cn
      let _o := co
      exact hloc.contMDiff))
  constructor
  · -- into the open subset: compose with the inclusion
    let _n := cn
    let _s := cs
    show ContMDiff 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) 𝓘(ℝ, Center.Native.ModelSpace) ∞
      (id : Center.Native.FinitePoint.Charts.Neighborhood 0 i r → _)
    intro q
    refine (ContMDiffAt.subtypeVal_comp_iff (⟨_, (Center.Native.FinitePoint.Charts.baseDisc i r).isOpen.preimage
      (Center.Native.continuous_toricProjection 0)⟩ : Opens (Center.Native.ToricClosed 0)) id q).1 ?_
    have h := hinc.contMDiff.contMDiffAt.comp q (hF q)
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q' => ?_)
    exact (hval q').symm
  · let _s := cs
    let _n := cn
    show ContMDiff 𝓘(ℝ, Center.Native.ModelSpace) 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) ∞
      (id : Center.Native.FinitePoint.Charts.Neighborhood 0 i r → _)
    intro q
    -- the map to the open center is real smooth for the native structure
    have hG : ContMDiffAt 𝓘(ℝ, Center.Native.ModelSpace) 𝓘(ℝ, Center.Native.ModelSpace) ∞
        (finiteToOpen i r) q := by
      have hv : ContMDiffAt 𝓘(ℝ, Center.Native.ModelSpace) 𝓘(ℝ, Center.Native.ModelSpace) ∞
          (Center.Native.toricCuspCap.inclusion 0 ∘ finiteToOpen i r) q := by
        have : Center.Native.toricCuspCap.inclusion 0 ∘ finiteToOpen i r = Subtype.val :=
          funext hval
        rw [this]
        exact (contMDiff_subtype_val (U := (⟨_, (Center.Native.FinitePoint.Charts.baseDisc i r).isOpen.preimage
          (Center.Native.continuous_toricProjection 0)⟩ : Opens (Center.Native.ToricClosed 0)))).contMDiffAt
      exact real_contMDiffAt_of_comp (hinc _) hcont.continuousAt hv
    -- the local inverse of the local biholomorphism is real smooth
    have hl := hloc q
    let _o := co
    have hinv : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) ∞
        hl.localInverse (finiteToOpen i r q) :=
      hol_real_at hl.localInverse_contMDiffAt
    have hG' := ComplexManifold.real_contMDiffAt_comp cs Center.Native.instChartedSpaceOpenCenter co
      (hor.2 (finiteToOpen i r q)) hG
    refine ((hinv.comp q hG').congr_of_eventuallyEq ?_)
    have hsrc : ∀ᶠ y in 𝓝 q, y ∈ hl.localInverse.target :=
      hl.localInverse.open_target.mem_nhds hl.localInverse_mem_target
    filter_upwards [hsrc] with y hy
    exact (hl.localInverse_left_inv hy).symm

end Center.Native.Complex.Finite
end
