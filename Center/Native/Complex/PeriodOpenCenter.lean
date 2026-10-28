/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.PeriodPlane
import Center.Native.Complex.PeriodFamily

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace Center.Native.Complex
open ComplexGeometry

def constructedOpenAtlas (c : ℂ) (hc : AdmissibleConstant c) := periodOpenAtlas (constructedPeriodInput c hc)

theorem constructedOpen_smooth (c : ℂ) (hc : AdmissibleConstant c) :
    Smooth (constructedOpenAtlas c hc).charts Center.Native.instChartedSpaceOpenCenter id ∧
    Smooth Center.Native.instChartedSpaceOpenCenter (constructedOpenAtlas c hc).charts id :=
  open_real_compatible (constructedPeriodInput c hc)

theorem constructedOpen_projection (c : ℂ) (hc : AdmissibleConstant c) :
    Hol (constructedOpenAtlas c hc).charts coarseBaseAtlas.charts Center.Native.baseProjection ∧
    Hol (vectorAtlas (constructedPeriodInput c hc).periods).charts (constructedOpenAtlas c hc).charts Center.Native.openCenterMk :=
  ⟨open_projection_holomorphic (constructedPeriodInput c hc),openCenterMk_holomorphic (constructedPeriodInput c hc)⟩

theorem constructedDeck_holomorphic (c : ℂ) (hc : AdmissibleConstant c)
    (g : Center.Native.DeckGroup) :
    Hol (vectorAtlas (constructedPeriodInput c hc).periods).charts
      (vectorAtlas (constructedPeriodInput c hc).periods).charts (fun p : Center.Native.Total 4 => g • p) :=
  deck_holomorphic (constructedPeriodInput c hc) g

def constructedCoarseCoordinate : Center.Native.BaseOrbifold ≃ₜ ℂ := trianglePlaneHomeomorph nativeTriangle

theorem constructedCoarseCoordinate_mk (z : UpperHalfPlane) :
    constructedCoarseCoordinate (Center.Native.baseMk z) = nativeCoarseCoordinate z := rfl

theorem constructedCoarseCoordinate_biholomorphic : Bihol coarseBaseAtlas.charts complexCharts constructedCoarseCoordinate := by
  obtain ⟨f,hf,he⟩ := surface_invariant_descent baseAtlas gamma_holomorphic nativeCoarseCoordinate
    nativeCoarseCoordinate_holomorphic nativeCoarseCoordinate_invariant
  have hfe : f=constructedCoarseCoordinate := by
    funext b
    obtain ⟨z,rfl⟩ := Center.Native.baseMk_surjective b
    exact he z
  rw [hfe] at hf
  refine ⟨hf,?_⟩
  let _ := coarseBaseAtlas.charts
  have hi := liftGerm_curve_inverse coarseBaseAtlas ⟨complexCharts,by infer_instance⟩
    constructedCoarseCoordinate.toOpenPartialHomeomorph hf.contMDiffOn
  exact contMDiffOn_univ.mp hi

def NativeOpenFibre (z : UpperHalfPlane) :=
  {x : Center.Native.OpenCenter // Center.Native.baseProjection x=Center.Native.baseMk z}
instance nativeOpenFibreTopology (z : UpperHalfPlane) : TopologicalSpace (NativeOpenFibre z) :=
  inferInstanceAs (TopologicalSpace {x : Center.Native.OpenCenter // Center.Native.baseProjection x=Center.Native.baseMk z})

private theorem nativeAffineQuotient_projection (x : ConstantAffineQuotient nativeDeckAffine) :
    Center.Native.baseProjection (nativeAffineQuotientHomeomorph x)=
      extensionProjection nativeDeckAffine nativeFullLattice nativeExactExtension x := by
  induction x using Quotient.inductionOn with
  | h p => rfl

private def nativeFibreIdentification (z : UpperHalfPlane) :
    ExtensionFibre nativeDeckAffine nativeFullLattice nativeExactExtension z ≃ₜ NativeOpenFibre z :=
  nativeAffineQuotientHomeomorph.subtype (fun x => by rw [nativeAffineQuotient_projection]; rfl)

def nativeOpenFibreHomeomorph (z : UpperHalfPlane) :
    ResidualLatticeFibre nativeDeckAffine nativeFullLattice nativeExactExtension z ≃ₜ NativeOpenFibre z :=
  (extensionFibreHomeomorph nativeDeckAffine nativeFullLattice nativeExactExtension
    nativeDeck_free_proper.1 nativeDeck_free_proper.2 z).trans (nativeFibreIdentification z)

theorem nativeOpenFibreHomeomorph_mk (z : UpperHalfPlane) (v : Center.Native.E 4) :
    (nativeOpenFibreHomeomorph z (residualLatticeMk nativeDeckAffine nativeFullLattice nativeExactExtension z v)).val =
      Center.Native.openCenterMk (z,v) := rfl

private theorem nativeDeck_period_covariance (c : ℂ) (hc : AdmissibleConstant c) :
    ∀ g : Center.Native.DeckGroup,
      Covariant (constructedPeriodInput c hc).periods (constructedPeriodInput c hc).periods
        (fun z => g • z) (nativeDeckAffine.linear g).toContinuousLinearMap := by
  intro g
  rw [(nativeDeckAffine_coordinates g UpperHalfPlane.I 0).2]
  exact (constructedPeriodInput c hc).covariance (nativeDeckProjection g)

private def nativeAffinePeriodAtlas (c : ℂ) (hc : AdmissibleConstant c) :=
  constantAffineQuotientAtlas nativeDeckAffine nativeDeck_free_proper.1 nativeDeck_free_proper.2
    (constructedPeriodInput c hc).periods (nativeDeck_period_covariance c hc)

private theorem nativeAffineQuotient_holomorphic (c : ℂ) (hc : AdmissibleConstant c) :
    Hol (nativeAffinePeriodAtlas c hc).charts (constructedOpenAtlas c hc).charts
      nativeAffineQuotientHomeomorph := by
  let _ := nativeDeckAffine.action
  apply (quotient_hol_iff (vectorAtlas (constructedPeriodInput c hc).periods)
    (constantAffineQuotient_topology nativeDeckAffine nativeDeck_free_proper.1 nativeDeck_free_proper.2).1
    (constantAffine_holomorphic nativeDeckAffine (constructedPeriodInput c hc).periods
      (nativeDeck_period_covariance c hc)) (constructedOpenAtlas c hc) nativeAffineQuotientHomeomorph).mpr
  exact (constructedOpen_projection c hc).2

theorem nativeOpenFibre_complex (c : ℂ) (hc : AdmissibleConstant c) (z : UpperHalfPlane) :
    ∃ a : Atlas (Fin 2 → ℂ) (NativeOpenFibre z),
      CompactSpace (NativeOpenFibre z) ∧
      Hol a.charts (constructedOpenAtlas c hc).charts (Subtype.val : NativeOpenFibre z → Center.Native.OpenCenter) ∧
      (letI := residualLatticeAction nativeDeckAffine nativeFullLattice nativeExactExtension z
       IsCancelSMul (MulAction.stabilizer Center.Native.Γ z) (Center.Native.E 4 ⧸ nativeFullLattice)) ∧
      ∃ b : Atlas (Fin 2 → ℂ) (ResidualLatticeFibre nativeDeckAffine nativeFullLattice nativeExactExtension z),
        Bihol b.charts a.charts (nativeOpenFibreHomeomorph z) ∧
        (letI := residualLatticeAction nativeDeckAffine nativeFullLattice nativeExactExtension z
         Hol (fibreTorusAtlas (constructedPeriodInput c hc).periods nativeFullLattice z).charts b.charts
           (Quotient.mk _)) := by
  let _ : Finite (MulAction.stabilizer Center.Native.Γ z) :=
    (ProperlyDiscontinuousSMul.finite_stabilizer (Γ := Center.Native.Γ) z).to_subtype
  obtain ⟨a₀,b,hbi,hi,hprojection,hcompact⟩ := extensionFibre_complex nativeDeckAffine nativeFullLattice nativeExactExtension
    nativeDeck_free_proper.1 nativeDeck_free_proper.2 (constructedPeriodInput c hc).periods
      (nativeDeck_period_covariance c hc) z
  let e := nativeFibreIdentification z
  let _ := a₀.charts
  let _ := a₀.manifold
  let a : Atlas (Fin 2 → ℂ) (NativeOpenFibre z) :=
    ⟨ManifoldAtlasTransport.chartedSpace (H := Fin 2 → ℂ) e,
      ManifoldAtlasTransport.isManifold 𝓘(ℂ,Fin 2 → ℂ) 1 e⟩
  have he : Bihol a₀.charts a.charts e := by
    let _ := a.charts
    obtain ⟨ed,hed⟩ := ComplexManifold.transport_biholomorph (E := Fin 2 → ℂ) e
    exact ⟨by simpa only [Hol,← Diffeomorph.coe_toHomeomorph,hed] using ed.contMDiff,
      by simpa only [Hol,← Diffeomorph.coe_toHomeomorph_symm,hed] using ed.symm.contMDiff⟩
  refine ⟨a,?_,?_,residualLatticeAction_free nativeDeckAffine nativeFullLattice nativeExactExtension nativeDeck_free_proper.1 z,b,?_,hprojection⟩
  · let _ := hcompact
    exact e.compactSpace
  · have h := holComp _ _ _ (nativeAffineQuotient_holomorphic c hc) (holComp _ _ _ hi he.2)
    have hmap : (nativeAffineQuotientHomeomorph ∘ Subtype.val ∘ e.symm) =
        (Subtype.val : NativeOpenFibre z → Center.Native.OpenCenter) := by
      funext x
      exact congrArg Subtype.val (e.apply_symm_apply x)
    let _ := a.charts
    let _ := (constructedOpenAtlas c hc).charts
    exact h.congr (fun x => (congrFun hmap x).symm)
  · constructor
    · exact holComp b.charts a₀.charts a.charts he.1 hbi.1
    · change Hol a.charts b.charts ((extensionFibreHomeomorph nativeDeckAffine nativeFullLattice
        nativeExactExtension nativeDeck_free_proper.1 nativeDeck_free_proper.2 z).symm ∘ e.symm)
      exact holComp a.charts a₀.charts b.charts hbi.2 he.2

end Center.Native.Complex
end
