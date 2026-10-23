/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Toric.A2.CentralHomology
import Center.Native.CuspFibre.CollapseCoordinates
import Center.Native.CuspFibre.CollapseEdges
import Lib.AlgebraicTopology.SingularHomology.OrientedPolygon
import Lib.Geometry.Toric.A2.PlanarHexagon
import Center.Native.CuspFibre.Geometry

/-!
# The polygon class

In the planar coordinates `(X, Y)` of the positive hexagon the polygon chain is a relative cycle
modulo the complement of the centre, with the positive local class there
(`polygonChain_positive_local`): its boundary runs counterclockwise once around the centre.
The base map `q_H = G⁻¹ ∘ (X, Y)` is positive (`det G⁻¹ = 1/3`) and identifies the opposite
sides, so the image of the polygon chain is an absolute cycle of the base torus whose local class
at `0` is positive; hence it is the top class `[T_B]` (`polygonChain_baseClass`).  At zero angle
the collapse restricted to the polygon is `s ∘ q_H`, so the polygon class of the fibre is
`s_*[T_B]` (`baseSection_topClass_eq_polygonClass`), the first fibre coordinate.
-/

set_option autoImplicit false
noncomputable section
open Set Topology CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2
open _root_.Geometry.Toric.A2 _root_.SingularChains _root_.SingularMayerVietoris _root_.RelativeSingularHomology
open SingularHomology.OrientedPolygon

def hexagonIntoPlane : C(Hexagon,Plane) :=
  ⟨fun h => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(hexagonCoords h.1).1,(hexagonCoords h.1).2], by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    have := _root_.Center.Native.CuspFibre.nativeModelHypotheses
    have h0 : Continuous fun h : Hexagon => (hexagonCoords h.1).1 :=
      ((continuous_lam 0).sub (continuous_lam 1)).comp continuous_subtype_val
    have h1 : Continuous fun h : Hexagon => (hexagonCoords h.1).2 :=
      ((continuous_lam 2).sub (continuous_lam 1)).comp continuous_subtype_val
    fin_cases i
    · exact h0
    · exact h1⟩

/-! ### The sides of the hexagon in the plane -/

private theorem hexagonIntoPlane_apply (h : Hexagon) : hexagonIntoPlane h = planePoint (hexagonCoords h.1) := by
  ext i; fin_cases i <;> rfl

private theorem hexagonEdge_eq_collapseSide [ModelHypotheses] (k : Fin 6) (s : SingularChains.Simplex 1) :
    hexagonEdge k s = collapseSide k (stdSimplexHomeomorphUnitInterval s) := by
  change hexagonEdge k s = hexagonEdge k (stdSimplexHomeomorphUnitInterval.symm
    (stdSimplexHomeomorphUnitInterval s))
  rw [Homeomorph.symm_apply_apply]

private theorem hexagonIntoPlane_edge [ModelHypotheses] (k : Fin 6) (s : SingularChains.Simplex 1) :
    hexagonIntoPlane (hexagonEdge k s) = planePoint (sideStart k +
      sideRatio (stdSimplexHomeomorphUnitInterval s) • (sideEnd k - sideStart k)) := by
  rw [hexagonIntoPlane_apply, hexagonEdge_eq_collapseSide, collapseSide_coordinates]
  congr 1
  fin_cases k <;> ext <;> simp [sideStart, sideEnd, sideRatio] <;> ring

private theorem inducedChain_sideTau [ModelHypotheses] (k : Fin 6) :
    inducedChain (subtypeInclusion ({(0 : Plane)}ᶜ : Set Plane)) 1 (pathChain (sideTau k)) =
      simplexChain Plane 1 (hexagonIntoPlane.comp (hexagonEdge k)) := by
  rw [SingularChains.inducedChain_pathChain, pathChain]
  congr 1
  ext1 s
  rw [ContinuousMap.comp_apply, hexagonIntoPlane_edge]
  rfl

/-! ### The polygon chain in the plane and the fan of the hexagon -/

private theorem polygonChain_plane_boundary_eq [ModelHypotheses] :
    ((singularComplex Plane).d 2 1).hom (inducedChain hexagonIntoPlane 2 polygonChain) =
      inducedChain (subtypeInclusion ({(0 : Plane)}ᶜ : Set Plane)) 1
        (∑ k : Fin 6, (-1 : ℤ) ^ (k.1 + 1) • pathChain (sideTau k)) := by
  rw [← SingularChains.inducedChain_boundary, polygonChain_boundary, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul, map_zsmul, inducedChain_simplex, inducedChain_sideTau]

theorem polygonChain_plane_boundary [ModelHypotheses] :
  ((singularComplex Plane).d 2 1).hom (inducedChain hexagonIntoPlane 2 polygonChain) ∈
    supportedChainSubmodule ({(0:Plane)}ᶜ) 1 := by
  rw [polygonChain_plane_boundary_eq]
  exact inducedChain_punctured_mem 1 _
theorem polygonChain_positive_local [ModelHypotheses] :
  relativeHomologyClass ({(0:Plane)}ᶜ) 2 (inducedChain hexagonIntoPlane 2 polygonChain)
    polygonChain_plane_boundary = planeLocalClass 0 := by
  choose b hb using sideTau_sideLin_class
  refine (planeRelativeClass_eq 0 _ hexagonFan
    (inducedChain (subtypeInclusion ({(0 : Plane)}ᶜ : Set Plane)) 2
      (∑ k : Fin 6, (-1 : ℤ) ^ (k.1 + 1) • b k)) _ hexagonFan_boundary_mem
    (inducedChain_punctured_mem 2 _) ?_).trans hexagonFan_local
  rw [map_sub, map_sub, polygonChain_plane_boundary_eq, hexagonFan_boundary_eq,
    ← SingularChains.inducedChain_boundary, ← map_sub, ← map_sub, map_sum]
  have hb' : ∀ k, ((singularComplex _).d 2 1).hom (b k) = pathChain (sideTau k) - pathChain (sideLin k) :=
    hb
  simp only [map_zsmul, hb']
  have hz : ∀ k : Fin 6, (-1 : ℤ) ^ (k.1 + 1) • pathChain (sideTau k) -
      (-1 : ℤ) ^ (k.1 + 1) • pathChain (sideLin k) -
      (-1 : ℤ) ^ (k.1 + 1) • (pathChain (sideTau k) - pathChain (sideLin k)) = 0 := fun k => by
    exact sub_eq_zero.mpr (zsmul_sub _ _ _).symm
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  simp only [hz, Finset.sum_const_zero, map_zero]

/-! ### The base map of the polygon -/

private theorem baseHexagon_edge_opposite [ModelHypotheses] (k : Fin 6) :
    baseHexagon.comp (hexagonEdge (k + 3)) = baseHexagon.comp (hexagonEdge k) := by
  ext1 t
  have h := DFunLike.congr_fun (polarQ_edge_opposite k) (t, 0)
  have e : ∀ h : Hexagon, baseHexagon h = baseProjection (polarQ (h, 0)) := fun h => by
    change baseProjection (normalization h.1) = baseProjection (normalization (polarSurface (h, 0)))
    rw [polarSurface_zero]
  change baseHexagon (hexagonEdge (k + 3) t) = baseHexagon (hexagonEdge k t)
  rw [e, e]
  exact congrArg baseProjection h

/-- The polygon in the linear coordinates of the base. -/
private def hexagonToBase : C(Hexagon, Plane) := (affinePlane baseLinear 0).comp hexagonIntoPlane

private theorem hexagonToBase_apply (h : Hexagon) (i : Fin 2) :
    hexagonToBase h i = hexLinInv (hexagonCoords h.1) i := by
  change (baseLinear (hexagonIntoPlane h) + 0) i = _
  rw [add_zero, hexagonIntoPlane_apply]
  fin_cases i
  · exact baseLinear_apply_zero _
  · exact baseLinear_apply_one _

private theorem baseHexagon_eq_comp [ModelHypotheses] :
    baseHexagon = planeTorusProjection.comp hexagonToBase := by
  ext1 h
  rw [baseHexagon_eq_coordinateProjection]
  change _ = _root_.PeriodTorusHigherHomology.coordinateProjection 2 (fun i => hexagonToBase h i)
  congr 1
  funext i
  rw [hexagonToBase_apply]
  rfl

/-- The centre of the polygon. -/
private def hexCentre [ModelHypotheses] : Hexagon := hexInv ⟨(0, 0), by simp [hexagonRegion]⟩

private theorem hexagonCoords_hexCentre [ModelHypotheses] : hexagonCoords hexCentre.1 = (0, 0) :=
  hexagonCoords_hexInv _

private theorem eq_hexCentre [ModelHypotheses] {h : Hexagon} (hh : hexagonCoords h.1 = (0, 0)) :
    h = hexCentre :=
  hexagonCoords_injective (hh.trans hexagonCoords_hexCentre.symm)

private theorem hexagonToBase_hexCentre [ModelHypotheses] : hexagonToBase hexCentre = 0 := by
  ext i
  rw [hexagonToBase_apply, hexagonCoords_hexCentre]
  fin_cases i <;> simp [hexLinInv]

private theorem hexagonToBase_unique [ModelHypotheses] (h : Hexagon)
    (hh : planeTorusProjection (hexagonToBase h) = planeTorusProjection 0) : h = hexCentre := by
  rw [planeTorusProjection_apply, planeTorusProjection_apply, ← sub_eq_zero, ← map_sub,
    _root_.PeriodTorusHigherHomology.coordinateProjection_eq_zero_iff] at hh
  obtain ⟨n, hn⟩ := hh
  have hP : hexLinInv (hexagonCoords h.1) = fun i => (n i : ℝ) := by
    funext i
    have := congrFun hn i
    simp only [Pi.sub_apply, PiLp.zero_apply, sub_zero, hexagonToBase_apply] at this
    exact this
  have hP' : hexagonCoords h.1 = hexInt n := by
    rw [hexInt, ← hP, hexLin_hexLinInv]
  by_cases hn0 : n = 0
  · apply eq_hexCentre
    rw [hP', hn0, hexInt]
    simp [hexLin]
  · have h2 := two_le_hexGauge_hexInt hn0
    have h1 := hexGauge_le_one_of_mem (hexagonCoords_mem h)
    rw [hP'] at h1
    linarith

private theorem polygonChain_boundary_centre [ModelHypotheses] :
    ((singularComplex Hexagon).d 2 (2 - 1)).hom polygonChain ∈
      supportedChainSubmodule ({hexCentre}ᶜ) (2 - 1) := by
  change ((singularComplex Hexagon).d 2 1).hom polygonChain ∈ supportedChainSubmodule _ 1
  rw [polygonChain_boundary]
  refine Submodule.sum_mem _ fun k _ => (supportedChainSubmodule _ 1).toAddSubgroup.zsmul_mem ?_ _
  refine simplexChain_mem_supported _ 1 _ ?_
  rintro _ ⟨t, rfl⟩ h
  rw [Set.mem_singleton_iff] at h
  apply onSide_ne_zero k (edge_side k t)
  rw [h, hexagonCoords_hexCentre]

theorem polygonChain_base_cycle [ModelHypotheses] :
  ((singularComplex TB).d 2 1).hom (inducedChain baseHexagon 2 polygonChain) = 0 := by
  rw [← SingularChains.inducedChain_boundary, polygonChain_boundary, map_sum]
  simp only [map_zsmul, inducedChain_simplex, Fin.sum_univ_six]
  simp only [show ((0 : Fin 6) : ℕ) = 0 from rfl, show ((1 : Fin 6) : ℕ) = 1 from rfl,
    show ((2 : Fin 6) : ℕ) = 2 from rfl, show ((3 : Fin 6) : ℕ) = 3 from rfl,
    show ((4 : Fin 6) : ℕ) = 4 from rfl, show ((5 : Fin 6) : ℕ) = 5 from rfl]
  have h3 : (3 : Fin 6) = 0 + 3 := rfl
  have h4 : (4 : Fin 6) = 1 + 3 := rfl
  have h5 : (5 : Fin 6) = 2 + 3 := rfl
  rw [h3, h4, h5, baseHexagon_edge_opposite, baseHexagon_edge_opposite, baseHexagon_edge_opposite]
  norm_num
  abel
theorem polygonChain_base_local [ModelHypotheses] :
  relativeProjectionHomologyMap ({(0:TB)}ᶜ) 2
    (ModuleHomology.cycleClass (singularComplex TB) 2
      (ModuleHomology.mkCycle (singularComplex TB) 2
        (inducedChain baseHexagon 2 polygonChain) polygonChain_base_cycle)) =
    torusLocalClass 0 := by
  have hunique : ∀ p, planeTorusProjection (hexagonToBase p) = planeTorusProjection 0 →
      p = hexCentre := hexagonToBase_unique
  have hF : Set.MapsTo hexagonToBase ({hexCentre}ᶜ) ({0}ᶜ) := fun p hp h =>
    hp (hunique p (by rw [Set.mem_singleton_iff.mp h]))
  have hQ : Set.MapsTo (planeTorusProjection.comp hexagonToBase) ({hexCentre}ᶜ)
      ({planeTorusProjection 0}ᶜ) := fun p hp h =>
    hp (hunique p (Set.mem_singleton_iff.mp h))
  let O : Set Hexagon := {p | |(hexagonCoords p.1).1| < 1 / 4 ∧ |(hexagonCoords p.1).2| < 1 / 4}
  have hcont0 : Continuous fun p : Hexagon => (hexagonCoords p.1).1 :=
    ((continuous_lam 0).sub (continuous_lam 1)).comp continuous_subtype_val
  have hcont1 : Continuous fun p : Hexagon => (hexagonCoords p.1).2 :=
    ((continuous_lam 2).sub (continuous_lam 1)).comp continuous_subtype_val
  have hO : IsOpen O :=
    (isOpen_lt hcont0.abs continuous_const).inter (isOpen_lt hcont1.abs continuous_const)
  have hkO : hexCentre ∈ O := by
    change |(hexagonCoords hexCentre.1).1| < 1 / 4 ∧ |(hexagonCoords hexCentre.1).2| < 1 / 4
    rw [hexagonCoords_hexCentre]
    norm_num
  have hFO : ∀ p ∈ O, hexagonToBase p ∈ halfBox 0 := by
    rintro p ⟨h0, h1⟩ i
    rw [abs_lt] at h0 h1
    rw [hexagonToBase_apply, PiLp.zero_apply, sub_zero, abs_lt]
    fin_cases i <;> simp [hexLinInv] <;> constructor <;> linarith
  have ha : relativeHomologyMap hexagonToBase hF 2
      (relativeHomologyClass ({hexCentre}ᶜ) 2 polygonChain polygonChain_boundary_centre) =
        planeLocalClass 0 := by
    have hmaps : Set.MapsTo (affinePlane baseLinear 0) ({0}ᶜ) ({0}ᶜ) := by
      intro y hy h
      apply hy
      rw [Set.mem_singleton_iff] at h ⊢
      change baseLinear y + 0 = 0 at h
      rw [add_zero] at h
      exact baseLinear.injective (h.trans (map_zero baseLinear).symm)
    rw [← planeLocalClass_affine_eq baseLinear baseLinear_det 0 0 0 (by simp) hmaps,
      ← polygonChain_positive_local, relativeHomologyMap_relativeHomologyClass,
      relativeHomologyMap_relativeHomologyClass]
    apply _root_.SimplexGenerator.relativeHomologyClass_congr
    rw [hexagonToBase, SingularChains.inducedChain_comp, LinearMap.comp_apply, sub_self]
    exact zero_mem _
  have key := torusLocal_of_lift hexagonToBase hexCentre 0 hexagonToBase_hexCentre hO hkO hFO
    hunique _ hF hQ ha
  rw [relativeHomologyMap_relativeHomologyClass] at key
  rw [relativeProjectionHomologyMap_cycleClass, ← key]
  apply _root_.SimplexGenerator.relativeHomologyClass_congr
  change inducedChain baseHexagon 2 polygonChain - _ ∈ _
  rw [baseHexagon_eq_comp, sub_self]
  exact zero_mem _
theorem polygonChain_baseClass [ModelHypotheses] : ∃ h,
  ModuleHomology.cycleClass (singularComplex TB) 2
    (ModuleHomology.mkCycle (singularComplex TB) 2
      (inducedChain baseHexagon 2 polygonChain) h) =
      _root_.PeriodTorusHigherHomology.productTorusTopClass 2 := by
  refine ⟨polygonChain_base_cycle, torus_local_injective (0 : TB) ?_⟩
  rw [polygonChain_base_local]
  exact (productTorusTopClass_local 0).symm
theorem baseSection_baseHexagon [ModelHypotheses] :
  baseSection.comp baseHexagon = polarQ.comp (_root_.SingularHomology.crossInsertRight (0 : Tf)) := by
  ext1 h
  change collapse (baseIncl (baseHexagon h)) = polarQ (h, 0)
  rw [baseIncl_eq, collapse_polar]
  rfl
theorem baseSection_topClass_eq_polygonClass [ModelHypotheses] :
  Hmap baseSection 2 (_root_.PeriodTorusHigherHomology.productTorusTopClass 2) = polygonClass := by
  obtain ⟨h, hh⟩ := polygonChain_baseClass
  rw [← hh, polygonClass]
  change (HomologicalComplex.homologyMap (singularChainMap baseSection) 2).hom _ = _
  rw [ModuleHomology.homologyMap_cycleClass]
  congr 1
  apply Subtype.ext
  rw [ModuleHomology.mapCycles_val]
  change inducedChain baseSection 2 (inducedChain baseHexagon 2 polygonChain) =
    inducedChain (normalization.comp polarSurface) 2
      (SingularHomology.crossProductTriangle Hexagon Tf 0 polygonChain
        (SingularHomology.pointCycle (0 : Tf)).1)
  rw [show (SingularHomology.pointCycle (0 : Tf)).1 = SingularChains.pointChain 0 from rfl,
    Hurewicz.DegreeTwo.crossProductTriangle_point_right, ← LinearMap.comp_apply,
    ← SingularChains.inducedChain_comp, ← LinearMap.comp_apply (inducedChain _ 2),
    ← SingularChains.inducedChain_comp, baseSection_baseHexagon]
  rfl
theorem baseClass_coordinates [ModelHypotheses] :
  fibreHomologyCoordinates 2 (Hmap baseSection 2 (_root_.PeriodTorusHigherHomology.productTorusTopClass 2)) =
    ![1,0,0,0] := by
  rw [baseSection_topClass_eq_polygonClass]
  have h : (AddEquiv.ofBijective degreeTwoMap degreeTwoMap_bijective).symm polygonClass = (0, 1) := by
    rw [AddEquiv.symm_apply_eq]
    change polygonClass = Hmap (inclusion doubleLocus) 2 0 + (1 : ℤ) • polygonClass
    rw [map_zero, zero_add, one_smul]
  simp only [fibreHomologyCoordinates, intLinearEquiv_apply, AddEquiv.trans_apply, h]
  change consAddEquiv ((doubleHomologyCoordinates 2) 0, 1) = _
  rw [map_zero]
  funext i
  fin_cases i <;> rfl
end Geometry.Toric.A2
