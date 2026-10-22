/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Toric.A2.CentralHomology
import Center.Native.CuspFibre.CollapseCoordinates
import Center.Native.CuspFibre.CollapseEdges
import Lib.AlgebraicTopology.SingularHomology.OrientedPolygon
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
/-! ### Comparing relative classes of plane chains at a point -/

theorem planeHomology_two_subsingleton : Subsingleton (SingularHomology Plane 2) :=
  _root_.SingularHomology.contractible_homology_subsingleton _ 2 (by norm_num)

/-- Two chains whose difference is a boundary up to a chain missing `y` have the same class at
`y`. -/
theorem planeRelativeClass_eq (y : Plane) (c c' w : Chains Plane 2)
    (hc : ((singularComplex Plane).d 2 (2 - 1)).hom c ∈ supportedChainSubmodule ({y}ᶜ) (2 - 1))
    (hc' : ((singularComplex Plane).d 2 (2 - 1)).hom c' ∈ supportedChainSubmodule ({y}ᶜ) (2 - 1))
    (hw : w ∈ supportedChainSubmodule ({y}ᶜ) 2)
    (hcyc : ((singularComplex Plane).d 2 1).hom (c - c' - w) = 0) :
    relativeHomologyClass ({y}ᶜ) 2 c hc = relativeHomologyClass ({y}ᶜ) 2 c' hc' := by
  have hz : ModuleHomology.cycleClass (singularComplex Plane) 2
      (ModuleHomology.mkCycle _ 2 (c - c' - w) hcyc) = 0 :=
    @Subsingleton.elim _ planeHomology_two_subsingleton _ _
  obtain ⟨u, hu⟩ := (ModuleHomology.cycleClass_eq_zero_iff _ 2 _).mp hz
  have hcc : ((singularComplex Plane).d 2 (2 - 1)).hom (c - c') ∈
      supportedChainSubmodule ({y}ᶜ) (2 - 1) := by
    rw [map_sub]; exact Submodule.sub_mem _ hc hc'
  have hsub : relativeHomologyClass ({y}ᶜ) 2 c hc - relativeHomologyClass ({y}ᶜ) 2 c' hc' =
      relativeHomologyClass ({y}ᶜ) 2 (c - c') hcc := by
    unfold relativeHomologyClass
    rw [← map_sub]
    congr 1
  rw [← sub_eq_zero, hsub, relativeHomologyClass_eq_zero_iff]
  refine ⟨u, ?_⟩
  change ((singularComplex Plane).d 3 2).hom u - (c - c') ∈ _
  rw [hu]
  change c - c' - w - (c - c') ∈ _
  rw [show c - c' - w - (c - c') = -w by abel]
  exact Submodule.neg_mem _ hw

/-- The radial direction from `y ∉ Sb` of the points of `Sb`. -/
def directionFrom (Sb : Set Plane) {y : Plane} (hy : y ∉ Sb) :
    C(Sb, SphereHomology.UnitSphere 1) :=
  (_root_.SimplexGenerator.radial 1 y).comp
    (pairRestrict (ContinuousMap.id Plane) (show Set.MapsTo (ContinuousMap.id Plane) Sb ({y}ᶜ) from
      fun _ hs h => hy (Set.mem_singleton_iff.mp h ▸ hs)))

theorem radial_pairConnecting_restriction (c : Chains Plane 2) (Sb : Set Plane)
    (hcSb : ((singularComplex Plane).d 2 (2 - 1)).hom c ∈ supportedChainSubmodule Sb (2 - 1))
    {y : Plane} (hy : y ∉ Sb)
    (hc : ((singularComplex Plane).d 2 (2 - 1)).hom c ∈ supportedChainSubmodule ({y}ᶜ) (2 - 1)) :
    singularHomologyMap (_root_.SimplexGenerator.radial 1 y) 1
        (pairConnecting Plane ({y}ᶜ) 1 (relativeHomologyClass ({y}ᶜ) 2 c hc)) =
      singularHomologyMap (directionFrom Sb hy) 1
        (pairConnecting Plane Sb 1 (relativeHomologyClass Sb 2 c hcSb)) := by
  have hmaps : Set.MapsTo (ContinuousMap.id Plane) Sb ({y}ᶜ) :=
    fun _ hs h => hy (Set.mem_singleton_iff.mp h ▸ hs)
  have hrel : relativeHomologyClass ({y}ᶜ) 2 c hc =
      relativeHomologyMap (ContinuousMap.id Plane) hmaps 2 (relativeHomologyClass Sb 2 c hcSb) := by
    rw [relativeHomologyMap_relativeHomologyClass]
    congr 1
    rw [SingularChains.inducedChain_id]
    rfl
  have hnat := LinearMap.congr_fun (pairConnecting_naturality (ContinuousMap.id Plane) hmaps 1)
    (relativeHomologyClass Sb 2 c hcSb)
  simp only [LinearMap.comp_apply] at hnat
  rw [hrel, ← hnat, directionFrom, _root_.SingularHomology.singularHomologyMap_comp]
  rfl

/-- The local class of a plane chain at a point moves along paths avoiding the support of its
boundary. -/
theorem planeRelativeClass_move (c : Chains Plane 2) (Sb : Set Plane)
    (hcSb : ((singularComplex Plane).d 2 (2 - 1)).hom c ∈ supportedChainSubmodule Sb (2 - 1))
    {y₀ y₁ : Plane} (γ : Path y₀ y₁) (hγ : ∀ t, γ t ∉ Sb)
    (hc₀ : ((singularComplex Plane).d 2 (2 - 1)).hom c ∈ supportedChainSubmodule ({y₀}ᶜ) (2 - 1))
    (hc₁ : ((singularComplex Plane).d 2 (2 - 1)).hom c ∈ supportedChainSubmodule ({y₁}ᶜ) (2 - 1))
    (h₀ : relativeHomologyClass ({y₀}ᶜ) 2 c hc₀ = planeLocalClass y₀) :
    relativeHomologyClass ({y₁}ᶜ) 2 c hc₁ = planeLocalClass y₁ := by
  have hy₀ : y₀ ∉ Sb := γ.source ▸ hγ 0
  have hy₁ : y₁ ∉ Sb := γ.target ▸ hγ 1
  have hne : ∀ (t : unitInterval) (s : Sb), (s : Plane) - γ t ≠ 0 := fun t s h =>
    hγ t (sub_eq_zero.mp h ▸ s.2)
  have hhom : (directionFrom Sb hy₀).Homotopic (directionFrom Sb hy₁) := by
    refine ⟨{ toFun := fun q => ⟨‖(q.2 : Plane) - γ q.1‖⁻¹ • ((q.2 : Plane) - γ q.1), by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne q.1 q.2))]⟩
              continuous_toFun := ?_
              map_zero_left := fun s => ?_
              map_one_left := fun s => ?_ }⟩
    · refine Continuous.subtype_mk ?_ _
      have hc : Continuous fun q : unitInterval × Sb => (q.2 : Plane) - γ q.1 :=
        (continuous_subtype_val.comp continuous_snd).sub (γ.continuous.comp continuous_fst)
      exact (hc.norm.inv₀ fun q => norm_ne_zero_iff.mpr (hne q.1 q.2)).smul hc
    · apply Subtype.ext
      simp [directionFrom, _root_.SimplexGenerator.radial_apply]
    · apply Subtype.ext
      simp [directionFrom, _root_.SimplexGenerator.radial_apply]
  apply pairConnecting_injective ({y₁}ᶜ : Set Plane) 1 planeHomology_two_subsingleton
  apply (_root_.SimplexGenerator.radial_bijective 0 y₁ 1).injective
  change singularHomologyMap (_root_.SimplexGenerator.radial 1 y₁) 1 _ =
    singularHomologyMap (_root_.SimplexGenerator.radial 1 y₁) 1 _
  rw [radial_pairConnecting_restriction c Sb hcSb hy₁ hc₁,
    ← _root_.SingularHomology.homotopic_homologyMap hhom,
    ← radial_pairConnecting_restriction c Sb hcSb hy₀ hc₀, h₀,
    SingularHomology.OrientedPolygon.radial_pairConnecting_planeLocalClass,
    SingularHomology.OrientedPolygon.radial_pairConnecting_planeLocalClass]

/-! ### The sides of the hexagon in the plane -/

/-- The point of the plane with coordinates `P`. -/
def planePoint (P : ℝ × ℝ) : Plane := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![P.1, P.2]

theorem planePoint_zero (P : ℝ × ℝ) : planePoint P 0 = P.1 := rfl
theorem planePoint_one (P : ℝ × ℝ) : planePoint P 1 = P.2 := rfl

theorem planePoint_add (P Q : ℝ × ℝ) : planePoint (P + Q) = planePoint P + planePoint Q := by
  ext i; fin_cases i <;> rfl

theorem planePoint_smul (c : ℝ) (P : ℝ × ℝ) : planePoint (c • P) = c • planePoint P := by
  ext i; fin_cases i <;> rfl

theorem hexagonIntoPlane_apply (h : Hexagon) : hexagonIntoPlane h = planePoint (hexagonCoords h.1) := by
  ext i; fin_cases i <;> rfl

/-- The initial vertices of the six sides. -/
def sideStart : Fin 6 → ℝ × ℝ := ![(-1,-1),(0,1),(0,1),(1,0),(1,0),(-1,-1)]

/-- The final vertices of the six sides. -/
def sideEnd : Fin 6 → ℝ × ℝ := ![(-1,0),(-1,0),(1,1),(1,1),(0,-1),(0,-1)]

theorem hexagonEdge_eq_collapseSide [ModelHypotheses] (k : Fin 6) (s : SingularChains.Simplex 1) :
    hexagonEdge k s = collapseSide k (stdSimplexHomeomorphUnitInterval s) := by
  change hexagonEdge k s = hexagonEdge k (stdSimplexHomeomorphUnitInterval.symm
    (stdSimplexHomeomorphUnitInterval s))
  rw [Homeomorph.symm_apply_apply]

theorem hexagonIntoPlane_edge [ModelHypotheses] (k : Fin 6) (s : SingularChains.Simplex 1) :
    hexagonIntoPlane (hexagonEdge k s) = planePoint (sideStart k +
      sideRatio (stdSimplexHomeomorphUnitInterval s) • (sideEnd k - sideStart k)) := by
  rw [hexagonIntoPlane_apply, hexagonEdge_eq_collapseSide, collapseSide_coordinates]
  congr 1
  fin_cases k <;> ext <;> simp [sideStart, sideEnd, sideRatio] <;> ring

/-- The line of the `k`-th side misses the origin. -/
theorem sideLine_ne_zero (k : Fin 6) (u : ℝ) :
    planePoint (sideStart k + u • (sideEnd k - sideStart k)) ≠ 0 := by
  intro h
  have h0 := congrArg (fun z : Plane => z 0) h
  have h1 := congrArg (fun z : Plane => z 1) h
  simp only [planePoint_zero, planePoint_one, PiLp.zero_apply] at h0 h1
  fin_cases k <;> simp [sideStart, sideEnd] at h0 h1 <;> linarith

/-- The line of the `k`-th side, in the punctured plane. -/
def sideLine (k : Fin 6) : C(ℝ, ({(0 : Plane)}ᶜ : Set Plane)) :=
  ⟨fun u => ⟨planePoint (sideStart k + u • (sideEnd k - sideStart k)), sideLine_ne_zero k u⟩, by
    refine Continuous.subtype_mk ?_ _
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_const.add (continuous_id.mul continuous_const)
    · exact continuous_const.add (continuous_id.mul continuous_const)⟩

/-- The reparametrization `τ` of the sides, as a path of real numbers. -/
def ratioPath : Path (0 : ℝ) 1 where
  toFun := sideRatio
  continuous_toFun := by
    unfold sideRatio
    refine Continuous.div (by fun_prop) (by fun_prop) fun t => (sideRatio_denom_pos t).ne'
  source' := by simp [sideRatio]
  target' := by simp [sideRatio]

/-- The straight path from `0` to `1`. -/
def unitSegment : Path (0 : ℝ) 1 where
  toFun t := t
  continuous_toFun := continuous_subtype_val
  source' := rfl
  target' := rfl

/-- The affine `1`-simplex from `A` to `B`. -/
def segSimplex (A B : Plane) : C(SingularChains.Simplex 1, Plane) :=
  ⟨fun s => (s 0 : ℝ) • A + (s 1 : ℝ) • B,
    (((continuous_apply 0).comp continuous_subtype_val).smul continuous_const).add
      (((continuous_apply 1).comp continuous_subtype_val).smul continuous_const)⟩

/-- The affine triangle with vertices `0`, `A`, `B`. -/
def fanSimplex (A B : Plane) : C(SingularChains.Simplex 2, Plane) :=
  ⟨fun s => (s 1 : ℝ) • A + (s 2 : ℝ) • B,
    (((continuous_apply 1).comp continuous_subtype_val).smul continuous_const).add
      (((continuous_apply 2).comp continuous_subtype_val).smul continuous_const)⟩

theorem stdSimplexHomeomorphUnitInterval_coe (s : SingularChains.Simplex 1) :
    ((stdSimplexHomeomorphUnitInterval s : unitInterval) : ℝ) = s 1 := rfl

theorem simplex_one_zero (s : SingularChains.Simplex 1) : (s 0 : ℝ) = 1 - s 1 := by
  have h := stdSimplex.sum_eq_one s
  rw [Fin.sum_univ_two] at h
  linarith

/-- The `k`-th side, `τ`-parametrized, in the punctured plane. -/
def sideTau (k : Fin 6) : Path (sideLine k 0) (sideLine k 1) :=
  ratioPath.map (sideLine k).continuous

/-- The `k`-th side, linearly parametrized, in the punctured plane. -/
def sideLin (k : Fin 6) : Path (sideLine k 0) (sideLine k 1) :=
  unitSegment.map (sideLine k).continuous

theorem inducedChain_sideTau [ModelHypotheses] (k : Fin 6) :
    inducedChain (subtypeInclusion ({(0 : Plane)}ᶜ : Set Plane)) 1 (pathChain (sideTau k)) =
      simplexChain Plane 1 (hexagonIntoPlane.comp (hexagonEdge k)) := by
  rw [SingularChains.inducedChain_pathChain, pathChain]
  congr 1
  ext1 s
  rw [ContinuousMap.comp_apply, hexagonIntoPlane_edge]
  rfl

theorem inducedChain_sideLin (k : Fin 6) :
    inducedChain (subtypeInclusion ({(0 : Plane)}ᶜ : Set Plane)) 1 (pathChain (sideLin k)) =
      simplexChain Plane 1 (segSimplex (planePoint (sideStart k)) (planePoint (sideEnd k))) := by
  rw [SingularChains.inducedChain_pathChain, pathChain]
  congr 1
  ext1 s
  change planePoint (sideStart k + (s 1 : ℝ) • (sideEnd k - sideStart k)) =
    (s 0 : ℝ) • planePoint (sideStart k) + (s 1 : ℝ) • planePoint (sideEnd k)
  rw [simplex_one_zero, planePoint_add, planePoint_smul, sub_eq_add_neg, planePoint_add,
    show -sideStart k = (-1 : ℝ) • sideStart k by simp, planePoint_smul]
  module

theorem sideTau_sideLin_class (k : Fin 6) :
    ∃ b : Chains ({(0 : Plane)}ᶜ : Set Plane) 2,
      boundaryTwo _ b = pathChain (sideTau k) - pathChain (sideLin k) := by
  have h : pathClass (sideTau k) = pathClass (sideLin k) :=
    pathClass_homotopic ((SimplyConnectedSpace.paths_homotopic ratioPath unitSegment).map (sideLine k))
  exact (chainClass_eq_iff _ _ _).mp h

theorem fanSimplex_boundary (A B : Plane) :
    ((singularComplex Plane).d 2 1).hom (simplexChain Plane 2 (fanSimplex A B)) =
      simplexChain Plane 1 (segSimplex A B) - simplexChain Plane 1 (segSimplex 0 B) +
        simplexChain Plane 1 (segSimplex 0 A) := by
  rw [boundary_simplex, Fin.sum_univ_three]
  have h0 : (fanSimplex A B).comp (simplexFace 1 0) = segSimplex A B := by
    ext1 s
    change (simplexFace 1 0 s 1 : ℝ) • A + (simplexFace 1 0 s 2 : ℝ) • B = (s 0 : ℝ) • A + (s 1 : ℝ) • B
    rw [show (1 : Fin 3) = (0 : Fin 3).succAbove 0 from rfl,
      show (2 : Fin 3) = (0 : Fin 3).succAbove 1 from rfl,
      simplexFace_apply_succAbove, simplexFace_apply_succAbove]
  have h1 : (fanSimplex A B).comp (simplexFace 1 1) = segSimplex 0 B := by
    ext1 s
    change (simplexFace 1 1 s 1 : ℝ) • A + (simplexFace 1 1 s 2 : ℝ) • B = (s 0 : ℝ) • 0 + (s 1 : ℝ) • B
    rw [simplexFace_apply_self, show (2 : Fin 3) = (1 : Fin 3).succAbove 1 from rfl,
      simplexFace_apply_succAbove]
    simp
  have h2 : (fanSimplex A B).comp (simplexFace 1 2) = segSimplex 0 A := by
    ext1 s
    change (simplexFace 1 2 s 1 : ℝ) • A + (simplexFace 1 2 s 2 : ℝ) • B = (s 0 : ℝ) • 0 + (s 1 : ℝ) • A
    rw [simplexFace_apply_self, show (1 : Fin 3) = (2 : Fin 3).succAbove 1 from rfl,
      simplexFace_apply_succAbove]
    simp
  rw [h0, h1, h2]
  simp [sub_eq_add_neg]

/-! ### The polygon chain in the plane and the fan of the hexagon -/

theorem polygonChain_plane_boundary_eq [ModelHypotheses] :
    ((singularComplex Plane).d 2 1).hom (inducedChain hexagonIntoPlane 2 polygonChain) =
      inducedChain (subtypeInclusion ({(0 : Plane)}ᶜ : Set Plane)) 1
        (∑ k : Fin 6, (-1 : ℤ) ^ (k.1 + 1) • pathChain (sideTau k)) := by
  rw [← SingularChains.inducedChain_boundary, polygonChain_boundary, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul, map_zsmul, inducedChain_simplex, inducedChain_sideTau]

theorem inducedChain_punctured_mem (n : ℕ) (c : Chains ({(0 : Plane)}ᶜ : Set Plane) n) :
    inducedChain (subtypeInclusion ({(0 : Plane)}ᶜ : Set Plane)) n c ∈
      supportedChainSubmodule ({(0 : Plane)}ᶜ) n := by
  refine inducedChain_mem_supported_of_mapsTo _ (A := Set.univ) (fun x _ => x.2) n c ?_
  rw [supportedChainSubmodule_univ]
  trivial

/-- The `k`-th triangle of the fan of the hexagon, joining the centre to the `k`-th side. -/
def fanTriangle (k : Fin 6) : C(SingularChains.Simplex 2, Plane) :=
  fanSimplex (planePoint (sideStart k)) (planePoint (sideEnd k))

/-- The fan of the hexagon: the signed triangles joining the centre to the six sides. -/
def hexagonFan : Chains Plane 2 :=
  ∑ k : Fin 6, (-1 : ℤ) ^ (k.1 + 1) • simplexChain Plane 2 (fanTriangle k)

theorem hexagonFan_boundary :
    ((singularComplex Plane).d 2 1).hom hexagonFan =
      ∑ k : Fin 6, (-1 : ℤ) ^ (k.1 + 1) •
        simplexChain Plane 1 (segSimplex (planePoint (sideStart k)) (planePoint (sideEnd k))) := by
  have e01 : sideEnd 0 = sideEnd 1 := rfl
  have e12 : sideStart 1 = sideStart 2 := rfl
  have e23 : sideEnd 2 = sideEnd 3 := rfl
  have e34 : sideStart 3 = sideStart 4 := rfl
  have e45 : sideEnd 4 = sideEnd 5 := rfl
  have e50 : sideStart 5 = sideStart 0 := rfl
  rw [hexagonFan, map_sum]
  simp only [map_zsmul, fanTriangle, fanSimplex_boundary, Fin.sum_univ_six]
  rw [e01, e12, e23, e34, e45, e50]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  abel

theorem hexagonFan_boundary_eq :
    ((singularComplex Plane).d 2 1).hom hexagonFan =
      inducedChain (subtypeInclusion ({(0 : Plane)}ᶜ : Set Plane)) 1
        (∑ k : Fin 6, (-1 : ℤ) ^ (k.1 + 1) • pathChain (sideLin k)) := by
  rw [hexagonFan_boundary, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul, inducedChain_sideLin]

theorem hexagonFan_boundary_mem :
    ((singularComplex Plane).d 2 (2 - 1)).hom hexagonFan ∈
      supportedChainSubmodule ({(0 : Plane)}ᶜ) (2 - 1) := by
  change ((singularComplex Plane).d 2 1).hom hexagonFan ∈ supportedChainSubmodule _ 1
  rw [hexagonFan_boundary_eq]
  exact inducedChain_punctured_mem 1 _

theorem segSimplex_apply (k : Fin 6) (s : SingularChains.Simplex 1) :
    segSimplex (planePoint (sideStart k)) (planePoint (sideEnd k)) s =
      planePoint (sideStart k + (s 1 : ℝ) • (sideEnd k - sideStart k)) := by
  change (s 0 : ℝ) • planePoint (sideStart k) + (s 1 : ℝ) • planePoint (sideEnd k) = _
  rw [simplex_one_zero, planePoint_add, planePoint_smul,
    show sideEnd k - sideStart k = sideEnd k + (-1 : ℝ) • sideStart k by simp [sub_eq_add_neg],
    planePoint_add, planePoint_smul]
  module

/-- The boundary of the hexagon. -/
def hexagonBoundary : Set Plane :=
  {p | ∃ k : Fin 6, ∃ u ∈ Set.Icc (0 : ℝ) 1, p = planePoint (sideStart k + u • (sideEnd k - sideStart k))}

theorem hexagonFan_boundary_hexagonBoundary :
    ((singularComplex Plane).d 2 (2 - 1)).hom hexagonFan ∈
      supportedChainSubmodule hexagonBoundary (2 - 1) := by
  change ((singularComplex Plane).d 2 1).hom hexagonFan ∈ supportedChainSubmodule _ 1
  rw [hexagonFan_boundary]
  refine Submodule.sum_mem _ fun k _ => (supportedChainSubmodule _ 1).toAddSubgroup.zsmul_mem ?_ _
  refine simplexChain_mem_supported _ 1 _ ?_
  rintro _ ⟨s, rfl⟩
  have hs := stdSimplex.sum_eq_one s
  rw [Fin.sum_univ_two] at hs
  exact ⟨k, s 1, ⟨stdSimplex.zero_le s 1, by linarith [stdSimplex.zero_le s 0]⟩,
    segSimplex_apply k s⟩

/-- The segment from `(2/3, 1/3)` to the centre. -/
def shrinkPath : Path shearPoint (0 : Plane) where
  toFun t := (1 - (t : ℝ)) • shearPoint
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

theorem shrinkPath_avoids (t : unitInterval) : shrinkPath t ∉ hexagonBoundary := by
  rintro ⟨k, u, ⟨hu0, hu1⟩, h⟩
  have h0 := congrArg (fun z : Plane => z 0) h
  have h1 := congrArg (fun z : Plane => z 1) h
  change (1 - (t : ℝ)) * shearPoint 0 = _ at h0
  change (1 - (t : ℝ)) * shearPoint 1 = _ at h1
  rw [shearPoint_zero, planePoint_zero] at h0
  rw [shearPoint_one, planePoint_one] at h1
  have ht0 := t.2.1
  have ht1 := t.2.2
  fin_cases k <;> simp [sideStart, sideEnd] at h0 h1 <;> linarith

theorem fanTriangle_avoids (k : Fin 6) (hk : k ≠ 3) (s : SingularChains.Simplex 2) :
    fanTriangle k s ≠ shearPoint := by
  intro h
  have h0 := congrArg (fun z : Plane => z 0) h
  have h1 := congrArg (fun z : Plane => z 1) h
  change (s 1 : ℝ) * planePoint (sideStart k) 0 + (s 2 : ℝ) * planePoint (sideEnd k) 0 =
    shearPoint 0 at h0
  change (s 1 : ℝ) * planePoint (sideStart k) 1 + (s 2 : ℝ) * planePoint (sideEnd k) 1 =
    shearPoint 1 at h1
  rw [shearPoint_zero, planePoint_zero, planePoint_zero] at h0
  rw [shearPoint_one, planePoint_one, planePoint_one] at h1
  have hs1 := stdSimplex.zero_le s 1
  have hs2 := stdSimplex.zero_le s 2
  have hs0 := stdSimplex.zero_le s 0
  have hsum := stdSimplex.sum_eq_one s
  rw [Fin.sum_univ_three] at hsum
  fin_cases k <;> simp [sideStart, sideEnd] at h0 h1 hk <;> linarith

theorem fanTriangle_three :
    fanTriangle 3 = (affinePlane shearPlane 0).comp (_root_.SimplexGenerator.stdMap (1 + 1)) := by
  ext1 s
  ext i
  fin_cases i
  · change (s 1 : ℝ) * planePoint (sideStart 3) 0 + (s 2 : ℝ) * planePoint (sideEnd 3) 0 =
      shearPlane (_root_.SimplexGenerator.stdMap 2 s) 0 + 0
    rw [shearPlane_apply_zero, _root_.SimplexGenerator.stdMap_apply,
      _root_.SimplexGenerator.stdMap_apply, planePoint_zero, planePoint_zero]
    simp [sideStart, sideEnd]
  · change (s 1 : ℝ) * planePoint (sideStart 3) 1 + (s 2 : ℝ) * planePoint (sideEnd 3) 1 =
      shearPlane (_root_.SimplexGenerator.stdMap 2 s) 1 + 0
    rw [shearPlane_apply_one, _root_.SimplexGenerator.stdMap_apply, planePoint_one, planePoint_one]
    simp [sideStart, sideEnd]

theorem hexagonFan_local_shearPoint
    (hc : ((singularComplex Plane).d 2 (2 - 1)).hom hexagonFan ∈
      supportedChainSubmodule ({shearPoint}ᶜ) (2 - 1)) :
    relativeHomologyClass ({shearPoint}ᶜ) 2 hexagonFan hc = planeLocalClass shearPoint := by
  have hT : ((singularComplex Plane).d 2 (2 - 1)).hom (simplexChain Plane 2 (fanTriangle 3)) ∈
      supportedChainSubmodule ({shearPoint}ᶜ) (2 - 1) := by
    change ((singularComplex Plane).d 2 1).hom _ ∈ supportedChainSubmodule _ 1
    rw [fanTriangle, fanSimplex_boundary]
    refine Submodule.add_mem _ (Submodule.sub_mem _ ?_ ?_) ?_ <;>
      refine simplexChain_mem_supported _ 1 _ ?_ <;> rintro _ ⟨s, rfl⟩ <;> intro h <;>
      have h0 := congrArg (fun z : Plane => z 0) h <;>
      have h1 := congrArg (fun z : Plane => z 1) h <;>
      change (s 0 : ℝ) * _ + (s 1 : ℝ) * _ = shearPoint 0 at h0 <;>
      change (s 0 : ℝ) * _ + (s 1 : ℝ) * _ = shearPoint 1 at h1 <;>
      rw [shearPoint_zero] at h0 <;> rw [shearPoint_one] at h1 <;>
      simp [planePoint_zero, planePoint_one, sideStart, sideEnd] at h0 h1 <;>
      have hs := stdSimplex.sum_eq_one s <;> rw [Fin.sum_univ_two] at hs <;> linarith
  have hw : hexagonFan - simplexChain Plane 2 (fanTriangle 3) ∈
      supportedChainSubmodule ({shearPoint}ᶜ) 2 := by
    have hsupp : ∀ k : Fin 6, k ≠ 3 → simplexChain Plane 2 (fanTriangle k) ∈
        supportedChainSubmodule ({shearPoint}ᶜ) 2 := fun k hk => by
      refine simplexChain_mem_supported _ 2 _ ?_
      rintro _ ⟨s, rfl⟩
      exact fanTriangle_avoids k hk s
    have e : hexagonFan - simplexChain Plane 2 (fanTriangle 3) =
        -simplexChain Plane 2 (fanTriangle 0) + simplexChain Plane 2 (fanTriangle 1) -
          simplexChain Plane 2 (fanTriangle 2) - simplexChain Plane 2 (fanTriangle 4) +
          simplexChain Plane 2 (fanTriangle 5) := by
      rw [hexagonFan, Fin.sum_univ_six]
      norm_num
      abel
    rw [e]
    refine Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.add_mem _
      (Submodule.neg_mem _ (hsupp 0 (by decide))) (hsupp 1 (by decide))) (hsupp 2 (by decide)))
      (hsupp 4 (by decide))) (hsupp 5 (by decide))
  rw [planeRelativeClass_eq shearPoint hexagonFan (simplexChain Plane 2 (fanTriangle 3)) _ hc hT hw
    (by rw [sub_self, map_zero])]
  rw [← planeLocalClass_affine shearPlane shearPlane_det 0 (_root_.SimplexGenerator.bary 2),
    planeLocalClass_bary, _root_.SimplexGenerator.stdClass, relativeHomologyMap_relativeHomologyClass]
  apply _root_.SimplexGenerator.relativeHomologyClass_congr
  rw [inducedChain_simplex, fanTriangle_three, sub_self]
  exact zero_mem _

theorem hexagonFan_local :
    relativeHomologyClass ({(0 : Plane)}ᶜ) 2 hexagonFan hexagonFan_boundary_mem =
      planeLocalClass 0 := by
  have hsub : ∀ y : Plane, y ∉ hexagonBoundary →
      ((singularComplex Plane).d 2 (2 - 1)).hom hexagonFan ∈
        supportedChainSubmodule ({y}ᶜ) (2 - 1) := fun y hy => by
    have hsubset : hexagonBoundary ⊆ ({y}ᶜ : Set Plane) := by
      intro p hp hpy
      rw [Set.mem_singleton_iff] at hpy
      subst hpy
      exact hy hp
    exact supportedChainSubmodule_mono hsubset (2 - 1) hexagonFan_boundary_hexagonBoundary
  have h0 : shearPoint ∉ hexagonBoundary := by
    have := shrinkPath_avoids 0
    rwa [Path.source] at this
  exact planeRelativeClass_move hexagonFan hexagonBoundary hexagonFan_boundary_hexagonBoundary
    shrinkPath shrinkPath_avoids (hsub _ h0) _ (hexagonFan_local_shearPoint _)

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

theorem baseHexagon_edge_opposite [ModelHypotheses] (k : Fin 6) :
    baseHexagon.comp (hexagonEdge (k + 3)) = baseHexagon.comp (hexagonEdge k) := by
  ext1 t
  have h := DFunLike.congr_fun (polarQ_edge_opposite k) (t, 0)
  have e : ∀ h : Hexagon, baseHexagon h = baseProjection (polarQ (h, 0)) := fun h => by
    change baseProjection (normalization h.1) = baseProjection (normalization (polarSurface (h, 0)))
    rw [polarSurface_zero]
  change baseHexagon (hexagonEdge (k + 3) t) = baseHexagon (hexagonEdge k t)
  rw [e, e]
  exact congrArg baseProjection h

/-- The linear coordinates `G⁻¹ (X, Y) = ((X - 2Y)/3, (2X - Y)/3)` of the base, on the plane. -/
def baseLinear : Plane ≃L[ℝ] Plane where
  toFun p := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(p 0 - 2 * p 1) / 3, (2 * p 0 - p 1) / 3]
  invFun q := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![2 * q 1 - q 0, q 1 - 2 * q 0]
  map_add' p q := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c p := by ext i; fin_cases i <;> simp <;> ring
  left_inv p := by ext i; fin_cases i <;> simp <;> ring
  right_inv q := by ext i; fin_cases i <;> simp <;> ring
  continuous_toFun := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  continuous_invFun := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop

theorem baseLinear_apply_zero (p : Plane) : baseLinear p 0 = (p 0 - 2 * p 1) / 3 := rfl
theorem baseLinear_apply_one (p : Plane) : baseLinear p 1 = (2 * p 0 - p 1) / 3 := rfl

theorem baseLinear_det : 0 < baseLinear.toLinearEquiv.toLinearMap.det := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, baseLinear]
  norm_num

/-- The polygon in the linear coordinates of the base. -/
def hexagonToBase : C(Hexagon, Plane) := (affinePlane baseLinear 0).comp hexagonIntoPlane

theorem hexagonToBase_apply (h : Hexagon) (i : Fin 2) :
    hexagonToBase h i = hexLinInv (hexagonCoords h.1) i := by
  change (baseLinear (hexagonIntoPlane h) + 0) i = _
  rw [add_zero, hexagonIntoPlane_apply]
  fin_cases i
  · exact baseLinear_apply_zero _
  · exact baseLinear_apply_one _

theorem baseHexagon_eq_comp [ModelHypotheses] :
    baseHexagon = planeTorusProjection.comp hexagonToBase := by
  ext1 h
  rw [baseHexagon_eq_coordinateProjection]
  change _ = _root_.PeriodTorusHigherHomology.coordinateProjection 2 (fun i => hexagonToBase h i)
  congr 1
  funext i
  rw [hexagonToBase_apply]
  rfl

/-- The centre of the polygon. -/
def hexCentre [ModelHypotheses] : Hexagon := hexInv ⟨(0, 0), by simp [hexagonRegion]⟩

theorem hexagonCoords_hexCentre [ModelHypotheses] : hexagonCoords hexCentre.1 = (0, 0) :=
  hexagonCoords_hexInv _

theorem eq_hexCentre [ModelHypotheses] {h : Hexagon} (hh : hexagonCoords h.1 = (0, 0)) :
    h = hexCentre :=
  hexagonCoords_injective (hh.trans hexagonCoords_hexCentre.symm)

theorem hexagonToBase_hexCentre [ModelHypotheses] : hexagonToBase hexCentre = 0 := by
  ext i
  rw [hexagonToBase_apply, hexagonCoords_hexCentre]
  fin_cases i <;> simp [hexLinInv]

theorem hexagonToBase_unique [ModelHypotheses] (h : Hexagon)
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

/-- The local class of the torus is detected by a lift to the plane near the point. -/
theorem torusLocal_of_lift {K : Type} [TopologicalSpace K] [T1Space K] (F : C(K, Plane)) (k : K)
    (x : Plane) (hx : F k = x) {O : Set K} (hO : IsOpen O) (hk : k ∈ O)
    (hFO : ∀ p ∈ O, F p ∈ halfBox x)
    (hunique : ∀ p, planeTorusProjection (F p) = planeTorusProjection x → p = k)
    (a : RelativeHomology K ({k}ᶜ) 2) (hF : Set.MapsTo F ({k}ᶜ) ({x}ᶜ))
    (hQ : Set.MapsTo (planeTorusProjection.comp F) ({k}ᶜ) ({planeTorusProjection x}ᶜ))
    (ha : relativeHomologyMap F hF 2 a = planeLocalClass x) :
    relativeHomologyMap (planeTorusProjection.comp F) hQ 2 a = torusLocalClass x := by
  subst hx
  obtain ⟨a', ha'⟩ := (OrientedManifoldCohomology.sheetInclusionMap_bijective hO
    (⟨k, hk⟩ : O) 2).2 a
  let f : C(O, halfBox (F k)) :=
    ⟨fun p => ⟨F p.1, hFO p.1 p.2⟩, (F.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hf : Set.MapsTo f ({⟨k, hk⟩}ᶜ) ({⟨F k, mem_halfBox (F k)⟩}ᶜ) := by
    intro p hp h
    apply hp
    rw [Set.mem_singleton_iff] at h ⊢
    have h' : F p.1 = F k := congrArg Subtype.val h
    exact Subtype.ext (hunique p.1 (by rw [h']))
  have hF' : OrientedManifoldCohomology.sheetInclusionMap (halfBox (F k)) ⟨F k, mem_halfBox (F k)⟩ 2
      (relativeHomologyMap f hf 2 a') = relativeHomologyMap F hF 2 a := by
    rw [← ha']
    have hc1 : Set.MapsTo ((subtypeInclusion (halfBox (F k))).comp f)
        ({⟨k, hk⟩}ᶜ) ({F k}ᶜ) :=
      (ManifoldOrientation.mapsTo_subtypeInclusion_compl_singleton _).comp hf
    have hc2 : Set.MapsTo (F.comp (subtypeInclusion O)) ({⟨k, hk⟩}ᶜ) ({F k}ᶜ) :=
      hF.comp (ManifoldOrientation.mapsTo_subtypeInclusion_compl_singleton _)
    rw [relativeHomologyMap_comp_apply f (subtypeInclusion _) hf
        (ManifoldOrientation.mapsTo_subtypeInclusion_compl_singleton _) hc1,
      relativeHomologyMap_comp_apply (subtypeInclusion _) F
        (ManifoldOrientation.mapsTo_subtypeInclusion_compl_singleton _) hF hc2]
    exact LinearMap.congr_fun (relativeHomologyMap_congr (by ext1 p; rfl) hc1 hc2 2) a'
  have hQ' : relativeHomologyMap
      (OrientedManifoldCohomology.sheetMap planeTorusProjection (halfBox (F k)))
      (OrientedManifoldCohomology.sheetMap_mapsTo planeTorusProjection (injOn_halfBox (F k))
        ⟨F k, mem_halfBox (F k)⟩ rfl) 2 (relativeHomologyMap f hf 2 a') =
        relativeHomologyMap (planeTorusProjection.comp F) hQ 2 a := by
    rw [← ha']
    have hc1 : Set.MapsTo
        ((OrientedManifoldCohomology.sheetMap planeTorusProjection (halfBox (F k))).comp f)
        ({⟨k, hk⟩}ᶜ) ({planeTorusProjection (F k)}ᶜ) :=
      (OrientedManifoldCohomology.sheetMap_mapsTo planeTorusProjection (injOn_halfBox (F k))
        ⟨F k, mem_halfBox (F k)⟩ rfl).comp hf
    have hc2 : Set.MapsTo ((planeTorusProjection.comp F).comp (subtypeInclusion O))
        ({⟨k, hk⟩}ᶜ) ({planeTorusProjection (F k)}ᶜ) :=
      hQ.comp (ManifoldOrientation.mapsTo_subtypeInclusion_compl_singleton _)
    rw [relativeHomologyMap_comp_apply f _ hf _ hc1,
      relativeHomologyMap_comp_apply (subtypeInclusion _) (planeTorusProjection.comp F)
        (ManifoldOrientation.mapsTo_subtypeInclusion_compl_singleton _) hQ hc2]
    exact LinearMap.congr_fun (relativeHomologyMap_congr (by ext1 p; rfl) hc1 hc2 2) a'
  have ht : torusLocalClass (F k) = OrientedManifoldCohomology.sheetLocalMap planeTorusProjection
      (isOpen_halfBox (F k)) (injOn_halfBox (F k)) ⟨F k, mem_halfBox (F k)⟩ rfl 2
        (planeLocalClass (F k)) := by
    rw [torusLocalClass, OrientedManifoldCohomology.coveringLocalEquiv_sheet 2
      (TopCat.ofHom planeTorusProjection) planeTorusProjection_cover (F k) (isOpen_halfBox (F k))
      (injOn_halfBox (F k)) (mem_halfBox (F k)), LinearEquiv.apply_symm_apply]
    exact LinearEquiv.apply_symm_apply _ _
  rw [ht, ← ha, ← hF', OrientedManifoldCohomology.sheetLocalMap_sheetInclusionMap, hQ']

theorem onSide_ne_zero (k : Fin 6) {P : ℝ × ℝ} (hP : onSide k P) : P ≠ (0, 0) := by
  rintro rfl
  fin_cases k <;> simp [onSide] at hP

theorem polygonChain_boundary_centre [ModelHypotheses] :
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
