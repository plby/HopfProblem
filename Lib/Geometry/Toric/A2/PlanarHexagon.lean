/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularHomology.OrientedPolygon
import Lib.Geometry.Toric.A2.PolarSurface
import Lib.Geometry.Toric.A2.Collapse

/-!
# The planar hexagon and its fan

The hexagon with vertices `(-1,-1), (-1,0), (0,1), (1,1), (1,0), (0,-1)` in the plane has six sides
`S_k(u) = P_k + u (Q_k - P_k)`, none through the origin (`sideLine`). The fan of the hexagon — the
signed triangles joining the centre to the sides — has boundary the signed sides
(`hexagonFan_boundary`), and its local class at the centre is the positive local class
(`hexagonFan_local`): at the point `(2/3, 1/3)` only the fourth triangle covers, and it is the
sheared standard simplex; the class moves to the centre along a segment missing the boundary.
The sides reparametrized by `τ(t) = t² / (t² + (1 - t)²)` are homotopic to the linear ones in the
punctured plane (`sideTau_sideLin_class`). The linear map `G⁻¹(X, Y) = ((X - 2Y)/3, (2X - Y)/3)`
is positive (`baseLinear_det`).
-/

set_option autoImplicit false
noncomputable section
open Set Topology CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2
open _root_.Geometry.Toric.A2 _root_.SingularChains _root_.SingularMayerVietoris _root_.RelativeSingularHomology
open SingularHomology.OrientedPolygon

/-- The point of the plane with coordinates `P`. -/
def planePoint (P : ℝ × ℝ) : Plane := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![P.1, P.2]

theorem planePoint_zero (P : ℝ × ℝ) : planePoint P 0 = P.1 := rfl

theorem planePoint_one (P : ℝ × ℝ) : planePoint P 1 = P.2 := rfl

theorem planePoint_add (P Q : ℝ × ℝ) : planePoint (P + Q) = planePoint P + planePoint Q := by
  ext i; fin_cases i <;> rfl

theorem planePoint_smul (c : ℝ) (P : ℝ × ℝ) : planePoint (c • P) = c • planePoint P := by
  ext i; fin_cases i <;> rfl

/-- The initial vertices of the six sides. -/
def sideStart : Fin 6 → ℝ × ℝ := ![(-1,-1),(0,1),(0,1),(1,0),(1,0),(-1,-1)]

/-- The final vertices of the six sides. -/
def sideEnd : Fin 6 → ℝ × ℝ := ![(-1,0),(-1,0),(1,1),(1,1),(0,-1),(0,-1)]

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

/-- The `k`-th side, `τ`-parametrized, in the punctured plane. -/
def sideTau (k : Fin 6) : Path (sideLine k 0) (sideLine k 1) :=
  ratioPath.map (sideLine k).continuous

/-- The `k`-th side, linearly parametrized, in the punctured plane. -/
def sideLin (k : Fin 6) : Path (sideLine k 0) (sideLine k 1) :=
  unitSegment.map (sideLine k).continuous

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

theorem onSide_ne_zero (k : Fin 6) {P : ℝ × ℝ} (hP : onSide k P) : P ≠ (0, 0) := by
  rintro rfl
  fin_cases k <;> simp [onSide] at hP

end Geometry.Toric.A2
