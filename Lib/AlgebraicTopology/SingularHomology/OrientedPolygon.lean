/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularHomology.OrientedManifold
import Lib.AlgebraicTopology.SingularHomology.TorusExterior
import Lib.AlgebraicTopology.Hurewicz.PrismOperator.HurewiczMap
import Lib.AlgebraicTopology.Hurewicz.PrismOperator.TwoTriangles
import Lib.Topology.Homotopy.UnitIntervalContractible

/-!
# Oriented polygons and local classes

The local class of the plane at `x` is the translate of the class of the standard simplex at its
barycentre (`planeLocalClass`); positive affine maps preserve it (`planeLocalClass_affine`).  The
oriented square `I²` with its boundary is a relative cycle (`positiveSquareClass`) whose class is
local positive at every interior point (`positiveSquareClass_local`).  A relative cycle of a pair
homeomorphic to `(I², ∂I²)` has the class of the square as soon as its boundary has the class of
the boundary of the square (`polygon_relative_class`).  The torus `ℝ²/ℤ²` has, at every point,
the local class transported from the plane along the covering (`torusLocalClass`), its top class
restricts to it (`productTorusTopClass_local`), and the restriction to a point is injective
(`torus_local_injective`).  Finally a disc which is mapped onto a closed surface, injectively
near an interior point, represents the fundamental class there (`polygon_quotient_class`).

## References

* [Allen Hatcher, *Algebraic Topology*][hatcher02], §2.1, §3.3 (local orientations, Lemma 3.27,
  Theorem 3.26)
-/

set_option autoImplicit false
noncomputable section
open Set Topology CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace SingularHomology.OrientedPolygon
open _root_.SingularChains _root_.SingularMayerVietoris _root_.RelativeSingularHomology
abbrev Plane := EuclideanSpace ℝ (Fin 2)
def translatePlane (x : Plane) : C(Plane,Plane) :=
  ⟨fun y => y + x - _root_.SimplexGenerator.bary 2, by fun_prop⟩
theorem translatePlane_punctured (x : Plane) :
    Set.MapsTo (translatePlane x) ({_root_.SimplexGenerator.bary 2}ᶜ) ({x}ᶜ) := by
  intro y hy h
  apply hy
  rw [Set.mem_singleton_iff] at h ⊢
  change y + x - _root_.SimplexGenerator.bary 2 = x at h
  rw [← sub_eq_zero] at h ⊢
  rw [← h]
  abel
def planeLocalClass (x : Plane) : RelativeHomology Plane ({x}ᶜ) 2 :=
  relativeHomologyMap (translatePlane x) (translatePlane_punctured x) 2 (_root_.SimplexGenerator.stdClass 1)
def affinePlane (A : Plane ≃L[ℝ] Plane) (b : Plane) : C(Plane,Plane) :=
  ⟨fun x => A x + b, by fun_prop⟩
theorem affinePlane_punctured (A : Plane ≃L[ℝ] Plane) (b x : Plane) :
    Set.MapsTo (affinePlane A b) ({x}ᶜ) ({A x + b}ᶜ) := by
  intro y hy h
  apply hy
  rw [Set.mem_singleton_iff] at h ⊢
  exact A.injective (add_right_cancel h)
/-- The linear map `A` centred at the barycentre: `y ↦ A (y - b) + b`. -/
private def linearAt (A : Plane ≃L[ℝ] Plane) : C(Plane, Plane) :=
  ⟨fun y => A (y - _root_.SimplexGenerator.bary 2) + _root_.SimplexGenerator.bary 2, by fun_prop⟩

private theorem linearAt_punctured (A : Plane ≃L[ℝ] Plane) :
    Set.MapsTo (linearAt A) ({_root_.SimplexGenerator.bary 2}ᶜ) ({_root_.SimplexGenerator.bary 2}ᶜ) := by
  intro y hy h
  apply hy
  rw [Set.mem_singleton_iff] at h ⊢
  change A (y - _root_.SimplexGenerator.bary 2) + _root_.SimplexGenerator.bary 2 =
    _root_.SimplexGenerator.bary 2 at h
  have : A (y - _root_.SimplexGenerator.bary 2) = A 0 := by rw [map_zero]; simpa using h
  exact sub_eq_zero.mp (A.injective this)

/-- A linear map of positive determinant, centred at the barycentre, fixes the local class. -/
private theorem linearAt_stdClass (A : Plane ≃L[ℝ] Plane) (hA : 0 < A.toLinearEquiv.toLinearMap.det) :
    relativeHomologyMap (linearAt A) (linearAt_punctured A) 2 (_root_.SimplexGenerator.stdClass 1) =
      _root_.SimplexGenerator.stdClass 1 := by
  apply pairConnecting_injective ({_root_.SimplexGenerator.bary 2}ᶜ : Set Plane) 1
    (_root_.SingularHomology.contractible_homology_subsingleton _ 2 (by norm_num))
  have hnat := LinearMap.congr_fun
    (pairConnecting_naturality (linearAt A) (linearAt_punctured A) 1)
    (_root_.SimplexGenerator.stdClass 1)
  simp only [LinearMap.comp_apply] at hnat
  rw [← hnat]
  apply (_root_.SimplexGenerator.radial_bijective 0 (_root_.SimplexGenerator.bary 2) 1).injective
  have hcomm : (_root_.SimplexGenerator.radial 1 (_root_.SimplexGenerator.bary 2)).comp
      (pairRestrict (linearAt A) (linearAt_punctured A)) =
      (LinearSphereAction.sphereMap A.toContinuousLinearMap A.injective).comp
        (_root_.SimplexGenerator.radial 1 (_root_.SimplexGenerator.bary 2)) := by
    ext1 z
    apply Subtype.ext
    set v : Plane := (z : Plane) - _root_.SimplexGenerator.bary 2
    have hv : v ≠ 0 := sub_ne_zero.mpr z.2
    have hLz : (pairRestrict (linearAt A) (linearAt_punctured A) z : Plane) -
        _root_.SimplexGenerator.bary 2 = A v := by
      change A ((z : Plane) - _root_.SimplexGenerator.bary 2) + _root_.SimplexGenerator.bary 2 -
        _root_.SimplexGenerator.bary 2 = A v
      abel
    change ‖(pairRestrict (linearAt A) (linearAt_punctured A) z : Plane) -
        _root_.SimplexGenerator.bary 2‖⁻¹ •
        ((pairRestrict (linearAt A) (linearAt_punctured A) z : Plane) -
          _root_.SimplexGenerator.bary 2) =
      ‖A (‖v‖⁻¹ • v)‖⁻¹ • A (‖v‖⁻¹ • v)
    rw [hLz, map_smul, norm_smul, norm_inv, norm_norm, smul_smul]
    have hAv : A v ≠ 0 := fun h => hv (A.injective (h.trans (map_zero A).symm))
    congr 1
    field_simp
  change singularHomologyMap _ 1 (singularHomologyMap _ 1 _) = _
  rw [← LinearMap.comp_apply, ← _root_.SingularHomology.singularHomologyMap_comp, hcomm,
    _root_.SingularHomology.singularHomologyMap_comp, LinearMap.comp_apply]
  exact LinearSphereAction.homology_of_det_pos 0 A hA 1 _

theorem planeLocalClass_affine (A : Plane ≃L[ℝ] Plane)
    (hA : 0 < A.toLinearEquiv.toLinearMap.det) (b x : Plane) :
    relativeHomologyMap (affinePlane A b) (affinePlane_punctured A b x) 2 (planeLocalClass x) =
      planeLocalClass (A x + b) := by
  have hx : (affinePlane A b).comp (translatePlane x) = (translatePlane (A x + b)).comp (linearAt A) := by
    ext1 y
    change A (y + x - _root_.SimplexGenerator.bary 2) + b =
      A (y - _root_.SimplexGenerator.bary 2) + _root_.SimplexGenerator.bary 2 +
        (A x + b) - _root_.SimplexGenerator.bary 2
    rw [show y + x - _root_.SimplexGenerator.bary 2 = (y - _root_.SimplexGenerator.bary 2) + x by abel,
      map_add]
    abel
  rw [planeLocalClass, relativeHomologyMap_comp_apply (translatePlane x) (affinePlane A b)
    (translatePlane_punctured x) (affinePlane_punctured A b x) ((affinePlane_punctured A b x).comp
    (translatePlane_punctured x)), relativeHomologyMap_congr hx _
    ((translatePlane_punctured (A x + b)).comp (linearAt_punctured A)),
    ← relativeHomologyMap_comp_apply _ _ (linearAt_punctured A) (translatePlane_punctured (A x + b)),
    linearAt_stdClass A hA]
  rfl
abbrev Square := Fin 2 → unitInterval
def squareBoundary : Set Square := Cube.boundary (Fin 2)
theorem squareChain_boundary_supported :
    ((singularComplex Square).d 2 1).hom _root_.Hurewicz.DegreeTwo.fundamentalSquareChain ∈
      supportedChainSubmodule squareBoundary 1 := by
  have hmem : ∀ (g : C(unitInterval, unitInterval × unitInterval)),
      (∀ t, _root_.Hurewicz.DegreeTwo.squareCoordinates (g t) ∈ squareBoundary) →
      inducedChain _root_.Hurewicz.DegreeTwo.squareCoordinates 1
        (inducedChain g 1 _root_.Hurewicz.DegreeTwo.intervalChain) ∈
        supportedChainSubmodule squareBoundary 1 := by
    intro g hg
    rw [← LinearMap.comp_apply, ← SingularChains.inducedChain_comp]
    have hmaps : Set.MapsTo (_root_.Hurewicz.DegreeTwo.squareCoordinates.comp g)
        (Set.univ : Set unitInterval) squareBoundary := fun t _ => hg t
    refine inducedChain_mem_supported_of_mapsTo _ hmaps 1 _ ?_
    rw [supportedChainSubmodule_univ]
    trivial
  rw [_root_.Hurewicz.DegreeTwo.fundamentalSquareChain, ← SingularChains.inducedChain_boundary]
  change inducedChain _ 1 (boundaryTwo _ _root_.Hurewicz.DegreeTwo.productSquareChain) ∈ _
  rw [_root_.Hurewicz.DegreeTwo.productSquareChain_boundary]
  simp only [map_sub]
  refine Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) (Submodule.sub_mem _ ?_ ?_) <;>
    refine hmem _ fun t => ?_
  · exact ⟨0, Or.inr (by simp; rfl)⟩
  · exact ⟨0, Or.inl (by simp; rfl)⟩
  · exact ⟨1, Or.inr (by simp; rfl)⟩
  · exact ⟨1, Or.inl (by simp; rfl)⟩

def positiveSquareClass : RelativeHomology Square squareBoundary 2 :=
  relativeHomologyClass squareBoundary 2 _root_.Hurewicz.DegreeTwo.fundamentalSquareChain
    squareChain_boundary_supported

theorem polygon_relative_class {K : Type} [TopologicalSpace K] (e : Square ≃ₜ K)
    (B : Set K) (he : ∀ x, x ∈ squareBoundary ↔ e x ∈ B)
    (h : Chains K 2) (hb : ((singularComplex K).d 2 1).hom h ∈ supportedChainSubmodule B 1)
    (horient : pairConnecting K B 1 (relativeHomologyClass B 2 h hb) =
      pairConnecting K B 1
        (relativeHomologyEquivOfHomeomorph e he 2 positiveSquareClass)) :
    relativeHomologyClass B 2 h hb = relativeHomologyEquivOfHomeomorph e he 2 positiveSquareClass := by
  have hQ : Subsingleton (SingularHomology Square 2) :=
    _root_.SingularHomology.contractible_homology_subsingleton _ 2 (by norm_num)
  have hK : Subsingleton (SingularHomology K 2) :=
    (_root_.SingularHomology.homeomorphHomologyEquiv e 2).symm.injective.subsingleton
  exact pairConnecting_injective B 1 hK horient

def squareIntoPlane : C(Square,Plane) := ⟨fun t => (EuclideanSpace.equiv (Fin 2) ℝ).symm
  (fun i => (t i : ℝ)), by fun_prop⟩
theorem square_boundary_avoids {x : Plane} (hx : ∀ i, 0 < x i ∧ x i < 1) :
    Set.MapsTo squareIntoPlane squareBoundary ({x}ᶜ) := by
  rintro y ⟨i, hi⟩ h
  rw [Set.mem_singleton_iff] at h
  have hc := congrArg (fun z : Plane => z i) h
  change (y i : ℝ) = x i at hc
  rcases hi with h0 | h1
  · rw [h0] at hc; simp at hc; linarith [(hx i).1]
  · rw [h1] at hc; simp at hc; linarith [(hx i).2]
/-- The shear `(u, v) ↦ (u + v, v)` of the plane. -/
def shearPlane : Plane ≃L[ℝ] Plane where
  toFun p := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![p 0 + p 1, p 1]
  invFun q := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![q 0 - q 1, q 1]
  map_add' p q := by ext i; fin_cases i <;> simp [add_add_add_comm]
  map_smul' c p := by ext i; fin_cases i <;> simp [mul_add]
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv q := by ext i; fin_cases i <;> simp
  continuous_toFun := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  continuous_invFun := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop

theorem shearPlane_apply_zero (p : Plane) : shearPlane p 0 = p 0 + p 1 := rfl
theorem shearPlane_apply_one (p : Plane) : shearPlane p 1 = p 1 := rfl

theorem shearPlane_det : 0 < shearPlane.toLinearEquiv.toLinearMap.det := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, shearPlane]

/-- The image `(2/3, 1/3)` of the barycentre under the shear. -/
abbrev shearPoint : Plane := shearPlane (_root_.SimplexGenerator.bary 2) + 0

theorem shearPoint_zero : shearPoint 0 = 2 / 3 := by
  change shearPlane (_root_.SimplexGenerator.bary 2) 0 + 0 = 2 / 3
  rw [add_zero, shearPlane_apply_zero, _root_.SimplexGenerator.bary_apply,
    _root_.SimplexGenerator.bary_apply]
  norm_num

theorem shearPoint_one : shearPoint 1 = 1 / 3 := by
  change shearPlane (_root_.SimplexGenerator.bary 2) 1 + 0 = 1 / 3
  rw [add_zero, shearPlane_apply_one, _root_.SimplexGenerator.bary_apply]
  norm_num

private theorem shearPoint_interior : ∀ i, 0 < shearPoint i ∧ shearPoint i < 1 := by
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, shearPoint_zero]; norm_num
  · simp only [Fin.mk_one, shearPoint_one]; norm_num

theorem planeLocalClass_bary :
    planeLocalClass (_root_.SimplexGenerator.bary 2) = _root_.SimplexGenerator.stdClass 1 := by
  have h : translatePlane (_root_.SimplexGenerator.bary 2) = ContinuousMap.id Plane := by
    ext1 y
    change y + _root_.SimplexGenerator.bary 2 - _root_.SimplexGenerator.bary 2 = y
    abel
  rw [planeLocalClass, relativeHomologyMap_congr h _ (mapsTo_contId _), relativeHomologyMap_id]
  rfl

private theorem sqIntoPlane_apply (t : Square) (i : Fin 2) : squareIntoPlane t i = t i := rfl

/-- At `(2/3, 1/3)` the square has the local class: there it is the sheared standard simplex. -/
private theorem positiveSquareClass_local_shearPoint :
    relativeHomologyMap squareIntoPlane (square_boundary_avoids shearPoint_interior) 2
      positiveSquareClass = planeLocalClass shearPoint := by
  rw [positiveSquareClass, relativeHomologyMap_relativeHomologyClass,
    ← planeLocalClass_affine shearPlane shearPlane_det 0 (_root_.SimplexGenerator.bary 2),
    planeLocalClass_bary, _root_.SimplexGenerator.stdClass, relativeHomologyMap_relativeHomologyClass]
  apply _root_.SimplexGenerator.relativeHomologyClass_congr
  -- the square chain is the sheared simplex plus three simplices missing `(2/3, 1/3)`
  have hlow : squareIntoPlane.comp _root_.Hurewicz.DegreeTwo.SimplyConnected.lowerSquareTriangle =
      (affinePlane shearPlane 0).comp (_root_.SimplexGenerator.stdMap 2) := by
    ext1 s
    ext i
    fin_cases i
    · change (_root_.Hurewicz.DegreeTwo.SimplyConnected.lowerSquareTriangle s 0 : ℝ) =
        shearPlane (_root_.SimplexGenerator.stdMap 2 s) 0 + 0
      rw [_root_.Hurewicz.DegreeTwo.SimplyConnected.lowerSquareTriangle_zero, add_zero,
        shearPlane_apply_zero, _root_.SimplexGenerator.stdMap_apply,
        _root_.SimplexGenerator.stdMap_apply]
      rfl
    · change (_root_.Hurewicz.DegreeTwo.SimplyConnected.lowerSquareTriangle s 1 : ℝ) =
        shearPlane (_root_.SimplexGenerator.stdMap 2 s) 1 + 0
      rw [_root_.Hurewicz.DegreeTwo.SimplyConnected.lowerSquareTriangle_one, add_zero,
        shearPlane_apply_one, _root_.SimplexGenerator.stdMap_apply]
      rfl
  have hsupp : ∀ σ : C(SingularChains.Simplex 2, unitInterval × unitInterval),
      (∀ s, squareIntoPlane (_root_.Hurewicz.DegreeTwo.squareCoordinates (σ s)) ≠ shearPoint) →
      simplexChain Plane 2 ((squareIntoPlane.comp _root_.Hurewicz.DegreeTwo.squareCoordinates).comp σ) ∈
        supportedChainSubmodule ({shearPoint}ᶜ : Set Plane) 2 := by
    intro σ hσ
    apply simplexChain_mem_supported
    rintro _ ⟨s, rfl⟩
    exact hσ s
  rw [_root_.Hurewicz.DegreeTwo.fundamentalSquareChain, ← LinearMap.comp_apply,
    ← SingularChains.inducedChain_comp, _root_.Hurewicz.DegreeTwo.SimplyConnected.productSquareChain_four_triangles]
  simp only [map_add, map_sub, SingularChains.inducedChain_simplex]
  have hlow' : (squareIntoPlane.comp _root_.Hurewicz.DegreeTwo.squareCoordinates).comp
      _root_.Hurewicz.DegreeTwo.SimplyConnected.lowerProductTriangle =
      (affinePlane shearPlane 0).comp (_root_.SimplexGenerator.stdMap (1 + 1)) := hlow
  rw [hlow']
  rw [show ∀ a b c d : Chains Plane 2, d - a - b + c - d = -a - b + c by intros; abel]
  refine Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.neg_mem _ ?_) ?_) ?_ <;>
    refine hsupp _ fun t ht => ?_
  · have h0 := congrArg (fun z : Plane => z 0) ht
    simp only [sqIntoPlane_apply, shearPoint_zero] at h0
    rw [_root_.Hurewicz.DegreeTwo.squareCoordinates_zero,
      _root_.Hurewicz.DegreeTwo.SimplyConnected.leftProductDegenerate_fst] at h0
    norm_num at h0
  · have h0 := congrArg (fun z : Plane => z 0) ht
    have h1 := congrArg (fun z : Plane => z 1) ht
    simp only [sqIntoPlane_apply, shearPoint_zero, shearPoint_one] at h0 h1
    rw [_root_.Hurewicz.DegreeTwo.squareCoordinates_zero,
      _root_.Hurewicz.DegreeTwo.SimplyConnected.upperProductTriangle_fst] at h0
    rw [_root_.Hurewicz.DegreeTwo.squareCoordinates_one,
      _root_.Hurewicz.DegreeTwo.SimplyConnected.upperProductTriangle_snd] at h1
    have : (0 : ℝ) ≤ t 1 := t.2.1 1
    linarith
  · have h1 := congrArg (fun z : Plane => z 1) ht
    simp only [sqIntoPlane_apply, shearPoint_one] at h1
    rw [_root_.Hurewicz.DegreeTwo.squareCoordinates_one,
      _root_.Hurewicz.DegreeTwo.SimplyConnected.bottomProductDegenerate_snd] at h1
    norm_num at h1

/-- The radial direction of a point of `∂I²` seen from an interior point. -/
private def boundaryDirection {x : Plane} (hx : ∀ i, 0 < x i ∧ x i < 1) :
    C(squareBoundary, SphereHomology.UnitSphere 1) :=
  (_root_.SimplexGenerator.radial 1 x).comp (pairRestrict squareIntoPlane (square_boundary_avoids hx))

private theorem interior_segment {x y : Plane} (hx : ∀ i, 0 < x i ∧ x i < 1) (hy : ∀ i, 0 < y i ∧ y i < 1)
    (t : unitInterval) : ∀ i, 0 < ((1 - (t : ℝ)) • x + (t : ℝ) • y) i ∧
      ((1 - (t : ℝ)) • x + (t : ℝ) • y) i < 1 := by
  intro i
  have ht0 := t.2.1
  have ht1 := t.2.2
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  obtain ⟨a0, a1⟩ := hx i
  obtain ⟨b0, b1⟩ := hy i
  rcases le_total (x i) (y i) with h | h
  · have h1 := mul_nonneg ht0 (sub_nonneg.2 h)
    have h2 := mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 h)
    constructor <;> nlinarith
  · have h1 := mul_nonneg ht0 (sub_nonneg.2 h)
    have h2 := mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 h)
    constructor <;> nlinarith

/-- The radial directions from two interior points are homotopic on `∂I²`. -/
private theorem boundaryDirection_homotopic {x y : Plane} (hx : ∀ i, 0 < x i ∧ x i < 1)
    (hy : ∀ i, 0 < y i ∧ y i < 1) :
    (boundaryDirection hx).Homotopic (boundaryDirection hy) := by
  have hne : ∀ (t : unitInterval) (p : squareBoundary),
      squareIntoPlane p - ((1 - (t : ℝ)) • x + (t : ℝ) • y) ≠ 0 := fun t p h =>
    square_boundary_avoids (interior_segment hx hy t) p.2 (sub_eq_zero.mp h)
  refine ⟨{ toFun := fun q => ⟨‖squareIntoPlane q.2 - ((1 - (q.1 : ℝ)) • x + (q.1 : ℝ) • y)‖⁻¹ •
      (squareIntoPlane q.2 - ((1 - (q.1 : ℝ)) • x + (q.1 : ℝ) • y)), by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne q.1 q.2))]⟩
            continuous_toFun := ?_
            map_zero_left := fun p => ?_
            map_one_left := fun p => ?_ }⟩
  · refine Continuous.subtype_mk ?_ _
    have hc : Continuous fun q : unitInterval × squareBoundary =>
        squareIntoPlane q.2 - ((1 - (q.1 : ℝ)) • x + (q.1 : ℝ) • y) := by
      refine (squareIntoPlane.continuous.comp (continuous_subtype_val.comp continuous_snd)).sub ?_
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        continuous_const).add ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
    exact (hc.norm.inv₀ fun q => norm_ne_zero_iff.mpr (hne q.1 q.2)).smul hc
  · apply Subtype.ext
    simp [boundaryDirection, _root_.SimplexGenerator.radial_apply]
  · apply Subtype.ext
    simp [boundaryDirection, _root_.SimplexGenerator.radial_apply]

private theorem radial_pairConnecting_square {x : Plane} (hx : ∀ i, 0 < x i ∧ x i < 1) :
    singularHomologyMap (_root_.SimplexGenerator.radial 1 x) 1
        (pairConnecting Plane ({x}ᶜ) 1
          (relativeHomologyMap squareIntoPlane (square_boundary_avoids hx) 2 positiveSquareClass)) =
      singularHomologyMap (boundaryDirection hx) 1
        (pairConnecting Square squareBoundary 1 positiveSquareClass) := by
  have hnat := LinearMap.congr_fun
    (pairConnecting_naturality squareIntoPlane (square_boundary_avoids hx) 1) positiveSquareClass
  simp only [LinearMap.comp_apply] at hnat
  rw [← hnat, boundaryDirection, _root_.SingularHomology.singularHomologyMap_comp]
  rfl

private theorem radial_pairConnecting_planeLocalClass (x : Plane) :
    singularHomologyMap (_root_.SimplexGenerator.radial 1 x) 1
        (pairConnecting Plane ({x}ᶜ) 1 (planeLocalClass x)) =
      singularHomologyMap (_root_.SimplexGenerator.radial 1 (_root_.SimplexGenerator.bary 2)) 1
        (pairConnecting Plane ({_root_.SimplexGenerator.bary 2}ᶜ) 1 (_root_.SimplexGenerator.stdClass 1)) := by
  have hnat := LinearMap.congr_fun
    (pairConnecting_naturality (translatePlane x) (translatePlane_punctured x) 1)
    (_root_.SimplexGenerator.stdClass 1)
  simp only [LinearMap.comp_apply] at hnat
  rw [planeLocalClass, ← hnat, ← LinearMap.comp_apply, ← _root_.SingularHomology.singularHomologyMap_comp]
  congr 2
  ext1 z
  apply Subtype.ext
  change ‖(z : Plane) + x - _root_.SimplexGenerator.bary 2 - x‖⁻¹ •
      ((z : Plane) + x - _root_.SimplexGenerator.bary 2 - x) =
    ‖(z : Plane) - _root_.SimplexGenerator.bary 2‖⁻¹ • ((z : Plane) - _root_.SimplexGenerator.bary 2)
  rw [show (z : Plane) + x - _root_.SimplexGenerator.bary 2 - x =
    (z : Plane) - _root_.SimplexGenerator.bary 2 by abel]

theorem positiveSquareClass_local {x : Plane} (hx : ∀ i, 0 < x i ∧ x i < 1) :
    relativeHomologyMap squareIntoPlane (square_boundary_avoids hx) 2 positiveSquareClass =
      planeLocalClass x := by
  apply pairConnecting_injective ({x}ᶜ : Set Plane) 1
    (_root_.SingularHomology.contractible_homology_subsingleton _ 2 (by norm_num))
  apply (_root_.SimplexGenerator.radial_bijective 0 x 1).injective
  change singularHomologyMap (_root_.SimplexGenerator.radial 1 x) 1 _ =
    singularHomologyMap (_root_.SimplexGenerator.radial 1 x) 1 _
  rw [radial_pairConnecting_square hx, radial_pairConnecting_planeLocalClass,
    _root_.SingularHomology.homotopic_homologyMap (boundaryDirection_homotopic hx shearPoint_interior),
    ← radial_pairConnecting_square shearPoint_interior, positiveSquareClass_local_shearPoint,
    radial_pairConnecting_planeLocalClass]

def planeTorusProjection : C(Plane,_root_.PeriodTorusHigherHomology.ProductTorus 2) :=
  ⟨fun x => _root_.PeriodTorusHigherHomology.coordinateProjection 2 (fun i => x i), by
    exact (_root_.PeriodTorusHigherHomology.coordinateProjection_continuous 2).comp
      (continuous_pi fun i => by fun_prop)⟩
theorem planeTorusProjection_cover : IsCoveringMap planeTorusProjection := by
  let := _root_.EquivariantQuotientGeometry.latticeTranslation 2
  have h := (_root_.EquivariantQuotientGeometry.unitTorusCover 2).isCoveringMap.comp_homeomorph
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph
  convert h using 1
  funext x
  rfl
def torusLocalClass (x : Plane) : RelativeHomology
    (_root_.PeriodTorusHigherHomology.ProductTorus 2) ({planeTorusProjection x}ᶜ) 2 :=
  _root_.OrientedManifoldCohomology.relativeHomologyEquiv
    (TopCat.of (_root_.PeriodTorusHigherHomology.ProductTorus 2)) ({planeTorusProjection x}ᶜ) 2
      (_root_.OrientedManifoldCohomology.coveringLocalEquiv 2
        (TopCat.ofHom planeTorusProjection) planeTorusProjection_cover x
        ((_root_.OrientedManifoldCohomology.relativeHomologyEquiv (TopCat.of Plane) ({x}ᶜ) 2).symm
          (planeLocalClass x)))
/-! ### The torus top class as a square -/

theorem planeTorusProjection_apply (y : Plane) :
    planeTorusProjection y = _root_.PeriodTorusHigherHomology.coordinateProjection 2 (fun i => y i) :=
  rfl

/-- The square of the torus is the Pontryagin product chain of the two coordinate loops. -/
private theorem squareTorus_chain :
    inducedChain (planeTorusProjection.comp squareIntoPlane) 2
        _root_.Hurewicz.DegreeTwo.fundamentalSquareChain =
      inducedChain (_root_.PeriodTorusHigherHomologyPontryagin.additionMap
        (_root_.PeriodTorusHigherHomology.ProductTorus 2)) 2
        (_root_.SingularHomology.crossProductEdge _ _ 1
          (pathChain (_root_.PeriodTorusHigherHomology.coordinatePeriodLoop 2 (Pi.single 0 1)))
          (pathChain (_root_.PeriodTorusHigherHomology.coordinatePeriodLoop 2 (Pi.single 1 1)))) := by
  rw [← _root_.Hurewicz.DegreeTwo.induced_intervalChain, ← _root_.Hurewicz.DegreeTwo.induced_intervalChain,
    ← _root_.SingularHomology.crossProductEdge_natural, _root_.Hurewicz.DegreeTwo.fundamentalSquareChain,
    ← LinearMap.comp_apply, ← SingularChains.inducedChain_comp, ← LinearMap.comp_apply,
    ← SingularChains.inducedChain_comp]
  congr 2
  ext1 ⟨u, v⟩
  funext i
  fin_cases i
  · simp [planeTorusProjection_apply, sqIntoPlane_apply,
      _root_.PeriodTorusHigherHomologyPontryagin.additionMap,
      _root_.PeriodTorusHigherHomology.coordinatePeriodLoop_apply]
  · simp [planeTorusProjection_apply, sqIntoPlane_apply,
      _root_.PeriodTorusHigherHomologyPontryagin.additionMap,
      _root_.PeriodTorusHigherHomology.coordinatePeriodLoop_apply]

private theorem squareTorus_cycle :
    ((singularComplex (_root_.PeriodTorusHigherHomology.ProductTorus 2)).d 2 (2 - 1)).hom
      (inducedChain (planeTorusProjection.comp squareIntoPlane) 2
        _root_.Hurewicz.DegreeTwo.fundamentalSquareChain) = 0 := by
  rw [squareTorus_chain]
  change ((singularComplex _).d 2 1).hom _ = 0
  rw [← SingularChains.inducedChain_boundary,
    _root_.SingularHomology.crossProductEdge_cycle 1 _ _ (boundaryOne_loop _) (boundaryOne_loop _),
    map_zero]

/-- The top class of the torus is the class of the square `I² → ℝ² → ℝ²/ℤ²`. -/
private theorem productTorusTopClass_eq_square :
    _root_.PeriodTorusHigherHomology.productTorusTopClass 2 =
      ModuleHomology.cycleClass (singularComplex (_root_.PeriodTorusHigherHomology.ProductTorus 2)) 2
        (ModuleHomology.mkCycle _ 2 (inducedChain (planeTorusProjection.comp squareIntoPlane) 2
          _root_.Hurewicz.DegreeTwo.fundamentalSquareChain) squareTorus_cycle) := by
  rw [_root_.PeriodTorusHigherHomology.productTorusTopClass_two]
  change singularHomologyMap (_root_.PeriodTorusHigherHomologyPontryagin.additionMap _) 2
    (_root_.SingularHomology.crossProductHomology _ _ 1
      (ModuleHomology.cycleClass _ 1 (ModuleHomology.mkCycle _ 1
        (pathChain (_root_.PeriodTorusHigherHomology.coordinatePeriodLoop 2 (Pi.single 0 1)))
        (boundaryOne_loop _)))
      (ModuleHomology.cycleClass _ 1 (ModuleHomology.mkCycle _ 1
        (pathChain (_root_.PeriodTorusHigherHomology.coordinatePeriodLoop 2 (Pi.single 1 1)))
        (boundaryOne_loop _)))) = _
  rw [_root_.SingularHomology.crossProductHomology_cycleClass]
  change (HomologicalComplex.homologyMap (singularChainMap _) 2).hom _ = _
  rw [ModuleHomology.homologyMap_cycleClass]
  congr 1
  apply Subtype.ext
  rw [ModuleHomology.mapCycles_val, _root_.SingularHomology.crossProductCycles_val]
  exact squareTorus_chain.symm

theorem planeLocalClass_affine_eq (A : Plane ≃L[ℝ] Plane)
    (hA : 0 < A.toLinearEquiv.toLinearMap.det) (b x y : Plane) (h : A x + b = y)
    (hmaps : Set.MapsTo (affinePlane A b) ({x}ᶜ) ({y}ᶜ)) :
    relativeHomologyMap (affinePlane A b) hmaps 2 (planeLocalClass x) = planeLocalClass y := by
  subst h
  exact planeLocalClass_affine A hA b x

/-- The centre of the square. -/
private def squareCentre : Square := fun _ => ⟨1 / 2, by norm_num, by norm_num⟩

private theorem squareCentre_interior : ∀ i, 0 < squareIntoPlane squareCentre i ∧ squareIntoPlane squareCentre i < 1 := by
  intro i
  change (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1
  norm_num

/-- The open square. -/
private def openSquare : Set Square := {p | ∀ i, 0 < (p i : ℝ) ∧ (p i : ℝ) < 1}

private theorem isOpen_openSquare : IsOpen openSquare := by
  have : openSquare = ⋂ i : Fin 2, (fun p : Square => (p i : ℝ)) ⁻¹' Set.Ioo 0 1 := by
    ext p; simp [openSquare, Set.mem_iInter]
  rw [this]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_Ioo.preimage (continuous_subtype_val.comp (continuous_apply i))

private theorem squareCentre_mem : squareCentre ∈ openSquare := fun _ => by
  change (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1
  norm_num

/-- The open box of half-width `1/2` around `x`, a sheet of the covering. -/
def halfBox (x : Plane) : Set Plane := {y | ∀ i, |y i - x i| < 1 / 2}

private theorem isOpen_halfBox (x : Plane) : IsOpen (halfBox x) := by
  have : halfBox x = ⋂ i : Fin 2, (fun y : Plane => |y i - x i|) ⁻¹' Set.Iio (1 / 2) := by
    ext y; simp [halfBox, Set.mem_iInter]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_Iio.preimage (by fun_prop)

private theorem mem_halfBox (x : Plane) : x ∈ halfBox x := fun i => by simp

private theorem injOn_halfBox (x : Plane) : Set.InjOn planeTorusProjection (halfBox x) := by
  intro y hy z hz h
  rw [planeTorusProjection_apply, planeTorusProjection_apply, ← sub_eq_zero, ← map_sub,
    _root_.PeriodTorusHigherHomology.coordinateProjection_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  ext i
  have hi := congrFun hn i
  simp only [Pi.sub_apply] at hi
  have h1 := hy i
  have h2 := hz i
  rw [abs_lt] at h1 h2
  have hn0 : n i = 0 := by
    have l : (n i : ℝ) < 1 := by linarith
    have r : (-1 : ℝ) < n i := by linarith
    have l' : n i < 1 := by exact_mod_cast l
    have r' : -1 < n i := by exact_mod_cast r
    omega
  rw [hn0] at hi
  simp at hi
  linarith

theorem productTorusTopClass_local (x : Plane) :
    relativeProjectionHomologyMap ({planeTorusProjection x}ᶜ) 2
      (_root_.PeriodTorusHigherHomology.productTorusTopClass 2) = torusLocalClass x := by
  set c' : Plane := squareIntoPlane squareCentre with hc'
  set sv : Plane := x - c' with hsv
  let F : C(Square, Plane) :=
    (affinePlane (ContinuousLinearEquiv.refl ℝ Plane) sv).comp squareIntoPlane
  let Q : C(Square, _root_.PeriodTorusHigherHomology.ProductTorus 2) := planeTorusProjection.comp F
  have hFapply : ∀ p, F p = squareIntoPlane p + sv := fun p => rfl
  have hQc : ∀ p : Square, Q p = planeTorusProjection x → p = squareCentre := by
    intro p hp
    change planeTorusProjection (squareIntoPlane p + sv) = planeTorusProjection x at hp
    rw [planeTorusProjection_apply, planeTorusProjection_apply, ← sub_eq_zero, ← map_sub,
      _root_.PeriodTorusHigherHomology.coordinateProjection_eq_zero_iff] at hp
    obtain ⟨n, hn⟩ := hp
    funext i
    apply Subtype.ext
    have hi := congrFun hn i
    have e : (squareIntoPlane p + sv) i - x i = (p i : ℝ) - 1 / 2 := by
      simp only [hsv, hc', PiLp.add_apply, PiLp.sub_apply, sqIntoPlane_apply, squareCentre]
      ring
    simp only [Pi.sub_apply] at hi
    rw [e] at hi
    have h0 := (p i).2.1
    have h1 := (p i).2.2
    have hn0 : n i = 0 := by
      have l : (n i : ℝ) < 1 := by linarith
      have r : (-1 : ℝ) < n i := by linarith
      have l' : n i < 1 := by exact_mod_cast l
      have r' : -1 < n i := by exact_mod_cast r
      omega
    rw [hn0] at hi
    change (p i : ℝ) = 1 / 2
    simp at hi
    linarith
  have hQ : Set.MapsTo Q ({squareCentre}ᶜ) ({planeTorusProjection x}ᶜ) := fun p hp h =>
    hp (hQc p (Set.mem_singleton_iff.mp h))
  have hF : Set.MapsTo F ({squareCentre}ᶜ) ({x}ᶜ) := fun p hp h =>
    hp (hQc p (by change planeTorusProjection (F p) = _; rw [Set.mem_singleton_iff.mp h]))
  have hBc : squareBoundary ⊆ ({squareCentre}ᶜ : Set Square) := by
    rintro p ⟨i, hi⟩ h
    rw [Set.mem_singleton_iff] at h
    subst h
    rcases hi with h0 | h1
    · have := congrArg Subtype.val h0; norm_num [squareCentre] at this
    · have := congrArg Subtype.val h1; norm_num [squareCentre] at this
  have hb : ((singularComplex Square).d 2 (2 - 1)).hom
      _root_.Hurewicz.DegreeTwo.fundamentalSquareChain ∈ supportedChainSubmodule ({squareCentre}ᶜ) (2 - 1) :=
    supportedChainSubmodule_mono hBc 1 squareChain_boundary_supported
  set a := relativeHomologyClass ({squareCentre}ᶜ : Set Square) 2
    _root_.Hurewicz.DegreeTwo.fundamentalSquareChain hb with ha
  -- the top class is the class of the translated square
  let τ : C(_root_.PeriodTorusHigherHomology.ProductTorus 2, _root_.PeriodTorusHigherHomology.ProductTorus 2) :=
    ⟨fun y => y + planeTorusProjection sv, continuous_id.add continuous_const⟩
  have hQτ : Q = τ.comp (planeTorusProjection.comp squareIntoPlane) := by
    ext1 p
    change planeTorusProjection (squareIntoPlane p + sv) =
      planeTorusProjection (squareIntoPlane p) + planeTorusProjection sv
    rw [planeTorusProjection_apply, planeTorusProjection_apply, planeTorusProjection_apply, ← map_add]
    rfl
  have hτ : τ.Homotopic (ContinuousMap.id _) := by
    refine ⟨{ toFun := fun q => q.2 + planeTorusProjection ((1 - (q.1 : ℝ)) • sv)
              continuous_toFun := ?_
              map_zero_left := fun y => by simp [τ]
              map_one_left := fun y => by
                simp only [Set.Icc.coe_one, sub_self, zero_smul, ContinuousMap.id_apply]
                rw [planeTorusProjection_apply, show (fun _ : Fin 2 => (0 : Plane) _) = 0 from rfl]
                simp }⟩
    exact continuous_snd.add (planeTorusProjection.continuous.comp
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul continuous_const))
  have hcycQ : ((singularComplex (_root_.PeriodTorusHigherHomology.ProductTorus 2)).d 2 (2 - 1)).hom
      (inducedChain Q 2 _root_.Hurewicz.DegreeTwo.fundamentalSquareChain) = 0 := by
    rw [hQτ, SingularChains.inducedChain_comp, LinearMap.comp_apply]
    change ((singularComplex _).d 2 1).hom _ = 0
    rw [← SingularChains.inducedChain_boundary]
    have h := squareTorus_cycle
    change ((singularComplex _).d 2 1).hom _ = 0 at h
    rw [h, map_zero]
  have htop : _root_.PeriodTorusHigherHomology.productTorusTopClass 2 =
      ModuleHomology.cycleClass _ 2 (ModuleHomology.mkCycle _ 2
        (inducedChain Q 2 _root_.Hurewicz.DegreeTwo.fundamentalSquareChain) hcycQ) := by
    rw [productTorusTopClass_eq_square]
    have e := _root_.SingularHomology.homotopic_homologyMap hτ 2
    rw [_root_.SingularHomology.singularHomologyMap_id] at e
    have e2 := LinearMap.congr_fun e (ModuleHomology.cycleClass
      (singularComplex (_root_.PeriodTorusHigherHomology.ProductTorus 2)) 2
        (ModuleHomology.mkCycle _ 2 (inducedChain (planeTorusProjection.comp squareIntoPlane) 2
          _root_.Hurewicz.DegreeTwo.fundamentalSquareChain) squareTorus_cycle))
    rw [LinearMap.id_apply] at e2
    rw [← e2]
    change (HomologicalComplex.homologyMap (singularChainMap τ) 2).hom _ = _
    rw [ModuleHomology.homologyMap_cycleClass]
    congr 1
    apply Subtype.ext
    rw [ModuleHomology.mapCycles_val]
    change inducedChain τ 2 (inducedChain _ 2 _) = inducedChain Q 2 _
    rw [hQτ]
    simp only [SingularChains.inducedChain_comp, LinearMap.comp_apply]
  have h1 : relativeProjectionHomologyMap ({planeTorusProjection x}ᶜ) 2
      (_root_.PeriodTorusHigherHomology.productTorusTopClass 2) = relativeHomologyMap Q hQ 2 a := by
    rw [htop, relativeProjectionHomologyMap_cycleClass, ha, relativeHomologyMap_relativeHomologyClass]
    rfl
  have h2 : relativeHomologyMap F hF 2 a = planeLocalClass x := by
    have hsq := positiveSquareClass_local squareCentre_interior
    rw [positiveSquareClass, relativeHomologyMap_relativeHomologyClass] at hsq
    have hmapsA : Set.MapsTo (affinePlane (ContinuousLinearEquiv.refl ℝ Plane) sv) ({c'}ᶜ) ({x}ᶜ) := by
      intro y hy h
      apply hy
      rw [Set.mem_singleton_iff] at h ⊢
      change y + sv = x at h
      rw [hsv] at h
      rw [← sub_eq_zero, show y - c' = (y + (x - c')) - x by abel, h, sub_self]
    have hdet : 0 < (ContinuousLinearEquiv.refl ℝ Plane).toLinearEquiv.toLinearMap.det := by
      change 0 < (LinearMap.id : Plane →ₗ[ℝ] Plane).det
      rw [LinearMap.det_id]; norm_num
    have key := congrArg (relativeHomologyMap (affinePlane (ContinuousLinearEquiv.refl ℝ Plane) sv) hmapsA 2) hsq
    rw [relativeHomologyMap_relativeHomologyClass, planeLocalClass_affine_eq _ hdet sv c' x
      (by change c' + sv = x; rw [hsv]; abel)] at key
    rw [ha, relativeHomologyMap_relativeHomologyClass]
    refine Eq.trans ?_ key
    apply _root_.SimplexGenerator.relativeHomologyClass_congr
    rw [← LinearMap.comp_apply (inducedChain _ 2), ← SingularChains.inducedChain_comp, sub_self]
    exact Submodule.zero_mem _
  -- excision to the open square and the sheet around `x`
  obtain ⟨a', ha'⟩ := (OrientedManifoldCohomology.sheetInclusionMap_bijective isOpen_openSquare
    (⟨squareCentre, squareCentre_mem⟩ : openSquare) 2).2 a
  have hUV : ∀ p : Square, p ∈ openSquare → F p ∈ halfBox x := by
    intro p hp i
    rw [hFapply]
    have e : (squareIntoPlane p + sv) i - x i = (p i : ℝ) - 1 / 2 := by
      simp only [hsv, hc', PiLp.add_apply, PiLp.sub_apply, sqIntoPlane_apply, squareCentre]
      ring
    rw [e, abs_lt]
    obtain ⟨h0, h1⟩ := hp i
    constructor <;> linarith
  let f : C(openSquare, halfBox x) :=
    ⟨fun p => ⟨F p.1, hUV p.1 p.2⟩, (F.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hf : Set.MapsTo f ({⟨squareCentre, squareCentre_mem⟩}ᶜ) ({⟨x, mem_halfBox x⟩}ᶜ) := by
    intro p hp h
    apply hp
    rw [Set.mem_singleton_iff] at h ⊢
    have h' : F p.1 = x := congrArg Subtype.val h
    exact Subtype.ext (hQc p.1 (by change planeTorusProjection (F p.1) = _; rw [h']))
  have hF' : OrientedManifoldCohomology.sheetInclusionMap (halfBox x) ⟨x, mem_halfBox x⟩ 2
      (relativeHomologyMap f hf 2 a') = relativeHomologyMap F hF 2 a := by
    rw [← ha']
    have hc1 : Set.MapsTo ((subtypeInclusion (halfBox x)).comp f)
        ({⟨squareCentre, squareCentre_mem⟩}ᶜ) ({x}ᶜ) :=
      (ManifoldOrientation.mapsTo_subtypeInclusion_compl_singleton _).comp hf
    have hc2 : Set.MapsTo (F.comp (subtypeInclusion openSquare))
        ({⟨squareCentre, squareCentre_mem⟩}ᶜ) ({x}ᶜ) :=
      hF.comp (ManifoldOrientation.mapsTo_subtypeInclusion_compl_singleton _)
    rw [relativeHomologyMap_comp_apply f (subtypeInclusion _) hf
        (ManifoldOrientation.mapsTo_subtypeInclusion_compl_singleton _) hc1,
      relativeHomologyMap_comp_apply (subtypeInclusion _) F
        (ManifoldOrientation.mapsTo_subtypeInclusion_compl_singleton _) hF hc2]
    exact LinearMap.congr_fun (relativeHomologyMap_congr (by ext1 p; rfl) hc1 hc2 2) a'
  have hQ' : relativeHomologyMap (OrientedManifoldCohomology.sheetMap planeTorusProjection (halfBox x))
      (OrientedManifoldCohomology.sheetMap_mapsTo planeTorusProjection (injOn_halfBox x)
        ⟨x, mem_halfBox x⟩ rfl) 2 (relativeHomologyMap f hf 2 a') = relativeHomologyMap Q hQ 2 a := by
    rw [← ha']
    have hc1 : Set.MapsTo ((OrientedManifoldCohomology.sheetMap planeTorusProjection (halfBox x)).comp f)
        ({⟨squareCentre, squareCentre_mem⟩}ᶜ) ({planeTorusProjection x}ᶜ) :=
      (OrientedManifoldCohomology.sheetMap_mapsTo planeTorusProjection (injOn_halfBox x)
        ⟨x, mem_halfBox x⟩ rfl).comp hf
    have hc2 : Set.MapsTo (Q.comp (subtypeInclusion openSquare))
        ({⟨squareCentre, squareCentre_mem⟩}ᶜ) ({planeTorusProjection x}ᶜ) :=
      hQ.comp (ManifoldOrientation.mapsTo_subtypeInclusion_compl_singleton _)
    rw [relativeHomologyMap_comp_apply f _ hf _ hc1,
      relativeHomologyMap_comp_apply (subtypeInclusion _) Q
        (ManifoldOrientation.mapsTo_subtypeInclusion_compl_singleton _) hQ hc2]
    exact LinearMap.congr_fun (relativeHomologyMap_congr (by ext1 p; rfl) hc1 hc2 2) a'
  have ht : torusLocalClass x = OrientedManifoldCohomology.sheetLocalMap planeTorusProjection
      (isOpen_halfBox x) (injOn_halfBox x) ⟨x, mem_halfBox x⟩ rfl 2 (planeLocalClass x) := by
    rw [torusLocalClass, OrientedManifoldCohomology.coveringLocalEquiv_sheet 2
      (TopCat.ofHom planeTorusProjection) planeTorusProjection_cover x (isOpen_halfBox x)
      (injOn_halfBox x) (mem_halfBox x), LinearEquiv.apply_symm_apply]
    exact LinearEquiv.apply_symm_apply _ _
  rw [h1, ht, ← h2, ← hF', OrientedManifoldCohomology.sheetLocalMap_sheetInclusionMap, hQ']
theorem torus_local_injective (x : _root_.PeriodTorusHigherHomology.ProductTorus 2) :
    Function.Injective (relativeProjectionHomologyMap ({x}ᶜ) 2) := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (_root_.PeriodTorusHigherHomology.ProductTorus 2) :=
    @OrientedManifoldCohomology.euclideanChartedSpace 2 _ _
      (_root_.EquivariantQuotientGeometry.unitTorusAtlas 2)
  have h := OrientedManifoldCohomology.absoluteRestriction_injective_all (n := 2) x
  convert h using 1
  funext a
  rw [ManifoldOrientation.absoluteRestriction_apply, relativeHomologyEquivOfEmpty_apply]
  exact (LinearMap.congr_fun (restriction_relativeProjectionHomologyMap _ 2) a).symm

theorem polygon_quotient_class {K M : Type} [TopologicalSpace K] [TopologicalSpace M]
    (B : Set K) (q : C(K,M)) (x : K) (hx : x ∉ B)
    (unique : ∀ z, q z = q x → z = x)
    (h : Chains K 2) (hb : ((singularComplex K).d 2 1).hom h ∈ supportedChainSubmodule B 1)
    (hc : ((singularComplex M).d 2 1).hom (inducedChain q 2 h) = 0)
    (positiveDisc : RelativeHomology K B 2)
    (horient : relativeHomologyClass B 2 h hb = positiveDisc)
    (positiveLocal : RelativeHomology M ({q x}ᶜ) 2)
    (localDisc : RelativeHomology K ({x}ᶜ) 2)
    (hlocal : restriction (show B ⊆ ({x}ᶜ) from by
      intro z hz heq; exact hx ((Set.mem_singleton_iff.mp heq) ▸ hz)) 2 positiveDisc = localDisc)
    (hq : relativeHomologyMap q
      (show Set.MapsTo q ({x}ᶜ) ({q x}ᶜ) from by
        intro z hz heq
        exact hz (unique z (Set.mem_singleton_iff.mp heq))) 2 localDisc = positiveLocal)
    (fundamental : SingularHomology M 2)
    (hnormalize : relativeProjectionHomologyMap ({q x}ᶜ) 2 fundamental = positiveLocal)
    (hinj : Function.Injective (relativeProjectionHomologyMap ({q x}ᶜ) 2)) :
    ModuleHomology.cycleClass (singularComplex M) 2
      (ModuleHomology.mkCycle (singularComplex M) 2 (inducedChain q 2 h) hc) = fundamental := by
  apply hinj
  rw [hnormalize, ← hq, ← hlocal, ← horient, restriction_relativeHomologyClass,
    relativeHomologyMap_relativeHomologyClass, relativeProjectionHomologyMap_cycleClass]
  rfl


/-! ### Moving local classes of plane chains; affine simplices -/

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

theorem simplex_one_zero (s : SingularChains.Simplex 1) : (s 0 : ℝ) = 1 - s 1 := by
  have h := stdSimplex.sum_eq_one s
  rw [Fin.sum_univ_two] at h
  linarith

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

theorem inducedChain_punctured_mem (n : ℕ) (c : Chains ({(0 : Plane)}ᶜ : Set Plane) n) :
    inducedChain (subtypeInclusion ({(0 : Plane)}ᶜ : Set Plane)) n c ∈
      supportedChainSubmodule ({(0 : Plane)}ᶜ) n := by
  refine inducedChain_mem_supported_of_mapsTo _ (A := Set.univ) (fun x _ => x.2) n c ?_
  rw [supportedChainSubmodule_univ]
  trivial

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

end SingularHomology.OrientedPolygon
