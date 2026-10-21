/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularHomology.ModuleHomology
import Lib.AlgebraicTopology.SingularHomology.CirclePaths
import Lib.AlgebraicTopology.SingularHomology.RelativeSuspension
import Lib.Geometry.Toric.A2.Model
import Lib.Geometry.Toric.A2.RelativePairs

/-!
# The square times a compact space

For a compact Hausdorff space `T`, the connecting map of `(I² × T, ∂I² × T)` followed by the
perimeter coordinate `∂I² ≅ S¹` and the Künneth splitting `H_{n+1}(S¹ × T) ≅ H_{n+1}(T) ⊕ H_n(T)`
is an isomorphism `H_{n+2}(I² × T, ∂I² × T) ≅ H_n(T)`: the corner `T → I² × T` is a homotopy
equivalence through the boundary, so the connecting map is injective with image the kernel of the
projection to `H_{n+1}(T)`.  The boundary of `I × (I × a)` is the counterclockwise boundary loop
crossed with `a`, whose class is the positive loop of the circle, so `[I² × a] ↦ a`.  The collapse
of the boundary is the reduced suspension of `(I × T)/(∂I × T)`.
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2

open RelativeSingularHomology SingularChains SingularMayerVietoris

def squareBoundary (T : Type) [TopologicalSpace T] : Set ((unitInterval × unitInterval) × T) := {x | x.1.1=0 ∨ x.1.1=1 ∨ x.1.2=0 ∨ x.1.2=1}

/-! ### The boundary of the square and the circle -/

/-- The boundary of the unit square. -/
def squareEdge : Set (unitInterval × unitInterval) := {p | p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1}

/-- The perimeter coordinate of the boundary of the square, in `[0, 1)`. -/
def perimeter (p : unitInterval × unitInterval) : ℝ :=
  if p.2.1 ≤ p.1.1 then (p.1.1 + p.2.1) / 4 else 1 - (p.1.1 + p.2.1) / 4

/-- The perimeter angle `∂I² → ℝ/ℤ`. -/
def perimeterAngle : C(squareEdge, SingularHomology.CircleTopology.Circle) :=
  ⟨fun p => ((perimeter p.1 : ℝ) : AddCircle (1 : ℝ)), by
    have hc := AddCircle.continuous_mk' (1 : ℝ)
    have : (fun p : squareEdge => ((perimeter p.1 : ℝ) : AddCircle (1 : ℝ))) =
        fun p : squareEdge => if p.1.2.1 ≤ p.1.1.1 then (((p.1.1.1 + p.1.2.1) / 4 : ℝ) : AddCircle (1 : ℝ))
          else ((1 - (p.1.1.1 + p.1.2.1) / 4 : ℝ) : AddCircle (1 : ℝ)) := by
      funext p; unfold perimeter; split_ifs <;> rfl
    rw [this]
    refine Continuous.if_le (hc.comp (by fun_prop)) (hc.comp (by fun_prop)) (by fun_prop) (by fun_prop) ?_
    rintro ⟨⟨s, t⟩, hp⟩ e
    have e' : t.1 = s.1 := e
    show (((s.1 + t.1) / 4 : ℝ) : AddCircle (1 : ℝ)) = ((1 - (s.1 + t.1) / 4 : ℝ) : AddCircle (1 : ℝ))
    have hs : s.1 = 0 ∨ s.1 = 1 := by
      rcases hp with h | h | h | h
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr (congrArg Subtype.val h)
      · exact Or.inl (e'.symm.trans (congrArg Subtype.val h))
      · exact Or.inr (e'.symm.trans (congrArg Subtype.val h))
    rw [e']
    rcases hs with h | h <;> rw [h]
    · rw [show ((0 : ℝ) + 0) / 4 = 0 by norm_num, sub_zero, AddCircle.coe_period, AddCircle.coe_zero]
    · congr 1; norm_num⟩

theorem clamp_eq_self {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : max 0 (min 1 x) = x := by
  rw [min_eq_right h1, max_eq_right h0]

/-- The first coordinate of the boundary point with perimeter coordinate `u`. -/
def edgeS (u : ℝ) : ℝ := if u ≤ 1 / 4 then 4 * u else if u ≤ 1 / 2 then 1 else if u ≤ 3 / 4 then 3 - 4 * u else 0
/-- The second coordinate of the boundary point with perimeter coordinate `u`. -/
def edgeT (u : ℝ) : ℝ := if u ≤ 1 / 4 then 0 else if u ≤ 1 / 2 then 4 * u - 1 else if u ≤ 3 / 4 then 1 else 4 - 4 * u

/-- The boundary point with perimeter coordinate `u ∈ [0, 1)`. -/
def edgePoint (u : ℝ) : unitInterval × unitInterval :=
  (Set.projIcc 0 1 zero_le_one (edgeS u), Set.projIcc 0 1 zero_le_one (edgeT u))

theorem perimeter_mem (p : unitInterval × unitInterval) : perimeter p ∈ Set.Ico (0 : ℝ) (0 + 1) := by
  have := p.1.2.1; have := p.1.2.2; have := p.2.2.1; have := p.2.2.2
  unfold perimeter
  split_ifs with h
  · constructor <;> linarith
  · push Not at h; constructor <;> linarith

theorem edgePoint_perimeter (p : squareEdge) : edgePoint (perimeter p.1) = p.1 := by
  obtain ⟨⟨s, t⟩, hp⟩ := p
  have hs0 := s.2.1; have hs1 := s.2.2; have ht0 := t.2.1; have ht1 := t.2.2
  have hb : s.1 = 0 ∨ s.1 = 1 ∨ t.1 = 0 ∨ t.1 = 1 := by
    rcases hp with h | h | h | h
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (Or.inl (congrArg Subtype.val h))
    · exact Or.inr (Or.inr (Or.inl (congrArg Subtype.val h)))
    · exact Or.inr (Or.inr (Or.inr (congrArg Subtype.val h)))
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;>
    simp only [edgePoint, Set.coe_projIcc, edgeS, edgeT, perimeter] <;>
    split_ifs <;>
    (rcases hb with h | h | h | h <;>
      first
      | (exfalso; linarith)
      | (rw [clamp_eq_self (by linarith) (by linarith)]; linarith))

theorem edgePoint_mem {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) (0 + 1)) : edgePoint u ∈ squareEdge := by
  have h0 := hu.1; have h1 := hu.2
  unfold edgePoint squareEdge edgeS edgeT
  split_ifs
  · right; right; left; apply Subtype.ext; rw [Set.coe_projIcc]; norm_num
  · right; left; apply Subtype.ext; rw [Set.coe_projIcc]; norm_num
  · right; right; right; apply Subtype.ext; rw [Set.coe_projIcc]; norm_num
  · left; apply Subtype.ext; rw [Set.coe_projIcc]; norm_num

theorem perimeter_edgePoint {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) (0 + 1)) : perimeter (edgePoint u) = u := by
  have h0 := hu.1; have h1 : u < 1 := by simpa using hu.2
  unfold perimeter
  simp only [edgePoint, Set.coe_projIcc, edgeS, edgeT]
  split_ifs <;>
    first
    | (exfalso; (repeat rw [clamp_eq_self (by linarith) (by linarith)] at *); linarith)
    | ((repeat rw [clamp_eq_self (by linarith) (by linarith)]); linarith)

theorem perimeterAngle_bijective : Function.Bijective perimeterAngle := by
  refine ⟨fun p q e => ?_, fun w => ?_⟩
  · have e' : perimeter p.1 = perimeter q.1 :=
      (AddCircle.coe_eq_coe_iff_of_mem_Ico (perimeter_mem p.1) (perimeter_mem q.1)).mp e
    apply Subtype.ext
    rw [← edgePoint_perimeter p, ← edgePoint_perimeter q, e']
  · set u := (AddCircle.equivIco (1 : ℝ) 0 w : ℝ) with hu
    have hmem : u ∈ Set.Ico (0 : ℝ) (0 + 1) := (AddCircle.equivIco (1 : ℝ) 0 w).2
    refine ⟨⟨edgePoint u, edgePoint_mem hmem⟩, ?_⟩
    show ((perimeter (edgePoint u) : ℝ) : AddCircle (1 : ℝ)) = w
    rw [perimeter_edgePoint hmem, hu, AddCircle.coe_equivIco]

theorem isClosed_squareEdge : IsClosed squareEdge := by
  have : squareEdge = Prod.fst ⁻¹' {0} ∪ Prod.fst ⁻¹' {1} ∪ (Prod.snd ⁻¹' {0} ∪ Prod.snd ⁻¹' {1}) := by
    ext p; simp [squareEdge, or_assoc]
  rw [this]
  exact ((isClosed_singleton.preimage continuous_fst).union (isClosed_singleton.preimage continuous_fst)).union
    ((isClosed_singleton.preimage continuous_snd).union (isClosed_singleton.preimage continuous_snd))

instance compactSpace_squareEdge : CompactSpace squareEdge :=
  isCompact_iff_compactSpace.mp isClosed_squareEdge.isCompact

/-- `∂I² ≅ S¹` by the perimeter coordinate. -/
def perimeterHomeo : squareEdge ≃ₜ SingularHomology.CircleTopology.Circle :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ perimeterAngle_bijective)
    perimeterAngle.continuous

theorem perimeterHomeo_apply (p : squareEdge) :
    perimeterHomeo p = ((perimeter p.1 : ℝ) : AddCircle (1 : ℝ)) := rfl

/-! ### The corner and the connecting map -/

section SquareRelative

variable (T : Type) [TopologicalSpace T]

/-- The corner `T → I² × T`. -/
def squareCorner : C(T, (unitInterval × unitInterval) × T) := ⟨fun y => ((0, 0), y), by fun_prop⟩

/-- The corner into the boundary. -/
def squareCornerBoundary : C(T, squareBoundary T) := ⟨fun y => ⟨((0, 0), y), Or.inl rfl⟩, by fun_prop⟩

/-- The contraction of the square onto its corner. -/
def squareContraction : ((squareCorner T).comp ContinuousMap.snd).Homotopy
    (ContinuousMap.id ((unitInterval × unitInterval) × T)) where
  toFun p := ((⟨p.1.1 * p.2.1.1.1, unitInterval.mul_mem p.1.2 p.2.1.1.2⟩,
    ⟨p.1.1 * p.2.1.2.1, unitInterval.mul_mem p.1.2 p.2.1.2.2⟩), p.2.2)
  continuous_toFun := by
    refine Continuous.prodMk (Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _))
      (continuous_snd.comp continuous_snd)
    · exact (continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp (continuous_fst.comp (continuous_fst.comp continuous_snd)))
    · exact (continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp (continuous_snd.comp (continuous_fst.comp continuous_snd)))
  map_zero_left x := by ext <;> simp [squareCorner]
  map_one_left x := by ext <;> simp

/-- The corner is a homotopy equivalence. -/
def squareCornerHomotopyEquiv : T ≃ₕ (unitInterval × unitInterval) × T where
  toFun := squareCorner T
  invFun := ContinuousMap.snd
  left_inv := by
    have : (ContinuousMap.snd : C((unitInterval × unitInterval) × T, T)).comp (squareCorner T) =
      ContinuousMap.id T := rfl
    rw [this]
  right_inv := ⟨squareContraction T⟩

theorem squareSnd_bijective (n : ℕ) :
    Function.Bijective (Hmap (ContinuousMap.snd : C((unitInterval × unitInterval) × T, T)) n) :=
  (SingularHomology.homotopyEquivHomologyEquiv (squareCornerHomotopyEquiv T).symm n).bijective

theorem squareInclusion_surjective (n : ℕ) :
    Function.Surjective (Hmap (inclusion (squareBoundary T)) n) := by
  intro x
  obtain ⟨a, rfl⟩ :=
    (SingularHomology.homotopyEquivHomologyEquiv (squareCornerHomotopyEquiv T) n).surjective x
  refine ⟨Hmap (squareCornerBoundary T) n a, ?_⟩
  rw [← LinearMap.comp_apply, ← SingularHomology.singularHomologyMap_comp]
  rfl

variable [CompactSpace T] [T2Space T]

instance compactSpace_squareBoundary : CompactSpace (squareBoundary T) := by
  have : IsClosed (squareBoundary T) := isClosed_squareEdge.preimage continuous_fst
  exact isCompact_iff_compactSpace.mp this.isCompact

/-- The boundary map `∂I² × T → S¹ × T`. -/
def squareBoundaryMap : C(squareBoundary T, SingularHomology.CircleTopology.Circle × T) :=
  ⟨fun x => (perimeterHomeo ⟨x.1.1, x.2⟩, x.1.2), by
    refine Continuous.prodMk (perimeterHomeo.continuous.comp ?_) (continuous_snd.comp continuous_subtype_val)
    exact (continuous_fst.comp continuous_subtype_val).subtype_mk _⟩

omit [CompactSpace T] [T2Space T] in
theorem squareBoundaryMap_bijective : Function.Bijective (squareBoundaryMap T) := by
  refine ⟨fun x y e => ?_, fun w => ?_⟩
  · have e1 := perimeterHomeo.injective (congrArg Prod.fst e)
    have e2 := congrArg Prod.snd e
    exact Subtype.ext (Prod.ext (congrArg Subtype.val e1) e2)
  · obtain ⟨p, hp⟩ := perimeterHomeo.surjective w.1
    exact ⟨⟨(p.1, w.2), p.2⟩, Prod.ext hp rfl⟩

/-- `∂I² × T ≅ S¹ × T`. -/
def squareBoundaryHomeo : squareBoundary T ≃ₜ SingularHomology.CircleTopology.Circle × T :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (squareBoundaryMap_bijective T))
    (squareBoundaryMap T).continuous

theorem squareBoundaryHomeo_coe :
    (squareBoundaryHomeo T : C(squareBoundary T, SingularHomology.CircleTopology.Circle × T)) =
      squareBoundaryMap T := rfl

/-- `H_{n+1}(∂I² × T) ≅ H_{n+1}(T) × H_n(T)`. -/
def squareBoundarySplit (n : ℕ) : H (squareBoundary T) (n + 1) ≃ₗ[ℤ] H T (n + 1) × H T n :=
  (SingularHomology.homeomorphHomologyEquiv (squareBoundaryHomeo T) (n + 1)).trans
    (SingularHomology.circleProductHomologyEquiv T n)

theorem squareBoundarySplit_fst (n : ℕ) (y : H (squareBoundary T) (n + 1)) :
    (squareBoundarySplit T n y).1 =
      Hmap (ContinuousMap.snd : C((unitInterval × unitInterval) × T, T)) (n + 1)
        (Hmap (inclusion (squareBoundary T)) (n + 1) y) := by
  show SingularHomology.circleProjectionHomology T (n + 1)
    (SingularHomology.homeomorphHomologyEquiv (squareBoundaryHomeo T) (n + 1) y) = _
  rw [SingularHomology.homeomorphHomologyEquiv_apply, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
    ← SingularHomology.singularHomologyMap_comp, ← SingularHomology.singularHomologyMap_comp]
  rfl

/-- The square relative map `H_{n+2}(I² × T, ∂I² × T) → H_n(T)`. -/
def squareRelativeMap (n : ℕ) : HR (squareBoundary T) (n+2) →ₗ[ℤ] H T n where
  toFun x := (squareBoundarySplit T n (relativeBoundary _ (n + 1) x)).2
  map_add' x y := by simp only [map_add, Prod.snd_add]
  map_smul' c x := by
    rw [(relativeBoundary _ (n + 1)).map_smul, (squareBoundarySplit T n).map_smul, RingHom.id_apply]
    simp only [Prod.smul_snd]
    exact (int_smul_eq_zsmul (inferInstance : Module ℤ (H T n)) c _).symm

theorem squareRelativeMap_bijective (n : ℕ) : Function.Bijective (squareRelativeMap T n) := by
  have hS := relativeSequence_shortExact (squareBoundary T)
  have e1 : LinearMap.range (relativeBoundary (squareBoundary T) (n + 1)) =
      LinearMap.ker (Hmap (inclusion (squareBoundary T)) (n + 1)) := exact_at_leftHomology hS (n + 1)
  have e3 : LinearMap.range (homologyLinearMap (relativeSequence (squareBoundary T)).g (n + 2)) =
      LinearMap.ker (relativeBoundary (squareBoundary T) (n + 1)) := exact_at_rightHomology hS (n := n + 1)
  have e2 : LinearMap.range (Hmap (inclusion (squareBoundary T)) (n + 2)) =
      LinearMap.ker (homologyLinearMap (relativeSequence (squareBoundary T)).g (n + 2)) :=
    exact_at_middleHomology hS (n + 2)
  have hP := squareSnd_bijective T (n + 1)
  have hker : ∀ y, Hmap (inclusion (squareBoundary T)) (n + 1) y = 0 ↔ (squareBoundarySplit T n y).1 = 0 := by
    intro y
    rw [squareBoundarySplit_fst]
    constructor
    · intro h; rw [h, map_zero]
    · intro h; exact hP.1 (by rw [h, map_zero])
  refine ⟨?_, fun b => ?_⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    set y := relativeBoundary (squareBoundary T) (n + 1) x with hy
    have hyr : y ∈ LinearMap.ker (Hmap (inclusion (squareBoundary T)) (n + 1)) := e1 ▸ ⟨x, rfl⟩
    have h2 : (squareBoundarySplit T n y).2 = 0 := hx
    have h1 : (squareBoundarySplit T n y).1 = 0 := (hker y).mp hyr
    have hy0 : y = 0 := by
      apply (squareBoundarySplit T n).injective
      rw [map_zero]; exact Prod.ext h1 h2
    have hxk : x ∈ LinearMap.ker (relativeBoundary (squareBoundary T) (n + 1)) := hy0
    rw [← e3] at hxk
    obtain ⟨z, rfl⟩ := hxk
    obtain ⟨w, rfl⟩ := squareInclusion_surjective T (n + 2) z
    have : Hmap (inclusion (squareBoundary T)) (n + 2) w ∈
        LinearMap.ker (homologyLinearMap (relativeSequence (squareBoundary T)).g (n + 2)) :=
      e2 ▸ ⟨w, rfl⟩
    exact this
  · have hy : (squareBoundarySplit T n).symm (0, b) ∈
        LinearMap.ker (Hmap (inclusion (squareBoundary T)) (n + 1)) := by
      rw [LinearMap.mem_ker, hker, LinearEquiv.apply_symm_apply]
    rw [← e1] at hy
    obtain ⟨x, hx⟩ := hy
    refine ⟨x, ?_⟩
    show (squareBoundarySplit T n (relativeBoundary (squareBoundary T) (n + 1) x)).2 = b
    rw [hx, LinearEquiv.apply_symm_apply]

end SquareRelative

def squareRelativeEquiv (T : Type) [TopologicalSpace T] [CompactSpace T] [T2Space T] (n : ℕ) :
  HR (squareBoundary T) (n+2) ≃ₗ[ℤ] H T n :=
  LinearEquiv.ofBijective _ (squareRelativeMap_bijective T n)

theorem squareRelative_low (T : Type) [TopologicalSpace T] [CompactSpace T] [T2Space T] :
  Subsingleton (HR (squareBoundary T) 0) ∧ Subsingleton (HR (squareBoundary T) 1) := by
  have hS := relativeSequence_shortExact (squareBoundary T)
  refine ⟨⟨fun a b => ?_⟩, ⟨fun a b => ?_⟩⟩
  · have hsurj := homologyLinearMap_second_zero_surjective hS
    have hker : LinearMap.ker (homologyLinearMap (relativeSequence (squareBoundary T)).g 0) = ⊤ := by
      rw [← exact_at_middleHomology hS 0, LinearMap.range_eq_top]
      exact squareInclusion_surjective T 0
    obtain ⟨a', rfl⟩ := hsurj a
    obtain ⟨b', rfl⟩ := hsurj b
    have ha : a' ∈ LinearMap.ker (homologyLinearMap (relativeSequence (squareBoundary T)).g 0) := by
      rw [hker]; trivial
    have hb : b' ∈ LinearMap.ker (homologyLinearMap (relativeSequence (squareBoundary T)).g 0) := by
      rw [hker]; trivial
    rw [LinearMap.mem_ker] at ha hb
    rw [ha, hb]
  · have e1 : LinearMap.range (relativeBoundary (squareBoundary T) 0) =
        LinearMap.ker (Hmap (inclusion (squareBoundary T)) 0) := exact_at_leftHomology hS 0
    have e3 : LinearMap.range (homologyLinearMap (relativeSequence (squareBoundary T)).g 1) =
        LinearMap.ker (relativeBoundary (squareBoundary T) 0) := exact_at_rightHomology hS (n := 0)
    have e2 : LinearMap.range (Hmap (inclusion (squareBoundary T)) 1) =
        LinearMap.ker (homologyLinearMap (relativeSequence (squareBoundary T)).g 1) :=
      exact_at_middleHomology hS 1
    have hinj : Function.Injective (Hmap (inclusion (squareBoundary T)) 0) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro y hy
      have h1 : SingularHomology.circleProjectionHomology T 0
          (SingularHomology.homeomorphHomologyEquiv (squareBoundaryHomeo T) 0 y) = 0 := by
        rw [SingularHomology.homeomorphHomologyEquiv_apply, ← LinearMap.comp_apply,
          ← SingularHomology.singularHomologyMap_comp]
        show singularHomologyMap ((ContinuousMap.snd : C((unitInterval × unitInterval) × T, T)).comp
          (inclusion (squareBoundary T))) 0 y = 0
        rw [SingularHomology.singularHomologyMap_comp, LinearMap.comp_apply]
        exact hy.symm ▸ map_zero _
      have h2 := (SingularHomology.circleProductHomologyZeroEquiv T).injective
        (h1.trans (map_zero _).symm)
      exact (SingularHomology.homeomorphHomologyEquiv (squareBoundaryHomeo T) 0).injective
        (h2.trans (map_zero _).symm)
    have hδ : Function.Injective (relativeBoundary (squareBoundary T) 0) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      have hxk : x ∈ LinearMap.ker (relativeBoundary (squareBoundary T) 0) := hx
      rw [← e3] at hxk
      obtain ⟨z, rfl⟩ := hxk
      obtain ⟨w, rfl⟩ := squareInclusion_surjective T 1 z
      have : Hmap (inclusion (squareBoundary T)) 1 w ∈
          LinearMap.ker (homologyLinearMap (relativeSequence (squareBoundary T)).g 1) := e2 ▸ ⟨w, rfl⟩
      exact this
    have hz : ∀ x, relativeBoundary (squareBoundary T) 0 x = 0 := by
      intro x
      have : relativeBoundary (squareBoundary T) 0 x ∈
          LinearMap.ker (Hmap (inclusion (squareBoundary T)) 0) := e1 ▸ ⟨x, rfl⟩
      exact hinj (by rw [LinearMap.mem_ker] at this; rw [this, map_zero])
    exact hδ ((hz a).trans (hz b).symm)

def squareProductChain (T : Type) [TopologicalSpace T] (n : ℕ) :
  SingularChains.Chains T n →ₗ[ℤ] SingularChains.Chains ((unitInterval × unitInterval) × T) (n+2) :=
  (SingularChains.inducedChain (⟨fun p : unitInterval × (unitInterval × T) => ((p.1,p.2.1),p.2.2),by fun_prop⟩) (n+2)).comp
    ((intervalProductChain (unitInterval × T) (n+1)).comp (intervalProductChain T n))

/-! ### The boundary of `I² × a` -/

section SquareGenerator

/-- The four edges of the square, as maps into its boundary. -/
def bottomEdge : C(unitInterval, squareEdge) := ⟨fun t => ⟨(t, 0), Or.inr (Or.inr (Or.inl rfl))⟩, by fun_prop⟩
def rightEdge : C(unitInterval, squareEdge) := ⟨fun t => ⟨(1, t), Or.inr (Or.inl rfl)⟩, by fun_prop⟩
def topEdge : C(unitInterval, squareEdge) := ⟨fun t => ⟨(t, 1), Or.inr (Or.inr (Or.inr rfl))⟩, by fun_prop⟩
def leftEdge : C(unitInterval, squareEdge) := ⟨fun t => ⟨(0, t), Or.inl rfl⟩, by fun_prop⟩

/-- The counterclockwise boundary loop of the square. -/
def squareLoop : Chains squareEdge 1 :=
  inducedChain bottomEdge 1 (pathChain orientedInterval) + inducedChain rightEdge 1 (pathChain orientedInterval) -
    inducedChain topEdge 1 (pathChain orientedInterval) - inducedChain leftEdge 1 (pathChain orientedInterval)

theorem squareLoop_cycle : ((singularComplex squareEdge).d 1 0).hom squareLoop = 0 := by
  have hp : boundaryOne unitInterval (pathChain orientedInterval) = pointChain 1 - pointChain 0 :=
    boundaryOne_pathChain orientedInterval
  have h : ∀ f : C(unitInterval, squareEdge), ((singularComplex squareEdge).d 1 0).hom
      (inducedChain f 1 (pathChain orientedInterval)) = pointChain (f 1) - pointChain (f 0) := by
    intro f
    rw [← inducedChain_boundary]
    show inducedChain f 0 (boundaryOne unitInterval (pathChain orientedInterval)) = _
    rw [hp, map_sub, inducedChain_pointChain, inducedChain_pointChain]
  simp only [squareLoop, map_add, map_sub, h]
  have e1 : bottomEdge 1 = rightEdge 0 := rfl
  have e2 : rightEdge 1 = topEdge 1 := rfl
  have e3 : topEdge 0 = leftEdge 1 := rfl
  have e4 : leftEdge 0 = bottomEdge 0 := rfl
  rw [e1, e2, e3, e4]
  abel

variable (T : Type) [TopologicalSpace T]

/-- `∂I² × T → I² × T`. -/
def squareEdgeProd : C(squareEdge × T, (unitInterval × unitInterval) × T) :=
  (⟨Subtype.val, continuous_subtype_val⟩ : C(squareEdge, unitInterval × unitInterval)).prodMap
    (ContinuousMap.id T)

/-- `∂I² × T → ∂(I² × T)`. -/
def squareEdgeInclusion : C(squareEdge × T, squareBoundary T) :=
  ⟨fun p => ⟨(p.1.1, p.2), p.1.2⟩, by fun_prop⟩

theorem inclusion_comp_squareEdgeInclusion :
    (inclusion (squareBoundary T)).comp (squareEdgeInclusion T) = squareEdgeProd T := rfl

omit [TopologicalSpace T] in
theorem inducedChain_comp_apply {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) (m : ℕ) (x : Chains X m) :
    inducedChain g m (inducedChain f m x) = inducedChain (g.comp f) m x := by
  rw [inducedChain_comp]; rfl

theorem crossProductEdge_push {X : Type} [TopologicalSpace X] (f : C(unitInterval, X)) (m : ℕ)
    (b : Chains T m) :
    inducedChain (f.prodMap (ContinuousMap.id T)) (m + 1)
      (SingularHomology.crossProductEdge unitInterval T m (pathChain orientedInterval) b) =
      SingularHomology.crossProductEdge X T m (inducedChain f 1 (pathChain orientedInterval)) b := by
  rw [SingularHomology.crossProductEdge_natural, inducedChain_id]; rfl

/-- `∂(I² × a) = (∂I²) × a`. -/
theorem squareProductChain_boundary (n : ℕ) (a : Chains T n)
    (ha : ((singularComplex T).d n (n - 1)).hom a = 0) :
    ((singularComplex ((unitInterval × unitInterval) × T)).d (n + 2) (n + 1)).hom (squareProductChain T n a) =
      inducedChain (squareEdgeProd T) (n + 1)
        (SingularHomology.crossProductEdge squareEdge T n squareLoop a) := by
  set R : C(unitInterval × (unitInterval × T), (unitInterval × unitInterval) × T) :=
    ⟨fun p => ((p.1, p.2.1), p.2.2), by fun_prop⟩ with hR
  have hc := intervalProductChain_boundary T n a ha
  have hp : boundaryOne unitInterval (pathChain orientedInterval) = pointChain 1 - pointChain 0 :=
    boundaryOne_pathChain orientedInterval
  have hsq : squareProductChain T n a = inducedChain R (n + 2)
      (intervalProductChain (unitInterval × T) (n + 1) (intervalProductChain T n a)) := rfl
  rw [hsq, ← inducedChain_boundary, intervalProductChain, SingularHomology.crossProductEdge_boundary]
  have hd : ((singularComplex unitInterval).d 1 0).hom (pathChain orientedInterval) = pointChain 1 - pointChain 0 := hp
  rw [hd, hc]
  simp only [map_sub, LinearMap.sub_apply, SingularHomology.crossProductZeroLeft_pointChain]
  -- the four edges
  have hins : ∀ (t : unitInterval) (f : C(unitInterval, squareEdge)), (∀ s, (f s).1 = (t, s)) →
      inducedChain R (n + 1) (inducedChain (SingularHomology.crossInsertLeft t) (n + 1)
        (intervalProductChain T n a)) =
        SingularHomology.crossProductEdge (unitInterval × unitInterval) T n
          (inducedChain (⟨Subtype.val, continuous_subtype_val⟩ : C(squareEdge, unitInterval × unitInterval)) 1
            (inducedChain f 1 (pathChain orientedInterval))) a := by
    intro t f hf
    rw [inducedChain_comp_apply]
    have : R.comp (SingularHomology.crossInsertLeft t) =
        ((⟨Subtype.val, continuous_subtype_val⟩ : C(squareEdge, unitInterval × unitInterval)).comp f).prodMap
          (ContinuousMap.id T) := by
      ext x <;> simp [hR, SingularHomology.crossInsertLeft, hf]
    rw [this, intervalProductChain, crossProductEdge_push, inducedChain_comp_apply]
  have hend : ∀ (t : unitInterval) (f : C(unitInterval, squareEdge)), (∀ s, (f s).1 = (s, t)) →
      inducedChain R (n + 1) (SingularHomology.crossProductEdge unitInterval (unitInterval × T) n
        (pathChain orientedInterval) (inducedChain (intervalEnd T t) n a)) =
        SingularHomology.crossProductEdge (unitInterval × unitInterval) T n
          (inducedChain (⟨Subtype.val, continuous_subtype_val⟩ : C(squareEdge, unitInterval × unitInterval)) 1
            (inducedChain f 1 (pathChain orientedInterval))) a := by
    intro t f hf
    have h1 : SingularHomology.crossProductEdge unitInterval (unitInterval × T) n (pathChain orientedInterval)
        (inducedChain (intervalEnd T t) n a) =
        inducedChain ((ContinuousMap.id unitInterval).prodMap (intervalEnd T t)) (n + 1)
          (SingularHomology.crossProductEdge unitInterval T n (pathChain orientedInterval) a) := by
      rw [SingularHomology.crossProductEdge_natural, inducedChain_id]; rfl
    rw [h1, inducedChain_comp_apply]
    have : R.comp ((ContinuousMap.id unitInterval).prodMap (intervalEnd T t)) =
        ((⟨Subtype.val, continuous_subtype_val⟩ : C(squareEdge, unitInterval × unitInterval)).comp f).prodMap
          (ContinuousMap.id T) := by
      ext x <;> simp [hR, intervalEnd, hf]
    rw [this, crossProductEdge_push, inducedChain_comp_apply]
  rw [hins 1 rightEdge (fun _ => rfl), hins 0 leftEdge (fun _ => rfl),
    hend 1 topEdge (fun _ => rfl), hend 0 bottomEdge (fun _ => rfl)]
  rw [squareEdgeProd, SingularHomology.crossProductEdge_natural, inducedChain_id, LinearMap.id_apply]
  simp only [squareLoop, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  abel

end SquareGenerator

/-! ### The class of the boundary loop -/

section LoopClass

open PeriodTorusHigherHomology

theorem pathChain_congr {X : Type} [TopologicalSpace X] {x y x' y' : X} {p : Path x y} {q : Path x' y'}
    (h : ∀ t, p t = q t) : pathChain p = pathChain q := by
  simp only [pathChain, pathSimplex]
  congr 1
  ext t
  exact h _

/-- The affine path from `a` to `b` in `ℝ`. -/
def linPath (a b : ℝ) : Path a b where
  toFun t := a + t.1 * (b - a)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- Its image in the circle `ℝ/ℤ`. -/
def circPath (a b : ℝ) : Path ((a : ℝ) : SingularHomology.CircleTopology.Circle) ((b : ℝ) : SingularHomology.CircleTopology.Circle) :=
  (linPath a b).map (AddCircle.continuous_mk' (1 : ℝ))

theorem circPath_apply (a b : ℝ) (t : unitInterval) : circPath a b t = ((a + t.1 * (b - a) : ℝ) : SingularHomology.CircleTopology.Circle) := rfl

theorem pathClass_circPath_symm (a b : ℝ) : pathClass (circPath a b) = -pathClass (circPath b a) := by
  rw [← pathClass_symm]
  show chainClass _ (pathChain _) = chainClass _ (pathChain _)
  congr 1
  apply pathChain_congr
  intro t
  show ((a + t.1 * (b - a) : ℝ) : SingularHomology.CircleTopology.Circle) = ((b + (unitInterval.symm t).1 * (a - b) : ℝ) : SingularHomology.CircleTopology.Circle)
  rw [unitInterval.coe_symm_eq]
  congr 1; ring

theorem pathClass_circPath_trans (a b c : ℝ) :
    pathClass (circPath a b) + pathClass (circPath b c) = pathClass (circPath a c) := by
  rw [← pathClass_trans]
  have h : ((linPath a b).trans (linPath b c)).Homotopic (linPath a c) :=
    SimplyConnectedSpace.paths_homotopic _ _
  have h' := h.map ⟨_, AddCircle.continuous_mk' (1 : ℝ)⟩
  rw [Path.map_trans] at h'
  exact pathClass_homotopic h'

theorem pathChain_orientedInterval_map {X : Type} [TopologicalSpace X] (f : C(unitInterval, X)) :
    inducedChain f 1 (pathChain orientedInterval) = pathChain (orientedInterval.map f.continuous) :=
  inducedChain_pathChain f orientedInterval

/-- The perimeter angle of the boundary loop is the positive loop of the circle. -/
theorem squareLoop_chainClass :
    chainClass SingularHomology.CircleTopology.Circle (inducedChain (perimeterHomeo : C(squareEdge, SingularHomology.CircleTopology.Circle)) 1 squareLoop) =
      pathClass CirclePaths.positiveLoop := by
  simp only [squareLoop, map_add, map_sub, inducedChain_comp_apply]
  simp only [pathChain_orientedInterval_map]
  have hb : pathChain (orientedInterval.map ((perimeterHomeo : C(squareEdge, SingularHomology.CircleTopology.Circle)).comp bottomEdge).continuous) =
      pathChain (circPath 0 (1 / 4)) := pathChain_congr fun t => by
    show ((perimeter (t, 0) : ℝ) : SingularHomology.CircleTopology.Circle) = _
    rw [circPath_apply, perimeter]; dsimp only
    rw [Set.Icc.coe_zero, if_pos t.2.1]; congr 1; ring
  have hr : pathChain (orientedInterval.map ((perimeterHomeo : C(squareEdge, SingularHomology.CircleTopology.Circle)).comp rightEdge).continuous) =
      pathChain (circPath (1 / 4) (1 / 2)) := pathChain_congr fun t => by
    show ((perimeter (1, t) : ℝ) : SingularHomology.CircleTopology.Circle) = _
    rw [circPath_apply, perimeter]; dsimp only
    rw [Set.Icc.coe_one, if_pos t.2.2]; congr 1; ring
  have ht : pathChain (orientedInterval.map ((perimeterHomeo : C(squareEdge, SingularHomology.CircleTopology.Circle)).comp topEdge).continuous) =
      pathChain (circPath (3 / 4) (1 / 2)) := pathChain_congr fun t => by
    show ((perimeter (t, 1) : ℝ) : SingularHomology.CircleTopology.Circle) = _
    rw [circPath_apply]
    have h1 := t.2.2
    congr 1
    unfold perimeter
    split_ifs with h
    · simp only [Set.Icc.coe_one] at h ⊢
      have : t.1 = 1 := le_antisymm h1 h
      show (t.1 + 1) / 4 = 3 / 4 + t.1 * (1 / 2 - 3 / 4)
      rw [this]; norm_num
    · show 1 - (t.1 + 1) / 4 = 3 / 4 + t.1 * (1 / 2 - 3 / 4); ring
  have hl : pathChain (orientedInterval.map ((perimeterHomeo : C(squareEdge, SingularHomology.CircleTopology.Circle)).comp leftEdge).continuous) =
      pathChain (circPath 1 (3 / 4)) := pathChain_congr fun t => by
    show ((perimeter (0, t) : ℝ) : SingularHomology.CircleTopology.Circle) = _
    rw [circPath_apply]
    unfold perimeter
    split_ifs with h
    · simp only [Set.Icc.coe_zero] at h ⊢
      have : t.1 = 0 := le_antisymm h t.2.1
      show ((((0 : ℝ) + t.1) / 4 : ℝ) : SingularHomology.CircleTopology.Circle) = ((1 + t.1 * (3 / 4 - 1) : ℝ) : SingularHomology.CircleTopology.Circle)
      rw [this, show ((0 : ℝ) + 0) / 4 = 0 by norm_num, show (1 : ℝ) + 0 * (3 / 4 - 1) = 1 by norm_num,
        AddCircle.coe_period, AddCircle.coe_zero]
    · congr 1; show 1 - (0 + t.1) / 4 = 1 + t.1 * (3 / 4 - 1); ring
  rw [hb, hr, ht, hl]
  show pathClass (circPath 0 (1 / 4)) + pathClass (circPath (1 / 4) (1 / 2)) -
    pathClass (circPath (3 / 4) (1 / 2)) - pathClass (circPath 1 (3 / 4)) = _
  rw [sub_eq_add_neg, sub_eq_add_neg, ← pathClass_circPath_symm, ← pathClass_circPath_symm,
    pathClass_circPath_trans, pathClass_circPath_trans, pathClass_circPath_trans]
  show chainClass _ (pathChain _) = chainClass _ (pathChain _)
  congr 1
  apply pathChain_congr
  intro t
  rw [circPath_apply, CirclePaths.positiveLoop_apply]
  congr 1; ring

end LoopClass

/-- The boundary loop as a cycle. -/
def squareLoopCycle : ModuleHomology.Cycle (singularComplex squareEdge) 1 :=
  ModuleHomology.mkCycle _ 1 squareLoop squareLoop_cycle

theorem squareLoop_class :
    ModuleHomology.cycleClass (singularComplex SingularHomology.CircleTopology.Circle) 1
      (ModuleHomology.mapCycles (singularChainMap (perimeterHomeo : C(squareEdge, SingularHomology.CircleTopology.Circle))) 1 squareLoopCycle) =
      loopHomologyClass PeriodTorusHigherHomology.CirclePaths.positiveLoop := by
  apply homologyToChainClass_injective SingularHomology.CircleTopology.Circle
  rw [homologyToChainClass_loopHomologyClass, ← squareLoop_chainClass]
  have h := homologyToChainClass_cycleClass SingularHomology.CircleTopology.Circle
    (ModuleHomology.mapCycles (singularChainMap (perimeterHomeo : C(squareEdge, SingularHomology.CircleTopology.Circle))) 1 squareLoopCycle)
  exact h.trans (congrArg _ (ModuleHomology.mapCycles_val _ 1 squareLoopCycle))

theorem mapCycles_crossProductCycles {X X' Y : Type} [TopologicalSpace X] [TopologicalSpace X']
    [TopologicalSpace Y] (f : C(X, X')) (n : ℕ) (c : ModuleHomology.Cycle (singularComplex X) 1)
    (b : ModuleHomology.Cycle (singularComplex Y) n) :
    ModuleHomology.mapCycles (singularChainMap (f.prodMap (ContinuousMap.id Y))) (n + 1)
      (SingularHomology.crossProductCycles X Y n c b) =
      SingularHomology.crossProductCycles X' Y n (ModuleHomology.mapCycles (singularChainMap f) 1 c) b := by
  apply Subtype.ext
  rw [ModuleHomology.mapCycles_val]
  show inducedChain _ (n + 1) (SingularHomology.crossProductEdge X Y n c.1 b.1) =
    SingularHomology.crossProductEdge X' Y n (ModuleHomology.mapCycles (singularChainMap f) 1 c).1 b.1
  rw [SingularHomology.crossProductEdge_natural, inducedChain_id, ModuleHomology.mapCycles_val]
  rfl

theorem squareRelative_generator (T : Type) [TopologicalSpace T] [CompactSpace T] [T2Space T] (n : ℕ)
  (a : SingularMayerVietoris.ModuleHomology.Cycle (SingularChains.singularComplex T) n) :
  ∃ ha, squareRelativeEquiv T n (relativeClass (squareBoundary T) (n+2) (squareProductChain T n a.1) ha) =
    SingularMayerVietoris.ModuleHomology.cycleClass (SingularChains.singularComplex T) n a := by
  have hcyc := ModuleHomology.cycle_condition _ n a
  have hb := squareProductChain_boundary T n a.1 hcyc
  let cr := SingularHomology.crossProductCycles squareEdge T n squareLoopCycle a
  let z₁ := ModuleHomology.mapCycles (singularChainMap (squareEdgeInclusion T)) (n + 1) cr
  have hz₁ : ((singularChainMap (inclusion (squareBoundary T))).f (n + 1)).hom z₁.1 =
      ((singularComplex ((unitInterval × unitInterval) × T)).d (n + 2) (n + 1)).hom
        (squareProductChain T n a.1) := by
    rw [hb]
    show inducedChain _ (n + 1) (ModuleHomology.mapCycles _ (n + 1) cr).1 = _
    rw [ModuleHomology.mapCycles_val]
    show inducedChain _ (n + 1) (inducedChain _ (n + 1) (SingularHomology.crossProductEdge squareEdge T n squareLoop a.1)) = _
    rw [inducedChain_comp_apply, inclusion_comp_squareEdgeInclusion]
  have ha := relative_cycle_of_boundary (squareBoundary T) (n + 1) _ _ hz₁
  refine ⟨ha, ?_⟩
  have hδ := SingularHomology.connectingMap_cycleClass (relativeSequence_shortExact (squareBoundary T)) (n + 1)
    (ModuleHomology.mkCycle (RelativeComplex (squareBoundary T)) (n + 2) _ ha)
    (squareProductChain T n a.1) rfl z₁ hz₁
  show (squareBoundarySplit T n (connectingMap (relativeSequence_shortExact (squareBoundary T)) (n + 1)
    (ModuleHomology.cycleClass _ (n + 2) _))).2 = _
  rw [hδ]
  show (SingularHomology.circleProductHomologyEquiv T n
    (Hmap (squareBoundaryHomeo T : C(squareBoundary T, SingularHomology.CircleTopology.Circle × T)) (n + 1)
      (ModuleHomology.cycleClass (singularComplex (squareBoundary T)) (n + 1) z₁))).2 = _
  rw [← ModuleHomology.homologyMap_cycleClass]
  show (SingularHomology.circleProductHomologyEquiv T n
    (Hmap (squareBoundaryHomeo T : C(squareBoundary T, SingularHomology.CircleTopology.Circle × T)) (n + 1)
      (Hmap (squareEdgeInclusion T) (n + 1) (ModuleHomology.cycleClass _ (n + 1) cr)))).2 = _
  rw [← LinearMap.comp_apply, ← SingularHomology.singularHomologyMap_comp]
  have hcomp : (squareBoundaryHomeo T : C(squareBoundary T, SingularHomology.CircleTopology.Circle × T)).comp (squareEdgeInclusion T) =
      (perimeterHomeo : C(squareEdge, SingularHomology.CircleTopology.Circle)).prodMap (ContinuousMap.id T) := rfl
  rw [hcomp]
  show (SingularHomology.circleProductHomologyEquiv T n
    ((HomologicalComplex.homologyMap (singularChainMap ((perimeterHomeo : C(squareEdge, SingularHomology.CircleTopology.Circle)).prodMap
      (ContinuousMap.id T))) (n + 1)).hom (ModuleHomology.cycleClass _ (n + 1) cr))).2 = _
  rw [ModuleHomology.homologyMap_cycleClass, mapCycles_crossProductCycles,
    ← SingularHomology.crossProductHomology_cycleClass, squareLoop_class]
  show (SingularHomology.circleProductHomologyEquiv T n
    (PeriodTorusHigherHomology.positiveCircleCross T n (ModuleHomology.cycleClass _ n a))).2 = _
  rw [PeriodTorusHigherHomology.circleProductHomologyEquiv_positiveCircleCross]

theorem squareProductChain_natural {T T' : Type} [TopologicalSpace T] [TopologicalSpace T'] (f : C(T, T'))
    (n : ℕ) (a : Chains T n) :
    inducedChain ((ContinuousMap.id (unitInterval × unitInterval)).prodMap f) (n + 2) (squareProductChain T n a) =
      squareProductChain T' n (inducedChain f n a) := by
  simp only [squareProductChain, intervalProductChain, LinearMap.comp_apply, inducedChain_comp_apply]
  have h1 : ((ContinuousMap.id (unitInterval × unitInterval)).prodMap f).comp
      (⟨fun p : unitInterval × (unitInterval × T) => ((p.1, p.2.1), p.2.2), by fun_prop⟩ :
        C(unitInterval × (unitInterval × T), (unitInterval × unitInterval) × T)) =
      (⟨fun p : unitInterval × (unitInterval × T') => ((p.1, p.2.1), p.2.2), by fun_prop⟩ :
        C(unitInterval × (unitInterval × T'), (unitInterval × unitInterval) × T')).comp
      ((ContinuousMap.id unitInterval).prodMap ((ContinuousMap.id unitInterval).prodMap f)) := rfl
  rw [h1, ← inducedChain_comp_apply, SingularHomology.crossProductEdge_natural, inducedChain_id,
    SingularHomology.crossProductEdge_natural, inducedChain_id]
  rfl

theorem squareRelative_natural {T T' : Type} [TopologicalSpace T] [TopologicalSpace T']
  [CompactSpace T] [CompactSpace T'] [T2Space T] [T2Space T'] (f : C(T,T')) (n : ℕ) (a : HR (squareBoundary T) (n+2)) :
  squareRelativeEquiv T' n (relativeMap ((ContinuousMap.id (unitInterval × unitInterval)).prodMap f)
    (squareBoundary T) (squareBoundary T') (fun _ hx => hx) (n+2) a) = Hmap f n (squareRelativeEquiv T n a) := by
  obtain ⟨z, hz⟩ := ModuleHomology.cycleClass_surjective _ n (squareRelativeEquiv T n a)
  obtain ⟨ha, hga⟩ := squareRelative_generator T n z
  have hae : a = relativeClass (squareBoundary T) (n+2) (squareProductChain T n z.1) ha :=
    (squareRelativeEquiv T n).injective (hga.trans hz).symm
  subst hae
  obtain ⟨hc', hrel⟩ := relativeMap_relativeClass ((ContinuousMap.id (unitInterval × unitInterval)).prodMap f)
    (squareBoundary T) (squareBoundary T') (fun _ hx => hx) (n + 2) _ ha
  rw [hrel, hga]
  let z' := ModuleHomology.mapCycles (singularChainMap f) n z
  have hchain : inducedChain ((ContinuousMap.id (unitInterval × unitInterval)).prodMap f) (n + 2)
      (squareProductChain T n z.1) = squareProductChain T' n z'.1 := by
    rw [ModuleHomology.mapCycles_val, squareProductChain_natural]
  obtain ⟨ha', hg'⟩ := squareRelative_generator T' n z'
  rw [relativeClass_congr _ _ hchain hc' ha', hg']
  exact (ModuleHomology.homologyMap_cycleClass _ n z).symm

def suspensionCollapsed {X : Type} [TopologicalSpace X] (x₀ : X) : Set (unitInterval × X) :=
  {p | p.1=0 ∨ p.1=1 ∨ p.2=x₀}
abbrev ReducedSuspension {X : Type} [TopologicalSpace X] (x₀ : X) := QuotientPair (suspensionCollapsed x₀)

section SquareSuspension

variable (T : Type) [TopologicalSpace T] [CompactSpace T] [T2Space T] [Nonempty T]

/-- `I² × T → I × (I × T)/(∂I × T)`. -/
def squareSuspensionMap : C((unitInterval × unitInterval) × T, unitInterval × IntervalQuotient T) :=
  ⟨fun p => (p.1.1, quotientProjection (intervalBoundary T) (p.1.2, p.2)), by
    refine continuous_fst.comp continuous_fst |>.prodMk ((quotientProjection _).continuous.comp ?_)
    fun_prop⟩

omit [CompactSpace T] [T2Space T] in
theorem squareSuspensionMap_preimage :
    squareSuspensionMap T ⁻¹' suspensionCollapsed (intervalBasepoint T) = squareBoundary T := by
  have hne : (intervalBoundary T).Nonempty := ⟨(0, Classical.choice inferInstance), Or.inl rfl⟩
  ext ⟨⟨s, t⟩, x⟩
  show (s = 0 ∨ s = 1 ∨ quotientProjection (intervalBoundary T) (t, x) = intervalBasepoint T) ↔
    (s = 0 ∨ s = 1 ∨ t = 0 ∨ t = 1)
  rw [show intervalBasepoint T = quotientPoint (intervalBoundary T) hne from rfl,
    quotientProjection_eq_point_iff]
  rfl

theorem isClosed_suspensionCollapsed : IsClosed (suspensionCollapsed (intervalBasepoint T)) := by
  have : suspensionCollapsed (intervalBasepoint T) =
      Prod.fst ⁻¹' {0} ∪ Prod.fst ⁻¹' {1} ∪ Prod.snd ⁻¹' {intervalBasepoint T} := by
    ext p; simp [suspensionCollapsed, or_assoc]
  rw [this]
  exact ((isClosed_singleton.preimage continuous_fst).union (isClosed_singleton.preimage continuous_fst)).union
    (isClosed_singleton.preimage continuous_snd)

end SquareSuspension

def squareSuspensionHomeo (T : Type) [TopologicalSpace T] [CompactSpace T] [T2Space T] [Nonempty T] :
  QuotientPair (squareBoundary T) ≃ₜ ReducedSuspension (intervalBasepoint T) :=
  quotientPairHomeo (squareSuspensionMap T) _ _ (isClosed_suspensionCollapsed T) (squareSuspensionMap_preimage T)
    (fun w => by
      obtain ⟨y, hy⟩ := quotientProjection_surjective w.2
      exact ⟨((w.1, y.1), y.2), Prod.ext rfl hy⟩)
    (fun p q e => by
      have e1 : p.1.1 = q.1.1 := by have := congrArg Prod.fst e; exact this
      have e2 : quotientProjection (intervalBoundary T) (p.1.2, p.2) =
          quotientProjection (intervalBoundary T) (q.1.2, q.2) := congrArg Prod.snd e
      rcases (quotientProjection_eq_iff _ _).mp e2 with h | ⟨h, -⟩
      · have h1 : p.1.2 = q.1.2 := by have := congrArg Prod.fst h; exact this
        have h2 : p.2 = q.2 := by have := congrArg Prod.snd h; exact this
        exact Or.inl (Prod.ext (Prod.ext e1 h1) h2)
      · right
        have hne : (intervalBoundary T).Nonempty := ⟨(0, Classical.choice inferInstance), Or.inl rfl⟩
        exact Or.inr (Or.inr (quotientProjection_eq_point hne h)))

theorem squareSuspensionHomeo_mk (T : Type) [TopologicalSpace T] [CompactSpace T] [T2Space T] [Nonempty T]
  (s t : unitInterval) (x : T) : squareSuspensionHomeo T (Quotient.mk _ ((s,t),x)) = Quotient.mk _ (s,Quotient.mk _ (t,x)) := rfl

/-! ### The square collar -/

section SquareCollar

/-- The gauge `max(|2s - 1|, |2t - 1|)` of the square. -/
def sqGauge (p : unitInterval × unitInterval) : ℝ := max |2 * p.1.1 - 1| |2 * p.2.1 - 1|

theorem sqGauge_le_one (p : unitInterval × unitInterval) : sqGauge p ≤ 1 := by
  have := p.1.2.1; have := p.1.2.2; have := p.2.2.1; have := p.2.2.2
  exact max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)

theorem abs_two_mul_sub_one_eq_one {s : unitInterval} : |2 * s.1 - 1| = 1 ↔ s = 0 ∨ s = 1 := by
  have h0 := s.2.1; have h1 := s.2.2
  constructor
  · intro h
    rcases abs_eq zero_le_one |>.mp h with h | h
    · right; apply Subtype.ext; show s.1 = 1; linarith
    · left; apply Subtype.ext; show s.1 = 0; linarith
  · rintro (rfl | rfl) <;> norm_num

theorem mem_squareEdge_iff (p : unitInterval × unitInterval) : p ∈ squareEdge ↔ sqGauge p = 1 := by
  have h1 : |2 * p.1.1 - 1| ≤ 1 := le_trans (le_max_left _ _) (sqGauge_le_one p)
  have h2 : |2 * p.2.1 - 1| ≤ 1 := le_trans (le_max_right _ _) (sqGauge_le_one p)
  show (p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1) ↔ _
  rw [← or_assoc, ← abs_two_mul_sub_one_eq_one, ← abs_two_mul_sub_one_eq_one, sqGauge]
  constructor
  · rintro (h | h)
    · refine le_antisymm (sqGauge_le_one p) ?_
      calc (1 : ℝ) = |2 * p.1.1 - 1| := h.symm
        _ ≤ _ := le_max_left _ _
    · refine le_antisymm (sqGauge_le_one p) ?_
      calc (1 : ℝ) = |2 * p.2.1 - 1| := h.symm
        _ ≤ _ := le_max_right _ _
  · intro h
    rcases le_total |2 * p.1.1 - 1| |2 * p.2.1 - 1| with hm | hm
    · right; rwa [max_eq_right hm] at h
    · left; rwa [max_eq_left hm] at h

/-- The radial collar `{gauge > 1/2}` of the boundary of the square. -/
def sqCollarSet : Set (unitInterval × unitInterval) := {p | 1 / 2 < sqGauge p}

/-- Radial scaling about the centre. -/
def sqScale (l : ℝ) (s : unitInterval) : unitInterval := Set.projIcc 0 1 zero_le_one (1 / 2 + l * (s.1 - 1 / 2))

theorem sqScale_val {l : ℝ} {s : unitInterval} (hl : 0 ≤ l) (h : l * |2 * s.1 - 1| ≤ 1) :
    (sqScale l s).1 = 1 / 2 + l * (s.1 - 1 / 2) := by
  rw [sqScale, Set.coe_projIcc, clamp_eq_self]
  · have := abs_le.mp (show |l * (2 * s.1 - 1)| ≤ 1 by rw [abs_mul, abs_of_nonneg hl]; exact h)
    linarith [this.1]
  · have := abs_le.mp (show |l * (2 * s.1 - 1)| ≤ 1 by rw [abs_mul, abs_of_nonneg hl]; exact h)
    linarith [this.2]

/-- The factor `(1 - τ)/g + τ`. -/
def sqFactor (τ : unitInterval) (p : unitInterval × unitInterval) : ℝ := (1 - τ.1) / sqGauge p + τ.1

theorem sqFactor_nonneg (τ : unitInterval) (p : sqCollarSet) : 0 ≤ sqFactor τ p.1 := by
  have hg : 1 / 2 < sqGauge p.1 := p.2
  have := τ.2.1; have := τ.2.2
  unfold sqFactor
  have := div_nonneg (sub_nonneg.mpr τ.2.2) (by linarith : (0 : ℝ) ≤ sqGauge p.1)
  linarith

theorem sqFactor_mul (τ : unitInterval) (p : sqCollarSet) :
    sqFactor τ p.1 * sqGauge p.1 = (1 - τ.1) + τ.1 * sqGauge p.1 := by
  have hg : 1 / 2 < sqGauge p.1 := p.2
  unfold sqFactor
  field_simp

theorem sqFactor_bound (τ : unitInterval) (p : sqCollarSet) :
    sqFactor τ p.1 * |2 * p.1.1.1 - 1| ≤ 1 ∧ sqFactor τ p.1 * |2 * p.1.2.1 - 1| ≤ 1 := by
  have hl := sqFactor_nonneg τ p
  have hm := sqFactor_mul τ p
  have hg1 := sqGauge_le_one p.1
  have := τ.2.1; have := τ.2.2
  have hle : sqFactor τ p.1 * sqGauge p.1 ≤ 1 := by rw [hm]; nlinarith
  exact ⟨le_trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hl) hle,
    le_trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hl) hle⟩

theorem sqGauge_scale (τ : unitInterval) (p : sqCollarSet) :
    sqGauge (sqScale (sqFactor τ p.1) p.1.1, sqScale (sqFactor τ p.1) p.1.2) = (1 - τ.1) + τ.1 * sqGauge p.1 := by
  have hl := sqFactor_nonneg τ p
  obtain ⟨b1, b2⟩ := sqFactor_bound τ p
  rw [← sqFactor_mul, sqGauge]
  simp only
  rw [sqScale_val hl b1, sqScale_val hl b2]
  have e1 : 2 * (1 / 2 + sqFactor τ p.1 * (p.1.1.1 - 1 / 2)) - 1 = sqFactor τ p.1 * (2 * p.1.1.1 - 1) := by ring
  have e2 : 2 * (1 / 2 + sqFactor τ p.1 * (p.1.2.1 - 1 / 2)) - 1 = sqFactor τ p.1 * (2 * p.1.2.1 - 1) := by ring
  rw [e1, e2, abs_mul, abs_mul, abs_of_nonneg hl, sqGauge, mul_max_of_nonneg _ _ hl]

/-- The radial deformation of the collar onto the boundary. -/
def sqCollar (q : unitInterval × sqCollarSet) : sqCollarSet :=
  ⟨(sqScale (sqFactor q.1 q.2.1) q.2.1.1, sqScale (sqFactor q.1 q.2.1) q.2.1.2), by
    show 1 / 2 < sqGauge _
    rw [sqGauge_scale]
    have hg : 1 / 2 < sqGauge q.2.1 := q.2.2
    have hg1 := sqGauge_le_one q.2.1
    have := q.1.2.1; have := q.1.2.2
    nlinarith [mul_nonneg (sub_nonneg.mpr q.1.2.2) (sub_nonneg.mpr hg1)]⟩

theorem isCollar_square : IsCollar squareEdge sqCollarSet sqCollar := by
  have hgc : Continuous sqGauge := by unfold sqGauge; fun_prop
  have hpos : ∀ p : sqCollarSet, sqGauge p.1 ≠ 0 := fun p => by
    have : 1 / 2 < sqGauge p.1 := p.2; linarith
  refine ⟨isOpen_lt continuous_const hgc, fun p hp => ?_, ?_, fun u => ?_, fun u => ?_, fun t u hu => ?_⟩
  · show 1 / 2 < sqGauge p; rw [(mem_squareEdge_iff p).mp hp]; norm_num
  · have hf : Continuous fun q : unitInterval × sqCollarSet => sqFactor q.1 q.2.1 := by
      unfold sqFactor
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).div
        (hgc.comp (continuous_subtype_val.comp continuous_snd)) fun q => hpos q.2).add
        (continuous_subtype_val.comp continuous_fst)
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact continuous_projIcc.comp (continuous_const.add (hf.mul
        ((continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))).sub
          continuous_const)))
    · exact continuous_projIcc.comp (continuous_const.add (hf.mul
        ((continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))).sub
          continuous_const)))
  · have h1 : sqFactor 1 u.1 = 1 := by unfold sqFactor; simp
    apply Subtype.ext
    obtain ⟨b1, b2⟩ := sqFactor_bound 1 u
    rw [h1] at b1 b2
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · show (sqScale (sqFactor 1 u.1) u.1.1).1 = u.1.1.1
      rw [h1, sqScale_val zero_le_one b1]; ring
    · show (sqScale (sqFactor 1 u.1) u.1.2).1 = u.1.2.1
      rw [h1, sqScale_val zero_le_one b2]; ring
  · show (sqScale (sqFactor 0 u.1) u.1.1, sqScale (sqFactor 0 u.1) u.1.2) ∈ squareEdge
    rw [mem_squareEdge_iff]
    have := sqGauge_scale 0 u
    simp only [Set.Icc.coe_zero, sub_zero, zero_mul, add_zero] at this
    exact this
  · have hg : sqGauge u.1 = 1 := (mem_squareEdge_iff _).mp hu
    have h1 : sqFactor t u.1 = 1 := by unfold sqFactor; rw [hg]; ring
    obtain ⟨b1, b2⟩ := sqFactor_bound t u
    rw [h1] at b1 b2
    apply Subtype.ext
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · show (sqScale (sqFactor t u.1) u.1.1).1 = u.1.1.1
      rw [h1, sqScale_val zero_le_one b1]; ring
    · show (sqScale (sqFactor t u.1) u.1.2).1 = u.1.2.1
      rw [h1, sqScale_val zero_le_one b2]; ring

end SquareCollar

theorem squareBoundary_goodPair (T : Type) [TopologicalSpace T] [Nonempty T] : GoodPair (squareBoundary T) :=
  goodPair_of_collar (isClosed_squareEdge.preimage continuous_fst)
    ⟨((0, 0), Classical.choice inferInstance), Or.inl rfl⟩ (collar_prod T isCollar_square)

theorem squareSuspension_comparison (T : Type) [TopologicalSpace T] [CompactSpace T] [T2Space T] [Nonempty T] (n : ℕ) :
  ∃ e : RH (ReducedSuspension (intervalBasepoint T)) (n+2) ≃ₗ[ℤ] H T n,
    ∀ a : HR (squareBoundary T) (n+2),
      e (RHmap (squareSuspensionHomeo T : C(_, _)) (n+2)
        (goodPairReducedEquiv (squareBoundary T) (squareBoundary_goodPair T) (n+2) a)) = squareRelativeEquiv T n a := by
  let Ψ := LinearEquiv.ofBijective _ (RHmap_bijective_of_homeomorph (squareSuspensionHomeo T : C(_, _))
    (squareSuspensionHomeo T) (fun _ => rfl) (n + 2))
  refine ⟨Ψ.symm.trans ((goodPairReducedEquiv (squareBoundary T) (squareBoundary_goodPair T) (n+2)).symm.trans
    (squareRelativeEquiv T n)), fun a => ?_⟩
  simp only [LinearEquiv.trans_apply]
  rw [show (RHmap (squareSuspensionHomeo T : C(_, _)) (n+2)
      (goodPairReducedEquiv (squareBoundary T) (squareBoundary_goodPair T) (n+2) a)) =
      Ψ (goodPairReducedEquiv (squareBoundary T) (squareBoundary_goodPair T) (n+2) a) from rfl,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

end Geometry.Toric.A2
