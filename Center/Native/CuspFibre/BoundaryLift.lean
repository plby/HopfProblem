/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Toric.A2.Collapse
import Center.Native.CuspFibre.PositiveGeometry

/-!
# The boundary lift of the positive boundary

On the translate of the hexagonal cell indexed by `n ∈ ℤ²` the boundary lift is
`b̃(z) = deck_{-B₀n} h(G(z - n))`, `h` the inverse of the normalized hexagon homeomorphism. On
overlapping cells the two expressions agree by the opposite-side identification, so the closed-set
pasting lemma gives a continuous lift `ℝ² → P̃` with values in the central fibre, equivariant for
the deck displacement `β ↦ -B₀β`. It descends to a homeomorphism `b : T_B ≃ B⁺` of the base torus
with the positive boundary, and the collapse is `c(z,y) = y · b(z)`.
-/

noncomputable section
set_option autoImplicit false
open Set Topology CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2
open _root_.Geometry.Toric.A2

/-- The value of the boundary lift on the cell of `n`. -/
private def liftValue [ModelHypotheses] (z : Fin 2 → ℝ) (n : L) (hn : z ∈ boundaryCell n) : Y :=
  deck (-(B0 *ᵥ n)) (inwardHexagonInverse ⟨inwardHexLinear (z-fun i => (n i:ℝ)),hn⟩).val.val

/-- On two overlapping cells the values of the boundary lift agree. -/
private theorem liftValue_eq [ModelHypotheses] (z : Fin 2 → ℝ) (n m : L)
    (hn : z ∈ boundaryCell n) (hm : z ∈ boundaryCell m) : liftValue z n hn = liftValue z m hm := by
  have h := hexInv_deck ⟨inwardHexLinear (z-fun i => (m i:ℝ)),hm⟩
    ⟨inwardHexLinear (z-fun i => (n i:ℝ)),hn⟩ (m - n) (by
      ext <;> simp [inwardHexLinear] <;> ring)
  unfold liftValue
  rw [h, deck_deck]
  congr 1
  rw [Matrix.mulVec_sub]
  abel_nf

/-- The boundary lift as a map to the toric threefold. -/
private def boundaryLiftY [ModelHypotheses] (z : Fin 2 → ℝ) : Y :=
  liftValue z (boundaryCell_cover z).choose (boundaryCell_cover z).choose_spec

private theorem boundaryLiftY_eq [ModelHypotheses] (z : Fin 2 → ℝ) (n : L)
    (hn : z ∈ boundaryCell n) : boundaryLiftY z = liftValue z n hn :=
  liftValue_eq _ _ _ _ _

private theorem continuous_boundaryLiftY [ModelHypotheses] : Continuous boundaryLiftY := by
  refine boundaryCell_locallyFinite.continuous ?_ boundaryCell_closed fun n => ?_
  · exact eq_univ_of_forall fun z => mem_iUnion.mpr (boundaryCell_cover z)
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (boundaryCell n).domRestrict boundaryLiftY = fun z : boundaryCell n =>
        liftValue z.1 n z.2 := by
      funext z
      exact boundaryLiftY_eq z.1 n z.2
    rw [this]
    refine (deck _).continuous.comp (continuous_subtype_val.comp (continuous_subtype_val.comp
      (inwardHexagonHomeo.symm.continuous.comp (Continuous.subtype_mk ?_ _))))
    exact (Continuous.prodMk (by fun_prop) (by fun_prop) : Continuous fun z : Fin 2 → ℝ =>
      inwardHexLinear z).comp (continuous_subtype_val.sub continuous_const)

private theorem liftValue_spec [ModelHypotheses] (z : Fin 2 → ℝ) (n : L)
    (hn : z ∈ boundaryCell n) :
    height (liftValue z n hn) = 0 ∧ ∃ (σ : Tri) (x : C3), (∀ i, (x i).im=0 ∧ 0≤(x i).re) ∧
      liftValue z n hn = chart σ x := by
  set h := inwardHexagonInverse ⟨inwardHexLinear (z-fun i => (n i:ℝ)),hn⟩
  refine ⟨by unfold liftValue; rw [height_deck_apply]; exact height_S h.1, ?_⟩
  obtain ⟨σ, x, hx, hxs⟩ := h.2
  refine ⟨shift (-(B0 *ᵥ n)) σ, x, hx, ?_⟩
  show deck _ h.1.1 = _
  rw [← hxs, deck_chart]

/-- The boundary lift `ℝ² → P̃`: on the cell of `n` it is `deck_{-B₀n} h(G(z - n))`. -/
def boundaryLift [ModelHypotheses] : C((Fin 2 → ℝ),PositiveCover) :=
  ⟨fun z => ⟨⟨boundaryLiftY z, by
      rw [boundaryLiftY, (liftValue_spec _ _ _).1, norm_zero]; exact one_pos⟩,
    (positiveCover_iff_chart _).mpr (liftValue_spec _ _ _).2⟩,
    Continuous.subtype_mk (Continuous.subtype_mk continuous_boundaryLiftY _) _⟩

/-- On the cell of `n` the boundary lift is `deck_{-B₀n} h(G(z - n))`. -/
theorem boundaryLift_cell [ModelHypotheses] (z : Fin 2 → ℝ) (n : L) (hn : z∈boundaryCell n) :
    (boundaryLift z).val.val=deck (-(B0 *ᵥ n)) (inwardHexagonInverse ⟨inwardHexLinear (z-fun i => (n i:ℝ)),hn⟩).val.val :=
  boundaryLiftY_eq z n hn

/-- An integral shift `β` of the base point moves the boundary lift by `deck_{-B₀β}`. -/
theorem boundaryLift_deck [ModelHypotheses] (z : Fin 2 → ℝ) (β : L) :
    (boundaryLift (z+fun i => (β i:ℝ))).val.val=deck (-(B0 *ᵥ β)) (boundaryLift z).val.val := by
  obtain ⟨n, hn⟩ := boundaryCell_cover z
  have e : inwardHexLinear ((z+fun i => (β i:ℝ)) - fun i => ((n + β) i : ℝ)) =
      inwardHexLinear (z-fun i => (n i:ℝ)) := by
    congr 1; funext i; simp only [Pi.sub_apply, Pi.add_apply, Int.cast_add]; ring
  have hn' : (z+fun i => (β i:ℝ)) ∈ boundaryCell (n + β) := by
    show inwardHexLinear _ ∈ inwardHexagonRegion
    rw [e]; exact hn
  rw [boundaryLift_cell _ _ hn', boundaryLift_cell _ _ hn, deck_deck]
  have e' : (⟨_, hn'⟩ : inwardHexagonRegion) = ⟨_, hn⟩ := Subtype.ext e
  rw [e', Matrix.mulVec_add, neg_add, add_comm]

/-- The boundary lift takes values in the central fibre. -/
theorem boundaryLift_height [ModelHypotheses] (z : Fin 2 → ℝ) :
    height (boundaryLift z).val.val=0 :=
  (liftValue_spec _ _ _).1

/-- A positive point of the divisor has positive class in the cap. -/
private theorem normalization_mem_positiveCap [ModelHypotheses] (h : Hexagon) :
    (normalization h.1).val ∈ positiveCap := by
  rw [normalization_val]
  obtain ⟨σ, x, hx, hxs⟩ := h.2
  exact (positiveCover_iff_chart _).mpr ⟨σ, x, hx, hxs.symm⟩

/-- The collapse at `(z̃, y)` in terms of the cell of `z̃`. -/
private theorem collapse_cell [ModelHypotheses] (z : Fin 2 → ℝ) (y : Tf) (n : L)
    (hn : z ∈ boundaryCell n) :
    collapse (productF (PeriodTorusHigherHomology.coordinateProjection 2 z, y)) =
      normalization (polarSurface (inwardHexagonInverse ⟨inwardHexLinear (z-fun i => (n i:ℝ)),hn⟩, y)) := by
  rw [collapse_productF, collapseProd_eq z y n hn]
  rfl

/-- The collapse on the base torus at angle zero has positive values of depth zero. -/
private theorem baseCollapse_spec [ModelHypotheses] (z : TB) :
    (collapse (productF (z,0))).val ∈ positiveCap := by
  obtain ⟨z, rfl⟩ := PeriodTorusHigherHomology.coordinateProjection_surjective 2 z
  obtain ⟨n, hn⟩ := boundaryCell_cover z
  rw [collapse_cell z 0 n hn, polarSurface_zero]
  exact normalization_mem_positiveCap _

/-- The positive boundary point `b(z)` of the base point `z`. -/
private def baseBoundary [ModelHypotheses] (z : TB) : {p : Positive // positiveDepth p=0} :=
  ⟨⟨(collapse (productF (z,0))).val, baseCollapse_spec z⟩, by
    show (q (collapse (productF (z,0))).val).re = 0
    rw [(collapse (productF (z,0))).2, Complex.zero_re]⟩

private theorem continuous_baseBoundary [ModelHypotheses] : Continuous baseBoundary :=
  Continuous.subtype_mk (Continuous.subtype_mk (continuous_subtype_val.comp
    (collapse.continuous.comp (productF.continuous.comp
      (continuous_id.prodMk continuous_const)))) _) _

private theorem baseBoundary_injective [ModelHypotheses] : Function.Injective baseBoundary := by
  intro z z' e
  have e' : collapse (productF (z,0)) = collapse (productF (z',0)) :=
    Subtype.ext (congrArg (fun p : {p : Positive // positiveDepth p=0} => p.val.val) e)
  rw [← collapse_strata.2.2.1 z 0, e', collapse_strata.2.2.1]

private theorem baseBoundary_surjective [ModelHypotheses] : Function.Surjective baseBoundary := by
  rintro ⟨⟨p, σ, x, hx, hpos, rfl⟩, hp⟩
  -- the central point has a vanishing coordinate
  have hq : height (chart σ x) = 0 := by
    have hn := positiveDepth_norm ⟨capMk ⟨chart σ x, hx⟩, σ, x, hx, hpos, rfl⟩
    rw [hp, norm_eq_zero] at hn
    exact hn
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp (show ∏ i, x i = 0 from hq)
  have hv : ray σ i ∈ zeroRaySet (⟨chart σ x, hx⟩ : Tube).1 := ⟨i, hi, rfl⟩
  set s := fibrePoint ⟨chart σ x, hx⟩ (ray σ i) hv
  have hs : s ∈ positiveSurface :=
    ⟨shift (rayShift (ray σ i)) σ, x, hpos, by show _ = deck _ (chart σ x); rw [deck_chart]⟩
  refine ⟨baseHexagon ⟨s, hs⟩, Subtype.ext (Subtype.ext ?_)⟩
  show (collapse (productF (baseHexagon ⟨s, hs⟩,0))).val = capMk ⟨chart σ x, hx⟩
  rw [collapse_polar, polarSurface_zero]
  exact normalization_fibrePoint _ _ hv

/-- The base torus is homeomorphic to the positive boundary through the boundary lift. -/
def positiveBoundaryParam [ModelHypotheses] : TB ≃ₜ {p : Positive // positiveDepth p=0} :=
  continuous_baseBoundary.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective baseBoundary ⟨baseBoundary_injective, baseBoundary_surjective⟩)

private theorem positiveBoundaryParam_cell [ModelHypotheses] (z : Fin 2 → ℝ) (n : L)
    (hn : z ∈ boundaryCell n) :
    (positiveBoundaryParam (PeriodTorusHigherHomology.coordinateProjection 2 z)).val.val =
      (normalization (inwardHexagonInverse ⟨inwardHexLinear (z-fun i => (n i:ℝ)),hn⟩).val).val := by
  show (collapse (productF (PeriodTorusHigherHomology.coordinateProjection 2 z,0))).val = _
  rw [collapse_cell z 0 n hn, polarSurface_zero]

/-- The descended boundary map is the projection of the boundary lift. -/
theorem boundaryParam_lift [ModelHypotheses] (z : Fin 2 → ℝ) :
    (positiveBoundaryParam (PeriodTorusHigherHomology.coordinateProjection 2 z)).val=
      positiveCoverProjection (boundaryLift z) := by
  obtain ⟨n, hn⟩ := boundaryCell_cover z
  apply Subtype.ext
  rw [positiveBoundaryParam_cell z n hn, normalization_val]
  show _ = capMk (boundaryLift z).val
  rw [capMk_eq_capMk_iff]
  refine ⟨-(B0 *ᵥ n), ?_⟩
  rw [boundaryLift_cell z n hn]

/-- The collapse is the angular action on the boundary map: `c(z,y) = y · b(z)`. -/
theorem collapseProd_boundaryParam [ModelHypotheses] (z : TB) (y : Tf) :
    (collapse (productF (z,y))).val=capAngularAction (y,(positiveBoundaryParam z).val.val) := by
  obtain ⟨z, rfl⟩ := PeriodTorusHigherHomology.coordinateProjection_surjective 2 z
  obtain ⟨n, hn⟩ := boundaryCell_cover z
  rw [positiveBoundaryParam_cell z n hn, capAngularAction_central, collapse_cell z y n hn]

end Geometry.Toric.A2
