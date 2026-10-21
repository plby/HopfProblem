/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularHomology.DiscProduct
import Lib.Geometry.Toric.A2.DoubleHomology
import Lib.Geometry.Toric.A2.Model
import Lib.Geometry.Toric.A2.Normalization
import Lib.Geometry.Toric.A2.PolarSurface
import Lib.Geometry.Toric.A2.RelativePairs

/-!
# The relative homology of the central fibre modulo the double locus

The polar quotient `H × T_f → W` induces `H_*(H × T_f, ∂H × T_f) ≅ H_*(W, D)` (good pairs and the
homeomorphism of the collapses), the radial map identifies the polygon with the square, and the
square computation gives `H_{n+2}(W, D) ≅ H_n(T_f)`.  The boundary of the polygon times a cycle maps
to zero in `W`: paired sides are mapped to the same singular chains with opposite signs.
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2

open RelativeSingularHomology SingularChains SingularMayerVietoris

/-! ### Relative maps of homeomorphisms -/

theorem relativeMap_bijective_of_homeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (A : Set X) (B : Set Y) (he : ∀ x, x ∈ A ↔ e x ∈ B) (n : ℕ) :
    Function.Bijective (relativeMap (e : C(X, Y)) A B (fun x hx => (he x).mp hx) n) := by
  have hcomp : relativeComplexMap (e : C(X, Y)) A B (fun x hx => (he x).mp hx) =
      (relativeComplexIso A).hom ≫ relativeChainMap (e : C(X, Y)) (fun x hx => (he x).mp hx) ≫
        (relativeComplexIso B).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact relativeComplexIso_naturality _ _ _ _
  show Function.Bijective (homologyLinearMap _ n)
  rw [hcomp, homologyLinearMap_comp, homologyLinearMap_comp, LinearMap.coe_comp, LinearMap.coe_comp]
  exact (homologyLinearMap_bijective_of_isIso _ n).comp
    ((relativeHomologyMap_bijective_of_homeomorph e he n).comp (homologyLinearMap_bijective_of_isIso _ n))

/-! ### Evaluating the square equivalence on a relative cycle -/

theorem squareRelative_of_loop (T : Type) [TopologicalSpace T] [CompactSpace T] [T2Space T] (n : ℕ)
    (c : Chains ((unitInterval × unitInterval) × T) (n + 2))
    (ℓ : ModuleHomology.Cycle (singularComplex squareEdge) 1)
    (a : ModuleHomology.Cycle (singularComplex T) n)
    (hℓ : ModuleHomology.cycleClass (singularComplex SingularHomology.CircleTopology.Circle) 1
      (ModuleHomology.mapCycles (singularChainMap (perimeterHomeo : C(squareEdge, SingularHomology.CircleTopology.Circle))) 1 ℓ) =
        loopHomologyClass PeriodTorusHigherHomology.CirclePaths.positiveLoop)
    (hc : ((singularComplex ((unitInterval × unitInterval) × T)).d (n + 2) (n + 1)).hom c =
      inducedChain (squareEdgeProd T) (n + 1) (SingularHomology.crossProductEdge squareEdge T n ℓ.1 a.1)) :
    ∃ ha, squareRelativeEquiv T n (relativeClass (squareBoundary T) (n+2) c ha) =
      ModuleHomology.cycleClass (singularComplex T) n a := by
  let cr := SingularHomology.crossProductCycles squareEdge T n ℓ a
  let z₁ := ModuleHomology.mapCycles (singularChainMap (squareEdgeInclusion T)) (n + 1) cr
  have hz₁ : ((singularChainMap (inclusion (squareBoundary T))).f (n + 1)).hom z₁.1 =
      ((singularComplex ((unitInterval × unitInterval) × T)).d (n + 2) (n + 1)).hom c := by
    rw [hc]
    show inducedChain _ (n + 1) (ModuleHomology.mapCycles _ (n + 1) cr).1 = _
    rw [ModuleHomology.mapCycles_val]
    show inducedChain _ (n + 1) (inducedChain _ (n + 1) (SingularHomology.crossProductEdge squareEdge T n ℓ.1 a.1)) = _
    rw [inducedChain_comp_apply, inclusion_comp_squareEdgeInclusion]
  have ha := relative_cycle_of_boundary (squareBoundary T) (n + 1) _ _ hz₁
  refine ⟨ha, ?_⟩
  have hδ := SingularHomology.connectingMap_cycleClass (relativeSequence_shortExact (squareBoundary T)) (n + 1)
    (ModuleHomology.mkCycle (RelativeComplex (squareBoundary T)) (n + 2) _ ha) c rfl z₁ hz₁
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
    ← SingularHomology.crossProductHomology_cycleClass, hℓ]
  show (SingularHomology.circleProductHomologyEquiv T n
    (PeriodTorusHigherHomology.positiveCircleCross T n (ModuleHomology.cycleClass _ n a))).2 = _
  rw [PeriodTorusHigherHomology.circleProductHomologyEquiv_positiveCircleCross]

/-! ### The polygon and the square -/

/-- The unit ball of the sup norm onto the unit square. -/
def ballSquare : Metric.closedBall (0 : ℝ × ℝ) 1 ≃ₜ unitInterval × unitInterval where
  toFun x := (⟨(x.1.1 + 1) / 2, by
      have := (norm_le_one_iff x).1; constructor <;> linarith [abs_le.mp this |>.1, abs_le.mp this |>.2]⟩,
    ⟨(x.1.2 + 1) / 2, by
      have := (norm_le_one_iff x).2; constructor <;> linarith [abs_le.mp this |>.1, abs_le.mp this |>.2]⟩)
  invFun p := ⟨(2 * p.1.1 - 1, 2 * p.2.1 - 1), by
    rw [Metric.mem_closedBall, dist_zero_right, norm_prod_eq]
    exact max_le (abs_le.mpr ⟨by linarith [p.1.2.1], by linarith [p.1.2.2]⟩)
      (abs_le.mpr ⟨by linarith [p.2.2.1], by linarith [p.2.2.2]⟩)⟩
  left_inv x := by apply Subtype.ext; ext <;> simp <;> ring
  right_inv p := by ext <;> simp
  continuous_toFun := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _) <;> fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
where
  norm_le_one_iff (x : Metric.closedBall (0 : ℝ × ℝ) 1) : |x.1.1| ≤ 1 ∧ |x.1.2| ≤ 1 := by
    have h := x.2
    rw [Metric.mem_closedBall, dist_zero_right, norm_prod_eq] at h
    exact ⟨le_trans (le_max_left _ _) h, le_trans (le_max_right _ _) h⟩

theorem sqGauge_ballSquare (x : Metric.closedBall (0 : ℝ × ℝ) 1) : sqGauge (ballSquare x) = ‖x.1‖ := by
  rw [norm_prod_eq]
  show max |2 * ((x.1.1 + 1) / 2) - 1| |2 * ((x.1.2 + 1) / 2) - 1| = _
  congr 2 <;> ring

section Model

variable [ModelHypotheses]

/-- The polygon onto the square. -/
def polygonSquare : Hexagon ≃ₜ unitInterval × unitInterval :=
  hexagonHomeo.trans (hexagonDiscHomeo.trans ballSquare)

theorem mem_boundaryHex_iff_square (h : Hexagon) : h ∈ boundaryHex ↔ polygonSquare h ∈ squareEdge := by
  rw [mem_boundaryHex_iff_hexGauge, mem_squareEdge_iff, polygonSquare, Homeomorph.trans_apply,
    Homeomorph.trans_apply, sqGauge_ballSquare, norm_hexagonDiscHomeo, hexagonHomeo_apply]

/-- The polygon times the torus onto the square times the torus. -/
def polygonSquareProd : Hexagon × Tf ≃ₜ (unitInterval × unitInterval) × Tf :=
  polygonSquare.prodCongr (Homeomorph.refl Tf)

theorem mem_polygonBoundary_iff (x : Hexagon × Tf) :
    x ∈ {x : Hexagon × Tf | x.1 ∈ boundaryHex} ↔ polygonSquareProd x ∈ squareBoundary Tf :=
  mem_boundaryHex_iff_square x.1

/-- The relative homology of the polygon times the torus is that of the square times the torus. -/
theorem polygonSquare_relativeMap_bijective (n : ℕ) :
    Function.Bijective (relativeMap (polygonSquareProd : C(Hexagon × Tf, (unitInterval × unitInterval) × Tf))
      {x : Hexagon × Tf | x.1 ∈ boundaryHex} (squareBoundary Tf)
      (fun x hx => (mem_polygonBoundary_iff x).mp hx) n) :=
  relativeMap_bijective_of_homeomorph polygonSquareProd _ _ mem_polygonBoundary_iff n

theorem polarQ_mapsTo : Set.MapsTo polarQ {x : Hexagon × Tf | x.1 ∈ boundaryHex} doubleLocus := by
  intro x hx; rw [← polarQ_preimage_doubleLocus] at hx; exact hx

/-- The polar quotient is an isomorphism on relative homology. -/
theorem polarQ_relativeMap_bijective (n : ℕ) :
    Function.Bijective (relativeMap polarQ {x : Hexagon × Tf | x.1 ∈ boundaryHex} doubleLocus
      polarQ_mapsTo n) := by
  have hG := collapse_goodPairs
  have hn := goodPairReducedEquiv_natural polarQ _ _ hG.2.2 hG.1 polarQ_mapsTo n
  have hR : Function.Bijective (RHmap (quotientPairMap polarQ {x : Hexagon × Tf | x.1 ∈ boundaryHex} doubleLocus
      polarQ_mapsTo) n) :=
    RHmap_bijective_of_homeomorph _ polygon_quotientHomeo (fun w => by
      obtain ⟨x, rfl⟩ := quotientProjection_surjective w
      rfl) n
  have : (relativeMap polarQ {x : Hexagon × Tf | x.1 ∈ boundaryHex} doubleLocus polarQ_mapsTo n) =
      (goodPairReducedEquiv _ hG.1 n).symm ∘ (RHmap (quotientPairMap polarQ _ _ polarQ_mapsTo) n) ∘
        (goodPairReducedEquiv _ hG.2.2 n) := by
    funext a
    simp only [Function.comp_apply]
    rw [← hn, LinearEquiv.symm_apply_apply]
  rw [this]
  exact (goodPairReducedEquiv _ hG.1 n).symm.bijective.comp (hR.comp (goodPairReducedEquiv _ _ n).bijective)

/-- `H_k(W, D) ≅ H_k(I² × T_f, ∂I² × T_f)`. -/
def fibreSquareEquiv (n : ℕ) : HR doubleLocus n ≃ₗ[ℤ] HR (squareBoundary Tf) n :=
  (LinearEquiv.ofBijective _ (polarQ_relativeMap_bijective n)).symm.trans
    (LinearEquiv.ofBijective _ (polygonSquare_relativeMap_bijective n))

/-! ### The paired sides cancel -/

theorem polarQ_edge_opposite (k : Fin 6) :
    polarQ.comp ((hexagonEdge (k + 3)).prodMap (ContinuousMap.id Tf)) =
      polarQ.comp ((hexagonEdge k).prodMap (ContinuousMap.id Tf)) := by
  ext1 ⟨t, y⟩
  show normalization (polarSurface (hexagonEdge (k + 3) t, y)) = normalization (polarSurface (hexagonEdge k t, y))
  refine (normalization_polar_deck (hexagonEdge k t) (hexagonEdge (k + 3) t) (oppShift k) ?_ y).symm
  show (curveMap (k + 3) _).1 = deck (oppShift k) (curveMap k _).1
  rw [deck_curveMap_opposite]

theorem polarQ_crossEdge (k : Fin 6) (n : ℕ) (a : Chains Tf n) :
    inducedChain polarQ (n + 1) (SingularHomology.crossProductEdge Hexagon Tf n
      (simplexChain Hexagon 1 (hexagonEdge k)) a) =
    inducedChain (polarQ.comp ((hexagonEdge k).prodMap (ContinuousMap.id Tf))) (n + 1)
      (SingularHomology.crossProductEdge (SingularChains.Simplex 1) Tf n
        (simplexChain _ 1 (ContinuousMap.id _)) a) := by
  rw [inducedChain_comp, LinearMap.comp_apply, SingularHomology.crossProductEdge_natural, inducedChain_id,
    LinearMap.id_apply, inducedChain_simplex]
  rfl

end Model

def polygonProductChain [ModelHypotheses] (n : ℕ) :
  SingularChains.Chains Tf n →ₗ[ℤ] SingularChains.Chains W (n+2) :=
  (SingularChains.inducedChain (normalization.comp polarSurface) (n+2)).comp
    (SingularHomology.crossProductTriangle Hexagon Tf n polygonChain)

theorem paired_boundary_cancellation [ModelHypotheses] (n : ℕ)
  (a : SingularMayerVietoris.ModuleHomology.Cycle (SingularChains.singularComplex Tf) n) :
  ((SingularChains.singularComplex W).d (n+2) (n+1)).hom (polygonProductChain n a.1) = 0 := by
  have ha := ModuleHomology.cycle_condition _ n a
  show ((singularComplex W).d (n + 2) (n + 1)).hom
    (inducedChain polarQ (n + 2) (SingularHomology.crossProductTriangle Hexagon Tf n polygonChain a.1)) = 0
  rw [← inducedChain_boundary, SingularHomology.crossProductTriangle_boundary_of_right_cycle n _ _ ha,
    polygonChain_boundary, map_sum, LinearMap.sum_apply, map_sum]
  have hsm : ∀ (c : ℤ) (u : Chains Hexagon 1), (c • SingularHomology.crossProductEdge Hexagon Tf n u) a.1 =
      c • SingularHomology.crossProductEdge Hexagon Tf n u a.1 := fun _ _ => rfl
  simp only [map_zsmul, hsm, polarQ_crossEdge]
  rw [Fin.sum_univ_six]
  simp only [show ((0 : Fin 6) : ℕ) = 0 from rfl, show ((1 : Fin 6) : ℕ) = 1 from rfl,
    show ((2 : Fin 6) : ℕ) = 2 from rfl, show ((3 : Fin 6) : ℕ) = 3 from rfl,
    show ((4 : Fin 6) : ℕ) = 4 from rfl, show ((5 : Fin 6) : ℕ) = 5 from rfl]
  have h3 : (3 : Fin 6) = 0 + 3 := rfl
  have h4 : (4 : Fin 6) = 1 + 3 := rfl
  have h5 : (5 : Fin 6) = 2 + 3 := rfl
  rw [h3, h4, h5, polarQ_edge_opposite, polarQ_edge_opposite, polarQ_edge_opposite]
  norm_num
  abel

def fibreRelativeCoordinates [ModelHypotheses] (n : ℕ) : HR doubleLocus (n+2) ≃ₗ[ℤ] H Tf n :=
  (fibreSquareEquiv (n + 2)).trans (squareRelativeEquiv Tf n)

theorem fibreRelative_low [ModelHypotheses] : Subsingleton (HR doubleLocus 0) ∧ Subsingleton (HR doubleLocus 1) := by
  obtain ⟨h0, h1⟩ := squareRelative_low Tf
  exact ⟨(fibreSquareEquiv 0).injective.subsingleton, (fibreSquareEquiv 1).injective.subsingleton⟩

/-! ### The polygon boundary loop -/

/-- The two branches of the perimeter coordinate. -/
def per1 (q : unitInterval × unitInterval) : ℝ := (q.1.1 + q.2.1) / 4
def per2 (q : unitInterval × unitInterval) : ℝ := 1 - (q.1.1 + q.2.1) / 4

theorem continuous_per1 : Continuous per1 := by unfold per1; fun_prop
theorem continuous_per2 : Continuous per2 := by unfold per2; fun_prop

theorem perimeter_eq_per1 {q : unitInterval × unitInterval} (h : q.2.1 ≤ q.1.1) : perimeter q = per1 q := by
  rw [perimeter, if_pos h]; rfl

theorem coe_perimeter_eq_per2 {q : unitInterval × unitInterval} (hq : q ∈ squareEdge) (h : q.1.1 ≤ q.2.1) :
    ((perimeter q : ℝ) : SingularHomology.CircleTopology.Circle) = ((per2 q : ℝ) : SingularHomology.CircleTopology.Circle) := by
  rcases eq_or_lt_of_le h with e | e
  · rw [perimeter, if_pos e.symm.le]
    obtain ⟨⟨s, hs0, hs1⟩, ⟨t, ht0, ht1⟩⟩ := q
    simp only at e
    subst e
    have hs : s = 0 ∨ s = 1 := by
      rcases hq with h | h | h | h
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr (congrArg Subtype.val h)
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr (congrArg Subtype.val h)
    show ((((s + s) / 4 : ℝ)) : SingularHomology.CircleTopology.Circle) = (((1 - (s + s) / 4 : ℝ)) : SingularHomology.CircleTopology.Circle)
    rcases hs with rfl | rfl
    · rw [show ((0 : ℝ) + 0) / 4 = 0 by norm_num, sub_zero, AddCircle.coe_period, AddCircle.coe_zero]
    · congr 1; norm_num
  · rw [perimeter, if_neg (not_le.mpr e)]; rfl

/-- A path in the circle with a continuous real lift has the class of the affine path. -/
theorem chainClass_simplex_of_lift (τ : C(SingularChains.Simplex 1, SingularHomology.CircleTopology.Circle)) (f : C(unitInterval, ℝ))
    (hf : ∀ t, τ (stdSimplexHomeomorphUnitInterval.symm t) = ((f t : ℝ) : SingularHomology.CircleTopology.Circle)) :
    chainClass SingularHomology.CircleTopology.Circle (simplexChain SingularHomology.CircleTopology.Circle 1 τ) = pathClass (circPath (f 0) (f 1)) := by
  let fp : Path (f 0) (f 1) := ⟨f, rfl, rfl⟩
  have h1 : simplexChain SingularHomology.CircleTopology.Circle 1 τ = pathChain (fp.map (AddCircle.continuous_mk' (1 : ℝ))) := by
    rw [pathChain, pathSimplex]
    congr 1
    ext1 x
    show τ x = ((f (stdSimplexHomeomorphUnitInterval x) : ℝ) : SingularHomology.CircleTopology.Circle)
    rw [← hf, Homeomorph.symm_apply_apply]
  have h2 : fp.Homotopic (linPath (f 0) (f 1)) := SimplyConnectedSpace.paths_homotopic _ _
  rw [h1]
  exact pathClass_homotopic (h2.map ⟨_, AddCircle.continuous_mk' (1 : ℝ)⟩)

section Model

variable [ModelHypotheses]

theorem polygonSquare_val (h : Hexagon) :
    ((polygonSquare h).1.1, (polygonSquare h).2.1) =
      (((hexGauge (hexagonCoords h.1) / ‖hexagonCoords h.1‖) * (hexagonCoords h.1).1 + 1) / 2,
        ((hexGauge (hexagonCoords h.1) / ‖hexagonCoords h.1‖) * (hexagonCoords h.1).2 + 1) / 2) := rfl

omit [ModelHypotheses] in
theorem curve_side (k : Fin 6) (p : CP 1) : onSide k (hexagonCoords (curveMap k p)) := by
  have hA := curveMap_fixed_lines k p
  have l1 := lam_of_rep_zero _ _ _ hA.1
  have l2 := lam_of_rep_zero _ _ _ hA.2
  fin_cases k <;> simp [fixA, fixB, idxA, idxB] at l1 l2 <;>
    simp [onSide, hexagonCoords, l1, l2]
  ring

theorem edge_side (k : Fin 6) (t : SingularChains.Simplex 1) : onSide k (hexagonCoords (hexagonEdge k t).1) :=
  curve_side k _

theorem start_side (k : Fin 6) : onSide k (hexagonCoords (edgeStart k).1) := edge_side k _
theorem end_side (k : Fin 6) : onSide k (hexagonCoords (edgeEnd k).1) := edge_side k _

theorem vertex_coords :
    hexagonCoords (edgeStart 0).1 = (-1, -1) ∧ hexagonCoords (edgeEnd 0).1 = (-1, 0) ∧
    hexagonCoords (edgeStart 1).1 = (0, 1) ∧ hexagonCoords (edgeEnd 2).1 = (1, 1) ∧
    hexagonCoords (edgeStart 3).1 = (1, 0) ∧ hexagonCoords (edgeEnd 4).1 = (0, -1) := by
  obtain ⟨h01, h12, h23, h34, h45, h50⟩ := edge_vertices
  have s0 := start_side 0; have s5 := start_side 5
  have e0 := end_side 0; have e1 := end_side 1
  have s1 := start_side 1; have s2 := start_side 2
  have e2 := end_side 2; have e3 := end_side 3
  have s3 := start_side 3; have s4 := start_side 4
  have e4 := end_side 4; have e5 := end_side 5
  rw [h50] at s5
  rw [← h01] at e1
  rw [← h12] at s2
  rw [← h23] at e3
  rw [← h34] at s4
  rw [← h45] at e5
  simp only [onSide, Matrix.cons_val, Fin.isValue] at s0 s5 e0 e1 s1 s2 e2 e3 s3 s4 e4 e5
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_, Prod.ext ?_ ?_, Prod.ext ?_ ?_, Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩ <;>
    simp only <;> linarith

theorem polygonSquare_vertex (h : Hexagon) (x y : ℝ) (hc : hexagonCoords h.1 = (x, y))
    (hg : hexGauge (x, y) = 1) (hm : ‖((x, y) : ℝ × ℝ)‖ = 1) :
    (polygonSquare h).1.1 = (x + 1) / 2 ∧ (polygonSquare h).2.1 = (y + 1) / 2 := by
  have := polygonSquare_val h
  rw [hc, hg, hm, div_one, one_mul, one_mul] at this
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

omit [ModelHypotheses] in
theorem hexagonCoords_abs_le (h : Hexagon) : |(hexagonCoords h.1).1| ≤ 1 ∧ |(hexagonCoords h.1).2| ≤ 1 := by
  have hg := hexGauge_le_one_of_mem (hexagonCoords_mem h)
  unfold hexGauge at hg
  exact ⟨le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hg,
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hg⟩

theorem polygonSquare_le_iff (h : Hexagon) (hyx : (hexagonCoords h.1).2 ≤ (hexagonCoords h.1).1) :
    (polygonSquare h).2.1 ≤ (polygonSquare h).1.1 := by
  have := polygonSquare_val h
  have e1 := congrArg Prod.fst this
  have e2 := congrArg Prod.snd this
  simp only at e1 e2
  rw [e1, e2]
  have hc : 0 ≤ hexGauge (hexagonCoords h.1) / ‖hexagonCoords h.1‖ :=
    div_nonneg (le_trans (norm_nonneg _) (norm_le_hexGauge _)) (norm_nonneg _)
  have := mul_le_mul_of_nonneg_left hyx hc
  linarith

theorem polygonSquare_le_iff' (h : Hexagon) (hyx : (hexagonCoords h.1).1 ≤ (hexagonCoords h.1).2) :
    (polygonSquare h).1.1 ≤ (polygonSquare h).2.1 := by
  have := polygonSquare_val h
  have e1 := congrArg Prod.fst this
  have e2 := congrArg Prod.snd this
  simp only at e1 e2
  rw [e1, e2]
  have hc : 0 ≤ hexGauge (hexagonCoords h.1) / ‖hexagonCoords h.1‖ :=
    div_nonneg (le_trans (norm_nonneg _) (norm_le_hexGauge _)) (norm_nonneg _)
  have := mul_le_mul_of_nonneg_left hyx hc
  linarith

/-- The edges of the polygon as simplices in the boundary of the square. -/
def edgeSq (k : Fin 6) : C(SingularChains.Simplex 1, squareEdge) :=
  ⟨fun t => ⟨polygonSquare (hexagonEdge k t), (mem_boundaryHex_iff_square _).mp ⟨k, (boundaryParam k _).2⟩⟩, by
    refine Continuous.subtype_mk ?_ _
    exact polygonSquare.continuous.comp (hexagonEdge k).continuous⟩

/-- The boundary loop of the polygon in the boundary of the square. -/
def polygonLoop : Chains squareEdge 1 := ∑ k : Fin 6, (-1 : ℤ) ^ (k.1 + 1) • simplexChain squareEdge 1 (edgeSq k)

theorem polygonLoop_val :
    inducedChain (subtypeInclusion squareEdge) 1 polygonLoop =
      inducedChain (polygonSquare : C(Hexagon, unitInterval × unitInterval)) 1
        (((singularComplex Hexagon).d 2 1).hom polygonChain) := by
  rw [polygonChain_boundary, polygonLoop, map_sum, map_sum]
  simp only [map_zsmul, inducedChain_simplex]
  rfl

theorem polygonLoop_cycle : ((singularComplex squareEdge).d 1 0).hom polygonLoop = 0 := by
  apply subtypeInclusion_chain_injective squareEdge 0
  rw [inducedChain_boundary, polygonLoop_val, ← inducedChain_boundary, map_zero]
  have : ((singularComplex Hexagon).d 1 0).hom (((singularComplex Hexagon).d 2 1).hom polygonChain) = 0 := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.d_comp_d]; rfl
  rw [this, map_zero]

/-- The boundary loop of the polygon as a cycle. -/
def polygonLoopCycle : ModuleHomology.Cycle (singularComplex squareEdge) 1 :=
  ModuleHomology.mkCycle _ 1 polygonLoop polygonLoop_cycle

omit [ModelHypotheses] in
theorem stdSimplexHomeomorphUnitInterval_symm_zero :
    stdSimplexHomeomorphUnitInterval.symm 0 = stdSimplex.vertex (S := ℝ) (0 : Fin 2) := by
  rw [Homeomorph.symm_apply_eq]; rfl

omit [ModelHypotheses] in
theorem stdSimplexHomeomorphUnitInterval_symm_one :
    stdSimplexHomeomorphUnitInterval.symm 1 = stdSimplex.vertex (S := ℝ) (1 : Fin 2) := by
  rw [Homeomorph.symm_apply_eq]; rfl

/-- The real lift of the `k`-th edge. -/
def edgeLift (k : Fin 6) : C(unitInterval, ℝ) :=
  ⟨fun t => (if k.1 < 3 then per2 else per1) (polygonSquare (hexagonEdge k (stdSimplexHomeomorphUnitInterval.symm t))), by
    split_ifs
    · exact continuous_per2.comp (polygonSquare.continuous.comp ((hexagonEdge k).continuous.comp
        stdSimplexHomeomorphUnitInterval.symm.continuous))
    · exact continuous_per1.comp (polygonSquare.continuous.comp ((hexagonEdge k).continuous.comp
        stdSimplexHomeomorphUnitInterval.symm.continuous))⟩

omit [ModelHypotheses] in
theorem branch_of_side (k : Fin 6) (P : ℝ × ℝ) (hx : |P.1| ≤ 1) (hy : |P.2| ≤ 1) (hs : onSide k P) :
    if k.1 < 3 then P.1 ≤ P.2 else P.2 ≤ P.1 := by
  obtain ⟨hx1, hx2⟩ := abs_le.mp hx
  obtain ⟨hy1, hy2⟩ := abs_le.mp hy
  fin_cases k
  · have h : P.1 = -1 := hs
    show P.1 ≤ P.2; linarith
  · have h : P.2 - P.1 = 1 := hs
    show P.1 ≤ P.2; linarith
  · have h : P.2 = 1 := hs
    show P.1 ≤ P.2; linarith
  · have h : P.1 = 1 := hs
    show P.2 ≤ P.1; linarith
  · have h : P.2 - P.1 = -1 := hs
    show P.2 ≤ P.1; linarith
  · have h : P.2 = -1 := hs
    show P.2 ≤ P.1; linarith

theorem edge_branch (k : Fin 6) (t : SingularChains.Simplex 1) :
    if k.1 < 3 then (hexagonCoords (hexagonEdge k t).1).1 ≤ (hexagonCoords (hexagonEdge k t).1).2
    else (hexagonCoords (hexagonEdge k t).1).2 ≤ (hexagonCoords (hexagonEdge k t).1).1 :=
  branch_of_side k _ (hexagonCoords_abs_le _).1 (hexagonCoords_abs_le _).2 (edge_side k t)

theorem edgeLift_spec (k : Fin 6) (t : unitInterval) :
    (perimeterHomeo : C(squareEdge, SingularHomology.CircleTopology.Circle)).comp (edgeSq k)
      (stdSimplexHomeomorphUnitInterval.symm t) = ((edgeLift k t : ℝ) : SingularHomology.CircleTopology.Circle) := by
  have hbr := edge_branch k (stdSimplexHomeomorphUnitInterval.symm t)
  have hmem := (edgeSq k (stdSimplexHomeomorphUnitInterval.symm t)).2
  show ((perimeter (polygonSquare (hexagonEdge k (stdSimplexHomeomorphUnitInterval.symm t))) : ℝ) :
      SingularHomology.CircleTopology.Circle) = (((if k.1 < 3 then per2 else per1)
        (polygonSquare (hexagonEdge k (stdSimplexHomeomorphUnitInterval.symm t))) : ℝ) :
          SingularHomology.CircleTopology.Circle)
  split_ifs at hbr ⊢ with hk
  · exact coe_perimeter_eq_per2 hmem (polygonSquare_le_iff' _ hbr)
  · rw [perimeter_eq_per1 (polygonSquare_le_iff _ hbr)]

theorem edgeLift_zero (k : Fin 6) :
    edgeLift k 0 = (if k.1 < 3 then per2 else per1) (polygonSquare (edgeStart k)) := by
  show (if k.1 < 3 then per2 else per1) (polygonSquare (hexagonEdge k (stdSimplexHomeomorphUnitInterval.symm 0))) = _
  rw [stdSimplexHomeomorphUnitInterval_symm_zero]; rfl

theorem edgeLift_one (k : Fin 6) :
    edgeLift k 1 = (if k.1 < 3 then per2 else per1) (polygonSquare (edgeEnd k)) := by
  show (if k.1 < 3 then per2 else per1) (polygonSquare (hexagonEdge k (stdSimplexHomeomorphUnitInterval.symm 1))) = _
  rw [stdSimplexHomeomorphUnitInterval_symm_one]; rfl

theorem vertex_square (h : Hexagon) (x y : ℝ) (hc : hexagonCoords h.1 = (x, y))
    (hg : hexGauge (x, y) = 1) (hm : ‖((x, y) : ℝ × ℝ)‖ = 1) :
    per1 (polygonSquare h) = (x + y + 2) / 8 ∧ per2 (polygonSquare h) = 1 - (x + y + 2) / 8 := by
  obtain ⟨e1, e2⟩ := polygonSquare_vertex h x y hc hg hm
  constructor
  · unfold per1; rw [e1, e2]; ring
  · unfold per2; rw [e1, e2]; ring

theorem edgeLift_values :
    edgeLift 0 0 = 1 ∧ edgeLift 0 1 = 7 / 8 ∧ edgeLift 1 0 = 5 / 8 ∧ edgeLift 1 1 = 7 / 8 ∧
    edgeLift 2 0 = 5 / 8 ∧ edgeLift 2 1 = 1 / 2 ∧ edgeLift 3 0 = 3 / 8 ∧ edgeLift 3 1 = 1 / 2 ∧
    edgeLift 4 0 = 3 / 8 ∧ edgeLift 4 1 = 1 / 8 ∧ edgeLift 5 0 = 0 ∧ edgeLift 5 1 = 1 / 8 := by
  obtain ⟨h01, h12, h23, h34, h45, h50⟩ := edge_vertices
  obtain ⟨c5, c0, c1, c2, c3, c4⟩ := vertex_coords
  have v5 := vertex_square _ _ _ c5 (by norm_num [hexGauge]) (by norm_num [norm_prod_eq])
  have v0 := vertex_square _ _ _ c0 (by norm_num [hexGauge]) (by norm_num [norm_prod_eq])
  have v1 := vertex_square _ _ _ c1 (by norm_num [hexGauge]) (by norm_num [norm_prod_eq])
  have v2 := vertex_square _ _ _ c2 (by norm_num [hexGauge]) (by norm_num [norm_prod_eq])
  have v3 := vertex_square _ _ _ c3 (by norm_num [hexGauge]) (by norm_num [norm_prod_eq])
  have v4 := vertex_square _ _ _ c4 (by norm_num [hexGauge]) (by norm_num [norm_prod_eq])
  simp only [edgeLift_zero, edgeLift_one, show ((0 : Fin 6) : ℕ) = 0 from rfl, show ((1 : Fin 6) : ℕ) = 1 from rfl,
    show ((2 : Fin 6) : ℕ) = 2 from rfl, show ((3 : Fin 6) : ℕ) = 3 from rfl, show ((4 : Fin 6) : ℕ) = 4 from rfl,
    show ((5 : Fin 6) : ℕ) = 5 from rfl]
  norm_num
  rw [← h01, ← h12, ← h23, ← h34, ← h45, h50]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (first | rw [v5.2] | rw [v0.2] | rw [v1.2] | rw [v2.2] | rw [v2.1] | rw [v3.1] | rw [v4.1] | rw [v5.1]) <;>
    norm_num

theorem polygonLoop_chainClass :
    chainClass SingularHomology.CircleTopology.Circle (inducedChain (perimeterHomeo : C(squareEdge, SingularHomology.CircleTopology.Circle)) 1 polygonLoop) =
      pathClass PeriodTorusHigherHomology.CirclePaths.positiveLoop := by
  have hk : ∀ k : Fin 6, chainClass SingularHomology.CircleTopology.Circle (simplexChain SingularHomology.CircleTopology.Circle 1 ((perimeterHomeo : C(squareEdge, SingularHomology.CircleTopology.Circle)).comp (edgeSq k))) =
      pathClass (circPath (edgeLift k 0) (edgeLift k 1)) := fun k =>
    chainClass_simplex_of_lift _ (edgeLift k) (edgeLift_spec k)
  obtain ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5⟩ := edgeLift_values
  rw [polygonLoop, map_sum, map_sum]
  simp only [map_zsmul, inducedChain_simplex, hk]
  rw [Fin.sum_univ_six]
  simp only [show ((0 : Fin 6) : ℕ) = 0 from rfl, show ((1 : Fin 6) : ℕ) = 1 from rfl,
    show ((2 : Fin 6) : ℕ) = 2 from rfl, show ((3 : Fin 6) : ℕ) = 3 from rfl,
    show ((4 : Fin 6) : ℕ) = 4 from rfl, show ((5 : Fin 6) : ℕ) = 5 from rfl]
  norm_num
  rw [a0, b0, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5]
  rw [pathClass_circPath_symm (1 : ℝ) (7 / 8), pathClass_circPath_symm (5 / 8 : ℝ) (1 / 2),
    pathClass_circPath_symm (3 / 8 : ℝ) (1 / 8)]
  simp only [neg_neg]
  have t1 := pathClass_circPath_trans 0 (1 / 8) (3 / 8)
  have t2 := pathClass_circPath_trans 0 (3 / 8) (1 / 2)
  have t3 := pathClass_circPath_trans 0 (1 / 2) (5 / 8)
  have t4 := pathClass_circPath_trans 0 (5 / 8) (7 / 8)
  have t5 := pathClass_circPath_trans 0 (7 / 8) 1
  have hloop : pathClass (circPath 0 1) = pathClass PeriodTorusHigherHomology.CirclePaths.positiveLoop := by
    show chainClass _ (pathChain _) = chainClass _ (pathChain _)
    congr 1
    apply pathChain_congr
    intro t
    rw [circPath_apply, PeriodTorusHigherHomology.CirclePaths.positiveLoop_apply]
    congr 1; ring
  rw [← hloop, ← t5, ← t4, ← t3, ← t2, ← t1]
  abel

theorem polygonLoop_class :
    ModuleHomology.cycleClass (singularComplex SingularHomology.CircleTopology.Circle) 1
      (ModuleHomology.mapCycles (singularChainMap (perimeterHomeo : C(squareEdge, SingularHomology.CircleTopology.Circle))) 1 polygonLoopCycle) =
      loopHomologyClass PeriodTorusHigherHomology.CirclePaths.positiveLoop := by
  apply homologyToChainClass_injective SingularHomology.CircleTopology.Circle
  rw [homologyToChainClass_loopHomologyClass, ← polygonLoop_chainClass]
  have h := homologyToChainClass_cycleClass SingularHomology.CircleTopology.Circle
    (ModuleHomology.mapCycles (singularChainMap (perimeterHomeo : C(squareEdge, SingularHomology.CircleTopology.Circle))) 1 polygonLoopCycle)
  exact h.trans (congrArg _ (ModuleHomology.mapCycles_val _ 1 polygonLoopCycle))

end Model

theorem fibreRelativeCoordinates_generator [ModelHypotheses] (n : ℕ)
  (a : SingularMayerVietoris.ModuleHomology.Cycle (SingularChains.singularComplex Tf) n) :
  ∃ h, fibreRelativeCoordinates n (relativeClass doubleLocus (n+2) (polygonProductChain n a.1) h) =
    SingularMayerVietoris.ModuleHomology.cycleClass (SingularChains.singularComplex Tf) n a := by
  have hcyc := ModuleHomology.cycle_condition _ n a
  set c := SingularHomology.crossProductTriangle Hexagon Tf n polygonChain a.1 with hcdef
  let Φ : C(Hexagon × Tf, (unitInterval × unitInterval) × Tf) := (polygonSquareProd : C(Hexagon × Tf, (unitInterval × unitInterval) × Tf))
  -- the square side
  have hcsq : ((singularComplex ((unitInterval × unitInterval) × Tf)).d (n + 2) (n + 1)).hom
      (inducedChain Φ (n + 2) c) =
      inducedChain (squareEdgeProd Tf) (n + 1) (SingularHomology.crossProductEdge squareEdge Tf n
        polygonLoopCycle.1 a.1) := by
    rw [← inducedChain_boundary, hcdef, SingularHomology.crossProductTriangle_boundary_of_right_cycle n _ _ hcyc]
    show inducedChain ((polygonSquare : C(Hexagon, unitInterval × unitInterval)).prodMap (ContinuousMap.id Tf)) (n + 1)
      (SingularHomology.crossProductEdge Hexagon Tf n (((singularComplex Hexagon).d 2 1).hom polygonChain) a.1) =
      inducedChain ((subtypeInclusion squareEdge).prodMap (ContinuousMap.id Tf)) (n + 1)
        (SingularHomology.crossProductEdge squareEdge Tf n polygonLoop a.1)
    rw [SingularHomology.crossProductEdge_natural, SingularHomology.crossProductEdge_natural, polygonLoop_val]
  obtain ⟨hasq, hgen⟩ := squareRelative_of_loop Tf n _ polygonLoopCycle a polygonLoop_class hcsq
  -- the polygon side
  let g : C(squareBoundary Tf, {x : Hexagon × Tf | x.1 ∈ boundaryHex}) :=
    ⟨fun x => ⟨(polygonSquare.symm x.1.1, x.1.2), by
      show polygonSquare.symm x.1.1 ∈ boundaryHex
      rw [mem_boundaryHex_iff_square, Homeomorph.apply_symm_apply]; exact x.2⟩, by fun_prop⟩
  have hginc : (inclusion {x : Hexagon × Tf | x.1 ∈ boundaryHex}).comp g =
      (polygonSquareProd.symm : C((unitInterval × unitInterval) × Tf, Hexagon × Tf)).comp
        (inclusion (squareBoundary Tf)) := rfl
  have hzhex : ((singularChainMap (inclusion {x : Hexagon × Tf | x.1 ∈ boundaryHex})).f (n + 1)).hom
      (inducedChain g (n + 1) (inducedChain (squareEdgeInclusion Tf) (n + 1)
        (SingularHomology.crossProductEdge squareEdge Tf n polygonLoopCycle.1 a.1))) =
      ((singularComplex (Hexagon × Tf)).d (n + 2) (n + 1)).hom c := by
    show inducedChain _ (n + 1) (inducedChain g (n + 1) _) = _
    rw [inducedChain_comp_apply, hginc, ← inducedChain_comp_apply, inducedChain_comp_apply (squareEdgeInclusion Tf),
      inclusion_comp_squareEdgeInclusion, ← hcsq, ← inducedChain_boundary, inducedChain_comp_apply]
    have : (polygonSquareProd.symm : C((unitInterval × unitInterval) × Tf, Hexagon × Tf)).comp Φ =
        ContinuousMap.id _ := by ext1 x; exact polygonSquareProd.symm_apply_apply x
    rw [this, inducedChain_id]; rfl
  have hhex := relative_cycle_of_boundary {x : Hexagon × Tf | x.1 ∈ boundaryHex} (n + 1) c _ hzhex
  -- the central fibre side
  have hW : ((RelativeComplex doubleLocus).d (n + 2) (n + 1)).hom
      (((cokernel.π (singularChainMap (inclusion doubleLocus))).f (n + 2)).hom (polygonProductChain n a.1)) = 0 :=
    relative_cycle_of_boundary doubleLocus (n + 1) _ 0 (by rw [map_zero, paired_boundary_cancellation])
  refine ⟨hW, ?_⟩
  obtain ⟨h1, e1⟩ := relativeMap_relativeClass polarQ _ _ polarQ_mapsTo (n + 2) c hhex
  obtain ⟨h2, e2⟩ := relativeMap_relativeClass Φ _ _ (fun x hx => (mem_polygonBoundary_iff x).mp hx) (n + 2) c hhex
  have eW : relativeClass doubleLocus (n + 2) (polygonProductChain n a.1) hW =
      relativeClass doubleLocus (n + 2) (inducedChain polarQ (n + 2) c) h1 := relativeClass_congr _ _ rfl _ _
  show squareRelativeEquiv Tf n ((LinearEquiv.ofBijective _ (polygonSquare_relativeMap_bijective (n + 2)))
    ((LinearEquiv.ofBijective _ (polarQ_relativeMap_bijective (n + 2))).symm
      (relativeClass doubleLocus (n + 2) (polygonProductChain n a.1) hW))) = _
  rw [eW, ← e1, LinearEquiv.ofBijective_symm_apply_apply, LinearEquiv.ofBijective_apply]
  rw [show relativeMap (polygonSquareProd : C(Hexagon × Tf, (unitInterval × unitInterval) × Tf))
      {x : Hexagon × Tf | x.1 ∈ boundaryHex} (squareBoundary Tf) (fun x hx => (mem_polygonBoundary_iff x).mp hx) (n + 2)
      (relativeClass _ (n + 2) c hhex) = _ from e2]
  rw [relativeClass_congr _ _ rfl h2 hasq, hgen]

theorem relativeBoundary_zero [ModelHypotheses] (n : ℕ) : relativeBoundary doubleLocus n = 0 := by
  ext x
  rw [LinearMap.zero_apply]
  cases n with
  | zero =>
    have := fibreRelative_low.2
    rw [Subsingleton.elim x 0, map_zero]
  | succ m =>
    obtain ⟨a, ha⟩ := ModuleHomology.cycleClass_surjective _ m (fibreRelativeCoordinates m x)
    obtain ⟨h, hg⟩ := fibreRelativeCoordinates_generator m a
    have hx : x = relativeClass doubleLocus (m + 2) (polygonProductChain m a.1) h :=
      (fibreRelativeCoordinates m).injective (hg.trans ha).symm
    subst hx
    have hz : ((singularChainMap (inclusion doubleLocus)).f (m + 1)).hom
        (0 : ModuleHomology.Cycle (singularComplex doubleLocus) (m + 1)).1 =
        ((singularComplex W).d (m + 2) (m + 1)).hom (polygonProductChain m a.1) := by
      rw [paired_boundary_cancellation]; exact map_zero _
    have hδ := SingularHomology.connectingMap_cycleClass (relativeSequence_shortExact doubleLocus) (m + 1)
      (ModuleHomology.mkCycle (RelativeComplex doubleLocus) (m + 2) _ h) (polygonProductChain m a.1) rfl 0 hz
    show connectingMap (relativeSequence_shortExact doubleLocus) (m + 1) (ModuleHomology.cycleClass _ (m + 2) _) = 0
    rw [hδ, map_zero]

end Geometry.Toric.A2
