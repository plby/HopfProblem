/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Toric.A2.GraphWinding
import Lib.Geometry.Toric.A2.RelativeBoundary
import Center.Native.CuspFibre.CollapseCoordinates
import Lib.AlgebraicTopology.SingularHomology.GraphCylinder
import Lib.AlgebraicTopology.SingularHomology.ProjectiveLineCylinder

/-!
# The edges of the theta graph and the collapse over them

The first three sides `h_k(t) = [t : 1 - t]` of the positive hexagon have planar coordinates
`(-1, τ - 1)`, `(-τ, 1 - τ)`, `(τ, 1)`, `τ = t² / (t² + (1 - t)²)` (`collapseSide_coordinates`).
Their images `e_k` in the base torus `T_B` are three edges from `P_B` to `Q_B`, with explicit lifts
whose displacements, multiplied by `-B₀`, are the edge displacements of the dual graph
(`collapseBaseLift_marking`).  Over an edge the collapse is the collapsed cylinder onto the double
sphere `D_k` with angular character `θ_k`:

  `c(e_k(t), y) = ι_k([t e(θ_k(y)) : 1 - t])`   (`collapse_edge_character`).

The union of the three edges is a finite graph with two vertices (`collapseGraph_isFiniteGraph`).
-/

set_option autoImplicit false
noncomputable section
open Set Topology CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2
open _root_.Geometry.Toric.A2
open SingularHomology.ProjectiveLineCylinder

/-- The exponent rows of the three surviving characters `θ_k`. -/
def collapseCharacterRow (k : Fin 3) : Fin 2 → ℤ := (![![0,1],![-1,-1],![1,0]] : Fin 3 → Fin 2 → ℤ) k

/-- The angular character `θ_k : T_f → S¹`. -/
def collapseCharacter (k : Fin 3) : C(Tf, AddCircle (1:ℝ)) := torusCharacter 2 (collapseCharacterRow k)

theorem collapseCharacter_row (k : Fin 3) (v : L) :
  ∑ i, collapseCharacterRow k i * v i = thetaCharacter k v := by
  fin_cases k <;> simp [collapseCharacterRow, thetaCharacter, Fin.sum_univ_two]; ring

/-- The `k`-th side `t ↦ [t : 1 - t]` of the positive hexagon. -/
def collapseSide [ModelHypotheses] (k : Fin 6) : C(unitInterval,Hexagon) :=
  (hexagonEdge k).comp (stdSimplexHomeomorphUnitInterval.symm : C(unitInterval, SingularChains.Simplex 1))

/-- The `k`-th edge of the theta graph in the base torus. -/
def collapseBaseEdge [ModelHypotheses] (k : Fin 3) : C(SingularChains.Simplex 1,TB) :=
  baseHexagon.comp (hexagonEdge (Fin.castLE (by decide : 3 ≤ 6) k))

theorem continuous_baseCoord [ModelHypotheses] : Continuous fun h : Hexagon => baseCoord h :=
  continuous_hexLinInv'.comp ((((continuous_lam 0).sub (continuous_lam 1)).prodMk
    ((continuous_lam 2).sub (continuous_lam 1))).comp continuous_subtype_val)

/-- The planar lift `G⁻¹(X, Y)` of the `k`-th edge. -/
def collapseBaseLift [ModelHypotheses] (k : Fin 3) : C(unitInterval,Fin 2 → ℝ) :=
  ⟨fun t => baseCoord (collapseSide (Fin.castLE (by decide : 3 ≤ 6) k) t),
    by
      have h := continuous_baseCoord.comp (collapseSide (Fin.castLE (by decide : 3 ≤ 6) k)).continuous
      exact h⟩

/-- The point `[t : 1 - t]` of the projective line. -/
def sidePoint (t : unitInterval) : CP 1 :=
  Projectivization.mk ℂ ![((t : ℝ) : ℂ), ((1 - (t : ℝ) : ℝ) : ℂ)] (by
    intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, Complex.ofReal_eq_zero]
      at h0 h1
    linarith)

theorem collapseSide_val [ModelHypotheses] (k : Fin 6) (t : unitInterval) :
    (collapseSide k t).1 = curveMap k (sidePoint t) := by
  show (boundaryParam k _).1 = _
  rw [boundaryParam_val]
  rfl

/-- The squared-modulus ratio of `[t : 1 - t]`. -/
theorem lineRatio_sidePoint (t : unitInterval) :
    lineRatio (sidePoint t) = (t:ℝ)^2 / ((t:ℝ)^2 + (1-(t:ℝ))^2) :=
  lineRatio_real t.2.1 (by linarith [t.2.2]) _

theorem collapseSide_coordinates [ModelHypotheses] (k : Fin 6) (t : unitInterval) :
  let τ : ℝ := (t:ℝ)^2 / ((t:ℝ)^2 + (1-(t:ℝ))^2)
  hexagonCoords (collapseSide k t).1 =
    (![(-1,τ-1),(-τ,1-τ),(τ,1),(1,τ),(1-τ,-τ),(τ-1,-1)] : Fin 6 → ℝ × ℝ) k := by
  intro τ
  rw [collapseSide_val]
  have hA := curveMap_fixed_lines k (sidePoint t)
  have l1 := lam_of_rep_zero _ _ _ hA.1
  have l2 := lam_of_rep_zero _ _ _ hA.2
  have hf : lam (freeLine k) (curveMap k (sidePoint t)) = τ := by
    unfold lam
    show lineRatio ((blowupMap (curveMap k (sidePoint t))).1.2 (freeLine k)) = τ
    rw [curveMap_freeLine, lineRatio_sidePoint]
  fin_cases k <;>
    simp [fixA, fixB, idxA, idxB, freeLine] at l1 l2 hf <;>
    refine Prod.ext ?_ ?_ <;>
    simp [hexagonCoords, l1, l2, hf]

theorem collapseBaseLift_projection [ModelHypotheses] (k : Fin 3) (t : unitInterval) :
  _root_.PeriodTorusHigherHomology.coordinateProjection 2 (collapseBaseLift k t) =
    collapseBaseEdge k (stdSimplexHomeomorphUnitInterval.symm t) :=
  (baseHexagon_eq_coordinateProjection _).symm

theorem collapseBaseLift_apply [ModelHypotheses] (k : Fin 3) (t : unitInterval) :
    collapseBaseLift k t = hexLinInv (hexagonCoords (collapseSide (Fin.castLE (by decide : 3 ≤ 6) k) t).1) :=
  rfl

theorem collapseBaseLift_zero [ModelHypotheses] (k : Fin 3) :
  collapseBaseLift k 0 = (![![1/3,-1/3],![-2/3,-1/3],![-2/3,-1/3]] : Fin 3 → Fin 2 → ℝ) k := by
  rw [collapseBaseLift_apply, collapseSide_coordinates]
  funext i
  fin_cases k <;> fin_cases i <;> simp [hexLinInv] <;> norm_num

theorem collapseBaseLift_one [ModelHypotheses] (k : Fin 3) :
  collapseBaseLift k 1 = (![![-1/3,-2/3],![-1/3,-2/3],![-1/3,1/3]] : Fin 3 → Fin 2 → ℝ) k := by
  rw [collapseBaseLift_apply, collapseSide_coordinates]
  funext i
  fin_cases k <;> fin_cases i <;> simp [hexLinInv] <;> norm_num

theorem collapseBaseEdge_endpoints [ModelHypotheses] (k : Fin 3) :
  collapseBaseEdge k (stdSimplexHomeomorphUnitInterval.symm 0) =
    collapseBaseEdge 0 (stdSimplexHomeomorphUnitInterval.symm 0) ∧
  collapseBaseEdge k (stdSimplexHomeomorphUnitInterval.symm 1) =
    collapseBaseEdge 0 (stdSimplexHomeomorphUnitInterval.symm 1) := by
  have key : ∀ (a b : Fin 2 → ℝ) (n : Fin 2 → ℤ), a = b + (fun i => (n i : ℝ)) →
      _root_.PeriodTorusHigherHomology.coordinateProjection 2 a =
        _root_.PeriodTorusHigherHomology.coordinateProjection 2 b := by
    rintro a b n rfl
    exact coordinateProjection_add_int b n
  simp only [← collapseBaseLift_projection, collapseBaseLift_zero, collapseBaseLift_one]
  fin_cases k
  · exact ⟨rfl, rfl⟩
  · exact ⟨key _ _ ![-1, 0] (by funext i; fin_cases i <;> norm_num), rfl⟩
  · exact ⟨key _ _ ![-1, 0] (by funext i; fin_cases i <;> norm_num),
      key _ _ ![0, 1] (by funext i; fin_cases i <;> norm_num)⟩

theorem collapseBaseLift_marking [ModelHypotheses] (k : Fin 3) :
  -(B0.map (Int.castRingHom ℝ) *ᵥ (collapseBaseLift k 1 - collapseBaseLift k 0)) =
    fun i => (edgeDisplacement k i : ℝ) := by
  rw [collapseBaseLift_zero, collapseBaseLift_one]
  funext i
  fin_cases k <;> fin_cases i <;>
    simp [B0, edgeDisplacement] <;> norm_num

/-! ### The torus action on the first three boundary curves -/

theorem torusAct_curveNorthPt (k : Fin 3) (z : ℂ) (y : Tf) :
    torusAct y (curveNorthPt (Fin.castAdd 3 k) z).1 =
      (curveNorthPt (Fin.castAdd 3 k) (z * torusPhase y (boundaryCharacter (Fin.castAdd 3 k)))).1 := by
  simp only [curveNorthPt, facePoint_val, torusAct_chart]
  congr 1
  funext j
  fin_cases k <;> fin_cases j <;>
    simp [chartCone, chartPos, curveNorth, curveNorthPos, dualChar, boundaryCharacter, torusPhase,
      Fin.insertNth_apply_same, insertNth_two_eq, cons_zero_two]

theorem torusAct_curveSouthPt_zero (k : Fin 6) (y : Tf) :
    torusAct y (curveSouthPt k 0).1 = (curveSouthPt k 0).1 := by
  simp only [curveSouthPt, facePoint_val, torusAct_chart]
  congr 1
  funext j
  have : (Fin.insertNth (chartPos (curveSouth k)) (0 : ℂ)
      (fun j => if j = curveSouthPos k then (0 : ℂ) else 0) : C3) j = 0 := by
    have h0 : (fun j => if j = curveSouthPos k then (0 : ℂ) else 0) = 0 := by
      funext i; split_ifs <;> rfl
    rw [h0]
    refine Fin.succAboveCases (chartPos (curveSouth k)) ?_ (fun i => ?_) j
    · simp
    · simp
  rw [this, zero_mul]

theorem torusPhase_boundaryCharacter (k : Fin 3) (y : Tf) :
    torusPhase y (boundaryCharacter (Fin.castAdd 3 k)) =
      (AddCircle.toCircle (collapseCharacter k y) : ℂ) := by
  fin_cases k <;>
    simp [torusPhase, boundaryCharacter, collapseCharacter, torusCharacter_apply, collapseCharacterRow,
      Fin.sum_univ_two]

/-- The torus moves the point `[t : 1 - t]` of `C_k` to `[t e(θ_k(y)) : 1 - t]`. -/
theorem torusAct_curveMap_sidePoint (k : Fin 3) (t : unitInterval) (y : Tf) :
    torusAct y (curveMap (Fin.castAdd 3 k) (sidePoint t)).1 =
      (curveMap (Fin.castAdd 3 k) (polarMap 1 (t, collapseCharacter k y))).1 := by
  by_cases ht : (t : ℝ) = 1
  · have h1 : sidePoint t = projectiveSouth 0 := by
      rw [sidePoint, projMk_eq_projectiveSouth_iff]
      simp [ht]
    have h2 : (polarMap 1 (t, collapseCharacter k y) : CP 1) = projectiveSouth 0 := by
      have : t = 1 := Subtype.ext ht
      rw [this, polarMap_one_left]
      rfl
    rw [h1, h2, curveMap_south, torusAct_curveSouthPt_zero]
  · have ht1 : (1 - (t : ℝ)) ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
    have h1 : sidePoint t = projectiveNorth ((t : ℂ) / ((1 - (t : ℝ) : ℝ) : ℂ)) := by
      rw [sidePoint, projMk_eq_projectiveNorth_iff]
      refine ⟨?_, rfl⟩
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      exact_mod_cast ht1
    have h2 : (polarMap 1 (t, collapseCharacter k y) : CP 1) =
        projectiveNorth ((t : ℂ) / ((1 - (t : ℝ) : ℝ) : ℂ) *
          (AddCircle.toCircle (collapseCharacter k y) : ℂ)) := by
      rw [polarMap_apply, projMk_eq_projectiveNorth_iff]
      refine ⟨by simp [polarVector]; exact_mod_cast ht1, ?_⟩
      simp only [polarVector, one_zsmul, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [h1, h2, curveMap_north, curveMap_north, torusAct_curveNorthPt, torusPhase_boundaryCharacter]

theorem collapse_edge_character [ModelHypotheses] (k : Fin 3) (t : unitInterval) (y : Tf) :
  collapse (productF (collapseBaseEdge k (stdSimplexHomeomorphUnitInterval.symm t),y)) =
    (inclusion doubleLocus) (doubleSphere k (polarMap 1 (t,collapseCharacter k y))) := by
  have hk : Fin.castLE (by decide : 3 ≤ 6) k = Fin.castAdd 3 k := Fin.ext rfl
  change collapse (productF (baseHexagon (collapseSide (Fin.castLE (by decide : 3 ≤ 6) k) t), y)) =
    (doubleSphere k _).1
  rw [collapse_polar, doubleSphere_normalization]
  congr 1
  apply Subtype.ext
  rw [polarSurface_apply, boundaryParam_val, collapseSide_val, hk]
  exact torusAct_curveMap_sidePoint k t y

theorem collapse_edge_loop [ModelHypotheses] (k : Fin 3) (t : unitInterval)
    (v : L) (s : AddCircle (1:ℝ)) :
  collapse (productF (collapseBaseEdge k (stdSimplexHomeomorphUnitInterval.symm t),
    _root_.PeriodTorusHigherHomology.coordinateCircleMap v s)) =
      (inclusion doubleLocus) (doubleSphere k (polarMap (thetaCharacter k v) (t,s))) := by
  rw [collapse_edge_character, collapseCharacter, torusCharacter_loop, collapseCharacter_row,
    polarMap_eq_comp (thetaCharacter k v)]
  rfl

/-! ### The theta graph -/

/-- The reparametrization `τ(t) = t² / (t² + (1 - t)²)` of the sides. -/
def sideRatio (t : unitInterval) : ℝ := (t:ℝ)^2 / ((t:ℝ)^2 + (1-(t:ℝ))^2)

theorem sideRatio_denom_pos (t : unitInterval) : 0 < (t:ℝ)^2 + (1-(t:ℝ))^2 := by
  rcases eq_or_lt_of_le t.2.1 with h | h
  · rw [← h]; norm_num
  · positivity

theorem sideRatio_nonneg (t : unitInterval) : 0 ≤ sideRatio t :=
  div_nonneg (sq_nonneg _) (sideRatio_denom_pos t).le

theorem sideRatio_le_one (t : unitInterval) : sideRatio t ≤ 1 := by
  rw [sideRatio, div_le_one (sideRatio_denom_pos t)]
  nlinarith [sq_nonneg (1 - (t:ℝ))]

theorem sideRatio_pos (t : unitInterval) (h0 : t ≠ 0) : 0 < sideRatio t := by
  have : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 (fun h => h0 (Subtype.ext h.symm))
  exact div_pos (by positivity) (sideRatio_denom_pos t)

theorem sideRatio_lt_one (t : unitInterval) (h1 : t ≠ 1) : sideRatio t < 1 := by
  have : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 (fun h => h1 (Subtype.ext h))
  rw [sideRatio, div_lt_one (sideRatio_denom_pos t)]
  nlinarith

theorem sideRatio_injective : Function.Injective sideRatio := by
  intro s t h
  have hs := sideRatio_denom_pos s
  have ht := sideRatio_denom_pos t
  unfold sideRatio at h
  rw [div_eq_div_iff hs.ne' ht.ne'] at h
  have h2 : ((s:ℝ) * (1 - t))^2 = ((t:ℝ) * (1 - s))^2 := by nlinarith
  have hs1 : 0 ≤ (s:ℝ) * (1 - t) := mul_nonneg s.2.1 (by linarith [t.2.2])
  have ht1 : 0 ≤ (t:ℝ) * (1 - s) := mul_nonneg t.2.1 (by linarith [s.2.2])
  have := (sq_eq_sq₀ hs1 ht1).mp h2
  apply Subtype.ext
  linarith

theorem collapseBaseLift_formula [ModelHypotheses] (k : Fin 3) (t : unitInterval) :
    collapseBaseLift k t =
      (![![(1 - 2 * sideRatio t) / 3, (-1 - sideRatio t) / 3],
        ![(sideRatio t - 2) / 3, (-sideRatio t - 1) / 3],
        ![(sideRatio t - 2) / 3, (2 * sideRatio t - 1) / 3]] : Fin 3 → Fin 2 → ℝ) k := by
  rw [collapseBaseLift_apply, collapseSide_coordinates]
  funext i
  fin_cases k <;> fin_cases i <;> simp [hexLinInv, sideRatio] <;> ring

theorem coordinateProjection_eq_iff (a b : Fin 2 → ℝ) :
    _root_.PeriodTorusHigherHomology.coordinateProjection 2 a =
        _root_.PeriodTorusHigherHomology.coordinateProjection 2 b ↔
      ∃ n : Fin 2 → ℤ, a - b = fun i => (n i : ℝ) := by
  rw [← sub_eq_zero, ← map_sub, _root_.PeriodTorusHigherHomology.coordinateProjection_eq_zero_iff]

/-- An open edge point of the theta graph lies on exactly one edge, with one parameter. -/
theorem collapseBaseEdge_eq [ModelHypotheses] (k k' : Fin 3) (s t : unitInterval)
    (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (h : collapseBaseEdge k (stdSimplexHomeomorphUnitInterval.symm s) =
      collapseBaseEdge k' (stdSimplexHomeomorphUnitInterval.symm t)) : k = k' ∧ s = t := by
  rw [← collapseBaseLift_projection, ← collapseBaseLift_projection, coordinateProjection_eq_iff,
    collapseBaseLift_formula, collapseBaseLift_formula] at h
  obtain ⟨n, hn⟩ := h
  have e0 := congrFun hn 0
  have e1 := congrFun hn 1
  have a0 := sideRatio_pos s hs0
  have a1 := sideRatio_lt_one s hs1
  have b0 := sideRatio_nonneg t
  have b1 := sideRatio_le_one t
  have key : sideRatio s = sideRatio t → s = t := fun e => sideRatio_injective e
  fin_cases k <;> fin_cases k' <;> simp at e0 e1
  · -- (0, 0)
    have l : (n 1 : ℝ) < 1 := by linarith
    have r : (-1 : ℝ) < n 1 := by linarith
    have : n 1 = 0 := by
      have l' : n 1 < 1 := by exact_mod_cast l
      have r' : -1 < n 1 := by exact_mod_cast r
      omega
    rw [this] at e1
    exact ⟨rfl, key (by push_cast at e1; linarith)⟩
  · -- (0, 1)
    have : n 1 = 0 := by
      have l' : n 1 < 1 := by exact_mod_cast (show (n 1 : ℝ) < 1 by linarith)
      have r' : -1 < n 1 := by exact_mod_cast (show (-1 : ℝ) < n 1 by linarith)
      omega
    rw [this] at e1
    push_cast at e1
    have l' : n 0 < 1 := by exact_mod_cast (show (n 0 : ℝ) < 1 by linarith)
    have r' : 0 < n 0 := by exact_mod_cast (show (0 : ℝ) < n 0 by linarith)
    omega
  · -- (0, 2)
    have l' : n 1 < 0 := by exact_mod_cast (show (n 1 : ℝ) < 0 by linarith)
    have r' : -1 < n 1 := by exact_mod_cast (show (-1 : ℝ) < n 1 by linarith)
    omega
  · -- (1, 0)
    have : n 1 = 0 := by
      have l' : n 1 < 1 := by exact_mod_cast (show (n 1 : ℝ) < 1 by linarith)
      have r' : -1 < n 1 := by exact_mod_cast (show (-1 : ℝ) < n 1 by linarith)
      omega
    rw [this] at e1
    push_cast at e1
    have l' : n 0 < 0 := by exact_mod_cast (show (n 0 : ℝ) < 0 by linarith)
    have r' : -1 < n 0 := by exact_mod_cast (show (-1 : ℝ) < n 0 by linarith)
    omega
  · -- (1, 1)
    have : n 0 = 0 := by
      have l' : n 0 < 1 := by exact_mod_cast (show (n 0 : ℝ) < 1 by linarith)
      have r' : -1 < n 0 := by exact_mod_cast (show (-1 : ℝ) < n 0 by linarith)
      omega
    rw [this] at e0
    exact ⟨rfl, key (by push_cast at e0; linarith)⟩
  · -- (1, 2)
    have l' : n 1 < 0 := by exact_mod_cast (show (n 1 : ℝ) < 0 by linarith)
    have r' : -1 < n 1 := by exact_mod_cast (show (-1 : ℝ) < n 1 by linarith)
    omega
  · -- (2, 0)
    have l' : n 1 < 1 := by exact_mod_cast (show (n 1 : ℝ) < 1 by linarith)
    have r' : 0 < n 1 := by exact_mod_cast (show (0 : ℝ) < n 1 by linarith)
    omega
  · -- (2, 1)
    have l' : n 1 < 1 := by exact_mod_cast (show (n 1 : ℝ) < 1 by linarith)
    have r' : 0 < n 1 := by exact_mod_cast (show (0 : ℝ) < n 1 by linarith)
    omega
  · -- (2, 2)
    have : n 0 = 0 := by
      have l' : n 0 < 1 := by exact_mod_cast (show (n 0 : ℝ) < 1 by linarith)
      have r' : -1 < n 0 := by exact_mod_cast (show (-1 : ℝ) < n 0 by linarith)
      omega
    rw [this] at e0
    exact ⟨rfl, key (by push_cast at e0; linarith)⟩

/-- The theta graph `Θ ⊆ T_B`, the union of the three edges. -/
def collapseGraph [ModelHypotheses] : Set TB :=
  {z | ∃ k : Fin 3, ∃ t : unitInterval,
    collapseBaseEdge k (stdSimplexHomeomorphUnitInterval.symm t) = z}

/-- The two vertices `P_B`, `Q_B` of the theta graph. -/
def collapseGraphVertex [ModelHypotheses] (j : Fin 2) : collapseGraph :=
  ⟨collapseBaseEdge 0 (stdSimplexHomeomorphUnitInterval.symm (if j = 0 then 0 else 1)),
    ⟨0, (if j = 0 then 0 else 1), rfl⟩⟩

/-- The `k`-th edge of the theta graph, from `P_B` to `Q_B`. -/
def collapseGraphEdge [ModelHypotheses] (k : Fin 3) :
    Path (collapseGraphVertex 0) (collapseGraphVertex 1) where
  toFun t := ⟨collapseBaseEdge k (stdSimplexHomeomorphUnitInterval.symm t), ⟨k,t,rfl⟩⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (collapseBaseEdge_endpoints k).1
  target' := Subtype.ext (collapseBaseEdge_endpoints k).2

theorem collapseGraph_vertices_ne [ModelHypotheses] :
    collapseBaseEdge 0 (stdSimplexHomeomorphUnitInterval.symm 0) ≠
      collapseBaseEdge 0 (stdSimplexHomeomorphUnitInterval.symm 1) := by
  intro h
  rw [← collapseBaseLift_projection, ← collapseBaseLift_projection, coordinateProjection_eq_iff,
    collapseBaseLift_zero, collapseBaseLift_one] at h
  obtain ⟨n, hn⟩ := h
  have e0 := congrFun hn 0
  simp at e0
  have l' : n 0 < 1 := by exact_mod_cast (show (n 0 : ℝ) < 1 by linarith)
  have r' : 0 < n 0 := by exact_mod_cast (show (0 : ℝ) < n 0 by linarith)
  omega

theorem collapseGraph_isFiniteGraph [ModelHypotheses] :
  SingularHomology.GraphCylinder.IsFiniteGraph 2 collapseGraphVertex
    (fun _ : Fin 3 => 0) (fun _ : Fin 3 => 1) collapseGraphEdge := by
  have hedge : ∀ (e e' : Fin 3) (s t : unitInterval), s ≠ 0 → s ≠ 1 →
      collapseGraphEdge e s = collapseGraphEdge e' t → e = e' ∧ s = t :=
    fun e e' s t hs0 hs1 h => collapseBaseEdge_eq e e' s t hs0 hs1 (congrArg Subtype.val h)
  have hv : ∀ j : Fin 2, collapseGraphVertex j =
      collapseGraphEdge 0 (if j = 0 then 0 else 1) := fun j => rfl
  refine ⟨inferInstance, ?_, ?_, hedge, ?_⟩
  · intro i j hij
    by_contra hne
    apply collapseGraph_vertices_ne
    have h := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hne
    · exact h
    · exact h.symm
    · exact absurd rfl hne
  · rintro ⟨z, k, t, rfl⟩
    exact Or.inr ⟨k, t, rfl⟩
  · intro e t j ht0 ht1 h
    have := (hedge e 0 t _ ht0 ht1 (h.trans (hv j))).2
    split_ifs at this <;> contradiction

end Geometry.Toric.A2
