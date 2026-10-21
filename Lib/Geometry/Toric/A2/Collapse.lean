/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularHomology.Chains
import Lib.Geometry.Toric.A2.Model
import Lib.Geometry.Toric.A2.Normalization
import Lib.Geometry.Toric.A2.PolarSurface
import Lib.Geometry.Toric.A2.Surface

/-!
# The standard collapse and the theta graph

The planar hexagon `|X|, |Y|, |Y - X| ≤ 1` of the positive part of the divisor tiles the plane
under the lattice `Λ = G(ℤ²)`, `G(z) = (2z₁ - z₀, z₁ - 2z₀)`; opposite sides are paired by the six
vectors of gauge two of `Λ`, exactly as the translations by the boundary rays pair opposite boundary
curves of the divisor in the central fibre.  The collapse `c : F = T_B × T_f → W` sends `(z, y)` to
the class of `y · h`, `h` the positive point over `G(z̃ - n)` for a lift `z̃` of `z` and a lattice
point `n` with `G(z̃ - n)` in the hexagon; the base projection `W → T_B` reads off `G⁻¹` of the
hexagon coordinates.  The preimage of the double locus is `Θ × T_f`, and off it `c` is a
homeomorphism.
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2

/-! ### The hexagonal tiling -/

/-- The linear map `z ↦ (2z₁ - z₀, z₁ - 2z₀)` from the base lattice coordinates to the plane of the
hexagon. -/
def hexLin (z : Fin 2 → ℝ) : ℝ × ℝ := (2 * z 1 - z 0, z 1 - 2 * z 0)

/-- Its inverse `P ↦ ((P₁ - 2P₂)/3, (2P₁ - P₂)/3)`. -/
def hexLinInv (P : ℝ × ℝ) : Fin 2 → ℝ := ![(P.1 - 2 * P.2) / 3, (2 * P.1 - P.2) / 3]

theorem hexLinInv_hexLin (z : Fin 2 → ℝ) : hexLinInv (hexLin z) = z := by
  funext i; fin_cases i <;> simp [hexLinInv, hexLin] <;> ring

theorem hexLin_hexLinInv (P : ℝ × ℝ) : hexLin (hexLinInv P) = P := by
  ext <;> simp [hexLinInv, hexLin] <;> ring

theorem hexLin_sub (z z' : Fin 2 → ℝ) : hexLin (z - z') = hexLin z - hexLin z' := by
  ext <;> simp [hexLin] <;> ring

theorem hexLin_add (z z' : Fin 2 → ℝ) : hexLin (z + z') = hexLin z + hexLin z' := by
  ext <;> simp [hexLin] <;> ring

theorem continuous_hexLin : Continuous hexLin := by unfold hexLin; fun_prop

theorem continuous_hexLinInv' : Continuous hexLinInv := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [hexLinInv] <;> fun_prop

theorem hexGauge_neg (p : ℝ × ℝ) : hexGauge (-p) = hexGauge p := by
  unfold hexGauge
  simp only [Prod.fst_neg, Prod.snd_neg, abs_neg]
  rw [show -p.2 - -p.1 = -(p.2 - p.1) by ring, abs_neg]

theorem hexGauge_add_le (p q : ℝ × ℝ) : hexGauge (p + q) ≤ hexGauge p + hexGauge q := by
  unfold hexGauge
  simp only [Prod.fst_add, Prod.snd_add]
  have h1 := abs_add_le p.1 q.1
  have h2 := abs_add_le p.2 q.2
  have h3 := abs_add_le (p.2 - p.1) (q.2 - q.1)
  rw [show p.2 + q.2 - (p.1 + q.1) = p.2 - p.1 + (q.2 - q.1) by ring]
  refine max_le (max_le ?_ ?_) ?_
  · linarith [le_max_left |p.1| |p.2|, le_max_left (max |p.1| |p.2|) |p.2 - p.1|,
      le_max_left |q.1| |q.2|, le_max_left (max |q.1| |q.2|) |q.2 - q.1|]
  · linarith [le_max_right |p.1| |p.2|, le_max_left (max |p.1| |p.2|) |p.2 - p.1|,
      le_max_right |q.1| |q.2|, le_max_left (max |q.1| |q.2|) |q.2 - q.1|]
  · linarith [le_max_right (max |p.1| |p.2|) |p.2 - p.1|, le_max_right (max |q.1| |q.2|) |q.2 - q.1|]

/-- The image of the integer lattice. -/
def hexInt (n : Fin 2 → ℤ) : ℝ × ℝ := hexLin fun i => (n i : ℝ)

/-- Nonzero lattice vectors have gauge at least two. -/
theorem two_le_hexGauge_hexInt {n : Fin 2 → ℤ} (hn : n ≠ 0) : 2 ≤ hexGauge (hexInt n) := by
  unfold hexGauge hexInt hexLin
  simp only
  by_contra h
  push Not at h
  have h1 : |(2 * (n 1 : ℝ) - n 0)| < 2 := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) h
  have h2 : |((n 1 : ℝ) - 2 * n 0)| < 2 := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) h
  have h3 : |((n 1 : ℝ) - 2 * n 0) - (2 * n 1 - n 0)| < 2 := lt_of_le_of_lt (le_max_right _ _) h
  rw [abs_lt] at h1 h2 h3
  have e1 : ((2 * n 1 - n 0 : ℤ) : ℝ) < 2 ∧ (-2 : ℝ) < ((2 * n 1 - n 0 : ℤ) : ℝ) := by
    push_cast; constructor <;> linarith
  have e2 : ((n 1 - 2 * n 0 : ℤ) : ℝ) < 2 ∧ (-2 : ℝ) < ((n 1 - 2 * n 0 : ℤ) : ℝ) := by
    push_cast; constructor <;> linarith
  have e3 : ((-n 0 - n 1 : ℤ) : ℝ) < 2 ∧ (-2 : ℝ) < ((-n 0 - n 1 : ℤ) : ℝ) := by
    push_cast; constructor <;> linarith
  have f1 : (2 * n 1 - n 0 : ℤ) < 2 ∧ -2 < (2 * n 1 - n 0 : ℤ) := ⟨by exact_mod_cast e1.1, by exact_mod_cast e1.2⟩
  have f2 : (n 1 - 2 * n 0 : ℤ) < 2 ∧ -2 < (n 1 - 2 * n 0 : ℤ) := ⟨by exact_mod_cast e2.1, by exact_mod_cast e2.2⟩
  have f3 : (-n 0 - n 1 : ℤ) < 2 ∧ -2 < (-n 0 - n 1 : ℤ) := ⟨by exact_mod_cast e3.1, by exact_mod_cast e3.2⟩
  clear e1 e2 e3
  apply hn
  funext i
  fin_cases i <;> simp <;> omega

/-- Every point of the plane lies in a lattice translate of the hexagon. -/
theorem exists_hexagon_translate (z : Fin 2 → ℝ) :
    ∃ n : Fin 2 → ℤ, hexGauge (hexLin (z - fun i => (n i : ℝ))) ≤ 1 := by
  set P := hexLin z
  set a := ⌊P.1⌋
  set b := ⌊P.2⌋
  have ha : (a : ℝ) ≤ P.1 := Int.floor_le P.1
  have ha' : P.1 < (a : ℝ) + 1 := Int.lt_floor_add_one P.1
  have hb : (b : ℝ) ≤ P.2 := Int.floor_le P.2
  have hb' : P.2 < (b : ℝ) + 1 := Int.lt_floor_add_one P.2
  -- the lattice point of the triangle containing `P`
  have key : ∃ p q : ℤ, (p + q) % 3 = 0 ∧ hexGauge (P - ((p : ℝ), (q : ℝ))) ≤ 1 := by
    have hcases : ∀ p q : ℤ, (p - a = 0 ∨ p - a = 1) → (q - b = 0 ∨ q - b = 1) →
        ((P.1 - a ≥ P.2 - b ∧ ¬ (p - a = 0 ∧ q - b = 1)) ∨ (P.1 - a ≤ P.2 - b ∧ ¬ (p - a = 1 ∧ q - b = 0))) →
        hexGauge (P - ((p : ℝ), (q : ℝ))) ≤ 1 := by
      intro p q hp hq htri
      unfold hexGauge
      simp only [Prod.fst_sub, Prod.snd_sub]
      rcases hp with hp | hp <;> rcases hq with hq | hq
      all_goals
        have hpa : (p : ℝ) = a + (p - a : ℤ) := by push_cast; ring
        have hqb : (q : ℝ) = b + (q - b : ℤ) := by push_cast; ring
        rw [hp] at hpa; rw [hq] at hqb
        simp only [Int.cast_zero, Int.cast_one, add_zero] at hpa hqb
        rw [hpa, hqb]
      all_goals rcases htri with ⟨ht, hn⟩ | ⟨ht, hn⟩
      all_goals first
        | (exfalso; exact hn ⟨hp, hq⟩)
        | (refine max_le (max_le ?_ ?_) ?_ <;> rw [abs_le] <;> constructor <;> linarith)
    have hres : (a + b) % 3 = 0 ∨ (a + b) % 3 = 1 ∨ (a + b) % 3 = 2 := by omega
    by_cases hlow : P.2 - b ≤ P.1 - a
    · rcases hres with h | h | h
      · exact ⟨a, b, h, hcases a b (by omega) (by omega) (Or.inl ⟨hlow, by omega⟩)⟩
      · exact ⟨a + 1, b + 1, by omega, hcases _ _ (by omega) (by omega) (Or.inl ⟨hlow, by omega⟩)⟩
      · exact ⟨a + 1, b, by omega, hcases _ _ (by omega) (by omega) (Or.inl ⟨hlow, by omega⟩)⟩
    · push Not at hlow
      rcases hres with h | h | h
      · exact ⟨a, b, h, hcases a b (by omega) (by omega) (Or.inr ⟨hlow.le, by omega⟩)⟩
      · exact ⟨a + 1, b + 1, by omega, hcases _ _ (by omega) (by omega) (Or.inr ⟨hlow.le, by omega⟩)⟩
      · exact ⟨a, b + 1, by omega, hcases _ _ (by omega) (by omega) (Or.inr ⟨hlow.le, by omega⟩)⟩
  obtain ⟨p, q, hpq, hg⟩ := key
  refine ⟨![(p - 2 * q) / 3, (2 * p - q) / 3], ?_⟩
  have hdiv1 : (3 : ℤ) ∣ p - 2 * q := by omega
  have hdiv2 : (3 : ℤ) ∣ 2 * p - q := by omega
  have e : hexLin (z - fun i => ((![(p - 2 * q) / 3, (2 * p - q) / 3] : Fin 2 → ℤ) i : ℝ)) =
      P - ((p : ℝ), (q : ℝ)) := by
    rw [hexLin_sub]
    congr 1
    obtain ⟨u, hu⟩ := hdiv1
    obtain ⟨v, hv⟩ := hdiv2
    have hu' : (p - 2 * q) / 3 = u := by omega
    have hv' : (2 * p - q) / 3 = v := by omega
    have hp : (p : ℝ) = 2 * v - u := by
      have : p = 2 * v - u := by omega
      exact_mod_cast this
    have hq : (q : ℝ) = v - 2 * u := by
      have : q = v - 2 * u := by omega
      exact_mod_cast this
    ext <;> simp [hexLin, hu', hv', hp, hq]
  rw [e]; exact hg

/-- The six lattice vectors pairing opposite sides of the hexagon. -/
def sidePair : Fin 6 → Fin 2 → ℤ := ![![0,1],![1,1],![1,0],![0,-1],![-1,-1],![-1,0]]

/-- The side of the hexagon facing the `k`-th boundary ray. -/
def onSide (k : Fin 6) (P : ℝ × ℝ) : Prop :=
  ![P.1 = -1, P.2 - P.1 = 1, P.2 = 1, P.1 = 1, P.2 - P.1 = -1, P.2 = -1] k

/-- Two points of the hexagon differing by a nonzero lattice vector lie on opposite sides, paired by
one of the six vectors of gauge two. -/
theorem hexagon_translate_cases {P : ℝ × ℝ} {n : Fin 2 → ℤ} (hP : hexGauge P ≤ 1)
    (hP' : hexGauge (P + hexInt n) ≤ 1) (hn : n ≠ 0) : ∃ k, n = sidePair k ∧ onSide k P := by
  have h2 := two_le_hexGauge_hexInt hn
  have hle : hexGauge (hexInt n) ≤ 2 := by
    have := hexGauge_add_le (-P) (P + hexInt n)
    rw [hexGauge_neg, neg_add_cancel_left] at this
    linarith
  unfold hexGauge at hP hP' hle
  simp only [hexInt, hexLin, Prod.fst_add, Prod.snd_add, max_le_iff, abs_le] at hP hP' hle
  obtain ⟨⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩, ⟨c1, c2⟩⟩ := hP
  obtain ⟨⟨⟨d1, d2⟩, ⟨e1, e2⟩⟩, ⟨f1, f2⟩⟩ := hP'
  obtain ⟨⟨⟨g1, g2⟩, ⟨i1, i2⟩⟩, ⟨j1, j2⟩⟩ := hle
  have r1 : ((2 * n 1 - n 0 : ℤ) : ℝ) ≤ 2 ∧ (-2 : ℝ) ≤ ((2 * n 1 - n 0 : ℤ) : ℝ) := by
    push_cast; constructor <;> linarith
  have r2 : ((n 1 - 2 * n 0 : ℤ) : ℝ) ≤ 2 ∧ (-2 : ℝ) ≤ ((n 1 - 2 * n 0 : ℤ) : ℝ) := by
    push_cast; constructor <;> linarith
  have r3 : ((-n 0 - n 1 : ℤ) : ℝ) ≤ 2 ∧ (-2 : ℝ) ≤ ((-n 0 - n 1 : ℤ) : ℝ) := by
    push_cast; constructor <;> linarith
  have k1 : (2 * n 1 - n 0 : ℤ) ≤ 2 ∧ -2 ≤ (2 * n 1 - n 0 : ℤ) := ⟨by exact_mod_cast r1.1, by exact_mod_cast r1.2⟩
  have k2 : (n 1 - 2 * n 0 : ℤ) ≤ 2 ∧ -2 ≤ (n 1 - 2 * n 0 : ℤ) := ⟨by exact_mod_cast r2.1, by exact_mod_cast r2.2⟩
  have k3 : (-n 0 - n 1 : ℤ) ≤ 2 ∧ -2 ≤ (-n 0 - n 1 : ℤ) := ⟨by exact_mod_cast r3.1, by exact_mod_cast r3.2⟩
  clear r1 r2 r3
  have hn0 : n 0 = -1 ∨ n 0 = 0 ∨ n 0 = 1 := by omega
  have hn1 : n 1 = -1 ∨ n 1 = 0 ∨ n 1 = 1 := by omega
  have hnn : n = ![n 0, n 1] := by funext i; fin_cases i <;> rfl
  rcases hn0 with h0 | h0 | h0 <;> rcases hn1 with h1 | h1 | h1 <;>
    simp only [h0, h1, Int.cast_neg, Int.cast_one, Int.cast_zero] at d1 d2 e1 e2 f1 f2
  · exact ⟨4, by rw [hnn, h0, h1]; rfl, show P.2 - P.1 = -1 by linarith⟩
  · exact ⟨5, by rw [hnn, h0, h1]; rfl, show P.2 = -1 by linarith⟩
  · exfalso; omega
  · exact ⟨3, by rw [hnn, h0, h1]; rfl, show P.1 = 1 by linarith⟩
  · exfalso; apply hn; rw [hnn, h0, h1]; funext i; fin_cases i <;> rfl
  · exact ⟨0, by rw [hnn, h0, h1]; rfl, show P.1 = -1 by linarith⟩
  · exfalso; omega
  · exact ⟨2, by rw [hnn, h0, h1]; rfl, show P.2 = 1 by linarith⟩
  · exact ⟨1, by rw [hnn, h0, h1]; rfl, show P.2 - P.1 = 1 by linarith⟩

/-! ### Opposite sides of the positive hexagon -/

/-- The two exceptional coordinates fixed along the `k`-th boundary curve, and their values. -/
def fixA : Fin 6 → Fin 3 := ![0,0,1,0,0,1]
def fixB : Fin 6 → Fin 3 := ![1,2,2,1,2,2]
/-- The vanishing coordinate index of the fixed exceptional coordinates (`0` for `[0 : 1]`,
`1` for `[1 : 0]`). -/
def idxA : Fin 6 → Fin 2 := ![0,0,0,1,1,1]
def idxB : Fin 6 → Fin 2 := ![1,1,1,0,0,0]

theorem curveMap_fixed_lines (k : Fin 6) (p : CP 1) :
    ((blowupMap (curveMap k p)).1.2 (fixA k)).rep (idxA k) = 0 ∧
    ((blowupMap (curveMap k p)).1.2 (fixB k)).rep (idxB k) = 0 := by
  rcases mem_range_projectiveNorth_or_south p with ⟨z, rfl⟩ | ⟨w, rfl⟩
  · rw [curveMap_north, curveNorthPt, blowupMap_facePoint_lines, blowupMap_facePoint_lines,
      rep_projMk_eq_zero_iff, rep_projMk_eq_zero_iff]
    fin_cases k <;> simp [fullLineVec, lineW, thirdVec, chartLine, sideIndex, otherIndex, curveNorth,
      curveNorthPos, fixA, fixB, idxA, idxB]
  · rw [curveMap_south, curveSouthPt, blowupMap_facePoint_lines, blowupMap_facePoint_lines,
      rep_projMk_eq_zero_iff, rep_projMk_eq_zero_iff]
    fin_cases k <;> simp [fullLineVec, lineW, thirdVec, chartLine, sideIndex, otherIndex, curveSouth,
      curveSouthPos, fixA, fixB, idxA, idxB]

theorem lam_of_rep_zero (i : Fin 3) (s : S) (e : Fin 2)
    (h : (projCharMap (blowupChar i) (blowupChar_admissible i) s).rep e = 0) :
    lam i s = if e = 0 then 0 else 1 := by
  fin_cases e
  · exact (lam_eq_zero_iff i s).mpr h
  · exact (lam_eq_one_iff i s).mpr h

theorem deck_curveMap_opposite (k : Fin 6) (p : CP 1) :
    deck (oppShift k) (curveMap k p).1 = (curveMap (k+3) p).1 := by
  rcases mem_range_projectiveNorth_or_south p with ⟨z, rfl⟩ | ⟨w, rfl⟩
  · rw [curveMap_north, curveMap_north]; exact curveNorthPt_opposite k z
  · rw [curveMap_south, curveMap_south]; exact curveSouthPt_opposite k w

theorem freeLine_add_three (k : Fin 6) : freeLine (k+3) = freeLine k := by
  fin_cases k <;> rfl

/-- The hexagon coordinates of opposite boundary points differ by the pairing vector. -/
theorem hexagonCoords_curveMap_opposite (k : Fin 6) (p : CP 1) :
    hexagonCoords (curveMap (k+3) p) = hexagonCoords (curveMap k p) + hexInt (sidePair k) := by
  have hA := curveMap_fixed_lines k p
  have hB := curveMap_fixed_lines (k+3) p
  have l1 := lam_of_rep_zero _ _ _ hA.1
  have l2 := lam_of_rep_zero _ _ _ hA.2
  have l3 := lam_of_rep_zero _ _ _ hB.1
  have l4 := lam_of_rep_zero _ _ _ hB.2
  have hf : lam (freeLine k) (curveMap (k+3) p) = lam (freeLine k) (curveMap k p) := by
    unfold lam
    have e1 := curveMap_freeLine k p
    have e2 := curveMap_freeLine (k+3) p
    rw [freeLine_add_three] at e2
    show lineRatio ((blowupMap (curveMap (k+3) p)).1.2 (freeLine k)) =
      lineRatio ((blowupMap (curveMap k p)).1.2 (freeLine k))
    rw [e1, e2]
  fin_cases k <;>
    simp [fixA, fixB, idxA, idxB, freeLine] at l1 l2 l3 l4 hf <;>
    refine Prod.ext ?_ ?_ <;>
    simp [hexagonCoords, hexInt, hexLin, sidePair, l1, l2, l3, l4, hf] <;> ring

/-- The vanishing of a representative coordinate of an exceptional coordinate, read on the cone of
the canonical representative. -/
theorem rep_eq_zero_iff_cone (s : S) (i : Fin 3) (e : Fin 2) :
    (projCharMap (blowupChar i) (blowupChar_admissible i) s).rep e = 0 ↔
      ∃ l, decide ((Quotient.out s.1).2 l = 0) = true ∧ ∃ m,
        pair (blowupChar i m) (ray (Quotient.out s.1).1 l) <
          pair (blowupChar i e) (ray (Quotient.out s.1).1 l) := by
  rw [← not_not (a := _ = 0), ← Ne, projCharMap_rep_ne_zero_iff]
  unfold IsMinIndex
  push Not
  constructor
  · rintro ⟨v, hv, m, hm⟩
    rw [← zeroRays_out] at hv
    obtain ⟨l, hl, rfl⟩ := hv
    exact ⟨l, by simpa using hl, m, hm⟩
  · rintro ⟨l, hl, m, hm⟩
    refine ⟨_, ?_, m, hm⟩
    rw [← zeroRays_out]
    exact ⟨l, by simpa using hl, rfl⟩

/-- On a cone containing `(0,0,1)`, the two fixed exceptional coordinates of the `k`-th curve force
its ray. -/
theorem cone_lines_curve (σ : Tri) (i₀ : Fin 3) (h : ray σ i₀ = ![0,0,1]) :
    ∀ z : Fin 3 → Bool, z i₀ = true → ∀ k : Fin 6,
      (∃ l, z l = true ∧ ∃ m, pair (blowupChar (fixA k) m) (ray σ l) <
        pair (blowupChar (fixA k) (idxA k)) (ray σ l)) →
      (∃ l, z l = true ∧ ∃ m, pair (blowupChar (fixB k) m) (ray σ l) <
        pair (blowupChar (fixB k) (idxB k)) (ray σ l)) →
      ∃ l, z l = true ∧ ray σ l = bray k := by
  rcases ray_eq_v0_cases σ i₀ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ <;> decide

/-- A point of the divisor whose two fixed exceptional coordinates are those of the `k`-th curve
lies on it. -/
theorem mem_boundaryCurve_of_fixed (s : S) (k : Fin 6)
    (hA : (projCharMap (blowupChar (fixA k)) (blowupChar_admissible _) s).rep (idxA k) = 0)
    (hB : (projCharMap (blowupChar (fixB k)) (blowupChar_admissible _) s).rep (idxB k) = 0) :
    s ∈ boundaryCurve k := by
  set p := Quotient.out s.1
  have hp : ![0,0,1] ∈ zeroRays p := by rw [zeroRays_out]; exact s.2
  obtain ⟨i₀, hi0, hi⟩ := hp
  rw [rep_eq_zero_iff_cone] at hA hB
  obtain ⟨l, hl, e⟩ := cone_lines_curve p.1 i₀ hi (fun l => decide (p.2 l = 0)) (by simpa using hi0) k hA hB
  show bray k ∈ zeroRaySet s.1
  rw [← zeroRays_out, ← e]
  exact ⟨l, by simpa using hl, rfl⟩

theorem rep_zero_of_lam (i : Fin 3) (s : S) (e : Fin 2) (h : lam i s = if e = 0 then 0 else 1) :
    (projCharMap (blowupChar i) (blowupChar_admissible i) s).rep e = 0 := by
  fin_cases e
  · exact (lam_eq_zero_iff i s).mp (by simpa using h)
  · exact (lam_eq_one_iff i s).mp (by simpa using h)

theorem lam_fixed_of_onSide (s : S) (k : Fin 6) (hk : onSide k (hexagonCoords s)) :
    lam (fixA k) s = (if idxA k = 0 then 0 else 1) ∧ lam (fixB k) s = (if idxB k = 0 then 0 else 1) := by
  have b := fun i => lam_nonneg i s
  have c := fun i => lam_le_one i s
  have h0 := b 0; have h1 := b 1; have h2 := b 2
  have h0' := c 0; have h1' := c 1; have h2' := c 2
  fin_cases k <;> simp [onSide, hexagonCoords, fixA, fixB, idxA, idxB] at hk ⊢ <;>
    constructor <;> linarith

/-- A positive point on the `k`-th side of the planar hexagon lies on the `k`-th boundary curve. -/
theorem mem_boundaryCurve_of_onSide (h : Hexagon) (k : Fin 6) (hk : onSide k (hexagonCoords h.1)) :
    h.1 ∈ boundaryCurve k := by
  obtain ⟨hA, hB⟩ := lam_fixed_of_onSide h.1 k hk
  exact mem_boundaryCurve_of_fixed h.1 k (rep_zero_of_lam _ _ _ hA) (rep_zero_of_lam _ _ _ hB)

/-! ### Translations of positive points -/

theorem dualChar_shift_apply (μ : L) (σ : Tri) (k : Fin 3) (j : Fin 3) (hj : j ≠ 2) :
    dualChar (shift μ σ) k j = dualChar σ k j := by
  rcases σ with ⟨a, b, c⟩
  cases c <;> fin_cases k <;> fin_cases j <;> simp_all [dualChar, shift]

theorem torusPhase_dualChar_shift (y : Tf) (μ : L) (σ : Tri) (k : Fin 3) :
    torusPhase y (dualChar (shift μ σ) k) = torusPhase y (dualChar σ k) := by
  unfold torusPhase
  rw [dualChar_shift_apply μ σ k 0 (by decide), dualChar_shift_apply μ σ k 1 (by decide)]

/-- Translations commute with the torus action. -/
theorem deck_torusAct (μ : L) (y : Tf) (p : Y) : deck μ (torusAct y p) = torusAct y (deck μ p) := by
  rw [← chart_out p, torusAct_chart, deck_chart, deck_chart, torusAct_chart]
  congr 1
  funext k
  rw [torusPhase_dualChar_shift]

/-- A translate of a positive point lying in the divisor is positive. -/
theorem deck_mem_positive (h : Hexagon) (μ : L) (hS : ![0,0,1] ∈ zeroRaySet (deck μ h.1.1)) :
    (⟨deck μ h.1.1, hS⟩ : S) ∈ positiveSurface := by
  obtain ⟨σ, x, hx, hxs⟩ := h.2
  refine ⟨shift μ σ, x, hx, ?_⟩
  show chart (shift μ σ) x = deck μ h.1.1
  rw [← hxs, deck_chart]

/-- Positive points with hexagon coordinates differing by a nonzero lattice vector are opposite
boundary points. -/
theorem hexagon_pair (h h' : Hexagon) {n : Fin 2 → ℤ} (hn : n ≠ 0)
    (e : hexagonCoords h'.1 = hexagonCoords h.1 + hexInt n) :
    ∃ k, n = sidePair k ∧ h.1 ∈ boundaryCurve k ∧ h'.1.1 = deck (oppShift k) h.1.1 := by
  have hP := hexGauge_le_one_of_mem (hexagonCoords_mem h)
  have hP' := hexGauge_le_one_of_mem (hexagonCoords_mem h')
  rw [e] at hP'
  obtain ⟨k, rfl, hk⟩ := hexagon_translate_cases hP hP' hn
  have hD := mem_boundaryCurve_of_onSide h k hk
  have hD' := hD
  rw [← range_curveMap] at hD'
  obtain ⟨p, hp⟩ := hD'
  have hdeck : deck (oppShift k) h.1.1 = (curveMap (k+3) p).1 := by
    rw [← hp]; exact deck_curveMap_opposite k p
  have hS : ![0,0,1] ∈ zeroRaySet (deck (oppShift k) h.1.1) := by rw [hdeck]; exact (curveMap (k+3) p).2
  have hpos := deck_mem_positive h (oppShift k) hS
  have hF : hexagonCoords (⟨deck (oppShift k) h.1.1, hS⟩ : S) = hexagonCoords h'.1 := by
    have : (⟨deck (oppShift k) h.1.1, hS⟩ : S) = curveMap (k+3) p := Subtype.ext hdeck
    rw [this, hexagonCoords_curveMap_opposite, hp, e]
  have := hexagonCoords_injective (a₁ := ⟨_, hpos⟩) (a₂ := h') hF
  exact ⟨k, rfl, hD, (congrArg (fun x : Hexagon => x.1.1) this).symm⟩

/-- The polar points over the two positive points of a translation pair have the same image in
the central fibre. -/
theorem normalization_polar_deck [ModelHypotheses] (h h' : Hexagon) (μ : L)
    (e : h'.1.1 = deck μ h.1.1) (y : Tf) :
    normalization (polarSurface (h, y)) = normalization (polarSurface (h', y)) := by
  refine normalization_eq_of_deck μ ?_
  rw [polarSurface_apply, polarSurface_apply, e, deck_torusAct]

/-- Points of the positive part times the torus with the same image in the central fibre: the
positive points are equal or opposite boundary points, and the torus elements are related by
the translation. -/
theorem polar_fibre [ModelHypotheses] (h h' : Hexagon) (y y' : Tf)
    (e : normalization (polarSurface (h, y)) = normalization (polarSurface (h', y'))) :
    ∃ μ : L, h'.1.1 = deck μ h.1.1 ∧ torusAct (y - y') (deck μ h.1.1) = h'.1.1 ∧
      (μ = 0 ∨ ∃ k, μ = oppShift k ∧ h.1 ∈ boundaryCurve k) := by
  obtain ⟨μ, hμ⟩ := exists_deck_of_normalization_eq e
  rw [polarSurface_apply, polarSurface_apply, deck_torusAct] at hμ
  have h2 : torusAct (y - y') (deck μ h.1.1) = h'.1.1 := by
    have := congrArg (torusAct (-y')) hμ
    rwa [torusAct_add, torusAct_add, neg_add_cancel, torusAct_zero, add_comm,
      ← sub_eq_add_neg] at this
  have hS : ![0,0,1] ∈ zeroRaySet (deck μ h.1.1) := by
    rw [← zeroRaySet_torusAct (y - y'), h2]; exact h'.1.2
  obtain ⟨σ, x, hx, hxs0⟩ := deck_mem_positive h μ hS
  have hxs : chart σ x = deck μ h.1.1 := hxs0
  obtain ⟨σ', x', hx', hxs'⟩ := h'.2
  have hY : deck μ h.1.1 = h'.1.1 := by
    have e2 := h2
    rw [← hxs, ← hxs'] at e2
    rw [← hxs, ← hxs']
    exact (positive_torusAct_eq hx hx' e2).1
  refine ⟨μ, hY.symm, h2, ?_⟩
  by_cases hμ0 : μ = 0
  · exact Or.inl hμ0
  · right
    have hv : translateRay (-μ) ![0,0,1] ∈ zeroRaySet h.1.1 := by
      have := hS
      rw [zeroRaySet_deck] at this
      obtain ⟨v, hv, hv0⟩ := this
      convert hv using 1
      rw [← hv0]
      have hv2 := zeroRaySet_two hv
      ext j; fin_cases j <;> simp [translateRay, hv2]
    obtain ⟨τ, i, x0, hi, hx0⟩ := exists_cone h.1
    obtain ⟨l, hl⟩ := zeroRaySet_mem_cone hx0 hv
    have hne : ray τ l ≠ ![0,0,1] := by
      rw [hl]; intro h0
      have a0 := congrFun h0 0; have a1 := congrFun h0 1
      simp [translateRay] at a0 a1
      exact hμ0 (by ext j; fin_cases j <;> simp [a0, a1])
    obtain ⟨k, hk⟩ := cone_ray_boundary τ i hi l hne
    refine ⟨k, ?_, ?_⟩
    · rw [hl] at hk
      have a0 := congrFun hk 0; have a1 := congrFun hk 1
      simp [translateRay, bray] at a0 a1
      ext j; fin_cases j <;> simp [oppShift] <;> linarith
    · show bray k ∈ zeroRaySet h.1.1
      rw [← hk, hl]; exact hv

/-! ### The quotient of the positive part times the torus -/

/-- The map `H × T_f → W`, `(h, y) ↦ ν(y · h)`. -/
def polarQ [ModelHypotheses] : C(Hexagon × Tf, W) := normalization.comp polarSurface

instance compactSpace_Tf : CompactSpace Tf := inferInstanceAs (CompactSpace (Fin 2 → AddCircle (1:ℝ)))

theorem polarQ_surjective [ModelHypotheses] : Function.Surjective polarQ :=
  normalization_surjective.comp polarSurface_surjective

theorem isQuotientMap_polarQ [ModelHypotheses] : IsQuotientMap polarQ :=
  IsClosedMap.isQuotientMap polarQ.continuous.isClosedMap polarQ.continuous polarQ_surjective

/-- The planar coordinates of the base point of a positive point. -/
def baseCoord (h : Hexagon) : Fin 2 → ℝ := hexLinInv (hexagonCoords h.1)

theorem hexLinInv_add_hexInt (P : ℝ × ℝ) (n : Fin 2 → ℤ) :
    hexLinInv (P + hexInt n) = hexLinInv P + fun i => (n i : ℝ) := by
  funext i; fin_cases i <;> simp [hexLinInv, hexInt, hexLin] <;> ring

theorem coordinateProjection_add_int (z : Fin 2 → ℝ) (n : Fin 2 → ℤ) :
    PeriodTorusHigherHomology.coordinateProjection 2 (z + fun i => (n i : ℝ)) =
      PeriodTorusHigherHomology.coordinateProjection 2 z := by
  rw [map_add, add_eq_left, PeriodTorusHigherHomology.coordinateProjection_eq_zero_iff]
  exact ⟨n, rfl⟩

theorem baseCoord_fibre [ModelHypotheses] (h h' : Hexagon) (y y' : Tf)
    (e : polarQ (h, y) = polarQ (h', y')) :
    PeriodTorusHigherHomology.coordinateProjection 2 (baseCoord h) =
      PeriodTorusHigherHomology.coordinateProjection 2 (baseCoord h') := by
  obtain ⟨μ, hμ, -, hcase⟩ := polar_fibre h h' y y' e
  rcases hcase with rfl | ⟨k, rfl, hk⟩
  · rw [deck_zero_apply] at hμ
    have : h' = h := Subtype.ext (Subtype.ext hμ)
    rw [this]
  · have hk' := hk
    rw [← range_curveMap] at hk'
    obtain ⟨p, hp⟩ := hk'
    have hh' : h'.1 = curveMap (k+3) p := Subtype.ext (by rw [hμ, ← hp, deck_curveMap_opposite])
    have hF : hexagonCoords h'.1 = hexagonCoords h.1 + hexInt (sidePair k) := by
      rw [hh', hexagonCoords_curveMap_opposite, hp]
    unfold baseCoord
    rw [hF, hexLinInv_add_hexInt, coordinateProjection_add_int]

def baseProjection [ModelHypotheses] : C(W,TB) :=
  isQuotientMap_polarQ.lift
    ⟨fun q => PeriodTorusHigherHomology.coordinateProjection 2 (baseCoord q.1),
      (PeriodTorusHigherHomology.coordinateProjection_continuous 2).comp
        ((continuous_hexLinInv'.comp ((((continuous_lam 0).sub (continuous_lam 1)).prodMk
          ((continuous_lam 2).sub (continuous_lam 1))).comp continuous_subtype_val)).comp continuous_fst)⟩
    (fun a b e => baseCoord_fibre a.1 b.1 a.2 b.2 e)

/-! ### The collapse -/

/-- The positive point with given hexagon coordinates. -/
def hexInv [ModelHypotheses] (P : hexagonRegion) : Hexagon := hexagonHomeo.symm P

theorem hexagonCoords_hexInv [ModelHypotheses] (P : hexagonRegion) : hexagonCoords (hexInv P).1 = P.1 := by
  have := congrArg Subtype.val (hexagonHomeo.apply_symm_apply P)
  rwa [hexagonHomeo_apply] at this

theorem hexInv_hexagonCoords [ModelHypotheses] (h : Hexagon) :
    hexInv ⟨hexagonCoords h.1, hexagonCoords_mem h⟩ = h := by
  apply hexagonHomeo.injective
  rw [hexInv, Homeomorph.apply_symm_apply]
  exact Subtype.ext (hexagonHomeo_apply h).symm

theorem hexLin_sub_int_mem (z : Fin 2 → ℝ) : ∃ n : Fin 2 → ℤ,
    hexLin (z - fun i => (n i : ℝ)) ∈ hexagonRegion := by
  obtain ⟨n, hn⟩ := exists_hexagon_translate z
  exact ⟨n, by rw [hexagonRegion_eq]; exact hn⟩

/-- The value of the collapse over a lift: independent of the lattice point. -/
theorem collapseLift_eq [ModelHypotheses] (z : Fin 2 → ℝ) (y : Tf) (n n' : Fin 2 → ℤ)
    (hn : hexLin (z - fun i => (n i : ℝ)) ∈ hexagonRegion)
    (hn' : hexLin (z - fun i => (n' i : ℝ)) ∈ hexagonRegion) :
    polarQ (hexInv ⟨_, hn⟩, y) = polarQ (hexInv ⟨_, hn'⟩, y) := by
  by_cases e : n = n'
  · subst e; rfl
  · have hd : n - n' ≠ 0 := sub_ne_zero.mpr e
    have hF : hexagonCoords (hexInv ⟨_, hn'⟩).1 = hexagonCoords (hexInv ⟨_, hn⟩).1 + hexInt (n - n') := by
      rw [hexagonCoords_hexInv, hexagonCoords_hexInv, hexInt, ← hexLin_add]
      show hexLin _ = hexLin _
      congr 1
      funext i
      simp
    obtain ⟨k, -, -, hk⟩ := hexagon_pair _ _ hd hF
    exact normalization_polar_deck _ _ _ hk y

/-- The collapse on the lift `ℝ² × T_f`. -/
def collapseLift [ModelHypotheses] (q : (Fin 2 → ℝ) × Tf) : W :=
  polarQ (hexInv ⟨_, (hexLin_sub_int_mem q.1).choose_spec⟩, q.2)

theorem collapseLift_eq_of_mem [ModelHypotheses] (q : (Fin 2 → ℝ) × Tf) (n : Fin 2 → ℤ)
    (hn : hexLin (q.1 - fun i => (n i : ℝ)) ∈ hexagonRegion) :
    collapseLift q = polarQ (hexInv ⟨_, hn⟩, q.2) :=
  collapseLift_eq q.1 q.2 _ n _ hn

/-- The cells of the hexagonal tiling, times the torus. -/
def collapseCell (n : Fin 2 → ℤ) : Set ((Fin 2 → ℝ) × Tf) :=
  {q | hexLin (q.1 - fun i => (n i : ℝ)) ∈ hexagonRegion}

theorem isClosed_collapseCell (n : Fin 2 → ℤ) : IsClosed (collapseCell n) :=
  isCompact_hexagonRegion.isClosed.preimage
    (continuous_hexLin.comp (continuous_fst.sub continuous_const))

/-- Points of the hexagon have coordinates bounded by one. -/
theorem abs_hexLinInv_le {P : ℝ × ℝ} (hP : P ∈ hexagonRegion) (i : Fin 2) : |hexLinInv P i| ≤ 1 := by
  obtain ⟨h1, h2, h3⟩ := hP
  rw [abs_le] at h1 h2 h3 ⊢
  fin_cases i <;> simp [hexLinInv] <;> constructor <;> linarith

theorem locallyFinite_collapseCell : LocallyFinite collapseCell := by
  intro q
  refine ⟨Metric.ball q.1 1 ×ˢ univ, prod_mem_nhds (Metric.ball_mem_nhds _ one_pos) Filter.univ_mem, ?_⟩
  refine Set.Finite.subset (Set.Finite.pi (t := fun i => Set.Icc (⌊q.1 i⌋ - 2) (⌈q.1 i⌉ + 2))
    fun i => Set.finite_Icc _ _) ?_
  rintro n ⟨r, hr1, hr2, -⟩
  intro i _
  have hb := abs_hexLinInv_le hr1 i
  rw [hexLinInv_hexLin] at hb
  have hd : dist r.1 q.1 < 1 := hr2
  have hdi : |r.1 i - q.1 i| < 1 := by
    have := (dist_le_pi_dist r.1 q.1 i).trans_lt hd
    rwa [Real.dist_eq] at this
  simp only [Pi.sub_apply] at hb
  rw [abs_le] at hb
  rw [abs_lt] at hdi
  have hf := Int.floor_le (q.1 i)
  have hf' := Int.lt_floor_add_one (q.1 i)
  have hc := Int.le_ceil (q.1 i)
  have hc' := Int.ceil_lt_add_one (q.1 i)
  constructor
  · have : ((⌊q.1 i⌋ - 2 : ℤ) : ℝ) ≤ n i := by push_cast; linarith
    exact_mod_cast this
  · have : (n i : ℝ) ≤ ((⌈q.1 i⌉ + 2 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this

theorem continuous_collapseLift [ModelHypotheses] : Continuous collapseLift := by
  refine locallyFinite_collapseCell.continuous ?_ isClosed_collapseCell fun n => ?_
  · refine eq_univ_of_forall fun q => ?_
    obtain ⟨n, hn⟩ := hexLin_sub_int_mem q.1
    exact mem_iUnion.mpr ⟨n, hn⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (collapseCell n).domRestrict collapseLift = fun q : collapseCell n =>
        polarQ (hexInv ⟨_, q.2⟩, q.1.2) := by
      funext q
      exact collapseLift_eq_of_mem q.1 n q.2
    rw [this]
    refine polarQ.continuous.comp (Continuous.prodMk ?_ (continuous_snd.comp continuous_subtype_val))
    refine hexagonHomeo.symm.continuous.comp ?_
    exact ((continuous_hexLin.comp ((continuous_fst.comp continuous_subtype_val).sub
      continuous_const))).subtype_mk _

theorem collapseLift_add_int [ModelHypotheses] (z : Fin 2 → ℝ) (m : Fin 2 → ℤ) (y : Tf) :
    collapseLift (z + (fun i => (m i : ℝ)), y) = collapseLift (z, y) := by
  obtain ⟨n, hn⟩ := hexLin_sub_int_mem z
  have hn' : hexLin ((z + fun i => (m i : ℝ)) - fun i => ((n + m) i : ℝ)) ∈ hexagonRegion := by
    convert hn using 2
    funext i; simp only [Pi.sub_apply, Pi.add_apply, Int.cast_add]; ring
  rw [collapseLift_eq_of_mem _ (n + m) hn', collapseLift_eq_of_mem (z, y) n hn]
  have e : (⟨_, hn'⟩ : hexagonRegion) = ⟨_, hn⟩ := Subtype.ext (by
    show hexLin _ = hexLin _
    congr 1; funext i; simp only [Pi.sub_apply, Pi.add_apply, Int.cast_add]; ring)
  rw [e]

/-- The covering `ℝ² × T_f → T_B × T_f`. -/
def baseLiftMap : C((Fin 2 → ℝ) × Tf, TB × Tf) :=
  ⟨Prod.map (PeriodTorusHigherHomology.coordinateProjection 2) (id : Tf → Tf),
    ((PeriodTorusHigherHomology.coordinateProjection_continuous 2).comp continuous_fst).prodMk
      continuous_snd⟩

theorem isQuotientMap_baseLift : IsQuotientMap baseLiftMap := by
  have h2 : IsOpenQuotientMap (PeriodTorusHigherHomology.coordinateProjection 2) :=
    ⟨PeriodTorusHigherHomology.coordinateProjection_surjective 2,
      PeriodTorusHigherHomology.coordinateProjection_continuous 2,
      IsOpenMap.piMap (fun _ => QuotientAddGroup.isOpenMap_coe)
        (Filter.Eventually.of_forall fun _ => QuotientAddGroup.mk_surjective)⟩
  exact (h2.prodMap IsOpenQuotientMap.id).isQuotientMap

/-- The collapse on `T_B × T_f`. -/
def collapseProd [ModelHypotheses] : C(TB × Tf, W) :=
  isQuotientMap_baseLift.lift ⟨collapseLift, continuous_collapseLift⟩ (by
    rintro ⟨z, y⟩ ⟨z', y'⟩ e
    have e1 : PeriodTorusHigherHomology.coordinateProjection 2 z = PeriodTorusHigherHomology.coordinateProjection 2 z' :=
      congrArg Prod.fst e
    have e2 : y = y' := congrArg Prod.snd e
    clear e
    subst e2
    have : PeriodTorusHigherHomology.coordinateProjection 2 (z' - z) = 0 := by rw [map_sub, e1, sub_self]
    obtain ⟨m, hm⟩ := (PeriodTorusHigherHomology.coordinateProjection_eq_zero_iff 2 _).mp this
    have hz' : z' = z + fun i => (m i : ℝ) := by rw [← hm]; abel
    show collapseLift (z, y) = collapseLift (z', y)
    rw [hz', collapseLift_add_int])

theorem collapseProd_lift [ModelHypotheses] (z : Fin 2 → ℝ) (y : Tf) :
    collapseProd (PeriodTorusHigherHomology.coordinateProjection 2 z, y) = collapseLift (z, y) := by
  show (collapseProd.comp baseLiftMap) (z, y) = _
  exact DFunLike.congr_fun (isQuotientMap_baseLift.lift_comp _ _) (z, y)

theorem baseProjection_polarQ [ModelHypotheses] (h : Hexagon) (y : Tf) :
    baseProjection (polarQ (h, y)) = PeriodTorusHigherHomology.coordinateProjection 2 (baseCoord h) := by
  show (baseProjection.comp polarQ) (h, y) = _
  exact DFunLike.congr_fun (isQuotientMap_polarQ.lift_comp _ _) (h, y)

/-- The collapse over a lift is the polar point of a lattice translate. -/
theorem collapseProd_eq [ModelHypotheses] (z : Fin 2 → ℝ) (y : Tf) (n : Fin 2 → ℤ)
    (hn : hexLin (z - fun i => (n i : ℝ)) ∈ hexagonRegion) :
    collapseProd (PeriodTorusHigherHomology.coordinateProjection 2 z, y) = polarQ (hexInv ⟨_, hn⟩, y) := by
  rw [collapseProd_lift, collapseLift_eq_of_mem (z, y) n hn]

theorem baseCoord_hexInv [ModelHypotheses] (P : hexagonRegion) : baseCoord (hexInv P) = hexLinInv P.1 := by
  unfold baseCoord; rw [hexagonCoords_hexInv]

theorem baseProjection_collapseProd [ModelHypotheses] (z : TB) (y : Tf) :
    baseProjection (collapseProd (z, y)) = z := by
  obtain ⟨z, rfl⟩ := PeriodTorusHigherHomology.coordinateProjection_surjective 2 z
  obtain ⟨n, hn⟩ := hexLin_sub_int_mem z
  rw [collapseProd_eq z y n hn, baseProjection_polarQ, baseCoord_hexInv, hexLinInv_hexLin,
    sub_eq_add_neg]
  have : (-fun i => (n i : ℝ)) = fun i => ((-n) i : ℝ) := by funext i; simp
  rw [this, coordinateProjection_add_int]

/-- The polar points over a positive point, with the positive point as base. -/
theorem collapseProd_baseCoord [ModelHypotheses] (h : Hexagon) (y : Tf) :
    collapseProd (PeriodTorusHigherHomology.coordinateProjection 2 (baseCoord h), y) = polarQ (h, y) := by
  have hn : hexLin (baseCoord h - fun i => ((0 : Fin 2 → ℤ) i : ℝ)) ∈ hexagonRegion := by
    unfold baseCoord
    simp only [Pi.zero_apply, Int.cast_zero]
    rw [show (fun _ : Fin 2 => (0:ℝ)) = 0 from rfl, sub_zero, hexLin_hexLinInv]
    exact hexagonCoords_mem h
  rw [collapseProd_eq _ y 0 hn]
  congr 2
  have : (⟨_, hn⟩ : hexagonRegion) = ⟨hexagonCoords h.1, hexagonCoords_mem h⟩ := Subtype.ext (by
    show hexLin _ = _
    unfold baseCoord
    simp only [Pi.zero_apply, Int.cast_zero]
    rw [show (fun _ : Fin 2 => (0:ℝ)) = 0 from rfl, sub_zero, hexLin_hexLinInv])
  rw [this, hexInv_hexagonCoords]

theorem curveMap_mem (k : Fin 6) (p : CP 1) : curveMap k p ∈ boundaryCurve k := by
  rw [← range_curveMap]; exact mem_range_self p

/-- The image of a point of the divisor lies in the double locus exactly when the point lies on a
boundary curve. -/
theorem normalization_mem_doubleLocus_iff [ModelHypotheses] (s : S) :
    normalization s ∈ doubleLocus ↔ ∃ k, s ∈ boundaryCurve k := by
  constructor
  · rintro ⟨s1, s2, h12, e1, e2⟩
    obtain ⟨t, hts, ht⟩ : ∃ t : S, t ≠ s ∧ normalization t = normalization s := by
      by_cases h1 : s1 = s
      · exact ⟨s2, fun e => h12 (h1.trans e.symm), e2⟩
      · exact ⟨s1, h1, e1⟩
    obtain ⟨μ, hμ⟩ := exists_deck_of_normalization_eq ht.symm
    have hμ0 : μ ≠ 0 := by
      rintro rfl; rw [deck_zero_apply] at hμ; exact hts (Subtype.ext hμ).symm
    obtain ⟨σ, i, x, hi, hx⟩ := exists_cone s
    have hv := translate_mem_zeroRaySet hμ t.2
    obtain ⟨l, hl⟩ := zeroRaySet_mem_cone hx hv
    have hne : ray σ l ≠ ![0,0,1] := by
      rw [hl]; intro h0
      have a0 := congrFun h0 0; have a1 := congrFun h0 1
      simp at a0 a1
      exact hμ0 (by ext j; fin_cases j <;> simp <;> linarith)
    obtain ⟨k, hk⟩ := cone_ray_boundary σ i hi l hne
    refine ⟨k, ?_⟩
    show bray k ∈ zeroRaySet s.1
    rw [← hk, hl]; exact hv
  · rintro ⟨k, hk⟩
    have hk' := hk
    rw [← range_curveMap] at hk'
    obtain ⟨p, hp⟩ := hk'
    refine ⟨s, curveMap (k+3) p, ?_, rfl, ?_⟩
    · intro e
      exact not_mem_boundaryCurve_opposite s k hk (e ▸ (curveMap_mem (k+3) p))
    · exact (normalization_eq_of_deck (oppShift k) (by rw [← hp, deck_curveMap_opposite])).symm

theorem polarSurface_mem_boundaryCurve_iff [ModelHypotheses] (h : Hexagon) (y : Tf) (k : Fin 6) :
    polarSurface (h, y) ∈ boundaryCurve k ↔ h.1 ∈ boundaryCurve k := by
  show bray k ∈ zeroRaySet (torusAct y h.1.1) ↔ bray k ∈ zeroRaySet h.1.1
  rw [zeroRaySet_torusAct]

theorem polarQ_mem_doubleLocus_iff [ModelHypotheses] (h : Hexagon) (y : Tf) :
    polarQ (h, y) ∈ doubleLocus ↔ ∃ k, h.1 ∈ boundaryCurve k := by
  show normalization (polarSurface (h, y)) ∈ doubleLocus ↔ _
  rw [normalization_mem_doubleLocus_iff]
  simp only [polarSurface_mem_boundaryCurve_iff]

/-! ### The collapse map and its strata -/

def productF : (TB × Tf) ≃ₜ F where
  toFun p := ![p.1 0, p.1 1, p.2 0, p.2 1]
  invFun x := (![x 0, x 1], ![x 2, x 3])
  left_inv p := by
    ext i <;> fin_cases i <;> rfl
  right_inv x := by
    funext i; fin_cases i <;> rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun i => ?_)
    · fin_cases i
      · exact continuous_apply 0
      · exact continuous_apply 1
    · fin_cases i
      · exact continuous_apply 2
      · exact continuous_apply 3

theorem productF_apply (z : TB) (y : Tf) : productF (z,y) = ![z 0,z 1,y 0,y 1] := rfl

def collapse [ModelHypotheses] : C(F,W) := collapseProd.comp (productF.symm : C(F, TB × Tf))

theorem collapse_productF [ModelHypotheses] (z : TB) (y : Tf) :
    collapse (productF (z, y)) = collapseProd (z, y) := by
  show collapseProd (productF.symm (productF (z, y))) = _
  rw [Homeomorph.symm_apply_apply]

def baseIncl : C(TB,F) := ⟨fun z => ![z 0,z 1,0,0], by fun_prop⟩
def angularIncl : C(Tf,F) := ⟨fun y => ![0,0,y 0,y 1], by fun_prop⟩

theorem baseIncl_eq (z : TB) : baseIncl z = productF (z, 0) := by
  funext i; fin_cases i <;> rfl

def baseSection [ModelHypotheses] : C(TB,W) := collapse.comp baseIncl

def theta [ModelHypotheses] : Set TB := baseProjection '' doubleLocus

/-- The stabilizer of a positive point off the boundary curves is trivial. -/
theorem stabilizer_eq_bot (h : Hexagon) (hh : ∀ k, h.1 ∉ boundaryCurve k) : stabilizer h = ⊥ := by
  rw [stabilizer, AddSubgroup.closure_eq_bot_iff]
  rintro v ⟨k, hk, -⟩
  exact absurd hk (hh k)

theorem collapse_strata [ModelHypotheses] :
  baseSection = collapse.comp baseIncl ∧ baseProjection.comp baseSection = ContinuousMap.id TB ∧
  (∀ z y, baseProjection (collapse (productF (z,y))) = z) ∧
  (∀ z y, collapse (productF (z,y)) ∈ doubleLocus ↔ z ∈ theta) ∧
  IsHomeomorph (fun x : {x : F // collapse x ∉ doubleLocus} => (⟨collapse x.1,x.2⟩ : {w : W // w ∉ doubleLocus})) := by
  have hbase : ∀ z y, baseProjection (collapse (productF (z,y))) = z := fun z y => by
    rw [collapse_productF, baseProjection_collapseProd]
  refine ⟨rfl, ?_, hbase, fun z y => ?_, ?_⟩
  · ext1 z
    show baseProjection (collapse (baseIncl z)) = z
    rw [baseIncl_eq, hbase]
  · constructor
    · intro hD
      exact ⟨_, hD, hbase z y⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨⟨h₂, y₂⟩, rfl⟩ := polarQ_surjective w
      rw [baseProjection_polarQ, collapse_productF, collapseProd_baseCoord]
      rw [polarQ_mem_doubleLocus_iff] at hw ⊢
      exact hw
  · rw [isHomeomorph_iff_continuous_isClosedMap_bijective]
    refine ⟨(collapse.continuous.comp continuous_subtype_val).subtype_mk _, ?_, ?_, ?_⟩
    · exact collapse.continuous.isClosedMap.restrictPreimage {w | w ∉ doubleLocus}
    · rintro ⟨x, hx⟩ ⟨x', hx'⟩ e
      have e' : collapse x = collapse x' := congrArg Subtype.val e
      obtain ⟨⟨z, y⟩, rfl⟩ := productF.surjective x
      obtain ⟨⟨z', y'⟩, rfl⟩ := productF.surjective x'
      have hz : z = z' := by rw [← hbase z y, e', hbase]
      subst hz
      apply Subtype.ext
      obtain ⟨zt, rfl⟩ := PeriodTorusHigherHomology.coordinateProjection_surjective 2 z
      obtain ⟨n, hn⟩ := hexLin_sub_int_mem zt
      rw [collapse_productF, collapse_productF, collapseProd_eq zt y n hn,
        collapseProd_eq zt y' n hn] at e'
      set h := hexInv ⟨_, hn⟩
      have hnb : ∀ k, h.1 ∉ boundaryCurve k := by
        intro k hk
        have : collapse (productF (PeriodTorusHigherHomology.coordinateProjection 2 zt, y)) ∈ doubleLocus := by
          rw [collapse_productF, collapseProd_eq zt y n hn, polarQ_mem_doubleLocus_iff]; exact ⟨k, hk⟩
        exact hx this
      obtain ⟨μ, -, h2, hcase⟩ := polar_fibre h h y y' e'
      rcases hcase with rfl | ⟨k, -, hk⟩
      · rw [deck_zero_apply] at h2
        obtain ⟨σ, xx, hxx, hxs⟩ := h.2
        rw [← hxs] at h2
        have hph := (positive_torusAct_eq hxx hxx h2).2
        have hst : y - y' ∈ stabilizer h := mem_stabilizer_of_phase h _ fun m hm => hph m (by
          rw [← hxs] at hm; exact hm)
        rw [stabilizer_eq_bot h hnb, AddSubgroup.mem_bot, sub_eq_zero] at hst
        subst hst
        rfl
      · exact absurd hk (hnb k)
    · rintro ⟨w, hw⟩
      obtain ⟨⟨h, y⟩, rfl⟩ := polarQ_surjective w
      refine ⟨⟨productF (PeriodTorusHigherHomology.coordinateProjection 2 (baseCoord h), y), ?_⟩, ?_⟩
      · rw [collapse_productF, collapseProd_baseCoord]; exact hw
      · apply Subtype.ext
        show collapse (productF _) = _
        rw [collapse_productF, collapseProd_baseCoord]

def baseHexagon [ModelHypotheses] : C(Hexagon,TB) :=
  baseProjection.comp (normalization.comp ⟨Subtype.val,continuous_subtype_val⟩)

theorem collapse_polar [ModelHypotheses] (h : Hexagon) (y : Tf) :
  collapse (productF (baseHexagon h,y)) = normalization (polarSurface (h,y)) := by
  have hb : baseHexagon h = PeriodTorusHigherHomology.coordinateProjection 2 (baseCoord h) := by
    show baseProjection (normalization h.1) = _
    rw [← polarSurface_zero h]
    exact baseProjection_polarQ h 0
  rw [hb, collapse_productF, collapseProd_baseCoord]
  rfl

/-- The point `[a : b]` of a boundary curve with `a, b ≥ 0` is positive. -/
theorem curveMap_real_mem (k : Fin 6) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hv : (![(a : ℂ), (b : ℂ)] : Fin 2 → ℂ) ≠ 0) :
    curveMap k (Projectivization.mk ℂ _ hv) ∈ positiveSurface := by
  by_cases h0 : a = 0
  · have hb0 : b ≠ 0 := by intro e; apply hv; funext j; fin_cases j <;> simp [h0, e]
    have : Projectivization.mk ℂ (![(a : ℂ), (b : ℂ)] : Fin 2 → ℂ) hv = projectiveNorth 0 := by
      rw [projMk_eq_projectiveNorth_iff]; exact ⟨by simpa using hb0, by simp [h0]⟩
    rw [this, curveMap_north]
    refine facePoint_mem_hexagon _ _ fun j => ?_
    split_ifs <;> simp
  · have : Projectivization.mk ℂ (![(a : ℂ), (b : ℂ)] : Fin 2 → ℂ) hv = projectiveSouth ((b / a : ℝ) : ℂ) := by
      rw [projMk_eq_projectiveSouth_iff]; exact ⟨by simpa using h0, by push_cast; simp⟩
    rw [this, curveMap_south]
    refine facePoint_mem_hexagon _ _ fun j => ?_
    split_ifs
    · exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; positivity⟩
    · simp

def hexagonEdge [ModelHypotheses] (k : Fin 6) : C(SingularChains.Simplex 1,Hexagon) :=
  ⟨fun t => ⟨(boundaryParam k (Projectivization.mk ℂ ![(t.1 1:ℂ),(t.1 0:ℂ)] (by
      intro e
      have h0 : t.1 1 = 0 := by simpa using congrFun e 0
      have h1 : t.1 0 = 0 := by simpa using congrFun e 1
      have hs : ∑ i, t.1 i = 1 := t.2.2
      rw [Fin.sum_univ_two, h0, h1] at hs
      norm_num at hs))).1, by
    rw [boundaryParam_val]
    exact curveMap_real_mem k (stdSimplex.zero_le t 1) (stdSimplex.zero_le t 0) _⟩, by
    refine Continuous.subtype_mk ?_ _
    refine continuous_subtype_val.comp ((boundaryParam k).continuous.comp ?_)
    refine continuous_projMk (continuous_pi fun j => ?_) _
    fin_cases j
    · exact Complex.continuous_ofReal.comp ((continuous_apply 1).comp continuous_subtype_val)
    · exact Complex.continuous_ofReal.comp ((continuous_apply 0).comp continuous_subtype_val)⟩

end Geometry.Toric.A2
