/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Lib.Geometry.Toric.A2.LocalTopology
import Lib.Geometry.Toric.A2.Model
import Lib.Geometry.Toric.A2.Surface

/-!
# Normalization and exact branch identifications

The map `ν : S → W` induced by the quotient by the translations is onto, and its fibre over a
central point is in bijection with the vanishing rays of a representative: a translation putting a
point into `S` is determined by the ray it sends to `(0,0,1)`.  Two boundary curves of `S` are
identified exactly when their rays are opposite, by the translation by the ray; the six vertices
fall into the two orbits of the up and down triangles, with images `P` and `Q`.  The double locus
`D` is the union of three spheres meeting exactly at `P` and `Q`.
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2

/-! ### Translations and vanishing rays -/

/-- The points of the divisor have height zero. -/
theorem height_S (s : S) : height s.1 = 0 := by
  rw [← chart_out s.1, height_chart]
  have hs := s.2
  rw [← zeroRays_out] at hs
  obtain ⟨i, hi, _⟩ := hs
  exact Finset.prod_eq_zero (Finset.mem_univ i) hi

theorem norm_height_S (s : S) : ‖height s.1‖ < 1 := by
  rw [height_S, norm_zero]; exact one_pos

/-- The vanishing rays of a translate are the translated vanishing rays. -/
theorem zeroRaySet_deck (μ : L) (y : Y) :
    zeroRaySet (deck μ y) = translateRay μ '' zeroRaySet y := by
  rw [← chart_out y, deck_chart]
  exact zeroRays_shift μ _ _

/-- Every ray has height one. -/
theorem ray_two (σ : Tri) (i : Fin 3) : ray σ i 2 = 1 := by
  rcases σ with ⟨a, b, c⟩
  cases c <;> fin_cases i <;> rfl

theorem zeroRaySet_two {y : Y} {v : N} (hv : v ∈ zeroRaySet y) : v 2 = 1 := by
  rw [← zeroRays_out] at hv
  obtain ⟨i, _, rfl⟩ := hv
  exact ray_two _ i

/-- The translation sending a ray of height one to `(0,0,1)`. -/
def rayShift (v : N) : L := ![-v 0, -v 1]

theorem translateRay_rayShift {v : N} (hv : v 2 = 1) : translateRay (rayShift v) v = ![0,0,1] := by
  ext i; fin_cases i <;> simp [translateRay, rayShift, hv]

theorem translateRay_eq_v0_iff (μ : L) {v : N} (hv : v 2 = 1) :
    translateRay μ v = ![0,0,1] ↔ μ = rayShift v := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [translateRay, hv] at h0 h1
    ext i; fin_cases i <;> simp [rayShift] <;> linarith
  · rintro rfl; exact translateRay_rayShift hv

/-- Translations act freely on the tube. -/
theorem deck_injective_tube [ModelHypotheses] {μ ν : L} {y : Y} (hy : ‖height y‖ < 1)
    (h : deck μ y = deck ν y) : μ = ν := by
  have : deck (-ν + μ) y = y := by
    rw [← deck_deck, h, deck_deck, neg_add_cancel, deck_zero_apply]
  have := ModelHypotheses.free (-ν + μ) y hy this
  rw [neg_add_eq_zero] at this
  exact this.symm

/-- Two points of the tube have the same class in the cap exactly when they differ by a
translation. -/
theorem capMk_eq_capMk_iff (a b : Tube) : capMk a = capMk b ↔ ∃ μ : L, deck μ a.1 = b.1 :=
  Quotient.eq

/-! ### The normalization map -/

def normalization [ModelHypotheses] : C(S,W) :=
  ⟨fun s => ⟨capMk ⟨s.1, norm_height_S s⟩, by rw [q_capMk, height_S]⟩,
    Continuous.subtype_mk (capMk.continuous.comp (continuous_subtype_val.subtype_mk _)) _⟩

theorem normalization_val [ModelHypotheses] (s : S) :
    (normalization s).1 = capMk ⟨s.1, norm_height_S s⟩ := rfl

theorem normalization_quotient [ModelHypotheses] (s : S) :
  ∃ h, (normalization s).1 = capMk ⟨s.1,h⟩ := ⟨norm_height_S s, rfl⟩

/-- The point of `S` over a vanishing ray of a central point. -/
def fibrePoint (y : Tube) (v : N) (hv : v ∈ zeroRaySet y.1) : S :=
  ⟨deck (rayShift v) y.1, by
    rw [zeroRaySet_deck]
    exact ⟨v, hv, translateRay_rayShift (zeroRaySet_two hv)⟩⟩

theorem normalization_fibrePoint [ModelHypotheses] (y : Tube) (v : N) (hv : v ∈ zeroRaySet y.1) :
    (normalization (fibrePoint y v hv)).1 = capMk y := by
  rw [normalization_val, capMk_eq_capMk_iff]
  refine ⟨-rayShift v, ?_⟩
  show deck (-rayShift v) (deck (rayShift v) y.1) = y.1
  rw [deck_deck, neg_add_cancel, deck_zero_apply]

set_option linter.unusedVariables false in
theorem normalization_fibre [ModelHypotheses] (y : Tube) (hy : height y.1 = 0) :
  Nonempty ({s : S // (normalization s).1 = capMk y} ≃ {v : N // v ∈ zeroRaySet y.1}) := by
  -- the translation of a point of the fibre
  have hμ : ∀ s : {s : S // (normalization s).1 = capMk y}, ∃ μ : L, deck μ y.1 = s.1.1 := by
    intro s
    have := s.2
    rw [normalization_val, eq_comm, capMk_eq_capMk_iff] at this
    exact this
  refine ⟨{
    toFun := fun s => ⟨translateRay (-(hμ s).choose) ![0,0,1], ?_⟩
    invFun := fun v => ⟨fibrePoint y v.1 v.2, normalization_fibrePoint y v.1 v.2⟩
    left_inv := ?_
    right_inv := ?_ }⟩
  · have h1 := (hμ s).choose_spec
    generalize (hμ s).choose = μ at h1 ⊢
    have h2 : ![0,0,1] ∈ zeroRaySet s.1.1 := s.1.2
    rw [← h1, zeroRaySet_deck] at h2
    obtain ⟨v, hv, hv0⟩ := h2
    have hv2 := zeroRaySet_two hv
    have hμv := (translateRay_eq_v0_iff μ hv2).mp hv0
    have : v = translateRay (-μ) ![0,0,1] := by
      subst hμv
      ext i; fin_cases i <;> simp [translateRay, rayShift, hv2]
    rw [← this]; exact hv
  · intro s
    apply Subtype.ext; apply Subtype.ext
    have h1 := (hμ s).choose_spec
    show deck (rayShift (translateRay (-(hμ s).choose) ![0,0,1])) y.1 = s.1.1
    generalize (hμ s).choose = μ at h1 ⊢
    have : rayShift (translateRay (-μ) ![0,0,1]) = μ := by
      ext i; fin_cases i <;> simp [rayShift, translateRay]
    rw [this, h1]
  · intro v
    apply Subtype.ext
    set s : {s : S // (normalization s).1 = capMk y} :=
      ⟨fibrePoint y v.1 v.2, normalization_fibrePoint y v.1 v.2⟩
    have h1 := (hμ s).choose_spec
    have h2 : deck (hμ s).choose y.1 = deck (rayShift v.1) y.1 := h1
    have hy' : ‖height y.1‖ < 1 := y.2
    have h3 := deck_injective_tube hy' h2
    show translateRay (-(hμ s).choose) ![0,0,1] = v.1
    rw [h3]
    have hv2 := zeroRaySet_two v.2
    ext i; fin_cases i <;> simp [rayShift, translateRay, hv2]

theorem normalization_surjective [ModelHypotheses] : Function.Surjective normalization := by
  rintro ⟨w, hw⟩
  obtain ⟨y, rfl⟩ := capMk_surjective w
  have hy : height y.1 = 0 := hw
  -- a vanishing coordinate of a representative
  obtain ⟨⟨σ, x⟩, hx⟩ := Quotient.exists_rep y.1
  have h0 : ∏ i, x i = 0 := by
    have : height (chart σ x) = 0 := by rw [show chart σ x = y.1 from hx]; exact hy
    rwa [height_chart] at this
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp h0
  have hv : ray σ i ∈ zeroRaySet y.1 := by
    rw [← show chart σ x = y.1 from hx]
    exact ⟨i, hi, rfl⟩
  exact ⟨fibrePoint y _ hv, Subtype.ext (normalization_fibrePoint y _ hv)⟩

def doubleLocus [ModelHypotheses] : Set W := {w | ∃ s t : S, s ≠ t ∧ normalization s = w ∧ normalization t = w}
abbrev D [ModelHypotheses] := doubleLocus

/-! ### Opposite boundary curves and the triple points -/

/-- The boundary ray `(n, 1)` of the `k`-th curve. -/
def bray (k : Fin 6) : N := ![boundaryRay k 0, boundaryRay k 1, 1]

/-- The translation by the opposite of the `k`-th boundary ray. -/
def oppShift (k : Fin 6) : L := ![-boundaryRay k 0, -boundaryRay k 1]

theorem normalization_eq_of_deck [ModelHypotheses] {s t : S} (μ : L) (h : deck μ s.1 = t.1) :
    normalization s = normalization t :=
  Subtype.ext ((capMk_eq_capMk_iff _ _).mpr ⟨μ, h⟩)

theorem exists_deck_of_normalization_eq [ModelHypotheses] {s t : S}
    (h : normalization s = normalization t) : ∃ μ : L, deck μ s.1 = t.1 :=
  (capMk_eq_capMk_iff _ _).mp (congrArg Subtype.val h)

theorem curveNorthPt_opposite (k : Fin 6) (z : ℂ) :
    deck (oppShift k) (curveNorthPt k z).1 = (curveNorthPt (k+3) z).1 := by
  show deck _ (chart _ _) = chart _ _
  rw [deck_chart]
  fin_cases k <;> (congr 1; funext i; fin_cases i <;> rfl)

theorem curveSouthPt_opposite (k : Fin 6) (w : ℂ) :
    deck (oppShift k) (curveSouthPt k w).1 = (curveSouthPt (k+3) w).1 := by
  show deck _ (chart _ _) = chart _ _
  rw [deck_chart]
  fin_cases k <;> (congr 1; funext i; fin_cases i <;> rfl)

theorem normalization_opposite [ModelHypotheses] (k : Fin 6) (z : CP 1) :
  normalization (boundaryParam k z).1 = normalization (boundaryParam (k+3) z).1 := by
  rw [boundaryParam_val, boundaryParam_val]
  rcases mem_range_projectiveNorth_or_south z with ⟨z, rfl⟩ | ⟨w, rfl⟩
  · rw [curveMap_north, curveMap_north]
    exact normalization_eq_of_deck _ (curveNorthPt_opposite k z)
  · rw [curveMap_south, curveMap_south]
    exact normalization_eq_of_deck _ (curveSouthPt_opposite k w)

/-- Every point of the divisor is a chart point of a cone containing `(0,0,1)`. -/
theorem exists_cone (s : S) : ∃ (σ : Tri) (i : Fin 3) (x : C3), ray σ i = ![0,0,1] ∧ chart σ x = s.1 := by
  have hs := s.2
  rw [← zeroRays_out] at hs
  obtain ⟨i, _, hi⟩ := hs
  exact ⟨_, i, _, hi, chart_out s.1⟩

theorem zeroRaySet_chart (σ : Tri) (x : C3) : zeroRaySet (chart σ x) = zeroRays (σ, x) := rfl

/-- No cone containing `(0,0,1)` contains two opposite boundary rays. -/
theorem cone_not_opposite (σ : Tri) (i : Fin 3) (h : ray σ i = ![0,0,1]) :
    ∀ (k : Fin 6) (l l' : Fin 3), ray σ l = bray k → ray σ l' ≠ bray (k+3) := by
  rcases ray_eq_v0_cases σ i h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ <;> decide

/-- A point of a boundary curve does not lie on the opposite curve. -/
theorem not_mem_boundaryCurve_opposite (s : S) (k : Fin 6) (h : s ∈ boundaryCurve k) :
    s ∉ boundaryCurve (k+3) := by
  intro h'
  obtain ⟨σ, i, x, hi, hx⟩ := exists_cone s
  have h1 : bray k ∈ zeroRays (σ, x) := by rw [← zeroRaySet_chart, hx]; exact h
  have h2 : bray (k+3) ∈ zeroRays (σ, x) := by rw [← zeroRaySet_chart, hx]; exact h'
  obtain ⟨l, _, hl⟩ := h1
  obtain ⟨l', _, hl'⟩ := h2
  exact cone_not_opposite σ i hi k l l' hl hl'

def doubleSphere [ModelHypotheses] (k : Fin 3) : C(CP 1,D) :=
  ⟨fun z => ⟨normalization (boundaryParam (k.castAdd 3) z).1,
    ⟨(boundaryParam (k.castAdd 3) z).1, (boundaryParam (k.castAdd 3 + 3) z).1, by
      intro h
      exact not_mem_boundaryCurve_opposite _ _ (boundaryParam (k.castAdd 3) z).2
        (h ▸ (boundaryParam (k.castAdd 3 + 3) z).2),
      rfl, (normalization_opposite _ z).symm⟩⟩, by
    refine Continuous.subtype_mk ?_ _
    exact normalization.continuous.comp (continuous_subtype_val.comp (boundaryParam _).continuous)⟩

theorem doubleSphere_normalization [ModelHypotheses] (k : Fin 3) (z : CP 1) :
  (doubleSphere k z).1 = normalization (boundaryParam (k.castAdd 3) z).1 := rfl

/-- The vertex of the `c`-th cone. -/
def vertexPt (c : Fin 6) : S := facePoint (chartCone c) (chartPos c) (chartPos_spec c) 0

theorem vertexPt_val (c : Fin 6) : (vertexPt c).1 = chart (chartCone c) 0 := by
  show chart _ _ = chart _ _
  congr 1
  funext i
  rcases Fin.eq_self_or_eq_succAbove (chartPos c) i with rfl | ⟨j, rfl⟩
  · simp
  · simp

/-- The vertex of a cone lies on all rays of the cone. -/
theorem ray_mem_zeroRays_zero (σ : Tri) (l : Fin 3) : ray σ l ∈ zeroRays (σ, (0 : C3)) :=
  ⟨l, rfl, rfl⟩

theorem vertexPt_ne (c c' : Fin 6) (l : Fin 3)
    (h : ∀ m, ray (chartCone c') m ≠ ray (chartCone c) l) : vertexPt c ≠ vertexPt c' := by
  intro e
  have e' := congrArg Subtype.val e
  rw [vertexPt_val, vertexPt_val] at e'
  have := ray_mem_zeroRays_zero (chartCone c) l
  rw [zeroRays_eq_of_chart_eq_chart e'] at this
  obtain ⟨m, _, hm⟩ := this
  exact h m hm

theorem normalization_vertexPt [ModelHypotheses] (c c' : Fin 6) (μ : L)
    (h : shift μ (chartCone c) = chartCone c') :
    normalization (vertexPt c) = normalization (vertexPt c') := by
  refine normalization_eq_of_deck μ ?_
  rw [vertexPt_val, vertexPt_val, deck_chart, h]

def tripleP [ModelHypotheses] : D :=
  ⟨normalization (vertexPt 5), vertexPt 5, vertexPt 3, vertexPt_ne 5 3 1 (by decide), rfl,
    normalization_vertexPt 3 5 ![1,0] (by decide)⟩

def tripleQ [ModelHypotheses] : D :=
  ⟨normalization (vertexPt 0), vertexPt 0, vertexPt 2, vertexPt_ne 0 2 0 (by decide), rfl,
    normalization_vertexPt 2 0 ![1,0] (by decide)⟩

theorem curveNorthPt_zero (k : Fin 6) : curveNorthPt k 0 = vertexPt (curveNorth k) := by
  unfold curveNorthPt vertexPt
  congr 1
  funext j
  split_ifs <;> rfl

theorem curveSouthPt_zero (k : Fin 6) : curveSouthPt k 0 = vertexPt (curveSouth k) := by
  unfold curveSouthPt vertexPt
  congr 1
  funext j
  split_ifs <;> rfl

theorem doubleSphere_endpoints [ModelHypotheses] (k : Fin 3) :
  doubleSphere k (Projectivization.mk ℂ ![0,1] (by simp)) = tripleP ∧
  doubleSphere k (Projectivization.mk ℂ ![1,0] (by simp)) = tripleQ := by
  have hN : (Projectivization.mk ℂ ![0,1] (by simp) : CP 1) = projectiveNorth 0 := rfl
  have hS : (Projectivization.mk ℂ ![1,0] (by simp) : CP 1) = projectiveSouth 0 := rfl
  refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
  · rw [doubleSphere_normalization, hN, boundaryParam_val, curveMap_north, curveNorthPt_zero]
    show normalization _ = normalization (vertexPt 5)
    fin_cases k
    · rfl
    · exact normalization_vertexPt _ _ ![0,1] (by decide)
    · exact normalization_vertexPt _ _ ![0,1] (by decide)
  · rw [doubleSphere_normalization, hS, boundaryParam_val, curveMap_south, curveSouthPt_zero]
    show normalization _ = normalization (vertexPt 0)
    fin_cases k
    · rfl
    · rfl
    · exact normalization_vertexPt _ _ ![1,0] (by decide)

/-! ### The double locus -/

/-- In a cone containing `(0,0,1)` and a boundary ray `n`, the translation by a ray `v` of the cone
keeps `n - v` in the cone only for `v = (0,0,1)`. -/
theorem cone_shift_trivial (σ : Tri) (i : Fin 3) (h : ray σ i = ![0,0,1]) :
    ∀ (k : Fin 6) (l1 l2 l3 : Fin 3), ray σ l3 = bray k →
      ray σ l2 = ![bray k 0 + ray σ l1 0, bray k 1 + ray σ l1 1, 1] → ray σ l1 = ![0,0,1] := by
  rcases ray_eq_v0_cases σ i h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ <;> decide

/-- Two distinct boundary curves among the first three meet a translate only at a vertex. -/
theorem cone_shift_vertex (σ : Tri) (i : Fin 3) (h : ray σ i = ![0,0,1]) :
    ∀ (a b : Fin 3) (l1 l2 l3 : Fin 3), a ≠ b → ray σ l3 = bray (a.castAdd 3) →
      ray σ l2 = ![bray (b.castAdd 3) 0 + ray σ l1 0, bray (b.castAdd 3) 1 + ray σ l1 1, 1] →
      ∀ m, ray σ m = ![0,0,1] ∨ ray σ m = bray (a.castAdd 3) ∨ ray σ m = ray σ l1 ∨ ray σ m = ray σ l2 := by
  rcases ray_eq_v0_cases σ i h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ <;> decide

/-- The rays of a cone containing `(0,0,1)` other than `(0,0,1)` are boundary rays. -/
theorem cone_ray_boundary (σ : Tri) (i : Fin 3) (h : ray σ i = ![0,0,1]) :
    ∀ l, ray σ l ≠ ![0,0,1] → ∃ k : Fin 6, ray σ l = bray k := by
  rcases ray_eq_v0_cases σ i h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ <;> decide

/-- The translation between two points of the divisor, read on a ray of the second point: the ray
`translateRay (-μ) u` is a vanishing ray of the first. -/
theorem translate_mem_zeroRaySet {s t : S} {μ : L} (h : deck μ s.1 = t.1) {u : N}
    (hu : u ∈ zeroRaySet t.1) :
    ![u 0 - μ 0, u 1 - μ 1, 1] ∈ zeroRaySet s.1 := by
  rw [← h, zeroRaySet_deck] at hu
  obtain ⟨v, hv, hvu⟩ := hu
  have hv2 := zeroRaySet_two hv
  convert hv using 1
  rw [← hvu]
  ext j; fin_cases j <;> simp [translateRay, hv2]

/-- The cone and coordinates of a point of the divisor, with its vanishing rays. -/
theorem zeroRaySet_mem_cone {σ : Tri} {x : C3} {s : S} (hx : chart σ x = s.1) {v : N}
    (hv : v ∈ zeroRaySet s.1) : ∃ l, ray σ l = v := by
  rw [← hx, zeroRaySet_chart] at hv
  obtain ⟨l, _, hl⟩ := hv
  exact ⟨l, hl⟩

theorem bray_two (k : Fin 6) : bray k 2 = 1 := rfl

/-- A translation between two points of the same boundary curve is trivial. -/
theorem deck_eq_zero_of_boundaryCurve {s t : S} {μ : L} {k : Fin 6} (h : deck μ s.1 = t.1)
    (hs : s ∈ boundaryCurve k) (ht : t ∈ boundaryCurve k) : μ = 0 := by
  obtain ⟨σ, i, x, hi, hx⟩ := exists_cone s
  obtain ⟨l1, hl1⟩ := zeroRaySet_mem_cone hx (translate_mem_zeroRaySet h t.2)
  obtain ⟨l2, hl2⟩ := zeroRaySet_mem_cone hx (translate_mem_zeroRaySet h ht)
  obtain ⟨l3, hl3⟩ := zeroRaySet_mem_cone hx hs
  have e := cone_shift_trivial σ i hi k l1 l2 l3 hl3 (by
    rw [hl2, hl1]; ext j; fin_cases j <;> simp [bray] <;> ring)
  rw [hl1] at e
  have e0 := congrFun e 0
  have e1 := congrFun e 1
  simp at e0 e1
  ext j; fin_cases j <;> simp <;> linarith

/-- A point of the divisor all of whose cone rays vanish is the vertex. -/
theorem eq_vertex_of_rays {σ : Tri} {x : C3} {s : S} (hx : chart σ x = s.1)
    (h : ∀ m, ray σ m ∈ zeroRaySet s.1) : s.1 = chart σ 0 := by
  rw [← hx]
  congr 1
  funext m
  have := h m
  rw [← hx, zeroRaySet_chart] at this
  obtain ⟨m', hm', e⟩ := this
  rw [ray_injective σ e] at hm'
  exact hm'

/-- The image of a vertex is one of the two triple points. -/
theorem normalization_vertex [ModelHypotheses] (s : S) (σ : Tri) (i : Fin 3) (hi : ray σ i = ![0,0,1])
    (hs : s.1 = chart σ 0) : (normalization s = tripleP.1) ∨ (normalization s = tripleQ.1) := by
  have key : ∀ c : Fin 6, s.1 = chart (chartCone c) 0 →
      normalization s = normalization (vertexPt c) := by
    intro c hc
    congr 1
    exact Subtype.ext (hc.trans (vertexPt_val c).symm)
  rcases ray_eq_v0_cases σ i hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · exact Or.inr ((key 0 hs).trans rfl)
  · exact Or.inl ((key 1 hs).trans (normalization_vertexPt _ _ ![0,1] (by decide)))
  · exact Or.inr ((key 2 hs).trans (normalization_vertexPt _ _ ![1,0] (by decide)))
  · exact Or.inl ((key 3 hs).trans (normalization_vertexPt _ _ ![1,0] (by decide)))
  · exact Or.inr ((key 4 hs).trans (normalization_vertexPt _ _ ![1,-1] (by decide)))
  · exact Or.inl ((key 5 hs).trans rfl)

theorem tripleP_ne_tripleQ [ModelHypotheses] : tripleP ≠ tripleQ := by
  intro e
  have e' : normalization (vertexPt 5) = normalization (vertexPt 0) := congrArg Subtype.val e
  obtain ⟨μ, hμ⟩ := exists_deck_of_normalization_eq e'
  rw [vertexPt_val, vertexPt_val, deck_chart] at hμ
  have hz := zeroRays_eq_of_chart_eq_chart hμ
  have m0 := ray_mem_zeroRays_zero (shift μ (chartCone 5)) 0
  have m1 := ray_mem_zeroRays_zero (shift μ (chartCone 5)) 1
  have m2 := ray_mem_zeroRays_zero (shift μ (chartCone 5)) 2
  rw [hz] at m0 m1 m2
  obtain ⟨a, _, ha⟩ := m0
  obtain ⟨b, _, hb⟩ := m1
  obtain ⟨c, _, hc⟩ := m2
  have ha0 := congrFun ha 0; have ha1 := congrFun ha 1
  have hb0 := congrFun hb 0; have hb1 := congrFun hb 1
  have hc0 := congrFun hc 0; have hc1 := congrFun hc 1
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [ray, chartCone, shift] at ha0 ha1 hb0 hb1 hc0 hc1 <;> omega

theorem doubleSphere_injective [ModelHypotheses] (k : Fin 3) : Function.Injective (doubleSphere k) := by
  intro z z' e
  have e' : normalization (boundaryParam (k.castAdd 3) z).1 =
      normalization (boundaryParam (k.castAdd 3) z').1 := congrArg Subtype.val e
  obtain ⟨μ, hμ⟩ := exists_deck_of_normalization_eq e'
  have h0 := deck_eq_zero_of_boundaryCurve hμ (boundaryParam _ z).2 (boundaryParam _ z').2
  rw [h0, deck_zero_apply] at hμ
  exact (boundaryParam _).injective (Subtype.ext (Subtype.ext hμ))

theorem doubleSphere_cover [ModelHypotheses] (w : D) : ∃ k x, doubleSphere k x = w := by
  obtain ⟨w, s, t, hst, hs, ht⟩ := w
  have e : normalization s = normalization t := hs.trans ht.symm
  obtain ⟨μ, hμ⟩ := exists_deck_of_normalization_eq e
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    rw [deck_zero_apply] at hμ
    exact hst (Subtype.ext hμ)
  obtain ⟨σ, i, x, hi, hx⟩ := exists_cone s
  have hv := translate_mem_zeroRaySet hμ t.2
  obtain ⟨l, hl⟩ := zeroRaySet_mem_cone hx hv
  have hne : ray σ l ≠ ![0,0,1] := by
    rw [hl]
    intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp at h0 h1
    apply hμ0
    ext j; fin_cases j <;> simp <;> linarith
  obtain ⟨j, hj⟩ := cone_ray_boundary σ i hi l hne
  have hsj : s ∈ boundaryCurve j := by
    show bray j ∈ zeroRaySet s.1
    rw [← hj, hl]; exact hv
  obtain ⟨p, hp⟩ : ∃ p, (boundaryParam j p).1 = s := by
    have := hsj
    rw [← range_curveMap] at this
    obtain ⟨p, hp⟩ := this
    exact ⟨p, hp⟩
  by_cases hj3 : j.val < 3
  · refine ⟨⟨j.val, hj3⟩, p, Subtype.ext ?_⟩
    rw [doubleSphere_normalization]
    have : (Fin.castAdd 3 (⟨j.val, hj3⟩ : Fin 3) : Fin 6) = j := Fin.ext rfl
    rw [this, hp]
    exact hs
  · refine ⟨⟨j.val - 3, by omega⟩, p, Subtype.ext ?_⟩
    rw [doubleSphere_normalization, normalization_opposite]
    have : (Fin.castAdd 3 (⟨j.val - 3, by omega⟩ : Fin 3) : Fin 6) + 3 = j := by
      ext; simp [Fin.val_add]; omega
    rw [this, hp]
    exact hs

theorem doubleSphere_inter [ModelHypotheses] (a b : Fin 3) (hab : a ≠ b) :
    Set.range (doubleSphere a) ∩ Set.range (doubleSphere b) = {tripleP,tripleQ} := by
  ext w
  constructor
  · rintro ⟨⟨z, rfl⟩, ⟨z', e⟩⟩
    have e' : normalization (boundaryParam (b.castAdd 3) z').1 =
        normalization (boundaryParam (a.castAdd 3) z).1 := congrArg Subtype.val e
    obtain ⟨μ, hμ⟩ := exists_deck_of_normalization_eq e'.symm
    set s := (boundaryParam (a.castAdd 3) z).1
    set t := (boundaryParam (b.castAdd 3) z').1
    obtain ⟨σ, i, x, hi, hx⟩ := exists_cone s
    have hv := translate_mem_zeroRaySet hμ t.2
    have hu := translate_mem_zeroRaySet hμ (boundaryParam (b.castAdd 3) z').2
    obtain ⟨l1, hl1⟩ := zeroRaySet_mem_cone hx hv
    obtain ⟨l2, hl2⟩ := zeroRaySet_mem_cone hx hu
    obtain ⟨l3, hl3⟩ := zeroRaySet_mem_cone hx (boundaryParam (a.castAdd 3) z).2
    have hcov := cone_shift_vertex σ i hi a b l1 l2 l3 hab hl3 (by
      rw [hl2, hl1]; ext j; fin_cases j <;> simp [bray] <;> ring)
    have hall : ∀ m, ray σ m ∈ zeroRaySet s.1 := by
      intro m
      rcases hcov m with h | h | h | h
      · rw [h]; exact s.2
      · rw [h]; exact (boundaryParam (a.castAdd 3) z).2
      · rw [h, hl1]; exact hv
      · rw [h, hl2]; exact hu
    have hvert := eq_vertex_of_rays hx hall
    rcases normalization_vertex s σ i hi hvert with h | h
    · left; exact Subtype.ext h
    · right; exact Subtype.ext h
  · rintro (rfl | rfl)
    · exact ⟨⟨_, (doubleSphere_endpoints a).1⟩, ⟨_, (doubleSphere_endpoints b).1⟩⟩
    · exact ⟨⟨_, (doubleSphere_endpoints a).2⟩, ⟨_, (doubleSphere_endpoints b).2⟩⟩

theorem doubleSphere_intersections [ModelHypotheses] :
  tripleP ≠ tripleQ ∧ (∀ k, Function.Injective (doubleSphere k)) ∧
  (∀ w : D, ∃ k x, doubleSphere k x = w) ∧
  (∀ i j : Fin 3, i ≠ j → Set.range (doubleSphere i) ∩ Set.range (doubleSphere j) = {tripleP,tripleQ}) :=
  ⟨tripleP_ne_tripleQ, doubleSphere_injective, doubleSphere_cover, doubleSphere_inter⟩

/-! ### Germs of analytic functions -/

def analyticGerms : Subring (Filter.Germ (nhds (0 : C3)) ℂ) where
  carrier := {g | ∃ f : C3 → ℂ, AnalyticAt ℂ f 0 ∧ Filter.Germ.ofFun f = g}
  zero_mem' := ⟨fun _ => 0, analyticAt_const, rfl⟩
  one_mem' := ⟨fun _ => 1, analyticAt_const, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, hf.add hg, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, hf.mul hg, rfl⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨-f, hf.neg, rfl⟩

def coordinateGerm (i : Fin 3) : analyticGerms :=
  ⟨Filter.Germ.ofFun (fun x : C3 => x i), ⟨_, analyticAt_coord i 0, rfl⟩⟩
def crossingIdeal (I : Finset (Fin 3)) : Ideal analyticGerms := Ideal.span {∏ i∈I,coordinateGerm i}
abbrev CrossingRing (I : Finset (Fin 3)) := analyticGerms ⧸ crossingIdeal I
abbrev BranchRing (I : Finset (Fin 3)) := (i : I) → analyticGerms ⧸ Ideal.span {coordinateGerm i}

/-- The crossing ideal lies in every branch ideal. -/
theorem crossingIdeal_le (I : Finset (Fin 3)) (i : I) :
    crossingIdeal I ≤ Ideal.span {coordinateGerm i} := by
  rw [crossingIdeal, Ideal.span_le, Set.singleton_subset_iff]
  rw [← Finset.mul_prod_erase I _ i.2]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

def branchRingMap (I : Finset (Fin 3)) : CrossingRing I →+* BranchRing I :=
  RingHom.pi fun i => Ideal.Quotient.lift (crossingIdeal I) (Ideal.Quotient.mk _)
    fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr (crossingIdeal_le I i ha)

theorem branchRingMap_mk (I : Finset (Fin 3)) (f : analyticGerms) (i : I) :
  branchRingMap I (Ideal.Quotient.mk (crossingIdeal I) f) i = Ideal.Quotient.mk (Ideal.span {coordinateGerm i}) f :=
  rfl

/-! ### Local branches -/

theorem normalization_local_branches [ModelHypotheses] (w : W) :
  ∃ (e : OpenPartialHomeomorph Cap C3) (I : Finset (Fin 3)), w.1∈e.source ∧ I.Nonempty ∧
  ∃ f : {s : S // (normalization s).1∈e.source} ≃ₜ
      (i : I) × {z : C3 // z∈e.target ∧ z i=0},
    ∀ s, (f s).2.1 = e (normalization s.1).1 := by
  classical
  obtain ⟨e₀, ⟨σ, htube, hsymm⟩, hw⟩ := exists_isCapChart w.1
  set z₀ := e₀ w.1
  let I : Finset (Fin 3) := Finset.univ.filter fun i => z₀ i = 0
  -- shrink the chart so that the coordinates outside `I` do not vanish
  let V : Set C3 := {z | ∀ i ∉ I, z i ≠ 0}
  have hV : IsOpen V := by
    have : V = ⋂ i ∈ (Iᶜ : Finset (Fin 3)), {z : C3 | z i ≠ 0} := by
      ext z; simp [V]
    rw [this]
    exact isOpen_biInter_finset fun i _ => isOpen_ne_fun (continuous_apply i) continuous_const
  let s₀ : Set Cap := e₀.source ∩ e₀ ⁻¹' V
  have hs₀ : IsOpen s₀ := e₀.continuousOn.isOpen_inter_preimage e₀.open_source hV
  let e := e₀.restrOpen s₀ hs₀
  have he_src : e.source = e₀.source ∩ s₀ := rfl
  have he_tgt : ∀ z, z ∈ e.target ↔ z ∈ e₀.target ∧ e₀.symm z ∈ s₀ := fun z => Iff.rfl
  have hwe : w.1 ∈ e.source := by
    refine ⟨hw, hw, fun i hi => ?_⟩
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hi
  -- the height vanishes at `w`, so some coordinate of `z₀` vanishes
  have hz₀t : z₀ ∈ e₀.target := e₀.map_source hw
  have hIne : I.Nonempty := by
    have hq : q w.1 = 0 := w.2
    have hsy : e₀.symm z₀ = w.1 := e₀.left_inv hw
    rw [← hsy, hsymm z₀ hz₀t, q_capMk, height_chart] at hq
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hq
    exact ⟨i, by simp [I, hi]⟩
  refine ⟨e, I, hwe, hIne, ?_⟩
  -- points of `e.target`: nonvanishing outside `I`
  have htgtV : ∀ z ∈ e.target, z ∈ V := by
    intro z hz
    have h1 := ((he_tgt z).mp hz).2.2
    rwa [mem_preimage, e₀.right_inv ((he_tgt z).mp hz).1] at h1
  have htgt₀ : ∀ z ∈ e.target, z ∈ e₀.target := fun z hz => ((he_tgt z).mp hz).1
  -- the translate putting a chart point into `S` through its `i`-th ray
  have hmemS : ∀ (i : Fin 3) (z : C3), z i = 0 →
      ![0,0,1] ∈ zeroRaySet (deck (rayShift (ray σ i)) (chart σ z)) := by
    intro i z hz
    rw [zeroRaySet_deck]
    exact ⟨ray σ i, ⟨i, hz, rfl⟩, translateRay_rayShift (ray_two σ i)⟩
  let inv : (i : I) × {z : C3 // z∈e.target ∧ z i=0} → S := fun p =>
    ⟨deck (rayShift (ray σ p.1)) (chart σ p.2.1), hmemS p.1 p.2.1 p.2.2.2⟩
  have hinv_norm : ∀ p, (normalization (inv p)).1 = e.symm p.2.1 := by
    intro p
    rw [normalization_val, OpenPartialHomeomorph.coe_restrOpen_symm, hsymm _ (htgt₀ _ p.2.2.1),
      capMk_eq_capMk_iff]
    refine ⟨-rayShift (ray σ p.1), ?_⟩
    show deck _ (deck _ _) = _
    rw [deck_deck, neg_add_cancel, deck_zero_apply]
  have hinv_src : ∀ p, (normalization (inv p)).1 ∈ e.source := by
    intro p
    rw [hinv_norm]
    exact e.map_target p.2.2.1
  -- the translation of a point of the domain
  have hdom : ∀ s : {s : S // (normalization s).1∈e.source},
      ∃ i : I, ∃ hz : e (normalization s.1).1 ∈ e.target ∧ e (normalization s.1).1 i = 0,
        inv ⟨i, ⟨_, hz⟩⟩ = s.1 := by
    intro s
    set z := e (normalization s.1).1
    have hzt : z ∈ e.target := e.map_source s.2
    have hsy : e.symm z = (normalization s.1).1 := e.left_inv s.2
    rw [OpenPartialHomeomorph.coe_restrOpen_symm, hsymm z (htgt₀ z hzt), normalization_val,
      capMk_eq_capMk_iff] at hsy
    obtain ⟨μ, hμ⟩ := hsy
    have hS := s.1.2
    rw [← hμ, zeroRaySet_deck] at hS
    obtain ⟨v, ⟨i, hi0, rfl⟩, hv⟩ := hS
    have hiI : i ∈ I := by
      by_contra hni
      exact htgtV z hzt i hni hi0
    have hμi : μ = rayShift (ray σ i) := (translateRay_eq_v0_iff μ (ray_two σ i)).mp hv
    refine ⟨⟨i, hiI⟩, ⟨hzt, hi0⟩, Subtype.ext ?_⟩
    show deck (rayShift (ray σ i)) (chart σ z) = s.1.1
    rw [← hμi]; exact hμ
  let fwd : {s : S // (normalization s).1∈e.source} → (i : I) × {z : C3 // z∈e.target ∧ z i=0} :=
    fun s => ⟨(hdom s).choose, ⟨_, (hdom s).choose_spec.choose⟩⟩
  have hfwd_inv : ∀ s, inv (fwd s) = s.1 := fun s => (hdom s).choose_spec.choose_spec
  -- the index of a point is determined by the point
  have hindex : ∀ (i j : I) (z : C3) (hz : z ∈ e.target ∧ z i = 0) (z' : C3)
      (hz' : z' ∈ e.target ∧ z' j = 0), inv ⟨i, ⟨z, hz⟩⟩ = inv ⟨j, ⟨z', hz'⟩⟩ → i = j ∧ z = z' := by
    intro i j z hz z' hz' h
    have hn := congrArg (fun s => (normalization s).1) h
    rw [hinv_norm, hinv_norm] at hn
    have hzz : z = z' := by
      have := congrArg e hn
      rwa [e.right_inv hz.1, e.right_inv hz'.1] at this
    subst hzz
    refine ⟨?_, rfl⟩
    have hv := congrArg Subtype.val h
    simp only [inv] at hv
    have hy : ‖height (chart σ z)‖ < 1 := htube z (htgt₀ z hz.1)
    have := deck_injective_tube hy hv
    have hr : ray σ i = ray σ j := by
      have h0 := congrFun this 0
      have h1 := congrFun this 1
      simp [rayShift] at h0 h1
      ext k; fin_cases k
      · exact h0
      · exact h1
      · exact (ray_two σ i).trans (ray_two σ j).symm
    exact Subtype.ext (ray_injective σ hr)
  have hinv_fwd : ∀ p, fwd ⟨inv p, hinv_src p⟩ = p := by
    rintro ⟨i, z, hz⟩
    have h := hfwd_inv ⟨inv ⟨i, z, hz⟩, hinv_src _⟩
    obtain ⟨hij, hzz⟩ := hindex _ _ _ _ _ _ h
    have hj : (fwd ⟨inv ⟨i, z, hz⟩, hinv_src _⟩).1 = i := hij
    exact Sigma.subtype_ext hj hzz
  have hcont_inv : Continuous inv := by
    refine continuous_sigma fun i => ?_
    refine Continuous.subtype_mk ?_ _
    show Continuous fun a : {z : C3 // z∈e.target ∧ z i=0} => deck (rayShift (ray σ i)) (chart σ a.1)
    exact (deck _).continuous.comp ((continuous_chart σ).comp continuous_subtype_val)
  -- the index is locally constant
  have hcont_fwd : Continuous fwd := by
    refine continuous_iff_continuousAt.mpr fun s₀ => ?_
    set i₀ := (fwd s₀).1
    let O : Set Y := deck (rayShift (ray σ i₀)) '' (chart σ '' e.target)
    have hO : IsOpen O := (deck _).isOpenMap _
      ((ModelHypotheses.charts σ).isOpenMap _ e.open_target)
    have hs₀O : s₀.1.1 ∈ O := by
      rw [← hfwd_inv s₀]
      exact ⟨_, ⟨_, (fwd s₀).2.2.1, rfl⟩, rfl⟩
    have hOnhd : {s : {s : S // (normalization s).1∈e.source} | s.1.1 ∈ O} ∈ 𝓝 s₀ :=
      (hO.preimage (continuous_subtype_val.comp continuous_subtype_val)).mem_nhds hs₀O
    have hOi : ∀ s : {s : S // (normalization s).1∈e.source}, s.1.1 ∈ O →
        ∃ hz : e (normalization s.1).1 ∈ e.target ∧ e (normalization s.1).1 i₀ = 0,
          fwd s = ⟨i₀, ⟨_, hz⟩⟩ := by
      intro s hs
      obtain ⟨_, ⟨z, hz, rfl⟩, hzs⟩ := hs
      have hS := s.1.2
      rw [← hzs, zeroRaySet_deck] at hS
      obtain ⟨v, ⟨j, hj0, rfl⟩, hv⟩ := hS
      have hji : ray σ j = ray σ i₀ := by
        have := (translateRay_eq_v0_iff _ (ray_two σ j)).mp hv
        have h0 := congrFun this 0
        have h1 := congrFun this 1
        simp [rayShift] at h0 h1
        ext k; fin_cases k
        · exact h0.symm
        · exact h1.symm
        · exact (ray_two σ j).trans (ray_two σ i₀).symm
      have hj : j = i₀ := ray_injective σ hji
      subst hj
      have hsinv : s.1 = inv ⟨i₀, ⟨z, hz, hj0⟩⟩ := Subtype.ext hzs.symm
      have hfs : fwd s = ⟨i₀, ⟨z, hz, hj0⟩⟩ := by
        have : s = ⟨inv ⟨i₀, ⟨z, hz, hj0⟩⟩, hinv_src _⟩ := Subtype.ext hsinv
        rw [this, hinv_fwd]
      have hz' : e (normalization s.1).1 = z := by
        rw [hsinv, hinv_norm, e.right_inv hz]
      refine ⟨⟨by rw [hz']; exact hz, by rw [hz']; exact hj0⟩, ?_⟩
      rw [hfs]
      exact Sigma.subtype_ext rfl hz'.symm
    let g : {s : S // (normalization s).1∈e.source} → {z : C3 // z∈e.target ∧ z i₀=0} := fun s =>
      ⟨if h : e (normalization s.1).1 ∈ e.target ∧ e (normalization s.1).1 i₀ = 0 then
          e (normalization s.1).1 else (fwd s₀).2.1, by
        split_ifs with h
        · exact h
        · exact (fwd s₀).2.2⟩
    have hcont_e : Continuous fun s : {s : S // (normalization s).1∈e.source} =>
        e (normalization s.1).1 :=
      e.continuousOn.comp_continuous
        ((continuous_subtype_val.comp normalization.continuous).comp continuous_subtype_val) fun s => s.2
    have hcond : ∀ s : {s : S // (normalization s).1∈e.source}, s.1.1 ∈ O →
        e (normalization s.1).1 ∈ e.target ∧ e (normalization s.1).1 i₀ = 0 :=
      fun s hs => (hOi s hs).choose
    have hg : ContinuousAt g s₀ := by
      rw [ContinuousAt, tendsto_subtype_rng]
      have : ContinuousAt (fun s => (g s).1) s₀ := by
        refine hcont_e.continuousAt.congr ?_
        filter_upwards [hOnhd] with s hs
        show e (normalization s.1).1 = (g s).1
        simp only [g, dif_pos (hcond s hs)]
      exact this
    have heq : fwd =ᶠ[𝓝 s₀] Sigma.mk i₀ ∘ g := by
      filter_upwards [hOnhd] with s hs
      rw [(hOi s hs).choose_spec]
      refine Sigma.subtype_ext rfl ?_
      show e (normalization s.1).1 = (g s).1
      simp only [g, dif_pos (hcond s hs)]
    exact ((continuous_sigmaMk (σ := fun i : I => {z : C3 // z∈e.target ∧ z i=0})
      (i := i₀)).continuousAt.comp hg).congr heq.symm
  refine ⟨{ toFun := fwd
            invFun := fun p => ⟨inv p, hinv_src p⟩
            left_inv := fun s => Subtype.ext (hfwd_inv s)
            right_inv := hinv_fwd
            continuous_toFun := hcont_fwd
            continuous_invFun := hcont_inv.subtype_mk _ }, fun s => rfl⟩

/-! ### Holomorphic germs -/

open scoped Manifold ContDiff

/-- The normalization is holomorphic as a map to the cap. -/
theorem contMDiff_normalization_val [ModelHypotheses] :
    ContMDiff 𝓘(ℂ,C2) 𝓘(ℂ,C3) ω (fun s : S => (normalization s).1) := by
  intro s₀
  obtain ⟨⟨σ, i⟩, hi, hs₀⟩ := exists_facePoint s₀
  have hsrc : s₀ ∈ (surfaceMonomialChart σ i hi).source := by
    rw [surfaceMonomialChart_source]; exact hs₀
  have heq : (fun s : S => (normalization s).1) =ᶠ[𝓝 s₀]
      fun s => capChartMap σ (Fin.insertNth i 0 (surfaceMonomialChart σ i hi s)) := by
    filter_upwards [(surfaceMonomialChart σ i hi).open_source.mem_nhds hsrc] with s hs
    rw [surfaceMonomialChart_source] at hs
    obtain ⟨y, rfl⟩ := hs
    rw [surfaceMonomialChart_facePoint, normalization_val,
      capChartMap_of_lt (norm_height_S (facePoint σ i hi y))]
    rfl
  refine ContMDiffAt.congr_of_eventuallyEq ?_ heq
  have hy₀ : ‖height (chart σ (Fin.insertNth i 0 (surfaceMonomialChart σ i hi s₀)))‖ < 1 := by
    obtain ⟨y, rfl⟩ := hs₀
    rw [surfaceMonomialChart_facePoint]
    exact norm_height_S (facePoint σ i hi y)
  have hopen : IsOpen {z : C3 | ‖height (chart σ z)‖ < 1} :=
    isOpen_lt (continuous_norm.comp (height.continuous.comp (continuous_chart σ))) continuous_const
  have h1 : ContMDiffAt 𝓘(ℂ,C3) 𝓘(ℂ,C3) ω (capChartMap σ)
      (Fin.insertNth i 0 (surfaceMonomialChart σ i hi s₀)) :=
    (capCharts_monomial σ).contMDiffAt (hopen.mem_nhds hy₀)
  have h2 : ContMDiffAt 𝓘(ℂ,C2) 𝓘(ℂ,C3) ω (fun y : C2 => (Fin.insertNth i 0 y : C3))
      (surfaceMonomialChart σ i hi s₀) :=
    (analyticAt_insertNth_zero i _).contDiffAt.contMDiffAt
  have h3 : ContMDiffAt 𝓘(ℂ,C2) 𝓘(ℂ,C2) ω (surfaceMonomialChart σ i hi) s₀ :=
    (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (n := ω)
      (surfaceMonomialChart_atlas σ i hi))).contMDiffAt
      ((surfaceMonomialChart σ i hi).open_source.mem_nhds hsrc)
  exact h1.comp s₀ (h2.comp s₀ h3)

def surfaceHolomorphicGerms [ModelHypotheses] (s : S) : Subring (Filter.Germ (nhds s) ℂ) where
  carrier := {g | ∃ f : S → ℂ, ContMDiffAt 𝓘(ℂ,C2) 𝓘(ℂ,ℂ) ω f s ∧ Filter.Germ.ofFun f=g}
  zero_mem' := ⟨fun _ => 0, contMDiffAt_const, rfl⟩
  one_mem' := ⟨fun _ => 1, contMDiffAt_const, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, hf.add hg, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, hf.mul hg, rfl⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨-f, hf.neg, rfl⟩

def fibreHolomorphicGerms [ModelHypotheses] (w : W) : Subring (Filter.Germ (nhds w) ℂ) where
  carrier := {g | ∃ f : Cap → ℂ, ContMDiffAt 𝓘(ℂ,C3) 𝓘(ℂ,ℂ) ω f w.1 ∧ Filter.Germ.ofFun (fun x : W => f x.1)=g}
  zero_mem' := ⟨fun _ => 0, contMDiffAt_const, rfl⟩
  one_mem' := ⟨fun _ => 1, contMDiffAt_const, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, hf.add hg, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, hf.mul hg, rfl⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨-f, hf.neg, rfl⟩

abbrev NormalizationGerms [ModelHypotheses] (w : W) := (s : {s : S // normalization s=w}) → surfaceHolomorphicGerms s.1

theorem tendsto_normalization [ModelHypotheses] {w : W} (s : {s : S // normalization s=w}) :
    Filter.Tendsto normalization (nhds s.1) (nhds w) := by
  have h := normalization.continuous.tendsto s.1
  rwa [s.2] at h

/-- The pullback of a holomorphic germ of the central fibre is holomorphic on the divisor. -/
theorem compTendsto_mem [ModelHypotheses] {w : W} (g : fibreHolomorphicGerms w)
    (s : {s : S // normalization s=w}) :
    g.1.compTendsto normalization (tendsto_normalization s) ∈ surfaceHolomorphicGerms s.1 := by
  obtain ⟨f, hf, hfg⟩ := g.2
  rw [← hfg, Filter.Germ.coe_compTendsto]
  refine ⟨fun t => f (normalization t).1, ?_, rfl⟩
  have : ContMDiffAt 𝓘(ℂ,C3) 𝓘(ℂ,ℂ) ω f (normalization s.1).1 := by rw [s.2]; exact hf
  exact this.comp s.1 (contMDiff_normalization_val s.1)

theorem compTendsto_add {α β : Type} {l : Filter α} {lc : Filter β} {h : β → α}
    (hh : Filter.Tendsto h lc l) (a b : Filter.Germ l ℂ) :
    (a + b).compTendsto h hh = a.compTendsto h hh + b.compTendsto h hh := by
  induction a using Filter.Germ.inductionOn
  induction b using Filter.Germ.inductionOn
  rfl

theorem compTendsto_mul {α β : Type} {l : Filter α} {lc : Filter β} {h : β → α}
    (hh : Filter.Tendsto h lc l) (a b : Filter.Germ l ℂ) :
    (a * b).compTendsto h hh = a.compTendsto h hh * b.compTendsto h hh := by
  induction a using Filter.Germ.inductionOn
  induction b using Filter.Germ.inductionOn
  rfl

def normalizationGermMap [ModelHypotheses] (w : W) : fibreHolomorphicGerms w →+* NormalizationGerms w where
  toFun g s := ⟨g.1.compTendsto normalization (tendsto_normalization s), compTendsto_mem g s⟩
  map_one' := by
    funext s
    exact Subtype.ext (Filter.Germ.const_compTendsto (1 : ℂ) (tendsto_normalization s))
  map_mul' a b := by
    funext s
    exact Subtype.ext (compTendsto_mul (tendsto_normalization s) a.1 b.1)
  map_zero' := by
    funext s
    exact Subtype.ext (Filter.Germ.const_compTendsto (0 : ℂ) (tendsto_normalization s))
  map_add' a b := by
    funext s
    exact Subtype.ext (compTendsto_add (tendsto_normalization s) a.1 b.1)

theorem normalizationGermMap_value [ModelHypotheses] (w : W) (g : fibreHolomorphicGerms w) (s : {s : S // normalization s=w}) :
  (normalizationGermMap w g s).1 = g.1.compTendsto normalization (tendsto_normalization s) := rfl

set_option linter.unusedVariables false in
structure AnalyticNormalizationChart [ModelHypotheses] (w : W) where
  ambient : OpenPartialHomeomorph Cap C3
  contains : w.1∈ambient.source
  centred : ambient w.1=0
  analytic : ContMDiffOn 𝓘(ℂ,C3) 𝓘(ℂ,C3) ω ambient ambient.source
  analytic_inv : ContMDiffOn 𝓘(ℂ,C3) 𝓘(ℂ,C3) ω ambient.symm ambient.target
  branches : Finset (Fin 3)
  nonempty : branches.Nonempty
  fibre_equation : ∀ z∈ambient.target, q (ambient.symm z)=0 ↔ ∏ i∈branches,z i=0
  sourceRing : fibreHolomorphicGerms w ≃+* CrossingRing branches
  branchRings : NormalizationGerms w ≃+* BranchRing branches
  pullback : branchRings.toRingHom.comp (normalizationGermMap w) = (branchRingMap branches).comp sourceRing.toRingHom
  sourceRing_value : ∀ f : Cap → ℂ, ∀ hf : ContMDiffAt 𝓘(ℂ,C3) 𝓘(ℂ,ℂ) ω f w.1,
    ∃ hg ha, sourceRing ⟨Filter.Germ.ofFun (fun x : W => f x.1),hg⟩ =
      Ideal.Quotient.mk (crossingIdeal branches) ⟨Filter.Germ.ofFun (f ∘ ambient.symm),ha⟩

end Geometry.Toric.A2
