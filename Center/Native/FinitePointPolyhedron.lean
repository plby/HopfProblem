/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.FinitePointLattices

/-!
# The parity lattice of the order-three cone point

The sublattice `{x ∈ ℤ³ | x₀ + x₁ + x₂ even}` and its coordinates `(x₀, x₁, x₂) ↦ (x₀, x₁, x₀ + x₁ + 2 x₂)`.
-/

noncomputable section
universe u v w
open CategoryTheory
attribute [local instance] Classical.propDecidable
open scoped BigOperators Matrix
open Center.Native.FinitePoint.Lattice
open scoped BigOperators

namespace Center.Native.FinitePoint.Polyhedron

/-- The lattice of integer vectors with even coordinate sum. -/
def parityLattice : Submodule ℤ (Fin 3 → ℤ) where
  carrier := {x | (2 : ℤ) ∣ x 0 + x 1 + x 2}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    have h : (x + y) 0 + (x + y) 1 + (x + y) 2 = (x 0 + x 1 + x 2) + (y 0 + y 1 + y 2) := by
      simp only [Pi.add_apply]; ring
    show (2 : ℤ) ∣ _
    rw [h]
    exact dvd_add hx hy
  smul_mem' := by
    intro c x hx
    have h : (c • x) 0 + (c • x) 1 + (c • x) 2 = c * (x 0 + x 1 + x 2) := by
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    show (2 : ℤ) ∣ _
    rw [h]
    exact Dvd.dvd.mul_left hx c

theorem mem_parityLattice_iff (x : Fin 3 → ℤ) : x ∈ parityLattice ↔ (2 : ℤ) ∣ x 0 + x 1 + x 2 :=
  Iff.rfl

/-- The coordinates `(x₀, x₁, x₂) ↦ (x₀, x₁, x₀ + x₁ + 2 x₂)` of the parity lattice. -/
def latticeEquiv : (Fin 3 → ℤ) ≃ₗ[ℤ] parityLattice where
  toFun x := ⟨![x 0, x 1, x 0 + x 1 + 2 * x 2], by
    rw [mem_parityLattice_iff]
    exact ⟨x 0 + x 1 + x 2, by simp; ring⟩⟩
  invFun y := ![y.val 0, y.val 1, (y.val 2 - y.val 0 - y.val 1) / 2]
  map_add' x y := by
    apply Subtype.ext
    ext j; fin_cases j <;> simp <;> ring
  map_smul' c x := by
    apply Subtype.ext
    ext j; fin_cases j <;> simp <;> ring
  left_inv x := by
    ext j
    fin_cases j <;> simp
    omega
  right_inv y := by
    apply Subtype.ext
    obtain ⟨k, hk⟩ := (mem_parityLattice_iff y.val).mp y.property
    ext j
    fin_cases j <;> simp
    omega

theorem latticeEquiv_apply (x : Fin 3 → ℤ) : (latticeEquiv x).val = ![x 0,x 1,x 0+x 1+2*x 2] :=
  rfl

theorem latticeEquiv_symm (x : parityLattice) : latticeEquiv.symm x = ![x.val 0,x.val 1,(x.val 2-x.val 0-x.val 1)/2] :=
  rfl

/-! ## The Voronoi polyhedron -/

/-- Euclidean three-space. -/
abbrev ambient : Type :=
  EuclideanSpace ℝ (Fin 3)

/-- A lattice vector as a point of `ℝ³`. -/
def latticePoint (x : parityLattice) : ambient :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun j => (x.val j : ℝ))

/-- The rhombic dodecahedron `|xᵢ ± xⱼ| ≤ 1`. -/
def polyhedron : Set ambient :=
  {x | ∀ i j : Fin 3, i<j → |x i+x j|≤1 ∧ |x i-x j|≤1}

theorem latticePoint_apply (a : parityLattice) (i : Fin 3) : latticePoint a i = (a.val i : ℝ) :=
  rfl

theorem latticePoint_add (a b : parityLattice) : latticePoint (a + b) = latticePoint a + latticePoint b := by
  ext i
  simp [latticePoint_apply]

theorem latticePoint_neg (a : parityLattice) : latticePoint (-a) = -latticePoint a := by
  ext i
  simp [latticePoint_apply]

theorem latticePoint_sub (a b : parityLattice) : latticePoint (a - b) = latticePoint a - latticePoint b := by
  ext i
  simp [latticePoint_apply]

theorem latticePoint_eq_zero {a : parityLattice} (h : latticePoint a = 0) : a = 0 := by
  apply Subtype.ext
  funext i
  have := congrArg (fun y : ambient => y i) h
  simp only [latticePoint_apply, PiLp.zero_apply, Int.cast_eq_zero] at this
  exact this

theorem norm_sq_three (y : ambient) : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

/-- The nearest-point inequality against a lattice vector, in coordinates. -/
theorem norm_le_sub_iff (x : ambient) (a : parityLattice) :
    ‖x‖ ≤ ‖x - latticePoint a‖ ↔
      2 * ((a.val 0 : ℝ) * x 0 + a.val 1 * x 1 + a.val 2 * x 2) ≤
        (a.val 0 : ℝ) ^ 2 + (a.val 1 : ℝ) ^ 2 + (a.val 2 : ℝ) ^ 2 := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_three, norm_sq_three]
  simp only [PiLp.sub_apply, latticePoint_apply]
  constructor <;> intro h <;> nlinarith

/-- The contribution `a² - 2 a x` of one coordinate, for `|x| ≤ 1`. -/
theorem coordinate_cases (a : ℤ) (x : ℝ) (hx : |x| ≤ 1) :
    (a % 2 = 0 ∧ (a : ℝ) ^ 2 - 2 * a * x = 0) ∨ (a % 2 = 1 ∧ (a : ℝ) ^ 2 - 2 * a * x = 1 - 2 * x) ∨
      (a % 2 = 1 ∧ (a : ℝ) ^ 2 - 2 * a * x = 1 + 2 * x) ∨
      (a % 2 = 0 ∧ 0 ≤ (a : ℝ) ^ 2 - 2 * a * x) ∨ (a % 2 = 1 ∧ 3 ≤ (a : ℝ) ^ 2 - 2 * a * x) := by
  obtain ⟨hx1, hx2⟩ := abs_le.mp hx
  rcases (show a = 0 ∨ a = 1 ∨ a = -1 ∨ 2 ≤ a ∨ a ≤ -2 by omega) with h | h | h | h | h
  · left; subst h; simp
  · right; left; subst h; norm_num
  · right; right; left; subst h; norm_num
  · have hr : (2 : ℝ) ≤ a := by exact_mod_cast h
    rcases Int.emod_two_eq_zero_or_one a with he | ho
    · right; right; right; left; exact ⟨he, by nlinarith⟩
    · right; right; right; right
      have h3 : 3 ≤ a := by omega
      have hr3 : (3 : ℝ) ≤ a := by exact_mod_cast h3
      exact ⟨ho, by nlinarith⟩
  · have hr : (a : ℝ) ≤ -2 := by exact_mod_cast h
    rcases Int.emod_two_eq_zero_or_one a with he | ho
    · right; right; right; left; exact ⟨he, by nlinarith⟩
    · right; right; right; right
      have h3 : a ≤ -3 := by omega
      have hr3 : (a : ℝ) ≤ -3 := by exact_mod_cast h3
      exact ⟨ho, by nlinarith⟩

/-- Points of the rhombic dodecahedron are at least as close to `0` as to any lattice vector. -/
theorem polyhedron_nearest (x : ambient) (hx : x ∈ polyhedron) (a : parityLattice) :
    ‖x‖ ≤ ‖x - latticePoint a‖ := by
  rw [norm_le_sub_iff]
  obtain ⟨h01a, h01b⟩ := hx 0 1 (by decide)
  obtain ⟨h02a, h02b⟩ := hx 0 2 (by decide)
  obtain ⟨h12a, h12b⟩ := hx 1 2 (by decide)
  obtain ⟨p1, p2⟩ := abs_le.mp h01a
  obtain ⟨p3, p4⟩ := abs_le.mp h01b
  obtain ⟨p5, p6⟩ := abs_le.mp h02a
  obtain ⟨p7, p8⟩ := abs_le.mp h02b
  obtain ⟨p9, p10⟩ := abs_le.mp h12a
  obtain ⟨p11, p12⟩ := abs_le.mp h12b
  have hx0 : |x 0| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hx1 : |x 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hx2 : |x 2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hpar : (a.val 0 + a.val 1 + a.val 2) % 2 = 0 :=
    Int.emod_eq_zero_of_dvd ((mem_parityLattice_iff _).mp a.property)
  rcases coordinate_cases (a.val 0) (x 0) hx0 with ⟨c0, f0⟩ | ⟨c0, f0⟩ | ⟨c0, f0⟩ | ⟨c0, f0⟩ | ⟨c0, f0⟩ <;>
  rcases coordinate_cases (a.val 1) (x 1) hx1 with ⟨c1, f1⟩ | ⟨c1, f1⟩ | ⟨c1, f1⟩ | ⟨c1, f1⟩ | ⟨c1, f1⟩ <;>
  rcases coordinate_cases (a.val 2) (x 2) hx2 with ⟨c2, f2⟩ | ⟨c2, f2⟩ | ⟨c2, f2⟩ | ⟨c2, f2⟩ | ⟨c2, f2⟩ <;>
  first | omega | linarith

theorem voronoi (x : ambient) : x ∈ polyhedron ↔ ∀ a : parityLattice, ‖x‖ ≤ ‖x-latticePoint a‖ := by
  refine ⟨fun hx a => polyhedron_nearest x hx a, fun h => ?_⟩
  have hv : ∀ v : Fin 3 → ℤ, (2 : ℤ) ∣ v 0 + v 1 + v 2 →
      2 * ((v 0 : ℝ) * x 0 + v 1 * x 1 + v 2 * x 2) ≤ (v 0 : ℝ) ^ 2 + (v 1 : ℝ) ^ 2 + (v 2 : ℝ) ^ 2 :=
    fun v hv => (norm_le_sub_iff x ⟨v, hv⟩).mp (h ⟨v, hv⟩)
  have e1 := hv ![1, 1, 0] (by decide)
  have e2 := hv ![-1, -1, 0] (by decide)
  have e3 := hv ![1, -1, 0] (by decide)
  have e4 := hv ![-1, 1, 0] (by decide)
  have e5 := hv ![1, 0, 1] (by decide)
  have e6 := hv ![-1, 0, -1] (by decide)
  have e7 := hv ![1, 0, -1] (by decide)
  have e8 := hv ![-1, 0, 1] (by decide)
  have e9 := hv ![0, 1, 1] (by decide)
  have e10 := hv ![0, -1, -1] (by decide)
  have e11 := hv ![0, 1, -1] (by decide)
  have e12 := hv ![0, -1, 1] (by decide)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Int.cast_one, Int.cast_neg, Int.cast_zero] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue] at hij ⊢ <;>
    first
    | exact absurd hij (by decide)
    | exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

theorem nearest_point (x : ambient) : ∃ a : parityLattice, ∀ b : parityLattice, ‖x-latticePoint a‖ ≤ ‖x-latticePoint b‖ := by
  set N : ℤ := ⌈2 * ‖x‖⌉
  let S : Set parityLattice := {a | ‖x - latticePoint a‖ ≤ ‖x‖}
  have hbound : ∀ a ∈ S, ∀ i, |(a.val i : ℝ)| ≤ 2 * ‖x‖ := by
    intro a ha i
    have h1 : ‖latticePoint a‖ ≤ 2 * ‖x‖ := by
      have := norm_sub_le x (x - latticePoint a)
      rw [sub_sub_cancel] at this
      have ha' : ‖x - latticePoint a‖ ≤ ‖x‖ := ha
      linarith
    have h2 := PiLp.norm_apply_le (latticePoint a) i
    rw [latticePoint_apply, Real.norm_eq_abs] at h2
    linarith
  have hfin : S.Finite := by
    have hbox : (Set.Icc (fun _ => -N) (fun _ => N) : Set (Fin 3 → ℤ)).Finite := Set.finite_Icc _ _
    refine (hbox.preimage Subtype.val_injective.injOn).subset ?_
    intro a ha
    have hb := hbound a ha
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have h1 := neg_abs_le (a.val i : ℝ)
      have h2 : -(N : ℝ) ≤ (a.val i : ℝ) := by
        have := Int.le_ceil (2 * ‖x‖); linarith [hb i]
      exact_mod_cast h2
    · have h2 : (a.val i : ℝ) ≤ N := by
        have := Int.le_ceil (2 * ‖x‖); linarith [hb i, le_abs_self (a.val i : ℝ)]
      exact_mod_cast h2
  have h0 : (0 : parityLattice) ∈ S := by
    show ‖x - latticePoint 0‖ ≤ ‖x‖
    have : latticePoint 0 = 0 := by ext i; simp [latticePoint_apply]
    rw [this, sub_zero]
  obtain ⟨a, ha, hmin⟩ := hfin.toFinset.exists_min_image (fun a => ‖x - latticePoint a‖)
    ⟨0, hfin.mem_toFinset.mpr h0⟩
  refine ⟨a, fun b => ?_⟩
  by_cases hb : b ∈ S
  · exact hmin b (hfin.mem_toFinset.mpr hb)
  · have ha' : ‖x - latticePoint a‖ ≤ ‖x‖ := hfin.mem_toFinset.mp ha
    have hb' : ‖x‖ < ‖x - latticePoint b‖ := lt_of_not_ge hb
    linarith

/-- The translate `P + a`. -/
def translate (a : parityLattice) : Set ambient :=
  (fun x => x+latticePoint a) '' polyhedron

theorem tiling_cover : (⋃ a : parityLattice, translate a) = Set.univ := by
  refine Set.eq_univ_of_forall fun y => ?_
  obtain ⟨a, ha⟩ := nearest_point y
  refine Set.mem_iUnion.mpr ⟨a, y - latticePoint a, (voronoi _).mpr fun b => ?_, sub_add_cancel _ _⟩
  have := ha (a + b)
  rwa [latticePoint_add, ← sub_sub] at this

theorem tiling_interiors (a b : parityLattice) (h : a ≠ b) : Disjoint (interior (translate a)) (interior (translate b)) := by
  rw [Set.disjoint_left]
  intro y hya hyb
  have hT : ∀ c, translate c = (Homeomorph.addRight (latticePoint c)) '' polyhedron := fun c => rfl
  rw [hT, ← (Homeomorph.addRight _).image_interior] at hya hyb
  obtain ⟨x1, hx1, rfl⟩ := hya
  obtain ⟨x2, hx2, hx12⟩ := hyb
  simp only [Homeomorph.coe_addRight] at hx12
  set c := b - a
  have hc : latticePoint c = latticePoint b - latticePoint a := latticePoint_sub b a
  have hx1c : x1 - latticePoint c = x2 := by
    have : x2 = x1 + latticePoint a - latticePoint b := eq_sub_of_add_eq hx12
    rw [hc, this]; abel
  have e1 : ‖x1‖ ≤ ‖x1 - latticePoint c‖ := polyhedron_nearest x1 (interior_subset hx1) c
  have e2 : ‖x2‖ ≤ ‖x2 - latticePoint (-c)‖ := polyhedron_nearest x2 (interior_subset hx2) (-c)
  rw [latticePoint_neg, sub_neg_eq_add, ← hx1c, sub_add_cancel] at e2
  have heq : ‖x1‖ = ‖x1 - latticePoint c‖ := le_antisymm e1 e2
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx1)
  set w := latticePoint c
  set t : ℝ := ε / (2 * (‖w‖ + 1))
  have ht : 0 < t := div_pos hε (by positivity)
  have hmem : x1 + t • w ∈ polyhedron := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    have : t * ‖w‖ ≤ ε / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [norm_nonneg w]
    linarith
  have e3 := polyhedron_nearest _ hmem c
  have hsq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr e3
  have hsq' : ‖x1 - w‖ ^ 2 = ‖x1‖ ^ 2 := by rw [heq]
  rw [show x1 + t • w - w = (x1 - w) + t • w by abel, norm_add_sq_real, norm_add_sq_real,
    inner_smul_right, inner_smul_right, inner_sub_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at hsq
  rw [real_inner_self_eq_norm_sq] at hsq
  have hw : ‖w‖ ^ 2 ≤ 0 := by nlinarith
  have hw0 : w = 0 := by
    have : ‖w‖ = 0 := by nlinarith [norm_nonneg w]
    exact norm_eq_zero.mp this
  exact h (by have := latticePoint_eq_zero hw0; rw [sub_eq_zero] at this; exact this.symm)

set_option linter.unusedVariables false in
theorem face_translation (a : parityLattice) (ha : ∑ j : Fin 3, a.val j ^ 2 = 2) :
    (fun x : ambient => x-latticePoint a) '' (polyhedron ∩ translate a) = polyhedron ∩ translate (-a) := by
  ext z
  constructor
  · rintro ⟨x, ⟨hxP, ⟨w, hwP, rfl⟩⟩, rfl⟩
    refine ⟨by simpa using hwP, w + latticePoint a, hxP, ?_⟩
    simp [latticePoint_neg]
  · rintro ⟨hzP, ⟨w, hwP, rfl⟩⟩
    refine ⟨w, ⟨hwP, w + latticePoint (-a), hzP, ?_⟩, ?_⟩
    · simp [latticePoint_neg]
    · simp [latticePoint_neg, sub_eq_add_neg]

/-! ## Normalization of vertex sets -/

/-- The representative `ρ(v)` of a doubled vertex modulo `2L`. -/
def vertexRepresentative (v : Fin 3 → ℤ) : Fin 3 → ℤ :=
  ![v 0 % 2,v 1 % 2,(v 2 % 2)+((∑ j, v j)-(∑ j, v j % 2)) % 4]

theorem vertexRepresentative_translate (v : Fin 3 → ℤ) (a : parityLattice) :
    vertexRepresentative (v + 2 • a.val) = vertexRepresentative v := by
  have ha := (mem_parityLattice_iff _).mp a.property
  ext j
  fin_cases j <;> simp [vertexRepresentative, Fin.sum_univ_three] <;> omega

/-- The lexicographic order on doubled vertices. -/
def lexLE (x y : Fin 3 → ℤ) : Prop :=
  x=y ∨ ∃ j : Fin 3, (∀ k : Fin 3, k<j → x k=y k) ∧ x j<y j

theorem lexLE_iff (x y : Fin 3 → ℤ) : lexLE x y ↔ toLex x ≤ toLex y := by
  rw [le_iff_eq_or_lt, toLex_inj]
  rfl

/-- The lexicographically least vertex of a nonempty vertex set. -/
def leastVertex (V : Finset (Fin 3 → ℤ)) (hV : V.Nonempty) : Fin 3 → ℤ :=
  ofLex ((V.image toLex).min' (hV.image _))

theorem leastVertex_spec (V : Finset (Fin 3 → ℤ)) (hV : V.Nonempty) : leastVertex V hV ∈ V ∧ ∀ v ∈ V, lexLE (leastVertex V hV) v := by
  refine ⟨?_, fun v hv => ?_⟩
  · obtain ⟨w, hw, hw'⟩ := Finset.mem_image.mp ((V.image toLex).min'_mem (hV.image _))
    rw [leastVertex, ← hw']
    exact hw
  · rw [lexLE_iff, leastVertex, toLex_ofLex]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hv)

/-- The normalization of a vertex set: its least vertex is moved to its representative. -/
def normalize (V : Finset (Fin 3 → ℤ)) : Finset (Fin 3 → ℤ) :=
  if h : V.Nonempty then V.image (fun x => x-leastVertex V h+vertexRepresentative (leastVertex V h)) else ∅

theorem normalize_formula (V : Finset (Fin 3 → ℤ)) (hV : V.Nonempty) :
    normalize V = V.image (fun x => x-leastVertex V hV+vertexRepresentative (leastVertex V hV)) := by
  rw [normalize, dif_pos hV]

theorem toLex_add_monotone (c : Fin 3 → ℤ) :
    Monotone (fun l : Lex (Fin 3 → ℤ) => toLex (ofLex l + c)) := by
  intro l m h
  rcases (le_iff_eq_or_lt.mp h) with h | ⟨j, hj, hlt⟩
  · rw [h]
  · refine le_of_lt ⟨j, fun k hk => ?_, ?_⟩
    · show l k + c k = m k + c k
      rw [hj k hk]
    · show l j + c j < m j + c j
      exact add_lt_add_left hlt _

theorem leastVertex_translate (V : Finset (Fin 3 → ℤ)) (hV : V.Nonempty) (c : Fin 3 → ℤ) :
    leastVertex (V.image (fun v => v + c)) (hV.image _) = leastVertex V hV + c := by
  obtain ⟨h1, h2⟩ := leastVertex_spec (V.image (fun v => v + c)) (hV.image _)
  obtain ⟨g1, g2⟩ := leastVertex_spec V hV
  have hm : ∀ x y : Fin 3 → ℤ, toLex x ≤ toLex y → toLex (x + c) ≤ toLex (y + c) :=
    fun x y h => toLex_add_monotone c h
  apply toLex.injective
  apply le_antisymm
  · exact (lexLE_iff _ _).mp (h2 _ (Finset.mem_image_of_mem _ g1))
  · obtain ⟨w, hw, hw'⟩ := Finset.mem_image.mp h1
    rw [← hw']
    exact hm _ _ ((lexLE_iff _ _).mp (g2 w hw))

theorem normalize_translate (V : Finset (Fin 3 → ℤ)) (a : parityLattice) :
    normalize (V.image (fun v => v+2 • a.val)) = normalize V := by
  by_cases hV : V.Nonempty
  · rw [normalize_formula _ (hV.image _), normalize_formula _ hV, leastVertex_translate V hV,
      vertexRepresentative_translate, Finset.image_image]
    congr 1
    funext x
    simp only [Function.comp_apply]
    abel
  · rw [Finset.not_nonempty_iff_eq_empty] at hV
    subst hV
    rfl

/-! ## The cell labels -/

/-- The three vertex classes. -/
def vertexLabels : Fin 3 → (Fin 3 → ℤ) :=
  ![![0,0,2],![1,1,1],![1,1,3]]

/-- The eight edge classes. -/
def edgeLabels : Fin 8 → (Fin 2 → (Fin 3 → ℤ)) :=
  ![![![0,0,2],![1,-1,1]],![![0,0,2],![1,-1,3]],![![0,0,2],![1,1,1]],![![0,0,2],![1,1,3]],![![1,1,1],![2,0,0]],![![1,1,1],![2,2,2]],![![1,1,3],![2,0,4]],![![1,1,3],![2,2,2]]]

/-- The six face classes. -/
def faceLabels : Fin 6 → Finset (Fin 3 → ℤ) :=
  ![{![0,0,2],![1,-1,1],![1,-1,3],![2,-2,2]},{![0,0,2],![1,-1,1],![1,1,1],![2,0,0]},{![0,0,2],![1,-1,3],![1,1,3],![2,0,4]},{![0,0,2],![1,1,1],![1,1,3],![2,2,2]},{![1,1,1],![2,0,0],![2,2,2],![3,1,1]},{![1,1,3],![2,0,4],![2,2,2],![3,1,3]}]

/-- The normalized vertex set of the rhombic dodecahedron (doubled coordinates). -/
def topLabel : Finset (Fin 3 → ℤ) :=
  {![0,0,2],![4,0,2],![2,2,2],![2,-2,2],![2,0,4],![2,0,0],![1,1,1],![1,1,3],![1,-1,1],![1,-1,3],
    ![3,1,1],![3,1,3],![3,-1,1],![3,-1,3]}

/-- The orbit labels of the open `k`-cells. -/
def faceOrbitLabels (k : ℕ) : Finset (Finset (Fin 3 → ℤ)) :=
  if k = 0 then Finset.univ.image (fun j => {vertexLabels j}) else
  if k = 1 then Finset.univ.image (fun j => {edgeLabels j 0,edgeLabels j 1}) else
  if k = 2 then Finset.univ.image faceLabels else
  if k = 3 then {topLabel} else ∅

theorem orbit_exhaustion :
    faceOrbitLabels 0 = Finset.univ.image (fun j => {vertexLabels j}) ∧
    faceOrbitLabels 1 = Finset.univ.image (fun j => {edgeLabels j 0,edgeLabels j 1}) ∧
    faceOrbitLabels 2 = Finset.univ.image faceLabels ∧ (faceOrbitLabels 3).card=1 := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp [faceOrbitLabels]

theorem faceOrbitLabels_card (k : ℕ) : (faceOrbitLabels k).card =
    if k=0 then 3 else if k=1 then 8 else if k=2 then 6 else if k=3 then 1 else 0 := by
  rcases k with _ | _ | _ | _ | k
  · decide
  · decide
  · decide
  · decide
  · simp [faceOrbitLabels]

end Center.Native.FinitePoint.Polyhedron

end
