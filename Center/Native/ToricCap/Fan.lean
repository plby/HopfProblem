/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# The periodic `A₂` fan (paper Construction 2.5)

The cusp cap is the toric threefold of the fan `Σ` in `N = Λ_tor ⊕ ℤ ≅ ℤ³` whose maximal cones
are the cones over the triangles of the periodic `A₂` triangulation of `Λ_tor ⊗ ℝ ≅ ℝ²` placed at
height one.  The triangulation is cut out by the three families of lines `x = a`, `y = b`,
`x + y = c` (`a, b, c ∈ ℤ`); its triangles are

* the "up" triangle `up(a, b)` with vertices `(a, b), (a+1, b), (a, b+1)`, and
* the "down" triangle `down(a, b)` with vertices `(a+1, b), (a, b+1), (a+1, b+1)`,

so its edge directions are `(1, 0)`, `(-1, 1)`, `(0, -1)` — the paper's `n₁ = w̃`,
`n₂ = d̃ - w̃`, `n₃ = -d̃` with `Λ_tor = ⟨w̃, d̃⟩`.  This module records

* the maximal cones `Tri`, their three rays `ray σ i ∈ N` (all at height one) and the dual basis
  `dual σ i ∈ M = Hom(N, ℤ)`, with `⟨dual σ i, ray σ j⟩ = δᵢⱼ` (every maximal cone is
  unimodular) and the expansion `m = ∑ᵢ ⟨m, ray σ i⟩ dual σ i`;
* the translation action of `ℤ²` on the fan: `shift μ` moves `(a, b)` to `(a + μ₁, b + μ₂)`,
  realised on `N` by the lattice automorphism `latticeShift μ : (y, k) ↦ (y + k μ, k)` and on
  `M` by its transpose `dualShift μ`;
* the **separation lemma** for pairs of maximal cones: if `v` is a ray of `σ'` that is not a
  ray of `σ`, there is `m ∈ M` which is `≤ 0` on the rays of `σ`, `≥ 0` on the rays of `σ'`
  and `> 0` on `v` (one of the three lines of the arrangement separates the two triangles).
  This is what makes the glued toric threefold Hausdorff.

Everything in this module is proved.
-/

namespace Center.Native.ToricCap

/-- The lattice `N = Λ_tor ⊕ ℤ ≅ ℤ³`; the last coordinate is the height. -/
abbrev N := Fin 3 → ℤ

/-- The dual lattice `M = Hom(N, ℤ) ≅ ℤ³` of characters. -/
abbrev M := Fin 3 → ℤ

/-- The pairing `M × N → ℤ`. -/
def pair (m : M) (v : N) : ℤ := ∑ k, m k * v k

theorem pair_apply (m : M) (v : N) : pair m v = m 0 * v 0 + m 1 * v 1 + m 2 * v 2 := by
  simp [pair, Fin.sum_univ_three]

theorem pair_add_left (m m' : M) (v : N) : pair (m + m') v = pair m v + pair m' v := by
  simp only [pair_apply, Pi.add_apply]; ring

theorem pair_neg_left (m : M) (v : N) : pair (-m) v = -pair m v := by
  simp only [pair_apply, Pi.neg_apply]; ring

theorem pair_zsmul_left (e : ℤ) (m : M) (v : N) : pair (e • m) v = e * pair m v := by
  simp only [pair_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem pair_sum_left {ι : Type*} (s : Finset ι) (f : ι → M) (v : N) :
    pair (∑ i ∈ s, f i) v = ∑ i ∈ s, pair (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pair]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, pair_add_left, ih]

/-- The height character `t = χ^{(0,0,1)}`. -/
def heightChar : M := ![0, 0, 1]

/-- The maximal cones of the fan: the triangles `(a, b, up?)` of the periodic `A₂`
triangulation.  (A product, so that the discrete topology and countability come for free.) -/
abbrev Tri := ℤ × ℤ × Bool

/-- The three rays of the cone over a triangle, at height one. -/
def ray (σ : Tri) : Fin 3 → N :=
  if σ.2.2 then ![![σ.1, σ.2.1, 1], ![σ.1 + 1, σ.2.1, 1], ![σ.1, σ.2.1 + 1, 1]]
  else ![![σ.1 + 1, σ.2.1, 1], ![σ.1, σ.2.1 + 1, 1], ![σ.1 + 1, σ.2.1 + 1, 1]]

/-- The dual basis of the three rays. -/
def dual (σ : Tri) : Fin 3 → M :=
  if σ.2.2 then ![![-1, -1, σ.1 + σ.2.1 + 1], ![1, 0, -σ.1], ![0, 1, -σ.2.1]]
  else ![![0, -1, σ.2.1 + 1], ![-1, 0, σ.1 + 1], ![1, 1, -(σ.1 + σ.2.1 + 1)]]

/-- Every ray lies at height one. -/
theorem ray_height (σ : Tri) (i : Fin 3) : ray σ i 2 = 1 := by
  rcases σ with ⟨a, b, u⟩
  cases u <;> fin_cases i <;> simp [ray]

theorem pair_heightChar_ray (σ : Tri) (i : Fin 3) : pair heightChar (ray σ i) = 1 := by
  rw [pair_apply, ray_height]; simp [heightChar]

/-- The ray coordinates of a triangle `(a, b, _)` lie in `{a, a + 1}` and `{b, b + 1}`. -/
theorem ray_zero_bounds (σ : Tri) (i : Fin 3) : σ.1 ≤ ray σ i 0 ∧ ray σ i 0 ≤ σ.1 + 1 := by
  rcases σ with ⟨a, b, u⟩
  cases u <;> fin_cases i <;> simp [ray]

theorem ray_one_bounds (σ : Tri) (i : Fin 3) : σ.2.1 ≤ ray σ i 1 ∧ ray σ i 1 ≤ σ.2.1 + 1 := by
  rcases σ with ⟨a, b, u⟩
  cases u <;> fin_cases i <;> simp [ray]

/-- Unimodularity: the dual basis pairs to the Kronecker delta. -/
theorem pair_dual_ray (σ : Tri) (i j : Fin 3) : pair (dual σ i) (ray σ j) = if i = j then 1 else 0 := by
  rcases σ with ⟨a, b, u⟩
  cases u <;> fin_cases i <;> fin_cases j <;> simp [pair_apply, ray, dual] <;> ring

/-- The expansion of a character in the dual basis of a maximal cone. -/
theorem sum_pair_smul_dual (σ : Tri) (m : M) : ∑ i, pair m (ray σ i) • dual σ i = m := by
  rcases σ with ⟨a, b, u⟩
  funext k
  cases u <;> fin_cases k <;> simp [pair_apply, ray, dual, Fin.sum_univ_three] <;> ring

/-- The pairing of a character with a vector expands through the dual basis. -/
theorem pair_eq_sum (σ : Tri) (m : M) (v : N) :
    pair m v = ∑ i, pair m (ray σ i) * pair (dual σ i) v := by
  conv_lhs => rw [← sum_pair_smul_dual σ m]
  rw [pair_sum_left]
  simp only [pair_zsmul_left]

/-- The rays of a maximal cone are distinct. -/
theorem ray_injective (σ : Tri) : Function.Injective (ray σ) := by
  intro i j hij
  have := pair_dual_ray σ i j
  rw [← hij, pair_dual_ray, if_pos rfl] at this
  by_contra h
  rw [if_neg h] at this
  exact one_ne_zero this

/-! ## The translation action of `ℤ²` -/

/-- The translation of the triangulation by `μ ∈ ℤ²`. -/
def shift (μ : ℤ × ℤ) (σ : Tri) : Tri := (σ.1 + μ.1, σ.2.1 + μ.2, σ.2.2)

/-- The lattice automorphism `(y, k) ↦ (y + k μ, k)` of `N` (the paper's `(y, k) ↦ (y + k B₀ λ, k)`
with `μ = B₀ λ`). -/
def latticeShift (μ : ℤ × ℤ) (v : N) : N := ![v 0 + v 2 * μ.1, v 1 + v 2 * μ.2, v 2]

/-- The transpose `(p, q, r) ↦ (p, q, r + p μ₁ + q μ₂)` on `M`. -/
def dualShift (μ : ℤ × ℤ) (m : M) : M := ![m 0, m 1, m 2 + m 0 * μ.1 + m 1 * μ.2]

theorem shift_zero (σ : Tri) : shift 0 σ = σ := by simp [shift]

theorem shift_add (μ ν : ℤ × ℤ) (σ : Tri) : shift μ (shift ν σ) = shift (ν + μ) σ := by
  simp [shift, add_assoc]

theorem shift_neg_shift (μ : ℤ × ℤ) (σ : Tri) : shift (-μ) (shift μ σ) = σ := by
  simp [shift]

theorem latticeShift_neg_latticeShift (μ : ℤ × ℤ) (v : N) :
    latticeShift (-μ) (latticeShift μ v) = v := by
  funext k; fin_cases k <;> simp [latticeShift]

theorem dualShift_neg_dualShift (μ : ℤ × ℤ) (m : M) : dualShift (-μ) (dualShift μ m) = m := by
  funext k; fin_cases k <;> simp [dualShift]; ring

theorem latticeShift_injective (μ : ℤ × ℤ) : Function.Injective (latticeShift μ) :=
  Function.LeftInverse.injective (latticeShift_neg_latticeShift μ)

theorem dualShift_injective (μ : ℤ × ℤ) : Function.Injective (dualShift μ) :=
  Function.LeftInverse.injective (dualShift_neg_dualShift μ)

theorem latticeShift_surjective (μ : ℤ × ℤ) : Function.Surjective (latticeShift μ) :=
  fun v => ⟨latticeShift (-μ) v, by simpa using latticeShift_neg_latticeShift (-μ) v⟩

theorem dualShift_surjective (μ : ℤ × ℤ) : Function.Surjective (dualShift μ) :=
  fun m => ⟨dualShift (-μ) m, by simpa using dualShift_neg_dualShift (-μ) m⟩

/-- The rays of the translated cone are the translated rays. -/
theorem ray_shift (μ : ℤ × ℤ) (σ : Tri) (i : Fin 3) : ray (shift μ σ) i = latticeShift μ (ray σ i) := by
  rcases σ with ⟨a, b, u⟩
  funext k
  cases u <;> fin_cases i <;> fin_cases k <;> simp [ray, shift, latticeShift] <;> ring

/-- The pairing is equivariant: `⟨dualShift μ m, v⟩ = ⟨m, latticeShift μ v⟩`. -/
theorem pair_dualShift (μ : ℤ × ℤ) (m : M) (v : N) :
    pair (dualShift μ m) v = pair m (latticeShift μ v) := by
  simp only [pair_apply, dualShift, latticeShift]
  simp; ring

/-- The dual basis of the translated cone is the inverse transpose of the original one. -/
theorem dual_shift (μ : ℤ × ℤ) (σ : Tri) (i : Fin 3) : dual (shift μ σ) i = dualShift (-μ) (dual σ i) := by
  rcases σ with ⟨a, b, u⟩
  funext k
  cases u <;> fin_cases i <;> fin_cases k <;> simp [dual, shift, dualShift] <;> ring

theorem dualShift_heightChar (μ : ℤ × ℤ) : dualShift μ heightChar = heightChar := by
  funext k; fin_cases k <;> simp [dualShift, heightChar]

/-- Every maximal cone is a translate of `up(0,0)` or of `down(0,0)`. -/
theorem eq_shift_base (σ : Tri) : σ = shift (σ.1, σ.2.1) (0, 0, σ.2.2) := by
  rcases σ with ⟨a, b, u⟩; simp [shift]

/-! ## The separation lemma -/

/-- A ray of `σ'` which is not a ray of `σ`: the separating character.  One of the three lines
`x = a`, `y = b`, `x + y = c` bounding the triangle of `σ` separates it from the triangle of
`σ'`, strictly at the given vertex. -/
theorem exists_separating (σ σ' : Tri) (j : Fin 3) (h : ∀ i, ray σ i ≠ ray σ' j) :
    ∃ m : M, (∀ i, pair m (ray σ i) ≤ 0) ∧ (∀ k, 0 ≤ pair m (ray σ' k)) ∧ 0 < pair m (ray σ' j) := by
  -- the vertex `(p, q)` of `σ'` and the bounds on the vertices of `σ'`
  set p := ray σ' j 0 with hp
  set q := ray σ' j 1 with hq
  have hp' : ∀ k, p - 1 ≤ ray σ' k 0 ∧ ray σ' k 0 ≤ p + 1 := fun k => by
    have h1 := ray_zero_bounds σ' k; have h2 := ray_zero_bounds σ' j; omega
  have hq' : ∀ k, q - 1 ≤ ray σ' k 1 ∧ ray σ' k 1 ≤ q + 1 := fun k => by
    have h1 := ray_one_bounds σ' k; have h2 := ray_one_bounds σ' j; omega
  have hpq' : ∀ k, p + q - 1 ≤ ray σ' k 0 + ray σ' k 1 ∧ ray σ' k 0 + ray σ' k 1 ≤ p + q + 1 := by
    intro k
    rcases σ' with ⟨a', b', u'⟩
    cases u' <;> fin_cases k <;> fin_cases j <;> simp [ray, hp, hq] <;> omega
  have hht : ray σ' j 2 = 1 := ray_height σ' j
  -- `(p, q)` is not a vertex of `σ`
  rcases σ with ⟨a, b, u⟩
  have hne : ∀ i, ray (a, b, u) i 0 ≠ p ∨ ray (a, b, u) i 1 ≠ q := by
    intro i
    by_contra hcon
    push Not at hcon
    apply h i
    funext k
    fin_cases k
    · exact hcon.1
    · exact hcon.2
    · show ray (a, b, u) i 2 = ray σ' j 2
      rw [ray_height, hht]
  have h0 := hne 0; have h1 := hne 1; have h2 := hne 2
  cases u
  · -- `down(a, b)`: `x ≤ a + 1`, `y ≤ b + 1`, `x + y ≥ a + b + 1`
    simp [ray] at h0 h1 h2
    rcases (by omega : a + 1 < p ∨ b + 1 < q ∨ p + q < a + b + 1) with hc | hc | hc
    · refine ⟨![1, 0, -(a + 1)], ?_, ?_, ?_⟩
      · intro i; fin_cases i <;> simp [pair_apply, ray]
      · intro k; have := hp' k; rw [pair_apply, ray_height]; simp; omega
      · rw [pair_apply, ray_height]; simp [← hp]; omega
    · refine ⟨![0, 1, -(b + 1)], ?_, ?_, ?_⟩
      · intro i; fin_cases i <;> simp [pair_apply, ray]
      · intro k; have := hq' k; rw [pair_apply, ray_height]; simp; omega
      · rw [pair_apply, ray_height]; simp [← hq]; omega
    · refine ⟨![-1, -1, a + b + 1], ?_, ?_, ?_⟩
      · intro i; fin_cases i <;> simp [pair_apply, ray] <;> omega
      · intro k; have := hpq' k; rw [pair_apply, ray_height]; simp; omega
      · rw [pair_apply, ray_height]; simp [← hp, ← hq]; omega
  · -- `up(a, b)`: `x ≥ a`, `y ≥ b`, `x + y ≤ a + b + 1`
    simp [ray] at h0 h1 h2
    rcases (by omega : p < a ∨ q < b ∨ a + b + 1 < p + q) with hc | hc | hc
    · refine ⟨![-1, 0, a], ?_, ?_, ?_⟩
      · intro i; fin_cases i <;> simp [pair_apply, ray]
      · intro k; have := hp' k; rw [pair_apply, ray_height]; simp; omega
      · rw [pair_apply, ray_height]; simp [← hp]; omega
    · refine ⟨![0, -1, b], ?_, ?_, ?_⟩
      · intro i; fin_cases i <;> simp [pair_apply, ray]
      · intro k; have := hq' k; rw [pair_apply, ray_height]; simp; omega
      · rw [pair_apply, ray_height]; simp [← hq]; omega
    · refine ⟨![1, 1, -(a + b + 1)], ?_, ?_, ?_⟩
      · intro i; fin_cases i <;> simp [pair_apply, ray] <;> omega
      · intro k; have := hpq' k; rw [pair_apply, ray_height]; simp; omega
      · rw [pair_apply, ray_height]; simp [← hp, ← hq]; omega

end Center.Native.ToricCap
