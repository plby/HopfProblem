/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.CuspFibre.Topology

/-!
# The marked toric divisor over the central fibre

Zero rays descend from the affine charts to the threefold. Translating any zero ray to
`(0,0,1)` shows that the corresponding toric divisor maps continuously and surjectively
onto the central fibre. This defines the candidate normalisation map directly on the
concrete toric threefold, without replacing the central fibre by a model space.
-/

noncomputable section

open Set Topology

namespace Center.Native.CuspFibre

open ToricCap

/-- The zero rays of a point of the toric threefold, independent of its chart. -/
def zeroRaySet : Threefold → Set N :=
  Quotient.lift (fun p : ChartPt => zeroRays p) fun _ _ h => congrArg Prod.fst h

theorem zeroRaySet_chart (σ : Tri) (x : Fin 3 → ℂ) :
    zeroRaySet (ToricCap.chart σ x) = zeroRays (σ, x) := rfl

theorem height_zero_iff_zeroRaySet_nonempty (y : Threefold) :
    height y = 0 ↔ (zeroRaySet y).Nonempty := by
  induction y using Threefold.ind with
  | h σ x =>
    constructor
    · intro h
      have hex : ∃ i, x i = 0 := by
        by_contra hn
        push Not at hn
        exact (height_chart_ne_zero_iff σ x).mpr hn h
      obtain ⟨i, hi⟩ := hex
      exact ⟨ray σ i, i, hi, rfl⟩
    · rintro ⟨v, i, hi, rfl⟩
      by_contra h
      exact (height_chart_ne_zero_iff σ x).mp h i hi

theorem zeroRaySet_deckAct (μ : ℤ × ℤ) (y : Threefold) :
    zeroRaySet (deckAct μ y) = latticeShift μ '' zeroRaySet y := by
  induction y using Threefold.ind with
  | h σ x =>
    rw [deckAct_chart, zeroRaySet_chart, zeroRaySet_chart, zeroRays_shift]

theorem zeroRaySet_height {y : Threefold} {v : N} (hv : v ∈ zeroRaySet y) : v 2 = 1 := by
  induction y using Threefold.ind with
  | h σ x =>
    obtain ⟨i, _, rfl⟩ := hv
    exact ray_height σ i

/-- The marked height-one ray over the origin of the periodic triangulation. -/
def originRay : N := ![0, 0, 1]

/-- The toric divisor belonging to the marked ray over the lattice origin. -/
abbrev Divisor := {y : Threefold // originRay ∈ zeroRaySet y}

theorem divisor_height_zero (y : Divisor) : height y.1 = 0 :=
  (height_zero_iff_zeroRaySet_nonempty y.1).mpr ⟨originRay, y.2⟩

/-- The marked divisor lies in the open tube. -/
def divisorToTube (y : Divisor) : Tube :=
  ⟨y.1, by change ‖height y.1‖ < 1; rw [divisor_height_zero, norm_zero]; norm_num⟩

/-- The map of the marked toric divisor to the central fibre, induced by the deck quotient. -/
def divisorToCentral (y : Divisor) : W :=
  ⟨capMk (divisorToTube y), divisor_height_zero y⟩

theorem continuous_divisorToCentral : Continuous divisorToCentral :=
  (continuous_capMk.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _

/-- A ray of height one can be translated to the marked ray. -/
theorem latticeShift_to_origin {v : N} (hv : v 2 = 1) :
    latticeShift (-v 0, -v 1) v = originRay := by
  ext i; fin_cases i <;> simp [latticeShift, originRay, hv]

/-- Every point of the central fibre has a lift in the marked toric divisor. -/
theorem divisorToCentral_surjective : Function.Surjective divisorToCentral := by
  intro p
  obtain ⟨y, hy⟩ := capMk_surjective p.1
  have hz : height y.1 = 0 := by
    change capHeight (capMk y) = 0
    rw [hy]
    exact p.2
  obtain ⟨v, hv⟩ := (height_zero_iff_zeroRaySet_nonempty y.1).mp hz
  let μ : ℤ × ℤ := (-v 0, -v 1)
  let g : Deck := Multiplicative.ofAdd μ
  have hdiv : originRay ∈ zeroRaySet (deckAct μ y.1) := by
    rw [zeroRaySet_deckAct]
    exact ⟨v, hv, latticeShift_to_origin (zeroRaySet_height hv)⟩
  refine ⟨⟨deckAct μ y.1, hdiv⟩, ?_⟩
  apply Subtype.ext
  change capMk (divisorToTube ⟨deckAct μ y.1, hdiv⟩) = p.1
  have he : divisorToTube ⟨deckAct μ y.1, hdiv⟩ = g • y := Subtype.ext rfl
  rw [he, capMk_smul, hy]

end Center.Native.CuspFibre
