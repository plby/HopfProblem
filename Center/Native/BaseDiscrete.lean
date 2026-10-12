/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Center.Native.BaseFaithful
import Center.Native.CuspEndProper

/-!
# Discreteness of `Γ = Δ(3,4,∞)`: the base statement P2′ is proved

The ping-pong of `Center/Native/BaseFaithful.lean` has a free region: the open set

  `pingRegion = {z | strictly inside both large circles, strictly outside both small circles}`

(it contains `2i`) is disjoint from both ping-pong sets, and the generators move it into them
(`ell₁^k pingRegion ⊆ pingX₁`, `ell₂^k pingRegion ⊆ pingX₂` — the inclusions of `BaseFaithful.lean`
only ever used one circle inequality).  By the ping-pong word lemma every nontrivial `g ∈ Γ` has
`g · pingRegion ⊆ pingX₁ ∪ pingX₂`, so `g · pingRegion ∩ pingRegion = ∅`
(`disjoint_smul_pingRegion`).

A group of isometries of a proper metric space with a nonempty open set `F` whose translates are
pairwise disjoint acts properly discontinuously (`properlyDiscontinuousSMul_of_free_open`): the
orbit map `g ↦ g x₀` of a point `x₀ ∈ F` is injective with `ε`-separated image, and the `g` moving
a compact `K` into a compact `L` send `x₀` into a closed ball, which is compact.  Hence

  `ProperlyDiscontinuousSMul Γ ℍ`   (`instance`),   `baseDiscreteness : BaseDiscreteness`:

placeholder P2′ is discharged, and with it freeness of the deck action, the covering-map and
Hausdorff properties of `X°`, `π₁(X°) ≅ Γ̃`, and the Hausdorffness of `X_ℓ`.

Everything in this module is proved.
-/

open Complex UpperHalfPlane Topology Set
open scoped Pointwise

noncomputable section

namespace Center.Native

/-! ## The free region -/

/-- The free region of the ping-pong: strictly inside both large circles and strictly outside both
small circles. -/
def pingRegion : Set ℍ :=
  {z | normSq ((z : ℂ) - c₁) < r₁ ^ 2 ∧ normSq ((z : ℂ) + c₁) < r₁ ^ 2 ∧
    2 < normSq ((z : ℂ) - 1) ∧ 2 < normSq ((z : ℂ) + 1)}

theorem isOpen_pingRegion : IsOpen pingRegion := by
  have hc : Continuous fun z : ℍ => (z : ℂ) := UpperHalfPlane.continuous_coe
  have h1 : IsOpen {z : ℍ | normSq ((z : ℂ) - c₁) < r₁ ^ 2} :=
    isOpen_lt (continuous_normSq.comp (hc.sub continuous_const)) continuous_const
  have h2 : IsOpen {z : ℍ | normSq ((z : ℂ) + c₁) < r₁ ^ 2} :=
    isOpen_lt (continuous_normSq.comp (hc.add continuous_const)) continuous_const
  have h3 : IsOpen {z : ℍ | 2 < normSq ((z : ℂ) - 1)} :=
    isOpen_lt continuous_const (continuous_normSq.comp (hc.sub continuous_const))
  have h4 : IsOpen {z : ℍ | 2 < normSq ((z : ℂ) + 1)} :=
    isOpen_lt continuous_const (continuous_normSq.comp (hc.add continuous_const))
  exact h1.inter (h2.inter (h3.inter h4))

/-- The point `2i`. -/
def twoI : ℍ := ⟨2 * Complex.I, by simp⟩

theorem twoI_mem_pingRegion : twoI ∈ pingRegion := by
  obtain ⟨h2, h2l, h2u⟩ := sqrt2_facts
  simp only [pingRegion, twoI, Set.mem_setOf_eq, normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, c₁, r₁]
  norm_num
  refine ⟨?_, ?_⟩ <;> nlinarith

theorem pingRegion_disjoint : Disjoint pingRegion (pingX₁ ∪ pingX₂) := by
  rw [Set.disjoint_left]
  rintro z ⟨h1, h2, h3, h4⟩ (h | h)
  · simp only [pingX₁, Set.mem_setOf_eq] at h
    rcases h with h | h <;> linarith
  · simp only [pingX₂, Set.mem_setOf_eq] at h
    rcases h with h | h <;> linarith

/-! ## The generators move the region into the ping-pong sets -/

theorem pingPong_region_false (h : CyclicFactor false) (hh : h ≠ 1) :
    factorAction false h • pingRegion ⊆ pingSet false := by
  rintro _ ⟨z, ⟨hz1, hz2, _, _⟩, rfl⟩
  let h' : Multiplicative (ZMod 3) := h
  change (slToHomeo ell₁ ^ h'.toAdd.val) z ∈ pingX₁
  rw [← map_pow, slToHomeo_apply]
  have hval : h'.toAdd.val = 1 ∨ h'.toAdd.val = 2 := by
    have h3 : h'.toAdd.val < 3 := ZMod.val_lt _
    have h0 : h'.toAdd.val ≠ 0 := by
      intro h0
      apply hh
      show h' = 1
      exact toAdd_eq_zero.mp ((ZMod.val_eq_zero _).mp h0)
    omega
  rcases hval with hv | hv <;> rw [hv]
  · rw [pow_one]; exact ell₁_smul_mem_of_lt z hz1
  · exact ell₁_sq_smul_mem_of_lt z hz2

theorem pingPong_region_true (h : CyclicFactor true) (hh : h ≠ 1) :
    factorAction true h • pingRegion ⊆ pingSet true := by
  rintro _ ⟨z, ⟨_, _, hz3, hz4⟩, rfl⟩
  let h' : Multiplicative (ZMod 4) := h
  change (slToHomeo ell₂ ^ h'.toAdd.val) z ∈ pingX₂
  rw [← map_pow, slToHomeo_apply]
  have hval : h'.toAdd.val = 1 ∨ h'.toAdd.val = 2 ∨ h'.toAdd.val = 3 := by
    have h4 : h'.toAdd.val < 4 := ZMod.val_lt _
    have h0 : h'.toAdd.val ≠ 0 := by
      intro h0
      apply hh
      show h' = 1
      exact toAdd_eq_zero.mp ((ZMod.val_eq_zero _).mp h0)
    omega
  rcases hval with hv | hv | hv <;> rw [hv]
  · rw [pow_one]; exact ell₂_smul_mem_of_lt z hz3
  · exact ell₂_sq_smul_mem_of_lt z hz3 hz4
  · exact ell₂_cube_smul_mem_of_lt z hz4

theorem pingPong_region (i : Bool) (h : CyclicFactor i) (hh : h ≠ 1) :
    factorAction i h • pingRegion ⊆ pingSet i := by
  cases i
  · exact pingPong_region_false h hh
  · exact pingPong_region_true h hh

theorem pingPong_pairwise :
    Pairwise fun i j => ∀ h : CyclicFactor i, h ≠ 1 → factorAction i h • pingSet j ⊆ pingSet i := by
  intro i j hij h hh
  cases i <;> cases j <;> simp at hij
  · exact pingPong_false h hh
  · exact pingPong_true h hh

/-! ## The word lemma for the region -/

theorem lift_word_region {i j : Bool} (w : Monoid.CoprodI.NeWord CyclicFactor i j) :
    Monoid.CoprodI.lift factorAction w.prod • pingRegion ⊆ pingSet i := by
  induction w with
  | singleton x hne => simpa using pingPong_region _ x hne
  | @append i j k l w₁ hne w₂ ih₁ ih₂ =>
    calc Monoid.CoprodI.lift factorAction (w₁.append hne w₂).prod • pingRegion
        = Monoid.CoprodI.lift factorAction w₁.prod •
            Monoid.CoprodI.lift factorAction w₂.prod • pingRegion := by
          simp [mul_smul]
      _ ⊆ Monoid.CoprodI.lift factorAction w₁.prod • pingSet k :=
          Set.smul_set_mono ih₂
      _ ⊆ pingSet i :=
          Monoid.CoprodI.lift_word_ping_pong factorAction pingSet pingPong_pairwise w₁ hne

/-- Every nontrivial element of the free product moves the region into the ping-pong sets. -/
theorem lift_smul_pingRegion_subset (g : Monoid.CoprodI CyclicFactor) (hg : g ≠ 1) :
    Monoid.CoprodI.lift factorAction g • pingRegion ⊆ pingX₁ ∪ pingX₂ := by
  classical
  set w := Monoid.CoprodI.Word.equiv g with hw
  have hgw : g = w.prod := by
    rw [hw]
    exact (Monoid.CoprodI.Word.equiv.symm_apply_apply g).symm
  have hne : w ≠ Monoid.CoprodI.Word.empty := by
    intro h
    apply hg
    rw [hgw, h, Monoid.CoprodI.Word.prod_empty]
  obtain ⟨i, j, w', hw'⟩ := Monoid.CoprodI.NeWord.of_word w hne
  have hprod : w'.prod = g := by
    show w'.toWord.prod = g
    rw [hw', hgw]
  rw [← hprod]
  refine (lift_word_region w').trans ?_
  cases i
  · exact Set.subset_union_left
  · exact Set.subset_union_right

/-- Every nontrivial element of `Γ` moves the region off itself. -/
theorem disjoint_smul_pingRegion (g : Γ) (hg : g ≠ 1) : Disjoint (g • pingRegion) pingRegion := by
  have hne : toCoprodI g ≠ 1 := by
    intro h
    exact hg (toCoprodI_injective (by rw [h, map_one]))
  have hsub := lift_smul_pingRegion_subset (toCoprodI g) hne
  have heq : g • pingRegion = Monoid.CoprodI.lift factorAction (toCoprodI g) • pingRegion := by
    ext z
    simp only [Set.mem_smul_set]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, by rw [Γ_smul_def, baseAction_eq_lift_comp]; rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, by rw [Γ_smul_def, baseAction_eq_lift_comp]; rfl⟩
  rw [heq]
  exact (pingRegion_disjoint.mono_right hsub).symm

/-! ## Proper discontinuity from a free open set -/

/-- A group of isometries of a proper metric space with a nonempty open set whose translates are
pairwise disjoint acts properly discontinuously. -/
theorem properlyDiscontinuousSMul_of_free_open {G X : Type*} [Group G] [MetricSpace X]
    [ProperSpace X] [MulAction G X] (hiso : ∀ (g : G) (x y : X), dist (g • x) (g • y) = dist x y)
    {F : Set X} (hF : IsOpen F) {x₀ : X} (hx₀ : x₀ ∈ F)
    (hfree : ∀ g : G, g ≠ 1 → Disjoint (g • F) F) : ProperlyDiscontinuousSMul G X := by
  refine ⟨fun {K L} hK hL => ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hF x₀ hx₀
  obtain ⟨r₁, hr₁⟩ := hK.isBounded.subset_closedBall x₀
  obtain ⟨r₂, hr₂⟩ := hL.isBounded.subset_closedBall x₀
  set S := {g : G | ((g • ·) '' K ∩ L).Nonempty} with hS
  -- the orbit points of the relevant `g` lie in a closed ball
  have hdist : ∀ g ∈ S, dist (g • x₀) x₀ ≤ r₁ + r₂ := by
    rintro g ⟨_, ⟨x, hxK, rfl⟩, hxL⟩
    calc dist (g • x₀) x₀ ≤ dist (g • x₀) (g • x) + dist (g • x) x₀ := dist_triangle _ _ _
      _ = dist x x₀ + dist (g • x) x₀ := by rw [hiso, dist_comm]
      _ ≤ r₁ + r₂ := add_le_add (hr₁ hxK) (hr₂ hxL)
  -- the orbit points are `ε`-separated
  have hsep : ∀ g g' : G, g ≠ g' → ε ≤ dist (g • x₀) (g' • x₀) := by
    intro g g' hne
    by_contra hlt
    push_neg at hlt
    have hne' : g'⁻¹ * g ≠ 1 := by
      intro h
      exact hne (inv_mul_eq_one.mp h).symm
    have h1 : g'⁻¹ • (g • x₀) ∈ F := by
      apply hball
      rw [Metric.mem_ball, ← hiso g', smul_inv_smul]
      exact hlt
    have h2 : g'⁻¹ • (g • x₀) ∈ (g'⁻¹ * g) • F := by
      rw [mul_smul]
      exact Set.smul_mem_smul_set (Set.smul_mem_smul_set hx₀)
    exact (hfree _ hne').le_bot ⟨h2, h1⟩
  -- a finite `ε/2`-net of the closed ball
  obtain ⟨t, htfin, hcover⟩ := Metric.totallyBounded_iff.mp
    (isCompact_closedBall x₀ (r₁ + r₂)).totallyBounded (ε / 2) (by positivity)
  have hnet : ∀ g ∈ S, ∃ y ∈ t, dist (g • x₀) y < ε / 2 := by
    intro g hg
    have := hcover (Metric.mem_closedBall.mpr (hdist g hg))
    simpa only [Set.mem_iUnion, Metric.mem_ball, exists_prop] using this
  haveI : Nonempty X := ⟨x₀⟩
  choose! y hy using hnet
  refine Set.Finite.of_finite_image (f := y) (htfin.subset ?_) ?_
  · rintro _ ⟨g, hg, rfl⟩
    exact (hy g hg).1
  · intro g hg g' hg' hyy
    by_contra hne
    have := hsep g g' hne
    have h1 := (hy g hg).2
    have h2 := (hy g' hg').2
    rw [hyy] at h1
    linarith [dist_triangle_right (g • x₀) (g' • x₀) (y g')]

/-- `Γ = Δ(3,4,∞)` acts properly discontinuously on `ℍ`. -/
instance instProperlyDiscontinuousSMulΓ : ProperlyDiscontinuousSMul Γ ℍ :=
  properlyDiscontinuousSMul_of_free_open (fun g x y => baseAction_dist g x y)
    isOpen_pingRegion twoI_mem_pingRegion disjoint_smul_pingRegion

/-- The base statement P2′, proved. -/
theorem baseDiscreteness : BaseDiscreteness := ⟨inferInstance⟩

end Center.Native
