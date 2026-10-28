/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.Fan
import Center.Native.Complex.CuspTopology
import Lib.Geometry.Complex.Cusp.Characters

/-!
# The natural complex structure of the native toric cap

The glued toric space of the native smooth fan is homeomorphic to the native toric threefold
(`nativeFanHomeomorph`): a character point of a cone goes to the chart of a triangle containing
the cone, with coordinates the values of the dual basis of that triangle. The homeomorphism sends
the character chart of a triangle to its native chart (`nativeFanHomeomorph_chart`), the toric
height to the native height (`nativeFanHomeomorph_height`), and is biholomorphic for the toric
atlas and the native monomial charts (`nativeFanHomeomorph_holomorphic`). The native threefold,
its tube and the cap are complex manifolds with holomorphic heights and projection
(`native_natural_complex`, `naturalCapAtlas`).
-/

noncomputable section
open Manifold
open scoped ContDiff
namespace Center.Native.Complex.CuspFilling
open ComplexGeometry

/-- The cone over a triangle, as an index of the native smooth fan. -/
def nativeConeIndex (σ : Center.Native.ToricCap.Tri) : NativeFanIndex :=
  ⟨nativeFaceCone σ.1 σ.2.1 (!σ.2.2) Finset.univ,
    ⟨σ.1,σ.2.1,!σ.2.2,Finset.univ,rfl⟩⟩

section Cones
open Center.Native.ToricCap

/-- The real ray of a triangle. -/
private def realRay (σ : Tri) (i : Fin 3) : Fin 3 → ℝ := fun k => (ray σ i k : ℝ)

/-- The real pairing of an integral character with a real vector. -/
private def rpair (m : M) (v : Fin 3 → ℝ) : ℝ := dotProduct (fun k => (m k : ℝ)) v

/-- The cone spanned by the rays of a triangle with labels in `J`. -/
private def rayCone (σ : Tri) (J : Finset (Fin 3)) : Set (Fin 3 → ℝ) :=
  {v | ∃ t : Fin 3 → ℝ, (∀ i, 0 ≤ t i) ∧ (∀ i, i ∉ J → t i=0) ∧ v=∑ i, t i • realRay σ i}

private theorem rpair_add (m : M) (v w : Fin 3 → ℝ) : rpair m (v + w) = rpair m v + rpair m w :=
  dotProduct_add _ _ _

private theorem rpair_smul (m : M) (a : ℝ) (v : Fin 3 → ℝ) : rpair m (a • v) = a * rpair m v :=
  dotProduct_smul _ _ _

private theorem rpair_sum (m : M) (t : Fin 3 → ℝ) (σ : Tri) :
    rpair m (∑ i, t i • realRay σ i) = ∑ i, t i * (pair m (ray σ i) : ℝ) := by
  simp only [rpair, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [dotProduct, realRay, pair]

private theorem rpair_realRay (m : M) (σ : Tri) (i : Fin 3) :
    rpair m (realRay σ i) = (pair m (ray σ i) : ℝ) := by
  simp [rpair, dotProduct, realRay, pair]

/-- Every real vector is the combination of the rays with its dual coordinates. -/
private theorem real_expansion (σ : Tri) (v : Fin 3 → ℝ) :
    v = ∑ i, rpair (dual σ i) v • realRay σ i := by
  rcases σ with ⟨a, b, u⟩
  funext k
  cases u <;> fin_cases k <;>
    simp [rpair, dotProduct, realRay, ray, dual, Fin.sum_univ_three] <;> ring

private theorem rpair_dual_realRay (σ : Tri) (i j : Fin 3) :
    rpair (dual σ i) (realRay σ j) = if i=j then 1 else 0 := by
  rw [rpair_realRay, pair_dual_ray]
  split <;> simp

/-- The dual coordinate of a combination of rays is its coefficient. -/
private theorem rpair_dual_sum (σ : Tri) (t : Fin 3 → ℝ) (j : Fin 3) :
    rpair (dual σ j) (∑ i, t i • realRay σ i) = t j := by
  rw [rpair_sum]
  simp [pair_dual_ray]

/-- Membership in a ray cone in dual coordinates. -/
private theorem mem_rayCone_iff (σ : Tri) (J : Finset (Fin 3)) (v : Fin 3 → ℝ) :
    v ∈ rayCone σ J ↔ (∀ j, 0 ≤ rpair (dual σ j) v) ∧ (∀ j, j ∉ J → rpair (dual σ j) v=0) := by
  constructor
  · rintro ⟨t, ht, hs, rfl⟩
    simp only [rpair_dual_sum]
    exact ⟨ht, hs⟩
  · rintro ⟨h0, hs⟩
    exact ⟨fun j => rpair (dual σ j) v, h0, hs, real_expansion σ v⟩

private theorem realRay_mem (σ : Tri) {J : Finset (Fin 3)} {j : Fin 3} (hj : j ∈ J) :
    realRay σ j ∈ rayCone σ J := by
  rw [mem_rayCone_iff]
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · rw [rpair_dual_realRay]; split <;> norm_num
  · rw [rpair_dual_realRay, if_neg]; rintro rfl; exact hi hj

private theorem rayCone_mono (σ : Tri) {J K : Finset (Fin 3)} (h : J ⊆ K) :
    rayCone σ J ⊆ rayCone σ K := by
  intro v hv
  rw [mem_rayCone_iff] at hv ⊢
  exact ⟨hv.1, fun j hj => hv.2 j (fun hJ => hj (h hJ))⟩

/-- A ray cone is closed under nonnegative combinations. -/
private theorem rayCone_sum_mem (σ : Tri) (J : Finset (Fin 3)) (s : Fin 3 → ℝ)
    (hs : ∀ i, 0 ≤ s i) (w : Fin 3 → Fin 3 → ℝ) (hw : ∀ i, s i ≠ 0 → w i ∈ rayCone σ J) :
    ∑ i, s i • w i ∈ rayCone σ J := by
  rw [mem_rayCone_iff]
  have hlin (j : Fin 3) : rpair (dual σ j) (∑ i, s i • w i) = ∑ i, s i * rpair (dual σ j) (w i) := by
    simp only [rpair, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  refine ⟨fun j => ?_, fun j hj => ?_⟩
  · rw [hlin]
    refine Finset.sum_nonneg fun i _ => ?_
    by_cases hi : s i = 0
    · simp [hi]
    · exact mul_nonneg (hs i) (((mem_rayCone_iff σ J _).mp (hw i hi)).1 j)
  · rw [hlin]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : s i = 0
    · simp [hi]
    · rw [((mem_rayCone_iff σ J _).mp (hw i hi)).2 j hj, mul_zero]

/-- An integral vector of height one in the cone of a triangle is one of its rays. -/
private theorem eq_ray_of_mem (σ : Tri) (J : Finset (Fin 3)) (w : N) (hw2 : w 2=1)
    (hw : (fun k => (w k : ℝ)) ∈ rayCone σ J) : ∃ i ∈ J, w=ray σ i := by
  rw [mem_rayCone_iff] at hw
  have hint (j : Fin 3) : rpair (dual σ j) (fun k => (w k : ℝ)) = (pair (dual σ j) w : ℝ) := by
    simp [rpair, dotProduct, pair]
  have hnn (j : Fin 3) : 0 ≤ pair (dual σ j) w := by
    have := hw.1 j; rw [hint] at this; exact_mod_cast this
  have hsum : ∑ j, pair (dual σ j) w = 1 := by
    have h := congrArg (fun m => pair m w) (sum_pair_smul_dual σ heightChar)
    simp only [pair_heightChar_ray, one_smul] at h
    rw [pair_sum_left] at h
    rw [h]
    simp [pair_apply, heightChar, hw2]
  rw [Fin.sum_univ_three] at hsum
  have hexp : (fun k => (w k : ℝ)) = ∑ j, rpair (dual σ j) (fun k => (w k : ℝ)) • realRay σ j :=
    real_expansion σ _
  have hcast (i : Fin 3) (hi : ∀ j, pair (dual σ j) w = if j=i then 1 else 0) : w=ray σ i := by
    have h : (fun k => (w k : ℝ)) = realRay σ i := by
      rw [hexp]
      simp only [hint, hi]
      simp [ite_smul]
    funext k
    have := congrFun h k
    simp only [realRay] at this
    exact_mod_cast this
  have h0 := hnn 0; have h1 := hnn 1; have h2 := hnn 2
  have hmem (i : Fin 3) (hi : pair (dual σ i) w=1) : i ∈ J := by
    by_contra hJ
    have := hw.2 i hJ
    rw [hint, hi] at this
    norm_num at this
  rcases (by omega : (pair (dual σ 0) w=1 ∧ pair (dual σ 1) w=0 ∧ pair (dual σ 2) w=0) ∨
      (pair (dual σ 0) w=0 ∧ pair (dual σ 1) w=1 ∧ pair (dual σ 2) w=0) ∨
      (pair (dual σ 0) w=0 ∧ pair (dual σ 1) w=0 ∧ pair (dual σ 2) w=1)) with
    ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
  · exact ⟨0, hmem 0 a, hcast 0 (fun j => by fin_cases j <;> simp [a, b, c])⟩
  · exact ⟨1, hmem 1 b, hcast 1 (fun j => by fin_cases j <;> simp [a, b, c])⟩
  · exact ⟨2, hmem 2 c, hcast 2 (fun j => by fin_cases j <;> simp [a, b, c])⟩

/-- A ray cone of one triangle inside the cone of another is a ray cone of the other. -/
private theorem rayCone_transfer (σ τ : Tri) (J : Finset (Fin 3))
    (h : rayCone σ J ⊆ rayCone τ Finset.univ) :
    ∃ K : Finset (Fin 3), rayCone σ J=rayCone τ K := by
  classical
  refine ⟨Finset.univ.filter (fun i => realRay τ i ∈ rayCone σ J), ?_⟩
  apply Set.Subset.antisymm
  · intro v hv
    have hvτ := h hv
    rw [mem_rayCone_iff] at hvτ ⊢
    refine ⟨hvτ.1, fun i hi => ?_⟩
    obtain ⟨t, ht, hs, rfl⟩ := hv
    rw [rpair_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j ∈ J
    · obtain ⟨l, -, hl⟩ := eq_ray_of_mem τ Finset.univ (ray σ j) (ray_height σ j)
        (h (realRay_mem σ hj))
      have hl' : realRay σ j=realRay τ l := by unfold realRay; rw [hl]
      have hli : l ≠ i := by
        rintro rfl
        apply hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hl']
        exact realRay_mem σ hj
      rw [← rpair_realRay, hl', rpair_dual_realRay, if_neg (Ne.symm hli), mul_zero]
    · rw [hs j hj, zero_mul]
  · intro v hv
    obtain ⟨t, ht, hs, rfl⟩ := hv
    refine rayCone_sum_mem σ J t ht (realRay τ) fun i hi => ?_
    have := hs i
    by_contra hn
    exact hi (this (by simpa using hn))

/-- Integral characters of a smooth cone are those nonnegative on its real cone. -/
private theorem mem_characterMonoid_iff {n : ℕ} (C : SmoothCone n) (m : Fin n → ℤ) :
    m ∈ C.characterMonoid ↔ ∀ v ∈ C.realCone, 0 ≤ dotProduct (fun k => (m k : ℝ)) v := by
  constructor
  · intro hm v hv
    exact C.character_nonneg ⟨m, hm⟩ v hv
  · intro h i hi
    have hp := h _ (C.ray_mem i hi)
    have h' : (0:ℝ) ≤ ((dotProduct m (C.basis i) : ℤ) : ℝ) := by
      simpa only [dotProduct, Int.cast_sum, Int.cast_mul] using hp
    exact_mod_cast h'

/-- Characters of a cone spanned by rays of a triangle. -/
private theorem mem_characterMonoid_rayCone {C : SmoothCone 3} {σ : Tri} {J : Finset (Fin 3)}
    (hC : C.realCone=rayCone σ J) (m : M) :
    m ∈ C.characterMonoid ↔ ∀ j ∈ J, 0 ≤ pair m (ray σ j) := by
  rw [mem_characterMonoid_iff, hC]
  constructor
  · intro h j hj
    have := h _ (realRay_mem σ hj)
    change 0 ≤ rpair m (realRay σ j) at this
    rw [rpair_realRay] at this
    exact_mod_cast this
  · intro h v hv
    change 0 ≤ rpair m v
    obtain ⟨t, ht, hs, rfl⟩ := hv
    rw [rpair_sum]
    refine Finset.sum_nonneg fun j _ => ?_
    by_cases hj : j ∈ J
    · exact mul_nonneg (ht j) (by exact_mod_cast h j hj)
    · rw [hs j hj, zero_mul]

private theorem dual_mem {C : SmoothCone 3} {σ : Tri} {J : Finset (Fin 3)}
    (hC : C.realCone=rayCone σ J) (j : Fin 3) : dual σ j ∈ C.characterMonoid := by
  rw [mem_characterMonoid_rayCone hC]
  intro l _
  rw [pair_dual_ray]
  split <;> norm_num

private theorem smul_dual_mem {C : SmoothCone 3} {σ : Tri} {J : Finset (Fin 3)}
    (hC : C.realCone=rayCone σ J) (j : Fin 3) (e : ℤ) (he : j ∈ J → 0 ≤ e) :
    e • dual σ j ∈ C.characterMonoid := by
  rw [mem_characterMonoid_rayCone hC]
  intro l hl
  rw [pair_zsmul_left, pair_dual_ray]
  split
  · subst l; simpa using he hl
  · simp

/-- A character point is multiplicative on integral multiples of a dual vector. -/
private theorem char_zsmul {C : SmoothCone 3} {σ : Tri} {J : Finset (Fin 3)}
    (hC : C.realCone=rayCone σ J) (x : C.characterPoint) (j : Fin 3) (e : ℤ)
    (he : j ∈ J → 0 ≤ e) :
    x (Multiplicative.ofAdd ⟨e • dual σ j, smul_dual_mem hC j e he⟩) =
      x (Multiplicative.ofAdd ⟨dual σ j, dual_mem hC j⟩) ^ e := by
  have hpow (k : ℕ) : x (Multiplicative.ofAdd ⟨(k : ℤ) • dual σ j,
      smul_dual_mem hC j k (fun _ => by positivity)⟩) =
      x (Multiplicative.ofAdd ⟨dual σ j, dual_mem hC j⟩) ^ k := by
    rw [← map_pow]
    congr 1
  rcases le_or_gt 0 e with h | h
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [hpow k, zpow_natCast]
  · have hj : j ∉ J := fun hJ => absurd (he hJ) (not_le.mpr h)
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (le_of_lt (neg_pos.mpr h))
    have hmul := x.map_mul (Multiplicative.ofAdd ⟨e • dual σ j, smul_dual_mem hC j e he⟩)
      (Multiplicative.ofAdd ⟨(k : ℤ) • dual σ j, smul_dual_mem hC j k (fun _ => by positivity)⟩)
    have hone : Multiplicative.ofAdd (⟨e • dual σ j, smul_dual_mem hC j e he⟩ :
        C.characterMonoid) * Multiplicative.ofAdd ⟨(k : ℤ) • dual σ j,
          smul_dual_mem hC j k (fun _ => by positivity)⟩ = 1 := by
      apply Multiplicative.toAdd.injective
      apply Subtype.ext
      simp only [toAdd_mul, toAdd_ofAdd, AddSubmonoid.coe_add, toAdd_one,
        ZeroMemClass.coe_zero, ← add_smul]
      rw [← hk, add_neg_cancel, zero_smul]
    rw [hone, x.map_one, hpow k] at hmul
    have he' : e=-(k : ℤ) := by omega
    subst he'
    rw [zpow_neg, zpow_natCast]
    exact eq_inv_of_mul_eq_one_left hmul.symm

/-- The value of a dual vector outside `J` is a unit. -/
private theorem char_dual_ne_zero {C : SmoothCone 3} {σ : Tri} {J : Finset (Fin 3)}
    (hC : C.realCone=rayCone σ J) (x : C.characterPoint) {j : Fin 3} (hj : j ∉ J) :
    x (Multiplicative.ofAdd ⟨dual σ j, dual_mem hC j⟩) ≠ 0 := by
  intro h0
  have h := char_zsmul hC x j (-1) (fun hJ => absurd hJ hj)
  have hmul := x.map_mul (Multiplicative.ofAdd ⟨dual σ j, dual_mem hC j⟩)
    (Multiplicative.ofAdd ⟨(-1 : ℤ) • dual σ j, smul_dual_mem hC j (-1) (fun hJ => absurd hJ hj)⟩)
  have hone : Multiplicative.ofAdd (⟨dual σ j, dual_mem hC j⟩ : C.characterMonoid) *
      Multiplicative.ofAdd ⟨(-1 : ℤ) • dual σ j, smul_dual_mem hC j (-1)
        (fun hJ => absurd hJ hj)⟩ = 1 := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    simp
  rw [hone, x.map_one, h0, zero_mul] at hmul
  exact one_ne_zero hmul

/-- A character point is the monomial in the values of the dual basis of a triangle. -/
private theorem char_expansion {C : SmoothCone 3} {σ : Tri} {J : Finset (Fin 3)}
    (hC : C.realCone=rayCone σ J) (x : C.characterPoint) (m : M) (hm : m ∈ C.characterMonoid) :
    x (Multiplicative.ofAdd ⟨m, hm⟩) =
      ∏ j, x (Multiplicative.ofAdd ⟨dual σ j, dual_mem hC j⟩) ^ pair m (ray σ j) := by
  have hm' := (mem_characterMonoid_rayCone hC m).mp hm
  have he (j : Fin 3) : j ∈ J → 0 ≤ pair m (ray σ j) := hm' j
  have hsplit : (Multiplicative.ofAdd ⟨m, hm⟩ : Multiplicative C.characterMonoid) =
      ∏ j, Multiplicative.ofAdd ⟨pair m (ray σ j) • dual σ j,
        smul_dual_mem hC j _ (he j)⟩ := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    rw [toAdd_prod]
    simp only [toAdd_ofAdd, AddSubmonoid.coe_finsetSum]
    exact (sum_pair_smul_dual σ m).symm
  rw [hsplit, map_prod]
  exact Finset.prod_congr rfl fun j _ => char_zsmul hC x j _ (he j)

/-- On a common cone of two triangles, the two chart descriptions of a character point agree. -/
private theorem chart_dual_eq {C : SmoothCone 3} {σ τ : Tri} {J K : Finset (Fin 3)}
    (hσ : C.realCone=rayCone σ J) (hτ : C.realCone=rayCone τ K) (x : C.characterPoint) :
    Center.Native.ToricCap.chart σ (fun j => x (Multiplicative.ofAdd ⟨dual σ j, dual_mem hσ j⟩)) =
      Center.Native.ToricCap.chart τ (fun j => x (Multiplicative.ofAdd ⟨dual τ j, dual_mem hτ j⟩)) := by
  rw [chart_eq_chart_iff]
  constructor
  · intro j hj
    have hjK : j ∈ K := by
      by_contra hn
      exact char_dual_ne_zero hτ x hn hj
    have hmem : realRay τ j ∈ rayCone σ Finset.univ :=
      rayCone_mono σ (Finset.subset_univ J) (hσ ▸ hτ ▸ realRay_mem τ hjK)
    obtain ⟨i, -, hi⟩ := eq_ray_of_mem σ Finset.univ (ray τ j) (ray_height τ j) hmem
    exact ⟨i, hi.symm⟩
  · funext l
    rw [transition_apply]
    exact char_expansion hτ x (dual σ l) (dual_mem hσ l)

/-- The native face cones are the ray cones of the triangles. -/
private theorem nativeFaceCone_eq (a b : ℤ) (d : Bool) (J : Finset (Fin 3)) :
    nativeFaceCone a b d J=rayCone (a,b,!d) J := by
  have h (i : Fin 3) : (fun j => ((if d then nativeDownRays a b else nativeUpRays a b) j i : ℝ))=
      realRay (a,b,!d) i := by
    funext k
    cases d <;> fin_cases i <;> fin_cases k <;>
      simp [realRay, ray, nativeUpRays, nativeDownRays]
  simp only [nativeFaceCone, rayCone, h]

private theorem coneIndex_realCone (σ : Tri) :
    (nativeSmoothFan.cone (nativeConeIndex σ)).realCone=rayCone σ Finset.univ := by
  rw [nativeSmoothFan_cones]
  change nativeFaceCone σ.1 σ.2.1 (!σ.2.2) Finset.univ=_
  rw [nativeFaceCone_eq, Bool.not_not]

private theorem index_cone (i : NativeFanIndex) : ∃ σ : Tri, ∃ J : Finset (Fin 3),
    (nativeSmoothFan.cone i).realCone=rayCone σ J := by
  obtain ⟨a, b, d, J, h⟩ := i.property
  exact ⟨(a,b,!d), J, by rw [nativeSmoothFan_cones, h, nativeFaceCone_eq]⟩

/-- A triangle whose cone contains the cone of an index. -/
private def idxTri (i : NativeFanIndex) : Tri := (index_cone i).choose

/-- The rays of that triangle spanning the cone of the index. -/
private def idxSet (i : NativeFanIndex) : Finset (Fin 3) := (index_cone i).choose_spec.choose

private theorem idx_cone (i : NativeFanIndex) :
    (nativeSmoothFan.cone i).realCone=rayCone (idxTri i) (idxSet i) :=
  (index_cone i).choose_spec.choose_spec

/-- A subcone of a ray cone, contained in the cone of a triangle, is a ray cone of it. -/
private theorem idx_transfer (k : NativeFanIndex) (τ : Tri)
    (h : (nativeSmoothFan.cone k).realCone ⊆ rayCone τ Finset.univ) :
    ∃ K, (nativeSmoothFan.cone k).realCone=rayCone τ K := by
  obtain ⟨K, hK⟩ := rayCone_transfer (idxTri k) τ (idxSet k) (by rw [← idx_cone]; exact h)
  exact ⟨K, (idx_cone k).trans hK⟩

/-- The character point with given chart coordinates in the cone of a triangle. -/
private def monomialPoint {C : SmoothCone 3} {σ : Tri} {J : Finset (Fin 3)}
    (hC : C.realCone=rayCone σ J) (y : Fin 3 → ℂ) (hy : ∀ j, j ∉ J → y j ≠ 0) :
    C.characterPoint where
  toFun m := charValue (σ, y) (Multiplicative.toAdd m).val
  map_one' := by simp [charValue, pair]
  map_mul' m m' := by
    simp only [toAdd_mul, AddSubmonoid.coe_add, charValue]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [pair_add_left]
    apply zpow_add'
    by_cases hj : j ∈ J
    · have h1 := (mem_characterMonoid_rayCone hC _).mp (Multiplicative.toAdd m).property j hj
      have h2 := (mem_characterMonoid_rayCone hC _).mp (Multiplicative.toAdd m').property j hj
      by_cases hs : pair (Multiplicative.toAdd m).val (ray σ j) +
          pair (Multiplicative.toAdd m').val (ray σ j)=0
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inl hs)
    · exact Or.inl (hy j hj)

private theorem monomialPoint_apply {C : SmoothCone 3} {σ : Tri} {J : Finset (Fin 3)}
    (hC : C.realCone=rayCone σ J) (y : Fin 3 → ℂ) (hy : ∀ j, j ∉ J → y j ≠ 0)
    (m : Multiplicative C.characterMonoid) :
    monomialPoint hC y hy m=charValue (σ, y) (Multiplicative.toAdd m).val := rfl

end Cones

/-- The character point of the chart of a triangle with coordinates `z`. -/
def nativeChartCharacter (σ : Center.Native.ToricCap.Tri) (z : Fin 3 → ℂ) :
    (nativeSmoothFan.cone (nativeConeIndex σ)).characterPoint :=
  monomialPoint (coneIndex_realCone σ) z (fun j hj => absurd (Finset.mem_univ j) hj)

theorem nativeChartCharacter_apply (σ : Center.Native.ToricCap.Tri) (z : Fin 3 → ℂ)
    (m : (nativeSmoothFan.cone (nativeConeIndex σ)).characterMonoid) :
    nativeChartCharacter σ z (Multiplicative.ofAdd m)=
      ∏ j, z j ^ dotProduct m.val (Center.Native.ToricCap.ray σ j) := rfl

section Comparison
open Center.Native.ToricCap

/-- The chart coordinates of a character point in the triangle chosen for its cone. -/
private def coords (i : NativeFanIndex) (p : (nativeSmoothFan.cone i).characterPoint) :
    Fin 3 → ℂ :=
  fun j => p (Multiplicative.ofAdd ⟨dual (idxTri i) j, dual_mem (idx_cone i) j⟩)

/-- The comparison map from the glued toric space to the native threefold. -/
private def fanToNative : ToricFanSpace nativeSmoothFan → Threefold :=
  Quotient.lift (fun q => Center.Native.ToricCap.chart (idxTri q.1) (coords q.1 q.2)) (by
    rintro ⟨i, p⟩ ⟨j, q⟩ ⟨k, hi, hj, x, hx, hy⟩
    obtain ⟨Ki, hKi⟩ := idx_transfer k (idxTri i)
      (hi.subset.trans (by rw [idx_cone]; exact rayCone_mono _ (Finset.subset_univ _)))
    obtain ⟨Kj, hKj⟩ := idx_transfer k (idxTri j)
      (hj.subset.trans (by rw [idx_cone]; exact rayCone_mono _ (Finset.subset_univ _)))
    dsimp only at hx hy ⊢
    rw [← hx, ← hy]
    exact chart_dual_eq hKi hKj x)

private theorem fanToNative_mk (i : NativeFanIndex) (p : (nativeSmoothFan.cone i).characterPoint) :
    fanToNative (toricChartMap nativeSmoothFan i p)=
      Center.Native.ToricCap.chart (idxTri i) (coords i p) := rfl

/-- The comparison map from the native threefold to the glued toric space. -/
private def nativeToFan : Threefold → ToricFanSpace nativeSmoothFan :=
  Quotient.lift (fun p : ChartPt =>
      toricChartMap nativeSmoothFan (nativeConeIndex p.1) (nativeChartCharacter p.1 p.2)) (by
    rintro ⟨σ, y⟩ ⟨σ', y'⟩ h
    change chartInv (σ, y)=chartInv (σ', y') at h
    have hdom := ((chartInv_eq_iff σ' σ y' y).mp h.symm).1
    obtain ⟨k, hk1, hk2, hk⟩ := nativeSmoothFan.intersections (nativeConeIndex σ) (nativeConeIndex σ')
    obtain ⟨J, hcone⟩ := idx_transfer k σ (by
      rw [hk, coneIndex_realCone]; exact Set.inter_subset_left)
    have hy : ∀ j, j ∉ J → y j ≠ 0 := by
      intro j hj h0
      obtain ⟨i, hi⟩ := hdom j h0
      have hmem : realRay σ j ∈ rayCone σ J := by
        rw [← hcone, hk, coneIndex_realCone, coneIndex_realCone]
        refine ⟨realRay_mem σ (Finset.mem_univ j), ?_⟩
        have : realRay σ j=realRay σ' i := by unfold realRay; rw [hi]
        rw [this]
        exact realRay_mem σ' (Finset.mem_univ i)
      have := ((mem_rayCone_iff σ J _).mp hmem).2 j hj
      rw [rpair_dual_realRay, if_pos rfl] at this
      exact one_ne_zero this
    dsimp only
    refine (toricChartMap_eq_iff nativeSmoothFan _ _ k hk1 hk2 hk _ _).mpr
      ⟨monomialPoint hcone y hy, ?_, ?_⟩
    · exact MonoidHom.ext fun m => rfl
    · refine MonoidHom.ext fun m => ?_
      exact congrFun (congrArg Prod.snd h) _)

private theorem nativeToFan_chart (σ : Tri) (z : Fin 3 → ℂ) :
    nativeToFan (Center.Native.ToricCap.chart σ z)=
      toricChartMap nativeSmoothFan (nativeConeIndex σ) (nativeChartCharacter σ z) := rfl

/-- The cone of an index is a face of the cone of its chosen triangle. -/
private theorem rayCone_isFace {C D : SmoothCone 3} {σ : Tri} {J : Finset (Fin 3)}
    (hC : C.realCone=rayCone σ J) (hD : D.realCone=rayCone σ Finset.univ) : C.IsFace D := by
  classical
  let f (j : Fin 3) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := rpair (dual σ j)
      map_add' := rpair_add _
      map_smul' := fun a v => by simp [rpair_smul] }
  refine ⟨∑ j ∈ Finset.univ.filter (fun j => j ∉ J), f j, ?_, ?_⟩
  · intro v hv
    rw [hD, mem_rayCone_iff] at hv
    rw [LinearMap.sum_apply]
    exact Finset.sum_nonneg fun j _ => hv.1 j
  · rw [hC, hD]
    ext v
    simp only [Set.mem_ofPred_eq, LinearMap.sum_apply, mem_rayCone_iff]
    change _ ↔ _ ∧ ∑ j ∈ Finset.univ.filter (fun j => j ∉ J), rpair (dual σ j) v=0
    constructor
    · rintro ⟨h0, hs⟩
      exact ⟨⟨h0, fun _ h => absurd (Finset.mem_univ _) h⟩,
        Finset.sum_eq_zero fun j hj => hs j (Finset.mem_filter.mp hj).2⟩
    · rintro ⟨⟨h0, -⟩, hs⟩
      refine ⟨h0, fun j hj => ?_⟩
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => h0 l)).mp hs j
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)

private theorem coords_chart (σ : Tri) (z : Fin 3 → ℂ) :
    Center.Native.ToricCap.chart (idxTri (nativeConeIndex σ))
      (coords (nativeConeIndex σ) (nativeChartCharacter σ z))=Center.Native.ToricCap.chart σ z := by
  have h := chart_dual_eq (idx_cone (nativeConeIndex σ)) (coneIndex_realCone σ)
    (nativeChartCharacter σ z)
  refine h.trans ?_
  congr 1
  funext j
  exact charValue_dual (σ, z) j

private theorem nativeToFan_fanToNative (x : ToricFanSpace nativeSmoothFan) :
    nativeToFan (fanToNative x)=x := by
  induction x using Quotient.inductionOn with
  | h q =>
    obtain ⟨i, p⟩ := q
    change nativeToFan (Center.Native.ToricCap.chart (idxTri i) (coords i p))=
      toricChartMap nativeSmoothFan i p
    rw [nativeToFan_chart]
    have hface := rayCone_isFace (idx_cone i) (coneIndex_realCone (idxTri i))
    have hov := toricChartMap_overlap nativeSmoothFan (nativeConeIndex (idxTri i)) i i hface
      (SmoothCone.IsFace.refl _) p
    rw [SmoothCone.faceEmbedding_refl] at hov
    rw [← hov]
    congr 1
    refine MonoidHom.ext fun m => ?_
    exact (char_expansion (idx_cone i) p _ _).symm

private theorem fanToNative_nativeToFan (y : Threefold) : fanToNative (nativeToFan y)=y := by
  induction y using Threefold.ind with
  | h σ z =>
    rw [nativeToFan_chart, fanToNative_mk]
    exact coords_chart σ z

private theorem continuous_coords (i : NativeFanIndex) : Continuous (coords i) :=
  continuous_pi fun _ => (continuous_apply _).comp continuous_induced_dom

private theorem continuous_nativeChartCharacter (σ : Tri) :
    Continuous (nativeChartCharacter σ) := by
  refine continuous_induced_rng.mpr (continuous_pi fun m => ?_)
  change Continuous (fun z : Fin 3 → ℂ => ∏ j, z j ^ pair (Multiplicative.toAdd m).val (ray σ j))
  refine continuous_finsetProd _ fun j _ => (continuous_apply j).zpow₀ _ fun _ => Or.inr ?_
  exact (mem_characterMonoid_rayCone (coneIndex_realCone σ) _).mp (Multiplicative.toAdd m).property
    j (Finset.mem_univ j)

private theorem continuous_fanToNative : Continuous fanToNative :=
  Continuous.quotient_lift (continuous_sigma fun i =>
    (Center.Native.ToricCap.continuous_chart (idxTri i)).comp (continuous_coords i)) _

private theorem continuous_nativeToFan : Continuous nativeToFan :=
  Continuous.quotient_lift (continuous_prod_of_discrete_left.mpr fun σ =>
    (toricChartMap_continuous nativeSmoothFan _).comp (continuous_nativeChartCharacter σ)) _

end Comparison

/-- The glued toric space of the native fan is the native toric threefold. -/
def nativeFanHomeomorph : ToricFanSpace nativeSmoothFan ≃ₜ Center.Native.ToricCap.Threefold where
  toFun := fanToNative
  invFun := nativeToFan
  left_inv := nativeToFan_fanToNative
  right_inv := fanToNative_nativeToFan
  continuous_toFun := continuous_fanToNative
  continuous_invFun := continuous_nativeToFan

/-- The character chart of a triangle goes to its native chart. -/
theorem nativeFanHomeomorph_chart (σ : Center.Native.ToricCap.Tri) (z : Fin 3 → ℂ) :
    nativeFanHomeomorph (toricChartMap nativeSmoothFan (nativeConeIndex σ) (nativeChartCharacter σ z))=
      Center.Native.ToricCap.chart σ z :=
  coords_chart σ z

/-- The comparison carries the toric height to the native height. -/
theorem nativeFanHomeomorph_height (x : ToricFanSpace nativeSmoothFan) :
    Center.Native.ToricCap.height (nativeFanHomeomorph x)=toricHeight nativeSmoothFan nativeFanHeightOne x := by
  induction x using Quotient.inductionOn with
  | h q =>
    obtain ⟨i, p⟩ := q
    change Center.Native.ToricCap.height (Center.Native.ToricCap.chart (idxTri i) (coords i p))=
      p (Multiplicative.ofAdd ⟨heightCharacter 2, heightCharacter_mem nativeSmoothFan nativeFanHeightOne i⟩)
    have hh : heightCharacter 2=Center.Native.ToricCap.heightChar := by
      funext k
      fin_cases k <;> simp [heightCharacter, Center.Native.ToricCap.heightChar, Fin.last]
    rw [Center.Native.ToricCap.height_chart, char_expansion (idx_cone i) p]
    simp only [hh, Center.Native.ToricCap.pair_heightChar_ray, zpow_one, Fin.prod_univ_three]
    rfl

section Complex
open Center.Native.ToricCap

/-- The native threefold is a complex manifold: its transitions are holomorphic monomials. -/
private theorem threefold_complex : IsManifold 𝓘(ℂ, Fin 3 → ℂ) 1 Threefold := by
  apply isManifold_of_contDiffOn 𝓘(ℂ, Fin 3 → ℂ) 1 Threefold
  rintro c c' ⟨σ, rfl⟩ ⟨σ', rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, CompTriple.comp_eq,
    Set.preimage_id_eq, id_eq, Set.range_id, Set.inter_univ]
  rw [transition_source]
  refine ((contDiffOn_transition σ σ').of_le (by exact_mod_cast le_top)).congr fun x hx => ?_
  simp only [OpenPartialHomeomorph.trans_apply, coordChart_symm_apply]
  exact coordChart_chart_of_mem σ σ' hx

private theorem coordChart_mem (σ : Tri) :
    letI := threefold_complex
    coordChart σ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 3 → ℂ) 1 Threefold := by
  let _i := threefold_complex
  exact IsManifold.subset_maximalAtlas (Set.mem_range_self σ)

/-- Every toric chart of the native threefold is holomorphic. -/
theorem nativeChart_holomorphic (σ : Tri) :
    ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 (Center.Native.ToricCap.chart σ) := by
  let _i := threefold_complex
  have h := contMDiffOn_symm_of_mem_maximalAtlas (coordChart_mem σ)
  rw [coordChart_target, contMDiffOn_univ] at h
  exact h

private theorem coordChart_holomorphicOn (σ : Tri) :
    ContMDiffOn 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 (coordChart σ)
      (Set.range (Center.Native.ToricCap.chart σ)) := by
  let _i := threefold_complex
  have h := contMDiffOn_of_mem_maximalAtlas (coordChart_mem σ)
  rwa [coordChart_source] at h

/-- A map out of the native threefold is holomorphic when it is holomorphic in every chart. -/
private theorem holomorphic_of_chart {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {N : Type*} [TopologicalSpace N] [ChartedSpace F N] {g : Threefold → N}
    (hg : ∀ σ, ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, F) 1 (g ∘ Center.Native.ToricCap.chart σ)) :
    ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, F) 1 g := by
  intro y
  induction y using Threefold.ind with
  | h σ x =>
    have hU := (chart_isOpenEmbedding σ).isOpen_range.mem_nhds (Set.mem_range_self x)
    have h1 : ContMDiffAt 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, F) 1
        ((g ∘ Center.Native.ToricCap.chart σ) ∘ coordChart σ) (Center.Native.ToricCap.chart σ x) :=
      (hg σ).contMDiffAt.comp _ ((coordChart_holomorphicOn σ).contMDiffAt hU)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hU] with y hy
    obtain ⟨x', rfl⟩ := hy
    simp

private theorem height_holomorphic :
    ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ) 1 Center.Native.ToricCap.height := by
  refine holomorphic_of_chart fun σ => ?_
  have he : Center.Native.ToricCap.height ∘ Center.Native.ToricCap.chart σ =
      fun x : Fin 3 → ℂ => x 0 * x 1 * x 2 := funext fun x => height_chart σ x
  rw [he]
  exact ((((contDiff_apply ℂ ℂ (0 : Fin 3)).mul (contDiff_apply ℂ ℂ 1)).mul
    (contDiff_apply ℂ ℂ 2)).of_le le_top).contMDiff

private theorem deckAct_holomorphic (μ : ℤ × ℤ) :
    ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 (deckAct μ) := by
  refine holomorphic_of_chart fun σ => ?_
  exact (nativeChart_holomorphic (shift μ σ)).congr fun x => by simp [deckAct_chart]

private theorem tube_complex : IsManifold 𝓘(ℂ, Fin 3 → ℂ) 1 Tube := by
  let _i := threefold_complex
  exact inferInstanceAs (IsManifold 𝓘(ℂ, Fin 3 → ℂ) 1 tubeOpens)

private theorem tube_smul_holomorphic (g : Deck) :
    ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 (fun y : Tube => g • y) := by
  let _i := threefold_complex
  apply (ComplexManifold.holomorphic_into_open_iff tubeOpens (fun y : Tube => g • y)).mpr
  exact (deckAct_holomorphic g.toAdd).comp (contMDiff_subtype_val (U := tubeOpens))

end Complex

/-- The native threefold, its tube and the cap are complex manifolds; the heights and the
projection to the cap are holomorphic. -/
theorem native_natural_complex :
    IsManifold 𝓘(ℂ, Fin 3 → ℂ) 1 Center.Native.ToricCap.Threefold ∧
    IsManifold 𝓘(ℂ, Fin 3 → ℂ) 1 Center.Native.ToricCap.Tube ∧
    IsManifold 𝓘(ℂ, Fin 3 → ℂ) 1 Center.Native.ToricCap.Cap ∧
    ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ) 1 Center.Native.ToricCap.height ∧
    ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ) 1 Center.Native.ToricCap.capHeight ∧
    ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 Center.Native.ToricCap.capMk ∧
    ∀ x, Center.Native.ToricCap.capHeight (Center.Native.ToricCap.capMk x)=
      Center.Native.ToricCap.tubeHeight x := by
  let _i := threefold_complex
  let _j := tube_complex
  refine ⟨threefold_complex, tube_complex,
    CoveringQuotient.isManifold Center.Native.ToricCap.isQuotientCoveringMap_capMk 1
      tube_smul_holomorphic,
    height_holomorphic, ?_,
    CoveringQuotient.contMDiff_project Center.Native.ToricCap.isQuotientCoveringMap_capMk 1
      tube_smul_holomorphic,
    fun _ => rfl⟩
  exact CoveringQuotient.contMDiff_of_comp Center.Native.ToricCap.isQuotientCoveringMap_capMk 𝓘(ℂ) 1
    (height_holomorphic.comp (contMDiff_subtype_val (U := Center.Native.ToricCap.tubeOpens)))

/-- The natural complex atlas of the native cap. -/
def naturalCapAtlas : Atlas (Fin 3 → ℂ) Center.Native.ToricCap.Cap where
  charts := inferInstance
  manifold := native_natural_complex.2.2.1

section Holomorphic
open Center.Native.ToricCap

private theorem nativeChartCharacter_holomorphic (σ : Tri) :
    Hol (inferInstance : ChartedSpace (Fin 3 → ℂ) (Fin 3 → ℂ))
      (nativeSmoothFan.cone (nativeConeIndex σ)).atlas.charts (nativeChartCharacter σ) := by
  set C := nativeSmoothFan.cone (nativeConeIndex σ)
  let := C.atlas.charts
  have hc : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1
      (fun z => C.coordinateHomeomorph (nativeChartCharacter σ z)) := by
    apply (ComplexManifold.holomorphic_into_open_iff C.smoothChartOpen _).mpr
    apply contMDiff_pi_space.mpr
    intro k
    apply ContDiff.contMDiff
    rw [contDiff_iff_contDiffAt]
    intro z
    have hA : AnalyticAt ℂ (fun z : Fin 3 → ℂ =>
        ∏ j, z j ^ pair (C.characterCoordinate k).val (ray σ j)) z := by
      apply Finset.analyticAt_fun_prod
      intro j _
      exact ((ContinuousLinearMap.proj j : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt z).zpow_nonneg
        ((mem_characterMonoid_rayCone (coneIndex_realCone σ) _).mp
          (C.characterCoordinate k).property j (Finset.mem_univ j))
    exact hA.contDiffAt
  have hh := C.coordinateHomeomorph_biholomorphic.2.comp hc
  apply hh.congr
  intro z
  exact (C.coordinateHomeomorph.symm_apply_apply (nativeChartCharacter σ z)).symm

private theorem fanToNative_chart_eq (σ : Tri) :
    fanToNative ∘ toricChartMap nativeSmoothFan (nativeConeIndex σ) =
      fun q => Center.Native.ToricCap.chart σ
        (fun j => q (Multiplicative.ofAdd ⟨dual σ j, dual_mem (coneIndex_realCone σ) j⟩)) := by
  funext q
  exact chart_dual_eq (idx_cone (nativeConeIndex σ)) (coneIndex_realCone σ) q

private theorem represent (x : ToricFanSpace nativeSmoothFan) :
    ∃ σ z, toricChartMap nativeSmoothFan (nativeConeIndex σ) (nativeChartCharacter σ z)=x := by
  obtain ⟨⟨σ, z⟩, hz⟩ := toric_surjective (fanToNative x)
  refine ⟨σ, z, ?_⟩
  rw [← nativeToFan_chart, Center.Native.ToricCap.chart, hz, nativeToFan_fanToNative]

end Holomorphic

/-- The comparison is biholomorphic for the toric atlas and the native monomial charts. -/
theorem nativeFanHomeomorph_holomorphic :
    Bihol (toricFanAtlas nativeSmoothFan).charts
      (inferInstance : ChartedSpace (Fin 3 → ℂ) Center.Native.ToricCap.Threefold) nativeFanHomeomorph := by
  constructor
  · let := (toricFanAtlas nativeSmoothFan).charts
    intro x
    obtain ⟨σ, z, rfl⟩ := represent x
    let := (nativeSmoothFan.cone (nativeConeIndex σ)).atlas.charts
    have hl := toricChartMap_localDiffeomorph nativeSmoothFan (nativeConeIndex σ)
      (nativeChartCharacter σ z)
    refine ComplexManifold.contMDiffAt_of_comp_isLocalDiffeomorphAt
      (g := nativeFanHomeomorph) hl ?_
    change ContMDiffAt _ _ 1 (fanToNative ∘ toricChartMap nativeSmoothFan (nativeConeIndex σ)) _
    rw [fanToNative_chart_eq]
    refine ((nativeChart_holomorphic σ).comp (contMDiff_pi_space.mpr fun j => ?_)).contMDiffAt
    exact (nativeSmoothFan.cone (nativeConeIndex σ)).characterEvaluation_holomorphic _
  · let := (toricFanAtlas nativeSmoothFan).charts
    intro y
    induction y using Center.Native.ToricCap.Threefold.ind with
    | h σ x =>
      have hU := (Center.Native.ToricCap.chart_isOpenEmbedding σ).isOpen_range.mem_nhds (Set.mem_range_self x)
      have hmap : Hol (nativeSmoothFan.cone (nativeConeIndex σ)).atlas.charts
          (toricFanAtlas nativeSmoothFan).charts (toricChartMap nativeSmoothFan (nativeConeIndex σ)) :=
        (toricChartMap_open nativeSmoothFan (nativeConeIndex σ)).2
      have h1 : ContMDiffAt 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1
          ((toricChartMap nativeSmoothFan (nativeConeIndex σ) ∘ nativeChartCharacter σ) ∘ Center.Native.ToricCap.coordChart σ)
          (Center.Native.ToricCap.chart σ x) := by
        let := (nativeSmoothFan.cone (nativeConeIndex σ)).atlas.charts
        exact ((hmap.comp (nativeChartCharacter_holomorphic σ)).contMDiffAt).comp _
          ((coordChart_holomorphicOn σ).contMDiffAt hU)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hU] with y hy
      obtain ⟨x', rfl⟩ := hy
      simp only [Function.comp_apply, Center.Native.ToricCap.coordChart_chart]
      rfl

end Center.Native.Complex.CuspFilling
end
