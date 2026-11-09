/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.Conifold.LocalModel

/-!
# Torus orbits of the complex manifold of a smooth fan

Every point of the glued toric space of a smooth fan is labelled by the cone spanned by the rays
on which its character vanishes (`orbitLabel`, `orbitLabel_descends`); the label is independent of
the chart because restriction to a face is a localization. The points with a given label form a
single orbit of the torus action (`orbitStratum_singleOrbit`), the closure of a stratum is the union
of the strata of the cones containing its cone (`orbitStratum_closure`), and two orbit closures
meet exactly when their cones lie in a common cone (`orbitClosures_intersect`). For two adjacent
cones of a three-dimensional fan, the stratum of their common two-dimensional face is the punctured
zero section of the two-chart threefold and its closure is the whole zero section
(`commonEdgeClosure`). The corrected unit-shear actions of height-one fans move labels by the
real lattice shear (`correctedAction_label`) and hence permute orbit closures
(`correctedAction_orbitClosure`).
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology Manifold

universe u

namespace ComplexGeometry.Conifold

open ComplexGeometry

section Labels

/-- The geometric cones of a fan. -/
abbrev FanCone {n : ℕ} {ι : Type u} (fan : SmoothFan n ι) :=
  {C : Set (Fin n → ℝ) // C ∈ range (fun i => (fan.cone i).realCone)}

/-- The geometric cone of an index. -/
def coneOfIndex {n : ℕ} {ι : Type u} (fan : SmoothFan n ι) (i : ι) : FanCone fan :=
  ⟨(fan.cone i).realCone,⟨i,rfl⟩⟩

theorem coneOfIndex_injective {n : ℕ} {ι : Type u} (fan : SmoothFan n ι) :
    Injective (coneOfIndex fan) := fun _ _ h => fan.injective (congrArg Subtype.val h)

/-- The face spanned by the rays on whose coordinates a character point vanishes. -/
def zeroCoordinateFace {n : ℕ} (σ : SmoothCone n) (p : σ.characterPoint) : Set (Fin n → ℝ) :=
  {v | ∃ t : Fin n → ℝ, (∀ i, 0 ≤ t i) ∧
    (∀ i, σ.dimension ≤ i.val ∨ p (Multiplicative.ofAdd (σ.characterCoordinate i)) ≠ 0 → t i = 0) ∧
    v = ∑ i, t i • (fun j => (σ.basis i j : ℝ))}

/-- The real pairing of an integral character with a real vector. -/
def realPair {n : ℕ} (m : Fin n → ℤ) (v : Fin n → ℝ) : ℝ := dotProduct (fun j => (m j : ℝ)) v

theorem realPair_ray {n : ℕ} (σ : SmoothCone n) (m : Fin n → ℤ) (i : Fin n) :
    realPair m (fun j => (σ.basis i j : ℝ)) = ((dotProduct m (σ.basis i) : ℤ) : ℝ) := by
  simp [realPair, dotProduct]

theorem realPair_sum {n : ℕ} (σ : SmoothCone n) (m : Fin n → ℤ) (t : Fin n → ℝ) :
    realPair m (∑ i, t i • (fun j => (σ.basis i j : ℝ))) = ∑ i, t i * ((dotProduct m (σ.basis i) : ℤ) : ℝ) := by
  rw [realPair, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dotProduct_smul, smul_eq_mul, ← realPair, realPair_ray]

theorem coordinate_pair {n : ℕ} (σ : SmoothCone n) (i k : Fin n) :
    dotProduct (σ.characterCoordinate i).val (σ.basis k) = if k = i then 1 else 0 :=
  σ.dual_basis_pair i k

/-- The basis-free description of the vanishing face. -/
def zeroFaceFree {n : ℕ} (σ : SmoothCone n) (p : σ.characterPoint) : Set (Fin n → ℝ) :=
  {v | v ∈ σ.realCone ∧ ∀ m : σ.characterMonoid, p (Multiplicative.ofAdd m) ≠ 0 → realPair m.val v = 0}

/-- A character with positive pairing on a ray vanishes at points vanishing on that ray. -/
theorem character_vanishes {n : ℕ} (σ : SmoothCone n) (p : σ.characterPoint) (m : σ.characterMonoid)
    (i : Fin n) (hi : i.val < σ.dimension) (hp : p (Multiplicative.ofAdd (σ.characterCoordinate i)) = 0)
    (hpos : 0 < dotProduct m.val (σ.basis i)) : p (Multiplicative.ofAdd m) = 0 := by
  have hmem : m.val - (σ.characterCoordinate i).val ∈ σ.characterMonoid := by
    intro k hk
    rw [sub_dotProduct, coordinate_pair]
    by_cases hki : k = i
    · subst hki; simp; omega
    · simp [hki]; exact m.property k hk
  have he : m = σ.characterCoordinate i + ⟨_, hmem⟩ := Subtype.ext (by simp)
  rw [he, ofAdd_add, map_mul, hp, zero_mul]

theorem zeroCoordinateFace_eq {n : ℕ} (σ : SmoothCone n) (p : σ.characterPoint) :
    zeroCoordinateFace σ p = zeroFaceFree σ p := by
  ext v
  constructor
  · rintro ⟨t, ht, hz, rfl⟩
    refine ⟨⟨t, ht, fun i hi => hz i (Or.inl hi), rfl⟩, fun m hm => ?_⟩
    rw [realPair_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hti : t i = 0
    · rw [hti, zero_mul]
    · have hi : i.val < σ.dimension := by
        by_contra h; exact hti (hz i (Or.inl (not_lt.1 h)))
      have hp0 : p (Multiplicative.ofAdd (σ.characterCoordinate i)) = 0 := by
        by_contra h; exact hti (hz i (Or.inr h))
      have hnn := m.property i hi
      have hzero : dotProduct m.val (σ.basis i) = 0 := by
        by_contra h
        exact hm (character_vanishes σ p m i hi hp0 (lt_of_le_of_ne hnn (Ne.symm h)))
      rw [hzero]; simp
  · rintro ⟨⟨t, ht, hd, rfl⟩, hpair⟩
    refine ⟨t, ht, fun i hi => ?_, rfl⟩
    rcases hi with hi | hi
    · exact hd i hi
    · have h := hpair (σ.characterCoordinate i) hi
      rw [realPair_sum] at h
      simpa [coordinate_pair] using h

end Labels

section FaceInvariance

variable {n : ℕ}

theorem realPair_faceCharacter_eq_zero (τ : SmoothCone n) (l : (Fin n → ℝ) →ₗ[ℝ] ℝ)
    {v : Fin n → ℝ} (hv : v ∈ τ.realCone) (h0 : realPair (τ.faceCharacter l).val v = 0) : l v = 0 := by
  obtain ⟨t, ht, hd, rfl⟩ := hv
  rw [realPair_sum] at h0
  simp only [SmoothCone.faceCharacter_pair, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_ite,
    mul_one, mul_zero] at h0
  have hnn : ∀ i ∈ Finset.univ, 0 ≤ (if i.val < τ.dimension ∧ l (fun j => (τ.basis i j : ℝ)) ≠ 0
      then t i else 0) := fun i _ => by split_ifs <;> simp [ht i]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, smul_eq_mul]
  by_cases hi : i.val < τ.dimension
  · by_cases hl : l (fun j => (τ.basis i j : ℝ)) = 0
    · rw [hl, mul_zero]
    · have := hz i (Finset.mem_univ i)
      rw [if_pos ⟨hi, hl⟩] at this
      rw [this, zero_mul]
  · rw [hd i (not_lt.1 hi), zero_mul]

theorem zeroFaceFree_face (σ τ : SmoothCone n) (h : σ.IsFace τ) (x : σ.characterPoint) :
    zeroFaceFree τ (σ.faceEmbedding τ h x) = zeroFaceFree σ x := by
  obtain ⟨l, hl, he⟩ := id h
  have hne := SmoothCone.faceEmbedding_nonzero σ τ l hl he x
  ext v
  constructor
  · rintro ⟨hv, hp⟩
    have hfc := hp (τ.faceCharacter l) hne
    have hlv := realPair_faceCharacter_eq_zero τ l hv hfc
    refine ⟨by rw [he]; exact ⟨hv, hlv⟩, fun m hm => ?_⟩
    obtain ⟨k, hk⟩ := SmoothCone.faceCharacter_clear σ τ l hl he m
    have hval : σ.faceEmbedding τ h x (Multiplicative.ofAdd ⟨_, hk⟩) =
        x (Multiplicative.ofAdd m) * σ.faceEmbedding τ h x
          (Multiplicative.ofAdd (τ.faceCharacter l)) ^ k := by
      show x (Multiplicative.ofAdd ⟨m.val + k • (τ.faceCharacter l).val, _⟩) =
        x (Multiplicative.ofAdd m) * x (Multiplicative.ofAdd ⟨(τ.faceCharacter l).val,
          σ.characterMonoid_antitone τ h (τ.faceCharacter l).property⟩) ^ k
      rw [← map_pow, ← map_mul]
      rfl
    have h2 := hp ⟨_, hk⟩ (by rw [hval]; exact mul_ne_zero hm (pow_ne_zero _ hne))
    have h3 : realPair (m.val + k • (τ.faceCharacter l).val) v =
        realPair m.val v + k * realPair (τ.faceCharacter l).val v := by
      have e : (fun j => (((m.val + k • (τ.faceCharacter l).val) j : ℤ) : ℝ)) =
          (fun j => ((m.val j : ℤ) : ℝ)) + (k : ℝ) • (fun j => (((τ.faceCharacter l).val j : ℤ) : ℝ)) := by
        funext j; simp
      rw [realPair, e, add_dotProduct, smul_dotProduct, smul_eq_mul]; rfl
    rw [show realPair (m.val + k • (τ.faceCharacter l).val) v = 0 from h2, hfc, mul_zero, add_zero] at h3
    exact h3.symm
  · rintro ⟨hv, hp⟩
    refine ⟨h.subset hv, fun m hm => ?_⟩
    exact hp ⟨m.val, σ.characterMonoid_antitone τ h m.property⟩ hm

end FaceInvariance

section FaceCones

variable {n : ℕ}

/-- The cone spanned by a set of rays of a smooth cone. -/
def faceSet (σ : SmoothCone n) (S : Finset (Fin n)) : Set (Fin n → ℝ) :=
  {v | ∃ t : Fin n → ℝ, (∀ i, 0 ≤ t i) ∧ (∀ i, i ∉ S → t i = 0) ∧ v = ∑ i, t i • (fun j => (σ.basis i j : ℝ))}

theorem card_compl_eq (S : Finset (Fin n)) : Fintype.card {i // i ∉ S} = n - S.card := by
  rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]

/-- A permutation of the indices listing a given set first. -/
def selectEquiv (S : Finset (Fin n)) : Fin n ≃ Fin n :=
  ((finCongr (by have := S.card_le_univ; simp only [Fintype.card_fin] at this; omega)).trans
    finSumFinEquiv.symm).trans
    ((S.equivFin.symm.sumCongr (Fintype.equivFinOfCardEq (card_compl_eq S)).symm).trans
      (Equiv.sumCompl (· ∈ S)))

theorem selectEquiv_mem (S : Finset (Fin n)) (k : Fin n) : selectEquiv S k ∈ S ↔ k.val < S.card := by
  by_cases hk : k.val < S.card
  · have e : (finCongr (by have := S.card_le_univ; simp only [Fintype.card_fin] at this; omega)
        k : Fin (S.card + (n - S.card))) = Fin.castAdd _ ⟨k.val, hk⟩ := Fin.ext rfl
    simp only [selectEquiv, Equiv.trans_apply, e, finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.sumCompl_apply_inl]
    exact ⟨fun _ => hk, fun _ => (S.equivFin.symm ⟨k.val, hk⟩).property⟩
  · have hk' : S.card ≤ k.val := not_lt.1 hk
    have e : (finCongr (by have := S.card_le_univ; simp only [Fintype.card_fin] at this; omega)
        k : Fin (S.card + (n - S.card))) = Fin.natAdd _ ⟨k.val - S.card, by omega⟩ :=
      Fin.ext (by simp; omega)
    simp only [selectEquiv, Equiv.trans_apply, e, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply,
      Sum.map_inr, Equiv.sumCompl_apply_inr]
    exact ⟨fun h => absurd h ((Fintype.equivFinOfCardEq (card_compl_eq S)).symm _).property,
      fun h => absurd h hk⟩

/-- The smooth cone spanned by a set of rays. -/
def faceCone (σ : SmoothCone n) (S : Finset (Fin n)) : SmoothCone n :=
  ⟨σ.basis.reindex (selectEquiv S).symm, S.card, by
    have := S.card_le_univ; simp only [Fintype.card_fin] at this; exact this⟩

theorem faceCone_basis (σ : SmoothCone n) (S : Finset (Fin n)) (k : Fin n) :
    (faceCone σ S).basis k = σ.basis (selectEquiv S k) := by
  simp [faceCone, Module.Basis.reindex_apply]

theorem faceCone_realCone (σ : SmoothCone n) (S : Finset (Fin n)) :
    (faceCone σ S).realCone = faceSet σ S := by
  ext v
  constructor
  · rintro ⟨t, ht, hd, rfl⟩
    refine ⟨fun i => t ((selectEquiv S).symm i), fun i => ht _, fun i hi => hd _ ?_, ?_⟩
    · by_contra h
      have := (selectEquiv_mem S ((selectEquiv S).symm i)).2 (not_le.1 h)
      rw [Equiv.apply_symm_apply] at this
      exact hi this
    · exact Fintype.sum_equiv (selectEquiv S) _ _ fun k => by
        simp only [Equiv.symm_apply_apply, faceCone_basis]
  · rintro ⟨t, ht, hd, rfl⟩
    refine ⟨fun k => t (selectEquiv S k), fun k => ht _, fun k hk => hd _ ?_, ?_⟩
    · rw [selectEquiv_mem]; exact not_lt.2 hk
    · exact (Fintype.sum_equiv (selectEquiv S) _ _ fun k => by simp only [faceCone_basis]).symm

theorem faceCone_isFace (σ : SmoothCone n) (S : Finset (Fin n)) (hS : ∀ i ∈ S, i.val < σ.dimension) :
    (faceCone σ S).IsFace σ := by
  classical
  let l : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < σ.dimension ∧ i ∉ S), σ.realCoordinate i
  have hcoord : ∀ (t : Fin n → ℝ) (i : Fin n),
      σ.realCoordinate i (∑ k, t k • (fun j => (σ.basis k j : ℝ))) = t i := fun t i => by
    rw [map_sum]
    simp only [map_smul, SmoothCone.realCoordinate_ray, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine ⟨l, ?_, ?_⟩
  · rintro v ⟨t, ht, hd, rfl⟩
    simp only [l, LinearMap.sum_apply, hcoord]
    exact Finset.sum_nonneg fun i _ => ht i
  · rw [faceCone_realCone]
    ext v
    constructor
    · rintro ⟨t, ht, hd, rfl⟩
      refine ⟨⟨t, ht, fun i hi => hd i fun h => by have := hS i h; omega, rfl⟩, ?_⟩
      simp only [l, LinearMap.sum_apply, hcoord]
      exact Finset.sum_eq_zero fun i hi => hd i (Finset.mem_filter.1 hi).2.2
    · rintro ⟨⟨t, ht, hd, rfl⟩, hl⟩
      simp only [l, LinearMap.sum_apply, hcoord] at hl
      have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => ht i).1 hl
      refine ⟨t, ht, fun i hi => ?_, rfl⟩
      by_cases hd' : i.val < σ.dimension
      · exact hz i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hd', hi⟩)
      · exact hd i (not_lt.1 hd')

/-- The vanishing rays of a character point. -/
def zeroRays (σ : SmoothCone n) (p : σ.characterPoint) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => i.val < σ.dimension ∧ p (Multiplicative.ofAdd (σ.characterCoordinate i)) = 0)

theorem zeroCoordinateFace_faceSet (σ : SmoothCone n) (p : σ.characterPoint) :
    zeroCoordinateFace σ p = faceSet σ (zeroRays σ p) := by
  classical
  ext v
  simp only [zeroCoordinateFace, faceSet, zeroRays, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨t, ht, hd, rfl⟩
    refine ⟨t, ht, fun i hi => hd i ?_, rfl⟩
    by_contra h; push Not at h; exact hi ⟨by omega, h.2⟩
  · rintro ⟨t, ht, hd, rfl⟩
    refine ⟨t, ht, fun i hi => hd i ?_, rfl⟩
    rintro ⟨h1, h2⟩
    rcases hi with hi | hi
    · omega
    · exact hi h2

theorem zeroCoordinateFace_isFace (σ : SmoothCone n) (p : σ.characterPoint) :
    ∃ τ : SmoothCone n, τ.IsFace σ ∧ τ.realCone = zeroCoordinateFace σ p := by
  classical
  refine ⟨faceCone σ (zeroRays σ p), faceCone_isFace σ _ fun i hi => ?_, ?_⟩
  · simp only [zeroRays, Finset.mem_filter] at hi; exact hi.2.1
  · rw [faceCone_realCone, zeroCoordinateFace_faceSet]

end FaceCones

section OrbitLabel

/-- The cone labelling the torus orbit of a point. -/
def orbitLabel {n : ℕ} {ι : Type u} (fan : SmoothFan n ι) : ToricFanSpace fan → FanCone fan := fun x =>
  ⟨zeroCoordinateFace (fan.cone (Quotient.out x).1) (Quotient.out x).2, by
    obtain ⟨τ, hτ, he⟩ := zeroCoordinateFace_isFace (fan.cone (Quotient.out x).1) (Quotient.out x).2
    obtain ⟨j, hj⟩ := fan.faces _ τ hτ
    exact ⟨j, hj.trans he⟩⟩

theorem orbitLabel_descends {n : ℕ} {ι : Type u} (fan : SmoothFan n ι) :
    ∀ i (p : (fan.cone i).characterPoint),
      (orbitLabel fan (toricChartMap fan i p)).val = zeroCoordinateFace (fan.cone i) p := by
  intro i p
  set q := Quotient.out (toricChartMap fan i p)
  have hq : Quotient.mk (fanGluingRelation fan) q = Quotient.mk _ ⟨i, p⟩ := Quotient.out_eq _
  obtain ⟨k, hki, hkj, x, hx, hy⟩ := Quotient.exact hq
  show zeroCoordinateFace (fan.cone q.1) q.2 = _
  have hy' : (fan.cone k).faceEmbedding (fan.cone i) hkj x = p := hy
  rw [zeroCoordinateFace_eq, zeroCoordinateFace_eq, ← hx, ← hy', zeroFaceFree_face, zeroFaceFree_face]

theorem orbitLabel_chart {n : ℕ} {ι : Type u} (fan : SmoothFan n ι)
    (i : ι) (p : (fan.cone i).characterPoint) (v : Fin n → ℝ) :
    v ∈ (orbitLabel fan (toricChartMap fan i p)).val ↔
      ∃ t : Fin n → ℝ, (∀ j, 0 ≤ t j) ∧
        (∀ j, (fan.cone i).dimension ≤ j.val ∨
          p (Multiplicative.ofAdd ((fan.cone i).characterCoordinate j)) ≠ 0 → t j = 0) ∧
        v = ∑ j, t j • (fun k => ((fan.cone i).basis j k : ℝ)) := by
  rw [orbitLabel_descends]; rfl

/-- The torus orbit labelled by a cone. -/
def orbitStratum {n : ℕ} {ι : Type u} (fan : SmoothFan n ι) (C : FanCone fan) : Set (ToricFanSpace fan) :=
  orbitLabel fan ⁻¹' {C}

end OrbitLabel

section TorusAction

variable {n : ℕ}

/-- The torus acting on a character point. -/
def scaleChar (σ : SmoothCone n) (t : Fin n → ℂˣ) (p : σ.characterPoint) : σ.characterPoint where
  toFun m := p m * ∏ j, (t j : ℂ) ^ (Multiplicative.toAdd m).val j
  map_one' := by simp
  map_mul' m m' := by
    simp only [map_mul, toAdd_mul, AddSubmonoid.coe_add, Pi.add_apply]
    rw [show (∏ j, (t j : ℂ) ^ ((Multiplicative.toAdd m).val j + (Multiplicative.toAdd m').val j)) =
        (∏ j, (t j : ℂ) ^ (Multiplicative.toAdd m).val j) * ∏ j, (t j : ℂ) ^ (Multiplicative.toAdd m').val j by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => zpow_add₀ (t j).ne_zero _ _]
    ring

theorem scaleChar_apply (σ : SmoothCone n) (t : Fin n → ℂˣ) (p : σ.characterPoint) (m : σ.characterMonoid) :
    scaleChar σ t p (Multiplicative.ofAdd m) = p (Multiplicative.ofAdd m) * ∏ j, (t j : ℂ) ^ m.val j := rfl

theorem scaleChar_faceEmbedding (σ τ : SmoothCone n) (h : σ.IsFace τ) (t : Fin n → ℂˣ) (x : σ.characterPoint) :
    σ.faceEmbedding τ h (scaleChar σ t x) = scaleChar τ t (σ.faceEmbedding τ h x) := by
  apply MonoidHom.ext; intro m; rfl

theorem scaleChar_inv (σ : SmoothCone n) (t : Fin n → ℂˣ) (p : σ.characterPoint) :
    scaleChar σ (fun j => (t j)⁻¹) (scaleChar σ t p) = p := by
  apply MonoidHom.ext; intro m
  show p m * (∏ j, (t j : ℂ) ^ (Multiplicative.toAdd m).val j) * ∏ j, (((t j)⁻¹ : ℂˣ) : ℂ) ^ (Multiplicative.toAdd m).val j = p m
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  rw [Finset.prod_eq_one fun j _ => by
    rw [Units.val_inv_eq_inv_val, inv_zpow, mul_inv_cancel₀ (zpow_ne_zero _ (t j).ne_zero)]]
  rw [mul_one]

theorem continuous_scaleChar (σ : SmoothCone n) (t : Fin n → ℂˣ) : Continuous (scaleChar σ t) := by
  refine continuous_induced_rng.2 (continuous_pi fun m => ?_)
  show Continuous fun p : σ.characterPoint => p m * ∏ j, (t j : ℂ) ^ (Multiplicative.toAdd m).val j
  have h : Continuous fun p : σ.characterPoint => p m :=
    (continuous_apply (A := fun _ : Multiplicative σ.characterMonoid => ℂ) m).comp continuous_induced_dom
  exact h.mul continuous_const

end TorusAction

section TorusScale

variable {n : ℕ} {ι : Type u}

theorem scaleSigma_rel (fan : SmoothFan n ι) (t : Fin n → ℂˣ) (a b : (i : ι) × (fan.cone i).characterPoint)
    (h : fanGluingRelation fan a b) :
    fanGluingRelation fan ⟨a.1, scaleChar _ t a.2⟩ ⟨b.1, scaleChar _ t b.2⟩ := by
  obtain ⟨k, hi, hj, x, hx, hy⟩ := h
  exact ⟨k, hi, hj, scaleChar _ t x, by rw [scaleChar_faceEmbedding, hx], by rw [scaleChar_faceEmbedding, hy]⟩

/-- The torus action on the glued space. -/
def torusScaleMap (fan : SmoothFan n ι) (t : Fin n → ℂˣ) : ToricFanSpace fan → ToricFanSpace fan :=
  Quotient.map (fun a => ⟨a.1, scaleChar _ t a.2⟩) (scaleSigma_rel fan t)

theorem torusScaleMap_chart (fan : SmoothFan n ι) (t : Fin n → ℂˣ) (i : ι) (p : (fan.cone i).characterPoint) :
    torusScaleMap fan t (toricChartMap fan i p) = toricChartMap fan i (scaleChar _ t p) := rfl

theorem continuous_torusScaleMap (fan : SmoothFan n ι) (t : Fin n → ℂˣ) : Continuous (torusScaleMap fan t) := by
  refine continuous_quot_lift _ ?_
  refine continuous_quotient_mk'.comp (continuous_sigma fun i => ?_)
  exact continuous_sigmaMk.comp (continuous_scaleChar _ t)

theorem torusScaleMap_inv (fan : SmoothFan n ι) (t : Fin n → ℂˣ) (x : ToricFanSpace fan) :
    torusScaleMap fan (fun j => (t j)⁻¹) (torusScaleMap fan t x) = x := by
  induction x using Quotient.inductionOn with
  | h a => exact congrArg (Quotient.mk _) (Sigma.ext rfl (heq_of_eq (scaleChar_inv _ t a.2)))

/-- The torus action as homeomorphisms. -/
def torusScale (fan : SmoothFan n ι) (t : Fin n → ℂˣ) :
    ToricFanSpace fan ≃ₜ ToricFanSpace fan where
  toFun := torusScaleMap fan t
  invFun := torusScaleMap fan (fun j => (t j)⁻¹)
  left_inv := torusScaleMap_inv fan t
  right_inv x := by
    have := torusScaleMap_inv fan (fun j => (t j)⁻¹) x
    simpa using this
  continuous_toFun := continuous_torusScaleMap fan t
  continuous_invFun := continuous_torusScaleMap fan _

theorem torusScale_chart (fan : SmoothFan n ι) (t : Fin n → ℂˣ)
    (i : ι) (p : (fan.cone i).characterPoint) :
    ∃ q : (fan.cone i).characterPoint,
      torusScale fan t (toricChartMap fan i p) = toricChartMap fan i q ∧
      ∀ m, q (Multiplicative.ofAdd m) = p (Multiplicative.ofAdd m) * ∏ j, (t j : ℂ) ^ m.val j :=
  ⟨scaleChar _ t p, rfl, fun _ => rfl⟩

end TorusScale

section SingleOrbit

variable {n : ℕ} {ι : Type u}

/-- A character orthogonal to all rays. -/
def RayOrthogonal (σ : SmoothCone n) (m : σ.characterMonoid) : Prop :=
  ∀ i : Fin n, i.val < σ.dimension → dotProduct m.val (σ.basis i) = 0

open Classical in
/-- The distinguished point of the orbit of a cone. -/
def basePoint (σ : SmoothCone n) : σ.characterPoint where
  toFun m := if RayOrthogonal σ (Multiplicative.toAdd m) then 1 else 0
  map_one' := by simp [RayOrthogonal]
  map_mul' m m' := by
    have key : RayOrthogonal σ (Multiplicative.toAdd m + Multiplicative.toAdd m') ↔
        RayOrthogonal σ (Multiplicative.toAdd m) ∧ RayOrthogonal σ (Multiplicative.toAdd m') := by
      simp only [RayOrthogonal, AddSubmonoid.coe_add, add_dotProduct]
      constructor
      · intro h
        refine ⟨fun i hi => ?_, fun i hi => ?_⟩
        · have := h i hi; have := (Multiplicative.toAdd m).property i hi
          have := (Multiplicative.toAdd m').property i hi; omega
        · have := h i hi; have := (Multiplicative.toAdd m).property i hi
          have := (Multiplicative.toAdd m').property i hi; omega
      · rintro ⟨h1, h2⟩ i hi; rw [h1 i hi, h2 i hi, add_zero]
    by_cases h1 : RayOrthogonal σ (Multiplicative.toAdd m) <;>
      by_cases h2 : RayOrthogonal σ (Multiplicative.toAdd m') <;> simp [key, h1, h2]

theorem zeroCoordinateFace_basePoint (σ : SmoothCone n) : zeroCoordinateFace σ (basePoint σ) = σ.realCone := by
  classical
  rw [zeroCoordinateFace_eq]
  ext v
  refine ⟨fun h => h.1, fun hv => ⟨hv, fun m hm => ?_⟩⟩
  have hro : RayOrthogonal σ m := by
    by_contra h
    exact hm (by show (if RayOrthogonal σ m then (1 : ℂ) else 0) = 0; rw [if_neg h])
  obtain ⟨t, _, hd, rfl⟩ := hv
  rw [realPair_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i.val < σ.dimension
  · rw [hro i hi]; simp
  · rw [hd i (not_lt.1 hi), zero_mul]

theorem zeroCoordinateFace_scaleChar (σ : SmoothCone n) (t : Fin n → ℂˣ) (p : σ.characterPoint) :
    zeroCoordinateFace σ (scaleChar σ t p) = zeroCoordinateFace σ p := by
  have h : ∀ i, scaleChar σ t p (Multiplicative.ofAdd (σ.characterCoordinate i)) ≠ 0 ↔
      p (Multiplicative.ofAdd (σ.characterCoordinate i)) ≠ 0 := fun i => by
    rw [scaleChar_apply]
    have : (∏ j, (t j : ℂ) ^ (σ.characterCoordinate i).val j) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (t j).ne_zero
    constructor
    · intro h0 hp; exact h0 (by rw [hp, zero_mul])
    · intro hp; exact mul_ne_zero hp this
  ext v
  simp only [zeroCoordinateFace, mem_ofPred_eq, h]

end SingleOrbit

section SingleOrbit'

variable {n : ℕ} {ι : Type u}

theorem ray_mem_zeroCoordinateFace (σ : SmoothCone n) (q : σ.characterPoint) (i : Fin n)
    (hi : i.val < σ.dimension) (hq : q (Multiplicative.ofAdd (σ.characterCoordinate i)) = 0) :
    (fun j => (σ.basis i j : ℝ)) ∈ zeroCoordinateFace σ q := by
  refine ⟨Pi.single i 1, fun r => by simp [Pi.single_apply]; split_ifs <;> norm_num, fun r hr => ?_, ?_⟩
  · by_cases hri : r = i
    · subst hri; rcases hr with h | h
      · omega
      · exact absurd hq h
    · simp [hri]
  · ext j; simp [Pi.single_apply, ite_apply]

theorem zero_of_mem_zeroCoordinateFace (σ : SmoothCone n) (q : σ.characterPoint) (i : Fin n)
    (h : (fun j => (σ.basis i j : ℝ)) ∈ zeroCoordinateFace σ q) :
    i.val < σ.dimension ∧ q (Multiplicative.ofAdd (σ.characterCoordinate i)) = 0 := by
  obtain ⟨t, _, hd, he⟩ := h
  have hp := congrArg (realPair (σ.characterCoordinate i).val) he
  rw [realPair_ray, coordinate_pair, realPair_sum] at hp
  simp only [coordinate_pair, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at hp
  have hti : t i ≠ 0 := by rw [← hp]; norm_num
  by_contra hc
  rw [not_and_or, not_lt] at hc
  exact hti (hd i hc)

theorem chart_of_label (fan : SmoothFan n ι) (j k : ι) (q : (fan.cone k).characterPoint)
    (hq : zeroCoordinateFace (fan.cone k) q = (fan.cone j).realCone) :
    ∃ hjk : (fan.cone j).IsFace (fan.cone k), ∃ q' : (fan.cone j).characterPoint,
      (fan.cone j).faceEmbedding (fan.cone k) hjk q' = q := by
  obtain ⟨τ, hτ, he⟩ := zeroCoordinateFace_isFace (fan.cone k) q
  have hjk : (fan.cone j).IsFace (fan.cone k) := (SmoothCone.IsFace.congr_left (he.trans hq)).1 hτ
  refine ⟨hjk, ?_⟩
  obtain ⟨q', hq'⟩ := (SmoothCone.mem_range_faceEmbedding _ _ hjk q).2 (fun i hi hni => by
    intro h0
    exact hni (hq ▸ ray_mem_zeroCoordinateFace _ q i hi h0))
  exact ⟨q', hq'⟩

theorem all_rays_zero (σ : SmoothCone n) (q : σ.characterPoint) (hq : zeroCoordinateFace σ q = σ.realCone)
    (i : Fin n) (hi : i.val < σ.dimension) : q (Multiplicative.ofAdd (σ.characterCoordinate i)) = 0 :=
  (zero_of_mem_zeroCoordinateFace σ q i (hq ▸ σ.ray_mem i hi)).2

theorem eval_decomposition (σ : SmoothCone n) (q : σ.characterPoint) (m : σ.characterMonoid)
    (hm : RayOrthogonal σ m) :
    q (Multiplicative.ofAdd m) = ∏ r, q (Multiplicative.ofAdd (σ.characterCoordinate r)) ^ dotProduct m.val (σ.basis r) := by
  have ha : ∀ r : Fin n, r.val < σ.dimension → 0 ≤ dotProduct m.val (σ.basis r) := fun r hr => by
    rw [hm r hr]
  have he : m = ∑ r, σ.signedCharacter r (dotProduct m.val (σ.basis r)) (ha r) := by
    apply Subtype.ext
    rw [AddSubmonoid.coe_finsetSum]
    exact (σ.character_decomposition m.val).symm
  rw [he, ofAdd_sum, map_prod]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [SmoothCone.signedCharacter_eval]
  congr 1
  rw [← he]

theorem orbit_transitive (σ : SmoothCone n) (q : σ.characterPoint)
    (hq : ∀ i : Fin n, i.val < σ.dimension → q (Multiplicative.ofAdd (σ.characterCoordinate i)) = 0) :
    ∃ T : Fin n → ℂˣ, scaleChar σ T (basePoint σ) = q := by
  classical
  let u : Fin n → ℂˣ := fun r => if h : σ.dimension ≤ r.val then
    Units.mk0 (q (Multiplicative.ofAdd (σ.characterCoordinate r))) (σ.characterCoordinate_unit q r h).1 else 1
  let T : Fin n → ℂˣ := fun j => ∏ r, u r ^ σ.basis r j
  refine ⟨T, MonoidHom.ext fun m => ?_⟩
  set m' := Multiplicative.toAdd m
  have hm : m = Multiplicative.ofAdd m' := rfl
  rw [hm, scaleChar_apply]
  by_cases hro : RayOrthogonal σ m'
  · have hb : basePoint σ (Multiplicative.ofAdd m') = 1 := by
      show (if RayOrthogonal σ m' then (1 : ℂ) else 0) = 1; rw [if_pos hro]
    rw [hb, one_mul, eval_decomposition σ q m' hro]
    have hTu : ∏ j, T j ^ m'.val j = ∏ r, u r ^ dotProduct m'.val (σ.basis r) := by
      calc ∏ j, T j ^ m'.val j = ∏ j, ∏ r, u r ^ (σ.basis r j * m'.val j) := by
            refine Finset.prod_congr rfl fun j _ => ?_
            simp only [T, ← Finset.prod_zpow, ← zpow_mul]
        _ = ∏ r, ∏ j, u r ^ (σ.basis r j * m'.val j) := Finset.prod_comm
        _ = ∏ r, u r ^ dotProduct m'.val (σ.basis r) := by
            refine Finset.prod_congr rfl fun r _ => ?_
            have hs : ∀ (a : ℂˣ) (f : Fin n → ℤ), ∏ j, a ^ f j = a ^ (∑ j, f j) := fun a f => by
              have := map_prod (zpowersHom ℂˣ a) (fun j => Multiplicative.ofAdd (f j)) Finset.univ
              simpa [← ofAdd_sum] using this.symm
            rw [hs, dotProduct]
            congr 1
            exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hT : ∏ j, (T j : ℂ) ^ m'.val j = ∏ r, (u r : ℂ) ^ dotProduct m'.val (σ.basis r) := by
      have := congrArg (fun z : ℂˣ => (z : ℂ)) hTu
      simpa only [Units.coe_prod, Units.val_zpow_eq_zpow_val] using this
    rw [hT]
    refine Finset.prod_congr rfl fun r _ => ?_
    by_cases hr : σ.dimension ≤ r.val
    · simp only [u, dif_pos hr, Units.val_mk0]
    · rw [hro r (not_le.1 hr), zpow_zero, zpow_zero]
  · obtain ⟨i, hi, hne⟩ : ∃ i : Fin n, i.val < σ.dimension ∧ dotProduct m'.val (σ.basis i) ≠ 0 := by
      by_contra h; push Not at h; exact hro h
    have hb : basePoint σ (Multiplicative.ofAdd m') = 0 := by
      show (if RayOrthogonal σ m' then (1 : ℂ) else 0) = 0; rw [if_neg hro]
    rw [hb, zero_mul]
    exact (character_vanishes σ q m' i hi (hq i hi) (lt_of_le_of_ne (m'.property i hi) (Ne.symm hne))).symm

end SingleOrbit'

section SingleOrbitMain

variable {n : ℕ} {ι : Type u}

theorem chart_refl_face (fan : SmoothFan n ι) (j k : ι) (h : (fan.cone j).IsFace (fan.cone k))
    (q : (fan.cone j).characterPoint) :
    toricChartMap fan k ((fan.cone j).faceEmbedding (fan.cone k) h q) = toricChartMap fan j q := by
  rw [toricChartMap_overlap fan k j j h (SmoothCone.IsFace.refl _) q, SmoothCone.faceEmbedding_refl]

theorem label_eq_iff (fan : SmoothFan n ι) (y : ToricFanSpace fan) (C : FanCone fan) :
    orbitLabel fan y = C ↔ (orbitLabel fan y).val = C.val := ⟨congrArg Subtype.val, Subtype.ext⟩

theorem orbitStratum_singleOrbit {n : ℕ} {ι : Type u} (fan : SmoothFan n ι) (C : FanCone fan) :
    ∃ x : ToricFanSpace fan, orbitStratum fan C = range (fun t : Fin n → ℂˣ => torusScale fan t x) := by
  obtain ⟨j, hj⟩ := C.property
  refine ⟨toricChartMap fan j (basePoint _), ?_⟩
  ext y
  simp only [orbitStratum, mem_preimage, mem_singleton_iff, mem_range, label_eq_iff]
  constructor
  · intro hy
    obtain ⟨k, q, rfl⟩ := toricChartMap_surjective fan y
    rw [orbitLabel_descends, ← hj] at hy
    obtain ⟨hjk, q', rfl⟩ := chart_of_label fan j k q hy
    rw [chart_refl_face]
    have hz : zeroCoordinateFace (fan.cone j) q' = (fan.cone j).realCone := by
      rw [zeroCoordinateFace_eq, ← zeroFaceFree_face _ _ hjk, ← zeroCoordinateFace_eq]; exact hy
    obtain ⟨T, hT⟩ := orbit_transitive _ q' (all_rays_zero _ q' hz)
    exact ⟨T, by rw [← hT]; rfl⟩
  · rintro ⟨T, rfl⟩
    show (orbitLabel fan (toricChartMap fan j (scaleChar _ T (basePoint _)))).val = C.val
    rw [orbitLabel_descends, zeroCoordinateFace_scaleChar, zeroCoordinateFace_basePoint, ← hj]

end SingleOrbitMain

section Closure

variable {n : ℕ} {ι : Type u}

theorem faceSet_mono (σ : SmoothCone n) {S T : Finset (Fin n)} (h : S ⊆ T) : faceSet σ S ⊆ faceSet σ T := by
  rintro v ⟨t, ht, hd, rfl⟩
  exact ⟨t, ht, fun i hi => hd i fun h' => hi (h h'), rfl⟩

theorem characterOfCoordinates_coord (σ : SmoothCone n) (z : σ.smoothChartOpen) (i : Fin n) :
    σ.characterOfCoordinates z (Multiplicative.ofAdd (σ.characterCoordinate i)) = z.val i :=
  congrFun (congrArg Subtype.val (σ.coordinates_character z)) i

/-- The points whose label contains a given cone. -/
theorem isClosed_label_superset (fan : SmoothFan n ι) (C : Set (Fin n → ℝ)) :
    IsClosed {y : ToricFanSpace fan | C ⊆ (orbitLabel fan y).val} := by
  classical
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro y hy
  obtain ⟨k, q, rfl⟩ := toricChartMap_surjective fan y
  let O : Set (fan.cone k).characterPoint := {q' | ∀ i : Fin n,
    q (Multiplicative.ofAdd ((fan.cone k).characterCoordinate i)) ≠ 0 →
      q' (Multiplicative.ofAdd ((fan.cone k).characterCoordinate i)) ≠ 0}
  have hO : IsOpen O := by
    have : O = ⋂ i ∈ (Finset.univ.filter fun i : Fin n =>
        q (Multiplicative.ofAdd ((fan.cone k).characterCoordinate i)) ≠ 0),
        {q' : (fan.cone k).characterPoint | q' (Multiplicative.ofAdd ((fan.cone k).characterCoordinate i)) ≠ 0} := by
      ext q'; simp [O]
    rw [this]
    exact isOpen_biInter_finset fun i _ => isOpen_ne_fun
      ((continuous_apply (A := fun _ : Multiplicative (fan.cone k).characterMonoid => ℂ) _).comp
        continuous_induced_dom) continuous_const
  refine ⟨toricChartMap fan k '' O, ?_, toricChartMap_isOpenMap fan k O hO, ⟨q, fun i h => h, rfl⟩⟩
  rintro _ ⟨q', hq', rfl⟩ hsub
  apply hy
  have hsub' : C ⊆ zeroCoordinateFace (fan.cone k) q' := by
    have := orbitLabel_descends fan k q'; rw [← this]; exact hsub
  show C ⊆ (orbitLabel fan (toricChartMap fan k q)).val
  rw [orbitLabel_descends, zeroCoordinateFace_faceSet]
  rw [zeroCoordinateFace_faceSet] at hsub'
  replace hsub := hsub'
  refine hsub.trans (faceSet_mono _ fun i hi => ?_)
  simp only [zeroRays, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  refine ⟨hi.1, ?_⟩
  by_contra h
  exact hq' i h hi.2

theorem face_of_subset (fan : SmoothFan n ι) (c j : ι) (h : (fan.cone c).realCone ⊆ (fan.cone j).realCone) :
    (fan.cone c).IsFace (fan.cone j) := by
  obtain ⟨k, hkc, hkj, hk⟩ := fan.intersections c j
  have he : (fan.cone k).realCone = (fan.cone c).realCone := by
    rw [hk]; exact Set.inter_eq_left.2 h
  exact (SmoothCone.IsFace.congr_left he).1 hkj

theorem face_eq_faceSet (σ τ : SmoothCone n) (h : τ.IsFace σ) :
    τ.realCone = faceSet σ (by classical exact Finset.univ.filter fun i : Fin n =>
      i.val < σ.dimension ∧ (fun j => (σ.basis i j : ℝ)) ∈ τ.realCone) := by
  classical
  obtain ⟨l, hl, he⟩ := id h
  ext v
  constructor
  · intro hv
    have hv' := hv
    rw [he] at hv'
    obtain ⟨⟨t, ht, hd, rfl⟩, hlv⟩ := hv'
    refine ⟨t, ht, fun i hi => ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hi
    by_contra hti
    have hidim : i.val < σ.dimension := by by_contra h'; exact hti (hd i (not_lt.1 h'))
    have hnot := hi hidim
    rw [he] at hnot
    have hli : l (fun j => (σ.basis i j : ℝ)) ≠ 0 := fun h0 => hnot ⟨σ.ray_mem i hidim, h0⟩
    have hpos : 0 < l (fun j => (σ.basis i j : ℝ)) := lt_of_le_of_ne (hl _ (σ.ray_mem i hidim)) (Ne.symm hli)
    have hsum : l (∑ k, t k • (fun j => (σ.basis k j : ℝ))) = ∑ k, t k * l (fun j => (σ.basis k j : ℝ)) := by
      simp [map_sum]
    have hnn : ∀ k ∈ Finset.univ, 0 ≤ t k * l (fun j => (σ.basis k j : ℝ)) := fun k _ => by
      by_cases hk : k.val < σ.dimension
      · exact mul_nonneg (ht k) (hl _ (σ.ray_mem k hk))
      · rw [hd k (not_lt.1 hk), zero_mul]
    rw [hsum] at hlv
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hlv i (Finset.mem_univ i)
    rcases mul_eq_zero.1 this with h1 | h1
    · exact hti h1
    · exact hli h1
  · rintro ⟨t, ht, hd, rfl⟩
    rw [he]
    have hmem : ∀ i, t i ≠ 0 → (fun j => (σ.basis i j : ℝ)) ∈ τ.realCone ∧ i.val < σ.dimension := fun i hi => by
      by_contra hc
      apply hi; apply hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    refine ⟨⟨t, ht, fun i hi => ?_, rfl⟩, ?_⟩
    · by_contra hti; have := (hmem i hti).2; omega
    · simp only [map_sum, map_smul, smul_eq_mul]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hti : t i = 0
      · rw [hti, zero_mul]
      · have h1 := (hmem i hti).1
        rw [he] at h1
        rw [h1.2, mul_zero]

end Closure

section ClosureMain

variable {n : ℕ} {ι : Type u}

theorem orbitStratum_closure {n : ℕ} {ι : Type u} (fan : SmoothFan n ι) (C : FanCone fan) :
    closure (orbitStratum fan C) = ⋃ D : FanCone fan, ⋃ (_ : C.val ⊆ D.val), orbitStratum fan D := by
  classical
  have hR : (⋃ D : FanCone fan, ⋃ (_ : C.val ⊆ D.val), orbitStratum fan D) =
      {y | C.val ⊆ (orbitLabel fan y).val} := by
    ext y
    simp only [mem_iUnion, orbitStratum, mem_preimage, mem_singleton_iff, mem_ofPred_eq, exists_prop]
    exact ⟨fun ⟨D, hCD, hy⟩ => hy ▸ hCD, fun h => ⟨orbitLabel fan y, h, rfl⟩⟩
  rw [hR]
  apply Subset.antisymm
  · refine closure_minimal (fun y hy => ?_) (isClosed_label_superset fan C.val)
    show C.val ⊆ (orbitLabel fan y).val
    rw [show orbitLabel fan y = C from hy]
  · intro y hy
    obtain ⟨c, hc0⟩ := C.property
    have hc : (fan.cone c).realCone = C.val := hc0
    obtain ⟨j, hj⟩ := (orbitLabel fan y).property
    obtain ⟨k, q, rfl⟩ := toricChartMap_surjective fan y
    have hlab : zeroCoordinateFace (fan.cone k) q = (fan.cone j).realCone := by
      rw [← orbitLabel_descends, ← hj]
    obtain ⟨hjk, q', rfl⟩ := chart_of_label fan j k q hlab
    rw [chart_refl_face]
    have hz : zeroCoordinateFace (fan.cone j) q' = (fan.cone j).realCone := by
      rw [zeroCoordinateFace_eq, ← zeroFaceFree_face _ _ hjk, ← zeroCoordinateFace_eq]; exact hlab
    have hy' : (fan.cone c).realCone ⊆ (fan.cone j).realCone := by
      have : C.val ⊆ (orbitLabel fan (toricChartMap fan k ((fan.cone j).faceEmbedding (fan.cone k) hjk q'))).val := hy
      rw [orbitLabel_descends, hlab] at this; rw [hc]; exact this
    have hcj := face_of_subset fan c j hy'
    set S := Finset.univ.filter fun i : Fin n =>
      i.val < (fan.cone j).dimension ∧ (fun l => ((fan.cone j).basis i l : ℝ)) ∈ (fan.cone c).realCone
    have hCS := face_eq_faceSet (fan.cone j) (fan.cone c) hcj
    let z : ℂ → (fan.cone j).smoothChartOpen := fun ε => ⟨fun i => if i.val < (fan.cone j).dimension then (if i ∈ S then 0 else ε)
      else q' (Multiplicative.ofAdd ((fan.cone j).characterCoordinate i)), fun i hi => by
        simp only [if_neg (not_lt.2 hi)]; exact ((fan.cone j).characterCoordinate_unit q' i hi).1⟩
    have hz0 : (fan.cone j).characterOfCoordinates (z 0) = q' := by
      rw [← (fan.cone j).character_coordinates q']
      congr 1
      apply Subtype.ext; funext i
      show (if i.val < (fan.cone j).dimension then (if i ∈ S then (0 : ℂ) else 0) else _) = _
      by_cases hi : i.val < (fan.cone j).dimension
      · rw [if_pos hi, ite_self]; exact (all_rays_zero (fan.cone j) q' hz i hi).symm
      · rw [if_neg hi]; rfl
    have hzc : Continuous z := by
      refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
      by_cases hi : i.val < (fan.cone j).dimension
      · simp only [if_pos hi]; by_cases hS : i ∈ S
        · simp only [if_pos hS]; exact continuous_const
        · simp only [if_neg hS]; exact continuous_id
      · simp only [if_neg hi]; exact continuous_const
    have hlim : Filter.Tendsto (fun ε => toricChartMap fan j ((fan.cone j).characterOfCoordinates (z ε))) (𝓝[≠] 0)
        (𝓝 (toricChartMap fan j q')) := by
      have := ((toricChartMap_continuous fan j).comp ((fan.cone j).characterOfCoordinates_continuous.comp hzc)).tendsto 0
      simp only [Function.comp_def, hz0] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    show orbitLabel fan _ = C
    apply Subtype.ext
    rw [orbitLabel_descends, zeroCoordinateFace_faceSet, ← hc, hCS]
    congr 1
    ext i
    simp only [zeroRays, Finset.mem_filter, Finset.mem_univ, true_and, characterOfCoordinates_coord]
    by_cases hi : i.val < (fan.cone j).dimension
    · show (i.val < (fan.cone j).dimension ∧ (if i.val < (fan.cone j).dimension then (if i ∈ S then (0 : ℂ) else ε) else _) = 0) ↔ _
      rw [if_pos hi]
      by_cases hS : i ∈ S
      · rw [if_pos hS]; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hS; tauto
      · rw [if_neg hS]; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hS
        constructor
        · rintro ⟨_, h⟩; exact absurd h hε
        · intro h; exact absurd h hS
    · constructor
      · rintro ⟨h, _⟩; exact absurd h hi
      · rintro ⟨h, _⟩; exact absurd h hi

theorem orbitStratum_nonempty (fan : SmoothFan n ι) (C : FanCone fan) : (orbitStratum fan C).Nonempty := by
  obtain ⟨x, hx⟩ := orbitStratum_singleOrbit fan C
  refine ⟨x, ?_⟩
  rw [hx]
  refine ⟨fun _ => 1, ?_⟩
  have : torusScale fan (fun _ => 1) x = x := by
    induction x using Quotient.inductionOn with
    | h a =>
      show Quotient.mk _ ⟨a.1, scaleChar _ (fun _ => 1) a.2⟩ = Quotient.mk _ a
      congr 1
      exact Sigma.ext rfl (heq_of_eq (MonoidHom.ext fun m => by simp [scaleChar]))
  exact this

theorem orbitClosures_intersect {n : ℕ} {ι : Type u} (fan : SmoothFan n ι) (C D : FanCone fan) :
    (closure (orbitStratum fan C) ∩ closure (orbitStratum fan D)).Nonempty ↔
      ∃ K : FanCone fan, C.val ⊆ K.val ∧ D.val ⊆ K.val := by
  rw [orbitStratum_closure, orbitStratum_closure]
  constructor
  · rintro ⟨y, hy1, hy2⟩
    simp only [mem_iUnion, orbitStratum, mem_preimage, mem_singleton_iff, exists_prop] at hy1 hy2
    obtain ⟨K, hCK, rfl⟩ := hy1
    obtain ⟨K', hDK', hK'⟩ := hy2
    exact ⟨orbitLabel fan y, hCK, hK' ▸ hDK'⟩
  · rintro ⟨K, hCK, hDK⟩
    obtain ⟨y, hy⟩ := orbitStratum_nonempty fan K
    exact ⟨y, mem_iUnion₂.2 ⟨K, hCK, hy⟩, mem_iUnion₂.2 ⟨K, hDK, hy⟩⟩

end ClosureMain

section CommonEdge

variable {ι : Type u}

theorem dotL_sum (a : Fin 3 → ℤ) (B : Module.Basis (Fin 3) ℤ (Fin 3 → ℤ)) (t : Fin 3 → ℝ) :
    dotL a (∑ i, t i • (fun j => (B i j : ℝ))) = ∑ i, t i * ((dotProduct a (B i) : ℤ) : ℝ) := by
  simp only [map_sum, map_smul, dotL_cast, smul_eq_mul]

theorem edge_eq_inter (fan : SmoothFan 3 ι) (d : TwoConeData fan) :
    (fan.cone d.plus).realCone ∩ (fan.cone d.minus).realCone = (edgeCone d.basis).realCone := by
  have hEP : (edgeCone d.basis).IsFace (fan.cone d.plus) :=
    (SmoothCone.IsFace.congr_right d.plus_cone).2 (edgeCone_isFace_first d.basis)
  have hEM : (edgeCone d.basis).IsFace (fan.cone d.minus) :=
    (SmoothCone.IsFace.congr_right d.minus_cone).2 (edgeCone_isFace_second d.basis)
  apply Subset.antisymm
  · rintro v ⟨hp, hm⟩
    rw [d.plus_cone, mem_fullCone_realCone] at hp
    rw [d.minus_cone, mem_fullCone_realCone] at hm
    obtain ⟨t, ht, rfl⟩ := hp
    obtain ⟨s, hs, hst⟩ := hm
    obtain ⟨hf0, hf1, hf2, -⟩ := secondRayBasis_values d.basis
    have h1 := dotL_sum (dualCharacter d.basis 0) d.basis t
    have h2 := dotL_sum (dualCharacter d.basis 0) (secondRayBasis d.basis) s
    rw [← hst] at h2
    simp only [Fin.sum_univ_three, dualCharacter_pair, hf0, hf1, hf2, dotProduct_add, dotProduct_sub] at h1 h2
    simp at h1 h2
    have ht0 : t 0 = 0 := by linarith [ht 0, hs 2]
    rw [mem_edgeCone_realCone]
    refine ⟨t 1, t 2, ht 1, ht 2, ?_⟩
    rw [Fin.sum_univ_three, ht0, zero_smul, zero_add]
  · intro v hv
    exact ⟨hEP.subset hv, hEM.subset hv⟩

/-- The common two-dimensional face of the two cones. -/
def commonEdge {ι : Type u} (fan : SmoothFan 3 ι) (d : TwoConeData fan) : FanCone fan :=
  ⟨(fan.cone d.plus).realCone ∩ (fan.cone d.minus).realCone,by
    obtain ⟨k, -, -, hk⟩ := fan.intersections d.plus d.minus
    exact ⟨k, hk⟩⟩

theorem plusLabel_iff (fan : SmoothFan 3 ι) (d : TwoConeData fan) (x : Fin 3 → ℂ) (v : Fin 3 → ℝ) :
    v ∈ zeroFaceFree (fan.cone d.plus) (firstCharacterChart _ d.basis d.plus_cone x) ↔
      ∃ t : Fin 3 → ℝ, (∀ i, 0 ≤ t i) ∧ (∀ i, x i ≠ 0 → t i = 0) ∧
        v = ∑ i, t i • (fun j => (d.basis i j : ℝ)) := by
  have hP : ∀ k, dualCharacter d.basis k ∈ (fan.cone d.plus).characterMonoid := fun k =>
    mem_characterMonoid_of_realCone d.plus_cone (dualCharacter_mem d.basis k)
  have hval : ∀ m : (fan.cone d.plus).characterMonoid,
      firstCharacterChart _ d.basis d.plus_cone x (Multiplicative.ofAdd m) =
        ∏ i, x i ^ dotProduct m.val (d.basis i) := (firstCharacterChart_spec _ _ _).2 x
  constructor
  · rintro ⟨hv, hpair⟩
    rw [d.plus_cone, mem_fullCone_realCone] at hv
    obtain ⟨t, ht, rfl⟩ := hv
    refine ⟨t, ht, fun i hi => ?_, rfl⟩
    have hne : firstCharacterChart _ d.basis d.plus_cone x (Multiplicative.ofAdd ⟨_, hP i⟩) ≠ 0 := by
      rw [hval]
      simp only [dualCharacter_pair, Fin.prod_univ_three]
      obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
      all_goals simp [hi]
    have := hpair ⟨_, hP i⟩ hne
    have e2 : realPair (dualCharacter d.basis i) (∑ k, t k • (fun j => (d.basis k j : ℝ))) = t i := by
      have := dotL_sum (dualCharacter d.basis i) d.basis t
      simp only [dualCharacter_pair, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
      exact this
    rw [← e2]; exact this
  · rintro ⟨t, ht, hz, rfl⟩
    refine ⟨by rw [d.plus_cone, mem_fullCone_realCone]; exact ⟨t, ht, rfl⟩, fun m hm => ?_⟩
    rw [hval] at hm
    have hz' : ∀ i, t i ≠ 0 → dotProduct m.val (d.basis i) = 0 := fun i hti => by
      have hxi : x i = 0 := by by_contra h; exact hti (hz i h)
      by_contra hk
      apply hm
      rw [Finset.prod_eq_zero (Finset.mem_univ i)]
      rw [hxi, zero_zpow _ hk]
    show dotL m.val _ = 0
    rw [dotL_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hti : t i = 0
    · rw [hti, zero_mul]
    · rw [hz' i hti]; simp

end CommonEdge

section CommonEdgeClosure

variable {ι : Type u}

theorem north_zero_ne_south (z : ℂ) : Geometry.Toric.A2.projectiveNorth 0 ≠ Geometry.Toric.A2.projectiveSouth z := by
  intro h
  have := (Geometry.Toric.A2.projMk_eq_projectiveSouth_iff _ z).1 h
  simp at this

theorem edge_mem_iff (fan : SmoothFan 3 ι) (d : TwoConeData fan) (v : Fin 3 → ℝ) :
    v ∈ (edgeCone d.basis).realCone ↔ ∃ t : Fin 3 → ℝ, (∀ i, 0 ≤ t i) ∧ t 0 = 0 ∧
      v = ∑ i, t i • (fun j => (d.basis i j : ℝ)) := by
  rw [mem_edgeCone_realCone]
  constructor
  · rintro ⟨s₀, s₁, h₀, h₁, rfl⟩
    refine ⟨![0, s₀, s₁], fun i => by fin_cases i <;> simp [h₀, h₁], rfl, ?_⟩
    rw [Fin.sum_univ_three]; simp
  · rintro ⟨t, ht, ht0, rfl⟩
    exact ⟨t 1, t 2, ht 1, ht 2, by rw [Fin.sum_univ_three, ht0, zero_smul, zero_add]⟩

theorem coeff_of_basis (e : Module.Basis (Fin 3) ℤ (Fin 3 → ℤ)) (t : Fin 3 → ℝ) (i : Fin 3) :
    realPair (dualCharacter e i) (∑ k, t k • (fun j => (e k j : ℝ))) = t i := by
  have := dotL_sum (dualCharacter e i) e t
  simp only [dualCharacter_pair, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
  exact this

theorem plus_label_south (fan : SmoothFan 3 ι) (d : TwoConeData fan) {z : ℂ} (hz : z ≠ 0) :
    zeroFaceFree (fan.cone d.plus) (firstCharacterChart _ d.basis d.plus_cone ![z, 0, 0]) =
      (commonEdge fan d).val := by
  show _ = _ ∩ _
  rw [edge_eq_inter]
  ext v
  rw [plusLabel_iff, edge_mem_iff]
  constructor
  · rintro ⟨t, ht, hz', rfl⟩; exact ⟨t, ht, hz' 0 (by simpa using hz), rfl⟩
  · rintro ⟨t, ht, ht0, rfl⟩
    refine ⟨t, ht, fun i hi => ?_, rfl⟩
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    · exact ht0
    · simp at hi
    · simp at hi

theorem label_edge_of_south (fan : SmoothFan 3 ι) [Countable ι] (d : TwoConeData fan) {z : ℂ} (hz : z ≠ 0) :
    orbitLabel fan (ambientTwoConeMap fan d (zeroSection (Geometry.Toric.A2.projectiveSouth z))) =
      commonEdge fan d := by
  apply Subtype.ext
  rw [zeroSection_south, (ambientTwoConeMap_spec fan d).2.2.1, orbitLabel_descends, zeroCoordinateFace_eq,
    plus_label_south fan d hz]

theorem south_of_label_edge (fan : SmoothFan 3 ι) [Countable ι] (d : TwoConeData fan) (y : ToricFanSpace fan)
    (hy : orbitLabel fan y = commonEdge fan d) :
    ∃ z : ℂ, z ≠ 0 ∧ y = ambientTwoConeMap fan d (zeroSection (Geometry.Toric.A2.projectiveSouth z)) := by
  obtain ⟨j, hj0⟩ := (commonEdge fan d).property
  have hj : (fan.cone j).realCone = (commonEdge fan d).val := hj0
  obtain ⟨k, q, rfl⟩ := toricChartMap_surjective fan y
  have hlab : zeroCoordinateFace (fan.cone k) q = (fan.cone j).realCone := by
    rw [← orbitLabel_descends, hy, hj]
  obtain ⟨hjk, q', rfl⟩ := chart_of_label fan j k q hlab
  rw [chart_refl_face]
  have hjP : (fan.cone j).IsFace (fan.cone d.plus) :=
    face_of_subset fan j d.plus (by rw [hj]; exact inter_subset_left)
  rw [← chart_refl_face fan j d.plus hjP]
  set p := (fan.cone j).faceEmbedding (fan.cone d.plus) hjP q'
  set x := (firstCharacterChart _ d.basis d.plus_cone).symm p
  have hpx : firstCharacterChart _ d.basis d.plus_cone x = p := Homeomorph.apply_symm_apply _ _
  have hZ : zeroFaceFree (fan.cone d.plus) (firstCharacterChart _ d.basis d.plus_cone x) =
      (edgeCone d.basis).realCone := by
    rw [hpx, zeroFaceFree_face, ← zeroFaceFree_face _ _ hjk, ← zeroCoordinateFace_eq, hlab, hj]
    show _ ∩ _ = _
    exact edge_eq_inter fan d
  have hray : ∀ i : Fin 3, (fun l => (d.basis i l : ℝ)) =
      ∑ k, (Pi.single i (1 : ℝ) : Fin 3 → ℝ) k • (fun l => (d.basis k l : ℝ)) := fun i => by
    ext l; simp [Pi.single_apply, ite_apply]
  have hcoef : ∀ (i : Fin 3), (fun l => (d.basis i l : ℝ)) ∈ (edgeCone d.basis).realCone → x i = 0 := by
    intro i hi
    rw [← hZ, plusLabel_iff] at hi
    obtain ⟨t, -, hz', he⟩ := hi
    by_contra hxi
    have := congrArg (realPair (dualCharacter d.basis i)) he
    rw [coeff_of_basis, hz' i hxi, hray i, coeff_of_basis] at this
    simp at this
  have hx1 : x 1 = 0 := hcoef 1 ((edge_mem_iff fan d _).2 ⟨Pi.single 1 1, fun i => by
    simp [Pi.single_apply]; split_ifs <;> norm_num, by simp, hray 1⟩)
  have hx2 : x 2 = 0 := hcoef 2 ((edge_mem_iff fan d _).2 ⟨Pi.single 2 1, fun i => by
    simp [Pi.single_apply]; split_ifs <;> norm_num, by simp, hray 2⟩)
  have hx0 : x 0 ≠ 0 := by
    intro h0
    have hmem : (fun l => (d.basis 0 l : ℝ)) ∈ (edgeCone d.basis).realCone := by
      rw [← hZ, plusLabel_iff]
      refine ⟨Pi.single 0 1, fun i => by simp [Pi.single_apply]; split_ifs <;> norm_num, fun i hi => ?_, hray 0⟩
      obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
      · exact absurd h0 hi
      · simp
      · simp
    rw [edge_mem_iff] at hmem
    obtain ⟨t, -, ht0, he⟩ := hmem
    have := congrArg (realPair (dualCharacter d.basis 0)) he
    rw [coeff_of_basis, ht0, hray 0, coeff_of_basis] at this
    simp at this
  refine ⟨x 0, hx0, ?_⟩
  have hxe : x = ![x 0, 0, 0] := by
    funext i; fin_cases i
    · rfl
    · exact hx1
    · exact hx2
  rw [zeroSection_south, (ambientTwoConeMap_spec fan d).2.2.1, ← hxe, hpx]

theorem commonEdgeClosure {ι : Type u} [Countable ι] (fan : SmoothFan 3 ι) (d : TwoConeData fan) :
    closure (orbitStratum fan (commonEdge fan d)) = ambientTwoConeMap fan d '' range zeroSection ∧
    orbitStratum fan (commonEdge fan d) =
      (fun z : ℂ => ambientTwoConeMap fan d (zeroSection (Geometry.Toric.A2.projectiveSouth z))) '' {z | z ≠ 0} ∧
    closure (orbitStratum fan (commonEdge fan d)) \ orbitStratum fan (commonEdge fan d) =
      {ambientTwoConeMap fan d (zeroSection (Geometry.Toric.A2.projectiveSouth 0)),
       ambientTwoConeMap fan d (zeroSection (Geometry.Toric.A2.projectiveNorth 0))} := by
  have hT2 := (toricFan_hausdorff_secondCountable fan).1
  have hA := (ambientTwoConeMap_spec fan d).1
  have hzs := zeroSection_spec.1
  set A := ambientTwoConeMap fan d
  set O := orbitStratum fan (commonEdge fan d)
  have hO : O = (fun z : ℂ => A (zeroSection (Geometry.Toric.A2.projectiveSouth z))) '' {z | z ≠ 0} := by
    ext y
    constructor
    · intro hy
      obtain ⟨z, hz, rfl⟩ := south_of_label_edge fan d y hy
      exact ⟨z, hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact label_edge_of_south fan d hz
  have hcont : Continuous (A ∘ zeroSection) := hA.continuous.comp hzs.continuous
  have hK : IsClosed (A '' range zeroSection) := by
    rw [← range_comp]; exact (isCompact_range hcont).isClosed
  have hsub : O ⊆ A '' range zeroSection := by
    rw [hO]; rintro _ ⟨z, -, rfl⟩; exact ⟨_, ⟨_, rfl⟩, rfl⟩
  have hS0 : A (zeroSection (Geometry.Toric.A2.projectiveSouth 0)) ∈ closure O := by
    have hc : Continuous fun z : ℂ => A (zeroSection (Geometry.Toric.A2.projectiveSouth z)) :=
      hcont.comp Geometry.Toric.A2.continuous_projectiveSouth
    refine mem_closure_of_tendsto ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))) ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [hO]; exact ⟨z, hz, rfl⟩
  have hN0 : A (zeroSection (Geometry.Toric.A2.projectiveNorth 0)) ∈ closure O := by
    have hc : Continuous fun w : ℂ => A (zeroSection (Geometry.Toric.A2.projectiveNorth w)) :=
      hcont.comp Geometry.Toric.A2.continuous_projectiveNorth
    refine mem_closure_of_tendsto ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))) ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [hO]
    exact ⟨w⁻¹, inv_ne_zero hw, by rw [Geometry.Toric.A2.projectiveNorthSouth w hw]⟩
  have hcl : closure O = A '' range zeroSection := by
    apply Subset.antisymm (closure_minimal hsub hK)
    rintro _ ⟨_, ⟨L, rfl⟩, rfl⟩
    rcases Geometry.Toric.A2.mem_range_projectiveNorth_or_south L with ⟨w, rfl⟩ | ⟨z, rfl⟩
    · by_cases hw : w = 0
      · subst hw; exact hN0
      · rw [Geometry.Toric.A2.projectiveNorthSouth w hw]
        exact subset_closure (by rw [hO]; exact ⟨w⁻¹, inv_ne_zero hw, rfl⟩)
    · by_cases hz : z = 0
      · subst hz; exact hS0
      · exact subset_closure (by rw [hO]; exact ⟨z, hz, rfl⟩)
  have hinj : Function.Injective (A ∘ zeroSection) := hA.injective.comp hzs.injective
  refine ⟨hcl, hO, ?_⟩
  ext y
  simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hy, hyO⟩
    rw [hcl] at hy
    obtain ⟨_, ⟨L, rfl⟩, rfl⟩ := hy
    rcases Geometry.Toric.A2.mem_range_projectiveNorth_or_south L with ⟨w, rfl⟩ | ⟨z, rfl⟩
    · by_cases hw : w = 0
      · subst hw; exact Or.inr rfl
      · exact absurd (by rw [hO, Geometry.Toric.A2.projectiveNorthSouth w hw]; exact ⟨w⁻¹, inv_ne_zero hw, rfl⟩) hyO
    · by_cases hz : z = 0
      · subst hz; exact Or.inl rfl
      · exact absurd (by rw [hO]; exact ⟨z, hz, rfl⟩) hyO
  · rintro (rfl | rfl)
    · refine ⟨hS0, fun h => ?_⟩
      rw [hO] at h
      obtain ⟨z, hz, he⟩ := h
      exact hz (Geometry.Toric.A2.projectiveSouth_injective (hzs.injective (hA.injective he)))
    · refine ⟨hN0, fun h => ?_⟩
      rw [hO] at h
      obtain ⟨z, -, he⟩ := h
      exact north_zero_ne_south z (hzs.injective (hA.injective he)).symm

end CommonEdgeClosure

end ComplexGeometry.Conifold

namespace ComplexGeometry

theorem correctedChartAction_zero_iff
    {r : ℕ} {ι : Type u} (fan : SmoothFan (r+1) ι)
    (hfan : HeightOneFan fan)
    (B : Matrix (Fin r) (Fin r) ℤ) (S : ShearInvariantFan fan B)
    (ρ : ℝ) (U : HolomorphicUnitCocycle r ρ)
    (ell : Fin r → ℤ) (i : ι) (p : (fan.cone i).characterPoint)
    (hp : ‖toricHeight fan hfan (toricChartMap fan i p)‖ < ρ)
    (m : (fan.cone (S.permutation (Multiplicative.ofAdd ell) i)).characterMonoid) :
    correctedChartAction fan hfan B S ρ U ell i p hp (Multiplicative.ofAdd m)=0 ↔
      p (Multiplicative.ofAdd ⟨shearCharacter B ell m.val,
        shearCharacter_mem fan B S ell i m⟩)=0 := by
  rw [correctedChartAction_character]
  have hu : (∏ j : Fin r, U.value ell (toricHeight fan hfan (toricChartMap fan i p)) j ^ m.val j.castSucc) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (U.nonzero ell _ hp j)
  constructor
  · intro h; exact (mul_eq_zero.1 h).resolve_left hu
  · intro h; rw [h, mul_zero]

end ComplexGeometry

namespace ComplexGeometry.Conifold

section CorrectedLabels

variable {r : ℕ} {ι : Type u}

theorem permutation_inv (fan : SmoothFan (r+1) ι) (B : Matrix (Fin r) (Fin r) ℤ) (S : ShearInvariantFan fan B)
    (ell : Fin r → ℤ) (i : ι) :
    S.permutation (Multiplicative.ofAdd (-ell)) (S.permutation (Multiplicative.ofAdd ell) i) = i := by
  rw [← Equiv.Perm.mul_apply, ← map_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one]; rfl

theorem zeroFaceFree_shear (fan : SmoothFan (r+1) ι) (B : Matrix (Fin r) (Fin r) ℤ) (S : ShearInvariantFan fan B)
    (ell : Fin r → ℤ) (i : ι) (p : (fan.cone i).characterPoint)
    (q : (fan.cone (S.permutation (Multiplicative.ofAdd ell) i)).characterPoint)
    (hq : ∀ m, q (Multiplicative.ofAdd m) ≠ 0 ↔
      p (Multiplicative.ofAdd ⟨shearCharacter B ell m.val, shearCharacter_mem fan B S ell i m⟩) ≠ 0) :
    zeroFaceFree (fan.cone (S.permutation (Multiplicative.ofAdd ell) i)) q =
      realLatticeShear B ell '' zeroFaceFree (fan.cone i) p := by
  set i' := S.permutation (Multiplicative.ofAdd ell) i
  have hpair : ∀ (m : Fin (r+1) → ℤ) (w : Fin (r+1) → ℝ),
      realPair m (realLatticeShear B ell w) = realPair (shearCharacter B ell m) w := fun m w =>
    (shearCharacter_pair B ell m w).symm
  have hback : ∀ m0 : (fan.cone i).characterMonoid, ∃ m : (fan.cone i').characterMonoid,
      shearCharacter B ell m.val = m0.val := fun m0 => by
    have hmem : shearCharacter B (-ell) m0.val ∈ (fan.cone i').characterMonoid := by
      have := shearCharacter_mem fan B S (-ell) i' ⟨m0.val, by rw [permutation_inv]; exact m0.property⟩
      exact this
    refine ⟨⟨_, hmem⟩, ?_⟩
    show shearCharacter B ell (shearCharacter B (-ell) m0.val) = m0.val
    rw [shearCharacter_comp, neg_add_cancel, shearCharacter_zero]
  ext v
  constructor
  · rintro ⟨hv, hz⟩
    have hv' := hv
    rw [← S.cones] at hv'
    obtain ⟨w, hw, rfl⟩ := hv'
    refine ⟨w, ⟨hw, fun m0 hm0 => ?_⟩, rfl⟩
    obtain ⟨m, hm⟩ := hback m0
    have hpm : p (Multiplicative.ofAdd ⟨shearCharacter B ell m.val, shearCharacter_mem fan B S ell i m⟩) ≠ 0 := by
      have e : (⟨shearCharacter B ell m.val, shearCharacter_mem fan B S ell i m⟩ : (fan.cone i).characterMonoid) = m0 :=
        Subtype.ext hm
      rw [e]; exact hm0
    have := hz m ((hq m).2 hpm)
    rw [hpair, hm] at this
    exact this
  · rintro ⟨w, ⟨hw, hz⟩, rfl⟩
    refine ⟨by rw [← S.cones]; exact ⟨w, hw, rfl⟩, fun m hm => ?_⟩
    rw [hpair]
    exact hz ⟨_, shearCharacter_mem fan B S ell i m⟩ ((hq m).1 hm)

theorem correctedAction_label {r : ℕ} {ι : Type u} (fan : SmoothFan (r+1) ι)
    (hfan : HeightOneFan fan) (B : Matrix (Fin r) (Fin r) ℤ) (S : ShearInvariantFan fan B)
    (ρ : ℝ) (U : HolomorphicUnitCocycle r ρ) (ell : Fin r → ℤ) (x : ToricTube fan hfan ρ) :
    (orbitLabel fan (correctedToricAction fan hfan B S ρ U ell x).val).val =
      realLatticeShear B ell '' (orbitLabel fan x.val).val := by
  obtain ⟨y, hy⟩ := x
  obtain ⟨i, p, rfl⟩ := toricChartMap_surjective fan y
  rw [correctedToricAction_chart, orbitLabel_descends, orbitLabel_descends, zeroCoordinateFace_eq,
    zeroCoordinateFace_eq]
  refine zeroFaceFree_shear fan B S ell i p _ fun m => ?_
  exact not_congr (correctedChartAction_zero_iff fan hfan B S ρ U ell i p hy m)

theorem correctedAction_orbitClosure {r : ℕ} {ι : Type u} (fan : SmoothFan (r+1) ι)
    (hfan : HeightOneFan fan) (B : Matrix (Fin r) (Fin r) ℤ) (S : ShearInvariantFan fan B)
    (ρ : ℝ) (U : HolomorphicUnitCocycle r ρ) (ell : Fin r → ℤ) (C D : FanCone fan)
    (hD : D.val = realLatticeShear B ell '' C.val) :
    correctedToricAction fan hfan B S ρ U ell ''
      (Subtype.val ⁻¹' closure (orbitStratum fan C)) =
      Subtype.val ⁻¹' closure (orbitStratum fan D) := by
  set T := correctedToricAction fan hfan B S ρ U ell
  have hcl : ∀ E : FanCone fan, closure (orbitStratum fan E) = {y | E.val ⊆ (orbitLabel fan y).val} := fun E => by
    rw [orbitStratum_closure]
    ext y
    simp only [mem_iUnion, orbitStratum, mem_preimage, mem_singleton_iff, mem_ofPred_eq, exists_prop]
    exact ⟨fun ⟨D, hCD, hy⟩ => hy ▸ hCD, fun h => ⟨orbitLabel fan y, h, rfl⟩⟩
  have hinj : Function.Injective (realLatticeShear B ell) := (realShearEquiv B ell).injective
  rw [hcl, hcl, Homeomorph.image_eq_preimage_symm]
  ext y
  show C.val ⊆ (orbitLabel fan (T.symm y).val).val ↔ D.val ⊆ (orbitLabel fan y.val).val
  have hy : (orbitLabel fan y.val).val = realLatticeShear B ell '' (orbitLabel fan (T.symm y).val).val := by
    rw [← correctedAction_label fan hfan B S ρ U ell (T.symm y)]
    simp [T]
  rw [hy, hD, Set.image_subset_image_iff hinj]

end CorrectedLabels

end ComplexGeometry.Conifold
