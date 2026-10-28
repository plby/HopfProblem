/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.PeriodBasics
import Mathlib.Algebra.Module.ZLattice.Basic

/-!
# Real periods form a full lattice

For a complex matrix `Q` with invertible imaginary part, the real-linear map
`(n, m) ↦ n + Q m` from `ℝ^g × ℝ^g` to `ℂ^g` is an isomorphism with inverse
`m = (Im Q)⁻¹ Im v`, `n = Re v - (Re Q) m` (`realPeriodEquiv`, `realPeriodEquiv_formula`). The
integral periods `ℤ^g + Q ℤ^g` (`periodLattice`) therefore form a discrete full lattice with
compact quotient, and every class has a representative with real coordinates in the unit cube
(`periodLattice_full`). No positivity of `Im Q` is used.
-/

noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Matrix
namespace ComplexGeometry.CuspFilling

section Linear
variable {g : ℕ}

/-- The real-linear map `(n, m) ↦ n + Q m`. -/
private def periodMap (Q : Matrix (Fin g) (Fin g) ℂ) :
    ((Fin g → ℝ) × (Fin g → ℝ)) →ₗ[ℝ] (Fin g → ℂ) where
  toFun p := (fun i => (p.1 i:ℂ)) + Q.mulVec (fun i => (p.2 i:ℂ))
  map_add' p p' := by
    ext i
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Complex.ofReal_add]
    rw [show (fun i => (p.2 i : ℂ) + (p'.2 i : ℂ)) = (fun i => (p.2 i : ℂ)) + (fun i => (p'.2 i : ℂ))
      from rfl, Matrix.mulVec_add]
    simp only [Pi.add_apply]
    ring
  map_smul' a p := by
    ext i
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Pi.add_apply, Complex.ofReal_mul]
    rw [show (fun i => (a : ℂ) * (p.2 i : ℂ)) = (a : ℂ) • (fun i => (p.2 i : ℂ))
      from rfl, Matrix.mulVec_smul]
    simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul]
    ring

/-- The inverse formula. -/
private def periodInv (Q : Matrix (Fin g) (Fin g) ℂ) (v : Fin g → ℂ) :
    (Fin g → ℝ) × (Fin g → ℝ) :=
  ((fun i => (v i).re) - (Q.map Complex.re).mulVec
      ((Q.map Complex.im)⁻¹.mulVec (fun i => (v i).im)),
    (Q.map Complex.im)⁻¹.mulVec (fun i => (v i).im))

private theorem mulVec_ofReal_re (Q : Matrix (Fin g) (Fin g) ℂ) (m : Fin g → ℝ) (i : Fin g) :
    (Q.mulVec (fun j => (m j:ℂ)) i).re = (Q.map Complex.re).mulVec m i := by
  simp [Matrix.mulVec, dotProduct, Complex.re_sum]

private theorem mulVec_ofReal_im (Q : Matrix (Fin g) (Fin g) ℂ) (m : Fin g → ℝ) (i : Fin g) :
    (Q.mulVec (fun j => (m j:ℂ)) i).im = (Q.map Complex.im).mulVec m i := by
  simp [Matrix.mulVec, dotProduct, Complex.im_sum]

private theorem periodMap_periodInv (Q : Matrix (Fin g) (Fin g) ℂ)
    (hQ : IsUnit (Q.map Complex.im).det) (v : Fin g → ℂ) :
    periodMap Q (periodInv Q v) = v := by
  funext i
  apply Complex.ext
  · simp only [periodMap, periodInv, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
      Complex.add_re, Complex.ofReal_re, mulVec_ofReal_re, Pi.sub_apply]
    ring
  · simp only [periodMap, periodInv, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
      Complex.add_im, Complex.ofReal_im, mulVec_ofReal_im, zero_add]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hQ, Matrix.one_mulVec]

private theorem periodInv_periodMap (Q : Matrix (Fin g) (Fin g) ℂ)
    (hQ : IsUnit (Q.map Complex.im).det) (p : (Fin g → ℝ) × (Fin g → ℝ)) :
    periodInv Q (periodMap Q p) = p := by
  have him : (fun i => (periodMap Q p i).im) = (Q.map Complex.im).mulVec p.2 := by
    funext i
    simp [periodMap, mulVec_ofReal_im]
  have hre : (fun i => (periodMap Q p i).re) = p.1 + (Q.map Complex.re).mulVec p.2 := by
    funext i
    simp [periodMap, mulVec_ofReal_re]
  have hm : (Q.map Complex.im)⁻¹.mulVec ((Q.map Complex.im).mulVec p.2) = p.2 := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hQ, Matrix.one_mulVec]
  simp only [periodInv, him, hre, hm, add_sub_cancel_right]

end Linear

/-- The real-linear isomorphism `(n, m) ↦ n + Q m`. -/
def realPeriodEquiv {g : ℕ} (Q : Matrix (Fin g) (Fin g) ℂ)
    (hQ : IsUnit (Q.map Complex.im).det) :
    ((Fin g → ℝ) × (Fin g → ℝ)) ≃L[ℝ] (Fin g → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { periodMap Q with
      invFun := periodInv Q
      left_inv := periodInv_periodMap Q hQ
      right_inv := periodMap_periodInv Q hQ }

/-- The isomorphism and its inverse in coordinates. -/
theorem realPeriodEquiv_formula {g : ℕ} (Q : Matrix (Fin g) (Fin g) ℂ)
    (hQ : IsUnit (Q.map Complex.im).det) (n m : Fin g → ℝ) (v : Fin g → ℂ) :
    realPeriodEquiv Q hQ (n,m)=(fun i => (n i:ℂ)) + Q.mulVec (fun i => (m i:ℂ)) ∧
    (realPeriodEquiv Q hQ).symm v =
      ((fun i => (v i).re) - (Q.map Complex.re).mulVec
        ((Q.map Complex.im)⁻¹.mulVec (fun i => (v i).im)),
       (Q.map Complex.im)⁻¹.mulVec (fun i => (v i).im)) :=
  ⟨rfl, rfl⟩

/-- The integral periods `ℤ^g + Q ℤ^g`. -/
def periodLattice {g : ℕ} (Q : Matrix (Fin g) (Fin g) ℂ) : Submodule ℤ (Fin g → ℂ) where
  carrier := {v | ∃ n m : Fin g → ℤ,
    v=(fun i => (n i:ℂ))+Q.mulVec (fun i => (m i:ℂ))}
  zero_mem' := ⟨0, 0, by funext i; simp [Matrix.mulVec, dotProduct]⟩
  add_mem' := by
    rintro _ _ ⟨n, m, rfl⟩ ⟨n', m', rfl⟩
    refine ⟨n + n', m + m', ?_⟩
    rw [show (fun i => ((m + m') i : ℂ)) = (fun i => (m i : ℂ)) + (fun i => (m' i : ℂ))
      from funext fun i => by simp, Matrix.mulVec_add]
    funext i
    simp only [Pi.add_apply, Int.cast_add]
    ring
  smul_mem' := by
    rintro c _ ⟨n, m, rfl⟩
    refine ⟨c • n, c • m, ?_⟩
    rw [show (fun i => ((c • m) i : ℂ)) = (c : ℂ) • (fun i => (m i : ℂ))
      from funext fun i => by simp, Matrix.mulVec_smul]
    funext i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, zsmul_eq_mul, Int.cast_mul]
    ring

private theorem realPeriodEquiv_int {g : ℕ} (Q : Matrix (Fin g) (Fin g) ℂ)
    (hQ : IsUnit (Q.map Complex.im).det) (n m : Fin g → ℤ) :
    realPeriodEquiv Q hQ (fun i => (n i : ℝ), fun i => (m i : ℝ)) =
      (fun i => (n i:ℂ))+Q.mulVec (fun i => (m i:ℂ)) := by
  rw [(realPeriodEquiv_formula Q hQ _ _ 0).1]
  simp

/-- Integral real periods form a discrete full lattice with compact quotient and unit-cube
representatives. -/
theorem periodLattice_full {g : ℕ} (Q : Matrix (Fin g) (Fin g) ℂ)
    (hQ : IsUnit (Q.map Complex.im).det) :
    ∃ hd : DiscreteTopology (periodLattice Q),
    letI := hd
    IsZLattice ℝ (periodLattice Q) ∧
    CompactSpace ((Fin g → ℂ) ⧸ periodLattice Q) ∧
    ∀ v : Fin g → ℂ, ∃ n m : Fin g → ℝ,
      (∀ i, n i ∈ Set.Icc 0 1 ∧ m i ∈ Set.Icc 0 1) ∧
      (periodLattice Q).mkQ (realPeriodEquiv Q hQ (n,m))=(periodLattice Q).mkQ v := by
  set e := realPeriodEquiv Q hQ
  -- unit-cube representatives
  have hfund : ∀ v : Fin g → ℂ, ∃ n m : Fin g → ℝ,
      (∀ i, n i ∈ Set.Icc 0 1 ∧ m i ∈ Set.Icc 0 1) ∧
      (periodLattice Q).mkQ (e (n,m))=(periodLattice Q).mkQ v := by
    intro v
    set x := (e.symm v).1
    set y := (e.symm v).2
    refine ⟨fun i => Int.fract (x i), fun i => Int.fract (y i), fun i =>
      ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩, ?_⟩
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    refine ⟨fun i => -⌊x i⌋, fun i => -⌊y i⌋, ?_⟩
    have hv : v = e (x, y) := (e.apply_symm_apply v).symm
    rw [hv, ← map_sub, Prod.mk_sub_mk]
    have h1 : (fun i => Int.fract (x i)) - x = fun i => ((-⌊x i⌋ : ℤ) : ℝ) := by
      funext i; simp only [Pi.sub_apply, Int.fract, Int.cast_neg]; ring
    have h2 : (fun i => Int.fract (y i)) - y = fun i => ((-⌊y i⌋ : ℤ) : ℝ) := by
      funext i; simp only [Pi.sub_apply, Int.fract, Int.cast_neg]; ring
    rw [h1, h2, realPeriodEquiv_int]
  -- compactness of the quotient
  have hcomp : CompactSpace ((Fin g → ℂ) ⧸ periodLattice Q) := by
    let K : Set ((Fin g → ℝ) × (Fin g → ℝ)) := Set.pi Set.univ (fun _ => Set.Icc 0 1) ×ˢ
      Set.pi Set.univ (fun _ => Set.Icc 0 1)
    have hK : IsCompact K := (isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_Icc)
    have hcont : Continuous (fun p => (periodLattice Q).mkQ (e p)) :=
      continuous_quot_mk.comp e.continuous
    refine ⟨?_⟩
    have hsurj : (fun p => (periodLattice Q).mkQ (e p)) '' K = Set.univ := by
      refine Set.eq_univ_of_forall fun z => ?_
      obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ z
      obtain ⟨n, m, hnm, he⟩ := hfund v
      exact ⟨(n, m), ⟨fun i _ => (hnm i).1, fun i _ => (hnm i).2⟩, he⟩
    rw [← hsurj]
    exact hK.image hcont
  -- the lattice is the integral span of a real basis
  let b := ((Pi.basisFun ℝ (Fin g)).prod (Pi.basisFun ℝ (Fin g))).map e.toLinearEquiv
  have hL : periodLattice Q = Submodule.span ℤ (Set.range b) := by
    ext v
    rw [b.mem_span_iff_repr_mem ℤ]
    simp only [b, Module.Basis.map_repr, LinearEquiv.trans_apply]
    constructor
    · rintro ⟨n, m, rfl⟩ k
      rw [← realPeriodEquiv_int]
      change ((Pi.basisFun ℝ (Fin g)).prod (Pi.basisFun ℝ (Fin g))).repr
        (e.symm (e _)) k ∈ _
      rw [ContinuousLinearEquiv.symm_apply_apply]
      rcases k with k | k <;> simp
    · intro h
      have hx (i : Fin g) : ∃ a : ℤ, (a : ℝ) = (e.symm v).1 i := by
        obtain ⟨a, ha⟩ := h (Sum.inl i)
        exact ⟨a, by simpa using ha⟩
      have hy (i : Fin g) : ∃ a : ℤ, (a : ℝ) = (e.symm v).2 i := by
        obtain ⟨a, ha⟩ := h (Sum.inr i)
        exact ⟨a, by simpa using ha⟩
      choose n hn using hx
      choose m hm using hy
      refine ⟨n, m, ?_⟩
      rw [← realPeriodEquiv_int Q hQ]
      have : ((fun i => (n i : ℝ)), (fun i => (m i : ℝ))) = e.symm v :=
        Prod.ext (funext hn) (funext hm)
      rw [this, ContinuousLinearEquiv.apply_symm_apply]
  rw [hL] at hfund hcomp ⊢
  exact ⟨inferInstance, inferInstance, hcomp, hfund⟩
end ComplexGeometry.CuspFilling
end
