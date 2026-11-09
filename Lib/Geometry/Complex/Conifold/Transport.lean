/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.Conifold.LocalModel
import Lib.LinearAlgebra.TensorProduct.RightComplexification

/-!
# Transport of the conifold data

Over a field of characteristic not two every `2 × 2` matrix is uniquely
`a I + b D + c F + d FD` with `D = diag(1,-1)` and `F` the exchange, namely
`[[a+b, c-d], [c+d, a-b]]`, and its determinant is `a² - b² - c² + d²`.
-/

noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Matrix TensorProduct Matrix.Norms.Frobenius
universe u v w t

namespace ComplexGeometry.Conifold

/-- The matrix with coordinates `(a, b, c, d)` in the basis `I, D, F, FD`. -/
def idDiagonalExchange (k : Type u) [Field k] (a b c d : k) : Matrix (Fin 2) (Fin 2) k :=
  !![a+b,c-d;c+d,a-b]

theorem idDiagonalExchange_expansion (k : Type u) [Field k] (a b c d : k) :
    idDiagonalExchange k a b c d =
      a • (1 : Matrix (Fin 2) (Fin 2) k) + b • !![1,0;0,-1] +
      c • !![0,1;1,0] + d • (!![0,1;1,0] * !![1,0;0,-1]) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [idDiagonalExchange] <;> ring

theorem idDiagonalExchange_coordinates (k : Type u) [Field k] (h2 : (2:k) ≠ 0)
    (A : Matrix (Fin 2) (Fin 2) k) :
    idDiagonalExchange k ((A 0 0+A 1 1)/2) ((A 0 0-A 1 1)/2)
      ((A 0 1+A 1 0)/2) ((A 1 0-A 0 1)/2)=A ∧
    ∀ a b c d : k, idDiagonalExchange k a b c d=A →
      a=(A 0 0+A 1 1)/2 ∧ b=(A 0 0-A 1 1)/2 ∧
      c=(A 0 1+A 1 0)/2 ∧ d=(A 1 0-A 0 1)/2 := by
  refine ⟨?_, fun a b c d h => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [idDiagonalExchange] <;> field_simp <;> ring
  · subst h
    simp only [idDiagonalExchange, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem det_idDiagonalExchange (k : Type u) [Field k] (a b c d : k) :
    (idDiagonalExchange k a b c d).det = a^2-b^2-c^2+d^2 := by
  rw [idDiagonalExchange, Matrix.det_fin_two_of]; ring

theorem endomorphism_idDiagonalExchange
    (k : Type u) [Field k] (h2 : (2:k) ≠ 0)
    (S : Type v) [AddCommGroup S] [Module k S] (e : Module.Basis (Fin 2) k S)
    (A : Module.End k S) :
    ∃! q : Fin 4 → k, LinearMap.toMatrix e e A = idDiagonalExchange k (q 0) (q 1) (q 2) (q 3) := by
  set M := LinearMap.toMatrix e e A
  have hc := idDiagonalExchange_coordinates k h2 M
  refine ⟨![(M 0 0+M 1 1)/2, (M 0 0-M 1 1)/2, (M 0 1+M 1 0)/2, (M 1 0-M 0 1)/2], hc.1.symm, fun q hq => ?_⟩
  obtain ⟨h0, h1, h2', h3⟩ := hc.2 _ _ _ _ hq.symm
  funext i
  fin_cases i <;> simp [h0, h1, h2', h3]

/-- The lattice automorphism sending the standard basis to `(0,0,1), (1,0,1), (0,1,1)`. -/
def horizontalRayEquiv : (Fin 3 → ℤ) ≃ₗ[ℤ] (Fin 3 → ℤ) where
  toFun v := ![v 1, v 2, v 0 + v 1 + v 2]
  invFun w := ![w 2 - w 0 - w 1, w 0, w 1]
  map_add' v w := by funext i; fin_cases i <;> simp; ring
  map_smul' m v := by funext i; fin_cases i <;> simp; ring
  left_inv v := by funext i; fin_cases i <;> simp; ring
  right_inv w := by funext i; fin_cases i <;> simp; ring

/-- The ray basis `(0,0,1), (1,0,1), (0,1,1)` of the horizontal cone. -/
def horizontalRayBasis : Module.Basis (Fin 3) ℤ (Fin 3 → ℤ) := (Pi.basisFun ℤ (Fin 3)).map horizontalRayEquiv

theorem horizontalRayBasis_values : horizontalRayBasis 0 = ![0,0,1] ∧ horizontalRayBasis 1 = ![1,0,1] ∧
    horizontalRayBasis 2 = ![0,1,1] := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · funext i; fin_cases i <;> simp [horizontalRayBasis, horizontalRayEquiv]

/-- Scaling a character by a torus element. -/
def scaleCharacter {n : ℕ} (σ : SmoothCone n) (d : Fin n → ℂˣ) (p : σ.characterPoint) : σ.characterPoint where
  toFun m := p m * ∏ j, (d j : ℂ) ^ m.toAdd.val j
  map_one' := by simp
  map_mul' a b := by
    rw [map_mul]
    have : ∏ j, (d j : ℂ) ^ (a * b).toAdd.val j = (∏ j, (d j : ℂ) ^ a.toAdd.val j) * ∏ j, (d j : ℂ) ^ b.toAdd.val j := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [toAdd_mul, AddSubmonoid.coe_add, Pi.add_apply, zpow_add₀ (Units.ne_zero _)]
    rw [this]; ring

theorem horizontalCharacterAction (σ : SmoothCone 3) (hσ : σ.realCone = (fullCone horizontalRayBasis).realCone)
    (d₁ d₂ : ℂˣ) (x : Fin 3 → ℂ) :
    (firstCharacterChart σ horizontalRayBasis hσ).symm
      (scaleCharacter σ ![d₁,d₂,1] (firstCharacterChart σ horizontalRayBasis hσ x)) =
      ![((d₁:ℂ)*(d₂:ℂ))⁻¹*x 0,(d₁:ℂ)*x 1,(d₂:ℂ)*x 2] := by
  rw [Homeomorph.symm_apply_eq]
  obtain ⟨h0, h1, h2⟩ := horizontalRayBasis_values
  refine MonoidHom.ext fun m => ?_
  obtain ⟨m, rfl⟩ : ∃ a : σ.characterMonoid, Multiplicative.ofAdd a = m := ⟨m.toAdd, rfl⟩
  have hd₁ : (d₁ : ℂ) ≠ 0 := Units.ne_zero _
  have hd₂ : (d₂ : ℂ) ≠ 0 := Units.ne_zero _
  show (firstCharacterChart σ horizontalRayBasis hσ x) (Multiplicative.ofAdd m) *
      ∏ j, ((![d₁,d₂,1] : Fin 3 → ℂˣ) j : ℂ) ^ m.val j =
    (firstCharacterChart σ horizontalRayBasis hσ ![((d₁:ℂ)*(d₂:ℂ))⁻¹*x 0,(d₁:ℂ)*x 1,(d₂:ℂ)*x 2]) (Multiplicative.ofAdd m)
  rw [(firstCharacterChart_spec σ horizontalRayBasis hσ).2, (firstCharacterChart_spec σ horizontalRayBasis hσ).2,
    Fin.prod_univ_three, Fin.prod_univ_three, Fin.prod_univ_three, h0, h1, h2]
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Units.val_one, one_zpow, mul_zero, mul_one, zero_add, add_zero]
  rw [mul_zpow, mul_zpow, mul_zpow, inv_zpow', zpow_neg, zpow_add₀ hd₁, zpow_add₀ hd₂, mul_zpow]
  field_simp

set_option linter.unusedVariables false in
theorem unitFrame_formula (x : Fin 3 → ℂ) (d₁ d₂ : ℂ) (h₁ : d₁ ≠ 0) (h₂ : d₂ ≠ 0) :
    columnMatrix₀ ![(d₁*d₂)⁻¹*x 0,d₁*x 1,d₂*x 2] =
      !![1,0;0,(d₁*d₂)⁻¹] * columnMatrix₀ x * !![d₁,0;0,d₂] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [columnMatrix₀, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The real extension of a lattice automorphism. -/
def latticeRealExtension {n : ℕ} (e : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ)) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ j, (e (Pi.single j 1) i : ℝ)*x j

/-- The pulled-back character `m ∘ e`. -/
def characterPullback {n : ℕ} (e : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ)) (m : Fin n → ℤ) : Fin n → ℤ :=
  fun j => dotProduct m (e (Pi.single j 1))

theorem dotProduct_characterPullback {n : ℕ} (e : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ)) (m v : Fin n → ℤ) :
    dotProduct (characterPullback e m) v = dotProduct m (e v) := by
  have hv : v = ∑ j, v j • (Pi.single j 1 : Fin n → ℤ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  rw [map_sum, dotProduct_sum]
  simp only [map_zsmul, dotProduct_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem characterPullback_add {n : ℕ} (e : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ)) (a b : Fin n → ℤ) :
    characterPullback e (a + b) = characterPullback e a + characterPullback e b := by
  funext j; simp [characterPullback, add_dotProduct]

theorem characterPullback_zero {n : ℕ} (e : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ)) : characterPullback e 0 = 0 := by
  funext j; simp [characterPullback]

theorem latticeRealExtension_int {n : ℕ} (e : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ)) (v : Fin n → ℤ) :
    latticeRealExtension e (fun j => (v j : ℝ)) = fun i => (e v i : ℝ) := by
  funext i
  have hv : v = ∑ j, v j • (Pi.single j 1 : Fin n → ℤ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  simp only [latticeRealExtension, map_sum, Finset.sum_apply, Int.cast_sum, map_zsmul, Pi.smul_apply, smul_eq_mul,
    Int.cast_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem latticeRealExtension_symm {n : ℕ} (e : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ)) (x : Fin n → ℝ) :
    latticeRealExtension e.symm (latticeRealExtension e x) = x := by
  funext i
  simp only [latticeRealExtension, Finset.mul_sum]
  rw [Finset.sum_comm]
  have key : ∀ j, ∑ k, (e.symm (Pi.single k 1) i : ℝ) * ((e (Pi.single j 1) k : ℝ) * x j) =
      (e.symm (e (Pi.single j 1)) i : ℝ) * x j := by
    intro j
    have := congrFun (latticeRealExtension_int e.symm (e (Pi.single j 1))) i
    simp only [latticeRealExtension] at this
    rw [← this, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [key, LinearEquiv.symm_apply_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Ne.symm hj]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem realCone_basis {n : ℕ} (σ : SmoothCone n) (i : Fin n) (hi : i.val < σ.dimension) :
    (fun j => (σ.basis i j : ℝ)) ∈ σ.realCone := by
  refine ⟨Pi.single i 1, fun k => ?_, fun k hk => ?_, ?_⟩
  · by_cases h : k = i
    · subst h; simp
    · simp [h]
  · have : k ≠ i := fun h => by subst h; omega
    simp [this]
  · funext j
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ i) h

theorem realCone_dot_nonneg {n : ℕ} (σ : SmoothCone n) (m : σ.characterMonoid) (v : Fin n → ℝ)
    (hv : v ∈ σ.realCone) : 0 ≤ dotProduct (fun j => (m.val j : ℝ)) v := by
  obtain ⟨t, ht, ht0, rfl⟩ := hv
  rw [dotProduct_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [dotProduct_smul, smul_eq_mul]
  by_cases hi : σ.dimension ≤ i.val
  · rw [ht0 i hi, zero_mul]
  · refine mul_nonneg (ht i) ?_
    have := m.property i (not_le.1 hi)
    have h : dotProduct (fun j => (m.val j : ℝ)) (fun j => (σ.basis i j : ℝ)) = ((dotProduct m.val (σ.basis i) : ℤ) : ℝ) := by
      simp [dotProduct]
    rw [h]; exact_mod_cast this

theorem characterPullback_mem {n : ℕ} (σ τ : SmoothCone n) (e : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ))
    (h : τ.realCone = latticeRealExtension e '' σ.realCone) (m : τ.characterMonoid) :
    characterPullback e m.val ∈ σ.characterMonoid := by
  intro i hi
  rw [dotProduct_characterPullback]
  have hv : (fun j => (e (σ.basis i) j : ℝ)) ∈ τ.realCone := by
    rw [h, ← latticeRealExtension_int]
    exact ⟨_, realCone_basis σ i hi, rfl⟩
  have := realCone_dot_nonneg τ m _ hv
  have h2 : dotProduct (fun j => (m.val j : ℝ)) (fun j => (e (σ.basis i) j : ℝ)) =
      ((dotProduct m.val (e (σ.basis i)) : ℤ) : ℝ) := by simp [dotProduct]
  rw [h2] at this; exact_mod_cast this

theorem characterPullback_symm_mem {n : ℕ} (σ τ : SmoothCone n) (e : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ))
    (h : τ.realCone = latticeRealExtension e '' σ.realCone) (m : σ.characterMonoid) :
    characterPullback e.symm m.val ∈ τ.characterMonoid := by
  intro i hi
  rw [dotProduct_characterPullback]
  have hv : (fun j => (e.symm (τ.basis i) j : ℝ)) ∈ σ.realCone := by
    have hb := realCone_basis τ i hi
    rw [h] at hb
    obtain ⟨v, hv, hve⟩ := hb
    rw [← latticeRealExtension_int, ← hve, latticeRealExtension_symm]
    exact hv
  have := realCone_dot_nonneg σ m _ hv
  have h2 : dotProduct (fun j => (m.val j : ℝ)) (fun j => (e.symm (τ.basis i) j : ℝ)) =
      ((dotProduct m.val (e.symm (τ.basis i)) : ℤ) : ℝ) := by simp [dotProduct]
  rw [h2] at this; exact_mod_cast this

/-- The character point translated by a lattice automorphism carrying one cone to the other. -/
def characterTranslation {n : ℕ} (σ τ : SmoothCone n) (e : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ))
    (h : τ.realCone = latticeRealExtension e '' σ.realCone) (p : σ.characterPoint) : τ.characterPoint where
  toFun m := p (Multiplicative.ofAdd ⟨characterPullback e m.toAdd.val,characterPullback_mem σ τ e h m.toAdd⟩)
  map_one' := by
    rw [← map_one p]
    congr 1
    exact Subtype.ext (characterPullback_zero e)
  map_mul' a b := by
    rw [← map_mul p]
    congr 1
    exact Subtype.ext (characterPullback_add e _ _)

theorem characterPullback_symm {n : ℕ} (e : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ)) (m : Fin n → ℤ) :
    characterPullback e (characterPullback e.symm m) = m := by
  funext j
  rw [characterPullback, dotProduct_characterPullback, LinearEquiv.symm_apply_apply]
  simp

theorem characterTranslation_value {n : ℕ} (σ τ : SmoothCone n) (e : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ))
    (h : τ.realCone = latticeRealExtension e '' σ.realCone) (p : σ.characterPoint) (m : σ.characterMonoid) :
    characterTranslation σ τ e h p (Multiplicative.ofAdd ⟨characterPullback e.symm m.val,
      characterPullback_symm_mem σ τ e h m⟩) = p (Multiplicative.ofAdd m) := by
  show p (Multiplicative.ofAdd ⟨characterPullback e (characterPullback e.symm m.val), _⟩) = _
  congr 2
  exact Subtype.ext (characterPullback_symm e m.val)

theorem unitFrame_notIntegral :
    ¬ Surjective (fun v : Fin 2 → ℤ => (!![1,0;0,2] : Mat).mulVec (fun i => (v i : ℂ))) ∧
    IsUnit (!![1,0;0,2] : Mat) ∧
    (fun v : Fin 2 → ℂ => (!![1,0;0,2] : Mat).mulVec v) ''
      range (fun v : Fin 2 → ℤ => (fun i => (v i : ℂ))) ≠
      range (fun v : Fin 2 → ℤ => (fun i => (v i : ℂ))) := by
  have hno : ∀ v : Fin 2 → ℤ, (!![1,0;0,2] : Mat).mulVec (fun i => (v i : ℂ)) ≠ ![0,1] := by
    intro v hv
    have h1 := congrFun hv 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1
    have h2 : ((2 * v 1 : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by push_cast; exact h1
    have h3 := Int.cast_injective h2
    omega
  refine ⟨fun hs => ?_, ?_, fun he => ?_⟩
  · obtain ⟨v, hv⟩ := hs ![0,1]
    exact hno v hv
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]
    exact Ne.isUnit (by norm_num)
  · have hmem : (![0,1] : Fin 2 → ℂ) ∈ range (fun v : Fin 2 → ℤ => (fun i => (v i : ℂ))) :=
      ⟨![0,1], by funext i; fin_cases i <;> simp⟩
    rw [← he] at hmem
    obtain ⟨_, ⟨v, rfl⟩, hv⟩ := hmem
    exact hno v hv

theorem peripheralConjugation (k : ℤ) :
    ((!![1,k;0,1] : Matrix (Fin 2) (Fin 2) ℤ) * !![1,-1;0,1] * !![1,-k;0,1],
      (!![1,k;0,1] : Matrix (Fin 2) (Fin 2) ℤ) * !![0,-1;1,0] * !![1,-k;0,1]) =
    (!![1,-1;0,1], !![k,-1-k^2;1,-k]) := by
  refine Prod.ext ?_ ?_ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem peripheralFiniteGeneratorChanges (k : ℤ) (hk : k ≠ 0) :
    (!![k,-1-k^2;1,-k] : Matrix (Fin 2) (Fin 2) ℤ) ≠ !![0,-1;1,0] := by
  intro h
  have := congrFun (congrFun h 0) 0
  simp at this
  exact hk this

end ComplexGeometry.Conifold
