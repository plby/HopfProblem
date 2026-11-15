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

/-- The evaluation of `S ⊗ S^*` as endomorphisms. -/
def tensorEvaluation {S : Type u} [AddCommGroup S] [Module ℂ S] [Module.Free ℂ S] [Module.Finite ℂ S] :
    (S ⊗[ℂ] Module.Dual ℂ S) ≃ₗ[ℂ] Module.End ℂ S := RightComplexification.tensorEvaluation

theorem tensorEvaluation_value {S : Type u} [AddCommGroup S] [Module ℂ S] [Module.Free ℂ S] [Module.Finite ℂ S]
    (s v : S) (lam : Module.Dual ℂ S) : tensorEvaluation (s ⊗ₜ[ℂ] lam) v = lam v • s :=
  RightComplexification.tensorEvaluation_value s v lam

theorem tensorTransport_conjugation {S : Type u} [AddCommGroup S] [Module ℂ S] [Module.Free ℂ S] [Module.Finite ℂ S]
    (R : S ≃ₗ[ℂ] S) (s : S) (lam : Module.Dual ℂ S) :
    tensorEvaluation (R s ⊗ₜ[ℂ] (lam ∘ₗ R.symm.toLinearMap)) =
      R.toLinearMap ∘ₗ tensorEvaluation (s ⊗ₜ[ℂ] lam) ∘ₗ R.symm.toLinearMap := by
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, tensorEvaluation_value, map_smul]

theorem determinantConjugation (R : Matˣ) (A : Mat) :
    ((R : Mat) * A * (↑R⁻¹ : Mat)).det = A.det := by
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm, ← mul_assoc, ← Matrix.det_mul, Units.inv_mul, Matrix.det_one, one_mul]

/-- Conjugation of a matrix of the node by an automorphism of the plane. -/
def conjugateNode (R : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)) (A : Node) : Node :=
  ⟨LinearMap.toMatrix' R.toLinearMap * A.val * LinearMap.toMatrix' R.symm.toLinearMap,by
    show (LinearMap.toMatrix' R.toLinearMap * A.val * LinearMap.toMatrix' R.symm.toLinearMap).det = 0
    rw [Matrix.det_mul, Matrix.det_mul, A.property, mul_zero, zero_mul]⟩

theorem projectivization_map_submodule (R : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)) (l : Line) :
    (Projectivization.map R.toLinearMap R.injective l).submodule = l.submodule.map R.toLinearMap := by
  induction l using Projectivization.ind with
  | h v hv =>
    rw [Projectivization.map_mk, Projectivization.submodule_mk, Projectivization.submodule_mk,
      Submodule.map_span, Set.image_singleton]

theorem conjugateNode_range (R : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)) (A : Node) :
    LinearMap.range (Matrix.toLin' (conjugateNode R A).val) =
      (LinearMap.range (Matrix.toLin' A.val)).map R.toLinearMap := by
  show LinearMap.range (Matrix.toLin' (LinearMap.toMatrix' R.toLinearMap * A.val *
    LinearMap.toMatrix' R.symm.toLinearMap)) = _
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix',
    LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, LinearMap.range_comp]

/-- The transport of the column resolution by an automorphism of the plane. -/
def columnTransportFun (R : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)) (x : ColumnIncidence) : ColumnIncidence :=
  ⟨(conjugateNode R x.val.1, Projectivization.map R.toLinearMap R.injective x.val.2), by
    rw [conjugateNode_range, projectivization_map_submodule]
    exact Submodule.map_mono x.property⟩

/-- The point `(v uᵀ, [v])` of the column resolution. -/
def colPoint (v u : Fin 2 → ℂ) (hv : v ≠ 0) : ColumnIncidence :=
  ⟨(⟨Matrix.vecMulVec v u, by
      show (Matrix.vecMulVec v u).det = 0
      rw [Matrix.det_fin_two]; simp [Matrix.vecMulVec]; ring⟩, Projectivization.mk ℂ v hv), by
    refine (range_toLin'_le_iff _ _).2 fun j => ?_
    rw [Projectivization.submodule_mk]
    have : (Matrix.vecMulVec v u).col j = u j • v := by
      funext i; simp [Matrix.vecMulVec, Matrix.col, mul_comm]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)⟩

theorem colPoint_ext {v u : Fin 2 → ℂ} {hv : v ≠ 0} (x : ColumnIncidence)
    (hm : x.val.1.val = Matrix.vecMulVec v u) (hl : x.val.2 = Projectivization.mk ℂ v hv) : x = colPoint v u hv :=
  Subtype.ext (Prod.ext (Subtype.ext hm) hl)

theorem columnNorth_eq (y : Fin 3 → ℂ) :
    columnNorth y = colPoint ![1, y 0] ![y 1, y 2] (fun h => by simpa using congrFun h 0) := by
  refine colPoint_ext _ ?_ rfl
  ext i j
  fin_cases i <;> fin_cases j <;> simp [columnNorth, columnMatrix₀, Matrix.vecMulVec]

theorem columnSouth_eq (y : Fin 3 → ℂ) :
    columnSouth y = colPoint ![y 0, 1] ![y 1, y 2] (fun h => by simpa using congrFun h 1) := by
  refine colPoint_ext _ ?_ rfl
  ext i j
  fin_cases i <;> fin_cases j <;> simp [columnSouth, columnMatrix₁, Matrix.vecMulVec]

theorem colPoint_eq_north (v u : Fin 2 → ℂ) (hv : v ≠ 0) (h0 : v 0 ≠ 0) :
    colPoint v u hv = columnNorth ![v 1 / v 0, v 0 * u 0, v 0 * u 1] := by
  symm
  refine colPoint_ext _ ?_ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [columnNorth, columnMatrix₀, Matrix.vecMulVec] <;> field_simp
  · show Geometry.Toric.A2.projectiveSouth (v 1 / v 0) = _
    rw [Geometry.Toric.A2.projectiveSouth, Projectivization.mk_eq_mk_iff']
    refine ⟨(v 0)⁻¹, ?_⟩
    funext i
    fin_cases i <;> simp <;> field_simp

theorem colPoint_eq_south (v u : Fin 2 → ℂ) (hv : v ≠ 0) (h1 : v 1 ≠ 0) :
    colPoint v u hv = columnSouth ![v 0 / v 1, v 1 * u 0, v 1 * u 1] := by
  symm
  refine colPoint_ext _ ?_ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [columnSouth, columnMatrix₁, Matrix.vecMulVec] <;> field_simp
  · show Geometry.Toric.A2.projectiveNorth (v 0 / v 1) = _
    rw [Geometry.Toric.A2.projectiveNorth, Projectivization.mk_eq_mk_iff']
    refine ⟨(v 1)⁻¹, ?_⟩
    funext i
    fin_cases i <;> simp <;> field_simp

theorem transport_colPoint (R : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)) (v u : Fin 2 → ℂ) (hv : v ≠ 0) :
    columnTransportFun R (colPoint v u hv) =
      colPoint (R v) (Matrix.vecMul u (LinearMap.toMatrix' R.symm.toLinearMap)) ((map_ne_zero_iff _ R.injective).2 hv) := by
  refine colPoint_ext _ ?_ ?_
  · show LinearMap.toMatrix' R.toLinearMap * Matrix.vecMulVec v u * LinearMap.toMatrix' R.symm.toLinearMap = _
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, LinearMap.toMatrix'_mulVec]
    rfl
  · exact Projectivization.map_mk R.toLinearMap R.injective v hv

theorem colPoint_hol (v u : (Fin 3 → ℂ) → (Fin 2 → ℂ)) (hv : ∀ y, v y ≠ 0) (cv : ContDiff ℂ 1 v)
    (cu : ContDiff ℂ 1 u) :
    letI := columnAtlas.charts
    ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 (fun y => colPoint (v y) (u y) (hv y)) := by
  let := columnAtlas.charts
  have := columnAtlas.manifold
  have cv0 : Continuous fun y => v y 0 := (continuous_apply 0).comp cv.continuous
  have cv1 : Continuous fun y => v y 1 := (continuous_apply 1).comp cv.continuous
  have dv : ∀ i, ContDiff ℂ 1 fun y => v y i := fun i => (contDiff_apply ℂ ℂ i).comp cv
  have du : ∀ i, ContDiff ℂ 1 fun y => u y i := fun i => (contDiff_apply ℂ ℂ i).comp cu
  intro y
  by_cases h0 : v y 0 ≠ 0
  · let ψ : (Fin 3 → ℂ) → (Fin 3 → ℂ) := fun y' => ![v y' 1 / v y' 0, v y' 0 * u y' 0, v y' 0 * u y' 1]
    have hψ : ContDiffAt ℂ 1 ψ y := by
      refine contDiffAt_pi.2 fun i => ?_
      fin_cases i
      · exact ((dv 1).contDiffAt).div ((dv 0).contDiffAt) h0
      · exact ((dv 0).contDiffAt).mul ((du 0).contDiffAt)
      · exact ((dv 0).contDiffAt).mul ((du 1).contDiffAt)
    have hN : ContMDiffAt 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 (columnNorth ∘ ψ) y :=
      ((columnNorth_holomorphic : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 columnNorth) (ψ y)).comp y
        hψ.contMDiffAt
    refine hN.congr_of_eventuallyEq ?_
    filter_upwards [cv0.continuousAt.eventually_ne h0] with y' hy'
    exact colPoint_eq_north (v y') (u y') (hv y') hy'
  · have h1 : v y 1 ≠ 0 := by
      intro h1
      apply hv y
      funext i
      fin_cases i
      · exact not_not.1 h0
      · exact h1
    let ψ : (Fin 3 → ℂ) → (Fin 3 → ℂ) := fun y' => ![v y' 0 / v y' 1, v y' 1 * u y' 0, v y' 1 * u y' 1]
    have hψ : ContDiffAt ℂ 1 ψ y := by
      refine contDiffAt_pi.2 fun i => ?_
      fin_cases i
      · exact ((dv 0).contDiffAt).div ((dv 1).contDiffAt) h1
      · exact ((dv 1).contDiffAt).mul ((du 0).contDiffAt)
      · exact ((dv 1).contDiffAt).mul ((du 1).contDiffAt)
    have hS : ContMDiffAt 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 (columnSouth ∘ ψ) y :=
      ((columnSouth_holomorphic : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 columnSouth) (ψ y)).comp y
        hψ.contMDiffAt
    refine hS.congr_of_eventuallyEq ?_
    filter_upwards [cv1.continuousAt.eventually_ne h1] with y' hy'
    exact colPoint_eq_south (v y') (u y') (hv y') hy'

theorem columnTransportFun_hol (R : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)) :
    Hol columnAtlas.charts columnAtlas.charts (columnTransportFun R) := by
  let := columnAtlas.charts
  let := twoChartAtlas.charts
  have := columnAtlas.manifold
  have hRl : ContDiff ℂ 1 fun w : Fin 2 → ℂ => R w := R.toContinuousLinearEquiv.contDiff
  have hQ : ContDiff ℂ 1 fun w : Fin 2 → ℂ => Matrix.vecMul w (LinearMap.toMatrix' R.symm.toLinearMap) :=
    (Matrix.vecMulLinear (LinearMap.toMatrix' R.symm.toLinearMap)).toContinuousLinearMap.contDiff
  have h1 : ContDiff ℂ 1 fun y : Fin 3 → ℂ => (![y 1, y 2] : Fin 2 → ℂ) := by
    refine contDiff_pi.2 fun i => ?_
    fin_cases i
    · exact contDiff_apply ℂ ℂ 1
    · exact contDiff_apply ℂ ℂ 2
  have hN : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 (columnTransportFun R ∘ columnNorth) := by
    have e : columnTransportFun R ∘ columnNorth = fun y => colPoint (R ![1, y 0])
        (Matrix.vecMul ![y 1, y 2] (LinearMap.toMatrix' R.symm.toLinearMap))
        ((map_ne_zero_iff _ R.injective).2 fun h => by simpa using congrFun h 0) := by
      funext y; rw [Function.comp_apply, columnNorth_eq, transport_colPoint]
    rw [e]
    refine colPoint_hol _ _ _ (hRl.comp ?_) (hQ.comp h1)
    refine contDiff_pi.2 fun i => ?_
    fin_cases i
    · exact contDiff_const
    · exact contDiff_apply ℂ ℂ 0
  have hS : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 (columnTransportFun R ∘ columnSouth) := by
    have e : columnTransportFun R ∘ columnSouth = fun y => colPoint (R ![y 0, 1])
        (Matrix.vecMul ![y 1, y 2] (LinearMap.toMatrix' R.symm.toLinearMap))
        ((map_ne_zero_iff _ R.injective).2 fun h => by simpa using congrFun h 1) := by
      funext y; rw [Function.comp_apply, columnSouth_eq, transport_colPoint]
    rw [e]
    refine colPoint_hol _ _ _ (hRl.comp ?_) (hQ.comp h1)
    refine contDiff_pi.2 fun i => ?_
    fin_cases i
    · exact contDiff_apply ℂ ℂ 0
    · exact contDiff_const
  have hT : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 (columnTransportFun R ∘ columnHomeo) := by
    refine twoChart_holomorphic_of_charts _ _ ?_ ?_
    · have := incidenceComparison.property.2.1
      have e : columnTransportFun R ∘ columnHomeo ∘ chart₀ = columnTransportFun R ∘ columnNorth := by
        rw [← this]; rfl
      rw [← Function.comp_assoc] at e
      rw [e]; exact hN
    · have := incidenceComparison.property.2.2
      have e : columnTransportFun R ∘ columnHomeo ∘ chart₁ = columnTransportFun R ∘ columnSouth := by
        rw [← this]; rfl
      rw [← Function.comp_assoc] at e
      rw [e]; exact hS
  have h2 : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 columnHomeo.symm := columnHomeo_bihol.2
  have := hT.comp h2
  have e : (columnTransportFun R ∘ columnHomeo) ∘ columnHomeo.symm = columnTransportFun R := by
    funext x; simp
  rw [e] at this
  exact this

theorem toMatrix'_symm_mul (R : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)) :
    LinearMap.toMatrix' R.symm.toLinearMap * LinearMap.toMatrix' R.toLinearMap = 1 := by
  rw [← LinearMap.toMatrix'_comp, show R.symm.toLinearMap ∘ₗ R.toLinearMap = LinearMap.id from
    LinearMap.ext fun x => R.symm_apply_apply x, LinearMap.toMatrix'_id]

theorem columnTransportFun_symm (R : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)) (x : ColumnIncidence) :
    columnTransportFun R.symm (columnTransportFun R x) = x := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    show LinearMap.toMatrix' R.symm.toLinearMap * (LinearMap.toMatrix' R.toLinearMap * x.val.1.val *
      LinearMap.toMatrix' R.symm.toLinearMap) * LinearMap.toMatrix' R.symm.symm.toLinearMap = x.val.1.val
    rw [R.symm_symm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, toMatrix'_symm_mul, Matrix.one_mul, Matrix.mul_assoc,
      toMatrix'_symm_mul, Matrix.mul_one]
  · show Projectivization.map R.symm.toLinearMap R.symm.injective
      (Projectivization.map R.toLinearMap R.injective x.val.2) = x.val.2
    induction x.val.2 using Projectivization.ind with
    | h v hv =>
      rw [Projectivization.map_mk, Projectivization.map_mk]
      congr 1
      exact R.symm_apply_apply v

/-- Transport of the column resolution by an automorphism of the plane. -/
def columnTransport (R : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)) :
    {e : ColumnIncidence ≃ₜ ColumnIncidence // Bihol columnAtlas.charts columnAtlas.charts e ∧
      ∀ x, (e x).val = (conjugateNode R x.val.1,Projectivization.map R.toLinearMap R.injective x.val.2)} :=
  ⟨{ toFun := columnTransportFun R
     invFun := columnTransportFun R.symm
     left_inv := columnTransportFun_symm R
     right_inv := fun x => by
       have := columnTransportFun_symm R.symm x
       rwa [R.symm_symm] at this
     continuous_toFun := by let := columnAtlas.charts; exact (columnTransportFun_hol R).continuous
     continuous_invFun := by let := columnAtlas.charts; exact (columnTransportFun_hol R.symm).continuous },
    ⟨columnTransportFun_hol R, columnTransportFun_hol R.symm⟩, fun _ => rfl⟩

set_option linter.deprecated false in
/-- The contragredient action on row coordinates: `λ ↦ λ R⁻¹`. -/
def dualCoordinateEquiv (R : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)) : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) :=
  LinearEquiv.ofLinear (Matrix.toLin' (LinearMap.toMatrix' R.symm.toLinearMap).transpose)
    (Matrix.toLin' (LinearMap.toMatrix' R.toLinearMap).transpose)
    (by
      have h : LinearMap.toMatrix' R.toLinearMap * LinearMap.toMatrix' R.symm.toLinearMap = 1 := by
        have := toMatrix'_symm_mul R.symm; rwa [R.symm_symm] at this
      rw [← Matrix.toLin'_mul, ← Matrix.transpose_mul, h, Matrix.transpose_one, Matrix.toLin'_one])
    (by
      rw [← Matrix.toLin'_mul, ← Matrix.transpose_mul, toMatrix'_symm_mul, Matrix.transpose_one, Matrix.toLin'_one])

theorem dualCoordinateEquiv_value (R : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)) (lam : Fin 2 → ℂ) (j : Fin 2) :
    dualCoordinateEquiv R lam j = ∑ i, lam i * LinearMap.toMatrix' R.symm.toLinearMap i j := by
  show (Matrix.toLin' (LinearMap.toMatrix' R.symm.toLinearMap).transpose) lam j = _
  rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.transpose_apply, mul_comm]

theorem dualCoordinateEquiv_matrix (R : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)) :
    LinearMap.toMatrix' (dualCoordinateEquiv R).toLinearMap = (LinearMap.toMatrix' R.symm.toLinearMap).transpose ∧
    LinearMap.toMatrix' (dualCoordinateEquiv R).symm.toLinearMap = (LinearMap.toMatrix' R.toLinearMap).transpose := by
  constructor
  · show LinearMap.toMatrix' (Matrix.toLin' (LinearMap.toMatrix' R.symm.toLinearMap).transpose) = _
    rw [LinearMap.toMatrix'_toLin']
  · show LinearMap.toMatrix' (Matrix.toLin' (LinearMap.toMatrix' R.toLinearMap).transpose) = _
    rw [LinearMap.toMatrix'_toLin']

/-- Transport of the row resolution by an automorphism of the plane. -/
def rowTransport (R : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)) :
    {e : RowIncidence ≃ₜ RowIncidence // Bihol rowAtlas.charts rowAtlas.charts e ∧
      ∀ x, (e x).val = (conjugateNode R x.val.1,Projectivization.map (dualCoordinateEquiv R).toLinearMap
        (dualCoordinateEquiv R).injective x.val.2)} := by
  refine ⟨rowColumnHomeo.trans ((columnTransport (dualCoordinateEquiv R)).val.trans rowColumnHomeo.symm),
    Bihol.trans _ _ _ rowColumnHomeo_bihol (Bihol.trans _ _ _ (columnTransport (dualCoordinateEquiv R)).property.1
      (Bihol.symm _ _ rowColumnHomeo_bihol)), fun x => ?_⟩
  obtain ⟨hD1, hD2⟩ := dualCoordinateEquiv_matrix R
  refine Prod.ext (Subtype.ext ?_) rfl
  show (LinearMap.toMatrix' (dualCoordinateEquiv R).toLinearMap * x.val.1.val.transpose *
    LinearMap.toMatrix' (dualCoordinateEquiv R).symm.toLinearMap).transpose = _
  rw [hD1, hD2, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose,
    Matrix.transpose_transpose, ← Matrix.mul_assoc]
  rfl

/-- The matrix of homogeneous coordinates of a point of the quadric. -/
def projectiveQuadricRepresentative (q : projectiveQuadricSet) : Node :=
  ⟨!![q.val.rep 0,q.val.rep 1;q.val.rep 2,q.val.rep 3],by
    show Matrix.det !![q.val.rep 0,q.val.rep 1;q.val.rep 2,q.val.rep 3] = 0
    rw [Matrix.det_fin_two_of]; exact q.property⟩

theorem projectiveQuadricRepresentative_ne_zero (q : projectiveQuadricSet) :
    (projectiveQuadricRepresentative q).val ≠ 0 := by
  intro h
  apply q.val.rep_nonzero
  funext k
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  have h11 := congrFun (congrFun h 1) 1
  simp [projectiveQuadricRepresentative] at h00 h01 h10 h11
  fin_cases k
  exacts [h00, h01, h10, h11]

theorem conjugateNode_ne_zero (R : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)) (A : Node) (hA : A.val ≠ 0) :
    (conjugateNode R A).val ≠ 0 := by
  intro h
  apply hA
  have h' : LinearMap.toMatrix' R.symm.toLinearMap * (conjugateNode R A).val * LinearMap.toMatrix' R.toLinearMap =
      A.val := by
    show LinearMap.toMatrix' R.symm.toLinearMap * (LinearMap.toMatrix' R.toLinearMap * A.val *
      LinearMap.toMatrix' R.symm.toLinearMap) * LinearMap.toMatrix' R.toLinearMap = A.val
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, toMatrix'_symm_mul, Matrix.one_mul, Matrix.mul_assoc,
      toMatrix'_symm_mul, Matrix.mul_one]
  rw [← h', h, Matrix.mul_zero, Matrix.zero_mul]

/-- Conjugation acting on the quadric. -/
def projectiveConjugation (R : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)) (q : projectiveQuadricSet) : projectiveQuadricSet :=
  projectiveMatrix (conjugateNode R (projectiveQuadricRepresentative q))
    (conjugateNode_ne_zero R _ (projectiveQuadricRepresentative_ne_zero q))

theorem segreTransport (R : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)) (l η : Line) :
    segre (Projectivization.map R.toLinearMap R.injective l,
      Projectivization.map (dualCoordinateEquiv R).toLinearMap (dualCoordinateEquiv R).injective η) =
        projectiveConjugation R (segre (l,η)) := by
  induction l using Projectivization.ind with
  | h a ha =>
  induction η using Projectivization.ind with
  | h b hb =>
  apply Subtype.ext
  rw [Projectivization.map_mk, Projectivization.map_mk, segre_mk]
  obtain ⟨c, hc, hrep⟩ := Geometry.Toric.A2.rep_projMk (outerVec_ne_zero ha hb)
  have hq : (segre (Projectivization.mk ℂ a ha, Projectivization.mk ℂ b hb)).val.rep = c • outerVec a b := by
    rw [segre_mk]; exact hrep
  show _ = Projectivization.mk ℂ _ _
  rw [Projectivization.mk_eq_mk_iff']
  refine ⟨c⁻¹, ?_⟩
  have e1 : ∀ i, R a i = ∑ j, R (Pi.single j 1) i * a j := fun i => by
    have h := congrFun (LinearMap.toMatrix'_mulVec R.toLinearMap a) i
    simp only [Matrix.mulVec, dotProduct, LinearMap.toMatrix'_apply] at h
    exact h.symm
  have e2 : ∀ j, dualCoordinateEquiv R b j = ∑ i, b i * R.symm (Pi.single j 1) i := fun j => by
    rw [dualCoordinateEquiv_value]
    simp only [LinearMap.toMatrix'_apply]
    rfl
  funext k
  simp only [conjugateNode, projectiveQuadricRepresentative, hq]
  fin_cases k <;>
  · simp [outerVec, Matrix.mul_apply, Fin.sum_univ_two, e1, e2]
    field_simp

theorem lineProjector_mk_apply (x : Fin 2 → ℂ) (hx : x ≠ 0) (i j : Fin 2) :
    lineProjector (Projectivization.mk ℂ x hx) i j =
      x i * (starRingEnd ℂ) (x j) / (Geometry.Toric.A2.vecNormSq x : ℂ) := rfl

theorem no_fixedExchange_allLines (F : Mat) (hF : F*F=1) :
    ¬ ∀ l : Line, F * lineProjector l * F = 1-lineProjector l := by
  have _ := hF
  intro H
  have entry : ∀ (x : Fin 2 → ℂ) (hx : x ≠ 0) (i j : Fin 2),
      ∑ k, ∑ m, F i k * (x k * (starRingEnd ℂ) (x m) / (Geometry.Toric.A2.vecNormSq x : ℂ)) * F m j =
        (1 : Mat) i j - x i * (starRingEnd ℂ) (x j) / (Geometry.Toric.A2.vecNormSq x : ℂ) := by
    intro x hx i j
    have h := congrFun (congrFun (H (Projectivization.mk ℂ x hx)) i) j
    simp only [Matrix.mul_apply, Matrix.sub_apply, lineProjector_mk_apply, Finset.sum_mul] at h
    rw [← h, Finset.sum_comm]
  have n0 : Geometry.Toric.A2.vecNormSq (![1, 0] : Fin 2 → ℂ) = 1 := by
    simp [Geometry.Toric.A2.vecNormSq, Fin.sum_univ_two]
  have n1 : Geometry.Toric.A2.vecNormSq (![0, 1] : Fin 2 → ℂ) = 1 := by
    simp [Geometry.Toric.A2.vecNormSq, Fin.sum_univ_two]
  have n2 : Geometry.Toric.A2.vecNormSq (![1, 1] : Fin 2 → ℂ) = 2 := by
    simp [Geometry.Toric.A2.vecNormSq, Fin.sum_univ_two]; norm_num
  have n3 : Geometry.Toric.A2.vecNormSq (![1, Complex.I] : Fin 2 → ℂ) = 2 := by
    simp [Geometry.Toric.A2.vecNormSq, Fin.sum_univ_two]; norm_num
  have h0 : (![1, 0] : Fin 2 → ℂ) ≠ 0 := fun h => by simpa using congrFun h 0
  have h1 : (![0, 1] : Fin 2 → ℂ) ≠ 0 := fun h => by simpa using congrFun h 1
  have h2 : (![1, 1] : Fin 2 → ℂ) ≠ 0 := fun h => by simpa using congrFun h 0
  have h3 : (![1, Complex.I] : Fin 2 → ℂ) ≠ 0 := fun h => by simpa using congrFun h 0
  have ea := entry _ h0 0 0
  have ed := entry _ h1 1 1
  have eb := entry _ h2 0 1
  have ei := entry _ h3 0 1
  simp only [Fin.sum_univ_two, n0, n1, n2, n3] at ea ed eb ei
  simp at ea ed eb ei
  have ha : F 0 0 = 0 := by simpa using ea
  have hd : F 1 1 = 0 := by simpa using ed
  rw [ha, hd] at eb ei
  have hb : F 0 1 * F 0 1 = -1 := by linear_combination 2 * eb
  have : Complex.I = 0 := by linear_combination (-1 : ℂ) * ei + Complex.I / 2 * hb
  exact Complex.I_ne_zero this

theorem integralMatrixFamily_constant
    {X : Type u} [TopologicalSpace X] [PreconnectedSpace X]
    {m : Type v} [Fintype m] {n : Type w} [Fintype n]
    (f : X → Matrix m n ℤ) (hf : Continuous f) (x y : X) : f x=f y := by
  have h1 : DiscreteTopology (n → ℤ) := inferInstance
  have h2 : DiscreteTopology (m → n → ℤ) := @Pi.discreteTopology m (fun _ => n → ℤ) _ _ (fun _ => h1)
  exact @PreconnectedSpace.constant X _ (m → n → ℤ) _ h2 inferInstance f hf x y

theorem imaginaryLine_integralIntersection :
    ((Submodule.span ℂ {![1,Complex.I]} : Submodule ℂ (Fin 2 → ℂ)) : Set (Fin 2 → ℂ)) ∩
      range (fun v : Fin 2 → ℤ => (fun i => (v i : ℂ))) = {0} := by
  ext x
  simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_range, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, v, rfl⟩
    obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp hx
    have e0 := congrFun hz 0
    have e1 := congrFun hz 1
    simp at e0 e1
    have hv1 : ((v 1 : ℂ)).im = 0 := Complex.intCast_im _
    rw [← e1, e0] at hv1
    simp at hv1
    have hv0 : v 0 = 0 := by exact_mod_cast hv1
    have hz0 : z = 0 := by rw [e0, hv0]; simp
    funext i
    fin_cases i
    · simp [hv0]
    · simp [← e1, hz0]
  · rintro rfl
    exact ⟨Submodule.zero_mem _, 0, by funext i; simp⟩

/-- An involution of the plane as a linear automorphism. -/
def exchangeLinearEquiv (F : Module.End ℂ (Fin 2 → ℂ)) (hF : F*F=1) : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) :=
  { F with invFun := F, left_inv := fun x => LinearMap.congr_fun hF x, right_inv := fun x => LinearMap.congr_fun hF x }

/-- The involution of the column resolution induced by an involution of the plane. -/
def exchangeColumnInvolution (F : Module.End ℂ (Fin 2 → ℂ)) (hF : F*F=1) : ColumnIncidence ≃ₜ ColumnIncidence :=
  (columnTransport (exchangeLinearEquiv F hF)).val

theorem exchangeLinearEquiv_symm_matrix (F : Module.End ℂ (Fin 2 → ℂ)) (hF : F*F=1) :
    LinearMap.toMatrix' (exchangeLinearEquiv F hF).symm.toLinearMap = LinearMap.toMatrix' F :=
  congrArg LinearMap.toMatrix' (LinearMap.ext fun _ => rfl)

theorem exchangeLinearEquiv_matrix (F : Module.End ℂ (Fin 2 → ℂ)) (hF : F*F=1) :
    LinearMap.toMatrix' (exchangeLinearEquiv F hF).toLinearMap = LinearMap.toMatrix' F :=
  congrArg LinearMap.toMatrix' (LinearMap.ext fun _ => rfl)

theorem exchange_matrix_sq (F : Module.End ℂ (Fin 2 → ℂ)) (hF : F*F=1) :
    LinearMap.toMatrix' F * LinearMap.toMatrix' F = 1 := by
  rw [← LinearMap.toMatrix'_mul, hF, LinearMap.toMatrix'_one]

theorem exchangeColumnInvolution_val (F : Module.End ℂ (Fin 2 → ℂ)) (hF : F*F=1) (x : ColumnIncidence) :
    (exchangeColumnInvolution F hF x).val =
      (conjugateNode (exchangeLinearEquiv F hF) x.val.1,
        Projectivization.map (exchangeLinearEquiv F hF).toLinearMap (exchangeLinearEquiv F hF).injective x.val.2) :=
  (columnTransport (exchangeLinearEquiv F hF)).property.2 x

theorem exchangeColumnInvolution_spec (F : Module.End ℂ (Fin 2 → ℂ)) (hF : F*F=1) :
    Bihol columnAtlas.charts columnAtlas.charts (exchangeColumnInvolution F hF) ∧
    Involutive (exchangeColumnInvolution F hF) ∧
    ∀ x, (columnProjection (exchangeColumnInvolution F hF x)).val = LinearMap.toMatrix' F * (columnProjection x).val * LinearMap.toMatrix' F := by
  have hnode : ∀ x : ColumnIncidence, (columnProjection (exchangeColumnInvolution F hF x)).val =
      LinearMap.toMatrix' F * (columnProjection x).val * LinearMap.toMatrix' F := fun x => by
    show (exchangeColumnInvolution F hF x).val.1.val = _
    rw [exchangeColumnInvolution_val]
    show LinearMap.toMatrix' (exchangeLinearEquiv F hF).toLinearMap * x.val.1.val *
      LinearMap.toMatrix' (exchangeLinearEquiv F hF).symm.toLinearMap = _
    rw [exchangeLinearEquiv_matrix, exchangeLinearEquiv_symm_matrix]
    rfl
  refine ⟨(columnTransport (exchangeLinearEquiv F hF)).property.1, fun x => ?_, hnode⟩
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    show (columnProjection (exchangeColumnInvolution F hF (exchangeColumnInvolution F hF x))).val = x.val.1.val
    rw [hnode, hnode]
    show LinearMap.toMatrix' F * (LinearMap.toMatrix' F * x.val.1.val * LinearMap.toMatrix' F) *
      LinearMap.toMatrix' F = x.val.1.val
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, exchange_matrix_sq F hF, Matrix.one_mul, Matrix.mul_assoc,
      exchange_matrix_sq F hF, Matrix.mul_one]
  · rw [exchangeColumnInvolution_val, exchangeColumnInvolution_val]
    induction x.val.2 using Projectivization.ind with
    | h v hv =>
      rw [Projectivization.map_mk, Projectivization.map_mk]
      show Projectivization.mk ℂ ((exchangeLinearEquiv F hF) ((exchangeLinearEquiv F hF) v)) _ = _
      congr 1
      exact LinearMap.congr_fun hF v

theorem exchangeDoesNotExtendFlop (F : Module.End ℂ (Fin 2 → ℂ)) (hF : F*F=1) :
    ¬ ∃ f : ColumnIncidence → RowIncidence, Continuous f ∧
      (∀ x, rowProjection (f x) = columnProjection x) ∧
      ∀ x : columnPuncture, f x.val = (puncturedFlop x).val := by
  have _ := hF
  rintro ⟨f, hf, -, hext⟩
  have h0 : (![1, 0] : Fin 2 → ℂ) ≠ 0 := fun h => by simpa using congrFun h 0
  have h1 : (![0, 1] : Fin 2 → ℂ) ≠ 0 := fun h => by simpa using congrFun h 1
  let e0 : Line := Projectivization.mk ℂ ![1, 0] h0
  let e1 : Line := Projectivization.mk ℂ ![0, 1] h1
  have hcol : ∀ (M : Mat) (v : Fin 2 → ℂ) (hv : v ≠ 0), (∀ j, ∃ c : ℂ, c • v = M.col j) →
      LinearMap.range (Matrix.toLin' M) ≤ (Projectivization.mk ℂ v hv).submodule := fun M v hv h =>
    (range_toLin'_le_iff _ _).2 fun j => by
      rw [Projectivization.submodule_mk]
      exact Submodule.mem_span_singleton.2 (h j)
  -- two curves in the column resolution through the same point of the zero fibre
  let A : ℂ → Mat := fun t => !![t, 0; 0, 0]
  let B : ℂ → Mat := fun t => !![0, t; 0, 0]
  have hAdet : ∀ t, (A t).det = 0 := fun t => by simp [A, Matrix.det_fin_two_of]
  have hBdet : ∀ t, (B t).det = 0 := fun t => by simp [B, Matrix.det_fin_two_of]
  have hAinc : ∀ t, LinearMap.range (Matrix.toLin' (A t)) ≤ e0.submodule := fun t =>
    hcol _ _ h0 fun j => ⟨A t 0 j, by funext i; fin_cases j <;> fin_cases i <;> simp [A, Matrix.col]⟩
  have hBinc : ∀ t, LinearMap.range (Matrix.toLin' (B t)) ≤ e0.submodule := fun t =>
    hcol _ _ h0 fun j => ⟨B t 0 j, by funext i; fin_cases j <;> fin_cases i <;> simp [B, Matrix.col]⟩
  let γA : ℂ → ColumnIncidence := fun t => ⟨(⟨A t, hAdet t⟩, e0), hAinc t⟩
  let γB : ℂ → ColumnIncidence := fun t => ⟨(⟨B t, hBdet t⟩, e0), hBinc t⟩
  have cA : Continuous A := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [A] <;> first | exact continuous_id | exact continuous_const
  have cB : Continuous B := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [B] <;> first | exact continuous_id | exact continuous_const
  have cγA : Continuous γA := Continuous.subtype_mk ((Continuous.subtype_mk cA _).prodMk continuous_const) _
  have cγB : Continuous γB := Continuous.subtype_mk ((Continuous.subtype_mk cB _).prodMk continuous_const) _
  have hγ0 : γA 0 = γB 0 := rfl
  -- off the zero fibre the flop is determined by the rows
  have gA : ∀ t ≠ 0, (f (γA t)).val.2 = e0 := by
    intro t ht
    have hne : (A t) ≠ 0 := fun h => ht (by simpa [A] using congrFun (congrFun h 0) 0)
    rw [hext ⟨γA t, hne⟩]
    show lineOfMat (A t).transpose = e0
    refine lineOfMat_unique (by rw [Matrix.det_transpose]; exact hAdet t)
      (fun h => hne (by rw [← Matrix.transpose_transpose (A t), h, Matrix.transpose_zero])) ?_
    exact hcol _ _ h0 fun j => ⟨A t j 0, by funext i; fin_cases j <;> fin_cases i <;> simp [A, Matrix.col]⟩
  have gB : ∀ t ≠ 0, (f (γB t)).val.2 = e1 := by
    intro t ht
    have hne : (B t) ≠ 0 := fun h => ht (by simpa [B] using congrFun (congrFun h 0) 1)
    rw [hext ⟨γB t, hne⟩]
    show lineOfMat (B t).transpose = e1
    refine lineOfMat_unique (by rw [Matrix.det_transpose]; exact hBdet t)
      (fun h => hne (by rw [← Matrix.transpose_transpose (B t), h, Matrix.transpose_zero])) ?_
    exact hcol _ _ h1 fun j => ⟨B t j 1, by funext i; fin_cases j <;> fin_cases i <;> simp [B, Matrix.col]⟩
  have cL : Continuous fun p : RowIncidence => p.val.2 := continuous_snd.comp continuous_subtype_val
  have tA : Filter.Tendsto (fun t => (f (γA t)).val.2) (𝓝[≠] 0) (𝓝 ((f (γA 0)).val.2)) :=
    ((cL.comp (hf.comp cγA)).tendsto 0).mono_left nhdsWithin_le_nhds
  have tB : Filter.Tendsto (fun t => (f (γB t)).val.2) (𝓝[≠] 0) (𝓝 ((f (γB 0)).val.2)) :=
    ((cL.comp (hf.comp cγB)).tendsto 0).mono_left nhdsWithin_le_nhds
  have tA' : Filter.Tendsto (fun t => (f (γA t)).val.2) (𝓝[≠] 0) (𝓝 e0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => (gA t ht).symm)
  have tB' : Filter.Tendsto (fun t => (f (γB t)).val.2) (𝓝[≠] 0) (𝓝 e1) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => (gB t ht).symm)
  have L1 := tendsto_nhds_unique tA tA'
  have L2 := tendsto_nhds_unique tB tB'
  rw [hγ0, L2] at L1
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ h1 h0).1 L1
  have := congrFun ha 1
  simp at this

end ComplexGeometry.Conifold
