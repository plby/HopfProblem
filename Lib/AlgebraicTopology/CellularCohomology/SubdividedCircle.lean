/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Homology.BifunctorHomotopy
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The subdivided circle

Two cellular chain complexes of the circle: `C_m` with vertices `v_j` and edges `e_j`
(`j ∈ ℤ/m`), `∂ e_j = v_{j+1} - v_j`, and the one-vertex complex `C` with `∂ e = 0`. The
subdivision `J : C → C_m`, `J v = v₀`, `J e = Σ_j e_j`, and the retraction `K : C_m → C`,
`K v_j = v`, `K e_j = δ_{j, m-1} e`, satisfy `K J = 1` and `1 - J K = ∂ H + H ∂` for
`H v_j = Σ_{k<j} e_k`. Tensoring with a chain complex `E` preserves the homotopy.
-/

noncomputable section
universe u v w
open CategoryTheory
attribute [local instance] Classical.propDecidable
open scoped BigOperators Matrix
open HomologicalComplex
open scoped TensorProduct

namespace SubdividedCircleChains

/-- The cyclic successor `j ↦ j + 1` in `ℤ/m`. -/
def next {m : ℕ} (hm : 0 < m) (j : Fin m) : Fin m :=
  ⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩

theorem next_val {m : ℕ} (hm : 0 < m) (j : Fin m) :
    (next hm j).val = if j.val + 1 = m then 0 else j.val + 1 := by
  unfold next
  split_ifs with h
  · simp only [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

theorem next_bijective {m : ℕ} (hm : 0 < m) : Function.Bijective (next hm) := by
  refine Finite.injective_iff_bijective.mp fun a b h => ?_
  have h' := congrArg Fin.val h
  rw [next_val, next_val] at h'
  ext
  split_ifs at h' <;> omega

/-- The boundary `∂ e_j = v_{j+1} - v_j` on coordinates. -/
def boundaryMap (m : ℕ) (hm : 0 < m) : (Fin m → ℤ) →ₗ[ℤ] (Fin m → ℤ) :=
  Fintype.linearCombination ℤ (fun j => Pi.single (next hm j) 1 - Pi.single j 1)

theorem boundaryMap_single (m : ℕ) (hm : 0 < m) (j : Fin m) :
    boundaryMap m hm (Pi.single j 1) = Pi.single (next hm j) 1 - Pi.single j 1 := by
  rw [boundaryMap, Fintype.linearCombination_apply_single, one_smul]

/-- The chain groups of `C_m`. -/
def chainGroup (m : ℕ) : ℕ → ModuleCat.{0} ℤ
  | 0 => ModuleCat.of ℤ (Fin m → ℤ)
  | 1 => ModuleCat.of ℤ (Fin m → ℤ)
  | _ + 2 => ModuleCat.of ℤ PUnit

/-- The differentials of `C_m`. -/
def chainDiff (m : ℕ) (hm : 0 < m) : (n : ℕ) → chainGroup m (n + 1) ⟶ chainGroup m n
  | 0 => ModuleCat.ofHom (boundaryMap m hm)
  | _ + 1 => 0

/-- The cellular chain complex `C_m` of the circle subdivided into `m` edges. -/
def subdivided (m : ℕ) (hm : 0 < m) : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  ChainComplex.of (chainGroup m) (chainDiff m hm) (fun n => by
    cases n <;> exact Limits.zero_comp)

/-- The vertex coordinates. -/
def vertices (m : ℕ) (hm : 0 < m) : (Fin m → ℤ) ≃ₗ[ℤ] (subdivided m hm).X 0 :=
  LinearEquiv.refl ℤ (Fin m → ℤ)

/-- The edge coordinates. -/
def edges (m : ℕ) (hm : 0 < m) : (Fin m → ℤ) ≃ₗ[ℤ] (subdivided m hm).X 1 :=
  LinearEquiv.refl ℤ (Fin m → ℤ)

theorem above_one (m : ℕ) (hm : 0 < m) (n : ℕ) (hn : 1 < n) : Subsingleton ((subdivided m hm).X n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  exact (inferInstance : Subsingleton PUnit)

theorem subdivided_d_zero (m : ℕ) (hm : 0 < m) :
    (subdivided m hm).d 1 0 = ModuleCat.ofHom (boundaryMap m hm) :=
  ChainComplex.of_d (chainGroup m) (chainDiff m hm) 0

theorem subdivided_d_succ (m : ℕ) (hm : 0 < m) (i : ℕ) :
    (subdivided m hm).d (i + 1 + 1) (i + 1) = 0 :=
  ChainComplex.of_d (chainGroup m) (chainDiff m hm) (i + 1)

theorem boundary_edge (m : ℕ) (hm : 0 < m) (j : Fin m) :
    (subdivided m hm).d 1 0 (edges m hm (Pi.single j 1)) =
      vertices m hm (Pi.single ⟨(j.val+1)%m,Nat.mod_lt _ hm⟩ 1 - Pi.single j 1) := by
  rw [subdivided_d_zero]
  exact boundaryMap_single m hm j

/-- The homotopy operator `H v_j = Σ_{k<j} e_k` on coordinates. -/
def homotopyMap (m : ℕ) : (Fin m → ℤ) →ₗ[ℤ] (Fin m → ℤ) :=
  Fintype.linearCombination ℤ (fun j : Fin m => ∑ k : Fin m, if k.val < j.val then Pi.single k 1 else 0)

/-- The homotopy operator `H : (C_m)₀ → (C_m)₁`, `H v_j = Σ_{k<j} e_k`. -/
def H (m : ℕ) (hm : 0 < m) : (subdivided m hm).X 0 →ₗ[ℤ] (subdivided m hm).X 1 :=
  homotopyMap m

theorem homotopyMap_single (m : ℕ) (j : Fin m) :
    homotopyMap m (Pi.single j 1) = ∑ k : Fin m, if k.val < j.val then Pi.single k 1 else 0 := by
  rw [homotopyMap, Fintype.linearCombination_apply_single, one_smul]

theorem H_vertex (m : ℕ) (hm : 0 < m) (j : Fin m) :
    H m hm (vertices m hm (Pi.single j 1)) =
      ∑ k : Fin m, if k.val < j.val then edges m hm (Pi.single k 1) else 0 :=
  homotopyMap_single m j

/-- The chain groups of the one-vertex circle. -/
def oneGroup : ℕ → ModuleCat.{0} ℤ
  | 0 => ModuleCat.of ℤ ℤ
  | 1 => ModuleCat.of ℤ ℤ
  | _ + 2 => ModuleCat.of ℤ PUnit

/-- The one-vertex cellular chain complex of the circle: `ℤ v`, `ℤ e`, `∂ e = 0`. -/
def oneVertex : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  ChainComplex.of oneGroup (fun _ => 0) (fun _ => Limits.zero_comp)

/-- The vertex coordinate. -/
def vertex : ℤ ≃ₗ[ℤ] oneVertex.X 0 :=
  LinearEquiv.refl ℤ ℤ

/-- The edge coordinate. -/
def edge : ℤ ≃ₗ[ℤ] oneVertex.X 1 :=
  LinearEquiv.refl ℤ ℤ

theorem oneVertex_d (i j : ℕ) : oneVertex.d i j = 0 := by
  by_cases h : j + 1 = i
  · subst h
    exact ChainComplex.of_d oneGroup (fun _ => 0) j
  · exact oneVertex.shape i j (by simpa [ComplexShape.down_Rel] using h)

theorem oneVertex_above (n : ℕ) (hn : 1 < n) : Subsingleton (oneVertex.X n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  exact (inferInstance : Subsingleton PUnit)

/-! ### The subdivision and the retraction -/

theorem sum_single_next (m : ℕ) (hm : 0 < m) :
    ∑ j : Fin m, (Pi.single (next hm j) (1 : ℤ) : Fin m → ℤ) = ∑ j : Fin m, Pi.single j 1 :=
  Function.Bijective.sum_comp (next_bijective hm) (fun j => (Pi.single j (1 : ℤ) : Fin m → ℤ))

/-- The components of `J`. -/
def subdivisionMap (m : ℕ) (hm : 0 < m) : (n : ℕ) → oneVertex.X n ⟶ (subdivided m hm).X n
  | 0 => ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (Fin m → ℤ) (Pi.single ⟨0, hm⟩ 1))
  | 1 => ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (Fin m → ℤ) (∑ j, Pi.single j 1))
  | _ + 2 => 0

/-- The subdivision `J : C → C_m`, `J v = v₀`, `J e = Σ_j e_j`. -/
def J (m : ℕ) (hm : 0 < m) : oneVertex ⟶ subdivided m hm :=
  ChainComplex.ofHom (subdivisionMap m hm) (fun i => by
    rcases i with _ | i
    · show subdivisionMap m hm 1 ≫ (subdivided m hm).d 1 0 = oneVertex.d 1 0 ≫ subdivisionMap m hm 0
      rw [subdivided_d_zero, oneVertex_d, Limits.zero_comp]
      apply ModuleCat.hom_ext
      apply LinearMap.ext_ring
      change boundaryMap m hm (LinearMap.toSpanSingleton ℤ (Fin m → ℤ) (∑ j, Pi.single j 1) 1) = 0
      rw [LinearMap.toSpanSingleton_apply, one_smul, map_sum]
      simp only [boundaryMap_single]
      rw [Finset.sum_sub_distrib, sum_single_next, sub_self]
    · rw [subdivided_d_succ, oneVertex_d, Limits.comp_zero, Limits.zero_comp])

theorem J_vertex (m : ℕ) (hm : 0 < m) :
    (J m hm).f 0 (vertex 1) = vertices m hm (Pi.single ⟨0,hm⟩ 1) := by
  change LinearMap.toSpanSingleton ℤ (Fin m → ℤ) (Pi.single ⟨0, hm⟩ 1) 1 = _
  rw [LinearMap.toSpanSingleton_apply, one_smul]
  rfl

theorem J_edge (m : ℕ) (hm : 0 < m) : (J m hm).f 1 (edge 1) = ∑ j, edges m hm (Pi.single j 1) := by
  change LinearMap.toSpanSingleton ℤ (Fin m → ℤ) (∑ j, Pi.single j 1) 1 = _
  rw [LinearMap.toSpanSingleton_apply, one_smul]
  rfl

/-- The vertex part of `K`. -/
def retractionVertex (m : ℕ) : (Fin m → ℤ) →ₗ[ℤ] ℤ :=
  Fintype.linearCombination ℤ (fun _ : Fin m => (1 : ℤ))

/-- The edge part of `K`. -/
def retractionEdge (m : ℕ) : (Fin m → ℤ) →ₗ[ℤ] ℤ :=
  Fintype.linearCombination ℤ (fun j : Fin m => if j.val + 1 = m then (1 : ℤ) else 0)

/-- The components of `K`. -/
def retractionMap (m : ℕ) (hm : 0 < m) : (n : ℕ) → (subdivided m hm).X n ⟶ oneVertex.X n
  | 0 => ModuleCat.ofHom (retractionVertex m)
  | 1 => ModuleCat.ofHom (retractionEdge m)
  | _ + 2 => 0

/-- The retraction `K : C_m → C`, `K v_j = v`, `K e_j = δ_{j, m-1} e`. -/
def K (m : ℕ) (hm : 0 < m) : subdivided m hm ⟶ oneVertex :=
  ChainComplex.ofHom (retractionMap m hm) (fun i => by
    rcases i with _ | i
    · show retractionMap m hm 1 ≫ oneVertex.d 1 0 = (subdivided m hm).d 1 0 ≫ retractionMap m hm 0
      rw [subdivided_d_zero, oneVertex_d, Limits.comp_zero]
      apply ModuleCat.hom_ext
      refine LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_
      change (0 : ℤ) = retractionVertex m (boundaryMap m hm (Pi.single j 1))
      rw [boundaryMap_single, map_sub, retractionVertex, Fintype.linearCombination_apply_single,
        Fintype.linearCombination_apply_single, sub_self]
    · rw [subdivided_d_succ, oneVertex_d, Limits.comp_zero, Limits.zero_comp])

theorem K_vertex (m : ℕ) (hm : 0 < m) (j : Fin m) :
    (K m hm).f 0 (vertices m hm (Pi.single j 1)) = vertex 1 := by
  change retractionVertex m (Pi.single j 1) = 1
  rw [retractionVertex, Fintype.linearCombination_apply_single, smul_eq_mul, mul_one]

theorem K_edge (m : ℕ) (hm : 0 < m) (j : Fin m) :
    (K m hm).f 1 (edges m hm (Pi.single j 1)) = if j.val+1=m then edge 1 else 0 := by
  change retractionEdge m (Pi.single j 1) = _
  rw [retractionEdge, Fintype.linearCombination_apply_single, smul_eq_mul, one_mul]
  split_ifs <;> rfl

theorem retractionEdge_sum (m : ℕ) (hm : 0 < m) :
    retractionEdge m (∑ j : Fin m, Pi.single j 1) = 1 := by
  rw [map_sum]
  simp only [retractionEdge, Fintype.linearCombination_apply_single, smul_eq_mul, one_mul]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : Finset.univ.filter (fun j : Fin m => j.val + 1 = m) = {⟨m - 1, by omega⟩} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h; ext; simp; omega
    · rintro rfl; simp; omega
  rw [this, Finset.card_singleton, Nat.cast_one]

theorem KJ (m : ℕ) (hm : 0 < m) : J m hm ≫ K m hm = 𝟙 oneVertex := by
  ext n : 1
  rw [HomologicalComplex.comp_f, HomologicalComplex.id_f]
  rcases n with _ | _ | n
  · apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change retractionVertex m (LinearMap.toSpanSingleton ℤ (Fin m → ℤ) (Pi.single ⟨0, hm⟩ 1) 1) = 1
    rw [LinearMap.toSpanSingleton_apply, one_smul, retractionVertex,
      Fintype.linearCombination_apply_single, smul_eq_mul, mul_one]
  · apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change retractionEdge m (LinearMap.toSpanSingleton ℤ (Fin m → ℤ) (∑ j, Pi.single j 1) 1) = 1
    rw [LinearMap.toSpanSingleton_apply, one_smul, retractionEdge_sum m hm]
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Subsingleton.elim (α := PUnit) _ _

/-! ### The chain homotopy `1 ≃ J K` -/

theorem sum_lt_succ (m : ℕ) (j : ℕ) (hj : j < m) :
    (∑ k : Fin m, if k.val < j + 1 then (Pi.single k 1 : Fin m → ℤ) else 0) =
      (∑ k : Fin m, if k.val < j then (Pi.single k 1 : Fin m → ℤ) else 0) + Pi.single ⟨j, hj⟩ 1 := by
  have h : ∀ k : Fin m, (if k.val < j + 1 then (Pi.single k 1 : Fin m → ℤ) else 0) =
      (if k.val < j then Pi.single k 1 else 0) + (if k = ⟨j, hj⟩ then Pi.single k 1 else 0) := by
    intro k
    by_cases h1 : k.val < j
    · have h2 : k ≠ ⟨j, hj⟩ := by rintro rfl; exact lt_irrefl j h1
      rw [if_pos (by omega), if_pos h1, if_neg h2, add_zero]
    · by_cases h3 : k = ⟨j, hj⟩
      · rw [if_pos (by rw [h3]; exact Nat.lt_succ_self j), if_neg h1, if_pos h3, zero_add]
      · have h4 : ¬ k.val < j + 1 := fun h => h3 (Fin.ext (show k.val = j by omega))
        rw [if_neg h4, if_neg h1, if_neg h3, add_zero]
  rw [Finset.sum_congr rfl fun k _ => h k, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

theorem boundary_homotopy_vertex (m : ℕ) (hm : 0 < m) (j : ℕ) (hj : j < m) :
    boundaryMap m hm (∑ k : Fin m, if k.val < j then (Pi.single k 1 : Fin m → ℤ) else 0) =
      Pi.single ⟨j, hj⟩ 1 - Pi.single ⟨0, hm⟩ 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_lt_succ m j (by omega), map_add, ih (by omega), boundaryMap_single]
    have hn : next hm ⟨j, by omega⟩ = ⟨j + 1, hj⟩ := by
      ext; simp only [next_val]; split_ifs <;> omega
    rw [hn]
    abel

theorem sum_lt_all (m : ℕ) :
    (∑ k : Fin m, if k.val < m then (Pi.single k 1 : Fin m → ℤ) else 0) = ∑ k : Fin m, Pi.single k 1 :=
  Finset.sum_congr rfl fun k _ => if_pos k.isLt

/-- The components of the homotopy. -/
def homotopyHom (m : ℕ) (hm : 0 < m) : (i j : ℕ) → (subdivided m hm).X i ⟶ (subdivided m hm).X j
  | 0, 1 => ModuleCat.ofHom (H m hm)
  | _, _ => 0

/-- The chain homotopy `1 - J K = ∂ H + H ∂` on `C_m`. -/
def homotopy (m : ℕ) (hm : 0 < m) : Homotopy (𝟙 (subdivided m hm)) (K m hm ≫ J m hm) where
  hom := homotopyHom m hm
  zero i j h := by
    rcases i with _ | i <;> rcases j with _ | _ | j <;> first | rfl | exact absurd rfl h
  comm i := by
    rcases i with _ | _ | i
    · rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, zero_add, subdivided_d_zero]
      apply ModuleCat.hom_ext
      refine LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_
      change Pi.single j 1 = boundaryMap m hm (homotopyMap m (Pi.single j 1)) +
        LinearMap.toSpanSingleton ℤ (Fin m → ℤ) (Pi.single ⟨0, hm⟩ 1)
          (retractionVertex m (Pi.single j 1))
      rw [homotopyMap_single, boundary_homotopy_vertex m hm j.val j.isLt, retractionVertex,
        Fintype.linearCombination_apply_single, smul_eq_mul, mul_one,
        LinearMap.toSpanSingleton_apply, one_smul, sub_add_cancel]
    · rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex, subdivided_d_zero]
      have h12 : homotopyHom m hm 1 2 = 0 := rfl
      rw [h12, Limits.zero_comp, add_zero]
      apply ModuleCat.hom_ext
      refine LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_
      change Pi.single j 1 = homotopyMap m (boundaryMap m hm (Pi.single j 1)) +
        LinearMap.toSpanSingleton ℤ (Fin m → ℤ) (∑ k, Pi.single k 1)
          (retractionEdge m (Pi.single j 1))
      rw [boundaryMap_single, map_sub, homotopyMap_single, homotopyMap_single, retractionEdge,
        Fintype.linearCombination_apply_single, smul_eq_mul, one_mul,
        LinearMap.toSpanSingleton_apply]
      by_cases hj : j.val + 1 = m
      · have hn : (next hm j).val = 0 := by rw [next_val, if_pos hj]
        rw [if_pos hj, one_smul, hn]
        have h0 : (∑ k : Fin m, if k.val < 0 then (Pi.single k 1 : Fin m → ℤ) else 0) = 0 :=
          Finset.sum_eq_zero fun k _ => if_neg (Nat.not_lt_zero _)
        rw [h0, ← sum_lt_all m]
        have hs := sum_lt_succ m j.val j.isLt
        rw [hj] at hs
        rw [hs]
        simp
      · have hn : (next hm j).val = j.val + 1 := by rw [next_val, if_neg hj]
        rw [if_neg hj, zero_smul, add_zero, hn, sum_lt_succ m j.val j.isLt]
        simp
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact Subsingleton.elim (α := PUnit) _ _

theorem homotopy_zero_one (m : ℕ) (hm : 0 < m) : (homotopy m hm).hom 0 1 = ModuleCat.ofHom (H m hm) :=
  rfl

theorem homotopy_other (m : ℕ) (hm : 0 < m) (i j : ℕ) (h : i ≠ 0 ∨ j ≠ 1) : (homotopy m hm).hom i j = 0 := by
  rcases i with _ | i <;> rcases j with _ | _ | j
  all_goals first | rfl | (exfalso; simp at h)

/-! ### Tensoring with a chain complex -/

/-- The homotopy `1 ≃ (J ⊗ 1)(K ⊗ 1)` on `C_m ⊗ E`. -/
def tensorHomotopy (m : ℕ) (hm : 0 < m) (E : ChainComplex (ModuleCat.{0} ℤ) ℕ) :
    Homotopy (𝟙 (tensorObj (subdivided m hm) E))
      (tensorHom (K m hm) (𝟙 E) ≫ tensorHom (J m hm) (𝟙 E)) :=
  (Homotopy.ofEq (by
      ext j : 1
      apply HomologicalComplex.mapBifunctor.hom_ext
      intro i₁ i₂ h
      simp [ι_mapBifunctorMap])).trans
    ((mapBifunctorMapHomotopy₁ (homotopy m hm) (𝟙 E) _ _).trans (Homotopy.ofEq (by
      ext j : 1
      apply HomologicalComplex.mapBifunctor.hom_ext
      intro i₁ i₂ h
      simp [ι_mapBifunctorMap, tensorHom])))

theorem dualJ_vertex (m : ℕ) (hm : 0 < m) (E : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ)
    (c : (tensorObj (subdivided m hm) E).X n →ₗ[ℤ] ℤ) (y : E.X n) :
    c ((tensorHom (J m hm) (𝟙 E)).f n
      ((ιTensorObj oneVertex E 0 n n (by omega)) (vertex 1 ⊗ₜ[ℤ] y))) =
      c ((ιTensorObj (subdivided m hm) E 0 n n (by omega))
        (vertices m hm (Pi.single ⟨0,hm⟩ 1) ⊗ₜ[ℤ] y)) := by
  congr 1
  have hι := ι_mapBifunctorMap (J m hm) (𝟙 E) (MonoidalCategory.curriedTensor (ModuleCat.{0} ℤ))
    (ComplexShape.down ℕ) 0 n n (by simp)
  have := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hι) (vertex 1 ⊗ₜ[ℤ] y)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
  refine this.trans ?_
  congr 1
  simp [J_vertex]

theorem dualJ_edge (m : ℕ) (hm : 0 < m) (E : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ)
    (c : (tensorObj (subdivided m hm) E).X (n+1) →ₗ[ℤ] ℤ) (y : E.X n) :
    c ((tensorHom (J m hm) (𝟙 E)).f (n+1)
      ((ιTensorObj oneVertex E 1 n (n+1) (by omega)) (edge 1 ⊗ₜ[ℤ] y))) =
      ∑ j : Fin m, c ((ιTensorObj (subdivided m hm) E 1 n (n+1) (by omega))
        (edges m hm (Pi.single j 1) ⊗ₜ[ℤ] y)) := by
  have hι := ι_mapBifunctorMap (J m hm) (𝟙 E) (MonoidalCategory.curriedTensor (ModuleCat.{0} ℤ))
    (ComplexShape.down ℕ) 1 n (n + 1) (by simp; omega)
  have := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hι) (edge 1 ⊗ₜ[ℤ] y)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
  rw [this, ← map_sum, ← map_sum]
  congr 1
  simp [J_edge, TensorProduct.sum_tmul]

end SubdividedCircleChains

end
