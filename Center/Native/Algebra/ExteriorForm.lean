/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Algebra.MarkedExtension
import Lib.LinearAlgebra.ExteriorPower.VolumeDuality
import Center.Native.LatticeTableHigher

/-!
# The native invariant bivector and its exterior forms

The invariant bivector `q = 6 e₁ ∧ e₄ + e₂ ∧ e₃` of the cohomology lattice `V = ℤ⁴` (coordinates
`(0, 0, 6, 1, 0, 0)`) and the volume `e₁ ∧ e₂ ∧ e₃ ∧ e₄` are invariant under the cohomology
monodromy; the exterior form `Q₀` of `q` has `Q₀(γ, δ) = 1`, `Q₀(u, w) = 6`, and the dual form
`Q_Λ = -6 Q₀⁻¹` on the homology lattice is invariant under the homology monodromy
(`native_exterior_comparisons`). The Pfaffian of `q` is `6` and `Q_Λ` is `q` read in the dual
basis, `Q_Λ = S(q)` (`native_pfaffian`, `nativeQLambda_eq_bivectorMatrix`), so both statements
about `Q_Λ` are the rank-four identity `Q₀ S(q) = -6 I`. In the basis `(γu, γw, γδ, uw, uδ, wδ)` the monodromy acts on
`⋀² V` by `wedge2` (`native_exterior_action_coordinates`).

Cohomology acts by parallel transport: `g` acts on `V` by `T_g = (A_g⁻¹)ᵀ`, where `A_g` is the
homology monodromy; pullback by the torus map of `g` is `A_gᵀ = T_g⁻¹`.
-/

noncomputable section

open scoped TensorProduct

open CategoryTheory

namespace Center.Native.Algebra

open MarkedLatticeExtension

universe u v w

/-- The cohomology monodromy as integral automorphisms of `V`: parallel transport
`T_g = (A_g⁻¹)ᵀ`; pullback by the torus map of `g` is `A_gᵀ = T_g⁻¹`. -/
def nativeCohomologyAction : Center.Native.Γ →* MarkedLatticeExtension.Aut Center.Native.V :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv ℤ Center.Native.V).toMonoidHom.comp
    ((Matrix.GeneralLinearGroup.toLin).toMonoidHom.comp Center.Native.cohomologyRep)

/-- The invariant bivector `6 γ ∧ δ + u ∧ w`. -/
def nativeBivector : ⋀[ℤ]^2 Center.Native.V := bivectorFour (Pi.basisFun ℤ (Fin 4)) Center.Native.q

/-- The volume `e₁ ∧ e₂ ∧ e₃ ∧ e₄` of `V`. -/
def nativeVolume : Module.Basis (Fin 1) ℤ (⋀[ℤ]^4 Center.Native.V) :=
  volumeBasisFour (Pi.basisFun ℤ (Fin 4))

/-- The exterior form `Q₀` of the invariant bivector. -/
def nativeQ0 : Center.Native.M4 := complementaryMatrix Center.Native.q

/-- The dual form `Q_Λ` on homology: the bivector `q` read in the dual basis, `Q_Λ = S(q)`
(`nativeQLambda_eq_bivectorMatrix`), equal to `-6 Q₀⁻¹` since the Pfaffian of `q` is `6`. -/
def nativeQLambda : Center.Native.M4 := !![0,0,0,6; 0,0,1,0; 0,-1,0,0; -6,0,0,0]

theorem nativeCohomologyAction_apply (g : Center.Native.Γ) (x : Center.Native.V) :
    nativeCohomologyAction g x = (Center.Native.cohomologyRep g : Center.Native.M4).mulVec x := by
  simp [nativeCohomologyAction, Matrix.GeneralLinearGroup.toLin]

theorem nativeCohomologyAction_toLinearMap (g : Center.Native.Γ) :
    (nativeCohomologyAction g).toLinearMap =
      (Center.Native.cohomologyRep g : Center.Native.M4).mulVecLin := by
  refine LinearMap.ext fun x => ?_
  rw [Matrix.mulVecLin_apply]
  exact nativeCohomologyAction_apply g x

theorem nativeQ0_eq : nativeQ0 = !![0,0,0,1; 0,0,6,0; 0,-6,0,0; -1,0,0,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem native_pfaffian : pfaffianFour Center.Native.q = (6 : ℤ) := by decide

theorem nativeQLambda_eq_bivectorMatrix : nativeQLambda = bivectorMatrix Center.Native.q := by
  decide

/-- The increasing enumeration of the `j`-th index pair. -/
def pairEmb (j : Fin 6) : Fin 2 ↪o Fin 4 :=
  OrderEmbedding.ofStrictMono ![(Center.Native.pairIndex j).1, (Center.Native.pairIndex j).2]
    (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; fin_cases j <;> decide)

theorem pairIndex_injective : Function.Injective Center.Native.pairIndex := by
  decide

theorem pairEmb_injective : Function.Injective pairEmb := by
  intro j k h
  apply pairIndex_injective
  have h0 := congrArg (fun f : Fin 2 ↪o Fin 4 => f 0) h
  have h1 := congrArg (fun f : Fin 2 ↪o Fin 4 => f 1) h
  exact Prod.ext h0 h1

/-- The pairs of `Fin 4` in the order `(01, 02, 03, 12, 13, 23)`. -/
def nativePairIndexEquiv : Fin 6 ≃ Set.powersetCard (Fin 4) 2 :=
  Equiv.ofBijective (fun j => Set.powersetCard.ofFinEmbEquiv (pairEmb j)) (by
    have hinj : Function.Injective (fun j => Set.powersetCard.ofFinEmbEquiv (pairEmb j)) :=
      Set.powersetCard.ofFinEmbEquiv.injective.comp pairEmb_injective
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, ?_⟩
    have := Set.powersetCard.card (Fin 4) 2
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin] at this
    rw [this, Fintype.card_fin]
    decide)

theorem nativePairIndexEquiv_val (j : Fin 6) :
    (nativePairIndexEquiv j).val = {(Center.Native.pairIndex j).1,(Center.Native.pairIndex j).2} := by
  ext x
  change x ∈ Set.powersetCard.ofFinEmbEquiv (pairEmb j) ↔ _
  rw [Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range]
  simp only [Set.mem_range, Fin.exists_fin_two, Finset.mem_insert, Finset.mem_singleton]
  simp [pairEmb, eq_comm]

theorem nativePairIndexEquiv_emb (j : Fin 6) :
    Set.powersetCard.ofFinEmbEquiv.symm (nativePairIndexEquiv j) = pairEmb j :=
  Set.powersetCard.ofFinEmbEquiv.symm_apply_apply _

theorem finBasis_pair (k : Fin 6) :
    exteriorPower.finBasis ℤ 4 2 (nativePairIndexEquiv k) =
      exteriorPower.ιMulti ℤ 2 ![Pi.basisFun ℤ (Fin 4) (Center.Native.pairIndex k).1,
        Pi.basisFun ℤ (Fin 4) (Center.Native.pairIndex k).2] := by
  rw [exteriorPower.finBasis, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    nativePairIndexEquiv_emb]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem nativeBivector_eq :
    nativeBivector = ∑ k, Center.Native.q k • exteriorPower.finBasis ℤ 4 2 (nativePairIndexEquiv k) := by
  simp only [Fin.sum_univ_six, finBasis_pair]
  rfl

theorem native_bivector_coordinates (j : Fin 6) :
    exteriorPower.finCoordinates ℤ 4 2 nativeBivector (nativePairIndexEquiv j) = Center.Native.q j := by
  rw [exteriorPower.finCoordinates_apply, nativeBivector_eq, map_sum]
  simp only [map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_apply, Finsupp.single_apply, nativePairIndexEquiv.injective.eq_iff, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem native_exterior_action_coordinates (g : Center.Native.Γ) (x : ⋀[ℤ]^2 Center.Native.V) :
    (fun j => exteriorPower.finCoordinates ℤ 4 2
      (exteriorPower.map 2 (nativeCohomologyAction g).toLinearMap x) (nativePairIndexEquiv j)) =
      (Center.Native.wedge2 (Center.Native.cohomologyRep g : Center.Native.M4)).mulVec
        (fun j => exteriorPower.finCoordinates ℤ 4 2 x (nativePairIndexEquiv j)) := by
  funext j
  rw [nativeCohomologyAction_toLinearMap, exteriorPower.finCoordinates_map]
  simp only [Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp nativePairIndexEquiv]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [exteriorPower.finMatrix, nativePairIndexEquiv_emb, nativePairIndexEquiv_emb,
    Matrix.det_fin_two]
  rfl

theorem nativeBivector_fixed (g : Center.Native.Γ)
    (hg : (Center.Native.wedge2 (Center.Native.cohomologyRep g : Center.Native.M4)).mulVec
      Center.Native.q = Center.Native.q) :
    exteriorPower.map 2 (nativeCohomologyAction g).toLinearMap nativeBivector = nativeBivector := by
  apply (exteriorPower.finCoordinates ℤ 4 2).injective
  funext t
  obtain ⟨j, rfl⟩ := nativePairIndexEquiv.surjective t
  have := congrFun (native_exterior_action_coordinates g nativeBivector) j
  rw [this]
  simp only [native_bivector_coordinates]
  exact congrFun hg j

theorem native_exterior_comparisons :
    (∀ g x, nativeCohomologyAction g x = (Center.Native.cohomologyRep g : Center.Native.M4).mulVec x) ∧
    (∀ g, exteriorPower.map 2 (nativeCohomologyAction g).toLinearMap nativeBivector = nativeBivector) ∧
    (∀ g, exteriorPower.map 4 (nativeCohomologyAction g).toLinearMap (nativeVolume 0) = nativeVolume 0) ∧
    (∀ i j, exteriorForm 2 nativeVolume nativeBivector ![Pi.single i 1,Pi.single j 1] = nativeQ0 i j) ∧
    nativeQ0 0 3 = 1 ∧ nativeQ0 1 2 = 6 ∧
    nativeQLambda.map (Int.castRingHom ℚ) = -(6 : ℚ) • (nativeQ0.map (Int.castRingHom ℚ))⁻¹ ∧
    (∀ g, (Center.Native.cohomologyRep g : Center.Native.M4).transpose * nativeQ0 *
      (Center.Native.cohomologyRep g : Center.Native.M4) = nativeQ0) ∧
    (∀ g, (Center.Native.homologyRep g : Center.Native.M4).transpose * nativeQLambda *
      (Center.Native.homologyRep g : Center.Native.M4) = nativeQLambda) := by
  have hq := (Center.Native.wedge2_invariant_iff Center.Native.q).2 ⟨1, (one_smul _ _).symm⟩
  have hmulLin : ∀ x y, (nativeCohomologyAction (x * y)).toLinearMap =
      (nativeCohomologyAction x).toLinearMap ∘ₗ (nativeCohomologyAction y).toLinearMap := by
    intro x y
    rw [nativeCohomologyAction_toLinearMap, nativeCohomologyAction_toLinearMap,
      nativeCohomologyAction_toLinearMap, map_mul, Units.val_mul, Matrix.mulVecLin_mul]
  have hdet : ∀ g, (Center.Native.cohomologyRep g : Center.Native.M4).det = 1 := by
    intro g
    induction g using gamma_induction with
    | h1 => rw [map_one, Units.val_one, Matrix.det_one]
    | ha₁ => rw [Center.Native.cohomologyRep_a₁, Center.Native.T₁gl_val]; decide
    | ha₂ => rw [Center.Native.cohomologyRep_a₂, Center.Native.T₂gl_val]; decide
    | hmul x y hx hy => rw [map_mul, Units.val_mul, Matrix.det_mul, hx, hy, mul_one]
  have hQ0 : ∀ g, (Center.Native.cohomologyRep g : Center.Native.M4).transpose * nativeQ0 *
      (Center.Native.cohomologyRep g : Center.Native.M4) = nativeQ0 := by
    intro g
    induction g using gamma_induction with
    | h1 => rw [map_one, Units.val_one, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    | ha₁ => rw [Center.Native.cohomologyRep_a₁, Center.Native.T₁gl_val, nativeQ0_eq]; decide
    | ha₂ => rw [Center.Native.cohomologyRep_a₂, Center.Native.T₂gl_val, nativeQ0_eq]; decide
    | hmul x y hx hy =>
      rw [map_mul, Units.val_mul, Matrix.transpose_mul]
      calc _ = (Center.Native.cohomologyRep y : Center.Native.M4).transpose *
            ((Center.Native.cohomologyRep x : Center.Native.M4).transpose * nativeQ0 *
              (Center.Native.cohomologyRep x : Center.Native.M4)) *
            (Center.Native.cohomologyRep y : Center.Native.M4) := by
            simp only [Matrix.mul_assoc]
        _ = nativeQ0 := by rw [hx, hy]
  refine ⟨nativeCohomologyAction_apply, fun g => ?_, fun g => ?_, fun i j => ?_, ?_, ?_, ?_,
    fun g => ?_, fun g => ?_⟩
  · induction g using gamma_induction with
    | h1 =>
      rw [map_one]
      exact LinearMap.congr_fun exteriorPower.map_id nativeBivector
    | ha₁ =>
      apply nativeBivector_fixed
      rw [Center.Native.cohomologyRep_a₁, Center.Native.T₁gl_val]
      have := hq.1
      rwa [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at this
    | ha₂ =>
      apply nativeBivector_fixed
      rw [Center.Native.cohomologyRep_a₂, Center.Native.T₂gl_val]
      have := hq.2
      rwa [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at this
    | hmul x y hx hy =>
      rw [hmulLin, exteriorPower.map_comp, LinearMap.comp_apply, hy, hx]
  · rw [map_top_eq_det_smul (Pi.basisFun ℤ (Fin 4)), nativeCohomologyAction_toLinearMap,
      ← Matrix.toLin'_apply', LinearMap.det_toLin', hdet g, one_smul]
  · have h := (exteriorForm_coordinates_four (Pi.basisFun ℤ (Fin 4)) Center.Native.q).1 i j
    rwa [Pi.basisFun_apply, Pi.basisFun_apply] at h
  · rw [nativeQ0_eq]; rfl
  · rw [nativeQ0_eq]; rfl
  · have h := bivectorMatrix_scaled_inverse Center.Native.q (by rw [native_pfaffian]; decide) 6
    rw [native_pfaffian, div_self (by norm_num), one_smul] at h
    rw [nativeQLambda_eq_bivectorMatrix, ← h]
    rfl
  · exact hQ0 g
  · have hH : (Center.Native.homologyRep g : Center.Native.M4) =
        ((Center.Native.cohomologyRep g)⁻¹ : GL (Fin 4) ℤ).val.transpose := by
      rw [← Matrix.transpose_transpose (Center.Native.homologyRep g : Center.Native.M4)]
      congr 1
      calc (Center.Native.homologyRep g : Center.Native.M4).transpose
          = (Center.Native.homologyRep g : Center.Native.M4).transpose *
              ((Center.Native.cohomologyRep g : Center.Native.M4) *
                ((Center.Native.cohomologyRep g)⁻¹ : GL (Fin 4) ℤ).val) := by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
        _ = ((Center.Native.cohomologyRep g)⁻¹ : GL (Fin 4) ℤ).val := by
            rw [← Matrix.mul_assoc, Center.Native.homologyRep_transpose_mul_cohomologyRep,
              Matrix.one_mul]
    rw [hH, nativeQLambda_eq_bivectorMatrix]
    exact bivectorMatrix_invariant Center.Native.q (by rw [native_pfaffian]; decide)
      (Center.Native.cohomologyRep g) (hQ0 g)

end Center.Native.Algebra
