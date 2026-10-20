/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Topology.MappingTorus.AffineQuotient
import Center.Native.FinitePointLattices

/-!
# The two finite cone-point quotients as mapping tori

The affine cyclic data `(mᵢ, Aᵢ, vᵢ, γ, σᵢ)` of the two cone points instantiate the general
splitting of P004: the torus `T⁴` is `(ℝ/ℤ) × T³` in the coordinates `(tᵢ, αᵢ, βᵢ, zᵢ)`
(`splitting`), the generator `gᵢ` acts by `(t, y) ↦ (t - 1/mᵢ, Bᵢ y)` with `Bᵢ = Aᵢ|_K`
(`monodromy`), and `Sᵢ = T⁴/Cᵢ` is the mapping torus `M_{Bᵢ}` (`mappingEquiv`) with the orbit map
the `mᵢ`-fold unrolling (`unrolling`, `cover_square`).
-/

noncomputable section
universe u v w
open CategoryTheory
attribute [local instance] Classical.propDecidable
open scoped BigOperators Matrix
open Center.Native.FinitePoint Center.Native.FinitePoint.Lattice SingularIntegralCohomology
open Topology
open scoped ContinuousMap

namespace Center.Native.FinitePoint.MappingTori

/-- The affine cyclic datum of the `i`-th cone point. -/
def datum (i : Fin 2) : AffineCyclicQuotient.Datum 4 :=
  { m := order i, positive := order_pos i, A := matrix i, v := translation i,
    γ := Center.Native.γ, σ := sign i, sign := sign_eq i, power := matrix_order i,
    fixed := matrix_translation i, invariant := invariant_character i,
    primitive := translation_character i }

/-- The charge of the datum is the first coordinate. -/
theorem charge_datum (i : Fin 2) (x : Center.Native.Torus 4) :
    AffineCyclicQuotient.charge (datum i) x = x 0 := by
  simp [AffineCyclicQuotient.charge_apply, datum, Center.Native.γ, Fin.sum_univ_succ]

/-- The kernel torus `Y = {x₀ = 0}` in the coordinates `(αᵢ, βᵢ, zᵢ)`. -/
def kernelCoordinates (i : Fin 2) :
    AffineCyclicQuotient.KernelTorus (datum i) ≃ₜ Center.Native.Torus 3 where
  toFun x := fun j => ∑ k : Fin 4, coordinateMatrix i j.succ k • x.val k
  invFun y := ⟨![0, y 0, y 1, y 2], by
    rw [AffineCyclicQuotient.mem_kernelTorus, charge_datum]; rfl⟩
  left_inv x := by
    have h0 : x.val 0 = 0 := by
      have := x.property
      rwa [AffineCyclicQuotient.mem_kernelTorus, charge_datum] at this
    apply Subtype.ext
    ext k
    fin_cases i <;> fin_cases k <;> simp [coordinateMatrix, Fin.sum_univ_succ, h0]
  right_inv y := by
    ext j
    fin_cases i <;> fin_cases j <;> simp [coordinateMatrix, Fin.sum_univ_succ]
  continuous_toFun := continuous_pi fun j => continuous_finsetSum _ fun k _ =>
    ((continuous_apply k).comp continuous_subtype_val).zsmul _
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
    fin_cases k <;> simp <;> fun_prop

theorem kernelCoordinates_apply (i : Fin 2) (x : AffineCyclicQuotient.KernelTorus (datum i))
    (j : Fin 3) : kernelCoordinates i x j = ∑ k : Fin 4, coordinateMatrix i j.succ k • x.val k :=
  rfl

/-- The torus coordinates `T⁴ ≃ (ℝ/ℤ) × T³`, `x ↦ (tᵢ, (αᵢ, βᵢ, zᵢ))`. -/
def splitting (i : Fin 2) : Center.Native.Torus 4 ≃ₜ (AddCircle (1 : ℝ) × Center.Native.Torus 3) :=
  (AffineCyclicQuotient.splitting (datum i)).trans ((Homeomorph.refl _).prodCongr (kernelCoordinates i))

/-- The coordinates are the rows of `coordinateMatrix i`, the first one negated. -/
theorem splitting_coordinates (i : Fin 2) (x : Center.Native.Torus 4) :
    splitting i x = (-(∑ k : Fin 4, coordinateMatrix i 0 k • x k),
      fun j : Fin 3 => ∑ k : Fin 4, coordinateMatrix i j.succ k • x k) := by
  refine Prod.ext ?_ ?_
  · show (-(datum i).σ) • AffineCyclicQuotient.charge (datum i) x = _
    rw [charge_datum]
    fin_cases i <;> simp [datum, sign, coordinateMatrix, Fin.sum_univ_succ]
  · show kernelCoordinates i ⟨fun j => x j - (datum i).v j • ((datum i).σ •
      AffineCyclicQuotient.charge (datum i) x), _⟩ = _
    funext j
    rw [kernelCoordinates_apply]
    change ∑ k : Fin 4, coordinateMatrix i j.succ k •
      (x k - (datum i).v k • ((datum i).σ • AffineCyclicQuotient.charge (datum i) x)) = _
    rw [charge_datum]
    fin_cases i <;> fin_cases j <;>
      simp [datum, sign, translation, Center.Native.v₁, Center.Native.v₂, Center.Native.ε,
        Center.Native.ε', coordinateMatrix, Fin.sum_univ_succ, smul_sub, smul_smul] <;> abel

/-- The monodromy `Bᵢ` of the mapping torus, the linear part in the coordinates `(αᵢ, βᵢ, zᵢ)`. -/
def monodromy (i : Fin 2) : Center.Native.Torus 3 ≃ₜ Center.Native.Torus 3 :=
  (kernelCoordinates i).symm.trans ((AffineCyclicQuotient.linearPart (datum i)).trans (kernelCoordinates i))

/-- The monodromy is the map of `T³` induced by `Bᵢ`. -/
theorem monodromy_apply (i : Fin 2) (x : Center.Native.Torus 3) :
    monodromy i x = torusMap (kernelMatrix i) x := by
  funext j
  show kernelCoordinates i (AffineCyclicQuotient.linearPart (datum i) ((kernelCoordinates i).symm x)) j = _
  rw [kernelCoordinates_apply, AffineCyclicQuotient.linearPart_apply, torusMap_coe, torusMap_coe]
  show ∑ k : Fin 4, coordinateMatrix i j.succ k •
    PeriodTorusHigherHomology.torusMatrixMap (matrix i) ![0, x 0, x 1, x 2] k = _
  fin_cases i <;> fin_cases j <;>
    simp [PeriodTorusHigherHomology.torusMatrixMap_apply, matrix, kernelMatrix, coordinateMatrix,
      Center.Native.A₁, Center.Native.A₂, Fin.sum_univ_succ]

/-! ## The orbit relation of the generator -/

/-- The generator of the datum is the affine map `gᵢ`. -/
theorem generator_datum (i : Fin 2) (x : Center.Native.Torus 4) :
    AffineCyclicQuotient.generator (datum i) x = generatorMap i x := by
  rw [AffineCyclicQuotient.generator_apply]
  funext j
  rw [affineTorusMap_apply, torusMap_coe]
  rfl

theorem iterate_generator_datum (i : Fin 2) (k : ℕ) (x : Center.Native.Torus 4) :
    (AffineCyclicQuotient.generator (datum i))^[k] x = (generatorMap i)^[k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, generator_datum, ih]

theorem smul_eq_iterate (i : Fin 2) (c : Multiplicative (ZMod (order i))) (x : Center.Native.Torus 4) :
    c • x = (generatorMap i)^[(Multiplicative.toAdd c).val] x := by
  have hc : c = Multiplicative.ofAdd (((Multiplicative.toAdd c).val : ℕ) : ZMod (order i)) := by
    rw [ZMod.natCast_zmod_val]; rfl
  change cyclicAction i c x = _
  have h1 : cyclicAction i c x = cyclicAction i
      (Multiplicative.ofAdd (((Multiplicative.toAdd c).val : ℕ) : ZMod (order i))) x := by
    rw [← hc]
  rw [h1, cyclicAction_nat, generatorMap_iterate]
  congr 2
  funext j
  ring

theorem iterate_eq_smul (i : Fin 2) (k : ℕ) (x : Center.Native.Torus 4) :
    (generatorMap i)^[k] x = Multiplicative.ofAdd (k : ZMod (order i)) • x := by
  change _ = cyclicAction i _ x
  rw [cyclicAction_nat, generatorMap_iterate]
  congr 2
  funext j
  ring

theorem iterate_order_mul (i : Fin 2) (k : ℕ) (x : Center.Native.Torus 4) :
    (generatorMap i)^[order i * k] x = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, Function.iterate_add_apply, generatorMap_iterate_order, ih]

/-- The orbit relation of the action is the equivalence relation generated by the generator. -/
theorem orbitRel_iff (i : Fin 2) (a b : Center.Native.Torus 4) :
    (MulAction.orbitRel (Multiplicative (ZMod (order i))) (Center.Native.Torus 4)) a b ↔
      (AffineCyclicQuotient.orbitSetoid (datum i)) a b := by
  change a ∈ MulAction.orbit _ b ↔ Relation.EqvGen (fun x y => AffineCyclicQuotient.generator (datum i) x = y) a b
  rw [MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨c, rfl⟩
    rw [smul_eq_iterate]
    generalize (Multiplicative.toAdd c).val = k
    induction k with
    | zero => exact Relation.EqvGen.refl _
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (generator_datum i _))) ih
  · intro h
    have key : ∀ a b, Relation.EqvGen (fun x y => AffineCyclicQuotient.generator (datum i) x = y) a b →
        ∃ k : ℕ, (generatorMap i)^[k] b = a := by
      intro a b h
      induction h with
      | rel x y hxy => exact ⟨order i - 1, by
          rw [← hxy, generator_datum, ← Function.iterate_succ_apply, Nat.succ_eq_add_one,
            Nat.sub_add_cancel (order_pos i), generatorMap_iterate_order]⟩
      | refl x => exact ⟨0, rfl⟩
      | symm x y _ ih =>
        obtain ⟨k, rfl⟩ := ih
        refine ⟨(order i - 1) * k, ?_⟩
        rw [← Function.iterate_add_apply, ← Nat.succ_mul, Nat.succ_eq_add_one,
          Nat.sub_add_cancel (order_pos i), iterate_order_mul]
      | trans x y z _ _ ih₁ ih₂ =>
        obtain ⟨k₁, rfl⟩ := ih₁
        obtain ⟨k₂, rfl⟩ := ih₂
        exact ⟨k₁ + k₂, Function.iterate_add_apply _ _ _ _⟩
    obtain ⟨k, hk⟩ := key a b h
    exact ⟨Multiplicative.ofAdd (k : ZMod (order i)), by rw [← iterate_eq_smul, hk]⟩

/-- `Sᵢ` is the quotient of the torus by the generator. -/
def quotientEquiv (i : Fin 2) : Space i ≃ₜ AffineCyclicQuotient.QuotientSpace (datum i) where
  toEquiv := Quotient.congr (Equiv.refl _) (fun a b => orbitRel_iff i a b)
  continuous_toFun := (isQuotientMap_quotient_mk' (s := MulAction.orbitRel _ _)).continuous_iff.mpr
    (by exact continuous_quotient_mk')
  continuous_invFun := (isQuotientMap_quotient_mk'
    (s := AffineCyclicQuotient.orbitSetoid (datum i))).continuous_iff.mpr
    (by exact continuous_quotient_mk')

theorem quotientEquiv_orbit (i : Fin 2) (x : Center.Native.Torus 4) :
    quotientEquiv i (orbitMap i x) = AffineCyclicQuotient.projection (datum i) x :=
  rfl

/-- `Sᵢ` is the mapping torus of `Bᵢ`. -/
def mappingEquiv (i : Fin 2) : Space i ≃ₜ MappingTorus.Torus (monodromy i) :=
  (quotientEquiv i).trans ((AffineCyclicQuotient.mappingTorusEquiv (datum i)).trans
    (MappingTorus.conjugate (kernelCoordinates i) (AffineCyclicQuotient.linearPart (datum i))))

/-- The `mᵢ`-fold unrolling `(t, y) ↦ [mᵢ t, y]`. -/
def unrolling (i : Fin 2) :
    C(AddCircle (1 : ℝ) × Center.Native.Torus 3, MappingTorus.Torus (monodromy i)) :=
  ⟨fun p => MappingTorus.conjugate (kernelCoordinates i) (AffineCyclicQuotient.linearPart (datum i))
      (AffineCyclicQuotient.unrolling (datum i) (p.1, (kernelCoordinates i).symm p.2)),
    (MappingTorus.conjugate (kernelCoordinates i) (AffineCyclicQuotient.linearPart (datum i))).continuous.comp
      ((AffineCyclicQuotient.unrolling (datum i)).continuous.comp
        (continuous_fst.prodMk ((kernelCoordinates i).symm.continuous.comp continuous_snd)))⟩

theorem unrolling_apply (i : Fin 2) (p : AddCircle (1 : ℝ) × Center.Native.Torus 3) :
    unrolling i p = MappingTorus.conjugate (kernelCoordinates i) (AffineCyclicQuotient.linearPart (datum i))
      (AffineCyclicQuotient.unrolling (datum i) (p.1, (kernelCoordinates i).symm p.2)) :=
  rfl

theorem unrolling_real (i : Fin 2) (t : ℝ) (y : Center.Native.Torus 3) :
    unrolling i ((t : AddCircle (1 : ℝ)),y) = MappingTorus.mk (monodromy i) (order i * t,y) := by
  rw [unrolling_apply, AffineCyclicQuotient.unrolling_apply, MappingTorus.conjugate_mk,
    Homeomorph.apply_symm_apply]
  rfl

/-- The orbit map is the unrolling in the torus coordinates. -/
theorem cover_square (i : Fin 2) :
    (mappingEquiv i : C(Space i,MappingTorus.Torus (monodromy i))).comp (orbitMap i) =
      (unrolling i).comp (splitting i : C(Center.Native.Torus 4,AddCircle (1 : ℝ) × Center.Native.Torus 3)) := by
  ext x
  change MappingTorus.conjugate (kernelCoordinates i) (AffineCyclicQuotient.linearPart (datum i))
      (AffineCyclicQuotient.unrolling (datum i) (AffineCyclicQuotient.splitting (datum i) x)) =
    unrolling i (splitting i x)
  rw [unrolling_apply]
  show _ = MappingTorus.conjugate (kernelCoordinates i) (AffineCyclicQuotient.linearPart (datum i))
    (AffineCyclicQuotient.unrolling (datum i)
      ((AffineCyclicQuotient.splitting (datum i) x).1,
        (kernelCoordinates i).symm (kernelCoordinates i (AffineCyclicQuotient.splitting (datum i) x).2)))
  rw [Homeomorph.symm_apply_apply]

end Center.Native.FinitePoint.MappingTori

end
