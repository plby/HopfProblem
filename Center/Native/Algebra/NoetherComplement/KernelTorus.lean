/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Algebra.AffineDeckComparison
import Center.Native.CuspLift
import Center.Native.Algebra.NoetherComplement.Deck

/-!
# The kernel torus and the circle charge

The first coordinate `T⁴ → ℝ/ℤ` is the circle charge (`circleCharge`). Its kernel is the torus of
the lattice `ker γ` (`kernelTorusEquiv`), and it identifies `T⁴ / ker` with the circle
(`circleQuotient`); both are continuous bijections from compact groups to Hausdorff groups. The
affine generators move the charge by `1/3`, `-1/4` and the cusp map by `-1/12`
(`circle_affine_values`).
-/

noncomputable section
set_option autoImplicit false
open Set

namespace Center.Native.Algebra.NoetherComplement
section
open _root_.Center.Native _root_.Center.Native.Algebra Module
open _root_.MarkedLatticeExtension
open scoped BigOperators ContDiff Manifold

/-- The circle charge `x ↦ x₀` of the torus. -/
def circleCharge : Torus 4 →+ AddCircle (1 : ℝ) :=
  Pi.evalAddMonoidHom (fun _ : Fin 4 => AddCircle (1 : ℝ)) 0

theorem circleCharge_apply (x : Torus 4) : circleCharge x = x 0 :=
  rfl

/-- The realified inclusion `ℝ ⊗ ker γ → ℝ⁴`. -/
private def kerReal : RealSpace (LinearMap.ker γ) →ₗ[ℝ] E 4 :=
  nativeRealEquiv.toLinearMap.comp (realMap (LinearMap.ker γ).subtype.toAddMonoidHom)

private theorem kerReal_tmul (r : ℝ) (k : LinearMap.ker γ) :
    kerReal (r ⊗ₜ[ℤ] k) = r • realVec (k : Λ) := by
  change nativeRealEquiv (realMap _ (r ⊗ₜ[ℤ] k)) = _
  rw [realMap_apply_tmul, nativeRealEquiv_tmul]
  rfl

private theorem kerReal_zero (x : RealSpace (LinearMap.ker γ)) : kerReal x 0 = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r k =>
    rw [kerReal_tmul]
    have hk : (k : Λ) 0 = 0 := k.2
    simp [realVec, hk]
  | add x y hx hy => rw [map_add, Pi.add_apply, hx, hy, add_zero]

private theorem kerReal_lattice (k : LinearMap.ker γ) : kerReal (latticeInclusion k) = realVec (k : Λ) := by
  rw [latticeInclusion_apply, kerReal_tmul, one_smul]

private theorem kerReal_injective : Function.Injective kerReal := by
  let ret : Λ →+ LinearMap.ker γ :=
    { toFun := fun x => ⟨x - γ x • eγ, by
        rw [LinearMap.mem_ker, map_sub, map_zsmul, γ_eγ, smul_eq_mul, mul_one, sub_self]⟩
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp [add_smul]; abel }
  have hret : ret.comp (LinearMap.ker γ).subtype.toAddMonoidHom = AddMonoidHom.id _ := by
    ext k
    have hk : γ (k : Λ) = 0 := k.2
    simp [ret, hk]
  intro x y h
  have h' := congrArg (realMap ret) (nativeRealEquiv.injective h)
  rwa [realMap_comp_apply, realMap_comp_apply, hret, realMap_id_apply, realMap_id_apply] at h'

/-- The torus map `[x] ↦ [ι x]` of the kernel torus. -/
private def kerTorusHom : LatticeTorus (LinearMap.ker γ) →+ Torus 4 :=
  QuotientAddGroup.lift _
    { toFun := fun x => toTorus (kerReal x)
      map_zero' := by rw [map_zero]; funext i; simp [toTorus]
      map_add' := fun x y => by rw [map_add, toTorus_add] }
    (by
      rintro _ ⟨k, rfl⟩
      change toTorus (kerReal (latticeInclusion k)) = 0
      rw [kerReal_lattice]
      exact toTorus_intCast _)

private theorem kerTorusHom_mem (z : LatticeTorus (LinearMap.ker γ)) :
    kerTorusHom z ∈ circleCharge.ker := by
  obtain ⟨x, rfl⟩ := torusMk_surjective z
  change ((kerReal x 0 : ℝ) : AddCircle (1 : ℝ)) = 0
  rw [kerReal_zero, AddCircle.coe_zero]

private def kerTorusHom' : LatticeTorus (LinearMap.ker γ) →+ circleCharge.ker :=
  kerTorusHom.codRestrict _ kerTorusHom_mem

private theorem kerTorusHom'_bijective : Function.Bijective kerTorusHom' := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨x, rfl⟩ := torusMk_surjective z
    have h0 : toTorus (kerReal x) = toTorus 0 := by
      have := congrArg Subtype.val hz
      change toTorus (kerReal x) = 0 at this
      rw [this]
      funext i
      simp [toTorus]
    obtain ⟨m, hm⟩ := exists_int_of_toTorus_eq h0
    rw [zero_add] at hm
    have hm0 : m 0 = 0 := by
      have := congrFun hm 0
      rw [kerReal_zero] at this
      exact_mod_cast this.symm
    have hmk : m ∈ LinearMap.ker γ := hm0
    have hx : x = latticeInclusion (⟨m, hmk⟩ : LinearMap.ker γ) := by
      apply kerReal_injective
      rw [kerReal_lattice, hm]
      rfl
    rw [hx]
    exact torusMk_latticeInclusion _
  · rintro ⟨t, ht⟩
    obtain ⟨y, rfl⟩ := toTorus_surjective t
    have hy0 : ((y 0 : ℝ) : AddCircle (1 : ℝ)) = 0 := ht
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hy0
    let x : RealSpace (LinearMap.ker γ) :=
      y 1 ⊗ₜ[ℤ] kernelBasis 0 + y 2 ⊗ₜ[ℤ] kernelBasis 1 + y 3 ⊗ₜ[ℤ] kernelBasis 2
    refine ⟨torusMk x, Subtype.ext ?_⟩
    change toTorus (kerReal x) = toTorus y
    have hx : kerReal x = y - realVec (n • eγ) := by
      obtain ⟨h0, h1, h2⟩ := kernelBasis_values
      simp only [x, map_add, kerReal_tmul, h0, h1, h2]
      funext i
      fin_cases i <;> simp [realVec, eu, ew, eδ, eγ, ← hn]
    rw [hx, toTorus_sub, show toTorus (realVec (n • eγ)) = 0 from toTorus_intCast _, sub_zero]

/-- The kernel of the circle charge is the torus of `ker γ`. -/
def kernelTorusEquiv : LatticeTorus (LinearMap.ker γ) ≃ₜ+ circleCharge.ker := by
  have hc : Continuous kerTorusHom' := by
    apply Continuous.subtype_mk
    apply (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr
    exact continuous_toTorus.comp (IsModuleTopology.continuous_of_linearMap kerReal)
  have : CompactSpace (LatticeTorus (LinearMap.ker γ)) := torus_topology.1
  let e := AddEquiv.ofBijective kerTorusHom' kerTorusHom'_bijective
  let h := hc.homeoOfEquivCompactToT2 (f := e.toEquiv)
  exact
  { toAddEquiv := e
    continuous_toFun := hc
    continuous_invFun := h.symm.continuous }

theorem kernelTorusEquiv_mk (x : RealSpace (LinearMap.ker γ)) :
    (kernelTorusEquiv (MarkedLatticeExtension.torusMk x) : Torus 4) =
      toTorus (nativeRealEquiv (realMap (LinearMap.ker γ).subtype.toAddMonoidHom x)) :=
  rfl

/-- The circle charge identifies the quotient by its kernel with the circle. -/
def circleQuotient : (Torus 4 ⧸ circleCharge.ker) ≃ₜ+ AddCircle (1 : ℝ) := by
  have hsurj : Function.Surjective circleCharge := fun θ =>
    ⟨fun _ => θ, rfl⟩
  let e := QuotientAddGroup.quotientKerEquivOfSurjective circleCharge hsurj
  have hc : Continuous e := by
    apply (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr
    exact continuous_apply 0
  have : CompactSpace (Torus 4 ⧸ circleCharge.ker) :=
    ⟨by rw [← (QuotientAddGroup.mk_surjective).range_eq]
        exact isCompact_range continuous_quot_mk⟩
  let h := hc.homeoOfEquivCompactToT2 (f := e.toEquiv)
  exact
  { toAddEquiv := e
    continuous_toFun := hc
    continuous_invFun := h.symm.continuous }

theorem circleQuotient_mk (x : Torus 4) : circleQuotient (QuotientAddGroup.mk x) = circleCharge x :=
  rfl

/-- The circle charge under the two affine generators and the cusp map. -/
theorem circle_affine_values (x : Torus 4) :
    circleCharge (intAct A₁ x + toTorus paperData.shift₁) = circleCharge x + (1 / 3 : ℝ) ∧
    circleCharge (intAct A₂ x + toTorus paperData.shift₂) = circleCharge x - (1 / 4 : ℝ) ∧
    circleCharge (cuspMap x) = circleCharge x - (1 / 12 : ℝ) := by
  have h0 : paperData.cuspShift 0 = -(1 / 12) := by
    rw [← chargeReal_γ paperData.cuspShift]
    exact chargeReal_cuspShift
  refine ⟨?_, ?_, ?_⟩
  · simp [circleCharge_apply, intAct, toTorus, Fin.sum_univ_four, A₁, LatticeData.shift₁,
      realVec, v₁, ε]
  · simp [circleCharge_apply, intAct, toTorus, Fin.sum_univ_four, A₂, LatticeData.shift₂,
      realVec, v₂, ε', sub_eq_add_neg]
  · simp only [circleCharge_apply, cuspMap, cuspShiftTorus, Pi.add_apply, intAct, toTorus, h0]
    simp [Fin.sum_univ_four, M₀, sub_eq_add_neg]

end
end Center.Native.Algebra.NoetherComplement
