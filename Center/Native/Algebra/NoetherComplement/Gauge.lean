/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Algebra.MappingTorusTranslations
import Center.Native.Algebra.NoetherComplement.Character
import Lib.Topology.Equivariant.TranslationCocycles

/-!
# Global equivariant translations and their cusp classes

The homology representation acts on `ℝ⁴` preserving `ℤ⁴` (`globalRealAction`,
`globalIntegralAction`), giving an equivariant translation datum over `ℍ` (`globalData`). An
equivariant translation section `f` restricts along the horocycle `s ↦ η_r(s)`, which satisfies
`η_r(s + 1) = a₀ η_r(s)`, to a translation section of the cusp mapping torus (`cuspRestriction`);
its integral class in the cusp coinvariants `ℤ²` is the class of the cocycle value `d(a₀)` of a
lift of `f`, hence independent of `r`, and its first coordinate vanishes because `g ↦ d(g)₀` is a
homomorphism `Γ → ℤ`, trivial on the finite generators (`boundaryClass_containment`).
-/

noncomputable section
set_option autoImplicit false
open Set

namespace Center.Native.Algebra.NoetherComplement
section
open _root_.Center.Native _root_.Center.Native.Algebra Module
open scoped BigOperators ContDiff Manifold

open _root_.Center.Native.Algebra.MappingTorusTranslations

/-- The real automorphism of an invertible integer matrix. -/
private def realAut (A : Matrix.GeneralLinearGroup (Fin 4) ℤ) : (Fin 4 → ℝ) ≃L[ℝ] (Fin 4 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := (realMat (A : M4)).mulVec
      invFun := (realMat ((A⁻¹ : Matrix.GeneralLinearGroup (Fin 4) ℤ) : M4)).mulVec
      map_add' := Matrix.mulVec_add _
      map_smul' := Matrix.mulVec_smul _
      left_inv := fun x => by
        rw [Matrix.mulVec_mulVec, ← realMat_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          realMat_one, Matrix.one_mulVec]
      right_inv := fun x => by
        rw [Matrix.mulVec_mulVec, ← realMat_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          realMat_one, Matrix.one_mulVec] }

private theorem realAut_apply (A : Matrix.GeneralLinearGroup (Fin 4) ℤ) (x : Fin 4 → ℝ) :
    realAut A x = (realMat (A : M4)).mulVec x :=
  rfl

/-- The homology representation on `ℝ⁴`. -/
def globalRealAction : Γ →* ((Fin 4 → ℝ) ≃L[ℝ] (Fin 4 → ℝ)) where
  toFun g := realAut (homologyRep g)
  map_one' := ContinuousLinearEquiv.ext <| funext fun x => by
    change (realMat ((homologyRep 1 : Matrix.GeneralLinearGroup (Fin 4) ℤ) : M4)).mulVec x = x
    rw [map_one, Units.val_one, realMat_one, Matrix.one_mulVec]
  map_mul' g h := ContinuousLinearEquiv.ext <| funext fun x => by
    change (realMat ((homologyRep (g * h) : Matrix.GeneralLinearGroup (Fin 4) ℤ) : M4)).mulVec x =
      (realMat (homologyRep g : M4)).mulVec ((realMat (homologyRep h : M4)).mulVec x)
    rw [map_mul, Units.val_mul, realMat_mul, Matrix.mulVec_mulVec]

/-- An integer matrix preserves `ℤ⁴ ⊂ ℝ⁴`. -/
private theorem realMat_mem (A : M4) {x : Fin 4 → ℝ} (hx : x ∈ integerLattice) :
    (realMat A).mulVec x ∈ integerLattice := by
  obtain ⟨z, hz⟩ := (mem_integerLattice x).mp hx
  have hx' : x = realVec z := funext hz
  rw [hx', realMat_mulVec_realVec]
  exact (mem_integerLattice _).mpr ⟨_, fun _ => rfl⟩

/-- The homology representation on `ℤ⁴`. -/
def globalIntegralAction : Γ →* (integerLattice ≃ₗ[ℤ] integerLattice) where
  toFun g :=
    { toFun := fun x => ⟨globalRealAction g x, realMat_mem _ x.2⟩
      invFun := fun x => ⟨globalRealAction g⁻¹ x, realMat_mem _ x.2⟩
      map_add' := fun x y => Subtype.ext (map_add (globalRealAction g) (x : Fin 4 → ℝ) y)
      map_smul' := fun c x => Subtype.ext (map_zsmul (globalRealAction g) c (x : Fin 4 → ℝ))
      left_inv := fun x => Subtype.ext (by
        change globalRealAction g⁻¹ (globalRealAction g x) = x
        have h := DFunLike.congr_fun (map_mul globalRealAction g⁻¹ g) (x : Fin 4 → ℝ)
        rw [inv_mul_cancel, map_one] at h
        exact h.symm)
      right_inv := fun x => Subtype.ext (by
        change globalRealAction g (globalRealAction g⁻¹ x) = x
        have h := DFunLike.congr_fun (map_mul globalRealAction g g⁻¹) (x : Fin 4 → ℝ)
        rw [mul_inv_cancel, map_one] at h
        exact h.symm) }
  map_one' := LinearEquiv.ext fun x => Subtype.ext (by
    change globalRealAction 1 x = x
    rw [map_one]
    rfl)
  map_mul' g h := LinearEquiv.ext fun x => Subtype.ext (by
    change globalRealAction (g * h) x = globalRealAction g (globalRealAction h x)
    rw [map_mul]
    rfl)

theorem global_action_values (g : Γ) (x : Fin 4 → ℝ) (l : integerLattice) :
    globalRealAction g x = (realMat (homologyRep g : M4)).mulVec x ∧
    (globalIntegralAction g l : Fin 4 → ℝ) = globalRealAction g l :=
  ⟨rfl, rfl⟩

/-- The equivariant translation datum of the homology representation. -/
def globalData : EquivariantTranslation.Data (Fin 4 → ℝ) Γ :=
    ⟨integerLattice,globalRealAction,globalIntegralAction,fun g l => (global_action_values g l l).2⟩

/-- Equivariant translation sections over `ℍ`. -/
abbrev GlobalTranslations := globalData.sections UpperHalfPlane

/-- The real action of `a₀` is the cusp monodromy. -/
private theorem globalRealAction_a₀ (x : Fin 4 → ℝ) : globalRealAction a₀ x = realMonodromy x := by
  rw [(global_action_values a₀ x 0).1, homologyRep_a₀, realMonodromy_apply]
  rfl

private theorem horoPoint_succ (s : ℝ) (r : Collar) :
    horoPoint (1/2) (by norm_num) (s + 1) r = a₀ • horoPoint (1/2) (by norm_num) s r := by
  have h := horoPoint_add_int (1/2) (by norm_num) s 1 r
  rw [Int.cast_one, zpow_one] at h
  exact h

/-- The restriction of an equivariant section to the horocycle at radius `r`. -/
def cuspRestriction (f : GlobalTranslations) (r : Collar) : nativeData.Section :=
  ⟨⟨fun s => f.1 (horoPoint (1/2) (by norm_num) s r),
    f.1.continuous.comp (Continuous.horoPoint (1/2) (by norm_num) continuous_id continuous_const)⟩,
    fun s => by
      change f.1 (horoPoint (1/2) _ (s + 1) r) = nativeData.fibreMonodromy (f.1 (horoPoint (1/2) _ s r))
      rw [horoPoint_succ, f.2 a₀]
      obtain ⟨y, hy⟩ := Submodule.mkQ_surjective _ (f.1 (horoPoint (1/2) (by norm_num) s r))
      rw [← hy]
      change integerLattice.mkQ (globalRealAction a₀ y) = integerLattice.mkQ (realMonodromy y)
      rw [globalRealAction_a₀]⟩

theorem cuspRestriction_apply (f : GlobalTranslations) (r : Collar) (s : ℝ) :
    (cuspRestriction f r).1 s = f.1 (horoPoint (1/2) (by norm_num) s r) :=
  rfl

/-- The cusp class of an equivariant section at radius `r`. -/
def boundaryClass (f : GlobalTranslations) (r : Collar) : ℤ × ℤ :=
    coinvariantCoordinates (nativeData.defect (cuspRestriction f r))

/-- The cusp class has vanishing first coordinate and does not depend on the radius. -/
theorem boundaryClass_containment (f : GlobalTranslations) (r r' : Collar) :
    (boundaryClass f r).1 = 0 ∧ boundaryClass f r = boundaryClass f r' := by
  have : DiscreteTopology globalData.lattice := nativeDiscrete
  obtain ⟨b, hb⟩ := globalData.exists_lift (U := UpperHalfPlane) f
  obtain ⟨d, hd⟩ := globalData.lift_cocycle f b hb
  have key : ∀ r : Collar, nativeData.defect (cuspRestriction f r) =
      nativeData.image.mkQ (d.1 a₀) := by
    intro r
    refine nativeData.defect_lift (cuspRestriction f r)
      ⟨fun s => b (horoPoint (1/2) (by norm_num) s r),
        b.continuous.comp (Continuous.horoPoint (1/2) (by norm_num) continuous_id continuous_const)⟩
      (fun s => hb _) (d.1 a₀) (fun s => ?_)
    change b (horoPoint (1/2) _ (s + 1) r) - realMonodromy (b (horoPoint (1/2) _ s r)) = _
    rw [horoPoint_succ, ← globalRealAction_a₀]
    exact hd a₀ _
  -- the first coordinate of the cocycle is a homomorphism `Γ → ℝ`
  let φ : Γ → ℝ := fun g => (d.1 g : Fin 4 → ℝ) 0
  have hfirst : ∀ (A : M4) (y : Fin 4 → ℝ), y ∈ integerLattice →
      (∀ z : Λ, γ (A.mulVec z) = γ z) → (realMat A).mulVec y 0 = y 0 := by
    intro A y hy' hA
    obtain ⟨z, hz⟩ := (mem_integerLattice _).mp hy'
    have hy : y = realVec z := funext hz
    rw [hy, realMat_mulVec_realVec]
    have := hA z
    simp only [γ, LinearMap.proj_apply] at this
    simp [realVec, this]
  have hadd : ∀ g h, φ (g * h) = φ g + φ h := by
    intro g h
    have hc := d.2 g h
    have hc' := congrArg (fun x : integerLattice => (x : Fin 4 → ℝ) 0) hc
    simp only [Submodule.coe_add, Pi.add_apply] at hc'
    rw [show ((globalData.integralAction g (d.1 h) : integerLattice) : Fin 4 → ℝ) =
      (realMat (homologyRep g : M4)).mulVec (d.1 h : Fin 4 → ℝ) from rfl] at hc'
    have hx := hfirst (homologyRep g : M4) ((d.1 h : integerLattice) : Fin 4 → ℝ) (d.1 h).2
      (fun z => γ_homologyRep g z)
    rw [hx] at hc'
    exact hc'
  have h1 : φ 1 = 0 := by
    have := hadd 1 1
    rw [mul_one] at this
    linarith
  have hpow : ∀ (g : Γ) (n : ℕ), φ (g ^ n) = n * φ g := by
    intro g n
    induction n with
    | zero => simp [h1]
    | succ n ih => rw [pow_succ, hadd, ih]; push_cast; ring
  have ha₁ : φ a₁ = 0 := by
    have := hpow a₁ 3
    rw [a₁_pow_three, h1] at this
    push_cast at this
    linarith
  have ha₂ : φ a₂ = 0 := by
    have := hpow a₂ 4
    rw [a₂_pow_four, h1] at this
    push_cast at this
    linarith
  have ha₀ : φ a₀ = 0 := by
    have := hadd a₀ (a₁ * a₂)
    rw [a₀_mul_a₁_mul_a₂, h1, hadd, ha₁, ha₂] at this
    linarith
  refine ⟨?_, ?_⟩
  · rw [boundaryClass, key]
    obtain ⟨z, hz⟩ := latticeCoordinates.surjective (d.1 a₀)
    rw [← hz, coinvariantCoordinates_mk]
    have hz0 : (z 0 : ℝ) = φ a₀ := by
      change (z 0 : ℝ) = (d.1 a₀ : Fin 4 → ℝ) 0
      rw [← hz, latticeCoordinates_apply]
    rw [ha₀] at hz0
    exact_mod_cast hz0
  · rw [boundaryClass, boundaryClass, key, key]

end
end Center.Native.Algebra.NoetherComplement
