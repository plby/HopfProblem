/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import W4W1.UnitVanKampenConsumer
import W4W1.CenterBoundary
import Hopf.Proof.LCP.IntegralHomology

open Function

noncomputable section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace W4W1.CenterResidualCharacter



abbrev ResidualBoundaryCokernel (ell : ℤ) :=
  S6.TwoExceptionalGluing.GluingCokernel 3 4 ell (-1) 1

abbrev ResidualGroup (ell : ℤ) :=
  S6.TwoExceptionalGluing.GluingGroup 3 4 ell (-1) 1

def residualQuotient (ell : ℤ) :
    (ℤ × ℤ) →ₗ[ℤ] ResidualBoundaryCokernel ell :=
  Submodule.mkQ
    (LinearMap.range (S6.TwoExceptionalGluing.relationMap 3 4 ell (-1) 1))

def residualLatticeAddHom (ell : ℤ) :
    PeriodLattice →+ ResidualBoundaryCokernel ell :=
  ((residualQuotient ell).comp
      ((LinearMap.inr ℤ ℤ ℤ).comp W4W1.CenterMatrices.gammaChar)).toAddMonoidHom

def residualLatticeHom (ell : ℤ) : Multiplicative PeriodLattice →* ResidualGroup ell :=
  AddMonoidHom.toMultiplicative (residualLatticeAddHom ell)

def residualX (ell : ℤ) : ResidualGroup ell :=
  Multiplicative.ofAdd (residualQuotient ell (1, 0))

def residualY (ell : ℤ) : ResidualGroup ell :=
  Multiplicative.ofAdd (residualQuotient ell (-1, ell))

def residualC (ell : ℤ) : ResidualGroup ell :=
  Multiplicative.ofAdd (residualQuotient ell (0, 1))

theorem residualQuotient_relationMap (ell : ℤ) (z : ℤ × ℤ) :
    residualQuotient ell
        (S6.TwoExceptionalGluing.relationMap 3 4 ell (-1) 1 z) = 0 := by
  rw [residualQuotient, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨z, rfl⟩

theorem residualX_cube (ell : ℤ) :
    residualX ell ^ 3 = (residualC ell)⁻¹ := by
  apply Multiplicative.toAdd.injective
  change 3 • residualQuotient ell (1, 0) = -residualQuotient ell (0, 1)
  rw [← sub_eq_zero, sub_neg_eq_add, ← map_nsmul, ← map_add]
  simpa [S6.TwoExceptionalGluing.relationMap] using
    residualQuotient_relationMap ell (1, 0)

theorem residualY_fourth (ell : ℤ) :
    residualY ell ^ 4 = residualC ell := by
  apply Multiplicative.toAdd.injective
  change 4 • residualQuotient ell (-1, ell) = residualQuotient ell (0, 1)
  rw [← sub_eq_zero, ← map_nsmul, ← map_sub]
  have h := residualQuotient_relationMap ell (0, 1)
  have hn := congrArg Neg.neg h
  rw [neg_zero, ← map_neg] at hn
  simpa [S6.TwoExceptionalGluing.relationMap] using hn

theorem residualX_mul_residualY (ell : ℤ) :
    residualX ell * residualY ell = residualC ell ^ ell := by
  apply Multiplicative.toAdd.injective
  change residualQuotient ell (1, 0) + residualQuotient ell (-1, ell) =
    ell • residualQuotient ell (0, 1)
  rw [← map_add, ← map_zsmul]
  congr 2
  ext <;> simp

def residualFreeHom (ell : ℤ) : FreeGroup Bool →* ResidualGroup ell :=
  FreeGroup.lift (fun b => if b then residualY ell else residualX ell)

@[simp] theorem residualFreeHom_false (ell : ℤ) :
    residualFreeHom ell (FreeGroup.of Bool.false) = residualX ell := by
  simp [residualFreeHom]

@[simp] theorem residualFreeHom_true (ell : ℤ) :
    residualFreeHom ell (FreeGroup.of Bool.true) = residualY ell := by
  simp [residualFreeHom]

@[simp] theorem residualLatticeHom_apply (ell : ℤ) (v : Multiplicative PeriodLattice) :
    residualLatticeHom ell v =
      Multiplicative.ofAdd (residualQuotient ell (0, W4W1.CenterMatrices.gammaChar v.toAdd)) := by
  rfl

theorem residualLatticeHom_eq_residualC_zpow (ell : ℤ) (v : PeriodLattice) :
    residualLatticeHom ell (Multiplicative.ofAdd v) =
      residualC ell ^ W4W1.CenterMatrices.gammaChar v := by
  apply Multiplicative.toAdd.injective
  change residualQuotient ell (0, W4W1.CenterMatrices.gammaChar v) =
    W4W1.CenterMatrices.gammaChar v • residualQuotient ell (0, 1)
  rw [← map_zsmul, Prod.smul_mk]
  simp

theorem gamma_sourceFreeLatticeAction (w : FreeGroup Bool) (v : Multiplicative PeriodLattice) :
    W4W1.CenterMatrices.gammaChar
        ((PeriodFamily.Meridians.sourceFreeLatticeAction w v).toAdd) =
      W4W1.CenterMatrices.gammaChar v.toAdd := by
  induction w using FreeGroup.induction_on generalizing v with
  | C1 => simp
  | of b =>
      cases b with
      | false =>
          rw [PeriodFamily.Meridians.sourceFreeLatticeAction_first]
          simpa [A₁, W4W1.CenterMatrices.A1] using
            W4W1.CenterMatrices.gammaChar_A1 v.toAdd
      | true =>
          rw [PeriodFamily.Meridians.sourceFreeLatticeAction_second]
          simpa [A₂, W4W1.CenterMatrices.A2] using
            W4W1.CenterMatrices.gammaChar_A2 v.toAdd
  | inv_of b hb =>
      have ha := map_inv PeriodFamily.Meridians.sourceFreeLatticeAction (FreeGroup.of b)
      rw [ha]
      calc
        W4W1.CenterMatrices.gammaChar
            (((PeriodFamily.Meridians.sourceFreeLatticeAction (FreeGroup.of b))⁻¹ v).toAdd) =
            W4W1.CenterMatrices.gammaChar
              ((PeriodFamily.Meridians.sourceFreeLatticeAction (FreeGroup.of b)
                ((PeriodFamily.Meridians.sourceFreeLatticeAction (FreeGroup.of b))⁻¹ v)).toAdd) :=
          (hb _).symm
        _ = W4W1.CenterMatrices.gammaChar v.toAdd := by simp
  | mul g h hg hh =>
      rw [map_mul]
      change
        W4W1.CenterMatrices.gammaChar
            ((PeriodFamily.Meridians.sourceFreeLatticeAction g
              (PeriodFamily.Meridians.sourceFreeLatticeAction h v)).toAdd) = _
      rw [hg, hh]

theorem residualLatticeHom_action (ell : ℤ) (w : FreeGroup Bool)
    (v : Multiplicative PeriodLattice) :
    residualLatticeHom ell (PeriodFamily.Meridians.sourceFreeLatticeAction w v) =
      residualLatticeHom ell v := by
  simp only [residualLatticeHom_apply]
  congr 2
  exact congrArg (fun n : ℤ => (0, n)) (gamma_sourceFreeLatticeAction w v)

theorem residualSemidirect_compatible (ell : ℤ) (w : FreeGroup Bool)
    (v : Multiplicative PeriodLattice) :
    residualLatticeHom ell (PeriodFamily.Meridians.sourceFreeLatticeAction w v) =
      residualFreeHom ell w * residualLatticeHom ell v * (residualFreeHom ell w)⁻¹ := by
  rw [residualLatticeHom_action]
  rw [mul_comm (residualFreeHom ell w)]
  simp

def residualSemidirectHom (ell : ℤ) :
    (Multiplicative PeriodLattice) ⋊[PeriodFamily.Meridians.sourceFreeLatticeAction]
        (FreeGroup Bool) →* ResidualGroup ell :=
  SplitGroupExtension.hom (residualLatticeHom ell) (residualFreeHom ell)
    PeriodFamily.Meridians.sourceFreeLatticeAction (residualSemidirect_compatible ell)

@[simp] theorem residualSemidirectHom_apply (ell : ℤ)
    (z : (Multiplicative PeriodLattice) ⋊[PeriodFamily.Meridians.sourceFreeLatticeAction]
        (FreeGroup Bool)) :
    residualSemidirectHom ell z =
      residualLatticeHom ell z.left * residualFreeHom ell z.right := by
  rfl

@[simp] theorem residualSemidirectHom_inl (ell : ℤ) (v : Multiplicative PeriodLattice) :
    residualSemidirectHom ell (SemidirectProduct.inl v) = residualLatticeHom ell v := by
  unfold residualSemidirectHom SplitGroupExtension.hom
  apply SemidirectProduct.lift_inl

@[simp] theorem residualSemidirectHom_inr (ell : ℤ) (w : FreeGroup Bool) :
    residualSemidirectHom ell (SemidirectProduct.inr w) = residualFreeHom ell w := by
  unfold residualSemidirectHom SplitGroupExtension.hom
  apply SemidirectProduct.lift_inr

theorem residualSemidirectHom_surjective (ell : ℤ) :
    Function.Surjective (residualSemidirectHom ell) := by
  intro q
  obtain ⟨z, hz⟩ :=
    Submodule.mkQ_surjective
      (LinearMap.range (S6.TwoExceptionalGluing.relationMap 3 4 ell (-1) 1)) q.toAdd
  refine
    ⟨SemidirectProduct.inl
        (Multiplicative.ofAdd (z.2 • W4W1.CenterMatrices.eGamma)) *
      SemidirectProduct.inr ((FreeGroup.of Bool.false) ^ z.1), ?_⟩
  apply Multiplicative.toAdd.injective
  rw [map_mul, residualSemidirectHom_inl, residualSemidirectHom_inr]
  simp only [map_zpow, residualFreeHom_false, residualLatticeHom_apply]
  change
    residualQuotient ell (0, W4W1.CenterMatrices.gammaChar
      (z.2 • W4W1.CenterMatrices.eGamma)) +
        z.1 • residualQuotient ell (1, 0) = q.toAdd
  rw [map_zsmul, W4W1.CenterMatrices.gammaChar_eGamma, smul_eq_mul, mul_one]
  rw [← map_zsmul, ← map_add, ← hz]
  congr 2
  ext <;> simp

def specialRegularResidualCharacter (ell : ℤ) :
    FundamentalGroup SpecialPeriods.Threefold.SpecialRegularFamily
        SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint →* ResidualGroup ell :=
  (residualSemidirectHom ell).comp
    SpecialPeriods.Threefold.specialRegularFamilyMarkedFundamentalGroupEquiv.toMonoidHom

theorem specialRegularResidualCharacter_surjective (ell : ℤ) :
    Function.Surjective (specialRegularResidualCharacter ell) :=
  (residualSemidirectHom_surjective ell).comp
    SpecialPeriods.Threefold.specialRegularFamilyMarkedFundamentalGroupEquiv.surjective

/-! ## Abelianization: the exact H₁ character used for kernel descent -/

def h1CharacterOfPi1 {X A : Type} [TopologicalSpace X]
    [AddCommGroup A] [PathConnectedSpace X] (b : X)
    (χ : FundamentalGroup X b →* Multiplicative A) :
    SingularChains.SingularH1 X →ₗ[ℤ] A :=
  (Abelianization.lift χ).toAdditiveLeft.toIntLinearMap.comp
    (SingularChains.firstHurewiczEquiv b).symm.toLinearMap

@[simp] theorem h1CharacterOfPi1_loop {X A : Type} [TopologicalSpace X]
    [AddCommGroup A] [PathConnectedSpace X] (b : X)
    (χ : FundamentalGroup X b →* Multiplicative A) (p : Path b b) :
    h1CharacterOfPi1 b χ (SingularChains.loopHomologyClass p) =
      (χ (SingularChains.loopQuotient p)).toAdd := by
  change
    (Abelianization.lift χ).toAdditiveLeft
        ((SingularChains.firstHurewiczEquiv b).symm
          (SingularChains.loopHomologyClass p)) = _
  rw [← SingularChains.firstHurewiczEquiv_loopClass,
    LinearEquiv.symm_apply_apply]
  rfl

theorem pi1_ker_le_of_h1_ker_le {X Y A : Type}
    [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup A] [PathConnectedSpace X]
    (f : C(X, Y)) (b : X)
    (χ : FundamentalGroup X b →* Multiplicative A)
    (hker : (SingularChains.inducedHomology f).ker ≤ (h1CharacterOfPi1 b χ).ker) :
    (FundamentalGroup.map f b).ker ≤ χ.ker := by
  intro a ha
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
  rw [MonoidHom.mem_ker] at ha ⊢
  have ha' :
      Path.Homotopic.Quotient.mk (p.map f.continuous) =
        (1 : FundamentalGroup Y (f b)) :=
    (Path.Homotopic.Quotient.mk_map p f).trans ha
  have hz := congrArg (SingularChains.hurewiczFunction (f b)) ha'
  rw [FundamentalGroup.one_def] at hz
  change
    SingularChains.loopHomologyClass (p.map f.continuous) =
      SingularChains.loopHomologyClass (Path.refl (f b)) at hz
  rw [SingularChains.loopHomologyClass_refl] at hz
  have hz' :
      SingularChains.inducedHomology f
          (SingularChains.loopHomologyClass p) = 0 := by
    rw [SingularChains.inducedHomology_loopHomologyClass]
    exact hz
  have hc := hker hz'
  rw [LinearMap.mem_ker, h1CharacterOfPi1_loop] at hc
  exact hc

theorem specialRegularFamilyPathConnectedSpace :
    PathConnectedSpace SpecialPeriods.Threefold.SpecialRegularFamily := by
  apply pathConnectedSpace_iff_univ.mpr
  let D := PeriodFamily.regularData SpecialPeriods.specialPeriodMap
    SpecialPeriods.specialPeriodMap_generator₁ SpecialPeriods.specialPeriodMap_generator₂
  have h : IsPathConnected (Set.range D.quotient) :=
    isPathConnected_range D.quotient_continuous
  rw [Set.range_eq_univ.mpr D.quotient_surjective] at h
  exact h

attribute [local instance] specialRegularFamilyPathConnectedSpace

def regularResidualH1 (ell : ℤ) :
    SingularChains.SingularH1 SpecialPeriods.Threefold.SpecialRegularFamily →ₗ[ℤ]
      ResidualBoundaryCokernel ell :=
  h1CharacterOfPi1 SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint
    (specialRegularResidualCharacter ell)

def boundaryResidualH1 (ell : ℤ) (i : SpecialPeriods.Threefold.Puncture) :
    SingularChains.SingularH1 (ThreefoldOverlapMappingTorus.Boundary i) →ₗ[ℤ]
      ResidualBoundaryCokernel ell :=
  (regularResidualH1 ell).comp
    (ThreefoldOverlapMappingTorus.boundaryRegularHomologyMap i 1)

/-- The cusp character seen by the charged transition.  The sign is fixed by
`CenterFamily.cuspOverlap = cuspSourceShear ell ≫ specialCuspOverlap`: the boundary shear is
`gammaShear ell`, not its inverse. -/
def chargedCuspBoundaryResidualH1 (ell : ℤ) :
      SingularChains.SingularH1
        (ThreefoldOverlapMappingTorus.Boundary Option.none) →ₗ[ℤ]
      ResidualBoundaryCokernel ell :=
  (boundaryResidualH1 ell Option.none).comp
    (SingularMayerVietoris.singularHomologyMap
      ⟨W4W1.CuspGammaFraming.gammaShear ell,
        (W4W1.CuspGammaFraming.gammaShear ell).continuous⟩ 1)

/-! ## Every filling kernel in degree one is cyclic -/

def cuspCapKernelEquivZ :
    LinearMap.ker
        (ThreefoldOverlapMappingTorus.boundaryFillingHomologyMap Option.none 1) ≃ₗ[ℤ] ℤ :=
  (ThreefoldHomologyCuspFibre.cuspCapKernelWangEquivDegree 0).trans
    (ThreefoldHomology.BoundaryFirst.boundaryKernelZeroEquiv Option.none)

def cuspCapGenerator :
    LinearMap.ker
        (ThreefoldOverlapMappingTorus.boundaryFillingHomologyMap Option.none 1) :=
  cuspCapKernelEquivZ.symm 1

def ellipticCapKernelEquivZ (j : Elliptic.Kind) :
    LinearMap.ker
        (ThreefoldOverlapMappingTorus.boundaryFillingHomologyMap (Option.some j) 1) ≃ₗ[ℤ] ℤ :=
  (PeriodFamily.Boundary.EllipticCapProduct.boundaryCapKernelEquiv j 0).trans
    (PeriodTorusHigherHomology.connectedHomologyZeroEquiv
      (ThreefoldOverlapMappingTorus.Elliptic.BoundaryCentralSurface j))

def ellipticCapGenerator (j : Elliptic.Kind) :
    LinearMap.ker
        (ThreefoldOverlapMappingTorus.boundaryFillingHomologyMap (Option.some j) 1) :=
  (ellipticCapKernelEquivZ j).symm 1

theorem eq_equiv_smul_generator {M : Type*} [AddCommGroup M] [Module ℤ M]
    (e : M ≃ₗ[ℤ] ℤ) (x : M) :
    x = e x • e.symm 1 := by
  apply e.injective
  simp

theorem ker_le_of_cyclic_generator_zero
    {M N A : Type*} [AddCommGroup M] [Module ℤ M]
    [AddCommGroup N] [Module ℤ N] [AddCommGroup A] [Module ℤ A]
    (f : M →ₗ[ℤ] N) (χ : M →ₗ[ℤ] A)
    (e : LinearMap.ker f ≃ₗ[ℤ] ℤ)
    (hgen : χ (e.symm 1).val = 0) :
    f.ker ≤ χ.ker := by
  intro a ha
  let ka : LinearMap.ker f := ⟨a, ha⟩
  rw [LinearMap.mem_ker]
  have hshape := eq_equiv_smul_generator e ka
  have hval : a = e ka • (e.symm 1).val := by
    simpa [ka] using congrArg Subtype.val hshape
  change χ a = 0
  rw [hval, map_zsmul, hgen]
  exact zsmul_zero (e ka)

theorem cuspFillingH1_kernel_le_chargedResidual_kernel_of_generator
    (ell : ℤ)
    (hgen : chargedCuspBoundaryResidualH1 ell cuspCapGenerator.val = 0) :
    (ThreefoldOverlapMappingTorus.boundaryFillingHomologyMap Option.none 1).ker ≤
      (chargedCuspBoundaryResidualH1 ell).ker :=
  ker_le_of_cyclic_generator_zero
    (ThreefoldOverlapMappingTorus.boundaryFillingHomologyMap Option.none 1)
    (chargedCuspBoundaryResidualH1 ell) cuspCapKernelEquivZ hgen

theorem ellipticFillingH1_kernel_le_residual_kernel_of_generator
    (ell : ℤ) (j : Elliptic.Kind)
    (hgen : boundaryResidualH1 ell (Option.some j) (ellipticCapGenerator j).val = 0) :
    (ThreefoldOverlapMappingTorus.boundaryFillingHomologyMap (Option.some j) 1).ker ≤
      (boundaryResidualH1 ell (Option.some j)).ker :=
  ker_le_of_cyclic_generator_zero
    (ThreefoldOverlapMappingTorus.boundaryFillingHomologyMap (Option.some j) 1)
    (boundaryResidualH1 ell (Option.some j)) (ellipticCapKernelEquivZ j) hgen

def specialRegularResidualCharacterAt (ell : ℤ)
    {x : SpecialPeriods.Threefold.SpecialRegularFamily}
    (tau : Path x SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint) :
    FundamentalGroup SpecialPeriods.Threefold.SpecialRegularFamily x →* ResidualGroup ell :=
  (specialRegularResidualCharacter ell).comp
    (FundamentalGroup.fundamentalGroupMulEquivOfPath tau).toMonoidHom

@[simp] theorem specialRegularResidualCharacter_lattice (ell : ℤ)
    (v : Multiplicative PeriodLattice) :
    specialRegularResidualCharacter ell
        (SpecialPeriods.Threefold.specialRegularFamilyMarkedLatticeHom v) =
      residualLatticeHom ell v := by
  simp [specialRegularResidualCharacter]

theorem specialRegularResidualCharacter_epsilon (ell : ℤ) :
    specialRegularResidualCharacter ell
        (SpecialPeriods.Threefold.specialRegularFamilyMarkedLatticeHom
          (Multiplicative.ofAdd ε)) =
      residualC ell := by
  rw [specialRegularResidualCharacter_lattice,
    residualLatticeHom_eq_residualC_zpow]
  have hgamma : W4W1.CenterMatrices.gammaChar ε = 1 := by
    rfl
  rw [hgamma]
  simp

@[simp] theorem specialRegularResidualCharacter_meridian (ell : ℤ) (b : Bool) :
    specialRegularResidualCharacter ell
        (SpecialPeriods.Threefold.specialRegularFamilyMarkedMeridianClass b) =
      if b then residualY ell else residualX ell := by
  change residualSemidirectHom ell
    (SpecialPeriods.Threefold.specialRegularFamilyMarkedFundamentalGroupEquiv
      (SpecialPeriods.Threefold.specialRegularFamilyMarkedMeridianClass b)) = _
  rw [SpecialPeriods.Threefold.specialRegularFamilyMarkedFundamentalGroupEquiv_meridian]
  rw [residualSemidirectHom_inr]
  cases b <;> simp

/-! ## Exact local descent boundary for the sheared star -/

abbrev LocalOverlap (ell : ℤ) (i : SpecialPeriods.Threefold.Puncture) :=
  (W4W1.CenterFamily.localOverlap ell i).source

theorem localOverlap_source_eq_original (ell : ℤ)
    (i : SpecialPeriods.Threefold.Puncture) :
    (W4W1.CenterFamily.localOverlap ell i).source =
      (SpecialPeriods.Threefold.gluingStar.overlap i).source := by
  rw [W4W1.CenterFamily.localOverlap_source,
    SpecialPeriods.Threefold.gluingStar.source_eq]

theorem originalOverlapSource_iff_patchHomeomorph_mem_regular
    (i : SpecialPeriods.Threefold.Puncture)
    (x : SpecialPeriods.Threefold.localPiece (Option.some i)) :
    x ∈ (SpecialPeriods.Threefold.gluingStar.overlap i).source ↔
      ((SpecialPeriods.Threefold.gluingData.patchHomeomorph (Option.some i) x).val :
          SpecialPeriods.Threefold.Space) ∈
        SpecialPeriods.Threefold.liftedPatch Option.none := by
  rw [SpecialPeriods.Threefold.gluingStar.source_eq]
  change
    SpecialPeriods.Threefold.localBaseMap (Option.some i) x ∈
        SpecialPeriods.Threefold.specialBaseCover.patch Option.none ↔
      SpecialPeriods.Threefold.projection
          (SpecialPeriods.Threefold.gluingData.patchHomeomorph (Option.some i) x).val ∈
        SpecialPeriods.Threefold.specialBaseCover.patch Option.none
  have h := congrArg Subtype.val
    (SpecialPeriods.Threefold.gluingData.patchHomeomorph_projection (Option.some i) x)
  exact Iff.of_eq
    (congrArg
      (fun b : SpecialPeriods.TriangleCompactifiedOrbitSpace =>
        b ∈ SpecialPeriods.Threefold.specialBaseCover.patch Option.none)
      h.symm)

def originalOverlapSourceHomeomorph (i : SpecialPeriods.Threefold.Puncture) :
    (SpecialPeriods.Threefold.gluingStar.overlap i).source ≃ₜ
      SpecialPeriods.Threefold.RegularOverlap i :=
  ((SpecialPeriods.Threefold.gluingData.patchHomeomorph (Option.some i)).subtype
      (originalOverlapSource_iff_patchHomeomorph_mem_regular i)).trans
    (SpecialPeriods.Threefold.overlapAsFillingSubsetHomeomorph i)

def localOverlapHomeomorph (ell : ℤ) (i : SpecialPeriods.Threefold.Puncture) :
    LocalOverlap ell i ≃ₜ SpecialPeriods.Threefold.RegularOverlap i :=
  (Homeomorph.setCongr (localOverlap_source_eq_original ell i)).trans
    (originalOverlapSourceHomeomorph i)

theorem localOverlapHomeomorph_filling (ell : ℤ)
    (i : SpecialPeriods.Threefold.Puncture) (o : LocalOverlap ell i) :
    SpecialPeriods.Threefold.gluingData.patchHomeomorph (Option.some i) o.val =
      SpecialPeriods.Threefold.overlapFillingInclusion i
        (localOverlapHomeomorph ell i o) := by
  rfl

def localOverlapToFilling (ell : ℤ) (i : SpecialPeriods.Threefold.Puncture) :
    C(LocalOverlap ell i, SpecialPeriods.Threefold.localPiece (Option.some i)) :=
  ⟨Subtype.val, continuous_subtype_val⟩

def localOverlapToRegular (ell : ℤ) (i : SpecialPeriods.Threefold.Puncture) :
    C(LocalOverlap ell i, SpecialPeriods.Threefold.SpecialRegularFamily) :=
  ⟨fun x => W4W1.CenterFamily.localOverlap ell i x,
    (W4W1.CenterFamily.localOverlap ell i).continuousOn.domRestrict⟩

def localOverlapFillingHom (ell : ℤ) (i : SpecialPeriods.Threefold.Puncture)
    (o : LocalOverlap ell i) :
    FundamentalGroup (LocalOverlap ell i) o →*
      FundamentalGroup (SpecialPeriods.Threefold.localPiece (Option.some i)) o.val :=
  FundamentalGroup.map (localOverlapToFilling ell i) o

def originalOverlapFillingHomAt (i : SpecialPeriods.Threefold.Puncture)
    (o : SpecialPeriods.Threefold.RegularOverlap i) :
    FundamentalGroup (SpecialPeriods.Threefold.RegularOverlap i) o →*
      FundamentalGroup (SpecialPeriods.Threefold.liftedPatch (Option.some i))
        (SpecialPeriods.Threefold.overlapFillingInclusion i o) :=
  FundamentalGroup.map (SpecialPeriods.Threefold.overlapFillingInclusion i) o

theorem originalOverlapFillingHomAt_surjective (i : SpecialPeriods.Threefold.Puncture)
    (o : SpecialPeriods.Threefold.RegularOverlap i) :
    Function.Surjective (originalOverlapFillingHomAt i o) := by
  let _ := SpecialPeriods.Threefold.liftedPatch_regular_inter_pathConnectedSpace i
  exact
    fundamentalGroup_map_surjective_at_of_pathConnected
      (SpecialPeriods.Threefold.overlapFillingInclusion i)
      (SpecialPeriods.Threefold.regularOverlapPoint i) o
      (SpecialPeriods.Threefold.overlapFillingHom_surjective i)

theorem localOverlapFillingHom_naturality (ell : ℤ)
    (i : SpecialPeriods.Threefold.Puncture) (o : LocalOverlap ell i) :
    (homeomorphFundamentalGroupEquiv
        (SpecialPeriods.Threefold.gluingData.patchHomeomorph (Option.some i)) o.val).toMonoidHom.comp
        (localOverlapFillingHom ell i o) =
      (originalOverlapFillingHomAt i (localOverlapHomeomorph ell i o)).comp
        (homeomorphFundamentalGroupEquiv (localOverlapHomeomorph ell i) o).toMonoidHom := by
  ext gamma
  obtain ⟨p⟩ := gamma
  apply congrArg Path.Homotopic.Quotient.mk
  ext t
  rfl

theorem localOverlapFillingHom_surjective (ell : ℤ)
    (i : SpecialPeriods.Threefold.Puncture) (o : LocalOverlap ell i) :
    Function.Surjective (localOverlapFillingHom ell i o) := by
  let eF := homeomorphFundamentalGroupEquiv
    (SpecialPeriods.Threefold.gluingData.patchHomeomorph (Option.some i)) o.val
  let eO := homeomorphFundamentalGroupEquiv (localOverlapHomeomorph ell i) o
  intro gamma
  obtain ⟨delta, hdelta⟩ :=
    originalOverlapFillingHomAt_surjective i (localOverlapHomeomorph ell i o) (eF gamma)
  obtain ⟨epsilon, rfl⟩ := eO.surjective delta
  refine ⟨epsilon, eF.injective ?_⟩
  exact
    (DFunLike.congr_fun (localOverlapFillingHom_naturality ell i o) epsilon).trans hdelta

def localOverlapRegularHom (ell : ℤ) (i : SpecialPeriods.Threefold.Puncture)
    (o : LocalOverlap ell i) :
    FundamentalGroup (LocalOverlap ell i) o →*
      FundamentalGroup SpecialPeriods.Threefold.SpecialRegularFamily
        (W4W1.CenterFamily.localOverlap ell i o) :=
  FundamentalGroup.map (localOverlapToRegular ell i) o

def overlapResidualCharacter (ell : ℤ) (i : SpecialPeriods.Threefold.Puncture)
    (o : LocalOverlap ell i)
    (tau : Path (W4W1.CenterFamily.localOverlap ell i o)
      SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint) :
    FundamentalGroup (LocalOverlap ell i) o →* ResidualGroup ell :=
  (specialRegularResidualCharacterAt ell tau).comp (localOverlapRegularHom ell i o)

/--
This is the exact local theorem required at one filling: every overlap loop killed by the filling
must also be killed by the regular residual character.  It asks for no classification of either
fundamental group.
-/
def FillingKernelCompatibility (ell : ℤ) (i : SpecialPeriods.Threefold.Puncture)
    (o : LocalOverlap ell i)
    (tau : Path (W4W1.CenterFamily.localOverlap ell i o)
      SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint) : Prop :=
  (localOverlapFillingHom ell i o).ker ≤ (overlapResidualCharacter ell i o tau).ker

def descendHomOfSurjective
    {A B C : Type*} [Group A] [Group B] [Group C]
    (f : A →* B) (hf : Function.Surjective f) (g : A →* C)
    (hfg : ∀ a b, f a = f b → g a = g b) : B →* C where
  toFun b := g (hf b).choose
  map_one' := by
    have h := hfg (hf 1).choose 1 ((hf 1).choose_spec.trans f.map_one.symm)
    simpa using h
  map_mul' b₁ b₂ := by
    have h := hfg (hf (b₁ * b₂)).choose ((hf b₁).choose * (hf b₂).choose) (by
      rw [(hf (b₁ * b₂)).choose_spec, map_mul, (hf b₁).choose_spec, (hf b₂).choose_spec])
    simpa only [map_mul] using h

theorem fibre_constant_of_ker_le
    {A B C : Type*} [Group A] [Group B] [Group C]
    (f : A →* B) (g : A →* C) (hker : f.ker ≤ g.ker) :
    ∀ a b, f a = f b → g a = g b := by
  intro a b hab
  have hk : a * b⁻¹ ∈ f.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hab, mul_inv_cancel]
  have hg := hker hk
  rw [MonoidHom.mem_ker, map_mul, map_inv] at hg
  exact eq_of_mul_inv_eq_one hg

theorem descendHomOfSurjective_comp
    {A B C : Type*} [Group A] [Group B] [Group C]
    (f : A →* B) (hf : Function.Surjective f) (g : A →* C)
    (hfg : ∀ a b, f a = f b → g a = g b) :
    (descendHomOfSurjective f hf g hfg).comp f = g := by
  ext a
  exact hfg (hf (f a)).choose a (hf (f a)).choose_spec

/-- The actual filling character obtained from exactly the kernel-compatibility input. -/
def fillingResidualCharacter (ell : ℤ) (i : SpecialPeriods.Threefold.Puncture)
    (o : LocalOverlap ell i)
    (tau : Path (W4W1.CenterFamily.localOverlap ell i o)
      SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint)
    (hker : FillingKernelCompatibility ell i o tau) :
    FundamentalGroup (SpecialPeriods.Threefold.localPiece (Option.some i)) o.val →*
      ResidualGroup ell :=
  descendHomOfSurjective (localOverlapFillingHom ell i o)
    (localOverlapFillingHom_surjective ell i o) (overlapResidualCharacter ell i o tau)
    (fibre_constant_of_ker_le _ _ hker)

theorem fillingResidualCharacter_comp_overlap (ell : ℤ)
    (i : SpecialPeriods.Threefold.Puncture) (o : LocalOverlap ell i)
    (tau : Path (W4W1.CenterFamily.localOverlap ell i o)
      SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint)
    (hker : FillingKernelCompatibility ell i o tau) :
    (fillingResidualCharacter ell i o tau hker).comp (localOverlapFillingHom ell i o) =
      overlapResidualCharacter ell i o tau :=
  descendHomOfSurjective_comp _ _ _ _

/-! ## Small directional endpoint once the three local characters have been glued -/

def residualBoundaryCokernelEquivZMod (ell : ℤ) :
    ResidualBoundaryCokernel ell ≃+ ZMod (12 * ell + 1).natAbs := by
  have h := S6.TwoExceptionalGluing.gluingCokernelEquivZMod
    (m := 3) (n := 4) (by norm_num) ell (-1) 1
  have hcharge :
      S6.TwoExceptionalGluing.gluingDefect 3 4 ell (-1) 1 = 12 * ell + 1 := by
    simp [S6.TwoExceptionalGluing.gluingDefect]
    ring
  rwa [hcharge] at h

theorem residualBoundaryCokernel_subsingleton_iff (ell : ℤ) :
    Subsingleton (ResidualBoundaryCokernel ell) ↔ ell = 0 := by
  calc
    Subsingleton (ResidualBoundaryCokernel ell) ↔
        Subsingleton (ZMod (12 * ell + 1).natAbs) :=
      (residualBoundaryCokernelEquivZMod ell).toEquiv.subsingleton_congr
    _ ↔ (12 * ell + 1).natAbs = 1 := ZMod.subsingleton_iff
    _ ↔ IsUnit (12 * ell + 1) := Int.isUnit_iff_natAbs_eq.symm
    _ ↔ ell = 0 := by
      constructor
      · intro h
        rcases Int.isUnit_iff.mp h with h | h <;> linarith
      · rintro rfl
        norm_num

theorem residualBoundaryCokernel_subsingleton_of_simplyConnected_of_character
    (ell : ℤ) (x : W4W1.CenterFamily.CenterSpace ell)
    (χ : FundamentalGroup (W4W1.CenterFamily.CenterSpace ell) x →* ResidualGroup ell)
    (hχ : Function.Surjective χ)
    (hsc : SimplyConnectedSpace (W4W1.CenterFamily.CenterSpace ell)) :
    Subsingleton (ResidualBoundaryCokernel ell) := by
  let _ : SimplyConnectedSpace (W4W1.CenterFamily.CenterSpace ell) := hsc
  exact hχ.subsingleton

theorem ell_eq_zero_of_simplyConnected_of_character
    (ell : ℤ) (x : W4W1.CenterFamily.CenterSpace ell)
    (χ : FundamentalGroup (W4W1.CenterFamily.CenterSpace ell) x →* ResidualGroup ell)
    (hχ : Function.Surjective χ)
    (hsc : SimplyConnectedSpace (W4W1.CenterFamily.CenterSpace ell)) :
    ell = 0 :=
  (residualBoundaryCokernel_subsingleton_iff ell).mp
    (residualBoundaryCokernel_subsingleton_of_simplyConnected_of_character ell x χ hχ hsc)

theorem w3_of_simplyConnected_of_character
    (ell : ℤ) (x : W4W1.CenterFamily.CenterSpace ell)
    (χ : FundamentalGroup (W4W1.CenterFamily.CenterSpace ell) x →* ResidualGroup ell)
    (hχ : Function.Surjective χ)
    (hsc : SimplyConnectedSpace (W4W1.CenterFamily.CenterSpace ell)) :
    W4W1.W3 ell :=
  (CenterBoundary.paperRelationMatrix_isUnit_iff ell).2
    (ell_eq_zero_of_simplyConnected_of_character ell x χ hχ hsc)

theorem w2_to_w3_of_character
    (ell : ℤ) (P : ThreeColumnPage.Data ℤ)
    (x : W4W1.CenterFamily.CenterSpace ell)
    (χ : FundamentalGroup (W4W1.CenterFamily.CenterSpace ell) x →* ResidualGroup ell)
    (hχ : Function.Surjective χ) :
    W4W1.W2 (W4W1.CenterFamily.CenterSpace ell) P → W4W1.W3 ell := by
  intro hW2
  exact w3_of_simplyConnected_of_character ell x χ hχ hW2.1

end W4W1.CenterResidualCharacter
