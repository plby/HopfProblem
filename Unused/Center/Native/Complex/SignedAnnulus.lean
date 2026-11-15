/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Center.Native.Complex.MarkedAttachment
import Unused.Lib.Topology.MappingTorus.CovariantTranslation
import Unused.Lib.Topology.MappingTorus.PositiveGenerator
import Lib.Topology.Gluing.EndIsotopy
import Center.Native.Complex.CompletedCuspComparison

/-!
# The signed annular comparison at common height

The affine cusp map `g₀(x) = M₀ x + c₀` of the fibre torus is a homeomorphism, and the native
mapping torus `(T⁴ × ℝ)/((x, s) ~ (g₀ x, s + 1))` is the mapping torus of `g₀⁻¹` in the positive
generator convention. The negative `E = -δ` of the boundary defect `δ` of the annular comparison is
covariant, `E(s + 1, r) = M₀ E(s, r)`, so the translations `([x, s], r) ↦ ([x - u E(s, r), s], r)`
form a continuous one-parameter group of homeomorphisms of the boundary annulus over the circle;
at `u = 1` it is the boundary comparison.
-/

noncomputable section
open Set Function _root_.Topology Manifold
open scoped ContDiff Matrix

namespace Center.Native.Complex.FixedCarrier
open Center.Native
open ComplexGeometry

/-- The affine cusp map `x ↦ M₀ x + c₀` of the fibre torus as a homeomorphism. -/
def nativeAffineHomeomorph : Torus 4 ≃ₜ Torus 4 where
  toFun := cuspMap
  invFun x := intAct M₀inv (x-cuspShiftTorus)
  left_inv := by
    intro x
    simp only [cuspMap, add_sub_cancel_right, ← intAct_mul, M₀inv_mul_M₀, intAct_one]
  right_inv := by
    intro x
    simp only [cuspMap, ← intAct_mul, M₀_mul_M₀inv, intAct_one, sub_add_cancel]
  continuous_toFun := (continuous_intAct M₀).add continuous_const
  continuous_invFun := (continuous_intAct M₀inv).comp (continuous_id.sub continuous_const)

/-- The powers of the gluing map: `(x, s) ↦ (g₀ⁿ x, s + n)`. -/
private theorem glueHomeo_zpow (n : ℤ) (p : Torus 4 × ℝ) :
    (glueHomeo ^ n) p = ((nativeAffineHomeomorph ^ n) p.1, p.2 + n) := by
  induction n using Int.induction_on generalizing p with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, zpow_add_one, Homeomorph.mul_apply, Homeomorph.mul_apply, ih]
    simp only [glueHomeo_apply]
    refine Prod.ext rfl ?_
    push_cast
    ring
  | pred n ih =>
    rw [zpow_sub_one, zpow_sub_one, Homeomorph.mul_apply, Homeomorph.mul_apply, ih]
    refine Prod.ext rfl ?_
    change p.2 - 1 + ((-(n:ℤ) : ℤ) : ℝ) = p.2 + ((-(n:ℤ) - 1 : ℤ) : ℝ)
    push_cast
    ring

/-- Two points of `T⁴ × ℝ` have the same image in the native mapping torus exactly when they differ
by a power of the positive generator. -/
private theorem mappingTorus_mk_eq_iff (x y : Torus 4 × ℝ) :
    (Quotient.mk'' x : Center.Native.MappingTorus) = Quotient.mk'' y ↔
      ∃ n : ℤ, y.1 = (nativeAffineHomeomorph ^ n) x.1 ∧ y.2 = x.2 + (n : ℝ) := by
  rw [Quotient.eq'', MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨g, k, rfl⟩, hg⟩
    simp only [glueAction, zpowersHom_apply] at hg
    change (glueHomeo ^ k.toAdd) y = x at hg
    rw [glueHomeo_zpow] at hg
    refine ⟨-k.toAdd, ?_, ?_⟩
    · rw [← hg]
      change y.1 = ((nativeAffineHomeomorph ^ (-k.toAdd)) * (nativeAffineHomeomorph ^ k.toAdd)) y.1
      rw [← zpow_add, neg_add_cancel, zpow_zero]
      rfl
    · rw [← hg]
      push_cast
      ring
  · rintro ⟨n, h1, h2⟩
    refine ⟨⟨glueAction (Multiplicative.ofAdd (-n)), ⟨_, rfl⟩⟩, ?_⟩
    change (glueHomeo ^ (-n)) y = x
    rw [glueHomeo_zpow, h1, h2]
    refine Prod.ext ?_ ?_
    · change ((nativeAffineHomeomorph ^ (-n)) * (nativeAffineHomeomorph ^ n)) x.1 = x.1
      rw [← zpow_add, neg_add_cancel, zpow_zero]
      rfl
    · push_cast
      ring

/-- The native mapping torus as the mapping torus of `g₀⁻¹` with positive generator `g₀`. -/
def nativeConventionBridge : Center.Native.MappingTorus ≃ₜ
    _root_.MappingTorus.Torus nativeAffineHomeomorph.symm :=
  MappingTorus.homeomorphOfPositiveGenerator nativeAffineHomeomorph
    (fun p : Torus 4 × ℝ => (Quotient.mk'' p : Center.Native.MappingTorus))
    (by exact ToricCap.isOpenQuotientMap_mappingTorus_mk) (by exact mappingTorus_mk_eq_iff)

/-- The bridge on representatives: `[(x, s)] ↦ [s, x]`. -/
theorem nativeConventionBridge_mk (x : Torus 4) (s : ℝ) :
    nativeConventionBridge (Quotient.mk'' (x,s)) =
      _root_.MappingTorus.mk nativeAffineHomeomorph.symm (s,x) :=
  (MappingTorus.homeomorphOfPositiveGenerator_spec nativeAffineHomeomorph
    (fun p : Torus 4 × ℝ => (Quotient.mk'' p : Center.Native.MappingTorus))
    ToricCap.isOpenQuotientMap_mappingTorus_mk mappingTorus_mk_eq_iff).1 x s

/-- The circle coordinate of the bridge is the native circle coordinate. -/
private theorem base_nativeConventionBridge (m : Center.Native.MappingTorus) :
    _root_.MappingTorus.base nativeAffineHomeomorph.symm (nativeConventionBridge m) = mtProj m := by
  induction m using Quotient.inductionOn' with
  | h p =>
    obtain ⟨x, s⟩ := p
    rw [nativeConventionBridge_mk, _root_.MappingTorus.base_mk]
    rfl

/-- The negative of the boundary defect of the annular comparison. -/
def signedResidual (c : ℂ) (R s r : ℝ) : Center.Native.E 4 :=
  -Center.Native.Complex.nativeBoundaryDelta c R s r

/-- The negative boundary defect is covariant: `E(s + 1, r) = M₀ E(s, r)`. -/
theorem signedResidual_covariance (c : ℂ)
    (P : Center.Native.Complex.NativeAnnularParameters c) (s : ℝ) (r : Ioo P.inner P.outer) :
    signedResidual c P.R (s+1) r.val = (realMat M₀).mulVec (signedResidual c P.R s r.val) := by
  have h := sub_eq_zero.mp (Center.Native.Complex.nativeBoundaryDelta_defect P s r)
  rw [signedResidual, signedResidual, Matrix.mulVec_neg, h]
  rfl

section DirectIsotopy

variable {c : ℂ} (hc : Center.Native.Complex.AdmissibleConstant c)
  (P : Center.Native.Complex.NativeAnnularParameters c)

/-- The quotient map `ℝ⁴ → T⁴` as an additive map. -/
private def torusHom : Center.Native.E 4 →+ Torus 4 where
  toFun := toTorus
  map_zero' := toTorus_zero
  map_add' := toTorus_add

/-- The action of `M₀` on the fibre torus as a continuous additive automorphism. -/
private def torusLinear : ContinuousAddEquiv (Torus 4) (Torus 4) where
  toFun := intAct M₀
  invFun := intAct M₀inv
  left_inv x := by simp only [← intAct_mul, M₀inv_mul_M₀, intAct_one]
  right_inv x := by simp only [← intAct_mul, M₀_mul_M₀inv, intAct_one]
  map_add' := intAct_add M₀
  continuous_toFun := continuous_intAct M₀
  continuous_invFun := continuous_intAct M₀inv

private theorem torusLinear_hom (v : Center.Native.E 4) :
    torusLinear (torusHom v) = torusHom (Center.Native.Complex.nativePeripheralLinear v) := by
  change intAct M₀ (toTorus v) = toTorus ((realMat M₀).mulVec v)
  rw [intAct_toTorus]
  rfl

/-- The affine cusp map in the form `L + π c₀`. -/
private abbrev affineForm : Torus 4 ≃ₜ Torus 4 :=
  _root_.MappingTorus.covariantAffineHomeomorph torusHom torusLinear paperData.cuspShift

/-- The bridge on representatives, in both directions, for the affine form. -/
private theorem bridge_spec :
    (∀ x s, nativeConventionBridge (Quotient.mk'' (x,s)) =
      _root_.MappingTorus.mk affineForm.symm (s,x)) ∧
    (∀ x s, nativeConventionBridge.symm (_root_.MappingTorus.mk affineForm.symm (s,x)) =
      Quotient.mk'' (x,s)) := by
  obtain ⟨h1, h2, -⟩ := MappingTorus.homeomorphOfPositiveGenerator_spec nativeAffineHomeomorph
    (fun p : Torus 4 × ℝ => (Quotient.mk'' p : Center.Native.MappingTorus))
    ToricCap.isOpenQuotientMap_mappingTorus_mk mappingTorus_mk_eq_iff
  exact ⟨h1, h2⟩

/-- The covariant section `-E = δ` of the boundary defect. -/
private def residualSection : ℝ × Ioo P.inner P.outer → Center.Native.E 4 :=
  fun p => -signedResidual c P.R p.1 p.2.val

include hc in
private theorem residualSection_continuous : Continuous (residualSection P) := by
  have h := Center.Native.Complex.nativeBoundaryDelta_continuous P hc
  unfold residualSection signedResidual
  exact h.neg.neg

private theorem residualSection_covariant (s : ℝ) (r : Ioo P.inner P.outer) :
    residualSection P (s+1,r) = Center.Native.Complex.nativePeripheralLinear (residualSection P (s,r)) := by
  change -signedResidual c P.R (s+1) r.val =
    Center.Native.Complex.nativePeripheralLinear (-signedResidual c P.R s r.val)
  rw [signedResidual_covariance c P s r, map_neg]
  rfl

/-- The covariant translations of the boundary annulus, in the coordinates of the affine form. -/
@[irreducible] private def formTranslation (u : ℝ) :
    (_root_.MappingTorus.Torus affineForm.symm × Ioo P.inner P.outer) ≃ₜ
      (_root_.MappingTorus.Torus affineForm.symm × Ioo P.inner P.outer) :=
  _root_.MappingTorus.covariantTranslation torusHom Center.Native.Complex.nativePeripheralLinear
    torusLinear paperData.cuspShift continuous_toTorus torusLinear_hom (residualSection P)
    (residualSection_continuous hc P) (residualSection_covariant P) u

private theorem formTranslation_spec :
    (∀ u s x r, formTranslation hc P u (_root_.MappingTorus.mk affineForm.symm (s,x), r) =
      (_root_.MappingTorus.mk affineForm.symm (s, x + toTorus (u • residualSection P (s,r))), r)) ∧
    (∀ u, (formTranslation hc P u).symm = formTranslation hc P (-u)) ∧
    formTranslation hc P 0 = Homeomorph.refl _ ∧
    Continuous (fun p : ℝ × (_root_.MappingTorus.Torus affineForm.symm × Ioo P.inner P.outer) =>
      formTranslation hc P p.1 p.2) ∧
    Continuous (fun p : ℝ × (_root_.MappingTorus.Torus affineForm.symm × Ioo P.inner P.outer) =>
      (formTranslation hc P p.1).symm p.2) ∧
    ∀ u p, (formTranslation hc P u p).2 = p.2 := by
  unfold formTranslation
  obtain ⟨hI, hsymm, h0, -, hjoint, hjoint', hZ, -⟩ :=
    _root_.MappingTorus.covariantTranslation_spec torusHom Center.Native.Complex.nativePeripheralLinear
      torusLinear paperData.cuspShift continuous_toTorus torusLinear_hom (residualSection P)
      (residualSection_continuous hc P) (residualSection_covariant P)
  exact ⟨hI, hsymm, h0, hjoint, hjoint', hZ⟩

/-- The boundary annulus in the coordinates of the affine form. -/
private def annulusBridge :
    Center.Native.Complex.NativeBoundaryAnnulus P ≃ₜ
      (_root_.MappingTorus.Torus affineForm.symm × Ioo P.inner P.outer) :=
  nativeConventionBridge.prodCongr (Homeomorph.refl _)

end DirectIsotopy

/-- The translations `([x, s], r) ↦ ([x - u E(s, r), s], r)` of the boundary annulus. -/
def directAnnularIsotopy {c : ℂ} (hc : Center.Native.Complex.AdmissibleConstant c)
    (P : Center.Native.Complex.NativeAnnularParameters c) (u : ℝ) :
    Center.Native.Complex.NativeBoundaryAnnulus P ≃ₜ Center.Native.Complex.NativeBoundaryAnnulus P :=
  ((annulusBridge P).trans (formTranslation hc P u)).trans (annulusBridge P).symm

/-- The translations: representative formula, inverse at `-u`, identity at `0`, the boundary
comparison at `1`, joint continuity with the inverse, and preservation of radius and circle
coordinate. -/
theorem directAnnularIsotopy_spec {c : ℂ} (hc : Center.Native.Complex.AdmissibleConstant c)
    (P : Center.Native.Complex.NativeAnnularParameters c) :
    (∀ u s x (r : Ioo P.inner P.outer),
      directAnnularIsotopy hc P u (Center.Native.Complex.nativeBoundaryMk s x,r) =
        (Center.Native.Complex.nativeBoundaryMk s (x-u • signedResidual c P.R s r.val),r)) ∧
    (∀ u, (directAnnularIsotopy hc P u).symm=directAnnularIsotopy hc P (-u)) ∧
    directAnnularIsotopy hc P 0=Homeomorph.refl _ ∧
    directAnnularIsotopy hc P 1=Center.Native.Complex.nativeBoundaryComparison P hc ∧
    Continuous (fun p : ℝ × Center.Native.Complex.NativeBoundaryAnnulus P => directAnnularIsotopy hc P p.1 p.2) ∧
    Continuous (fun p : ℝ × Center.Native.Complex.NativeBoundaryAnnulus P => (directAnnularIsotopy hc P p.1).symm p.2) ∧
    (∀ u p, (directAnnularIsotopy hc P u p).2=p.2) ∧
    ∀ u p, _root_.MappingTorus.base nativeAffineHomeomorph.symm
      (nativeConventionBridge (directAnnularIsotopy hc P u p).1) =
        _root_.MappingTorus.base nativeAffineHomeomorph.symm (nativeConventionBridge p.1) := by
  obtain ⟨hI, hsymm, h0, hjoint, hjoint', hZ⟩ := formTranslation_spec hc P
  obtain ⟨hB, hB'⟩ := bridge_spec
  have hform : ∀ u s x (r : Ioo P.inner P.outer),
      directAnnularIsotopy hc P u (Center.Native.Complex.nativeBoundaryMk s x,r) =
        (Center.Native.Complex.nativeBoundaryMk s (x-u • signedResidual c P.R s r.val),r) := by
    intro u s x r
    change (annulusBridge P).symm (formTranslation hc P u
      (nativeConventionBridge (Quotient.mk'' (toTorus x, s)), r)) = _
    rw [hB, hI]
    change (nativeConventionBridge.symm (_root_.MappingTorus.mk affineForm.symm
      (s, toTorus x + toTorus (u • residualSection P (s, r)))), r) = _
    rw [hB', ← toTorus_add]
    refine Prod.ext ?_ rfl
    change (Quotient.mk'' (toTorus _, s) : Center.Native.MappingTorus) = Quotient.mk'' (toTorus _, s)
    congr 3
    simp only [residualSection, smul_neg, sub_eq_add_neg]
  have hsymm' : ∀ u, (directAnnularIsotopy hc P u).symm = directAnnularIsotopy hc P (-u) := by
    intro u
    refine Homeomorph.ext fun p => ?_
    change (annulusBridge P).symm ((formTranslation hc P u).symm (annulusBridge P p)) =
      (annulusBridge P).symm ((formTranslation hc P (-u)) (annulusBridge P p))
    rw [show (formTranslation hc P u).symm = formTranslation hc P (-u) from hsymm u]
  have hcircle : ∀ u p, mtProj (directAnnularIsotopy hc P u p).1 = mtProj p.1 := by
    rintro u ⟨m, r⟩
    obtain ⟨s, x, rfl⟩ := Center.Native.Complex.nativeBoundaryMk_surjective m
    rw [hform]
    rfl
  refine ⟨hform, hsymm', ?_, ?_, ?_, ?_, ?_, fun u p => ?_⟩
  · refine Homeomorph.ext fun p => ?_
    change (annulusBridge P).symm (formTranslation hc P 0 (annulusBridge P p)) = p
    rw [show formTranslation hc P 0 = Homeomorph.refl _ from h0]
    exact (annulusBridge P).symm_apply_apply p
  · refine Homeomorph.ext fun ⟨m, r⟩ => ?_
    obtain ⟨s, x, rfl⟩ := Center.Native.Complex.nativeBoundaryMk_surjective m
    rw [hform, Center.Native.Complex.nativeBoundaryComparison_identity, one_smul, signedResidual,
      sub_neg_eq_add]
  · exact (annulusBridge P).symm.continuous.comp (hjoint.comp
      (continuous_fst.prodMk ((annulusBridge P).continuous.comp continuous_snd)))
  · have : (fun p : ℝ × Center.Native.Complex.NativeBoundaryAnnulus P =>
        (directAnnularIsotopy hc P p.1).symm p.2) =
        fun p => (annulusBridge P).symm ((formTranslation hc P p.1).symm (annulusBridge P p.2)) :=
      rfl
    rw [this]
    exact (annulusBridge P).symm.continuous.comp (hjoint'.comp
      (continuous_fst.prodMk ((annulusBridge P).continuous.comp continuous_snd)))
  · intro u p
    change ((annulusBridge P).symm (formTranslation hc P u (annulusBridge P p))).2 = p.2
    exact hZ u (annulusBridge P p)
  · rw [base_nativeConventionBridge, base_nativeConventionBridge]
    exact hcircle u p


end Center.Native.Complex.FixedCarrier
end
