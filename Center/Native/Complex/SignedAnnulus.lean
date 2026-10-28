/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.MarkedAttachment
import Lib.Topology.MappingTorus.CovariantTranslation
import Lib.Geometry.Complex.Cusp.FrameResidual
import Center.Native.Complex.CuspFraming
import Lib.Topology.Gluing.EndIsotopy

/-!
# The signed annular comparison at common height

The affine cusp map `g₀(x) = M₀ x + c₀` of the fibre torus is a homeomorphism, and the native
mapping torus `(T⁴ × ℝ)/((x, s) ~ (g₀ x, s + 1))` is the mapping torus of `g₀⁻¹` in the positive
generator convention. The negative `E = -δ` of the boundary defect `δ` of the annular comparison is
covariant, `E(s + 1, r) = M₀ E(s, r)`, so the translations `([x, s], r) ↦ ([x - u E(s, r), s], r)`
form a continuous one-parameter group of homeomorphisms of the boundary annulus over the circle;
at `u = 1` it is the boundary comparison.

For a common-height comparison with attachment radius `a`, the end point of physical radius
`r < a` and the collar point at height radius `F(r) = exp (-2π/r)` have the same height under the
attaching map and the comparison; reading the comparison of the collar back in the end gives a
homeomorphism `Ξ_r` of the mapping torus over the circle, continuous with its inverse in `(r, x)`.
On the prescribed annulus `Ξ_r` is the boundary comparison, hence isotopic to the identity over the
circle at one radius inside the annulus.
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

set_option linter.unusedVariables false in
/-- The negative boundary defect is covariant: `E(s + 1, r) = M₀ E(s, r)`. -/
theorem signedResidual_covariance (c : ℂ) (hc : Center.Native.Complex.AdmissibleConstant c)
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

private theorem affineForm_eq : affineForm = nativeAffineHomeomorph :=
  Homeomorph.ext fun _ => rfl

/-- The native mapping torus as the mapping torus of the inverse of the affine form. -/
private def formBridge : Center.Native.MappingTorus ≃ₜ _root_.MappingTorus.Torus affineForm.symm :=
  MappingTorus.homeomorphOfPositiveGenerator affineForm
    (fun p : Torus 4 × ℝ => (Quotient.mk'' p : Center.Native.MappingTorus))
    ToricCap.isOpenQuotientMap_mappingTorus_mk (affineForm_eq ▸ mappingTorus_mk_eq_iff)

private theorem formBridge_spec :
    (∀ x s, formBridge (Quotient.mk'' (x,s)) = _root_.MappingTorus.mk affineForm.symm (s,x)) ∧
    (∀ x s, formBridge.symm (_root_.MappingTorus.mk affineForm.symm (s,x)) = Quotient.mk'' (x,s)) := by
  obtain ⟨h1, h2, -⟩ := MappingTorus.homeomorphOfPositiveGenerator_spec affineForm
    (fun p : Torus 4 × ℝ => (Quotient.mk'' p : Center.Native.MappingTorus))
    ToricCap.isOpenQuotientMap_mappingTorus_mk (affineForm_eq ▸ mappingTorus_mk_eq_iff)
  exact ⟨h1, h2⟩

/-- The covariant section `-E = δ` of the boundary defect. -/
private def residualSection : ℝ × Ioo P.inner P.outer → Center.Native.E 4 :=
  fun p => -signedResidual c P.R p.1 p.2.val

include hc in
private theorem residualSection_continuous : Continuous (residualSection P) := by
  have h := Center.Native.Complex.nativeBoundaryDelta_continuous P hc
  unfold residualSection signedResidual
  exact h.neg.neg

include hc in
private theorem residualSection_covariant (s : ℝ) (r : Ioo P.inner P.outer) :
    residualSection P (s+1,r) = Center.Native.Complex.nativePeripheralLinear (residualSection P (s,r)) := by
  change -signedResidual c P.R (s+1) r.val =
    Center.Native.Complex.nativePeripheralLinear (-signedResidual c P.R s r.val)
  rw [signedResidual_covariance c hc P s r, map_neg]
  rfl

/-- The covariant translations of the boundary annulus, in the coordinates of the affine form. -/
@[irreducible] private def formTranslation (u : ℝ) :
    (_root_.MappingTorus.Torus affineForm.symm × Ioo P.inner P.outer) ≃ₜ
      (_root_.MappingTorus.Torus affineForm.symm × Ioo P.inner P.outer) :=
  _root_.MappingTorus.covariantTranslation torusHom Center.Native.Complex.nativePeripheralLinear
    torusLinear paperData.cuspShift continuous_toTorus torusLinear_hom (residualSection P)
    (residualSection_continuous hc P) (residualSection_covariant hc P) u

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
      (residualSection_continuous hc P) (residualSection_covariant hc P)
  exact ⟨hI, hsymm, h0, hjoint, hjoint', hZ⟩

/-- The boundary annulus in the coordinates of the affine form. -/
private def annulusBridge :
    Center.Native.Complex.NativeBoundaryAnnulus P ≃ₜ
      (_root_.MappingTorus.Torus affineForm.symm × Ioo P.inner P.outer) :=
  formBridge.prodCongr (Homeomorph.refl _)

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
  obtain ⟨hB, hB'⟩ := formBridge_spec
  have hform : ∀ u s x (r : Ioo P.inner P.outer),
      directAnnularIsotopy hc P u (Center.Native.Complex.nativeBoundaryMk s x,r) =
        (Center.Native.Complex.nativeBoundaryMk s (x-u • signedResidual c P.R s r.val),r) := by
    intro u s x r
    change (annulusBridge P).symm (formTranslation hc P u
      (formBridge (Quotient.mk'' (toTorus x, s)), r)) = _
    rw [hB, hI]
    change (formBridge.symm (_root_.MappingTorus.mk affineForm.symm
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

/-- The end point of physical radius `r < a` of the native end. -/
def initialEnd {c : ℂ} {hc : Center.Native.Complex.AdmissibleConstant c}
    (C : Center.Native.Complex.CuspFilling.NativeFilledComparison c hc) :
    Center.Native.MappingTorus × Ioo (0:ℝ) C.attachment.radius → OpenCenter :=
  fun p => toricCuspCap.cuspEnd (p.1,⟨p.2.val,by exact ⟨p.2.2.1, p.2.2.2.trans C.attachment.less_one⟩⟩)

/-- The collar point at height radius `F(r) = exp (-2π/r)` over the end point of radius `r < a`. -/
def initialCollar {c : ℂ} {hc : Center.Native.Complex.AdmissibleConstant c}
    (C : Center.Native.Complex.CuspFilling.NativeFilledComparison c hc) :
    Center.Native.MappingTorus × Ioo (0:ℝ) C.attachment.radius →
      Center.Native.Complex.NativeFilledNeighborhood C.attachment.filling.radius :=
  fun p => ⟨ToricCap.collar (p.1,Center.Native.Complex.CuspFilling.commonHeightCollarRadius
    ⟨p.2.val,by exact ⟨p.2.2.1, p.2.2.2.trans C.attachment.less_one⟩⟩),by
      rw [ToricCap.norm_capHeight_collar, C.attachment.common_radius]
      exact Center.Native.Complex.CuspFilling.commonHeightRadius_strictMono p.2.2.1
        (p.2.2.1.trans p.2.2.2) p.2.2.2⟩

section Discrepancy

open Center.Native.Complex.CuspFilling
open Center.Native.ToricCap (collar capHeight norm_capHeight_collar exists_collar_eq
  capHeight_collar_ne_zero capHeight_collar_mk collar_isOpenEmbedding continuous_collar)
attribute [local instance] Center.Native.Complex.C5CorrectedFilling.topology

variable {c : ℂ} {hc : Center.Native.Complex.AdmissibleConstant c}

/-- The radius `r < a` as a collar radius. -/
private def toCollar {a : ℝ} (ha : a < 1) (r : Ioo (0:ℝ) a) : Center.Native.Collar :=
  ⟨r.val, r.2.1, r.2.2.trans ha⟩

private theorem toCollar_isOpenEmbedding {a : ℝ} (ha : a < 1) : IsOpenEmbedding (toCollar ha) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact Continuous.subtype_mk continuous_subtype_val _
  · intro x y h; exact Subtype.ext (congrArg (fun z : Center.Native.Collar => z.val) h)
  · exact isOpen_Ioo.isOpenMap_subtype_val.codRestrict _

/-- The native end at a horocyclic boundary point is the orbit of the horocyclic point. -/
private theorem cuspEnd_boundaryMk (θ : ℝ) (x : Center.Native.E 4) (t : Center.Native.Collar) :
    toricCuspCap.cuspEnd (nativeBoundaryMk θ x, t) =
      openCenterMk (horoPoint (1/2) (by norm_num) θ t, x) := by
  have hR : (0:ℝ) < 1/2 := by norm_num
  let p := horoCoordInv (1/2) hR ((x, θ), t)
  have he : cuspEndHomeo (1/2) hR (cuspEndMk (1/2) p) = (nativeBoundaryMk θ x, t) := by
    change torusProj (horoCoordFun (1/2) hR (horoCoordInv (1/2) hR ((x, θ), t))) = _
    rw [horoCoordFun_horoCoordInv]
    rfl
  change Center.Native.cuspEnd (1/2) hR (nativeBoundaryMk θ x, t) = openCenterMk p.val
  rw [← he]
  exact cuspEnd_cuspEndHomeo (1/2) hR p

/-- Equal cap heights on the collar have equal circle coordinates. -/
private theorem mtProj_eq_of_capHeight (m m' : Center.Native.MappingTorus)
    (t t' : Center.Native.Collar) (h : capHeight (collar (m, t)) = capHeight (collar (m', t'))) :
    mtProj m = mtProj m' := by
  obtain ⟨θ, x, rfl⟩ := nativeBoundaryMk_surjective m
  obtain ⟨θ', x', rfl⟩ := nativeBoundaryMk_surjective m'
  rw [nativeBoundaryMk, nativeBoundaryMk, capHeight_collar_mk, capHeight_collar_mk] at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have him := congrArg Complex.im hn
  simp only [Complex.add_im, ToricCap.logHeight_im, Complex.mul_im, Complex.intCast_re,
    Complex.intCast_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.re_ofNat, Complex.im_ofNat] at him
  have hθ : θ = θ' + n := by
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    apply mul_left_cancel₀ hpi
    linarith
  change ((θ : ℝ) : Circle₁) = ((θ' : ℝ) : Circle₁)
  rw [hθ, circle₁_coe_add_int]

/-- The filling height of the attaching map at the end point of radius `r` is the cap height of
the collar at height radius `exp (-2π/r)`. -/
private theorem height_map (A : NativeAttachment c hc)
    (q : Center.Native.MappingTorus × Center.Native.Collar) (hq : (q.2 : ℝ) < A.radius) :
    (A.filling.height (A.map ⟨toricCuspCap.cuspEnd q, q, hq, rfl⟩).val).val =
      capHeight (collar (q.1, commonHeightCollarRadius q.2)) := by
  obtain ⟨m, t⟩ := q
  obtain ⟨θ, x, rfl⟩ := nativeBoundaryMk_surjective m
  set z := horoPoint (1/2) (by norm_num) θ t with hz
  have hpar : cuspParameter z = (θ : ℂ) + Complex.I * ((1 / t.val : ℝ) : ℂ) := by
    rw [cuspParameter, hz, cuspCoord_horoPoint]
    push_cast
    ring
  have hzim : 1 / A.radius < (cuspParameter z).im := by
    rw [hpar]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add]
    exact one_div_lt_one_div_of_lt t.2.1 hq
  have hw : (⟨toricCuspCap.cuspEnd (nativeBoundaryMk θ x, t), (nativeBoundaryMk θ x, t),
      hq, rfl⟩ : nativeEndOpen A.radius) =
      ⟨openCenterMk (z, x), nativeEndOpen_mk_mem A.radius A.positive A.less_one z x hzim⟩ :=
    Subtype.ext (cuspEnd_boundaryMk θ x t)
  rw [hw, ← A.filling.punctured_over_disc, A.exponential z x hzim]
  change cuspExponential z = _
  rw [nativeBoundaryMk, capHeight_collar_mk, cuspExponential, hpar]
  unfold ToricCap.logHeight commonHeightCollarRadius commonHeightRadius
  change _ = Complex.exp ((Real.log (Real.exp (-2*Real.pi/t.val)) : ℂ) + _)
  rw [Real.log_exp]
  congr 1
  push_cast
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have ht : (t.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr t.2.1.ne'
  field_simp
  ring_nf
  simp [Complex.I_sq]
  ring

variable (C : NativeFilledComparison c hc)

private theorem continuous_commonHeightCollarRadius : Continuous commonHeightCollarRadius :=
  Continuous.subtype_mk (Real.continuous_exp.comp
    (continuous_const.div continuous_subtype_val fun r => r.2.1.ne')) _

private theorem continuous_initialEnd : Continuous (initialEnd C) :=
  toricCuspCap.cuspEnd_isOpenEmbedding.continuous.comp
    (continuous_fst.prodMk ((toCollar_isOpenEmbedding C.attachment.less_one).continuous.comp
      continuous_snd))

private theorem continuous_initialCollar : Continuous (initialCollar C) :=
  Continuous.subtype_mk (continuous_collar.comp (continuous_fst.prodMk
    (continuous_commonHeightCollarRadius.comp
      ((toCollar_isOpenEmbedding C.attachment.less_one).continuous.comp continuous_snd)))) _

private theorem initialCollar_ne (z : Center.Native.MappingTorus × Ioo (0:ℝ) C.attachment.radius) :
    (C.attachment.filling.height (C.comparison (initialCollar C z))).val ≠ 0 := by
  rw [C.height]; exact capHeight_collar_ne_zero _

/-- The end point attached to the comparison of the collar point. -/
private def endPoint (z : Center.Native.MappingTorus × Ioo (0:ℝ) C.attachment.radius) :
    nativeEndOpen C.attachment.radius :=
  C.attachment.map.symm ⟨C.comparison (initialCollar C z), initialCollar_ne C z⟩

private theorem continuous_endPoint : Continuous (endPoint C) :=
  C.attachment.map.symm.continuous.comp (Continuous.subtype_mk
    (C.comparison.continuous.comp (continuous_initialCollar C)) _)

private theorem endPoint_mem (z : Center.Native.MappingTorus × Ioo (0:ℝ) C.attachment.radius) :
    (endPoint C z).val ∈ range toricCuspCap.cuspEnd :=
  image_subset_range _ _ (endPoint C z).2

/-- The end coordinates of the end point. -/
private def endParam (z : Center.Native.MappingTorus × Ioo (0:ℝ) C.attachment.radius) :
    Center.Native.MappingTorus × Center.Native.Collar :=
  toricCuspCap.cuspEnd_isOpenEmbedding.isEmbedding.toHomeomorph.symm
    ⟨(endPoint C z).val, endPoint_mem C z⟩

private theorem continuous_endParam : Continuous (endParam C) :=
  toricCuspCap.cuspEnd_isOpenEmbedding.isEmbedding.toHomeomorph.symm.continuous.comp
    (Continuous.subtype_mk (continuous_subtype_val.comp (continuous_endPoint C)) _)

private theorem cuspEnd_endParam (z : Center.Native.MappingTorus × Ioo (0:ℝ) C.attachment.radius) :
    toricCuspCap.cuspEnd (endParam C z) = (endPoint C z).val :=
  congrArg Subtype.val
    (toricCuspCap.cuspEnd_isOpenEmbedding.isEmbedding.toHomeomorph.apply_symm_apply _)

/-- The end coordinates keep the radius and the circle coordinate. -/
private theorem endParam_spec (z : Center.Native.MappingTorus × Ioo (0:ℝ) C.attachment.radius) :
    endParam C z = ((endParam C z).1, toCollar C.attachment.less_one z.2) ∧
      mtProj (endParam C z).1 = mtProj z.1 := by
  set q := endParam C z with hqdef
  have hq : toricCuspCap.cuspEnd q = (endPoint C z).val := cuspEnd_endParam C z
  have hqa : (q.2 : ℝ) < C.attachment.radius := by
    obtain ⟨q', hq', heq⟩ := (endPoint C z).2
    rw [← hq] at heq
    rw [← toricCuspCap.cuspEnd_isOpenEmbedding.injective heq]
    exact hq'
  have hmap : C.attachment.map ⟨toricCuspCap.cuspEnd q, q, hqa, rfl⟩ =
      ⟨C.comparison (initialCollar C z), initialCollar_ne C z⟩ := by
    have : (⟨toricCuspCap.cuspEnd q, q, hqa, rfl⟩ : nativeEndOpen C.attachment.radius) =
        endPoint C z := Subtype.ext hq
    rw [this, endPoint, Homeomorph.apply_symm_apply]
  have h1 := height_map C.attachment q hqa
  rw [hmap, C.height] at h1
  replace h1 : capHeight (collar (z.1, commonHeightCollarRadius (toCollar C.attachment.less_one z.2))) =
      capHeight (collar (q.1, commonHeightCollarRadius q.2)) := h1
  refine ⟨Prod.ext rfl ?_, (mtProj_eq_of_capHeight _ _ _ _ h1).symm⟩
  have h2 := congrArg norm h1
  rw [norm_capHeight_collar, norm_capHeight_collar] at h2
  exact Subtype.ext (commonHeightRadius_strictMono.injOn q.2.2.1 z.2.2.1 h2.symm)

private theorem endPoint_eq (z : Center.Native.MappingTorus × Ioo (0:ℝ) C.attachment.radius) :
    initialEnd C ((endParam C z).1, z.2) = (endPoint C z).val := by
  rw [← cuspEnd_endParam C z, (endParam_spec C z).1]
  rfl

/-- The comparison read back on the cap over the end point of radius `r`. -/
private def backPoint (z : Center.Native.MappingTorus × Ioo (0:ℝ) C.attachment.radius) :
    NativeFilledNeighborhood C.attachment.filling.radius :=
  C.comparison.symm (C.attachment.map ⟨initialEnd C z,
    (z.1, toCollar C.attachment.less_one z.2), z.2.2.2, rfl⟩).val

private theorem continuous_backPoint : Continuous (backPoint C) :=
  C.comparison.symm.continuous.comp (continuous_subtype_val.comp
    (C.attachment.map.continuous.comp (Continuous.subtype_mk (continuous_initialEnd C) _)))

private theorem height_backPoint (z : Center.Native.MappingTorus × Ioo (0:ℝ) C.attachment.radius) :
    capHeight (backPoint C z).val =
      capHeight (collar (z.1, commonHeightCollarRadius (toCollar C.attachment.less_one z.2))) := by
  rw [← C.height, backPoint, Homeomorph.apply_symm_apply]
  exact height_map C.attachment (z.1, toCollar C.attachment.less_one z.2) z.2.2.2

private theorem backPoint_mem (z : Center.Native.MappingTorus × Ioo (0:ℝ) C.attachment.radius) :
    (backPoint C z).val ∈ range collar :=
  exists_collar_eq (by rw [height_backPoint]; exact capHeight_collar_ne_zero _)

/-- The collar coordinates of the read-back point. -/
private def backParam (z : Center.Native.MappingTorus × Ioo (0:ℝ) C.attachment.radius) :
    Center.Native.MappingTorus × Center.Native.Collar :=
  collar_isOpenEmbedding.isEmbedding.toHomeomorph.symm ⟨(backPoint C z).val, backPoint_mem C z⟩

private theorem continuous_backParam : Continuous (backParam C) :=
  collar_isOpenEmbedding.isEmbedding.toHomeomorph.symm.continuous.comp
    (Continuous.subtype_mk (continuous_subtype_val.comp (continuous_backPoint C)) _)

private theorem collar_backParam (z : Center.Native.MappingTorus × Ioo (0:ℝ) C.attachment.radius) :
    collar (backParam C z) = (backPoint C z).val :=
  congrArg Subtype.val (collar_isOpenEmbedding.isEmbedding.toHomeomorph.apply_symm_apply _)

private theorem backParam_snd (z : Center.Native.MappingTorus × Ioo (0:ℝ) C.attachment.radius) :
    (backParam C z).2 = commonHeightCollarRadius (toCollar C.attachment.less_one z.2) := by
  apply Subtype.ext
  rw [← norm_capHeight_collar (backParam C z), collar_backParam, height_backPoint,
    norm_capHeight_collar]

private theorem back_left (z : Center.Native.MappingTorus × Ioo (0:ℝ) C.attachment.radius) :
    (backParam C ((endParam C z).1, z.2)).1 = z.1 := by
  have hb : backPoint C ((endParam C z).1, z.2) = initialCollar C z := by
    rw [backPoint]
    have : (⟨initialEnd C ((endParam C z).1, z.2), ((endParam C z).1,
        toCollar C.attachment.less_one z.2), z.2.2.2, rfl⟩ : nativeEndOpen C.attachment.radius) =
        endPoint C z := Subtype.ext (endPoint_eq C z)
    rw [this, endPoint, Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply]
  have h := collar_backParam C ((endParam C z).1, z.2)
  rw [hb] at h
  exact congrArg Prod.fst (collar_isOpenEmbedding.injective h)

private theorem back_right (z : Center.Native.MappingTorus × Ioo (0:ℝ) C.attachment.radius) :
    (endParam C ((backParam C z).1, z.2)).1 = z.1 := by
  have hc : initialCollar C ((backParam C z).1, z.2) = backPoint C z := by
    apply Subtype.ext
    change collar ((backParam C z).1, _) = _
    rw [← collar_backParam C z]
    congr 1
    exact Prod.ext rfl (backParam_snd C z).symm
  have he : endPoint C ((backParam C z).1, z.2) = ⟨initialEnd C z,
      (z.1, toCollar C.attachment.less_one z.2), z.2.2.2, rfl⟩ := by
    rw [endPoint]
    rw [Homeomorph.symm_apply_eq]
    apply Subtype.ext
    change C.comparison (initialCollar C _) = _
    rw [hc, backPoint, Homeomorph.apply_symm_apply]
  have h := cuspEnd_endParam C ((backParam C z).1, z.2)
  rw [he] at h
  exact congrArg Prod.fst (toricCuspCap.cuspEnd_isOpenEmbedding.injective h)

/-- The discrepancy at the radius `r`. -/
private def psi (r : Ioo (0:ℝ) C.attachment.radius) :
    Center.Native.MappingTorus ≃ₜ Center.Native.MappingTorus where
  toFun m := (endParam C (m, r)).1
  invFun m := (backParam C (m, r)).1
  left_inv m := back_left C (m, r)
  right_inv m := back_right C (m, r)
  continuous_toFun := continuous_fst.comp ((continuous_endParam C).comp
    (continuous_id.prodMk continuous_const))
  continuous_invFun := continuous_fst.comp ((continuous_backParam C).comp
    (continuous_id.prodMk continuous_const))

private theorem continuous_psi :
    Continuous (fun z : Ioo (0:ℝ) C.attachment.radius × Center.Native.MappingTorus => psi C z.1 z.2) :=
  continuous_fst.comp ((continuous_endParam C).comp (continuous_snd.prodMk continuous_fst))

private theorem continuous_psi_symm :
    Continuous (fun z : Ioo (0:ℝ) C.attachment.radius × Center.Native.MappingTorus =>
      (psi C z.1).symm z.2) :=
  continuous_fst.comp ((continuous_backParam C).comp (continuous_snd.prodMk continuous_fst))

private theorem initialEnd_psi (r : Ioo (0:ℝ) C.attachment.radius) (m : Center.Native.MappingTorus) :
    initialEnd C (psi C r m, r) = (endPoint C (m, r)).val :=
  endPoint_eq C (m, r)

private theorem annular_cuspEnd {P : NativeAnnularParameters c} (hP : P.R = 1/2)
    (q : NativeBoundaryAnnulus P) :
    nativeAnnularEmbedding P q = toricCuspCap.cuspEnd (q.1, ⟨q.2.val,
      P.inner_positive.trans q.2.property.1, q.2.property.2.trans P.outer_less_one⟩) := by
  have key : ∀ (R : ℝ) (hR : 0 < R), R = 1/2 → ∀ p,
      Center.Native.cuspEnd R hR p = toricCuspCap.cuspEnd p := by
    intro R hR h p; subst h; rfl
  exact key _ _ hP _

/-- On the annulus the discrepancy is the native boundary comparison. -/
private theorem psi_annulus (r : Ioo C.annulus.inner C.annulus.outer)
    (m : Center.Native.MappingTorus) :
    psi C ⟨r.val, C.annulus.inner_positive.trans r.2.1, r.2.2.trans C.annulus_inside⟩ m =
      (nativeBoundaryComparison C.annulus hc (m, r)).1 := by
  set b : Ioo (0:ℝ) C.attachment.radius :=
    ⟨r.val, C.annulus.inner_positive.trans r.2.1, r.2.2.trans C.annulus_inside⟩
  have hz := native_zero_framing C (m, r)
  have hc' : initialCollar C (m, b) = ⟨commonHeightAnnularCollar C.annulus (m, r), by
      rw [C.attachment.common_radius]
      exact commonHeightAnnularCollar_mem C.annulus C.attachment.radius C.annulus_inside (m, r)⟩ :=
    rfl
  have he : (endPoint C (m, b)).val = nativeAnnularEmbedding C.annulus
      (nativeBoundaryComparison C.annulus hc (m, r)) := by
    obtain ⟨w, hw, hwv⟩ : ∃ w : nativeEndOpen C.attachment.radius,
        C.comparison ⟨commonHeightAnnularCollar C.annulus (m, r), by
          rw [C.attachment.common_radius]
          exact commonHeightAnnularCollar_mem C.annulus C.attachment.radius C.annulus_inside
            (m, r)⟩ = (C.attachment.map w).val ∧
        w.val = nativeAnnularEmbedding C.annulus (nativeBoundaryComparison C.annulus hc (m, r)) :=
      ⟨_, hz, rfl⟩
    have hew : endPoint C (m, b) = w := by
      rw [endPoint, Homeomorph.symm_apply_eq]
      apply Subtype.ext
      change C.comparison (initialCollar C (m, b)) = _
      rw [hc', hw]
    rw [hew, hwv]
  have h := cuspEnd_endParam C (m, b)
  rw [he, annular_cuspEnd C.native_radius] at h
  exact congrArg Prod.fst (toricCuspCap.cuspEnd_isOpenEmbedding.injective h)

end Discrepancy

/-- The discrepancy `Ξ_r` at physical radius `r < a`: the end coordinates of the attaching image of
the comparison of the collar at height radius `exp (-2π/r)`. -/
def initialDiscrepancy {c : ℂ} {hc : Center.Native.Complex.AdmissibleConstant c}
    (C : Center.Native.Complex.CuspFilling.NativeFilledComparison c hc) :
    Ioo (0:ℝ) C.attachment.radius → (Center.Native.MappingTorus ≃ₜ Center.Native.MappingTorus) :=
  psi C

/-- The discrepancy is jointly continuous with its inverse, lies over the circle, is read off from
the comparison of the collar, and on the annulus is the translation at `u = 1`. -/
theorem initialDiscrepancy_spec {c : ℂ} {hc : Center.Native.Complex.AdmissibleConstant c}
    (C : Center.Native.Complex.CuspFilling.NativeFilledComparison c hc) :
    Continuous (fun p : Ioo (0:ℝ) C.attachment.radius × Center.Native.MappingTorus =>
      initialDiscrepancy C p.1 p.2) ∧
    Continuous (fun p : Ioo (0:ℝ) C.attachment.radius × Center.Native.MappingTorus =>
      (initialDiscrepancy C p.1).symm p.2) ∧
    (∀ r x, _root_.MappingTorus.base nativeAffineHomeomorph.symm
      (nativeConventionBridge (initialDiscrepancy C r x)) =
        _root_.MappingTorus.base nativeAffineHomeomorph.symm (nativeConventionBridge x)) ∧
    (∀ r x, ∃ h,
      C.comparison (initialCollar C (x,r)) =
        (C.attachment.map ⟨initialEnd C (initialDiscrepancy C r x,r),h⟩).val) ∧
    ∀ (r : Ioo C.annulus.inner C.annulus.outer) x,
      initialDiscrepancy C ⟨r.val,by exact ⟨C.annulus.inner_positive.trans r.2.1,
        r.2.2.trans C.annulus_inside⟩⟩ x =
        (directAnnularIsotopy hc C.annulus 1 (x,r)).1 := by
  let _ := C.attachment.filling.topology
  refine ⟨continuous_psi C, continuous_psi_symm C, fun r x => ?_, fun r x => ?_, fun r x => ?_⟩
  · rw [base_nativeConventionBridge, base_nativeConventionBridge]
    exact (endParam_spec C (x, r)).2
  · refine ⟨(initialEnd_psi C r x).symm ▸ (endPoint C (x, r)).2, ?_⟩
    have : (⟨initialEnd C (initialDiscrepancy C r x, r),
        (initialEnd_psi C r x).symm ▸ (endPoint C (x, r)).2⟩ :
          Center.Native.Complex.CuspFilling.nativeEndOpen C.attachment.radius) = endPoint C (x, r) :=
      Subtype.ext (initialEnd_psi C r x)
    rw [this, endPoint, Homeomorph.apply_symm_apply]
  · rw [(directAnnularIsotopy_spec hc C.annulus).2.2.2.1]
    exact psi_annulus C r x

/-- At one radius inside the annulus the discrepancy is isotopic to the identity over the circle. -/
theorem initialDiscrepancy_boundary {c : ℂ} {hc : Center.Native.Complex.AdmissibleConstant c}
    (C : Center.Native.Complex.CuspFilling.NativeFilledComparison c hc) :
    ∃ b : Ioo (0:ℝ) C.attachment.radius,
      C.annulus.inner < b.val ∧ b.val < C.annulus.outer ∧
      ComplexGeometry.CuspFilling.IsotopyOver
        (fun x => _root_.MappingTorus.base nativeAffineHomeomorph.symm (nativeConventionBridge x))
        (Homeomorph.refl _) (initialDiscrepancy C b) := by
  obtain ⟨-, -, h0, h1, hIc, hIinv, hrad, hover⟩ := directAnnularIsotopy_spec hc C.annulus
  generalize directAnnularIsotopy hc C.annulus = I at h0 h1 hIc hIinv hrad hover
  have hord := C.annulus.ordered
  let rb : Ioo C.annulus.inner C.annulus.outer :=
    ⟨(C.annulus.inner + C.annulus.outer)/2, by linarith, by linarith⟩
  have hr : ∀ u m, I u (m, rb) = ((I u (m, rb)).1, rb) := fun u m =>
    Prod.ext rfl (hrad u (m, rb))
  have hr' : ∀ u m, (I u).symm (m, rb) = (((I u).symm (m, rb)).1, rb) := fun u m => by
    refine Prod.ext rfl ?_
    have h := hrad u ((I u).symm (m, rb))
    rw [Homeomorph.apply_symm_apply] at h
    exact h.symm
  let J : Icc (0:ℝ) 1 → (Center.Native.MappingTorus ≃ₜ Center.Native.MappingTorus) := fun u =>
    { toFun := fun m => (I u (m, rb)).1
      invFun := fun m => ((I u).symm (m, rb)).1
      left_inv := fun m => by
        change ((I u).symm ((I u (m, rb)).1, rb)).1 = m
        rw [← hr, Homeomorph.symm_apply_apply]
      right_inv := fun m => by
        change (I u (((I u).symm (m, rb)).1, rb)).1 = m
        rw [← hr', Homeomorph.apply_symm_apply]
      continuous_toFun := continuous_fst.comp ((hIc.comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const))))
      continuous_invFun := continuous_fst.comp ((hIinv.comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)))) }
  refine ⟨⟨rb.val, C.annulus.inner_positive.trans rb.2.1, rb.2.2.trans C.annulus_inside⟩,
    rb.2.1, rb.2.2, J,
    continuous_fst.comp (hIc.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_snd.prodMk continuous_const))),
    continuous_fst.comp (hIinv.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_snd.prodMk continuous_const))),
    ?_, ?_, fun u m => hover u (m, rb)⟩
  · refine Homeomorph.ext fun m => ?_
    change (I 0 (m, rb)).1 = m
    rw [h0]
    rfl
  · refine Homeomorph.ext fun m => ?_
    change (I 1 (m, rb)).1 = _
    rw [h1]
    exact (psi_annulus C rb m).symm

end Center.Native.Complex.FixedCarrier
end
