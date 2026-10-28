/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Lib.Geometry.Complex.GraphNormalization
import Lib.Geometry.Complex.PeriodPlane.SymplecticGraph
import Lib.LinearAlgebra.Complex.Realification
import Lib.LinearAlgebra.AffineSpace.Marking
import Lib.Topology.MappingTorus.PeripheralTransport
import Lib.Geometry.Complex.Surface.Covering
import Lib.Geometry.Complex.Surface.MeridianEndpoint
import Lib.GroupTheory.FreeProduct.ConjugateFactors
import Lib.GroupTheory.FreeProduct.FactorInversion
import Lib.Geometry.Complex.Quotient.ChangeOfMarking
import Lib.Analysis.Complex.Mobius
import Center.Native.Complex.PeriodOpenCenter
import Center.Native.Algebra.NoetherComplement.Forms
import Center.Native.RegularStalkMap
import Center.Native.DeckGroupCharacter
import Center.Native.EulerClass

/-!
# The native period convention dictionary

The native lattice data (generators `A₁, A₂, M₀`, fixed vectors `v₁, v₂`, the character `γ`
and the forms `Q_Λ = -6 Q₀⁻¹`), the native period datum and its conversion to the
upper-half-plane presentation, with the induced transport of planes, forms, signatures,
generators, charges, cusp shifts and quotient geometry.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix Pointwise
set_option autoImplicit false
universe u v w a b
namespace Center.Native.PeriodConvention
open _root_.Center.Native
open Center.Native.Complex ComplexGeometry

/-- The native lattice data: orders and product relation of the generators, their fixed
vectors and invariant character, and the native forms `Q₀` and `Q_Λ = -6 Q₀⁻¹`. -/
theorem native_data :
    A₁^3 = 1 ∧ A₂^4 = 1 ∧ M₀*(A₁*A₂) = 1 ∧
    A₁.mulVec v₁ = v₁ ∧ A₂.mulVec v₂ = v₂ ∧
    (∀ x, γ (A₁.mulVec x) = γ x) ∧ (∀ x, γ (A₂.mulVec x) = γ x) ∧
    Center.Native.Algebra.nativeQ0 = !![0,0,0,1;0,0,6,0;0,-6,0,0;-1,0,0,0] ∧
    Center.Native.Algebra.nativeQLambda.map (Int.castRingHom ℚ) =
      -(6:ℚ) • (Center.Native.Algebra.nativeQ0.map (Int.castRingHom ℚ))⁻¹ ∧
    Center.Native.Algebra.nativeQ0 0 3 = 1 ∧ γ v₁ = 1 ∧ γ v₂ = -1 := by
  have h := Center.Native.Algebra.native_exterior_comparisons
  exact ⟨A₁_pow_three, A₂_pow_four, M₀_mul_A₁_mul_A₂, A₁_mulVec_v₁, A₂_mulVec_v₂, γ_A₁, γ_A₂,
    Center.Native.Algebra.nativeQ0_eq, h.2.2.2.2.2.2.1, h.2.2.2.2.1, γ_v₁, γ_v₂⟩

/-- The native geometric inputs: the faithful proper base action, the free proper deck action on
`ℍ × ℝ⁴` with its separation and countability, and the exact lattice translation kernel of the
deck projection. -/
theorem native_geometric_receipt :
    FaithfulSMul Γ UpperHalfPlane ∧ ProperlyDiscontinuousSMul Γ UpperHalfPlane ∧
    IsCancelSMul DeckGroup (Total 4) ∧ ProperlyDiscontinuousSMul DeckGroup (Total 4) ∧
    T2Space (Total 4) ∧ SecondCountableTopology (Total 4) ∧
    Function.Surjective nativeDeckProjection ∧
    (∀ g : DeckGroup, nativeDeckProjection g = 1 ↔ ∃ v : Λ, g.val = translationHomeo v) := by
  have hb := native_geometric_inputs
  have H := paperData.openCenterHypotheses_of_baseDiscreteness baseDiscreteness
  exact ⟨hb.1, hb.2.1, H.isCancelSMul, H.properlyDiscontinuous, inferInstance, inferInstance,
    nativeDeck_exact_kernel.1, nativeDeck_exact_kernel.2⟩

/-- The native period datum for the constant `c`: the scalar lift, the first affine function and
the shifted second affine function. -/
def nativeTriple (c : ℂ) (z : UpperHalfPlane) : ℂ × ℂ × ℂ :=
  (scalarLift z,firstAffineFunction z,shiftedSecond c z)

/-- The native period datum is holomorphic, has `Im t < 0` and positive discriminant for an
admissible constant, and transforms by the two native generator formulas. -/
theorem nativeTriple_spec (c : ℂ) (hc : AdmissibleConstant c) :
    Hol baseAtlas.charts complexCharts scalarLift ∧
    Hol baseAtlas.charts complexCharts firstAffineFunction ∧
    Hol baseAtlas.charts complexCharts (shiftedSecond c) ∧
    (∀ z, (scalarLift z).im < 0 ∧ 0 < discriminant (scalarLift z) (firstAffineFunction z) (shiftedSecond c z)) ∧
    (∀ z, nativeTriple c (a₁ • z) = firstTransform (scalarLift z) (firstAffineFunction z) (shiftedSecond c z)) ∧
    (∀ z, nativeTriple c (a₂ • z) = secondTransform (scalarLift z) (firstAffineFunction z) (shiftedSecond c z)) := by
  have hT := scalarLift_spec
  have hU := firstAffineFunction_spec
  have hV := secondAffineFunction_spec.1
  have hshift : Hol baseAtlas.charts complexCharts (shiftedSecond c) := by
    have hadd : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 (fun w : ℂ => w + c) :=
      (contDiff_id.add contDiff_const).contMDiff
    exact hadd.comp hV.1
  refine ⟨hT.1, hU.1, hshift, fun z => ⟨hT.2.1 z, (admissibleConstant_iff c).1 hc z⟩,
    fun z => ?_, fun z => ?_⟩
  · simp only [nativeTriple, firstTransform, shiftedSecond, hT.2.2.2.1 z, hU.2.2.1 z,
      Prod.mk.injEq, true_and]
    linear_combination hV.2.2.1 z
  · simp only [nativeTriple, secondTransform, shiftedSecond, hT.2.2.2.2 z, hU.2.2.2 z,
      Prod.mk.injEq, true_and]
    linear_combination hV.2.2.2 z

/-- Cusp germs of the native period datum: near the cusp it is
`(-τ + h(q), m(q), τ - h(q) + b(q) + c)` with `h, m, b` analytic in the cusp parameter `q` and
`b(0) = 0`. -/
theorem native_cusp_germs (c : ℂ) : ∃ ε Y : ℝ, 0 < ε ∧ ∃ h m b : ℂ → ℂ,
    AnalyticOnNhd ℂ h (Metric.ball 0 ε) ∧ AnalyticOnNhd ℂ m (Metric.ball 0 ε) ∧
    AnalyticOnNhd ℂ b (Metric.ball 0 ε) ∧ b 0 = 0 ∧
    ∀ z, Y < (cuspParameter z).im → ‖cuspExponential z‖ < ε ∧
      nativeTriple c z = (-cuspParameter z+h (cuspExponential z),m (cuspExponential z),
        cuspParameter z-h (cuspExponential z)+b (cuspExponential z)+c) := by
  obtain ⟨ε₁, Y₁, hε₁, h, _u, hh, -, -, hT⟩ := scalarLift_cusp
  obtain ⟨ε₂, Y₂, hε₂, m, hm, hU⟩ := firstAffineFunction_spec.2.1
  obtain ⟨ε₃, Y₃, hε₃, b, hb, hb0, hV⟩ := secondAffineFunction_spec.2
  refine ⟨min ε₁ (min ε₂ ε₃), max Y₁ (max Y₂ Y₃), lt_min hε₁ (lt_min hε₂ hε₃), h, m, b,
    hh.mono (Metric.ball_subset_ball (min_le_left _ _)),
    hm.mono (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))),
    hb.mono (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))), hb0,
    fun z hz => ?_⟩
  have h1 := hT z (lt_of_le_of_lt (le_max_left _ _) hz)
  have h2 := hU z (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hz)
  have h3 := hV z (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hz)
  refine ⟨lt_min h1.1 (lt_min h2.1 h3.1), ?_⟩
  simp only [nativeTriple, shiftedSecond, Prod.mk.injEq]
  refine ⟨h1.2.1, h2.2, ?_⟩
  linear_combination h3.2 - h1.2.1

/-- Kernel covariance of the native graph planes under the homology representation. -/
theorem native_kernel_covariance (c : ℂ) (hc : AdmissibleConstant c) (g : Γ) (z : UpperHalfPlane) :
    nativeGraphPlane (scalarLift (g • z)) (firstAffineFunction (g • z)) (shiftedSecond c (g • z)) =
      (nativeGraphPlane (scalarLift z) (firstAffineFunction z) (shiftedSecond c z)).map
        ((homologyRep g : M4).map (Int.cast : ℤ → ℂ)).toLin' := by
  rw [← constructedPeriodInput_kernel c hc, ← constructedPeriodInput_kernel c hc,
    constructedPeriodInput_equivariant]
  congr 1
  refine LinearMap.ext fun x => ?_
  funext i
  apply Complex.ext <;>
    simp [complexify_apply, realForm, piOfRealCLM, piReCLM, piImCLM, monodromy,
      LatticeData.linRepReal, realMat, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      paperData_linRep]

/-- The positive peripheral generator `a₀ = (a₁ a₂)⁻¹` changes the native period datum by
`(t, u, v) ↦ (t - 1, u, v + 1)`. -/
theorem native_peripheral_increment (c : ℂ) (z : UpperHalfPlane) :
    nativeTriple c (a₀ • z) = (scalarLift z-1,firstAffineFunction z,shiftedSecond c z+1) := by
  have hT := scalarLift_spec
  have hU := firstAffineFunction_spec
  have hV := secondAffineFunction_spec.1
  set w := a₀ • z with hw
  have hz : z = a₁ • a₂ • w := by
    rw [hw, ← mul_smul, ← mul_smul, a₀, mul_inv_cancel, one_smul]
  have ht : scalarLift w ≠ 0 := by
    intro h
    have := hT.2.1 w
    rw [h, Complex.zero_im] at this
    exact lt_irrefl _ this
  have e1 : scalarLift z = scalarLift w + 1 := by
    rw [hz, hT.2.2.2.1, hT.2.2.2.2]
    field_simp
    ring
  have e2 : firstAffineFunction z = firstAffineFunction w := by
    rw [hz, hU.2.2.1, hU.2.2.2, hT.2.2.2.2]
    field_simp
    ring
  have e3 : shiftedSecond c z = shiftedSecond c w - 1 := by
    have h1 := hV.2.2.1 (a₂ • w)
    have h2 := hV.2.2.2 w
    rw [hU.2.2.2, hT.2.2.2.2] at h1
    have key : 6*(1-(1+firstAffineFunction w/scalarLift w))^2/(-1/scalarLift w) =
        -(6*firstAffineFunction w^2/scalarLift w) := by
      field_simp
      ring
    simp only [shiftedSecond]
    rw [hz]
    linear_combination h1 + h2 - key
  simp only [nativeTriple, Prod.mk.injEq]
  refine ⟨by rw [e1]; ring, e2.symm, by rw [e3]; ring⟩

/-- The integral marking involution `J` relating the native and the upper-half-plane
presentations. -/
def markingInvolution : M4 := !![-1,0,0,0;-6,0,-1,0;6,-1,0,0;0,1,1,1]

private theorem markingInvolution_sq : markingInvolution*markingInvolution = 1 := by
  decide

/-- `J² = 1`, `det J = 1`, `J A_i = A_i⁻¹ J`, `Jᵀ Q_Λ J = -Q_Λ`, `J Q₀ Jᵀ = -Q₀`, `γ ∘ J = -γ` and
`J e_δ = e_δ`. -/
theorem markingInvolution_identities :
    markingInvolution*markingInvolution = 1 ∧ markingInvolution.det = 1 ∧
    markingInvolution*A₁ = (↑(A₁gl⁻¹) : M4)*markingInvolution ∧
    markingInvolution*A₂ = (↑(A₂gl⁻¹) : M4)*markingInvolution ∧
    markingInvolution.transpose*Center.Native.Algebra.nativeQLambda*markingInvolution = -Center.Native.Algebra.nativeQLambda ∧
    markingInvolution*Center.Native.Algebra.nativeQ0*markingInvolution.transpose = -Center.Native.Algebra.nativeQ0 ∧
    (∀ x, γ (markingInvolution.mulVec x) = -γ x) ∧ markingInvolution.mulVec eδ = eδ := by
  refine ⟨markingInvolution_sq, ?_, ?_, ?_, ?_, ?_, fun x => ?_, ?_⟩
  · simp [markingInvolution, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  · change markingInvolution*A₁ = A₁^2*markingInvolution
    decide
  · change markingInvolution*A₂ = A₂^3*markingInvolution
    decide
  · unfold Center.Native.Algebra.nativeQLambda; decide
  · rw [Center.Native.Algebra.nativeQ0_eq]; decide
  · simp [γ, markingInvolution, dotProduct, Fin.sum_univ_four]
  · decide

private theorem markingReal_involutive :
    Function.Involutive (Matrix.toLin' (realMat markingInvolution)) := fun x => by
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← realMat_mul,
    markingInvolution_sq, realMat_one, Matrix.one_mulVec]

private theorem markingComplex_involutive :
    Function.Involutive (Matrix.toLin' (markingInvolution.map (Int.cast : ℤ → ℂ))) := fun x => by
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec]
  have : markingInvolution.map (Int.cast : ℤ → ℂ) * markingInvolution.map (Int.cast : ℤ → ℂ) = 1 := by
    have h := (Matrix.map_mul (f := Int.castRingHom ℂ) (L := markingInvolution)
      (M := markingInvolution)).symm
    rw [markingInvolution_sq] at h
    simpa using h
  rw [this, Matrix.one_mulVec]

/-- The real marking `x ↦ J x` of `ℝ⁴`. -/
def markingReal : E 4 ≃L[ℝ] E 4 :=
  (LinearEquiv.ofInvolutive _ markingReal_involutive).toContinuousLinearEquiv

/-- The complex marking `y ↦ J y` of `ℂ⁴`. -/
def markingComplex : (Fin 4 → ℂ) ≃L[ℂ] (Fin 4 → ℂ) :=
  (LinearEquiv.ofInvolutive _ markingComplex_involutive).toContinuousLinearEquiv

theorem marking_coordinates (x : E 4) (y : Fin 4 → ℂ) :
    markingReal x = (realMat markingInvolution).mulVec x ∧
    markingComplex y = (markingInvolution.map (Int.cast : ℤ → ℂ)).mulVec y :=
  ⟨rfl, rfl⟩

/-- Both markings are involutions, and the real marking preserves the integral lattice. -/
theorem marking_involutive : Function.Involutive markingReal ∧ Function.Involutive markingComplex ∧
    (∀ v : Λ, markingReal (realVec v) = realVec (markingInvolution.mulVec v)) :=
  ⟨markingReal_involutive, markingComplex_involutive,
    fun v => realMat_mulVec_realVec markingInvolution v⟩

/-- The marking of the total space `ℍ × ℝ⁴`, acting on the fibre. -/
def totalMarking : Total 4 ≃ₜ Total 4 :=
  Homeomorph.prodCongr (Homeomorph.refl UpperHalfPlane) markingReal.toHomeomorph
theorem totalMarking_apply (z : UpperHalfPlane) (x : E 4) : totalMarking (z,x) = (z,markingReal x) := rfl

/-- The normalized conversion `C(t, u, v)` of a native period datum. -/
def conversion (p : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ :=
  (1/p.1,1+(p.2.1-1)/p.1,-p.2.2-6+6*(1-p.2.1)^2/p.1)
/-- The left multiplier `R_J` normalizing `Π J`. -/
def conversionMultiplier (p : ℂ × ℂ × ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-1/p.1,0;(1-p.2.1)/p.1,1]
/-- The final block `K_J` of `Π J`. -/
def conversionFinalBlock (p : ℂ × ℂ × ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-p.1,0;1-p.2.1,1]

/-- The final block of `Π J` has determinant `-t` and inverse `R_J`; normalizing `Π J` gives the
period matrix of `C(p)`, and `C` is an involution. -/
theorem conversion_normalized (p : ℂ × ℂ × ℂ) (ht : p.1 ≠ 0) :
    (conversionFinalBlock p).det = -p.1 ∧
    (conversionFinalBlock p)⁻¹ = conversionMultiplier p ∧
    periodMatrix (conversion p).1 (conversion p).2.1 (conversion p).2.2 =
      conversionMultiplier p * periodMatrix p.1 p.2.1 p.2.2 * markingInvolution.map (Int.cast : ℤ → ℂ) ∧
    conversion (conversion p) = p := by
  obtain ⟨t, u, v⟩ := p
  simp only at ht ⊢
  refine ⟨by simp [conversionFinalBlock, Matrix.det_fin_two], ?_, ?_, ?_⟩
  · apply Matrix.inv_eq_left_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [conversionMultiplier, conversionFinalBlock, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals field_simp
    ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [periodMatrix, conversion, conversionMultiplier, markingInvolution, Matrix.mul_apply,
        Fin.sum_univ_four] <;>
      field_simp <;> ring
  · simp only [conversion, Prod.mk.injEq]
    refine ⟨by field_simp, by field_simp; ring, by field_simp; ring⟩

/-- The conversion reverses the sign of `Im t` (scaled by `|t|²`) and exactly reverses the sign of
the discriminant. -/
theorem conversion_sign (p : ℂ × ℂ × ℂ) (ht : p.1.im ≠ 0) :
    (conversion p).1.im = -p.1.im/Complex.normSq p.1 ∧
    discriminant (conversion p).1 (conversion p).2.1 (conversion p).2.2 =
      -discriminant p.1 p.2.1 p.2.2 := by
  obtain ⟨t, u, v⟩ := p
  simp only at ht ⊢
  have hT : (1/t).im = -t.im/Complex.normSq t := by rw [one_div, Complex.inv_im]
  refine ⟨hT, ?_⟩
  have key := imaginary_square_div t (1-u) ht
  have hn : Complex.normSq t ≠ 0 := by
    intro h; apply ht; rw [Complex.normSq_eq_zero.1 h, Complex.zero_im]
  set X := (1-u)^2/t with hX
  set Y := (1-u)/t with hY
  have hU : (1+(u-1)/t).im = -Y.im := by
    rw [Complex.add_im, Complex.one_im, zero_add, ← Complex.neg_im, hY, ← neg_div, neg_sub]
  have hV : (-v-6+6*(1-u)^2/t).im = -v.im + 6*X.im := by
    rw [mul_div_assoc, ← hX]
    simp [Complex.mul_im]
  have h1u : (1-u).im = -u.im := by simp
  simp only [discriminant, conversion]
  rw [hT, hU, hV]
  rw [h1u] at key
  field_simp at key ⊢
  linear_combination 6 * key

/-- The native graph domain `D₋ = {Im t < 0, d > 0}`. -/
def lowerRegion : Set (ℂ × ℂ × ℂ) := {p | p.1.im < 0 ∧ 0 < discriminant p.1 p.2.1 p.2.2}
/-- The upper-half-plane graph domain `D₊ = {Im T > 0, D < 0}`. -/
def upperRegion : Set (ℂ × ℂ × ℂ) := {p | 0 < p.1.im ∧ discriminant p.1 p.2.1 p.2.2 < 0}

private theorem ne_zero_of_im_ne_zero {t : ℂ} (ht : t.im ≠ 0) : t ≠ 0 := fun h => ht (by simp [h])

private theorem conversion_mem_upper {p : ℂ × ℂ × ℂ} (hp : p ∈ lowerRegion) :
    conversion p ∈ upperRegion := by
  have hs := conversion_sign p hp.1.ne
  have hn : 0 < Complex.normSq p.1 := Complex.normSq_pos.2 (ne_zero_of_im_ne_zero hp.1.ne)
  refine ⟨?_, ?_⟩
  · rw [hs.1]; exact div_pos (neg_pos.2 hp.1) hn
  · rw [hs.2]; exact neg_neg_of_pos hp.2

private theorem conversion_mem_lower {p : ℂ × ℂ × ℂ} (hp : p ∈ upperRegion) :
    conversion p ∈ lowerRegion := by
  have hs := conversion_sign p hp.1.ne'
  have hn : 0 < Complex.normSq p.1 := Complex.normSq_pos.2 (ne_zero_of_im_ne_zero hp.1.ne')
  refine ⟨?_, ?_⟩
  · rw [hs.1]; exact div_neg_of_neg_of_pos (neg_neg_of_pos hp.1) hn
  · rw [hs.2]; exact neg_pos.2 hp.2

private theorem continuous_conversion_on {S : Set (ℂ × ℂ × ℂ)} (hS : ∀ p ∈ S, p.1 ≠ 0) :
    Continuous (fun p : S => conversion p.val) := by
  have h1 : Continuous (fun p : S => p.val.1) := continuous_fst.comp continuous_subtype_val
  have h2 : Continuous (fun p : S => p.val.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
  have h3 : Continuous (fun p : S => p.val.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
  have h0 : ∀ p : S, p.val.1 ≠ 0 := fun p => hS p.val p.property
  unfold conversion
  refine (continuous_const.div h1 h0).prodMk ((continuous_const.add ((h2.sub continuous_const).div
    h1 h0)).prodMk ((h3.neg.sub continuous_const).add ((continuous_const.mul
      ((continuous_const.sub h2).pow 2)).div h1 h0)))

/-- The conversion as a homeomorphism `D₋ ≃ D₊`; it is its own inverse. -/
def graphRegionHomeomorph : lowerRegion ≃ₜ upperRegion where
  toFun p := ⟨conversion p.val, conversion_mem_upper p.property⟩
  invFun p := ⟨conversion p.val, conversion_mem_lower p.property⟩
  left_inv p := Subtype.ext ((conversion_normalized p.val
    (ne_zero_of_im_ne_zero p.property.1.ne)).2.2.2)
  right_inv p := Subtype.ext ((conversion_normalized p.val
    (ne_zero_of_im_ne_zero p.property.1.ne')).2.2.2)
  continuous_toFun := (continuous_conversion_on fun _ hp =>
    ne_zero_of_im_ne_zero hp.1.ne).subtype_mk _
  continuous_invFun := (continuous_conversion_on fun _ hp =>
    ne_zero_of_im_ne_zero hp.1.ne').subtype_mk _

theorem graphRegionHomeomorph_apply (p : lowerRegion) :
    (graphRegionHomeomorph p).val = conversion p.val := rfl

theorem graphRegionHomeomorph_symm_apply (p : upperRegion) :
    (graphRegionHomeomorph.symm p).val = conversion p.val := rfl

private theorem continuousOn_discriminant :
    ContinuousOn (fun p : ℂ × ℂ × ℂ => discriminant p.1 p.2.1 p.2.2) {p | p.1.im ≠ 0} := by
  unfold discriminant
  refine (Complex.continuous_im.comp (continuous_snd.comp continuous_snd)).continuousOn.sub
    (ContinuousOn.div (continuous_const.mul ((Complex.continuous_im.comp
      (continuous_fst.comp continuous_snd)).pow 2)).continuousOn
      (Complex.continuous_im.comp continuous_fst).continuousOn fun p hp => hp)

private theorem differentiableOn_conversion {S : Set (ℂ × ℂ × ℂ)} (hS : ∀ p ∈ S, p.1 ≠ 0) :
    DifferentiableOn ℂ conversion S := by
  have h1 : DifferentiableOn ℂ (fun p : ℂ × ℂ × ℂ => p.1) S := differentiableOn_fst
  have h2 : DifferentiableOn ℂ (fun p : ℂ × ℂ × ℂ => p.2.1) S :=
    differentiable_fst.comp_differentiableOn differentiableOn_snd
  have h3 : DifferentiableOn ℂ (fun p : ℂ × ℂ × ℂ => p.2.2) S :=
    differentiable_snd.comp_differentiableOn differentiableOn_snd
  unfold conversion
  have c : ∀ a : ℂ, DifferentiableOn ℂ (fun _ : ℂ × ℂ × ℂ => a) S :=
    fun a => differentiableOn_const a
  have hdiv : ∀ {f : ℂ × ℂ × ℂ → ℂ}, DifferentiableOn ℂ f S →
      DifferentiableOn ℂ (fun p => f p / p.1) S := fun hf => by
    have := hf.mul (h1.inv hS)
    refine this.congr fun p _ => ?_
    simp [div_eq_mul_inv]
  exact (hdiv (c 1)).prodMk (((c 1).add (hdiv (h2.sub (c 1)))).prodMk
    ((h3.neg.sub (c 6)).add (hdiv ((c 6).mul (((c 1).sub h2).pow 2)))))

/-- Both graph domains are open and the conversion is holomorphic on each. -/
theorem conversion_biholomorphic : IsOpen lowerRegion ∧ IsOpen upperRegion ∧
    DifferentiableOn ℂ conversion lowerRegion ∧ DifferentiableOn ℂ conversion upperRegion := by
  have hlo : IsOpen {p : ℂ × ℂ × ℂ | p.1.im < 0} :=
    isOpen_lt (Complex.continuous_im.comp continuous_fst) continuous_const
  have hup : IsOpen {p : ℂ × ℂ × ℂ | 0 < p.1.im} :=
    isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)
  have hl : lowerRegion = {p : ℂ × ℂ × ℂ | p.1.im < 0} ∩
      (fun p : ℂ × ℂ × ℂ => discriminant p.1 p.2.1 p.2.2) ⁻¹' Set.Ioi 0 := rfl
  have hu : upperRegion = {p : ℂ × ℂ × ℂ | 0 < p.1.im} ∩
      (fun p : ℂ × ℂ × ℂ => discriminant p.1 p.2.1 p.2.2) ⁻¹' Set.Iio 0 := rfl
  refine ⟨?_, ?_, differentiableOn_conversion fun _ hp => ne_zero_of_im_ne_zero hp.1.ne,
    differentiableOn_conversion fun _ hp => ne_zero_of_im_ne_zero hp.1.ne'⟩
  · rw [hl]
    exact (continuousOn_discriminant.mono fun p hp => (show p.1.im < 0 from hp).ne).isOpen_inter_preimage
      hlo isOpen_Ioi
  · rw [hu]
    exact (continuousOn_discriminant.mono fun p hp => (show 0 < p.1.im from hp).ne').isOpen_inter_preimage
      hup isOpen_Iio

/-- The row plane of the native period matrix. -/
def rowPlane (p : ℂ × ℂ × ℂ) : Submodule ℂ (Fin 4 → ℂ) :=
  (periodMatrix p.1 p.2.1 p.2.2).transpose.toLin'.range

/-- The real determinant of the native period map is `Im t · d`, and it is divided by `|t|²`
under the conversion. -/
theorem period_real_determinant (p : ℂ × ℂ × ℂ) (ht : p.1.im ≠ 0) :
    (nativeOrderedRealPeriodMatrix p.1 p.2.1 p.2.2).det = p.1.im*discriminant p.1 p.2.1 p.2.2 ∧
    (nativeOrderedRealPeriodMatrix (conversion p).1 (conversion p).2.1 (conversion p).2.2).det =
      (nativeOrderedRealPeriodMatrix p.1 p.2.1 p.2.2).det/Complex.normSq p.1 := by
  have hdet : ∀ q : ℂ × ℂ × ℂ, q.1.im ≠ 0 →
      (nativeOrderedRealPeriodMatrix q.1 q.2.1 q.2.2).det = q.1.im*discriminant q.1 q.2.1 q.2.2 := by
    intro q hq
    rw [(native_real_determinant _ _ _).1, discriminant]
    field_simp
  have hs := conversion_sign p ht
  have hn : Complex.normSq p.1 ≠ 0 := (Complex.normSq_pos.2 (ne_zero_of_im_ne_zero ht)).ne'
  have hT : (conversion p).1.im ≠ 0 := by
    rw [hs.1]; exact div_ne_zero (neg_ne_zero.2 ht) hn
  refine ⟨hdet p ht, ?_⟩
  rw [hdet _ hT, hdet p ht, hs.1, hs.2]
  field_simp

/-- On both graph domains the real determinant is negative, the kernel plane is transverse to its
conjugate and the row plane meets its conjugate trivially. -/
theorem native_and_converted_transverse (p : ℂ × ℂ × ℂ) (hp : p ∈ lowerRegion ∪ upperRegion) :
    (nativeOrderedRealPeriodMatrix p.1 p.2.1 p.2.2).det < 0 ∧
    IsCompl (nativeGraphPlane p.1 p.2.1 p.2.2) (conjugate realForm (nativeGraphPlane p.1 p.2.1 p.2.2)) ∧
    (∀ x ∈ rowPlane p, star x ∈ rowPlane p → x = 0) := by
  obtain ⟨t, u, v⟩ := p
  have ht : t.im ≠ 0 := by rcases hp with hp | hp; exacts [hp.1.ne, hp.1.ne']
  have hprod : t.im*discriminant t u v < 0 := by
    rcases hp with hp | hp
    · exact mul_neg_of_neg_of_pos hp.1 hp.2
    · exact mul_neg_of_pos_of_neg hp.1 hp.2
  have hneg : (nativeOrderedRealPeriodMatrix t u v).det < 0 := by
    rw [(period_real_determinant (t, u, v) ht).1]; exact hprod
  -- transversality of the kernel plane
  have hcompl : IsCompl (nativeGraphPlane t u v) (conjugate realForm (nativeGraphPlane t u v)) := by
    have hg := (nativeSymplectic_graph t u v).1
    have hdet : ((nativeSymmetricPeriod t u v).map Complex.im).det =
        t.im * discriminant t u v / 6 := by
      simp [nativeSymmetricPeriod, Matrix.det_fin_two, discriminant]
      field_simp
    have hunit : IsUnit ((nativeSymmetricPeriod t u v).map Complex.im).det := by
      rw [isUnit_iff_ne_zero, hdet]
      exact div_ne_zero hprod.ne (by norm_num)
    have hc := (symplecticBasisGraph_transverse_iff nativeSymplecticBasis _).mpr hunit
    rwa [hg] at hc
  refine ⟨hneg, hcompl, ?_⟩
  -- row transversality from kernel transversality
  have hconj : ∀ x : Fin 4 → ℂ, realForm.conjMap x = star x := by
    intro x; funext i
    apply Complex.ext <;> simp [RealForm.conjMap_apply, realForm, piOfRealCLM, piReCLM, piImCLM]
  have hsurj : Function.Surjective (periodMatrix t u v).mulVec := by
    intro y
    refine ⟨![0, 0, y 0, y 1], ?_⟩
    funext i
    fin_cases i <;> simp [periodMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hA : ∀ x : Fin (2*2) → ℂ, (periodMatrix t u v).mulVec x = 0 →
      (periodMatrix t u v).mulVec (star x) = 0 → x = 0 := by
    intro x hx hsx
    have h1 : x ∈ nativeGraphPlane t u v := hx
    have h2 : x ∈ conjugate realForm (nativeGraphPlane t u v) := by
      change realForm.conjMap x ∈ nativeGraphPlane t u v
      rw [hconj]; exact hsx
    have := hcompl.disjoint.le_bot ⟨h1, h2⟩
    simpa using this
  exact (PeriodLinearAlgebra.real_kernel_row_transversality (r := 2) (periodMatrix t u v)
    hsurj).2.1 hA

/-- The coordinate identification of `ℂ⁴` with its dual by the dot product. -/
def coordinateDual : (Fin 4 → ℂ) ≃ₗ[ℂ] Module.Dual ℂ (Fin 4 → ℂ) := dotProductEquiv ℂ (Fin 4)
theorem coordinateDual_apply (x y : Fin 4 → ℂ) : coordinateDual x y = dotProduct x y := rfl

/-- The Hermitian matrix `i Π Q₀ Π̄ᵀ` of the row plane. -/
def rowHermitian (p : ℂ × ℂ × ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Complex.I • (periodMatrix p.1 p.2.1 p.2.2 * Center.Native.Algebra.nativeQ0.map (Int.cast : ℤ → ℂ) *
    ((periodMatrix p.1 p.2.1 p.2.2).map star).transpose)

/-- The row plane is the annihilator of the kernel plane under the coordinate duality. -/
theorem planes_annihilator (p : ℂ × ℂ × ℂ) :
    (rowPlane p).map coordinateDual.toLinearMap = (nativeGraphPlane p.1 p.2.1 p.2.2).dualAnnihilator := by
  set P' := periodMatrix p.1 p.2.1 p.2.2
  have hker : nativeGraphPlane p.1 p.2.1 p.2.2 = (Matrix.toLin' P').ker := rfl
  rw [hker, ← LinearMap.range_dualMap_eq_dualAnnihilator_ker, rowPlane, ← LinearMap.range_comp]
  have hcomp : coordinateDual.toLinearMap.comp (Matrix.toLin' P'.transpose) =
      (Matrix.toLin' P').dualMap.comp (dotProductEquiv ℂ (Fin 2)).toLinearMap := by
    refine LinearMap.ext fun a => LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, coordinateDual_apply,
      Matrix.toLin'_apply, LinearMap.dualMap_apply, dotProductEquiv_apply_apply]
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
  rw [hcomp, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]

/-- The converted kernel plane is the image of the native kernel plane under `J`. -/
theorem converted_kernel (p : ℂ × ℂ × ℂ) (ht : p.1 ≠ 0) :
    nativeGraphPlane (conversion p).1 (conversion p).2.1 (conversion p).2.2 =
      (nativeGraphPlane p.1 p.2.1 p.2.2).map markingComplex.toLinearMap := by
  obtain ⟨hdet, hinv, hPi, -⟩ := conversion_normalized p ht
  have hK : IsUnit (conversionFinalBlock p).det := by
    rw [hdet]; exact isUnit_iff_ne_zero.2 (neg_ne_zero.2 ht)
  have hR : ∀ w : Fin 2 → ℂ, (conversionMultiplier p).mulVec w = 0 → w = 0 := by
    intro w hw
    have h1 : (conversionFinalBlock p * conversionMultiplier p).mulVec w = 0 := by
      rw [← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero]
    rwa [← hinv, Matrix.mul_nonsing_inv _ hK, Matrix.one_mulVec] at h1
  have hJ : ∀ x, markingComplex (markingComplex x) = x := marking_involutive.2.1
  ext x
  change (periodMatrix _ _ _).mulVec x = 0 ↔ x ∈ Submodule.map _ _
  rw [hPi, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  constructor
  · intro hx
    refine ⟨markingComplex x, ?_, hJ x⟩
    change (periodMatrix _ _ _).mulVec (markingComplex x) = 0
    rw [(marking_coordinates 0 x).2]
    exact hR _ hx
  · rintro ⟨y, hy, rfl⟩
    change (periodMatrix _ _ _).mulVec y = 0 at hy
    change (conversionMultiplier p).mulVec ((periodMatrix _ _ _).mulVec
      ((markingInvolution.map (Int.cast : ℤ → ℂ)).mulVec (markingComplex y))) = 0
    rw [← (marking_coordinates 0 (markingComplex y)).2, hJ, hy, Matrix.mulVec_zero]

/-- A normalized kernel plane `ker [[a, b, 1, 0], [c, d, 0, 1]]` is Lagrangian for the native form
exactly when `a = 6 d`. -/
theorem normalized_block_lagrangian (a b c d : ℂ) :
    (∀ x ∈ (Matrix.toLin' (!![a,b,1,0;c,d,0,1] : Matrix (Fin 2) (Fin 4) ℂ)).ker,
      ∀ y ∈ (Matrix.toLin' (!![a,b,1,0;c,d,0,1] : Matrix (Fin 2) (Fin 4) ℂ)).ker,
      nativeForm x y = 0) ↔ a = 6*d := by
  have hmem : ∀ x : Fin 4 → ℂ, x ∈ (Matrix.toLin' (!![a,b,1,0;c,d,0,1] : Matrix (Fin 2) (Fin 4) ℂ)).ker ↔
      x 2 = -(a*x 0+b*x 1) ∧ x 3 = -(c*x 0+d*x 1) := by
    intro x
    rw [LinearMap.mem_ker, Matrix.toLin'_apply]
    constructor
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h0 h1
      exact ⟨by linear_combination h0, by linear_combination h1⟩
    · rintro ⟨h2, h3⟩
      funext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, h2, h3]
  constructor
  · intro h
    have := h ![1,0,-a,-c] ((hmem _).2 ⟨by simp, by simp⟩) ![0,1,-b,-d] ((hmem _).2 ⟨by simp, by simp⟩)
    simp [nativeForm] at this
    linear_combination this
  · intro had x hx y hy
    obtain ⟨hx2, hx3⟩ := (hmem x).1 hx
    obtain ⟨hy2, hy3⟩ := (hmem y).1 hy
    simp only [nativeForm, hx2, hx3, hy2, hy3, had]
    ring

/-- The row plane is Lagrangian for `Q₀`, its Hermitian matrix is the displayed real symmetric
matrix of determinant `24 Im t · d < 0`, and its Hermitian form has signature `(1, 1)`. -/
theorem row_form_signature (p : ℂ × ℂ × ℂ) (hp : p ∈ lowerRegion ∪ upperRegion) :
    (∀ x ∈ rowPlane p, ∀ y ∈ rowPlane p,
      dotProduct x ((Center.Native.Algebra.nativeQ0.map (Int.cast : ℤ → ℂ)).mulVec y) = 0) ∧
    rowHermitian p = !![-12*(p.1.im:ℂ),-12*(p.2.1.im:ℂ);-12*(p.2.1.im:ℂ),-2*(p.2.2.im:ℂ)] ∧
    (rowHermitian p).det = (24*p.1.im*discriminant p.1 p.2.1 p.2.2 : ℝ) ∧
    HolomorphicGraph.inertia (rowHermitian p) = (1,1) ∧
    HasHermitianInertia (fun x y : rowPlane p => Complex.I * dotProduct x.val
      ((Center.Native.Algebra.nativeQ0.map (Int.cast : ℤ → ℂ)).mulVec (star y.val))) 1 1 := by
  obtain ⟨t, u, v⟩ := p
  have ht : t.im ≠ 0 := by rcases hp with hp | hp; exacts [hp.1.ne, hp.1.ne']
  have hprod : t.im*discriminant t u v < 0 := by
    rcases hp with hp | hp
    · exact mul_neg_of_neg_of_pos hp.1 hp.2
    · exact mul_neg_of_pos_of_neg hp.1 hp.2
  set Q := Center.Native.Algebra.nativeQ0.map (Int.cast : ℤ → ℂ) with hQ
  have hQe : Q = !![0,0,0,1;0,0,6,0;0,-6,0,0;-1,0,0,0] := by
    rw [hQ, Center.Native.Algebra.nativeQ0_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  set P := periodMatrix t u v with hP
  -- the row plane is isotropic
  have hiso : P * Q * P.transpose = 0 := by
    rw [hQe, hP]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [periodMatrix, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  have hpairN : ∀ (N : Matrix (Fin 4) (Fin 2) ℂ) (a b : Fin 2 → ℂ),
      dotProduct (P.transpose.mulVec a) (Q.mulVec (N.mulVec b)) =
      dotProduct a ((P * Q * N).mulVec b) := by
    intro N a b
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hpair : ∀ a b : Fin 2 → ℂ, dotProduct (P.transpose.mulVec a) (Q.mulVec (P.transpose.mulVec b)) =
      dotProduct a ((P * Q * P.transpose).mulVec b) := hpairN P.transpose
  -- the Hermitian matrix of the row plane
  set H : Matrix (Fin 2) (Fin 2) ℝ := !![-12*t.im,-12*u.im;-12*u.im,-2*v.im] with hH
  have hherm : rowHermitian (t, u, v) = H.map Complex.ofReal := by
    simp only [rowHermitian]
    rw [← hQ, hQe, hH]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [periodMatrix, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_four,
        Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul, Fin.isValue] <;>
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
  have hHs : H.transpose = H := by
    rw [hH]; ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hHd : H.det = 24*t.im*discriminant t u v := by
    rw [hH, Matrix.det_fin_two_of, discriminant]
    field_simp
    ring
  have hsig := PeriodLinearAlgebra.symmetric_two_negative_det H hHs (by
    rw [hHd]; nlinarith)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro x ⟨a, rfl⟩ y ⟨b, rfl⟩
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, hpair, hiso, Matrix.zero_mulVec, dotProduct_zero]
  · rw [hherm]; ext i j; fin_cases i <;> fin_cases j <;> simp [hH]
  · rw [hherm, show H.map Complex.ofReal = Complex.ofRealHom.mapMatrix H from rfl,
      ← RingHom.map_det, hHd]
    rfl
  · rw [hherm]; exact hsig.1
  · -- the coordinates of the row plane
    have hinj : Function.Injective (Matrix.toLin' P.transpose) := by
      intro a b hab
      have h2 := congrFun hab 2
      have h3 := congrFun hab 3
      simp [hP, periodMatrix, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h2 h3
      funext i; fin_cases i
      · exact h2
      · exact h3
    obtain ⟨e, he⟩ := hsig.2
    let C : (Fin 2 → ℂ) ≃ₗ[ℂ] rowPlane (t, u, v) := LinearEquiv.ofInjective _ hinj
    refine ⟨C.symm.trans e, fun x => ?_⟩
    obtain ⟨a, rfl⟩ := C.surjective x
    rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, ← he a]
    beta_reduce
    have hCa : ((C a : rowPlane (t, u, v)) : Fin 4 → ℂ) = P.transpose.mulVec a := rfl
    rw [hCa]
    have hstar : star (P.transpose.mulVec a) = (P.map star).transpose.mulVec (star a) := by
      funext i
      simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply]
    change Complex.I * dotProduct (P.transpose.mulVec a) (Q.mulVec (star (P.transpose.mulVec a))) =
      dotProduct a ((H.map Complex.ofReal).mulVec (star a))
    rw [hstar, hpairN, ← hherm, rowHermitian, ← hQ, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul]

/-- Pullback by `Jᵀ` negates the native bivector `q` and preserves the volume. -/
theorem exterior_transport : (wedge2 markingInvolution.transpose).mulVec q = -q ∧
    markingInvolution.det = 1 ∧
    exteriorPower.wedge ℤ 2 2 Center.Native.Algebra.nativeBivector Center.Native.Algebra.nativeBivector = 12 • Center.Native.Algebra.nativeVolume 0 :=
  ⟨by decide, markingInvolution_identities.2.1, Center.Native.Algebra.NoetherComplement.signed_exterior.2.1⟩

/-- A normalized row plane `rowspan [[a, b, 1, 0], [c, d, 0, 1]]` is Lagrangian for `Q₀` exactly
when `a = 6 d`. -/
theorem normalized_row_lagrangian (a b c d : ℂ) :
    (∀ x ∈ (Matrix.toLin' (Matrix.transpose (!![a,b,1,0;c,d,0,1] : Matrix (Fin 2) (Fin 4) ℂ))).range,
      ∀ y ∈ (Matrix.toLin' (Matrix.transpose (!![a,b,1,0;c,d,0,1] : Matrix (Fin 2) (Fin 4) ℂ))).range,
      dotProduct x ((Center.Native.Algebra.nativeQ0.map (Int.cast : ℤ → ℂ)).mulVec y) = 0) ↔ a = 6*d := by
  have hQe : Center.Native.Algebra.nativeQ0.map (Int.cast : ℤ → ℂ) =
      !![0,0,0,1;0,0,6,0;0,-6,0,0;-1,0,0,0] := by
    rw [Center.Native.Algebra.nativeQ0_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hQe]
  constructor
  · intro h
    have := h _ ⟨![1,0], rfl⟩ _ ⟨![0,1], rfl⟩
    simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two] at this
    linear_combination this
  · rintro had x ⟨α, rfl⟩ y ⟨β, rfl⟩
    simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two, had]
    ring

/-- Factor inversion on `Γ = C₃ * C₄`, inverting both generators. -/
def factorInversion : Γ ≃* Γ :=
  Monoid.Coprod.factorInversion (Multiplicative (ZMod 3)) (Multiplicative (ZMod 4))
/-- The converted (upper-half-plane) period datum. -/
def upperTriple (c : ℂ) (z : UpperHalfPlane) : ℂ × ℂ × ℂ := conversion (nativeTriple c z)

/-- The conversion intertwines each generator transformation with its inverse. -/
theorem conversion_intertwines (p : ℂ × ℂ × ℂ) (ht : p.1.im ≠ 0) :
    (let q := conversion (firstTransform p.1 p.2.1 p.2.2)
     firstTransform q.1 q.2.1 q.2.2 = conversion p) ∧
    (let q := conversion (secondTransform p.1 p.2.1 p.2.2)
     secondTransform q.1 q.2.1 q.2.2 = conversion p) := by
  obtain ⟨t, u, v⟩ := p
  simp only at ht
  have h0 : t ≠ 0 := fun h => ht (by simp [h])
  have h1 : t - 1 ≠ 0 := fun h => ht (by rw [sub_eq_zero.mp h]; simp)
  constructor
  · simp only [conversion, firstTransform, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring
  · simp only [conversion, secondTransform, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

private theorem upperTriple_im_ne (c : ℂ) (z : UpperHalfPlane) : (nativeTriple c z).1.im ≠ 0 :=
  (scalarLift_spec.2.1 z).ne

private theorem nativeTriple_first (c : ℂ) (z : UpperHalfPlane) :
    nativeTriple c (a₁ • z) = firstTransform (nativeTriple c z).1 (nativeTriple c z).2.1
      (nativeTriple c z).2.2 := by
  simp only [nativeTriple, firstTransform, shiftedSecond, scalarLift_spec.2.2.2.1 z,
    firstAffineFunction_spec.2.2.1 z, Prod.mk.injEq, true_and]
  linear_combination secondAffineFunction_spec.1.2.2.1 z

private theorem nativeTriple_second (c : ℂ) (z : UpperHalfPlane) :
    nativeTriple c (a₂ • z) = secondTransform (nativeTriple c z).1 (nativeTriple c z).2.1
      (nativeTriple c z).2.2 := by
  simp only [nativeTriple, secondTransform, shiftedSecond, scalarLift_spec.2.2.2.2 z,
    firstAffineFunction_spec.2.2.2 z, Prod.mk.injEq, true_and]
  linear_combination secondAffineFunction_spec.1.2.2.2 z

private theorem marking_conj_homology (g : Γ) :
    markingInvolution*(homologyRep g : M4)*markingInvolution = (homologyRep (factorInversion g) : M4) := by
  have hJ := markingInvolution_identities
  induction g using gamma_induction with
  | h1 => simp [hJ.1]
  | ha₁ =>
    rw [show factorInversion a₁ = a₁⁻¹ from (Monoid.Coprod.factorInversion_factors _ _).1 _,
      map_inv, homologyRep_a₁, A₁gl_val, hJ.2.2.1, Matrix.mul_assoc, hJ.1, Matrix.mul_one]
  | ha₂ =>
    rw [show factorInversion a₂ = a₂⁻¹ from (Monoid.Coprod.factorInversion_factors _ _).2.1 _,
      map_inv, homologyRep_a₂, A₂gl_val, hJ.2.2.2.1, Matrix.mul_assoc, hJ.1, Matrix.mul_one]
  | hmul x y hx hy =>
    rw [map_mul, map_mul, map_mul, Units.val_mul, Units.val_mul, ← hx, ← hy]
    calc markingInvolution * ((homologyRep x : M4) * (homologyRep y : M4)) * markingInvolution
        = markingInvolution * (homologyRep x : M4) * (markingInvolution * markingInvolution) *
            (homologyRep y : M4) * markingInvolution := by
          rw [hJ.1]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]

/-- Factor inversion inverts the generators; `J` conjugates the homology representation into its
composite with factor inversion; and the converted datum transforms under the inverse generators
by the native generator formulas. -/
theorem inverse_generator_covariance (c : ℂ) (hc : AdmissibleConstant c) :
    factorInversion a₁ = a₁⁻¹ ∧ factorInversion a₂ = a₂⁻¹ ∧ Function.Involutive factorInversion ∧
    (∀ g : Γ, markingInvolution*(homologyRep g : M4)*markingInvolution = (homologyRep (factorInversion g) : M4)) ∧
    (∀ z, upperTriple c (a₁⁻¹ • z) = firstTransform (upperTriple c z).1 (upperTriple c z).2.1 (upperTriple c z).2.2) ∧
    (∀ z, upperTriple c (a₂⁻¹ • z) = secondTransform (upperTriple c z).1 (upperTriple c z).2.1 (upperTriple c z).2.2) := by
  have hF := Monoid.Coprod.factorInversion_factors (Multiplicative (ZMod 3)) (Multiplicative (ZMod 4))
  refine ⟨hF.1 _, hF.2.1 _, hF.2.2, marking_conj_homology, fun z => ?_, fun z => ?_⟩
  · have hz : z = a₁ • a₁⁻¹ • z := by rw [smul_inv_smul]
    conv_rhs => rw [hz]
    simp only [upperTriple]
    rw [nativeTriple_first]
    exact ((conversion_intertwines _ (upperTriple_im_ne c _)).1).symm
  · have hz : z = a₂ • a₂⁻¹ • z := by rw [smul_inv_smul]
    conv_rhs => rw [hz]
    simp only [upperTriple]
    rw [nativeTriple_second]
    exact ((conversion_intertwines _ (upperTriple_im_ne c _)).2).symm

private theorem castC_mul (A B : M4) :
    (A * B).map (Int.cast : ℤ → ℂ) = A.map (Int.cast : ℤ → ℂ) * B.map (Int.cast : ℤ → ℂ) :=
  Matrix.map_mul (f := Int.castRingHom ℂ)

/-- Membership in the row plane is orthogonality to the kernel plane for the dot product. -/
private theorem mem_rowPlane_iff (p : ℂ × ℂ × ℂ) (x : Fin 4 → ℂ) :
    x ∈ rowPlane p ↔ ∀ y ∈ nativeGraphPlane p.1 p.2.1 p.2.2, dotProduct x y = 0 := by
  have h := planes_annihilator p
  constructor
  · intro hx y hy
    have : coordinateDual x ∈ (nativeGraphPlane p.1 p.2.1 p.2.2).dualAnnihilator := by
      rw [← h]; exact ⟨x, hx, rfl⟩
    exact (Submodule.mem_dualAnnihilator _).1 this y hy
  · intro hx
    have : coordinateDual x ∈ (rowPlane p).map coordinateDual.toLinearMap := by
      rw [h, Submodule.mem_dualAnnihilator]; exact hx
    obtain ⟨y, hy, hxy⟩ := this
    rwa [← coordinateDual.injective hxy]

/-- If the kernel planes are related by `A`, the row planes are related by the contragredient `T`
(`Aᵀ T = 1`). -/
private theorem rowPlane_covariance (p q : ℂ × ℂ × ℂ) (A T : M4) (hAT : A.transpose * T = 1)
    (hk : nativeGraphPlane q.1 q.2.1 q.2.2 =
      (nativeGraphPlane p.1 p.2.1 p.2.2).map (A.map (Int.cast : ℤ → ℂ)).toLin') :
    rowPlane q = (rowPlane p).map (T.map (Int.cast : ℤ → ℂ)).toLin' := by
  have hT : (A.map (Int.cast : ℤ → ℂ)).transpose * T.map (Int.cast : ℤ → ℂ) = 1 := by
    rw [← Matrix.transpose_map, ← castC_mul, hAT]
    exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have hT' : T.map (Int.cast : ℤ → ℂ) * (A.map (Int.cast : ℤ → ℂ)).transpose = 1 :=
    mul_eq_one_comm.1 hT
  ext x
  rw [mem_rowPlane_iff, hk]
  constructor
  · intro hx
    refine ⟨(A.map (Int.cast : ℤ → ℂ)).transpose.mulVec x, (mem_rowPlane_iff _ _).2 fun y hy => ?_, ?_⟩
    · rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
      exact hx _ ⟨y, hy, rfl⟩
    · rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hT', Matrix.one_mulVec]
  · rintro ⟨r, hr, rfl⟩ y ⟨w, hw, rfl⟩
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hT, Matrix.one_mulVec]
    exact (mem_rowPlane_iff _ _).1 hr w hw

/-- The converted kernel planes transform by `A_{φ(g)}` and the converted row planes by the
contragredient cohomology representation. -/
theorem converted_plane_covariance (c : ℂ) (hc : AdmissibleConstant c) (g : Γ) (z : UpperHalfPlane) :
    nativeGraphPlane (upperTriple c (g • z)).1 (upperTriple c (g • z)).2.1 (upperTriple c (g • z)).2.2 =
      (nativeGraphPlane (upperTriple c z).1 (upperTriple c z).2.1 (upperTriple c z).2.2).map
        ((homologyRep (factorInversion g) : M4).map (Int.cast : ℤ → ℂ)).toLin' ∧
    rowPlane (upperTriple c (g • z)) = (rowPlane (upperTriple c z)).map
      ((cohomologyRep (factorInversion g) : M4).map (Int.cast : ℤ → ℂ)).toLin' := by
  have hne : ∀ w, (nativeTriple c w).1 ≠ 0 := fun w h =>
    upperTriple_im_ne c w (by rw [h, Complex.zero_im])
  set A := (homologyRep (factorInversion g) : M4) with hA
  set B := (homologyRep g : M4) with hB
  have hJ := markingInvolution_identities
  have hJA : markingInvolution * B = A * markingInvolution := by
    rw [hA, ← marking_conj_homology g, Matrix.mul_assoc, hJ.1, Matrix.mul_one]
  have hJc : ∀ x, markingComplex x = (markingInvolution.map (Int.cast : ℤ → ℂ)).mulVec x :=
    fun x => (marking_coordinates 0 x).2
  have hker : nativeGraphPlane (upperTriple c (g • z)).1 (upperTriple c (g • z)).2.1 (upperTriple c (g • z)).2.2 =
      (nativeGraphPlane (upperTriple c z).1 (upperTriple c z).2.1 (upperTriple c z).2.2).map
        (A.map (Int.cast : ℤ → ℂ)).toLin' := by
    simp only [upperTriple]
    rw [converted_kernel _ (hne _), converted_kernel _ (hne _)]
    rw [show nativeTriple c (g • z) = (scalarLift (g • z), firstAffineFunction (g • z),
      shiftedSecond c (g • z)) from rfl, native_kernel_covariance c hc g z]
    rw [← Submodule.map_comp, ← Submodule.map_comp]
    congr 1
    refine LinearMap.ext fun x => ?_
    change markingComplex ((B.map (Int.cast : ℤ → ℂ)).mulVec x) =
      (A.map (Int.cast : ℤ → ℂ)).mulVec (markingComplex x)
    rw [hJc, hJc, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← castC_mul, ← castC_mul, hJA]
  refine ⟨hker, rowPlane_covariance _ _ A _ ?_ hker⟩
  rw [hA, homologyRep_transpose_mul_cohomologyRep]

/-- The reversed peripheral element `b₀ = (b₁ b₂)⁻¹` with `b_i = a_i⁻¹`. -/
def reversedPeripheral : Γ := (a₁⁻¹*a₂⁻¹)⁻¹
/-- The rebased cusp logarithm `ζ ∘ a₁`. -/
def rebasedLog (z : UpperHalfPlane) : ℂ := cuspParameter (a₁ • z)
/-- The rebased cusp parameter `exp (2πi ζ(a₁ z))`. -/
def rebasedParameter (z : UpperHalfPlane) : ℂ := Complex.exp (2*Real.pi*Complex.I*rebasedLog z)

/-- `b₀ = a₂ a₁ = a₁⁻¹ a₀⁻¹ a₁`, with raw homology `J M₀ J = A₂ A₁ = A₁⁻¹ M₀⁻¹ A₁`. -/
theorem reversed_peripheral_word : reversedPeripheral = a₂*a₁ ∧
    reversedPeripheral = a₁⁻¹*a₀⁻¹*a₁ ∧
    markingInvolution*M₀*markingInvolution = A₂*A₁ ∧
    markingInvolution*M₀*markingInvolution = (↑(A₁gl⁻¹) : M4)*M₀inv*A₁ := by
  have h := PeripheralTransport.inverse_peripheral a₁ a₂
  refine ⟨h.1, ?_, by decide, ?_⟩
  · rw [reversedPeripheral, h.2, a₀]
  · change markingInvolution*M₀*markingInvolution = A₁^2*M₀inv*A₁
    decide

private theorem cuspParameter_inv_shift (w : UpperHalfPlane) :
    cuspParameter (a₀⁻¹ • w) = cuspParameter w - 1 := by
  have := cuspParameter_shift (a₀⁻¹ • w)
  rw [smul_inv_smul] at this
  linear_combination -this

private theorem rebasedLog_reversed (w : UpperHalfPlane) :
    rebasedLog (reversedPeripheral • w) = rebasedLog w-1 := by
  have hw : a₁ • reversedPeripheral • w = a₀⁻¹ • a₁ • w := by
    rw [← mul_smul, ← mul_smul, reversed_peripheral_word.2.1, a₀, inv_inv]
    congr 1
    group
  rw [rebasedLog, hw, cuspParameter_inv_shift, rebasedLog]

/-- `b₀` decreases the rebased cusp logarithm by `1` and fixes the rebased parameter; the
converted datum increments by `(T - 1, U, B + 1)` under `b₀`. -/
theorem reversed_peripheral_coordinate (c : ℂ) (hc : AdmissibleConstant c) (z : UpperHalfPlane) :
    rebasedLog (reversedPeripheral • z) = rebasedLog z-1 ∧
    rebasedLog (reversedPeripheral⁻¹ • z) = rebasedLog z+1 ∧
    rebasedParameter (reversedPeripheral • z) = rebasedParameter z ∧
    upperTriple c (reversedPeripheral • z) = ((upperTriple c z).1-1,(upperTriple c z).2.1,(upperTriple c z).2.2+1) := by
  have hL := rebasedLog_reversed
  refine ⟨hL z, ?_, ?_, ?_⟩
  · have := hL (reversedPeripheral⁻¹ • z)
    rw [smul_inv_smul] at this
    linear_combination -this
  · rw [rebasedParameter, rebasedParameter, hL, mul_sub, mul_one, Complex.exp_sub,
      Complex.exp_two_pi_mul_I, div_one]
  · have hG := inverse_generator_covariance c hc
    set y := reversedPeripheral • z with hy
    have hz : z = a₁⁻¹ • a₂⁻¹ • y := by
      rw [← mul_smul, hy, ← mul_smul, reversedPeripheral, mul_inv_cancel, one_smul]
    have hT : (upperTriple c y).1 ≠ 0 := by
      simp only [upperTriple, conversion]
      exact one_div_ne_zero (fun h => upperTriple_im_ne c y (by rw [h, Complex.zero_im]))
    have hcalc : upperTriple c z = ((upperTriple c y).1+1,(upperTriple c y).2.1,(upperTriple c y).2.2-1) := by
      rw [hz, hG.2.2.2.2.1, hG.2.2.2.2.2]
      exact native_transform_product _ _ _ hT
    rw [hcalc]
    ext <;> simp

/-- The shift `(v₁ + 2 e_δ)/3` of the first converted finite lift. -/
def convertedShiftOne : E 4 := (1/3:ℝ) • realVec (v₁+2 • eδ)
/-- The shift `v₂/4` of the second converted finite lift. -/
def convertedShiftTwo : E 4 := (1/4:ℝ) • realVec v₂
/-- The induced involution `(r₁, r₂) ↦ (2 - r₁, -r₂)` of the finite residues. -/
def residueInvolution (r : ZMod 3 × ZMod 4) : ZMod 3 × ZMod 4 := (2-r.1,-r.2)
/-- The first converted finite lift `J ã₁⁻¹ J`. -/
def convertedLiftOne : Total 4 ≃ₜ Total 4 := totalMarking*liftHomeo₁⁻¹*totalMarking
/-- The second converted finite lift `J ã₂⁻¹ J`. -/
def convertedLiftTwo : Total 4 ≃ₜ Total 4 := totalMarking*liftHomeo₂⁻¹*totalMarking

private theorem realMat_A₁_cube : realMat A₁ * (realMat A₁ * realMat A₁) = 1 := by
  rw [← realMat_mul, ← realMat_mul, show A₁ * (A₁ * A₁) = 1 by decide, realMat_one]

private theorem realMat_A₂_four :
    realMat A₂ * (realMat A₂ * (realMat A₂ * realMat A₂)) = 1 := by
  rw [← realMat_mul, ← realMat_mul, ← realMat_mul,
    show A₂ * (A₂ * (A₂ * A₂)) = 1 by decide, realMat_one]

/-- The two converted finite lifts in coordinates. -/
theorem converted_lift_coordinates (z : UpperHalfPlane) (x : E 4) :
    convertedLiftOne (z,x) = (a₁⁻¹ • z,(realMat A₁).mulVec x+convertedShiftOne) ∧
    convertedLiftTwo (z,x) = (a₂⁻¹ • z,(realMat A₂).mulVec x+convertedShiftTwo) := by
  have hM : ∀ y : E 4, markingReal y = (realMat markingInvolution).mulVec y :=
    fun y => (marking_coordinates y 0).1
  constructor
  · set y := (liftHomeo₁⁻¹ (z, markingReal x)).2 with hy
    have h1 : (realMat A₁).mulVec y + paperData.shift₁ = markingReal x :=
      paperData.liftHomeo₁_symm_snd (z, markingReal x)
    have hy' : y = (realMat (A₁*A₁)).mulVec (markingReal x - paperData.shift₁) := by
      rw [← h1, add_sub_cancel_right, Matrix.mulVec_mulVec, realMat_mul, Matrix.mul_assoc,
        realMat_A₁_cube, Matrix.one_mulVec]
    have hJ : markingInvolution * (A₁*A₁) * markingInvolution = A₁ := by decide
    have hs : (realMat (A₁*A₁)).mulVec paperData.shift₁ = paperData.shift₁ := by
      have h := paperData.realMat_A₁_mulVec_shift₁
      change (realMat A₁).mulVec paperData.shift₁ = paperData.shift₁ at h
      rw [realMat_mul, ← Matrix.mulVec_mulVec, h, h]
    have hJv : markingInvolution.mulVec v₁ = -v₁-2 • eδ := by decide
    refine Prod.ext ?_ ?_
    · change (baseAction a₁).symm z = baseAction a₁⁻¹ z
      rw [map_inv]; rfl
    · change markingReal y = (realMat A₁).mulVec x + convertedShiftOne
      rw [hy', hM, hM, Matrix.mulVec_sub, hs, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, ← realMat_mul, ← realMat_mul, hJ, convertedShiftOne,
        LatticeData.shift₁, Matrix.mulVec_smul, realMat_mulVec_realVec]
      change _ - (1/3:ℝ) • realVec (markingInvolution.mulVec v₁) = _
      rw [hJv, sub_eq_add_neg, ← smul_neg]
      congr 2
      funext i; simp [realVec]; ring
  · set y := (liftHomeo₂⁻¹ (z, markingReal x)).2 with hy
    have h1 : (realMat A₂).mulVec y + paperData.shift₂ = markingReal x :=
      paperData.liftHomeo₂_symm_snd (z, markingReal x)
    have hy' : y = (realMat (A₂*(A₂*A₂))).mulVec (markingReal x - paperData.shift₂) := by
      rw [← h1, add_sub_cancel_right, Matrix.mulVec_mulVec, realMat_mul, realMat_mul,
        Matrix.mul_assoc, Matrix.mul_assoc, realMat_A₂_four, Matrix.one_mulVec]
    have hJ : markingInvolution * (A₂*(A₂*A₂)) * markingInvolution = A₂ := by decide
    have hs : (realMat (A₂*(A₂*A₂))).mulVec paperData.shift₂ = paperData.shift₂ := by
      have h := paperData.realMat_A₂_mulVec_shift₂
      change (realMat A₂).mulVec paperData.shift₂ = paperData.shift₂ at h
      rw [realMat_mul, realMat_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h, h, h]
    have hJv : markingInvolution.mulVec v₂ = -v₂ := by decide
    refine Prod.ext ?_ ?_
    · change (baseAction a₂).symm z = baseAction a₂⁻¹ z
      rw [map_inv]; rfl
    · change markingReal y = (realMat A₂).mulVec x + convertedShiftTwo
      rw [hy', hM, hM, Matrix.mulVec_sub, hs, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, ← realMat_mul, ← realMat_mul, hJ, convertedShiftTwo,
        LatticeData.shift₂, Matrix.mulVec_smul, realMat_mulVec_realVec]
      change _ - (1/4:ℝ) • realVec (markingInvolution.mulVec v₂) = _
      rw [hJv, sub_eq_add_neg, ← smul_neg]
      congr 2
      funext i; simp [realVec]

private theorem affine_iterate (M : Matrix (Fin 4) (Fin 4) ℝ) (c : E 4) (hc : M.mulVec c = c)
    (n : ℕ) (x : E 4) : (fun y => M.mulVec y + c)^[n] x = (M^n).mulVec x + (n:ℝ) • c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Matrix.mulVec_add, Matrix.mulVec_smul, hc,
      Matrix.mulVec_mulVec, ← pow_succ']
    push_cast
    rw [add_smul, one_smul, add_assoc]

/-- The fibre parts of the converted finite lifts have cubes, resp. fourth powers, the
translations by `v₁ + 2 e_δ`, resp. `v₂`. -/
theorem converted_finite_powers :
    (∀ x : E 4, (fun y => (realMat A₁).mulVec y+convertedShiftOne)^[3] x = x+realVec (v₁+2 • eδ)) ∧
    (∀ x : E 4, (fun y => (realMat A₂).mulVec y+convertedShiftTwo)^[4] x = x+realVec v₂) := by
  have hc1 : (realMat A₁).mulVec convertedShiftOne = convertedShiftOne := by
    rw [convertedShiftOne, Matrix.mulVec_smul, realMat_mulVec_realVec,
      show A₁.mulVec (v₁+2 • eδ) = v₁+2 • eδ by decide]
  have hc2 : (realMat A₂).mulVec convertedShiftTwo = convertedShiftTwo := by
    rw [convertedShiftTwo, Matrix.mulVec_smul, realMat_mulVec_realVec, A₂_mulVec_v₂]
  constructor
  · intro x
    rw [affine_iterate _ _ hc1, ← realMat_pow, A₁_pow_three, realMat_one, Matrix.one_mulVec,
      convertedShiftOne, smul_smul]
    norm_num
  · intro x
    rw [affine_iterate _ _ hc2, ← realMat_pow, A₂_pow_four, realMat_one, Matrix.one_mulVec,
      convertedShiftTwo, smul_smul]
    norm_num

/-- The converted finite lifts have cubes, resp. fourth powers, the lattice translations by
`v₁ + 2 e_δ`, resp. `v₂`. -/
theorem converted_lift_powers : convertedLiftOne^3 = translationHomeo (v₁+2 • eδ) ∧
    convertedLiftTwo^4 = translationHomeo v₂ := by
  have hpow : ∀ (f : Total 4 ≃ₜ Total 4) (g : Γ) (F : E 4 → E 4),
      (∀ z x, f (z, x) = (g • z, F x)) → ∀ (n : ℕ) z x, (f^n) (z, x) = ((g^n) • z, F^[n] x) := by
    intro f g F hf n
    induction n with
    | zero => intro z x; simp
    | succ n ih =>
      intro z x
      rw [pow_succ', Homeomorph.mul_apply, ih, hf, Function.iterate_succ_apply', pow_succ',
        mul_smul]
  have hc := converted_lift_coordinates
  have hp := converted_finite_powers
  constructor
  · refine Homeomorph.ext fun ⟨z, x⟩ => ?_
    rw [hpow _ _ _ (fun z x => (hc z x).1), translationHomeo_apply, hp.1, inv_pow, a₁_pow_three,
      inv_one, one_smul]
  · refine Homeomorph.ext fun ⟨z, x⟩ => ?_
    rw [hpow _ _ _ (fun z x => (hc z x).2), translationHomeo_apply, hp.2, inv_pow, a₂_pow_four,
      inv_one, one_smul]

/-- `J v₁ = -v₁ - 2 e_δ` and `J v₂ = -v₂`, the converted shifts are the negated transported
shifts, and the residues of admissible representatives transform by `(r₁, r₂) ↦ (2 - r₁, -r₂)`. -/
theorem finite_marking_transport :
    markingInvolution.mulVec v₁ = -v₁-2 • eδ ∧ markingInvolution.mulVec v₂ = -v₂ ∧
    convertedShiftOne = -markingReal paperData.shift₁ ∧ convertedShiftTwo = -markingReal paperData.shift₂ ∧
    Function.Involutive residueInvolution ∧ residueInvolution (0,0) = (2,0) ∧
    (∀ r₁ r₂ : ℤ,
      -markingInvolution.mulVec (v₁+r₁ • eδ) = v₁+(2-r₁) • eδ ∧
      -markingInvolution.mulVec (v₂+r₂ • eδ) = v₂+(-r₂) • eδ) := by
  have h1 : markingInvolution.mulVec v₁ = -v₁-2 • eδ := by decide
  have h2 : markingInvolution.mulVec v₂ = -v₂ := by decide
  have hδ : markingInvolution.mulVec eδ = eδ := markingInvolution_identities.2.2.2.2.2.2.2
  have hM : ∀ y : E 4, markingReal y = (realMat markingInvolution).mulVec y :=
    fun y => (marking_coordinates y 0).1
  refine ⟨h1, h2, ?_, ?_, fun r => ?_, ?_, fun r₁ r₂ => ⟨?_, ?_⟩⟩
  · rw [hM, LatticeData.shift₁, Matrix.mulVec_smul, realMat_mulVec_realVec, convertedShiftOne,
      ← smul_neg]
    change _ = (1/3:ℝ) • -realVec (markingInvolution.mulVec v₁)
    rw [h1]
    congr 1
    funext i; simp [realVec]; ring
  · rw [hM, LatticeData.shift₂, Matrix.mulVec_smul, realMat_mulVec_realVec, convertedShiftTwo,
      ← smul_neg]
    change _ = (1/4:ℝ) • -realVec (markingInvolution.mulVec v₂)
    rw [h2]
    congr 1
    funext i; simp [realVec]
  · simp [residueInvolution]
  · simp [residueInvolution]
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, h1, hδ]
    module
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, h2, hδ]
    module

/-- The finite charge table in the native, transported and converted conventions. -/
theorem finite_charge_table :
    (γ v₁,γ v₂) = (1,-1) ∧
    (-γ (markingInvolution.mulVec v₁),-γ (markingInvolution.mulVec v₂)) = (1,-1) ∧
    (γ (markingInvolution.mulVec v₁),γ (markingInvolution.mulVec v₂)) = (-1,1) ∧
    (γ (-markingInvolution.mulVec v₁),γ (-markingInvolution.mulVec v₂)) = (1,-1) ∧
    (-γ (-markingInvolution.mulVec v₁),-γ (-markingInvolution.mulVec v₂)) = (-1,1) := by
  have hγ := markingInvolution_identities.2.2.2.2.2.2.1
  simp only [map_neg, hγ, γ_v₁, γ_v₂, neg_neg]
  norm_num

/-- The shift of the converted cusp lift. -/
def convertedCuspShift : E 4 := -(realMat M₀).mulVec ((realMat A₁).mulVec convertedShiftTwo+convertedShiftOne)
/-- The converted cusp lift `(J ã₁⁻¹ J · J ã₂⁻¹ J)⁻¹`. -/
def convertedCuspLift : Total 4 ≃ₜ Total 4 := (convertedLiftOne*convertedLiftTwo)⁻¹

private theorem totalMarking_sq : totalMarking*totalMarking = 1 :=
  Homeomorph.ext fun ⟨z, x⟩ => by
    rw [Homeomorph.mul_apply, totalMarking_apply, totalMarking_apply, marking_involutive.1 x]
    rfl

/-- The converted cusp lift is `J ã₂ ã₁ J`; it covers `b₀` with linear part `M₀`. -/
theorem converted_cusp_lift : convertedCuspLift = totalMarking*liftHomeo₂*liftHomeo₁*totalMarking ∧
    ∀ z x, convertedCuspLift (z,x) = (reversedPeripheral • z,(realMat M₀).mulVec x+convertedCuspShift) := by
  have hM : totalMarking⁻¹ = totalMarking := (eq_inv_of_mul_eq_one_left totalMarking_sq).symm
  refine ⟨?_, fun z x => ?_⟩
  · simp only [convertedCuspLift, convertedLiftOne, convertedLiftTwo, mul_inv_rev, inv_inv, hM]
    simp only [mul_assoc]
    rw [← mul_assoc totalMarking totalMarking, totalMarking_sq, one_mul]
  · rw [convertedCuspLift, Homeomorph.inv_apply, Homeomorph.symm_apply_eq, Homeomorph.mul_apply,
      (converted_lift_coordinates _ _).2, (converted_lift_coordinates _ _).1]
    refine Prod.ext ?_ ?_
    · change z = a₁⁻¹ • a₂⁻¹ • reversedPeripheral • z
      rw [← mul_smul, ← mul_smul, reversedPeripheral, mul_inv_cancel, one_smul]
    · change x = (realMat A₁).mulVec ((realMat A₂).mulVec ((realMat M₀).mulVec x+convertedCuspShift) +
        convertedShiftTwo) + convertedShiftOne
      have h1 : realMat A₁ * realMat A₂ * realMat M₀ = 1 := by
        rw [← realMat_mul, ← realMat_mul, A₁_mul_A₂_mul_M₀, realMat_one]
      rw [convertedCuspShift, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add,
        Matrix.mulVec_neg, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec, Matrix.one_mulVec]
      abel

/-- The native cusp shift, its transport by `J`, and the converted cusp shift
`c₀ - (2/3) e_δ`. -/
theorem affine_cusp_transport : paperData.cuspShift = ![-1/12,1/12,-1/12,4/12] ∧
    markingReal paperData.cuspShift = ![1/12,7/12,-7/12,4/12] ∧
    convertedCuspShift = paperData.cuspShift-(2/3:ℝ) • realVec eδ ∧
    convertedCuspShift = ![-1/12,1/12,-1/12,-4/12] := by
  have hc0 := native_affine_shifts.2.2.1
  have hconv : convertedCuspShift = ![-1/12,1/12,-1/12,-4/12] := by
    ext i
    fin_cases i <;> norm_num [convertedCuspShift, convertedShiftOne, convertedShiftTwo, realMat, M₀,
      A₁, v₁, v₂, ε, ε', eδ, realVec, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.vecHead,
      Matrix.vecTail, Matrix.cons_val_two, Matrix.cons_val_three]
  refine ⟨hc0, ?_, ?_, hconv⟩
  · rw [(marking_coordinates _ 0).1, hc0]
    ext i
    fin_cases i <;> norm_num [realMat, markingInvolution, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail]
  · rw [hconv, hc0]
    ext i
    fin_cases i <;> norm_num [eδ, realVec]

private theorem convertedShift_charges :
    (12*convertedShiftOne 0,12*convertedShiftTwo 0,12*convertedCuspShift 0) = ((4:ℝ),(-3:ℝ),(-1:ℝ)) := by
  rw [affine_cusp_transport.2.2.2]
  norm_num [convertedShiftOne, convertedShiftTwo, realVec, v₁, v₂, ε, ε', eδ]

private theorem markingReal_zero_coord (x : E 4) : (markingReal x) 0 = -x 0 := by
  rw [(marking_coordinates x 0).1]
  simp [realMat, markingInvolution, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- The deck character on the native generators, the converted coordinate charges, the sign
reversal of the coordinate charge under `J`, and the native `p(ℓ) = 12 ℓ - 1`. -/
theorem signed_deck_receipt :
    deckCharacter dLift₁ = Multiplicative.ofAdd 4 ∧ deckCharacter dLift₂ = Multiplicative.ofAdd (-3) ∧
    deckCharacter dLift₀ = Multiplicative.ofAdd (-1) ∧
    (12*convertedShiftOne 0,12*convertedShiftTwo 0,12*convertedCuspShift 0) = (4,-3,-1) ∧
    (∀ x : E 4, 12*(markingReal x) 0 = -(12*x 0)) ∧
    (∀ ℓ : ℤ, p ℓ = 12*ℓ-1) ∧ p 0 = -1 :=
  ⟨deckCharacter_dLift₁, deckCharacter_dLift₂, deckCharacter_dLift₀, convertedShift_charges,
    fun x => by rw [markingReal_zero_coord]; ring, p_eq, p_zero⟩

/-- Conjugation by the total marking negates the coordinate deck charge, which stays integral. -/
theorem deck_character_transport (g : DeckGroup) :
    deckChargeReal (totalMarking*g.val*totalMarking) = -deckChargeReal g.val ∧
    ∃ n : ℤ, deckChargeReal (totalMarking*g.val*totalMarking) = n := by
  obtain ⟨b, c, hg⟩ := paperData.deckGroup_le_affineLift g.2
  have h : deckChargeReal (totalMarking*g.val*totalMarking) = -deckChargeReal g.val := by
    simp only [deckChargeReal, affinePart, Homeomorph.mul_apply]
    rw [show totalMarking (UpperHalfPlane.I, 0) = (UpperHalfPlane.I, 0) by
      rw [totalMarking_apply, map_zero]]
    rw [hg.1, totalMarking_apply, Matrix.mulVec_zero, zero_add]
    change 12 * (markingReal c) 0 = -(12 * c 0)
    rw [markingReal_zero_coord]; ring
  refine ⟨h, ?_⟩
  obtain ⟨n, hn⟩ := deckChargeReal_int g.2
  exact ⟨-n, by rw [h, hn]; push_cast; ring⟩

/-- The coordinate charges of the converted lifts are `4`, `-3`, `-1`. -/
theorem converted_deck_values : deckChargeReal convertedLiftOne = 4 ∧
    deckChargeReal convertedLiftTwo = -3 ∧ deckChargeReal convertedCuspLift = -1 := by
  have hc := convertedShift_charges
  simp only [Prod.mk.injEq] at hc
  refine ⟨?_, ?_, ?_⟩
  · rw [deckChargeReal, affinePart, (converted_lift_coordinates _ _).1, Matrix.mulVec_zero, zero_add]
    exact hc.1
  · rw [deckChargeReal, affinePart, (converted_lift_coordinates _ _).2, Matrix.mulVec_zero, zero_add]
    exact hc.2.1
  · rw [deckChargeReal, affinePart, converted_cusp_lift.2, Matrix.mulVec_zero, zero_add]
    exact hc.2.2

/-- The transported splitting vector `s⁺ = -J s`. -/
def transportedSplitting (s : Λ) : Λ := -markingInvolution.mulVec s

/-- The marked extension data transport jointly along `-J`: the splitting, the cocycle, the
kernel vectors and the charges. -/
theorem noether_joint_transport (s : Λ) (hs : γ s = 1) (g : Γ) (v : Λ) :
    γ (transportedSplitting s) = 1 ∧
    (homologyRep (factorInversion g) : M4).mulVec (transportedSplitting s)-transportedSplitting s =
      -markingInvolution.mulVec ((homologyRep g : M4).mulVec s-s) ∧
    -markingInvolution.mulVec v =
      -markingInvolution.mulVec (v-(γ v) • s)+(γ v) • transportedSplitting s ∧
    γ (-markingInvolution.mulVec v) = γ v := by
  have hγ := markingInvolution_identities.2.2.2.2.2.2.1
  have hJ := markingInvolution_identities.1
  have hconj : (homologyRep (factorInversion g) : M4) * markingInvolution =
      markingInvolution * (homologyRep g : M4) := by
    rw [← marking_conj_homology g, Matrix.mul_assoc, hJ, Matrix.mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [transportedSplitting, map_neg, hγ, neg_neg, hs]
  · rw [transportedSplitting, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hconj,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_sub]
    abel
  · rw [transportedSplitting, Matrix.mulVec_sub, Matrix.mulVec_smul, smul_neg]
    abel
  · rw [map_neg, hγ, neg_neg]

theorem transportedSplitting_eγ : transportedSplitting eγ = eγ+6 • eu-6 • ew := by decide

/-- The image `(1 - M₀) Λ` of the cusp monodromy. -/
def cuspImage : Submodule ℤ Λ := (Matrix.toLin' (1-M₀)).range
/-- The integral cusp coinvariants `Λ / (1 - M₀) Λ`. -/
abbrev cuspCoinvariants := Λ ⧸ cuspImage

private theorem M₀_sub_one_mulVec (x : Λ) : (M₀-1).mulVec x = ![0,0,x 1,-x 0] := by
  funext i
  fin_cases i <;> simp [M₀, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private theorem mem_cuspImage (y : Λ) : y ∈ cuspImage ↔ y 0 = 0 ∧ y 1 = 0 := by
  have h1 : ∀ x : Λ, (1-M₀).mulVec x = -![0,0,x 1,-x 0] := by
    intro x
    rw [← M₀_sub_one_mulVec, ← Matrix.neg_mulVec, neg_sub]
  constructor
  · rintro ⟨x, rfl⟩
    rw [Matrix.toLin'_apply, h1]
    simp
  · rintro ⟨h0, h1'⟩
    refine ⟨![y 3, -y 2, 0, 0], ?_⟩
    rw [Matrix.toLin'_apply, h1]
    funext i
    fin_cases i <;> simp [h0, h1']

/-- The first two coordinates `x ↦ (x₀, x₁)` of the lattice. -/
private def cuspCoordinateMap : Λ →ₗ[ℤ] ℤ × ℤ := (LinearMap.proj 0).prod (LinearMap.proj 1)

private theorem cuspCoordinateMap_surjective : Function.Surjective cuspCoordinateMap :=
  fun ab => ⟨![ab.1, ab.2, 0, 0], by simp [cuspCoordinateMap]⟩

private theorem cuspImage_eq_ker : cuspImage = LinearMap.ker cuspCoordinateMap := by
  ext y
  rw [mem_cuspImage, LinearMap.mem_ker]
  simp [cuspCoordinateMap, Prod.ext_iff]

/-- The coordinates `(x₀, x₁)` of the cusp coinvariants. -/
def cuspCoinvariantCoordinates : cuspCoinvariants ≃ₗ[ℤ] (ℤ × ℤ) :=
  (Submodule.quotEquivOfEq _ _ cuspImage_eq_ker).trans
    (LinearMap.quotKerEquivOfSurjective _ cuspCoordinateMap_surjective)

theorem cuspCoinvariantCoordinates_mk (x : Λ) : cuspCoinvariantCoordinates (cuspImage.mkQ x) = (x 0,x 1) :=
  rfl

/-- `(1 - M₀) Λ = ℤ e_w ⊕ ℤ e_δ`, from `(M₀ - 1) x = (0, 0, x₁, -x₀)`. -/
theorem cuspImage_exact : cuspImage = Submodule.span ℤ {ew,eδ} ∧
    ∀ x : Λ, (M₀-1).mulVec x = ![0,0,x 1,-x 0] := by
  refine ⟨?_, M₀_sub_one_mulVec⟩
  apply le_antisymm
  · intro y hy
    rw [mem_cuspImage] at hy
    have : y = y 2 • ew + y 3 • eδ := by
      funext i; fin_cases i <;> simp [ew, eδ, hy.1, hy.2]
    rw [this]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rw [Submodule.span_le]
    rintro y (rfl | rfl) <;> rw [SetLike.mem_coe, mem_cuspImage] <;> decide

/-- The rebasing matrix `C = A₁ J`. -/
def rebaseMatrix : M4 := A₁*markingInvolution

private theorem rebase_coords (lam : Λ) :
    (-(rebaseMatrix*M₀inv).mulVec lam) 0 = lam 0 ∧ (-(rebaseMatrix*M₀inv).mulVec lam) 1 = lam 1 ∧
    (-rebaseMatrix.mulVec lam) 0 = lam 0 ∧ (-rebaseMatrix.mulVec lam) 1 = lam 1 := by
  have h1 : rebaseMatrix*M₀inv = !![-1,0,0,0;0,-1,0,0;6,0,1,0;-3,1,0,1] := by decide
  have h2 : rebaseMatrix = !![-1,0,0,0;0,-1,0,0;6,1,1,0;-4,1,0,1] := by decide
  rw [h1, h2]
  simp [dotProduct, Fin.sum_univ_four]

private theorem rebase_inverse :
    -(rebaseMatrix*M₀inv) * -(M₀*markingInvolution*A₁^2) = 1 ∧
    -(M₀*markingInvolution*A₁^2) * -(rebaseMatrix*M₀inv) = 1 ∧
    M₀*markingInvolution*A₁^2 = rebaseMatrix*M₀inv := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

private theorem rebase_map_cuspImage :
    cuspImage.map (LinearEquiv.ofLinearMap (Matrix.toLin' (-(rebaseMatrix*M₀inv)))
      (Matrix.toLin' (-(M₀*markingInvolution*A₁^2)))
      (by rw [← Matrix.toLin'_mul, rebase_inverse.1, Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, rebase_inverse.2.1, Matrix.toLin'_one])).toLinearMap = cuspImage := by
  have hc : ∀ y : Λ, ((-(rebaseMatrix*M₀inv)).mulVec y) 0 = y 0 ∧
      ((-(rebaseMatrix*M₀inv)).mulVec y) 1 = y 1 := fun y => by
    rw [Matrix.neg_mulVec]; exact ⟨(rebase_coords y).1, (rebase_coords y).2.1⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, mem_cuspImage] at hx
    rw [mem_cuspImage]
    change ((-(rebaseMatrix*M₀inv)).mulVec x) 0 = 0 ∧ ((-(rebaseMatrix*M₀inv)).mulVec x) 1 = 0
    rw [(hc x).1, (hc x).2]
    exact hx
  · intro hy
    rw [mem_cuspImage] at hy
    refine ⟨(-(M₀*markingInvolution*A₁^2)).mulVec y, ?_, ?_⟩
    · rw [SetLike.mem_coe, mem_cuspImage, rebase_inverse.2.2, (hc y).1, (hc y).2]
      exact hy
    · change (-(rebaseMatrix*M₀inv)).mulVec ((-(M₀*markingInvolution*A₁^2)).mulVec y) = y
      rw [Matrix.mulVec_mulVec, rebase_inverse.1, Matrix.one_mulVec]

/-- The winding transport of the cusp coinvariants, induced by `λ ↦ -C M₀⁻¹ λ`. -/
def windingTransport : cuspCoinvariants ≃ₗ[ℤ] cuspCoinvariants :=
  Submodule.Quotient.equiv _ _ _ rebase_map_cuspImage

/-- The winding transport is `[λ] ↦ [-C M₀⁻¹ λ] = [-C λ]`. -/
theorem windingTransport_mk (lam : Λ) :
    windingTransport (cuspImage.mkQ lam) = cuspImage.mkQ (-(rebaseMatrix*M₀inv).mulVec lam) ∧
    windingTransport (cuspImage.mkQ lam) = cuspImage.mkQ (-rebaseMatrix.mulVec lam) := by
  have h1 : windingTransport (cuspImage.mkQ lam) = cuspImage.mkQ (-(rebaseMatrix*M₀inv).mulVec lam) := by
    change cuspImage.mkQ ((-(rebaseMatrix*M₀inv)).mulVec lam) = _
    rw [Matrix.neg_mulVec]
  refine ⟨h1, ?_⟩
  rw [h1, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, mem_cuspImage]
  have h := rebase_coords lam
  simp only [Pi.sub_apply, h.1, h.2.1, h.2.2.1, h.2.2.2, sub_self, and_self]

/-- The winding transport is the identity on the `ℤ²` coordinates. -/
theorem winding_coordinates (σ : cuspCoinvariants) : cuspCoinvariantCoordinates (windingTransport σ) = cuspCoinvariantCoordinates σ := by
  induction σ using Submodule.Quotient.induction_on with
  | H lam =>
    change cuspCoinvariantCoordinates (windingTransport (cuspImage.mkQ lam)) =
      cuspCoinvariantCoordinates (cuspImage.mkQ lam)
    rw [(windingTransport_mk lam).1, cuspCoinvariantCoordinates_mk, cuspCoinvariantCoordinates_mk,
      (rebase_coords lam).1, (rebase_coords lam).2.1]

/-- A boundary lift `E (s + 1) = M₀ E(s) + λ` reversed and rebased by `C` has defect
`-C M₀⁻¹ λ`. -/
theorem boundary_section_transport (E₀ : ℝ → E 4) (lam : Λ)
    (hE : ∀ s, E₀ (s+1) = (realMat M₀).mulVec (E₀ s)+realVec lam) :
    ∀ s, (realMat rebaseMatrix).mulVec (E₀ (-(s+1))) =
      (realMat M₀).mulVec ((realMat rebaseMatrix).mulVec (E₀ (-s))) +
        realVec (-(rebaseMatrix*M₀inv).mulVec lam) := by
  let eM : E 4 ≃ₗ[ℝ] E 4 := LinearEquiv.ofLinearMap (Matrix.toLin' (realMat M₀))
    (Matrix.toLin' (realMat M₀inv))
    (by rw [← Matrix.toLin'_mul, ← realMat_mul, M₀_mul_M₀inv, realMat_one, Matrix.toLin'_one])
    (by rw [← Matrix.toLin'_mul, ← realMat_mul, M₀inv_mul_M₀, realMat_one, Matrix.toLin'_one])
  let eC : E 4 ≃ₗ[ℝ] E 4 := LinearEquiv.ofLinearMap (Matrix.toLin' (realMat rebaseMatrix))
    (Matrix.toLin' (realMat (markingInvolution*A₁^2)))
    (by rw [← Matrix.toLin'_mul, ← realMat_mul,
          show rebaseMatrix*(markingInvolution*A₁^2) = 1 by decide, realMat_one, Matrix.toLin'_one])
    (by rw [← Matrix.toLin'_mul, ← realMat_mul,
          show markingInvolution*A₁^2*rebaseMatrix = 1 by decide, realMat_one, Matrix.toLin'_one])
  have hCM : rebaseMatrix * M₀inv = M₀ * rebaseMatrix := by decide
  have hC : ∀ x, eC (eM.symm x) = eM (eC x) := by
    intro x
    change (realMat rebaseMatrix).mulVec ((realMat M₀inv).mulVec x) =
      (realMat M₀).mulVec ((realMat rebaseMatrix).mulVec x)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← realMat_mul, ← realMat_mul, hCM]
  have hE' : ∀ s, E₀ (s+1) = eM (E₀ s) + realVec lam := hE
  intro s
  have h := PeripheralTransport.boundary_reverse eM eM eC hC E₀ (realVec lam) hE' s
  change (realMat rebaseMatrix).mulVec (E₀ (-(s+1))) =
    (realMat M₀).mulVec ((realMat rebaseMatrix).mulVec (E₀ (-s))) -
      (realMat rebaseMatrix).mulVec ((realMat M₀inv).mulVec (realVec lam)) at h
  rw [h, sub_eq_add_neg]
  congr 1
  rw [Matrix.mulVec_mulVec, ← realMat_mul, realMat_mulVec_realVec]
  funext i
  simp [realVec]

private theorem period_real_bijective (p : ℂ × ℂ × ℂ) (hp : p ∈ lowerRegion ∪ upperRegion) :
    Function.Bijective (fun x : E 4 => nativePeriodMap p.1 p.2.1 p.2.2 (realForm.embed x)) := by
  have hcompl := (native_and_converted_transverse p hp).2.1
  have hconj : ∀ x : Fin 4 → ℂ, realForm.conjMap x = star x := by
    intro x; funext i
    apply Complex.ext <;> simp [RealForm.conjMap_apply, realForm, piOfRealCLM, piReCLM, piImCLM]
  have hsurj : Function.Surjective (periodMatrix p.1 p.2.1 p.2.2).mulVec := by
    intro y
    refine ⟨![0, 0, y 0, y 1], ?_⟩
    funext i
    fin_cases i <;> simp [periodMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hA : ∀ x : Fin (2*2) → ℂ, (periodMatrix p.1 p.2.1 p.2.2).mulVec x = 0 →
      (periodMatrix p.1 p.2.1 p.2.2).mulVec (star x) = 0 → x = 0 := by
    intro x hx hsx
    have h2 : x ∈ conjugate realForm (nativeGraphPlane p.1 p.2.1 p.2.2) := by
      change realForm.conjMap x ∈ nativeGraphPlane p.1 p.2.1 p.2.2
      rw [hconj]; exact hsx
    have := hcompl.disjoint.le_bot ⟨(hx : x ∈ nativeGraphPlane p.1 p.2.1 p.2.2), h2⟩
    simpa using this
  exact (PeriodLinearAlgebra.real_kernel_row_transversality (r := 2) _ hsurj).1.2 hA

private theorem nativeTriple_mem_lower (c : ℂ) (hc : AdmissibleConstant c) (z : UpperHalfPlane) :
    nativeTriple c z ∈ lowerRegion :=
  ⟨scalarLift_spec.2.1 z, (admissibleConstant_iff c).1 hc z⟩

private theorem upperTriple_mem (c : ℂ) (hc : AdmissibleConstant c) (z : UpperHalfPlane) :
    upperTriple c z ∈ upperRegion :=
  conversion_mem_upper (nativeTriple_mem_lower c hc z)

private theorem hol_periodMap {t u v : UpperHalfPlane → ℂ}
    (ht : Hol baseAtlas.charts complexCharts t) (hu : Hol baseAtlas.charts complexCharts u)
    (hv : Hol baseAtlas.charts complexCharts v) :
    Hol baseAtlas.charts (inferInstance : ChartedSpace
      ((Fin 4 → ℂ) →L[ℂ] (Fin 2 → ℂ)) ((Fin 4 → ℂ) →L[ℂ] (Fin 2 → ℂ)))
      (fun z => nativePeriodMap (t z) (u z) (v z)) := by
  let T : (Fin 2 → Fin 4 → ℂ) →L[ℂ] ((Fin 4 → ℂ) →L[ℂ] (Fin 2 → ℂ)) :=
    (Matrix.toLin'.trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv.toContinuousLinearMap
  have hm : ContMDiff 𝓘(ℂ) 𝓘(ℂ,Fin 2 → Fin 4 → ℂ) 1
      (fun z i j => periodMatrix (t z) (u z) (v z) i j) := by
    apply contMDiff_pi_space.mpr
    intro i
    apply contMDiff_pi_space.mpr
    intro j
    fin_cases i <;> fin_cases j
    · exact contMDiff_const.mul hu
    · exact ht
    · exact contMDiff_const
    · exact contMDiff_const
    · exact hv
    · exact hu
    · exact contMDiff_const
    · exact contMDiff_const
  exact T.contDiff.contMDiff.comp hm

private theorem upperTriple_hol (c : ℂ) (hc : AdmissibleConstant c) :
    Hol baseAtlas.charts complexCharts (fun z => (upperTriple c z).1) ∧
    Hol baseAtlas.charts complexCharts (fun z => (upperTriple c z).2.1) ∧
    Hol baseAtlas.charts complexCharts (fun z => (upperTriple c z).2.2) := by
  obtain ⟨ht, hu, hv, -⟩ := nativeTriple_spec c hc
  have h0 : ∀ z, scalarLift z ≠ 0 := fun z h =>
    upperTriple_im_ne c z (by simp only [nativeTriple]; rw [h, Complex.zero_im])
  have hinv : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 (fun z => (scalarLift z)⁻¹) := ContMDiff.inv₀ ht h0
  refine ⟨?_, ?_, ?_⟩
  · change ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 (fun z => 1 / scalarLift z)
    simpa [one_div] using hinv
  · change ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 (fun z => 1 + (firstAffineFunction z - 1) / scalarLift z)
    have h : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 (fun z => 1 + (firstAffineFunction z - 1) * (scalarLift z)⁻¹) :=
      contMDiff_const.add ((hu.sub contMDiff_const).mul hinv)
    simpa [div_eq_mul_inv] using h
  · change ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 (fun z => -shiftedSecond c z - 6 +
      6 * (1 - firstAffineFunction z)^2 / scalarLift z)
    have h : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 (fun z => -shiftedSecond c z - 6 +
        6 * (1 - firstAffineFunction z)^2 * (scalarLift z)⁻¹) :=
      (hv.neg.sub contMDiff_const).add ((contMDiff_const.mul ((contMDiff_const.sub hu).pow 2)).mul hinv)
    simpa [div_eq_mul_inv] using h

/-- The converted period matrices on the base. -/
def convertedMatrixInput (c : ℂ) (hc : AdmissibleConstant c) :
    QuotientMatrixInput.{0,0,0,0,0,0} (F := Fin 2 → ℂ) baseAtlas realForm where
  Index := PUnit
  domain := fun _ => ⊤
  cover := fun _ => ⟨PUnit.unit, Set.mem_univ _⟩
  matrix := fun _ z => nativePeriodMap (upperTriple c z).1 (upperTriple c z).2.1 (upperTriple c z).2.2
  holomorphic := fun _ => (hol_periodMap (upperTriple_hol c hc).1 (upperTriple_hol c hc).2.1
    (upperTriple_hol c hc).2.2).contMDiffOn
  real_bijective := fun _ z _ => period_real_bijective _ (Or.inr (upperTriple_mem c hc z))
  same_kernel := fun _ _ _ _ _ => rfl
/-- The converted holomorphic period family. -/
def convertedPeriods (c : ℂ) (hc : AdmissibleConstant c) :
    HolomorphicPeriodFamily (Fin 2 → ℂ) baseAtlas realForm :=
  ofQuotientMatrices baseAtlas realForm (convertedMatrixInput c hc)
/-- The global quotient frame of the converted period family. -/
def convertedQuotientFrame (c : ℂ) (hc : AdmissibleConstant c) : QuotientFrame (convertedPeriods c hc) where
  domain := ⊤
  matrix := fun z => nativePeriodMap (upperTriple c z).1 (upperTriple c z).2.1 (upperTriple c z).2.2
  holomorphic := (hol_periodMap (upperTriple_hol c hc).1 (upperTriple_hol c hc).2.1
    (upperTriple_hol c hc).2.2).contMDiffOn
  surjective := fun z _ => (period_real_bijective _ (Or.inr (upperTriple_mem c hc z))).2.of_comp
  kernel := fun _ _ => rfl
/-- The product complex structure on `ℍ × ℂ²`. -/
def standardFibreAtlas : Atlas (ℂ × (Fin 2 → ℂ)) (UpperHalfPlane × (Fin 2 → ℂ)) :=
  ⟨originalGraphProductCharts baseAtlas 2,by
    let _i := baseAtlas.charts
    have _j : IsManifold 𝓘(ℂ, ℂ) 1 UpperHalfPlane := baseAtlas.manifold
    have h : IsManifold (𝓘(ℂ, ℂ).prod 𝓘(ℂ, Fin 2 → ℂ)) 1 (UpperHalfPlane × (Fin 2 → ℂ)) :=
      inferInstance
    rw [← modelWithCornersSelf_prod] at h
    exact h⟩

/-- The global period coordinates `(z, x) ↦ (z, Q_z x)` of a global quotient frame. -/
private def globalPeriodHomeo (P : HolomorphicPeriodFamily (Fin 2 → ℂ) baseAtlas realForm)
    (Q : QuotientFrame P) (hQ : ∀ b, b ∈ Q.domain) : Total 4 ≃ₜ (UpperHalfPlane × (Fin 2 → ℂ)) where
  toFun p := (p.1, Q.matrix p.1 (realForm.embed p.2))
  invFun q := (q.1, (frameRealMap P Q q.1).inverse q.2)
  left_inv p := by
    refine Prod.ext rfl ?_
    change (frameRealMap P Q p.1).inverse (Q.matrix p.1 (realForm.embed p.2)) = p.2
    rw [inverse_frameRealMap P Q _ (hQ p.1), ContinuousLinearEquiv.coe_coe,
      ← frameRealEquiv_apply P Q _ (hQ p.1), ContinuousLinearEquiv.symm_apply_apply]
  right_inv q := by
    refine Prod.ext rfl ?_
    change Q.matrix q.1 (realForm.embed ((frameRealMap P Q q.1).inverse q.2)) = q.2
    rw [inverse_frameRealMap P Q _ (hQ q.1), ContinuousLinearEquiv.coe_coe,
      ← frameRealEquiv_apply P Q _ (hQ q.1), ContinuousLinearEquiv.apply_symm_apply]
  continuous_toFun := by
    let _i := baseAtlas.charts
    have hQc : Continuous Q.matrix := by
      rw [← continuousOn_univ]
      have := (Q.holomorphic : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, (Fin 4 → ℂ) →L[ℂ] (Fin 2 → ℂ)) 1
        Q.matrix Q.domain).continuousOn
      exact this.mono fun b _ => hQ b
    exact continuous_fst.prodMk ((hQc.comp continuous_fst).clm_apply
      (realForm.embed.continuous.comp continuous_snd))
  continuous_invFun := by
    let _i := baseAtlas.charts
    have hQc : Continuous Q.matrix := by
      rw [← continuousOn_univ]
      have := (Q.holomorphic : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, (Fin 4 → ℂ) →L[ℂ] (Fin 2 → ℂ)) 1
        Q.matrix Q.domain).continuousOn
      exact this.mono fun b _ => hQ b
    have hT : Continuous (fun q : UpperHalfPlane × (Fin 2 → ℂ) => frameRealMap P Q q.1) :=
      (restrictEmbed (F := Fin 2 → ℂ) realForm).continuous.comp (hQc.comp continuous_fst)
    refine continuous_fst.prodMk (Continuous.clm_apply ?_ continuous_snd)
    rw [continuous_iff_continuousAt]
    intro q
    have h := (contDiffAt_map_inverse (𝕜 := ℝ) (n := 1) (frameRealEquiv P Q _ (hQ q.1))).continuousAt
    rw [coe_frameRealEquiv] at h
    exact ContinuousAt.comp (g := ContinuousLinearMap.inverse)
      (f := fun q : UpperHalfPlane × (Fin 2 → ℂ) => frameRealMap P Q q.1) h hT.continuousAt

private theorem globalPeriodHomeo_bihol (P : HolomorphicPeriodFamily (Fin 2 → ℂ) baseAtlas realForm)
    (Q : QuotientFrame P) (hQ : ∀ b, b ∈ Q.domain) :
    Bihol (vectorAtlas P).charts standardFibreAtlas.charts (globalPeriodHomeo P Q hQ) := by
  let _i := baseAtlas.charts
  have _j : IsManifold 𝓘(ℂ, ℂ) 1 UpperHalfPlane := baseAtlas.manifold
  let _i := (vectorAtlas P).charts
  have _j := (vectorAtlas P).manifold
  let _i := originalGraphProductCharts baseAtlas 2
  have hsub : ∀ e : OpenPartialHomeomorph UpperHalfPlane ℂ, e.source ⊆ Q.domain :=
    fun _ b _ => hQ b
  constructor
  · intro p
    let e := chartAt ℂ p.1
    have he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) 1 UpperHalfPlane :=
      StructureGroupoid.chart_mem_maximalAtlas _ p.1
    have hp : p.1 ∈ e.source := mem_chart_source ℂ p.1
    let c := periodChart P Q e (hsub e)
    have hc := periodChart_mem_maximalAtlas P Q e (hsub e) he
    have hcp : p ∈ c.source := ⟨hp, trivial⟩
    have hi : ContMDiffAt 𝓘(ℂ, ℂ × (Fin 2 → ℂ))
        𝓘(ℂ, ℂ × (Fin 2 → ℂ)) 1 (fun w : ℂ × (Fin 2 → ℂ) => (e.symm w.1, w.2)) (c p) := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact ((contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hp)).comp (c p)
        contMDiffAt_fst).prodMk contMDiffAt_snd
    have h := hi.comp p (contMDiffAt_of_mem_maximalAtlas hc hcp)
    apply h.congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hp)] with q hq
    change (q.1, Q.matrix q.1 (realForm.embed q.2)) =
      (e.symm (e q.1), Q.matrix q.1 (realForm.embed q.2))
    rw [e.left_inv hq]
  · intro p
    let e := chartAt ℂ p.1
    have he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) 1 UpperHalfPlane :=
      StructureGroupoid.chart_mem_maximalAtlas _ p.1
    have hp : p.1 ∈ e.source := mem_chart_source ℂ p.1
    let c := periodChart P Q e (hsub e)
    have hc := periodChart_mem_maximalAtlas P Q e (hsub e) he
    have hi : ContMDiffAt 𝓘(ℂ, ℂ × (Fin 2 → ℂ))
        𝓘(ℂ, ℂ × (Fin 2 → ℂ)) 1 (fun q : UpperHalfPlane × (Fin 2 → ℂ) => (e q.1, q.2)) p :=
      ((contMDiffAt_of_mem_maximalAtlas he hp).comp p contMDiffAt_fst).prodMk_space contMDiffAt_snd
    have h := (contMDiffAt_symm_of_mem_maximalAtlas hc
      (show (e p.1, p.2) ∈ c.target from ⟨e.map_source hp, trivial⟩)).comp p hi
    apply h.congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hp)] with q hq
    change (q.1, (frameRealMap P Q q.1).inverse q.2) =
      (e.symm (e q.1), (frameRealMap P Q (e.symm (e q.1))).inverse q.2)
    rw [e.left_inv hq]

/-- The native period chart `Φ_p(z, x) = (z, Π(p(z)) x)`. -/
def nativePeriodChart (c : ℂ) (hc : AdmissibleConstant c) : Total 4 ≃ₜ (UpperHalfPlane × (Fin 2 → ℂ)) :=
  globalPeriodHomeo (constructedPeriodInput c hc).periods (constructedQuotientFrame c hc)
    fun _ => Set.mem_univ _
/-- The converted period chart `Φ₊(z, x) = (z, Π(C(p(z))) x)`. -/
def convertedPeriodChart (c : ℂ) (hc : AdmissibleConstant c) : Total 4 ≃ₜ (UpperHalfPlane × (Fin 2 → ℂ)) :=
  globalPeriodHomeo (convertedPeriods c hc) (convertedQuotientFrame c hc) fun _ => Set.mem_univ _

theorem period_charts_apply (c : ℂ) (hc : AdmissibleConstant c) (z : UpperHalfPlane) (x : E 4) :
    nativePeriodChart c hc (z,x) = (z,nativePeriodMap (scalarLift z) (firstAffineFunction z) (shiftedSecond c z) (realForm.embed x)) ∧
    convertedPeriodChart c hc (z,x) = (z,nativePeriodMap (upperTriple c z).1 (upperTriple c z).2.1 (upperTriple c z).2.2 (realForm.embed x)) :=
  ⟨rfl, rfl⟩

/-- Both period charts are biholomorphic onto `ℍ × ℂ²`. -/
theorem period_charts_biholomorphic (c : ℂ) (hc : AdmissibleConstant c) :
    Bihol (vectorAtlas (constructedPeriodInput c hc).periods).charts standardFibreAtlas.charts (nativePeriodChart c hc) ∧
    Bihol (vectorAtlas (convertedPeriods c hc)).charts standardFibreAtlas.charts (convertedPeriodChart c hc) :=
  ⟨globalPeriodHomeo_bihol _ _ _, globalPeriodHomeo_bihol _ _ _⟩

private theorem embed_realMat (A : M4) (x : E 4) :
    realForm.embed ((realMat A).mulVec x) = (A.map (Int.cast : ℤ → ℂ)).mulVec (realForm.embed x) := by
  funext i
  simp [realForm, piOfRealCLM, realMat, Matrix.mulVec, dotProduct]

/-- In the native period chart the finite lifts act by `(a_i z, R_i(p(z)) w + Π(p(a_i z)) c_i)` and
the lattice translations by `w + Π(p(z)) λ`. -/
theorem native_affine_coordinates (c : ℂ) (hc : AdmissibleConstant c) (z : UpperHalfPlane) (w : Fin 2 → ℂ) :
    nativePeriodChart c hc (liftHomeo₁ ((nativePeriodChart c hc).symm (z,w))) =
      (a₁ • z,(!![-1/scalarLift z,0;(1-firstAffineFunction z)/scalarLift z,1]).mulVec w+
        nativePeriodMap (scalarLift (a₁ • z)) (firstAffineFunction (a₁ • z)) (shiftedSecond c (a₁ • z)) (realForm.embed paperData.shift₁)) ∧
    nativePeriodChart c hc (liftHomeo₂ ((nativePeriodChart c hc).symm (z,w))) =
      (a₂ • z,(!![1/scalarLift z,0;-firstAffineFunction z/scalarLift z,1]).mulVec w+
        nativePeriodMap (scalarLift (a₂ • z)) (firstAffineFunction (a₂ • z)) (shiftedSecond c (a₂ • z)) (realForm.embed paperData.shift₂)) ∧
    (∀ lam : Λ, nativePeriodChart c hc (translationHomeo lam ((nativePeriodChart c hc).symm (z,w))) =
      (z,w+nativePeriodMap (scalarLift z) (firstAffineFunction z) (shiftedSecond c z) (fun i => (lam i : ℂ)))) := by
  set x := ((nativePeriodChart c hc).symm (z,w)).2 with hx
  have hzx : (nativePeriodChart c hc).symm (z,w) = (z, x) := Prod.ext rfl rfl
  have hw : nativePeriodMap (scalarLift z) (firstAffineFunction z) (shiftedSecond c z)
      (realForm.embed x) = w := by
    have := (nativePeriodChart c hc).apply_symm_apply (z,w)
    rw [hzx, (period_charts_apply c hc _ _).1] at this
    exact congrArg Prod.snd this
  have ht : scalarLift z ≠ 0 := fun h =>
    upperTriple_im_ne c z (by simp only [nativeTriple]; rw [h, Complex.zero_im])
  have h1 := nativeTriple_first c z
  have h2 := nativeTriple_second c z
  simp only [nativeTriple, firstTransform, secondTransform, Prod.mk.injEq] at h1 h2
  refine ⟨?_, ?_, fun lam => ?_⟩
  · rw [hzx, LatticeData.liftHomeo₁_apply, (period_charts_apply c hc _ _).1]
    refine Prod.ext rfl ?_
    change nativePeriodMap (scalarLift (a₁ • z)) (firstAffineFunction (a₁ • z)) (shiftedSecond c (a₁ • z))
      (realForm.embed ((realMat A₁).mulVec x + paperData.shift₁)) = _
    rw [map_add, map_add]
    congr 1
    rw [nativePeriodMap_apply, embed_realMat, Matrix.mulVec_mulVec, h1.1, h1.2.1, h1.2.2,
      first_covariance _ _ _ ht, ← Matrix.mulVec_mulVec, ← nativePeriodMap_apply, hw]
  · rw [hzx, LatticeData.liftHomeo₂_apply, (period_charts_apply c hc _ _).1]
    refine Prod.ext rfl ?_
    change nativePeriodMap (scalarLift (a₂ • z)) (firstAffineFunction (a₂ • z)) (shiftedSecond c (a₂ • z))
      (realForm.embed ((realMat A₂).mulVec x + paperData.shift₂)) = _
    rw [map_add, map_add]
    congr 1
    rw [nativePeriodMap_apply, embed_realMat, Matrix.mulVec_mulVec, h2.1, h2.2.1, h2.2.2,
      second_covariance _ _ _ ht, ← Matrix.mulVec_mulVec, ← nativePeriodMap_apply, hw]
  · rw [hzx, translationHomeo_apply, (period_charts_apply c hc _ _).1]
    refine Prod.ext rfl ?_
    change nativePeriodMap _ _ _ (realForm.embed (x + realVec lam)) = _
    rw [map_add, map_add, hw]
    rfl

private theorem hol_comp {E₁ E₂ E₃ : Type} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (a : ChartedSpace E₁ X) (b : ChartedSpace E₂ Y) (c : ChartedSpace E₃ Z) {f : X → Y} {g : Y → Z}
    (hf : Hol a b f) (hg : Hol b c g) : Hol a c (g ∘ f) := by
  let _ := a; let _ := b; let _ := c
  exact ContMDiff.comp (I' := 𝓘(ℂ, E₂)) hg hf

private theorem hol_fibre_linear (M : UpperHalfPlane → Matrix (Fin 2) (Fin 2) ℂ)
    (hM : ∀ i j, Hol baseAtlas.charts complexCharts (fun z => M z i j)) :
    Hol standardFibreAtlas.charts standardFibreAtlas.charts
      (fun q : UpperHalfPlane × (Fin 2 → ℂ) => (q.1, (M q.1).mulVec q.2)) := by
  let _ := baseAtlas.charts
  let _ := standardFibreAtlas.charts
  change ContMDiff 𝓘(ℂ, ℂ × (Fin 2 → ℂ)) 𝓘(ℂ, ℂ × (Fin 2 → ℂ)) 1 _
  rw [modelWithCornersSelf_prod]
  refine contMDiff_fst.prodMk ?_
  apply contMDiff_pi_space.mpr
  intro i
  have hc : ∀ j : Fin 2, ContMDiff (𝓘(ℂ, ℂ).prod 𝓘(ℂ, Fin 2 → ℂ)) 𝓘(ℂ, ℂ) 1
      (fun q : UpperHalfPlane × (Fin 2 → ℂ) => M q.1 i j * q.2 j) := fun j =>
    ((hM i j).comp contMDiff_fst).mul
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) j).contMDiff.comp contMDiff_snd)
  exact ((hc 0).add (hc 1)).congr fun q => by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The total marking `(z, x) ↦ (z, J x)` is biholomorphic between the native and the converted
period structures; in period charts it is `(z, w) ↦ (z, R_J(p(z)) w)`, and it conjugates lattice
translations by `λ` into those by `J λ`. -/
theorem upstairs_comparison (c : ℂ) (hc : AdmissibleConstant c) :
    Bihol (vectorAtlas (constructedPeriodInput c hc).periods).charts
      (vectorAtlas (convertedPeriods c hc)).charts totalMarking ∧
    (∀ z w, convertedPeriodChart c hc (totalMarking ((nativePeriodChart c hc).symm (z,w))) =
      (z,(conversionMultiplier (nativeTriple c z)).mulVec w)) ∧
    (∀ lam : Λ, totalMarking*translationHomeo lam*totalMarking = translationHomeo (markingInvolution.mulVec lam)) := by
  have hne : ∀ z, (nativeTriple c z).1 ≠ 0 := fun z h =>
    upperTriple_im_ne c z (by rw [h, Complex.zero_im])
  have hJc : ∀ y, markingComplex y = (markingInvolution.map (Int.cast : ℤ → ℂ)).mulVec y :=
    fun y => (marking_coordinates 0 y).2
  have hJJ : (markingInvolution.map (Int.cast : ℤ → ℂ)) * (markingInvolution.map (Int.cast : ℤ → ℂ)) = 1 := by
    rw [← castC_mul, markingInvolution_identities.1]
    exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have hembJ : ∀ x : E 4, realForm.embed (markingReal x) =
      (markingInvolution.map (Int.cast : ℤ → ℂ)).mulVec (realForm.embed x) := by
    intro x
    rw [(marking_coordinates x 0).1, embed_realMat]
  -- the marking in period charts
  have hform : ∀ z (x : E 4), convertedPeriodChart c hc (totalMarking (z, x)) =
      (z, (conversionMultiplier (nativeTriple c z)).mulVec
        (nativePeriodMap (scalarLift z) (firstAffineFunction z) (shiftedSecond c z) (realForm.embed x))) := by
    intro z x
    rw [totalMarking_apply, (period_charts_apply c hc _ _).2]
    refine Prod.ext rfl ?_
    change (periodMatrix (conversion (nativeTriple c z)).1 (conversion (nativeTriple c z)).2.1
      (conversion (nativeTriple c z)).2.2).mulVec (realForm.embed (markingReal x)) = _
    rw [(conversion_normalized _ (hne z)).2.2.1, hembJ, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      hJJ, Matrix.mul_one, ← Matrix.mulVec_mulVec]
    rfl
  have h2 : ∀ z w, convertedPeriodChart c hc (totalMarking ((nativePeriodChart c hc).symm (z,w))) =
      (z,(conversionMultiplier (nativeTriple c z)).mulVec w) := by
    intro z w
    have hzx : (nativePeriodChart c hc).symm (z,w) = (z, ((nativePeriodChart c hc).symm (z,w)).2) :=
      Prod.ext rfl rfl
    have hw := (nativePeriodChart c hc).apply_symm_apply (z,w)
    rw [hzx, (period_charts_apply c hc _ _).1] at hw
    have hw2 := congrArg Prod.snd hw
    simp only at hw2
    rw [hzx, hform, hw2]
  have h3 : ∀ lam : Λ, totalMarking*translationHomeo lam*totalMarking =
      translationHomeo (markingInvolution.mulVec lam) := by
    intro lam
    refine Homeomorph.ext fun ⟨z, x⟩ => ?_
    simp only [Homeomorph.mul_apply, totalMarking_apply, translationHomeo_apply]
    refine Prod.ext rfl ?_
    change markingReal (markingReal x + realVec lam) = x + realVec (markingInvolution.mulVec lam)
    rw [map_add, marking_involutive.1 x, marking_involutive.2.2 lam]
  refine ⟨?_, h2, h3⟩
  -- biholomorphy through the period charts
  have hP := period_charts_biholomorphic c hc
  have hR : ∀ i j, Hol baseAtlas.charts complexCharts
      (fun z => conversionMultiplier (nativeTriple c z) i j) := by
    obtain ⟨ht, hu, -, -⟩ := nativeTriple_spec c hc
    have hinv : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 (fun z => (scalarLift z)⁻¹) :=
      ContMDiff.inv₀ ht fun z => hne z
    intro i j
    fin_cases i <;> fin_cases j
    · change ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 (fun z => -1 / scalarLift z)
      simpa [div_eq_mul_inv] using hinv.neg
    · exact contMDiff_const
    · change ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 (fun z => (1 - firstAffineFunction z) / scalarLift z)
      have h : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 (fun z => (1 - firstAffineFunction z) * (scalarLift z)⁻¹) :=
        (contMDiff_const.sub hu).mul hinv
      simpa [div_eq_mul_inv] using h
    · exact contMDiff_const
  have hK : ∀ i j, Hol baseAtlas.charts complexCharts
      (fun z => conversionFinalBlock (nativeTriple c z) i j) := by
    obtain ⟨ht, hu, -, -⟩ := nativeTriple_spec c hc
    intro i j
    fin_cases i <;> fin_cases j
    · change ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 (fun z => -scalarLift z)
      exact ht.neg
    · exact contMDiff_const
    · change ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 (fun z => 1 - firstAffineFunction z)
      exact contMDiff_const.sub hu
    · exact contMDiff_const
  have hRK : ∀ z, conversionFinalBlock (nativeTriple c z) * conversionMultiplier (nativeTriple c z) = 1 :=
    fun z => by
      rw [← (conversion_normalized _ (hne z)).2.1]
      exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (by
        rw [(conversion_normalized _ (hne z)).1]; exact neg_ne_zero.2 (hne z)))
  have hfun1 : (totalMarking : Total 4 → Total 4) = (convertedPeriodChart c hc).symm ∘
      (fun q : UpperHalfPlane × (Fin 2 → ℂ) => (q.1, (conversionMultiplier (nativeTriple c q.1)).mulVec q.2)) ∘
      nativePeriodChart c hc := by
    funext p
    simp only [Function.comp_apply]
    rw [(convertedPeriodChart c hc).eq_symm_apply, ← h2, Homeomorph.symm_apply_apply]
  have hfun2 : (totalMarking.symm : Total 4 → Total 4) = (nativePeriodChart c hc).symm ∘
      (fun q : UpperHalfPlane × (Fin 2 → ℂ) => (q.1, (conversionFinalBlock (nativeTriple c q.1)).mulVec q.2)) ∘
      convertedPeriodChart c hc := by
    have hMM : ∀ p, totalMarking (totalMarking p) = p := fun p =>
      congrArg (fun f : Total 4 ≃ₜ Total 4 => f p) totalMarking_sq
    have hMs : ∀ p, totalMarking.symm p = totalMarking p := fun p => by
      rw [Homeomorph.symm_apply_eq, hMM]
    funext p
    simp only [Function.comp_apply]
    rw [(nativePeriodChart c hc).eq_symm_apply, hMs]
    set q := nativePeriodChart c hc (totalMarking p) with hq
    have hq' : totalMarking ((nativePeriodChart c hc).symm q) = p := by
      rw [hq, Homeomorph.symm_apply_apply, hMM]
    have h := h2 q.1 q.2
    rw [show ((q.1, q.2) : UpperHalfPlane × (Fin 2 → ℂ)) = q from rfl, hq'] at h
    rw [h]
    refine Prod.ext rfl ?_
    change q.2 = conversionFinalBlock (nativeTriple c q.1) *ᵥ
      (conversionMultiplier (nativeTriple c q.1) *ᵥ q.2)
    rw [Matrix.mulVec_mulVec, hRK, Matrix.one_mulVec]
  have hA := hol_comp _ _ _ (hol_comp _ _ _ hP.1.1 (hol_fibre_linear _ hR)) hP.2.2
  have hB := hol_comp _ _ _ (hol_comp _ _ _ hP.2.1 (hol_fibre_linear _ hK)) hP.1.2
  rw [← hfun1] at hA
  rw [← hfun2] at hB
  exact ⟨hA, hB⟩

/-- The converted deck group `M Γ̃ M⁻¹`. -/
def convertedDeckGroup : Subgroup (Total 4 ≃ₜ Total 4) :=
  paperData.DeckGroup.map (MulAut.conj totalMarking).toMonoidHom
/-- Conjugation by the total marking, as an isomorphism of deck groups. -/
def deckConjugacy : DeckGroup ≃* convertedDeckGroup :=
  (MulAut.conj totalMarking).subgroupMap paperData.DeckGroup
theorem deckConjugacy_apply (g : DeckGroup) : (deckConjugacy g).val = totalMarking*g.val*totalMarking.symm :=
  rfl
/-- The converted open center `(ℍ × ℝ⁴) / M Γ̃ M⁻¹`. -/
def ConvertedOpen := MulAction.orbitRel.Quotient convertedDeckGroup (Total 4)
instance convertedOpenTopology : TopologicalSpace ConvertedOpen :=
  inferInstanceAs (TopologicalSpace (MulAction.orbitRel.Quotient convertedDeckGroup (Total 4)))
/-- The quotient map onto the converted open center. -/
def convertedMk (x : Total 4) : ConvertedOpen := Quotient.mk _ x

private theorem totalMarking_symm_apply (p : Total 4) : totalMarking.symm p = totalMarking p := by
  rw [Homeomorph.symm_apply_eq]
  exact (congrArg (fun f : Total 4 ≃ₜ Total 4 => f p) totalMarking_sq).symm

private theorem marking_equivariant (g : DeckGroup) (x : Total 4) :
    totalMarking (g • x) = deckConjugacy g • totalMarking x := by
  change totalMarking (g.val x) = (totalMarking * g.val * totalMarking.symm) (totalMarking x)
  rw [Homeomorph.mul_apply, Homeomorph.mul_apply, Homeomorph.symm_apply_apply]

private theorem native_free_proper :
    (∀ (g : DeckGroup) (x : Total 4), g • x = x → g = 1) ∧
    (∀ K L : Set (Total 4), IsCompact K → IsCompact L →
      {g : DeckGroup | (g • K ∩ L).Nonempty}.Finite) := by
  have h := native_geometric_receipt
  have _ := h.2.2.1
  have _ := h.2.2.2.1
  refine ⟨fun g x hx => ?_, fun K L hK hL => ?_⟩
  · exact isCancelSMul_iff_eq_one_of_smul_eq.mp ‹IsCancelSMul DeckGroup (Total 4)› g x hx
  · simpa only [Set.image_smul] using
      ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := DeckGroup) hK hL

private theorem converted_free_proper :
    (∀ (g : convertedDeckGroup) (x : Total 4), g • x = x → g = 1) ∧
    (∀ K L : Set (Total 4), IsCompact K → IsCompact L →
      {g : convertedDeckGroup | (g • K ∩ L).Nonempty}.Finite) :=
  conjugacy_free_proper totalMarking deckConjugacy marking_equivariant native_free_proper.1
    native_free_proper.2

/-- The converted open center is a Hausdorff, second countable free quotient. -/
theorem converted_quotient_topology : IsQuotientCoveringMap convertedMk convertedDeckGroup ∧
    T2Space ConvertedOpen ∧ SecondCountableTopology ConvertedOpen := by
  have _ : ContinuousConstSMul convertedDeckGroup (Total 4) := ⟨fun g => g.val.continuous⟩
  have _ : ProperlyDiscontinuousSMul convertedDeckGroup (Total 4) := ⟨fun {K L} hK hL => by
    simpa only [Set.image_smul] using converted_free_proper.2 K L hK hL⟩
  have _ : IsCancelSMul convertedDeckGroup (Total 4) :=
    isCancelSMul_iff_eq_one_of_smul_eq.mpr converted_free_proper.1
  exact ⟨isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul,
    t2Space_of_properlyDiscontinuousSMul_of_t2Space,
    ContinuousConstSMul.secondCountableTopology⟩

/-- The converted deck transformations are holomorphic for the converted period structure. -/
theorem convertedDeck_holomorphic (c : ℂ) (hc : AdmissibleConstant c) (g : convertedDeckGroup) :
    Hol (vectorAtlas (convertedPeriods c hc)).charts (vectorAtlas (convertedPeriods c hc)).charts (fun x => g • x) := by
  obtain ⟨h, rfl⟩ := deckConjugacy.surjective g
  have hU := (upstairs_comparison c hc).1
  have hf : (fun x => deckConjugacy h • x) =
      (totalMarking : Total 4 → Total 4) ∘ (fun p : Total 4 => h • p) ∘ (totalMarking.symm : Total 4 → Total 4) := by
    funext x
    simp only [Function.comp_apply]
    rw [marking_equivariant, Homeomorph.apply_symm_apply]
  rw [hf]
  exact holComp _ _ _ hU.1 (holComp _ _ _ (constructedDeck_holomorphic c hc h) hU.2)

/-- The complex structure of the converted open center. -/
def convertedOpenAtlas (c : ℂ) (hc : AdmissibleConstant c) : Atlas (ℂ × (Fin 2 → ℂ)) ConvertedOpen :=
  quotientAtlas (vectorAtlas (convertedPeriods c hc)) converted_quotient_topology.1 (convertedDeck_holomorphic c hc)

/-- The comparison of the native and the converted open centers induced by the marking. -/
def openComparison : OpenCenter ≃ₜ ConvertedOpen :=
  equivariantQuotientHomeomorph totalMarking deckConjugacy marking_equivariant
theorem openComparison_mk (z : UpperHalfPlane) (x : E 4) :
    openComparison (openCenterMk (z,x)) = convertedMk (z,markingReal x) := rfl

/-- The projection of the converted open center to the base orbifold. -/
def convertedProjection : ConvertedOpen → BaseOrbifold :=
  Quotient.lift (fun x : Total 4 => baseMk x.1) (by
    rintro a b ⟨g, rfl⟩
    obtain ⟨h, rfl⟩ := deckConjugacy.surjective g
    change baseMk ((deckConjugacy h • b).1) = baseMk b.1
    have hb : b = totalMarking (totalMarking.symm b) := (Homeomorph.apply_symm_apply _ _).symm
    conv_lhs => rw [hb, ← marking_equivariant]
    obtain ⟨γ', hγ'⟩ := paperData.exists_fst_eq_smul h (totalMarking.symm b)
    have h1 : (totalMarking (h • totalMarking.symm b)).1 = (h.val (totalMarking.symm b)).1 := rfl
    rw [h1, hγ', baseMk_smul]
    rfl)

private theorem periodTotal_deck_holomorphic (c : ℂ) (hc : AdmissibleConstant c) (g : DeckGroup) :
    Hol (periodTotalAtlas (constructedPeriodInput c hc)).charts
      (periodTotalAtlas (constructedPeriodInput c hc)).charts (fun x : Total 4 => g • x) := by
  have h := constructedDeck_holomorphic c hc g
  have h₁ := (hol_modelChange (vectorAtlas (constructedPeriodInput c hc).periods) tripleModelEquiv).1
  have h₂ := (hol_modelChange (vectorAtlas (constructedPeriodInput c hc).periods) tripleModelEquiv).2
  show Hol (periodTotalAtlas (constructedPeriodInput c hc)).charts
    (periodTotalAtlas (constructedPeriodInput c hc)).charts (id ∘ ((fun x : Total 4 => g • x) ∘ id))
  exact holComp _ _ _ h₁ (holComp _ _ _ h h₂)

private theorem periodTotal_marking_bihol (c : ℂ) (hc : AdmissibleConstant c) :
    Bihol (periodTotalAtlas (constructedPeriodInput c hc)).charts
      (vectorAtlas (convertedPeriods c hc)).charts totalMarking := by
  have hU := (upstairs_comparison c hc).1
  have h₁ := (hol_modelChange (vectorAtlas (constructedPeriodInput c hc).periods) tripleModelEquiv).1
  have h₂ := (hol_modelChange (vectorAtlas (constructedPeriodInput c hc).periods) tripleModelEquiv).2
  refine ⟨?_, ?_⟩
  · show Hol (periodTotalAtlas (constructedPeriodInput c hc)).charts
      (vectorAtlas (convertedPeriods c hc)).charts ((totalMarking : Total 4 → Total 4) ∘ id)
    exact holComp _ _ _ hU.1 h₂
  · show Hol (vectorAtlas (convertedPeriods c hc)).charts
      (periodTotalAtlas (constructedPeriodInput c hc)).charts (id ∘ (totalMarking.symm : Total 4 → Total 4))
    exact holComp _ _ _ h₁ hU.2

/-- The open comparison is biholomorphic and respects the projections to the base orbifold. -/
theorem open_comparison_biholomorphic (c : ℂ) (hc : AdmissibleConstant c) :
    Bihol (constructedOpenAtlas c hc).charts (convertedOpenAtlas c hc).charts openComparison ∧
    convertedProjection ∘ openComparison = baseProjection ∧
    (∀ z x, convertedProjection (convertedMk (z,x)) = baseMk z) := by
  refine ⟨?_, ?_, fun z x => rfl⟩
  · exact equivariantQuotient_biholomorphic (periodTotalAtlas (constructedPeriodInput c hc))
      (vectorAtlas (convertedPeriods c hc)) (periodTotal_deck_holomorphic c hc)
      (convertedDeck_holomorphic c hc) isQuotientCoveringMap_openCenterMk
      converted_quotient_topology.1 totalMarking deckConjugacy marking_equivariant
      (periodTotal_marking_bihol c hc)
  · exact equivariantQuotient_base totalMarking deckConjugacy marking_equivariant
      (fun x : Total 4 => baseMk x.1) (fun x : Total 4 => baseMk x.1) baseProjection
      convertedProjection (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- The projection of the converted deck group to `Γ`. -/
def convertedDeckProjection : convertedDeckGroup →* Γ := nativeDeckProjection.comp deckConjugacy.symm.toMonoidHom

private theorem marking_translation (lam : Λ) :
    totalMarking*translationHomeo lam*totalMarking = translationHomeo (markingInvolution.mulVec lam) := by
  refine Homeomorph.ext fun ⟨z, x⟩ => ?_
  simp only [Homeomorph.mul_apply, totalMarking_apply, translationHomeo_apply]
  refine Prod.ext rfl ?_
  change markingReal (markingReal x + realVec lam) = x + realVec (markingInvolution.mulVec lam)
  rw [map_add, marking_involutive.1 x, marking_involutive.2.2 lam]

private theorem totalMarking_inv : totalMarking⁻¹ = totalMarking :=
  (eq_inv_of_mul_eq_one_left totalMarking_sq).symm

private theorem deckConjugacy_symm_val (g : convertedDeckGroup) :
    (deckConjugacy.symm g).val = totalMarking*g.val*totalMarking := by
  have h := deckConjugacy_apply (deckConjugacy.symm g)
  rw [MulEquiv.apply_symm_apply] at h
  rw [h, ← totalMarking_inv]
  change _ = totalMarking⁻¹ * (totalMarking * _ * totalMarking⁻¹) * totalMarking
  group

/-- The converted deck projection is onto `Γ` with kernel the lattice translations. -/
theorem converted_exact_kernel : Function.Surjective convertedDeckProjection ∧
    ∀ g : convertedDeckGroup, convertedDeckProjection g = 1 ↔ ∃ lam : Λ, g.val = translationHomeo lam := by
  have hK := native_geometric_receipt
  refine ⟨fun b => ?_, fun g => ?_⟩
  · obtain ⟨h, rfl⟩ := hK.2.2.2.2.2.2.1 b
    exact ⟨deckConjugacy h, by simp [convertedDeckProjection]⟩
  · change nativeDeckProjection (deckConjugacy.symm g) = 1 ↔ _
    rw [hK.2.2.2.2.2.2.2]
    constructor
    · rintro ⟨v, hv⟩
      refine ⟨markingInvolution.mulVec v, ?_⟩
      have h := deckConjugacy_apply (deckConjugacy.symm g)
      rw [MulEquiv.apply_symm_apply, hv, ← totalMarking_inv] at h
      rw [h, ← marking_translation, totalMarking_inv]
      rfl
    · rintro ⟨lam, hl⟩
      refine ⟨markingInvolution.mulVec lam, ?_⟩
      rw [deckConjugacy_symm_val, hl, marking_translation]

/-- The converted deck group is generated by the lattice translations and the two converted
finite lifts. -/
theorem converted_generators : convertedDeckGroup = Subgroup.closure
    (Set.range (translationHomeo : Λ → Total 4 ≃ₜ Total 4) ∪ {convertedLiftOne,convertedLiftTwo}) := by
  have hconj : ∀ f : Total 4 ≃ₜ Total 4, (MulAut.conj totalMarking).toMonoidHom f =
      totalMarking * f * totalMarking := fun f => by
    change totalMarking * f * totalMarking⁻¹ = _
    rw [totalMarking_inv]
  have hJinv : ∀ lam : Λ, markingInvolution.mulVec (markingInvolution.mulVec lam) = lam := by
    intro lam
    rw [Matrix.mulVec_mulVec, markingInvolution_identities.1, Matrix.one_mulVec]
  have h1 : convertedLiftOne = (totalMarking * liftHomeo₁ * totalMarking)⁻¹ := by
    rw [convertedLiftOne, mul_inv_rev, mul_inv_rev, totalMarking_inv, mul_assoc]
  have h2 : convertedLiftTwo = (totalMarking * liftHomeo₂ * totalMarking)⁻¹ := by
    rw [convertedLiftTwo, mul_inv_rev, mul_inv_rev, totalMarking_inv, mul_assoc]
  rw [convertedDeckGroup, LatticeData.DeckGroup, MonoidHom.map_closure]
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro _ ⟨f, hf, rfl⟩
    rw [hconj]
    rcases hf with ⟨lam, rfl⟩ | hf
    · rw [marking_translation]
      exact Subgroup.subset_closure (Or.inl ⟨_, rfl⟩)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
      rcases hf with rfl | rfl
      · have : convertedLiftOne⁻¹ = totalMarking * paperData.liftHomeo₁ * totalMarking := by
          rw [h1, inv_inv]
        rw [← this]
        exact Subgroup.inv_mem _ (Subgroup.subset_closure (Or.inr (by simp)))
      · have : convertedLiftTwo⁻¹ = totalMarking * paperData.liftHomeo₂ * totalMarking := by
          rw [h2, inv_inv]
        rw [← this]
        exact Subgroup.inv_mem _ (Subgroup.subset_closure (Or.inr (by simp)))
  · rw [Subgroup.closure_le]
    rintro _ (⟨lam, rfl⟩ | hf)
    · refine Subgroup.subset_closure ⟨translationHomeo (markingInvolution.mulVec lam), Or.inl ⟨_, rfl⟩, ?_⟩
      rw [hconj, marking_translation, hJinv]
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
      rcases hf with rfl | rfl
      · rw [h1]
        exact Subgroup.inv_mem _ (Subgroup.subset_closure ⟨paperData.liftHomeo₁, Or.inr (by simp), hconj _⟩)
      · rw [h2]
        exact Subgroup.inv_mem _ (Subgroup.subset_closure ⟨paperData.liftHomeo₂, Or.inr (by simp), hconj _⟩)

private theorem continuous_convertedProjection : Continuous convertedProjection :=
  continuous_quot_lift _ (continuous_baseMk.comp continuous_fst)

/-- The comparison over the preimage of a set of the base orbifold. -/
def finiteNeighborhoodComparison (U : Set BaseOrbifold) :
    {x : OpenCenter // baseProjection x ∈ U} ≃ₜ {y : ConvertedOpen // convertedProjection y ∈ U} :=
  openComparison.subtype fun x => by
    rw [← (show convertedProjection ∘ openComparison = baseProjection from
      equivariantQuotient_base totalMarking deckConjugacy marking_equivariant
        (fun x : Total 4 => baseMk x.1) (fun x : Total 4 => baseMk x.1) baseProjection
        convertedProjection (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))]
    rfl
theorem finiteNeighborhoodComparison_apply (U : Set BaseOrbifold) (x : {x : OpenCenter // baseProjection x ∈ U}) :
    (finiteNeighborhoodComparison U x).val = openComparison x.val := rfl

private theorem contMDiff_of_val_comp {E₁ E₂ : Type} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] {M N : Type} [TopologicalSpace M] [ChartedSpace E₁ M]
    [TopologicalSpace N] [ChartedSpace E₂ N] {O : TopologicalSpace.Opens N} {f : M → O}
    (h : ContMDiff 𝓘(ℂ, E₁) 𝓘(ℂ, E₂) 1 (Subtype.val ∘ f)) : ContMDiff 𝓘(ℂ, E₁) 𝓘(ℂ, E₂) 1 f :=
  fun x => (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff f Set.univ x).1 (h x)

private theorem exists_transport_atlas {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (a : Atlas F X) (e : X ≃ₜ Y) :
    ∃ b : Atlas F Y, Bihol a.charts b.charts e := by
  let _ := a.charts
  let _ := a.manifold
  let b : Atlas F Y :=
    ⟨ManifoldAtlasTransport.chartedSpace (H := F) e, ManifoldAtlasTransport.isManifold 𝓘(ℂ, F) 1 e⟩
  refine ⟨b, ?_⟩
  let _ := b.charts
  obtain ⟨ed, hed⟩ := ComplexManifold.transport_biholomorph (E := F) e
  exact ⟨by simpa only [Hol, ← Diffeomorph.coe_toHomeomorph, hed] using ed.contMDiff,
    by simpa only [Hol, ← Diffeomorph.coe_toHomeomorph_symm, hed] using ed.symm.contMDiff⟩

/-- The preimage of an open set of the base orbifold in the native open center. -/
private def nativePreimage (U : Set BaseOrbifold) (hU : IsOpen U) : TopologicalSpace.Opens OpenCenter :=
  ⟨baseProjection ⁻¹' U, hU.preimage paperData.continuous_baseProjection⟩

/-- The preimage of an open set of the base orbifold in the converted open center. -/
private def convertedPreimage (U : Set BaseOrbifold) (hU : IsOpen U) :
    TopologicalSpace.Opens ConvertedOpen :=
  ⟨convertedProjection ⁻¹' U, hU.preimage continuous_convertedProjection⟩

/-- The open-subset complex structure over an open set of the base orbifold, native side. -/
private def nativePreimageAtlas (c : ℂ) (hc : AdmissibleConstant c) (U : Set BaseOrbifold)
    (hU : IsOpen U) : Atlas (EuclideanSpace ℂ (Fin 3)) {x : OpenCenter // baseProjection x ∈ U} :=
  letI := (constructedOpenAtlas c hc).charts
  haveI := (constructedOpenAtlas c hc).manifold
  { charts := inferInstanceAs (ChartedSpace _ (nativePreimage U hU))
    manifold := inferInstanceAs (IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 1 (nativePreimage U hU)) }

/-- The open-subset complex structure over an open set of the base orbifold, converted side. -/
private def convertedPreimageAtlas (c : ℂ) (hc : AdmissibleConstant c) (U : Set BaseOrbifold)
    (hU : IsOpen U) : Atlas (ℂ × (Fin 2 → ℂ)) {y : ConvertedOpen // convertedProjection y ∈ U} :=
  letI := (convertedOpenAtlas c hc).charts
  haveI := (convertedOpenAtlas c hc).manifold
  { charts := inferInstanceAs (ChartedSpace _ (convertedPreimage U hU))
    manifold := inferInstanceAs (IsManifold 𝓘(ℂ, ℂ × (Fin 2 → ℂ)) 1 (convertedPreimage U hU)) }

/-- Over an open set of the base orbifold the comparison is biholomorphic for the induced
open-subset structures. -/
theorem finiteNeighborhood_biholomorphic (c : ℂ) (hc : AdmissibleConstant c) (U : Set BaseOrbifold) (hU : IsOpen U) :
    ∃ a : Atlas (EuclideanSpace ℂ (Fin 3)) {x : OpenCenter // baseProjection x ∈ U},
    ∃ b : Atlas (ℂ × (Fin 2 → ℂ)) {y : ConvertedOpen // convertedProjection y ∈ U},
      Hol a.charts (constructedOpenAtlas c hc).charts Subtype.val ∧
      Hol b.charts (convertedOpenAtlas c hc).charts Subtype.val ∧
      Bihol a.charts b.charts (finiteNeighborhoodComparison U) := by
  have ha : Hol (nativePreimageAtlas c hc U hU).charts (constructedOpenAtlas c hc).charts
      (Subtype.val : {x : OpenCenter // baseProjection x ∈ U} → OpenCenter) := by
    let _ := (constructedOpenAtlas c hc).charts
    exact contMDiff_subtype_val (U := nativePreimage U hU)
  have hb : Hol (convertedPreimageAtlas c hc U hU).charts (convertedOpenAtlas c hc).charts
      (Subtype.val : {y : ConvertedOpen // convertedProjection y ∈ U} → ConvertedOpen) := by
    let _ := (convertedOpenAtlas c hc).charts
    exact contMDiff_subtype_val (U := convertedPreimage U hU)
  have hO := (open_comparison_biholomorphic c hc).1
  refine ⟨nativePreimageAtlas c hc U hU, convertedPreimageAtlas c hc U hU, ha, hb, ?_, ?_⟩
  · have h := holComp _ _ _ hO.1 ha
    let _ := (nativePreimageAtlas c hc U hU).charts
    let _ := (convertedOpenAtlas c hc).charts
    exact contMDiff_of_val_comp (O := convertedPreimage U hU) h
  · have h := holComp _ _ _ hO.2 hb
    let _ := (convertedPreimageAtlas c hc U hU).charts
    let _ := (constructedOpenAtlas c hc).charts
    exact contMDiff_of_val_comp (O := nativePreimage U hU) h

/-- The fibre of the converted open center over the base point of `z`. -/
def ConvertedFibre (z : UpperHalfPlane) := {x : ConvertedOpen // convertedProjection x=baseMk z}
instance convertedFibreTopology (z : UpperHalfPlane) : TopologicalSpace (ConvertedFibre z) :=
  inferInstanceAs (TopologicalSpace {x : ConvertedOpen // convertedProjection x=baseMk z})
/-- The comparison of the native and converted fibres over `z`. -/
def fibreComparison (z : UpperHalfPlane) : NativeOpenFibre z ≃ₜ ConvertedFibre z :=
  openComparison.subtype fun x => by
    rw [← (show convertedProjection ∘ openComparison = baseProjection from
      equivariantQuotient_base totalMarking deckConjugacy marking_equivariant
        (fun x : Total 4 => baseMk x.1) (fun x : Total 4 => baseMk x.1) baseProjection
        convertedProjection (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))]
    rfl
theorem fibreComparison_apply (z : UpperHalfPlane) (x : NativeOpenFibre z) :
    (fibreComparison z x).val = openComparison x.val := rfl

private theorem nativeDeck_period_covariance' (c : ℂ) (hc : AdmissibleConstant c) :
    ∀ g : DeckGroup,
      Covariant (constructedPeriodInput c hc).periods (constructedPeriodInput c hc).periods
        (fun z => g • z) (nativeDeckAffine.linear g).toContinuousLinearMap := by
  intro g
  rw [(nativeDeckAffine_coordinates g UpperHalfPlane.I 0).2]
  exact (constructedPeriodInput c hc).covariance (nativeDeckProjection g)

/-- The converted fibres are compact complex tori (or their finite quotients), biholomorphic to the
native fibres; over a point with trivial stabilizer the fibre is the torus `ℝ⁴/Λ` through the
marking. -/
theorem fibre_comparison_geometry (c : ℂ) (hc : AdmissibleConstant c) (z : UpperHalfPlane) :
    CompactSpace (ConvertedFibre z) ∧
    (∃ a : Atlas (Fin 2 → ℂ) (NativeOpenFibre z), ∃ b : Atlas (Fin 2 → ℂ) (ConvertedFibre z),
      Hol a.charts (constructedOpenAtlas c hc).charts Subtype.val ∧
      Hol b.charts (convertedOpenAtlas c hc).charts Subtype.val ∧
      Bihol a.charts b.charts (fibreComparison z)) ∧
    (MulAction.stabilizer Γ z = ⊥ →
      ∃ e : (E 4 ⧸ nativeFullLattice) ≃ₜ ConvertedFibre z,
        (∀ x : E 4, (e (QuotientAddGroup.mk x)).val = convertedMk (z,markingReal x)) ∧
        ∃ b : Atlas (Fin 2 → ℂ) (ConvertedFibre z),
          Bihol (fibreTorusAtlas (constructedPeriodInput c hc).periods nativeFullLattice z).charts b.charts e) := by
  obtain ⟨a, hcomp, hval, -, -⟩ := nativeOpenFibre_complex c hc z
  have hO := (open_comparison_biholomorphic c hc).1
  refine ⟨(fibreComparison z).compactSpace, ?_, fun hstab => ?_⟩
  · obtain ⟨b, hb⟩ := exists_transport_atlas a (fibreComparison z)
    refine ⟨a, b, hval, ?_, hb⟩
    have hf : (Subtype.val : ConvertedFibre z → ConvertedOpen) =
        openComparison ∘ (Subtype.val : NativeOpenFibre z → OpenCenter) ∘ (fibreComparison z).symm := by
      funext y
      exact (congrArg Subtype.val ((fibreComparison z).apply_symm_apply (y : ConvertedFibre z))).symm
    rw [hf]
    exact holComp _ _ _ hO.1 (holComp _ _ _ hval hb.2)
  · obtain ⟨e, he, -⟩ := extensionFibre_no_stabilizer nativeDeckAffine nativeFullLattice
      nativeExactExtension nativeDeck_free_proper.1 nativeDeck_free_proper.2
      (constructedPeriodInput c hc).periods (nativeDeck_period_covariance' c hc) z hstab
    let ident : ExtensionFibre nativeDeckAffine nativeFullLattice nativeExactExtension z ≃ₜ
        NativeOpenFibre z :=
      nativeAffineQuotientHomeomorph.subtype fun x => by
        induction x using Quotient.inductionOn with
        | h p => rfl
    let e' := (e.trans ident).trans (fibreComparison z)
    obtain ⟨b, hb⟩ := exists_transport_atlas
      (fibreTorusAtlas (constructedPeriodInput c hc).periods nativeFullLattice z) e'
    refine ⟨e', fun x => ?_, b, hb⟩
    change openComparison (nativeAffineQuotientHomeomorph (e (nativeFullLattice.mkQ x)).val) = _
    rw [he]
    rfl

/-- The algebraic identity `f₁(C(t, u, v)) = (1 - t, 1 - u, -v - 4)`. -/
theorem rebased_algebra (t u v : ℂ) (ht : t ≠ 0) :
    firstTransform (conversion (t,u,v)).1 (conversion (t,u,v)).2.1 (conversion (t,u,v)).2.2 = (1-t,1-u,-v-4) := by
  simp only [conversion, firstTransform, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- The converted datum at `z` is `(1 - t, 1 - u, -v - 4)` evaluated at the rebased point `a₁ z`. -/
theorem rebased_upper_triple (c : ℂ) (hc : AdmissibleConstant c) (z : UpperHalfPlane) :
    upperTriple c z = (1-scalarLift (a₁ • z),1-firstAffineFunction (a₁ • z),-shiftedSecond c (a₁ • z)-4) := by
  have hne : (nativeTriple c (a₁ • z)).1 ≠ 0 := fun h =>
    upperTriple_im_ne c (a₁ • z) (by rw [h, Complex.zero_im])
  have h1 := (conversion_intertwines (nativeTriple c z) (upperTriple_im_ne c z)).1
  rw [← nativeTriple_first] at h1
  simp only [upperTriple]
  rw [← h1]
  exact rebased_algebra _ _ _ hne

/-- The holomorphic remainder `C_b(q)` of the rebased graph matrix. -/
def rebasedRemainder (h m b : ℂ → ℂ) (c q : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![6*(1-m q),1-h q;h q-b q-c-4,1-m q]

/-- The converted graph matrix near the rebased cusp is `ζ_b B₀ + C_b(q_b)` with `C_b` holomorphic. -/
theorem rebased_cusp_germ (c : ℂ) (hc : AdmissibleConstant c) :
    ∃ ε Y : ℝ, 0 < ε ∧ ∃ h m b : ℂ → ℂ,
      AnalyticOnNhd ℂ h (Metric.ball 0 ε) ∧ AnalyticOnNhd ℂ m (Metric.ball 0 ε) ∧
      AnalyticOnNhd ℂ b (Metric.ball 0 ε) ∧ b 0=0 ∧
      (∀ i j, AnalyticOnNhd ℂ (fun q => rebasedRemainder h m b c q i j) (Metric.ball 0 ε)) ∧
      (∀ z, Y < (cuspParameter z).im → ‖cuspExponential z‖ < ε ∧
        nativeTriple c z = (-cuspParameter z+h (cuspExponential z),m (cuspExponential z),
          cuspParameter z-h (cuspExponential z)+b (cuspExponential z)+c)) ∧
      ∀ z, Y < (rebasedLog z).im → ‖rebasedParameter z‖ < ε ∧
        graphMatrix (upperTriple c z).1 (upperTriple c z).2.1 (upperTriple c z).2.2 =
          rebasedLog z • B₀.map (Int.cast : ℤ → ℂ)+rebasedRemainder h m b c (rebasedParameter z) := by
  obtain ⟨ε, Y, hε, h, m, b, hh, hm, hb, hb0, hg⟩ := native_cusp_germs c
  refine ⟨ε, Y, hε, h, m, b, hh, hm, hb, hb0, fun i j => ?_, hg, fun z hz => ?_⟩
  · fin_cases i <;> fin_cases j
    · exact analyticOnNhd_const.mul (analyticOnNhd_const.sub hm)
    · exact analyticOnNhd_const.sub hh
    · exact ((hh.sub hb).sub analyticOnNhd_const).sub analyticOnNhd_const
    · exact analyticOnNhd_const.sub hm
  · obtain ⟨hq, hp⟩ := hg (a₁ • z) hz
    simp only [nativeTriple, Prod.mk.injEq] at hp
    have hP : rebasedParameter z = cuspExponential (a₁ • z) := rfl
    refine ⟨hP ▸ hq, ?_⟩
    rw [rebased_upper_triple c hc, hp.1, hp.2.1, hp.2.2, hP]
    change graphMatrix _ _ _ = cuspParameter (a₁ • z) • _ + _
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [graphMatrix, rebasedRemainder, B₀] <;> ring

/-- The generator logarithm `-ζ_b`. -/
def generatorLog (z : UpperHalfPlane) : ℂ := -rebasedLog z

/-- The generator logarithm increases by `1` under `b₀`, has negative imaginary part, and its
exponential `exp (-2πi ·)` is the rebased parameter. -/
theorem logarithmic_signs (z : UpperHalfPlane) :
    generatorLog (reversedPeripheral • z) = generatorLog z+1 ∧ (generatorLog z).im < 0 ∧
    rebasedParameter z = Complex.exp (-2*Real.pi*Complex.I*generatorLog z) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [generatorLog, generatorLog, rebasedLog_reversed]; ring
  · rw [generatorLog, Complex.neg_im, neg_lt_zero]
    exact cuspParameter_positive (a₁ • z)
  · rw [rebasedParameter, generatorLog]
    congr 1
    ring

/-- The rebased graph matrix written with the generator logarithm. -/
theorem generator_log_matrix (h m b : ℂ → ℂ) (c : ℂ) (z : UpperHalfPlane) :
    rebasedLog z • B₀.map (Int.cast : ℤ → ℂ)+rebasedRemainder h m b c (rebasedParameter z) =
      -generatorLog z • B₀.map (Int.cast : ℤ → ℂ)+
        rebasedRemainder h m b c (Complex.exp (-2*Real.pi*Complex.I*generatorLog z)) := by
  rw [← (logarithmic_signs z).2.2, generatorLog, neg_neg]

/-- The converted monodromy of `b₀^{±1}` is `M₀^{±1}`, with `J e_w = -e_u + e_δ` and
`J e_δ = e_δ`. -/
theorem converted_monodromy_signs :
    markingInvolution*(homologyRep reversedPeripheral : M4)*markingInvolution = M₀ ∧
    markingInvolution*(homologyRep reversedPeripheral⁻¹ : M4)*markingInvolution = M₀inv ∧
    markingInvolution.mulVec ew = -eu+eδ ∧ markingInvolution.mulVec eδ = eδ := by
  have hb : (homologyRep reversedPeripheral : M4) = A₂ * A₁ := by
    rw [reversed_peripheral_word.1, map_mul, Units.val_mul, homologyRep_a₁, homologyRep_a₂]
    rfl
  have hbi : (homologyRep reversedPeripheral⁻¹ : M4) = A₁^2 * A₂^3 := by
    rw [reversed_peripheral_word.1, mul_inv_rev, map_mul, Units.val_mul, map_inv, map_inv,
      homologyRep_a₁, homologyRep_a₂]
    rfl
  refine ⟨?_, ?_, by decide, markingInvolution_identities.2.2.2.2.2.2.2⟩
  · rw [hb]; decide
  · rw [hbi]; decide

private theorem rowVec_coords (p : ℂ × ℂ × ℂ) (a : Fin 2 → ℂ) :
    (periodMatrix p.1 p.2.1 p.2.2).transpose.mulVec a 2 = a 0 ∧
    (periodMatrix p.1 p.2.1 p.2.2).transpose.mulVec a 3 = a 1 := by
  simp [periodMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem rowVec_injective (p : ℂ × ℂ × ℂ) :
    Function.Injective (Matrix.toLin' (periodMatrix p.1 p.2.1 p.2.2).transpose) := by
  intro a b hab
  have h2 := congrFun hab 2
  have h3 := congrFun hab 3
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, (rowVec_coords p a).1, (rowVec_coords p b).1] at h2
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, (rowVec_coords p a).2, (rowVec_coords p b).2] at h3
  funext i; fin_cases i
  · exact h2
  · exact h3

/-- Restriction of the row plane to the last two coordinates. -/
def upperRowRestriction (p : ℂ × ℂ × ℂ) : rowPlane p ≃ₗ[ℂ] (Fin 2 → ℂ) :=
  (LinearEquiv.ofInjective _ (rowVec_injective p)).symm

theorem upperRowRestriction_apply (p : ℂ × ℂ × ℂ) (x : rowPlane p) : upperRowRestriction p x = ![x.val 2,x.val 3] := by
  obtain ⟨a, ha⟩ := (LinearEquiv.ofInjective _ (rowVec_injective p)).surjective x
  have hx : x.val = (periodMatrix p.1 p.2.1 p.2.2).transpose.mulVec a := by rw [← ha]; rfl
  have h23 : ![x.val 2, x.val 3] = a := by
    rw [hx, (rowVec_coords p a).1, (rowVec_coords p a).2]
    funext i; fin_cases i <;> rfl
  rw [h23, ← ha]
  exact (LinearEquiv.ofInjective _ (rowVec_injective p)).symm_apply_apply a

private theorem nativeGraphPlane_injective {p q : ℂ × ℂ × ℂ}
    (h : nativeGraphPlane p.1 p.2.1 p.2.2 = nativeGraphPlane q.1 q.2.1 q.2.2) : p = q := by
  obtain ⟨t, u, v⟩ := p
  obtain ⟨t', u', v'⟩ := q
  simp only at h ⊢
  have h1 : ![1, 0, -6*u, -v] ∈ nativeGraphPlane t' u' v' := by
    rw [← h, nativeGraphPlane_mem]; simp
  have h2 : ![0, 1, -t, -u] ∈ nativeGraphPlane t' u' v' := by
    rw [← h, nativeGraphPlane_mem]; simp
  rw [nativeGraphPlane_mem] at h1 h2
  simp at h1 h2
  rw [h2.1, h2.2, h1.2]

/-- The converted presentation: holomorphic, in the upper region with inverse conversion, with
holomorphic Lagrangian row planes of rank two, transverse, annihilating the transported native
kernel planes, of Hermitian signature `(1, 1)`. -/
theorem upper_presentation (c : ℂ) (hc : AdmissibleConstant c) :
    Hol baseAtlas.charts complexCharts (fun z => (upperTriple c z).1) ∧
    Hol baseAtlas.charts complexCharts (fun z => (upperTriple c z).2.1) ∧
    Hol baseAtlas.charts complexCharts (fun z => (upperTriple c z).2.2) ∧
    (∀ z, upperTriple c z ∈ upperRegion ∧ conversion (upperTriple c z) = nativeTriple c z) ∧
    (letI := baseAtlas.charts
     HolomorphicGraph.HolPlane (H := ℂ) (fun z => rowPlane (upperTriple c z)) 2) ∧
    (∀ z, Module.finrank ℂ (rowPlane (upperTriple c z)) = 2 ∧
      ∀ x ∈ rowPlane (upperTriple c z), ∀ y ∈ rowPlane (upperTriple c z),
        dotProduct x ((Center.Native.Algebra.nativeQ0.map (Int.cast : ℤ → ℂ)).mulVec y) = 0) ∧
    (∀ z, IsCompl (nativeGraphPlane (upperTriple c z).1 (upperTriple c z).2.1 (upperTriple c z).2.2)
      (conjugate realForm (nativeGraphPlane (upperTriple c z).1 (upperTriple c z).2.1 (upperTriple c z).2.2))) ∧
    (∀ z, (rowPlane (upperTriple c z)).map coordinateDual.toLinearMap =
      (((constructedPeriodInput c hc).periods.plane z).map markingComplex.toLinearMap).dualAnnihilator) ∧
    (∀ z, HasHermitianInertia (fun x y : rowPlane (upperTriple c z) => Complex.I * dotProduct x.val
      ((Center.Native.Algebra.nativeQ0.map (Int.cast : ℤ → ℂ)).mulVec (star y.val))) 1 1) ∧
    (∀ z, ∀ x ∈ rowPlane (upperTriple c z), star x ∈ rowPlane (upperTriple c z) → x=0) := by
  obtain ⟨hT, hU, hV⟩ := upperTriple_hol c hc
  have hmem : ∀ z, upperTriple c z ∈ lowerRegion ∪ upperRegion := fun z =>
    Or.inr (upperTriple_mem c hc z)
  have hne : ∀ z, (nativeTriple c z).1 ≠ 0 := fun z h =>
    upperTriple_im_ne c z (by rw [h, Complex.zero_im])
  refine ⟨hT, hU, hV, fun z => ⟨upperTriple_mem c hc z,
    (conversion_normalized _ (hne z)).2.2.2⟩, ?_, fun z => ⟨?_, (row_form_signature _ (hmem z)).1⟩,
    fun z => (native_and_converted_transverse _ (hmem z)).2.1, fun z => ?_,
    fun z => (row_form_signature _ (hmem z)).2.2.2.2,
    fun z => (native_and_converted_transverse _ (hmem z)).2.2⟩
  · -- the global holomorphic row frame
    let _ := baseAtlas.charts
    intro z₀
    refine ⟨⊤, trivial, fun z => Matrix.toLin' (periodMatrix (upperTriple c z).1
      (upperTriple c z).2.1 (upperTriple c z).2.2).transpose, fun a ell => ?_,
      fun z _ => ⟨rowVec_injective _, rfl⟩⟩
    have hv : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 4 → ℂ) 1 (fun z =>
        (periodMatrix (upperTriple c z).1 (upperTriple c z).2.1 (upperTriple c z).2.2).transpose.mulVec a) := by
      apply contMDiff_pi_space.mpr
      intro i
      have hc' : ∀ w : ℂ, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 (fun _ : UpperHalfPlane => w) :=
        fun w => contMDiff_const
      fin_cases i <;>
        simp only [periodMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.empty_val', Matrix.cons_val_fin_one,
          Fin.isValue, Fin.mk_one, Fin.reduceFinMk]
      · exact ((hc' 6).mul hU).mul (hc' (a 0)) |>.add (hV.mul (hc' (a 1)))
      · exact (hT.mul (hc' (a 0))).add (hU.mul (hc' (a 1)))
      · exact ((hc' 1).mul (hc' (a 0))).add ((hc' 0).mul (hc' (a 1)))
      · exact ((hc' 0).mul (hc' (a 0))).add ((hc' 1).mul (hc' (a 1)))
    exact ((LinearMap.toContinuousLinearMap ell).contDiff.contMDiff.comp hv).contMDiffOn
  · rw [rowPlane, LinearMap.finrank_range_of_inj (rowVec_injective _)]
    simp
  · rw [planes_annihilator, upperTriple, converted_kernel _ (hne z)]
    rfl

/-- The converted datum is the unique triple whose kernel planes are the transported native
kernel planes. -/
theorem upper_presentation_unique (c : ℂ) (hc : AdmissibleConstant c) (f : UpperHalfPlane → ℂ × ℂ × ℂ)
    (hf : ∀ z, nativeGraphPlane (f z).1 (f z).2.1 (f z).2.2 =
      ((constructedPeriodInput c hc).periods.plane z).map markingComplex.toLinearMap) : f = upperTriple c := by
  have hne : ∀ z, (nativeTriple c z).1 ≠ 0 := fun z h =>
    upperTriple_im_ne c z (by rw [h, Complex.zero_im])
  funext z
  apply nativeGraphPlane_injective
  rw [hf, upperTriple, converted_kernel _ (hne z)]
  rfl

/-- The converted presentation pulled back along a holomorphic map to `ℍ`. -/
theorem upper_presentation_pullback {B : Type*} [TopologicalSpace B]
    (a : Atlas ℂ B) (f : B → UpperHalfPlane) (hf : Hol a.charts baseAtlas.charts f)
    (c : ℂ) (hc : AdmissibleConstant c) :
    Hol a.charts complexCharts (fun x => (upperTriple c (f x)).1) ∧
    Hol a.charts complexCharts (fun x => (upperTriple c (f x)).2.1) ∧
    Hol a.charts complexCharts (fun x => (upperTriple c (f x)).2.2) ∧
    (∀ x, upperTriple c (f x) ∈ upperRegion ∧ conversion (upperTriple c (f x)) = nativeTriple c (f x)) := by
  have hP := upper_presentation c hc
  exact ⟨holComp a.charts baseAtlas.charts complexCharts (g := fun z => (upperTriple c z).1) hP.1 hf,
    holComp a.charts baseAtlas.charts complexCharts (g := fun z => (upperTriple c z).2.1) hP.2.1 hf,
    holComp a.charts baseAtlas.charts complexCharts (g := fun z => (upperTriple c z).2.2) hP.2.2.1 hf,
    fun x => hP.2.2.2.1 (f x)⟩

/-- Shifting the retained constant by `a` shifts the last converted coordinate by `-a`. -/
theorem parameter_transport (c a : ℂ) (z : UpperHalfPlane) :
    upperTriple (c+a) z = ((upperTriple c z).1,(upperTriple c z).2.1,(upperTriple c z).2.2-a) ∧
    (AdmissibleConstant c ↔ -nativeDiscriminantMinimum < c.im) := by
  refine ⟨?_, Iff.rfl⟩
  simp only [upperTriple, nativeTriple, conversion, shiftedSecond, Prod.mk.injEq, true_and]
  ring

private theorem cuspRegular_bounded (f : UpperHalfPlane → ℂ) (hf : CuspRegular f) :
    ∃ Y B : ℝ, ∀ z, Y < (cuspParameter z).im → ‖f z‖ ≤ B := by
  obtain ⟨ε, Y, hε, m, hm, he⟩ := hf
  have hc := (hm 0 (Metric.mem_ball_self hε)).continuousAt.norm
  have hB : ∀ᶠ q in 𝓝 (0:ℂ), ‖m q‖ < ‖m 0‖+1 :=
    hc.eventually (eventually_lt_nhds (by linarith : ‖m 0‖<‖m 0‖+1))
  obtain ⟨δ, hδ, hδB⟩ := Metric.eventually_nhds_iff.mp hB
  obtain ⟨Z, _, hZ⟩ := triangleCusp_exponential_small nativeTriangle hδ
  refine ⟨max Y Z, ‖m 0‖+1, fun z hz => ?_⟩
  rw [(he z ((le_max_left _ _).trans_lt hz)).2]
  apply (hδB ?_).le
  rw [dist_zero_right]
  exact hZ z ((le_max_right _ _).trans_lt hz)

/-- Near the cusp the native discriminant is `Im ζ` and the converted one is `-Im ζ` up to a
bounded error; both diverge, the converted parameter tends to zero, and the native discriminant is
not everywhere negative. -/
theorem cusp_limits (c : ℂ) :
    (∃ C Y : ℝ, ∀ z, Y < (cuspParameter z).im →
      |discriminant (scalarLift z) (firstAffineFunction z) (shiftedSecond c z)-(cuspParameter z).im| ≤ C ∧
      |discriminant (upperTriple c z).1 (upperTriple c z).2.1 (upperTriple c z).2.2+(cuspParameter z).im| ≤ C) ∧
    (∀ A : ℝ, ∃ Y : ℝ, ∀ z, Y < (cuspParameter z).im →
      A < discriminant (scalarLift z) (firstAffineFunction z) (shiftedSecond c z) ∧
      discriminant (upperTriple c z).1 (upperTriple c z).2.1 (upperTriple c z).2.2 < -A) ∧
    (∀ ε : ℝ, 0 < ε → ∃ Y : ℝ, ∀ z, Y < (cuspParameter z).im → ‖(upperTriple c z).1‖ < ε) ∧
    ¬ (∀ z, discriminant (scalarLift z) (firstAffineFunction z) (shiftedSecond c z) < 0) := by
  -- bounded cusp-regular pieces
  obtain ⟨ε₀, Y₀, hε₀, h, _u, hh, -, -, hT⟩ := scalarLift_cusp
  have hr : CuspRegular (fun z => scalarLift z+cuspParameter z) := by
    refine ⟨ε₀, Y₀, hε₀, h, hh, fun z hz => ⟨(hT z hz).1, ?_⟩⟩
    dsimp only
    rw [(hT z hz).2.1]
    ring
  obtain ⟨Ya, Ba, hBa⟩ := cuspRegular_bounded _ hr
  obtain ⟨Yu, Bu, hBu⟩ := cuspRegular_bounded _ firstAffineFunction_spec.2.1
  obtain ⟨Ys, Bs, hBs⟩ := cuspRegular_bounded _ secondAffineFunction_spec.1.2.1
  set C := Bs + Ba + |c.im| + 6 * Bu^2 with hC
  have hconv : ∀ z, discriminant (upperTriple c z).1 (upperTriple c z).2.1 (upperTriple c z).2.2 =
      -discriminant (scalarLift z) (firstAffineFunction z) (shiftedSecond c z) := fun z =>
    (conversion_sign (nativeTriple c z) (upperTriple_im_ne c z)).2
  have key : ∀ z, max (max Ya Yu) (max Ys (Ba + 1)) < (cuspParameter z).im →
      |discriminant (scalarLift z) (firstAffineFunction z) (shiftedSecond c z)-(cuspParameter z).im| ≤ C ∧
      Ba + 1 < (cuspParameter z).im := by
    intro z hz
    have hza := hBa z ((le_max_left _ _).trans ((le_max_left _ _)) |>.trans_lt hz)
    have hzu := hBu z ((le_max_right _ _).trans ((le_max_left _ _)) |>.trans_lt hz)
    have hzs := hBs z ((le_max_left _ _).trans ((le_max_right _ _)) |>.trans_lt hz)
    have hζ : Ba + 1 < (cuspParameter z).im :=
      (le_max_right _ _).trans ((le_max_right _ _)) |>.trans_lt hz
    have hAim := Complex.abs_im_le_norm (scalarLift z+cuspParameter z)
    have hUim := Complex.abs_im_le_norm (firstAffineFunction z)
    have hSim := Complex.abs_im_le_norm (secondAffineFunction z+scalarLift z)
    simp only [Complex.add_im] at hAim hSim
    set a := (scalarLift z).im + (cuspParameter z).im
    set w := (firstAffineFunction z).im
    set sσ := (secondAffineFunction z).im + (scalarLift z).im
    have ha : |a| ≤ Ba := hAim.trans hza
    have hw : |w| ≤ Bu := hUim.trans hzu
    have hs : |sσ| ≤ Bs := hSim.trans hzs
    have hpos : 1 ≤ (cuspParameter z).im - a := by
      have := (abs_le.1 ha).2; linarith
    have hd : discriminant (scalarLift z) (firstAffineFunction z) (shiftedSecond c z) -
        (cuspParameter z).im = sσ - a + c.im + 6 * w^2 / ((cuspParameter z).im - a) := by
      simp only [discriminant, shiftedSecond, Complex.add_im]
      have ht : (scalarLift z).im = a - (cuspParameter z).im := by simp only [a]; ring
      rw [ht]
      have hne : a - (cuspParameter z).im ≠ 0 := by linarith
      have hne' : (cuspParameter z).im - a ≠ 0 := by linarith
      field_simp
      simp only [sσ, a]
      ring
    refine ⟨?_, hζ⟩
    rw [hd]
    have hq : 0 ≤ 6 * w^2 / ((cuspParameter z).im - a) :=
      div_nonneg (by positivity) (by linarith)
    have hq' : 6 * w^2 / ((cuspParameter z).im - a) ≤ 6 * Bu^2 := by
      rw [div_le_iff₀ (by linarith)]
      have hw2 : w^2 ≤ Bu^2 := by
        have := sq_abs w; nlinarith [abs_nonneg w]
      nlinarith
    have hci := le_abs_self c.im
    have hci' := neg_abs_le c.im
    have hs' := abs_le.1 hs
    have ha' := abs_le.1 ha
    rw [abs_le]
    constructor <;> linarith
  refine ⟨⟨C, max (max Ya Yu) (max Ys (Ba + 1)), fun z hz => ⟨(key z hz).1, ?_⟩⟩, fun A => ?_,
    fun ε hε => ?_, fun hneg => ?_⟩
  · rw [hconv, show -discriminant (scalarLift z) (firstAffineFunction z) (shiftedSecond c z) +
      (cuspParameter z).im = -(discriminant (scalarLift z) (firstAffineFunction z) (shiftedSecond c z) -
        (cuspParameter z).im) by ring, abs_neg]
    exact (key z hz).1
  · refine ⟨max (max (max Ya Yu) (max Ys (Ba + 1))) (A + C), fun z hz => ?_⟩
    have hk := key z ((le_max_left _ _).trans_lt hz)
    have hA : A + C < (cuspParameter z).im := (le_max_right _ _).trans_lt hz
    have h1 := (abs_le.1 hk.1).1
    have hd : A < discriminant (scalarLift z) (firstAffineFunction z) (shiftedSecond c z) := by
      linarith
    exact ⟨hd, by rw [hconv]; linarith⟩
  · refine ⟨max (max (max Ya Yu) (max Ys (Ba + 1))) (Ba + 1/ε), fun z hz => ?_⟩
    have hk := key z ((le_max_left _ _).trans_lt hz)
    have hE : Ba + 1/ε < (cuspParameter z).im := (le_max_right _ _).trans_lt hz
    have hza := hBa z ((le_max_left _ _).trans ((le_max_left _ _)) |>.trans_lt
      ((le_max_left _ _).trans_lt hz))
    have hAim := Complex.abs_im_le_norm (scalarLift z+cuspParameter z)
    simp only [Complex.add_im] at hAim
    have ha := abs_le.1 (hAim.trans hza)
    -- `|Im t| ≥ Im ζ - Ba > 1/ε`
    have htim : 1/ε < -(scalarLift z).im := by linarith
    have htpos : 0 < -(scalarLift z).im := lt_trans (by positivity) htim
    have hnorm : -(scalarLift z).im ≤ ‖scalarLift z‖ := by
      have := Complex.abs_im_le_norm (scalarLift z)
      rw [abs_le] at this; linarith
    change ‖1 / scalarLift z‖ < ε
    rw [norm_div, norm_one, div_lt_iff₀ (by linarith)]
    have : 1 < ε * -(scalarLift z).im := by
      rw [div_lt_iff₀ hε] at htim; linarith
    nlinarith
  · obtain ⟨Y, hY⟩ : ∃ Y, ∀ z, Y < (cuspParameter z).im →
        0 < discriminant (scalarLift z) (firstAffineFunction z) (shiftedSecond c z) := by
      refine ⟨max (max (max Ya Yu) (max Ys (Ba + 1))) C, fun z hz => ?_⟩
      have hk := key z ((le_max_left _ _).trans_lt hz)
      have hC' : C < (cuspParameter z).im := (le_max_right _ _).trans_lt hz
      have := (abs_le.1 hk.1).1
      linarith
    let w : UpperHalfPlane := ⟨Complex.I * ((|Y| + 1 : ℝ) : ℂ), by simp; positivity⟩
    let z := nativeTriangleCusp.symm w
    have hz : cuspParameter z = (w : ℂ) := by
      change ((nativeTriangleCusp (nativeTriangleCusp.symm w) : UpperHalfPlane) : ℂ) = _
      rw [Homeomorph.apply_symm_apply]
    have hzY : Y < (cuspParameter z).im := by
      rw [hz]
      change Y < (Complex.I * ((|Y| + 1 : ℝ) : ℂ)).im
      simp
      linarith [le_abs_self Y]
    exact absurd (hneg z) (not_lt.2 (hY z hzY).le)

/-- The complete native period-convention dictionary for the admissible constant `c`. -/
structure Dictionary (c : ℂ) (hc : AdmissibleConstant c) : Prop where
  markingInvolution_identities : markingInvolution*markingInvolution = 1 ∧ markingInvolution.det = 1 ∧
      markingInvolution*A₁ = (↑(A₁gl⁻¹) : M4)*markingInvolution ∧
      markingInvolution*A₂ = (↑(A₂gl⁻¹) : M4)*markingInvolution ∧
      markingInvolution.transpose*Center.Native.Algebra.nativeQLambda*markingInvolution = -Center.Native.Algebra.nativeQLambda ∧
      markingInvolution*Center.Native.Algebra.nativeQ0*markingInvolution.transpose = -Center.Native.Algebra.nativeQ0 ∧
      (∀ x, γ (markingInvolution.mulVec x) = -γ x) ∧ markingInvolution.mulVec eδ = eδ
  conversion_normalized : ∀ (p : ℂ × ℂ × ℂ) (ht : p.1 ≠ 0),
      (conversionFinalBlock p).det = -p.1 ∧
      (conversionFinalBlock p)⁻¹ = conversionMultiplier p ∧
      periodMatrix (conversion p).1 (conversion p).2.1 (conversion p).2.2 =
        conversionMultiplier p * periodMatrix p.1 p.2.1 p.2.2 * markingInvolution.map (Int.cast : ℤ → ℂ) ∧
      conversion (conversion p) = p
  conversion_sign : ∀ (p : ℂ × ℂ × ℂ) (ht : p.1.im ≠ 0),
      (conversion p).1.im = -p.1.im/Complex.normSq p.1 ∧
      discriminant (conversion p).1 (conversion p).2.1 (conversion p).2.2 =
        -discriminant p.1 p.2.1 p.2.2
  graphRegionHomeomorph_apply : ∀ (p : lowerRegion),
      (graphRegionHomeomorph p).val = conversion p.val
  graphRegionHomeomorph_symm_apply : ∀ (p : upperRegion),
      (graphRegionHomeomorph.symm p).val = conversion p.val
  conversion_biholomorphic : IsOpen lowerRegion ∧ IsOpen upperRegion ∧
      DifferentiableOn ℂ conversion lowerRegion ∧ DifferentiableOn ℂ conversion upperRegion
  period_real_determinant : ∀ (p : ℂ × ℂ × ℂ) (ht : p.1.im ≠ 0),
      (nativeOrderedRealPeriodMatrix p.1 p.2.1 p.2.2).det = p.1.im*discriminant p.1 p.2.1 p.2.2 ∧
      (nativeOrderedRealPeriodMatrix (conversion p).1 (conversion p).2.1 (conversion p).2.2).det =
        (nativeOrderedRealPeriodMatrix p.1 p.2.1 p.2.2).det/Complex.normSq p.1
  native_and_converted_transverse : ∀ (p : ℂ × ℂ × ℂ) (hp : p ∈ lowerRegion ∪ upperRegion),
      (nativeOrderedRealPeriodMatrix p.1 p.2.1 p.2.2).det < 0 ∧
      IsCompl (nativeGraphPlane p.1 p.2.1 p.2.2) (conjugate realForm (nativeGraphPlane p.1 p.2.1 p.2.2)) ∧
      (∀ x ∈ rowPlane p, star x ∈ rowPlane p → x = 0)
  planes_annihilator : ∀ (p : ℂ × ℂ × ℂ),
      (rowPlane p).map coordinateDual.toLinearMap = (nativeGraphPlane p.1 p.2.1 p.2.2).dualAnnihilator
  converted_kernel : ∀ (p : ℂ × ℂ × ℂ) (ht : p.1 ≠ 0),
      nativeGraphPlane (conversion p).1 (conversion p).2.1 (conversion p).2.2 =
        (nativeGraphPlane p.1 p.2.1 p.2.2).map markingComplex.toLinearMap
  normalized_block_lagrangian : ∀ (a b c d : ℂ),
      (∀ x ∈ (Matrix.toLin' (!![a,b,1,0;c,d,0,1] : Matrix (Fin 2) (Fin 4) ℂ)).ker,
        ∀ y ∈ (Matrix.toLin' (!![a,b,1,0;c,d,0,1] : Matrix (Fin 2) (Fin 4) ℂ)).ker,
        nativeForm x y = 0) ↔ a = 6*d
  normalized_row_lagrangian : ∀ (a b c d : ℂ),
      (∀ x ∈ (Matrix.toLin' (Matrix.transpose (!![a,b,1,0;c,d,0,1] : Matrix (Fin 2) (Fin 4) ℂ))).range,
        ∀ y ∈ (Matrix.toLin' (Matrix.transpose (!![a,b,1,0;c,d,0,1] : Matrix (Fin 2) (Fin 4) ℂ))).range,
        dotProduct x ((Center.Native.Algebra.nativeQ0.map (Int.cast : ℤ → ℂ)).mulVec y) = 0) ↔ a = 6*d
  row_form_signature : ∀ (p : ℂ × ℂ × ℂ) (hp : p ∈ lowerRegion ∪ upperRegion),
      (∀ x ∈ rowPlane p, ∀ y ∈ rowPlane p,
        dotProduct x ((Center.Native.Algebra.nativeQ0.map (Int.cast : ℤ → ℂ)).mulVec y) = 0) ∧
      rowHermitian p = !![-12*(p.1.im:ℂ),-12*(p.2.1.im:ℂ);-12*(p.2.1.im:ℂ),-2*(p.2.2.im:ℂ)] ∧
      (rowHermitian p).det = (24*p.1.im*discriminant p.1 p.2.1 p.2.2 : ℝ) ∧
      HolomorphicGraph.inertia (rowHermitian p) = (1,1) ∧
      HasHermitianInertia (fun x y : rowPlane p => Complex.I * dotProduct x.val
        ((Center.Native.Algebra.nativeQ0.map (Int.cast : ℤ → ℂ)).mulVec (star y.val))) 1 1
  exterior_transport : (wedge2 markingInvolution.transpose).mulVec q = -q ∧
      markingInvolution.det = 1 ∧
      exteriorPower.wedge ℤ 2 2 Center.Native.Algebra.nativeBivector Center.Native.Algebra.nativeBivector = 12 • Center.Native.Algebra.nativeVolume 0
  inverse_generator_covariance : factorInversion a₁ = a₁⁻¹ ∧ factorInversion a₂ = a₂⁻¹ ∧ Function.Involutive factorInversion ∧
      (∀ g : Γ, markingInvolution*(homologyRep g : M4)*markingInvolution = (homologyRep (factorInversion g) : M4)) ∧
      (∀ z, upperTriple c (a₁⁻¹ • z) = firstTransform (upperTriple c z).1 (upperTriple c z).2.1 (upperTriple c z).2.2) ∧
      (∀ z, upperTriple c (a₂⁻¹ • z) = secondTransform (upperTriple c z).1 (upperTriple c z).2.1 (upperTriple c z).2.2)
  converted_plane_covariance : ∀ (g : Γ) (z : UpperHalfPlane),
      nativeGraphPlane (upperTriple c (g • z)).1 (upperTriple c (g • z)).2.1 (upperTriple c (g • z)).2.2 =
        (nativeGraphPlane (upperTriple c z).1 (upperTriple c z).2.1 (upperTriple c z).2.2).map
          ((homologyRep (factorInversion g) : M4).map (Int.cast : ℤ → ℂ)).toLin' ∧
      rowPlane (upperTriple c (g • z)) = (rowPlane (upperTriple c z)).map
        ((cohomologyRep (factorInversion g) : M4).map (Int.cast : ℤ → ℂ)).toLin'
  conversion_intertwines : ∀ (p : ℂ × ℂ × ℂ) (ht : p.1.im ≠ 0),
      (let q := conversion (firstTransform p.1 p.2.1 p.2.2)
       firstTransform q.1 q.2.1 q.2.2 = conversion p) ∧
      (let q := conversion (secondTransform p.1 p.2.1 p.2.2)
       secondTransform q.1 q.2.1 q.2.2 = conversion p)
  reversed_peripheral_word : reversedPeripheral = a₂*a₁ ∧
      reversedPeripheral = a₁⁻¹*a₀⁻¹*a₁ ∧
      markingInvolution*M₀*markingInvolution = A₂*A₁ ∧
      markingInvolution*M₀*markingInvolution = (↑(A₁gl⁻¹) : M4)*M₀inv*A₁
  reversed_peripheral_coordinate : ∀ (z : UpperHalfPlane),
      rebasedLog (reversedPeripheral • z) = rebasedLog z-1 ∧
      rebasedLog (reversedPeripheral⁻¹ • z) = rebasedLog z+1 ∧
      rebasedParameter (reversedPeripheral • z) = rebasedParameter z ∧
      upperTriple c (reversedPeripheral • z) = ((upperTriple c z).1-1,(upperTriple c z).2.1,(upperTriple c z).2.2+1)
  finite_marking_transport : markingInvolution.mulVec v₁ = -v₁-2 • eδ ∧ markingInvolution.mulVec v₂ = -v₂ ∧
      convertedShiftOne = -markingReal paperData.shift₁ ∧ convertedShiftTwo = -markingReal paperData.shift₂ ∧
      Function.Involutive residueInvolution ∧ residueInvolution (0,0) = (2,0) ∧
      (∀ r₁ r₂ : ℤ,
        -markingInvolution.mulVec (v₁+r₁ • eδ) = v₁+(2-r₁) • eδ ∧
        -markingInvolution.mulVec (v₂+r₂ • eδ) = v₂+(-r₂) • eδ)
  finite_charge_table : (γ v₁,γ v₂) = (1,-1) ∧
      (-γ (markingInvolution.mulVec v₁),-γ (markingInvolution.mulVec v₂)) = (1,-1) ∧
      (γ (markingInvolution.mulVec v₁),γ (markingInvolution.mulVec v₂)) = (-1,1) ∧
      (γ (-markingInvolution.mulVec v₁),γ (-markingInvolution.mulVec v₂)) = (1,-1) ∧
      (-γ (-markingInvolution.mulVec v₁),-γ (-markingInvolution.mulVec v₂)) = (-1,1)
  converted_finite_powers : (∀ x : E 4, (fun y => (realMat A₁).mulVec y+convertedShiftOne)^[3] x = x+realVec (v₁+2 • eδ)) ∧
      (∀ x : E 4, (fun y => (realMat A₂).mulVec y+convertedShiftTwo)^[4] x = x+realVec v₂)
  converted_lift_coordinates : ∀ (z : UpperHalfPlane) (x : E 4),
      convertedLiftOne (z,x) = (a₁⁻¹ • z,(realMat A₁).mulVec x+convertedShiftOne) ∧
      convertedLiftTwo (z,x) = (a₂⁻¹ • z,(realMat A₂).mulVec x+convertedShiftTwo)
  converted_lift_powers : convertedLiftOne^3 = translationHomeo (v₁+2 • eδ) ∧
      convertedLiftTwo^4 = translationHomeo v₂
  affine_cusp_transport : paperData.cuspShift = ![-1/12,1/12,-1/12,4/12] ∧
      markingReal paperData.cuspShift = ![1/12,7/12,-7/12,4/12] ∧
      convertedCuspShift = paperData.cuspShift-(2/3:ℝ) • realVec eδ ∧
      convertedCuspShift = ![-1/12,1/12,-1/12,-4/12]
  converted_cusp_lift : convertedCuspLift = totalMarking*liftHomeo₂*liftHomeo₁*totalMarking ∧
      ∀ z x, convertedCuspLift (z,x) = (reversedPeripheral • z,(realMat M₀).mulVec x+convertedCuspShift)
  signed_deck_receipt : deckCharacter dLift₁ = Multiplicative.ofAdd 4 ∧ deckCharacter dLift₂ = Multiplicative.ofAdd (-3) ∧
      deckCharacter dLift₀ = Multiplicative.ofAdd (-1) ∧
      (12*convertedShiftOne 0,12*convertedShiftTwo 0,12*convertedCuspShift 0) = (4,-3,-1) ∧
      (∀ x : E 4, 12*(markingReal x) 0 = -(12*x 0)) ∧
      (∀ ℓ : ℤ, p ℓ = 12*ℓ-1) ∧ p 0 = -1
  deck_character_transport : ∀ (g : DeckGroup),
      deckChargeReal (totalMarking*g.val*totalMarking) = -deckChargeReal g.val ∧
      ∃ n : ℤ, deckChargeReal (totalMarking*g.val*totalMarking) = n
  converted_deck_values : deckChargeReal convertedLiftOne = 4 ∧
      deckChargeReal convertedLiftTwo = -3 ∧ deckChargeReal convertedCuspLift = -1
  noether_joint_transport : ∀ (s : Λ) (hs : γ s = 1) (g : Γ) (v : Λ),
      γ (transportedSplitting s) = 1 ∧
      (homologyRep (factorInversion g) : M4).mulVec (transportedSplitting s)-transportedSplitting s =
        -markingInvolution.mulVec ((homologyRep g : M4).mulVec s-s) ∧
      -markingInvolution.mulVec v =
        -markingInvolution.mulVec (v-(γ v) • s)+(γ v) • transportedSplitting s ∧
      γ (-markingInvolution.mulVec v) = γ v
  transportedSplitting_eγ : transportedSplitting eγ = eγ+6 • eu-6 • ew
  cuspImage_exact : cuspImage = Submodule.span ℤ {ew,eδ} ∧
      ∀ x : Λ, (M₀-1).mulVec x = ![0,0,x 1,-x 0]
  cuspCoinvariantCoordinates_mk : ∀ (x : Λ),
      cuspCoinvariantCoordinates (cuspImage.mkQ x) = (x 0,x 1)
  windingTransport_mk : ∀ (lam : Λ),
      windingTransport (cuspImage.mkQ lam) = cuspImage.mkQ (-(rebaseMatrix*M₀inv).mulVec lam) ∧
      windingTransport (cuspImage.mkQ lam) = cuspImage.mkQ (-rebaseMatrix.mulVec lam)
  winding_coordinates : ∀ (σ : cuspCoinvariants),
      cuspCoinvariantCoordinates (windingTransport σ) = cuspCoinvariantCoordinates σ
  boundary_section_transport : ∀ (E₀ : ℝ → E 4) (lam : Λ)
      (hE : ∀ s, E₀ (s+1) = (realMat M₀).mulVec (E₀ s)+realVec lam),
      ∀ s, (realMat rebaseMatrix).mulVec (E₀ (-(s+1))) =
        (realMat M₀).mulVec ((realMat rebaseMatrix).mulVec (E₀ (-s))) +
          realVec (-(rebaseMatrix*M₀inv).mulVec lam)
  period_charts_apply : ∀ (z : UpperHalfPlane) (x : E 4),
      nativePeriodChart c hc (z,x) = (z,nativePeriodMap (scalarLift z) (firstAffineFunction z) (shiftedSecond c z) (realForm.embed x)) ∧
      convertedPeriodChart c hc (z,x) = (z,nativePeriodMap (upperTriple c z).1 (upperTriple c z).2.1 (upperTriple c z).2.2 (realForm.embed x))
  period_charts_biholomorphic : Bihol (vectorAtlas (constructedPeriodInput c hc).periods).charts standardFibreAtlas.charts (nativePeriodChart c hc) ∧
      Bihol (vectorAtlas (convertedPeriods c hc)).charts standardFibreAtlas.charts (convertedPeriodChart c hc)
  native_affine_coordinates : ∀ (z : UpperHalfPlane) (w : Fin 2 → ℂ),
      nativePeriodChart c hc (liftHomeo₁ ((nativePeriodChart c hc).symm (z,w))) =
        (a₁ • z,(!![-1/scalarLift z,0;(1-firstAffineFunction z)/scalarLift z,1]).mulVec w+
          nativePeriodMap (scalarLift (a₁ • z)) (firstAffineFunction (a₁ • z)) (shiftedSecond c (a₁ • z)) (realForm.embed paperData.shift₁)) ∧
      nativePeriodChart c hc (liftHomeo₂ ((nativePeriodChart c hc).symm (z,w))) =
        (a₂ • z,(!![1/scalarLift z,0;-firstAffineFunction z/scalarLift z,1]).mulVec w+
          nativePeriodMap (scalarLift (a₂ • z)) (firstAffineFunction (a₂ • z)) (shiftedSecond c (a₂ • z)) (realForm.embed paperData.shift₂)) ∧
      (∀ lam : Λ, nativePeriodChart c hc (translationHomeo lam ((nativePeriodChart c hc).symm (z,w))) =
        (z,w+nativePeriodMap (scalarLift z) (firstAffineFunction z) (shiftedSecond c z) (fun i => (lam i : ℂ))))
  upstairs_comparison : Bihol (vectorAtlas (constructedPeriodInput c hc).periods).charts
        (vectorAtlas (convertedPeriods c hc)).charts totalMarking ∧
      (∀ z w, convertedPeriodChart c hc (totalMarking ((nativePeriodChart c hc).symm (z,w))) =
        (z,(conversionMultiplier (nativeTriple c z)).mulVec w)) ∧
      (∀ lam : Λ, totalMarking*translationHomeo lam*totalMarking = translationHomeo (markingInvolution.mulVec lam))
  openComparison_mk : ∀ (z : UpperHalfPlane) (x : E 4),
      openComparison (openCenterMk (z,x)) = convertedMk (z,markingReal x)
  open_comparison_biholomorphic : Bihol (constructedOpenAtlas c hc).charts (convertedOpenAtlas c hc).charts openComparison ∧
      convertedProjection ∘ openComparison = baseProjection ∧
      (∀ z x, convertedProjection (convertedMk (z,x)) = baseMk z)
  converted_exact_kernel : Function.Surjective convertedDeckProjection ∧
      ∀ g : convertedDeckGroup, convertedDeckProjection g = 1 ↔ ∃ lam : Λ, g.val = translationHomeo lam
  converted_generators : convertedDeckGroup = Subgroup.closure
      (Set.range (translationHomeo : Λ → Total 4 ≃ₜ Total 4) ∪ {convertedLiftOne,convertedLiftTwo})
  fibre_comparison_geometry : ∀ (z : UpperHalfPlane),
      CompactSpace (ConvertedFibre z) ∧
      (∃ a : Atlas (Fin 2 → ℂ) (NativeOpenFibre z), ∃ b : Atlas (Fin 2 → ℂ) (ConvertedFibre z),
        Hol a.charts (constructedOpenAtlas c hc).charts Subtype.val ∧
        Hol b.charts (convertedOpenAtlas c hc).charts Subtype.val ∧
        Bihol a.charts b.charts (fibreComparison z)) ∧
      (MulAction.stabilizer Γ z = ⊥ →
        ∃ e : (E 4 ⧸ nativeFullLattice) ≃ₜ ConvertedFibre z,
          (∀ x : E 4, (e (QuotientAddGroup.mk x)).val = convertedMk (z,markingReal x)) ∧
          ∃ b : Atlas (Fin 2 → ℂ) (ConvertedFibre z),
            Bihol (fibreTorusAtlas (constructedPeriodInput c hc).periods nativeFullLattice z).charts b.charts e)
  rebased_upper_triple : ∀ (z : UpperHalfPlane),
      upperTriple c z = (1-scalarLift (a₁ • z),1-firstAffineFunction (a₁ • z),-shiftedSecond c (a₁ • z)-4)
  rebased_algebra : ∀ (t u v : ℂ) (ht : t ≠ 0),
      firstTransform (conversion (t,u,v)).1 (conversion (t,u,v)).2.1 (conversion (t,u,v)).2.2 = (1-t,1-u,-v-4)
  rebased_cusp_germ : ∃ ε Y : ℝ, 0 < ε ∧ ∃ h m b : ℂ → ℂ,
        AnalyticOnNhd ℂ h (Metric.ball 0 ε) ∧ AnalyticOnNhd ℂ m (Metric.ball 0 ε) ∧
        AnalyticOnNhd ℂ b (Metric.ball 0 ε) ∧ b 0=0 ∧
        (∀ i j, AnalyticOnNhd ℂ (fun q => rebasedRemainder h m b c q i j) (Metric.ball 0 ε)) ∧
        (∀ z, Y < (cuspParameter z).im → ‖cuspExponential z‖ < ε ∧
          nativeTriple c z = (-cuspParameter z+h (cuspExponential z),m (cuspExponential z),
            cuspParameter z-h (cuspExponential z)+b (cuspExponential z)+c)) ∧
        ∀ z, Y < (rebasedLog z).im → ‖rebasedParameter z‖ < ε ∧
          graphMatrix (upperTriple c z).1 (upperTriple c z).2.1 (upperTriple c z).2.2 =
            rebasedLog z • B₀.map (Int.cast : ℤ → ℂ)+rebasedRemainder h m b c (rebasedParameter z)
  logarithmic_signs : ∀ (z : UpperHalfPlane),
      generatorLog (reversedPeripheral • z) = generatorLog z+1 ∧ (generatorLog z).im < 0 ∧
      rebasedParameter z = Complex.exp (-2*Real.pi*Complex.I*generatorLog z)
  generator_log_matrix : ∀ (h m b : ℂ → ℂ)  (z : UpperHalfPlane),
      rebasedLog z • B₀.map (Int.cast : ℤ → ℂ)+rebasedRemainder h m b c (rebasedParameter z) =
        -generatorLog z • B₀.map (Int.cast : ℤ → ℂ)+
          rebasedRemainder h m b c (Complex.exp (-2*Real.pi*Complex.I*generatorLog z))
  converted_monodromy_signs : markingInvolution*(homologyRep reversedPeripheral : M4)*markingInvolution = M₀ ∧
      markingInvolution*(homologyRep reversedPeripheral⁻¹ : M4)*markingInvolution = M₀inv ∧
      markingInvolution.mulVec ew = -eu+eδ ∧ markingInvolution.mulVec eδ = eδ
  upperRowRestriction_apply : ∀ (p : ℂ × ℂ × ℂ) (x : rowPlane p),
      upperRowRestriction p x = ![x.val 2,x.val 3]
  upper_presentation : Hol baseAtlas.charts complexCharts (fun z => (upperTriple c z).1) ∧
      Hol baseAtlas.charts complexCharts (fun z => (upperTriple c z).2.1) ∧
      Hol baseAtlas.charts complexCharts (fun z => (upperTriple c z).2.2) ∧
      (∀ z, upperTriple c z ∈ upperRegion ∧ conversion (upperTriple c z) = nativeTriple c z) ∧
      (letI := baseAtlas.charts
       HolomorphicGraph.HolPlane (H := ℂ) (fun z => rowPlane (upperTriple c z)) 2) ∧
      (∀ z, Module.finrank ℂ (rowPlane (upperTriple c z)) = 2 ∧
        ∀ x ∈ rowPlane (upperTriple c z), ∀ y ∈ rowPlane (upperTriple c z),
          dotProduct x ((Center.Native.Algebra.nativeQ0.map (Int.cast : ℤ → ℂ)).mulVec y) = 0) ∧
      (∀ z, IsCompl (nativeGraphPlane (upperTriple c z).1 (upperTriple c z).2.1 (upperTriple c z).2.2)
        (conjugate realForm (nativeGraphPlane (upperTriple c z).1 (upperTriple c z).2.1 (upperTriple c z).2.2))) ∧
      (∀ z, (rowPlane (upperTriple c z)).map coordinateDual.toLinearMap =
        (((constructedPeriodInput c hc).periods.plane z).map markingComplex.toLinearMap).dualAnnihilator) ∧
      (∀ z, HasHermitianInertia (fun x y : rowPlane (upperTriple c z) => Complex.I * dotProduct x.val
        ((Center.Native.Algebra.nativeQ0.map (Int.cast : ℤ → ℂ)).mulVec (star y.val))) 1 1) ∧
      (∀ z, ∀ x ∈ rowPlane (upperTriple c z), star x ∈ rowPlane (upperTriple c z) → x=0)
  upper_presentation_unique : ∀ (f : UpperHalfPlane → ℂ × ℂ × ℂ)
      (hf : ∀ z, nativeGraphPlane (f z).1 (f z).2.1 (f z).2.2 =
        ((constructedPeriodInput c hc).periods.plane z).map markingComplex.toLinearMap),
      f = upperTriple c
  parameter_transport : ∀ (c a : ℂ) (z : UpperHalfPlane),
      upperTriple (c+a) z = ((upperTriple c z).1,(upperTriple c z).2.1,(upperTriple c z).2.2-a) ∧
      (AdmissibleConstant c ↔ -nativeDiscriminantMinimum < c.im)
  cusp_limits : (∃ C Y : ℝ, ∀ z, Y < (cuspParameter z).im →
        |discriminant (scalarLift z) (firstAffineFunction z) (shiftedSecond c z)-(cuspParameter z).im| ≤ C ∧
        |discriminant (upperTriple c z).1 (upperTriple c z).2.1 (upperTriple c z).2.2+(cuspParameter z).im| ≤ C) ∧
      (∀ A : ℝ, ∃ Y : ℝ, ∀ z, Y < (cuspParameter z).im →
        A < discriminant (scalarLift z) (firstAffineFunction z) (shiftedSecond c z) ∧
        discriminant (upperTriple c z).1 (upperTriple c z).2.1 (upperTriple c z).2.2 < -A) ∧
      (∀ ε : ℝ, 0 < ε → ∃ Y : ℝ, ∀ z, Y < (cuspParameter z).im → ‖(upperTriple c z).1‖ < ε) ∧
      ¬ (∀ z, discriminant (scalarLift z) (firstAffineFunction z) (shiftedSecond c z) < 0)
/-- The native period-convention dictionary holds for every admissible constant. -/
theorem nativePeriodConventionDictionary (c : ℂ) (hc : AdmissibleConstant c) : Dictionary c hc where
  markingInvolution_identities := markingInvolution_identities
  conversion_normalized := conversion_normalized
  conversion_sign := conversion_sign
  graphRegionHomeomorph_apply := graphRegionHomeomorph_apply
  graphRegionHomeomorph_symm_apply := graphRegionHomeomorph_symm_apply
  conversion_biholomorphic := conversion_biholomorphic
  period_real_determinant := period_real_determinant
  native_and_converted_transverse := native_and_converted_transverse
  planes_annihilator := planes_annihilator
  converted_kernel := converted_kernel
  normalized_block_lagrangian := normalized_block_lagrangian
  normalized_row_lagrangian := normalized_row_lagrangian
  row_form_signature := row_form_signature
  exterior_transport := exterior_transport
  inverse_generator_covariance := inverse_generator_covariance c hc
  converted_plane_covariance := converted_plane_covariance c hc
  conversion_intertwines := conversion_intertwines
  reversed_peripheral_word := reversed_peripheral_word
  reversed_peripheral_coordinate := reversed_peripheral_coordinate c hc
  finite_marking_transport := finite_marking_transport
  finite_charge_table := finite_charge_table
  converted_finite_powers := converted_finite_powers
  converted_lift_coordinates := converted_lift_coordinates
  converted_lift_powers := converted_lift_powers
  affine_cusp_transport := affine_cusp_transport
  converted_cusp_lift := converted_cusp_lift
  signed_deck_receipt := signed_deck_receipt
  deck_character_transport := deck_character_transport
  converted_deck_values := converted_deck_values
  noether_joint_transport := noether_joint_transport
  transportedSplitting_eγ := transportedSplitting_eγ
  cuspImage_exact := cuspImage_exact
  cuspCoinvariantCoordinates_mk := cuspCoinvariantCoordinates_mk
  windingTransport_mk := windingTransport_mk
  winding_coordinates := winding_coordinates
  boundary_section_transport := boundary_section_transport
  period_charts_apply := period_charts_apply c hc
  period_charts_biholomorphic := period_charts_biholomorphic c hc
  native_affine_coordinates := native_affine_coordinates c hc
  upstairs_comparison := upstairs_comparison c hc
  openComparison_mk := openComparison_mk
  open_comparison_biholomorphic := open_comparison_biholomorphic c hc
  converted_exact_kernel := converted_exact_kernel
  converted_generators := converted_generators
  fibre_comparison_geometry := fibre_comparison_geometry c hc
  rebased_upper_triple := rebased_upper_triple c hc
  rebased_algebra := rebased_algebra
  rebased_cusp_germ := rebased_cusp_germ c hc
  logarithmic_signs := logarithmic_signs
  generator_log_matrix := fun h m b z => generator_log_matrix h m b c z
  converted_monodromy_signs := converted_monodromy_signs
  upperRowRestriction_apply := upperRowRestriction_apply
  upper_presentation := upper_presentation c hc
  upper_presentation_unique := upper_presentation_unique c hc
  parameter_transport := parameter_transport
  cusp_limits := cusp_limits c

/-- The admissible shifted period datum supplied by the native construction. -/
theorem admissible_shifted_supplier (c : ℂ) (hc : AdmissibleConstant c) :
    (∀ z, nativeTriple c z = (scalarLift z,firstAffineFunction z,secondAffineFunction z+c)) ∧
    Hol baseAtlas.charts complexCharts scalarLift ∧
    Hol baseAtlas.charts complexCharts firstAffineFunction ∧
    Hol baseAtlas.charts complexCharts secondAffineFunction ∧
    (∀ z, (scalarLift z).im < 0 ∧ 0 < discriminant (scalarLift z) (firstAffineFunction z) (shiftedSecond c z)) ∧
    (-nativeDiscriminantMinimum < c.im) :=
  ⟨fun _ => rfl, scalarLift_spec.1, firstAffineFunction_spec.1, secondAffineFunction_spec.1.1,
    (nativeTriple_spec c hc).2.2.2.1, hc⟩

/-- The native kernel family, its full covariance under the homology representation, its
stabilizer invariance and its global quotient frame. -/
theorem full_kernel_supplier (c : ℂ) (hc : AdmissibleConstant c) :
    (∀ z, (constructedPeriodInput c hc).periods.plane z =
      nativeGraphPlane (scalarLift z) (firstAffineFunction z) (shiftedSecond c z)) ∧
    (∀ g z, ((constructedPeriodInput c hc).periods.plane z).map
      ((homologyRep g : M4).map (Int.cast : ℤ → ℂ)).toLin' = (constructedPeriodInput c hc).periods.plane (g • z)) ∧
    (∀ z g, g • z=z → ((constructedPeriodInput c hc).periods.plane z).map
      ((homologyRep g : M4).map (Int.cast : ℤ → ℂ)).toLin' = (constructedPeriodInput c hc).periods.plane z) ∧
    (constructedQuotientFrame c hc).domain = ⊤ := by
  have hcov : ∀ g z, ((constructedPeriodInput c hc).periods.plane z).map
      ((homologyRep g : M4).map (Int.cast : ℤ → ℂ)).toLin' = (constructedPeriodInput c hc).periods.plane (g • z) :=
    fun g z => (native_kernel_covariance c hc g z).symm
  exact ⟨fun _ => rfl, hcov, fun z g hg => by rw [hcov, hg], rfl⟩

/-- The section `w ↦ (0, 0, w₀, w₁)` of every native period map. -/
private def periodSection : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) where
  toFun w := ![0, 0, w 0, w 1]
  map_add' v w := by funext i; fin_cases i <;> simp
  map_smul' a w := by funext i; fin_cases i <;> simp

private theorem periodMap_section (t u v : ℂ) (w : Fin 2 → ℂ) :
    nativePeriodMap t u v (periodSection w) = w := by
  funext i
  fin_cases i <;> simp [nativePeriodMap_apply, periodSection, periodMatrix, Matrix.mulVec,
    dotProduct, Fin.sum_univ_four]

/-- The linear map `w ↦ Π(p(g z)) A_g s(w)` inducing the quotient factor. -/
private def quotientFactorMap (c : ℂ) (g : Γ) (z : UpperHalfPlane) : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
  (nativePeriodMap (scalarLift (g • z)) (firstAffineFunction (g • z)) (shiftedSecond c (g • z))).toLinearMap ∘ₗ
    (Matrix.toLin' ((homologyRep g : M4).map (Int.cast : ℤ → ℂ))) ∘ₗ periodSection

private theorem quotientFactorMap_spec (c : ℂ) (hc : AdmissibleConstant c) (g : Γ) (z : UpperHalfPlane)
    (x : Fin 4 → ℂ) :
    nativePeriodMap (scalarLift (g • z)) (firstAffineFunction (g • z)) (shiftedSecond c (g • z))
        (((homologyRep g : M4).map (Int.cast : ℤ → ℂ)).mulVec x) =
      quotientFactorMap c g z (nativePeriodMap (scalarLift z) (firstAffineFunction z) (shiftedSecond c z) x) := by
  set y := x - periodSection (nativePeriodMap (scalarLift z) (firstAffineFunction z) (shiftedSecond c z) x)
  have hy : y ∈ nativeGraphPlane (scalarLift z) (firstAffineFunction z) (shiftedSecond c z) := by
    change nativePeriodMap _ _ _ y = 0
    rw [map_sub, periodMap_section, sub_self]
  have hAy : ((homologyRep g : M4).map (Int.cast : ℤ → ℂ)).mulVec y ∈
      nativeGraphPlane (scalarLift (g • z)) (firstAffineFunction (g • z)) (shiftedSecond c (g • z)) := by
    rw [native_kernel_covariance c hc g z]
    exact ⟨y, hy, rfl⟩
  have hx : x = y + periodSection (nativePeriodMap (scalarLift z) (firstAffineFunction z) (shiftedSecond c z) x) := by
    simp [y]
  conv_lhs => rw [hx]
  rw [Matrix.mulVec_add, map_add, show nativePeriodMap _ _ _ (((homologyRep g : M4).map
    (Int.cast : ℤ → ℂ)).mulVec y) = 0 from hAy, zero_add]
  rfl

private theorem quotientFactorMap_bijective (c : ℂ) (hc : AdmissibleConstant c) (g : Γ) (z : UpperHalfPlane) :
    Function.Bijective (quotientFactorMap c g z) := by
  have hs : Function.Surjective (quotientFactorMap c g z) := by
    intro w
    let A := (homologyRep g : M4).map (Int.cast : ℤ → ℂ)
    let B := (↑((homologyRep g)⁻¹) : M4).map (Int.cast : ℤ → ℂ)
    have hAB : A * B = 1 := by
      simp only [A, B]
      rw [← castC_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      exact Matrix.map_one _ Int.cast_zero Int.cast_one
    refine ⟨nativePeriodMap (scalarLift z) (firstAffineFunction z) (shiftedSecond c z)
      (B.mulVec (periodSection w)), ?_⟩
    rw [← quotientFactorMap_spec c hc g z, Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec,
      periodMap_section]
  exact ⟨LinearMap.injective_iff_surjective.2 hs, hs⟩

/-- The quotient factor `R_g(z)` of the native periods: `Π(p(g z)) A_g = R_g(z) Π(p(z))`. -/
def nativeQuotientFactor (c : ℂ) (hc : AdmissibleConstant c) (g : Γ) (z : UpperHalfPlane) :
    (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) :=
  LinearEquiv.ofBijective (quotientFactorMap c g z) (quotientFactorMap_bijective c hc g z)

/-- Native normalization: the row planes annihilate the kernel planes, are Lagrangian and
contragrediently covariant; the quotient factor intertwines the periods and is a cocycle; and the
native datum is determined by its kernel plane. -/
theorem native_normalized_quotient (c : ℂ) (hc : AdmissibleConstant c) (g h : Γ) (z : UpperHalfPlane) :
    (rowPlane (nativeTriple c z)).map coordinateDual.toLinearMap = ((constructedPeriodInput c hc).periods.plane z).dualAnnihilator ∧
    (∀ x ∈ rowPlane (nativeTriple c z), ∀ y ∈ rowPlane (nativeTriple c z),
      dotProduct x ((Center.Native.Algebra.nativeQ0.map (Int.cast : ℤ → ℂ)).mulVec y) = 0) ∧
    rowPlane (nativeTriple c (g • z)) = (rowPlane (nativeTriple c z)).map
      ((cohomologyRep g : M4).map (Int.cast : ℤ → ℂ)).toLin' ∧
    (∀ x, nativePeriodMap (scalarLift (g • z)) (firstAffineFunction (g • z)) (shiftedSecond c (g • z))
        (((homologyRep g : M4).map (Int.cast : ℤ → ℂ)).mulVec x) =
      nativeQuotientFactor c hc g z (nativePeriodMap (scalarLift z) (firstAffineFunction z) (shiftedSecond c z) x)) ∧
    nativeQuotientFactor c hc (g*h) z = (nativeQuotientFactor c hc h z).trans (nativeQuotientFactor c hc g (h • z)) ∧
    (∀ p : ℂ × ℂ × ℂ, nativeGraphPlane p.1 p.2.1 p.2.2 = (constructedPeriodInput c hc).periods.plane z → p = nativeTriple c z) := by
  refine ⟨planes_annihilator _, (row_form_signature _ (Or.inl (nativeTriple_mem_lower c hc z))).1,
    rowPlane_covariance _ _ _ _ (homologyRep_transpose_mul_cohomologyRep g)
      (native_kernel_covariance c hc g z), quotientFactorMap_spec c hc g z, ?_,
    fun p hp => nativeGraphPlane_injective hp⟩
  apply LinearEquiv.ext
  intro w
  obtain ⟨x, rfl⟩ : ∃ x, nativePeriodMap (scalarLift z) (firstAffineFunction z) (shiftedSecond c z) x = w :=
    ⟨periodSection w, periodMap_section _ _ _ w⟩
  change quotientFactorMap c (g*h) z _ = quotientFactorMap c g (h • z) (quotientFactorMap c h z _)
  rw [← quotientFactorMap_spec c hc, ← quotientFactorMap_spec c hc, ← quotientFactorMap_spec c hc,
    Matrix.mulVec_mulVec, map_mul, Units.val_mul, castC_mul, mul_smul]

/-- The cohomology representation is the contragredient of the homology representation, and the
transpose of `A_g` is its adjoint for the coordinate pairing. -/
theorem native_carrier_duality (g : Γ) :
    (cohomologyRep g : M4) = (↑((homologyRep g)⁻¹) : M4).transpose ∧
    (∀ ell x : Fin 4 → ℂ, dotProduct
      (((homologyRep g : M4).map (Int.cast : ℤ → ℂ)).transpose.mulVec ell) x =
      dotProduct ell (((homologyRep g : M4).map (Int.cast : ℤ → ℂ)).mulVec x)) := by
  refine ⟨?_, fun ell x => ?_⟩
  · have h := homologyRep_transpose_mul_cohomologyRep g
    calc (cohomologyRep g : M4) = ((homologyRep g : M4) * (↑((homologyRep g)⁻¹) : M4)).transpose *
          (cohomologyRep g : M4) := by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.transpose_one, Matrix.one_mul]
      _ = (↑((homologyRep g)⁻¹) : M4).transpose := by
            rw [Matrix.transpose_mul, Matrix.mul_assoc, h, Matrix.mul_one]
  · rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]

/-- The real complex structure of the native period plane in the basis `(γ, u, w, δ)`. -/
def nativeComplexStructureMatrix (c : ℂ) (z : UpperHalfPlane) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (HolomorphicGraph.graphComplexStructure (graphMatrix (scalarLift z) (firstAffineFunction z) (shiftedSecond c z)))

private theorem realPositiveIndex_reindex {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] (e : I ≃ J) (G : Matrix I I ℝ) :
    HolomorphicGraph.realPositiveIndex (Matrix.reindex e e G) = HolomorphicGraph.realPositiveIndex G := by
  let φ : (I → ℝ) ≃ₗ[ℝ] (J → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ e.symm
  have hφ : ∀ v, φ v = v ∘ e.symm := fun _ => rfl
  have hform : ∀ v : I → ℝ, dotProduct (φ v) ((Matrix.reindex e e G).mulVec (φ v)) =
      dotProduct v (G.mulVec v) := by
    intro v
    rw [hφ, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv, Equiv.symm_symm,
      Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id, comp_equiv_symm_dotProduct,
      Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
  unfold HolomorphicGraph.realPositiveIndex
  congr 1
  ext d
  constructor
  · rintro ⟨P, hP, hpos⟩
    refine ⟨P.map φ.symm.toLinearMap, by rw [LinearEquiv.finrank_map_eq, hP], fun v hv hv0 => ?_⟩
    obtain ⟨w, hw, rfl⟩ := hv
    have hw0 : w ≠ 0 := fun h => hv0 (by rw [h, map_zero])
    have := hpos w hw hw0
    rw [← hform]
    simpa using this
  · rintro ⟨P, hP, hpos⟩
    refine ⟨P.map φ.toLinearMap, by rw [LinearEquiv.finrank_map_eq, hP], fun v hv hv0 => ?_⟩
    obtain ⟨w, hw, rfl⟩ := hv
    have hw0 : w ≠ 0 := fun h => hv0 (by rw [h, map_zero])
    change 0 < dotProduct (φ w) ((Matrix.reindex e e G).mulVec (φ w))
    rw [hform]
    exact hpos w hw hw0

private theorem realInertia_reindex {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] (e : I ≃ J) (G : Matrix I I ℝ) :
    HolomorphicGraph.realInertia (Matrix.reindex e e G) = HolomorphicGraph.realInertia G := by
  unfold HolomorphicGraph.realInertia
  rw [realPositiveIndex_reindex, show -(Matrix.reindex e e G) = Matrix.reindex e e (-G) by
    ext i j; simp, realPositiveIndex_reindex]

private theorem graph_im_det_ne (c : ℂ) (hc : AdmissibleConstant c) (z : UpperHalfPlane) :
    ((graphMatrix (scalarLift z) (firstAffineFunction z) (shiftedSecond c z)).map Complex.im).det ≠ 0 :=
  (graph_nondegenerate _ _ _ (scalarLift_spec.2.1 z) ((admissibleConstant_iff c).1 hc z)).ne_zero

/-- Native transversality and signatures: the kernel plane is transverse with Hermitian
signature `(1, 1)`, the row plane is transverse with signature `(1, 1)`, and `Q_Λ(·, J ·)` has real
signature `(2, 2)`. -/
theorem native_signatures (c : ℂ) (hc : AdmissibleConstant c) (z : UpperHalfPlane) :
    IsCompl ((constructedPeriodInput c hc).periods.plane z) (conjugate realForm ((constructedPeriodInput c hc).periods.plane z)) ∧
    (∀ x ∈ rowPlane (nativeTriple c z), star x ∈ rowPlane (nativeTriple c z) → x=0) ∧
    HasHermitianInertia (fun x y : (constructedPeriodInput c hc).periods.plane z =>
      Complex.I*nativeForm x.val (star y.val)) 1 1 ∧
    HasHermitianInertia (fun x y : rowPlane (nativeTriple c z) => Complex.I*dotProduct x.val
      ((Center.Native.Algebra.nativeQ0.map (Int.cast : ℤ → ℂ)).mulVec (star y.val))) 1 1 ∧
    HolomorphicGraph.realInertia ((Center.Native.Algebra.nativeQLambda.map (Int.cast : ℤ → ℝ))*nativeComplexStructureMatrix c z) = (2,2) := by
  have hlow := nativeTriple_mem_lower c hc z
  refine ⟨(constructedPeriodInput c hc).periods.transverse z,
    (native_and_converted_transverse _ (Or.inl hlow)).2.2,
    (constructedPeriodInput_indefinite c hc z).2, (row_form_signature _ (Or.inl hlow)).2.2.2.2, ?_⟩
  set t := scalarLift z
  set u := firstAffineFunction z
  set v := shiftedSecond c z
  have ht : t.im < 0 := scalarLift_spec.2.1 z
  have hd : 0 < discriminant t u v := (admissibleConstant_iff c).1 hc z
  have hZ : graphMatrix t u v = HolomorphicGraph.weightedGraph 6 t u v := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hK : (HolomorphicGraph.weightedForm 6).transpose = -HolomorphicGraph.weightedForm 6 := by
    rw [HolomorphicGraph.weightedForm, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]
    simp
  have hQ : Center.Native.Algebra.nativeQLambda.map (Int.cast : ℤ → ℝ) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (HolomorphicGraph.weightedForm 6) := by
    have h0 : (finSumFinEquiv (m := 2) (n := 2)).symm (0 : Fin 4) = Sum.inl (0 : Fin 2) := by decide
    have h1 : (finSumFinEquiv (m := 2) (n := 2)).symm (1 : Fin 4) = Sum.inl (1 : Fin 2) := by decide
    have h2 : (finSumFinEquiv (m := 2) (n := 2)).symm (2 : Fin 4) = Sum.inr (0 : Fin 2) := by decide
    have h3 : (finSumFinEquiv (m := 2) (n := 2)).symm (3 : Fin 4) = Sum.inr (1 : Fin 2) := by decide
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Center.Native.Algebra.nativeQLambda, HolomorphicGraph.weightedForm,
        HolomorphicGraph.weightedCross, h0, h1, h2, h3]
  have hKn : (HolomorphicGraph.weightedForm 6).det ≠ 0 := by
    rw [← Matrix.det_reindex_self finSumFinEquiv, ← hQ,
      show Center.Native.Algebra.nativeQLambda.map (Int.cast : ℤ → ℝ) =
        (Int.castRingHom ℝ).mapMatrix Center.Native.Algebra.nativeQLambda from rfl,
      ← RingHom.map_det]
    have : Center.Native.Algebra.nativeQLambda.det ≠ 0 := by
      simp [Center.Native.Algebra.nativeQLambda, Matrix.det_succ_row_zero, Fin.sum_univ_succ,
        Fin.succAbove]
    rw [eq_intCast]
    exact_mod_cast this
  have hYZ : ((HolomorphicGraph.weightedGraph 6 t u v).map Complex.im).det ≠ 0 := by
    rw [← hZ]; exact graph_im_det_ne c hc z
  have hiso : (HolomorphicGraph.graphMatrix (HolomorphicGraph.weightedGraph 6 t u v)).transpose *
      (HolomorphicGraph.weightedForm 6).map Complex.ofReal * HolomorphicGraph.graphMatrix (HolomorphicGraph.weightedGraph 6 t u v) = 0 :=
    (HolomorphicGraph.weighted_locus 6 (by norm_num) _).1.2 (by simp [HolomorphicGraph.weightedGraph])
  have hm := HolomorphicGraph.graph_metric (HolomorphicGraph.weightedForm 6) hK hKn _ hYZ hiso
  have hin : HolomorphicGraph.inertia (HolomorphicGraph.kernelHermitian (HolomorphicGraph.weightedForm 6) (HolomorphicGraph.weightedGraph 6 t u v)) =
      (1,1) := by
    rw [← (HolomorphicGraph.weighted_coordinates 6 (by norm_num) t u v).2.2]
    exact (HolomorphicGraph.weighted_sign_dictionary 6 (by norm_num) t u v ht.ne).2.1 ht hd
  rw [nativeComplexStructureMatrix, hQ, hZ, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv, ← Matrix.reindex_apply, realInertia_reindex, hm.2.2.2, hin]
  rfl


/-- The native real complex structure squares to `-1` and is multiplication by `i` in the native
period coordinates. -/
theorem nativeComplexStructure_coordinates (c : ℂ) (hc : AdmissibleConstant c) (z : UpperHalfPlane) (x : E 4) :
    (nativeComplexStructureMatrix c z)^2 = -1 ∧
    nativePeriodMap (scalarLift z) (firstAffineFunction z) (shiftedSecond c z)
      (realForm.embed ((nativeComplexStructureMatrix c z).mulVec x)) =
      Complex.I • nativePeriodMap (scalarLift z) (firstAffineFunction z) (shiftedSecond c z) (realForm.embed x) := by
  set Z := graphMatrix (scalarLift z) (firstAffineFunction z) (shiftedSecond c z) with hZdef
  set J := HolomorphicGraph.graphComplexStructure Z with hJdef
  set e := (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)
  have hdet : (Z.map Complex.im).det ≠ 0 := graph_im_det_ne c hc z
  have hJJ : J * J = -1 := HolomorphicGraph.graphComplexStructure_square Z hdet
  refine ⟨?_, ?_⟩
  · rw [nativeComplexStructureMatrix, sq, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, ← hJdef,
      hJJ]
    ext i j
    simp [Matrix.neg_apply, Matrix.one_apply]
  · set y := realForm.embed x
    set Jc := J.map Complex.ofReal
    have hJc : Jc * Jc = -1 := by
      rw [show Jc * Jc = (J * J).map Complex.ofReal from (Matrix.map_mul (f := Complex.ofRealHom)).symm,
        hJJ]
      ext i j; by_cases h : i = j <;> simp [h]
    have hemb : realForm.embed ((nativeComplexStructureMatrix c z).mulVec x) =
        (Jc.submatrix e.symm e.symm).mulVec y := by
      funext i
      simp [y, Jc, realForm, piOfRealCLM, nativeComplexStructureMatrix, Matrix.mulVec, dotProduct, J]
      rfl
    have hP : periodMatrix (scalarLift z) (firstAffineFunction z) (shiftedSecond c z) =
        (HolomorphicGraph.quotientMatrix Z).submatrix id e.symm := by
      have h0 : e.symm (0 : Fin 4) = Sum.inl (0 : Fin 2) := by decide
      have h1 : e.symm (1 : Fin 4) = Sum.inl (1 : Fin 2) := by decide
      have h2 : e.symm (2 : Fin 4) = Sum.inr (0 : Fin 2) := by decide
      have h3 : e.symm (3 : Fin 4) = Sum.inr (1 : Fin 2) := by decide
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [periodMatrix, HolomorphicGraph.quotientMatrix, hZdef, graphMatrix, h0, h1, h2, h3]
    have hPi : ∀ w : Fin 4 → ℂ, nativePeriodMap (scalarLift z) (firstAffineFunction z) (shiftedSecond c z) w =
        (HolomorphicGraph.quotientMatrix Z).mulVec (w ∘ e) := by
      intro w
      rw [nativePeriodMap_apply, hP, Matrix.submatrix_mulVec_equiv, Equiv.symm_symm]
      rfl
    rw [hemb, hPi, hPi, Matrix.submatrix_mulVec_equiv, Equiv.symm_symm, Function.comp_assoc,
      Equiv.symm_comp_self, Function.comp_id]
    set y' := y ∘ e
    set w := Jc.mulVec y' - Complex.I • y'
    have hw : Jc.mulVec w = -Complex.I • w := by
      simp only [w, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hJc,
        Matrix.neg_mulVec, Matrix.one_mulVec, smul_sub, smul_smul]
      rw [show -Complex.I * Complex.I = 1 by rw [neg_mul, Complex.I_mul_I, neg_neg], one_smul]
      module
    have hQw := ((HolomorphicGraph.graphComplexStructure_eigen Z hdet).1 w).1 hw
    simp only [w, Matrix.mulVec_sub, Matrix.mulVec_smul] at hQw
    exact sub_eq_zero.1 hQw

/-- The open subset `ℍ°` of free points, as an open set. -/
private def regularLocusOpens : TopologicalSpace.Opens UpperHalfPlane := ⟨regularLocus, isOpen_regularLocus⟩
/-- The regular part of the base orbifold, as an open set. -/
private def regularBaseOpens : TopologicalSpace.Opens BaseOrbifold := ⟨regularBase, isOpen_regularBase⟩

/-- The complex structure of the free locus `ℍ°` as an open subset of `ℍ`. -/
def regularLocusAtlas : Atlas ℂ regularLocus :=
  letI := baseAtlas.charts
  haveI := baseAtlas.manifold
  { charts := inferInstanceAs (ChartedSpace ℂ regularLocusOpens)
    manifold := inferInstanceAs (IsManifold 𝓘(ℂ, ℂ) 1 regularLocusOpens) }
/-- The complex structure of the regular base as an open subset of the coarse base. -/
def regularBaseAtlas : Atlas ℂ regularBase :=
  letI := coarseBaseAtlas.charts
  haveI := coarseBaseAtlas.manifold
  { charts := inferInstanceAs (ChartedSpace ℂ regularBaseOpens)
    manifold := inferInstanceAs (IsManifold 𝓘(ℂ, ℂ) 1 regularBaseOpens) }

/-- The inclusions are holomorphic, the regular quotient map is holomorphic, and it has local
holomorphic sections. -/
theorem regular_atlas_compatibility :
    Hol regularLocusAtlas.charts baseAtlas.charts (Subtype.val : regularLocus → UpperHalfPlane) ∧
    Hol regularBaseAtlas.charts coarseBaseAtlas.charts (Subtype.val : regularBase → BaseOrbifold) ∧
    Hol regularLocusAtlas.charts regularBaseAtlas.charts regularMk ∧
    (∀ z : regularLocus, ∃ e : OpenPartialHomeomorph regularBase regularLocus,
      regularMk z ∈ e.source ∧ e (regularMk z) = z ∧
      (∀ x ∈ e.source, regularMk (e x) = x) ∧ HolOn regularBaseAtlas.charts regularLocusAtlas.charts e e.source) := by
  have h1 : Hol regularLocusAtlas.charts baseAtlas.charts (Subtype.val : regularLocus → UpperHalfPlane) := by
    let _ := baseAtlas.charts
    exact contMDiff_subtype_val (U := regularLocusOpens)
  have h2 : Hol regularBaseAtlas.charts coarseBaseAtlas.charts (Subtype.val : regularBase → BaseOrbifold) := by
    let _ := coarseBaseAtlas.charts
    exact contMDiff_subtype_val (U := regularBaseOpens)
  have h3 : Hol regularLocusAtlas.charts regularBaseAtlas.charts regularMk := by
    have h := holComp _ _ _ baseMk_holomorphic h1
    let _ := regularLocusAtlas.charts
    let _ := coarseBaseAtlas.charts
    exact contMDiff_of_val_comp (O := regularBaseOpens) h
  refine ⟨h1, h2, h3, fun z => ?_⟩
  obtain ⟨f, hz, hf⟩ := isQuotientCoveringMap_regularMk.isCoveringMap.isLocalHomeomorph z
  have hfh : HolOn regularLocusAtlas.charts regularBaseAtlas.charts f f.source := by
    have : Hol regularLocusAtlas.charts regularBaseAtlas.charts (⇑f) := hf ▸ h3
    let _ := regularLocusAtlas.charts
    let _ := regularBaseAtlas.charts
    exact this.contMDiffOn
  refine ⟨f.symm, ?_, ?_, fun x hx => ?_, liftGerm_curve_inverse regularLocusAtlas regularBaseAtlas f hfh⟩
  · rw [hf]; exact f.map_source hz
  · rw [hf]; exact f.left_inv hz
  · rw [hf]; exact f.right_inv hx

private theorem stabilizer_card_conj (g : Γ) (z : UpperHalfPlane) :
    Nat.card (MulAction.stabilizer Γ (g • z)) = Nat.card (MulAction.stabilizer Γ z) := by
  rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj]
  exact Nat.card_congr (Subgroup.equivMapOfInjective _ (MulAut.conj g).toMonoidHom
    (MulAut.conj g).injective).toEquiv.symm

private theorem stabilizer_card (z : UpperHalfPlane) : Nat.card (MulAction.stabilizer Γ z) =
    if nativeCoarseCoordinate z = 0 then 3 else if nativeCoarseCoordinate z = 1 then 4 else 1 := by
  by_cases h0 : nativeCoarseCoordinate z = 0
  · rw [if_pos h0]
    have he := h0.trans nativeCoarseCoordinate_values.1.symm
    obtain ⟨g, hg⟩ := Quotient.exact ((triangleCoordinate_orbits nativeTriangle z nativeFirstPoint).mp he)
    change g • nativeFirstPoint = z at hg
    rw [← hg, stabilizer_card_conj, nativeTriangle_first_stabilizer, Nat.card_zpowers,
      nativeTriangle_orders.1]
  · rw [if_neg h0]
    by_cases h1 : nativeCoarseCoordinate z = 1
    · rw [if_pos h1]
      have he := h1.trans nativeCoarseCoordinate_values.2.symm
      obtain ⟨g, hg⟩ := Quotient.exact ((triangleCoordinate_orbits nativeTriangle z nativeSecondPoint).mp he)
      change g • nativeSecondPoint = z at hg
      rw [← hg, stabilizer_card_conj, nativeTriangle_second_stabilizer, Nat.card_zpowers,
        nativeTriangle_orders.2]
    · rw [if_neg h1]
      have hF : triangleOrbit Γ z ≠ triangleOrbit Γ nativeFirstPoint := fun h =>
        h0 ((triangleCoordinate_orbits nativeTriangle z nativeFirstPoint).mpr h |>.trans
          nativeCoarseCoordinate_values.1)
      have hS : triangleOrbit Γ z ≠ triangleOrbit Γ nativeSecondPoint := fun h =>
        h1 ((triangleCoordinate_orbits nativeTriangle z nativeSecondPoint).mpr h |>.trans
          nativeCoarseCoordinate_values.2)
      rw [nativeTriangle_other_stabilizers z hF hS, Subgroup.card_bot]

private theorem regular_iff_coordinate (z : UpperHalfPlane) :
    z ∈ regularLocus ↔ nativeCoarseCoordinate z ≠ 0 ∧ nativeCoarseCoordinate z ≠ 1 := by
  have hreg : z ∈ regularLocus ↔ MulAction.stabilizer Γ z = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    rfl
  rw [hreg, ← Subgroup.card_eq_one, stabilizer_card]
  by_cases h0 : nativeCoarseCoordinate z = 0
  · simp [h0]
  · by_cases h1 : nativeCoarseCoordinate z = 1
    · simp [h1]
    · simp [h0, h1]

/-- The coarse coordinate identifies the regular base with `ℂ ∖ {0, 1}`. -/
def regularCoarseCoordinate : regularBase ≃ₜ RiemannSurface.TwicePuncturedPlane :=
  constructedCoarseCoordinate.subtype fun b => by
    obtain ⟨z, rfl⟩ := baseMk_surjective b
    rw [mem_regularBase_iff, regular_iff_coordinate]
    rfl

theorem regularCoarseCoordinate_apply (z : regularLocus) :
    (regularCoarseCoordinate (regularMk z)).val = nativeCoarseCoordinate z.val := rfl

/-- The native surface data: faithful proper holomorphic action, closed discrete non-free locus,
nonempty free locus, the elliptic stabilizer orders and the primitive positive cusp. -/
theorem native_surface_supplier : FaithfulSMul Γ UpperHalfPlane ∧
    ProperlyDiscontinuousSMul Γ UpperHalfPlane ∧
    (∀ g : Γ, Hol baseAtlas.charts baseAtlas.charts (fun z : UpperHalfPlane => g • z)) ∧
    IsClosed (regularLocusᶜ : Set UpperHalfPlane) ∧ DiscreteTopology ↥(regularLocusᶜ : Set UpperHalfPlane) ∧
    regularLocus.Nonempty ∧
    (∀ z : UpperHalfPlane, Nat.card (MulAction.stabilizer Γ z) =
      if nativeCoarseCoordinate z = 0 then 3 else if nativeCoarseCoordinate z = 1 then 4 else 1) ∧
    (∀ g : Γ, ∀ t : ℝ, (∀ z, cuspParameter (g • z) = cuspParameter z+t) ↔ ∃ n : ℤ, g=a₀^n ∧ t=n) := by
  have hb := native_geometric_receipt
  refine ⟨hb.1, hb.2.1, gamma_holomorphic, isOpen_regularLocus.isClosed_compl, ?_, ?_,
    stabilizer_card, nativeCusp_primitive⟩
  · rw [discreteTopology_subtype_iff']
    intro y hy
    obtain ⟨K, hK, hKy⟩ := exists_compact_mem_nhds y
    have hfin : ((regularLocusᶜ : Set UpperHalfPlane) ∩ K).Finite := by
      have hsub : (regularLocusᶜ : Set UpperHalfPlane) ∩ K ⊆ ⋃ c ∈ conePoints,
          (fun g : Γ => g • c) '' {g : Γ | ((g • ·) '' ({c} : Set UpperHalfPlane) ∩ K).Nonempty} := by
        rintro w ⟨hw, hwK⟩
        obtain ⟨u, hu⟩ := Set.mem_iUnion.1 (mem_orbit_conePoints_of_not_mem_regularLocus hw)
        obtain ⟨c, hc, rfl⟩ := Set.mem_smul_set.1 hu
        exact Set.mem_biUnion hc ⟨u, ⟨u • c, ⟨c, rfl, rfl⟩, hwK⟩, rfl⟩
      refine Set.Finite.subset (conePoints_finite.biUnion fun c _ => ?_) hsub
      exact (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ) isCompact_singleton
        hK).image _
    refine ⟨interior K \ (((regularLocusᶜ : Set UpperHalfPlane) ∩ K) \ {y}),
      isOpen_interior.sdiff (hfin.subset Set.sdiff_subset).isClosed, ?_⟩
    ext w
    simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_compl_iff]
    constructor
    · rintro ⟨⟨hwK, hn⟩, hw⟩
      by_contra hne
      exact hn ⟨⟨hw, interior_subset hwK⟩, hne⟩
    · rintro rfl
      exact ⟨⟨mem_interior_iff_mem_nhds.2 hKy, fun h => h.2 rfl⟩, hy⟩
  · obtain ⟨z, hz⟩ := baseMk_surjective (constructedCoarseCoordinate.symm 2)
    refine ⟨z, (regular_iff_coordinate z).2 ?_⟩
    have : nativeCoarseCoordinate z = 2 := by
      rw [← constructedCoarseCoordinate_mk, hz, Homeomorph.apply_symm_apply]
    rw [this]
    norm_num

/-- The universal cover of the regular quotient, as the space of homotopy classes of paths from `b`. -/
abbrev UniversalRegular (b : regularBase) := RiemannSurface.PathCover b
/-- The topology of the universal cover of the regular quotient. -/
instance universalRegularTopology (b : regularBase) : TopologicalSpace (UniversalRegular b) :=
  RiemannSurface.pathCoverTopology b
/-- The holomorphic atlas of the universal cover of the regular quotient, lifted from the quotient. -/
def universalRegularAtlas (b : regularBase) : Atlas ℂ (UniversalRegular b) :=
  letI := regularBaseAtlas.charts
  letI := regularBaseAtlas.manifold
  RiemannSurface.pathCoverAtlas b
/-- The covering map from the universal cover of the regular quotient to the regular locus, sending
the base point to `z`. -/
def regularIntermediate (z : regularLocus) : UniversalRegular (regularMk z) → regularLocus :=
  RiemannSurface.intermediateMap regularMk isQuotientCoveringMap_regularMk.isCoveringMap (regularMk z) z rfl
/-- The endpoint homomorphism from the fundamental group of the regular quotient at the image of `z`
to `Γ`: the deck element carrying `z` to the endpoint of the lift from `z`. -/
def regularEndpoint (z : regularLocus) : RiemannSurface.TraversalGroup (regularMk z) →* Γ :=
  RiemannSurface.endpointHom regularMk isQuotientCoveringMap_regularMk (regularMk z) z rfl


private theorem regularLocus_pathConnected : PathConnectedSpace regularLocus :=
  isPathConnected_iff_pathConnectedSpace.mp isPathConnected_regularLocus

private theorem regularBase_connected : ConnectedSpace regularBase := by
  have _ := regularLocus_pathConnected
  exact isQuotientCoveringMap_regularMk.surjective.connectedSpace continuous_regularMk

private theorem regularLocus_not_simplyConnected (z : regularLocus) :
    ¬ SimplyConnectedSpace regularLocus := by
  intro h
  have _ := regularLocus_pathConnected
  obtain ⟨hsurj, -, hker⟩ := RiemannSurface.endpoint_exact regularMk
    isQuotientCoveringMap_regularMk (regularMk z) z rfl
  have hinj : Function.Injective (regularEndpoint z) := by
    apply (regularEndpoint z).ker_eq_bot_iff.mp
    apply le_antisymm ?_ bot_le
    intro α hα
    obtain ⟨β, hβ⟩ := (hker α).mp hα
    have hb : β = 1 := Subsingleton.elim _ _
    rw [hb, map_one] at hβ
    exact (show α = 1 by apply MulOpposite.unop_injective; exact hβ.symm)
  obtain ⟨mark, -⟩ := RiemannSurface.pair_of_pants_marking (regularCoarseCoordinate (regularMk z))
  let e : FreeGroup (Fin 2) ≃* RiemannSurface.TraversalGroup (regularMk z) :=
    mark.trans (MulEquiv.op (FundamentalGroup.mulEquivOfHomeomorph regularCoarseCoordinate rfl)).symm
  obtain ⟨t, ht⟩ := hsurj.comp e.surjective a₁
  change regularEndpoint z (e t) = a₁ at ht
  have hpow : t ^ 3 = 1 := by
    apply e.injective
    apply hinj
    rw [map_pow, map_one, map_pow, ht, a₁_pow_three, map_one]
  have ht1 : t = 1 := (pow_eq_one_iff_left (by decide : (3 : ℕ) ≠ 0)).mp hpow
  have ha : a₁ = 1 := by simpa [ht1] using ht.symm
  have ho := nativeTriangle_orders.1
  rw [ha, orderOf_one] at ho
  norm_num at ho

/-- The universal cover of the regular quotient, the intermediate cover by the regular locus and the
quotient map form a commuting triangle of covering maps; the universal cover is simply connected,
the regular locus is not, and the intermediate map is holomorphic and the unique based lift. -/
theorem three_covers (z : regularLocus) :
    IsQuotientCoveringMap regularMk Γ ∧
    SimplyConnectedSpace (UniversalRegular (regularMk z)) ∧
    ¬ SimplyConnectedSpace regularLocus ∧
    IsCoveringMap (RiemannSurface.pathCoverProjection (regularMk z)) ∧
    IsCoveringMap (regularIntermediate z) ∧
    Hol (universalRegularAtlas (regularMk z)).charts regularLocusAtlas.charts (regularIntermediate z) ∧
    regularMk ∘ regularIntermediate z = RiemannSurface.pathCoverProjection (regularMk z) ∧
    regularIntermediate z (RiemannSurface.pathCoverBase (regularMk z)) = z ∧
    (∀ f : UniversalRegular (regularMk z) → regularLocus, Continuous f →
      regularMk ∘ f = RiemannSurface.pathCoverProjection (regularMk z) →
      f (RiemannSurface.pathCoverBase (regularMk z)) = z → f = regularIntermediate z) := by
  have _ := regularLocus_pathConnected
  have _ := regularBase_connected
  let _ := regularLocusAtlas.charts
  have _ := regularLocusAtlas.manifold
  let _ := regularBaseAtlas.charts
  have _ := regularBaseAtlas.manifold
  have hU := RiemannSurface.universal_path_cover (regularMk z)
  have hloc : ∀ x : regularLocus, ∃ e : OpenPartialHomeomorph regularLocus regularBase,
      x ∈ e.source ∧ (∀ y ∈ e.source, e y = regularMk y) ∧
      ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) 1 e e.source ∧ ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) 1 e.symm e.target :=
    fun x => RiemannSurface.holomorphic_cover_localInverse regularLocusAtlas regularBaseAtlas regularMk
      isQuotientCoveringMap_regularMk.isCoveringMap regular_atlas_compatibility.2.2.1 x
  have hI := RiemannSurface.intermediate_cover regularMk isQuotientCoveringMap_regularMk.isCoveringMap hloc
    (regularMk z) z rfl
  exact ⟨isQuotientCoveringMap_regularMk, hU.2.2.1, regularLocus_not_simplyConnected z, hU.1, hI.2.2.2.1, hI.2.2.2.2.1, hI.1,
    hI.2.1, hI.2.2.2.2.2⟩

/-- The native triple pulled back to the universal cover of the regular quotient. -/
def pulledNativeTriple (c : ℂ) (z : regularLocus) (x : UniversalRegular (regularMk z)) : ℂ × ℂ × ℂ :=
  nativeTriple c (regularIntermediate z x).val

/-- The pulled-back native triple is holomorphic, lies in the lower region, is equivariant for the
endpoint homomorphism, and its native period map is the matrix of the constructed quotient frame. -/
theorem marked_period_pullback (c : ℂ) (hc : AdmissibleConstant c) (z : regularLocus) :
    Hol (universalRegularAtlas (regularMk z)).charts complexCharts (fun x => (pulledNativeTriple c z x).1) ∧
    Hol (universalRegularAtlas (regularMk z)).charts complexCharts (fun x => (pulledNativeTriple c z x).2.1) ∧
    Hol (universalRegularAtlas (regularMk z)).charts complexCharts (fun x => (pulledNativeTriple c z x).2.2) ∧
    (∀ x, pulledNativeTriple c z x ∈ lowerRegion) ∧
    (∀ a x, regularIntermediate z (RiemannSurface.prepend (regularMk z) a x) = regularEndpoint z a • regularIntermediate z x) ∧
    (∀ x, (constructedQuotientFrame c hc).matrix (regularIntermediate z x).val =
      nativePeriodMap (pulledNativeTriple c z x).1 (pulledNativeTriple c z x).2.1 (pulledNativeTriple c z x).2.2) := by
  have hI := (three_covers z).2.2.2.2.2.1
  have hv := regular_atlas_compatibility.1
  obtain ⟨ht, hu, hw, -⟩ := nativeTriple_spec c hc
  have hcomp : Hol (universalRegularAtlas (regularMk z)).charts baseAtlas.charts
      (fun x => (regularIntermediate z x).val) := holComp _ _ _ hv hI
  refine ⟨holComp _ _ _ (g := scalarLift) ht hcomp, holComp _ _ _ (g := firstAffineFunction) hu hcomp,
    holComp _ _ _ (g := shiftedSecond c) hw hcomp,
    fun x => ⟨scalarLift_spec.2.1 _, (admissibleConstant_iff c).1 hc _⟩, fun a x => ?_, fun x => rfl⟩
  exact RiemannSurface.intermediate_equivariance regularMk isQuotientCoveringMap_regularMk
      (regularMk z) z rfl a x

private theorem native_centeredChart_apply (p z : UpperHalfPlane) :
    centeredChart baseAtlas p z = (z : ℂ) - (p : ℂ) := rfl

private theorem native_rotation_character (g : Γ) (p : UpperHalfPlane)
    (hg : g • p = p) (F : ℂ → ℂ) (hF : ∀ z : UpperHalfPlane, ((g • z : UpperHalfPlane) : ℂ) = F z)
    (c : RotationChart (G := Γ) baseAtlas p (centeredChart baseAtlas p)) :
    (c.character ⟨g, MulAction.mem_stabilizer_iff.mpr hg⟩ : ℂ) = deriv F p := by
  rw [c.character_deriv]
  have hspec := centeredChart_spec baseAtlas p
  have h0 : (0 : ℂ) ∈ (centeredChart baseAtlas p).target :=
    hspec.2.1 ▸ (centeredChart baseAtlas p).map_source hspec.1
  have he : (fun w => centeredChart baseAtlas p (g • (centeredChart baseAtlas p).symm w))
      =ᶠ[𝓝 (0 : ℂ)] (fun w => F (w + p) - p) := by
    filter_upwards [(centeredChart baseAtlas p).open_target.mem_nhds h0] with w hw
    rw [native_centeredChart_apply, hF]
    have hi := (centeredChart baseAtlas p).right_inv hw
    rw [native_centeredChart_apply] at hi
    have hi' : ((centeredChart baseAtlas p).symm w : ℂ) = w + p := by linear_combination hi
    rw [hi']
  rw [he.deriv_eq, deriv_sub_const, deriv_comp_add_const, zero_add]

private theorem regular_coordinate_deck (z : regularLocus)
    (γ : FundamentalGroup regularBase (regularMk z)) :
    (isQuotientCoveringMap_regularMk.homeomorph_comp regularCoarseCoordinate).fundamentalGroupToMulOpposite
      (⟨z, rfl⟩ : (regularCoarseCoordinate ∘ regularMk) ⁻¹' {regularCoarseCoordinate (regularMk z)})
      (FundamentalGroup.map ⟨regularCoarseCoordinate, regularCoarseCoordinate.continuous⟩ (regularMk z) γ) =
      isQuotientCoveringMap_regularMk.fundamentalGroupToMulOpposite ⟨z, rfl⟩ γ := by
  let hp := isQuotientCoveringMap_regularMk
  let h := regularCoarseCoordinate
  let hP := hp.homeomorph_comp h
  rw [hP.fundamentalGroupToMulOpposite_apply_eq_Iff, hp.unop_fundamentalGroupToMulOpposite_smul]
  induction γ using Path.Homotopic.Quotient.ind with | mk γ₀ => ?_
  have hL : hP.isCoveringMap.liftPath ((γ₀.map h.continuous : Path (h (regularMk z)) (h (regularMk z))) :
      C(unitInterval, RiemannSurface.TwicePuncturedPlane)) z (by simp) =
      hp.isCoveringMap.liftPath γ₀ z (by simp) := by
    symm
    refine (hP.isCoveringMap.eq_liftPath_iff' _).2 ⟨funext fun t => ?_, ?_⟩
    · change h (regularMk (hp.isCoveringMap.liftPath γ₀ z _ t)) = h (γ₀ t)
      rw [← Function.comp_apply (f := regularMk), hp.isCoveringMap.liftPath_lifts]
      rfl
    · exact hp.isCoveringMap.liftPath_zero _ _ _
  change hp.isCoveringMap.liftPath γ₀ z _ 1 = hP.isCoveringMap.liftPath _ z _ 1
  rw [hL]

private theorem regular_endpoint_coordinate (z : regularLocus)
    (α : RiemannSurface.TraversalGroup (regularMk z)) :
    RiemannSurface.endpointHom (regularCoarseCoordinate ∘ regularMk)
      (isQuotientCoveringMap_regularMk.homeomorph_comp regularCoarseCoordinate)
      (regularCoarseCoordinate (regularMk z)) z rfl
      (RiemannSurface.traversalMap ⟨regularCoarseCoordinate, regularCoarseCoordinate.continuous⟩
        (regularMk z) α) = regularEndpoint z α := by
  rw [RiemannSurface.endpointHom_apply, RiemannSurface.traversalMap_apply]
  exact congrArg MulOpposite.unop (regular_coordinate_deck z α.unop)

private abbrev nativeFreeOpen : TopologicalSpace.Opens UpperHalfPlane := ⟨regularLocus, isOpen_regularLocus⟩

private theorem native_generator_endpoint
    (g : Γ) (p : UpperHalfPlane) (hg : g • p = p)
    (n : ℕ) (hn : 2 ≤ n) (hcard : Nat.card (MulAction.stabilizer Γ p) = n)
    (F : ℂ → ℂ) (hF : ∀ z : UpperHalfPlane, ((g • z : UpperHalfPlane) : ℂ) = F z)
    (hd : deriv F p = Complex.exp (2 * Real.pi * Complex.I / n))
    (v : ℂ) (hv : v = 0 ∨ v = 1) (hp : nativeCoarseCoordinate p = v)
    (z : regularLocus) (α : RiemannSurface.TraversalGroup (regularMk z))
    (hα : RiemannSurface.IsPositiveMeridian (regularCoarseCoordinate (regularMk z)) v
      (RiemannSurface.traversalMap ⟨regularCoarseCoordinate, regularCoarseCoordinate.continuous⟩ (regularMk z) α)) :
    ∃ w : Γ, regularEndpoint z α = w * g * w⁻¹ := by
  have := native_surface_supplier.1
  have := native_surface_supplier.2.1
  let : MulAction Γ nativeFreeOpen := inferInstanceAs (MulAction Γ regularLocus)
  obtain ⟨hsource, hcenter, hhol, hinvhol⟩ := centeredChart_spec baseAtlas p
  obtain ⟨c, hinj, horder, -⟩ := RiemannSurface.effective_rotation baseAtlas gamma_holomorphic p
    (centeredChart baseAtlas p) hsource hcenter hhol hinvhol
  have hc : c.order = n := horder.trans hcard
  have hcharacter : (c.character ⟨g, MulAction.mem_stabilizer_iff.mpr hg⟩ : ℂ) = Complex.exp (2 * Real.pi * Complex.I / c.order) := by
    rw [native_rotation_character g p hg F hF c, hd, hc]
  have hfull : Hol baseAtlas.charts complexCharts (fun x : UpperHalfPlane =>
      constructedCoarseCoordinate (Quotient.mk _ x)) := by
    change Hol baseAtlas.charts complexCharts (fun x => constructedCoarseCoordinate (baseMk x))
    simpa only [constructedCoarseCoordinate_mk] using nativeCoarseCoordinate_holomorphic
  obtain ⟨w, hw⟩ := RiemannSurface.positive_meridian_endpoint_conjugate baseAtlas nativeFreeOpen
    (fun _ _ => rfl) (fun _ => Iff.rfl) (regularCoarseCoordinate ∘ regularMk)
    (isQuotientCoveringMap_regularMk.homeomorph_comp regularCoarseCoordinate)
    constructedCoarseCoordinate (fun x => by
      change (regularCoarseCoordinate (regularMk x)).val = constructedCoarseCoordinate (baseMk x.val)
      rw [regularCoarseCoordinate_apply, constructedCoarseCoordinate_mk])
    hfull p (centeredChart baseAtlas p) c hinj (by omega) ⟨g, MulAction.mem_stabilizer_iff.mpr hg⟩ hcharacter v hv
    (by change constructedCoarseCoordinate (baseMk p) = v; rw [constructedCoarseCoordinate_mk, hp])
    z (RiemannSurface.traversalMap ⟨regularCoarseCoordinate, regularCoarseCoordinate.continuous⟩ (regularMk z) α) hα
  refine ⟨w, ?_⟩
  exact (regular_endpoint_coordinate z α).symm.trans hw

/-- Positive finite regular meridians have the native generator conjugacy classes. -/
theorem positive_regular_meridian_endpoints (z : regularLocus)
    (α : RiemannSurface.TraversalGroup (regularMk z)) :
    (RiemannSurface.IsPositiveMeridian (regularCoarseCoordinate (regularMk z)) 0
      (RiemannSurface.traversalMap ⟨regularCoarseCoordinate,regularCoarseCoordinate.continuous⟩
        (regularMk z) α) → ∃ w : Γ, regularEndpoint z α = w * a₁ * w⁻¹) ∧
    (RiemannSurface.IsPositiveMeridian (regularCoarseCoordinate (regularMk z)) 1
      (RiemannSurface.traversalMap ⟨regularCoarseCoordinate,regularCoarseCoordinate.continuous⟩
        (regularMk z) α) → ∃ w : Γ, regularEndpoint z α = w * a₂ * w⁻¹) := by
  constructor
  · exact native_generator_endpoint a₁ nativeFirstPoint native_fixed_point_characters.1 3 (by decide)
      (by rw [nativeTriangle_first_stabilizer, Nat.card_zpowers, nativeTriangle_orders.1])
      nativeFirstMobius (fun z => (native_generator_formulas z).1) nativeFirstMobius_deriv
      0 (Or.inl rfl) nativeCoarseCoordinate_values.1 z α
  · apply native_generator_endpoint a₂ nativeSecondPoint native_fixed_point_characters.2.1 4 (by decide)
      (by rw [nativeTriangle_second_stabilizer, Nat.card_zpowers, nativeTriangle_orders.2])
      nativeSecondMobius (fun z => (native_generator_formulas z).2.1) ?_
      1 (Or.inr rfl) nativeCoarseCoordinate_values.2 z α
    rw [nativeSecondMobius_deriv]
    have he : (2 * Real.pi * Complex.I / 4 : ℂ) = Real.pi / 2 * Complex.I := by ring
    norm_num only [Nat.cast_ofNat]
    rw [he, Complex.exp_pi_div_two_mul_I]

private def coordinateTraversal (z : regularLocus) :
    RiemannSurface.TraversalGroup (regularMk z) ≃*
      RiemannSurface.TraversalGroup (regularCoarseCoordinate (regularMk z)) :=
  MulEquiv.op (FundamentalGroup.mulEquivOfHomeomorph regularCoarseCoordinate rfl)

private theorem coordinateTraversal_apply (z : regularLocus)
    (α : RiemannSurface.TraversalGroup (regularMk z)) :
    coordinateTraversal z α = RiemannSurface.traversalMap
      ⟨regularCoarseCoordinate,regularCoarseCoordinate.continuous⟩ (regularMk z) α := by
  apply MulOpposite.unop_injective
  rw [RiemannSurface.traversalMap_apply]
  change FundamentalGroup.mulEquivOfHomeomorph regularCoarseCoordinate rfl α.unop = _
  rw [FundamentalGroup.mulEquivOfHomeomorph_apply, FundamentalGroup.mapOfEq_apply]
  exact Path.Homotopic.Quotient.cast_rfl_rfl _

private theorem endpoint_common_conjugator (z : regularLocus)
    (e : FreeGroup (Fin 2) ≃* RiemannSurface.TraversalGroup (regularMk z))
    (g h : Γ)
    (hx : regularEndpoint z (e (FreeGroup.of 0)) = g * a₁ * g⁻¹)
    (hy : regularEndpoint z (e (FreeGroup.of 1)) = h * a₂ * h⁻¹) :
    ∃ w : Γ,
      regularEndpoint z (e (FreeGroup.of 0)) = w * a₁ * w⁻¹ ∧
      regularEndpoint z (e (FreeGroup.of 1)) = w * a₂ * w⁻¹ := by
  have := regularLocus_pathConnected
  have hν := (RiemannSurface.endpoint_exact regularMk isQuotientCoveringMap_regularMk (regularMk z) z rfl).1
  let t := g⁻¹ * h
  let φ := ((MulAut.conj (g⁻¹)).toMonoidHom.comp (regularEndpoint z)).comp e.toMonoidHom
  have hφ0 : φ (FreeGroup.of 0) = a₁ := by
    change g⁻¹ * regularEndpoint z (e (FreeGroup.of 0)) * (g⁻¹)⁻¹ = a₁
    rw [hx]
    group
  have hφ1 : φ (FreeGroup.of 1) = t * a₂ * t⁻¹ := by
    change g⁻¹ * regularEndpoint z (e (FreeGroup.of 1)) * (g⁻¹)⁻¹ = _
    rw [hy]
    dsimp [t]
    group
  let K := Subgroup.closure
    (Set.range (Monoid.Coprod.inl : Multiplicative (ZMod 3) →* Γ) ∪
     Set.range (fun b : Multiplicative (ZMod 4) => t * Monoid.Coprod.inr b * t⁻¹))
  have hm (x : FreeGroup (Fin 2)) : φ x ∈ K := by
    induction x using FreeGroup.induction_on with
    | C1 => simp
    | of i =>
      fin_cases i
      · change φ (FreeGroup.of 0) ∈ K
        rw [hφ0]
        exact Subgroup.subset_closure (Or.inl ⟨Multiplicative.ofAdd 1, rfl⟩)
      · change φ (FreeGroup.of 1) ∈ K
        rw [hφ1]
        exact Subgroup.subset_closure (Or.inr ⟨Multiplicative.ofAdd 1, rfl⟩)
    | inv_of i hi => rw [map_inv]; exact K.inv_mem hi
    | mul x y hx hy => rw [map_mul]; exact K.mul_mem hx hy
  have hK : K = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨x, hx⟩ := (MulAut.conj (g⁻¹)).surjective.comp (hν.comp e.surjective) y
    change φ x = y at hx
    rw [← hx]
    exact hm x
  have : Fact (1 < (4 : ℕ)) := ⟨by decide⟩
  obtain ⟨a, b, hab⟩ := (Monoid.Coprod.conjugate_factors_generate_iff t).mp hK
  have ha : Monoid.Coprod.inl a * a₁ * (Monoid.Coprod.inl a)⁻¹ = a₁ := by
    unfold a₁
    rw [← map_inv, ← map_mul, ← map_mul]
    congr 1
    simp
  have hb : Monoid.Coprod.inr b * a₂ * (Monoid.Coprod.inr b)⁻¹ = a₂ := by
    unfold a₂
    rw [← map_inv, ← map_mul, ← map_mul]
    congr 1
    simp
  have hh : h = g * (Monoid.Coprod.inl a * Monoid.Coprod.inr b) := by
    rw [← hab]
    dsimp [t]
    group
  refine ⟨g * Monoid.Coprod.inl a, ?_, ?_⟩
  · rw [hx]
    calc
      g * a₁ * g⁻¹ = g * (Monoid.Coprod.inl a * a₁ * (Monoid.Coprod.inl a)⁻¹) * g⁻¹ := by rw [ha]
      _ = _ := by group
  · rw [hy, hh]
    calc
      _ = (g * Monoid.Coprod.inl a) * (Monoid.Coprod.inr b * a₂ * (Monoid.Coprod.inr b)⁻¹) *
          (g * Monoid.Coprod.inl a)⁻¹ := by group
      _ = _ := by rw [hb]

/-- A free marking by positive regular meridians with the specified native endpoints. -/
theorem marked_regular_meridians (z : regularLocus) :
    ∃ mark : FreeGroup (Fin 2) ≃* RiemannSurface.TraversalGroup (regularMk z),
      regularEndpoint z (mark (FreeGroup.of 0)) = a₁ ∧
      regularEndpoint z (mark (FreeGroup.of 1)) = a₂ ∧
      regularEndpoint z ((mark (FreeGroup.of 0)*mark (FreeGroup.of 1))⁻¹) = a₀ ∧
      RiemannSurface.IsPositiveMeridian (regularCoarseCoordinate (regularMk z)) 0
        (RiemannSurface.traversalMap ⟨regularCoarseCoordinate,regularCoarseCoordinate.continuous⟩ (regularMk z) (mark (FreeGroup.of 0))) ∧
      RiemannSurface.IsPositiveMeridian (regularCoarseCoordinate (regularMk z)) 1
        (RiemannSurface.traversalMap ⟨regularCoarseCoordinate,regularCoarseCoordinate.continuous⟩ (regularMk z) (mark (FreeGroup.of 1))) ∧
      RiemannSurface.IsPositiveInfinityMeridian (regularCoarseCoordinate (regularMk z))
        (RiemannSurface.traversalMap ⟨regularCoarseCoordinate,regularCoarseCoordinate.continuous⟩ (regularMk z)
          ((mark (FreeGroup.of 0)*mark (FreeGroup.of 1))⁻¹)) := by
  obtain ⟨mark₀, hp0, hp1, hpInf⟩ := RiemannSurface.pair_of_pants_marking (regularCoarseCoordinate (regularMk z))
  let e := mark₀.trans (coordinateTraversal z).symm
  have he (t : FreeGroup (Fin 2)) :
      RiemannSurface.traversalMap ⟨regularCoarseCoordinate, regularCoarseCoordinate.continuous⟩
        (regularMk z) (e t) = mark₀ t := by
    rw [← coordinateTraversal_apply]
    exact (coordinateTraversal z).apply_symm_apply _
  have hp0' : RiemannSurface.IsPositiveMeridian (regularCoarseCoordinate (regularMk z)) 0
      (RiemannSurface.traversalMap ⟨regularCoarseCoordinate, regularCoarseCoordinate.continuous⟩
        (regularMk z) (e (FreeGroup.of 0))) := by rw [he]; exact hp0
  have hp1' : RiemannSurface.IsPositiveMeridian (regularCoarseCoordinate (regularMk z)) 1
      (RiemannSurface.traversalMap ⟨regularCoarseCoordinate, regularCoarseCoordinate.continuous⟩
        (regularMk z) (e (FreeGroup.of 1))) := by rw [he]; exact hp1
  obtain ⟨g, hg⟩ := (positive_regular_meridian_endpoints z (e (FreeGroup.of 0))).1 hp0'
  obtain ⟨h, hh⟩ := (positive_regular_meridian_endpoints z (e (FreeGroup.of 1))).2 hp1'
  obtain ⟨w, hw0, hw1⟩ := endpoint_common_conjugator z e g h hg hh
  have := regularLocus_pathConnected
  obtain ⟨δ, hδ⟩ := (RiemannSurface.endpoint_exact regularMk isQuotientCoveringMap_regularMk
    (regularMk z) z rfl).1 (w⁻¹)
  change regularEndpoint z δ = w⁻¹ at hδ
  let mark := e.trans (MulAut.conj δ)
  have hm (t : FreeGroup (Fin 2)) : mark t = δ * e t * δ⁻¹ := rfl
  have h0 : regularEndpoint z (mark (FreeGroup.of 0)) = a₁ := by
    rw [hm, map_mul, map_mul, map_inv, hw0, hδ]
    group
  have h1 : regularEndpoint z (mark (FreeGroup.of 1)) = a₂ := by
    rw [hm, map_mul, map_mul, map_inv, hw1, hδ]
    group
  refine ⟨mark, h0, h1, ?_, ?_, ?_, ?_⟩
  · rw [map_inv, map_mul, h0, h1]
    rfl
  · rw [hm, map_mul, map_mul, map_inv]
    exact RiemannSurface.isPositiveMeridian_conjugate _ _ _ _ hp0'
  · rw [hm, map_mul, map_mul, map_inv]
    exact RiemannSurface.isPositiveMeridian_conjugate _ _ _ _ hp1'
  · have hmInf : (mark (FreeGroup.of 0) * mark (FreeGroup.of 1))⁻¹ =
        δ * (e (FreeGroup.of 0) * e (FreeGroup.of 1))⁻¹ * δ⁻¹ := by rw [hm, hm]; group
    simp only [hmInf, map_mul, map_inv]
    apply RiemannSurface.isPositiveInfinityMeridian_conjugate
    simpa only [map_inv, map_mul, he] using hpInf

end Center.Native.PeriodConvention
end
