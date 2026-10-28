/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.GraphNormalization
import Lib.Geometry.Complex.PeriodPlane.SymplecticGraph
import Lib.LinearAlgebra.Complex.Realification
import Lib.LinearAlgebra.AffineSpace.Marking
import Lib.Topology.MappingTorus.PeripheralTransport
import Lib.Geometry.Complex.Surface.Covering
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
end Center.Native.PeriodConvention
end
