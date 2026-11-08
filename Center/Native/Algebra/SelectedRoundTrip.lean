/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Algebra.MarkedExtension
import Center.Native.Algebra.SquareZeroQuotient
import Center.Native.Algebra.NoetherComplement.Nilpotents
import Center.Native.Complex.GraphAlgebra
import Center.Native.Algebra.ExteriorForm
import Center.Native.Algebra.SmoothFillingGauge
import Center.Native.Algebra.NoetherComplement.Coherence
import Center.Native.Complex.Nondegeneracy
import Center.Native.Complex.MarkedPeriods
import Center.Native.Complex.CuspReceipt
import Center.Native.Complex.PeriodOpenCenter
import Center.Native.Complex.PeriodPlane
import Center.Native.Algebra.PeriodConvention
import Center.Native.Complex.FilledCuspBoundary
import Center.Native.Complex.MarkedAttachment
import Center.Native.Complex.FiniteFillings
import Center.Native.Complex.NativeRealization

/-!
# The selected native round trip

The four selected certificates of the native center — the Noether complement `W₄`, the marked
fillings `W₅`, the fixed-datum period variation `W₆` and the complex `(3,4,∞)` realization `W₇` —
are sets of classes of identified presentations of one retained construction. Each is in bijection
with the admissible parameter set `𝒜 = {c : Im c > -d_min}`, and the six interpretation maps
between adjacent certificates are defined through these bijections.

* The integral context: `Q_Λ = -6 Q₀⁻¹` over `ℚ`, and the canonical splitting `s = v₁` with its
  native coordinates `η_{a₁} = 0`, `η_{a₂} = (0,2,0,-1)`, `k₂ = (0,-1,-1,0)`.
-/

noncomputable section
universe u v w z
open Set Function Topology Manifold
open scoped ContDiff Matrix
set_option autoImplicit false

namespace Center.Native.Algebra.SelectedRoundTrip
open _root_.Center.Native _root_.Center.Native.Algebra _root_.Center.Native.Complex
open _root_.Center.Native.Complex.FixedCarrier _root_.ComplexGeometry

/-- The two retained alternating forms are related by `Q_Λ = -6 Q₀⁻¹` after extension of scalars
to `ℚ`; both forms are integral. -/
theorem rationalFormInverse :
    nativeQLambda.map (Int.castRingHom ℚ) =
      (-(6 : ℚ)) • (nativeQ0.map (Int.castRingHom ℚ))⁻¹ := by
  have hinv : (nativeQ0.map (Int.castRingHom ℚ))⁻¹ =
      !![0, 0, 0, -1; 0, 0, -1/6, 0; 0, 1/6, 0, 0; 1, 0, 0, 0] := by
    apply Matrix.inv_eq_right_inv
    rw [nativeQ0_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_succ]
  rw [hinv]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [nativeQLambda]

/-- The canonical splitting `s = v₁` of the native marked extension: the first finite vector has
zero kernel part and zero cocycle, the second cocycle is `η_{a₂} = (0,2,0,-1)`, the kernel part of
the second finite vector is `k₂ = (0,-1,-1,0)`, and the transition from the displayed section `e_γ`
is `t = v₁ - e_γ = (0,2,-4,0)`. -/
theorem canonicalNativeCoordinates :
    let P := nativePresentation v₁ γ_v₁
    P.mark 0 = 0 ∧ P.eta a₁ = 0 ∧
    ((P.eta a₂ : LinearMap.ker γ) : Λ) = ![0,2,0,-1] ∧
    ((P.mark 1 : LinearMap.ker γ) : Λ) = ![0,-1,-1,0] ∧
    v₁-eγ = ![0,2,-4,0] := by
  intro P
  obtain ⟨-, h0, h1, -, -⟩ := native_normalized_view
  have eS := MarkedLatticeExtension.extract_equations nativeExtension v₁ γ_v₁
  refine ⟨h0, h1, ?_, ?_, ?_⟩
  · have := eS.1 a₂
    change ((P.eta a₂ : LinearMap.ker γ) : Λ) = nativeAction a₂ v₁ - v₁ at this
    rw [this, nativeAction_apply, homologyRep_a₂, A₂gl_val]
    funext j
    fin_cases j <;> simp [A₂, v₁, ε]
  · have := eS.2.1 1
    change ((P.mark 1 : LinearMap.ker γ) : Λ) = v₂ - γ v₂ • v₁ at this
    rw [this, γ_v₂]
    funext j
    fin_cases j <;> simp [v₁, v₂, ε, ε']
  · funext j
    fin_cases j <;> simp [v₁, ε, eγ]

/-! ### The selected period datum -/

/-- The admissible parameters `𝒜 = {c : Im c > -d_min}`. -/
def Datum : Type := {c : ℂ // AdmissibleConstant c}

/-- The distinguished parameter `c_* = i(1 - d_min)`. -/
def nativeDatum : Datum := ⟨selectedParameter, selectedParameter_admissible⟩

/-- Every shifted second affine function `v_c = v₀ + c` solves the second affine problem. -/
theorem shiftedSecond_condition (d : Datum) : SecondAffineCondition (shiftedSecond d.val) := by
  refine (secondAffine_constant_freedom _).2 ⟨d.val, fun _ => rfl, fun c hc => ?_⟩
  have h := hc UpperHalfPlane.I
  simp only [shiftedSecond] at h
  exact (add_left_cancel h).symm

/-- The constructed equivariant period plane `L_c` of an admissible parameter. -/
def datumPeriod (d : Datum) : PeriodInput := constructedPeriodInput d.val d.property

/-- The open family atlas of an admissible parameter. -/
def datumOpenAtlas (d : Datum) : Atlas E₃ OpenCenter := constructedOpenAtlas d.val d.property

/-- The full marked cusp receipt of an admissible parameter. -/
def datumCuspReceipt (d : Datum) : NativeMarkedCuspReceipt d.val d.property :=
    nativeMarkedCuspReceipt d.val d.property

/-- The cusp correction recovers the parameter: `c = C_c(0)₂₁ + C_c(0)₁₂`. -/
theorem datumCuspCorrection_constant (d : Datum) :
    nativeCuspCorrection d.val 0 1 0 + nativeCuspCorrection d.val 0 0 1 = d.val := by
  simp [nativeCuspCorrection, (nativeCuspData d.val).normalized]

/-- The fixed base point `z_* = i` of the parameter cover. -/
def zStar : UpperHalfPlane := ⟨_root_.Complex.I, by simp⟩

/-- The parameter read from a normalized graph matrix at `z_*`: `Z₂₁(z_*) - v₀(z_*)`. -/
def recoveredParameter (Z : UpperHalfPlane → Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
    Z zStar 1 0 - secondAffineFunction zStar

/-- At every point the lower-left graph entry minus `v₀` is the parameter. -/
theorem parameterRecovery (d : Datum) (z : UpperHalfPlane) :
    graphMatrix (scalarLift z) (firstAffineFunction z) (shiftedSecond d.val z) 1 0 -
      secondAffineFunction z = d.val := by
  simp [graphMatrix, shiftedSecond]

/-- The native graph plane determines its lower-left graph entry: the vector `(1, 0, -6u, -v)`
lies in the kernel of `[Z(t,u,v), I]` and in no other kernel `[Z(t,u,v'), I]` with `v' ≠ v`. -/
private theorem graphPlane_second_eq {t u v v' : ℂ}
    (h : nativeGraphPlane t u v = nativeGraphPlane t u v') : v = v' := by
  have hx : ![1, 0, -(6 * u), -v] ∈ nativeGraphPlane t u v := by
    rw [nativeGraphPlane, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, nativePeriodMap_apply]
    funext i
    fin_cases i <;> simp [periodMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  rw [h, nativeGraphPlane, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    nativePeriodMap_apply] at hx
  have h1 := congrFun hx 1
  simp [periodMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h1
  linear_combination -h1

/-- Equal selected planes at one point have equal parameters. -/
theorem selectedPlane_injective (z : UpperHalfPlane) : Function.Injective
    (fun d : Datum => (datumPeriod d).periods.plane z) := by
  intro d d' h
  have h' : nativeGraphPlane (scalarLift z) (firstAffineFunction z) (shiftedSecond d.val z) =
      nativeGraphPlane (scalarLift z) (firstAffineFunction z) (shiftedSecond d'.val z) := by
    simpa only [datumPeriod, constructedPeriodInput_kernel] using h
  have hv := graphPlane_second_eq h'
  simp only [shiftedSecond, add_right_inj] at hv
  exact Subtype.ext hv

/-- An intrinsic presentation satisfying all normalized conditions with positive discriminant is
the selected plane of exactly one admissible parameter, recovered at `z_*`. -/
theorem intrinsicSelectedPlane (t u v : UpperHalfPlane → ℂ)
    (ht : ScalarLiftCondition t) (hu : FirstAffineCondition u) (hv : SecondAffineCondition v)
    (hpos : ∀ z, 0 < discriminant (t z) (u z) (v z)) :
    ∃! d : Datum, t = scalarLift ∧ u = firstAffineFunction ∧ v = shiftedSecond d.val ∧
      recoveredParameter (fun z => graphMatrix (t z) (u z) (v z)) = d.val ∧
      ∀ z, nativeGraphPlane (t z) (u z) (v z) = (datumPeriod d).periods.plane z := by
  have htt : t = scalarLift := scalarLift_exists_unique.unique ht scalarLift_spec
  have huu : u = firstAffineFunction := firstAffine_exists_unique.unique hu firstAffineFunction_spec
  obtain ⟨c, hc, -⟩ := (secondAffine_constant_freedom v).1 hv
  have hvv : v = shiftedSecond c := funext hc
  subst htt huu hvv
  have hadm : AdmissibleConstant c := (admissibleConstant_iff c).2 hpos
  refine ⟨⟨c, hadm⟩, ⟨rfl, rfl, rfl, ?_, fun z => ?_⟩, ?_⟩
  · simp [recoveredParameter, graphMatrix, shiftedSecond]
  · rfl
  · rintro d ⟨-, -, hd, -⟩
    have h := congrFun hd zStar
    simp only [shiftedSecond, add_right_inj] at h
    exact Subtype.ext h.symm

/-! ### The selected comparison and the analytic carrier -/

/-- The filled cusp comparison `𝒞_c` chosen in the analytic center construction. -/
def datumComparison (d : Datum) : CuspFilling.NativeFilledComparison d.val d.property :=
    initialComparison d.val d.property

/-- The chosen comparison has zero full boundary defect on its own annulus: `σ = (0,0)`. -/
theorem datumComparison_zeroDefect (d : Datum)
    (r : Set.Ioo (datumComparison d).annulus.inner (datumComparison d).annulus.outer) :
    nativeRealCoinvariantEquiv
      (translationClass nativeFullLattice nativePeripheralLinear nativePeripheralLattice
        (nativeBoundaryTranslation (datumComparison d).annulus d.property r)) = ![0,0] :=
  ((CuspFilling.native_filled_boundary_defect (datumComparison d)).2.1 r).2

/-- The analytic center data `D_c` chosen from the comparison `𝒞_c`. -/
def datumCenterData (d : Datum) : AnalyticCenterData :=
    constructedAnalyticCenterData d.val d.property

/-- The data `D_c` are the restriction of the retained comparison `𝒞_c`. -/
theorem datumCenterData_spec (d : Datum) :
    RestrictedComparisonSpec (datumComparison d) (datumCenterData d) :=
  comparisonAnalyticCenterData_spec (datumComparison d)

/-- The base equations of the analytic comparison: `p_D α = q_O` and `p_D β = q_N`. -/
theorem datumProjection_equations (d : Datum) :
    (datumCenterData d).centerProjection ∘ (datumCenterData d).alpha =
      (fun o => (baseProjection o : CompactBase)) ∧
    (datumCenterData d).centerProjection ∘ (datumCenterData d).beta =
      (datumCenterData d).projection :=
  (datumCenterData d).projection_equations

end Center.Native.Algebra.SelectedRoundTrip
