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
import Lib.Geometry.Manifold.ChartedSpace.Transport
import Lib.Geometry.Complex.Atlas
import Mathlib.Data.Setoid.Basic
import Lib.Logic.Equiv.NormalForm

/-!
# The selected native round trip

The four selected certificates of the native center — the Noether complement `W₄`, the marked
fillings `W₅`, the fixed-datum period variation `W₆` and the complex `(3,4,∞)` realization `W₇` —
are sets of classes of identified presentations of one retained construction. Each is in bijection
with the admissible parameter set `𝒜 = {c : Im c > -d_min}`, and the six interpretation maps
between adjacent certificates are defined through these bijections.

* The integral context: `Q_Λ = -6 Q₀⁻¹` over `ℚ` (`rationalFormInverse`), and the canonical
  splitting `s = v₁` with its native coordinates `η_{a₁} = 0`, `η_{a₂} = (0,2,0,-1)`,
  `k₂ = (0,-1,-1,0)` (`canonicalNativeCoordinates`).
* The selected datum: the admissible parameters `Datum`, the shifted second affine functions
  `v_c = v₀ + c`, the plane `L_c`, the open atlas and the full cusp receipt; the parameter is read
  from the normalized graph matrix at the fixed point `z_* = i` (`parameterRecovery`,
  `intrinsicSelectedPlane`), and the cusp correction recovers it as `C_c(0)₂₁ + C_c(0)₁₂`.
* The retained comparison `𝒞_c` with zero full boundary defect, the analytic center data `D_c` on
  the fixed closed carrier `X₀` and their base equations `p_D α = q_O`, `p_D β = q_N`.
* Identified presentations: carriers identified with `X₀` carry the pulled-back atlas; two
  presentations of the same parameter are compared by the unique biholomorphism commuting with the
  identifications (`presentation_comparison`).
* The class sets `Wᵢ^sel` (`Selected C i`), with equivalence characterized by equality of the
  parameter (`representativeEquivalent_iff`), and the normal forms `νᵢ : Wᵢ^sel ≃ 𝒜` with inverse
  `qᵢ` (`nu`, `q`).
* The six maps `f₄₅, f₅₄, f₅₆, f₆₅, f₆₇, f₇₆` through the normal form, their evaluation as
  reconstruction, extraction at `v₁`, period selection, forgetting, graph realization and kernel,
  and the round trip (`selected_round_trip`); every fibre of `νᵢ` is a singleton.
* Transport of the round trip along comparisons, comparisons into the same retained analytic
  certificate (`sameTarget_transition`), the forgetful map to the fixed-carrier analytic
  realization (`forgetSelected_canonical`), the upper-half-plane convention
  (`selected_round_trip_upper`) and admissibility of the integer shears `c ↦ c + z`.

The parameter is read in the fixed zero-residue frame. The bijections do not classify unmarked
analytic centers: distinct parameters are not asserted to give nonisomorphic spaces after the
marks are forgotten. The integer shears act on the parameter together with the finite residues;
`e^{2πic}` is invariant under them (`ComplexGeometry.exp_two_pi_I_add_int`) but determines neither
the residue frame nor an analytic comparison. The projection is the analytic projection `p_D`, not
the original smooth projection. Larger quotients — arbitrary analytic sources, arbitrary smooth
fillings beyond the annular translation attachments, forgotten comparison choices — need
recognition and comparison theorems which are not asserted here.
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

/-! ### Identified presentations of the retained diagram -/

/-- A fixed set-indexed family of admitted carriers, with a canonical carrier identified with the
closed native carrier `X₀`. -/
structure CarrierSystem : Type (u+1) where
    Index : Type u
    carrier : Index → Type
    topology : ∀ i, TopologicalSpace (carrier i)
    canonicalIndex : Index
    canonicalIdentification : @Homeomorph (carrier canonicalIndex) (closedCenter.Space 0)
      (topology canonicalIndex) inferInstance

attribute [instance] CarrierSystem.topology

/-- The carrier system consisting of `X₀` alone. -/
def nativeCarrierSystem : CarrierSystem.{0} :=
    { Index := PUnit
      carrier := fun _ => closedCenter.Space 0
      topology := fun _ => inferInstance
      canonicalIndex := PUnit.unit
      canonicalIdentification := Homeomorph.refl (closedCenter.Space 0) }

/-- An identified presentation of the retained diagram of a parameter: an admitted carrier with its
identification with `X₀`. -/
structure SelectedPresentation (C : CarrierSystem.{u}) : Type u where
    datum : Datum
    index : C.Index
    identification : C.carrier index ≃ₜ closedCenter.Space 0

set_option warn.classDefReducibility false in
/-- The analytic atlas `𝒥_c` pulled back along the identification. -/
def SelectedPresentation.charts {C : CarrierSystem.{u}} (p : SelectedPresentation C) :
    ChartedSpace E₃ (C.carrier p.index) :=
    letI := (datumCenterData p.datum).atlas
    ManifoldAtlasTransport.chartedSpace (H := E₃) p.identification.symm

/-- The open parameterization `α` transported to the presentation. -/
def SelectedPresentation.alpha {C : CarrierSystem.{u}} (p : SelectedPresentation C) :
    OpenCenter → C.carrier p.index := p.identification.symm ∘ (datumCenterData p.datum).alpha

/-- The cap parameterization `β` transported to the presentation. -/
def SelectedPresentation.beta {C : CarrierSystem.{u}} (p : SelectedPresentation C) :
    (datumCenterData p.datum).Cap → C.carrier p.index :=
    p.identification.symm ∘ (datumCenterData p.datum).beta

/-- The analytic projection `p_D` transported to the presentation. -/
def SelectedPresentation.projection {C : CarrierSystem.{u}} (p : SelectedPresentation C) :
    C.carrier p.index → CompactBase := (datumCenterData p.datum).centerProjection ∘ p.identification

/-- Two presentations are equivalent when they have the same parameter and a comparison
commuting with their identifications. -/
def PresentationEquivalent {C : CarrierSystem.{u}} (p q : SelectedPresentation C) : Prop :=
    p.datum = q.datum ∧ ∃ h : C.carrier p.index ≃ₜ C.carrier q.index,
      ∀ x, q.identification (h x) = p.identification x

/-- Presentations are equivalent exactly when they have the same parameter: the comparison is
`ε_q⁻¹ ε_p`. -/
theorem presentationEquivalent_iff {C : CarrierSystem.{u}} (p q : SelectedPresentation C) :
    PresentationEquivalent p q ↔ p.datum = q.datum :=
  ⟨fun h => h.1, fun hd => ⟨hd, p.identification.trans q.identification.symm,
    fun x => by rw [Homeomorph.trans_apply, Homeomorph.apply_symm_apply]⟩⟩

/-- A homeomorphism onto a complex manifold is a biholomorphism for the pulled-back atlas. -/
private theorem transport_diffeo {X : Type z} {P : Type v} [TopologicalSpace X]
    [TopologicalSpace P] (A : ChartedSpace E₃ X) (hA : letI := A; IsManifold 𝓘(ℂ,E₃) 1 X)
    (ep : P ≃ₜ X) :
    letI := A
    letI := ManifoldAtlasTransport.chartedSpace (H := E₃) ep.symm
    ∃ h : Diffeomorph 𝓘(ℂ,E₃) 𝓘(ℂ,E₃) P X 1, h.toHomeomorph = ep := by
  let _ : ChartedSpace E₃ X := A
  let _ : ChartedSpace E₃ P := ManifoldAtlasTransport.chartedSpace (H := E₃) ep.symm
  obtain ⟨e, he⟩ := ComplexManifold.transport_biholomorph (E := E₃) ep.symm
  have h₁ : ∀ y, e y = ep.symm y := fun y => congrArg (fun φ => φ y) he
  refine ⟨e.symm, ?_⟩
  ext x
  rw [Diffeomorph.coe_toHomeomorph, ← ep.symm_apply_apply x, ← h₁, e.symm_apply_apply, h₁,
    ep.symm_apply_apply]

/-- Two pullbacks of one complex atlas along homeomorphisms are biholomorphic by the composite
homeomorphism. -/
private theorem transport_comparison {X : Type z} {P : Type v} {Q : Type w} [TopologicalSpace X]
    [TopologicalSpace P] [TopologicalSpace Q] (A : ChartedSpace E₃ X)
    (hA : letI := A; IsManifold 𝓘(ℂ,E₃) 1 X) (ep : P ≃ₜ X) (eq : Q ≃ₜ X) :
    letI := A
    letI := ManifoldAtlasTransport.chartedSpace (H := E₃) ep.symm
    letI := ManifoldAtlasTransport.chartedSpace (H := E₃) eq.symm
    ∃ h : Diffeomorph 𝓘(ℂ,E₃) 𝓘(ℂ,E₃) P Q 1, h.toHomeomorph = ep.trans eq.symm := by
  let _ : ChartedSpace E₃ X := A
  let _ : ChartedSpace E₃ P := ManifoldAtlasTransport.chartedSpace (H := E₃) ep.symm
  let _ : ChartedSpace E₃ Q := ManifoldAtlasTransport.chartedSpace (H := E₃) eq.symm
  obtain ⟨e₁, he₁⟩ := transport_diffeo A hA ep
  obtain ⟨e₂, he₂⟩ := transport_diffeo A hA eq
  have h₁ : ∀ y, e₁ y = ep y := fun y => congrArg (fun φ => φ y) he₁
  have h₂ : ∀ y, e₂ y = eq y := fun y => congrArg (fun φ => φ y) he₂
  have h₂' : ∀ x, e₂.symm x = eq.symm x := fun x => by
    rw [← eq.apply_symm_apply x, ← h₂, e₂.symm_apply_apply, h₂, eq.apply_symm_apply]
  refine ⟨e₁.trans e₂.symm, ?_⟩
  ext x
  rw [Diffeomorph.coe_toHomeomorph, Diffeomorph.coe_trans, Function.comp_apply, h₁, h₂']
  rfl

/-- Between two presentations of the same parameter, `ε_q⁻¹ ε_p` is a biholomorphism of the
pulled-back atlases commuting with the identifications, the projections and the open
parameterizations. -/
theorem presentation_comparison {C : CarrierSystem.{u}} (p q : SelectedPresentation C)
    (hd : p.datum = q.datum) :
    letI := p.charts; letI := q.charts
    ∃ h : Diffeomorph 𝓘(ℂ,E₃) 𝓘(ℂ,E₃) (C.carrier p.index) (C.carrier q.index) 1,
      h.toHomeomorph = p.identification.trans q.identification.symm ∧
      (∀ x, q.identification (h x) = p.identification x) ∧
      (∀ x, q.projection (h x) = p.projection x) ∧
      (∀ o, h (p.alpha o) = q.alpha o) := by
  obtain ⟨d, i, ep⟩ := p
  obtain ⟨d', j, eq⟩ := q
  obtain rfl : d = d' := hd
  obtain ⟨h, hh⟩ := transport_comparison (datumCenterData d).atlas (datumCenterData d).manifold
    ep eq
  have hx : ∀ x, h x = eq.symm (ep x) := fun x => congrArg (fun φ => φ x) hh
  refine ⟨h, hh, fun x => ?_, fun x => ?_, fun o => ?_⟩
  · change eq (h x) = ep x
    rw [hx x, Homeomorph.apply_symm_apply]
  · change (datumCenterData d).centerProjection (eq (h x)) = (datumCenterData d).centerProjection (ep x)
    rw [hx x, Homeomorph.apply_symm_apply]
  · change h (ep.symm ((datumCenterData d).alpha o)) = eq.symm ((datumCenterData d).alpha o)
    rw [hx, Homeomorph.apply_symm_apply]

/-- The comparison carries the cap parameterization to the cap parameterization. -/
theorem presentation_comparison_cap {C : CarrierSystem.{u}} (p q : SelectedPresentation C)
    (hd : p.datum = q.datum) (n : (datumCenterData p.datum).Cap) :
    (p.identification.trans q.identification.symm) (p.beta n) =
      q.beta (cast (congrArg (fun d : Datum => (datumCenterData d).Cap) hd) n) := by
  obtain ⟨d, i, ep⟩ := p
  obtain ⟨d', j, eq⟩ := q
  obtain rfl : d = d' := hd
  simp only [SelectedPresentation.beta, cast_eq, Homeomorph.trans_apply, Function.comp_apply,
    Homeomorph.apply_symm_apply]

/-- A comparison commuting with the identifications is `ε_q⁻¹ ε_p`. -/
theorem presentation_comparison_unique {C : CarrierSystem.{u}} (p q : SelectedPresentation C)
    (h : C.carrier p.index ≃ₜ C.carrier q.index)
    (ht : ∀ x, q.identification (h x) = p.identification x) :
    h = p.identification.trans q.identification.symm := by
  ext x
  rw [Homeomorph.trans_apply, ← ht x, Homeomorph.symm_apply_apply]

/-- The canonical presentation of a parameter on the canonical carrier. -/
def canonicalPresentation (C : CarrierSystem.{u}) (d : Datum) : SelectedPresentation C :=
    ⟨d, C.canonicalIndex, C.canonicalIdentification⟩

/-! ### The four selected class sets and their normal form -/

/-- A normalized period display: functions satisfying all conditions of the scalar lift, the
first affine function and the second affine function, with constant `d` read at `z_*`. -/
structure PeriodDisplay (d : Datum) : Type where
    t : UpperHalfPlane → ℂ
    u : UpperHalfPlane → ℂ
    v : UpperHalfPlane → ℂ
    scalar : ScalarLiftCondition t
    first : FirstAffineCondition u
    second : SecondAffineCondition v
    parameter : v zStar - secondAffineFunction zStar = d.val

/-- The canonical display `(t, u, v_c)`. -/
def canonicalPeriodDisplay (d : Datum) : PeriodDisplay d :=
    ⟨scalarLift, firstAffineFunction, shiftedSecond d.val,
      scalarLift_spec, firstAffineFunction_spec, shiftedSecond_condition d,
      show shiftedSecond d.val zStar - secondAffineFunction zStar = d.val from parameterRecovery d zStar⟩

/-- A normalized period display is the canonical one, by the three uniqueness theorems. -/
theorem periodDisplay_unique (d : Datum) (p : PeriodDisplay d) :
    p = canonicalPeriodDisplay d := by
  obtain ⟨t, u, v, ht, hu, hv, hp⟩ := p
  obtain rfl : t = scalarLift := scalarLift_exists_unique.unique ht scalarLift_spec
  obtain rfl : u = firstAffineFunction := firstAffine_exists_unique.unique hu firstAffineFunction_spec
  obtain ⟨c, hc, -⟩ := (secondAffine_constant_freedom v).1 hv
  have hcd : c = d.val := by
    rw [hc zStar] at hp
    simpa using hp
  obtain rfl : v = shiftedSecond d.val := funext fun z => by rw [hc z, hcd]; rfl
  rfl

/-- Splittings `s` of the marked extension, `γ(s) = 1`. -/
def Splitting : Type := {s : Λ // γ s = 1}

/-- The canonical splitting `s = v₁`. -/
def canonicalSplitting : Splitting := ⟨v₁, γ_v₁⟩

/-- A representative of `W₄, W₅, W₆, W₇` (`i = 0, 1, 2, 3`): an identified presentation, with a
splitting for `W₄` and a normalized period display for `W₆` and `W₇`. -/
structure Representative (C : CarrierSystem.{u}) (i : Fin 4) : Type u where
    presentation : SelectedPresentation C
    splitting : if i = 0 then Splitting else PUnit
    period : if i = 2 ∨ i = 3 then PeriodDisplay presentation.datum else PUnit

/-- The parameter of a representative. -/
def Representative.datum {C : CarrierSystem.{u}} {i : Fin 4} (r : Representative C i) : Datum :=
    r.presentation.datum

/-- Equivalence of representatives: a comparison of presentations, a simultaneous change of
splitting for `W₄`, and equal normalized functions for `W₆` and `W₇`. -/
def RepresentativeEquivalent {C : CarrierSystem.{u}} {i : Fin 4}
    (r s : Representative C i) : Prop :=
    PresentationEquivalent r.presentation s.presentation ∧
    (∀ (hi : i = 0),
      let rS : Splitting := cast (by rw [if_pos hi]) r.splitting
      let sS : Splitting := cast (by rw [if_pos hi]) s.splitting
      ∃ t : LinearMap.ker γ, sS.val = rS.val + t ∧
        nativePresentation sS.val sS.property =
          MarkedLatticeExtension.gauge (nativePresentation rS.val rS.property) t) ∧
    (∀ (hi : i = 2 ∨ i = 3),
      let rP : PeriodDisplay r.datum := cast (by simp only [if_pos hi, Representative.datum]) r.period
      let sP : PeriodDisplay s.datum := cast (by simp only [if_pos hi, Representative.datum]) s.period
      rP.t = sP.t ∧ rP.u = sP.u ∧ rP.v = sP.v)

/-- The presentation depends only on the splitting vector. -/
private theorem nativePresentation_congr {s s' : Λ} (h : s = s') (hs : γ s = 1) (hs' : γ s' = 1) :
    nativePresentation s hs = nativePresentation s' hs' := by
  subst h
  rfl

/-- Any two splittings are related by the simultaneous splitting change `t = s' - s`. -/
private theorem splitting_gauge (a b : Splitting) :
    ∃ t : LinearMap.ker γ, b.val = a.val + t ∧
      nativePresentation b.val b.property =
        MarkedLatticeExtension.gauge (nativePresentation a.val a.property) t := by
  have ht : b.val - a.val ∈ LinearMap.ker γ := by
    rw [LinearMap.mem_ker, map_sub, a.property, b.property, sub_self]
  have hab : b.val = a.val + (⟨b.val - a.val, ht⟩ : LinearMap.ker γ) := by
    simp
  refine ⟨⟨b.val - a.val, ht⟩, hab, ?_⟩
  have hs' : γ (a.val + (⟨b.val - a.val, ht⟩ : LinearMap.ker γ)) = 1 := hab ▸ b.property
  rw [← (native_gauge_comparison a.val a.property _ hs').1]
  exact nativePresentation_congr hab _ _

/-- Normalized displays of equal parameters have equal functions. -/
private theorem periodDisplay_fields {d d' : Datum} (h : d = d') (P : PeriodDisplay d)
    (P' : PeriodDisplay d') : P.t = P'.t ∧ P.u = P'.u ∧ P.v = P'.v := by
  subst h
  rw [periodDisplay_unique d P, periodDisplay_unique d P']
  exact ⟨rfl, rfl, rfl⟩

/-- Equivalence of representatives is equality of parameters. -/
theorem representativeEquivalent_iff {C : CarrierSystem.{u}} {i : Fin 4}
    (r s : Representative C i) : RepresentativeEquivalent r s ↔ r.datum = s.datum := by
  refine ⟨fun h => h.1.1, fun hd => ⟨(presentationEquivalent_iff _ _).2 hd,
    fun hi => splitting_gauge _ _, fun hi => periodDisplay_fields hd _ _⟩⟩

/-- Equivalence of representatives is an equivalence relation. -/
theorem representativeEquivalent_equivalence (C : CarrierSystem.{u}) (i : Fin 4) :
    Equivalence (@RepresentativeEquivalent C i) where
  refl r := (representativeEquivalent_iff r r).2 rfl
  symm h := (representativeEquivalent_iff _ _).2 ((representativeEquivalent_iff _ _).1 h).symm
  trans h h' := (representativeEquivalent_iff _ _).2
    (((representativeEquivalent_iff _ _).1 h).trans ((representativeEquivalent_iff _ _).1 h'))

/-- The setoid of equivalent representatives. -/
def representativeSetoid (C : CarrierSystem.{u}) (i : Fin 4) : Setoid (Representative C i) :=
    ⟨RepresentativeEquivalent, representativeEquivalent_equivalence C i⟩

/-- The selected class set `Wᵢ^sel`. -/
def Selected (C : CarrierSystem.{u}) (i : Fin 4) : Type u := Quotient (representativeSetoid C i)

/-- The canonical representative of a parameter: the canonical presentation, the splitting `v₁`
and the canonical display. -/
def canonicalRepresentative (C : CarrierSystem.{u}) (i : Fin 4) (d : Datum) : Representative C i :=
    ⟨canonicalPresentation C d, (if h : i = 0 then by simpa [h] using canonicalSplitting else by simp [h]; exact PUnit.unit),
      (if h : i = 2 ∨ i = 3 then by simpa [h, canonicalPresentation] using canonicalPeriodDisplay d else by simp [h]; exact PUnit.unit)⟩

/-- The canonical class `qᵢ(c)`. -/
def q (C : CarrierSystem.{u}) (i : Fin 4) (d : Datum) : Selected C i :=
    Quotient.mk (representativeSetoid C i) (canonicalRepresentative C i d)

/-- Equivalent representatives have the same parameter. -/
theorem parameter_wellDefined (C : CarrierSystem.{u}) (i : Fin 4)
    (r s : Representative C i) (h : (representativeSetoid C i).r r s) : r.datum = s.datum :=
  (representativeEquivalent_iff r s).1 h

/-- The parameter `νᵢ` of a class. -/
def parameter (C : CarrierSystem.{u}) (i : Fin 4) : Selected C i → Datum :=
    Quotient.lift Representative.datum (parameter_wellDefined C i)

/-- Every class is the canonical class of its parameter. -/
theorem q_parameter (C : CarrierSystem.{u}) (i : Fin 4) (x : Selected C i) :
    q C i (parameter C i x) = x := by
  induction x using Quotient.inductionOn with
  | h r => exact Quotient.sound ((representativeEquivalent_iff _ r).2 rfl)

/-- The parameter of the canonical class `qᵢ(c)` is `c`. -/
theorem parameter_q (C : CarrierSystem.{u}) (i : Fin 4) (d : Datum) :
    parameter C i (q C i d) = d := rfl

/-- The normal form `νᵢ : Wᵢ^sel ≃ 𝒜`, with inverse `qᵢ`. -/
def nu (C : CarrierSystem.{u}) (i : Fin 4) : Selected C i ≃ Datum :=
    { toFun := parameter C i
      invFun := q C i
      left_inv := q_parameter C i
      right_inv := parameter_q C i }

/-- The normal form of a class is the parameter of any representative. -/
theorem nu_mk (C : CarrierSystem.{u}) (i : Fin 4) (r : Representative C i) :
    nu C i (Quotient.mk (representativeSetoid C i) r) = r.datum := rfl

/-- `qᵢ νᵢ = id`. -/
theorem selectedNormalForm (C : CarrierSystem.{u}) (i : Fin 4) (x : Selected C i) :
    q C i (nu C i x) = x :=
  q_parameter C i x

/-- The selected Noether certificates `W₄^sel`. -/
abbrev W4Selected (C : CarrierSystem.{u}) : Type u := Selected C 0
/-- The selected filling certificates `W₅^sel`. -/
abbrev W5Selected (C : CarrierSystem.{u}) : Type u := Selected C 1
/-- The selected period certificates `W₆^sel`. -/
abbrev W6Selected (C : CarrierSystem.{u}) : Type u := Selected C 2
/-- The selected analytic certificates `W₇^sel`. -/
abbrev W7Selected (C : CarrierSystem.{u}) : Type u := Selected C 3

/-- `ν₄ : W₄^sel ≃ 𝒜`. -/
def nu4 (C : CarrierSystem.{u}) : W4Selected C ≃ Datum := nu C 0
/-- `ν₅ : W₅^sel ≃ 𝒜`. -/
def nu5 (C : CarrierSystem.{u}) : W5Selected C ≃ Datum := nu C 1
/-- `ν₆ : W₆^sel ≃ 𝒜`. -/
def nu6 (C : CarrierSystem.{u}) : W6Selected C ≃ Datum := nu C 2
/-- `ν₇ : W₇^sel ≃ 𝒜`. -/
def nu7 (C : CarrierSystem.{u}) : W7Selected C ≃ Datum := nu C 3

/-! ### The six interpretation maps -/

/-- The interpretation `f_{ij} = qⱼ νᵢ` through the common normal form. -/
def interpretation (C : CarrierSystem.{u}) (i j : Fin 4) : Selected C i ≃ Selected C j :=
    Equiv.normalFormTransition (nu C i) (nu C j)

/-- Reconstruction `f₄₅ : W₄^sel → W₅^sel`. -/
def f45 (C : CarrierSystem.{u}) : W4Selected C → W5Selected C := interpretation C 0 1
/-- Extraction `f₅₄ : W₅^sel → W₄^sel`. -/
def f54 (C : CarrierSystem.{u}) : W5Selected C → W4Selected C := interpretation C 1 0
/-- Period selection `f₅₆ : W₅^sel → W₆^sel`. -/
def f56 (C : CarrierSystem.{u}) : W5Selected C → W6Selected C := interpretation C 1 2
/-- Forgetting the period `f₆₅ : W₆^sel → W₅^sel`. -/
def f65 (C : CarrierSystem.{u}) : W6Selected C → W5Selected C := interpretation C 2 1
/-- Graph realization `f₆₇ : W₆^sel → W₇^sel`. -/
def f67 (C : CarrierSystem.{u}) : W6Selected C → W7Selected C := interpretation C 2 3
/-- The kernel `f₇₆ : W₇^sel → W₆^sel`. -/
def f76 (C : CarrierSystem.{u}) : W7Selected C → W6Selected C := interpretation C 3 2

/-- Reconstruction evaluation: on a Noether representative with splitting `s`, `f₄₅` gives the
class `q₅(c)`, the reconstruction `r_s(k,n) = k + n s` and the reconstructed toric comparison over
the base. -/
theorem f45_reconstruct (C : CarrierSystem.{u}) (r : Representative C 0) :
    let s : Splitting := r.splitting
    f45 C (Quotient.mk (representativeSetoid C 0) r) = q C 1 r.datum ∧
    (∀ k n, (nativeReconstruction s.val s.property).totalEquiv (k,n) = (k : Λ) + n • s.val) ∧
    (∀ x, toricProjection 0 (NoetherComplement.reconstructionHomeomorph s.val s.property 0 x) =
      NoetherComplement.reconstructedProjection s.val s.property 0 x) := by
  intro s
  exact ⟨rfl, (native_reconstruction_equations s.val s.property).1,
    (NoetherComplement.reconstruction_values s.val s.property 0).2.2⟩

/-- Extraction evaluation: `f₅₄` gives the class `q₄(c)`, extracted at the canonical splitting
`v₁`. -/
theorem f54_extract_canonical (C : CarrierSystem.{u}) (x : W5Selected C) :
    f54 C x = q C 0 (nu5 C x) ∧
    (canonicalRepresentative C 0 (nu5 C x)).splitting = canonicalSplitting := by
  refine ⟨rfl, ?_⟩
  simp [canonicalRepresentative]

/-- Extraction at any other splitting gives the same class. -/
theorem extraction_anySplitting (C : CarrierSystem.{u}) (d : Datum) (s : Splitting) :
    Quotient.mk (representativeSetoid C 0)
      { canonicalRepresentative C 0 d with splitting := s } = q C 0 d :=
  Quotient.sound ((representativeEquivalent_iff _ _).2 rfl)

/-- Period selection evaluation: `f₅₆` gives `q₆(c)`, with the constructed plane `L_c`. -/
theorem f56_selectPeriod (C : CarrierSystem.{u}) (x : W5Selected C) :
    f56 C x = q C 2 (nu5 C x) ∧
    ∀ z, (datumPeriod (nu5 C x)).periods.plane z =
      nativeGraphPlane (scalarLift z) (firstAffineFunction z) (shiftedSecond (nu5 C x).val z) :=
  ⟨rfl, fun _ => rfl⟩

/-- Forgetting evaluation: `f₆₅` forgets the period display. -/
theorem f65_forgetPeriod (C : CarrierSystem.{u}) (r : Representative C 2) :
    f65 C (Quotient.mk (representativeSetoid C 2) r) =
      Quotient.mk (representativeSetoid C 1) ⟨r.presentation, PUnit.unit, PUnit.unit⟩ :=
  Quotient.sound ((representativeEquivalent_iff _ _).2 rfl)

/-- Graph realization evaluation: graph inversion reads the triple `(t, u, v_c)`, recovers `c` at
`z_*`, and `f₆₇` gives `q₇(c)` with the retained analytic realization. -/
theorem f67_graphRealize (C : CarrierSystem.{u}) (r : Representative C 2) :
    let P : PeriodDisplay r.datum := r.period
    f67 C (Quotient.mk (representativeSetoid C 2) r) = q C 3 r.datum ∧
    P.t = scalarLift ∧ P.u = firstAffineFunction ∧ P.v = shiftedSecond r.datum.val ∧
    recoveredParameter (fun z => graphMatrix (P.t z) (P.u z) (P.v z)) = r.datum.val ∧
    (datumCenterData r.datum).analyticRealization =
      constructedAnalyticRealization r.datum.val r.datum.property := by
  intro P
  have hP : P = canonicalPeriodDisplay r.datum := periodDisplay_unique r.datum P
  rw [hP]
  exact ⟨rfl, rfl, rfl, rfl, parameterRecovery r.datum zStar, rfl⟩

/-- Kernel evaluation: `f₇₆` gives `q₆(c)`, and the kernel of the normalized quotient is the
selected plane. -/
theorem f76_kernel (C : CarrierSystem.{u}) (r : Representative C 3) :
    let P : PeriodDisplay r.datum := r.period
    f76 C (Quotient.mk (representativeSetoid C 3) r) = q C 2 r.datum ∧
    ∀ z, (nativePeriodMap (P.t z) (P.u z) (P.v z)).toLinearMap.ker =
      (datumPeriod r.datum).periods.plane z := by
  intro P
  have hP : P = canonicalPeriodDisplay r.datum := periodDisplay_unique r.datum P
  rw [hP]
  exact ⟨rfl, fun _ => rfl⟩

/-- The interpretations compose through the normal form. -/
private theorem interpretation_comp (C : CarrierSystem.{u}) (i j k : Fin 4) (x : Selected C i) :
    interpretation C j k (interpretation C i j x) = interpretation C i k x := by
  rw [interpretation, interpretation, interpretation, ← Equiv.normalFormTransition_comp (nu C i)
    (nu C j) (nu C k)]
  rfl

/-- The interpretation of a class set in itself is the identity. -/
private theorem interpretation_self (C : CarrierSystem.{u}) (i : Fin 4) (x : Selected C i) :
    interpretation C i i x = x := by
  rw [interpretation, Equiv.normalFormTransition_self]
  rfl

/-- Every interpretation preserves the parameter: `νⱼ f_{ij} = νᵢ`. -/
theorem selected_parameter_preserved (C : CarrierSystem.{u}) (i j : Fin 4) (x : Selected C i) :
    nu C j (interpretation C i j x) = nu C i x :=
  Equiv.normalFormTransition_parameter (nu C i) (nu C j) x

/-- Every datum that is a function of the parameter is preserved. -/
theorem selected_retainedData_preserved (C : CarrierSystem.{u}) (i j : Fin 4)
    (x : Selected C i) {T : Type v} (F : Datum → T) :
    F (nu C j (interpretation C i j x)) = F (nu C i x) := by
  rw [selected_parameter_preserved]

/-- The selected native round trip: the adjacent maps are mutually inverse, and both six-fold
composites are the identity. -/
theorem selected_round_trip (C : CarrierSystem.{u}) :
    (f54 C ∘ f45 C = id) ∧ (f45 C ∘ f54 C = id) ∧
    (f65 C ∘ f56 C = id) ∧ (f56 C ∘ f65 C = id) ∧
    (f76 C ∘ f67 C = id) ∧ (f67 C ∘ f76 C = id) ∧
    (f54 C ∘ f65 C ∘ f76 C ∘ f67 C ∘ f56 C ∘ f45 C = id) ∧
    (f67 C ∘ f56 C ∘ f45 C ∘ f54 C ∘ f65 C ∘ f76 C = id) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> funext x <;>
    simp only [Function.comp_apply, id, f45, f54, f56, f65, f67, f76, interpretation_comp,
      interpretation_self]

/-- Every fibre of `νᵢ` is the singleton `{qᵢ(c)}`. -/
theorem selected_fibre_singleton (C : CarrierSystem.{u}) (i : Fin 4) (d : Datum) :
    {x : Selected C i | nu C i x = d} = {q C i d} :=
  Equiv.normalForm_fibre (nu C i) d

/-! ### Transport along a comparison -/

/-- Conjugating the round trip by an identification of class sets gives the identity. -/
theorem roundTrip_classTransport (C : CarrierSystem.{u}) {X : Type v}
    (h : X ≃ W4Selected C) :
    h.symm ∘ (f54 C ∘ f65 C ∘ f76 C ∘ f67 C ∘ f56 C ∘ f45 C) ∘ h = id := by
  rw [(selected_round_trip C).2.2.2.2.2.2.1]
  funext x
  simp

/-- Along a homeomorphism `h : X ≃ X₀`, the pulled-back selected atlas makes `h` biholomorphic,
and the transported round trip `h⁻¹ ∘ id ∘ h` is the identity. -/
theorem roundTrip_transport (d : Datum) {X : Type v} [TopologicalSpace X]
    (h : X ≃ₜ closedCenter.Space 0) :
    letI := (datumCenterData d).atlas
    letI := ManifoldAtlasTransport.chartedSpace (H := E₃) h.symm
    ∃ e : Diffeomorph 𝓘(ℂ,E₃) 𝓘(ℂ,E₃) X (closedCenter.Space 0) 1,
      e.toHomeomorph = h ∧ (h.symm ∘ id ∘ h : X → X) = id := by
  obtain ⟨e, he⟩ := transport_diffeo (datumCenterData d).atlas (datumCenterData d).manifold h
  exact ⟨e, he, funext fun x => h.symm_apply_apply x⟩

/-- Two comparisons landing in the same retained analytic certificate differ by a biholomorphism
of the pulled-back atlases commuting with the identifications. -/
theorem sameTarget_transition (d : Datum) {X : Type v} {Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y]
    (h₁ : X ≃ₜ closedCenter.Space 0) (h₂ : Y ≃ₜ closedCenter.Space 0) :
    letI := (datumCenterData d).atlas
    letI := ManifoldAtlasTransport.chartedSpace (H := E₃) h₁.symm
    letI := ManifoldAtlasTransport.chartedSpace (H := E₃) h₂.symm
    ∃ e : Diffeomorph 𝓘(ℂ,E₃) 𝓘(ℂ,E₃) X Y 1,
      e.toHomeomorph = h₁.trans h₂.symm ∧ ∀ x, h₂ (e x) = h₁ x := by
  obtain ⟨e, he⟩ := transport_comparison (datumCenterData d).atlas (datumCenterData d).manifold
    h₁ h₂
  refine ⟨e, he, fun x => ?_⟩
  rw [show e x = h₂.symm (h₁ x) from congrArg (fun φ => φ x) he, Homeomorph.apply_symm_apply]

/-! ### Forgetting to an analytic realization -/

/-- The analytic realization `(X₀, 𝒥_c)` of a parameter. -/
def forgetDatum (d : Datum) : AnalyticRealization closedCenter :=
    constructedAnalyticRealization d.val d.property

/-- The analytic realization of a selected class: recover the parameter, then take its
fixed-carrier realization. -/
def forgetSelected (C : CarrierSystem.{u}) (i : Fin 4) (x : Selected C i) :
    AnalyticRealization closedCenter := forgetDatum (nu C i x)

/-- At `c_* = i(1 - d_min)` the forgetful image is the native analytic realization. -/
theorem forgetSelected_canonical (C : CarrierSystem.{u}) (i : Fin 4) :
    forgetSelected C i (q C i nativeDatum) = nativeAnalyticRealization := rfl

/-- The forgotten realization carries exactly the atlas `𝒥_c`. -/
theorem forgetDatum_atlas (d : Datum) :
    (forgetDatum d).chartedSpace = (datumCenterData d).atlas := rfl

/-! ### The upper-half-plane convention -/

/-- A selected class together with its upper-convention triple `𝓘(t, u, v_c)`. -/
def UpperSelected (C : CarrierSystem.{u}) (i : Fin 4) : Type u :=
    {x : Selected C i × (UpperHalfPlane → ℂ × ℂ × ℂ) |
      x.2 = _root_.Center.Native.PeriodConvention.upperTriple (nu C i x.1).val}

/-- The convention dictionary on selected classes. -/
def conventionEquiv (C : CarrierSystem.{u}) (i : Fin 4) : Selected C i ≃ UpperSelected C i :=
    { toFun := fun x => ⟨(x, _root_.Center.Native.PeriodConvention.upperTriple (nu C i x).val), rfl⟩
      invFun := fun y => y.val.1
      left_inv := fun _ => rfl
      right_inv := fun y => Subtype.ext (Prod.ext rfl y.property.symm) }

/-- The interpretations conjugated into the upper convention. -/
def upperInterpretation (C : CarrierSystem.{u}) (i j : Fin 4) : UpperSelected C i ≃ UpperSelected C j :=
    ((conventionEquiv C i).symm.trans (interpretation C i j)).trans (conventionEquiv C j)

/-- The round trip transports across the convention dictionary. -/
theorem selected_round_trip_upper (C : CarrierSystem.{u}) (i j : Fin 4) :
    (upperInterpretation C i j).trans (upperInterpretation C j i) = _root_.Equiv.refl _ := by
  ext y : 1
  change conventionEquiv C i (interpretation C j i (interpretation C i j
    ((conventionEquiv C i).symm y))) = y
  rw [interpretation_comp, interpretation_self, Equiv.apply_symm_apply]

/-- Every selected class carries the full native period convention dictionary. -/
theorem selected_convention_dictionary (C : CarrierSystem.{u}) (i : Fin 4) (x : Selected C i) :
    _root_.Center.Native.PeriodConvention.Dictionary (nu C i x).val (nu C i x).property :=
  _root_.Center.Native.PeriodConvention.nativePeriodConventionDictionary _ _

/-! ### The coupled smooth gauge -/

/-- An integer shear `c ↦ c + z` keeps the parameter admissible. -/
theorem datumShear_admissible (d : Datum) (z : ℤ) : AdmissibleConstant (d.val + z) :=
  ((SmoothFillingGauge.period_lift_admissibility d.val z nativeDiscriminantMinimum).2.1).2
    d.property

end Center.Native.Algebra.SelectedRoundTrip
