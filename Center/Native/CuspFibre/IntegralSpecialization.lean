/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.CuspFibre.Collapse
import Center.Native.CuspFibre.Specialization
import Lib.Geometry.Toric.A2.IntegralSpecialization
import Lib.Geometry.Toric.A2.LocalSystem
import Center.Native.CuspFibre.CollapseFormula
import Center.Native.CuspFibre.CupSections
import Center.Native.CuspFibre.CupSpecialization
import Center.Native.CuspFibre.DegreeTwoSpecialization
import Center.Native.CuspFibre.InwardSpecialization
import Center.Native.CuspFibre.LowDegrees
import Lib.Topology.MappingTorus.RestrictionCohomology
import Lib.Geometry.Toric.A2.CentralHomology
import Lib.Geometry.Toric.A2.CollapseMatrix
import Lib.LinearAlgebra.ExteriorPower.RankFourShear

/-!
# The integral specialization

The exterior coordinates of the integral cohomology of the nearby torus are compatible with the
cohomological monodromy `T₀ = (M₀⁻¹)ᵗ`, and in degree zero they are the value at the origin. By
the collapse formula `CF2`, the pullback along the collapse is an isomorphism of the cohomology of
the central fibre onto the monodromy invariants in every degree `0 ≤ b ≤ 4`; it equals the
specialization `j_r^* R_ε^*`. Transport along the native identification of the central fibres
gives the same statements for the native central fibre and its collapse.

The last section gives the native degree-two collapse: the native collapse is the model collapse
followed by the identification `J` of the central fibres, and its homology coordinates are the
model coordinates transported along `J`. By functoriality the collapse matrix formula holds in the
native fibre without a change of basis; the first homology of the native fibre is free.
-/

noncomputable section
set_option autoImplicit false
open Set Topology CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

/-! ## The integral specialization -/

namespace Geometry.Toric.A2
open _root_.Geometry.Toric.A2
open _root_.SingularIntegralCohomology CochainCocycle

/-! ### The specialization isomorphism -/

/-- In degree one the exterior coordinates of a character class are its character vector. -/
private theorem torusExteriorCoordinates_one_character (v : Fin 4 → ℤ) :
    torusExteriorCoordinates 1 ((coefficientNormalization (TopCat.of F) 1).symm (characterClass 4 v)) = v := by
  funext i
  have h1 := torusExteriorCoordinates_evaluation 0
    ((coefficientNormalization (TopCat.of F) 1).symm (characterClass 4 v))
    (PeriodTorusHigherHomology.coordinateH1Equiv 4 (Pi.single i 1))
  have h2 := coefficientNormalization_evaluation (TopCat.of F) 0
    ((coefficientNormalization (TopCat.of F) 1).symm (characterClass 4 v))
    (PeriodTorusHigherHomology.coordinateH1Equiv 4 (Pi.single i 1))
  rw [LinearEquiv.apply_symm_apply] at h2
  have h3 : torusHomologyExteriorCoordinates (Fin.succ 0)
      (PeriodTorusHigherHomology.coordinateH1Equiv 4 (Pi.single i 1)) = Pi.single i 1 :=
    (PeriodTorusHigherHomology.coordinateH1Equiv 4).symm_apply_apply _
  rw [h3, dotProduct_single, mul_one] at h1
  refine h1.symm.trans (h2.symm.trans ?_)
  show evaluation (torus 4) 1 (characterClass 4 v) (PeriodTorusHigherHomology.coordinateH1 4 (Pi.single i 1)) = v i
  rw [characterClass_period]
  simp [Pi.single_apply]

/-- In degree one the pullback of `z₀a + z₁b` has exterior coordinates `(z₀, z₁, 0, 0)`. -/
private theorem pullback_one [ModelHypotheses] (z : Fin 2 → ℤ) :
    torusExteriorCoordinates 1 (Hpull collapse 1 (z 0 • baseCohomologyA + z 1 • baseCohomologyB)) =
      ![z 0, z 1, 0, 0] := by
  rw [map_add, map_zsmul, map_zsmul, baseCohomologyA_pullback, baseCohomologyB_pullback,
    map_add, map_zsmul, map_zsmul, torusExteriorCoordinates_one_character,
    torusExteriorCoordinates_one_character]
  funext i
  fin_cases i <;> simp

private theorem degree_one [ModelHypotheses] :
    Function.Injective (Hpull collapse 1) ∧
      (∀ x : Invariants 1, ∃ a : Hco W 1, torusExteriorCoordinates 1 (Hpull collapse 1 a)=x.val) := by
  obtain ⟨hinj, hsurj⟩ := baseCohomology_basis
  refine ⟨fun a a' h => ?_, fun x => ?_⟩
  · obtain ⟨z, rfl⟩ := hsurj a
    obtain ⟨z', rfl⟩ := hsurj a'
    have h' := congrArg (torusExteriorCoordinates 1) h
    simp only at h'
    rw [pullback_one, pullback_one] at h'
    have e0 := congrFun h' 0
    have e1 := congrFun h' 1
    simp at e0 e1
    have hz : z = z' := by
      funext j; fin_cases j
      · exact e0
      · exact e1
    rw [hz]
  · obtain ⟨h2, h3⟩ := (mem_invariants_one x.val).mp x.2
    refine ⟨x.val 0 • baseCohomologyA + x.val 1 • baseCohomologyB, ?_⟩
    refine (pullback_one ![x.val 0, x.val 1]).trans ?_
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact h2.symm
    · exact h3.symm

/-- On a path-connected space a degree-zero class is determined by its value at a point, and every
integer is a value. -/
private theorem value_bijective (X : Type) [TopologicalSpace X] [PathConnectedSpace X] (w : X) :
    Function.Bijective fun a : Hco X 0 => zeroCohomologyValue X a w := by
  have hfun : (fun a : Hco X 0 => zeroCohomologyValue X a w) =
      (fun f : Hom (TopCat.of X) 0 →ₗ[ℤ] ℤ => f (SingularHomology.pointClass w)) ∘
        (evaluation (TopCat.of X) 0) ∘ (uliftCohomologyEquiv X 0) := by
    funext a
    exact (evaluation_pointClass X a w).symm
  rw [hfun]
  refine Function.Bijective.comp ?_ ((SingularCohomologyCoverTransfer.uct_zero (TopCat.of X)).comp
    (uliftCohomologyEquiv X 0).bijective)
  have hp : (SingularHomology.connectedHomologyZeroEquiv X).symm 1 = SingularHomology.pointClass w := by
    rw [LinearEquiv.symm_apply_eq, SingularHomology.connectedHomologyZeroEquiv_pointClass]
  constructor
  · intro f g h
    have hc : f.comp (SingularHomology.connectedHomologyZeroEquiv X).symm.toLinearMap =
        g.comp (SingularHomology.connectedHomologyZeroEquiv X).symm.toLinearMap := by
      apply LinearMap.ext_ring
      show f ((SingularHomology.connectedHomologyZeroEquiv X).symm 1) =
        g ((SingularHomology.connectedHomologyZeroEquiv X).symm 1)
      rw [hp]
      exact h
    apply LinearMap.ext
    intro a
    have h1 := LinearMap.congr_fun hc (SingularHomology.connectedHomologyZeroEquiv X a)
    have e : (SingularHomology.connectedHomologyZeroEquiv X).symm
        (SingularHomology.connectedHomologyZeroEquiv X a) = a :=
      (SingularHomology.connectedHomologyZeroEquiv X).symm_apply_apply a
    calc f a = f ((SingularHomology.connectedHomologyZeroEquiv X).symm
          (SingularHomology.connectedHomologyZeroEquiv X a)) := by rw [e]
      _ = g ((SingularHomology.connectedHomologyZeroEquiv X).symm
          (SingularHomology.connectedHomologyZeroEquiv X a)) := h1
      _ = g a := by rw [e]
  · intro n
    refine ⟨n • (SingularHomology.connectedHomologyZeroEquiv X).toLinearMap, ?_⟩
    show n • SingularHomology.connectedHomologyZeroEquiv X (SingularHomology.pointClass w) = n
    rw [SingularHomology.connectedHomologyZeroEquiv_pointClass, smul_eq_mul, mul_one]

private theorem degree_zero [ModelHypotheses] :
    Function.Injective (Hpull collapse 0) ∧
      (∀ x : Invariants 0, ∃ a : Hco W 0, torusExteriorCoordinates 0 (Hpull collapse 0 a)=x.val) := by
  have hval : ∀ a : Hco W 0, torusExteriorCoordinates 0 (Hpull collapse 0 a) =
      ![zeroCohomologyValue W a (collapse 0)] := fun a => by
    rw [torusExteriorCoordinates_zero, value_pullback]
  obtain ⟨hinj, hsurj⟩ := value_bijective W (collapse 0)
  refine ⟨fun a a' h => hinj ?_, fun x => ?_⟩
  · have := congrArg (fun y => torusExteriorCoordinates 0 y 0) h
    simpa [hval] using this
  · obtain ⟨a, ha⟩ := hsurj (x.val 0)
    refine ⟨a, ?_⟩
    rw [hval]
    funext i
    fin_cases i
    exact ha

/-- The pullback along the collapse in degree `b`, with values in the monodromy invariants. -/
private def specializationMap [ModelHypotheses] (b : Fin 5) : Hco W b.val →+ Invariants b where
  toFun a := ⟨torusExteriorCoordinates b (Hpull collapse b.val a), by
    show monodromy b *ᵥ _ = _
    rw [← torusExteriorCoordinates_monodromy, collapse_monodromy_fixed]⟩
  map_zero' := Subtype.ext (by simp)
  map_add' a a' := Subtype.ext (by simp)

private theorem specialization_bijective [ModelHypotheses] (b : Fin 5) :
    Function.Bijective (specializationMap b) := by
  have key : Function.Injective (Hpull collapse b.val) ∧
      (∀ x : Invariants b, ∃ a : Hco W b.val, torusExteriorCoordinates b (Hpull collapse b.val a)=x.val) := by
    fin_cases b
    · exact degree_zero
    · exact degree_one
    · exact collapse_pullback_two_range
    · exact higher_pullback_bijective 3 (Or.inl rfl)
    · exact higher_pullback_bijective 4 (Or.inr rfl)
  refine ⟨fun a a' h => key.1 ((torusExteriorCoordinates b).injective
    (congrArg Subtype.val h)), fun x => ?_⟩
  obtain ⟨a, ha⟩ := key.2 x
  exact ⟨a, Subtype.ext ha⟩

/-- The specialization isomorphism of the cohomology of the central
fibre with the monodromy invariants, in every degree. -/
def specializationIso [ModelHypotheses] (b : Fin 5) : Hco W b.val ≃+ Invariants b :=
  AddEquiv.ofBijective (specializationMap b) (specialization_bijective b)

/-- The specialization isomorphism is the pullback along the collapse. -/
theorem specializationIso_eq_pullback [ModelHypotheses] (b : Fin 5) (a : Hco W b.val) :
    (specializationIso b a).val=torusExteriorCoordinates b (Hpull collapse b.val a) :=
  rfl

/-- In degree two the specialization is the transpose of the collapse matrix. -/
theorem specialization_dual_matrix [ModelHypotheses] (a : Hco W 2) :
    (specializationIso 2 a).val=
      let z : Fin 4 → ℤ := fibreCohomologyCoordinates 2 a
      ![z 0,-z 2,-z 1-z 2,z 2+z 3,z 2,0] :=
  collapse_pullback_two a

end Geometry.Toric.A2

namespace Center.Native.CuspFibre
open _root_.Center.Native.CuspFibre

/-- The model and native monodromy matrices coincide. -/
theorem monodromy_eq (b : Fin 5) :
    (Geometry.Toric.A2.monodromy b : Matrix (Fin (exteriorRank b)) (Fin (exteriorRank b)) ℤ) =
      monodromy b := by
  have hT : Geometry.Toric.A2.T0 = T₀ := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  fin_cases b
  · rfl
  · exact hT
  · show LocalSystemMatrices.exteriorSquare Geometry.Toric.A2.T0 = LocalSystemMatrices.exteriorSquare T₀
    rw [hT]
  · show LocalSystemMatrices.exteriorCube Geometry.Toric.A2.T0 = LocalSystemMatrices.exteriorCube T₀
    rw [hT]
  · show !![Geometry.Toric.A2.T0.det] = !![T₀.det]
    rw [hT]

/-- The model and native monodromy-invariant lattices coincide. -/
def invariantsTransfer (b : Fin 5) : Geometry.Toric.A2.Invariants b ≃+ Invariants b where
  toFun x := ⟨x.val, (mem_Invariants_iff b _).mpr (by rw [← monodromy_eq]; exact x.2)⟩
  invFun x := ⟨x.val, by
    show Geometry.Toric.A2.monodromy b *ᵥ _ = _
    rw [monodromy_eq]; exact (mem_Invariants_iff b _).mp x.2⟩
  left_inv x := rfl
  right_inv x := rfl
  map_add' x y := rfl

/-- The native specialization isomorphism. -/
def nativeSpecialization (b : Fin 5) : Cohomology b.val ≃+ Invariants b :=
  letI := nativeModelHypotheses
  ((Geometry.Toric.A2.homeomorphPullbackEquiv nativeFibreEquiv b.val).trans (Geometry.Toric.A2.specializationIso b)).trans
    (invariantsTransfer b)

/-- The native specialization is the pullback along the native collapse. -/
theorem nativeSpecialization_pullback (b : Fin 5) (a : Cohomology b.val) :
    (nativeSpecialization b a).val=
      _root_.Geometry.Toric.A2.torusExteriorCoordinates b (_root_.Geometry.Toric.A2.Hpull nativeCollapse b.val a) := by
  have := nativeModelHypotheses
  show Geometry.Toric.A2.torusExteriorCoordinates b (Geometry.Toric.A2.Hpull Geometry.Toric.A2.collapse b.val
    (Geometry.Toric.A2.Hpull (nativeFibreEquiv : C(Geometry.Toric.A2.W, W)) b.val a)) = _
  congr 1
  show _ = Geometry.Toric.A2.Hpull ((nativeFibreEquiv : C(Geometry.Toric.A2.W, W)).comp
    Geometry.Toric.A2.collapse) b.val a
  unfold Geometry.Toric.A2.Hpull
  rw [AlgebraicTopology.SingularCochains.pullback_comp, HomologicalComplex.homologyMap_comp]
  rfl

end Center.Native.CuspFibre

/-! ## CF2 N15 — the native degree-two collapse -/

namespace Center.Native.CuspFibre
open _root_.Center.Native.CuspFibre

def nativeCollapseCoordinates : _root_.SingularMayerVietoris.SingularHomology
    _root_.Center.Native.CuspFibre.W 2 ≃ₗ[ℤ] (Fin 4 → ℤ) :=
  letI := nativeModelHypotheses
  (_root_.SingularHomology.homeomorphHomologyEquiv nativeFibreEquiv 2).symm.trans
    (_root_.Geometry.Toric.A2.fibreHomologyCoordinates 2)
theorem nativeFirstHomology_projective : Module.Projective ℤ
    (_root_.SingularMayerVietoris.SingularHomology _root_.Center.Native.CuspFibre.W 1) := by
  let := nativeModelHypotheses
  have : Module.Projective ℤ
      (_root_.SingularMayerVietoris.SingularHomology _root_.Geometry.Toric.A2.W 1) :=
    _root_.Geometry.Toric.A2.fibreHomology_projective 1
  exact Module.Projective.of_equiv (_root_.SingularHomology.homeomorphHomologyEquiv nativeFibreEquiv 1)
theorem nativeCollapse_formula (a : _root_.SingularMayerVietoris.SingularHomology (_root_.Center.Native.Torus 4) 2) :
  nativeCollapseCoordinates (_root_.SingularMayerVietoris.singularHomologyMap nativeCollapse 2 a) =
    collapseHomologyTwo (_root_.PeriodTorusHigherHomology.coordinateTorusH2Coordinates a) := by
  let := nativeModelHypotheses
  have h : _root_.SingularMayerVietoris.singularHomologyMap nativeCollapse 2 a =
      _root_.SingularHomology.homeomorphHomologyEquiv nativeFibreEquiv 2
        (_root_.Geometry.Toric.A2.Hmap _root_.Geometry.Toric.A2.collapse 2 a) := by
    rw [_root_.SingularHomology.homeomorphHomologyEquiv_apply]
    exact _root_.SingularHomology.singularHomologyMap_comp_apply _ _ 2 a
  change _root_.Geometry.Toric.A2.fibreHomologyCoordinates 2
    ((_root_.SingularHomology.homeomorphHomologyEquiv nativeFibreEquiv 2).symm
      (_root_.SingularMayerVietoris.singularHomologyMap nativeCollapse 2 a)) = _
  rw [h, LinearEquiv.symm_apply_apply]
  exact _root_.Geometry.Toric.A2.collapseMatrix_formula a
def nativeDegreeTwoCollapse : _root_.Center.Native.CuspFibre.DegreeTwoCollapse where
  collapse := nativeCollapse
  homologyCoordinates := nativeCollapseCoordinates
  firstHomology_projective := nativeFirstHomology_projective
  collapse_formula := nativeCollapse_formula
theorem nativeDegreeTwoCollapse_map : nativeDegreeTwoCollapse.collapse = nativeCollapse := rfl
theorem nativeDegreeTwoCollapse_coordinates (a : _root_.Geometry.Toric.A2.H _root_.Geometry.Toric.A2.W 2) :
  letI := nativeModelHypotheses
  nativeDegreeTwoCollapse.homologyCoordinates
    (_root_.Geometry.Toric.A2.Hmap (nativeFibreEquiv : C(_root_.Geometry.Toric.A2.W,_root_.Center.Native.CuspFibre.W)) 2 a) =
    _root_.Geometry.Toric.A2.fibreHomologyCoordinates 2 a := by
  let := nativeModelHypotheses
  change _root_.Geometry.Toric.A2.fibreHomologyCoordinates 2
    ((_root_.SingularHomology.homeomorphHomologyEquiv nativeFibreEquiv 2).symm
      (_root_.SingularHomology.homeomorphHomologyEquiv nativeFibreEquiv 2 a)) = _
  rw [LinearEquiv.symm_apply_apply]
theorem collapseMatrix_eq_native :
    _root_.Geometry.Toric.A2.collapseMatrix = collapseHomologyTwo := rfl
end Center.Native.CuspFibre
