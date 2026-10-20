/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.TorusInvariants
import Lib.AlgebraicTopology.SingularCochains.TorusExterior
import Lib.AlgebraicTopology.SingularCochains.IntegralRing.CoefficientComparison
import Lib.AlgebraicTopology.SingularCochains.LatticeTorus

/-!
# The cohomology ring of the fibre torus in the paper's coordinates

The fibre torus `T⁴ = ℝ⁴/ℤ⁴` of `Center/Native/Torus.lean` is the coordinate torus `torus 4` of
`Lib/AlgebraicTopology/SingularCochains/IntegralRing.lean`, and the native cohomology
`TorusCohomology r` (coefficients in the small group `ULift ℤ`) is the lifted coefficient
cohomology `LiftedCoh (torus 4) r`.  Transporting the Lib marking `∧ V ≅ H*(T⁴; ℤ)` through the
coefficient normalization gives:

* the character classes `paperCharacterClass v`, whose periods on the coordinate circles are the
  coordinates of `v` and which are determined by those periods;
* the graded marking `paperGradedMarking r : ∧ʳ V ≃ Hʳ(T⁴)` and the algebra marking
  `paperMarking : ∧ V ≃ H*(T⁴)`, compatible with ordered products;
* the period formulas of the degree-two and degree-three marked classes on the exterior homology
  coordinates (determinants of period matrices), and the period description of `γ`;
* the monodromy: the contragredient action `g • m = (torusAction g⁻¹)^* m` acts on the marking
  by the exterior power of the transpose of the matrix of `g⁻¹`, i.e. by `∧ T₁`, `∧ T₂` for the
  generators.
-/

noncomputable section

namespace Center.Native
open _root_.Center.Native _root_.SingularIntegralCohomology

/-! ## Fixed characters and native coordinates -/

/-- The character class of `v ∈ V`, as a native degree-one torus class. -/
def paperCharacterClass (v : V) : TorusCohomology 1 :=
  (coefficientNormalization (torus 4) 1).symm (characterClass 4 v)

/-- The graded marking `∧ʳ V ≃ Hʳ(T⁴)` in native coefficients. -/
def paperGradedMarking (r : ℕ) : (⋀[ℤ]^r V) ≃ₗ[ℤ] TorusCohomology r :=
  (gradedMarking 4 r).trans (coefficientNormalization (torus 4) r).symm

/-- The algebra marking `∧ V ≃ H*(T⁴)` in native coefficients. -/
def paperMarking : ExteriorAlgebra ℤ V ≃ₐ[ℤ] LiftedTotal (torus 4) :=
  (marking 4).trans (totalCoefficientNormalization (torus 4)).symm

theorem paperCharacterClass_period (v : V) (w : Λ) :
    evaluation (torus 4) 1 (coefficientNormalization (torus 4) 1 (paperCharacterClass v))
      (PeriodTorusHigherHomology.coordinateH1 4 w) = ∑ j, v j * w j := by
  rw [paperCharacterClass, LinearEquiv.apply_symm_apply, characterClass_period]

theorem paperCoordinateClass_period (j k : Fin 4) :
    evaluation (torus 4) 1 (coefficientNormalization (torus 4) 1 (paperCharacterClass (Pi.single j 1)))
      (PeriodTorusHigherHomology.coordinateH1 4 (Pi.single k 1)) = if j = k then 1 else 0 := by
  rw [paperCharacterClass_period]
  by_cases h : j = k
  · subst h
    simp [Pi.single_apply]
  · simp [Pi.single_apply, h, Ne.symm h]

theorem eq_paperCharacterClass_of_periods (v : V) (h : TorusCohomology 1)
    (hh : ∀ k : Fin 4, evaluation (torus 4) 1 (coefficientNormalization (torus 4) 1 h)
      (PeriodTorusHigherHomology.coordinateH1 4 (Pi.single k 1)) = v k) :
    h = paperCharacterClass v := by
  apply (coefficientNormalization (torus 4) 1).injective
  obtain ⟨u, hu⟩ := (characterClassEquiv 4).surjective (coefficientNormalization (torus 4) 1 h)
  rw [characterClassEquiv_apply] at hu
  have huv : u = v := by
    funext k
    have hk := hh k
    rw [← hu, characterClass_period] at hk
    simpa [Pi.single_apply] using hk
  rw [paperCharacterClass, LinearEquiv.apply_symm_apply, ← hu, huv]

theorem paperGradedMarking_normalize (r : ℕ) (x : ⋀[ℤ]^r V) :
    coefficientNormalization (torus 4) r (paperGradedMarking r x) = gradedMarking 4 r x := by
  rw [paperGradedMarking, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]

theorem totalCoefficientNormalization_paperMarking (x : ExteriorAlgebra ℤ V) :
    totalCoefficientNormalization (torus 4) (paperMarking x) = marking 4 x := by
  rw [paperMarking, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]

theorem paperGradedMarking_product (r : ℕ) (v : Fin r → V) :
    DirectSum.of (fun k => LiftedCoh (torus 4) k) r (paperGradedMarking r (exteriorPower.ιMulti ℤ r v)) =
      paperMarking ((List.ofFn (fun j => ExteriorAlgebra.ι ℤ (v j))).prod) := by
  apply (totalCoefficientNormalization (torus 4)).injective
  rw [totalCoefficientNormalization_paperMarking, ← gradedMarking_product,
    ← paperGradedMarking_normalize]
  exact coefficientTotalEquiv_of ULift.ringEquiv (torus 4) r _

theorem paperGradedMarking_dual_two (v w : Fin 2 → V) :
    torusCohomologyDual 1 (paperGradedMarking 2 (exteriorPower.ιMulti ℤ 2 v))
      (PeriodTorusHigherHomology.coordinateTorusWedgeTwo (exteriorPower.ιMulti ℤ 2 w)) =
      Matrix.det (fun a b => ∑ j, v a j * w b j) := by
  refine (coefficientNormalization_evaluation (torus 4) 1
    (paperGradedMarking 2 (exteriorPower.ιMulti ℤ 2 v))
    (PeriodTorusHigherHomology.coordinateTorusWedgeTwo (exteriorPower.ιMulti ℤ 2 w))).symm.trans ?_
  rw [paperGradedMarking_normalize]
  exact wedgeTwo_period v w

theorem paperGradedMarking_dual_three (v w : Fin 3 → V) :
    torusCohomologyDual 2 (paperGradedMarking 3 (exteriorPower.ιMulti ℤ 3 v))
      (PeriodTorusHigherHomology.coordinateTorusWedgeThree (exteriorPower.ιMulti ℤ 3 w)) =
      Matrix.det (fun a b => ∑ j, v a j * w b j) := by
  refine (coefficientNormalization_evaluation (torus 4) 2
    (paperGradedMarking 3 (exteriorPower.ιMulti ℤ 3 v))
    (PeriodTorusHigherHomology.coordinateTorusWedgeThree (exteriorPower.ιMulti ℤ 3 w))).symm.trans ?_
  rw [paperGradedMarking_normalize]
  exact wedgeThree_period v w

theorem paperGamma_period (w : Λ) :
    evaluation (torus 4) 1 (coefficientNormalization (torus 4) 1 (paperCharacterClass (Pi.single 0 1)))
      (PeriodTorusHigherHomology.coordinateH1 4 w) = γ w := by
  rw [paperCharacterClass_period]
  simp [γ, Pi.single_apply]

/-! ## Inverse-action monodromy -/

/-- Every element of `Γ` acts on the torus by an affine map `x ↦ A_g x + c` with a real lift of
the translation part. -/
theorem exists_torusActionMap_affine (g : Γ) :
    ∃ a : Fin 4 → ℝ, TopCat.ofHom (torusActionMap g) =
      affineTorusMap (paperData.linRep g : Matrix (Fin 4) (Fin 4) ℤ) a := by
  obtain ⟨c, hc⟩ := torusActionMap_eq g
  refine ⟨fun j => (QuotientAddGroup.mk_surjective (c j)).choose, ?_⟩
  rw [hc]
  congr 1
  ext x j
  change PeriodTorusHigherHomology.torusMatrixMap _ x j + c j = torusMap _ x j +
    (((QuotientAddGroup.mk_surjective (c j)).choose : ℝ) : AddCircle (1 : ℝ))
  rw [(QuotientAddGroup.mk_surjective (c j)).choose_spec]
  rfl

theorem paperMarking_action (g : Γ) (x : ExteriorAlgebra ℤ V) :
    liftedTotalPullback (TopCat.ofHom (torusActionMap g⁻¹)) (paperMarking x) =
      paperMarking (ExteriorAlgebra.map
        (Matrix.toLin' (paperData.linRep g⁻¹ : Matrix (Fin 4) (Fin 4) ℤ).transpose) x) := by
  obtain ⟨a, ha⟩ := exists_torusActionMap_affine g⁻¹
  apply (totalCoefficientNormalization (torus 4)).injective
  refine (coefficientTotalEquiv_natural ULift.ringEquiv (TopCat.ofHom (torusActionMap g⁻¹))
    (paperMarking x)).trans ?_
  change totalPullback _ (totalCoefficientNormalization (torus 4) (paperMarking x)) = _
  rw [ha, totalCoefficientNormalization_paperMarking, totalCoefficientNormalization_paperMarking,
    marking_affine]

theorem paperGradedMarking_action (g : Γ) (r : ℕ) (x : ⋀[ℤ]^r V) :
    torusCohomologyPullback r g (paperGradedMarking r x) =
      paperGradedMarking r (exteriorPower.map r
        (Matrix.toLin' (paperData.linRep g⁻¹ : Matrix (Fin 4) (Fin 4) ℤ).transpose) x) := by
  obtain ⟨a, ha⟩ := exists_torusActionMap_affine g⁻¹
  apply (coefficientNormalization (torus 4) r).injective
  refine (coefficientEquiv_pullback ULift.ringEquiv (TopCat.ofHom (torusActionMap g⁻¹)) r
    (paperGradedMarking r x)).trans ?_
  change pullback _ r (coefficientNormalization (torus 4) r (paperGradedMarking r x)) = _
  rw [ha, pullback_affine, paperGradedMarking_normalize, paperGradedMarking_normalize,
    gradedMarking_natural]

theorem paperGradedMarking_a₁ (r : ℕ) (x : ⋀[ℤ]^r V) :
    torusCohomologyPullback r a₁ (paperGradedMarking r x) =
      paperGradedMarking r (exteriorPower.map r (Matrix.toLin' T₁) x) := by
  rw [paperGradedMarking_action, linRep_a₁_inv, ← T₁_eq]

theorem paperGradedMarking_a₂ (r : ℕ) (x : ⋀[ℤ]^r V) :
    torusCohomologyPullback r a₂ (paperGradedMarking r x) =
      paperGradedMarking r (exteriorPower.map r (Matrix.toLin' T₂) x) := by
  rw [paperGradedMarking_action, linRep_a₂_inv, ← T₂_eq]

theorem paperMarking_a₁ (x : ExteriorAlgebra ℤ V) :
    liftedTotalPullback (TopCat.ofHom (torusActionMap a₁⁻¹)) (paperMarking x) =
      paperMarking (ExteriorAlgebra.map (Matrix.toLin' T₁) x) := by
  rw [paperMarking_action, linRep_a₁_inv, ← T₁_eq]

theorem paperMarking_a₂ (x : ExteriorAlgebra ℤ V) :
    liftedTotalPullback (TopCat.ofHom (torusActionMap a₂⁻¹)) (paperMarking x) =
      paperMarking (ExteriorAlgebra.map (Matrix.toLin' T₂) x) := by
  rw [paperMarking_action, linRep_a₂_inv, ← T₂_eq]

end Center.Native

end
