/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.HomologyApplication
import Batteries.Tactic.OpenPrivate

/-!
# Unused declarations of the native parabolic data

Declarations of `Center.Native.HomologyApplication` that nothing uses after the native
finite-cover data take the reduced two-open data, the lower slit piece first and the direct deck
gauge (textbook P018q, P018r), moved here verbatim:

* plane-model lemmas of the puncture charts that no remaining declaration reads
  (`ballHomeo_apply`, `ballHomeo_norm`, `coneModelChart_apply`, `isOpen_cuspExterior`,
  `cuspModelChart_infty`, `cuspModelChart_coe`, `mem_regularPlaneOpen`, `mem_nativeOpen`);
* the pairwise disjointness of the three chart discs (`cuspExterior_iff`,
  `nativeDiscModel_disjoint`, `nativeDisc_disjoint`), the membership and monotonicity of the
  small discs (`nativeSmallDisc_mem`, `nativeSmallDisc_antitone`), and the monotonicity and
  disjointness of the sector overlaps (`cuspOverlap_mono`, `cuspOverlap_disjoint`,
  `cuspOverlap_le_sector`, `planarSectorOverlap_antitone`, `planarSectorOverlap_disjoint`);
* the gauge of the upper-first lifts, with transitions `1, a₁⁻¹, (a₁ a₂)⁻¹` (`nativeLift`,
  `nativeLift_spec`, `nativeTransition`, `nativeTransition_spec`), and the passage from it to the
  literal transitions `1, S₁, S₁ S₂` through the reflected marking `a₁ ↦ a₁⁻¹`,
  `a₂ ↦ a₁ a₂⁻¹ a₁⁻¹` and the integral involution `J` with `J T₁ J = T₁²`, `J T₂ J = T₁ T₂³ T₁²`
  in degree one and `∧² J` in degree two (`nativeTwist`, `nativeTwistedAction`,
  `nativeTwistedAction_transition`, `nativeTwistedCoefficients`, `matrixInvolution`,
  `matrixAction_inv`, `twist_intertwine`, `nativeReflectionOne`, `nativeReflectionTwo`,
  `nativeReflectionOne_sq`, `nativeReflectionTwo_sq`, `nativeIntertwiner`,
  `nativeIntertwiner_spec`).

The private helpers of `Center.Native.HomologyApplication` that they read are opened, not copied.
-/

noncomputable section
set_option autoImplicit false
universe u v w uF uG
open CategoryTheory CategoryTheory.Limits Opposite
open TopologicalSpace
open scoped ContinuousMap
attribute [local instance] HasDerivedCategory.standard
open Center.Native
attribute [local instance] Center.Native.Homology.nativeParabolicCoefficientAction
open TopCat.Sheaf.OpenRestriction
open Center.Native.Homology PeriodTorusHigherHomology
open TopCat.Sheaf.Parabolic SingularMayerVietoris
open scoped OnePoint
open scoped Matrix

namespace Center.Native.Homology

open private ballHomeo ballHomeo_scale_pos centeredCoords coneModelChart coneSet_mono coneSquare coneSquare_iff coverCoefficients cuspExterior cuspFinite cuspModelChart cuspModelDisc
  cuspOverlap cuspOverlap_cover cuspRadiusBound cuspSector exists_nativeGauge mem_nativeSmallDisc nativeChart_point nativeDisc nativeDiscModel nativeGauge nativeOpen nativeOverlap
  nativeParabolicEndpoint_of_one nativeParabolicEndpoint_of_zero nativeParabolicOneAction_of_one nativeParabolicOneAction_of_zero nativeParabolicTwoAction_of_one nativeParabolicTwoAction_of_zero nativePiece nativePoints nativePoints_mem nativeSmallDisc nativeSmallDisc_le pieceLift
  pieceLift_spec planarSectorOverlap planeCoords planeCoords_one planeCoords_zero rawTransition rawTransition_spec rawTransition_zero regularPlaneOpen upperTwoOpenParabolicGeometry from Center.Native.HomologyApplication

/-! ### Plane models of the puncture charts -/

private theorem ballHomeo_apply (r : ℝ) (hr : 0 < r) (x : Metric.ball (0 : Fin 2 → ℝ) r) :
    ballHomeo r hr x = (r - ‖(x : Fin 2 → ℝ)‖)⁻¹ • (x : Fin 2 → ℝ) := rfl

private theorem ballHomeo_norm (r : ℝ) (hr : 0 < r) (x : Metric.ball (0 : Fin 2 → ℝ) r) :
    ‖ballHomeo r hr x‖ = ‖(x : Fin 2 → ℝ)‖ / (r - ‖(x : Fin 2 → ℝ)‖) := by
  rw [ballHomeo_apply, norm_smul, Real.norm_of_nonneg (ballHomeo_scale_pos r hr x).le,
    inv_mul_eq_div]

private theorem coneModelChart_apply (c : ℂ) (w : coneSquare c) :
    coneModelChart c w = (1 / 2 - ‖planeCoords ((w : ℂ) - c)‖)⁻¹ • planeCoords ((w : ℂ) - c) :=
  rfl

private theorem isOpen_cuspExterior : IsOpen cuspExterior :=
  isOpen_lt continuous_const (continuous_norm.comp (centeredCoords (1 / 2)).continuous)

private theorem cuspModelChart_infty : cuspModelChart ⟨∞, Set.mem_insert _ _⟩ = 0 := rfl

private theorem cuspModelChart_coe (w : ℂ) (hw : (w : OnePoint ℂ) ∈ cuspModelDisc) :
    cuspModelChart ⟨w, hw⟩ = cuspFinite w := rfl

/-! ### Opens of the regular open given by plane sets -/

private theorem mem_regularPlaneOpen (A : Set ℂ) (hA : IsOpen A) (u : regularOpen) :
    u ∈ regularPlaneOpen A hA ↔ ((nativeFiniteCoordinate u : TwicePuncturedPlane) : ℂ) ∈ A :=
  Iff.rfl

/-! ### The slit pieces and their overlap strips in `B°` -/

private theorem mem_nativeOpen (V : Opens TwicePuncturedPlane) (u : regularOpen) :
    u ∈ nativeOpen V ↔ nativeFiniteCoordinate u ∈ V := Iff.rfl

/-! ### The chart discs of the three punctures -/

private theorem cuspExterior_iff (w : ℂ) :
    w ∈ cuspExterior ↔ 1 < |w.im| ∨ 1 < |w.re - 1 / 2| := by
  change 1 < ‖planeCoords (w - 1 / 2)‖ ↔ _
  rw [← not_le, pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
  simp only [Fin.forall_fin_two, planeCoords_zero, planeCoords_one, Complex.sub_im,
    Complex.sub_re, Real.norm_eq_abs, not_and_or, not_le]
  norm_num

private theorem nativeDiscModel_disjoint :
    Pairwise (fun i j : Fin 3 => Disjoint (nativeDiscModel i) (nativeDiscModel j)) := by
  have hcc : ∀ w : ℂ, w ∈ cuspExterior → w ∈ coneSquare 0 → False := fun w h1 h2 => by
    rw [cuspExterior_iff] at h1
    rw [coneSquare_iff] at h2
    simp only [Complex.zero_im, Complex.zero_re, sub_zero] at h2
    obtain ⟨h2i, h2r⟩ := h2
    rw [abs_lt] at h2r h2i
    rcases h1 with h | h
    · rcases lt_abs.mp h with h' | h' <;> linarith [h2i.1, h2i.2]
    · rcases lt_abs.mp h with h' | h' <;> linarith [h2r.1, h2r.2]
  have hc1 : ∀ w : ℂ, w ∈ cuspExterior → w ∈ coneSquare 1 → False := fun w h1 h2 => by
    rw [cuspExterior_iff] at h1
    rw [coneSquare_iff] at h2
    simp only [Complex.one_im, Complex.one_re, sub_zero] at h2
    obtain ⟨h2i, h2r⟩ := h2
    rw [abs_lt] at h2r h2i
    rcases h1 with h | h
    · rcases lt_abs.mp h with h' | h' <;> linarith [h2i.1, h2i.2]
    · rcases lt_abs.mp h with h' | h' <;> linarith [h2r.1, h2r.2]
  have h01 : ∀ w : ℂ, w ∈ coneSquare 0 → w ∈ coneSquare 1 → False := fun w h1 h2 => by
    rw [coneSquare_iff] at h1 h2
    simp only [Complex.zero_im, Complex.zero_re, Complex.one_im, Complex.one_re, sub_zero] at h1 h2
    have a := abs_lt.mp h1.2
    have b := abs_lt.mp h2.2
    linarith [a.2, b.1]
  have hinf : ∀ (c : ℂ) (y : OnePoint ℂ), y ∈ cuspModelDisc → y ∈ ((↑) '' coneSquare c : Set _) →
      ∃ w : ℂ, w ∈ cuspExterior ∧ w ∈ coneSquare c := by
    rintro c y (rfl | ⟨w, hw, rfl⟩) ⟨v, hv, hvy⟩
    · exact absurd hvy (OnePoint.coe_ne_infty v)
    · exact ⟨w, hw, OnePoint.coe_injective hvy ▸ hv⟩
  have hfin : ∀ (c d : ℂ) (y : OnePoint ℂ), y ∈ ((↑) '' coneSquare c : Set _) →
      y ∈ ((↑) '' coneSquare d : Set _) → ∃ w : ℂ, w ∈ coneSquare c ∧ w ∈ coneSquare d := by
    rintro c d y ⟨w, hw, rfl⟩ ⟨v, hv, hvy⟩
    exact ⟨w, hw, OnePoint.coe_injective hvy ▸ hv⟩
  intro i j hij
  rw [Set.disjoint_left]
  intro y hi hj
  fin_cases i <;> fin_cases j <;> simp at hij
  · obtain ⟨w, h1, h2⟩ := hinf 0 y hi hj; exact hcc w h1 h2
  · obtain ⟨w, h1, h2⟩ := hinf 1 y hi hj; exact hc1 w h1 h2
  · obtain ⟨w, h1, h2⟩ := hinf 0 y hj hi; exact hcc w h1 h2
  · obtain ⟨w, h1, h2⟩ := hfin 0 1 y hi hj; exact h01 w h1 h2
  · obtain ⟨w, h1, h2⟩ := hinf 1 y hj hi; exact hc1 w h1 h2
  · obtain ⟨w, h1, h2⟩ := hfin 0 1 y hj hi; exact h01 w h1 h2

private theorem nativeDisc_disjoint : Pairwise (fun i j : Fin 3 => Disjoint (nativeDisc i) (nativeDisc j)) := by
  intro i j hij
  rw [disjoint_iff, ← SetLike.coe_set_eq]
  simp only [Opens.coe_inf, Opens.coe_bot]
  exact (Set.disjoint_iff_inter_eq_empty.mp ((nativeDiscModel_disjoint hij).preimage _))

/-! ### The cofinal small discs -/

private theorem nativeSmallDisc_mem (i : Fin 3) (n : ℕ) : nativePoints i ∈ nativeSmallDisc i n := by
  refine (mem_nativeSmallDisc i n ⟨_, nativePoints_mem i⟩).mpr ?_
  rw [nativeChart_point, norm_zero]
  positivity

private theorem nativeSmallDisc_antitone (i : Fin 3) : Antitone (nativeSmallDisc i) := by
  intro n m hnm x hx
  have hxD := nativeSmallDisc_le i m hx
  have h := (mem_nativeSmallDisc i m ⟨x, hxD⟩).mp hx
  refine (mem_nativeSmallDisc i n ⟨x, hxD⟩).mpr (lt_of_lt_of_le h ?_)
  gcongr

/-! ### Sectors at the cusp -/

private theorem cuspOverlap_mono {R S : ℝ} (h : R ≤ S) (e : Fin 2) : cuspOverlap S e ⊆ cuspOverlap R e := by
  fin_cases e <;> exact fun w hw => ⟨lt_of_le_of_lt h hw.1, hw.2⟩

private theorem cuspOverlap_disjoint (R : ℝ) : Disjoint (cuspOverlap R 0) (cuspOverlap R 1) := by
  rw [Set.disjoint_left]
  rintro w ⟨-, h0⟩ ⟨-, h1⟩
  change w.re < 0 at h1
  linarith

private theorem cuspOverlap_le_sector (R : ℝ) (e s : Fin 2) : cuspOverlap R e ⊆ cuspSector R s := by
  intro w hw
  have := (cuspOverlap_cover R).subset (show w ∈ cuspOverlap R 0 ∪ cuspOverlap R 1 by
    fin_cases e
    · exact Or.inl hw
    · exact Or.inr hw)
  fin_cases s
  · exact this.1
  · exact this.2

/-! ### The sectors of the three punctures in the plane -/

private theorem planarSectorOverlap_antitone (i : Fin 3) (e : Fin 2) {n m : ℕ} (h : n ≤ m) :
    planarSectorOverlap i m e ⊆ planarSectorOverlap i n e := by
  have hr : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by gcongr
  fin_cases i
  · exact cuspOverlap_mono (by simp only [cuspRadiusBound]; gcongr) e
  · exact coneSet_mono 0 (radialSectorOverlap_mono hr e)
  · exact coneSet_mono 1 (radialSectorOverlap_mono hr e)

private theorem planarSectorOverlap_disjoint (i : Fin 3) (n : ℕ) :
    Disjoint (planarSectorOverlap i n 0) (planarSectorOverlap i n 1) := by
  fin_cases i
  · exact cuspOverlap_disjoint _
  · rw [Set.disjoint_left]
    intro w h0 h1
    have := radialSectorOverlap_disjoint (1 / ((n : ℝ) + 1))
    rw [disjoint_iff, ← SetLike.coe_set_eq, Opens.coe_inf, Opens.coe_bot] at this
    exact (Set.eq_empty_iff_forall_notMem.mp this) _ ⟨h0.2, h1.2⟩
  · rw [Set.disjoint_left]
    intro w h0 h1
    have := radialSectorOverlap_disjoint (1 / ((n : ℝ) + 1))
    rw [disjoint_iff, ← SetLike.coe_set_eq, Opens.coe_inf, Opens.coe_bot] at this
    exact (Set.eq_empty_iff_forall_notMem.mp this) _ ⟨h0.2, h1.2⟩

/-! ### The common gauge -/

/-- The lifts over the two pieces in the common gauge. -/
private def nativeLift (s : Fin 2) : C(nativePiece s, regularLocus) :=
  ⟨fun x => nativeGauge⁻¹ • pieceLift s x,
    (isQuotientCoveringMap_regularMkOpen.continuous_const_smul _).comp (pieceLift s).continuous⟩

private theorem nativeLift_spec (s : Fin 2) (x : nativePiece s) : regularMkOpen (nativeLift s x) = x.1 := by
  change regularMkOpen (nativeGauge⁻¹ • pieceLift s x) = x.1
  rw [isQuotientCoveringMap_regularMkOpen.map_smul, pieceLift_spec]

/-- The three transitions in the common gauge: `1, a₁⁻¹, (a₁ a₂)⁻¹`. -/
private def nativeTransition : Fin 3 → Γ := ![1, a₁⁻¹, (a₁ * a₂)⁻¹]

private theorem nativeTransition_spec (k : Fin 3) (x : regularOpen) (hx : x ∈ nativeOverlap k) :
    nativeLift 0 ⟨x, upperTwoOpenParabolicGeometry.overlap_le k 0 hx⟩ =
      nativeTransition k • nativeLift 1 ⟨x, upperTwoOpenParabolicGeometry.overlap_le k 1 hx⟩ := by
  change nativeGauge⁻¹ • pieceLift 0 _ = nativeTransition k • nativeGauge⁻¹ • pieceLift 1 _
  rw [rawTransition_spec k x hx, smul_smul, smul_smul]
  congr 1
  obtain ⟨h1, h2⟩ := exists_nativeGauge.choose_spec
  fin_cases k
  · change nativeGauge⁻¹ * rawTransition 0 = 1 * nativeGauge⁻¹
    rw [rawTransition_zero]; group
  · change nativeGauge⁻¹ * rawTransition 1 = a₁⁻¹ * nativeGauge⁻¹
    rw [h1]; unfold nativeGauge; group
  · change nativeGauge⁻¹ * rawTransition 2 = (a₁ * a₂)⁻¹ * nativeGauge⁻¹
    rw [h2]; unfold nativeGauge; group

/-! ### The native coefficient data -/

/-- The reflected marking `a₁ ↦ a₁⁻¹`, `a₂ ↦ a₁ a₂⁻¹ a₁⁻¹`, which inverts `a₁` and `a₁ a₂`. -/
private def nativeTwist : FreeGroup (Fin 2) →* FreeGroup (Fin 2) :=
  FreeGroup.lift ![(FreeGroup.of 0)⁻¹, FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹]

/-- The action of `F₂` on `Hᵇ⁺¹(T⁴; ℤ)` through the reflected marking. -/
private def nativeTwistedAction (b : Fin 2) :
    FreeGroup (Fin 2) →* Multiplicative (TorusCohomology (b.val + 1) ≃+ TorusCohomology (b.val + 1)) :=
  (DistribMulAction.toAddAut (FreeGroup (Fin 2)) (TorusCohomology (b.val + 1))).comp nativeTwist

private theorem nativeTwistedAction_transition (b : Fin 2) (k : Fin 3) (m : TorusCohomology (b.val + 1)) :
    transition (nativeTwistedAction b) k m = nativeTransition k • m := by
  fin_cases k
  · change m = (1 : Γ) • m
    rw [one_smul]
  · change nativeParabolicEndpoint (nativeTwist (FreeGroup.of 0)) • m = a₁⁻¹ • m
    simp [nativeTwist, nativeParabolicEndpoint_of_zero]
  · change nativeParabolicEndpoint (nativeTwist (FreeGroup.of 0 * FreeGroup.of 1)) • m = (a₁ * a₂)⁻¹ • m
    congr 1
    simp only [nativeTwist, map_mul, map_inv, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, nativeParabolicEndpoint_of_zero,
      nativeParabolicEndpoint_of_one]
    group

/-- The coefficient data in the gauge of the two lifts, for the reflected action. -/
private def nativeTwistedCoefficients (b : Fin 2) :
    TwoOpenParabolicCoefficients regularOpen (RegularSheaf 0 b.val) (nativeTwistedAction b)
      upperTwoOpenParabolicGeometry :=
  coverCoefficients regularOpen (RegularSheaf 0 b.val) upperTwoOpenParabolicGeometry regularMkOpen
    isQuotientCoveringMap_regularMkOpen (regularSheafIso 0 b.val) nativeLift nativeLift_spec
    nativeTransition nativeTransition_spec (nativeTwistedAction b) (nativeTwistedAction_transition b)

/-- The additive involution `x ↦ J x` of `ℤʳ` for a matrix with `J² = 1`. -/
private def matrixInvolution {r : ℕ} (J : Matrix (Fin r) (Fin r) ℤ) (hJ : J * J = 1) :
    (Fin r → ℤ) ≃+ (Fin r → ℤ) where
  toFun x := J *ᵥ x
  invFun x := J *ᵥ x
  left_inv x := by simp only [Matrix.mulVec_mulVec, hJ, Matrix.one_mulVec]
  right_inv x := by simp only [Matrix.mulVec_mulVec, hJ, Matrix.one_mulVec]
  map_add' x y := Matrix.mulVec_add J x y

private theorem matrixAction_inv {r : ℕ} (ρ : FreeGroup (Fin 2) →* Multiplicative ((Fin r → ℤ) ≃+ (Fin r → ℤ)))
    (g : FreeGroup (Fin 2)) (M M' : Matrix (Fin r) (Fin r) ℤ) (hM : ∀ x, (ρ g).toAdd x = M *ᵥ x)
    (hMM : M * M' = 1) (x : Fin r → ℤ) : (ρ g⁻¹).toAdd x = M' *ᵥ x := by
  rw [map_inv]
  change (ρ g).toAdd.symm x = M' *ᵥ x
  rw [AddEquiv.symm_apply_eq, hM, Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec]

/-- A matrix action of `F₂` with `a₁ ↦ A`, `a₂ ↦ B` composed with the reflected marking is its
conjugate by an involution `J` with `J A J = A²` and `J B J = A B³ A²`. -/
private theorem twist_intertwine {r : ℕ}
    (ρ : FreeGroup (Fin 2) →* Multiplicative ((Fin r → ℤ) ≃+ (Fin r → ℤ)))
    (A B J : Matrix (Fin r) (Fin r) ℤ) (hA : ∀ x, (ρ (FreeGroup.of 0)).toAdd x = A *ᵥ x)
    (hB : ∀ x, (ρ (FreeGroup.of 1)).toAdd x = B *ᵥ x) (hA3 : A ^ 3 = 1) (hB4 : B ^ 4 = 1)
    (hJ : J * J = 1) (h0 : A ^ 2 = J * A * J) (h1 : A * B ^ 3 * A ^ 2 = J * B * J) :
    ρ.comp nativeTwist = coordinateAction (matrixInvolution J hJ) ρ := by
  have hAi : ∀ x, (ρ (FreeGroup.of 0)⁻¹).toAdd x = A ^ 2 *ᵥ x :=
    matrixAction_inv ρ _ A (A ^ 2) hA (by rw [← pow_succ', hA3])
  have hBi : ∀ x, (ρ (FreeGroup.of 1)⁻¹).toAdd x = B ^ 3 *ᵥ x :=
    matrixAction_inv ρ _ B (B ^ 3) hB (by rw [← pow_succ', hB4])
  apply FreeGroup.ext_hom
  intro i
  apply Multiplicative.toAdd.injective
  apply AddEquiv.ext
  intro x
  change (ρ (nativeTwist (FreeGroup.of i))).toAdd x = J *ᵥ (ρ (FreeGroup.of i)).toAdd (J *ᵥ x)
  fin_cases i
  · change (ρ (FreeGroup.of 0)⁻¹).toAdd x = J *ᵥ (ρ (FreeGroup.of 0)).toAdd (J *ᵥ x)
    rw [hAi, hA, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h0]
  · change (ρ (FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹)).toAdd x =
      J *ᵥ (ρ (FreeGroup.of 1)).toAdd (J *ᵥ x)
    rw [ρ.map_mul, ρ.map_mul]
    change (ρ (FreeGroup.of 0)).toAdd ((ρ (FreeGroup.of 1)⁻¹).toAdd
      ((ρ (FreeGroup.of 0)⁻¹).toAdd x)) = _
    rw [hAi, hBi, hA, hB, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, h1]

/-- The matrix of the reflection on `H¹(T⁴; ℤ)` in the dual coordinates. -/
private def nativeReflectionOne : Matrix (Fin 4) (Fin 4) ℤ :=
  !![-1, 0, 6, 0; 0, -1, 1, 1; 0, 0, 1, 0; 0, 0, 0, 1]

/-- The matrix of the reflection on `H²(T⁴; ℤ)` in the dual coordinates, `∧² J`. -/
private def nativeReflectionTwo : Matrix (Fin 6) (Fin 6) ℤ :=
  !![1, -1, -1, 6, 0, 6; 0, -1, 0, 0, 0, 0; 0, 0, -1, 0, 0, 6; 0, 0, 0, -1, 0, -1;
    0, 0, 0, 0, -1, 1; 0, 0, 0, 0, 0, 1]

private theorem nativeReflectionOne_sq : nativeReflectionOne * nativeReflectionOne = 1 := by decide

private theorem nativeReflectionTwo_sq : nativeReflectionTwo * nativeReflectionTwo = 1 := by decide

/-- The coordinate intertwiner of the reflected and the literal actions. -/
private def nativeIntertwiner : (b : Fin 2) → TorusCohomology (b.val + 1) ≃+ TorusCohomology (b.val + 1)
  | 0 => nativeParabolicOneCoordinate.trans
      ((matrixInvolution nativeReflectionOne nativeReflectionOne_sq).trans nativeParabolicOneCoordinate.symm)
  | 1 => nativeParabolicTwoCoordinate.trans
      ((matrixInvolution nativeReflectionTwo nativeReflectionTwo_sq).trans nativeParabolicTwoCoordinate.symm)

private theorem nativeIntertwiner_spec (b : Fin 2) (g : FreeGroup (Fin 2)) (m : TorusCohomology (b.val + 1)) :
    nativeIntertwiner b ((nativeTwistedAction b g).toAdd m) =
      (DistribMulAction.toAddAut (FreeGroup (Fin 2)) (TorusCohomology (b.val + 1)) g).toAdd
        (nativeIntertwiner b m) := by
  fin_cases b
  · have h := congrArg (fun ρ : FreeGroup (Fin 2) →* _ => (ρ g).toAdd (nativeParabolicOneCoordinate m))
      (twist_intertwine nativeParabolicOneAction T₁ T₂ nativeReflectionOne nativeParabolicOneAction_of_zero
        nativeParabolicOneAction_of_one T₁_pow_three T₂_pow_four nativeReflectionOne_sq
        (by decide) (by decide))
    simp only [MonoidHom.comp_apply] at h
    apply nativeParabolicOneCoordinate.injective
    change nativeParabolicOneCoordinate (nativeParabolicOneCoordinate.symm
        (nativeReflectionOne *ᵥ nativeParabolicOneCoordinate (nativeTwist g • m))) =
      nativeParabolicOneCoordinate (g • nativeParabolicOneCoordinate.symm
        (nativeReflectionOne *ᵥ nativeParabolicOneCoordinate m))
    rw [AddEquiv.apply_symm_apply]
    have h' : (nativeParabolicOneAction (nativeTwist g)).toAdd (nativeParabolicOneCoordinate m) =
        nativeParabolicOneCoordinate (nativeTwist g • m) := by
      change nativeParabolicOneCoordinate (nativeTwist g • nativeParabolicOneCoordinate.symm
        (nativeParabolicOneCoordinate m)) = _
      rw [AddEquiv.symm_apply_apply]
    rw [← h', h]
    change nativeReflectionOne *ᵥ (nativeReflectionOne *ᵥ nativeParabolicOneCoordinate (g •
      nativeParabolicOneCoordinate.symm (nativeReflectionOne *ᵥ nativeParabolicOneCoordinate m))) = _
    rw [Matrix.mulVec_mulVec, nativeReflectionOne_sq, Matrix.one_mulVec]
  · have h := congrArg (fun ρ : FreeGroup (Fin 2) →* _ => (ρ g).toAdd (nativeParabolicTwoCoordinate m))
      (twist_intertwine nativeParabolicTwoAction (wedge2 T₁) (wedge2 T₂) nativeReflectionTwo
        nativeParabolicTwoAction_of_zero nativeParabolicTwoAction_of_one wedge2_T₁_pow_three
        wedge2_T₂_pow_four nativeReflectionTwo_sq
        (by rw [wedge2_T₁]; decide) (by rw [wedge2_T₁, wedge2_T₂]; decide))
    simp only [MonoidHom.comp_apply] at h
    apply nativeParabolicTwoCoordinate.injective
    change nativeParabolicTwoCoordinate (nativeParabolicTwoCoordinate.symm
        (nativeReflectionTwo *ᵥ nativeParabolicTwoCoordinate (nativeTwist g • m))) =
      nativeParabolicTwoCoordinate (g • nativeParabolicTwoCoordinate.symm
        (nativeReflectionTwo *ᵥ nativeParabolicTwoCoordinate m))
    rw [AddEquiv.apply_symm_apply]
    have h' : (nativeParabolicTwoAction (nativeTwist g)).toAdd (nativeParabolicTwoCoordinate m) =
        nativeParabolicTwoCoordinate (nativeTwist g • m) := by
      change nativeParabolicTwoCoordinate (nativeTwist g • nativeParabolicTwoCoordinate.symm
        (nativeParabolicTwoCoordinate m)) = _
      rw [AddEquiv.symm_apply_apply]
    rw [← h', h]
    change nativeReflectionTwo *ᵥ (nativeReflectionTwo *ᵥ nativeParabolicTwoCoordinate (g •
      nativeParabolicTwoCoordinate.symm (nativeReflectionTwo *ᵥ nativeParabolicTwoCoordinate m))) = _
    rw [Matrix.mulVec_mulVec, nativeReflectionTwo_sq, Matrix.one_mulVec]

#print axioms ballHomeo_apply
#print axioms ballHomeo_norm
#print axioms coneModelChart_apply
#print axioms isOpen_cuspExterior
#print axioms cuspModelChart_infty
#print axioms cuspModelChart_coe
#print axioms mem_regularPlaneOpen
#print axioms mem_nativeOpen
#print axioms cuspExterior_iff
#print axioms nativeDiscModel_disjoint
#print axioms nativeDisc_disjoint
#print axioms nativeSmallDisc_mem
#print axioms nativeSmallDisc_antitone
#print axioms cuspOverlap_mono
#print axioms cuspOverlap_disjoint
#print axioms cuspOverlap_le_sector
#print axioms planarSectorOverlap_antitone
#print axioms planarSectorOverlap_disjoint
#print axioms nativeLift
#print axioms nativeLift_spec
#print axioms nativeTransition
#print axioms nativeTransition_spec
#print axioms nativeTwist
#print axioms nativeTwistedAction
#print axioms nativeTwistedAction_transition
#print axioms nativeTwistedCoefficients
#print axioms matrixInvolution
#print axioms matrixAction_inv
#print axioms twist_intertwine
#print axioms nativeReflectionOne
#print axioms nativeReflectionTwo
#print axioms nativeReflectionOne_sq
#print axioms nativeReflectionTwo_sq
#print axioms nativeIntertwiner
#print axioms nativeIntertwiner_spec

end Center.Native.Homology
