/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularCochains.DualEvaluation.CoefficientNormalization
import Lib.AlgebraicTopology.SingularHomology.TorusExterior
import Center.Native.TorusCohomologyAction
import Center.Native.LatticeTableHigher
import Center.Native.RegularLocalSystem

/-!
# The `Γ`-invariants of the cohomology of the fibre torus: `Hᵇ(T⁴; ℤ)^Γ ≅ ℤ` for `b = 1, 2, 3`

The `Γ`-module `Hᵇ(T⁴; ℤ)` of `Center/Native/TorusCohomologyAction.lean` (contragredient pullback
along the torus action) is identified with the paper's `∧ᵇ V` with the monodromies `∧ᵇ T_i`:

* the universal coefficient theorem (`Lib/AlgebraicTopology/SingularCochains/DualEvaluation/`)
  makes `Hᵇ(T⁴; ℤ) ≅ Hom(H_b(T⁴), ℤ)`, naturally — the action is the dual of the pushforward along
  `torusAction g⁻¹` (`torusCohomologyDual_smul`);
* the torus action is affine, `x ↦ A_g x + c_g`, and translations act trivially on homology, so
  the pushforward is that of the linear map `torusMatrixMap A_g`
  (`singularHomologyMap_torusActionMap`);
* `H_b((S¹)⁴) ≅ ∧ᵇ ℤ⁴` with `torusMatrixMap A` acting by the `b × b` minors of `A`
  (`Lib/AlgebraicTopology/SingularHomology/TorusExterior.lean`), so in dual coordinates
  the pullback along aᵢ⁻¹, hence the Γ-action of aᵢ, is the transpose of the minor matrix of `A_i⁻¹`, i.e. the minor matrix of
  the contragredient `T_i = (A_i⁻¹)ᵗ` (`Center/Native/Lattice.lean`): the paper's `∧ᵇ T_i`;
* invariance under `Γ = ⟨a₁, a₂⟩` is invariance under the two generators, and the lattice tables
  `Center/Native/LatticeTable*.lean` (Lemma 4.3) compute the invariants `ℤγ`, `ℤq`, `ℤγuw`.

Hence **`Hᵇ(T⁴; ℤ)^Γ ≃+ ℤ` for `b = 1, 2, 3`** (`torusInvariantsEquivInt`), the algebraic half of
step (i) of P9's left-edge coordinates.

Everything in this module is proved.
-/

open CategoryTheory Topology
open PeriodTorusHigherHomology SingularMayerVietoris
open scoped Matrix

noncomputable section

namespace Center.Native

/-! ## The universal coefficient theorem for the torus -/

/-- The integral homology of the fibre torus. -/
abbrev TorusHomology (b : ℕ) : Type := SingularHomology (Torus 4) b

instance torusHomology_free (b : ℕ) : Module.Free ℤ (TorusHomology b) :=
  productTorus_homology_free 4 b

instance torusHomology_projective (b : ℕ) : Module.Projective ℤ (TorusHomology b) :=
  Module.Projective.of_free

/-- The UCT evaluation `H^{n+1}(T⁴; ℤ) → Hom(H_{n+1}(T⁴), ℤ)`, an isomorphism since the homology
of the torus is free. -/
def torusCohomologyDual (n : ℕ) :
    TorusCohomology (n + 1) ≃+ Module.Dual ℤ (TorusHomology (n + 1)) :=
  letI : Module.Projective ℤ ((AlgebraicTopology.SingularCochains.chains (Torus 4)).homology n) :=
    torusHomology_projective n
  letI : IsIso (AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT.uliftIntCohomologyEvaluation
      (AlgebraicTopology.SingularCochains.chains (Torus 4)) n) :=
    AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT.singularUliftIntCohomologyEvaluation_isIso_of_projective
      (Torus 4) n
  (asIso (AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT.uliftIntCohomologyEvaluation
    (AlgebraicTopology.SingularCochains.chains (Torus 4)) n)).addCommGroupIsoToAddEquiv

/-- The UCT evaluation is natural: the pullback along `φ` on cohomology is precomposition with
the pushforward along `φ` on homology. -/
theorem torusCohomologyDual_pullback (n : ℕ) (φ : C(Torus 4, Torus 4))
    (m : TorusCohomology (n + 1)) :
    torusCohomologyDual n
        ((HomologicalComplex.homologyMap
          (AlgebraicTopology.SingularCochains.pullback IntCoeff φ) (n + 1)) m) =
      (torusCohomologyDual n m).comp (singularHomologyMap φ (n + 1)) := by
  have h := ConcreteCategory.congr_hom
    (AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT.uliftIntCohomologyEvaluation_natural
      (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom φ)) n) m
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
  exact h

/-- The action of `g` on cohomology, read through the UCT: precomposition with the pushforward
along `torusAction g⁻¹`. -/
theorem torusCohomologyDual_smul (n : ℕ) (g : Γ) (m : TorusCohomology (n + 1)) :
    torusCohomologyDual n (g • m) =
      (torusCohomologyDual n m).comp (singularHomologyMap (torusActionMap g⁻¹) (n + 1)) :=
  torusCohomologyDual_pullback n (torusActionMap g⁻¹) m

/-! ## The torus action on homology is the linear action -/

/-- `torusAction g` is the linear map of `A_g` followed by a translation. -/
theorem torusActionMap_eq (g : Γ) :
    ∃ c : Torus 4, torusActionMap g =
      (rightTranslation c).comp (torusMatrixMap (paperData.linRep g : Matrix (Fin 4) (Fin 4) ℤ)) := by
  obtain ⟨e, c, he⟩ := exists_deck_lift g
  refine ⟨toTorus c, ?_⟩
  apply ContinuousMap.ext
  intro x
  obtain ⟨y, rfl⟩ := toTorus_surjective x
  simp only [torusActionMap_apply, ContinuousMap.comp_apply, rightTranslation_apply]
  rw [← he.2 y, toTorus_add]
  congr 1
  change toTorus ((paperData.linRepReal g).mulVec y) =
    torusMatrixMap (paperData.linRep g : Matrix (Fin 4) (Fin 4) ℤ) (coordinateProjection 4 y)
  rw [torusMatrixMap_coordinateProjection]
  rfl

/-- Translations act trivially on homology, so `torusAction g` acts on `H_b(T⁴)` as the linear
map of its matrix `A_g`. -/
theorem singularHomologyMap_torusActionMap (g : Γ) (b : ℕ) :
    singularHomologyMap (torusActionMap g) b =
      singularHomologyMap (torusMatrixMap (paperData.linRep g : Matrix (Fin 4) (Fin 4) ℤ)) b := by
  obtain ⟨c, hc⟩ := torusActionMap_eq g
  rw [hc, SingularHomology.singularHomologyMap_comp,
    rightTranslation_singularHomologyMap (G := Torus 4) c b, LinearMap.id_comp]

/-! ## Invariance under the generators -/

/-- Invariance under `Γ` is invariance under the two generators `a₁, a₂`. -/
theorem mem_torusInvariants_iff (n : ℕ) (m : TorusCohomology (n + 1)) :
    m ∈ TorusInvariants n ↔ a₁ • m = m ∧ a₂ • m = m := by
  constructor
  · intro h
    exact ⟨h a₁, h a₂⟩
  · rintro ⟨h₁, h₂⟩ g
    have hpow : ∀ (x : Γ), x • m = m → ∀ k : ℕ, x ^ k • m = m := by
      intro x hx k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, mul_smul, hx, ih]
    induction g using Monoid.Coprod.induction_on with
    | inl k =>
      have e : Monoid.Coprod.inl k = a₁ ^ k.toAdd.val := by
        conv_lhs => rw [Multiplicative.zmod_eq_pow k]
        rw [map_pow]; rfl
      rw [e]; exact hpow a₁ h₁ _
    | inr k =>
      have e : Monoid.Coprod.inr k = a₂ ^ k.toAdd.val := by
        conv_lhs => rw [Multiplicative.zmod_eq_pow k]
        rw [map_pow]; rfl
      rw [e]; exact hpow a₂ h₂ _
    | mul x y hx hy => rw [mul_smul, hy, hx]

theorem linRep_a₁_inv : (paperData.linRep a₁⁻¹ : Matrix (Fin 4) (Fin 4) ℤ) = A₁ ^ 2 := by
  rw [map_inv, LatticeData.linRep_a₁]; rfl

theorem linRep_a₂_inv : (paperData.linRep a₂⁻¹ : Matrix (Fin 4) (Fin 4) ℤ) = A₂ ^ 3 := by
  rw [map_inv, LatticeData.linRep_a₂]; rfl

/-! ## Coordinates on the dual and the matrix form of the invariance -/

section Coordinates

variable {r : ℕ} {b : ℕ} (coords : TorusHomology b ≃ₗ[ℤ] (Fin r → ℤ))

/-- Dual coordinates: a functional on `H_b(T⁴)` as an integer vector, `φ ↦ (φ (coords⁻¹ eᵢ))ᵢ`. -/
def dualCoords : Module.Dual ℤ (TorusHomology b) ≃ₗ[ℤ] (Fin r → ℤ) :=
  coords.dualMap.symm.trans (Pi.basisFun ℤ (Fin r)).dualBasis.equivFun

theorem dualCoords_apply (φ : Module.Dual ℤ (TorusHomology b)) (i : Fin r) :
    dualCoords coords φ i = φ (coords.symm (Pi.single i 1)) := by
  simp [dualCoords, Module.Basis.equivFun_apply, Module.Basis.dualBasis_repr]

theorem dualCoords_symm_apply (z : Fin r → ℤ) (a : TorusHomology b) :
    (dualCoords coords).symm z a = z ⬝ᵥ coords a := by
  simp only [dualCoords, LinearEquiv.trans_symm, LinearEquiv.trans_apply, LinearEquiv.symm_symm,
    LinearEquiv.dualMap_apply,
    Module.Basis.equivFun_symm_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    Module.Basis.coe_dualBasis, Module.Basis.coord_apply, Pi.basisFun_repr, smul_eq_mul]
  rfl

/-- For a linear map `H_b → H_b` with matrix `E` in the coordinates, a functional is invariant
under precomposition iff its coordinate vector is fixed by `Eᵀ`. -/
theorem comp_eq_self_iff (f : TorusHomology b →ₗ[ℤ] TorusHomology b)
    (E : Matrix (Fin r) (Fin r) ℤ) (hE : ∀ a, coords (f a) = E *ᵥ coords a)
    (φ : Module.Dual ℤ (TorusHomology b)) :
    φ.comp f = φ ↔ Eᵀ *ᵥ dualCoords coords φ = dualCoords coords φ := by
  set z := dualCoords coords φ with hz
  have hφ : φ = (dualCoords coords).symm z := by rw [hz, LinearEquiv.symm_apply_apply]
  have hcomp : φ.comp f = (dualCoords coords).symm (z ᵥ* E) := by
    ext a
    rw [LinearMap.comp_apply, hφ, dualCoords_symm_apply, dualCoords_symm_apply, hE,
      Matrix.dotProduct_mulVec]
  rw [hcomp, hφ, (dualCoords coords).symm.injective.eq_iff, Matrix.mulVec_transpose]

end Coordinates

/-- The invariants, in dual coordinates: given `coords : H_b ≃ ℤʳ` with `torusMatrixMap A` acting
by `E A`, a class is `Γ`-invariant iff its dual coordinate vector is fixed by the transposes of
`E (A₁²)` and `E (A₂³)` (the matrices of `a₁⁻¹`, `a₂⁻¹`). -/
theorem mem_torusInvariants_iff_coords {r : ℕ} (n : ℕ)
    (coords : TorusHomology (n + 1) ≃ₗ[ℤ] (Fin r → ℤ))
    (E : Matrix (Fin 4) (Fin 4) ℤ → Matrix (Fin r) (Fin r) ℤ)
    (hE : ∀ A a, coords (singularHomologyMap (torusMatrixMap A) (n + 1) a) = E A *ᵥ coords a)
    (m : TorusCohomology (n + 1)) :
    m ∈ TorusInvariants n ↔
      (E (A₁ ^ 2))ᵀ *ᵥ dualCoords coords (torusCohomologyDual n m) =
          dualCoords coords (torusCohomologyDual n m) ∧
        (E (A₂ ^ 3))ᵀ *ᵥ dualCoords coords (torusCohomologyDual n m) =
          dualCoords coords (torusCohomologyDual n m) := by
  rw [mem_torusInvariants_iff]
  have key : ∀ (g : Γ) (M : Matrix (Fin 4) (Fin 4) ℤ),
      (paperData.linRep g⁻¹ : Matrix (Fin 4) (Fin 4) ℤ) = M →
      (g • m = m ↔ (E M)ᵀ *ᵥ dualCoords coords (torusCohomologyDual n m) =
        dualCoords coords (torusCohomologyDual n m)) := by
    intro g M hM
    rw [← (torusCohomologyDual n).injective.eq_iff, torusCohomologyDual_smul,
      singularHomologyMap_torusActionMap, hM]
    exact comp_eq_self_iff coords _ (E M) (hE M) _
  rw [key a₁ (A₁ ^ 2) linRep_a₁_inv, key a₂ (A₂ ^ 3) linRep_a₂_inv]

/-! ## The three degrees -/

/-- The vectors fixed by two matrices, as an additive subgroup. -/
def fixedVectors {r : ℕ} (M N : Matrix (Fin r) (Fin r) ℤ) : AddSubgroup (Fin r → ℤ) where
  carrier := {z | M *ᵥ z = z ∧ N *ᵥ z = z}
  zero_mem' := by simp
  add_mem' := by
    rintro z w ⟨hz₁, hz₂⟩ ⟨hw₁, hw₂⟩
    exact ⟨by rw [Matrix.mulVec_add, hz₁, hw₁], by rw [Matrix.mulVec_add, hz₂, hw₂]⟩
  neg_mem' := by
    rintro z ⟨hz₁, hz₂⟩
    exact ⟨by rw [Matrix.mulVec_neg, hz₁], by rw [Matrix.mulVec_neg, hz₂]⟩

theorem mem_fixedVectors_iff {r : ℕ} (M N : Matrix (Fin r) (Fin r) ℤ) (z : Fin r → ℤ) :
    z ∈ fixedVectors M N ↔ M *ᵥ z = z ∧ N *ᵥ z = z := Iff.rfl

/-- The additive equivalence of the invariants with the fixed vectors of `E (A₁²)ᵀ`, `E (A₂³)ᵀ`. -/
def torusInvariantsEquivVectors {r : ℕ} (n : ℕ)
    (coords : TorusHomology (n + 1) ≃ₗ[ℤ] (Fin r → ℤ))
    (E : Matrix (Fin 4) (Fin 4) ℤ → Matrix (Fin r) (Fin r) ℤ)
    (hE : ∀ A a, coords (singularHomologyMap (torusMatrixMap A) (n + 1) a) = E A *ᵥ coords a) :
    TorusInvariants n ≃+ fixedVectors (E (A₁ ^ 2))ᵀ (E (A₂ ^ 3))ᵀ :=
  let F : TorusCohomology (n + 1) ≃+ (Fin r → ℤ) :=
    (torusCohomologyDual n).trans (dualCoords coords).toAddEquiv
  { toFun := fun m => ⟨F m.1, (mem_torusInvariants_iff_coords n coords E hE m.1).mp m.2⟩
    invFun := fun z => ⟨F.symm z.1, (mem_torusInvariants_iff_coords n coords E hE _).mpr
      (by
        change (E (A₁ ^ 2))ᵀ *ᵥ F (F.symm z.1) = F (F.symm z.1) ∧
          (E (A₂ ^ 3))ᵀ *ᵥ F (F.symm z.1) = F (F.symm z.1)
        rw [F.apply_symm_apply]
        exact z.2)⟩
    left_inv := fun m => by simp
    right_inv := fun z => by simp
    map_add' := fun m m' => by
      apply Subtype.ext
      exact F.map_add m.1 m'.1 }

/-- Minors commute with transposition. -/
theorem exteriorSquare_transpose (A : Matrix (Fin 4) (Fin 4) ℤ) :
    (LocalSystemMatrices.exteriorSquare A)ᵀ = LocalSystemMatrices.exteriorSquare Aᵀ := by
  ext i j
  change (A.submatrix (LocalSystemMatrices.pairIndices j) (LocalSystemMatrices.pairIndices i)).det =
    (Aᵀ.submatrix (LocalSystemMatrices.pairIndices i) (LocalSystemMatrices.pairIndices j)).det
  rw [← Matrix.transpose_submatrix, Matrix.det_transpose]

theorem exteriorCube_transpose (A : Matrix (Fin 4) (Fin 4) ℤ) :
    (LocalSystemMatrices.exteriorCube A)ᵀ = LocalSystemMatrices.exteriorCube Aᵀ := by
  ext i j
  change (A.submatrix (LocalSystemMatrices.tripleIndices j) (LocalSystemMatrices.tripleIndices i)).det =
    (Aᵀ.submatrix (LocalSystemMatrices.tripleIndices i) (LocalSystemMatrices.tripleIndices j)).det
  rw [← Matrix.transpose_submatrix, Matrix.det_transpose]

/-- `T₁ = (A₁²)ᵀ`, `T₂ = (A₂³)ᵀ`: the contragredients. -/
theorem T₁_eq : T₁ = (A₁ ^ 2)ᵀ := by decide
theorem T₂_eq : T₂ = (A₂ ^ 3)ᵀ := by decide

theorem wedge2_eq_exteriorSquare (T : Matrix (Fin 4) (Fin 4) ℤ) :
    wedge2 T = LocalSystemMatrices.exteriorSquare T := by
  ext i j
  rw [wedge2, Matrix.of_apply, LocalSystemMatrices.exteriorSquare, Matrix.det_fin_two]
  fin_cases i <;> fin_cases j <;> simp [pairIndex, LocalSystemMatrices.pairIndices]

theorem wedge3_eq_exteriorCube (T : Matrix (Fin 4) (Fin 4) ℤ) :
    wedge3 T = LocalSystemMatrices.exteriorCube T := by
  ext i j
  rw [wedge3, Matrix.of_apply, LocalSystemMatrices.exteriorCube, Matrix.det_fin_three]
  fin_cases i <;> fin_cases j <;> simp [tripleIndex, LocalSystemMatrices.tripleIndices] <;> ring

theorem fixed_iff_sub_mulVec {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ) (z : Fin r → ℤ) :
    M *ᵥ z = z ↔ (M - 1) *ᵥ z = 0 := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]

/-- The fixed vectors of two matrices whose joint fixed set is a line `ℤ v` with `v i₀ = 1`, as
`ℤ`. -/
def fixedVectorsEquivInt {r : ℕ} (M N : Matrix (Fin r) (Fin r) ℤ) (v : Fin r → ℤ) (i₀ : Fin r)
    (hv : v i₀ = 1) (h : ∀ z, ((M - 1) *ᵥ z = 0 ∧ (N - 1) *ᵥ z = 0) ↔ ∃ a : ℤ, z = a • v) :
    fixedVectors M N ≃+ ℤ where
  toFun z := z.1 i₀
  invFun a := ⟨a • v, by
    rw [mem_fixedVectors_iff, fixed_iff_sub_mulVec, fixed_iff_sub_mulVec]
    exact (h _).mpr ⟨a, rfl⟩⟩
  left_inv z := by
    obtain ⟨a, ha⟩ := (h z.1).mp (by
      rw [← fixed_iff_sub_mulVec, ← fixed_iff_sub_mulVec]
      exact z.2)
    apply Subtype.ext
    simp only [ha, Pi.smul_apply, hv, smul_eq_mul, mul_one]
  right_inv a := by simp [hv]
  map_add' z w := by simp

theorem vγ_zero : vγ 0 = 1 := by decide
theorem q_three : q 3 = 1 := by decide
theorem γuw_zero : γuw 0 = 1 := by decide

theorem fixedVectors_one_eq :
    fixedVectors (A₁ ^ 2)ᵀ (A₂ ^ 3)ᵀ = fixedVectors T₁ T₂ := by
  rw [← T₁_eq, ← T₂_eq]

theorem fixedVectors_two_eq :
    fixedVectors (LocalSystemMatrices.exteriorSquare (A₁ ^ 2))ᵀ
        (LocalSystemMatrices.exteriorSquare (A₂ ^ 3))ᵀ =
      fixedVectors (wedge2 T₁) (wedge2 T₂) := by
  rw [exteriorSquare_transpose, exteriorSquare_transpose, ← T₁_eq, ← T₂_eq,
    ← wedge2_eq_exteriorSquare, ← wedge2_eq_exteriorSquare]

theorem fixedVectors_three_eq :
    fixedVectors (LocalSystemMatrices.exteriorCube (A₁ ^ 2))ᵀ
        (LocalSystemMatrices.exteriorCube (A₂ ^ 3))ᵀ =
      fixedVectors (wedge3 T₁) (wedge3 T₂) := by
  rw [exteriorCube_transpose, exteriorCube_transpose, ← T₁_eq, ← T₂_eq,
    ← wedge3_eq_exteriorCube, ← wedge3_eq_exteriorCube]

/-- **`H¹(T⁴; ℤ)^Γ ≃+ ℤ`** (generated by the class `γ`). -/
def torusInvariantsOneEquivInt : TorusInvariants 0 ≃+ ℤ :=
  ((torusInvariantsEquivVectors 0 (coordinateH1Equiv 4).symm (fun A => A) (fun A a => by
    obtain ⟨v, rfl⟩ := (coordinateH1Equiv 4).surjective a
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_eq, singularHomologyMap_one]
    exact coordinateH1_matrix_natural A v)).trans
    (AddEquiv.addSubgroupCongr fixedVectors_one_eq)).trans
    (fixedVectorsEquivInt T₁ T₂ vγ 0 vγ_zero fun z => by
      rw [← fixed_iff_sub_mulVec, ← fixed_iff_sub_mulVec]; exact invariant_iff z)

/-- **`H²(T⁴; ℤ)^Γ ≃+ ℤ`** (generated by the class `q = uw + 6γδ`). -/
def torusInvariantsTwoEquivInt : TorusInvariants 1 ≃+ ℤ :=
  ((torusInvariantsEquivVectors 1 coordinateTorusH2Coordinates LocalSystemMatrices.exteriorSquare
    (fun A a => coordinateTorusH2Coordinates_matrix A a)).trans
    (AddEquiv.addSubgroupCongr fixedVectors_two_eq)).trans
    (fixedVectorsEquivInt (wedge2 T₁) (wedge2 T₂) q 3 q_three wedge2_invariant_iff)

/-- **`H³(T⁴; ℤ)^Γ ≃+ ℤ`** (generated by the class `γuw`). -/
def torusInvariantsThreeEquivInt : TorusInvariants 2 ≃+ ℤ :=
  ((torusInvariantsEquivVectors 2 coordinateTorusH3Coordinates LocalSystemMatrices.exteriorCube
    (fun A a => coordinateTorusH3Coordinates_matrix A a)).trans
    (AddEquiv.addSubgroupCongr fixedVectors_three_eq)).trans
    (fixedVectorsEquivInt (wedge3 T₁) (wedge3 T₂) γuw 0 γuw_zero wedge3_invariant_iff)

/-- **`Hᵇ(T⁴; ℤ)^Γ ≃+ ℤ` for `b = 1, 2, 3`** (Lemma 4.3: `ℤγ`, `ℤq`, `ℤγuw`). -/
def torusInvariantsEquivInt : ∀ i : Fin 3, TorusInvariants i ≃+ ℤ
  | 0 => torusInvariantsOneEquivInt
  | 1 => torusInvariantsTwoEquivInt
  | 2 => torusInvariantsThreeEquivInt

/-- **Step (i) of the left-edge coordinates**: the global sections of `R^{i+1} f_* ℤ` over the regular
locus `B° ⊆ S²` are `ℤ` for `i + 1 = 1, 2, 3`, for every framing `ℓ`: `Γ(B°, Rᵇ f_* ℤ) ≃+ Hᵇ(T⁴; ℤ)^Γ ≃+ ℤ`
(the paper's Lemma 4.7 over the regular locus: `ℤγ`, `ℤq`, `ℤγuw`). -/
def regularSectionsEquivInt (ℓ : ℤ) (i : Fin 3) : RegularSections ℓ i ≃+ ℤ :=
  (regularSectionsEquivInvariants ℓ i).trans (torusInvariantsEquivInt i)

end Center.Native

end
