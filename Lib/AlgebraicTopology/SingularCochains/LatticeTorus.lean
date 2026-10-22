/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularCochains.TorusExterior
import Lib.RepresentationTheory.CyclicIntegralAlgebra

/-!
# Affine torus maps and intrinsic lattice tori

Affine maps `x ↦ Lx + [a]` of tori are homotopic to their linear parts, so the exterior marking
is natural for them as well.  For a finite free lattice `Λ` the torus `T_Λ = (ℝ ⊗ Λ)/Λ` carries
the intrinsic marking `Λ*(Hom(Λ, ℤ)) ≅ H*(T_Λ; ℤ)` by the characters `χ_ξ`, contravariant in
lattice maps through the dual map.

For a surjective character `χ : L → ℤ` the torus of `ker χ` is the kernel of the circle character
of `χ` (split `L = ker χ ⊕ ℤ v` with `χ v = 1`), and an automorphism `B` with `χ B = χ`
restricts to `ker χ` with the same determinant.
-/

noncomputable section
universe u v w
open CategoryTheory AlgebraicTopology
open scoped BigOperators Matrix DirectSum TensorProduct
open Topology
open scoped ContinuousMap

namespace SingularIntegralCohomology
open _root_.SingularIntegralCohomology AlgebraicTopology.SingularCochains

/-! ## Affine torus maps -/

/-- The straight-line homotopy `t ↦ Lx + [t a]` from the linear to the affine torus map. -/
def affineTorusHomotopy {m n : ℕ} (L : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℝ) :
    ContinuousMap.Homotopy (torusMap L).hom (affineTorusMap L a).hom where
  toFun p := torusMap L p.2 + fun j => (((p.1 : ℝ) * a j : ℝ) : AddCircle (1 : ℝ))
  continuous_toFun := by
    refine ((torusMap L).hom.continuous.comp continuous_snd).add ?_
    exact continuous_pi fun j => (AddCircle.continuous_mk' (1 : ℝ)).comp
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
  map_zero_left x := by
    change torusMap L x + (fun j => (((0 : ℝ) * a j : ℝ) : AddCircle (1 : ℝ))) = torusMap L x
    rw [add_eq_left]
    funext j
    simp only [zero_mul, AddCircle.coe_zero]
    rfl
  map_one_left x := by
    change torusMap L x + (fun j => (((1 : ℝ) * a j : ℝ) : AddCircle (1 : ℝ))) =
      torusMap L x + fun j => (a j : AddCircle (1 : ℝ))
    simp

theorem pullback_affine {m n : ℕ} (L : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℝ) (r : ℕ) :
    pullback (affineTorusMap L a) r = pullback (torusMap L) r :=
  (pullback_homotopy (affineTorusHomotopy L a) r).symm

/-- Maps with equal pullbacks in every degree have equal total pullbacks. -/
theorem totalPullback_congr {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (h : ∀ r, pullback f r = pullback g r) : totalPullback f = totalPullback g := by
  apply AlgHom.ext
  intro x
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]
  | of r y => rw [totalPullback_of, totalPullback_of, h r]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem marking_affine {m n : ℕ} (L : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℝ)
    (x : ExteriorAlgebra ℤ (Fin m → ℤ)) :
    totalPullback (affineTorusMap L a) (marking m x) =
      marking n (ExteriorAlgebra.map (Matrix.toLin' L.transpose) x) := by
  rw [totalPullback_congr (pullback_affine L a), marking_natural]

/-! ## Lattice tori -/

/-- The real vector space `ℝ ⊗ Λ` of a lattice. -/
abbrev LatticeReal (Λ : Type) [AddCommGroup Λ] : Type := ℝ ⊗[ℤ] Λ

/-- The canonical (finite-dimensional) module topology on `ℝ ⊗ Λ`. -/
instance latticeRealTopology (Λ : Type) [AddCommGroup Λ] : TopologicalSpace (LatticeReal Λ) :=
  moduleTopology ℝ (LatticeReal Λ)

instance latticeReal_isModuleTopology (Λ : Type) [AddCommGroup Λ] :
    IsModuleTopology ℝ (LatticeReal Λ) := ⟨rfl⟩

instance latticeReal_topologicalAddGroup (Λ : Type) [AddCommGroup Λ] :
    IsTopologicalAddGroup (LatticeReal Λ) :=
  IsModuleTopology.topologicalAddGroup ℝ _

/-- The lattice `Λ ⊂ ℝ ⊗ Λ`, `l ↦ 1 ⊗ l`. -/
def latticeEmbedding (Λ : Type) [AddCommGroup Λ] : Λ →+ LatticeReal Λ :=
  (TensorProduct.mk ℤ ℝ Λ 1).toAddMonoidHom

/-- The lattice torus `T_Λ = (ℝ ⊗ Λ)/Λ`. -/
abbrev latticeTorus (Λ : Type) [AddCommGroup Λ] : TopCat.{0} :=
  TopCat.of (LatticeReal Λ ⧸ (latticeEmbedding Λ).range)

/-- The real extension `ℝ ⊗ Λ → ℝ` of a lattice functional. -/
def latticeFunctional {Λ : Type} [AddCommGroup Λ] (ξ : Module.Dual ℤ Λ) : LatticeReal Λ →ₗ[ℝ] ℝ :=
  (TensorProduct.AlgebraTensorModule.rid ℤ ℝ ℝ).toLinearMap ∘ₗ LinearMap.baseChange ℝ ξ

theorem latticeFunctional_tmul {Λ : Type} [AddCommGroup Λ] (ξ : Module.Dual ℤ Λ) (r : ℝ) (l : Λ) :
    latticeFunctional ξ (r ⊗ₜ[ℤ] l) = r * (ξ l : ℝ) := by
  rw [latticeFunctional, LinearMap.comp_apply, LinearMap.baseChange_tmul]
  change (ξ l) • r = _
  rw [zsmul_eq_mul, mul_comm]

/-- The character of a lattice functional on the real space, reduced modulo `ℤ`. -/
def latticeCharacterLift {Λ : Type} [AddCommGroup Λ] (ξ : Module.Dual ℤ Λ) :
    LatticeReal Λ →+ AddCircle (1 : ℝ) :=
  (QuotientAddGroup.mk' _).comp (latticeFunctional ξ).toAddMonoidHom

theorem latticeCharacterLift_lattice {Λ : Type} [AddCommGroup Λ] (ξ : Module.Dual ℤ Λ) :
    (latticeEmbedding Λ).range ≤ (latticeCharacterLift ξ).ker := by
  rintro _ ⟨l, rfl⟩
  change (((latticeFunctional ξ) ((1 : ℝ) ⊗ₜ[ℤ] l) : ℝ) : AddCircle (1 : ℝ)) = 0
  rw [latticeFunctional_tmul, one_mul]
  exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨ξ l, by simp⟩

/-- The circle character `χ_ξ : T_Λ → S¹` of `ξ ∈ Hom(Λ, ℤ)`. -/
def latticeCharacter {Λ : Type} [AddCommGroup Λ] (ξ : Module.Dual ℤ Λ) : latticeTorus Λ ⟶ circle :=
  TopCat.ofHom ⟨QuotientAddGroup.lift _ (latticeCharacterLift ξ) (latticeCharacterLift_lattice ξ), by
    apply (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr
    exact (AddCircle.continuous_mk' (1 : ℝ)).comp
      (IsModuleTopology.continuous_of_linearMap (latticeFunctional ξ))⟩

theorem latticeCharacter_tmul {Λ : Type} [AddCommGroup Λ] (ξ : Module.Dual ℤ Λ) (r : ℝ) (l : Λ) :
    latticeCharacter ξ (QuotientAddGroup.mk (r ⊗ₜ[ℤ] l)) =
      ((r * (ξ l : ℝ) : ℝ) : AddCircle (1 : ℝ)) := by
  change ((latticeFunctional ξ (r ⊗ₜ[ℤ] l) : ℝ) : AddCircle (1 : ℝ)) = _
  rw [latticeFunctional_tmul]

theorem latticeTorusMap_le {Λ Λ' : Type} [AddCommGroup Λ] [AddCommGroup Λ'] (f : Λ →ₗ[ℤ] Λ') :
    (latticeEmbedding Λ).range ≤
      ((latticeEmbedding Λ').range).comap (f.baseChange ℝ).toAddMonoidHom := by
  rintro _ ⟨l, rfl⟩
  exact ⟨f l, (LinearMap.baseChange_tmul f (1 : ℝ) l).symm⟩

/-- The torus map `T_Λ → T_Λ'` of a lattice map. -/
def latticeTorusMap {Λ Λ' : Type} [AddCommGroup Λ] [AddCommGroup Λ']
    (f : Λ →ₗ[ℤ] Λ') : latticeTorus Λ ⟶ latticeTorus Λ' :=
  TopCat.ofHom ⟨QuotientAddGroup.map _ _ (f.baseChange ℝ).toAddMonoidHom (latticeTorusMap_le f), by
    apply (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr
    exact (QuotientAddGroup.continuous_mk).comp
      (IsModuleTopology.continuous_of_linearMap (f.baseChange ℝ))⟩

theorem latticeTorusMap_tmul {Λ Λ' : Type} [AddCommGroup Λ] [AddCommGroup Λ']
    (f : Λ →ₗ[ℤ] Λ') (r : ℝ) (l : Λ) :
    latticeTorusMap f (QuotientAddGroup.mk (r ⊗ₜ[ℤ] l)) =
      QuotientAddGroup.mk (r ⊗ₜ[ℤ] f l) := by
  change QuotientAddGroup.mk ((f.baseChange ℝ) (r ⊗ₜ[ℤ] l)) = _
  rw [LinearMap.baseChange_tmul]

/-! ## Coordinates of a lattice torus -/

section Coordinates

variable {Λ : Type} [AddCommGroup Λ] {n : ℕ} (b : Module.Basis (Fin n) ℤ Λ)

/-- The real coordinates `ℝ ⊗ Λ ≅ ℝⁿ` of a lattice basis. -/
def latticeRealCoordinates : LatticeReal Λ ≃ₗ[ℝ] (Fin n → ℝ) :=
  (b.baseChange ℝ).equivFun

theorem latticeRealCoordinates_tmul (r : ℝ) (l : Λ) (j : Fin n) :
    latticeRealCoordinates b (r ⊗ₜ[ℤ] l) j = r * (b.repr l j : ℝ) := by
  rw [latticeRealCoordinates, Module.Basis.equivFun_apply, Module.Basis.baseChange_repr_tmul,
    zsmul_eq_mul, mul_comm]

/-- Real coordinates followed by reduction modulo `ℤⁿ`. -/
def latticeCoordinatesLift : LatticeReal Λ →+ torus n :=
  (PeriodTorusHigherHomology.coordinateProjection n).comp
    (latticeRealCoordinates b).toLinearMap.toAddMonoidHom

theorem latticeCoordinatesLift_ker :
    (latticeEmbedding Λ).range = (latticeCoordinatesLift b).ker := by
  ext x
  constructor
  · rintro ⟨l, rfl⟩
    rw [AddMonoidHom.mem_ker]
    apply (PeriodTorusHigherHomology.coordinateProjection_eq_zero_iff n _).mpr
    refine ⟨b.repr l, funext fun j => ?_⟩
    change latticeRealCoordinates b ((1 : ℝ) ⊗ₜ[ℤ] l) j = _
    rw [latticeRealCoordinates_tmul, one_mul]
  · intro hx
    rw [AddMonoidHom.mem_ker] at hx
    obtain ⟨v, hv⟩ := (PeriodTorusHigherHomology.coordinateProjection_eq_zero_iff n _).mp hx
    refine ⟨b.equivFun.symm v, ?_⟩
    apply (latticeRealCoordinates b).injective
    have hv' : latticeRealCoordinates b x = fun i => (v i : ℝ) := hv
    change latticeRealCoordinates b ((1 : ℝ) ⊗ₜ[ℤ] (b.equivFun.symm v)) = _
    rw [hv']
    funext j
    rw [latticeRealCoordinates_tmul, one_mul, ← Module.Basis.equivFun_apply,
      LinearEquiv.apply_symm_apply]

/-- The continuous isomorphism `T_Λ → Tⁿ` of a lattice basis. -/
def latticeCoordinatesHom : (LatticeReal Λ ⧸ (latticeEmbedding Λ).range) →+ torus n :=
  QuotientAddGroup.lift _ (latticeCoordinatesLift b) (latticeCoordinatesLift_ker b).le

theorem latticeCoordinatesHom_bijective : Function.Bijective (latticeCoordinatesHom b) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [QuotientAddGroup.eq_zero_iff, latticeCoordinatesLift_ker b]
    exact hx
  · intro t
    obtain ⟨x, rfl⟩ := PeriodTorusHigherHomology.coordinateProjection_surjective n t
    refine ⟨QuotientAddGroup.mk ((latticeRealCoordinates b).symm x), ?_⟩
    change PeriodTorusHigherHomology.coordinateProjection n
      (latticeRealCoordinates b ((latticeRealCoordinates b).symm x)) = _
    rw [LinearEquiv.apply_symm_apply]

theorem continuous_latticeRealCoordinates : Continuous (latticeRealCoordinates b) :=
  IsModuleTopology.continuous_of_linearMap (latticeRealCoordinates b).toLinearMap

theorem continuous_latticeRealCoordinates_symm : Continuous (latticeRealCoordinates b).symm :=
  IsModuleTopology.continuous_of_linearMap (latticeRealCoordinates b).symm.toLinearMap

theorem continuous_latticeCoordinatesHom : Continuous (latticeCoordinatesHom b) := by
  apply (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr
  exact (PeriodTorusHigherHomology.coordinateProjection_continuous n).comp
    (continuous_latticeRealCoordinates b)

theorem isOpenMap_latticeCoordinatesHom : IsOpenMap (latticeCoordinatesHom b) := by
  intro U hU
  have hproj : IsOpenMap (PeriodTorusHigherHomology.coordinateProjection n) := by
    have : ⇑(PeriodTorusHigherHomology.coordinateProjection n) =
        Pi.map (fun _ : Fin n => ((↑) : ℝ → AddCircle (1 : ℝ))) := rfl
    rw [this]
    exact IsOpenMap.piMap (fun _ => QuotientAddGroup.isOpenMap_coe)
      (Filter.Eventually.of_forall fun _ => QuotientAddGroup.mk_surjective)
  have hP : IsOpenMap (latticeRealCoordinates b) := fun V hV => by
    rw [Set.image_eq_preimage_of_inverse (f := ⇑(latticeRealCoordinates b))
      (g := ⇑(latticeRealCoordinates b).symm) (latticeRealCoordinates b).symm_apply_apply
      (latticeRealCoordinates b).apply_symm_apply]
    exact hV.preimage (continuous_latticeRealCoordinates_symm b)
  have hU' : IsOpen ((QuotientAddGroup.mk : LatticeReal Λ → _) ⁻¹' U) :=
    hU.preimage QuotientAddGroup.continuous_mk
  have := hproj _ (hP _ hU')
  convert this using 1
  ext t
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact ⟨latticeRealCoordinates b y, ⟨y, hx, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨QuotientAddGroup.mk y, hy, rfl⟩

/-- The homeomorphism `T_Λ ≅ Tⁿ` of a lattice basis. -/
def latticeCoordinates : latticeTorus Λ ≃ₜ torus n :=
  (Equiv.ofBijective _ (latticeCoordinatesHom_bijective b)).toHomeomorphOfContinuousOpen
    (continuous_latticeCoordinatesHom b) (isOpenMap_latticeCoordinatesHom b)

theorem latticeCoordinates_apply (x : latticeTorus Λ) :
    latticeCoordinates b x = latticeCoordinatesHom b x := rfl

end Coordinates

/-! ## Matrix maps and characters of the coordinate torus -/

section CoordinateTorus

/-- Matrix maps of coordinate tori compose by the matrix product. -/
theorem torusMap_comp_apply {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (B : Matrix (Fin n) (Fin r) ℤ)
    (x : Fin r → AddCircle (1 : ℝ)) : torusMap A (torusMap B x) = torusMap (A * B) x := by
  change PeriodTorusHigherHomology.torusMatrixMap A (PeriodTorusHigherHomology.torusMatrixMap B x) =
    PeriodTorusHigherHomology.torusMatrixMap (A * B) x
  rw [PeriodTorusHigherHomology.torusMatrixMap_mul]
  rfl

/-- The character `v` after the matrix map `L` is the character `Lᵀ v`. -/
theorem character_torusMap {n : ℕ} (v : Fin n → ℤ) (L : Matrix (Fin n) (Fin n) ℤ)
    (x : Fin n → AddCircle (1 : ℝ)) :
    character v (torusMap L x) = character (L.transpose *ᵥ v) x := by
  change ∑ j, v j • (∑ l, L j l • x l) = ∑ l, (L.transpose *ᵥ v) l • x l
  simp only [Finset.smul_sum, smul_smul, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]

/-- The ordered cup product of one character class is that class. -/
theorem orderedCup_one (n : ℕ) (v : Fin 1 → (Fin n → ℤ)) :
    orderedCup n 1 v = characterClass n (v 0) := by
  apply DirectSum.of_injective (β := fun k => Coh (torus n) k) 1
  rw [orderedCup_total]
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]

/-- The top class of the circle is the class of the coordinate character. -/
theorem orderedCup_one_single :
    orderedCup 1 1 (fun j => Pi.single j 1) = characterClass 1 ![1] := by
  rw [orderedCup_one]
  congr 1
  decide

/-- The top class of `T²` is the cup product of the two coordinate classes. -/
theorem orderedCup_two_single :
    orderedCup 2 2 (fun j => Pi.single j 1) =
      cup (torus 2) 1 1 (characterClass 2 ![1,0]) (characterClass 2 ![0,1]) := by
  rw [orderedCup_two]
  have h0 : (Pi.single 0 1 : Fin 2 → ℤ) = ![1,0] := by decide
  have h1 : (Pi.single 1 1 : Fin 2 → ℤ) = ![0,1] := by decide
  rw [h0, h1]

end CoordinateTorus

theorem latticeCoordinates_tmul {Λ : Type} [AddCommGroup Λ] {n : ℕ}
    (b : Module.Basis (Fin n) ℤ Λ) (r : ℝ) (l : Λ) (j : Fin n) :
    latticeCoordinates b (QuotientAddGroup.mk (r ⊗ₜ[ℤ] l)) j =
      ((r * (b.repr l j : ℝ) : ℝ) : AddCircle (1 : ℝ)) := by
  change ((latticeRealCoordinates b (r ⊗ₜ[ℤ] l) j : ℝ) : AddCircle (1 : ℝ)) = _
  rw [latticeRealCoordinates_tmul]

/-! ## The intrinsic marking of a lattice torus -/

section Marking

variable (Λ : Type) [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- The chosen lattice basis indexed by `Fin (rank Λ)`. -/
abbrev latticeBasis : Module.Basis (Fin (Module.finrank ℤ Λ)) ℤ Λ := Module.finBasis ℤ Λ

/-- The coordinate homeomorphism of the chosen basis, as a map of spaces. -/
def latticeChart : latticeTorus Λ ⟶ torus (Module.finrank ℤ Λ) :=
  TopCat.ofHom (latticeCoordinates (latticeBasis Λ) : C(latticeTorus Λ, torus (Module.finrank ℤ Λ)))

/-- The inverse coordinate homeomorphism. -/
def latticeChartInv : torus (Module.finrank ℤ Λ) ⟶ latticeTorus Λ :=
  TopCat.ofHom ((latticeCoordinates (latticeBasis Λ)).symm :
    C(torus (Module.finrank ℤ Λ), latticeTorus Λ))

theorem latticeChart_inv : latticeChart Λ ≫ latticeChartInv Λ = 𝟙 _ := by
  ext x
  exact (latticeCoordinates (latticeBasis Λ)).symm_apply_apply x

theorem latticeChartInv_chart : latticeChartInv Λ ≫ latticeChart Λ = 𝟙 _ := by
  ext x j
  exact congrFun ((latticeCoordinates (latticeBasis Λ)).apply_symm_apply x) j

/-- Total pullback along the chart, as an algebra isomorphism. -/
def latticeChartTotal : Total (torus (Module.finrank ℤ Λ)) ≃ₐ[ℤ] Total (latticeTorus Λ) :=
  AlgEquiv.ofAlgHom (totalPullback (latticeChart Λ)) (totalPullback (latticeChartInv Λ))
    (by rw [← totalPullback_comp, latticeChart_inv, totalPullback_id])
    (by rw [← totalPullback_comp, latticeChartInv_chart, totalPullback_id])

/-- Pullback along the chart in degree `r`, as a linear isomorphism. -/
def latticeChartCoh (r : ℕ) : Coh (torus (Module.finrank ℤ Λ)) r ≃ₗ[ℤ] Coh (latticeTorus Λ) r :=
  LinearEquiv.ofLinearMap (pullback (latticeChart Λ) r) (pullback (latticeChartInv Λ) r)
    (by rw [← pullback_comp, latticeChart_inv, pullback_id])
    (by rw [← pullback_comp, latticeChartInv_chart, pullback_id])

/-- The dual coordinates `Hom(Λ, ℤ) ≅ ℤⁿ`, `ξ ↦ (ξ(b_j))_j`. -/
def latticeDualCoordinates : Module.Dual ℤ Λ ≃ₗ[ℤ] (Fin (Module.finrank ℤ Λ) → ℤ) :=
  (latticeBasis Λ).dualBasis.equivFun

theorem latticeDualCoordinates_apply (ξ : Module.Dual ℤ Λ) (j : Fin (Module.finrank ℤ Λ)) :
    latticeDualCoordinates Λ ξ j = ξ (latticeBasis Λ j) := by
  rw [latticeDualCoordinates, Module.Basis.equivFun_apply, Module.Basis.dualBasis_repr]

/-- The exterior algebras of `Hom(Λ, ℤ)` and `ℤⁿ` are identified by the dual coordinates. -/
def latticeExteriorEquiv :
    ExteriorAlgebra ℤ (Module.Dual ℤ Λ) ≃ₐ[ℤ] ExteriorAlgebra ℤ (Fin (Module.finrank ℤ Λ) → ℤ) :=
  AlgEquiv.ofAlgHom (ExteriorAlgebra.map (latticeDualCoordinates Λ).toLinearMap)
    (ExteriorAlgebra.map (latticeDualCoordinates Λ).symm.toLinearMap)
    (by rw [ExteriorAlgebra.map_comp_map, LinearEquiv.comp_symm, ExteriorAlgebra.map_id])
    (by rw [ExteriorAlgebra.map_comp_map, LinearEquiv.symm_comp, ExteriorAlgebra.map_id])

/-- The degree-`r` exterior powers of `Hom(Λ, ℤ)` and `ℤⁿ` are identified likewise. -/
def latticeExteriorPowerEquiv (r : ℕ) :
    (⋀[ℤ]^r (Module.Dual ℤ Λ)) ≃ₗ[ℤ] (⋀[ℤ]^r (Fin (Module.finrank ℤ Λ) → ℤ)) :=
  LinearEquiv.ofLinearMap (exteriorPower.map r (latticeDualCoordinates Λ).toLinearMap)
    (exteriorPower.map r (latticeDualCoordinates Λ).symm.toLinearMap)
    (by rw [← exteriorPower.map_comp, LinearEquiv.comp_symm, exteriorPower.map_id])
    (by rw [← exteriorPower.map_comp, LinearEquiv.symm_comp, exteriorPower.map_id])

/-- The intrinsic marking `Λ*(Hom(Λ, ℤ)) ≅ H*(T_Λ; ℤ)` (P044). -/
def latticeMarking : ExteriorAlgebra ℤ (Module.Dual ℤ Λ) ≃ₐ[ℤ] Total (latticeTorus Λ) :=
  (latticeExteriorEquiv Λ).trans ((marking (Module.finrank ℤ Λ)).trans (latticeChartTotal Λ))

/-- The degree-`r` intrinsic marking. -/
def latticeGradedMarking (r : ℕ) : (⋀[ℤ]^r (Module.Dual ℤ Λ)) ≃ₗ[ℤ] Coh (latticeTorus Λ) r :=
  (latticeExteriorPowerEquiv Λ r).trans
    ((gradedMarking (Module.finrank ℤ Λ) r).trans (latticeChartCoh Λ r))

end Marking

/-- The character of a coordinate vector on the reduction of a real vector. -/
theorem character_coordinateProjection {n : ℕ} (v : Fin n → ℤ) (t : Fin n → ℝ) :
    character v (PeriodTorusHigherHomology.coordinateProjection n t) =
      ((∑ j, (v j : ℝ) * t j : ℝ) : AddCircle (1 : ℝ)) := by
  change ∑ j, v j • ((t j : ℝ) : AddCircle (1 : ℝ)) = _
  rw [show ((∑ j, (v j : ℝ) * t j : ℝ) : AddCircle (1 : ℝ)) =
      ∑ j, (((v j : ℝ) * t j : ℝ) : AddCircle (1 : ℝ)) from
    map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) _ _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← zsmul_eq_mul]
  exact (map_zsmul (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) (v j) (t j)).symm

theorem latticeChart_character {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (ξ : Module.Dual ℤ Λ) :
    latticeChart Λ ≫ character (latticeDualCoordinates Λ ξ) = latticeCharacter ξ := by
  ext x
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  change character (latticeDualCoordinates Λ ξ) (PeriodTorusHigherHomology.coordinateProjection _
    (latticeRealCoordinates (latticeBasis Λ) y)) = ((latticeFunctional ξ y : ℝ) : AddCircle (1 : ℝ))
  rw [character_coordinateProjection]
  congr 1
  have key : (∑ j, ((latticeDualCoordinates Λ ξ j : ℤ) : ℝ) •
      (LinearMap.proj j ∘ₗ (latticeRealCoordinates (latticeBasis Λ)).toLinearMap)) =
      latticeFunctional ξ := by
    refine ((latticeBasis Λ).baseChange ℝ).ext fun i => ?_
    rw [Module.Basis.baseChange_apply, LinearMap.sum_apply, latticeFunctional_tmul, one_mul]
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.proj_apply,
      latticeRealCoordinates_tmul, one_mul, Module.Basis.repr_self, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp [latticeDualCoordinates_apply]
    · intro j _ hj
      simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [← key, LinearMap.sum_apply]
  rfl

theorem latticeMarking_apply (Λ : Type) [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (x : ExteriorAlgebra ℤ (Module.Dual ℤ Λ)) :
    latticeMarking Λ x = totalPullback (latticeChart Λ)
      (marking _ (ExteriorAlgebra.map (latticeDualCoordinates Λ).toLinearMap x)) := rfl

theorem latticeMarking_generator (Λ : Type) [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (ξ : Module.Dual ℤ Λ) :
    latticeMarking Λ (ExteriorAlgebra.ι ℤ ξ) =
      DirectSum.of (fun r => Coh (latticeTorus Λ) r) 1 (pullback (latticeCharacter ξ) 1 circleGenerator) := by
  rw [latticeMarking_apply, ExteriorAlgebra.map_apply_ι, marking_generator, totalPullback_of,
    ← latticeChart_character, pullback_comp, LinearMap.comp_apply]
  rfl

theorem latticeMarking_unique (Λ : Type) [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (κ : ExteriorAlgebra ℤ (Module.Dual ℤ Λ) →ₐ[ℤ] Total (latticeTorus Λ))
    (hκ : ∀ ξ : Module.Dual ℤ Λ, κ (ExteriorAlgebra.ι ℤ ξ) =
      DirectSum.of (fun r => Coh (latticeTorus Λ) r) 1 (pullback (latticeCharacter ξ) 1 circleGenerator)) :
    κ = (latticeMarking Λ).toAlgHom := by
  apply ExteriorAlgebra.hom_ext
  apply LinearMap.ext
  intro ξ
  rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
    hκ]
  exact (latticeMarking_generator Λ ξ).symm

/-- The torus map of a lattice map pulls the character of `ξ` back to that of `ξ ∘ f`. -/
theorem latticeTorusMap_character {Λ Λ' : Type} [AddCommGroup Λ] [AddCommGroup Λ']
    (f : Λ →ₗ[ℤ] Λ') (ξ : Module.Dual ℤ Λ') :
    latticeTorusMap f ≫ latticeCharacter ξ = latticeCharacter (f.dualMap ξ) := by
  ext x
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  change ((latticeFunctional ξ (f.baseChange ℝ y) : ℝ) : AddCircle (1 : ℝ)) =
    ((latticeFunctional (f.dualMap ξ) y : ℝ) : AddCircle (1 : ℝ))
  congr 1
  induction y using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | tmul r l =>
    rw [LinearMap.baseChange_tmul, latticeFunctional_tmul, latticeFunctional_tmul,
      LinearMap.dualMap_apply]
  | add y y' hy hy' => rw [map_add, map_add, map_add, hy, hy']

theorem latticeMarking_natural {Λ Λ' : Type} [AddCommGroup Λ] [AddCommGroup Λ']
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [Module.Free ℤ Λ'] [Module.Finite ℤ Λ']
    (f : Λ →ₗ[ℤ] Λ') (x : ExteriorAlgebra ℤ (Module.Dual ℤ Λ')) :
    totalPullback (latticeTorusMap f) (latticeMarking Λ' x) =
      latticeMarking Λ (ExteriorAlgebra.map f.dualMap x) := by
  have key : (totalPullback (latticeTorusMap f)).comp (latticeMarking Λ').toAlgHom =
      (latticeMarking Λ).toAlgHom.comp (ExteriorAlgebra.map f.dualMap) := by
    apply ExteriorAlgebra.hom_ext
    apply LinearMap.ext
    intro ξ
    change totalPullback (latticeTorusMap f) (latticeMarking Λ' (ExteriorAlgebra.ι ℤ ξ)) =
      latticeMarking Λ (ExteriorAlgebra.map f.dualMap (ExteriorAlgebra.ι ℤ ξ))
    rw [ExteriorAlgebra.map_apply_ι, latticeMarking_generator, latticeMarking_generator,
      totalPullback_of, ← LinearMap.comp_apply, ← pullback_comp, latticeTorusMap_character]
  exact AlgHom.congr_fun key x

theorem latticeGradedMarking_product (Λ : Type) [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (r : ℕ) (v : Fin r → Module.Dual ℤ Λ) :
    DirectSum.of (fun k => Coh (latticeTorus Λ) k) r (latticeGradedMarking Λ r (exteriorPower.ιMulti ℤ r v)) =
      latticeMarking Λ ((List.ofFn (fun j => ExteriorAlgebra.ι ℤ (v j))).prod) := by
  change DirectSum.of _ r (pullback (latticeChart Λ) r (gradedMarking _ r
    (exteriorPower.map r (latticeDualCoordinates Λ).toLinearMap (exteriorPower.ιMulti ℤ r v)))) = _
  rw [← totalPullback_of, exteriorPower.map_apply_ιMulti, gradedMarking_product, latticeMarking_apply]
  congr 2
  rw [map_list_prod, List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun j => ?_))
  exact (ExteriorAlgebra.map_apply_ι _ _).symm

theorem latticeGradedMarking_natural {Λ Λ' : Type} [AddCommGroup Λ] [AddCommGroup Λ']
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [Module.Free ℤ Λ'] [Module.Finite ℤ Λ']
    (f : Λ →ₗ[ℤ] Λ') (r : ℕ) (x : ⋀[ℤ]^r (Module.Dual ℤ Λ')) :
    pullback (latticeTorusMap f) r (latticeGradedMarking Λ' r x) =
      latticeGradedMarking Λ r (exteriorPower.map r f.dualMap x) := by
  have key : (pullback (latticeTorusMap f) r).comp (latticeGradedMarking Λ' r).toLinearMap =
      (latticeGradedMarking Λ r).toLinearMap.comp (exteriorPower.map r f.dualMap) := by
    apply exteriorPower.linearMap_ext
    refine AlternatingMap.ext fun v => ?_
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      exteriorPower.map_apply_ιMulti]
    apply DirectSum.of_injective (β := fun k => Coh (latticeTorus Λ) k) r
    rw [← totalPullback_of, latticeGradedMarking_product, latticeGradedMarking_product,
      latticeMarking_natural, map_list_prod, List.map_ofFn]
    congr 2
    refine congrArg List.ofFn (funext fun j => ?_)
    exact ExteriorAlgebra.map_apply_ι _ _
  exact LinearMap.congr_fun key x

/-! ## Primitive kernel tori -/

section PrimitiveKernel

variable {L : Type} [AddCommGroup L]

theorem latticeTorusMap_comp_apply {Λ Λ' Λ'' : Type} [AddCommGroup Λ] [AddCommGroup Λ']
    [AddCommGroup Λ''] (f : Λ →ₗ[ℤ] Λ') (g : Λ' →ₗ[ℤ] Λ'') (x : latticeTorus Λ) :
    latticeTorusMap g (latticeTorusMap f x) = latticeTorusMap (g ∘ₗ f) x := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  change QuotientAddGroup.mk ((g.baseChange ℝ) ((f.baseChange ℝ) y)) =
    QuotientAddGroup.mk ((g ∘ₗ f).baseChange ℝ y)
  rw [LinearMap.baseChange_comp]
  rfl

theorem latticeTorusMap_id_apply {Λ : Type} [AddCommGroup Λ] (x : latticeTorus Λ) :
    latticeTorusMap (LinearMap.id : Λ →ₗ[ℤ] Λ) x = x := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  change QuotientAddGroup.mk ((LinearMap.id.baseChange ℝ) y) = _
  rw [LinearMap.baseChange_id]
  rfl

theorem latticeCharacter_latticeTorusMap {Λ Λ' : Type} [AddCommGroup Λ] [AddCommGroup Λ']
    (f : Λ →ₗ[ℤ] Λ') (ξ : Module.Dual ℤ Λ') (x : latticeTorus Λ) :
    latticeCharacter ξ (latticeTorusMap f x) = latticeCharacter (ξ ∘ₗ f) x := by
  have h := congrArg (fun F : latticeTorus Λ ⟶ circle => F x) (latticeTorusMap_character f ξ)
  exact h

/-- The projection `x ↦ x - χ(x) v` onto `ker χ` for `χ v = 1`. -/
def kernelProjection (χ : L →ₗ[ℤ] ℤ) (v : L) (hv : χ v = 1) : L →ₗ[ℤ] LinearMap.ker χ :=
  LinearMap.codRestrict (LinearMap.ker χ) (LinearMap.id - (LinearMap.toSpanSingleton ℤ L v) ∘ₗ χ)
    (fun x => by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub, LinearMap.comp_apply,
        LinearMap.toSpanSingleton_apply, map_zsmul, hv, LinearMap.id_apply, smul_eq_mul, mul_one,
        sub_self])

theorem kernelProjection_subtype (χ : L →ₗ[ℤ] ℤ) (v : L) (hv : χ v = 1) :
    kernelProjection χ v hv ∘ₗ (LinearMap.ker χ).subtype = LinearMap.id := by
  ext ⟨x, hx⟩
  rw [LinearMap.mem_ker] at hx
  simp [kernelProjection, hx]

theorem baseChange_kernelProjection (χ : L →ₗ[ℤ] ℤ) (v : L) (hv : χ v = 1) (y : LatticeReal L) :
    ((LinearMap.ker χ).subtype ∘ₗ kernelProjection χ v hv).baseChange ℝ y =
      y - (latticeFunctional χ y) • ((1 : ℝ) ⊗ₜ[ℤ] v) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul r l =>
    rw [LinearMap.baseChange_tmul, latticeFunctional_tmul]
    simp only [kernelProjection, LinearMap.comp_apply, Submodule.subtype_apply,
      LinearMap.codRestrict_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.toSpanSingleton_apply, TensorProduct.tmul_sub, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul']
    congr 1
    rw [smul_eq_mul, mul_one, zsmul_eq_mul, mul_comm]
  | add y y' hy hy' => rw [map_add, hy, hy', map_add, add_smul]; abel

/-- The torus of `ker χ` is the kernel of the circle character of a surjective `χ`. -/
def primitiveKernelHomeomorph {L : Type} [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
    (χ : L →ₗ[ℤ] ℤ) (hχ : Function.Surjective χ) :
    latticeTorus (LinearMap.ker χ) ≃ₜ {x : latticeTorus L | latticeCharacter χ x = 0} where
  toFun x := ⟨latticeTorusMap (LinearMap.ker χ).subtype x, by
    change latticeCharacter χ (latticeTorusMap (LinearMap.ker χ).subtype x) = 0
    rw [latticeCharacter_latticeTorusMap]
    have h0 : χ ∘ₗ (LinearMap.ker χ).subtype = 0 := by
      ext ⟨y, hy⟩
      exact hy
    rw [h0]
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    change (((latticeFunctional 0 y : ℝ)) : AddCircle (1 : ℝ)) = 0
    simp [latticeFunctional]⟩
  invFun z := latticeTorusMap (kernelProjection χ (Classical.choose (hχ 1))
    (Classical.choose_spec (hχ 1))) z.1
  left_inv x := by
    simp only
    rw [latticeTorusMap_comp_apply, kernelProjection_subtype, latticeTorusMap_id_apply]
  right_inv := by
    rintro ⟨z, hz⟩
    apply Subtype.ext
    simp only
    rw [latticeTorusMap_comp_apply]
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective z
    change latticeCharacter χ (QuotientAddGroup.mk y) = 0 at hz
    change (((latticeFunctional χ y : ℝ)) : AddCircle (1 : ℝ)) = 0 at hz
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz
    change QuotientAddGroup.mk (((LinearMap.ker χ).subtype ∘ₗ kernelProjection χ _ _).baseChange ℝ y) =
      QuotientAddGroup.mk y
    rw [baseChange_kernelProjection, ← hn, QuotientAddGroup.eq_iff_sub_mem, sub_sub_cancel_left]
    refine ⟨-(n • Classical.choose (hχ 1)), ?_⟩
    change (1 : ℝ) ⊗ₜ[ℤ] (-(n • Classical.choose (hχ 1))) =
      -((n • (1 : ℝ)) • ((1 : ℝ) ⊗ₜ[ℤ] Classical.choose (hχ 1)))
    rw [TensorProduct.tmul_neg, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  continuous_toFun := (latticeTorusMap (LinearMap.ker χ).subtype).hom.continuous.subtype_mk _
  continuous_invFun := (latticeTorusMap _).hom.continuous.comp continuous_subtype_val

theorem primitiveKernelHomeomorph_val {L : Type} [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
    (χ : L →ₗ[ℤ] ℤ) (hχ : Function.Surjective χ) (x : latticeTorus (LinearMap.ker χ)) :
    (primitiveKernelHomeomorph χ hχ x).val = latticeTorusMap (LinearMap.ker χ).subtype x :=
  rfl

theorem mem_ker_of_comp_eq (χ : L →ₗ[ℤ] ℤ) (B : L →ₗ[ℤ] L) (hB : χ.comp B = χ) (x : L)
    (hx : x ∈ LinearMap.ker χ) : B x ∈ LinearMap.ker χ := by
  rw [LinearMap.mem_ker] at hx ⊢
  rw [← LinearMap.comp_apply, hB, hx]

/-- The restriction to `ker χ` of an automorphism `B` with `χ B = χ`. -/
def kernelAutomorphism {L : Type} [AddCommGroup L] (χ : L →ₗ[ℤ] ℤ)
    (B : L ≃ₗ[ℤ] L) (hB : χ.comp B.toLinearMap = χ) : LinearMap.ker χ ≃ₗ[ℤ] LinearMap.ker χ :=
  have hB' : χ.comp B.symm.toLinearMap = χ := by
    ext x
    have := LinearMap.congr_fun hB (B.symm x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    exact this.symm
  LinearEquiv.ofLinearMap (B.toLinearMap.restrict (mem_ker_of_comp_eq χ _ hB))
    (B.symm.toLinearMap.restrict (mem_ker_of_comp_eq χ _ hB'))
    (by ext x; simp) (by ext x; simp)

theorem kernelAutomorphism_val {L : Type} [AddCommGroup L] (χ : L →ₗ[ℤ] ℤ)
    (B : L ≃ₗ[ℤ] L) (hB : χ.comp B.toLinearMap = χ) (x : LinearMap.ker χ) :
    (kernelAutomorphism χ B hB x).val = B x.val :=
  rfl

theorem kernelAutomorphism_det {L : Type} [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
    (χ : L →ₗ[ℤ] ℤ) (hχ : Function.Surjective χ) (B : L ≃ₗ[ℤ] L) (hB : χ.comp B.toLinearMap = χ) :
    LinearMap.det (kernelAutomorphism χ B hB).toLinearMap = LinearMap.det B.toLinearMap := by
  have : Module.Free ℤ (L ⧸ LinearMap.ker χ) :=
    Module.Free.of_equiv (χ.quotKerEquivOfSurjective hχ).symm
  have hle : LinearMap.ker χ ≤ (LinearMap.ker χ).comap B.toLinearMap :=
    fun x hx => mem_ker_of_comp_eq χ _ hB x hx
  rw [LinearMap.det_eq_det_mul_det (LinearMap.ker χ) B.toLinearMap hle]
  have hQ : (LinearMap.ker χ).mapQ (LinearMap.ker χ) B.toLinearMap hle = LinearMap.id := by
    ext x
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply,
      LinearMap.id_comp]
    apply (Submodule.Quotient.eq _).mpr
    rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, hB, sub_self]
  rw [hQ, LinearMap.det_id, mul_one]
  rfl

theorem primitiveKernel_invariant {L : Type} [AddCommGroup L] (χ : L →ₗ[ℤ] ℤ)
    (B : L ≃ₗ[ℤ] L) (hB : χ.comp B.toLinearMap = χ) (x : latticeTorus L)
    (hx : latticeCharacter χ x = 0) : latticeCharacter χ (latticeTorusMap B.toLinearMap x) = 0 := by
  rw [latticeCharacter_latticeTorusMap, hB, hx]

end PrimitiveKernel

end SingularIntegralCohomology

end
