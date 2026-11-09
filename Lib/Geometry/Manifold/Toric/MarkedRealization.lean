/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.Cusp.LogarithmicEstimate
import Lib.Geometry.Complex.Cusp.PeriodicFan
import Lib.GroupTheory.AffineLatticeExtension.Classification
import Lib.Topology.Covering.AffineRealization
import Lib.Topology.MappingTorus.TranslationDefect
import Lib.Geometry.Complex.Cusp.Uniformization

/-!
# The marked cusp datum and its pure collar

A marked cusp datum (`CuspDatum`) consists of finite affine data on a rank-four lattice with the
mandatory factor-freeness, integral coordinates `Λ ≅ ℤ² × ℤ²` in which the peripheral monodromy
`M = (A₁A₂)⁻¹` is `(z, y) ↦ (z, y + B z)` with unimodular `B`, a periodic fan with block `-B`,
and an attachment vector `ν`.

The affine peripheral lift `(x, s) ↦ (M x + c₀, s + 1)` defines the boundary mapping torus
(`Boundary`). The positive polynomial `k(s) = s c₀ + s(s - 1) N c₀ / 2` untwists it, and
```
  f([x, s], r) = [exp(-L B z' + 2πi y'), r e^{2πis}],   (z', y') = x - k(s),   L = log r + 2πi s,
```
is a homeomorphism of the boundary times `(0, 1)` onto the nonzero-height part of the pure cap
(`pureCollar`), smooth with smooth inverse (`pureCollar_smooth`). The shear polynomial
`b_ν(s) = s ν + s(s - 1) N ν / 2` has constant defect `ν` (`shearPolynomial_defect`) and gives the
shears `S_ν` of the boundary (`boundaryShear`), whose full class in `Λ / (I - M) Λ ≅ ℤ²` is the
first coordinate of `ν` (`shear_full_class`).

Isomorphisms of marked cusp data form a groupoid (`MarkedFunctor.Iso`) acting on the boundary and
on the cap compatibly with the sheared collar (`MarkedFunctor.collar_square`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open Set Function Topology Manifold
open scoped ContDiff
open scoped Matrix TensorProduct

universe u v w

namespace RealizationFunctor

namespace MarkedRealization

open MarkedLatticeExtension ComplexGeometry ComplexGeometry.CuspFilling

/-- A marked cusp datum: factor-free finite affine data with integral cusp coordinates in which
the peripheral monodromy is a unimodular block, a periodic fan with the opposite block, and an
attachment vector. -/
structure CuspDatum (K : Type u) [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K] (ι : Type v) where
  affine : FiniteAffineData K
  factor_free : ∀ (i : Fin 2) (j : ℕ), 0 < j → j < affine.order i →
    ∀ x : LatticeTorus K, (affineGenerator affine i ^ j) x ≠ x
  coordinates : K ≃+ ((Fin 2 → ℤ) × (Fin 2 → ℤ))
  block : Matrix (Fin 2) (Fin 2) ℤ
  unimodular : IsUnit block.det
  monodromy_block : ∀ z y : Fin 2 → ℤ,
    coordinates ((affine.linear 0 * affine.linear 1)⁻¹ (coordinates.symm (z,y))) =
      (z,y + block.mulVec z)
  fan : PeriodicFan 2 ι
  fan_block : fan.block = -block
  attachment : K

/-- A square-zero endomorphism of a lattice whose image has the rank of its kernel and a
torsion-free cokernel has image equal to its kernel. -/
theorem primitive_image_eq_kernel {K : Type u} [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K]
    (N : K →ₗ[ℤ] K) (hsq : N.comp N = 0)
    (hprim : NoZeroSMulDivisors ℤ (K ⧸ N.range))
    (hrank : Module.finrank ℤ N.range = Module.finrank ℤ N.ker) :
    N.range = N.ker := by
  have hle : N.range ≤ N.ker := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, hsq, LinearMap.zero_apply]
  apply le_antisymm hle
  set R' := N.range.comap N.ker.subtype
  have hR' : Module.rank ℤ R' = Module.rank ℤ N.range :=
    (Submodule.comapSubtypeEquivOfLe hle).rank_eq
  have hsum := Submodule.rank_quotient_add_rank R'
  have h1 : Module.rank ℤ N.range = (Module.finrank ℤ N.range : Cardinal) :=
    (Module.finrank_eq_rank ℤ N.range).symm
  have h2 : Module.rank ℤ N.ker = (Module.finrank ℤ N.ker : Cardinal) :=
    (Module.finrank_eq_rank ℤ N.ker).symm
  have hfinQ : Module.rank ℤ (N.ker ⧸ R') < Cardinal.aleph0 := Module.rank_lt_aleph0 ℤ _
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hfinQ
  rw [hR', h1, h2, hrank, hn] at hsum
  have hn0 : n = 0 := by
    have : ((n + Module.finrank ℤ N.ker : ℕ) : Cardinal) = (Module.finrank ℤ N.ker : ℕ) := by
      push_cast; exact hsum
    have := Nat.cast_injective this
    omega
  rw [hn0, Nat.cast_zero] at hn
  intro x hx
  obtain ⟨a, ha, hax⟩ := rank_eq_zero_iff.mp hn (Submodule.Quotient.mk ⟨x, hx⟩)
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hax
  have hax' : a • x ∈ N.range := hax
  have hmk : a • (Submodule.Quotient.mk x : K ⧸ N.range) = 0 := by
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact hax'
  rcases smul_eq_zero.mp hmk with h | h
  · exact absurd h ha
  · exact (Submodule.Quotient.mk_eq_zero _).mp h

/-- Forgetting a decoration of a cusp datum. -/
def forgetDecoration {K : Type u} [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K] {ι : Type v}
    (Decoration : CuspDatum K ι → Type w)
    (D : Sigma Decoration) : CuspDatum K ι := D.fst

theorem forgetDecoration_value {K : Type u} [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K] {ι : Type v}
    (Decoration : CuspDatum K ι → Type w) (D : CuspDatum K ι) (d : Decoration D) :
    forgetDecoration Decoration ⟨D,d⟩ = D := rfl

section Torus

variable {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]

private theorem affineTorusAction_mk (D : FiniteAffineData K) (g : CyclicFreeProduct D.order)
    (x : RealSpace K) :
    affineTorusAction D g (torusMk x) = torusMk (realAction D g x) + affineCocycle D g := by
  rw [MarkedLatticeExtension.affineTorusAction_apply, torusLinearAction_mk]

/-- Every affine torus transformation is continuous. -/
private theorem affineTorusAction_continuous (D : FiniteAffineData K)
    (g : CyclicFreeProduct D.order) : Continuous (affineTorusAction D g) := by
  rw [(QuotientAddGroup.isQuotientMap_mk (latticeInclusion (K := K)).range).continuous_iff]
  obtain ⟨c, hc⟩ := torusMk_surjective (affineCocycle D g)
  have h : (affineTorusAction D g ∘ QuotientAddGroup.mk) =
      (fun x : RealSpace K => torusMk (realAction D g x + c)) := by
    funext x
    change affineTorusAction D g (torusMk x) = _
    rw [affineTorusAction_mk, map_add, hc]
  rw [h]
  exact QuotientAddGroup.continuous_mk.comp
    ((IsModuleTopology.continuous_of_linearMap (realAction D g).toLinearMap).add continuous_const)

/-- The affine torus transformation of a free-product element, as a homeomorphism. -/
private def affineHomeomorph (D : FiniteAffineData K) (g : CyclicFreeProduct D.order) :
    LatticeTorus K ≃ₜ LatticeTorus K where
  toEquiv := affineTorusAction D g
  continuous_toFun := affineTorusAction_continuous D g
  continuous_invFun := by
    have : ⇑(affineTorusAction D g).symm = affineTorusAction D g⁻¹ := by
      rw [map_inv]; rfl
    change Continuous ⇑(affineTorusAction D g).symm
    rw [this]
    exact affineTorusAction_continuous D g⁻¹

end Torus

/-- The peripheral affine transformation `[x] ↦ [M x + c₀]` of the torus. -/
def peripheralHomeomorph {K : Type u} [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) :
    LatticeTorus K ≃ₜ LatticeTorus K :=
  affineHomeomorph D ((cyclicGenerator D.order 0 * cyclicGenerator D.order 1)⁻¹)

theorem peripheralHomeomorph_apply {K : Type u} [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) (x : LatticeTorus K) :
    peripheralHomeomorph D x = affineTorusAction D
      ((cyclicGenerator D.order 0 * cyclicGenerator D.order 1)⁻¹) x := rfl

/-- The boundary: the mapping torus of the peripheral transformation. -/
abbrev Boundary {K : Type u} [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) :=
    MappingTorus.Torus (peripheralHomeomorph D).symm

/-- The class `[x, s]` in the boundary. -/
def boundaryMk {K : Type u} [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K)
    (x : RealSpace K) (s : ℝ) : Boundary D :=
  MappingTorus.mk (peripheralHomeomorph D).symm (s,torusMk x)

/-- The cusp basis of the lattice. -/
private def cuspBasis {K : Type u} [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K] {ι : Type v} (D : CuspDatum K ι) :
    Module.Basis (Fin 2 ⊕ Fin 2) ℤ K :=
  ((Pi.basisFun ℤ (Fin 2)).prod (Pi.basisFun ℤ (Fin 2))).map D.coordinates.symm.toIntLinearEquiv

/-- The real cusp coordinates `ℝ ⊗ Λ ≅ ℝ² × ℝ²`. -/
def realCoordinates {K : Type u} [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K] {ι : Type v} (D : CuspDatum K ι) :
    RealSpace K ≃ₗ[ℝ] ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
  ((cuspBasis D).baseChange ℝ).equivFun.trans (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ)

theorem realCoordinates_lattice {K : Type u} [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K] {ι : Type v} (D : CuspDatum K ι) (x : K) :
    realCoordinates D (latticeInclusion x) =
      ((fun i => ((D.coordinates x).1 i : ℝ)),(fun i => ((D.coordinates x).2 i : ℝ))) := by
  have h : ∀ j, ((cuspBasis D).baseChange ℝ).equivFun (latticeInclusion x) j =
      ((cuspBasis D).repr x j : ℝ) := by
    intro j
    rw [latticeInclusion_apply, Module.Basis.equivFun_apply, Module.Basis.baseChange_repr_tmul,
      zsmul_eq_mul, mul_one]
  ext i
  · change ((cuspBasis D).baseChange ℝ).equivFun (latticeInclusion x) (Sum.inl i) = _
    rw [h]
    simp [cuspBasis]
  · change ((cuspBasis D).baseChange ℝ).equivFun (latticeInclusion x) (Sum.inr i) = _
    rw [h]
    simp [cuspBasis]

/-- The affine peripheral shift `c₀`. -/
def peripheralShift {K : Type u} [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) : RealSpace K :=
  -(realEquiv ((D.linear 0 * D.linear 1)⁻¹).toAddEquiv
    (affineShift D 0 + realEquiv (D.linear 0).toAddEquiv (affineShift D 1)))

/-- The positive untwisting polynomial `k(s) = s c₀ + s(s - 1) N c₀ / 2`. -/
def positivePolynomial {K : Type u} [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) (s : ℝ) : RealSpace K :=
  s • peripheralShift D + (s*(s-1)/2) •
    (realEquiv ((D.linear 0 * D.linear 1)⁻¹).toAddEquiv (peripheralShift D) - peripheralShift D)

/-- The shear polynomial `b_ν(s) = s ν + s(s - 1) N ν / 2`. -/
def shearPolynomial {K : Type u} [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) (ν : K) (s : ℝ) :
    RealSpace K :=
  s • latticeInclusion ν + (s*(s-1)/2) •
    (realEquiv ((D.linear 0 * D.linear 1)⁻¹).toAddEquiv (latticeInclusion ν) - latticeInclusion ν)

section Coordinates

variable {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K] {ι : Type v}

/-- The real monodromy `(z, y) ↦ (z, y + B z)` of a block. -/
private def monoEquiv (B : Matrix (Fin 2) (Fin 2) ℤ) :
    ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ≃L[ℝ] ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => (p.1, p.2 + (B.map (Int.cast : ℤ → ℝ)).mulVec p.1)
      invFun := fun p => (p.1, p.2 - (B.map (Int.cast : ℤ → ℝ)).mulVec p.1)
      map_add' := fun p q => by
        refine Prod.ext rfl ?_
        simp only [Prod.snd_add, Prod.fst_add, Matrix.mulVec_add]
        abel
      map_smul' := fun r p => by
        refine Prod.ext rfl ?_
        simp only [Prod.smul_snd, Prod.smul_fst, Matrix.mulVec_smul, smul_add, RingHom.id_apply]
      left_inv := fun p => Prod.ext rfl (add_sub_cancel_right _ _)
      right_inv := fun p => Prod.ext rfl (sub_add_cancel _ _) }

private theorem monoEquiv_apply (B : Matrix (Fin 2) (Fin 2) ℤ) (p : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    monoEquiv B p = (p.1, p.2 + (B.map (Int.cast : ℤ → ℝ)).mulVec p.1) := rfl

private theorem cast_mulVec (B : Matrix (Fin 2) (Fin 2) ℤ) (z : Fin 2 → ℤ) :
    (fun i => ((B.mulVec z) i : ℝ)) = (B.map (Int.cast : ℤ → ℝ)).mulVec (fun i => (z i : ℝ)) := by
  funext i
  simp [Matrix.mulVec, dotProduct]

/-- The cusp coordinates of the integral peripheral monodromy. -/
private theorem coordinates_monodromy (D : CuspDatum K ι) (k : K) :
    D.coordinates ((D.affine.linear 0 * D.affine.linear 1)⁻¹ k) =
      ((D.coordinates k).1, (D.coordinates k).2 + D.block.mulVec (D.coordinates k).1) := by
  have h := D.monodromy_block (D.coordinates k).1 (D.coordinates k).2
  rwa [Prod.mk.eta, AddEquiv.symm_apply_apply] at h

private theorem realCoordinates_tmul (D : CuspDatum K ι) (r : ℝ) (k : K) :
    realCoordinates D (r ⊗ₜ[ℤ] k) = r • realCoordinates D (latticeInclusion k) := by
  rw [← map_smul, latticeInclusion_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- The real cusp coordinates intertwine the peripheral monodromy with `(z, y) ↦ (z, y + B z)`. -/
private theorem realCoordinates_monodromy (D : CuspDatum K ι) (x : RealSpace K) :
    realCoordinates D (realEquiv ((D.affine.linear 0 * D.affine.linear 1)⁻¹).toAddEquiv x) =
      monoEquiv D.block (realCoordinates D x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r k =>
    rw [realEquiv_apply_tmul, realCoordinates_tmul, realCoordinates_tmul, map_smul]
    congr 1
    have h1 := realCoordinates_lattice D ((D.affine.linear 0 * D.affine.linear 1)⁻¹ k)
    rw [coordinates_monodromy] at h1
    change realCoordinates D (latticeInclusion ((D.affine.linear 0 * D.affine.linear 1)⁻¹ k)) = _
    rw [h1, realCoordinates_lattice, monoEquiv_apply]
    refine Prod.ext rfl ?_
    funext i
    simp only [Pi.add_apply, Int.cast_add]
    rw [← cast_mulVec]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

private theorem realMap_eq_realEquiv {L : Type u} [AddCommGroup L] (e : K ≃+ L) (x : RealSpace K) :
    realMap e.toAddMonoidHom x = realEquiv e x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r k => rw [realMap_apply_tmul, realEquiv_apply_tmul]; rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

private theorem realCoordinates_continuous (D : CuspDatum K ι) :
    Continuous (realCoordinates D) :=
  IsModuleTopology.continuous_of_linearMap (realCoordinates D).toLinearMap

private theorem realCoordinates_symm_continuous (D : CuspDatum K ι) :
    Continuous (realCoordinates D).symm :=
  IsModuleTopology.continuous_of_linearMap (realCoordinates D).symm.toLinearMap

/-- The square of `N = M - 1` vanishes on `ℝ ⊗ Λ`. -/
private theorem nilpotent_square (D : CuspDatum K ι) (v : RealSpace K) :
    realEquiv ((D.affine.linear 0 * D.affine.linear 1)⁻¹).toAddEquiv
        (realEquiv ((D.affine.linear 0 * D.affine.linear 1)⁻¹).toAddEquiv v - v) =
      realEquiv ((D.affine.linear 0 * D.affine.linear 1)⁻¹).toAddEquiv v - v := by
  apply (realCoordinates D).injective
  rw [realCoordinates_monodromy, map_sub, map_sub, realCoordinates_monodromy]
  simp only [monoEquiv_apply]
  refine Prod.ext ?_ ?_
  · simp
  · simp only [Prod.snd_sub, Prod.fst_sub, sub_self, Matrix.mulVec_zero, add_zero]
    abel

end Coordinates

private theorem shear_defect {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type v} (D : CuspDatum K ι) (ν : K) (s : ℝ) :
    shearPolynomial D.affine ν (s+1) -
      realMap ((D.affine.linear 0 * D.affine.linear 1)⁻¹).toAddMonoidHom (shearPolynomial D.affine ν s) =
      latticeInclusion ν := by
  set M := realEquiv ((D.affine.linear 0 * D.affine.linear 1)⁻¹).toAddEquiv
  have hmap : ∀ x, realMap ((D.affine.linear 0 * D.affine.linear 1)⁻¹).toAddMonoidHom x = M x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul r k => rw [realMap_apply_tmul, realEquiv_apply_tmul]; rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  rw [hmap]
  have hw : M (M (latticeInclusion ν) - latticeInclusion ν) = M (latticeInclusion ν) - latticeInclusion ν :=
    nilpotent_square D (latticeInclusion ν)
  simp only [shearPolynomial]
  rw [map_add, map_smul, map_smul, hw]
  module

theorem shearPolynomial_defect {K : Type} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type} (D : CuspDatum K ι) (ν : K) (s : ℝ) :
    shearPolynomial D.affine ν (s+1) -
      realMap ((D.affine.linear 0 * D.affine.linear 1)⁻¹).toAddMonoidHom (shearPolynomial D.affine ν s) =
      latticeInclusion ν :=
  shear_defect D ν s

section LatticeModel

variable {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K] {ι : Type v}

/-- The cusp coordinates of the lattice, as a `ℤ`-linear map. -/
private def latticeCoordinates (D : CuspDatum K ι) : K →ₗ[ℤ] ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
  ((realCoordinates D).toLinearMap.restrictScalars ℤ).comp latticeInclusion.toIntLinearMap

private theorem latticeCoordinates_apply (D : CuspDatum K ι) (k : K) :
    latticeCoordinates D k = realCoordinates D (latticeInclusion k) := rfl

private theorem latticeCoordinates_injective (D : CuspDatum K ι) :
    Function.Injective (latticeCoordinates D) :=
  (realCoordinates D).injective.comp latticeInclusion_injective

private theorem realEquiv_monodromy_lattice (D : CuspDatum K ι) (k : K) :
    realEquiv ((D.affine.linear 0 * D.affine.linear 1)⁻¹).toAddEquiv (latticeInclusion k) =
      latticeInclusion ((D.affine.linear 0 * D.affine.linear 1)⁻¹ k) :=
  realEquiv_latticeInclusion _ k

private theorem lattice_map_mono (D : CuspDatum K ι) :
    (LinearMap.range (latticeCoordinates D)).map
      (((monoEquiv D.block).toLinearEquiv.restrictScalars ℤ :
        ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ≃ₗ[ℤ] ((Fin 2 → ℝ) × (Fin 2 → ℝ))) :
          ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →ₗ[ℤ] ((Fin 2 → ℝ) × (Fin 2 → ℝ))) =
      LinearMap.range (latticeCoordinates D) := by
  have hm : ∀ k, monoEquiv D.block (latticeCoordinates D k) =
      latticeCoordinates D ((D.affine.linear 0 * D.affine.linear 1)⁻¹ k) := by
    intro k
    rw [latticeCoordinates_apply, latticeCoordinates_apply, ← realCoordinates_monodromy,
      realEquiv_monodromy_lattice]
  ext v
  constructor
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨_, (hm k).symm⟩
  · rintro ⟨k, rfl⟩
    refine ⟨latticeCoordinates D ((D.affine.linear 0 * D.affine.linear 1) k), ⟨_, rfl⟩, ?_⟩
    change monoEquiv D.block _ = _
    rw [hm, ← LinearEquiv.mul_apply, inv_mul_cancel]
    rfl

end LatticeModel

/-- The lattice model `(ℝ² × ℝ², Λ, (z, y) ↦ (z, y + B z))` of the boundary. -/
def latticeModel {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type v} (D : CuspDatum K ι) :
    MappingTorus.LatticeModel.Data ((Fin 2 → ℝ) × (Fin 2 → ℝ)) where
  lattice := LinearMap.range (latticeCoordinates D)
  monodromy := monoEquiv D.block
  integral := LinearEquiv.ofSubmodules ((monoEquiv D.block).toLinearEquiv.restrictScalars ℤ) _ _
    (lattice_map_mono D)
  integral_apply _ := rfl

section LatticeModelValues

variable {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K] {ι : Type v}

private theorem latticeModel_mem (D : CuspDatum K ι) (x : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    x ∈ (latticeModel D).lattice ↔ ∃ k : K, x = realCoordinates D (latticeInclusion k) := by
  change x ∈ LinearMap.range (latticeCoordinates D) ↔ _
  rw [LinearMap.mem_range]
  exact ⟨fun ⟨k, hk⟩ => ⟨k, hk.symm⟩, fun ⟨k, hk⟩ => ⟨k, hk.symm⟩⟩

private theorem latticeModel_mem_int (D : CuspDatum K ι) (x : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    x ∈ (latticeModel D).lattice ↔
      ∃ a b : Fin 2 → ℤ, x = ((fun i => (a i : ℝ)), (fun i => (b i : ℝ))) := by
  rw [latticeModel_mem]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨_, _, realCoordinates_lattice D k⟩
  · rintro ⟨a, b, rfl⟩
    refine ⟨D.coordinates.symm (a, b), ?_⟩
    rw [realCoordinates_lattice, AddEquiv.apply_symm_apply]

end LatticeModelValues

/-- The lattice of the model is discrete. -/
def latticeModelDiscrete {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type v} (D : CuspDatum K ι) : DiscreteTopology (latticeModel D).lattice := by
  have h : IsDiscrete ((latticeModel D).lattice : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ))) := by
    rw [isDiscrete_iff_forall_mem_exists_isOpen]
    intro p hp
    refine ⟨Metric.ball p (1/2), Metric.isOpen_ball, ?_⟩
    ext q
    simp only [Set.mem_inter_iff, Metric.mem_ball, SetLike.mem_coe, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hq, hql⟩
      have hd : q - p ∈ (latticeModel D).lattice := sub_mem hql hp
      obtain ⟨a, b, hab⟩ := (latticeModel_mem_int D _).mp hd
      have hn : ‖q - p‖ < 1/2 := by rwa [← dist_eq_norm]
      have hsmall : ∀ n : ℤ, |(n : ℝ)| < 1/2 → n = 0 := by
        intro n hn
        have : |n| < 1 := by
          have h1 : (|n| : ℝ) < 1 := by push_cast; linarith
          exact_mod_cast h1
        exact Int.abs_lt_one_iff.mp this
      rw [hab] at hn
      have ha : a = 0 := funext fun i => by
        apply hsmall
        have h1 := norm_fst_le ((fun i => (a i : ℝ)), (fun i => (b i : ℝ)))
        have h2 := norm_le_pi_norm (fun i => (a i : ℝ)) i
        simp only [Real.norm_eq_abs] at h2
        linarith
      have hb : b = 0 := funext fun i => by
        apply hsmall
        have h1 := norm_snd_le ((fun i => (a i : ℝ)), (fun i => (b i : ℝ)))
        have h2 := norm_le_pi_norm (fun i => (b i : ℝ)) i
        simp only [Real.norm_eq_abs] at h2
        linarith
      subst ha hb
      have : q - p = 0 := by rw [hab]; ext <;> simp
      exact sub_eq_zero.mp this
    · rintro rfl
      exact ⟨Metric.mem_ball_self (by norm_num), hp⟩
  exact isDiscrete_iff_discreteTopology.mp h

theorem latticeModel_values {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type v} (D : CuspDatum K ι) :
    letI := latticeModelDiscrete D
    (∀ x, x ∈ (latticeModel D).lattice ↔ ∃ k : K, x = realCoordinates D (latticeInclusion k)) ∧
    (∀ x, (latticeModel D).monodromy x =
      (x.1,x.2+(D.block.map (Int.cast : ℤ → ℝ)).mulVec x.1)) ∧
    DiscreteTopology (latticeModel D).lattice ∧ IsZLattice ℝ (latticeModel D).lattice := by
  letI := latticeModelDiscrete D
  refine ⟨latticeModel_mem D, fun x => rfl, latticeModelDiscrete D, ⟨?_⟩⟩
  rw [eq_top_iff]
  intro v hv
  clear hv
  obtain ⟨x, rfl⟩ := (realCoordinates D).surjective v
  have hx : x ∈ Submodule.span ℝ (Set.range (latticeInclusion (K := K))) := by
    induction x using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | tmul r k =>
      rw [show r ⊗ₜ[ℤ] k = r • latticeInclusion k by
        rw [latticeInclusion_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    | add x y hx hy => exact add_mem hx hy
  have hmap := Submodule.mem_map_of_mem (f := (realCoordinates D).toLinearMap) hx
  rw [Submodule.map_span] at hmap
  refine Submodule.span_mono ?_ hmap
  rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
  exact (latticeModel_mem D _).mpr ⟨k, rfl⟩

section Boundary

variable {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K] {ι : Type v}

/-- The peripheral transformation on representatives: `[x] ↦ [M x + c₀]`. -/
private theorem peripheral_mk (D : FiniteAffineData K) (x : RealSpace K) :
    peripheralHomeomorph D (torusMk x) =
      torusMk (realEquiv ((D.linear 0 * D.linear 1)⁻¹).toAddEquiv x + peripheralShift D) := by
  rw [peripheralHomeomorph_apply, affineTorusAction_mk, map_add]
  have hP := ((finiteLift D 0 * finiteLift D 1)⁻¹).compatible
  rw [peripheral_shift] at hP
  have hb : ((finiteLift D 0 * finiteLift D 1)⁻¹).base =
      (cyclicGenerator D.order 0 * cyclicGenerator D.order 1)⁻¹ := rfl
  rw [hb] at hP
  have hra : realAction D ((cyclicGenerator D.order 0 * cyclicGenerator D.order 1)⁻¹) =
      realEquiv ((D.linear 0 * D.linear 1)⁻¹).toAddEquiv := by
    rw [realAction, map_inv, map_mul, latticeAction_generator, latticeAction_generator]
  rw [← hP, hra]
  rfl

/-- Conjugate homeomorphisms have conjugate integer powers. -/
private theorem conj_zpow {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (τ : X ≃ₜ Y) (f : X ≃ₜ X) (f' : Y ≃ₜ Y) (h : ∀ x, τ (f x) = f' (τ x)) (n : ℤ) (x : X) :
    τ ((f ^ n) x) = (f' ^ n) (τ x) := by
  have h' : ∀ y, τ (f.symm (τ.symm y)) = f'.symm y := by
    intro y
    apply f'.injective
    rw [← h, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  induction n using Int.induction_on generalizing x with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, zpow_add_one, Homeomorph.mul_apply, Homeomorph.mul_apply, ih, h]
  | pred n ih =>
    rw [zpow_sub_one, zpow_sub_one, Homeomorph.mul_apply, Homeomorph.mul_apply]
    have e1 : ∀ z, f⁻¹ z = f.symm z := fun _ => rfl
    have e2 : ∀ z, f'⁻¹ z = f'.symm z := fun _ => rfl
    rw [e1, e2, ih, show τ (f.symm x) = f'.symm (τ x) by simpa using h' (τ x)]

/-- Conjugate homeomorphisms have homeomorphic mapping tori. -/
private def torusConj {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (τ : X ≃ₜ Y) (f : X ≃ₜ X) (f' : Y ≃ₜ Y) (h : ∀ x, τ (f x) = f' (τ x)) :
    MappingTorus.Torus f ≃ₜ MappingTorus.Torus f' :=
  Homeomorph.Quotient.congr ((Homeomorph.refl ℝ).prodCongr τ) fun p q => by
    change (∃ n : ℤ, MappingTorus.deck f n p = q) ↔
      (∃ n : ℤ, MappingTorus.deck f' n (p.1, τ p.2) = (q.1, τ q.2))
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨n, Prod.ext rfl (conj_zpow τ f f' h (-n) p.2).symm⟩
    · rintro ⟨n, hn⟩
      refine ⟨n, Prod.ext ?_ ?_⟩
      · have := congrArg Prod.fst hn
        simpa [MappingTorus.deck] using this
      · apply τ.injective
        have := congrArg Prod.snd hn
        change (f' ^ (-n)) (τ p.2) = τ q.2 at this
        rw [← this]
        exact conj_zpow τ f f' h (-n) p.2

private theorem torusConj_mk {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (τ : X ≃ₜ Y) (f : X ≃ₜ X) (f' : Y ≃ₜ Y) (h : ∀ x, τ (f x) = f' (τ x)) (s : ℝ) (x : X) :
    torusConj τ f f' h (MappingTorus.mk f (s, x)) = MappingTorus.mk f' (s, τ x) := rfl

/-- The torus `(ℝ ⊗ Λ)/Λ ≅ (ℝ² × ℝ²)/Λ` of the cusp coordinates. -/
private def fibreHomeomorph (D : CuspDatum K ι) : LatticeTorus K ≃ₜ (latticeModel D).Fibre :=
  Homeomorph.Quotient.congr
    { toEquiv := (realCoordinates D).toEquiv
      continuous_toFun := realCoordinates_continuous D
      continuous_invFun := realCoordinates_symm_continuous D } fun x y => by
    change QuotientAddGroup.leftRel _ x y ↔ (latticeModel D).lattice.quotientRel _ _
    rw [QuotientAddGroup.leftRel_apply, Submodule.quotientRel_def, latticeModel_mem]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨-k, ?_⟩
      have h1 : latticeInclusion (-k) = x - y := by rw [map_neg, hk]; abel
      change realCoordinates D x - realCoordinates D y = realCoordinates D (latticeInclusion (-k))
      rw [h1, map_sub]
    · rintro ⟨k, hk⟩
      refine ⟨-k, (realCoordinates D).injective ?_⟩
      change realCoordinates D (latticeInclusion (-k)) = realCoordinates D (-x + y)
      rw [map_neg, map_neg, ← hk, map_add, map_neg]
      abel

private theorem fibreHomeomorph_mk (D : CuspDatum K ι) (x : RealSpace K) :
    fibreHomeomorph D (torusMk x) = (latticeModel D).lattice.mkQ (realCoordinates D x) := rfl

private theorem fibreHomeomorph_peripheral (D : CuspDatum K ι) (t : LatticeTorus K) :
    fibreHomeomorph D (peripheralHomeomorph D.affine t) =
      (latticeModel D).affine (realCoordinates D (peripheralShift D.affine)) (fibreHomeomorph D t) := by
  obtain ⟨x, rfl⟩ := torusMk_surjective t
  rw [peripheral_mk, fibreHomeomorph_mk, fibreHomeomorph_mk, MappingTorus.LatticeModel.Data.affine_apply,
    MappingTorus.LatticeModel.Data.fibreMonodromy_mk, map_add, realCoordinates_monodromy, map_add]
  rfl

end Boundary

/-- The boundary is the lattice-model mapping torus of the cusp coordinates. -/
def latticeModelBoundary {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type v} (D : CuspDatum K ι) :
    Boundary D.affine ≃ₜ (latticeModel D).Total (realCoordinates D (peripheralShift D.affine)) :=
  (torusConj (fibreHomeomorph D) (peripheralHomeomorph D.affine).symm
      ((latticeModel D).affine (realCoordinates D (peripheralShift D.affine))).symm (fun t => by
    apply ((latticeModel D).affine (realCoordinates D (peripheralShift D.affine))).injective
    rw [Homeomorph.apply_symm_apply, ← fibreHomeomorph_peripheral, Homeomorph.apply_symm_apply])).trans
    (Homeomorph.Quotient.congr (Homeomorph.prodComm ℝ (latticeModel D).Fibre) fun _ _ => Iff.rfl)

theorem latticeModelBoundary_mk {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type v} (D : CuspDatum K ι) (x : RealSpace K) (s : ℝ) :
    latticeModelBoundary D (boundaryMk D.affine x s) =
      (latticeModel D).point (realCoordinates D (peripheralShift D.affine))
        ((latticeModel D).lattice.mkQ (realCoordinates D x)) s := rfl

section Shear

variable {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K] {ι : Type v}

private theorem shearPolynomial_continuous (D : FiniteAffineData K) (ν : K) :
    Continuous (shearPolynomial D ν) := by
  unfold shearPolynomial
  fun_prop

private theorem shearPolynomial_add (D : FiniteAffineData K) (ν μ : K) (s : ℝ) :
    shearPolynomial D (ν + μ) s = shearPolynomial D ν s + shearPolynomial D μ s := by
  simp only [shearPolynomial, map_add]
  module

private theorem shearPolynomial_neg (D : FiniteAffineData K) (ν : K) (s : ℝ) :
    shearPolynomial D (-ν) s = -shearPolynomial D ν s := by
  simp only [shearPolynomial, map_neg]
  module

private theorem shearPolynomial_zero (D : FiniteAffineData K) (s : ℝ) :
    shearPolynomial D 0 s = 0 := by
  simp [shearPolynomial]

/-- The coordinates of the shear polynomial, as a continuous curve. -/
private def shearLift (D : CuspDatum K ι) (ν : K) : C(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
  ⟨fun s => realCoordinates D (shearPolynomial D.affine ν s),
    (realCoordinates_continuous D).comp (shearPolynomial_continuous D.affine ν)⟩

/-- The translation section `s ↦ [b_ν(s)]` of the lattice model. -/
private def shearSection (D : CuspDatum K ι) (ν : K) : (latticeModel D).Section :=
  ⟨⟨fun s => (latticeModel D).lattice.mkQ (shearLift D ν s),
    (Submodule.continuous_mkQ _).comp (shearLift D ν).continuous⟩, by
    intro s
    change (latticeModel D).lattice.mkQ (realCoordinates D (shearPolynomial D.affine ν (s+1))) =
      (latticeModel D).lattice.mkQ (monoEquiv D.block (realCoordinates D (shearPolynomial D.affine ν s)))
    rw [← realCoordinates_monodromy]
    apply (Submodule.Quotient.eq _).mpr
    rw [latticeModel_mem]
    refine ⟨ν, ?_⟩
    rw [← map_sub]
    congr 1
    have h := shear_defect D ν s
    have hmap : realMap ((D.affine.linear 0 * D.affine.linear 1)⁻¹).toAddMonoidHom
        (shearPolynomial D.affine ν s) = realEquiv ((D.affine.linear 0 * D.affine.linear 1)⁻¹).toAddEquiv
          (shearPolynomial D.affine ν s) := by
      generalize shearPolynomial D.affine ν s = x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul r k => rw [realMap_apply_tmul, realEquiv_apply_tmul]; rfl
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    rw [hmap] at h
    exact h⟩

private theorem shearSection_apply (D : CuspDatum K ι) (ν : K) (s : ℝ) :
    (shearSection D ν).1 s = (latticeModel D).lattice.mkQ
      (realCoordinates D (shearPolynomial D.affine ν s)) := rfl

private theorem boundaryMk_surjective (D : FiniteAffineData K) (z : Boundary D) :
    ∃ x s, boundaryMk D x s = z := by
  obtain ⟨⟨s, t⟩, rfl⟩ := MappingTorus.mk_surjective _ z
  obtain ⟨x, rfl⟩ := torusMk_surjective t
  exact ⟨x, s, rfl⟩

end Shear

/-- The shear `S_ν [x, s] = [x + b_ν(s), s]` of the boundary. -/
def boundaryShear {K : Type u} [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K] {ι : Type v} (D : CuspDatum K ι) (ν : K) :
    Boundary D.affine ≃ₜ Boundary D.affine :=
  ((latticeModelBoundary D).trans ((latticeModel D).translation
    (realCoordinates D (peripheralShift D.affine)) (shearSection D ν))).trans
    (latticeModelBoundary D).symm

theorem boundaryShear_mk {K : Type u} [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K] {ι : Type v} (D : CuspDatum K ι) (ν : K)
    (x : RealSpace K) (s : ℝ) :
    boundaryShear D ν (boundaryMk D.affine x s) =
      boundaryMk D.affine (x + shearPolynomial D.affine ν s) s := by
  rw [boundaryShear, Homeomorph.trans_apply, Homeomorph.trans_apply, Homeomorph.symm_apply_eq,
    latticeModelBoundary_mk, latticeModelBoundary_mk,
    MappingTorus.LatticeModel.Data.translation_mk, shearSection_apply, ← map_add, ← map_add]

theorem boundaryShear_inverse {K : Type u} [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K] {ι : Type v} (D : CuspDatum K ι) (ν : K) :
    (boundaryShear D ν).symm = boundaryShear D (-ν) := by
  ext z
  obtain ⟨x, s, rfl⟩ := boundaryMk_surjective D.affine z
  rw [Homeomorph.symm_apply_eq, boundaryShear_mk, boundaryShear_mk, shearPolynomial_neg,
    neg_add_cancel_right]

theorem boundaryShear_composition {K : Type} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type} (D : CuspDatum K ι) (ν μ : K) :
    (boundaryShear D ν).trans (boundaryShear D μ) = boundaryShear D (ν+μ) ∧
    boundaryShear D 0 = Homeomorph.refl (Boundary D.affine) := by
  constructor
  · ext z
    obtain ⟨x, s, rfl⟩ := boundaryMk_surjective D.affine z
    rw [Homeomorph.trans_apply, boundaryShear_mk, boundaryShear_mk, boundaryShear_mk,
      shearPolynomial_add, add_assoc]
  · ext z
    obtain ⟨x, s, rfl⟩ := boundaryMk_surjective D.affine z
    rw [boundaryShear_mk, shearPolynomial_zero, add_zero]
    rfl

section Coinvariants

variable {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K] {ι : Type v}

/-- The lattice of the model is the lattice of the datum. -/
private def latticeEquiv (D : CuspDatum K ι) : K ≃ₗ[ℤ] (latticeModel D).lattice :=
  LinearEquiv.ofInjective (latticeCoordinates D) (latticeCoordinates_injective D)

private theorem latticeEquiv_apply (D : CuspDatum K ι) (k : K) :
    ((latticeEquiv D k : (latticeModel D).lattice) : (Fin 2 → ℝ) × (Fin 2 → ℝ)) =
      realCoordinates D (latticeInclusion k) := rfl

/-- The first cusp coordinate on the lattice of the model. -/
private def firstCoordinate (D : CuspDatum K ι) : (latticeModel D).lattice →ₗ[ℤ] (Fin 2 → ℤ) :=
  ((LinearMap.fst ℤ (Fin 2 → ℤ) (Fin 2 → ℤ)).comp D.coordinates.toIntLinearEquiv.toLinearMap).comp
    (latticeEquiv D).symm.toLinearMap

private theorem firstCoordinate_equiv (D : CuspDatum K ι) (k : K) :
    firstCoordinate D (latticeEquiv D k) = (D.coordinates k).1 := by
  simp [firstCoordinate]

private theorem firstCoordinate_surjective (D : CuspDatum K ι) :
    Function.Surjective (firstCoordinate D) := fun z =>
  ⟨latticeEquiv D (D.coordinates.symm (z, 0)), by rw [firstCoordinate_equiv, AddEquiv.apply_symm_apply]⟩

private theorem integral_equiv (D : CuspDatum K ι) (k : K) :
    (latticeModel D).integral (latticeEquiv D k) =
      latticeEquiv D ((D.affine.linear 0 * D.affine.linear 1)⁻¹ k) := by
  apply Subtype.ext
  rw [(latticeModel D).integral_apply, latticeEquiv_apply, latticeEquiv_apply]
  change monoEquiv D.block _ = _
  rw [← realCoordinates_monodromy, realEquiv_monodromy_lattice]

private theorem firstCoordinate_ker (D : CuspDatum K ι) :
    LinearMap.ker (firstCoordinate D) = (latticeModel D).image := by
  ext v
  obtain ⟨k, rfl⟩ := (latticeEquiv D).surjective v
  rw [LinearMap.mem_ker, firstCoordinate_equiv]
  constructor
  · intro hk
    obtain ⟨w, hw⟩ : ∃ w, D.block.mulVec w = -(D.coordinates k).2 := by
      refine ⟨D.block⁻¹.mulVec (-(D.coordinates k).2), ?_⟩
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ D.unimodular, Matrix.one_mulVec]
    refine ⟨latticeEquiv D (D.coordinates.symm (w, 0)), ?_⟩
    change latticeEquiv D _ - (latticeModel D).integral (latticeEquiv D _) = _
    rw [integral_equiv, ← map_sub]
    congr 1
    apply D.coordinates.injective
    rw [map_sub, coordinates_monodromy, AddEquiv.apply_symm_apply]
    have hk' : D.coordinates k = (0, (D.coordinates k).2) := Prod.ext hk rfl
    rw [hk']
    refine Prod.ext (by simp) ?_
    simp [hw]
  · rintro ⟨u, hu⟩
    obtain ⟨j, rfl⟩ := (latticeEquiv D).surjective u
    change latticeEquiv D j - (latticeModel D).integral (latticeEquiv D j) = latticeEquiv D k at hu
    rw [integral_equiv, ← map_sub] at hu
    have hk := (latticeEquiv D).injective hu
    rw [← hk, map_sub, coordinates_monodromy]
    simp

end Coinvariants

/-- The integral coinvariants `Λ / (I - M) Λ ≅ ℤ²`, by the first cusp coordinate. -/
def latticeCoinvariants {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type v} (D : CuspDatum K ι) : (latticeModel D).Coinvariants ≃+ (Fin 2 → ℤ) :=
  ((Submodule.quotEquivOfEq _ _ (firstCoordinate_ker D).symm).trans
    ((firstCoordinate D).quotKerEquivOfSurjective (firstCoordinate_surjective D))).toAddEquiv

theorem latticeCoinvariants_values {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type v} (D : CuspDatum K ι) (ν : K) :
    ∃ hν : realCoordinates D (latticeInclusion ν) ∈ (latticeModel D).lattice,
      latticeCoinvariants D ((latticeModel D).image.mkQ ⟨realCoordinates D (latticeInclusion ν),hν⟩) =
        (D.coordinates ν).1 := by
  refine ⟨(latticeEquiv D ν).2, ?_⟩
  have : (⟨realCoordinates D (latticeInclusion ν), (latticeEquiv D ν).2⟩ : (latticeModel D).lattice) =
      latticeEquiv D ν := rfl
  rw [this]
  change firstCoordinate D (latticeEquiv D ν) = _
  exact firstCoordinate_equiv D ν

theorem shear_full_class {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type v} (D : CuspDatum K ι) (ν : K) :
    letI : DiscreteTopology (latticeModel D).lattice := (latticeModel_values D).2.2.1
    ∃ f : (latticeModel D).Section,
      (∀ s, f.val s = (latticeModel D).lattice.mkQ (realCoordinates D (shearPolynomial D.affine ν s))) ∧
      latticeCoinvariants D ((latticeModel D).defect f) = (D.coordinates ν).1 ∧
      (boundaryShear D ν).trans (latticeModelBoundary D) =
        (latticeModelBoundary D).trans ((latticeModel D).translation
          (realCoordinates D (peripheralShift D.affine)) f) := by
  letI : DiscreteTopology (latticeModel D).lattice := (latticeModel_values D).2.2.1
  refine ⟨shearSection D ν, fun s => rfl, ?_, ?_⟩
  · have hd : ∀ s, shearLift D ν (s + 1) - (latticeModel D).monodromy (shearLift D ν s) =
        ((latticeEquiv D ν : (latticeModel D).lattice) : (Fin 2 → ℝ) × (Fin 2 → ℝ)) := by
      intro s
      change realCoordinates D (shearPolynomial D.affine ν (s+1)) -
        monoEquiv D.block (realCoordinates D (shearPolynomial D.affine ν s)) = _
      rw [← realCoordinates_monodromy, ← map_sub, latticeEquiv_apply]
      congr 1
      have h := shear_defect D ν s
      have hmap : realMap ((D.affine.linear 0 * D.affine.linear 1)⁻¹).toAddMonoidHom
          (shearPolynomial D.affine ν s) = realEquiv ((D.affine.linear 0 * D.affine.linear 1)⁻¹).toAddEquiv
            (shearPolynomial D.affine ν s) := by
        generalize shearPolynomial D.affine ν s = x
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul r k => rw [realMap_apply_tmul, realEquiv_apply_tmul]; rfl
        | add x y hx hy => rw [map_add, map_add, hx, hy]
      rwa [hmap] at h
    rw [(latticeModel D).defect_lift (shearSection D ν) (shearLift D ν) (fun s => rfl) _ hd]
    obtain ⟨hν, hval⟩ := latticeCoinvariants_values D ν
    exact hval
  · ext z
    simp [boundaryShear]

section Collar

variable {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K] {ι : Type v}

/-- The positive polynomial satisfies `k(s + 1) = M k(s) + c₀`. -/
private theorem positivePolynomial_shift (D : CuspDatum K ι) (s : ℝ) :
    positivePolynomial D.affine (s+1) =
      realEquiv ((D.affine.linear 0 * D.affine.linear 1)⁻¹).toAddEquiv
        (positivePolynomial D.affine s) + peripheralShift D.affine := by
  set M := realEquiv ((D.affine.linear 0 * D.affine.linear 1)⁻¹).toAddEquiv
  have hw : M (M (peripheralShift D.affine) - peripheralShift D.affine) =
      M (peripheralShift D.affine) - peripheralShift D.affine :=
    nilpotent_square D (peripheralShift D.affine)
  simp only [positivePolynomial]
  rw [map_add, map_smul, map_smul, hw]
  module

private theorem positivePolynomial_continuous (D : FiniteAffineData K) :
    Continuous (positivePolynomial D) := by
  unfold positivePolynomial
  fun_prop

/-- The dense-torus point `(exp(-L B z' + 2πi y'), r e^{2πis})` of the pure collar. -/
private def collarPoint (D : CuspDatum K ι) (x : RealSpace K) (s : ℝ) (r : Set.Ioo (0:ℝ) 1) :
    ToricOpen 2 1 :=
  let zy := realCoordinates D (x - positivePolynomial D.affine s)
  let L : ℂ := Real.log r.val + 2*Real.pi*Complex.I*s
  let u : Fin 2 → ℂ := fun i => Complex.exp
    (-L * ((D.block.map (Int.cast : ℤ → ℝ)).mulVec zy.1 i) + 2*Real.pi*Complex.I*(zy.2 i))
  let q : ℂ := (r.val : ℂ) * Complex.exp (2*Real.pi*Complex.I*s)
  ⟨(u, q), fun i => Complex.exp_ne_zero _, by
    have hq : ‖q‖ = r.val := by
      simp only [q, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos r.2.1]
      simp [Complex.mul_re]
    rw [hq]; exact ⟨r.2.1, r.2.2⟩⟩

private theorem collarPoint_q (D : CuspDatum K ι) (x : RealSpace K) (s : ℝ) (r : Set.Ioo (0:ℝ) 1) :
    (collarPoint D x s r).val.2 = Complex.exp ((Real.log r.val : ℂ) + 2*Real.pi*Complex.I*s) := by
  rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log r.2.1]
  rfl

private theorem collarPoint_u (D : CuspDatum K ι) (x : RealSpace K) (s : ℝ) (r : Set.Ioo (0:ℝ) 1)
    (i : Fin 2) :
    (collarPoint D x s r).val.1 i = Complex.exp
      (-((Real.log r.val : ℂ) + 2*Real.pi*Complex.I*s) *
        ((D.block.map (Int.cast : ℤ → ℝ)).mulVec
          (realCoordinates D (x - positivePolynomial D.affine s)).1 i) +
        2*Real.pi*Complex.I*((realCoordinates D (x - positivePolynomial D.affine s)).2 i)) := rfl

/-- The collar point is invariant under the peripheral identification `(x, s) ↦ (M x + c₀, s + 1)`. -/
private theorem collarPoint_peripheral (D : CuspDatum K ι) (x : RealSpace K) (s : ℝ)
    (r : Set.Ioo (0:ℝ) 1) :
    collarPoint D (realEquiv ((D.affine.linear 0 * D.affine.linear 1)⁻¹).toAddEquiv x +
      peripheralShift D.affine) (s+1) r = collarPoint D x s r := by
  have hc : realCoordinates D (realEquiv ((D.affine.linear 0 * D.affine.linear 1)⁻¹).toAddEquiv x +
      peripheralShift D.affine - positivePolynomial D.affine (s+1)) =
      monoEquiv D.block (realCoordinates D (x - positivePolynomial D.affine s)) := by
    have hv : realEquiv ((D.affine.linear 0 * D.affine.linear 1)⁻¹).toAddEquiv x +
        peripheralShift D.affine - positivePolynomial D.affine (s+1) =
        realEquiv ((D.affine.linear 0 * D.affine.linear 1)⁻¹).toAddEquiv
          (x - positivePolynomial D.affine s) := by
      rw [positivePolynomial_shift, map_sub]; abel
    rw [hv, realCoordinates_monodromy]
  apply Subtype.ext
  refine Prod.ext (funext fun i => ?_) ?_
  · rw [collarPoint_u, collarPoint_u, hc, monoEquiv_apply]
    congr 1
    simp only [Pi.add_apply]
    push_cast
    ring
  · rw [collarPoint_q, collarPoint_q]
    push_cast
    rw [mul_add, mul_one, ← add_assoc, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

end Collar

section PureDense

variable {g : ℕ} {ι' : Type v}

private theorem periodicFan_nonempty'' (P : PeriodicFan g ι') : Nonempty ι' := by
  have h : (0 : Fin g → ℝ) ∈ ⋃ i, fanSlice P.fan i := by rw [P.complete]; trivial
  obtain ⟨i, -⟩ := Set.mem_iUnion.mp h
  exact ⟨i⟩

private theorem torusCharacter_eq'' (fan : SmoothFan (g+1) ι') (i j : ι') (u : Fin g → ℂ) (q : ℂ)
    (hu : ∀ j, u j ≠ 0) (hq : q ≠ 0) :
    toricChartMap fan i (torusCharacter fan i u q hu hq) =
      toricChartMap fan j (torusCharacter fan j u q hu hq) := by
  obtain ⟨k, hi, hj, -⟩ := fan.intersections i j
  exact Quotient.sound ⟨k, hi, hj, torusCharacter fan k u q hu hq, MonoidHom.ext fun _ => rfl,
    MonoidHom.ext fun _ => rfl⟩

private theorem torusCharacter_height'' (P : PeriodicFan g ι') (i : ι') (u : Fin g → ℂ) (q : ℂ)
    (hu : ∀ j, u j ≠ 0) (hq : q ≠ 0) :
    toricHeight P.fan P.heightOne (toricChartMap P.fan i (torusCharacter P.fan i u q hu hq))=q := by
  rw [toricHeight_chart, torusCharacter_apply]
  simp [heightCharacter, Fin.castSucc_ne_last]

/-- On the dense torus the pure action multiplies by `q^{Bm}`. -/
private theorem pure_dense_formula (P : PeriodicFan g ι') (m : Fin g → ℤ) (p : ToricOpen g 1) :
    (letI := pureAction P 1; Multiplicative.ofAdd m • denseTorusPoint P 1 p) =
      denseTorusPoint P 1 ⟨((fun j => p.val.1 j * p.val.2 ^ (P.block.mulVec m j)), p.val.2), by
          refine ⟨fun j => ?_, p.property.2⟩
          exact mul_ne_zero (p.property.1 j) (zpow_ne_zero _ (norm_pos_iff.mp p.property.2.1))⟩ := by
  have : Nonempty ι' := periodicFan_nonempty'' P
  have hu : ∀ j, p.val.1 j ≠ 0 := p.property.1
  have hq : p.val.2 ≠ 0 := norm_pos_iff.mp p.property.2.1
  set i := Classical.arbitrary ι'
  have hp : ‖toricHeight P.fan P.heightOne (toricChartMap P.fan i
      (torusCharacter P.fan i p.val.1 p.val.2 hu hq))‖ < 1 := by
    rw [torusCharacter_height'']; exact p.property.2.2
  apply Subtype.ext
  change (correctedToricAction P.fan P.heightOne P.block P.shears 1 (pureUnits g 1) m
    ⟨toricChartMap P.fan i (torusCharacter P.fan i p.val.1 p.val.2 hu hq), hp⟩).val = _
  rw [correctedToricAction_chart]
  refine Eq.trans ?_ (torusCharacter_eq'' P.fan (P.shears.permutation (Multiplicative.ofAdd m) i) i _ _ _ _)
  congr 1
  refine MonoidHom.ext fun n => ?_
  rw [show n = Multiplicative.ofAdd (Multiplicative.toAdd n) from rfl,
    correctedChartAction_character, torusCharacter_apply, torusCharacter_apply,
    torusCharacter_height'']
  simp only [shearCharacter, Fin.lastCases_castSucc, Fin.lastCases_last, pureUnits, one_zpow,
    Finset.prod_const_one, one_mul]
  rw [zpow_add₀ hq, zpow_sum_of_ne hq]
  have h1 : ∀ x : Fin g, (Multiplicative.toAdd n).val x.castSucc * (P.block *ᵥ m) x =
      (P.block *ᵥ m) x * (Multiplicative.toAdd n).val x.castSucc := fun _ => mul_comm _ _
  simp only [mul_zpow, Finset.prod_mul_distrib, h1, zpow_mul]
  ring

end PureDense

section CollarLattice

variable {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K] {ι : Type v}

private theorem collarPoint_q_eq (D : CuspDatum K ι) (x x' : RealSpace K) (s : ℝ)
    (r : Set.Ioo (0:ℝ) 1) : (collarPoint D x s r).val.2 = (collarPoint D x' s r).val.2 := rfl

/-- A lattice translation of `x` changes the collar point by the pure action of the first
coordinate. -/
private theorem collarPoint_lattice (D : CuspDatum K ι) (x : RealSpace K) (ll : K) (s : ℝ)
    (r : Set.Ioo (0:ℝ) 1) :
    denseTorusPoint D.fan 1 (collarPoint D (x + latticeInclusion ll) s r) =
      (letI := pureAction D.fan 1; Multiplicative.ofAdd (D.coordinates ll).1 •
        denseTorusPoint D.fan 1 (collarPoint D x s r)) := by
  rw [pure_dense_formula]
  congr 1
  apply Subtype.ext
  refine Prod.ext (funext fun j => ?_) rfl
  change (collarPoint D (x + latticeInclusion ll) s r).val.1 j =
    (collarPoint D x s r).val.1 j * (collarPoint D x s r).val.2 ^ (D.fan.block.mulVec (D.coordinates ll).1 j)
  rw [collarPoint_u, collarPoint_u, collarPoint_q]
  have hc : realCoordinates D (x + latticeInclusion ll - positivePolynomial D.affine s) =
      realCoordinates D (x - positivePolynomial D.affine s) + realCoordinates D (latticeInclusion ll) := by
    rw [← map_add]; congr 1; abel
  rw [hc, realCoordinates_lattice, D.fan_block, Matrix.neg_mulVec, Pi.neg_apply, zpow_neg,
    ← Complex.exp_int_mul]
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Matrix.mulVec_add]
  rw [← div_eq_mul_inv, ← Complex.exp_sub]
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨(D.coordinates ll).2 j, ?_⟩
  rw [← cast_mulVec]
  push_cast
  ring

private theorem block_isUnit (D : CuspDatum K ι) :
    IsUnit (D.block.map (Int.cast : ℤ → ℝ)) := by
  rw [Matrix.isUnit_iff_isUnit_det, ← Int.cast_det]
  exact (Int.isUnit_iff.mp D.unimodular).elim (fun h => by simp [h]) (fun h => by simp [h])

/-- Two collar points at the same level related by the pure action come from torus-equal
representatives. -/
private theorem collarPoint_same_level (D : CuspDatum K ι) (x x' : RealSpace K) (s : ℝ)
    (r : Set.Ioo (0:ℝ) 1) (m : Fin 2 → ℤ)
    (h : denseTorusPoint D.fan 1 (collarPoint D x' s r) =
      (letI := pureAction D.fan 1; Multiplicative.ofAdd m • denseTorusPoint D.fan 1 (collarPoint D x s r))) :
    torusMk x' = torusMk x := by
  rw [pure_dense_formula] at h
  have h' := congrArg Subtype.val (dense_injective D.fan 1 h)
  have hu : ∀ j, (collarPoint D x' s r).val.1 j =
      (collarPoint D x s r).val.1 j * (collarPoint D x s r).val.2 ^ (D.fan.block.mulVec m j) :=
    fun j => congrFun (congrArg Prod.fst h') j
  set zy := realCoordinates D (x - positivePolynomial D.affine s)
  set zy' := realCoordinates D (x' - positivePolynomial D.affine s)
  set L : ℂ := (Real.log r.val : ℂ) + 2*Real.pi*Complex.I*s
  have hlog : Real.log r.val ≠ 0 := (Real.log_neg r.2.1 r.2.2).ne
  have hpi : (0:ℝ) < Real.pi := Real.pi_pos
  have hkey : ∀ j, ∃ k : ℤ,
      (D.block.map (Int.cast : ℤ → ℝ)).mulVec zy'.1 j =
        (D.block.map (Int.cast : ℤ → ℝ)).mulVec zy.1 j + ((D.block.mulVec m) j : ℝ) ∧
      zy'.2 j = zy.2 j + k := by
    intro j
    have hj := hu j
    rw [collarPoint_u, collarPoint_u, collarPoint_q, D.fan_block, Matrix.neg_mulVec, Pi.neg_apply,
      zpow_neg, ← Complex.exp_int_mul, ← div_eq_mul_inv, ← Complex.exp_sub] at hj
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hj
    refine ⟨k, ?_, ?_⟩
    · have hre := congrArg Complex.re hk
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.intCast_re,
        Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat, Complex.add_im, Complex.mul_im] at hre
      have : Real.log r.val * ((D.block.map (Int.cast : ℤ → ℝ)).mulVec zy'.1 j -
          (D.block.map (Int.cast : ℤ → ℝ)).mulVec zy.1 j - ((D.block.mulVec m) j : ℝ)) = 0 := by
        linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hlog
      · linarith
    · have him := congrArg Complex.im hk
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.intCast_re,
        Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat, Complex.add_im, Complex.mul_im,
        Complex.sub_im] at him
      have hre := congrArg Complex.re hk
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.intCast_re,
        Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat, Complex.add_im, Complex.mul_im] at hre
      have hc : (D.block.map (Int.cast : ℤ → ℝ)).mulVec zy'.1 j =
          (D.block.map (Int.cast : ℤ → ℝ)).mulVec zy.1 j + ((D.block.mulVec m) j : ℝ) := by
        have : Real.log r.val * ((D.block.map (Int.cast : ℤ → ℝ)).mulVec zy'.1 j -
            (D.block.map (Int.cast : ℤ → ℝ)).mulVec zy.1 j - ((D.block.mulVec m) j : ℝ)) = 0 := by
          linarith
        rcases mul_eq_zero.mp this with h0 | h0
        · exact absurd h0 hlog
        · linarith
      rw [hc] at him
      have : 2 * Real.pi * (zy'.2 j - zy.2 j - k) = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · linarith
      · linarith
  choose k hk using hkey
  have hz : zy'.1 = zy.1 + (fun i => (m i : ℝ)) := by
    apply (Matrix.mulVec_injective_iff_isUnit.mpr (block_isUnit D))
    funext j
    rw [(hk j).1, Matrix.mulVec_add, Pi.add_apply]
    congr 1
    exact congrFun (cast_mulVec D.block m) j
  have hy : zy'.2 = zy.2 + (fun i => (k i : ℝ)) := funext fun j => (hk j).2
  have hdiff : realCoordinates D (x' - x) =
      realCoordinates D (latticeInclusion (D.coordinates.symm (m, k))) := by
    rw [realCoordinates_lattice, AddEquiv.apply_symm_apply]
    have : x' - x = (x' - positivePolynomial D.affine s) - (x - positivePolynomial D.affine s) := by abel
    rw [this, map_sub]
    change zy' - zy = _
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sub, hz]; abel
    · rw [Prod.snd_sub, hy]; abel
  have hx := (realCoordinates D).injective hdiff
  apply (QuotientAddGroup.eq).mpr
  refine ⟨-D.coordinates.symm (m, k), ?_⟩
  rw [map_neg, ← hx]
  abel

/-- Iterating the peripheral identification lifts to representatives with the same collar
point. -/
private theorem collar_iterate (D : CuspDatum K ι) (r : Set.Ioo (0:ℝ) 1) (n : ℤ)
    (x : RealSpace K) (s : ℝ) :
    ∃ x'' : RealSpace K, torusMk x'' = ((peripheralHomeomorph D.affine) ^ n) (torusMk x) ∧
      collarPoint D x'' (s + n) r = collarPoint D x s r := by
  induction n using Int.induction_on with
  | zero => exact ⟨x, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨x₁, h₁, h₂⟩ := ih
    refine ⟨realEquiv ((D.affine.linear 0 * D.affine.linear 1)⁻¹).toAddEquiv x₁ +
      peripheralShift D.affine, ?_, ?_⟩
    · rw [← peripheral_mk, h₁, show ((n : ℤ) + 1 : ℤ) = 1 + n by ring, zpow_add, zpow_one,
        Homeomorph.mul_apply]
    · rw [← h₂, show s + (((n : ℤ) + 1 : ℤ) : ℝ) = (s + n) + 1 by push_cast; ring,
        collarPoint_peripheral, Int.cast_natCast]
  | pred n ih =>
    obtain ⟨x₁, h₁, h₂⟩ := ih
    set M := realEquiv ((D.affine.linear 0 * D.affine.linear 1)⁻¹).toAddEquiv
    refine ⟨M.symm (x₁ - peripheralShift D.affine), ?_, ?_⟩
    · have hp : peripheralHomeomorph D.affine (torusMk (M.symm (x₁ - peripheralShift D.affine))) =
          torusMk x₁ := by
        rw [peripheral_mk, LinearEquiv.apply_symm_apply, sub_add_cancel]
      rw [show (-(n : ℤ) - 1 : ℤ) = -1 + -n by ring, zpow_add, zpow_neg_one, Homeomorph.mul_apply,
        ← h₁, ← hp]
      exact ((peripheralHomeomorph D.affine).symm_apply_apply _).symm
    · have := collarPoint_peripheral D (M.symm (x₁ - peripheralShift D.affine))
        (s + ((-(n : ℤ) - 1 : ℤ) : ℝ)) r
      rw [LinearEquiv.apply_symm_apply, sub_add_cancel,
        show s + ((-(n : ℤ) - 1 : ℤ) : ℝ) + 1 = s + ((-(n:ℤ) : ℤ) : ℝ) by push_cast; ring] at this
      rw [← this, h₂]

/-- The parametrization `(x, s, r) ↦ [dense(collarPoint)]` of the punctured pure cap. -/
private def collarMap (D : CuspDatum K ι) (p : (RealSpace K × ℝ) × Set.Ioo (0:ℝ) 1) :
    PureCap D.fan :=
  letI := pureAction D.fan 1
  Quotient.mk _ (denseTorusPoint D.fan 1 (collarPoint D p.1.1 p.1.2 p.2))

/-- The boundary parametrization `(x, s, r) ↦ ([x, s], r)`. -/
private def boundaryParam (D : FiniteAffineData K) (p : (RealSpace K × ℝ) × Set.Ioo (0:ℝ) 1) :
    Boundary D × Set.Ioo (0:ℝ) 1 :=
  (boundaryMk D p.1.1 p.1.2, p.2)

private theorem pure_height_smul (D : CuspDatum K ι) (γ : Multiplicative (Fin 2 → ℤ))
    (y : ToricTube D.fan.fan D.fan.heightOne 1) :
    toricHeight D.fan.fan D.fan.heightOne (letI := pureAction D.fan 1; γ • y).val =
      toricHeight D.fan.fan D.fan.heightOne y.val :=
  (correctedToricAction_laws D.fan.fan D.fan.heightOne D.fan.block D.fan.shears 1 (pureUnits 2 1)
    γ.toAdd 0 y).2.2.2

private theorem periph_symm_zpow (D : FiniteAffineData K) (n : ℤ) :
    ((peripheralHomeomorph D).symm ^ (-n)) = (peripheralHomeomorph D) ^ n := by
  rw [show (peripheralHomeomorph D).symm = (peripheralHomeomorph D)⁻¹ from rfl, inv_zpow',
    neg_neg]

/-- The collar map and the boundary parametrization have the same fibres. -/
private theorem collar_fibres (D : CuspDatum K ι) (a b : (RealSpace K × ℝ) × Set.Ioo (0:ℝ) 1) :
    boundaryParam D.affine a = boundaryParam D.affine b ↔ collarMap D a = collarMap D b := by
  letI := pureAction D.fan 1
  obtain ⟨⟨x, s⟩, r⟩ := a
  obtain ⟨⟨x', s'⟩, r'⟩ := b
  constructor
  · intro h
    simp only [boundaryParam, Prod.mk.injEq] at h
    obtain ⟨hb, rfl⟩ := h
    obtain ⟨n, hs, hx⟩ := (MappingTorus.mk_eq_mk_iff _ _ _).mp hb
    simp only at hs hx
    rw [periph_symm_zpow] at hx
    obtain ⟨x'', h₁, h₂⟩ := collar_iterate D r n x s
    rw [← h₁] at hx
    obtain ⟨ll, hll⟩ := (QuotientAddGroup.eq).mp hx.symm
    have hx' : x' = x'' + latticeInclusion ll := by rw [hll]; abel
    change Quotient.mk _ _ = Quotient.mk _ _
    apply Quotient.sound
    refine ⟨(Multiplicative.ofAdd (D.coordinates ll).1)⁻¹, ?_⟩
    change _ • denseTorusPoint D.fan 1 (collarPoint D x' s' r) = denseTorusPoint D.fan 1 (collarPoint D x s r)
    rw [hx', hs, collarPoint_lattice, inv_smul_smul, h₂]
  · intro h
    obtain ⟨γ, hγ⟩ := Quotient.exact h
    change γ • denseTorusPoint D.fan 1 (collarPoint D x' s' r') =
      denseTorusPoint D.fan 1 (collarPoint D x s r) at hγ
    have hq : (collarPoint D x s r).val.2 = (collarPoint D x' s' r').val.2 := by
      have := congrArg (fun y : ToricTube D.fan.fan D.fan.heightOne 1 =>
        toricHeight D.fan.fan D.fan.heightOne y.val) hγ
      simp only [pure_height_smul, toricHeight_dense] at this
      exact this.symm
    rw [collarPoint_q, collarPoint_q] at hq
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hq
    have hpi : (0:ℝ) < Real.pi := Real.pi_pos
    have hre := congrArg Complex.re hn
    have him := congrArg Complex.im hn
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.add_im, Complex.mul_im] at hre him
    have hr : r = r' := by
      apply Subtype.ext
      have h1 : Real.log r.val = Real.log r'.val := by linarith
      exact Real.log_injOn_pos r.2.1 r'.2.1 h1
    subst hr
    have hs : s = s' + n := by
      have : 2 * Real.pi * (s - s' - n) = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · linarith
      · linarith
    obtain ⟨x'', h₁, h₂⟩ := collar_iterate D r n x' s'
    rw [← hs] at h₂
    rw [← h₂] at hγ
    have hx := collarPoint_same_level D x'' x s r (Multiplicative.toAdd γ) hγ.symm
    refine Prod.ext ?_ rfl
    apply (MappingTorus.mk_eq_mk_iff _ _ _).mpr
    refine ⟨-n, ?_, ?_⟩
    · simp only [hs]; push_cast; ring
    · simp only [neg_neg]
      rw [hx, h₁, show (peripheralHomeomorph D.affine).symm ^ n =
        ((peripheralHomeomorph D.affine) ^ n)⁻¹ by
          rw [show (peripheralHomeomorph D.affine).symm = (peripheralHomeomorph D.affine)⁻¹ from rfl,
            inv_zpow]]
      exact ((peripheralHomeomorph D.affine ^ n).symm_apply_apply _).symm

/-- A right inverse of the collar point map, built from the logarithm branches through `w₀` and
`ζ₀`: `ζ = log q`, `s = Im ζ / 2π`, `B z = -Re w / Re ζ`, `y = (Im w + Im ζ · B z) / 2π`. -/
private def collarSection (D : CuspDatum K ι) (w₀ : Fin 2 → ℂ) (ζ₀ : ℂ) (t : ToricOpen 2 1) :
    (RealSpace K × ℝ) × Set.Ioo (0:ℝ) 1 :=
  let ζ := ζ₀ + Complex.log (t.val.2 / Complex.exp ζ₀)
  let w : Fin 2 → ℂ := fun i => w₀ i + Complex.log (t.val.1 i / Complex.exp (w₀ i))
  let s := ζ.im / (2 * Real.pi)
  let c : Fin 2 → ℝ := fun i => -(w i).re / ζ.re
  let z := (D.block.map (Int.cast : ℤ → ℝ))⁻¹.mulVec c
  let y : Fin 2 → ℝ := fun i => ((w i).im + ζ.im * c i) / (2 * Real.pi)
  (((realCoordinates D).symm (z, y) + positivePolynomial D.affine s, s),
    ⟨‖t.val.2‖, t.2.2.1, t.2.2.2⟩)

private theorem log_branch_exp (a b : ℂ) (hb : b ≠ 0) :
    Complex.exp (a + Complex.log (b / Complex.exp a)) = b := by
  rw [Complex.exp_add, Complex.exp_log (div_ne_zero hb (Complex.exp_ne_zero a))]
  field_simp

private theorem log_branch_re (a b : ℂ) (hb : b ≠ 0) :
    (a + Complex.log (b / Complex.exp a)).re = Real.log ‖b‖ := by
  rw [Complex.add_re, Complex.log_re, norm_div, Complex.norm_exp,
    Real.log_div (norm_ne_zero_iff.mpr hb) (Real.exp_pos _).ne', Real.log_exp]
  ring

private theorem collar_algebra (a b c d : ℝ) (ha : a ≠ 0) :
    -((a : ℂ) + (b : ℂ) * Complex.I) * ((-c / a : ℝ) : ℂ) +
      2 * Real.pi * Complex.I * (((d + b * (-c / a)) / (2 * Real.pi) : ℝ) : ℂ) =
      (c : ℂ) + (d : ℂ) * Complex.I := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  push_cast
  field_simp
  ring_nf

/-- The section is a right inverse of the collar point map. -/
private theorem collarPoint_section (D : CuspDatum K ι) (w₀ : Fin 2 → ℂ) (ζ₀ : ℂ)
    (t : ToricOpen 2 1) :
    collarPoint D (collarSection D w₀ ζ₀ t).1.1 (collarSection D w₀ ζ₀ t).1.2
      (collarSection D w₀ ζ₀ t).2 = t := by
  have hq0 : t.val.2 ≠ 0 := norm_pos_iff.mp t.2.2.1
  set ζ := ζ₀ + Complex.log (t.val.2 / Complex.exp ζ₀) with hζ
  set w : Fin 2 → ℂ := fun i => w₀ i + Complex.log (t.val.1 i / Complex.exp (w₀ i)) with hw
  have hζre : ζ.re = Real.log ‖t.val.2‖ := log_branch_re ζ₀ t.val.2 hq0
  have hζne : ζ.re ≠ 0 := by rw [hζre]; exact (Real.log_neg t.2.2.1 t.2.2.2).ne
  have hexpζ : Complex.exp ζ = t.val.2 := log_branch_exp ζ₀ t.val.2 hq0
  have hexpw : ∀ i, Complex.exp (w i) = t.val.1 i := fun i => log_branch_exp _ _ (t.2.1 i)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hcoords : realCoordinates D ((collarSection D w₀ ζ₀ t).1.1 -
      positivePolynomial D.affine (collarSection D w₀ ζ₀ t).1.2) =
      ((D.block.map (Int.cast : ℤ → ℝ))⁻¹.mulVec (fun i => -(w i).re / ζ.re),
        fun i => ((w i).im + ζ.im * (-(w i).re / ζ.re)) / (2 * Real.pi)) := by
    simp only [collarSection]
    rw [add_sub_cancel_right, LinearEquiv.apply_symm_apply]
  have hBc : (D.block.map (Int.cast : ℤ → ℝ)).mulVec
      ((D.block.map (Int.cast : ℤ → ℝ))⁻¹.mulVec (fun i => -(w i).re / ζ.re)) =
      fun i => -(w i).re / ζ.re := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (block_isUnit D)), Matrix.one_mulVec]
  have hs : (collarSection D w₀ ζ₀ t).1.2 = ζ.im / (2 * Real.pi) := rfl
  have hr : (collarSection D w₀ ζ₀ t).2.val = ‖t.val.2‖ := rfl
  have hL : ((Real.log (collarSection D w₀ ζ₀ t).2.val : ℝ) : ℂ) +
      2 * Real.pi * Complex.I * (((collarSection D w₀ ζ₀ t).1.2 : ℝ) : ℂ) = ζ := by
    rw [hr, hs, ← hζre]
    have hpi' : (2 * (Real.pi:ℂ)) ≠ 0 := by exact_mod_cast (mul_ne_zero two_ne_zero hpi)
    push_cast
    field_simp
    conv_rhs => rw [← Complex.re_add_im ζ]
    ring
  apply Subtype.ext
  refine Prod.ext (funext fun i => ?_) ?_
  · rw [collarPoint_u, hL, hcoords, hBc, ← hexpw i]
    congr 1
    have key := collar_algebra ζ.re ζ.im (w i).re (w i).im hζne
    rw [Complex.re_add_im, Complex.re_add_im] at key
    exact key
  · rw [collarPoint_q, hL, hexpζ]

/-- The logarithm `ζ₀ = log r + 2πi s` of the height of a collar point. -/
private def collarLogHeight (p : (RealSpace K × ℝ) × Set.Ioo (0:ℝ) 1) : ℂ :=
  (Real.log p.2.val : ℂ) + 2*Real.pi*Complex.I*p.1.2

/-- The logarithms `w₀ = -ζ₀ B z' + 2πi y'` of the horizontal coordinates of a collar point. -/
private def collarLogFibre (D : CuspDatum K ι) (p : (RealSpace K × ℝ) × Set.Ioo (0:ℝ) 1) :
    Fin 2 → ℂ := fun i =>
  -collarLogHeight p * ((D.block.map (Int.cast : ℤ → ℝ)).mulVec
      (realCoordinates D (p.1.1 - positivePolynomial D.affine p.1.2)).1 i) +
    2*Real.pi*Complex.I*((realCoordinates D (p.1.1 - positivePolynomial D.affine p.1.2)).2 i)

/-- The section through the logarithms of a collar point returns that point. -/
private theorem collarSection_collarPoint (D : CuspDatum K ι)
    (p : (RealSpace K × ℝ) × Set.Ioo (0:ℝ) 1) :
    collarSection D (collarLogFibre D p) (collarLogHeight p)
      (collarPoint D p.1.1 p.1.2 p.2) = p := by
  obtain ⟨⟨x, s⟩, r⟩ := p
  have hu : ∀ i, (collarPoint D x s r).val.1 i = Complex.exp (collarLogFibre D ((x, s), r) i) :=
    fun i => collarPoint_u D x s r i
  have hq : (collarPoint D x s r).val.2 = Complex.exp (collarLogHeight ((x, s), r)) :=
    collarPoint_q D x s r
  have hlog : Real.log r.val ≠ 0 := (Real.log_neg r.2.1 r.2.2).ne
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hζ : collarLogHeight ((x, s), r) + Complex.log ((collarPoint D x s r).val.2 /
      Complex.exp (collarLogHeight ((x, s), r))) = collarLogHeight ((x, s), r) := by
    rw [hq, div_self (Complex.exp_ne_zero _), Complex.log_one, add_zero]
  have hw : ∀ i, collarLogFibre D ((x, s), r) i + Complex.log ((collarPoint D x s r).val.1 i /
      Complex.exp (collarLogFibre D ((x, s), r) i)) = collarLogFibre D ((x, s), r) i := by
    intro i
    rw [hu, div_self (Complex.exp_ne_zero _), Complex.log_one, add_zero]
  have hζre : (collarLogHeight ((x, s), r)).re = Real.log r.val := by
    simp [collarLogHeight]
  have hζim : (collarLogHeight ((x, s), r)).im = 2 * Real.pi * s := by
    simp [collarLogHeight]
  set zy := realCoordinates D (x - positivePolynomial D.affine s)
  have hwre : ∀ i, (collarLogFibre D ((x, s), r) i).re =
      -Real.log r.val * (D.block.map (Int.cast : ℤ → ℝ)).mulVec zy.1 i := by
    intro i
    simp [collarLogFibre, collarLogHeight, zy]
  have hwim : ∀ i, (collarLogFibre D ((x, s), r) i).im =
      -(2 * Real.pi * s) * (D.block.map (Int.cast : ℤ → ℝ)).mulVec zy.1 i + 2 * Real.pi * zy.2 i := by
    intro i
    simp [collarLogFibre, collarLogHeight, zy]
  have hs' : (collarLogHeight ((x, s), r)).im / (2 * Real.pi) = s := by
    rw [hζim]; field_simp
  have hc : (fun i => -(collarLogFibre D ((x, s), r) i).re / (collarLogHeight ((x, s), r)).re) =
      (D.block.map (Int.cast : ℤ → ℝ)).mulVec zy.1 := by
    funext i
    rw [hwre, hζre]
    field_simp
  have hz : (D.block.map (Int.cast : ℤ → ℝ))⁻¹.mulVec ((D.block.map (Int.cast : ℤ → ℝ)).mulVec zy.1) =
      zy.1 := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (block_isUnit D)), Matrix.one_mulVec]
  have hy : (fun i => ((collarLogFibre D ((x, s), r) i).im + (collarLogHeight ((x, s), r)).im *
      (-(collarLogFibre D ((x, s), r) i).re / (collarLogHeight ((x, s), r)).re)) / (2 * Real.pi)) =
      zy.2 := by
    funext i
    have := congrFun hc i
    rw [this, hwim, hζim]
    field_simp
    ring
  have hr : ‖(collarPoint D x s r).val.2‖ = r.val := by
    rw [hq, Complex.norm_exp, hζre, Real.exp_log r.2.1]
  simp only [collarSection]
  rw [hζ]
  simp only [hw]
  rw [hs', hc, hz, hy]
  refine Prod.ext (Prod.ext ?_ rfl) (Subtype.ext hr)
  change (realCoordinates D).symm zy + positivePolynomial D.affine s = x
  rw [LinearEquiv.symm_apply_apply, sub_add_cancel]

/-- The section is continuous where the logarithm branches are continuous. -/
private theorem collarSection_continuousAt (D : CuspDatum K ι) (w₀ : Fin 2 → ℂ) (ζ₀ : ℂ)
    (t : ToricOpen 2 1) (hw : ∀ i, t.val.1 i / Complex.exp (w₀ i) ∈ Complex.slitPlane)
    (hζ : t.val.2 / Complex.exp ζ₀ ∈ Complex.slitPlane) :
    ContinuousAt (collarSection D w₀ ζ₀) t := by
  have hq : Continuous (fun t : ToricOpen 2 1 => t.val.2) := continuous_snd.comp continuous_subtype_val
  have hu : ∀ i, Continuous (fun t : ToricOpen 2 1 => t.val.1 i) :=
    fun i => (continuous_apply i).comp (continuous_fst.comp continuous_subtype_val)
  have hζc : ContinuousAt (fun t : ToricOpen 2 1 =>
      ζ₀ + Complex.log (t.val.2 / Complex.exp ζ₀)) t :=
    continuousAt_const.add (ContinuousAt.comp (g := Complex.log)
      (f := fun t : ToricOpen 2 1 => t.val.2 / Complex.exp ζ₀) (continuousAt_clog hζ)
      (hq.div_const _).continuousAt)
  have hwc : ∀ i, ContinuousAt (fun t : ToricOpen 2 1 =>
      w₀ i + Complex.log (t.val.1 i / Complex.exp (w₀ i))) t := fun i =>
    continuousAt_const.add (ContinuousAt.comp (g := Complex.log)
      (f := fun t : ToricOpen 2 1 => t.val.1 i / Complex.exp (w₀ i)) (continuousAt_clog (hw i))
      ((hu i).div_const _).continuousAt)
  have hre0 : (ζ₀ + Complex.log (t.val.2 / Complex.exp ζ₀)).re ≠ 0 := by
    rw [log_branch_re ζ₀ _ (norm_pos_iff.mp t.2.2.1)]
    exact (Real.log_neg t.2.2.1 t.2.2.2).ne
  have hs : ContinuousAt (fun t : ToricOpen 2 1 =>
      (ζ₀ + Complex.log (t.val.2 / Complex.exp ζ₀)).im / (2 * Real.pi)) t :=
    (Complex.continuous_im.continuousAt.comp hζc).div_const _
  have hcc : ContinuousAt (fun t : ToricOpen 2 1 => fun i =>
      -(w₀ i + Complex.log (t.val.1 i / Complex.exp (w₀ i))).re /
        (ζ₀ + Complex.log (t.val.2 / Complex.exp ζ₀)).re) t := by
    refine continuousAt_pi.mpr fun i => ?_
    exact ((Complex.continuous_re.continuousAt.comp (hwc i)).neg).div
      (Complex.continuous_re.continuousAt.comp hζc) hre0
  have hz : ContinuousAt (fun t : ToricOpen 2 1 =>
      (D.block.map (Int.cast : ℤ → ℝ))⁻¹.mulVec (fun i =>
        -(w₀ i + Complex.log (t.val.1 i / Complex.exp (w₀ i))).re /
          (ζ₀ + Complex.log (t.val.2 / Complex.exp ζ₀)).re)) t :=
    ((Matrix.mulVecLin (D.block.map (Int.cast : ℤ → ℝ))⁻¹).continuous_of_finiteDimensional
      ).continuousAt.comp hcc
  have hy : ContinuousAt (fun t : ToricOpen 2 1 => fun i =>
      ((w₀ i + Complex.log (t.val.1 i / Complex.exp (w₀ i))).im +
        (ζ₀ + Complex.log (t.val.2 / Complex.exp ζ₀)).im *
        (-(w₀ i + Complex.log (t.val.1 i / Complex.exp (w₀ i))).re /
          (ζ₀ + Complex.log (t.val.2 / Complex.exp ζ₀)).re)) / (2 * Real.pi)) t := by
    refine continuousAt_pi.mpr fun i => ?_
    refine (((Complex.continuous_im.continuousAt.comp (hwc i))).add
      ((Complex.continuous_im.continuousAt.comp hζc).mul ?_)).div_const _
    exact (continuousAt_pi.mp hcc) i
  have hx : ContinuousAt (fun t : ToricOpen 2 1 =>
      (realCoordinates D).symm ((D.block.map (Int.cast : ℤ → ℝ))⁻¹.mulVec (fun i =>
        -(w₀ i + Complex.log (t.val.1 i / Complex.exp (w₀ i))).re /
          (ζ₀ + Complex.log (t.val.2 / Complex.exp ζ₀)).re), fun i =>
      ((w₀ i + Complex.log (t.val.1 i / Complex.exp (w₀ i))).im +
        (ζ₀ + Complex.log (t.val.2 / Complex.exp ζ₀)).im *
        (-(w₀ i + Complex.log (t.val.1 i / Complex.exp (w₀ i))).re /
          (ζ₀ + Complex.log (t.val.2 / Complex.exp ζ₀)).re)) / (2 * Real.pi)) +
      positivePolynomial D.affine
        ((ζ₀ + Complex.log (t.val.2 / Complex.exp ζ₀)).im / (2 * Real.pi))) t :=
    ((realCoordinates_symm_continuous D).continuousAt.comp (hz.prodMk hy)).add
      ((positivePolynomial_continuous D.affine).continuousAt.comp hs)
  have hr : ContinuousAt (fun t : ToricOpen 2 1 =>
      (⟨‖t.val.2‖, t.2.2.1, t.2.2.2⟩ : Set.Ioo (0:ℝ) 1)) t :=
    (hq.norm.subtype_mk _).continuousAt
  exact (hx.prodMk hs).prodMk hr

/-- The collar point map `(x, s, r) ↦ collarPoint`. -/
private def collarPointMap (D : CuspDatum K ι) (p : (RealSpace K × ℝ) × Set.Ioo (0:ℝ) 1) :
    ToricOpen 2 1 := collarPoint D p.1.1 p.1.2 p.2

private theorem collarPointMap_continuous (D : CuspDatum K ι) :
    Continuous (collarPointMap D) := by
  have hzy : Continuous (fun p : (RealSpace K × ℝ) × Set.Ioo (0:ℝ) 1 =>
      realCoordinates D (p.1.1 - positivePolynomial D.affine p.1.2)) :=
    (realCoordinates_continuous D).comp ((continuous_fst.comp continuous_fst).sub
      ((positivePolynomial_continuous D.affine).comp (continuous_snd.comp continuous_fst)))
  have hlog : Continuous (fun p : (RealSpace K × ℝ) × Set.Ioo (0:ℝ) 1 => Real.log p.2.val) :=
    Real.continuousOn_log.comp_continuous (continuous_subtype_val.comp continuous_snd)
      (fun p => p.2.2.1.ne')
  have hs : Continuous (fun p : (RealSpace K × ℝ) × Set.Ioo (0:ℝ) 1 => p.1.2) :=
    continuous_snd.comp continuous_fst
  have hL : Continuous (fun p : (RealSpace K × ℝ) × Set.Ioo (0:ℝ) 1 =>
      (Real.log p.2.val : ℂ) + 2*Real.pi*Complex.I*p.1.2) :=
    (Complex.continuous_ofReal.comp hlog).add (continuous_const.mul
      (Complex.continuous_ofReal.comp hs))
  refine Continuous.subtype_mk (Continuous.prodMk (continuous_pi fun i => ?_) ?_) _
  · refine Complex.continuous_exp.comp ((hL.neg.mul (Complex.continuous_ofReal.comp ?_)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp ?_)))
    · exact (continuous_apply i).comp
        (((Matrix.mulVecLin (D.block.map (Int.cast : ℤ → ℝ))).continuous_of_finiteDimensional).comp
          (continuous_fst.comp hzy))
    · exact (continuous_apply i).comp (continuous_snd.comp hzy)
  · exact (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)).mul
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hs)))

private theorem collarPointMap_isOpenMap (D : CuspDatum K ι) : IsOpenMap (collarPointMap D) := by
  intro O hO
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨p, hp, rfl⟩
  have hc := collarSection_continuousAt D (collarLogFibre D p) (collarLogHeight p) (collarPointMap D p)
    (fun i => by
      have h : (collarPointMap D p).val.1 i = Complex.exp (collarLogFibre D p i) :=
        collarPoint_u D _ _ _ i
      rw [h, div_self (Complex.exp_ne_zero _)]
      exact Complex.one_mem_slitPlane)
    (by
      have h : (collarPointMap D p).val.2 = Complex.exp (collarLogHeight p) :=
        collarPoint_q D _ _ _
      rw [h, div_self (Complex.exp_ne_zero _)]
      exact Complex.one_mem_slitPlane)
  have hmem : collarSection D (collarLogFibre D p) (collarLogHeight p) (collarPointMap D p) ∈ O := by
    rw [show collarPointMap D p = collarPoint D p.1.1 p.1.2 p.2 from rfl, collarSection_collarPoint]
    exact hp
  filter_upwards [hc.preimage_mem_nhds (hO.mem_nhds hmem)] with t ht
  exact ⟨_, ht, collarPoint_section D _ _ t⟩

/-- Two quotient maps out of one space with the same fibres give a homeomorphism of their
targets compatible with the two maps. -/
private def quotientComparison {X Q₁ Q₂ : Type*} [TopologicalSpace X] [TopologicalSpace Q₁]
    [TopologicalSpace Q₂] {q₁ : X → Q₁} {q₂ : X → Q₂} (h₁ : IsQuotientMap q₁)
    (h₂ : IsQuotientMap q₂) (h : ∀ a c, q₁ a = q₁ c ↔ q₂ a = q₂ c) : Q₁ ≃ₜ Q₂ where
  toFun y := q₂ (surjInv h₁.surjective y)
  invFun y := q₁ (surjInv h₂.surjective y)
  left_inv y := by
    change q₁ (surjInv h₂.surjective (q₂ (surjInv h₁.surjective y))) = y
    rw [(h _ _).2 (surjInv_eq h₂.surjective _), surjInv_eq h₁.surjective]
  right_inv y := by
    change q₂ (surjInv h₁.surjective (q₁ (surjInv h₂.surjective y))) = y
    rw [(h _ _).1 (surjInv_eq h₁.surjective _), surjInv_eq h₂.surjective]
  continuous_toFun := by
    rw [h₁.continuous_iff]
    refine h₂.continuous.congr fun x => ?_
    exact ((h _ _).1 (surjInv_eq h₁.surjective (q₁ x))).symm
  continuous_invFun := by
    rw [h₂.continuous_iff]
    refine h₁.continuous.congr fun x => ?_
    exact ((h _ _).2 (surjInv_eq h₂.surjective (q₂ x))).symm

private theorem quotientComparison_apply {X Q₁ Q₂ : Type*} [TopologicalSpace X]
    [TopologicalSpace Q₁] [TopologicalSpace Q₂] {q₁ : X → Q₁} {q₂ : X → Q₂}
    (h₁ : IsQuotientMap q₁) (h₂ : IsQuotientMap q₂) (h : ∀ a c, q₁ a = q₁ c ↔ q₂ a = q₂ c)
    (x : X) : quotientComparison h₁ h₂ h (q₁ x) = q₂ x :=
  (h _ _).1 (surjInv_eq h₁.surjective (q₁ x))

private theorem quotientComparison_symm_apply {X Q₁ Q₂ : Type*} [TopologicalSpace X]
    [TopologicalSpace Q₁] [TopologicalSpace Q₂] {q₁ : X → Q₁} {q₂ : X → Q₂}
    (h₁ : IsQuotientMap q₁) (h₂ : IsQuotientMap q₂) (h : ∀ a c, q₁ a = q₁ c ↔ q₂ a = q₂ c)
    (x : X) : (quotientComparison h₁ h₂ h).symm (q₂ x) = q₁ x :=
  (h _ _).2 (surjInv_eq h₂.surjective (q₂ x))

private theorem boundaryParam_isOpenQuotientMap (D : FiniteAffineData K) :
    IsOpenQuotientMap (boundaryParam D) := by
  have h₁ : IsOpenQuotientMap (fun p : RealSpace K × ℝ => (p.2, torusMk p.1)) := by
    have ht : IsOpenQuotientMap (torusMk (K := K)) := QuotientAddGroup.isOpenQuotientMap_mk
    have := (ht.prodMap IsOpenQuotientMap.id (f := torusMk (K := K)) (g := (id : ℝ → ℝ)))
    exact (Homeomorph.prodComm _ _).isOpenQuotientMap.comp this
  have h₂ : IsOpenQuotientMap (MappingTorus.mk (peripheralHomeomorph D).symm) :=
    ⟨MappingTorus.mk_surjective _, MappingTorus.mk_continuous _, MappingTorus.mk_open _⟩
  exact (h₂.comp h₁).prodMap IsOpenQuotientMap.id

private theorem pureAction_continuousConstSMul (P : PeriodicFan 2 ι) :
    letI := pureAction P 1
    ContinuousConstSMul (Multiplicative (Fin 2 → ℤ)) (ToricTube P.fan P.heightOne 1) :=
  letI := pureAction P 1
  ⟨fun γ => (correctedToricAction P.fan P.heightOne P.block P.shears 1 (pureUnits 2 1)
    γ.toAdd).continuous⟩

private theorem collarMap_height (D : CuspDatum K ι) (p : (RealSpace K × ℝ) × Set.Ioo (0:ℝ) 1) :
    pureHeight D.fan (collarMap D p) ≠ 0 := by
  change toricHeight D.fan.fan D.fan.heightOne (denseTorusPoint D.fan 1 (collarPointMap D p)).val ≠ 0
  rw [toricHeight_dense]
  exact norm_pos_iff.mp (collarPointMap D p).2.2.1

/-- The collar map into the punctured pure cap. -/
private def collarMap' (D : CuspDatum K ι) (p : (RealSpace K × ℝ) × Set.Ioo (0:ℝ) 1) :
    {q : PureCap D.fan // pureHeight D.fan q ≠ 0} :=
  ⟨collarMap D p, collarMap_height D p⟩

private theorem collarMap_continuous (D : CuspDatum K ι) : Continuous (collarMap D) := by
  letI := (toricTubeAtlas D.fan.fan D.fan.heightOne 1).charts
  exact continuous_quot_mk.comp
    ((denseTorusPoint_localBiholomorphic D.fan 1).contMDiff.continuous.comp
      (collarPointMap_continuous D))

private theorem collarMap_isOpenMap (D : CuspDatum K ι) : IsOpenMap (collarMap D) := by
  letI := pureAction D.fan 1
  haveI := pureAction_continuousConstSMul D.fan
  letI := (toricTubeAtlas D.fan.fan D.fan.heightOne 1).charts
  have hd : IsOpenMap (denseTorusPoint D.fan 1) :=
    (denseTorusPoint_localBiholomorphic D.fan 1).isOpenMap
  exact (isOpenMap_quotient_mk'_mul.comp hd).comp (collarPointMap_isOpenMap D)

private theorem collarMap'_isQuotientMap (D : CuspDatum K ι) : IsQuotientMap (collarMap' D) := by
  letI := pureAction D.fan 1
  refine IsOpenQuotientMap.isQuotientMap ⟨?_, ?_, ?_⟩
  · rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective y
    obtain ⟨t, rfl⟩ := exists_dense D.fan x hy
    refine ⟨collarSection D 0 0 t, Subtype.ext ?_⟩
    change Quotient.mk _ (denseTorusPoint D.fan 1 (collarPoint D (collarSection D 0 0 t).1.1
      (collarSection D 0 0 t).1.2 (collarSection D 0 0 t).2)) = _
    rw [collarPoint_section]
  · exact (collarMap_continuous D).subtype_mk _
  · intro O hO
    have : collarMap' D '' O = Subtype.val ⁻¹' (collarMap D '' O) := by
      ext ⟨y, hy⟩
      constructor
      · rintro ⟨p, hp, hpy⟩
        rw [← hpy]
        exact ⟨p, hp, rfl⟩
      · rintro ⟨p, hp, hpy⟩
        exact ⟨p, hp, Subtype.ext hpy⟩
    rw [this]
    exact (collarMap_isOpenMap D O hO).preimage continuous_subtype_val

end CollarLattice

/-- The pure collar: the homeomorphism of the boundary times `(0, 1)` onto the nonzero-height part
of the pure cap given by `([x, s], r) ↦ [exp(-L B z' + 2πi y'), r e^{2πis}]`. -/
def pureCollar {K : Type u} [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K] {ι : Type v} (D : CuspDatum K ι) :
    Boundary D.affine × Set.Ioo (0:ℝ) 1 ≃ₜ {q : PureCap D.fan // pureHeight D.fan q ≠ 0} :=
  quotientComparison (boundaryParam_isOpenQuotientMap D.affine).isQuotientMap
    (collarMap'_isQuotientMap D) fun a b => by
      rw [collar_fibres]
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

theorem pureCollar_formula {K : Type u} [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K] {ι : Type v} (D : CuspDatum K ι)
    (x : RealSpace K) (s : ℝ) (r : Set.Ioo (0:ℝ) 1) :
    let zy := realCoordinates D (x - positivePolynomial D.affine s)
    let L : ℂ := Real.log r.val + 2*Real.pi*Complex.I*s
    let u : Fin 2 → ℂ := fun i => Complex.exp
      (-L * ((D.block.map (Int.cast : ℤ → ℝ)).mulVec zy.1 i) + 2*Real.pi*Complex.I*(zy.2 i))
    let q : ℂ := (r.val : ℂ) * Complex.exp (2*Real.pi*Complex.I*s)
    ∃ t : ToricOpen 2 1, t.val = (u,q) ∧
      letI := pureAction D.fan 1
      (pureCollar D (boundaryMk D.affine x s,r)).val =
        (Quotient.mk _ (denseTorusPoint D.fan 1 t) : PureCap D.fan) := by
  intro zy L u q
  refine ⟨collarPoint D x s r, rfl, ?_⟩
  have := quotientComparison_apply (boundaryParam_isOpenQuotientMap D.affine).isQuotientMap
    (collarMap'_isQuotientMap D) (fun a b => by
      rw [collar_fibres]
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩) ((x, s), r)
  exact congrArg Subtype.val this

section BoundaryCharts

/-- A group action transported along a homeomorphism. -/
@[instance_reducible]
private def conjAction {M M' G : Type*} [TopologicalSpace M] [TopologicalSpace M'] [Group G]
    [MulAction G M] (e : M' ≃ₜ M) : MulAction G M' where
  smul g m := e.symm (g • e m)
  one_smul m := by change e.symm ((1 : G) • e m) = m; rw [one_smul, e.symm_apply_apply]
  mul_smul g h m := by
    change e.symm ((g * h) • e m) = e.symm (g • e (e.symm (h • e m)))
    rw [e.apply_symm_apply, mul_smul]

/-- A quotient covering composed with a homeomorphism of its source is a quotient covering for
the transported action. -/
private theorem covering_conj {M M' Q G : Type*} [TopologicalSpace M] [TopologicalSpace M']
    [TopologicalSpace Q] [Group G] [MulAction G M] {q : M → Q} (hq : IsQuotientCoveringMap q G)
    (e : M' ≃ₜ M) :
    letI := conjAction (G := G) e
    IsQuotientCoveringMap (q ∘ e) G := by
  letI := conjAction (G := G) e
  have hcc := hq.toContinuousConstSMul
  refine
    { toIsQuotientMap := hq.toIsQuotientMap.comp e.isQuotientMap
      continuous_const_smul := fun g =>
        e.symm.continuous.comp ((continuous_const_smul g).comp e.continuous)
      apply_eq_iff_mem_orbit := fun {a b} => ?_
      disjoint := fun a => ?_ }
  · change q (e a) = q (e b) ↔ ∃ g : G, e.symm (g • e b) = a
    rw [hq.apply_eq_iff_mem_orbit]
    constructor
    · rintro ⟨g, hg⟩
      have hg' : g • e b = e a := hg
      exact ⟨g, by rw [hg', e.symm_apply_apply]⟩
    · rintro ⟨g, hg⟩
      refine ⟨g, ?_⟩
      change g • e b = e a
      rw [← hg, e.apply_symm_apply]
  · obtain ⟨U, hU, hdisj⟩ := hq.disjoint (e a)
    refine ⟨e ⁻¹' U, e.continuous.continuousAt hU, fun g hg => hdisj g ?_⟩
    obtain ⟨_, ⟨u, hu, rfl⟩, hgu⟩ := hg
    refine ⟨e (e.symm (g • e u)), ⟨e u, hu, ?_⟩, hgu⟩
    rw [e.apply_symm_apply]

/-- The orbit map of a quotient covering by smooth deck transformations is a local
diffeomorphism for the quotient charts. -/
private theorem covering_project_isLocalDiffeomorph' {E M Q G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace Q] [Group G]
    [MulAction G M] {q : M → Q} (hq : IsQuotientCoveringMap q G)
    [IsManifold 𝓘(ℝ,E) ∞ M]
    (hG : ∀ g : G, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun x : M => g • x)) :
    letI := CoveringQuotient.chartedSpace (E := E) hq
    IsLocalDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ q := by
  let := CoveringQuotient.chartedSpace (E := E) hq
  intro x
  let Φ : PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) M Q ∞ :=
    { toPartialEquiv := (CoveringQuotient.localInverse hq x).symm.toPartialEquiv
      open_source := (CoveringQuotient.localInverse hq x).open_target
      open_target := (CoveringQuotient.localInverse hq x).open_source
      contMDiffOn_toFun := by
        change ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (CoveringQuotient.localInverse hq x).symm
          (CoveringQuotient.localInverse hq x).target
        rw [CoveringQuotient.localInverse_symm]
        exact (CoveringQuotient.contMDiff_project hq ∞ hG).contMDiffOn
      contMDiffOn_invFun :=
        CoveringQuotient.contMDiffOn_of_comp hq 𝓘(ℝ,E) ∞
          (CoveringQuotient.localInverse hq x).open_source
          (CoveringQuotient.contMDiffOn_lift hq ∞ hG x) }
  refine ⟨Φ, hq.isCoveringMap.isLocalHomeomorph.self_mem_localInverseAt_target, fun y _ => ?_⟩
  change q y = (CoveringQuotient.localInverse hq x).symm y
  rw [CoveringQuotient.localInverse_symm]

variable {K : Type} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K] {ι : Type}

/-- The reassociation `(z, y, s) ↦ ((z, y), s)`. -/
private def reassoc : ((Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ) ≃L[ℝ] (((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ) :=
  (ContinuousLinearEquiv.prodAssoc ℝ (Fin 2 → ℝ) (Fin 2 → ℝ) ℝ).symm

/-- The boundary parametrization `(z, y, s) ↦ [(z, y), s]` in cusp coordinates. -/
private def boundaryCoord (D : CuspDatum K ι) (p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ) :
    Boundary D.affine :=
  boundaryMk D.affine ((realCoordinates D).symm (p.1,p.2.1)) p.2.2

private theorem boundaryCoord_eq (D : CuspDatum K ι) :
    boundaryCoord D = (latticeModelBoundary D).symm ∘
      ((latticeModel D).projection (realCoordinates D (peripheralShift D.affine)) ∘
        (reassoc.toHomeomorph : ((Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ) ≃ₜ _)) := by
  funext p
  rw [Function.comp_apply, Homeomorph.eq_symm_apply, boundaryCoord, latticeModelBoundary_mk,
    LinearEquiv.apply_symm_apply]
  rfl

private theorem boundaryCoord_covering (D : CuspDatum K ι) :
    letI := (latticeModel_values D).2.2.1
    letI := conjAction (G := (latticeModel D).deckGroup (realCoordinates D (peripheralShift D.affine)))
      (reassoc.toHomeomorph : ((Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ) ≃ₜ _)
    IsQuotientCoveringMap (boundaryCoord D)
      ((latticeModel D).deckGroup (realCoordinates D (peripheralShift D.affine))) := by
  letI := (latticeModel_values D).2.2.1
  letI := conjAction (G := (latticeModel D).deckGroup (realCoordinates D (peripheralShift D.affine)))
    (reassoc.toHomeomorph : ((Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ) ≃ₜ _)
  rw [boundaryCoord_eq]
  exact (covering_conj ((latticeModel D).projection_isQuotientCoveringMap _) _).homeomorph_comp _

private theorem boundaryCoord_deck_smooth (D : CuspDatum K ι) :
    letI := conjAction (G := (latticeModel D).deckGroup (realCoordinates D (peripheralShift D.affine)))
      (reassoc.toHomeomorph : ((Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ) ≃ₜ _)
    ∀ g : (latticeModel D).deckGroup (realCoordinates D (peripheralShift D.affine)),
      ContMDiff 𝓘(ℝ,(Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ) 𝓘(ℝ,(Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ) ∞
        (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ => g • p) := by
  letI := conjAction (G := (latticeModel D).deckGroup (realCoordinates D (peripheralShift D.affine)))
    (reassoc.toHomeomorph : ((Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ) ≃ₜ _)
  intro g
  obtain ⟨n, l, hl, hg⟩ := g.2
  have h : (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ => g • p) = fun p =>
      reassoc.symm ((((latticeModel D).affineLift (realCoordinates D (peripheralShift D.affine)) ^ n)
        (reassoc p).1 + l, (reassoc p).2 + n)) := by
    funext p
    exact congrArg reassoc.symm (hg (reassoc p))
  rw [h]
  apply ContDiff.contMDiff
  exact reassoc.symm.contDiff.comp ((((latticeModel D).affineLift_zpow_contDiff _ n).comp
    (contDiff_fst.comp reassoc.contDiff)).add contDiff_const |>.prodMk
      ((contDiff_snd.comp reassoc.contDiff).add contDiff_const))

end BoundaryCharts

section CollarSmooth

variable {K : Type} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K] {ι : Type}

/-- The cusp coordinates of the positive polynomial, as a polynomial curve in `ℝ² × ℝ²`. -/
private theorem coords_positivePolynomial (D : CuspDatum K ι) (s : ℝ) :
    realCoordinates D (positivePolynomial D.affine s) =
      s • realCoordinates D (peripheralShift D.affine) + (s*(s-1)/2) •
        realCoordinates D (realEquiv ((D.affine.linear 0 * D.affine.linear 1)⁻¹).toAddEquiv
          (peripheralShift D.affine) - peripheralShift D.affine) := by
  rw [positivePolynomial, map_add, map_smul, map_smul]

private theorem coords_positivePolynomial_contDiff (D : CuspDatum K ι) :
    ContDiff ℝ ∞ (fun s : ℝ => realCoordinates D (positivePolynomial D.affine s)) := by
  simp only [coords_positivePolynomial]
  fun_prop

/-- The collar point in cusp coordinates, as an explicit map of `(z, y, s, r)`. -/
private def collarExplicit (D : CuspDatum K ι) (p : ((Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ) × ℝ) :
    (Fin 2 → ℂ) × ℂ :=
  let w := ((p.1.1, p.1.2.1) : (Fin 2 → ℝ) × (Fin 2 → ℝ)) -
    realCoordinates D (positivePolynomial D.affine p.1.2.2)
  ((fun i => Complex.exp (-((Real.log p.2 : ℂ) + 2*Real.pi*Complex.I*p.1.2.2) *
      ((D.block.map (Int.cast : ℤ → ℝ)).mulVec w.1 i) + 2*Real.pi*Complex.I*(w.2 i))),
    (p.2 : ℂ) * Complex.exp (2*Real.pi*Complex.I*p.1.2.2))

private theorem collarExplicit_contDiffOn (D : CuspDatum K ι) :
    ContDiffOn ℝ ∞ (collarExplicit D) {p | 0 < p.2} := by
  have hk := coords_positivePolynomial_contDiff D
  have hw : ContDiff ℝ ∞ (fun p : ((Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ) × ℝ =>
      ((p.1.1, p.1.2.1) : (Fin 2 → ℝ) × (Fin 2 → ℝ)) -
        realCoordinates D (positivePolynomial D.affine p.1.2.2)) := by
    refine ((contDiff_fst.comp contDiff_fst).prodMk
      (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))).sub ?_
    exact hk.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))
  have hofR : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
  have hexp : ContDiff ℝ ∞ Complex.exp := Complex.contDiff_exp
  have hlog : ContDiffOn ℝ ∞ (fun p : ((Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ) × ℝ => Real.log p.2)
      {p | 0 < p.2} :=
    Real.contDiffOn_log.comp contDiff_snd.contDiffOn (fun p hp => (ne_of_gt hp : p.2 ≠ 0))
  have hs : ContDiff ℝ ∞ (fun p : ((Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ) × ℝ => p.1.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_fst)
  have hL : ContDiffOn ℝ ∞ (fun p : ((Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ) × ℝ =>
      (Real.log p.2 : ℂ) + 2*Real.pi*Complex.I*p.1.2.2) {p | 0 < p.2} :=
    (hofR.comp_contDiffOn hlog).add (contDiff_const.mul (hofR.comp hs)).contDiffOn
  refine ContDiffOn.prodMk (contDiffOn_pi.mpr fun i => ?_) ?_
  · refine hexp.comp_contDiffOn ((hL.neg.mul ?_).add ?_)
    · exact (hofR.comp ((contDiff_apply ℝ ℝ i).comp
        ((Matrix.mulVecLin (D.block.map (Int.cast : ℤ → ℝ))).toContinuousLinearMap.contDiff.comp
          (contDiff_fst.comp hw)))).contDiffOn
    · exact (contDiff_const.mul (hofR.comp ((contDiff_apply ℝ ℝ i).comp
        (contDiff_snd.comp hw)))).contDiffOn
  · exact ((hofR.comp contDiff_snd).mul (hexp.comp (contDiff_const.mul (hofR.comp hs)))).contDiffOn

end CollarSmooth

section CollarSmooth2

variable {K : Type} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K] {ι : Type}

private theorem collarPoint_explicit (D : CuspDatum K ι) (q : ((Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ) ×
    Set.Ioo (0:ℝ) 1) :
    (collarPoint D ((realCoordinates D).symm (q.1.1, q.1.2.1)) q.1.2.2 q.2).val =
      collarExplicit D (q.1, q.2.val) := by
  have hc : realCoordinates D ((realCoordinates D).symm (q.1.1, q.1.2.1) -
      positivePolynomial D.affine q.1.2.2) =
      ((q.1.1, q.1.2.1) : (Fin 2 → ℝ) × (Fin 2 → ℝ)) -
        realCoordinates D (positivePolynomial D.affine q.1.2.2) := by
    rw [map_sub, LinearEquiv.apply_symm_apply]
  refine Prod.ext (funext fun i => ?_) rfl
  rw [collarPoint_u, hc]
  rfl

private theorem pureCollar_param (D : CuspDatum K ι) (w : (RealSpace K × ℝ) × Set.Ioo (0:ℝ) 1) :
    pureCollar D (boundaryParam D.affine w) = collarMap' D w :=
  quotientComparison_apply (boundaryParam_isOpenQuotientMap D.affine).isQuotientMap
    (collarMap'_isQuotientMap D) (fun a b => by
      rw [collar_fibres]
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩) w

private theorem pureCollar_symm_param (D : CuspDatum K ι)
    (w : (RealSpace K × ℝ) × Set.Ioo (0:ℝ) 1) :
    (pureCollar D).symm (collarMap' D w) = boundaryParam D.affine w :=
  quotientComparison_symm_apply (boundaryParam_isOpenQuotientMap D.affine).isQuotientMap
    (collarMap'_isQuotientMap D) (fun a b => by
      rw [collar_fibres]
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩) w

/-- The section in cusp coordinates, as an explicit map of `(u, q)`. -/
private def sectionExplicit (D : CuspDatum K ι) (w₀ : Fin 2 → ℂ) (ζ₀ : ℂ) (v : (Fin 2 → ℂ) × ℂ) :
    (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ :=
  let ζ := ζ₀ + Complex.log (v.2 / Complex.exp ζ₀)
  let w : Fin 2 → ℂ := fun i => w₀ i + Complex.log (v.1 i / Complex.exp (w₀ i))
  let s := ζ.im / (2 * Real.pi)
  let c : Fin 2 → ℝ := fun i => -(w i).re / ζ.re
  let z := (D.block.map (Int.cast : ℤ → ℝ))⁻¹.mulVec c
  let y : Fin 2 → ℝ := fun i => ((w i).im + ζ.im * c i) / (2 * Real.pi)
  let kc := realCoordinates D (positivePolynomial D.affine s)
  (z + kc.1, y + kc.2, s)

private theorem sectionExplicit_contDiffAt (D : CuspDatum K ι) (w₀ : Fin 2 → ℂ) (ζ₀ : ℂ)
    (v : (Fin 2 → ℂ) × ℂ) (hw : ∀ i, v.1 i / Complex.exp (w₀ i) ∈ Complex.slitPlane)
    (hζ : v.2 / Complex.exp ζ₀ ∈ Complex.slitPlane)
    (hre : (ζ₀ + Complex.log (v.2 / Complex.exp ζ₀)).re ≠ 0) :
    ContDiffAt ℝ ∞ (sectionExplicit D w₀ ζ₀) v := by
  have hlogζ : ContDiffAt ℝ ∞ (fun v : (Fin 2 → ℂ) × ℂ => ζ₀ + Complex.log (v.2 / Complex.exp ζ₀)) v :=
    contDiffAt_const.add (((Complex.contDiffAt_log hζ).restrict_scalars ℝ).comp v
      ((contDiff_snd.div_const _).contDiffAt))
  have hlogw : ∀ i, ContDiffAt ℝ ∞ (fun v : (Fin 2 → ℂ) × ℂ =>
      w₀ i + Complex.log (v.1 i / Complex.exp (w₀ i))) v := fun i =>
    contDiffAt_const.add (((Complex.contDiffAt_log (hw i)).restrict_scalars ℝ).comp v
      ((((contDiff_apply ℝ ℂ i).comp contDiff_fst).div_const _).contDiffAt))
  have hre' : ContDiffAt ℝ ∞ (fun v : (Fin 2 → ℂ) × ℂ =>
      (ζ₀ + Complex.log (v.2 / Complex.exp ζ₀)).re) v := Complex.reCLM.contDiff.contDiffAt.comp v hlogζ
  have him' : ContDiffAt ℝ ∞ (fun v : (Fin 2 → ℂ) × ℂ =>
      (ζ₀ + Complex.log (v.2 / Complex.exp ζ₀)).im) v := Complex.imCLM.contDiff.contDiffAt.comp v hlogζ
  have hs : ContDiffAt ℝ ∞ (fun v : (Fin 2 → ℂ) × ℂ =>
      (ζ₀ + Complex.log (v.2 / Complex.exp ζ₀)).im / (2 * Real.pi)) v := him'.div_const _
  have hc : ContDiffAt ℝ ∞ (fun v : (Fin 2 → ℂ) × ℂ => fun i =>
      -(w₀ i + Complex.log (v.1 i / Complex.exp (w₀ i))).re /
        (ζ₀ + Complex.log (v.2 / Complex.exp ζ₀)).re) v := by
    refine contDiffAt_pi.mpr fun i => ?_
    exact ((Complex.reCLM.contDiff.contDiffAt.comp v (hlogw i)).neg).div hre' hre
  have hy : ContDiffAt ℝ ∞ (fun v : (Fin 2 → ℂ) × ℂ => fun i =>
      ((w₀ i + Complex.log (v.1 i / Complex.exp (w₀ i))).im +
        (ζ₀ + Complex.log (v.2 / Complex.exp ζ₀)).im *
        (-(w₀ i + Complex.log (v.1 i / Complex.exp (w₀ i))).re /
          (ζ₀ + Complex.log (v.2 / Complex.exp ζ₀)).re)) / (2 * Real.pi)) v := by
    refine contDiffAt_pi.mpr fun i => ?_
    exact ((Complex.imCLM.contDiff.contDiffAt.comp v (hlogw i)).add
      (him'.mul ((contDiffAt_pi.mp hc) i))).div_const _
  have hk := (coords_positivePolynomial_contDiff D).contDiffAt.comp v hs
  have hz := ((Matrix.mulVecLin (D.block.map (Int.cast : ℤ → ℝ))⁻¹).toContinuousLinearMap.contDiff
    ).contDiffAt.comp v hc
  exact (hz.add (contDiff_fst.contDiffAt.comp v hk)).prodMk
    ((hy.add (contDiff_snd.contDiffAt.comp v hk)).prodMk hs)

private theorem sectionExplicit_eq (D : CuspDatum K ι) (w₀ : Fin 2 → ℂ) (ζ₀ : ℂ)
    (t : ToricOpen 2 1) :
    sectionExplicit D w₀ ζ₀ t.val =
      ((realCoordinates D (collarSection D w₀ ζ₀ t).1.1).1,
        (realCoordinates D (collarSection D w₀ ζ₀ t).1.1).2, (collarSection D w₀ ζ₀ t).1.2) := by
  simp only [sectionExplicit, collarSection, map_add, LinearEquiv.apply_symm_apply]
  rfl

end CollarSmooth2

/-- The charts of the boundary pushed forward from the cusp coordinates `(z, y, s)`. -/
@[instance_reducible]
def boundaryCharts {K : Type} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type} (D : CuspDatum K ι) : ChartedSpace ((Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ) (Boundary D.affine) :=
  letI := (latticeModel_values D).2.2.1
  letI := conjAction (G := (latticeModel D).deckGroup (realCoordinates D (peripheralShift D.affine)))
    (reassoc.toHomeomorph : ((Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ) ≃ₜ _)
  CoveringQuotient.chartedSpace (E := (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ) (boundaryCoord_covering D)

theorem boundaryCharts_local {K : Type} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type} (D : CuspDatum K ι) :
    letI := boundaryCharts D
    IsManifold 𝓘(ℝ,(Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ) ∞ (Boundary D.affine) ∧
    IsLocalDiffeomorph 𝓘(ℝ,(Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ)
      𝓘(ℝ,(Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ) ∞
      (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ =>
        boundaryMk D.affine ((realCoordinates D).symm (p.1,p.2.1)) p.2.2) := by
  letI := (latticeModel_values D).2.2.1
  letI := conjAction (G := (latticeModel D).deckGroup (realCoordinates D (peripheralShift D.affine)))
    (reassoc.toHomeomorph : ((Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ) ≃ₜ _)
  exact ⟨CoveringQuotient.isManifold (boundaryCoord_covering D) ∞ (boundaryCoord_deck_smooth D),
    covering_project_isLocalDiffeomorph' (boundaryCoord_covering D) (boundaryCoord_deck_smooth D)⟩

theorem pureCollar_smooth {K : Type} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type} [Countable ι] (D : CuspDatum K ι) :
    letI := boundaryCharts D
    letI : ChartedSpace ℝ (Set.Ioo (0:ℝ) 1) :=
      inferInstanceAs (ChartedSpace ℝ (⟨Set.Ioo (0:ℝ) 1,isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ))
    letI : ChartedSpace (((Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ) × ℝ) (Boundary D.affine × Set.Ioo (0:ℝ) 1) := prodChartedSpace _ _ _ _
    letI := (pureAtlas D.fan).charts
    ContMDiff 𝓘(ℝ,((Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ) × ℝ) 𝓘(ℝ,Fin 3 → ℂ) ∞
      (fun p : Boundary D.affine × Set.Ioo (0:ℝ) 1 => (pureCollar D p).val) ∧
    ∀ U : TopologicalSpace.Opens (PureCap D.fan),
      ∀ hU : (U : Set (PureCap D.fan)) = {x | pureHeight D.fan x ≠ 0},
      ContMDiff 𝓘(ℝ,Fin 3 → ℂ) 𝓘(ℝ,((Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ) × ℝ) ∞
        (fun p : U => (pureCollar D).symm ⟨p.val,by have hp : p.val ∈ (U : Set (PureCap D.fan)) := p.property; rw [hU] at hp; exact hp⟩) := by
  set V' := (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ
  letI cB := boundaryCharts D
  let Iopen : TopologicalSpace.Opens ℝ := ⟨Set.Ioo (0:ℝ) 1, isOpen_Ioo⟩
  letI cI : ChartedSpace ℝ (Set.Ioo (0:ℝ) 1) := inferInstanceAs (ChartedSpace ℝ Iopen)
  letI : ChartedSpace (V' × ℝ) (Boundary D.affine × Set.Ioo (0:ℝ) 1) := prodChartedSpace _ _ _ _
  letI : ChartedSpace (V' × ℝ) (V' × Set.Ioo (0:ℝ) 1) := prodChartedSpace _ _ _ _
  letI cP := (pureAtlas D.fan).charts
  haveI hPc := (pureAtlas D.fan).manifold
  haveI hPr : IsManifold 𝓘(ℝ, Fin 3 → ℂ) ∞ (PureCap D.fan) := ComplexManifold.induced_real_isManifold
  letI cT := (toricTubeAtlas D.fan.fan D.fan.heightOne 1).charts
  haveI hTc := (toricTubeAtlas D.fan.fan D.fan.heightOne 1).manifold
  haveI hTr : IsManifold 𝓘(ℝ, Fin 3 → ℂ) ∞ (ToricTube D.fan.fan D.fan.heightOne 1) :=
    ComplexManifold.induced_real_isManifold
  haveI hBm : IsManifold 𝓘(ℝ, V') ∞ (Boundary D.affine) := (boundaryCharts_local D).1
  haveI hIm : IsManifold 𝓘(ℝ) ∞ (Set.Ioo (0:ℝ) 1) := inferInstanceAs (IsManifold 𝓘(ℝ) ∞ Iopen)
  have hπB := (boundaryCharts_local D).2
  letI := pureAction D.fan 1
  -- the real smoothness of the dense torus point and of the quotient map
  have hdense : ContMDiff 𝓘(ℝ, (Fin 2 → ℂ) × ℂ) 𝓘(ℝ, Fin 3 → ℂ) ∞ (denseTorusPoint D.fan 1) :=
    fun t => ComplexManifold.contMDiffAt_real_of_holomorphic
      ((denseTorusPoint_localBiholomorphic D.fan 1).contMDiff t)
  have hmkl := (pure_wholeTube D.fan).2.2.2.2.2.2
  have hmk : ContMDiff 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) ∞
      (fun x : ToricTube D.fan.fan D.fan.heightOne 1 => (Quotient.mk _ x : PureCap D.fan)) :=
    fun x => ComplexManifold.contMDiffAt_real_of_holomorphic (hmkl.contMDiff x)
  -- the collar map in cusp coordinates is smooth
  have hcp : ContMDiff 𝓘(ℝ, V' × ℝ) 𝓘(ℝ, (Fin 2 → ℂ) × ℂ) ∞
      (fun q : V' × Set.Ioo (0:ℝ) 1 =>
        collarPoint D ((realCoordinates D).symm (q.1.1, q.1.2.1)) q.1.2.2 q.2) := by
    rw [← ContMDiff.subtypeVal_comp_iff (toricOpenSet 2 1)]
    have heq : (Subtype.val ∘ fun q : V' × Set.Ioo (0:ℝ) 1 =>
        collarPoint D ((realCoordinates D).symm (q.1.1, q.1.2.1)) q.1.2.2 q.2) =
        collarExplicit D ∘ (fun q : V' × Set.Ioo (0:ℝ) 1 => (q.1, q.2.val)) :=
      funext fun q => collarPoint_explicit D q
    rw [heq]
    intro q
    have h1 : ContMDiffAt 𝓘(ℝ, V' × ℝ) 𝓘(ℝ, V' × ℝ) ∞
        (fun q : V' × Set.Ioo (0:ℝ) 1 => (q.1, q.2.val)) q := by
      rw [modelWithCornersSelf_prod]
      exact contMDiffAt_fst.prodMk_space ((contMDiff_subtype_val (U := Iopen)).contMDiffAt.comp q
        contMDiffAt_snd)
    have h2 : ContMDiffAt 𝓘(ℝ, V' × ℝ) 𝓘(ℝ, (Fin 2 → ℂ) × ℂ) ∞ (collarExplicit D) (q.1, q.2.val) :=
      ((collarExplicit_contDiffOn D).contDiffAt
        ((isOpen_lt continuous_const continuous_snd).mem_nhds q.2.2.1)).contMDiffAt
    exact h2.comp q h1
  have hG : ContMDiff 𝓘(ℝ, V' × ℝ) 𝓘(ℝ, Fin 3 → ℂ) ∞
      (fun q : V' × Set.Ioo (0:ℝ) 1 => collarMap D
        (((realCoordinates D).symm (q.1.1, q.1.2.1), q.1.2.2), q.2)) :=
    hmk.comp (hdense.comp hcp)
  constructor
  · rintro ⟨b₀, r₀⟩
    obtain ⟨x₀, s₀, rfl⟩ := boundaryMk_surjective D.affine b₀
    set p₀ : V' := ((realCoordinates D x₀).1, (realCoordinates D x₀).2, s₀)
    have hp₀ : boundaryMk D.affine ((realCoordinates D).symm (p₀.1, p₀.2.1)) p₀.2.2 =
        boundaryMk D.affine x₀ s₀ := by
      simp only [p₀, Prod.mk.eta, LinearEquiv.symm_apply_apply]
    have hloc := hπB p₀
    set ℓ := hloc.localInverse
    have hℓ : ContMDiffAt 𝓘(ℝ, V') 𝓘(ℝ, V') ∞ ℓ (boundaryMk D.affine x₀ s₀) := by
      have := hloc.localInverse_contMDiffAt
      rwa [hp₀] at this
    have hℓe : ∀ᶠ b in 𝓝 (boundaryMk D.affine x₀ s₀),
        boundaryMk D.affine ((realCoordinates D).symm ((ℓ b).1, (ℓ b).2.1)) (ℓ b).2.2 = b := by
      have := hloc.localInverse_eventuallyEq_right
      rw [hp₀] at this
      filter_upwards [this] with b hb
      exact hb
    have hinner : ContMDiffAt 𝓘(ℝ, V' × ℝ) 𝓘(ℝ, V' × ℝ) ∞
        (fun y : Boundary D.affine × Set.Ioo (0:ℝ) 1 => (ℓ y.1, y.2)) (boundaryMk D.affine x₀ s₀, r₀) := by
      rw [modelWithCornersSelf_prod]
      exact (hℓ.comp (boundaryMk D.affine x₀ s₀, r₀) contMDiffAt_fst).prodMk
        (contMDiffAt_snd (p := (boundaryMk D.affine x₀ s₀, r₀)))
    refine ((hG _).comp _ hinner).congr_of_eventuallyEq ?_
    have hev := (continuous_fst.tendsto (boundaryMk D.affine x₀ s₀, r₀)).eventually hℓe
    filter_upwards [hev] with y hy
    change (pureCollar D y).val = collarMap D (((realCoordinates D).symm ((ℓ y.1).1, (ℓ y.1).2.1),
      (ℓ y.1).2.2), y.2)
    have hyw : y = boundaryParam D.affine (((realCoordinates D).symm ((ℓ y.1).1, (ℓ y.1).2.1),
        (ℓ y.1).2.2), y.2) := Prod.ext hy.symm rfl
    conv_lhs => rw [hyw]
    exact congrArg Subtype.val (pureCollar_param D _)
  · intro U hU y₀
    have hy₀ : y₀.val ∈ {x | pureHeight D.fan x ≠ 0} := by rw [← hU]; exact y₀.property
    obtain ⟨w₀, hw₀⟩ := (collarMap'_isQuotientMap D).surjective ⟨y₀.val, hy₀⟩
    have hw₀' : collarMap D w₀ = y₀.val := congrArg Subtype.val hw₀
    set t₀ := collarPointMap D w₀ with ht₀
    set τ₀ := denseTorusPoint D.fan 1 t₀ with hτ₀def
    have hτ₀ : (Quotient.mk _ τ₀ : PureCap D.fan) = y₀.val := hw₀'
    have h₁ := hmkl τ₀
    set lam₁ := h₁.localInverse
    have h₂ := denseTorusPoint_localBiholomorphic D.fan 1 t₀
    set lam₂ := h₂.localInverse
    set σ := collarSection D (collarLogFibre D w₀) (collarLogHeight w₀)
    set Ξ := sectionExplicit D (collarLogFibre D w₀) (collarLogHeight w₀)
    have hlam₁τ : lam₁ y₀.val = τ₀ := by
      rw [← hτ₀]; exact h₁.localInverse_left_inv h₁.localInverse_mem_target
    have hlam₂τ : lam₂ τ₀ = t₀ := h₂.localInverse_left_inv h₂.localInverse_mem_target
    -- smoothness of the pieces
    have hlam₁ : ContMDiffAt 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) ∞ (fun y : U => lam₁ y.val) y₀ := by
      have := ComplexManifold.contMDiffAt_real_of_holomorphic h₁.localInverse_contMDiffAt
      rw [hτ₀] at this
      exact this.comp y₀ (contMDiff_subtype_val (U := U)).contMDiffAt
    have hlam₂ : ContMDiffAt 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, (Fin 2 → ℂ) × ℂ) ∞ lam₂ τ₀ :=
      ComplexManifold.contMDiffAt_real_of_holomorphic h₂.localInverse_contMDiffAt
    have hu₀ : ∀ i, t₀.val.1 i / Complex.exp (collarLogFibre D w₀ i) = 1 := fun i => by
      rw [show t₀.val.1 i = Complex.exp (collarLogFibre D w₀ i) from collarPoint_u D _ _ _ i,
        div_self (Complex.exp_ne_zero _)]
    have hq₀ : t₀.val.2 / Complex.exp (collarLogHeight w₀) = 1 := by
      rw [show t₀.val.2 = Complex.exp (collarLogHeight w₀) from collarPoint_q D _ _ _,
        div_self (Complex.exp_ne_zero _)]
    have hΞ : ContMDiffAt 𝓘(ℝ, (Fin 2 → ℂ) × ℂ) 𝓘(ℝ, V') ∞
        (fun t : ToricOpen 2 1 => Ξ t.val) t₀ := by
      have hc : ContDiffAt ℝ ∞ Ξ t₀.val := sectionExplicit_contDiffAt D _ _ t₀.val
        (fun i => by rw [hu₀]; exact Complex.one_mem_slitPlane)
        (by rw [hq₀]; exact Complex.one_mem_slitPlane)
        (by rw [log_branch_re _ _ (norm_pos_iff.mp t₀.2.2.1)]
            exact (Real.log_neg t₀.2.2.1 t₀.2.2.2).ne)
      exact hc.contMDiffAt.comp t₀ (contMDiff_subtype_val (U := toricOpenSet 2 1)).contMDiffAt
    have hr : ContMDiffAt 𝓘(ℝ, (Fin 2 → ℂ) × ℂ) 𝓘(ℝ) ∞
        (fun t : ToricOpen 2 1 => (⟨‖t.val.2‖, t.2.2.1, t.2.2.2⟩ : Set.Ioo (0:ℝ) 1)) t₀ := by
      rw [← ContMDiffAt.subtypeVal_comp_iff Iopen]
      have hn : ContDiffAt ℝ ∞ (fun v : (Fin 2 → ℂ) × ℂ => ‖v.2‖) t₀.val :=
        (contDiffAt_norm ℝ (norm_pos_iff.mp t₀.2.2.1)).comp _ contDiff_snd.contDiffAt
      exact hn.contMDiffAt.comp t₀ (contMDiff_subtype_val (U := toricOpenSet 2 1)).contMDiffAt
    have hF : ContMDiffAt 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, V' × ℝ) ∞
        (fun y : U => (Ξ (lam₂ (lam₁ y.val)).val,
          (⟨‖(lam₂ (lam₁ y.val)).val.2‖, (lam₂ (lam₁ y.val)).2.2.1, (lam₂ (lam₁ y.val)).2.2.2⟩ :
            Set.Ioo (0:ℝ) 1))) y₀ := by
      have hlam₂' : ContMDiffAt 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, (Fin 2 → ℂ) × ℂ) ∞ lam₂ (lam₁ y₀.val) := by
        rw [hlam₁τ]; exact hlam₂
      have hcomp : ContMDiffAt 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, (Fin 2 → ℂ) × ℂ) ∞
          (fun y : U => lam₂ (lam₁ y.val)) y₀ := hlam₂'.comp y₀ hlam₁
      have ht : lam₂ (lam₁ y₀.val) = t₀ := by rw [hlam₁τ, hlam₂τ]
      have hΞ' : ContMDiffAt 𝓘(ℝ, (Fin 2 → ℂ) × ℂ) 𝓘(ℝ, V') ∞
          (fun t : ToricOpen 2 1 => Ξ t.val) (lam₂ (lam₁ y₀.val)) := by rw [ht]; exact hΞ
      have hr' : ContMDiffAt 𝓘(ℝ, (Fin 2 → ℂ) × ℂ) 𝓘(ℝ) ∞
          (fun t : ToricOpen 2 1 => (⟨‖t.val.2‖, t.2.2.1, t.2.2.2⟩ : Set.Ioo (0:ℝ) 1))
          (lam₂ (lam₁ y₀.val)) := by rw [ht]; exact hr
      rw [modelWithCornersSelf_prod]
      exact (hΞ'.comp y₀ hcomp).prodMk (hr'.comp y₀ hcomp)
    have hΨ : ContMDiff 𝓘(ℝ, V' × ℝ) 𝓘(ℝ, V' × ℝ) ∞
        (fun q : V' × Set.Ioo (0:ℝ) 1 => (boundaryMk D.affine ((realCoordinates D).symm
          (q.1.1, q.1.2.1)) q.1.2.2, q.2)) := by
      rw [modelWithCornersSelf_prod]
      exact (hπB.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    refine ((hΨ _).comp y₀ hF).congr_of_eventuallyEq ?_
    -- the eventual identities of the local inverses
    have hval : ContinuousAt (fun y : U => y.val) y₀ := continuous_subtype_val.continuousAt
    have e₁ : ∀ᶠ y : U in 𝓝 y₀, (Quotient.mk _ (lam₁ y.val) : PureCap D.fan) = y.val := by
      have := h₁.localInverse_eventuallyEq_right
      rw [hτ₀] at this
      exact hval.eventually this
    have hlam₁c : ContinuousAt (fun y : U => lam₁ y.val) y₀ := hlam₁.continuousAt
    have e₂ : ∀ᶠ y : U in 𝓝 y₀, denseTorusPoint D.fan 1 (lam₂ (lam₁ y.val)) = lam₁ y.val := by
      have h := h₂.localInverse_eventuallyEq_right
      have : Filter.Tendsto (fun y : U => lam₁ y.val) (𝓝 y₀) (𝓝 τ₀) := by
        rw [← hlam₁τ]; exact hlam₁c
      exact this.eventually h
    filter_upwards [e₁, e₂] with y hy₁ hy₂
    set t := lam₂ (lam₁ y.val)
    have hcm : collarMap' D (σ t) = ⟨y.val, by
        have hp : y.val ∈ (U : Set (PureCap D.fan)) := y.property; rw [hU] at hp; exact hp⟩ := by
      apply Subtype.ext
      change (Quotient.mk _ (denseTorusPoint D.fan 1 (collarPoint D (σ t).1.1 (σ t).1.2 (σ t).2)) :
        PureCap D.fan) = y.val
      rw [collarPoint_section, hy₂, hy₁]
    change (pureCollar D).symm ⟨y.val, _⟩ = _
    rw [← hcm, pureCollar_symm_param]
    have hΞt : Ξ t.val = ((realCoordinates D (σ t).1.1).1, (realCoordinates D (σ t).1.1).2,
        (σ t).1.2) := sectionExplicit_eq D (collarLogFibre D w₀) (collarLogHeight w₀) t
    change (boundaryMk D.affine (σ t).1.1 (σ t).1.2, (σ t).2) =
      (boundaryMk D.affine ((realCoordinates D).symm ((Ξ t.val).1, (Ξ t.val).2.1)) (Ξ t.val).2.2,
        ⟨‖t.val.2‖, t.2.2.1, t.2.2.2⟩)
    rw [hΞt]
    simp only [Prod.mk.eta, LinearEquiv.symm_apply_apply]
    rfl

end MarkedRealization

namespace MarkedFunctor

open MarkedLatticeExtension ComplexGeometry ComplexGeometry.CuspFilling MarkedRealization

/-- An isomorphism of marked cusp data: an isomorphism of the affine data preserving the cusp
coordinates, the block, the fan and the attachment vector. -/
structure Iso {K L : Type u} [AddCommGroup K] [AddCommGroup L]
    [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L]
    {ι : Type v} (D : CuspDatum K ι) (D' : CuspDatum L ι) where
  affine : AffineDataIso D.affine D'.affine
  coordinates : ∀ x, D'.coordinates (affine.lattice x) = D.coordinates x
  block : D.block = D'.block
  fan : D.fan = D'.fan
  attachment : affine.lattice D.attachment = D'.attachment

section Groupoid

variable {K L M N : Type u} [AddCommGroup K] [AddCommGroup L] [AddCommGroup M] [AddCommGroup N]
    [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L]
    [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N] [Module.Finite ℤ N]
    {ι : Type v}

private theorem affineDataIso_ext {D : FiniteAffineData K} {D' : FiniteAffineData L}
    {f g : AffineDataIso D D'} (h : f.lattice = g.lattice) : f = g := by
  cases f; cases g; cases h; rfl

private theorem iso_ext {D : CuspDatum K ι} {D' : CuspDatum L ι} {f g : Iso D D'}
    (h : f.affine.lattice = g.affine.lattice) : f = g := by
  obtain ⟨a, _, _, _, _⟩ := f
  obtain ⟨b, _, _, _, _⟩ := g
  have : a = b := affineDataIso_ext h
  subst this
  rfl

/-- The inverse of an isomorphism of affine data. -/
private def affineSymm {D : FiniteAffineData K} {D' : FiniteAffineData L}
    (f : AffineDataIso D D') : AffineDataIso D' D where
  lattice := f.lattice.symm
  order_eq := f.order_eq.symm
  linear_comm i k := by
    apply f.lattice.injective
    rw [f.linear_comm, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  vector_comm i := by rw [AddEquiv.symm_apply_eq, f.vector_comm]

end Groupoid

/-- The identity isomorphism. -/
def identity {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type v} (D : CuspDatum K ι) : Iso D D :=
  ⟨AffineDataIso.refl D.affine, fun _ => rfl, rfl, rfl, rfl⟩

/-- The composite isomorphism. -/
def comp {K L M : Type u} [AddCommGroup K] [AddCommGroup L] [AddCommGroup M]
    [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L]
    [Module.Free ℤ M] [Module.Finite ℤ M] {ι : Type v}
    {D : CuspDatum K ι} {D' : CuspDatum L ι} {D'' : CuspDatum M ι}
    (f : Iso D D') (g : Iso D' D'') : Iso D D'' :=
  ⟨f.affine.trans g.affine, fun x => (g.coordinates _).trans (f.coordinates x),
    f.block.trans g.block, f.fan.trans g.fan,
    (congrArg g.affine.lattice f.attachment).trans g.attachment⟩

/-- The inverse isomorphism. -/
def inverse {K L : Type u} [AddCommGroup K] [AddCommGroup L]
    [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L]
    {ι : Type v} {D : CuspDatum K ι} {D' : CuspDatum L ι}
    (f : Iso D D') : Iso D' D :=
  ⟨affineSymm f.affine, fun x => by
      change D.coordinates (f.affine.lattice.symm x) = D'.coordinates x
      rw [← f.coordinates, AddEquiv.apply_symm_apply],
    f.block.symm, f.fan.symm, by
      change f.affine.lattice.symm D'.attachment = D.attachment
      rw [AddEquiv.symm_apply_eq, f.attachment]⟩

/-- The map of pure caps of an isomorphism (their fans agree). -/
def capMap {K L : Type u} [AddCommGroup K] [AddCommGroup L]
    [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L]
    {ι : Type v} {D : CuspDatum K ι} {D' : CuspDatum L ι}
    (f : Iso D D') : PureCap D.fan ≃ₜ PureCap D'.fan :=
    by
      have h := f.fan
      exact h ▸ Homeomorph.refl (PureCap D.fan)

theorem capMap_dense {K L : Type u} [AddCommGroup K] [AddCommGroup L]
    [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L]
    {ι : Type v} {D : CuspDatum K ι} {D' : CuspDatum L ι}
    (f : Iso D D') (t : ToricOpen 2 1) :
    letI := pureAction D.fan 1
    letI := pureAction D'.fan 1
    capMap f (Quotient.mk _ (denseTorusPoint D.fan 1 t)) =
      (Quotient.mk _ (denseTorusPoint D'.fan 1 t) : PureCap D'.fan) := by
  unfold capMap
  generalize f.fan = h
  revert h
  generalize D'.fan = F'
  intro h
  subst h
  rfl

section BoundaryMap

variable {K L : Type u} [AddCommGroup K] [AddCommGroup L]
    [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L] {ι : Type v}

/-- The homeomorphism of tori induced by a lattice isomorphism. -/
private def torusMap (e : K ≃+ L) : LatticeTorus K ≃ₜ LatticeTorus L :=
  Homeomorph.Quotient.congr (realHomeomorph e) fun x y => by
    rw [QuotientAddGroup.leftRel_apply, QuotientAddGroup.leftRel_apply]
    change -x + y ∈ (latticeInclusion (K := K)).range ↔
      -(realEquiv e x) + realEquiv e y ∈ (latticeInclusion (K := L)).range
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨e k, ?_⟩
      rw [← realEquiv_latticeInclusion, hk, map_add, map_neg]
    · rintro ⟨l, hl⟩
      refine ⟨e.symm l, (realEquiv e).injective ?_⟩
      rw [realEquiv_latticeInclusion, AddEquiv.apply_symm_apply, hl, map_add, map_neg]

private theorem torusMap_mk (e : K ≃+ L) (x : RealSpace K) :
    torusMap e (torusMk x) = torusMk (realEquiv e x) := rfl

private theorem realEquiv_comm_linear {D : FiniteAffineData K} {D' : FiniteAffineData L}
    (f : AffineDataIso D D') (A : Aut K) (A' : Aut L) (h : ∀ k, f.lattice (A k) = A' (f.lattice k))
    (x : RealSpace K) :
    realEquiv f.lattice (realEquiv A.toAddEquiv x) = realEquiv A'.toAddEquiv (realEquiv f.lattice x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r k =>
    rw [realEquiv_apply_tmul, realEquiv_apply_tmul, realEquiv_apply_tmul, realEquiv_apply_tmul]
    exact congrArg (r ⊗ₜ[ℤ] ·) (h k)
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

private theorem iso_peripheral_linear {D : FiniteAffineData K} {D' : FiniteAffineData L}
    (f : AffineDataIso D D') (k : K) :
    f.lattice ((D.linear 0 * D.linear 1)⁻¹ k) = (D'.linear 0 * D'.linear 1)⁻¹ (f.lattice k) := by
  apply ((D'.linear 0 * D'.linear 1)).injective
  rw [← LinearEquiv.mul_apply, mul_inv_cancel, LinearEquiv.mul_apply, ← f.linear_comm,
    ← f.linear_comm, ← LinearEquiv.mul_apply (D.linear 0), ← LinearEquiv.mul_apply,
    mul_inv_cancel]
  rfl

private theorem iso_affineShift {D : FiniteAffineData K} {D' : FiniteAffineData L}
    (f : AffineDataIso D D') (i : Fin 2) :
    realEquiv f.lattice (affineShift D i) = affineShift D' i := by
  rw [affineShift, map_smul, realEquiv_latticeInclusion, f.vector_comm, congrFun f.order_eq i]
  rfl

private theorem iso_peripheralShift {D : FiniteAffineData K} {D' : FiniteAffineData L}
    (f : AffineDataIso D D') :
    realEquiv f.lattice (peripheralShift D) = peripheralShift D' := by
  rw [peripheralShift, peripheralShift, map_neg,
    realEquiv_comm_linear f _ _ (iso_peripheral_linear f), map_add, iso_affineShift,
    realEquiv_comm_linear f _ _ (f.linear_comm 0), iso_affineShift]

private theorem torusMap_peripheral {D : FiniteAffineData K} {D' : FiniteAffineData L}
    (f : AffineDataIso D D') (t : LatticeTorus K) :
    torusMap f.lattice (peripheralHomeomorph D t) = peripheralHomeomorph D' (torusMap f.lattice t) := by
  obtain ⟨x, rfl⟩ := torusMk_surjective t
  rw [peripheral_mk, torusMap_mk, torusMap_mk, peripheral_mk, map_add,
    realEquiv_comm_linear f _ _ (iso_peripheral_linear f), iso_peripheralShift]

end BoundaryMap

/-- The homeomorphism of boundaries of an isomorphism, `[x, s] ↦ [u x, s]`. -/
def boundaryMap {K L : Type u} [AddCommGroup K] [AddCommGroup L]
    [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L]
    {ι : Type v} {D : CuspDatum K ι} {D' : CuspDatum L ι}
    (f : Iso D D') : Boundary D.affine ≃ₜ Boundary D'.affine :=
  torusConj (torusMap f.affine.lattice) (peripheralHomeomorph D.affine).symm
    (peripheralHomeomorph D'.affine).symm (fun t => by
      apply (peripheralHomeomorph D'.affine).injective
      rw [Homeomorph.apply_symm_apply, ← torusMap_peripheral, Homeomorph.apply_symm_apply])

theorem boundaryMap_mk {K L : Type u} [AddCommGroup K] [AddCommGroup L]
    [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L]
    {ι : Type v} {D : CuspDatum K ι} {D' : CuspDatum L ι}
    (f : Iso D D') (x : RealSpace K) (s : ℝ) :
    boundaryMap f (boundaryMk D.affine x s) =
      boundaryMk D'.affine (realEquiv f.affine.lattice x) s := rfl

theorem iso_values {K L M : Type u} [AddCommGroup K] [AddCommGroup L] [AddCommGroup M]
    [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L]
    [Module.Free ℤ M] [Module.Finite ℤ M] {ι : Type v}
    {D : CuspDatum K ι} {D' : CuspDatum L ι} {D'' : CuspDatum M ι}
    (f : Iso D D') (g : Iso D' D'') :
    (identity D).affine = AffineDataIso.refl D.affine ∧
    (comp f g).affine = f.affine.trans g.affine ∧
    (inverse f).affine.lattice = f.affine.lattice.symm := ⟨rfl, rfl, rfl⟩

theorem iso_groupoid_laws {K L M N : Type u}
    [AddCommGroup K] [AddCommGroup L] [AddCommGroup M] [AddCommGroup N]
    [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L]
    [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N] [Module.Finite ℤ N]
    {ι : Type v} {D : CuspDatum K ι} {D' : CuspDatum L ι}
    {D'' : CuspDatum M ι} {D₄ : CuspDatum N ι}
    (f : Iso D D') (g : Iso D' D'') (h : Iso D'' D₄) :
    comp (identity D) f = f ∧ comp f (identity D') = f ∧
    comp (comp f g) h = comp f (comp g h) ∧
    comp f (inverse f) = identity D ∧ comp (inverse f) f = identity D' := by
  refine ⟨iso_ext (AddEquiv.ext fun _ => rfl), iso_ext (AddEquiv.ext fun _ => rfl),
    iso_ext (AddEquiv.ext fun _ => rfl), iso_ext (AddEquiv.ext fun x => ?_),
    iso_ext (AddEquiv.ext fun x => ?_)⟩
  · exact f.affine.lattice.symm_apply_apply x
  · exact f.affine.lattice.apply_symm_apply x

section CollarSquare

variable {K L : Type u} [AddCommGroup K] [AddCommGroup L]
    [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L] {ι : Type v}

private theorem iso_realCoordinates {D : CuspDatum K ι} {D' : CuspDatum L ι} (f : Iso D D')
    (y : RealSpace K) : realCoordinates D' (realEquiv f.affine.lattice y) = realCoordinates D y := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul r k =>
    rw [realEquiv_apply_tmul, realCoordinates_tmul, realCoordinates_tmul, realCoordinates_lattice,
      realCoordinates_lattice, f.coordinates]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

private theorem iso_positivePolynomial {D : CuspDatum K ι} {D' : CuspDatum L ι} (f : Iso D D')
    (s : ℝ) : realEquiv f.affine.lattice (positivePolynomial D.affine s) =
      positivePolynomial D'.affine s := by
  rw [positivePolynomial, positivePolynomial, map_add, map_smul, map_smul, map_sub,
    realEquiv_comm_linear f.affine _ _ (iso_peripheral_linear f.affine), iso_peripheralShift]

private theorem iso_shearPolynomial {D : CuspDatum K ι} {D' : CuspDatum L ι} (f : Iso D D')
    (ν : K) (s : ℝ) : realEquiv f.affine.lattice (shearPolynomial D.affine ν s) =
      shearPolynomial D'.affine (f.affine.lattice ν) s := by
  rw [shearPolynomial, shearPolynomial, map_add, map_smul, map_smul, map_sub,
    realEquiv_comm_linear f.affine _ _ (iso_peripheral_linear f.affine),
    realEquiv_latticeInclusion]

private theorem iso_collarPoint {D : CuspDatum K ι} {D' : CuspDatum L ι} (f : Iso D D')
    (y : RealSpace K) (s : ℝ) (r : Set.Ioo (0:ℝ) 1) :
    collarPoint D' (realEquiv f.affine.lattice y) s r = collarPoint D y s r := by
  have hc : realCoordinates D' (realEquiv f.affine.lattice y - positivePolynomial D'.affine s) =
      realCoordinates D (y - positivePolynomial D.affine s) := by
    rw [← iso_positivePolynomial f, ← map_sub, iso_realCoordinates]
  apply Subtype.ext
  refine Prod.ext (funext fun i => ?_) rfl
  rw [collarPoint_u, collarPoint_u, hc, f.block]

end CollarSquare

theorem collar_square {K L : Type u} [AddCommGroup K] [AddCommGroup L]
    [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L]
    {ι : Type v} {D : CuspDatum K ι} {D' : CuspDatum L ι}
    (f : Iso D D') (a : Boundary D.affine) (r : Set.Ioo (0:ℝ) 1) :
    capMap f (pureCollar D ((boundaryShear D D.attachment).symm a,r)).val =
      (pureCollar D' ((boundaryShear D' D'.attachment).symm (boundaryMap f a),r)).val := by
  letI := pureAction D.fan 1
  letI := pureAction D'.fan 1
  obtain ⟨x, s, rfl⟩ := boundaryMk_surjective D.affine a
  rw [boundaryShear_inverse, boundaryShear_inverse, boundaryMap_mk, boundaryShear_mk,
    boundaryShear_mk]
  obtain ⟨t, ht, hct⟩ := pureCollar_formula D (x + shearPolynomial D.affine (-D.attachment) s) s r
  obtain ⟨t', ht', hct'⟩ := pureCollar_formula D'
    (realEquiv f.affine.lattice x + shearPolynomial D'.affine (-D'.attachment) s) s r
  rw [hct, hct', capMap_dense]
  congr 2
  apply Subtype.ext
  rw [ht, ht']
  have h := iso_collarPoint f (x + shearPolynomial D.affine (-D.attachment) s) s r
  rw [map_add, iso_shearPolynomial, map_neg, f.attachment] at h
  exact (congrArg Subtype.val h).symm

end MarkedFunctor

end RealizationFunctor
