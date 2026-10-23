/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Algebra.MarkedLatticeExtensions.Quotients
import Lib.LinearAlgebra.SquareZero

/-!
# The quotient-to-image map of a square-zero endomorphism

For `D` with `D² = 0` the map `M / im D → im D`, `[x] ↦ D x`, is surjective with kernel
`ker D / im D` (`squareZero_exact`); it is an isomorphism exactly when `ker D = im D`. The
construction is natural in maps commuting with `D` (`squareZero_naturality`), and `1 + D` is a
unipotent automorphism with `(1 + D) - 1` factoring through it (`squareZero_factorization`).
For a lattice, `ker D = im D` holds exactly when the image is saturated of half rank
(`squareZero_integral_criterion`), giving block coordinates `D = [[0,0],[B,0]]` with
`B ∈ GL_r(ℤ)` (`squareZero_block`); `(x, y) ↦ (0, 2x)` shows the integral hypothesis is needed
(`doubledSquareZero_counterexample`). An invariant character killing `im D` descends to the
quotient (`squareZeroCharacter`).
-/

noncomputable section

open scoped TensorProduct

open CategoryTheory

namespace MarkedLatticeExtension

universe u v w

variable {G K L I : Type u} [Group G] [AddCommGroup K] [AddCommGroup L]

variable {R : Type v} [CommRing R] {M M' : Type u}
    [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M']

theorem squareZero_apply_apply (D : Module.End R M) (hD : D*D = 0) (x : M) : D (D x) = 0 := by
  rw [← Module.End.mul_apply, hD, LinearMap.zero_apply]

/-- The quotient-to-image map `M / im D → im D`, `[x] ↦ D x`. -/
def squareZeroDesc (D : Module.End R M) (hD : D*D = 0) :
    (M ⧸ LinearMap.range D) →ₗ[R] LinearMap.range D :=
  (LinearMap.range D).liftQ D.rangeRestrict (by
    rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker]
    ext
    simp [squareZero_apply_apply D hD])

/-- The inclusion `ker D / im D → M / im D`. -/
def squareZeroKernelInclusion (D : Module.End R M) (hD : D*D = 0) :
    (LinearMap.ker D ⧸ (LinearMap.range D).comap (LinearMap.ker D).subtype) →ₗ[R]
      (M ⧸ LinearMap.range D) :=
  Submodule.mapQ _ _ (LinearMap.ker D).subtype le_rfl

theorem squareZeroDesc_mk (D : Module.End R M) (hD : D*D = 0) (x : M) :
    (squareZeroDesc D hD ((LinearMap.range D).mkQ x) : M) = D x := rfl

theorem squareZero_exact (D : Module.End R M) (hD : D*D = 0) :
    LinearMap.range D ≤ LinearMap.ker D ∧
    Function.Injective (squareZeroKernelInclusion D hD) ∧
    LinearMap.range (squareZeroKernelInclusion D hD) = LinearMap.ker (squareZeroDesc D hD) ∧
    Function.Surjective (squareZeroDesc D hD) ∧
    (Function.Bijective (squareZeroDesc D hD) ↔ LinearMap.ker D = LinearMap.range D) := by
  have hle : LinearMap.range D ≤ LinearMap.ker D := by
    rintro _ ⟨y, rfl⟩
    exact squareZero_apply_apply D hD y
  have hdesc0 : ∀ x : M, squareZeroDesc D hD ((LinearMap.range D).mkQ x) = 0 ↔ D x = 0 :=
    fun x => by rw [← Subtype.coe_inj, squareZeroDesc_mk]; rfl
  have hsurj : Function.Surjective (squareZeroDesc D hD) := by
    rintro ⟨_, ⟨y, rfl⟩⟩
    exact ⟨(LinearMap.range D).mkQ y, rfl⟩
  refine ⟨hle, ?_, ?_, hsurj, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
    change (LinearMap.range D).mkQ (x : M) = 0 at hq
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hq
  · ext q
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
    rw [LinearMap.mem_ker, hdesc0]
    constructor
    · rintro ⟨p, hp⟩
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ p
      change (LinearMap.range D).mkQ (y : M) = _ at hp
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at hp
      have h1 : D ((y : M) - x) = 0 := hle hp
      rw [map_sub, y.2, zero_sub, neg_eq_zero] at h1
      exact h1
    · intro hx
      exact ⟨Submodule.mkQ _ ⟨x, hx⟩, rfl⟩
  · constructor
    · intro hb
      apply le_antisymm _ hle
      intro x hx
      have : squareZeroDesc D hD ((LinearMap.range D).mkQ x) = 0 := (hdesc0 x).2 hx
      rw [← map_zero (squareZeroDesc D hD)] at this
      have h2 := hb.1 this
      rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h2
    · intro hker
      refine ⟨?_, hsurj⟩
      rw [injective_iff_map_eq_zero]
      intro q hq
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
      have hx : x ∈ LinearMap.ker D := (hdesc0 x).1 hq
      rw [hker] at hx
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hx

/-- The quotient-to-image isomorphism when `ker D = im D`. -/
def squareZeroEquiv (D : Module.End R M) (hD : D*D = 0)
    (hexact : LinearMap.ker D = LinearMap.range D) :
    (M ⧸ LinearMap.range D) ≃ₗ[R] LinearMap.range D :=
  LinearEquiv.ofBijective (squareZeroDesc D hD) ((squareZero_exact D hD).2.2.2.2.2 hexact)

theorem squareZeroEquiv_toLinearMap (D : Module.End R M) (hD : D*D = 0)
    (hexact : LinearMap.ker D = LinearMap.range D) :
    (squareZeroEquiv D hD hexact).toLinearMap = squareZeroDesc D hD := rfl

theorem squareZeroKernelInclusion_mk (D : Module.End R M) (hD : D*D = 0)
    (x : LinearMap.ker D) :
    squareZeroKernelInclusion D hD
      (((LinearMap.range D).comap (LinearMap.ker D).subtype).mkQ x) =
        (LinearMap.range D).mkQ x := rfl

end MarkedLatticeExtension

open scoped TensorProduct

open CategoryTheory

namespace MarkedLatticeExtension

universe u v w

variable {G K L I : Type u} [Group G] [AddCommGroup K] [AddCommGroup L]

variable {R : Type v} [CommRing R] {M M' : Type u}
    [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M']

/-- The map of images induced by a map commuting with the square-zero endomorphisms. -/
def squareZeroImageMap (D : Module.End R M) (D' : Module.End R M')
    (F : M →ₗ[R] M') (hF : F.comp D = D'.comp F) : LinearMap.range D →ₗ[R] LinearMap.range D' :=
  LinearMap.codRestrict (LinearMap.range D') (F.comp (LinearMap.range D).subtype) (by
    rintro ⟨_, ⟨y, rfl⟩⟩
    exact ⟨F y, (LinearMap.congr_fun hF y).symm⟩)

/-- The map of quotients by the images. -/
def squareZeroQuotientMap (D : Module.End R M) (D' : Module.End R M')
    (F : M →ₗ[R] M') (hF : F.comp D = D'.comp F) :
    (M ⧸ LinearMap.range D) →ₗ[R] (M' ⧸ LinearMap.range D') :=
  (LinearMap.range D).mapQ (LinearMap.range D') F (by
    rintro _ ⟨y, rfl⟩
    exact ⟨F y, (LinearMap.congr_fun hF y).symm⟩)

/-- The map of kernels. -/
def squareZeroKernelMap (D : Module.End R M) (D' : Module.End R M')
    (F : M →ₗ[R] M') (hF : F.comp D = D'.comp F) : LinearMap.ker D →ₗ[R] LinearMap.ker D' :=
  LinearMap.codRestrict (LinearMap.ker D') (F.comp (LinearMap.ker D).subtype) (by
    intro x
    rw [LinearMap.mem_ker, LinearMap.comp_apply, ← LinearMap.comp_apply D', ← hF,
      LinearMap.comp_apply, Submodule.subtype_apply, x.2, map_zero])

theorem squareZero_naturality (D : Module.End R M) (D' : Module.End R M')
    (hD : D*D = 0) (hD' : D'*D' = 0) (F : M →ₗ[R] M')
    (hF : F.comp D = D'.comp F) :
    (squareZeroImageMap D D' F hF).comp (squareZeroDesc D hD) =
      (squareZeroDesc D' hD').comp (squareZeroQuotientMap D D' F hF) ∧
    (∀ x, squareZeroQuotientMap D D' F hF ((LinearMap.range D).mkQ x) =
      (LinearMap.range D').mkQ (F x)) ∧
    (∀ x : LinearMap.range D, (squareZeroImageMap D D' F hF x : M') = F x) := by
  refine ⟨?_, fun x => rfl, fun x => rfl⟩
  apply Submodule.linearMap_qext
  ext x
  exact LinearMap.congr_fun hF x

theorem squareZero_factorization (D : Module.End R M) (hD : D*D = 0) :
    (1+D)*(1-D) = 1 ∧ (1-D)*(1+D) = 1 ∧
    (1+D)-1 = (LinearMap.range D).subtype.comp ((squareZeroDesc D hD).comp (LinearMap.range D).mkQ) ∧
    1-(1+D) = -(LinearMap.range D).subtype.comp ((squareZeroDesc D hD).comp (LinearMap.range D).mkQ) ∧
    (1-D).dualMap - 1 = -D.dualMap ∧ (-D.dualMap)*(-D.dualMap) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc (1+D)*(1-D) = 1 - D*D := by noncomm_ring
      _ = 1 := by rw [hD, sub_zero]
  · calc (1-D)*(1+D) = 1 - D*D := by noncomm_ring
      _ = 1 := by rw [hD, sub_zero]
  · ext x
    simp only [LinearMap.sub_apply, LinearMap.add_apply, Module.End.one_apply,
      LinearMap.comp_apply, Submodule.subtype_apply, squareZeroDesc_mk, add_sub_cancel_left]
  · ext x
    simp only [LinearMap.sub_apply, LinearMap.add_apply, Module.End.one_apply, LinearMap.neg_apply,
      LinearMap.comp_apply, Submodule.subtype_apply, squareZeroDesc_mk, sub_add_cancel_left]
  · ext φ x
    simp
  · ext φ x
    simp [squareZero_apply_apply D hD]

theorem squareZeroKernelMap_apply (D : Module.End R M) (D' : Module.End R M')
    (F : M →ₗ[R] M') (hF : F.comp D = D'.comp F) (x : LinearMap.ker D) :
    (squareZeroKernelMap D D' F hF x : M') = F x := rfl

theorem squareZero_maps_comp {M'' : Type u} [AddCommGroup M''] [Module R M'']
    (D : Module.End R M) (D' : Module.End R M') (D'' : Module.End R M'')
    (F : M →ₗ[R] M') (F' : M' →ₗ[R] M'')
    (hF : F.comp D = D'.comp F) (hF' : F'.comp D' = D''.comp F')
    (hFF : (F'.comp F).comp D = D''.comp (F'.comp F)) :
    squareZeroImageMap D D'' (F'.comp F) hFF =
      (squareZeroImageMap D' D'' F' hF').comp (squareZeroImageMap D D' F hF) ∧
    squareZeroQuotientMap D D'' (F'.comp F) hFF =
      (squareZeroQuotientMap D' D'' F' hF').comp (squareZeroQuotientMap D D' F hF) ∧
    squareZeroKernelMap D D'' (F'.comp F) hFF =
      (squareZeroKernelMap D' D'' F' hF').comp (squareZeroKernelMap D D' F hF) :=
  ⟨LinearMap.ext fun _ => rfl, Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl),
    LinearMap.ext fun _ => rfl⟩


/-- The map of the homology groups `ker D / im D`. -/
def squareZeroKernelQuotientMap (D : Module.End R M) (D' : Module.End R M')
    (hD : D*D = 0) (hD' : D'*D' = 0)
    (F : M →ₗ[R] M') (hF : F.comp D = D'.comp F) :
    (LinearMap.ker D ⧸ (LinearMap.range D).comap (LinearMap.ker D).subtype) →ₗ[R]
      (LinearMap.ker D' ⧸ (LinearMap.range D').comap (LinearMap.ker D').subtype) :=
  Submodule.mapQ _ _ (squareZeroKernelMap D D' F hF) (by
    intro x hx
    obtain ⟨y, hy⟩ := hx
    exact ⟨F y, by rw [← LinearMap.comp_apply D', ← hF, LinearMap.comp_apply, hy]; rfl⟩)

theorem squareZeroKernelQuotientMap_mk (D : Module.End R M) (D' : Module.End R M')
    (hD : D*D = 0) (hD' : D'*D' = 0)
    (F : M →ₗ[R] M') (hF : F.comp D = D'.comp F) (x : LinearMap.ker D) :
    squareZeroKernelQuotientMap D D' hD hD' F hF
      (((LinearMap.range D).comap (LinearMap.ker D).subtype).mkQ x) =
        ((LinearMap.range D').comap (LinearMap.ker D').subtype).mkQ
          (squareZeroKernelMap D D' F hF x) := rfl

theorem squareZeroKernelInclusion_naturality (D : Module.End R M) (D' : Module.End R M')
    (hD : D*D = 0) (hD' : D'*D' = 0)
    (F : M →ₗ[R] M') (hF : F.comp D = D'.comp F) :
    (squareZeroQuotientMap D D' F hF).comp (squareZeroKernelInclusion D hD) =
      (squareZeroKernelInclusion D' hD').comp (squareZeroKernelQuotientMap D D' hD hD' F hF) :=
  Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl)

theorem squareZeroKernelQuotientMap_id (D : Module.End R M) (hD : D*D = 0) :
    squareZeroKernelQuotientMap D D hD hD (LinearMap.id : M →ₗ[R] M) rfl = LinearMap.id :=
  Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl)

theorem squareZeroKernelQuotientMap_comp {M'' : Type u} [AddCommGroup M''] [Module R M'']
    (D : Module.End R M) (D' : Module.End R M') (D'' : Module.End R M'')
    (hD : D*D = 0) (hD' : D'*D' = 0) (hD'' : D''*D'' = 0)
    (F : M →ₗ[R] M') (F' : M' →ₗ[R] M'')
    (hF : F.comp D = D'.comp F) (hF' : F'.comp D' = D''.comp F')
    (hFF : (F'.comp F).comp D = D''.comp (F'.comp F)) :
    squareZeroKernelQuotientMap D D'' hD hD'' (F'.comp F) hFF =
      (squareZeroKernelQuotientMap D' D'' hD' hD'' F' hF').comp
        (squareZeroKernelQuotientMap D D' hD hD' F hF) :=
  Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl)

theorem squareZero_maps_id (D : Module.End R M) (hD : D*D = 0) :
    squareZeroImageMap D D (LinearMap.id : M →ₗ[R] M) rfl = LinearMap.id ∧
    squareZeroQuotientMap D D (LinearMap.id : M →ₗ[R] M) rfl = LinearMap.id ∧
    squareZeroKernelMap D D (LinearMap.id : M →ₗ[R] M) rfl = LinearMap.id :=
  ⟨LinearMap.ext fun _ => rfl, Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl),
    LinearMap.ext fun _ => rfl⟩

theorem squareZero_symm_comm (D : Module.End R M) (D' : Module.End R M')
    (F : M ≃ₗ[R] M') (hF : F.toLinearMap.comp D = D'.comp F.toLinearMap) :
    F.symm.toLinearMap.comp D' = D.comp F.symm.toLinearMap := by
  ext x
  apply F.injective
  have := LinearMap.congr_fun hF (F.symm x)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this ⊢
  exact this.symm

/-- The isomorphism of images induced by an isomorphism commuting with the endomorphisms. -/
def squareZeroImageEquiv (D : Module.End R M) (D' : Module.End R M')
    (hD : D*D = 0) (hD' : D'*D' = 0)
    (F : M ≃ₗ[R] M') (hF : F.toLinearMap.comp D = D'.comp F.toLinearMap) :
    LinearMap.range D ≃ₗ[R] LinearMap.range D' :=
  LinearEquiv.ofLinearMap (squareZeroImageMap D D' F.toLinearMap hF)
    (squareZeroImageMap D' D F.symm.toLinearMap (squareZero_symm_comm D D' F hF))
    (LinearMap.ext fun x => Subtype.ext (F.apply_symm_apply x))
    (LinearMap.ext fun x => Subtype.ext (F.symm_apply_apply x))

/-- The isomorphism of quotients by the images. -/
def squareZeroQuotientEquiv (D : Module.End R M) (D' : Module.End R M')
    (hD : D*D = 0) (hD' : D'*D' = 0)
    (F : M ≃ₗ[R] M') (hF : F.toLinearMap.comp D = D'.comp F.toLinearMap) :
    (M ⧸ LinearMap.range D) ≃ₗ[R] (M' ⧸ LinearMap.range D') :=
  LinearEquiv.ofLinearMap (squareZeroQuotientMap D D' F.toLinearMap hF)
    (squareZeroQuotientMap D' D F.symm.toLinearMap (squareZero_symm_comm D D' F hF))
    (Submodule.linearMap_qext _ (LinearMap.ext fun x => by
      change (LinearMap.range D').mkQ (F (F.symm x)) = _
      rw [F.apply_symm_apply]; rfl))
    (Submodule.linearMap_qext _ (LinearMap.ext fun x => by
      change (LinearMap.range D).mkQ (F.symm (F x)) = _
      rw [F.symm_apply_apply]; rfl))

/-- The isomorphism of kernels. -/
def squareZeroKernelEquiv (D : Module.End R M) (D' : Module.End R M')
    (hD : D*D = 0) (hD' : D'*D' = 0)
    (F : M ≃ₗ[R] M') (hF : F.toLinearMap.comp D = D'.comp F.toLinearMap) :
    LinearMap.ker D ≃ₗ[R] LinearMap.ker D' :=
  LinearEquiv.ofLinearMap (squareZeroKernelMap D D' F.toLinearMap hF)
    (squareZeroKernelMap D' D F.symm.toLinearMap (squareZero_symm_comm D D' F hF))
    (LinearMap.ext fun x => Subtype.ext (F.apply_symm_apply x))
    (LinearMap.ext fun x => Subtype.ext (F.symm_apply_apply x))

/-- The isomorphism of the homology groups `ker D / im D`. -/
def squareZeroKernelQuotientEquiv (D : Module.End R M) (D' : Module.End R M')
    (hD : D*D = 0) (hD' : D'*D' = 0)
    (F : M ≃ₗ[R] M') (hF : F.toLinearMap.comp D = D'.comp F.toLinearMap) :
    (LinearMap.ker D ⧸ (LinearMap.range D).comap (LinearMap.ker D).subtype) ≃ₗ[R]
      (LinearMap.ker D' ⧸ (LinearMap.range D').comap (LinearMap.ker D').subtype) :=
  LinearEquiv.ofLinearMap (squareZeroKernelQuotientMap D D' hD hD' F.toLinearMap hF)
    (squareZeroKernelQuotientMap D' D hD' hD F.symm.toLinearMap (squareZero_symm_comm D D' F hF))
    (Submodule.linearMap_qext _ (LinearMap.ext fun x => by
      change ((LinearMap.range D').comap (LinearMap.ker D').subtype).mkQ
        (squareZeroKernelMap D D' F.toLinearMap hF (squareZeroKernelMap D' D F.symm.toLinearMap
          (squareZero_symm_comm D D' F hF) x)) =
        ((LinearMap.range D').comap (LinearMap.ker D').subtype).mkQ x
      congr 1
      exact Subtype.ext (F.apply_symm_apply (x : M'))))
    (Submodule.linearMap_qext _ (LinearMap.ext fun x => by
      change ((LinearMap.range D).comap (LinearMap.ker D).subtype).mkQ
        (squareZeroKernelMap D' D F.symm.toLinearMap (squareZero_symm_comm D D' F hF)
          (squareZeroKernelMap D D' F.toLinearMap hF x)) =
        ((LinearMap.range D).comap (LinearMap.ker D).subtype).mkQ x
      congr 1
      exact Subtype.ext (F.symm_apply_apply (x : M))))

theorem squareZero_equivs_toLinearMap (D : Module.End R M) (D' : Module.End R M')
    (hD : D*D = 0) (hD' : D'*D' = 0)
    (F : M ≃ₗ[R] M') (hF : F.toLinearMap.comp D = D'.comp F.toLinearMap) :
    (squareZeroImageEquiv D D' hD hD' F hF).toLinearMap = squareZeroImageMap D D' F.toLinearMap hF ∧
    (squareZeroQuotientEquiv D D' hD hD' F hF).toLinearMap = squareZeroQuotientMap D D' F.toLinearMap hF ∧
    (squareZeroKernelEquiv D D' hD hD' F hF).toLinearMap = squareZeroKernelMap D D' F.toLinearMap hF ∧
    (squareZeroKernelQuotientEquiv D D' hD hD' F hF).toLinearMap =
      squareZeroKernelQuotientMap D D' hD hD' F.toLinearMap hF :=
  ⟨rfl, rfl, rfl, rfl⟩

end MarkedLatticeExtension

open scoped TensorProduct

open CategoryTheory

namespace MarkedLatticeExtension

universe u v w

variable {G K L I : Type u} [Group G] [AddCommGroup K] [AddCommGroup L]

variable {R : Type v} [CommRing R] {M M' : Type u}
    [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M']

/-- A subgroup is saturated if it contains every vector having a nonzero multiple in it. -/
def Saturated (S : Submodule ℤ K) : Prop :=
  ∀ (n : ℤ), n ≠ 0 → ∀ x : K, n • x ∈ S → x ∈ S

theorem squareZero_integral_criterion [Module.Free ℤ K] [Module.Finite ℤ K]
    (D : Module.End ℤ K) (hD : D*D = 0) :
    Saturated (LinearMap.ker D) ∧
    (LinearMap.ker D = LinearMap.range D ↔
      Saturated (LinearMap.range D) ∧ Module.finrank ℤ K = 2 * Module.finrank ℤ (LinearMap.range D)) ∧
    (LinearMap.ker D = LinearMap.range D → Module.Free ℤ (K ⧸ LinearMap.range D) ∧
      Module.Finite ℤ (K ⧸ LinearMap.range D)) := by
  have htf : ∀ (n : ℤ) (x : K), n ≠ 0 → n • x = 0 → x = 0 := fun n x hn h =>
    ((Module.isTorsionFree_iff_smul_eq_zero.1 inferInstance) n x h).resolve_left hn
  have hsatker : Saturated (LinearMap.ker D) := fun n hn x hx => by
    rw [LinearMap.mem_ker, map_zsmul] at hx
    exact htf n _ hn hx
  have hle := (squareZero_exact D hD).1
  have hrn : Module.finrank ℤ (LinearMap.range D) + Module.finrank ℤ (LinearMap.ker D) =
      Module.finrank ℤ K := by
    have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker D)
    rwa [D.quotKerEquivRange.finrank_eq] at h1
  refine ⟨hsatker, ⟨fun hker => ⟨hker ▸ hsatker, by rw [← hrn, hker]; ring⟩, ?_⟩, fun hker => ⟨?_, inferInstance⟩⟩
  · rintro ⟨hsat, hrank⟩
    apply le_antisymm _ hle
    intro x hx
    have hkr : Module.finrank ℤ (LinearMap.ker D) = Module.finrank ℤ (LinearMap.range D) := by
      omega
    have hN : Module.finrank ℤ ((LinearMap.range D).comap (LinearMap.ker D).subtype) =
        Module.finrank ℤ (LinearMap.ker D) := by
      rw [(Submodule.comapSubtypeEquivOfLe hle).finrank_eq, hkr]
    have : Module.Free ℤ (LinearMap.ker D) := Module.FreeIntSubmodule.submodule_free_int _
    have hfin : Finite (LinearMap.ker D ⧸ (LinearMap.range D).comap (LinearMap.ker D).subtype) :=
      (Submodule.finiteQuotient_iff _).2 hN
    letI := Fintype.ofFinite (LinearMap.ker D ⧸ (LinearMap.range D).comap (LinearMap.ker D).subtype)
    have hq : Submodule.mkQ ((LinearMap.range D).comap (LinearMap.ker D).subtype)
        (Fintype.card (LinearMap.ker D ⧸ (LinearMap.range D).comap (LinearMap.ker D).subtype) •
          (⟨x, hx⟩ : LinearMap.ker D)) = 0 := by
      rw [map_nsmul]
      exact card_nsmul_eq_zero
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq
    have hc : (Fintype.card (LinearMap.ker D ⧸
        (LinearMap.range D).comap (LinearMap.ker D).subtype) : ℤ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    apply hsat _ hc x
    have h2 : ((Fintype.card (LinearMap.ker D ⧸
        (LinearMap.range D).comap (LinearMap.ker D).subtype) • (⟨x, hx⟩ : LinearMap.ker D) :
          LinearMap.ker D) : K) ∈ LinearMap.range D := hq
    simpa using h2
  · rw [Module.free_iff_isTorsionFree, Module.isTorsionFree_iff_smul_eq_zero]
    intro n q hq
    by_cases hn : n = 0
    · exact Or.inl hn
    right
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
    rw [← map_zsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← hker] at hq
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← hker]
    exact hsatker n hn x hq

end MarkedLatticeExtension

open scoped TensorProduct

open CategoryTheory

namespace MarkedLatticeExtension

universe u v w

variable {G K L I : Type u} [Group G] [AddCommGroup K] [AddCommGroup L]

variable {R : Type v} [CommRing R] {M M' : Type u}
    [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M']

/-- The decomposition `K ≃ (K / im D) ⊕ im D` in chosen bases and lifts. -/
def squareZeroBlockEquiv [Module.Free ℤ K] [Module.Finite ℤ K]
    (D : Module.End ℤ K) (hD : D*D = 0) (hexact : LinearMap.ker D = LinearMap.range D)
    {r : ℕ} (bq : Module.Basis (Fin r) ℤ (K ⧸ LinearMap.range D))
    (bl : Module.Basis (Fin r) ℤ (LinearMap.range D))
    (lifts : Fin r → K) (hlifts : ∀ i, (LinearMap.range D).mkQ (lifts i) = bq i) :
    ((Fin r → ℤ) × (Fin r → ℤ)) ≃ₗ[ℤ] K :=
  LinearEquiv.ofBijective
    ((Fintype.linearCombination ℤ lifts).comp (LinearMap.fst ℤ _ _) +
      (Fintype.linearCombination ℤ (fun i => (bl i : K))).comp (LinearMap.snd ℤ _ _)) (by
    have hbl : ∀ y : Fin r → ℤ, ∑ i, y i • (bl i : K) = ((∑ i, y i • bl i : LinearMap.range D) : K) := by
      intro y
      simp
    constructor
    · rw [injective_iff_map_eq_zero]
      rintro ⟨x, y⟩ h
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
        LinearMap.snd_apply, Fintype.linearCombination_apply] at h
      have hx : x = 0 := by
        have h1 := congrArg (LinearMap.range D).mkQ h
        rw [map_add, map_sum, map_sum, map_zero] at h1
        simp only [map_zsmul, hlifts] at h1
        have h2 : ∀ i, (LinearMap.range D).mkQ (bl i : K) = 0 := fun i => by
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact (bl i).2
        simp only [h2, smul_zero, Finset.sum_const_zero, add_zero] at h1
        funext i
        exact Fintype.linearIndependent_iff.1 bq.linearIndependent x h1 i
      subst hx
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add, hbl] at h
      have hy : ∑ i, y i • bl i = 0 := Subtype.ext h
      have : y = 0 := funext fun i => Fintype.linearIndependent_iff.1 bl.linearIndependent y hy i
      rw [this]
      rfl
    · intro k
      let c := bq.repr ((LinearMap.range D).mkQ k)
      have hmem : k - ∑ i, c i • lifts i ∈ LinearMap.range D := by
        rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_sum]
        simp only [map_zsmul, hlifts]
        rw [bq.sum_repr, sub_self]
      refine ⟨(c, bl.repr ⟨_, hmem⟩), ?_⟩
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
        LinearMap.snd_apply, Fintype.linearCombination_apply, hbl, bl.sum_repr]
      abel)

theorem squareZeroBlockEquiv_apply [Module.Free ℤ K] [Module.Finite ℤ K]
    (D : Module.End ℤ K) (hD : D*D = 0) (hexact : LinearMap.ker D = LinearMap.range D)
    {r : ℕ} (bq : Module.Basis (Fin r) ℤ (K ⧸ LinearMap.range D))
    (bl : Module.Basis (Fin r) ℤ (LinearMap.range D))
    (lifts : Fin r → K) (hlifts : ∀ i, (LinearMap.range D).mkQ (lifts i) = bq i)
    (x y : Fin r → ℤ) :
    squareZeroBlockEquiv D hD hexact bq bl lifts hlifts (x,y) =
      (∑ i, x i • lifts i) + ∑ i, y i • (bl i : K) := by
  change Fintype.linearCombination ℤ lifts x +
    Fintype.linearCombination ℤ (fun i => (bl i : K)) y = _
  rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply]

theorem squareZero_block [Module.Free ℤ K] [Module.Finite ℤ K]
    (D : Module.End ℤ K) (hD : D*D = 0) (hexact : LinearMap.ker D = LinearMap.range D)
    {r : ℕ} (bq : Module.Basis (Fin r) ℤ (K ⧸ LinearMap.range D))
    (bl : Module.Basis (Fin r) ℤ (LinearMap.range D))
    (lifts : Fin r → K) (hlifts : ∀ i, (LinearMap.range D).mkQ (lifts i) = bq i) :
    let B := LinearMap.toMatrix bq bl (squareZeroDesc D hD)
    let e := squareZeroBlockEquiv D hD hexact bq bl lifts hlifts
    IsUnit B.det ∧ (∀ x y, e.symm (D (e (x,y))) = (0,B.mulVec x)) ∧
      (∀ x y, e.symm ((1+D) (e (x,y))) = (x,B.mulVec x+y)) := by
  intro B e
  have hcol : ∀ j, D (lifts j) = ∑ i, B i j • (bl i : K) := by
    intro j
    have : D (lifts j) = (squareZeroDesc D hD (bq j) : K) := by
      rw [← hlifts, squareZeroDesc_mk]
    have h2 := congrArg Subtype.val (bl.sum_repr (squareZeroDesc D hD (bq j)))
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    rw [this, ← h2]
    simp [B, LinearMap.toMatrix_apply]
  have hbl0 : ∀ i, D (bl i : K) = 0 := fun i => by
    obtain ⟨z, hz⟩ := (bl i).2
    rw [← hz, squareZero_apply_apply D hD]
  have hD' : ∀ x y, D (e (x, y)) = e (0, B.mulVec x) := by
    intro x y
    simp only [e, squareZeroBlockEquiv_apply, map_add, map_sum, map_zsmul, hcol, hbl0,
      smul_zero, Finset.sum_const_zero, add_zero, Pi.zero_apply, zero_smul, zero_add,
      Finset.smul_sum, smul_smul, Matrix.mulVec, dotProduct, Finset.sum_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  refine ⟨?_, fun x y => ?_, fun x y => ?_⟩
  · let E := squareZeroEquiv D hD hexact
    apply Matrix.isUnit_det_of_left_inverse (B := LinearMap.toMatrix bl bq E.symm.toLinearMap)
    rw [← LinearMap.toMatrix_comp, show squareZeroDesc D hD = E.toLinearMap from rfl,
      LinearEquiv.symm_comp, LinearMap.toMatrix_id]
  · rw [LinearEquiv.symm_apply_eq, hD']
  · rw [LinearEquiv.symm_apply_eq, LinearMap.add_apply, Module.End.one_apply, hD', ← map_add]
    congr 1
    ext i <;> simp [add_comm]

/-- The square-zero endomorphism `(x, y) ↦ (0, 2x)` of `ℤ²`. -/
def doubledSquareZero : Module.End ℤ (ℤ × ℤ) where
  toFun x := (0,2*x.1)
  map_add' x y := by ext <;> simp; ring
  map_smul' n x := by ext <;> simp; ring

theorem doubledSquareZero_counterexample :
    doubledSquareZero*doubledSquareZero = 0 ∧
    Module.finrank ℤ (LinearMap.range doubledSquareZero) = 1 ∧
    ¬ Saturated (LinearMap.range doubledSquareZero) ∧
    Nonempty ((LinearMap.ker doubledSquareZero ⧸
      (LinearMap.range doubledSquareZero).comap (LinearMap.ker doubledSquareZero).subtype) ≃+ ZMod 2) := by
  have happ : ∀ x : ℤ × ℤ, doubledSquareZero x = (0, 2 * x.1) := fun _ => rfl
  have hrange : ∀ z : ℤ × ℤ, z ∈ LinearMap.range doubledSquareZero ↔ z.1 = 0 ∧ 2 ∣ z.2 := by
    intro z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨rfl, ⟨x.1, rfl⟩⟩
    · rintro ⟨h1, ⟨c, hc⟩⟩
      exact ⟨(c, 0), by rw [happ]; ext <;> simp [h1, hc]⟩
  have hker : ∀ z : ℤ × ℤ, z ∈ LinearMap.ker doubledSquareZero ↔ z.1 = 0 := by
    intro z
    rw [LinearMap.mem_ker, happ]
    constructor
    · intro h
      have := congrArg Prod.snd h
      simp at this
      exact this
    · intro h
      simp [h]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x <;> simp [happ]
  · let f : ℤ →ₗ[ℤ] LinearMap.range doubledSquareZero :=
      LinearMap.codRestrict _ (doubledSquareZero.comp (LinearMap.inl ℤ ℤ ℤ))
        (fun n => ⟨(n, 0), rfl⟩)
    have hf : Function.Bijective f := by
      constructor
      · intro a b h
        have := congrArg (fun z : LinearMap.range doubledSquareZero => (z : ℤ × ℤ).2) h
        change 2 * a = 2 * b at this
        omega
      · rintro ⟨_, ⟨x, rfl⟩⟩
        refine ⟨x.1, Subtype.ext ?_⟩
        change doubledSquareZero (x.1, 0) = doubledSquareZero x
        rw [happ, happ]
    rw [← (LinearEquiv.ofBijective f hf).finrank_eq, Module.finrank_self]
  · intro h
    have h2 := h 2 (by norm_num) (0, 1) ((hrange _).2 ⟨rfl, ⟨1, by simp⟩⟩)
    obtain ⟨-, ⟨c, hc⟩⟩ := (hrange _).1 h2
    omega
  · let f : LinearMap.ker doubledSquareZero →ₗ[ℤ] ZMod 2 :=
      (Int.castAddHom (ZMod 2)).toIntLinearMap.comp
        ((LinearMap.snd ℤ ℤ ℤ).comp (LinearMap.ker doubledSquareZero).subtype)
    have hf : Function.Surjective f := by
      intro z
      refine ⟨⟨(0, (z.val : ℤ)), (hker _).2 rfl⟩, ?_⟩
      simp [f]
    have hkerf : LinearMap.ker f =
        (LinearMap.range doubledSquareZero).comap (LinearMap.ker doubledSquareZero).subtype := by
      ext ⟨z, hz⟩
      rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply, hrange]
      have hz1 := (hker z).1 hz
      simp [f, hz1, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨((Submodule.quotEquivOfEq _ _ hkerf.symm).trans
      (f.quotKerEquivOfSurjective hf)).toAddEquiv⟩

end MarkedLatticeExtension

open scoped TensorProduct

open CategoryTheory

namespace MarkedLatticeExtension

universe u v w

variable {G K L I : Type u} [Group G] [AddCommGroup K] [AddCommGroup L]

variable {R : Type v} [CommRing R] {M M' : Type u}
    [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M']

/-- The character induced on `K / im D` by a character killing `im D`. -/
def squareZeroCharacter (D : Module.End ℤ K) (gamma : K →ₗ[ℤ] ℤ)
    (h : gamma.comp D = 0) : (K ⧸ LinearMap.range D) →ₗ[ℤ] ℤ :=
  (LinearMap.range D).liftQ gamma (by
    rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, h, LinearMap.zero_apply])

/-- The inclusion `ker γ / im D → K / im D`. -/
def squareZeroCharacterInclusion (D : Module.End ℤ K) (gamma : K →ₗ[ℤ] ℤ)
    (h : gamma.comp D = 0) :
    (LinearMap.ker gamma ⧸ (LinearMap.range D).comap (LinearMap.ker gamma).subtype) →ₗ[ℤ]
      (K ⧸ LinearMap.range D) :=
  Submodule.mapQ _ _ (LinearMap.ker gamma).subtype le_rfl

theorem squareZero_character_exact (D : Module.End ℤ K) (hD : D*D = 0)
    (gamma : K →ₗ[ℤ] ℤ) (hgamma : Function.Surjective gamma) (h : gamma.comp D = 0) :
    LinearMap.range D ≤ LinearMap.ker gamma ∧
    Function.Injective (squareZeroCharacterInclusion D gamma h) ∧
    LinearMap.range (squareZeroCharacterInclusion D gamma h) = LinearMap.ker (squareZeroCharacter D gamma h) ∧
    Function.Surjective (squareZeroCharacter D gamma h) ∧
    (∀ x, squareZeroCharacter D gamma h ((LinearMap.range D).mkQ x) = gamma x) := by
  refine ⟨?_, ?_, ?_, ?_, fun x => rfl⟩
  · rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, h, LinearMap.zero_apply]
  · rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
    change (LinearMap.range D).mkQ (x : K) = 0 at hq
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hq
  · ext q
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
    rw [LinearMap.mem_ker]
    constructor
    · rintro ⟨p, hp⟩
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ p
      rw [← hp]
      exact y.2
    · intro hx
      exact ⟨Submodule.mkQ _ ⟨x, hx⟩, rfl⟩
  · intro n
    obtain ⟨x, hx⟩ := hgamma n
    exact ⟨(LinearMap.range D).mkQ x, hx⟩

theorem squareZeroCharacterInclusion_mk (D : Module.End ℤ K) (gamma : K →ₗ[ℤ] ℤ)
    (h : gamma.comp D = 0) (x : LinearMap.ker gamma) :
    squareZeroCharacterInclusion D gamma h
      (((LinearMap.range D).comap (LinearMap.ker gamma).subtype).mkQ x) =
        (LinearMap.range D).mkQ x := rfl

theorem squareZero_character_equivariant (D : Module.End ℤ K)
    (gamma : K →ₗ[ℤ] ℤ) (h : gamma.comp D = 0) (A : G →* Aut K)
    (hinv : ∀ g k, gamma (A g k) = gamma k)
    (hstable : ∀ g k, k ∈ LinearMap.range D → A g k ∈ LinearMap.range D)
    (g : G) (x : K ⧸ LinearMap.range D) :
    squareZeroCharacter D gamma h (quotientModuleAction A (LinearMap.range D) hstable g x) =
      squareZeroCharacter D gamma h x := by
  obtain ⟨k, rfl⟩ := Submodule.mkQ_surjective _ x
  rw [quotientModuleAction_mk]
  exact hinv g k

end MarkedLatticeExtension
