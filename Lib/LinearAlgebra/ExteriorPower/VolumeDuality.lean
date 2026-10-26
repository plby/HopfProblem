/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module

public import Lib.LinearAlgebra.ExteriorPower.ExteriorProductCoordinates
public import Mathlib.LinearAlgebra.ExteriorPower.Pairing
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Determinant

/-!
# Exterior duality with a volume

Let `M` be a module over a commutative ring and `ω` a basis of `⋀^(n+2) M`. Every
`q ∈ ⋀^n M` defines the alternating form `Q_{q,ω}(x, y) ω = x ∧ y ∧ q` (`exteriorForm`,
`exteriorForm_spec`); when `M` is free of rank `n + 2`, `q ↦ Q_{q,ω}` is an isomorphism onto the
alternating forms (`exteriorFormEquiv`). The form is natural for isomorphisms carrying the volumes
into each other and scales by the determinant under automorphisms (`exteriorForm_naturality`,
`exteriorForm_determinant`). In rank four, `Q` has the complementary matrix `C(q)` of the
coordinates of `q`, `q ∧ q = 2 p_q ω` and `det Q = p_q²` (`exteriorForm_coordinates_four`). The
bivector read in the dual basis is the alternating matrix `S(q)`, and
`C(q) S(q) = S(q) C(q) = -p_q I` (`complementaryMatrix_mul_bivectorMatrix`); hence `S(q)` is
invariant under every integral automorphism preserving `C(q)` when `p_q ≠ 0`, and
`-c C(q)⁻¹ = (c / p_q) S(q)` (`bivectorMatrix_invariant`, `bivectorMatrix_scaled_inverse`). Signs
of `q` and `ω` act as expected (`exteriorForm_signs`). In any rank, an integral scaled inverse
`-c Q⁻¹` of an integral alternating matrix is alternating and contragrediently invariant
(`scaledInverse_alternating`, `scaledInverseDualForm_contragredient`).
-/

@[expose] public noncomputable section

namespace MarkedLatticeExtension

universe u v w

variable {G K L I : Type u} [Group G] [AddCommGroup K] [AddCommGroup L]

variable {R : Type v} [CommRing R] {M M' : Type u}
    [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M']

theorem exteriorPower_mul_mem {p q : ℕ} (x : ⋀[R]^p M) (y : ⋀[R]^q M) :
    x.1 * y.1 ∈ ⋀[R]^(q + p) M := by
  have := SetLike.GradedMul.mul_mem x.2 y.2
  rwa [Nat.add_comm] at this

/-- The product `⋀² M × ⋀ⁿ M → ⋀^(n+2) M`. -/
def topMul (n : ℕ) : (⋀[R]^2 M) →ₗ[R] (⋀[R]^n M) →ₗ[R] (⋀[R]^(n+2) M) :=
  LinearMap.mk₂ R (fun w q => ⟨w.1 * q.1, exteriorPower_mul_mem w q⟩)
    (fun x y z => Subtype.ext (add_mul x.1 y.1 z.1))
    (fun c x y => Subtype.ext (Algebra.smul_mul_assoc c x.1 y.1))
    (fun x y z => Subtype.ext (mul_add x.1 y.1 z.1))
    (fun c x y => Subtype.ext (Algebra.mul_smul_comm c x.1 y.1))

theorem coe_topMul (n : ℕ) (w : ⋀[R]^2 M) (q : ⋀[R]^n M) :
    (topMul n w q : ExteriorAlgebra R M) = w.1 * q.1 := rfl

theorem coe_ιMulti_two (x y : M) :
    (exteriorPower.ιMulti R 2 ![x, y] : ExteriorAlgebra R M) =
      ExteriorAlgebra.ι R x * ExteriorAlgebra.ι R y := by
  simp [ExteriorAlgebra.ιMulti_apply]

theorem basis_fin_one_smul {N : Type*} [AddCommGroup N] [Module R N]
    (omega : Module.Basis (Fin 1) R N) (z : N) : omega.coord 0 z • omega 0 = z := by
  have := omega.sum_repr z
  rwa [Fin.sum_univ_one] at this

theorem basis_fin_one_coord_smul {N : Type*} [AddCommGroup N] [Module R N]
    (omega : Module.Basis (Fin 1) R N) (r : R) : omega.coord 0 (r • omega 0) = r := by
  simp

/-- The alternating form `Q_{q,ω}` with `Q_{q,ω}(x, y) ω = x ∧ y ∧ q`. -/
def exteriorForm (n : ℕ) (omega : Module.Basis (Fin 1) R (⋀[R]^(n+2) M)) :
    (⋀[R]^n M) →ₗ[R] (M [⋀^Fin 2]→ₗ[R] R) :=
  exteriorPower.alternatingMapLinearEquiv.symm.toLinearMap ∘ₗ
    ((topMul n).flip.compr₂ (omega.coord 0))

theorem exteriorForm_apply (n : ℕ)
    (omega : Module.Basis (Fin 1) R (⋀[R]^(n+2) M)) (q : ⋀[R]^n M) (x y : M) :
    exteriorForm n omega q ![x,y] =
      omega.coord 0 (topMul n (exteriorPower.ιMulti R 2 ![x, y]) q) := by
  simp [exteriorForm]

theorem exteriorForm_spec (n : ℕ) (omega : Module.Basis (Fin 1) R (⋀[R]^(n+2) M))
    (q : ⋀[R]^n M) (x y : M) :
    exteriorForm n omega q ![x,y] • (omega 0 : ExteriorAlgebra R M) =
      ExteriorAlgebra.ι R x * ExteriorAlgebra.ι R y * (q : ExteriorAlgebra R M) := by
  rw [exteriorForm_apply, ← Submodule.coe_smul, basis_fin_one_smul, coe_topMul, coe_ιMulti_two]

theorem exteriorForm_unique (n : ℕ) (omega : Module.Basis (Fin 1) R (⋀[R]^(n+2) M))
    (q : ⋀[R]^n M) (Q : M [⋀^Fin 2]→ₗ[R] R)
    (hQ : ∀ x y, Q ![x,y] • (omega 0 : ExteriorAlgebra R M) =
      ExteriorAlgebra.ι R x * ExteriorAlgebra.ι R y * (q : ExteriorAlgebra R M)) :
    Q = exteriorForm n omega q := by
  ext v
  have hv : v = ![v 0, v 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hv]
  have h := (hQ (v 0) (v 1)).trans (exteriorForm_spec n omega q (v 0) (v 1)).symm
  rw [← Submodule.coe_smul, ← Submodule.coe_smul] at h
  have h2 := congrArg (omega.coord 0) (Subtype.ext h)
  rwa [basis_fin_one_coord_smul, basis_fin_one_coord_smul] at h2

theorem exteriorForm_alternating (n : ℕ) (omega : Module.Basis (Fin 1) R (⋀[R]^(n+2) M))
    (q : ⋀[R]^n M) (x y : M) :
    exteriorForm n omega q ![x,x] = 0 ∧
    exteriorForm n omega q ![y,x] = -exteriorForm n omega q ![x,y] := by
  constructor
  · exact (exteriorForm n omega q).map_eq_zero_of_eq ![x,x] (i := 0) (j := 1) rfl (by decide)
  · have h := (exteriorForm n omega q).map_swap ![x,y] (i := 0) (j := 1) (by decide)
    have e : (![x,y] ∘ Equiv.swap (0 : Fin 2) 1) = ![y,x] := by
      funext i
      fin_cases i <;> rfl
    rwa [e] at h

/-- The determinant of a basis as a linear form on the top exterior power. -/
def volumeFunctional {d : ℕ} (b : Module.Basis (Fin d) R M) : ⋀[R]^d M →ₗ[R] R :=
  exteriorPower.alternatingMapLinearEquiv b.det

theorem volumeFunctional_ιMulti {d : ℕ} (b : Module.Basis (Fin d) R M) (v : Fin d → M) :
    volumeFunctional b (exteriorPower.ιMulti R d v) = b.det v :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _

/-- The unique `d`-element subset of `Fin d`. -/
def topIndex (d : ℕ) : Set.powersetCard (Fin d) d :=
  ⟨Finset.univ, Set.powersetCard.mem_iff.2 (by simp)⟩

theorem topIndex_unique {d : ℕ} (s : Set.powersetCard (Fin d) d) : s = topIndex d :=
  Subtype.ext (Finset.eq_univ_of_card _ (by simp [Set.powersetCard.mem_iff.1 s.2]))

theorem eq_smul_topVector {d : ℕ} (b : Module.Basis (Fin d) R M) (z : ⋀[R]^d M) :
    z = (b.exteriorPower d).repr z (topIndex d) • b.exteriorPower d (topIndex d) := by
  conv_lhs => rw [← (b.exteriorPower d).sum_repr z]
  rw [Finset.sum_eq_single (topIndex d)]
  · intro s _ hs
    exact absurd (topIndex_unique s) hs
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem volume_repr {d : ℕ} (b : Module.Basis (Fin d) R M) (z : ⋀[R]^d M) :
    volumeFunctional b z • exteriorPower.ιMulti R d b = z := by
  set c := fun z => (b.exteriorPower d).repr z (topIndex d)
  set t := b.exteriorPower d (topIndex d)
  have hz := eq_smul_topVector b z
  have hb := eq_smul_topVector b (exteriorPower.ιMulti R d b)
  have h1 : c (exteriorPower.ιMulti R d b) * volumeFunctional b t = 1 := by
    have := congrArg (volumeFunctional b) hb
    rw [map_smul, volumeFunctional_ιMulti, Module.Basis.det_self, smul_eq_mul] at this
    exact this.symm
  conv_rhs => rw [hz]
  conv_lhs => rw [hz, hb]
  rw [map_smul, smul_smul, smul_eq_mul, mul_assoc, mul_comm (volumeFunctional b t), h1, mul_one]

/-- The top exterior power is free of rank one, identified with `R` by the determinant. -/
def volumeEquiv {d : ℕ} (b : Module.Basis (Fin d) R M) : ⋀[R]^d M ≃ₗ[R] R :=
  LinearEquiv.ofLinearMap (volumeFunctional b)
    (LinearMap.toSpanSingleton R _ (exteriorPower.ιMulti R d b))
    (LinearMap.ext fun r => by
      simp [volumeFunctional_ιMulti, Module.Basis.det_self])
    (LinearMap.ext fun z => volume_repr b z)

theorem map_top_eq_det_smul {d : ℕ} (b : Module.Basis (Fin d) R M) (F : M →ₗ[R] M)
    (z : ⋀[R]^d M) : exteriorPower.map d F z = LinearMap.det F • z := by
  have hφ : (volumeFunctional b).comp (exteriorPower.map d F) =
      LinearMap.det F • volumeFunctional b := by
    apply LinearMap.ext_on_range (exteriorPower.ιMulti_span R d (M := M))
    intro v
    simp only [LinearMap.comp_apply, exteriorPower.map_apply_ιMulti, volumeFunctional_ιMulti,
      LinearMap.smul_apply, smul_eq_mul]
    exact Module.Basis.det_comp b F v
  rw [← volume_repr b (exteriorPower.map d F z), ← LinearMap.comp_apply, hφ,
    LinearMap.smul_apply, smul_eq_mul, mul_smul, volume_repr]

theorem coe_exteriorPower_map {N : Type*} [AddCommGroup N] [Module R N] (k : ℕ)
    (F : M →ₗ[R] N) (z : ⋀[R]^k M) :
    (exteriorPower.map k F z : ExteriorAlgebra R N) = ExteriorAlgebra.map F (z : ExteriorAlgebra R M) := by
  have h : (⋀[R]^k N).subtype.comp (exteriorPower.map k F) =
      (ExteriorAlgebra.map F).toLinearMap.comp (⋀[R]^k M).subtype := by
    apply LinearMap.ext_on_range (exteriorPower.ιMulti_span R k (M := M))
    intro v
    simp [ExteriorAlgebra.map_apply_ιMulti]
  exact LinearMap.congr_fun h z

/-- The pairing `⋀ⁿ M → (⋀² M)^*`, `q ↦ (w ↦ ω-coordinate of w ∧ q)`. -/
def volumePairing (n : ℕ) (omega : Module.Basis (Fin 1) R (⋀[R]^(n+2) M)) :
    (⋀[R]^n M) →ₗ[R] (⋀[R]^2 M →ₗ[R] R) :=
  (topMul n).flip.compr₂ (omega.coord 0)

theorem exteriorForm_eq_pairing (n : ℕ)
    (omega : Module.Basis (Fin 1) R (⋀[R]^(n+2) M)) :
    exteriorForm n omega =
      exteriorPower.alternatingMapLinearEquiv.symm.toLinearMap ∘ₗ volumePairing n omega := rfl

/-- The complementary `n`-subset of a pair in `Fin (n+2)`. -/
def pairCompl (n : ℕ) : Set.powersetCard (Fin (n+2)) 2 ≃ Set.powersetCard (Fin (n+2)) n :=
  Set.powersetCard.compl (by simp)

theorem pairCompl_disjoint (n : ℕ) (T : Set.powersetCard (Fin (n+2)) 2) :
    Disjoint T.val (pairCompl n T).val := by
  rw [Finset.disjoint_left]
  intro a ha hb
  exact (Set.powersetCard.mem_compl.1 hb) ha

/-- The sign of the shuffle of a pair and its complement. -/
def pairSign (n : ℕ) (T : Set.powersetCard (Fin (n+2)) 2) : ℤˣ :=
  (Set.powersetCard.permOfDisjoint (pairCompl_disjoint n T)).sign

theorem eq_pairCompl_of_disjoint (n : ℕ) (T : Set.powersetCard (Fin (n+2)) 2)
    (S : Set.powersetCard (Fin (n+2)) n) (h : Disjoint T.val S.val) : S = pairCompl n T := by
  apply Subtype.ext
  change S.val = (T.val)ᶜ
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    rw [Finset.mem_compl]
    exact fun hT => Finset.disjoint_left.1 h hT ha
  · rw [Finset.card_compl, Set.powersetCard.mem_iff.1 T.2, Set.powersetCard.mem_iff.1 S.2]
    simp

theorem topMul_basis_of_ne (n : ℕ) (b : Module.Basis (Fin (n+2)) R M)
    (T : Set.powersetCard (Fin (n+2)) 2) (S : Set.powersetCard (Fin (n+2)) n)
    (h : S ≠ pairCompl n T) : topMul n (b.exteriorPower 2 T) (b.exteriorPower n S) = 0 := by
  apply Subtype.ext
  rw [coe_topMul, ← ExteriorAlgebra.basis_eq_coe_basis, ← ExteriorAlgebra.basis_eq_coe_basis]
  exact ExteriorAlgebra.basis_mul_of_not_disjoint b T S fun hd => h (eq_pairCompl_of_disjoint n T S hd)

theorem topMul_basis_compl (n : ℕ) (b : Module.Basis (Fin (n+2)) R M)
    (T : Set.powersetCard (Fin (n+2)) 2) :
    topMul n (b.exteriorPower 2 T) (b.exteriorPower n (pairCompl n T)) =
      pairSign n T • b.exteriorPower (n+2) (topIndex (n+2)) := by
  apply Subtype.ext
  rw [coe_topMul, ← ExteriorAlgebra.basis_eq_coe_basis, ← ExteriorAlgebra.basis_eq_coe_basis,
    ExteriorAlgebra.basis_mul_of_disjoint b T (pairCompl n T) (pairCompl_disjoint n T),
    Submodule.coe_smul_of_tower, ← ExteriorAlgebra.basis_eq_coe_basis]
  congr 2
  apply Finset.eq_univ_of_card
  rw [Set.powersetCard.coe_disjUnion, Finset.card_disjUnion, Set.powersetCard.mem_iff.1 T.2,
    Set.powersetCard.mem_iff.1 (pairCompl n T).2]
  simp
  omega

theorem volumePairing_basis (n : ℕ) (b : Module.Basis (Fin (n+2)) R M)
    (omega : Module.Basis (Fin 1) R (⋀[R]^(n+2) M)) (q : ⋀[R]^n M)
    (T : Set.powersetCard (Fin (n+2)) 2) :
    volumePairing n omega q (b.exteriorPower 2 T) =
      (b.exteriorPower n).repr q (pairCompl n T) *
        (pairSign n T • omega.coord 0 (b.exteriorPower (n+2) (topIndex (n+2)))) := by
  have hsum : volumePairing n omega q (b.exteriorPower 2 T) =
      ∑ S, (b.exteriorPower n).repr q S •
        omega.coord 0 (topMul n (b.exteriorPower 2 T) (b.exteriorPower n S)) := by
    conv_lhs => rw [← (b.exteriorPower n).sum_repr q]
    rw [map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun S _ => by rw [map_smul, LinearMap.smul_apply]; rfl
  rw [hsum, Finset.sum_eq_single (pairCompl n T)]
  · rw [topMul_basis_compl, Units.smul_def, map_zsmul, Units.smul_def, smul_eq_mul]
  · intro S _ hS
    rw [topMul_basis_of_ne n b T S hS, map_zero, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem isUnit_coord_top (n : ℕ) (b : Module.Basis (Fin (n+2)) R M)
    (omega : Module.Basis (Fin 1) R (⋀[R]^(n+2) M)) :
    IsUnit (omega.coord 0 (b.exteriorPower (n+2) (topIndex (n+2)))) := by
  have h := eq_smul_topVector b (omega 0)
  have h2 := congrArg (omega.coord 0) h
  rw [map_smul, smul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same] at h2
  exact IsUnit.of_mul_eq_one ((b.exteriorPower (n+2)).repr (omega 0) (topIndex (n+2)))
    (by rw [mul_comm]; exact h2.symm)

theorem volumePairing_bijective (n : ℕ) (b : Module.Basis (Fin (n+2)) R M)
    (omega : Module.Basis (Fin 1) R (⋀[R]^(n+2) M)) :
    Function.Bijective (volumePairing n omega) := by
  set κ := omega.coord 0 (b.exteriorPower (n+2) (topIndex (n+2)))
  have hu : ∀ T, IsUnit (pairSign n T • κ) := fun T => by
    rcases Int.units_eq_one_or (pairSign n T) with h | h
    · rw [h, one_smul]
      exact isUnit_coord_top n b omega
    · rw [h, Units.neg_smul, one_smul, IsUnit.neg_iff]
      exact isUnit_coord_top n b omega
  constructor
  · rw [injective_iff_map_eq_zero]
    intro q hq
    apply (b.exteriorPower n).repr.injective
    ext S
    have h := volumePairing_basis n b omega q ((pairCompl n).symm S)
    rw [hq, LinearMap.zero_apply, Equiv.apply_symm_apply] at h
    rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
    exact ((hu _).mul_left_eq_zero).1 h.symm
  · intro ψ
    let c : Set.powersetCard (Fin (n+2)) n → R := fun S =>
      ((hu ((pairCompl n).symm S)).unit⁻¹ : Rˣ) * ψ (b.exteriorPower 2 ((pairCompl n).symm S))
    refine ⟨∑ S, c S • b.exteriorPower n S, ?_⟩
    apply (b.exteriorPower 2).ext
    intro T
    rw [volumePairing_basis, Module.Basis.repr_sum_self]
    simp only [c, Equiv.symm_apply_apply]
    rw [mul_comm, ← mul_assoc, IsUnit.mul_val_inv, one_mul]

/-- Perfect exterior duality: `q ↦ Q_{q,ω}` is an isomorphism onto the alternating forms. -/
def exteriorFormEquiv (n : ℕ) (b : Module.Basis (Fin (n+2)) R M)
    (omega : Module.Basis (Fin 1) R (⋀[R]^(n+2) M)) :
    (⋀[R]^n M) ≃ₗ[R] (M [⋀^Fin 2]→ₗ[R] R) :=
  LinearEquiv.ofBijective (exteriorForm n omega) (by
    rw [exteriorForm_eq_pairing, LinearMap.coe_comp]
    exact exteriorPower.alternatingMapLinearEquiv.symm.bijective.comp
      (volumePairing_bijective n b omega))

theorem exteriorFormEquiv_toLinearMap (n : ℕ) (b : Module.Basis (Fin (n+2)) R M)
    (omega : Module.Basis (Fin 1) R (⋀[R]^(n+2) M)) :
    (exteriorFormEquiv n b omega).toLinearMap = exteriorForm n omega := rfl

theorem exteriorAlgebra_map_ι_ι_mul (F : M →ₗ[R] M') (x y : M) (n : ℕ) (q : ⋀[R]^n M) :
    ExteriorAlgebra.map F (ExteriorAlgebra.ι R x * ExteriorAlgebra.ι R y * (q : ExteriorAlgebra R M)) =
      ExteriorAlgebra.ι R (F x) * ExteriorAlgebra.ι R (F y) *
        (exteriorPower.map n F q : ExteriorAlgebra R M') := by
  rw [map_mul, map_mul, ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι,
    coe_exteriorPower_map]

theorem exteriorForm_naturality (n : ℕ)
    (omega : Module.Basis (Fin 1) R (⋀[R]^(n+2) M))
    (omega' : Module.Basis (Fin 1) R (⋀[R]^(n+2) M')) (F : M ≃ₗ[R] M')
    (hvol : exteriorPower.map (n+2) F.toLinearMap (omega 0) = omega' 0)
    (q : ⋀[R]^n M) (x y : M) :
    exteriorForm n omega' (exteriorPower.map n F.toLinearMap q) ![F x,F y] =
      exteriorForm n omega q ![x,y] := by
  have h1 := exteriorForm_spec n omega' (exteriorPower.map n F.toLinearMap q) (F x) (F y)
  have h2 := congrArg (ExteriorAlgebra.map F.toLinearMap) (exteriorForm_spec n omega q x y)
  rw [exteriorAlgebra_map_ι_ι_mul, map_smul, ← coe_exteriorPower_map, hvol] at h2
  have h := h1.trans h2.symm
  rw [← Submodule.coe_smul, ← Submodule.coe_smul] at h
  have h3 := congrArg (omega'.coord 0) (Subtype.ext h)
  rwa [basis_fin_one_coord_smul, basis_fin_one_coord_smul] at h3

theorem exteriorForm_determinant (n : ℕ) (b : Module.Basis (Fin (n+2)) R M)
    (omega : Module.Basis (Fin 1) R (⋀[R]^(n+2) M)) (F : M ≃ₗ[R] M)
    (q : ⋀[R]^n M) (x y : M) :
    exteriorForm n omega (exteriorPower.map n F.toLinearMap q) ![F x,F y] =
      F.toLinearMap.det * exteriorForm n omega q ![x,y] := by
  have h1 := exteriorForm_spec n omega (exteriorPower.map n F.toLinearMap q) (F x) (F y)
  have h2 := congrArg (ExteriorAlgebra.map F.toLinearMap) (exteriorForm_spec n omega q x y)
  rw [exteriorAlgebra_map_ι_ι_mul, map_smul, ← coe_exteriorPower_map,
    map_top_eq_det_smul b, Submodule.coe_smul, smul_smul] at h2
  have h := h1.trans h2.symm
  rw [← Submodule.coe_smul, ← Submodule.coe_smul] at h
  have h3 := congrArg (omega.coord 0) (Subtype.ext h)
  rwa [basis_fin_one_coord_smul, basis_fin_one_coord_smul, mul_comm] at h3

theorem exteriorForm_invariant_iff (n : ℕ) (b : Module.Basis (Fin (n+2)) R M)
    (omega : Module.Basis (Fin 1) R (⋀[R]^(n+2) M)) (F : M ≃ₗ[R] M)
    (hdet : F.toLinearMap.det = 1) (q : ⋀[R]^n M) :
    (∀ x y, exteriorForm n omega q ![F x,F y] = exteriorForm n omega q ![x,y]) ↔
      exteriorPower.map n F.toLinearMap q = q := by
  constructor
  · intro h
    apply (exteriorFormEquiv n b omega).injective
    change exteriorForm n omega _ = exteriorForm n omega q
    ext v
    have hv : v = ![F (F.symm (v 0)), F (F.symm (v 1))] := by
      funext i
      fin_cases i <;> simp
    rw [hv, exteriorForm_determinant n b omega F, hdet, one_mul, h]
  · intro h x y
    conv_lhs => rw [← h]
    rw [exteriorForm_determinant n b omega F, hdet, one_mul]

/-- The volume `e₁ ∧ e₂ ∧ e₃ ∧ e₄` of a basis as a basis of the top exterior power. -/
def volumeBasisFour (b : Module.Basis (Fin 4) R M) : Module.Basis (Fin 1) R (⋀[R]^4 M) :=
  (Module.Basis.singleton (Fin 1) R).map (volumeEquiv b).symm

theorem volumeBasisFour_value (b : Module.Basis (Fin 4) R M) :
    volumeBasisFour b 0 = exteriorPower.ιMulti R 4 b := by
  simp [volumeBasisFour, volumeEquiv]

theorem volumeBasisFour_coord (b : Module.Basis (Fin 4) R M) (z : ⋀[R]^4 M) :
    (volumeBasisFour b).coord 0 z = volumeFunctional b z := by
  simp [volumeBasisFour, volumeEquiv]

/-- The bivector `∑_{i<j} q_{ij} e_i ∧ e_j` in the coordinates `(q₁₂, q₁₃, q₁₄, q₂₃, q₂₄, q₃₄)`. -/
def bivectorFour (b : Module.Basis (Fin 4) R M) (q : Fin 6 → R) : ⋀[R]^2 M :=
  q 0 • exteriorPower.ιMulti R 2 ![b 0,b 1] +
  q 1 • exteriorPower.ιMulti R 2 ![b 0,b 2] +
  q 2 • exteriorPower.ιMulti R 2 ![b 0,b 3] +
  q 3 • exteriorPower.ιMulti R 2 ![b 1,b 2] +
  q 4 • exteriorPower.ιMulti R 2 ![b 1,b 3] +
  q 5 • exteriorPower.ιMulti R 2 ![b 2,b 3]

/-- The alternating matrix of the complementary coordinates of a bivector. -/
def complementaryMatrix (q : Fin 6 → R) : Matrix (Fin 4) (Fin 4) R :=
  !![0,q 5,-q 4,q 3; -q 5,0,q 2,-q 1; q 4,-q 2,0,q 0; -q 3,q 1,-q 0,0]

/-- The Pfaffian `q₁₂ q₃₄ - q₁₃ q₂₄ + q₁₄ q₂₃`. -/
def pfaffianFour (q : Fin 6 → R) : R := q 0*q 5 - q 1*q 4 + q 2*q 3

theorem det_fin_four (A : Matrix (Fin 4) (Fin 4) R) :
    A.det =
      A 0 0 * (A 1 1 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) - A 1 2 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) +
        A 1 3 * (A 2 1 * A 3 2 - A 2 2 * A 3 1)) -
      A 0 1 * (A 1 0 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) - A 1 2 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) +
        A 1 3 * (A 2 0 * A 3 2 - A 2 2 * A 3 0)) +
      A 0 2 * (A 1 0 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) - A 1 1 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) +
        A 1 3 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) -
      A 0 3 * (A 1 0 * (A 2 1 * A 3 2 - A 2 2 * A 3 1) - A 1 1 * (A 2 0 * A 3 2 - A 2 2 * A 3 0) +
        A 1 2 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove]
  ring

theorem det_basis_four (b : Module.Basis (Fin 4) R M) (i j k l : Fin 4) :
    b.det ![b i, b j, b k, b l] =
      (Matrix.of fun r s : Fin 4 => if ![i, j, k, l] s = r then (1 : R) else 0).det := by
  rw [Module.Basis.det_apply]
  congr 1
  ext r s
  fin_cases s <;> simp [Module.Basis.toMatrix_apply, Finsupp.single_apply] <;> congr

theorem topMul_ιMulti_two (x y z w : M) :
    topMul 2 (exteriorPower.ιMulti R 2 ![x, y]) (exteriorPower.ιMulti R 2 ![z, w]) =
      exteriorPower.ιMulti R 4 ![x, y, z, w] := by
  apply Subtype.ext
  rw [coe_topMul, coe_ιMulti_two, coe_ιMulti_two]
  simp [ExteriorAlgebra.ιMulti_apply, mul_assoc]

theorem exteriorForm_coordinates_four (b : Module.Basis (Fin 4) R M) (q : Fin 6 → R) :
    (∀ i j, exteriorForm 2 (volumeBasisFour b) (bivectorFour b q) ![b i,b j] =
      complementaryMatrix q i j) ∧
    exteriorPower.wedge R 2 2 (bivectorFour b q) (bivectorFour b q) =
      (2*pfaffianFour q) • volumeBasisFour b 0 ∧
    (complementaryMatrix q).det = pfaffianFour q ^ 2 := by
  refine ⟨fun i j => ?_, ?_, ?_⟩
  · rw [exteriorForm_apply, volumeBasisFour_coord, bivectorFour]
    simp only [map_add, map_smul, topMul_ιMulti_two, volumeFunctional_ιMulti, det_basis_four,
      smul_eq_mul]
    fin_cases i <;> fin_cases j <;>
      simp [det_fin_four, complementaryMatrix]
  · apply (volumeEquiv b).injective
    change volumeFunctional b _ = volumeFunctional b _
    rw [volumeBasisFour_value, map_smul, volumeFunctional_ιMulti, Module.Basis.det_self, bivectorFour]
    rw [show exteriorPower.wedge R 2 2 = topMul (R := R) (M := M) 2 from rfl]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, topMul_ιMulti_two,
      volumeFunctional_ιMulti, det_basis_four, smul_eq_mul]
    simp [det_fin_four, pfaffianFour]
    ring
  · rw [det_fin_four]
    simp [complementaryMatrix, pfaffianFour]
    ring

theorem two_block_determinant (a b : ℤ) :
    (complementaryMatrix ![0,0,b,a,0,0]).det = (a*b)^2 ∧
    (IsUnit (complementaryMatrix ![0,0,b,a,0,0]).det ↔ Int.natAbs (a*b) = 1) ∧
    ((complementaryMatrix ![0,0,(b:ℚ),(a:ℚ),0,0]).det ≠ 0 ↔ a*b ≠ 0) := by
  have hdet : ∀ {S : Type} [CommRing S] (a b : S),
      (complementaryMatrix ![0,0,b,a,0,0]).det = (a*b)^2 := by
    intro S _ a b
    rw [det_fin_four]
    simp [complementaryMatrix]
    ring
  refine ⟨hdet a b, ?_, ?_⟩
  · rw [hdet, isUnit_pow_iff two_ne_zero, Int.isUnit_iff_natAbs_eq]
  · rw [hdet]
    constructor
    · intro h hab
      apply h
      have : (a : ℚ) * b = 0 := by exact_mod_cast hab
      rw [this]; ring
    · intro h
      have : (a : ℚ) * b ≠ 0 := by exact_mod_cast h
      exact pow_ne_zero 2 this

/-- The opposite volume `-ω`. -/
def negVolume (n : ℕ) (omega : Module.Basis (Fin 1) R (⋀[R]^(n+2) M)) :
    Module.Basis (Fin 1) R (⋀[R]^(n+2) M) :=
  omega.map (LinearEquiv.neg R)

theorem negVolume_value (n : ℕ) (omega : Module.Basis (Fin 1) R (⋀[R]^(n+2) M)) :
    negVolume n omega 0 = -omega 0 := by
  simp [negVolume]

theorem exteriorForm_signs (n : ℕ) (omega : Module.Basis (Fin 1) R (⋀[R]^(n+2) M))
    (q : ⋀[R]^n M) :
    exteriorForm n omega (-q) = -exteriorForm n omega q ∧
    exteriorForm n (negVolume n omega) q = -exteriorForm n omega q ∧
    exteriorForm n (negVolume n omega) (-q) = exteriorForm n omega q := by
  have h2 : ∀ q : ⋀[R]^n M,
      exteriorForm n (negVolume n omega) q = -exteriorForm n omega q := by
    intro q
    refine (exteriorForm_unique n (negVolume n omega) q (-exteriorForm n omega q)
      fun x y => ?_).symm
    rw [AlternatingMap.neg_apply, negVolume_value, Submodule.coe_neg, smul_neg, neg_smul, neg_neg,
      exteriorForm_spec]
  refine ⟨map_neg _ q, h2 q, ?_⟩
  rw [h2, map_neg, neg_neg]

theorem exterior_generator_sign (omega : Module.Basis (Fin 1) ℤ (⋀[ℤ]^4 K))
    (q : ⋀[ℤ]^2 K) (x y : K)
    (hunit : exteriorForm 2 omega q ![x,y] = 1 ∨ exteriorForm 2 omega q ![x,y] = -1) :
    (∃! q' : ⋀[ℤ]^2 K, (q' = q ∨ q' = -q) ∧ exteriorForm 2 omega q' ![x,y] = 1) ∧
    exteriorPower.wedge ℤ 2 2 (-q) (-q) = exteriorPower.wedge ℤ 2 2 q q := by
  have hneg : exteriorForm 2 omega (-q) ![x,y] = -exteriorForm 2 omega q ![x,y] := by
    rw [map_neg, AlternatingMap.neg_apply]
  refine ⟨?_, by rw [map_neg, map_neg, LinearMap.neg_apply, neg_neg]⟩
  rcases hunit with h1 | h1
  · refine ⟨q, ⟨Or.inl rfl, h1⟩, fun q' ⟨hq', hv⟩ => ?_⟩
    rcases hq' with h | h
    · exact h
    · subst h
      rw [hneg, h1] at hv
      norm_num at hv
  · refine ⟨-q, ⟨Or.inr rfl, by rw [hneg, h1, neg_neg]⟩, fun q' ⟨hq', hv⟩ => ?_⟩
    rcases hq' with h | h
    · subst h
      rw [h1] at hv
      norm_num at hv
    · exact h

/-- The alternating matrix `S(q)` of the bivector coordinates `(q₁₂, q₁₃, q₁₄, q₂₃, q₂₄, q₃₄)`:
the bivector `∑_{i<j} q_{ij} e_i ∧ e_j` read as an alternating form on the dual basis. -/
def bivectorMatrix (q : Fin 6 → R) : Matrix (Fin 4) (Fin 4) R :=
  !![0,q 0,q 1,q 2; -q 0,0,q 3,q 4; -q 1,-q 3,0,q 5; -q 2,-q 4,-q 5,0]

theorem bivectorMatrix_alternating (q : Fin 6 → R) :
    (bivectorMatrix q).transpose = -bivectorMatrix q ∧ ∀ i, bivectorMatrix q i i = 0 := by
  refine ⟨?_, fun i => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [bivectorMatrix]
  · fin_cases i <;> simp [bivectorMatrix]

theorem complementaryMatrix_mul_bivectorMatrix (q : Fin 6 → R) :
    complementaryMatrix q * bivectorMatrix q = -pfaffianFour q • (1 : Matrix (Fin 4) (Fin 4) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [complementaryMatrix, bivectorMatrix, pfaffianFour, Matrix.mul_apply, Fin.sum_univ_four] <;>
    ring

theorem bivectorMatrix_mul_complementaryMatrix (q : Fin 6 → R) :
    bivectorMatrix q * complementaryMatrix q = -pfaffianFour q • (1 : Matrix (Fin 4) (Fin 4) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [complementaryMatrix, bivectorMatrix, pfaffianFour, Matrix.mul_apply, Fin.sum_univ_four] <;>
    ring

theorem bivectorMatrix_invariant (q : Fin 6 → ℤ) (hp : pfaffianFour q ≠ 0)
    (T : GL (Fin 4) ℤ)
    (hT : (T : Matrix (Fin 4) (Fin 4) ℤ).transpose * complementaryMatrix q *
      (T : Matrix (Fin 4) (Fin 4) ℤ) = complementaryMatrix q) :
    let A := (T⁻¹ : GL (Fin 4) ℤ).val.transpose
    A.transpose * bivectorMatrix q * A = bivectorMatrix q := by
  intro A
  set U := (T⁻¹ : GL (Fin 4) ℤ).val
  have hTU : (T : Matrix (Fin 4) (Fin 4) ℤ) * U = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hUT : U * (T : Matrix (Fin 4) (Fin 4) ℤ) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hX : complementaryMatrix q * (U * bivectorMatrix q * U.transpose) =
      complementaryMatrix q * bivectorMatrix q := by
    calc complementaryMatrix q * (U * bivectorMatrix q * U.transpose)
        = (T : Matrix (Fin 4) (Fin 4) ℤ).transpose * complementaryMatrix q *
            ((T : Matrix (Fin 4) (Fin 4) ℤ) * U) * bivectorMatrix q * U.transpose := by
          conv_lhs => rw [← hT]
          simp only [Matrix.mul_assoc]
      _ = (T : Matrix (Fin 4) (Fin 4) ℤ).transpose * (complementaryMatrix q * bivectorMatrix q) *
            U.transpose := by
          rw [hTU, Matrix.mul_one, Matrix.mul_assoc _ (complementaryMatrix q)]
      _ = -pfaffianFour q • (U * (T : Matrix (Fin 4) (Fin 4) ℤ)).transpose := by
          rw [complementaryMatrix_mul_bivectorMatrix, Matrix.mul_smul, Matrix.mul_one,
            Matrix.smul_mul, Matrix.transpose_mul]
      _ = complementaryMatrix q * bivectorMatrix q := by
          rw [hUT, Matrix.transpose_one, complementaryMatrix_mul_bivectorMatrix]
  have hSX : bivectorMatrix q * complementaryMatrix q * (U * bivectorMatrix q * U.transpose) =
      bivectorMatrix q * complementaryMatrix q * bivectorMatrix q := by
    rw [Matrix.mul_assoc, hX, ← Matrix.mul_assoc]
  rw [bivectorMatrix_mul_complementaryMatrix, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.one_mul] at hSX
  simpa only [A, Matrix.transpose_transpose] using smul_right_injective _ (neg_ne_zero.2 hp) hSX

theorem bivectorMatrix_scaled_inverse (q : Fin 6 → ℤ) (hp : pfaffianFour q ≠ 0) (c : ℤ) :
    -(c : ℚ) • ((complementaryMatrix q).map (Int.castRingHom ℚ))⁻¹ =
      ((c : ℚ) / ((pfaffianFour q : ℤ) : ℚ)) • (bivectorMatrix q).map (Int.castRingHom ℚ) := by
  set f := Int.castRingHom ℚ
  have hp' : ((pfaffianFour q : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hp
  have hCS : (complementaryMatrix q).map f * (bivectorMatrix q).map f =
      -((pfaffianFour q : ℤ) : ℚ) • (1 : Matrix (Fin 4) (Fin 4) ℚ) := by
    rw [← Matrix.map_mul, complementaryMatrix_mul_bivectorMatrix]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp [f]
  have hinv : ((complementaryMatrix q).map f)⁻¹ =
      (-((pfaffianFour q : ℤ) : ℚ))⁻¹ • (bivectorMatrix q).map f := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.mul_smul, hCS, smul_smul, inv_mul_cancel₀ (neg_ne_zero.2 hp'), one_smul]
  rw [hinv, smul_smul, inv_neg, neg_mul_neg, div_eq_mul_inv]

/-- The integral matrix `-c Q⁻¹`, given that its entries are integers. -/
def scaledInverse {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℤ) (c : ℤ)
    (hint : ∀ i j, ∃ z : ℤ,
      (z : ℚ) = -(c : ℚ) * ((Q.map (Int.castRingHom ℚ))⁻¹) i j) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun i j => (hint i j).choose

theorem scaledInverse_spec {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℤ) (c : ℤ)
    (hint : ∀ i j, ∃ z : ℤ,
      (z : ℚ) = -(c : ℚ) * ((Q.map (Int.castRingHom ℚ))⁻¹) i j) :
    (scaledInverse Q c hint).map (Int.castRingHom ℚ) = -(c : ℚ) • (Q.map (Int.castRingHom ℚ))⁻¹ := by
  ext i j
  simp only [Matrix.map_apply, eq_intCast, Matrix.smul_apply, smul_eq_mul]
  exact (hint i j).choose_spec

theorem neg_nonsing_inv {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) : (-A)⁻¹ = -A⁻¹ := by
  by_cases h : IsUnit A.det
  · apply Matrix.inv_eq_right_inv
    rw [neg_mul_neg, Matrix.mul_nonsing_inv _ h]
  · have h' : ¬ IsUnit (-A).det := by
      rw [Matrix.det_neg]
      intro hu
      apply h
      have : IsUnit ((-1 : ℚ) ^ Fintype.card (Fin d)) := (isUnit_neg_one (α := ℚ)).pow _
      exact (IsUnit.mul_iff.1 hu).2
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h, Matrix.nonsing_inv_apply_not_isUnit _ h', neg_zero]

theorem scaledInverse_alternating {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℤ) (c : ℤ)
    (hskew : Q.transpose = -Q)
    (hint : ∀ i j, ∃ z : ℤ,
      (z : ℚ) = -(c : ℚ) * ((Q.map (Int.castRingHom ℚ))⁻¹) i j) :
    (scaledInverse Q c hint).transpose = -scaledInverse Q c hint ∧
    ∀ i, scaledInverse Q c hint i i = 0 := by
  have hQ : (Q.map (Int.castRingHom ℚ))⁻¹.transpose = -(Q.map (Int.castRingHom ℚ))⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, ← Matrix.transpose_map, hskew,
      show (-Q).map (Int.castRingHom ℚ) = -(Q.map (Int.castRingHom ℚ)) by ext; simp,
      neg_nonsing_inv]
  have hS := scaledInverse_spec Q c hint
  have hentry : ∀ i j, scaledInverse Q c hint j i = -scaledInverse Q c hint i j := by
    intro i j
    have h1 := congrFun (congrFun hS j) i
    have h2 := congrFun (congrFun hS i) j
    have h3 := congrFun (congrFun hQ i) j
    simp only [Matrix.map_apply, eq_intCast, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply,
      Matrix.neg_apply] at h1 h2 h3
    have : (scaledInverse Q c hint j i : ℚ) = -(scaledInverse Q c hint i j : ℚ) := by
      rw [h1, h2, h3]
      ring
    exact_mod_cast this
  refine ⟨?_, fun i => ?_⟩
  · ext i j
    rw [Matrix.transpose_apply, Matrix.neg_apply, hentry]
  · have := hentry i i
    omega

theorem scaledInverse_invariant {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℤ) (c : ℤ)
    (hint : ∀ i j, ∃ z : ℤ,
      (z : ℚ) = -(c : ℚ) * ((Q.map (Int.castRingHom ℚ))⁻¹) i j)
    (T : GL (Fin d) ℤ) (hT : (T : Matrix _ _ ℤ).transpose * Q * (T : Matrix _ _ ℤ) = Q) :
    let A := (T⁻¹ : GL (Fin d) ℤ).val.transpose
    A.transpose * scaledInverse Q c hint * A = scaledInverse Q c hint := by
  intro A
  apply Matrix.map_injective (f := Int.castRingHom ℚ) (RingHom.injective_int _)
  set f := Int.castRingHom ℚ
  have hTT : (T : Matrix _ _ ℤ).map f * (T⁻¹ : GL (Fin d) ℤ).val.map f = 1 := by
    rw [← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.map_one _ (map_zero f) (map_one f)]
  have hinvT : ((T : Matrix _ _ ℤ).map f)⁻¹ = (T⁻¹ : GL (Fin d) ℤ).val.map f :=
    Matrix.inv_eq_right_inv hTT
  have hQ := congrArg (Matrix.map · f) hT
  simp only [Matrix.map_mul, Matrix.transpose_map] at hQ
  have hQinv : (Q.map f)⁻¹ = (T⁻¹ : GL (Fin d) ℤ).val.map f * (Q.map f)⁻¹ *
      ((T⁻¹ : GL (Fin d) ℤ).val.map f).transpose := by
    conv_lhs => rw [← hQ]
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hinvT, ← Matrix.transpose_nonsing_inv, hinvT,
      Matrix.mul_assoc]
  simp only [A, Matrix.map_mul, Matrix.transpose_map, Matrix.transpose_transpose]
  rw [scaledInverse_spec, Matrix.mul_smul, Matrix.smul_mul, ← hQinv]

/-- The matrix of an alternating form in a basis. -/
def alternatingMatrix {d : ℕ} (b : Module.Basis (Fin d) ℤ K)
    (Q : K [⋀^Fin 2]→ₗ[ℤ] ℤ) : Matrix (Fin d) (Fin d) ℤ := fun i j => Q ![b i,b j]

theorem alternatingMatrix_transpose {d : ℕ} (b : Module.Basis (Fin d) ℤ K)
    (Q : K [⋀^Fin 2]→ₗ[ℤ] ℤ) : (alternatingMatrix b Q).transpose = -alternatingMatrix b Q := by
  ext i j
  have h := Q.map_swap ![b i, b j] (i := 0) (j := 1) (by decide)
  have e : (![b i, b j] ∘ Equiv.swap (0 : Fin 2) 1) = ![b j, b i] := by
    funext k
    fin_cases k <;> rfl
  rw [e] at h
  simpa [alternatingMatrix, Matrix.transpose_apply] using h

theorem alternatingMatrix_diag {d : ℕ} (b : Module.Basis (Fin d) ℤ K)
    (Q : K [⋀^Fin 2]→ₗ[ℤ] ℤ) (i : Fin d) : alternatingMatrix b Q i i = 0 :=
  Q.map_eq_zero_of_eq ![b i, b i] (i := 0) (j := 1) rfl (by decide)

/-- The alternating form on `Fin 2` of a bilinear map vanishing on the diagonal. -/
def alternatingOfBilin {N : Type*} [AddCommGroup N] [Module ℤ N] (B : N →ₗ[ℤ] N →ₗ[ℤ] ℤ)
    (h : ∀ x, B x x = 0) : N [⋀^Fin 2]→ₗ[ℤ] ℤ where
  toFun v := B (v 0) (v 1)
  map_update_add' v i x y := by
    fin_cases i <;> simp
  map_update_smul' v i c x := by
    fin_cases i <;> simp
  map_eq_zero_of_eq' v i j hv hij := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change B (v 0) (v 1) = 0
      rw [show v 1 = v 0 from hv.symm]
      exact h _
    · change B (v 0) (v 1) = 0
      rw [show v 1 = v 0 from hv]
      exact h _
    · exact absurd rfl hij

/-- The bilinear form `(φ, ψ) ↦ ∑ φ(bᵢ) Sᵢⱼ ψ(bⱼ)` on the dual lattice. -/
def dualBilin {d : ℕ} (b : Module.Basis (Fin d) ℤ K) (S : Matrix (Fin d) (Fin d) ℤ) :
    Module.Dual ℤ K →ₗ[ℤ] Module.Dual ℤ K →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (fun phi psi => ∑ i, ∑ j, phi (b i) * S i j * psi (b j))
    (fun _ _ _ => by simp only [LinearMap.add_apply, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ => by simp only [LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc])
    (fun _ _ _ => by simp only [LinearMap.add_apply, mul_add, Finset.sum_add_distrib])
    (fun _ _ _ => by
      simp only [LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

theorem dualBilin_apply {d : ℕ} (b : Module.Basis (Fin d) ℤ K) (S : Matrix (Fin d) (Fin d) ℤ)
    (phi psi : Module.Dual ℤ K) :
    dualBilin b S phi psi = dotProduct (fun i => phi (b i)) (S.mulVec fun j => psi (b j)) := by
  simp [dualBilin, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

theorem dualBilin_self {d : ℕ} (b : Module.Basis (Fin d) ℤ K) (S : Matrix (Fin d) (Fin d) ℤ)
    (hS : S.transpose = -S) (phi : Module.Dual ℤ K) : dualBilin b S phi phi = 0 := by
  have hX : dualBilin b S phi phi = -dualBilin b S phi phi := by
    change ∑ i, ∑ j, phi (b i) * S i j * phi (b j) = -∑ i, ∑ j, phi (b i) * S i j * phi (b j)
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := congrFun (congrFun hS j) i
    rw [Matrix.transpose_apply, Matrix.neg_apply] at this
    rw [this]
    ring
  omega

/-- The alternating form `-c Q⁻¹` on the dual lattice. -/
def scaledInverseDualForm {d : ℕ} (b : Module.Basis (Fin d) ℤ K)
    (Q : K [⋀^Fin 2]→ₗ[ℤ] ℤ) (c : ℤ)
    (hint : ∀ i j, ∃ z : ℤ, (z : ℚ) = -(c : ℚ) *
      (((alternatingMatrix b Q).map (Int.castRingHom ℚ))⁻¹) i j) :
    (Module.Dual ℤ K) [⋀^Fin 2]→ₗ[ℤ] ℤ :=
  alternatingOfBilin (dualBilin b (scaledInverse (alternatingMatrix b Q) c hint))
    (dualBilin_self b _ (scaledInverse_alternating _ c (alternatingMatrix_transpose b Q) hint).1)

theorem scaledInverseDualForm_apply {d : ℕ} (b : Module.Basis (Fin d) ℤ K)
    (Q : K [⋀^Fin 2]→ₗ[ℤ] ℤ) (c : ℤ)
    (hint : ∀ i j, ∃ z : ℤ, (z : ℚ) = -(c : ℚ) *
      (((alternatingMatrix b Q).map (Int.castRingHom ℚ))⁻¹) i j)
    (phi psi : Module.Dual ℤ K) :
    scaledInverseDualForm b Q c hint ![phi,psi] =
      ∑ i, ∑ j, phi (b i) * scaledInverse (alternatingMatrix b Q) c hint i j * psi (b j) := rfl

/-- An alternating form on `Fin 2` as a bilinear map. -/
def alternatingBilin (Q : K [⋀^Fin 2]→ₗ[ℤ] ℤ) : K →ₗ[ℤ] K →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (fun x y => Q ![x, y])
    (fun x x' y => by
      have e : ∀ z, Function.update ![x, y] 0 z = ![z, y] := fun z => by
        funext i; fin_cases i <;> rfl
      have := Q.map_update_add ![x, y] 0 x x'
      rwa [e, e, e] at this)
    (fun c x y => by
      have e : ∀ z, Function.update ![x, y] 0 z = ![z, y] := fun z => by
        funext i; fin_cases i <;> rfl
      have := Q.map_update_smul ![x, y] 0 c x
      rwa [e, e] at this)
    (fun x y y' => by
      have e : ∀ z, Function.update ![x, y] 1 z = ![x, z] := fun z => by
        funext i; fin_cases i <;> rfl
      have := Q.map_update_add ![x, y] 1 y y'
      rwa [e, e, e] at this)
    (fun c x y => by
      have e : ∀ z, Function.update ![x, y] 1 z = ![x, z] := fun z => by
        funext i; fin_cases i <;> rfl
      have := Q.map_update_smul ![x, y] 1 c y
      rwa [e, e] at this)

theorem alternatingBilin_apply (Q : K [⋀^Fin 2]→ₗ[ℤ] ℤ) (x y : K) :
    alternatingBilin Q x y = Q ![x, y] := rfl

theorem alternating_expand {d : ℕ} (b : Module.Basis (Fin d) ℤ K) (Q : K [⋀^Fin 2]→ₗ[ℤ] ℤ)
    (x y : K) :
    Q ![x, y] = ∑ k, ∑ l, b.repr x k * b.repr y l * Q ![b k, b l] := by
  rw [← alternatingBilin_apply]
  conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    alternatingBilin_apply]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

theorem scaledInverseDualForm_contragredient {d : ℕ} (b : Module.Basis (Fin d) ℤ K)
    (Q : K [⋀^Fin 2]→ₗ[ℤ] ℤ) (c : ℤ)
    (hint : ∀ i j, ∃ z : ℤ, (z : ℚ) = -(c : ℚ) *
      (((alternatingMatrix b Q).map (Int.castRingHom ℚ))⁻¹) i j)
    (T : K ≃ₗ[ℤ] K) (hT : ∀ x y, Q ![T x,T y] = Q ![x,y])
    (phi psi : Module.Dual ℤ K) :
    scaledInverseDualForm b Q c hint ![T.symm.dualMap phi,T.symm.dualMap psi] =
      scaledInverseDualForm b Q c hint ![phi,psi] := by
  set Tm := LinearMap.toMatrix b b T.toLinearMap
  set Ti := LinearMap.toMatrix b b T.symm.toLinearMap
  have h1 : Tm * Ti = 1 := by
    rw [← LinearMap.toMatrix_mul, ← LinearMap.toMatrix_id b]
    congr 1
    ext x
    simp
  have h2 : Ti * Tm = 1 := by
    rw [← LinearMap.toMatrix_mul, ← LinearMap.toMatrix_id b]
    congr 1
    ext x
    simp
  let U : GL (Fin d) ℤ := ⟨Tm, Ti, h1, h2⟩
  set S := scaledInverse (alternatingMatrix b Q) c hint
  have hTQ : (U : Matrix _ _ ℤ).transpose * alternatingMatrix b Q * (U : Matrix _ _ ℤ) =
      alternatingMatrix b Q := by
    ext i j
    have := hT (b i) (b j)
    rw [alternating_expand b Q (T (b i)) (T (b j))] at this
    change _ = Q ![b i, b j]
    rw [← this]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [U, Tm, LinearMap.toMatrix_apply, LinearEquiv.coe_coe, alternatingMatrix]
    ring
  have hinv := scaledInverse_invariant (alternatingMatrix b Q) c hint U hTQ
  simp only at hinv
  have hUinv : (U⁻¹ : GL (Fin d) ℤ).val = Ti := rfl
  rw [hUinv, Matrix.transpose_transpose] at hinv
  have hdual : ∀ (f : Module.Dual ℤ K),
      (fun i => T.symm.dualMap f (b i)) = Ti.transpose.mulVec (fun k => f (b k)) := by
    intro f
    funext i
    rw [LinearEquiv.dualMap_apply]
    conv_lhs => rw [← b.sum_repr (T.symm (b i))]
    simp only [map_sum, map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Ti, LinearMap.toMatrix_apply, LinearEquiv.coe_coe]
  change dualBilin b S (T.symm.dualMap phi) (T.symm.dualMap psi) = dualBilin b S phi psi
  rw [dualBilin_apply, dualBilin_apply, hdual, hdual, Matrix.mulVec_mulVec, Matrix.mulVec_transpose,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hinv]

end MarkedLatticeExtension
