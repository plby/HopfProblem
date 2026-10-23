/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.GroupTheory.AffineLatticeExtension.Classification
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Connected.Clopen

/-!
# Tori, circle quotients and quotients of marked extensions

A marked extension `0 → K → L → ℤ → 0` of lattices gives an exact sequence of tori
`0 → T_K → T_L → ℝ/ℤ → 0`, split by a vector of charge one into a homeomorphism
`T_K × ℝ/ℤ ≃ T_L` (`torusExactSequence`, `torusProductHomeomorph`), with quotient
`T_L / T_K ≃ ℝ/ℤ` (`torusQuotientHomeomorph`). Tori are compact Hausdorff (`torus_topology`).
An invariant character turns the affine generators into rotations by `γ(v_i)/m_i`
(`affine_circle_action`); the kernel of `d γ` for a primitive `γ` has exactly `d` components
(`nonprimitive_kernel_components`). Quotients of marked extensions by invariant subgroups of the
kernel are again marked extensions (`quotientMarkedExtension`), and the deck group modulo the
translations in the kernel of an invariant primitive character is a central extension with the
presentation `⟨c, r_i | [c, r_i], r_i^{m_i} = c^{γ(v_i)}⟩` (`centralPresentation`).
-/

noncomputable section

open scoped TensorProduct

open CategoryTheory Topology

namespace MarkedLatticeExtension

universe u v w

variable {G K L I : Type u} [Group G] [AddCommGroup K] [AddCommGroup L]

variable {R : Type v} [CommRing R] {M M' : Type u}
    [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M']

theorem realMap_latticeInclusion (f : K →+ L) (k : K) :
    realMap f (latticeInclusion k) = latticeInclusion (f k) :=
  realMap_apply_tmul f 1 k

theorem realMap_comp_apply {K' : Type u} [AddCommGroup K'] (f : K →+ L) (g : L →+ K')
    (x : RealSpace K) : realMap g (realMap f x) = realMap (g.comp f) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r k => simp [realMap_apply_tmul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

theorem realMap_id_apply (x : RealSpace K) : realMap (AddMonoidHom.id K) x = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r k => simp [realMap_apply_tmul]
  | add x y hx hy => rw [map_add, hx, hy]

/-- `ℝ ⊗ K` is a topological group. -/
instance realSpace_isTopologicalAddGroup : IsTopologicalAddGroup (RealSpace K) :=
  IsModuleTopology.topologicalAddGroup ℝ (RealSpace K)

theorem realMap_continuous (f : K →+ L) : Continuous (realMap f) :=
  IsModuleTopology.continuous_of_linearMap (realMap f)

theorem torusMk_continuous : Continuous (torusMk (K := K)) :=
  (QuotientAddGroup.isQuotientMap_mk _).continuous

theorem realCharacter_continuous [Module.Free ℤ K] [Module.Finite ℤ K] (gamma : K →+ ℤ) :
    Continuous (realCharacter gamma) :=
  IsModuleTopology.continuous_of_linearMap (realCharacter gamma)

theorem realCharacter_realMap [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L]
    [Module.Finite ℤ L] (f : K →+ L) (gamma : L →+ ℤ) (x : RealSpace K) :
    realCharacter gamma (realMap f x) = realCharacter (gamma.comp f) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r k => rw [realMap_apply_tmul, realCharacter_tmul, realCharacter_tmul]; rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

theorem realCharacter_zero [Module.Free ℤ K] [Module.Finite ℤ K] (x : RealSpace K) :
    realCharacter (0 : K →+ ℤ) x = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r k => rw [realCharacter_tmul]; simp
  | add x y hx hy => rw [map_add, hx, hy, add_zero]

theorem realCharacter_latticeInclusion [Module.Free ℤ K] [Module.Finite ℤ K] (gamma : K →+ ℤ)
    (k : K) : realCharacter gamma (latticeInclusion k) = gamma k := by
  rw [latticeInclusion_apply, realCharacter_tmul, one_mul]

/-- The circle `ℝ/ℤ` is Hausdorff. -/
theorem addCircle_one_t2Space : T2Space (AddCircle (1 : ℝ)) := by
  have : IsClosed ((AddSubgroup.zmultiples (1 : ℝ) : AddSubgroup ℝ) : Set ℝ) := by
    have h : ((AddSubgroup.zmultiples (1 : ℝ) : AddSubgroup ℝ) : Set ℝ) = Set.range ((↑) : ℤ → ℝ) := by
      ext x
      simp [AddSubgroup.mem_zmultiples_iff, eq_comm]
    rw [h]
    exact Int.isClosedEmbedding_coe_real.isClosed_range
  have := QuotientAddGroup.instT3Space (AddSubgroup.zmultiples (1 : ℝ))
  exact inferInstanceAs (T2Space (ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)))

/-- The map of tori induced by a homomorphism of lattices. -/
def torusMap [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L] (f : K →+ L) : LatticeTorus K →+ LatticeTorus L :=
  QuotientAddGroup.map _ _ (realMap f).toAddMonoidHom (by
    rintro _ ⟨k, rfl⟩
    exact ⟨f k, (realMap_latticeInclusion f k).symm⟩)

/-- The circle-valued character `T_K → ℝ/ℤ` of an integral character. -/
def torusCharacter [Module.Free ℤ K] [Module.Finite ℤ K] (gamma : K →+ ℤ) : LatticeTorus K →+ AddCircle (1 : ℝ) :=
  QuotientAddGroup.map _ (AddSubgroup.zmultiples (1 : ℝ)) (realCharacter gamma).toAddMonoidHom (by
    rintro _ ⟨k, rfl⟩
    change realCharacter gamma (latticeInclusion k) ∈ AddSubgroup.zmultiples (1 : ℝ)
    rw [realCharacter_latticeInclusion]
    exact ⟨gamma k, by simp⟩)

theorem torusMap_mk [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L] (f : K →+ L) (x : RealSpace K) :
    torusMap f (torusMk x) = torusMk (realMap f x) := rfl

theorem torusCharacter_mk [Module.Free ℤ K] [Module.Finite ℤ K] (gamma : K →+ ℤ) (x : RealSpace K) :
    torusCharacter gamma (torusMk x) = (realCharacter gamma x : AddCircle (1 : ℝ)) := rfl

theorem torusMap_continuous [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L]
    [Module.Finite ℤ L] (f : K →+ L) : Continuous (torusMap f) :=
  (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2
    (torusMk_continuous.comp (realMap_continuous f))

theorem torusCharacter_continuous' [Module.Free ℤ K] [Module.Finite ℤ K] (gamma : K →+ ℤ) :
    Continuous (torusCharacter gamma) :=
  (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2
    ((AddCircle.continuous_mk' (1 : ℝ)).comp (realCharacter_continuous gamma))

/-- The circle `ℝ/ℤ → T_L`, `r ↦ [r s]`, along a lattice vector `s`. -/
def circleLift (s : L) : AddCircle (1 : ℝ) →+ LatticeTorus L :=
  QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℝ))
    (torusMk.comp (LinearMap.toSpanSingleton ℝ (RealSpace L) (latticeInclusion s)).toAddMonoidHom)
    (by
      rintro _ ⟨n, rfl⟩
      change torusMk ((n • (1 : ℝ)) • latticeInclusion s) = 0
      rw [smul_assoc, one_smul, ← map_zsmul, torusMk_latticeInclusion])

theorem circleLift_mk (s : L) (r : ℝ) :
    circleLift s (r : AddCircle (1 : ℝ)) = torusMk (r • latticeInclusion s) := rfl

theorem circleLift_continuous (s : L) : Continuous (circleLift s) :=
  (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2
    (torusMk_continuous.comp (continuous_id.smul continuous_const))

/-- The retraction `L → K`, `x ↦ k` for `x = k + n s`. -/
def splitRetraction (E : MarkedExtension G K L I) (s : L) (hs : E.rightHom s = 1) : L →+ K :=
  (AddMonoidHom.fst K ℤ).comp (splitEquiv E s hs).symm.toAddMonoidHom

theorem splitRetraction_spec (E : MarkedExtension G K L I) (s : L) (hs : E.rightHom s = 1)
    (x : L) : E.inl (splitRetraction E s hs x) + E.rightHom x • s = x := by
  have h := (splitEquiv E s hs).apply_symm_apply x
  have h2 : ((splitEquiv E s hs).symm x).2 = E.rightHom x := by
    conv_rhs => rw [← h]
    change _ = E.rightHom (E.inl _ + _ • s)
    rw [map_add, map_zsmul, hs, ← E.rightHom.comp_apply, E.rightHom_comp_inl]
    simp
  change E.inl ((splitEquiv E s hs).symm x).1 + _ = x
  rw [← h2]
  exact h

theorem splitRetraction_inl (E : MarkedExtension G K L I) (s : L) (hs : E.rightHom s = 1)
    (k : K) : splitRetraction E s hs (E.inl k) = k := by
  have : (splitEquiv E s hs).symm (E.inl k) = (k, 0) := by
    rw [AddEquiv.symm_apply_eq]
    change E.inl k = E.inl k + (0 : ℤ) • s
    simp
  change ((splitEquiv E s hs).symm (E.inl k)).1 = k
  rw [this]

theorem splitRetraction_self (E : MarkedExtension G K L I) (s : L) (hs : E.rightHom s = 1) :
    splitRetraction E s hs s = 0 := by
  have : (splitEquiv E s hs).symm s = (0, 1) := by
    rw [AddEquiv.symm_apply_eq]
    change s = E.inl 0 + (1 : ℤ) • s
    simp
  change ((splitEquiv E s hs).symm s).1 = 0
  rw [this]

theorem realMap_splitRetraction [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L]
    [Module.Finite ℤ L] (E : MarkedExtension G K L I) (s : L) (hs : E.rightHom s = 1)
    (z : RealSpace L) :
    realMap E.inl (realMap (splitRetraction E s hs) z) +
      realCharacter E.rightHom z • latticeInclusion s = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul r x =>
    rw [realMap_apply_tmul, realMap_apply_tmul, realCharacter_tmul, latticeInclusion_apply,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      show r * (E.rightHom x : ℝ) = E.rightHom x • r by rw [zsmul_eq_mul, mul_comm],
      TensorProduct.smul_tmul, ← TensorProduct.tmul_add, splitRetraction_spec]
  | add x y hx hy =>
    rw [map_add, map_add, map_add, add_smul]
    conv_rhs => rw [← hx, ← hy]
    abel

/-- The splitting `T_K × ℝ/ℤ ≃ T_L`, `([y], [r]) ↦ [y + r s]`, along a vector of charge one. -/
def torusProductHomeomorph [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L] (E : MarkedExtension G K L I)
      (s : L) (hs : E.rightHom s = 1) :
    (LatticeTorus K × AddCircle (1 : ℝ)) ≃ₜ LatticeTorus L where
  toFun q := torusMap E.inl q.1 + circleLift s q.2
  invFun x := (torusMap (splitRetraction E s hs) x, torusCharacter E.rightHom x)
  left_inv q := by
    obtain ⟨a, θ⟩ := q
    obtain ⟨y, rfl⟩ := torusMk_surjective a
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective θ
    have hid : (splitRetraction E s hs).comp E.inl = AddMonoidHom.id K :=
      AddMonoidHom.ext (splitRetraction_inl E s hs)
    change (torusMap (splitRetraction E s hs) (torusMk (realMap E.inl y) +
        torusMk (r • latticeInclusion s)),
      torusCharacter E.rightHom (torusMk (realMap E.inl y) + torusMk (r • latticeInclusion s))) = _
    rw [← map_add]
    refine Prod.ext ?_ ?_
    · change torusMk (realMap (splitRetraction E s hs) (realMap E.inl y + r • latticeInclusion s)) =
        torusMk y
      rw [map_add, map_smul, realMap_comp_apply, hid, realMap_id_apply, realMap_latticeInclusion,
        splitRetraction_self, map_zero, smul_zero, add_zero]
    · change ((realCharacter E.rightHom (realMap E.inl y + r • latticeInclusion s) : ℝ) :
        AddCircle (1 : ℝ)) = r
      rw [map_add, map_smul, realCharacter_realMap, E.rightHom_comp_inl, realCharacter_zero,
        realCharacter_latticeInclusion, hs, zero_add, Int.cast_one, smul_eq_mul, mul_one]
  right_inv x := by
    obtain ⟨z, rfl⟩ := torusMk_surjective x
    change torusMk (realMap E.inl (realMap (splitRetraction E s hs) z)) +
      torusMk (realCharacter E.rightHom z • latticeInclusion s) = torusMk z
    rw [← map_add, realMap_splitRetraction]
  continuous_toFun := ((torusMap_continuous _).comp continuous_fst).add
    ((circleLift_continuous s).comp continuous_snd)
  continuous_invFun := (torusMap_continuous _).prodMk (torusCharacter_continuous' _)

theorem torusProductHomeomorph_mk [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L] (E : MarkedExtension G K L I)
      (s : L) (hs : E.rightHom s = 1)
    (y : RealSpace K) (r : ℝ) :
    torusProductHomeomorph E s hs (torusMk y,(r : AddCircle (1 : ℝ))) =
      torusMk (realMap E.inl y + r • latticeInclusion s) := by
  change torusMk (realMap E.inl y) + torusMk (r • latticeInclusion s) = _
  rw [map_add]

theorem torusProductHomeomorph_zero [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L]
    [Module.Finite ℤ L] (E : MarkedExtension G K L I) (s : L) (hs : E.rightHom s = 1)
    (a : LatticeTorus K) : torusProductHomeomorph E s hs (a, 0) = torusMap E.inl a := by
  change torusMap E.inl a + circleLift s 0 = _
  rw [map_zero, add_zero]

theorem torusCharacter_torusProductHomeomorph [Module.Free ℤ K] [Module.Finite ℤ K]
    [Module.Free ℤ L] [Module.Finite ℤ L] (E : MarkedExtension G K L I) (s : L)
    (hs : E.rightHom s = 1) (q : LatticeTorus K × AddCircle (1 : ℝ)) :
    torusCharacter E.rightHom (torusProductHomeomorph E s hs q) = q.2 :=
  congrArg Prod.snd ((torusProductHomeomorph E s hs).symm_apply_apply q)

theorem torusProductHomeomorph_symm_snd [Module.Free ℤ K] [Module.Finite ℤ K]
    [Module.Free ℤ L] [Module.Finite ℤ L] (E : MarkedExtension G K L I) (s : L)
    (hs : E.rightHom s = 1) (x : LatticeTorus L) :
    ((torusProductHomeomorph E s hs).symm x).2 = torusCharacter E.rightHom x := rfl

/-- A chosen vector of charge one. -/
def chargeOne (E : MarkedExtension G K L I) : L := (E.rightHom_surjective 1).choose

theorem chargeOne_spec (E : MarkedExtension G K L I) : E.rightHom (chargeOne E) = 1 :=
  (E.rightHom_surjective 1).choose_spec

theorem torusMap_inl_eq [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L]
    [Module.Finite ℤ L] (E : MarkedExtension G K L I) (s : L) (hs : E.rightHom s = 1)
    (x : LatticeTorus L) :
    x = torusMap E.inl ((torusProductHomeomorph E s hs).symm x).1 +
      circleLift s (torusCharacter E.rightHom x) :=
  ((torusProductHomeomorph E s hs).apply_symm_apply x).symm

/-- The exact sequence of tori `0 → T_K → T_L → ℝ/ℤ → 0`. -/
def torusExactSequence [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L] (E : MarkedExtension G K L I)
      :
    AddGroupExtension (LatticeTorus K) (LatticeTorus L) (AddCircle (1 : ℝ)) where
  inl := torusMap E.inl
  rightHom := torusCharacter E.rightHom
  inl_injective a b hab := by
    have h2 : torusProductHomeomorph E _ (chargeOne_spec E) (a, 0) =
        torusProductHomeomorph E _ (chargeOne_spec E) (b, 0) := by
      rw [torusProductHomeomorph_zero, torusProductHomeomorph_zero]
      exact hab
    exact congrArg Prod.fst ((torusProductHomeomorph E _ (chargeOne_spec E)).injective h2)
  range_inl_eq_ker_rightHom := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      rw [AddMonoidHom.mem_ker, ← torusProductHomeomorph_zero E _ (chargeOne_spec E),
        torusCharacter_torusProductHomeomorph]
    · intro hx
      rw [AddMonoidHom.mem_ker] at hx
      refine ⟨((torusProductHomeomorph E _ (chargeOne_spec E)).symm x).1, ?_⟩
      conv_rhs => rw [torusMap_inl_eq E _ (chargeOne_spec E) x, hx, map_zero, add_zero]
  rightHom_surjective θ := ⟨torusProductHomeomorph E _ (chargeOne_spec E) (0, θ),
    torusCharacter_torusProductHomeomorph E _ (chargeOne_spec E) (0, θ)⟩

/-- The quotient `T_L / T_K ≃ ℝ/ℤ`. -/
def torusQuotientHomeomorph [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L] (E : MarkedExtension G K L I)
      :
    (LatticeTorus L ⧸ (torusMap E.inl).range) ≃ₜ AddCircle (1 : ℝ) where
  toFun := QuotientAddGroup.lift _ (torusCharacter E.rightHom) (by
    rintro _ ⟨a, rfl⟩
    rw [AddMonoidHom.mem_ker, ← torusProductHomeomorph_zero E _ (chargeOne_spec E),
      torusCharacter_torusProductHomeomorph])
  invFun θ := QuotientAddGroup.mk (circleLift (chargeOne E) θ)
  left_inv q := by
    induction q using QuotientAddGroup.induction_on with
    | H x =>
      change (QuotientAddGroup.mk (circleLift (chargeOne E) (torusCharacter E.rightHom x)) :
        LatticeTorus L ⧸ (torusMap E.inl).range) = QuotientAddGroup.mk x
      rw [QuotientAddGroup.eq]
      refine ⟨((torusProductHomeomorph E _ (chargeOne_spec E)).symm x).1, ?_⟩
      rw [eq_comm, neg_add_eq_iff_eq_add, add_comm]
      exact torusMap_inl_eq E _ (chargeOne_spec E) x
  right_inv θ := by
    change torusCharacter E.rightHom (circleLift (chargeOne E) θ) = θ
    have := torusCharacter_torusProductHomeomorph E _ (chargeOne_spec E) (0, θ)
    change torusCharacter E.rightHom (torusMap E.inl 0 + circleLift (chargeOne E) θ) = θ at this
    rwa [map_zero, zero_add] at this
  continuous_toFun := (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2
    (torusCharacter_continuous' _)
  continuous_invFun := (QuotientAddGroup.isQuotientMap_mk _).continuous.comp
    (circleLift_continuous _)

theorem torus_topology [Module.Free ℤ K] [Module.Finite ℤ K]   :
    CompactSpace (LatticeTorus K) ∧ T2Space (LatticeTorus K) := by
  let b := Module.Free.chooseBasis ℤ K
  let coord : RealSpace K → (Module.Free.ChooseBasisIndex ℤ K → ℝ) := fun x j =>
    realCharacter (b.coord j).toAddMonoidHom x
  let bsum : (Module.Free.ChooseBasisIndex ℤ K → ℝ) → RealSpace K := fun t =>
    ∑ j, t j • latticeInclusion (b j)
  have hcoord : Continuous coord := continuous_pi fun j => realCharacter_continuous _
  have hbsum : Continuous bsum :=
    continuous_finsetSum _ fun j _ =>
      continuous_smul.comp ((continuous_apply j).prodMk
        (continuous_const (y := latticeInclusion (b j))))
  have hbc : ∀ x, bsum (coord x) = x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp [bsum, coord]
    | tmul r k =>
      simp only [bsum, coord, realCharacter_tmul, latticeInclusion_apply,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      have : ∀ j, (r * (((b.coord j).toAddMonoidHom k : ℤ) : ℝ)) ⊗ₜ[ℤ] b j =
          r ⊗ₜ[ℤ] (b.repr k j • b j) := fun j => by
        rw [show r * (((b.coord j).toAddMonoidHom k : ℤ) : ℝ) = b.repr k j • r by
          simp [zsmul_eq_mul, mul_comm], TensorProduct.smul_tmul]
      simp only [this, ← TensorProduct.tmul_sum, b.sum_repr]
    | add x y hx hy =>
      simp only [bsum, coord, map_add, add_smul, Finset.sum_add_distrib] at hx hy ⊢
      rw [hx, hy]
  have hint : ∀ (t : Module.Free.ChooseBasisIndex ℤ K → ℤ),
      bsum (fun j => (t j : ℝ)) = latticeInclusion (∑ j, t j • b j) := fun t => by
    simp only [bsum, map_sum, map_zsmul, Int.cast_smul_eq_zsmul]
  constructor
  · refine ⟨?_⟩
    have : (Set.univ : Set (LatticeTorus K)) =
        (torusMk ∘ bsum) '' (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1) := by
      refine (Set.eq_univ_of_forall fun x => ?_).symm
      obtain ⟨y, rfl⟩ := torusMk_surjective x
      refine ⟨fun j => Int.fract (coord y j), fun j _ => ⟨Int.fract_nonneg _,
        (Int.fract_lt_one _).le⟩, ?_⟩
      have e : bsum (fun j => Int.fract (coord y j)) =
          bsum (coord y) - bsum (fun j => ((⌊coord y j⌋ : ℤ) : ℝ)) := by
        simp only [bsum, Int.fract, sub_smul, Finset.sum_sub_distrib]
      rw [hbc] at e
      rw [Function.comp_apply, e, hint, map_sub, torusMk_latticeInclusion, sub_zero]
    rw [this]
    exact (isCompact_univ_pi fun _ => isCompact_Icc).image (torusMk_continuous.comp hbsum)
  · have hclosed : IsClosed ((latticeInclusion (K := K)).range : Set (RealSpace K)) := by
      have : ((latticeInclusion (K := K)).range : Set (RealSpace K)) =
          coord ⁻¹' (Set.univ.pi fun _ => Set.range ((↑) : ℤ → ℝ)) := by
        ext x
        constructor
        · rintro ⟨k, rfl⟩ j -
          exact ⟨_, (realCharacter_latticeInclusion _ k).symm⟩
        · intro hx
          choose t ht using fun j => hx j (Set.mem_univ j)
          refine ⟨∑ j, t j • b j, ?_⟩
          rw [← hint, ← hbc x]
          congr 1
          funext j
          exact ht j
      rw [this]
      exact (isClosed_set_pi fun _ _ => Int.isClosedEmbedding_coe_real.isClosed_range).preimage
        hcoord
    have := QuotientAddGroup.instT3Space (latticeInclusion (K := K)).range
    infer_instance

theorem torusCharacter_continuous [Module.Free ℤ K] [Module.Finite ℤ K] (gamma : K →+ ℤ)   :
    Continuous (torusCharacter gamma) ∧ IsClosed ((torusCharacter gamma).ker : Set (LatticeTorus K)) := by
  have := addCircle_one_t2Space
  refine ⟨torusCharacter_continuous' gamma, ?_⟩
  rw [AddMonoidHom.coe_ker]
  exact isClosed_singleton.preimage (torusCharacter_continuous' gamma)

theorem torusQuotientHomeomorph_mk [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L] (E : MarkedExtension G K L I)
      (x : LatticeTorus L) :
    torusQuotientHomeomorph E (QuotientAddGroup.mk x) = torusCharacter E.rightHom x := rfl

theorem torus_splitting_shear [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L] (E : MarkedExtension G K L I)
      (s : L) (hs : E.rightHom s = 1) (t : K)
    (hs' : E.rightHom (s + E.inl t) = 1) (y : RealSpace K) (r : ℝ) :
    torusProductHomeomorph E (s + E.inl t) hs'
      (torusMk (y-r • latticeInclusion t),(r : AddCircle (1 : ℝ))) =
      torusProductHomeomorph E s hs (torusMk y,(r : AddCircle (1 : ℝ))) := by
  rw [torusProductHomeomorph_mk, torusProductHomeomorph_mk]
  congr 1
  rw [map_sub, map_smul, realMap_latticeInclusion, map_add, smul_add]
  abel

end MarkedLatticeExtension

open scoped TensorProduct

open CategoryTheory Topology

namespace MarkedLatticeExtension

universe u v w

variable {G K L I : Type u} [Group G] [AddCommGroup K] [AddCommGroup L]

variable {R : Type v} [CommRing R] {M M' : Type u}
    [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M']

theorem affine_circle_action [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) (gamma : K →+ ℤ)
    (hinv : ∀ i k, gamma (D.linear i k) = gamma k) (i : Fin 2) (x : LatticeTorus K) :
    torusCharacter gamma (affineTorusAction D (cyclicGenerator D.order i) x) =
      torusCharacter gamma x + ((gamma (D.vector i) : ℝ) / D.order i : ℝ) := by
  obtain ⟨y, rfl⟩ := torusMk_surjective x
  rw [(affine_action_formulas D).2.2.1 i y, torusCharacter_mk, torusCharacter_mk, map_add,
    realCharacter_realEquiv gamma _ (hinv i), affineShift, map_smul,
    realCharacter_latticeInclusion, smul_eq_mul, ← div_eq_inv_mul]
  rfl

theorem torus_character_fibres [Module.Free ℤ K] [Module.Finite ℤ K] (gamma : K →+ ℤ) (x y : LatticeTorus K) :
    torusCharacter gamma x = torusCharacter gamma y ↔ x-y ∈ (torusCharacter gamma).ker := by
  rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]

theorem realCharacter_zsmul [Module.Free ℤ K] [Module.Finite ℤ K] (n : ℤ) (gamma : K →+ ℤ)
    (x : RealSpace K) : realCharacter (n • gamma) x = n * realCharacter gamma x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r k =>
    rw [realCharacter_tmul, realCharacter_tmul, AddMonoidHom.smul_apply, smul_eq_mul]
    push_cast
    ring
  | add x y hx hy => rw [map_add, map_add, hx, hy, mul_add]

theorem torusCharacter_natSmul [Module.Free ℤ K] [Module.Finite ℤ K] (d : ℕ) (gamma : K →+ ℤ)
    (x : LatticeTorus K) :
    torusCharacter ((d : ℤ) • gamma) x = d • torusCharacter gamma x := by
  obtain ⟨y, rfl⟩ := torusMk_surjective x
  rw [torusCharacter_mk, torusCharacter_mk, realCharacter_zsmul, Int.cast_natCast,
    ← nsmul_eq_mul]
  rfl

/-- A real vector space `ℝ ⊗ K` is connected. -/
instance realSpace_connectedSpace : ConnectedSpace (RealSpace K) where
  isPreconnected_univ := isPreconnected_of_forall 0 fun y _ =>
    ⟨Set.range (fun r : ℝ => r • y), Set.subset_univ _, ⟨0, zero_smul _ _⟩, ⟨1, one_smul _ _⟩,
      isPreconnected_range (continuous_smul.comp (continuous_id.prodMk continuous_const))⟩
  toNonempty := ⟨0⟩

theorem realCharacter_realMap_ker [Module.Free ℤ K] [Module.Finite ℤ K] (gamma : K →+ ℤ)
    (z : RealSpace gamma.ker) : realCharacter gamma (realMap gamma.ker.subtype z) = 0 := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul r k =>
    rw [realMap_apply_tmul, realCharacter_tmul, AddSubgroup.coe_subtype, k.2, Int.cast_zero,
      mul_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

theorem torusCharacter_ker_connected [Module.Free ℤ K] [Module.Finite ℤ K] (gamma : K →+ ℤ)
    (s : K) (hs : gamma s = 1) :
    IsConnected ((torusCharacter gamma).ker : Set (LatticeTorus K)) := by
  let p : K →+ gamma.ker :=
    { toFun := fun k => ⟨k - gamma k • s, by
        rw [AddMonoidHom.mem_ker, map_sub, map_zsmul, hs, smul_eq_mul, mul_one, sub_self]⟩
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp [add_smul]; abel }
  have hp : ∀ y : RealSpace K, realMap gamma.ker.subtype (realMap p y) =
      y - realCharacter gamma y • latticeInclusion s := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul r k =>
      rw [realMap_apply_tmul, realMap_apply_tmul, realCharacter_tmul, latticeInclusion_apply,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one,
        show r * (gamma k : ℝ) = gamma k • r by rw [zsmul_eq_mul, mul_comm],
        TensorProduct.smul_tmul, ← TensorProduct.tmul_sub]
      rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, add_smul]; abel
  have : ((torusCharacter gamma).ker : Set (LatticeTorus K)) =
      Set.range (fun z : RealSpace gamma.ker => torusMk (realMap gamma.ker.subtype z)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, rfl⟩ := torusMk_surjective x
      have hx' : ((realCharacter gamma y : ℝ) : AddCircle (1 : ℝ)) = 0 := hx
      obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 hx'
      refine ⟨realMap p y, ?_⟩
      change torusMk (realMap gamma.ker.subtype (realMap p y)) = torusMk y
      rw [hp, map_sub, ← hn, smul_assoc, one_smul, ← map_zsmul, torusMk_latticeInclusion,
        sub_zero]
    · rintro ⟨z, rfl⟩
      change ((realCharacter gamma (realMap gamma.ker.subtype z) : ℝ) : AddCircle (1 : ℝ)) = 0
      rw [realCharacter_realMap_ker]
      rfl
  rw [this]
  exact isConnected_range (torusMk_continuous.comp (realMap_continuous _))

theorem nonprimitive_kernel_components [Module.Free ℤ K] [Module.Finite ℤ K]  
    (gamma : K →+ ℤ) (hgamma : Function.Surjective gamma) (d : ℕ) (hd : 0 < d) :
    Nat.card (ConnectedComponents ((torusCharacter ((d : ℤ) • gamma)).ker)) = d ∧
    (ConnectedSpace ((torusCharacter ((d : ℤ) • gamma)).ker) ↔ d = 1) := by
  have := addCircle_one_t2Space
  obtain ⟨s, hs⟩ := hgamma 1
  set X := (torusCharacter ((d : ℤ) • gamma)).ker with hX
  let ψ : X → AddCircle (1 : ℝ) := fun x => torusCharacter gamma x
  have hψc : Continuous ψ := (torusCharacter_continuous' gamma).comp continuous_subtype_val
  have hψd : ∀ x : X, d • ψ x = 0 := fun x => by
    have h := x.2
    change torusCharacter ((d : ℤ) • gamma) x = 0 at h
    rwa [torusCharacter_natSmul] at h
  have hK := torusCharacter_ker_connected gamma s hs
  have hsame : ∀ x y : X, ψ x = ψ y → connectedComponent y = connectedComponent x := by
    intro x y hxy
    have hS : IsPreconnected ((fun w => (x : LatticeTorus K) + w) ''
        ((torusCharacter gamma).ker : Set (LatticeTorus K))) :=
      hK.isPreconnected.image _ (continuous_const.add continuous_id).continuousOn
    have hsub : ((fun w => (x : LatticeTorus K) + w) ''
        ((torusCharacter gamma).ker : Set (LatticeTorus K))) ⊆ (X : Set (LatticeTorus K)) := by
      rintro _ ⟨w, hw, rfl⟩
      change torusCharacter ((d : ℤ) • gamma) ((x : LatticeTorus K) + w) = 0
      rw [map_add, torusCharacter_natSmul d gamma w, show torusCharacter gamma w = 0 from hw,
        smul_zero, add_zero]
      exact x.2
    have hy : (y : LatticeTorus K) ∈ (fun w => (x : LatticeTorus K) + w) ''
        ((torusCharacter gamma).ker : Set (LatticeTorus K)) :=
      ⟨(y : LatticeTorus K) - x, by
        change torusCharacter gamma ((y : LatticeTorus K) - x) = 0
        rw [map_sub]
        exact sub_eq_zero.2 hxy.symm, add_sub_cancel _ _⟩
    have h1 := hS.subset_connectedComponentIn (x := (x : LatticeTorus K))
      ⟨0, zero_mem _, add_zero _⟩ hsub
    rw [connectedComponentIn_eq_image x.2] at h1
    obtain ⟨y', hy', hyy'⟩ := h1 hy
    have : y' = y := Subtype.ext hyy'
    rw [← this]
    exact (connectedComponent_eq hy').symm
  have hfin := AddCircle.finite_torsion (1 : ℝ) hd
  have hclopen : ∀ c, IsClopen (ψ ⁻¹' {c}) := by
    intro c
    refine ⟨isClosed_singleton.preimage hψc, ?_⟩
    have hcl : IsClosed (ψ ⁻¹' ({u : AddCircle (1 : ℝ) | d • u = 0} \ {c})) :=
      (hfin.subset Set.sdiff_subset).isClosed.preimage hψc
    convert hcl.isOpen_compl using 1
    ext x
    simp [hψd x]
  have hcomp : ∀ x : X, connectedComponent x = ψ ⁻¹' {ψ x} := by
    intro x
    apply Set.Subset.antisymm
    · exact (hclopen (ψ x)).connectedComponent_subset rfl
    · intro y hy
      rw [← hsame x y (show ψ y = ψ x from hy).symm]
      exact mem_connectedComponent
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  let pt : ℕ → X := fun m => ⟨torusMk (((m : ℝ) / d) • latticeInclusion s), by
    change ((realCharacter ((d : ℤ) • gamma) (((m : ℝ) / d) • latticeInclusion s) : ℝ) :
      AddCircle (1 : ℝ)) = 0
    rw [map_smul, realCharacter_zsmul, realCharacter_latticeInclusion, hs, smul_eq_mul]
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨m, by field_simp; simp⟩⟩
  have hψpt : ∀ m, ψ (pt m) = (((m : ℝ) / d : ℝ) : AddCircle (1 : ℝ)) := fun m => by
    change ((realCharacter gamma (((m : ℝ) / d) • latticeInclusion s) : ℝ) : AddCircle (1 : ℝ)) = _
    rw [map_smul, realCharacter_latticeInclusion, hs, smul_eq_mul, Int.cast_one, mul_one]
  have hinj : ∀ m m', m < d → m' < d → ψ (pt m) = ψ (pt m') → m = m' := by
    intro m m' hm hm' h
    rw [hψpt, hψpt] at h
    have hmem : ∀ n, n < d → (n : ℝ) / d ∈ Set.Ico (0 : ℝ) (0 + 1) := fun n hn =>
      ⟨by positivity, by rw [zero_add, div_lt_one (by positivity)]; exact_mod_cast hn⟩
    have := (AddCircle.coe_eq_coe_iff_of_mem_Ico (hmem m hm) (hmem m' hm')).1 h
    rw [div_left_inj' hd0] at this
    exact_mod_cast this
  have hsurj : ∀ x : X, ∃ m < d, ψ x = ψ (pt m) := by
    intro x
    obtain ⟨m, hm, hx⟩ := (AddCircle.nsmul_eq_zero_iff hd).1 (hψd x)
    refine ⟨m, hm, ?_⟩
    rw [hψpt, ← hx, mul_one]
  let F : Fin d → ConnectedComponents X := fun m => ConnectedComponents.mk (pt m)
  have hF : Function.Bijective F := by
    constructor
    · intro m m' h
      have h1 := ConnectedComponents.coe_eq_coe.1 h
      have hmem : pt m' ∈ connectedComponent (pt m) := h1 ▸ mem_connectedComponent
      rw [hcomp] at hmem
      exact Fin.ext (hinj m' m m'.2 m.2 hmem).symm
    · intro c
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨m, hm, hx⟩ := hsurj x
      exact ⟨⟨m, hm⟩, ConnectedComponents.coe_eq_coe.2 (hsame x (pt m) hx)⟩
  refine ⟨by rw [← Nat.card_eq_of_bijective F hF, Nat.card_eq_fintype_card, Fintype.card_fin], ?_⟩
  constructor
  · intro hconn
    by_contra hd1
    have hmem : pt 1 ∈ connectedComponent (pt 0) :=
      (PreconnectedSpace.connectedComponent_eq_univ (pt 0)) ▸ Set.mem_univ _
    rw [hcomp] at hmem
    have := hinj 1 0 (by omega) hd hmem
    omega
  · rintro rfl
    rw [connectedSpace_iff_connectedComponent]
    refine ⟨pt 0, Set.eq_univ_of_forall fun x => ?_⟩
    rw [hcomp]
    obtain ⟨m, hm, hx⟩ := hsurj x
    have : m = 0 := by omega
    subst this
    exact hx

end MarkedLatticeExtension

open scoped TensorProduct

open CategoryTheory Topology

namespace MarkedLatticeExtension

universe u v w

variable {G K L I : Type u} [Group G] [AddCommGroup K] [AddCommGroup L]

variable {R : Type v} [CommRing R] {M M' : Type u}
    [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M']

/-- The quotient `0 → K/S → L/S → ℤ → 0` of an extension by a subgroup of the kernel. -/
def quotientSequence (E : MarkedExtension G K L I) (S : AddSubgroup K) :
    AddGroupExtension (K ⧸ S) (L ⧸ S.map E.inl) ℤ where
  inl := QuotientAddGroup.map S (S.map E.inl) E.inl (fun k hk => AddSubgroup.mem_map_of_mem _ hk)
  rightHom := QuotientAddGroup.lift (S.map E.inl) E.rightHom (by
    rintro _ ⟨k, -, rfl⟩
    exact E.rightHom_inl k)
  inl_injective := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    induction q using QuotientAddGroup.induction_on with
    | H k =>
      change (QuotientAddGroup.mk (E.inl k) : L ⧸ S.map E.inl) = 0 at hq
      rw [QuotientAddGroup.eq_zero_iff] at hq
      obtain ⟨k', hk', h⟩ := hq
      rw [QuotientAddGroup.eq_zero_iff]
      rwa [← E.inl_injective h]
  range_inl_eq_ker_rightHom := by
    ext q
    induction q using QuotientAddGroup.induction_on with
    | H x =>
      constructor
      · rintro ⟨q', hq'⟩
        induction q' using QuotientAddGroup.induction_on with
        | H k =>
          rw [← hq', AddMonoidHom.mem_ker]
          exact E.rightHom_inl k
      · intro hx
        change E.rightHom x = 0 at hx
        have hx' : x ∈ E.rightHom.ker := hx
        rw [← E.range_inl_eq_ker_rightHom] at hx'
        obtain ⟨k, rfl⟩ := hx'
        exact ⟨QuotientAddGroup.mk k, rfl⟩
  rightHom_surjective n := by
    obtain ⟨x, hx⟩ := E.rightHom_surjective n
    exact ⟨QuotientAddGroup.mk x, hx⟩

/-- The splitting `(K/S) × ℤ ≃ L/S`, `([k], n) ↦ [k + n s]`. -/
def quotientSplitEquiv (E : MarkedExtension G K L I) (S : AddSubgroup K)
    (s : L) (hs : E.rightHom s = 1) : ((K ⧸ S) × ℤ) ≃+ (L ⧸ S.map E.inl) :=
  AddEquiv.ofBijective ((quotientSequence E S).inl.comp (AddMonoidHom.fst _ _) +
      (zmultiplesHom _ (QuotientAddGroup.mk s : L ⧸ S.map E.inl)).comp (AddMonoidHom.snd _ _)) (by
    constructor
    · rw [injective_iff_map_eq_zero]
      rintro ⟨a, n⟩ h
      change (quotientSequence E S).inl a + n • (QuotientAddGroup.mk s : L ⧸ S.map E.inl) = 0 at h
      have hn := congrArg (quotientSequence E S).rightHom h
      rw [map_add, map_zsmul, AddGroupExtension.rightHom_inl, map_zero] at hn
      change 0 + n • E.rightHom s = 0 at hn
      rw [hs, zero_add, smul_eq_mul, mul_one] at hn
      subst hn
      rw [zero_smul, add_zero] at h
      rw [(quotientSequence E S).inl_injective (h.trans (map_zero _).symm)]
      rfl
    · intro q
      induction q using QuotientAddGroup.induction_on with
      | H x =>
        refine ⟨(QuotientAddGroup.mk ((splitEquiv E s hs).symm x).1,
          ((splitEquiv E s hs).symm x).2), ?_⟩
        conv_rhs => rw [← (splitEquiv E s hs).apply_symm_apply x]
        change (QuotientAddGroup.mk (E.inl ((splitEquiv E s hs).symm x).1) : L ⧸ S.map E.inl) +
            ((splitEquiv E s hs).symm x).2 • QuotientAddGroup.mk s =
          QuotientAddGroup.mk (E.inl ((splitEquiv E s hs).symm x).1 +
            ((splitEquiv E s hs).symm x).2 • s)
        rw [QuotientAddGroup.mk_add, QuotientAddGroup.mk_zsmul])

theorem quotientSequence_formulas (E : MarkedExtension G K L I) (S : AddSubgroup K)
    (s : L) (hs : E.rightHom s = 1) :
    (∀ x, (quotientSequence E S).rightHom (QuotientAddGroup.mk x) = E.rightHom x) ∧
    (∀ k, (quotientSequence E S).inl (QuotientAddGroup.mk k) = QuotientAddGroup.mk (E.inl k)) ∧
    (∀ k n, quotientSplitEquiv E S s hs (QuotientAddGroup.mk k,n) =
      QuotientAddGroup.mk (E.inl k + n • s)) := by
  refine ⟨fun x => rfl, fun k => rfl, fun k n => ?_⟩
  change (QuotientAddGroup.mk (E.inl k) : L ⧸ S.map E.inl) + n • QuotientAddGroup.mk s = _
  rw [QuotientAddGroup.mk_add, QuotientAddGroup.mk_zsmul]

/-- The action induced on a quotient by an invariant subgroup. -/
def quotientAddAction {K' : Type u} [AddCommGroup K'] (A : G →* Aut K') (S : AddSubgroup K')
    (hS : ∀ g k, k ∈ S → A g k ∈ S) : G →* Aut (K' ⧸ S) where
  toFun g :=
    { toFun := QuotientAddGroup.map S S (A g).toAddEquiv.toAddMonoidHom (fun k hk => hS g k hk)
      invFun := QuotientAddGroup.map S S (A g⁻¹).toAddEquiv.toAddMonoidHom
        (fun k hk => hS g⁻¹ k hk)
      map_add' := map_add _
      map_smul' := fun n x => map_zsmul _ n x
      left_inv := fun q => by
        induction q using QuotientAddGroup.induction_on with
        | H k =>
          change (QuotientAddGroup.mk (A g⁻¹ (A g k)) : K' ⧸ S) = QuotientAddGroup.mk k
          rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]
          rfl
      right_inv := fun q => by
        induction q using QuotientAddGroup.induction_on with
        | H k =>
          change (QuotientAddGroup.mk (A g (A g⁻¹ k)) : K' ⧸ S) = QuotientAddGroup.mk k
          rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
          rfl }
  map_one' := by
    ext q
    induction q using QuotientAddGroup.induction_on with
    | H k =>
      change (QuotientAddGroup.mk (A 1 k) : K' ⧸ S) = QuotientAddGroup.mk k
      rw [map_one]
      rfl
  map_mul' g h := by
    ext q
    induction q using QuotientAddGroup.induction_on with
    | H k =>
      change (QuotientAddGroup.mk (A (g * h) k) : K' ⧸ S) = QuotientAddGroup.mk (A g (A h k))
      rw [map_mul, LinearEquiv.mul_apply]

/-- The quotient of a marked extension by an invariant subgroup of its kernel. -/
def quotientMarkedExtension (E : MarkedExtension G K L I) (S : AddSubgroup K)
    (hS : ∀ g k, k ∈ S → E.R g k ∈ S) :
    MarkedExtension G (K ⧸ S) (L ⧸ S.map E.inl) I where
  toAddGroupExtension := quotientSequence E S
  R := quotientAddAction E.R S hS
  A := quotientAddAction E.A (S.map E.inl) (by
    rintro g _ ⟨k, hk, rfl⟩
    exact ⟨E.R g k, hS g k hk, (E.inl_equivariant g k).symm⟩)
  inl_equivariant g q := by
    induction q using QuotientAddGroup.induction_on with
    | H k =>
      change (QuotientAddGroup.mk (E.A g (E.inl k)) : L ⧸ S.map E.inl) =
        QuotientAddGroup.mk (E.inl (E.R g k))
      rw [E.inl_equivariant]
  charge_invariant g q := by
    induction q using QuotientAddGroup.induction_on with
    | H x => exact E.charge_invariant g x
  mark i := QuotientAddGroup.mk (E.mark i)

theorem quotient_gauge (E : MarkedExtension G K L I) (S : AddSubgroup K)
    (s : L) (hs : E.rightHom s = 1) (t : K) (x : L) :
    (QuotientAddGroup.mk (((splitEquiv E s hs).symm x).1 - E.rightHom x • t) : K ⧸ S) =
      QuotientAddGroup.mk (((splitEquiv E s hs).symm x).1) - E.rightHom x • QuotientAddGroup.mk t := by
  rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_zsmul]

/-- The action induced on a quotient module by an invariant submodule. -/
def quotientModuleAction (A : G →* Aut K) (S : Submodule ℤ K)
    (hS : ∀ g k, k ∈ S → A g k ∈ S) : G →* Aut (K ⧸ S) where
  toFun g := LinearEquiv.ofLinearMap (S.mapQ S (A g).toLinearMap (fun k hk => hS g k hk))
    (S.mapQ S (A g⁻¹).toLinearMap (fun k hk => hS g⁻¹ k hk))
    (Submodule.linearMap_qext _ (LinearMap.ext fun k => by
      change S.mkQ (A g (A g⁻¹ k)) = S.mkQ k
      rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
      rfl))
    (Submodule.linearMap_qext _ (LinearMap.ext fun k => by
      change S.mkQ (A g⁻¹ (A g k)) = S.mkQ k
      rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]
      rfl))
  map_one' := by
    apply LinearEquiv.toLinearMap_injective
    apply Submodule.linearMap_qext
    apply LinearMap.ext
    intro k
    change S.mkQ (A 1 k) = S.mkQ k
    rw [map_one]
    rfl
  map_mul' g h := by
    apply LinearEquiv.toLinearMap_injective
    apply Submodule.linearMap_qext
    apply LinearMap.ext
    intro k
    change S.mkQ (A (g * h) k) = S.mkQ (A g (A h k))
    rw [map_mul, LinearEquiv.mul_apply]

theorem quotientModuleAction_mk (A : G →* Aut K) (S : Submodule ℤ K)
    (hS : ∀ g k, k ∈ S → A g k ∈ S) (g : G) (k : K) :
    quotientModuleAction A S hS g (S.mkQ k) = S.mkQ (A g k) := rfl

theorem quotientMarkedExtension_formulas (E : MarkedExtension G K L I) (S : AddSubgroup K)
    (hS : ∀ g k, k ∈ S → E.R g k ∈ S) :
    (quotientMarkedExtension E S hS).toAddGroupExtension = quotientSequence E S ∧
    (∀ i, (quotientMarkedExtension E S hS).mark i = QuotientAddGroup.mk (E.mark i)) ∧
    (∀ g x, (quotientMarkedExtension E S hS).A g (QuotientAddGroup.mk x) = QuotientAddGroup.mk (E.A g x)) ∧
    (∀ g k, (quotientMarkedExtension E S hS).R g (QuotientAddGroup.mk k) = QuotientAddGroup.mk (E.R g k)) :=
  ⟨rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

end MarkedLatticeExtension

open scoped TensorProduct

open CategoryTheory Topology

namespace MarkedLatticeExtension

universe u v w

variable {G K L I : Type u} [Group G] [AddCommGroup K] [AddCommGroup L]

variable {R : Type v} [CommRing R] {M M' : Type u}
    [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M']

/-- The translations by the kernel of an invariant character. -/
def characterKernelTranslations [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) (gamma : K →+ ℤ)
    (hinv : ∀ i k, gamma (D.linear i k) = gamma k) : Subgroup (Deck D) where
  carrier := {x | ∃ k : K, gamma k = 0 ∧ x = translation D (Multiplicative.ofAdd k)}
  one_mem' := ⟨0, map_zero gamma, by rw [ofAdd_zero, map_one]⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, by rw [map_add, ha, hb, add_zero], by rw [ofAdd_add, map_mul]⟩
  inv_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨-a, by rw [map_neg, ha, neg_zero], by rw [ofAdd_neg, map_inv]⟩

theorem characterKernelTranslations_mem [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) (gamma : K →+ ℤ)
    (hinv : ∀ i k, gamma (D.linear i k) = gamma k) (x : Deck D) :
    x ∈ characterKernelTranslations D gamma hinv ↔
      ∃ k : K, gamma k = 0 ∧ x = translation D (Multiplicative.ofAdd k) := Iff.rfl

/-- The translations by the kernel of an invariant character form a normal subgroup. -/
instance characterKernelTranslations_normal [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) (gamma : K →+ ℤ)
    (hinv : ∀ i k, gamma (D.linear i k) = gamma k) :
    (characterKernelTranslations D gamma hinv).Normal where
  conj_mem := by
    rintro _ ⟨k, hk, rfl⟩ g
    exact ⟨latticeAction D g.base k, by rw [gamma_latticeAction D gamma hinv, hk],
      deck_conjugation D g k⟩

theorem mk_translation_eq [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K)
    (gamma : K →+ ℤ) (hinv : ∀ i k, gamma (D.linear i k) = gamma k) (k k' : K)
    (h : gamma k = gamma k') :
    (QuotientGroup.mk (translation D (Multiplicative.ofAdd k)) :
      Deck D ⧸ characterKernelTranslations D gamma hinv) =
      QuotientGroup.mk (translation D (Multiplicative.ofAdd k')) := by
  rw [QuotientGroup.eq]
  refine ⟨-k + k', by rw [map_add, map_neg, h, neg_add_cancel], ?_⟩
  rw [← map_inv, ← map_mul, ← ofAdd_neg, ← ofAdd_add]

/-- A chosen vector of charge one for a surjective character. -/
def characterOne (gamma : K →+ ℤ) (hgamma : Function.Surjective gamma) : K := (hgamma 1).choose

theorem characterOne_spec (gamma : K →+ ℤ) (hgamma : Function.Surjective gamma) :
    gamma (characterOne gamma hgamma) = 1 := (hgamma 1).choose_spec

/-- The central quotient of the deck group by the translations in the kernel of a primitive
invariant character, as an extension of the free product by `ℤ`. -/
def centralDeckExtension [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) 
    (gamma : K →+ ℤ) (hgamma : Function.Surjective gamma)
    (hinv : ∀ i k, gamma (D.linear i k) = gamma k) :
    GroupExtension (Multiplicative ℤ) (Deck D ⧸ characterKernelTranslations D gamma hinv)
      (CyclicFreeProduct D.order) where
  inl := (QuotientGroup.mk' _).comp ((translation D).comp
    (AddMonoidHom.toMultiplicative (zmultiplesHom K (characterOne gamma hgamma))))
  rightHom := QuotientGroup.lift _ (deckProjection D) (by
    rintro _ ⟨k, -, rfl⟩
    rfl)
  inl_injective := by
    rw [injective_iff_map_eq_one]
    intro n hn
    change (QuotientGroup.mk (translation D (Multiplicative.ofAdd
      (Multiplicative.toAdd n • characterOne gamma hgamma))) :
        Deck D ⧸ characterKernelTranslations D gamma hinv) = 1 at hn
    rw [QuotientGroup.eq_one_iff] at hn
    obtain ⟨k, hk, he⟩ := hn
    have := Multiplicative.ofAdd.injective ((deckExtension D).inl_injective he)
    have h2 := congrArg gamma this
    rw [map_zsmul, characterOne_spec, hk, smul_eq_mul, mul_one] at h2
    exact Multiplicative.toAdd.injective h2
  range_inl_eq_ker_rightHom := by
    ext q
    induction q using QuotientGroup.induction_on with
    | H x =>
      constructor
      · rintro ⟨n, hn⟩
        rw [← hn]
        rfl
      · intro hx
        obtain ⟨k, rfl⟩ := deck_translation_of_base D x hx
        refine ⟨Multiplicative.ofAdd (gamma k), ?_⟩
        change (QuotientGroup.mk (translation D (Multiplicative.ofAdd
          (gamma k • characterOne gamma hgamma))) :
            Deck D ⧸ characterKernelTranslations D gamma hinv) = _
        apply mk_translation_eq
        rw [map_zsmul, characterOne_spec, smul_eq_mul, mul_one]
  rightHom_surjective g := by
    obtain ⟨x, hx⟩ := (deckExtension D).rightHom_surjective g
    exact ⟨QuotientGroup.mk x, hx⟩

/-- The relations `[c, r_i] = 1` and `r_i^{m_i} = c^{ℓ_i}`. -/
def centralRelators (m : Fin 2 → ℕ) (ell : Fin 2 → ℤ) : Set (FreeGroup (Option (Fin 2))) :=
  {r | (∃ i, r = FreeGroup.of none * FreeGroup.of (some i) *
    (FreeGroup.of none)⁻¹ * (FreeGroup.of (some i))⁻¹) ∨
    ∃ i, r = FreeGroup.of (some i) ^ m i * (FreeGroup.of none ^ ell i)⁻¹}

theorem centralDeck_central [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) 
    (gamma : K →+ ℤ) (hgamma : Function.Surjective gamma)
    (hinv : ∀ i k, gamma (D.linear i k) = gamma k) :
    (centralDeckExtension D gamma hgamma hinv).inl.range ≤ Subgroup.center _ := by
  rintro _ ⟨n, rfl⟩
  rw [Subgroup.mem_center_iff]
  intro q
  induction q using QuotientGroup.induction_on with
  | H x =>
    change (QuotientGroup.mk x : Deck D ⧸ characterKernelTranslations D gamma hinv) *
      QuotientGroup.mk (translation D (Multiplicative.ofAdd
        (Multiplicative.toAdd n • characterOne gamma hgamma))) =
      QuotientGroup.mk (translation D (Multiplicative.ofAdd
        (Multiplicative.toAdd n • characterOne gamma hgamma))) * QuotientGroup.mk x
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
      ← inv_mul_cancel_right (x * _) x, deck_conjugation, QuotientGroup.mk_mul,
      QuotientGroup.mk_mul]
    congr 1
    apply mk_translation_eq
    rw [gamma_latticeAction D gamma hinv]

theorem centralCharge_mk [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K)
    (gamma : K →+ ℤ) (hgamma : Function.Surjective gamma)
    (hinv : ∀ i k, gamma (D.linear i k) = gamma k) (k : K) :
    (centralDeckExtension D gamma hgamma hinv).inl (Multiplicative.ofAdd (gamma k)) =
      QuotientGroup.mk (translation D (Multiplicative.ofAdd k)) := by
  change (QuotientGroup.mk (translation D (Multiplicative.ofAdd
    (gamma k • characterOne gamma hgamma))) :
      Deck D ⧸ characterKernelTranslations D gamma hinv) = _
  apply mk_translation_eq
  rw [map_zsmul, characterOne_spec, smul_eq_mul, mul_one]

/-- The images of the generators `c` and `r_i` in the central quotient. -/
def centralGenerators [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K)
    (gamma : K →+ ℤ) (hgamma : Function.Surjective gamma)
    (hinv : ∀ i k, gamma (D.linear i k) = gamma k) :
    Option (Fin 2) → Deck D ⧸ characterKernelTranslations D gamma hinv :=
  fun o => o.elim (QuotientGroup.mk (translation D (Multiplicative.ofAdd
    (characterOne gamma hgamma)))) (fun i => QuotientGroup.mk (finiteLift D i))

theorem centralGenerators_relators [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K)
    (gamma : K →+ ℤ) (hgamma : Function.Surjective gamma)
    (hinv : ∀ i k, gamma (D.linear i k) = gamma k) :
    ∀ r ∈ centralRelators D.order (fun i => gamma (D.vector i)),
      FreeGroup.lift (centralGenerators D gamma hgamma hinv) r = 1 := by
  have hc : centralGenerators D gamma hgamma hinv none =
      (centralDeckExtension D gamma hgamma hinv).inl (Multiplicative.ofAdd 1) := by
    rw [← characterOne_spec gamma hgamma, centralCharge_mk]
    rfl
  rintro r (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    rw [hc, mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
    exact (Subgroup.mem_center_iff.1 (centralDeck_central D gamma hgamma hinv ⟨_, rfl⟩) _).symm
  · simp only [map_mul, map_inv, map_pow, map_zpow, FreeGroup.lift_apply_of]
    rw [hc, ← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one, centralCharge_mk, mul_inv_eq_one]
    change (QuotientGroup.mk (finiteLift D i) : Deck D ⧸ _) ^ D.order i = _
    rw [← QuotientGroup.mk_pow, deck_power]

/-- The presentation of the central quotient of the deck group. -/
def centralPresentation [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) 
    (gamma : K →+ ℤ) (hgamma : Function.Surjective gamma)
    (hinv : ∀ i k, gamma (D.linear i k) = gamma k) :
    PresentedGroup (centralRelators D.order (fun i => gamma (D.vector i))) ≃*
      (Deck D ⧸ characterKernelTranslations D gamma hinv) :=
  MulEquiv.ofBijective (PresentedGroup.toGroup (centralGenerators_relators D gamma hgamma hinv)) (by
    set φ := PresentedGroup.toGroup (centralGenerators_relators D gamma hgamma hinv)
    set P := PresentedGroup (centralRelators D.order (fun i => gamma (D.vector i)))
    have hφ : ∀ o, φ (PresentedGroup.of o) = centralGenerators D gamma hgamma hinv o :=
      fun o => PresentedGroup.toGroup.of _
    have hrel : ∀ r ∈ centralRelators D.order (fun i => gamma (D.vector i)),
        PresentedGroup.mk _ r = (1 : P) := fun r hr => PresentedGroup.one_of_mem hr
    let c : P := PresentedGroup.of none
    have hcomm : ∀ i, c * PresentedGroup.of (some i) = PresentedGroup.of (some i) * c := by
      intro i
      have h := hrel _ (Or.inl ⟨i, rfl⟩)
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h
      exact h
    have hcentral : c ∈ Subgroup.center P := by
      have : Subgroup.closure (Set.range (PresentedGroup.of (rels :=
          centralRelators D.order (fun i => gamma (D.vector i))))) ≤ Subgroup.centralizer {c} := by
        rw [Subgroup.closure_le]
        rintro _ ⟨(_ | i), rfl⟩
        · exact Subgroup.mem_centralizer_singleton_iff.2 rfl
        · exact Subgroup.mem_centralizer_singleton_iff.2 (hcomm i).symm
      rw [PresentedGroup.closure_range_of] at this
      rw [Subgroup.mem_center_iff]
      intro g
      exact (Subgroup.mem_centralizer_singleton_iff.1 (this (Subgroup.mem_top g)))
    have hpow : ∀ i, (PresentedGroup.of (some i) : P) ^ D.order i = c ^ gamma (D.vector i) := by
      intro i
      have h := hrel _ (Or.inr ⟨i, rfl⟩)
      rw [map_mul, map_pow, map_inv, map_zpow, mul_inv_eq_one] at h
      exact h
    let Z : Subgroup P := Subgroup.zpowers c
    have hZ : Z.Normal := ⟨by
      rintro _ ⟨n, rfl⟩ g
      refine ⟨n, ?_⟩
      change c ^ n = g * c ^ n * g⁻¹
      rw [Subgroup.mem_center_iff.1 (Subgroup.zpow_mem _ hcentral n) g, mul_inv_cancel_right]⟩
    let ψ : CyclicFreeProduct D.order →* P ⧸ Z :=
      Monoid.CoprodI.lift fun i => cyclicLift (D.order i)
        (QuotientGroup.mk (PresentedGroup.of (some i))) (by
          rw [← QuotientGroup.mk_pow, hpow, QuotientGroup.eq_one_iff]
          exact ⟨_, rfl⟩)
    have hcomp : ψ.comp ((centralDeckExtension D gamma hgamma hinv).rightHom.comp φ) =
        QuotientGroup.mk' Z := by
      apply PresentedGroup.ext
      rintro (_ | i)
      · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hφ]
        change ψ 1 = _
        rw [map_one, eq_comm, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        exact ⟨1, zpow_one c⟩
      · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hφ]
        change ψ (cyclicGenerator D.order i) = _
        rw [cyclicGenerator, Monoid.CoprodI.lift_of, cyclicLift_generator]
        rfl
    have hc' : φ c = (centralDeckExtension D gamma hgamma hinv).inl (Multiplicative.ofAdd 1) := by
      rw [hφ, ← characterOne_spec gamma hgamma, centralCharge_mk]
      rfl
    have hφc : ∀ n : ℤ, φ (c ^ n) = (centralDeckExtension D gamma hgamma hinv).inl
        (Multiplicative.ofAdd n) := by
      intro n
      rw [map_zpow, hc', ← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]
    constructor
    · rw [injective_iff_map_eq_one]
      intro g hg
      have h1 : QuotientGroup.mk' Z g = 1 := by
        rw [← hcomp, MonoidHom.comp_apply, MonoidHom.comp_apply, hg, map_one, map_one]
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1
      obtain ⟨n, rfl⟩ := h1
      change φ (c ^ n) = 1 at hg
      rw [hφc] at hg
      have hn := (centralDeckExtension D gamma hgamma hinv).inl_injective (hg.trans (map_one _).symm)
      have : n = 0 := Multiplicative.ofAdd.injective hn
      change c ^ n = 1
      rw [this, zpow_zero]
    · intro q
      suffices hq : q ∈ φ.range by exact hq
      induction q using QuotientGroup.induction_on with
      | H x =>
        obtain ⟨k, w, rfl⟩ := deck_normal_form_exists D x
        rw [QuotientGroup.mk_mul]
        refine mul_mem (MonoidHom.mem_range.2 ⟨c ^ gamma k, by rw [hφc, centralCharge_mk]⟩) ?_
        rw [liftedReducedWord, ← QuotientGroup.mk'_apply, map_list_prod]
        refine Subgroup.list_prod_mem φ.range ?_
        simp only [List.mem_map]
        rintro _ ⟨_, ⟨a, -, rfl⟩, rfl⟩
        exact MonoidHom.mem_range.2 ⟨PresentedGroup.of (some a.1) ^ a.2.toAdd.val, by
          rw [map_pow, hφ]; rfl⟩)

theorem centralPresentation_generators [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) 
    (gamma : K →+ ℤ) (hgamma : Function.Surjective gamma)
    (hinv : ∀ i k, gamma (D.linear i k) = gamma k) (s : K) (hs : gamma s = 1) :
    centralPresentation D gamma hgamma hinv (PresentedGroup.of none) =
      QuotientGroup.mk (translation D (Multiplicative.ofAdd s)) ∧
    (∀ i, centralPresentation D gamma hgamma hinv (PresentedGroup.of (some i)) =
      QuotientGroup.mk (finiteLift D i)) ∧
    (∀ k, (centralDeckExtension D gamma hgamma hinv).inl (Multiplicative.ofAdd (gamma k)) =
      QuotientGroup.mk (translation D (Multiplicative.ofAdd k))) ∧
    (∀ x, (centralDeckExtension D gamma hgamma hinv).rightHom (QuotientGroup.mk x) = x.base) := by
  refine ⟨?_, fun i => ?_, centralCharge_mk D gamma hgamma hinv, fun x => rfl⟩
  · rw [centralPresentation, MulEquiv.ofBijective_apply]
    refine (PresentedGroup.toGroup.of (centralGenerators_relators D gamma hgamma hinv)).trans ?_
    apply mk_translation_eq
    rw [characterOne_spec, hs]
  · rw [centralPresentation, MulEquiv.ofBijective_apply]
    exact PresentedGroup.toGroup.of (centralGenerators_relators D gamma hgamma hinv)

end MarkedLatticeExtension
