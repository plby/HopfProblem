/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.PeriodFamily
import Lib.Geometry.Complex.PeriodQuotient
import Lib.Topology.Covering.DiagonalQuotient

/-!
# Arbitrary discrete subgroups and the compactness counterexample

A discrete subgroup `D` of a normed group is uniformly separated
(`discrete_uniform_separation`), meets every compact set in a finite set
(`discrete_compact_intersection`), and acts properly by fibre translations on `B × V`
(`discrete_translation_proper`). The quotient of the period structure on `B × V` by an arbitrary
discrete subgroup is a complex manifold over `B` (`discreteAtlas`, `discrete_projection`); its
fibres `V ⧸ D` need not be compact: translating the second factor of `ℂ × ℂ` by `ℤ` is proper,
but the fibre over `0` is not compact (`compact_preimage_essential`).
-/

noncomputable section
universe u v w uB uE uV uW uF
open Set Function Topology Manifold
open scoped ContDiff ComplexConjugate
set_option autoImplicit false

namespace ComplexGeometry

section

/-- A discrete subgroup of a normed group is uniformly separated. -/
theorem discrete_uniform_separation {V : Type uV} [NormedAddCommGroup V]
    (D : AddSubgroup V) [DiscreteTopology D] :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x y : D, x ≠ y → ε ≤ dist (x : V) (y : V) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_discrete ({0} : Set D)) 0 rfl
  refine ⟨ε, hε, fun x y hxy => ?_⟩
  by_contra h
  push_neg at h
  have hmem : x - y ∈ Metric.ball (0 : D) ε := by
    rw [Metric.mem_ball, dist_zero_right]
    show ‖((x - y : D) : V)‖ < ε
    rw [AddSubgroup.coe_sub, ← dist_eq_norm]
    exact h
  have h0 : x - y = 0 := hball hmem
  exact hxy (sub_eq_zero.1 h0)

/-- A discrete subgroup meets every compact set in a finite set. -/
theorem discrete_compact_intersection {V : Type uV} [NormedAddCommGroup V]
    (D : AddSubgroup V) [DiscreteTopology D] (K : Set V) (hK : IsCompact K) :
    ((D : Set V) ∩ K).Finite := by
  have hD : IsClosed (D : Set V) := AddSubgroup.isClosed_of_discrete
  have hc : IsCompact ((D : Set V) ∩ K) := hK.inter_left hD
  have hd : DiscreteTopology ↥((D : Set V) ∩ K) := by
    haveI : DiscreteTopology (D : Set V) := inferInstanceAs (DiscreteTopology D)
    exact DiscreteTopology.of_subset inferInstance inter_subset_left
  exact hc.finite hd.isDiscrete

/-- Fibre translations by a discrete subgroup act properly on `B × V`. -/
theorem discrete_translation_proper {B : Type uB} [TopologicalSpace B]
    {V : Type uV} [NormedAddCommGroup V] (D : AddSubgroup V) [DiscreteTopology D]
    (K L : Set (B × V)) (hK : IsCompact K) (hL : IsCompact L) :
    {d : D | ((fun p : B × V => (p.1,p.2+d.val)) '' K ∩ L).Nonempty}.Finite := by
  let C : Set V := (fun x : (B × V) × (B × V) => x.1.2 - x.2.2) '' (L ×ˢ K)
  have hC : IsCompact C := (hL.prod hK).image (by fun_prop)
  have hfin := discrete_compact_intersection D C hC
  refine (hfin.preimage Subtype.val_injective.injOn).subset ?_
  rintro d ⟨_, ⟨p, hp, rfl⟩, hl⟩
  refine ⟨d.2, ⟨((p.1, p.2 + d.val), p), ⟨hl, hp⟩, ?_⟩⟩
  show p.2 + d.val - p.2 = d.val
  abel

end

section
variable {B : Type uB} [TopologicalSpace B]
variable {V : Type uV} [NormedAddCommGroup V]

/-- Translation of the second factor of `B × V` by the elements of a subgroup `D`. -/
@[instance_reducible]
def discreteTranslation (D : AddSubgroup V) : MulAction (Multiplicative D) (B × V) where
  smul g p := (p.1, p.2 + ((Multiplicative.toAdd g : D) : V))
  one_smul p := by
    show (p.1, p.2 + ((Multiplicative.toAdd (1 : Multiplicative D) : D) : V)) = p
    simp
  mul_smul g h p := by
    show (p.1, p.2 + ((Multiplicative.toAdd (g * h) : D) : V)) =
      (p.1, (p.2 + ((Multiplicative.toAdd h : D) : V)) + ((Multiplicative.toAdd g : D) : V))
    simp only [toAdd_mul, AddSubgroup.coe_add]
    rw [add_assoc, add_comm ((Multiplicative.toAdd g : D) : V)]

/-- The quotient covering `B × V → B × (V ⧸ D)` of a discrete subgroup. -/
theorem discrete_isQuotientCoveringMap (D : AddSubgroup V) [DiscreteTopology D] :
    letI := discreteTranslation (B := B) D
    IsQuotientCoveringMap (fun p : B × V => (p.1, D.toIntSubmodule.mkQ p.2))
      (Multiplicative D) := by
  letI := discreteTranslation (B := B) D
  have hf : IsAddQuotientCoveringMap (D.toIntSubmodule.mkQ : V → V ⧸ D.toIntSubmodule) D :=
    AddSubgroup.isAddQuotientCoveringMap_of_comm D DiscreteTopology.isDiscrete
  have hopen : IsOpenQuotientMap (D.toIntSubmodule.mkQ : V → V ⧸ D.toIntSubmodule) :=
    ⟨hf.surjective, hf.continuous, hf.isCoveringMap.isLocalHomeomorph.isOpenMap⟩
  have hvadd : ∀ (g : D) (y : V), g +ᵥ y = (g : V) + y := fun _ _ => rfl
  refine
    { toIsQuotientMap := (IsOpenQuotientMap.id.prodMap hopen).isQuotientMap
      continuous_const_smul := fun g =>
        continuous_fst.prodMk (continuous_snd.add continuous_const)
      apply_eq_iff_mem_orbit := ?_
      disjoint := ?_ }
  · intro e₁ e₂
    constructor
    · intro h
      have h₁ : e₁.1 = e₂.1 := (Prod.ext_iff.1 h).1
      obtain ⟨g, hg⟩ := hf.apply_eq_iff_mem_orbit.1 (Prod.ext_iff.1 h).2
      have hg : g +ᵥ e₂.2 = e₁.2 := hg
      refine ⟨Multiplicative.ofAdd g, ?_⟩
      show (e₂.1, e₂.2 + ((Multiplicative.toAdd (Multiplicative.ofAdd g) : D) : V)) = e₁
      rw [toAdd_ofAdd, add_comm, ← hvadd, hg, ← h₁]
    · rintro ⟨g, rfl⟩
      show (e₂.1, D.toIntSubmodule.mkQ (e₂.2 + ((Multiplicative.toAdd g : D) : V))) =
        (e₂.1, D.toIntSubmodule.mkQ e₂.2)
      rw [add_comm, ← hvadd, hf.map_vadd]
  · intro e
    obtain ⟨U, hU, hdisj⟩ := hf.disjoint e.2
    refine ⟨univ ×ˢ U, prod_mem_nhds Filter.univ_mem hU, ?_⟩
    rintro g ⟨_, ⟨x, hx, rfl⟩, hgx⟩
    have h := hdisj (Multiplicative.toAdd g)
      ⟨x.2 + ((Multiplicative.toAdd g : D) : V),
        ⟨x.2, hx.2, by show _ +ᵥ x.2 = _; rw [hvadd, add_comm]⟩, hgx.2⟩
    exact toAdd_eq_zero.1 h

end

section
variable {B : Type uB} [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
variable {a : Atlas E B} {R : RealForm V W} (P : HolomorphicPeriodFamily F a R)
variable (D : AddSubgroup V) [DiscreteTopology D]
include fdE fdV fdW fdF

/-- The complex structure on `B × (V ⧸ D)`: the quotient of the period structure on `B × V` by
the translations of `D`. -/
def discreteAtlas (P : HolomorphicPeriodFamily F a R) (D : AddSubgroup V) [DiscreteTopology D]
    [FiniteDimensional ℂ E] [FiniteDimensional ℝ V] [FiniteDimensional ℂ W]
    [FiniteDimensional ℂ F] : Atlas (E × F) (B × (V ⧸ D.toIntSubmodule)) :=
  letI := discreteTranslation (B := B) D
  quotientAtlas (vectorAtlas P) (discrete_isQuotientCoveringMap D)
    fun g => (constant_translation P _).1

theorem discrete_projection :
    Hol (discreteAtlas P D).charts a.charts Prod.fst ∧
    Hol (vectorAtlas P).charts (discreteAtlas P D).charts
      (fun p : B × V => (p.1,D.toIntSubmodule.mkQ p.2)) := by
  letI := discreteTranslation (B := B) D
  refine ⟨(quotient_hol_iff (vectorAtlas P) (discrete_isQuotientCoveringMap D)
    (fun g => (constant_translation P _).1) a Prod.fst).2 (vector_projection P).1, ?_⟩
  exact (quotient_locally_biholomorphic (vectorAtlas P)
    (discrete_isQuotientCoveringMap D) fun g => (constant_translation P _).1).1

end

section

theorem compact_preimage_essential :
    (∀ K L : Set (ℂ × ℂ), IsCompact K → IsCompact L →
      {k : ℤ | ((fun p : ℂ × ℂ => (p.1,p.2+(k : ℂ))) '' K ∩ L).Nonempty}.Finite) ∧
    Set.Infinite {k : ℤ | ((id : ℂ → ℂ) '' {0} ∩ {0}).Nonempty} ∧
    ¬ IsCompact ((Prod.fst : ℂ × ℂ → ℂ) ⁻¹' {0}) := by
  refine ⟨fun K L hK hL => ?_, ?_, ?_⟩
  · let C : Set ℂ := (fun x : (ℂ × ℂ) × (ℂ × ℂ) => x.1.2 - x.2.2) '' (L ×ˢ K)
    have hC : IsCompact C := (hL.prod hK).image (by fun_prop)
    obtain ⟨r, hr⟩ := hC.isBounded.subset_closedBall 0
    refine (Set.finite_Icc (-⌈r⌉) ⌈r⌉).subset ?_
    rintro k ⟨_, ⟨p, hp, rfl⟩, hl⟩
    have hkC : (k : ℂ) ∈ C := ⟨((p.1, p.2 + k), p), ⟨hl, hp⟩, by simp⟩
    have hk := hr hkC
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_intCast] at hk
    have hk' : |(k : ℝ)| ≤ (⌈r⌉ : ℝ) := hk.trans (Int.le_ceil r)
    rw [abs_le] at hk'
    constructor
    · have : ((-⌈r⌉ : ℤ) : ℝ) ≤ k := by push_cast; linarith
      exact_mod_cast this
    · exact_mod_cast hk'.2
  · have h : {k : ℤ | ((id : ℂ → ℂ) '' {0} ∩ {0}).Nonempty} = univ :=
      eq_univ_of_forall fun k => ⟨0, ⟨0, rfl, rfl⟩, rfl⟩
    rw [h]
    exact Set.infinite_univ
  · intro hc
    have himg := hc.image (continuous_snd : Continuous (Prod.snd : ℂ × ℂ → ℂ))
    have huniv : (Prod.snd : ℂ × ℂ → ℂ) '' ((Prod.fst : ℂ × ℂ → ℂ) ⁻¹' {0}) = univ :=
      eq_univ_of_forall fun z => ⟨(0, z), rfl, rfl⟩
    rw [huniv] at himg
    exact noncompact_univ ℂ himg

end

end ComplexGeometry

end
