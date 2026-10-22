/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Topology.MappingTorus.Basic

/-! # Integral defects of translations of affine mapping tori -/

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace ComplexGeometry
universe uV

/-- Commutation with one deck transformation implies commutation with every integer translate. -/
theorem mappingTorus_commute_deck {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X)
    (e : (ℝ × X) ≃ₜ (ℝ × X))
    (he : ∀ p, e (MappingTorus.deck f 1 p) = MappingTorus.deck f 1 (e p))
    (n : ℤ) (p : ℝ × X) : e (MappingTorus.deck f n p) = MappingTorus.deck f n (e p) := by
  have hneg (p : ℝ × X) : e (MappingTorus.deck f (-1) p) = MappingTorus.deck f (-1) (e p) := by
    apply (MappingTorus.deckHomeomorph f 1).injective
    change MappingTorus.deck f 1 (e (MappingTorus.deck f (-1) p)) = _
    rw [← he, ← MappingTorus.deck_add]
    change e (MappingTorus.deck f (1 + -1) p) =
      MappingTorus.deck f 1 (MappingTorus.deck f (-1) (e p))
    rw [← MappingTorus.deck_add]
    simp only [add_neg_cancel, MappingTorus.deck_zero]
  induction n using Int.induction_on generalizing p with
  | zero => simp only [MappingTorus.deck_zero]
  | succ n ih => rw [MappingTorus.deck_add, ih, he, MappingTorus.deck_add]
  | pred n ih =>
    rw [sub_eq_add_neg, MappingTorus.deck_add, ih, hneg, MappingTorus.deck_add]

/-- A cylinder homeomorphism commuting with the deck generator descends to the mapping torus. -/
def mappingTorusDescend {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X)
    (e : (ℝ × X) ≃ₜ (ℝ × X))
    (he : ∀ p, e (MappingTorus.deck f 1 p) = MappingTorus.deck f 1 (e p)) :
    MappingTorus.Torus f ≃ₜ MappingTorus.Torus f :=
  Homeomorph.Quotient.congr e (by
    intro p q
    change (∃ n, MappingTorus.deck f n p = q) ↔ ∃ n, MappingTorus.deck f n (e p) = e q
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨n, (mappingTorus_commute_deck f e he n p).symm⟩
    · rintro ⟨n, hn⟩
      refine ⟨n, e.injective ?_⟩
      rw [mappingTorus_commute_deck f e he, hn])

section
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable (Λ : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
variable (M : V ≃L[ℝ] V) (hM : ∀ x, x ∈ Λ ↔ M x ∈ Λ)

/-- The linear homeomorphism induced by a lattice-preserving real automorphism. -/
def latticeLinearHomeomorph (M : V ≃L[ℝ] V) (hM : ∀ x, x ∈ Λ ↔ M x ∈ Λ) :
    (V ⧸ Λ) ≃ₜ (V ⧸ Λ) :=
  Homeomorph.Quotient.congr M.toHomeomorph (by
    intro x y
    rw [Λ.quotientRel_def, Λ.quotientRel_def]
    change x - y ∈ Λ ↔ M x - M y ∈ Λ
    rw [← map_sub]
    exact hM (x-y))

/-- The linear quotient homeomorphism sends a class to the class of its image. -/
theorem latticeLinearHomeomorph_mk (x : V) :
    latticeLinearHomeomorph Λ M hM (Λ.mkQ x)=Λ.mkQ (M x) := rfl

omit [FiniteDimensional ℝ V] [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
/-- The induced linear homeomorphism preserves addition. -/
theorem latticeLinearHomeomorph_add (x y : V ⧸ Λ) :
    latticeLinearHomeomorph Λ M hM (x+y) =
      latticeLinearHomeomorph Λ M hM x + latticeLinearHomeomorph Λ M hM y := by
  obtain ⟨x, rfl⟩ := Λ.mkQ_surjective x
  obtain ⟨y, rfl⟩ := Λ.mkQ_surjective y
  change Λ.mkQ (M (x+y)) = Λ.mkQ (M x) + Λ.mkQ (M y)
  simp

/-- The affine homeomorphism of the torus with prescribed translation. -/
def affineLatticeHomeomorph (d : V) : (V ⧸ Λ) ≃ₜ (V ⧸ Λ) :=
  (latticeLinearHomeomorph Λ M hM).trans (Homeomorph.addRight (Λ.mkQ d))

/-- The mapping torus with affine positive monodromy. -/
def AffineMappingTorus (d : V) := MappingTorus.Torus (affineLatticeHomeomorph Λ M hM d).symm

instance affineMappingTorusTopology (d : V) : TopologicalSpace (AffineMappingTorus Λ M hM d) :=
  inferInstanceAs (TopologicalSpace (MappingTorus.Torus (affineLatticeHomeomorph Λ M hM d).symm))

/-- The class of a lifted base coordinate and a torus point. -/
def affineMappingTorusMk (d : V) (θ : ℝ) (x : V ⧸ Λ) : AffineMappingTorus Λ M hM d :=
  MappingTorus.mk (affineLatticeHomeomorph Λ M hM d).symm (θ,x)

/-- Increasing the lifted base coordinate applies the positive affine monodromy. -/
theorem affineMappingTorusMk_shift (d : V) (θ : ℝ) (x : V ⧸ Λ) :
    affineMappingTorusMk Λ M hM d (θ+1) (affineLatticeHomeomorph Λ M hM d x) =
      affineMappingTorusMk Λ M hM d θ x := by
  simp only [affineMappingTorusMk, MappingTorus.mk_add_one, Homeomorph.symm_apply_apply]
  rfl

/-- A continuous torus-valued translation with linear monodromy. -/
structure TranslationSection where
  value : C(ℝ,V ⧸ Λ)
  covariance : ∀ θ, value (θ+1)=latticeLinearHomeomorph Λ M hM (value θ)

/-- A continuous vector-valued lift of a translation. -/
structure TranslationLift (σ : TranslationSection Λ M hM) where
  value : C(ℝ,V)
  projects : ∀ θ, Λ.mkQ (value θ)=σ.value θ

/-- The quotient by a discrete lattice is a covering map. -/
theorem latticeQuotient_covering : IsCoveringMap Λ.mkQ := by
  exact (Λ.toAddSubgroup.isAddQuotientCoveringMap_of_comm
    (isDiscrete_iff_discreteTopology.mpr inferInstance)).isCoveringMap

/-- A continuous map from a simply connected space admits a lattice lift. -/
theorem latticeLift_exists {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] [Nonempty X] (f : C(X,V ⧸ Λ)) :
    ∃ s : C(X,V), ∀ x, Λ.mkQ (s x)=f x := by
  let x := Classical.arbitrary X
  obtain ⟨v, hv⟩ := Λ.mkQ_surjective (f x)
  obtain ⟨s, hs, _⟩ := (latticeQuotient_covering Λ).existsUnique_continuousMap_lifts f x v hv
  exact ⟨s, fun y => congrFun hs.2 y⟩

/-- A translation has a continuous lift to the vector space. -/
theorem translationLift_exists (σ : TranslationSection Λ M hM) :
    Nonempty (TranslationLift Λ M hM σ) := by
  obtain ⟨s, hs⟩ := latticeLift_exists Λ σ.value
  exact ⟨⟨s, hs⟩⟩

/-- The integral endomorphism measuring the change of lift. -/
def latticeDifference (hM : ∀ x, x ∈ Λ ↔ M x ∈ Λ) : Λ →ₗ[ℤ] Λ where
  toFun x := ⟨x.val-M x.val, Λ.sub_mem x.property ((hM x.val).mp x.property)⟩
  map_add' x y := by ext; simp; abel
  map_smul' n x := by ext; simp [smul_sub]

/-- Integral coinvariants of the monodromy. -/
abbrev TranslationCoinvariants := Λ ⧸ (latticeDifference Λ M hM).range

/-- The lift defect at the ends of a unit interval. -/
def translationDefect (σ : TranslationSection Λ M hM) (s : TranslationLift Λ M hM σ) : Λ :=
  ⟨s.value 1-M (s.value 0), by
    apply (Submodule.Quotient.eq Λ).mp
    change Λ.mkQ (s.value 1) = Λ.mkQ (M (s.value 0))
    rw [s.projects]
    change σ.value 1 = latticeLinearHomeomorph Λ M hM (Λ.mkQ (s.value 0))
    rw [s.projects]
    simpa using σ.covariance 0⟩

/-- A continuous lattice-valued function on a connected space is constant. -/
theorem latticeContinuous_constant {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (f : X → V) (hf : Continuous f) (hmem : ∀ x, f x ∈ Λ) (x y : X) : f x=f y := by
  let g : X → Λ := fun x => ⟨f x, hmem x⟩
  have hg : Continuous g := hf.subtype_mk hmem
  have hc := (IsLocallyConstant.iff_continuous g).mpr hg
  exact congrArg Subtype.val (congrFun (hc.eq_const y) x)

/-- The integral lift defect is independent of the lifted angular coordinate. -/
theorem translationDefect_constant (σ : TranslationSection Λ M hM)
    (s : TranslationLift Λ M hM σ) (θ : ℝ) :
    s.value (θ+1)-M (s.value θ)=(translationDefect Λ M hM σ s).val := by
  have hmem (t : ℝ) : s.value (t+1)-M (s.value t) ∈ Λ := by
    apply (Submodule.Quotient.eq Λ).mp
    change Λ.mkQ (s.value (t+1)) = Λ.mkQ (M (s.value t))
    rw [s.projects, ← latticeLinearHomeomorph_mk, s.projects]
    exact σ.covariance t
  simpa [translationDefect] using latticeContinuous_constant Λ
    (fun t => s.value (t+1)-M (s.value t))
    ((s.value.continuous.comp (continuous_id.add continuous_const)).sub
      (M.continuous.comp s.value.continuous)) hmem θ 0

/-- Two continuous lifts differ by a constant lattice vector. -/
theorem translationDefect_change_lift (σ : TranslationSection Λ M hM)
    (s t : TranslationLift Λ M hM σ) : ∃ l : Λ,
      (∀ θ, t.value θ=s.value θ+l.val) ∧
      translationDefect Λ M hM σ t=translationDefect Λ M hM σ s+latticeDifference Λ M hM l := by
  have hmem (θ : ℝ) : t.value θ-s.value θ ∈ Λ := by
    apply (Submodule.Quotient.eq Λ).mp
    exact (t.projects θ).trans (s.projects θ).symm
  let l : Λ := ⟨t.value 0-s.value 0, hmem 0⟩
  have hl (θ : ℝ) : t.value θ=s.value θ+l.val := by
    have hh := latticeContinuous_constant Λ (fun θ => t.value θ-s.value θ)
      (t.value.continuous.sub s.value.continuous) hmem θ 0
    calc
      t.value θ = s.value θ + (t.value θ-s.value θ) := by abel
      _ = s.value θ+l.val := congrArg (fun v => s.value θ+v) hh
  refine ⟨l, hl, ?_⟩
  ext
  simp only [translationDefect, latticeDifference, LinearMap.coe_mk, AddHom.coe_mk,
    Submodule.coe_add, hl, map_add]
  abel

/-- The integral coinvariant class of a translation. -/
def translationClass (σ : TranslationSection Λ M hM) : TranslationCoinvariants Λ M hM :=
  (latticeDifference Λ M hM).range.mkQ
    (translationDefect Λ M hM σ (Classical.choice (translationLift_exists Λ M hM σ)))

/-- Any continuous lift computes the integral class. -/
theorem translationClass_of_lift (σ : TranslationSection Λ M hM) (s : TranslationLift Λ M hM σ) :
    translationClass Λ M hM σ=(latticeDifference Λ M hM).range.mkQ (translationDefect Λ M hM σ s) := by
  obtain ⟨l, _, hl⟩ := translationDefect_change_lift Λ M hM σ s
    (Classical.choice (translationLift_exists Λ M hM σ))
  change (latticeDifference Λ M hM).range.mkQ _ = _
  rw [hl, map_add]
  have hz : (latticeDifference Λ M hM).range.mkQ (latticeDifference Λ M hM l) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨l, rfl⟩
  rw [hz, add_zero]

/-- The cylinder translation and its subtraction inverse. -/
def translationCylinderHomeomorph (σ : TranslationSection Λ M hM) :
    (ℝ × (V ⧸ Λ)) ≃ₜ (ℝ × (V ⧸ Λ)) where
  toFun p := (p.1,p.2+σ.value p.1)
  invFun p := (p.1,p.2-σ.value p.1)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := continuous_fst.prodMk (continuous_snd.add (σ.value.continuous.comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk (continuous_snd.sub (σ.value.continuous.comp continuous_fst))

/-- A covariant translation induces a homeomorphism of the affine mapping torus. -/
def translationHomeomorph (d : V) (σ : TranslationSection Λ M hM) :
    AffineMappingTorus Λ M hM d ≃ₜ AffineMappingTorus Λ M hM d :=
  mappingTorusDescend (affineLatticeHomeomorph Λ M hM d).symm
    (translationCylinderHomeomorph Λ M hM σ) (by
      intro p
      simp only [MappingTorus.deck, Int.cast_one, neg_neg, zpow_neg_one, Homeomorph.inv_apply,
        Homeomorph.symm_symm]
      change (p.1+1, latticeLinearHomeomorph Λ M hM p.2+Λ.mkQ d+σ.value (p.1+1)) =
        (p.1+1, latticeLinearHomeomorph Λ M hM (p.2+σ.value p.1)+Λ.mkQ d)
      rw [σ.covariance, latticeLinearHomeomorph_add]
      congr 1
      abel)

/-- A translation acts by addition and its inverse by subtraction on every fibre. -/
theorem translationHomeomorph_mk (d : V) (σ : TranslationSection Λ M hM) (θ : ℝ) (x : V ⧸ Λ) :
    translationHomeomorph Λ M hM d σ (affineMappingTorusMk Λ M hM d θ x) =
      affineMappingTorusMk Λ M hM d θ (x+σ.value θ) ∧
    (translationHomeomorph Λ M hM d σ).symm (affineMappingTorusMk Λ M hM d θ x) =
      affineMappingTorusMk Λ M hM d θ (x-σ.value θ) := ⟨rfl,rfl⟩

/-- A continuous homotopy through covariant fibre translations. -/
def TranslationIsotopy (σ τ : TranslationSection Λ M hM) : Prop :=
  ∃ H : C(Set.Icc (0:ℝ) 1 × ℝ,V ⧸ Λ),
    (∀ θ, H (⟨0,by constructor <;> norm_num⟩,θ)=σ.value θ) ∧
    (∀ θ, H (⟨1,by constructor <;> norm_num⟩,θ)=τ.value θ) ∧
    ∀ u θ, H (u,θ+1)=latticeLinearHomeomorph Λ M hM (H (u,θ))

/-- The identically zero fibre translation. -/
def zeroTranslation : TranslationSection Λ M hM where
  value := ⟨fun _ => 0, continuous_const⟩
  covariance θ := by
    change Λ.mkQ (0 : V) = Λ.mkQ (M 0)
    simp only [map_zero]

/-- The class vanishes precisely when a lift has exact linear covariance. -/
theorem translationClass_zero_iff (σ : TranslationSection Λ M hM) :
    translationClass Λ M hM σ=0 ↔
      ∃ s : TranslationLift Λ M hM σ, ∀ θ, s.value (θ+1)=M (s.value θ) := by
  obtain ⟨s⟩ := translationLift_exists Λ M hM σ
  rw [translationClass_of_lift Λ M hM σ s]
  constructor
  · intro h
    obtain ⟨l, hl⟩ := (Submodule.Quotient.mk_eq_zero _).mp h
    let t : TranslationLift Λ M hM σ := {
      value := ⟨fun θ => s.value θ-l.val, s.value.continuous.sub continuous_const⟩
      projects := fun θ => by
        change Λ.mkQ (s.value θ-l.val) = _
        have hz : Λ.mkQ l.val = 0 := (Submodule.Quotient.mk_eq_zero Λ).mpr l.property
        rw [map_sub, s.projects, hz, sub_zero] }
    refine ⟨t, fun θ => ?_⟩
    have hc := translationDefect_constant Λ M hM σ s θ
    have hlv := congrArg Subtype.val hl
    change l.val-M l.val = (translationDefect Λ M hM σ s).val at hlv
    change s.value (θ+1)-l.val = M (s.value θ-l.val)
    rw [map_sub]
    rw [← hlv] at hc
    calc
      s.value (θ+1)-l.val = (s.value (θ+1)-M (s.value θ)) + M (s.value θ)-l.val := by abel
      _ = M (s.value θ)-M l.val := by rw [hc]; abel
  · rintro ⟨t, ht⟩
    rw [← translationClass_of_lift Λ M hM σ s, translationClass_of_lift Λ M hM σ t]
    have hz : translationDefect Λ M hM σ t = 0 := by
      ext
      simpa [translationDefect] using sub_eq_zero.mpr (ht 0)
    rw [hz, map_zero]

/-- A translation isotopy has a single integral lift defect throughout the strip. -/
theorem translationIsotopy_class (σ τ : TranslationSection Λ M hM)
    (h : TranslationIsotopy Λ M hM σ τ) :
    translationClass Λ M hM σ = translationClass Λ M hM τ := by
  letI : ContractibleSpace (Set.Icc (0:ℝ) 1) :=
    (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0, by constructor <;> norm_num⟩
  letI : LocallyPathConnectedSpace (Set.Icc (0:ℝ) 1) :=
    (convex_Icc (𝕜 := ℝ) (0:ℝ) 1).locallyPathConnectedSpace
  obtain ⟨H, h0, h1, hcov⟩ := h
  obtain ⟨s, hs⟩ := latticeLift_exists Λ H
  let u0 : Set.Icc (0:ℝ) 1 := ⟨0, by constructor <;> norm_num⟩
  let u1 : Set.Icc (0:ℝ) 1 := ⟨1, by constructor <;> norm_num⟩
  let s0 : TranslationLift Λ M hM σ := {
    value := ⟨fun θ => s (u0,θ), s.continuous.comp (continuous_const.prodMk continuous_id)⟩
    projects := fun θ => (hs (u0,θ)).trans (h0 θ) }
  let s1 : TranslationLift Λ M hM τ := {
    value := ⟨fun θ => s (u1,θ), s.continuous.comp (continuous_const.prodMk continuous_id)⟩
    projects := fun θ => (hs (u1,θ)).trans (h1 θ) }
  have hmem (p : Set.Icc (0:ℝ) 1 × ℝ) : s (p.1,p.2+1)-M (s p) ∈ Λ := by
    apply (Submodule.Quotient.eq Λ).mp
    change Λ.mkQ (s (p.1,p.2+1)) = Λ.mkQ (M (s p))
    rw [hs, ← latticeLinearHomeomorph_mk, hs]
    exact hcov p.1 p.2
  have hc := latticeContinuous_constant Λ (fun p : Set.Icc (0:ℝ) 1 × ℝ =>
      s (p.1,p.2+1)-M (s p))
    ((s.continuous.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))).sub
      (M.continuous.comp s.continuous)) hmem (u0,0) (u1,0)
  rw [translationClass_of_lift Λ M hM σ s0, translationClass_of_lift Λ M hM τ s1]
  congr 1
  apply Subtype.ext
  simpa [translationDefect, s0, s1] using hc

/-- Two lifts with equal integral defects interpolate through covariant translations. -/
theorem translationIsotopy_of_lifts (σ τ : TranslationSection Λ M hM)
    (s : TranslationLift Λ M hM σ) (t : TranslationLift Λ M hM τ)
    (h : translationDefect Λ M hM σ s = translationDefect Λ M hM τ t) :
    TranslationIsotopy Λ M hM σ τ := by
  let H : C(Set.Icc (0:ℝ) 1 × ℝ,V ⧸ Λ) :=
    ⟨fun p => Λ.mkQ (s.value p.2+p.1.val • (t.value p.2-s.value p.2)),
      Λ.continuous_mkQ.comp ((s.value.continuous.comp continuous_snd).add
        ((continuous_subtype_val.comp continuous_fst).smul
          ((t.value.continuous.comp continuous_snd).sub (s.value.continuous.comp continuous_snd))))⟩
  refine ⟨H, ?_, ?_, ?_⟩
  · intro θ; simpa [H] using s.projects θ
  · intro θ; simpa [H] using t.projects θ
  intro u θ
  change Λ.mkQ _ = latticeLinearHomeomorph Λ M hM (Λ.mkQ _)
  rw [latticeLinearHomeomorph_mk]
  apply (Submodule.Quotient.eq Λ).mpr
  have hs := translationDefect_constant Λ M hM σ s θ
  have ht := translationDefect_constant Λ M hM τ t θ
  rw [← h] at ht
  have hs' := (sub_eq_iff_eq_add).mp hs
  have ht' := (sub_eq_iff_eq_add).mp ht
  rw [hs', ht']
  convert! (translationDefect Λ M hM σ s).property using 1
  simp only [map_add, map_smul, map_sub]
  module

/-- Integral coinvariant classes classify isotopies through fibre translations. -/
theorem translationClass_isotopy_iff (σ τ : TranslationSection Λ M hM) :
    translationClass Λ M hM σ=translationClass Λ M hM τ ↔ TranslationIsotopy Λ M hM σ τ := by
  constructor
  · intro h
    obtain ⟨s⟩ := translationLift_exists Λ M hM σ
    obtain ⟨t⟩ := translationLift_exists Λ M hM τ
    rw [translationClass_of_lift Λ M hM σ s, translationClass_of_lift Λ M hM τ t] at h
    obtain ⟨l, hl⟩ := (Submodule.Quotient.eq _).mp h
    let t' : TranslationLift Λ M hM τ := {
      value := ⟨fun θ => t.value θ+l.val, t.value.continuous.add continuous_const⟩
      projects := fun θ => by
        change Λ.mkQ (t.value θ+l.val) = _
        have hz : Λ.mkQ l.val = 0 := (Submodule.Quotient.mk_eq_zero Λ).mpr l.property
        rw [map_add, t.projects, hz, add_zero] }
    apply translationIsotopy_of_lifts Λ M hM σ τ s t'
    apply Subtype.ext
    have hlv := congrArg Subtype.val hl
    change l.val-M l.val =
      (translationDefect Λ M hM σ s).val-(translationDefect Λ M hM τ t).val at hlv
    change (translationDefect Λ M hM σ s).val = (t.value 1+l.val)-M (t.value 0+l.val)
    rw [map_add]
    change l.val-M l.val =
      (translationDefect Λ M hM σ s).val-(t.value 1-M (t.value 0)) at hlv
    calc
      _ = (l.val-M l.val)+(t.value 1-M (t.value 0)) := (sub_eq_iff_eq_add).mp hlv.symm
      _ = _ := by abel
  · exact translationIsotopy_class Λ M hM σ τ

/-- A continuous annular family of translations has a lift with constant integral defect. -/
theorem translation_family_lift (a b : ℝ) (hab : a < b)
    (σ : C(ℝ × Set.Ioo a b,V ⧸ Λ))
    (hσ : ∀ θ r, σ (θ+1,r)=latticeLinearHomeomorph Λ M hM (σ (θ,r))) :
    ∃ s : C(ℝ × Set.Ioo a b,V), (∀ θ r, Λ.mkQ (s (θ,r))=σ (θ,r)) ∧
      ∃ n : Λ, ∀ θ r, s (θ+1,r)-M (s (θ,r))=n.val := by
  letI : ContractibleSpace (Set.Ioo a b) := (convex_Ioo a b).contractibleSpace (Set.nonempty_Ioo.mpr hab)
  letI : LocallyPathConnectedSpace (Set.Ioo a b) := isOpen_Ioo.locallyPathConnectedSpace
  obtain ⟨s, hs⟩ := latticeLift_exists Λ σ
  let r0 : Set.Ioo a b := Classical.choice (inferInstance : Nonempty (Set.Ioo a b))
  have hmem (p : ℝ × Set.Ioo a b) : s (p.1+1,p.2)-M (s p) ∈ Λ := by
    apply (Submodule.Quotient.eq Λ).mp
    change Λ.mkQ (s (p.1+1,p.2)) = Λ.mkQ (M (s p))
    rw [hs, ← latticeLinearHomeomorph_mk, hs]
    exact hσ p.1 p.2
  refine ⟨s, fun θ r => hs (θ,r), ⟨s (1,r0)-M (s (0,r0)), by simpa using hmem (0,r0)⟩, ?_⟩
  intro θ r
  simpa using latticeContinuous_constant Λ (fun p : ℝ × Set.Ioo a b => s (p.1+1,p.2)-M (s p))
    ((s.continuous.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)).sub
      (M.continuous.comp s.continuous)) hmem (θ,r) (0,r0)

/-- An annular family has an exactly covariant lift precisely when its classes vanish. -/
theorem translation_family_zero_iff (a b : ℝ) (hab : a < b)
    (σ : C(ℝ × Set.Ioo a b,V ⧸ Λ))
    (hσ : ∀ θ r, σ (θ+1,r)=latticeLinearHomeomorph Λ M hM (σ (θ,r))) :
    (∀ r : Set.Ioo a b, translationClass Λ M hM
      ⟨⟨fun θ => σ (θ,r), σ.continuous.comp (continuous_id.prodMk continuous_const)⟩,
        fun θ => hσ θ r⟩=0) ↔
    ∃ s : C(ℝ × Set.Ioo a b,V), (∀ θ r, Λ.mkQ (s (θ,r))=σ (θ,r)) ∧
      ∀ θ r, s (θ+1,r)=M (s (θ,r)) := by
  constructor
  · intro h
    obtain ⟨s, hs, n, hn⟩ := translation_family_lift Λ M hM a b hab σ hσ
    obtain ⟨r, hr⟩ := Set.nonempty_Ioo.mpr hab
    let r0 : Set.Ioo a b := ⟨r,hr⟩
    let τ : TranslationSection Λ M hM :=
      ⟨⟨fun θ => σ (θ,r0), σ.continuous.comp (continuous_id.prodMk continuous_const)⟩,fun θ => hσ θ r0⟩
    let t : TranslationLift Λ M hM τ := {
      value := ⟨fun θ => s (θ,r0), s.continuous.comp (continuous_id.prodMk continuous_const)⟩
      projects := fun θ => hs θ r0 }
    have hn0 : (latticeDifference Λ M hM).range.mkQ n = 0 := by
      have hd : translationDefect Λ M hM τ t = n := by ext; simpa [translationDefect, t] using hn 0 r0
      rw [← hd, ← translationClass_of_lift Λ M hM τ t]
      exact h r0
    obtain ⟨l, hl⟩ := (Submodule.Quotient.mk_eq_zero _).mp hn0
    refine ⟨⟨fun p => s p-l.val, s.continuous.sub continuous_const⟩, ?_, ?_⟩
    · intro θ r
      change Λ.mkQ (s (θ,r)-l.val) = _
      have hz : Λ.mkQ l.val = 0 := (Submodule.Quotient.mk_eq_zero Λ).mpr l.property
      rw [map_sub, hs, hz, sub_zero]
    · intro θ r
      change s (θ+1,r)-l.val = M (s (θ,r)-l.val)
      have hc := hn θ r
      have hlv := congrArg Subtype.val hl
      change l.val-M l.val = n.val at hlv
      rw [← hlv] at hc
      rw [map_sub, (sub_eq_iff_eq_add).mp hc]
      abel
  · rintro ⟨s, hs, hcov⟩ r
    apply (translationClass_zero_iff Λ M hM _).mpr
    exact ⟨⟨⟨fun θ => s (θ,r), s.continuous.comp (continuous_id.prodMk continuous_const)⟩,
      fun θ => hs θ r⟩, fun θ => hcov θ r⟩

/-- A straight segment extends continuously by an affine monodromy to the real line. -/
theorem affine_line_extension (n : V) :
    ∃ s : C(ℝ,V), s 0=0 ∧ s 1=n ∧ ∀ θ, s (θ+1)=M (s θ)+n := by
  let A : V ≃ₜ V := M.toHomeomorph.trans (Homeomorph.addRight n)
  let s : ℝ → V := fun θ => (A ^ Int.floor θ) (Int.fract θ • n)
  have hA0 : A 0 = n := by simp [A]
  have hsegment (k : ℤ) (θ : ℝ) (hθ : θ ∈ Set.Icc (k:ℝ) (k+1)) :
      s θ = (A^k) ((θ-k) • n) := by
    by_cases he : θ = k+1
    · subst θ
      have hcast : (k:ℝ)+1 = ((k+1 : ℤ):ℝ) := by norm_cast
      simp only [s, hcast, Int.floor_intCast, Int.fract_intCast, zero_smul]
      rw [zpow_add, zpow_one, Homeomorph.mul_apply, hA0]
      congr 1
      norm_num
    · have hk : Int.floor θ = k := Int.floor_eq_iff.mpr ⟨hθ.1, lt_of_le_of_ne hθ.2 he⟩
      simp only [s, Int.fract, hk]
  have hcont (k : ℤ) : ContinuousOn s (Set.Icc (k:ℝ) (k+1)) := by
    apply ContinuousOn.congr (((A^k).continuous.comp
      ((continuous_id.sub continuous_const).smul continuous_const)).continuousOn)
    exact fun θ hθ => hsegment k θ hθ
  have hs : Continuous s := by
    apply continuous_iff_continuousAt.mpr
    intro θ
    let k := Int.floor θ
    have hc := (hcont (k-1)).union_of_isClosed (hcont k) isClosed_Icc isClosed_Icc
    have he : Set.Icc ((k-1:ℤ):ℝ) (((k-1:ℤ):ℝ)+1) ∪ Set.Icc (k:ℝ) (k+1) =
        Set.Icc ((k:ℝ)-1) (k+1) := by
      simp only [Int.cast_sub, Int.cast_one, sub_add_cancel]
      exact Set.Icc_union_Icc_eq_Icc (by linarith) (by linarith)
    rw [he] at hc
    apply hc.continuousAt
    apply Icc_mem_nhds
    · have hk := Int.floor_le θ; change (k:ℝ)-1 < θ; dsimp [k] at *; linarith
    · exact Int.lt_floor_add_one θ
  refine ⟨⟨s,hs⟩, ?_, ?_, ?_⟩
  · simp [s]
  · simpa [s] using hA0
  · intro θ
    change (A ^ Int.floor (θ+1)) (Int.fract (θ+1) • n) = A (s θ)
    rw [Int.floor_add_one, Int.fract_add_one, add_comm (Int.floor θ) 1, zpow_add,
      zpow_one, Homeomorph.mul_apply]

/-- Every integral coinvariant is the defect class of a fibre translation. -/
theorem translationClass_surjective : Function.Surjective (translationClass Λ M hM) := by
  intro c
  obtain ⟨n, rfl⟩ := (latticeDifference Λ M hM).range.mkQ_surjective c
  obtain ⟨s, hs0, hs1, hcov⟩ := affine_line_extension M n.val
  let σ : TranslationSection Λ M hM := {
    value := ⟨fun θ => Λ.mkQ (s θ), Λ.continuous_mkQ.comp s.continuous⟩
    covariance := fun θ => by
      change Λ.mkQ (s (θ+1)) = latticeLinearHomeomorph Λ M hM (Λ.mkQ (s θ))
      have hn : Λ.mkQ n.val = 0 := (Submodule.Quotient.mk_eq_zero Λ).mpr n.property
      rw [hcov, map_add, hn, add_zero, latticeLinearHomeomorph_mk] }
  let t : TranslationLift Λ M hM σ := ⟨s,fun _ => rfl⟩
  refine ⟨σ, ?_⟩
  rw [translationClass_of_lift Λ M hM σ t]
  congr 1
  ext
  simp [translationDefect, t, hs0, hs1]

/-- Continuous families of fibre translations have jointly continuous actions and inverses. -/
theorem translationHomeomorph_continuous {P : Type*} [TopologicalSpace P] (d : V)
    (σ : P → TranslationSection Λ M hM)
    (hσ : Continuous (fun p : P × ℝ => (σ p.1).value p.2)) :
    Continuous (fun p : P × AffineMappingTorus Λ M hM d => translationHomeomorph Λ M hM d (σ p.1) p.2) ∧
    Continuous (fun p : P × AffineMappingTorus Λ M hM d => (translationHomeomorph Λ M hM d (σ p.1)).symm p.2) := by
  let f := (affineLatticeHomeomorph Λ M hM d).symm
  have hq : IsOpenQuotientMap (MappingTorus.mk f) :=
    ⟨MappingTorus.mk_surjective f, MappingTorus.mk_continuous f, MappingTorus.mk_open f⟩
  have hprod := (IsOpenQuotientMap.id (X := P)).prodMap hq
  have hc : Continuous (fun p : P × (ℝ × (V ⧸ Λ)) => (σ p.1).value p.2.1) :=
    hσ.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  constructor
  · apply hprod.continuous_comp_iff.mp
    change Continuous (fun p : P × (ℝ × (V ⧸ Λ)) =>
      MappingTorus.mk f (p.2.1,p.2.2+(σ p.1).value p.2.1))
    exact (MappingTorus.mk_continuous f).comp
      ((continuous_fst.comp continuous_snd).prodMk ((continuous_snd.comp continuous_snd).add hc))
  · apply hprod.continuous_comp_iff.mp
    change Continuous (fun p : P × (ℝ × (V ⧸ Λ)) =>
      MappingTorus.mk f (p.2.1,p.2.2-(σ p.1).value p.2.1))
    exact (MappingTorus.mk_continuous f).comp
      ((continuous_fst.comp continuous_snd).prodMk ((continuous_snd.comp continuous_snd).sub hc))

/-- Scaling an exactly covariant lift gives a translation isotopy and its explicit inverse. -/
theorem translation_isotopy_explicit (d : V) (σ : TranslationSection Λ M hM)
    (s : TranslationLift Λ M hM σ) (hs : ∀ θ, s.value (θ+1)=M (s.value θ)) :
    ∃ H : Set.Icc (0:ℝ) 1 → (AffineMappingTorus Λ M hM d ≃ₜ AffineMappingTorus Λ M hM d),
      Continuous (fun p : Set.Icc (0:ℝ) 1 × AffineMappingTorus Λ M hM d => H p.1 p.2) ∧
      Continuous (fun p : Set.Icc (0:ℝ) 1 × AffineMappingTorus Λ M hM d => (H p.1).symm p.2) ∧
      (∀ u θ x, H u (affineMappingTorusMk Λ M hM d θ x) =
        affineMappingTorusMk Λ M hM d θ (x+Λ.mkQ (u.val • s.value θ))) ∧
      (∀ u θ x, (H u).symm (affineMappingTorusMk Λ M hM d θ x) =
        affineMappingTorusMk Λ M hM d θ (x-Λ.mkQ (u.val • s.value θ))) ∧
      H ⟨0,by constructor <;> norm_num⟩=Homeomorph.refl _ ∧
      H ⟨1,by constructor <;> norm_num⟩=translationHomeomorph Λ M hM d σ := by
  let τ : Set.Icc (0:ℝ) 1 → TranslationSection Λ M hM := fun u => {
    value := ⟨fun θ => Λ.mkQ (u.val • s.value θ),
      Λ.continuous_mkQ.comp (continuous_const.smul s.value.continuous)⟩
    covariance := fun θ => by
      change Λ.mkQ (u.val • s.value (θ+1)) = latticeLinearHomeomorph Λ M hM (Λ.mkQ (u.val • s.value θ))
      rw [hs, latticeLinearHomeomorph_mk, M.map_smul] }
  have hc : Continuous (fun p : Set.Icc (0:ℝ) 1 × ℝ => (τ p.1).value p.2) :=
    Λ.continuous_mkQ.comp ((continuous_subtype_val.comp continuous_fst).smul
      (s.value.continuous.comp continuous_snd))
  have hh := translationHomeomorph_continuous Λ M hM d τ hc
  refine ⟨fun u => translationHomeomorph Λ M hM d (τ u), hh.1, hh.2,
    fun _ _ _ => rfl, fun _ _ _ => rfl, ?_, ?_⟩
  · apply Homeomorph.ext
    intro q
    obtain ⟨⟨θ,x⟩, rfl⟩ := MappingTorus.mk_surjective (affineLatticeHomeomorph Λ M hM d).symm q
    change affineMappingTorusMk Λ M hM d θ (x+Λ.mkQ ((0:ℝ) • s.value θ)) = affineMappingTorusMk Λ M hM d θ x
    simp
  · apply Homeomorph.ext
    intro q
    obtain ⟨⟨θ,x⟩, rfl⟩ := MappingTorus.mk_surjective (affineLatticeHomeomorph Λ M hM d).symm q
    change affineMappingTorusMk Λ M hM d θ (x+Λ.mkQ ((1:ℝ) • s.value θ)) =
      affineMappingTorusMk Λ M hM d θ (x+σ.value θ)
    simp [s.projects]

/-- A radial family of exactly covariant lifts gives a fibrewise isotopy with continuous inverse. -/
theorem translation_family_isotopy (d : V) (a b : ℝ) (hab : a < b)
    (δ : C(ℝ × Set.Ioo a b,V)) (hδ : ∀ θ r, δ (θ+1,r)=M (δ (θ,r))) :
    ∃ H : Set.Icc (0:ℝ) 1 → ((AffineMappingTorus Λ M hM d × Set.Ioo a b) ≃ₜ
        (AffineMappingTorus Λ M hM d × Set.Ioo a b)),
      Continuous (fun p : Set.Icc (0:ℝ) 1 × (AffineMappingTorus Λ M hM d × Set.Ioo a b) => H p.1 p.2) ∧
      Continuous (fun p : Set.Icc (0:ℝ) 1 × (AffineMappingTorus Λ M hM d × Set.Ioo a b) => (H p.1).symm p.2) ∧
      (∀ u θ x r, H u (affineMappingTorusMk Λ M hM d θ x,r) =
        (affineMappingTorusMk Λ M hM d θ (x+Λ.mkQ (u.val • δ (θ,r))),r)) ∧
      (∀ u θ x r, (H u).symm (affineMappingTorusMk Λ M hM d θ x,r) =
        (affineMappingTorusMk Λ M hM d θ (x-Λ.mkQ (u.val • δ (θ,r))),r)) ∧
      H ⟨0,by constructor <;> norm_num⟩=Homeomorph.refl _ := by
  let τ : (Set.Icc (0:ℝ) 1 × Set.Ioo a b) → TranslationSection Λ M hM := fun u => {
    value := ⟨fun θ => Λ.mkQ (u.1.val • δ (θ,u.2)),
      Λ.continuous_mkQ.comp (continuous_const.smul
        (δ.continuous.comp (continuous_id.prodMk continuous_const)))⟩
    covariance := fun θ => by
      change Λ.mkQ (u.1.val • δ (θ+1,u.2)) =
        latticeLinearHomeomorph Λ M hM (Λ.mkQ (u.1.val • δ (θ,u.2)))
      rw [hδ, latticeLinearHomeomorph_mk, M.map_smul] }
  have hc : Continuous (fun p : (Set.Icc (0:ℝ) 1 × Set.Ioo a b) × ℝ => (τ p.1).value p.2) :=
    Λ.continuous_mkQ.comp
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).smul
        (δ.continuous.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))
  have hh := translationHomeomorph_continuous Λ M hM d τ hc
  let H : Set.Icc (0:ℝ) 1 → ((AffineMappingTorus Λ M hM d × Set.Ioo a b) ≃ₜ
      (AffineMappingTorus Λ M hM d × Set.Ioo a b)) := fun u => {
    toFun := fun p => (translationHomeomorph Λ M hM d (τ (u,p.2)) p.1,p.2)
    invFun := fun p => ((translationHomeomorph Λ M hM d (τ (u,p.2))).symm p.1,p.2)
    left_inv := fun p => by simp
    right_inv := fun p => by simp
    continuous_toFun := (hh.1.comp ((continuous_const.prodMk continuous_snd).prodMk continuous_fst)).prodMk continuous_snd
    continuous_invFun := (hh.2.comp ((continuous_const.prodMk continuous_snd).prodMk continuous_fst)).prodMk continuous_snd }
  refine ⟨H, ?_, ?_, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, ?_⟩
  · exact (hh.1.comp
      ((continuous_fst.prodMk (continuous_snd.comp continuous_snd)).prodMk
        (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd)
  · exact (hh.2.comp
      ((continuous_fst.prodMk (continuous_snd.comp continuous_snd)).prodMk
        (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd)
  · apply Homeomorph.ext
    rintro ⟨q,r⟩
    obtain ⟨⟨θ,x⟩, rfl⟩ := MappingTorus.mk_surjective (affineLatticeHomeomorph Λ M hM d).symm q
    change (affineMappingTorusMk Λ M hM d θ (x+Λ.mkQ ((0:ℝ) • δ (θ,r))),r) =
      (affineMappingTorusMk Λ M hM d θ x,r)
    simp

end
end ComplexGeometry
end
