/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Topology.MappingTorus.Basic
import Lib.Topology.Covering.LatticeLifting
import Lib.Topology.MappingTorus.LatticeModelManifold
import Lib.Topology.MappingTorus.AffineQuotient

/-! # Integral defects of translations of affine mapping tori

The first part treats an affine mapping torus of a full lattice in coordinates.  The second part,
in the namespace `MappingTorus.LatticeModel.Data`, treats the affine mapping torus `A_{M,c}` of a
lattice datum: a continuous `f : ℝ → E / Λ` with `f (s + 1) = M f s` defines the fibrewise
translation `[x, s] ↦ [x + f s, s]`, jointly continuous and smooth in parameters, and every
homeomorphism acting at each time by a translation of the fibre arises in this way, uniquely.
-/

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

noncomputable section

universe u v w

open Set Function Topology
open scoped ContDiff Manifold BigOperators

namespace MappingTorus.LatticeModel

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Data

/-! ### Translation sections -/

/-- The affine torus map is affine over the torus monodromy. -/
theorem affine_add (D : Data E) (c : E) (x v : D.Fibre) :
    D.affine c (x + v) = D.affine c x + D.fibreMonodromy v := by
  rw [affine_apply, affine_apply, map_add]
  abel

/-- Integer powers of the affine torus map are affine over powers of the torus monodromy. -/
theorem affine_zpow_add (D : Data E) (c : E) (n : ℤ) (x v : D.Fibre) :
    (D.affine c ^ n) (x + v) = (D.affine c ^ n) x + (D.fibreMonodromy.toHomeomorph ^ n) v := by
  induction n using Int.induction_on generalizing x v with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, zpow_add_one, Homeomorph.mul_apply, Homeomorph.mul_apply,
      Homeomorph.mul_apply, affine_add, ih]
    rfl
  | pred n ih =>
    rw [zpow_sub_one, zpow_sub_one, Homeomorph.mul_apply, Homeomorph.mul_apply,
      Homeomorph.mul_apply]
    have h1 : ∀ y, (D.affine c)⁻¹ y = (D.affine c).symm y := fun _ => rfl
    have h2 : ∀ y, (D.fibreMonodromy.toHomeomorph)⁻¹ y = D.fibreMonodromy.symm y := fun _ => rfl
    rw [h1, h1, h2, affine_symm_apply, affine_symm_apply, add_sub_right_comm, map_add]
    exact ih _ _

/-- A translation section satisfies `f (s + n) = M^n f s` for every integer `n`. -/
theorem section_zpow (D : Data E) (f : C(ℝ, D.Fibre))
    (hf : ∀ s, f (s + 1) = D.fibreMonodromy (f s)) (s : ℝ) (n : ℤ) :
    f (s + n) = (D.fibreMonodromy.toHomeomorph ^ n) (f s) := by
  induction n using Int.induction_on generalizing s with
  | zero => simp
  | succ n ih =>
    have h1 : s + (((n : ℤ) + 1 : ℤ) : ℝ) = (s + 1) + ((n : ℤ) : ℝ) := by push_cast; ring
    rw [h1, ih, hf, zpow_add_one, Homeomorph.mul_apply]
    rfl
  | pred n ih =>
    have h1 : s + (((-n : ℤ) - 1 : ℤ) : ℝ) = (s - 1) + ((-n : ℤ) : ℝ) := by push_cast; ring
    have h2 : f s = D.fibreMonodromy (f (s - 1)) := by
      rw [← hf, sub_add_cancel]
    rw [h1, ih, zpow_sub_one, Homeomorph.mul_apply, h2]
    congr 1
    exact (D.fibreMonodromy.symm_apply_apply _).symm

/-- Two points of the mapping torus at the same time agree exactly when their fibre coordinates
agree. -/
theorem point_injective (D : Data E) (c : E) {x y : D.Fibre} {s : ℝ}
    (h : D.point c x s = D.point c y s) : x = y := by
  obtain ⟨n, hn, rfl⟩ := (D.point_eq_point_iff c x y s s).mp h
  have : (n : ℝ) = 0 := by linarith
  rw [Int.cast_eq_zero.mp this, zpow_zero]
  rfl

/-- Translation by a section is compatible with the identifications of the mapping torus. -/
theorem translate_respects (D : Data E) (c : E) (f : C(ℝ, D.Fibre))
    (hf : ∀ s, f (s + 1) = D.fibreMonodromy (f s)) {x y : D.Fibre} {s t : ℝ}
    (h : D.point c x s = D.point c y t) : D.point c (x + f s) s = D.point c (y + f t) t := by
  obtain ⟨n, rfl, rfl⟩ := (D.point_eq_point_iff c x y s t).mp h
  apply (D.point_eq_point_iff c _ _ _ _).mpr ⟨n, rfl, ?_⟩
  rw [affine_zpow_add, D.section_zpow f hf]

/-- The fibrewise translation by a continuous section, on the mapping torus. -/
def translateMap (D : Data E) (c : E) (f : C(ℝ, D.Fibre))
    (hf : ∀ s, f (s + 1) = D.fibreMonodromy (f s)) : C(D.Total c, D.Total c) where
  toFun := Quotient.lift (fun p : D.Fibre × ℝ => D.point c (p.1 + f p.2) p.2)
    (fun a b h => D.translate_respects c f hf (Quotient.sound h))
  continuous_toFun :=
    ((D.continuous_point c).comp ((continuous_fst.add (f.continuous.comp continuous_snd)).prodMk
      continuous_snd)).quotient_lift _

theorem translateMap_point (D : Data E) (c : E) (f : C(ℝ, D.Fibre))
    (hf : ∀ s, f (s + 1) = D.fibreMonodromy (f s)) (x : D.Fibre) (s : ℝ) :
    D.translateMap c f hf (D.point c x s) = D.point c (x + f s) s :=
  rfl

/-- The fibrewise translation `[x, s] ↦ [x + f s, s]` of the mapping torus by a translation
section. -/
def translation (D : Data E) (c : E) (f : D.Section) : D.Total c ≃ₜ D.Total c where
  toFun := D.translateMap c f.1 f.2
  invFun := D.translateMap c (-f).1 (-f).2
  left_inv z := by
    obtain ⟨x, s, rfl⟩ := D.point_surjective c z
    change D.point c (x + f.1 s + (-f).1 s) s = D.point c x s
    simp only [AddSubgroup.coe_neg, ContinuousMap.neg_apply, add_neg_cancel_right]
  right_inv z := by
    obtain ⟨x, s, rfl⟩ := D.point_surjective c z
    change D.point c (x + (-f).1 s + f.1 s) s = D.point c x s
    simp only [AddSubgroup.coe_neg, ContinuousMap.neg_apply, neg_add_cancel_right]
  continuous_toFun := (D.translateMap c f.1 f.2).continuous
  continuous_invFun := (D.translateMap c (-f).1 (-f).2).continuous

/-- The translation on representatives. -/
theorem translation_mk (D : Data E) (c : E) (f : D.Section) (x : D.Fibre) (s : ℝ) :
    D.translation c f (D.point c x s) = D.point c (x + f.1 s) s :=
  rfl

/-- Translations invert by negation and compose by addition. -/
theorem translation_laws (D : Data E) (c : E) (f g : D.Section) :
    (D.translation c f).symm = D.translation c (-f) ∧
      D.translation c (f + g) = (D.translation c g).trans (D.translation c f) := by
  refine ⟨Homeomorph.ext fun _ => rfl, ?_⟩
  ext z
  obtain ⟨x, s, rfl⟩ := D.point_surjective c z
  rw [Homeomorph.trans_apply, translation_mk, translation_mk, translation_mk]
  congr 1
  simp only [AddSubgroup.coe_add, ContinuousMap.add_apply]
  abel

/-- A continuous `f : ℝ → E / Λ` defines a homeomorphism `[x, s] ↦ [x + f s, s]` exactly when
`f (s + 1) = M f s`. -/
theorem translation_descent_iff (D : Data E) (c : E) (f : C(ℝ, D.Fibre)) :
    (∃ h : D.Total c ≃ₜ D.Total c, ∀ x s, h (D.point c x s) = D.point c (x + f s) s) ↔
      ∀ s, f (s + 1) = D.fibreMonodromy (f s) := by
  constructor
  · rintro ⟨h, hh⟩ s
    have h1 := hh (D.affine c 0) (s + 1)
    rw [D.mk_positive c 0 s, hh, ← D.mk_positive c (0 + f s) s, affine_add] at h1
    have h2 := D.point_injective c h1
    exact (add_left_cancel h2).symm
  · intro hf
    exact ⟨D.translation c ⟨f, hf⟩, fun x s => rfl⟩

/-- The projection `(E / Λ) × ℝ → A_{M,c}` is an open quotient map. -/
theorem isOpenQuotientMap_point (D : Data E) (c : E) :
    IsOpenQuotientMap (fun p : D.Fibre × ℝ => D.point c p.1 p.2) :=
  ⟨fun z => by
    obtain ⟨x, s, rfl⟩ := D.point_surjective c z
    exact ⟨(x, s), rfl⟩, D.continuous_point c, D.isOpenMap_point c⟩

/-- Translations depending continuously on a parameter are jointly continuous, as are their
inverses. -/
theorem translation_joint (D : Data E) (c : E) {P : Type v} [TopologicalSpace P]
    (f : P → D.Section) (hf : Continuous (fun z : P × ℝ => (f z.1).1 z.2)) :
    Continuous (fun z : P × D.Total c => D.translation c (f z.1) z.2) ∧
      Continuous (fun z : P × D.Total c => (D.translation c (f z.1)).symm z.2) := by
  have hq := (IsOpenQuotientMap.id (X := P)).prodMap (D.isOpenQuotientMap_point c)
  constructor
  · apply hq.isQuotientMap.continuous_iff.mpr
    change Continuous (fun z : P × (D.Fibre × ℝ) => D.point c (z.2.1 + (f z.1).1 z.2.2) z.2.2)
    exact (D.continuous_point c).comp ((continuous_snd.fst.add
      (hf.comp (continuous_fst.prodMk continuous_snd.snd))).prodMk continuous_snd.snd)
  · apply hq.isQuotientMap.continuous_iff.mpr
    change Continuous (fun z : P × (D.Fibre × ℝ) => D.point c (z.2.1 + -((f z.1).1 z.2.2)) z.2.2)
    exact (D.continuous_point c).comp ((continuous_snd.fst.add
      (hf.comp (continuous_fst.prodMk continuous_snd.snd)).neg).prodMk continuous_snd.snd)

/-- A smooth map into the torus has smooth local lifts to `E`. -/
theorem exists_smooth_local_lift (D : Data E) [DiscreteTopology D.lattice]
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Type w} [TopologicalSpace H] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ F H) {f : M → D.Fibre} {y : M}
    (hf : ContMDiffAt I (𝓘(ℝ, E)) ∞ f y) :
    ∃ g : M → E, ContMDiffAt I (𝓘(ℝ, E)) ∞ g y ∧ ∀ᶠ y' in 𝓝 y, D.lattice.mkQ (g y') = f y' := by
  obtain ⟨x₀, hx₀⟩ := D.lattice.mkQ_surjective (f y)
  have hloc := (D.lattice_smooth).2.2 x₀
  set L := hloc.localInverse
  have hsrc : f y ∈ L.source := by
    rw [← hx₀]
    exact hloc.localInverse_mem_source
  refine ⟨L ∘ f, ?_, ?_⟩
  · have hL : ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞ L (f y) := by
      rw [← hx₀]
      exact hloc.localInverse_contMDiffAt
    exact hL.comp y hf
  · filter_upwards [hf.continuousAt (L.open_source.mem_nhds hsrc)] with y' hy'
    exact hloc.localInverse_right_inv hy'

/-- A map out of `P × A_{M,c}` is smooth when its composition with the covering projection is. -/
theorem contMDiff_of_comp_projection (D : Data E) (c : E) [DiscreteTopology D.lattice]
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Type w} [TopologicalSpace H] {P : Type*} [TopologicalSpace P] [ChartedSpace H P]
    (I : ModelWithCorners ℝ F H) {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {H' : Type*} [TopologicalSpace H'] {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    (J : ModelWithCorners ℝ F' H') (g : P × D.Total c → N)
    (hg : ContMDiff (I.prod (𝓘(ℝ, E × ℝ))) J ∞
      (fun z : P × (E × ℝ) => g (z.1, D.point c (D.lattice.mkQ z.2.1) z.2.2))) :
    ContMDiff (I.prod (𝓘(ℝ, E × ℝ))) J ∞ g := by
  rintro ⟨z, w⟩
  obtain ⟨p₀, rfl⟩ := D.total_projection_surjective c w
  have hloc := (D.total_smooth c).2 p₀
  set L := hloc.localInverse
  have hL : ContMDiffAt (I.prod (𝓘(ℝ, E × ℝ))) (I.prod (𝓘(ℝ, E × ℝ))) ∞
      (fun q : P × D.Total c => (q.1, L q.2))
      (z, D.point c (D.lattice.mkQ p₀.1) p₀.2) :=
    contMDiffAt_fst.prodMk (ContMDiffAt.comp (f := fun q : P × D.Total c => q.2)
      (z, D.point c (D.lattice.mkQ p₀.1) p₀.2) hloc.localInverse_contMDiffAt contMDiffAt_snd)
  have hcomp := (hg (z, L (D.point c (D.lattice.mkQ p₀.1) p₀.2))).comp
    (z, D.point c (D.lattice.mkQ p₀.1) p₀.2) hL
  apply hcomp.congr_of_eventuallyEq
  have hopen : IsOpen (Prod.snd ⁻¹' L.source : Set (P × D.Total c)) :=
    L.open_source.preimage continuous_snd
  filter_upwards [hopen.mem_nhds (show (z, _) ∈ Prod.snd ⁻¹' L.source from
    hloc.localInverse_mem_source)] with q hq
  exact congrArg (fun w => g (q.1, w)) (hloc.localInverse_right_inv hq).symm

/-- Translations by families with smooth local lifts are smooth. -/
private theorem translation_smooth_aux (D : Data E) [DiscreteTopology D.lattice] (c : E)
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Type w} [TopologicalSpace H] {P : Type*} [TopologicalSpace P] [ChartedSpace H P]
    (I : ModelWithCorners ℝ F H) (f : P → D.Section)
    (hlift : ∀ q₀ : P × ℝ, ∃ G : P × ℝ → E,
      ContMDiffAt (I.prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, E)) ∞ G q₀ ∧
        ∀ᶠ q in 𝓝 q₀, D.lattice.mkQ (G q) = (f q.1).1 q.2) :
    ContMDiff (I.prod (𝓘(ℝ, E × ℝ))) (𝓘(ℝ, E × ℝ)) ∞
      (fun z : P × D.Total c => D.translation c (f z.1) z.2) := by
  apply D.contMDiff_of_comp_projection c I
  rintro ⟨z, x, s⟩
  obtain ⟨G, hG, hGe⟩ := hlift (z, s)
  have hσ : ContMDiff (I.prod (𝓘(ℝ, E × ℝ))) (I.prod (𝓘(ℝ, ℝ))) ∞
      (fun q : P × (E × ℝ) => (q.1, q.2.2)) :=
    contMDiff_fst.prodMk ((contDiff_snd.contMDiff).comp contMDiff_snd)
  have hinner : ContMDiffAt (I.prod (𝓘(ℝ, E × ℝ))) (𝓘(ℝ, E × ℝ)) ∞
      (fun q : P × (E × ℝ) => (q.2.1 + G (q.1, q.2.2), q.2.2)) (z, x, s) :=
    ((((contDiff_fst.contMDiff).comp contMDiff_snd).contMDiffAt).add
      (hG.comp (z, x, s) (hσ (z, x, s)))).prodMk_space
      (((contDiff_snd.contMDiff).comp contMDiff_snd).contMDiffAt)
  have hproj : ContMDiff (𝓘(ℝ, E × ℝ)) (𝓘(ℝ, E × ℝ)) ∞
      (fun p : E × ℝ => D.point c (D.lattice.mkQ p.1) p.2) := (D.total_smooth c).2.contMDiff
  apply ((hproj _).comp _ hinner).congr_of_eventuallyEq
  filter_upwards [hσ.continuous.continuousAt.eventually hGe] with q hq
  change D.point c (D.lattice.mkQ q.2.1 + (f q.1).1 q.2.2) q.2.2 =
    D.point c (D.lattice.mkQ (q.2.1 + G (q.1, q.2.2))) q.2.2
  rw [map_add, hq]

/-- Translations depending smoothly on a parameter are jointly smooth, as are their inverses. -/
theorem translation_smooth (D : Data E) [DiscreteTopology D.lattice] (c : E)
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Type w} [TopologicalSpace H] {P : Type*} [TopologicalSpace P] [ChartedSpace H P]
    (I : ModelWithCorners ℝ F H) (f : P → D.Section)
    (hf : ContMDiff (I.prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, E)) ∞ (fun z : P × ℝ => (f z.1).1 z.2)) :
    ContMDiff (I.prod (𝓘(ℝ, E × ℝ))) (𝓘(ℝ, E × ℝ)) ∞
      (fun z : P × D.Total c => D.translation c (f z.1) z.2) ∧
    ContMDiff (I.prod (𝓘(ℝ, E × ℝ))) (𝓘(ℝ, E × ℝ)) ∞
      (fun z : P × D.Total c => (D.translation c (f z.1)).symm z.2) := by
  have hlift : ∀ q₀ : P × ℝ, ∃ G : P × ℝ → E,
      ContMDiffAt (I.prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, E)) ∞ G q₀ ∧
        ∀ᶠ q in 𝓝 q₀, D.lattice.mkQ (G q) = (f q.1).1 q.2 :=
    fun q₀ => D.exists_smooth_local_lift (I.prod (𝓘(ℝ, ℝ))) (hf q₀)
  refine ⟨D.translation_smooth_aux c I f hlift, ?_⟩
  have h : (fun z : P × D.Total c => (D.translation c (f z.1)).symm z.2) =
      fun z : P × D.Total c => D.translation c (-f z.1) z.2 := by
    funext z
    rw [(D.translation_laws c (f z.1) 0).1]
  rw [h]
  apply D.translation_smooth_aux c I (fun z => -f z)
  intro q₀
  obtain ⟨G, hG, hGe⟩ := hlift q₀
  refine ⟨fun q => -G q, hG.neg, ?_⟩
  filter_upwards [hGe] with q hq
  rw [map_neg, hq]
  rfl

/-- Over a time interval of length one the mapping torus is a product. -/
theorem isOpenEmbedding_point_Ioo (D : Data E) (c : E) (s₀ : ℝ) :
    IsOpenEmbedding (fun p : D.Fibre × Set.Ioo (s₀ - 1 / 2) (s₀ + 1 / 2) =>
      D.point c p.1 (p.2 : ℝ)) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact (D.continuous_point c).comp (continuous_fst.prodMk (continuous_subtype_val.comp
      continuous_snd))
  · rintro ⟨x, s, hs⟩ ⟨y, t, ht⟩ h
    obtain ⟨n, hn, rfl⟩ := (D.point_eq_point_iff c x y s t).mp h
    have h1 : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by linarith [hs.1, hs.2, ht.1, ht.2])
    have h2 : -1 < n := by exact_mod_cast (show (-1 : ℝ) < n by linarith [hs.1, hs.2, ht.1, ht.2])
    have hn0 : n = 0 := by omega
    subst hn0
    simp only [Int.cast_zero, add_zero] at hn
    subst hn
    rfl
  · exact (D.isOpenMap_point c).comp (IsOpenMap.id.prodMap isOpen_Ioo.isOpenMap_subtype_val)

/-- A homeomorphism acting at every time by a translation of the fibre is the translation by a
unique section. -/
theorem translation_unique (D : Data E) (c : E) (h : D.Total c ≃ₜ D.Total c)
    (ht : ∀ s : ℝ, ∃ v : D.Fibre, ∀ x, h (D.point c x s) = D.point c (x + v) s) :
    ∃! f : D.Section, h = D.translation c f := by
  choose v hv using ht
  have hv0 : ∀ s, h (D.point c 0 s) = D.point c (v s) s := fun s => by rw [hv, zero_add]
  have hcont : Continuous v := by
    rw [continuous_iff_continuousAt]
    intro s₀
    set J := Set.Ioo (s₀ - 1 / 2) (s₀ + 1 / 2)
    have hJ : s₀ ∈ J := ⟨by linarith, by linarith⟩
    have hk : Continuous (fun t : J => (v t, t)) := by
      apply (D.isOpenEmbedding_point_Ioo c s₀).isInducing.continuous_iff.mpr
      change Continuous (fun t : J => D.point c (v t) (t : ℝ))
      simp_rw [← hv0]
      exact h.continuous.comp ((D.continuous_point c).comp
        (continuous_const.prodMk continuous_subtype_val))
    have hon : ContinuousOn v J := continuousOn_iff_continuous_restrict.mpr
      (continuous_fst.comp hk)
    exact hon.continuousAt (isOpen_Ioo.mem_nhds hJ)
  have hsec : ∀ s, v (s + 1) = D.fibreMonodromy (v s) := by
    intro s
    have h1 := hv (s + 1) (D.affine c 0)
    rw [D.mk_positive c 0 s, hv0, ← D.mk_positive c (v s) s] at h1
    have h2 := D.point_injective c h1
    rw [affine_apply, affine_apply, map_zero, zero_add] at h2
    rw [add_comm] at h2
    exact (add_left_cancel h2).symm
  let f : D.Section := ⟨⟨v, hcont⟩, hsec⟩
  have hf : h = D.translation c f := by
    ext z
    obtain ⟨x, s, rfl⟩ := D.point_surjective c z
    rw [hv]
    rfl
  refine ⟨f, hf, fun g hg => ?_⟩
  apply Subtype.ext
  apply ContinuousMap.ext
  intro s
  have h1 := hv0 s
  rw [hg, translation_mk, zero_add] at h1
  exact D.point_injective c h1

/-! ### The integral defect -/

/-- The defect `b (s + 1) - M b s` of a lift of a translation section is a constant lattice
vector. -/
theorem defect_constant (D : Data E) [DiscreteTopology D.lattice] (f : D.Section)
    (b : C(ℝ, E)) (hb : ∀ s, D.lattice.mkQ (b s) = f.1 s) :
    ∃ d : D.lattice, ∀ s, b (s + 1) - D.monodromy (b s) = d := by
  have hmem : ∀ s, b (s + 1) - D.monodromy (b s) ∈ D.lattice := by
    intro s
    apply (Submodule.Quotient.eq D.lattice).mp
    change D.lattice.mkQ (b (s + 1)) = D.lattice.mkQ (D.monodromy (b s))
    rw [hb, f.2 s, ← hb]
    rfl
  let g : ℝ → D.lattice := fun s => ⟨b (s + 1) - D.monodromy (b s), hmem s⟩
  have hg : Continuous g :=
    ((b.continuous.comp (continuous_id.add continuous_const)).sub
      (D.monodromy.continuous.comp b.continuous)).subtype_mk _
  refine ⟨g 0, fun s => ?_⟩
  have := PreconnectedSpace.constant inferInstance hg (x := s) (y := 0)
  exact congrArg Subtype.val this

/-- Every translation section has a continuous lift to `E`. -/
theorem exists_lift (D : Data E) [DiscreteTopology D.lattice] (f : D.Section) :
    ∃ b : C(ℝ, E), ∀ s, D.lattice.mkQ (b s) = f.1 s := by
  obtain ⟨x, hx⟩ := D.lattice.mkQ_surjective (f.1 0)
  obtain ⟨b, ⟨-, hb⟩, -⟩ := D.lift_unique f.1 0 x hx
  exact ⟨b, hb⟩

/-- Changing a lift by a lattice vector `l` changes its defect by `l - M l`. -/
theorem lift_change (D : Data E) (b : ℝ → E) (l : D.lattice) (s : ℝ) :
    (b (s + 1) + l) - D.monodromy (b s + l) =
      b (s + 1) - D.monodromy (b s) + (l - D.integral l : D.lattice) := by
  rw [map_add, Submodule.coe_sub, D.integral_apply]
  abel

/-- The full integral defect of a translation section: the class in `Λ / (I - M) Λ` of the defect
of any continuous lift. -/
def defect (D : Data E) [DiscreteTopology D.lattice] : D.Section → D.Coinvariants := fun f =>
  D.image.mkQ (D.defect_constant f (D.exists_lift f).choose (D.exists_lift f).choose_spec).choose

/-- The defect is computed by any continuous lift. -/
theorem defect_lift (D : Data E) [DiscreteTopology D.lattice] (f : D.Section)
    (b : C(ℝ, E)) (hb : ∀ s, D.lattice.mkQ (b s) = f.1 s)
    (d : D.lattice) (hd : ∀ s, b (s + 1) - D.monodromy (b s) = d) :
    D.defect f = D.image.mkQ d := by
  set b₀ := (D.exists_lift f).choose
  have hb₀ := (D.exists_lift f).choose_spec
  set d₀ := (D.defect_constant f b₀ hb₀).choose
  have hd₀ := (D.defect_constant f b₀ hb₀).choose_spec
  change D.image.mkQ d₀ = D.image.mkQ d
  obtain ⟨l, hl⟩ := D.lifts_differ b₀ b (fun y => by rw [hb₀, hb])
  apply (Submodule.Quotient.eq D.image).mpr
  have hdl : d = d₀ + (l - D.integral l) := by
    apply Subtype.ext
    rw [← hd 0, hl, hl, lift_change, hd₀]
    rfl
  rw [hdl, sub_add_cancel_left, neg_mem_iff]
  exact ⟨l, rfl⟩

/-- The defect is additive. -/
def defectHom (D : Data E) [DiscreteTopology D.lattice] : D.Section →+ D.Coinvariants where
  toFun := D.defect
  map_zero' := by
    rw [D.defect_lift 0 0 (fun s => rfl) 0 (fun s => by simp)]
    rfl
  map_add' f g := by
    obtain ⟨b, hb⟩ := D.exists_lift f
    obtain ⟨d, hd⟩ := D.defect_constant f b hb
    obtain ⟨b', hb'⟩ := D.exists_lift g
    obtain ⟨d', hd'⟩ := D.defect_constant g b' hb'
    rw [D.defect_lift f b hb d hd, D.defect_lift g b' hb' d' hd',
      D.defect_lift (f + g) (b + b') (fun s => by
        simp only [ContinuousMap.add_apply, map_add, hb, hb', AddSubgroup.coe_add]) (d + d')
        (fun s => by
          simp only [ContinuousMap.add_apply, map_add, Submodule.coe_add, ← hd s, ← hd' s]
          abel), map_add]

theorem defectHom_apply (D : Data E) [DiscreteTopology D.lattice] (f : D.Section) :
    D.defectHom f = D.defect f :=
  rfl

/-- The defect vanishes exactly when the section has an exactly covariant continuous lift. -/
theorem defect_zero_iff (D : Data E) [DiscreteTopology D.lattice] (f : D.Section) :
    D.defect f = 0 ↔ ∃ b : C(ℝ, E), (∀ s, D.lattice.mkQ (b s) = f.1 s) ∧
      ∀ s, b (s + 1) = D.monodromy (b s) := by
  constructor
  · intro h0
    obtain ⟨b, hb⟩ := D.exists_lift f
    obtain ⟨d, hd⟩ := D.defect_constant f b hb
    rw [D.defect_lift f b hb d hd, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
    obtain ⟨l, hl⟩ := h0
    refine ⟨b + ContinuousMap.const ℝ (-(l : E)), fun s => ?_, fun s => ?_⟩
    · have hl0 : D.lattice.mkQ (l : E) = 0 := (Submodule.Quotient.mk_eq_zero D.lattice).mpr l.2
      simp only [ContinuousMap.add_apply, ContinuousMap.const_apply, map_add, map_neg, hb, hl0,
        neg_zero, add_zero]
    · have h1 := lift_change D b (-l) s
      simp only [ContinuousMap.add_apply, ContinuousMap.const_apply]
      have h2 : b (s + 1) - D.monodromy (b s) + ((-l - D.integral (-l) : D.lattice) : E) = 0 := by
        rw [hd s, ← hl]
        simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_coe, map_neg,
          Submodule.coe_sub, Submodule.coe_neg]
        abel
      rw [← h1, Submodule.coe_neg] at h2
      exact sub_eq_zero.mp h2
  · rintro ⟨b, hb, hcov⟩
    rw [D.defect_lift f b hb 0 (fun s => by rw [hcov, sub_self]; rfl), map_zero]

/-- A smooth section has zero defect exactly when it has an exactly covariant smooth lift. -/
theorem defect_zero_smooth_iff (D : Data E) [DiscreteTopology D.lattice] (f : D.Section)
    (hf : ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) ∞ f.1) :
    D.defect f = 0 ↔ ∃ b : ℝ → E, ContDiff ℝ ∞ b ∧
      (∀ s, D.lattice.mkQ (b s) = f.1 s) ∧ ∀ s, b (s + 1) = D.monodromy (b s) := by
  rw [D.defect_zero_iff f]
  constructor
  · rintro ⟨b, hb, hcov⟩
    exact ⟨b, contMDiff_iff_contDiff.mp (D.lift_smooth (𝓘(ℝ, ℝ)) f.1 b hf hb), hb, hcov⟩
  · rintro ⟨b, hb, hlift, hcov⟩
    exact ⟨⟨b, hb.continuous⟩, hlift, hcov⟩

/-- A smooth cutoff, zero up to `1/3` and one from `2/3` on. -/
private def cutoff₀ (x : ℝ) : ℝ := Real.smoothTransition (3 * x - 1)

private theorem cutoff₀_contDiff : ContDiff ℝ ∞ cutoff₀ :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

private theorem cutoff₀_zero {x : ℝ} (hx : x ≤ 1 / 3) : cutoff₀ x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem cutoff₀_one {x : ℝ} (hx : 2 / 3 ≤ x) : cutoff₀ x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- For any continuous linear automorphism `M` and vector `v` there is a smooth `b : ℝ → E` with
`b 0 = 0` and `b (s + 1) = M (b s) + v`. -/
theorem smooth_recurrence (M : E ≃L[ℝ] E) (v : E) :
    ∃ b : ℝ → E, ContDiff ℝ ∞ b ∧ b 0 = 0 ∧ ∀ s, b (s + 1) = M (b s) + v := by
  -- the affine map `x ↦ M x + v`, through the datum of the zero lattice
  let D₀ : Data E := ⟨⊥, M, LinearEquiv.refl ℤ _, fun x => by
    have hx : (x : E) = 0 := (Submodule.mem_bot ℤ).mp x.2
    simp [hx]⟩
  let F := D₀.affineLift v
  have hF : ∀ x, F x = M x + v := fun x => rfl
  let b : ℝ → E := fun s => (F ^ ⌊s⌋) (cutoff₀ (Int.fract s) • v)
  have hloc : ∀ n : ℤ, ∀ t ∈ Set.Ioo ((n : ℝ) - 1 / 3) (n + 1),
      b t = (F ^ n) (cutoff₀ (t - n) • v) := by
    intro n t ht
    by_cases htn : (n : ℝ) ≤ t
    · have hfl : ⌊t⌋ = n := Int.floor_eq_iff.mpr ⟨htn, ht.2⟩
      simp only [b, hfl, Int.fract, hfl]
    · push_neg at htn
      have hfl : ⌊t⌋ = n - 1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith [ht.1],
        by push_cast; linarith⟩
      have h1 : cutoff₀ (Int.fract t) = 1 := by
        apply cutoff₀_one
        rw [Int.fract, hfl]
        push_cast
        linarith [ht.1]
      have h0 : cutoff₀ (t - n) = 0 := cutoff₀_zero (by linarith)
      simp only [b, h1, h0, one_smul, zero_smul, hfl]
      rw [zpow_sub_one, Homeomorph.mul_apply]
      congr 1
      apply F.injective
      change F (F.symm v) = F 0
      rw [Homeomorph.apply_symm_apply, hF, map_zero, zero_add]
  refine ⟨b, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro s
    have hs : s ∈ Set.Ioo ((⌊s⌋ : ℝ) - 1 / 3) (⌊s⌋ + 1) :=
      ⟨by linarith [Int.floor_le s], Int.lt_floor_add_one s⟩
    have hsmooth : ContDiff ℝ ∞ (fun t : ℝ => (F ^ ⌊s⌋) (cutoff₀ (t - ⌊s⌋) • v)) :=
      (D₀.affineLift_zpow_contDiff v ⌊s⌋).comp
        ((cutoff₀_contDiff.comp (contDiff_id.sub contDiff_const)).smul contDiff_const)
    apply hsmooth.contDiffAt.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    exact hloc ⌊s⌋ t ht
  · simp only [b, Int.floor_zero, zpow_zero, Int.fract_zero, Homeomorph.one_apply,
      cutoff₀_zero (show (0 : ℝ) ≤ 1 / 3 by norm_num), zero_smul]
  · intro s
    simp only [b, Int.floor_add_one, Int.fract_add_one]
    rw [add_comm ⌊s⌋ 1, zpow_add, zpow_one, Homeomorph.mul_apply, hF]

/-- Every integral class is the defect of a smooth translation section. -/
theorem defect_surjective_smooth (D : Data E) [DiscreteTopology D.lattice] (d : D.lattice) :
    ∃ f : D.Section, ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) ∞ f.1 ∧ D.defect f = D.image.mkQ d := by
  obtain ⟨b, hb, -, hrec⟩ := smooth_recurrence D.monodromy (d : E)
  have hd0 : D.lattice.mkQ (d : E) = 0 := (Submodule.Quotient.mk_eq_zero D.lattice).mpr d.2
  let f : D.Section := ⟨⟨fun s => D.lattice.mkQ (b s),
    D.lattice.continuous_mkQ.comp hb.continuous⟩, fun s => by
      change D.lattice.mkQ (b (s + 1)) = D.fibreMonodromy (D.lattice.mkQ (b s))
      rw [hrec, map_add, hd0, add_zero]
      rfl⟩
  refine ⟨f, (D.lattice_smooth).2.1.comp hb.contMDiff, ?_⟩
  exact D.defect_lift f ⟨b, hb.continuous⟩ (fun s => rfl) d (fun s => by
    change b (s + 1) - D.monodromy (b s) = d
    rw [hrec, add_sub_cancel_left])

/-- An order-connected nonempty set of reals is contractible and locally path-connected. -/
theorem ordConnected_spaces (J : Set ℝ) (hJ : J.OrdConnected) (hne : J.Nonempty) :
    ContractibleSpace J ∧ LocallyPathConnectedSpace J :=
  ⟨hJ.convex.contractibleSpace hne, hJ.convex.locallyPathConnectedSpace⟩

/-- A lattice-valued continuous function on a connected space is constant. -/
private theorem lattice_constant (D : Data E) [DiscreteTopology D.lattice] {X : Type*}
    [TopologicalSpace X] [PreconnectedSpace X] (g : X → E) (hg : Continuous g)
    (hmem : ∀ x, g x ∈ D.lattice) (x y : X) : g x = g y := by
  let g' : X → D.lattice := fun x => ⟨g x, hmem x⟩
  have := PreconnectedSpace.constant inferInstance (hg.subtype_mk hmem) (x := x) (y := y)
  exact congrArg Subtype.val this

/-- Isotopic translation sections have the same defect. -/
theorem defect_isotopy (D : Data E) [DiscreteTopology D.lattice] (f g : D.Section)
    (h : D.Isotopic f g) : D.defect f = D.defect g := by
  obtain ⟨H, h0, h1, hcov⟩ := h
  have hI := ordConnected_spaces (Set.Icc (0 : ℝ) 1) Set.ordConnected_Icc
    ⟨0, by norm_num, by norm_num⟩
  haveI : ContractibleSpace unitInterval := hI.1
  haveI : LocallyPathConnectedSpace unitInterval := hI.2
  obtain ⟨x, hx⟩ := D.lattice.mkQ_surjective (H (0, 0))
  obtain ⟨B, ⟨-, hB⟩, -⟩ := D.lift_unique H (0, 0) x hx
  have hmem : ∀ p : unitInterval × ℝ, B (p.1, p.2 + 1) - D.monodromy (B p) ∈ D.lattice := by
    rintro ⟨t, s⟩
    apply (Submodule.Quotient.eq D.lattice).mp
    change D.lattice.mkQ (B (t, s + 1)) = D.lattice.mkQ (D.monodromy (B (t, s)))
    rw [hB, hcov, ← hB]
    rfl
  have hcont : Continuous (fun p : unitInterval × ℝ => B (p.1, p.2 + 1) - D.monodromy (B p)) :=
    (B.continuous.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))).sub
      (D.monodromy.continuous.comp B.continuous)
  have hconst := D.lattice_constant _ hcont hmem
  let d : D.lattice := ⟨_, hmem (0, 0)⟩
  have hf := D.defect_lift f ⟨fun s => B (0, s), B.continuous.comp
    (continuous_const.prodMk continuous_id)⟩ (fun s => by
      change D.lattice.mkQ (B (0, s)) = f.1 s
      rw [hB, h0]) d (fun s => hconst (0, s) (0, 0))
  have hg := D.defect_lift g ⟨fun s => B (1, s), B.continuous.comp
    (continuous_const.prodMk continuous_id)⟩ (fun s => by
      change D.lattice.mkQ (B (1, s)) = g.1 s
      rw [hB, h1]) d (fun s => hconst (1, s) (0, 0))
  rw [hf, hg]

/-! ### Classification of translation sections -/

/-- Two translation sections are smoothly isotopic when a smooth family of translation sections
over `[0, 1]` joins them. -/
def SmoothIsotopic (D : Data E) [DiscreteTopology D.lattice] (f g : D.Section) : Prop :=
  ∃ H : ℝ × ℝ → D.Fibre,
    ContMDiffOn (𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ, E)) ∞ H (Icc 0 1 ×ˢ Set.univ) ∧
    (∀ s, H (0, s) = f.1 s) ∧ (∀ s, H (1, s) = g.1 s) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, H (t, s + 1) = D.fibreMonodromy (H (t, s))

/-- Lifts of two sections of equal defect can be adjusted by a lattice vector to have the same
lifted defect. -/
theorem exists_adjust (D : Data E) [DiscreteTopology D.lattice] {f g : D.Section}
    (heq : D.defect f = D.defect g) {bf bg : C(ℝ, E)} (hbf : ∀ s, D.lattice.mkQ (bf s) = f.1 s)
    (hbg : ∀ s, D.lattice.mkQ (bg s) = g.1 s) {df dg : D.lattice}
    (hdf : ∀ s, bf (s + 1) - D.monodromy (bf s) = df)
    (hdg : ∀ s, bg (s + 1) - D.monodromy (bg s) = dg) :
    ∃ l : D.lattice, ∀ s, (bg (s + 1) + l) - D.monodromy (bg s + l) = df := by
  rw [D.defect_lift f bf hbf df hdf, D.defect_lift g bg hbg dg hdg] at heq
  obtain ⟨l, hl⟩ := (Submodule.Quotient.eq D.image).mp heq
  refine ⟨l, fun s => ?_⟩
  have h' : l - D.integral l = df - dg := hl
  rw [lift_change, hdg, h', Submodule.coe_sub]
  abel

/-- The straight-line interpolation of two lifts with the same lifted defect reduces to a family
of translation sections. -/
theorem interpolate_covariant (D : Data E) (b b' : ℝ → E) (d : D.lattice)
    (hb : ∀ s, b (s + 1) - D.monodromy (b s) = d) (hb' : ∀ s, b' (s + 1) - D.monodromy (b' s) = d)
    (t s : ℝ) :
    D.lattice.mkQ ((1 - t) • b (s + 1) + t • b' (s + 1)) =
      D.fibreMonodromy (D.lattice.mkQ ((1 - t) • b s + t • b' s)) := by
  rw [fibreMonodromy_mk]
  apply (Submodule.Quotient.eq D.lattice).mpr
  have h1 : b (s + 1) = D.monodromy (b s) + d := by rw [← hb s]; abel
  have h2 : b' (s + 1) = D.monodromy (b' s) + d := by rw [← hb' s]; abel
  rw [h1, h2, map_add, map_smul, map_smul]
  have hd : (1 - t) • (d : E) + t • (d : E) = d := by rw [← add_smul, sub_add_cancel, one_smul]
  have : (1 - t) • (D.monodromy (b s) + (d : E)) + t • (D.monodromy (b' s) + d) -
      ((1 - t) • D.monodromy (b s) + t • D.monodromy (b' s)) = (d : E) := by
    rw [smul_add, smul_add]
    calc _ = (1 - t) • (d : E) + t • (d : E) := by abel
      _ = d := hd
  rw [this]
  exact d.2

/-- Two translation sections are isotopic exactly when they have the same defect. -/
theorem isotopic_iff (D : Data E) [DiscreteTopology D.lattice] (f g : D.Section) :
    D.Isotopic f g ↔ D.defect f = D.defect g := by
  refine ⟨D.defect_isotopy f g, fun heq => ?_⟩
  obtain ⟨bf, hbf⟩ := D.exists_lift f
  obtain ⟨df, hdf⟩ := D.defect_constant f bf hbf
  obtain ⟨bg, hbg⟩ := D.exists_lift g
  obtain ⟨dg, hdg⟩ := D.defect_constant g bg hbg
  obtain ⟨l, hl⟩ := D.exists_adjust heq hbf hbg hdf hdg
  let b' : ℝ → E := fun s => bg s + l
  refine ⟨⟨fun p => D.lattice.mkQ ((1 - (p.1 : ℝ)) • bf p.2 + (p.1 : ℝ) • b' p.2), ?_⟩,
    fun s => ?_, fun s => ?_, fun t s => ?_⟩
  · exact D.lattice.continuous_mkQ.comp
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (bf.continuous.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).smul
          ((bg.continuous.comp continuous_snd).add continuous_const)))
  · change D.lattice.mkQ ((1 - ((0 : unitInterval) : ℝ)) • bf s +
      ((0 : unitInterval) : ℝ) • b' s) = f.1 s
    rw [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero, hbf]
  · have hl0 : D.lattice.mkQ (l : E) = 0 := (Submodule.Quotient.mk_eq_zero D.lattice).mpr l.2
    change D.lattice.mkQ ((1 - ((1 : unitInterval) : ℝ)) • bf s +
      ((1 : unitInterval) : ℝ) • (bg s + l)) = g.1 s
    rw [Set.Icc.coe_one, sub_self, one_smul, zero_smul, zero_add, map_add, hbg, hl0, add_zero]
  · exact D.interpolate_covariant bf b' df hdf hl t s

/-- Two smooth translation sections are smoothly isotopic exactly when they have the same
defect. -/
theorem smoothIsotopic_iff (D : Data E) [DiscreteTopology D.lattice] (f g : D.Section)
    (hf : ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) ∞ f.1)
    (hg : ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) ∞ g.1) :
    D.SmoothIsotopic f g ↔ D.defect f = D.defect g := by
  constructor
  · rintro ⟨H, hH, h0, h1, hcov⟩
    apply D.defect_isotopy f g
    refine ⟨⟨fun p => H ((p.1 : ℝ), p.2), ?_⟩, fun s => h0 s, fun s => h1 s,
      fun t s => hcov t t.2 s⟩
    exact hH.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun p => ⟨p.1.2, Set.mem_univ _⟩)
  · intro heq
    obtain ⟨bf, hbf⟩ := D.exists_lift f
    obtain ⟨df, hdf⟩ := D.defect_constant f bf hbf
    obtain ⟨bg, hbg⟩ := D.exists_lift g
    obtain ⟨dg, hdg⟩ := D.defect_constant g bg hbg
    obtain ⟨l, hl⟩ := D.exists_adjust heq hbf hbg hdf hdg
    have hbfs : ContDiff ℝ ∞ bf := contMDiff_iff_contDiff.mp (D.lift_smooth (𝓘(ℝ, ℝ)) f.1 bf hf hbf)
    have hbgs : ContDiff ℝ ∞ bg := contMDiff_iff_contDiff.mp (D.lift_smooth (𝓘(ℝ, ℝ)) g.1 bg hg hbg)
    let b' : ℝ → E := fun s => bg s + l
    refine ⟨fun p => D.lattice.mkQ ((1 - p.1) • bf p.2 + p.1 • b' p.2), ?_, fun s => ?_,
      fun s => ?_, fun t _ s => ?_⟩
    · apply ContMDiff.contMDiffOn
      apply (D.lattice_smooth).2.1.comp
      apply ContDiff.contMDiff
      exact ((contDiff_const.sub contDiff_fst).smul (hbfs.comp contDiff_snd)).add
        (contDiff_fst.smul ((hbgs.comp contDiff_snd).add contDiff_const))
    · change D.lattice.mkQ ((1 - 0) • bf s + (0 : ℝ) • b' s) = f.1 s
      rw [sub_zero, one_smul, zero_smul, add_zero, hbf]
    · have hl0 : D.lattice.mkQ (l : E) = 0 := (Submodule.Quotient.mk_eq_zero D.lattice).mpr l.2
      change D.lattice.mkQ ((1 - 1) • bf s + (1 : ℝ) • (bg s + l)) = g.1 s
      rw [sub_self, one_smul, zero_smul, zero_add, map_add, hbg, hl0, add_zero]
    · exact D.interpolate_covariant bf b' df hdf hl t s

/-- Translation sections modulo isotopy form the group `Λ / (I - M) Λ`. -/
def isotopyClassEquiv (D : Data E) [DiscreteTopology D.lattice] :
    (D.Section ⧸ D.defectHom.ker) ≃+ D.Coinvariants :=
  QuotientAddGroup.quotientKerEquivOfSurjective D.defectHom (by
    intro y
    obtain ⟨d, rfl⟩ := D.image.mkQ_surjective y
    obtain ⟨f, -, hf⟩ := D.defect_surjective_smooth d
    exact ⟨f, hf⟩)

theorem isotopyClassEquiv_mk (D : Data E) [DiscreteTopology D.lattice] (f : D.Section) :
    D.isotopyClassEquiv (QuotientAddGroup.mk f) = D.defect f :=
  rfl

/-! ### Families over an interval of radii -/

/-- A continuous family of translation sections over an interval lifts jointly, with one
lattice defect for all parameters. -/
theorem interval_joint_lift (D : Data E) [DiscreteTopology D.lattice]
    (J : Set ℝ) (hJ : OrdConnected J) (hne : J.Nonempty)
    (f : C(ℝ × J, D.Fibre))
    (hf : ∀ s r, f (s + 1, r) = D.fibreMonodromy (f (s, r))) :
    ∃ b : C(ℝ × J, E), (∀ s r, D.lattice.mkQ (b (s, r)) = f (s, r)) ∧
      ∃ d : D.lattice, ∀ s r, b (s + 1, r) - D.monodromy (b (s, r)) = d := by
  obtain ⟨hc, hl⟩ := ordConnected_spaces J hJ hne
  haveI := hc
  haveI := hl
  let r₀ : J := ⟨hne.some, hne.some_mem⟩
  obtain ⟨x, hx⟩ := D.lattice.mkQ_surjective (f (0, r₀))
  obtain ⟨b, ⟨-, hb⟩, -⟩ := D.lift_unique f (0, r₀) x hx
  have hmem : ∀ p : ℝ × J, b (p.1 + 1, p.2) - D.monodromy (b p) ∈ D.lattice := by
    rintro ⟨s, r⟩
    apply (Submodule.Quotient.eq D.lattice).mp
    change D.lattice.mkQ (b (s + 1, r)) = D.lattice.mkQ (D.monodromy (b (s, r)))
    rw [hb, hf, ← hb]
    rfl
  have hcont : Continuous (fun p : ℝ × J => b (p.1 + 1, p.2) - D.monodromy (b p)) :=
    (b.continuous.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)).sub
      (D.monodromy.continuous.comp b.continuous)
  exact ⟨b, fun s r => hb (s, r), ⟨_, hmem (0, r₀)⟩,
    fun s r => D.lattice_constant _ hcont hmem (s, r) (0, r₀)⟩

/-- The translation section of a family at one parameter. -/
def familySection (D : Data E) {J : Type v} [TopologicalSpace J]
    (f : C(ℝ × J, D.Fibre)) (hf : ∀ s r, f (s + 1, r) = D.fibreMonodromy (f (s, r)))
    (r : J) : D.Section :=
  ⟨⟨fun s => f (s, r), f.continuous.comp (continuous_id.prodMk continuous_const)⟩, fun s => hf s r⟩

theorem familySection_apply (D : Data E) {J : Type v} [TopologicalSpace J]
    (f : C(ℝ × J, D.Fibre)) (hf : ∀ s r, f (s + 1, r) = D.fibreMonodromy (f (s, r)))
    (r : J) (s : ℝ) : (D.familySection f hf r).1 s = f (s, r) :=
  rfl

/-- A family over an interval whose class vanishes at one parameter has a jointly exactly
covariant lift. -/
theorem interval_joint_zero (D : Data E) [DiscreteTopology D.lattice]
    (J : Set ℝ) (hJ : OrdConnected J) (r₀ : J) (f : C(ℝ × J, D.Fibre))
    (hf : ∀ s r, f (s + 1, r) = D.fibreMonodromy (f (s, r)))
    (hzero : D.defect (D.familySection f hf r₀) = 0) :
    ∃ b : C(ℝ × J, E), (∀ s r, D.lattice.mkQ (b (s, r)) = f (s, r)) ∧
      ∀ s r, b (s + 1, r) = D.monodromy (b (s, r)) := by
  obtain ⟨b, hb, d, hd⟩ := D.interval_joint_lift J hJ ⟨r₀.1, r₀.2⟩ f hf
  rw [D.defect_lift (D.familySection f hf r₀) ⟨fun s => b (s, r₀),
    b.continuous.comp (continuous_id.prodMk continuous_const)⟩ (fun s => hb s r₀) d
    (fun s => hd s r₀), Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hzero
  obtain ⟨l, hl⟩ := hzero
  have hl' : l - D.integral l = d := hl
  have hl0 : D.lattice.mkQ (l : E) = 0 := (Submodule.Quotient.mk_eq_zero D.lattice).mpr l.2
  refine ⟨b + ContinuousMap.const _ (-(l : E)), fun s r => ?_, fun s r => ?_⟩
  · simp only [ContinuousMap.add_apply, ContinuousMap.const_apply, map_add, map_neg, hb, hl0,
      neg_zero, add_zero]
  · have h1 := lift_change D (fun s => b (s, r)) (-l) s
    have h2 : b (s + 1, r) - D.monodromy (b (s, r)) +
        ((-l - D.integral (-l) : D.lattice) : E) = 0 := by
      have h3 : (-l - D.integral (-l) : D.lattice) = -(l - D.integral l) := by
        rw [map_neg]; abel
      rw [hd s r, h3, hl', Submodule.coe_neg, add_neg_cancel]
    rw [← h1, Submodule.coe_neg] at h2
    simp only [ContinuousMap.add_apply, ContinuousMap.const_apply]
    exact sub_eq_zero.mp h2

/-- Two families over an interval with the same class at one parameter are joined by a joint
translation isotopy. -/
theorem interval_joint_isotopy (D : Data E) [DiscreteTopology D.lattice]
    (J : Set ℝ) (hJ : OrdConnected J) (r₀ : J) (f g : C(ℝ × J, D.Fibre))
    (hf : ∀ s r, f (s + 1, r) = D.fibreMonodromy (f (s, r)))
    (hg : ∀ s r, g (s + 1, r) = D.fibreMonodromy (g (s, r)))
    (heq : D.defect (D.familySection f hf r₀) = D.defect (D.familySection g hg r₀)) :
    ∃ H : C(unitInterval × (ℝ × J), D.Fibre),
      (∀ s r, H (0, s, r) = f (s, r)) ∧ (∀ s r, H (1, s, r) = g (s, r)) ∧
      ∀ t s r, H (t, s + 1, r) = D.fibreMonodromy (H (t, s, r)) := by
  obtain ⟨bf, hbf, df, hdf⟩ := D.interval_joint_lift J hJ ⟨r₀.1, r₀.2⟩ f hf
  obtain ⟨bg, hbg, dg, hdg⟩ := D.interval_joint_lift J hJ ⟨r₀.1, r₀.2⟩ g hg
  let sf : C(ℝ, E) := ⟨fun s => bf (s, r₀), bf.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let sg : C(ℝ, E) := ⟨fun s => bg (s, r₀), bg.continuous.comp (continuous_id.prodMk continuous_const)⟩
  obtain ⟨l, hl⟩ := D.exists_adjust heq (bf := sf) (bg := sg) (fun s => hbf s r₀)
    (fun s => hbg s r₀) (fun s => hdf s r₀) (fun s => hdg s r₀)
  have hl' : ∀ s r, (bg (s + 1, r) + l) - D.monodromy (bg (s, r) + l) = df := by
    intro s r
    rw [lift_change D (fun s => bg (s, r)), hdg s r, ← hl 0]
    have := lift_change D (fun s => bg (s, r₀)) l 0
    change _ = bg (0 + 1, r₀) + ↑l - D.monodromy (bg (0, r₀) + ↑l)
    rw [this, hdg 0 r₀]
  have hl0 : D.lattice.mkQ (l : E) = 0 := (Submodule.Quotient.mk_eq_zero D.lattice).mpr l.2
  refine ⟨⟨fun p => D.lattice.mkQ ((1 - (p.1 : ℝ)) • bf p.2 + (p.1 : ℝ) • (bg p.2 + l)), ?_⟩,
    fun s r => ?_, fun s r => ?_, fun t s r => ?_⟩
  · exact D.lattice.continuous_mkQ.comp
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (bf.continuous.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).smul
          ((bg.continuous.comp continuous_snd).add continuous_const)))
  · change D.lattice.mkQ ((1 - ((0 : unitInterval) : ℝ)) • bf (s, r) +
      ((0 : unitInterval) : ℝ) • (bg (s, r) + l)) = f (s, r)
    rw [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero, hbf]
  · change D.lattice.mkQ ((1 - ((1 : unitInterval) : ℝ)) • bf (s, r) +
      ((1 : unitInterval) : ℝ) • (bg (s, r) + l)) = g (s, r)
    rw [Set.Icc.coe_one, sub_self, one_smul, zero_smul, zero_add, map_add, hbg, hl0, add_zero]
  · exact D.interpolate_covariant (fun s => bf (s, r)) (fun s => bg (s, r) + l) df
      (fun s => hdf s r) (fun s => hl' s r) t s

/-- A smooth family over an interval has a smooth joint lift with one lattice defect. -/
theorem interval_smooth_lift (D : Data E) [DiscreteTopology D.lattice]
    (J : Set ℝ) (hJ : OrdConnected J) (hne : J.Nonempty) (f : ℝ × ℝ → D.Fibre)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ, E)) ∞ f (Set.univ ×ˢ J))
    (he : ∀ s r, r ∈ J → f (s + 1, r) = D.fibreMonodromy (f (s, r))) :
    ∃ b : ℝ × ℝ → E, ContDiffOn ℝ ∞ b (Set.univ ×ˢ J) ∧
      (∀ s r, r ∈ J → D.lattice.mkQ (b (s, r)) = f (s, r)) ∧
      ∃ d : D.lattice, ∀ s r, r ∈ J → b (s + 1, r) - D.monodromy (b (s, r)) = d := by
  classical
  let f' : C(ℝ × J, D.Fibre) := ⟨fun p => f (p.1, p.2), hf.continuousOn.comp_continuous
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    (fun p => ⟨Set.mem_univ _, p.2.2⟩)⟩
  obtain ⟨b', hb', d, hd⟩ := D.interval_joint_lift J hJ hne f' (fun s r => he s r r.2)
  let b : ℝ × ℝ → E := fun p => if h : p.2 ∈ J then b' (p.1, ⟨p.2, h⟩) else 0
  have hbJ : ∀ s r (h : r ∈ J), b (s, r) = b' (s, ⟨r, h⟩) := fun s r h => dif_pos h
  have hlift : ∀ s r, r ∈ J → D.lattice.mkQ (b (s, r)) = f (s, r) := by
    intro s r h
    rw [hbJ s r h]
    exact hb' s ⟨r, h⟩
  have hcont : ContinuousOn b (Set.univ ×ˢ J) := by
    rw [continuousOn_iff_continuous_restrict]
    refine Continuous.congr (f := fun p : ↥(Set.univ ×ˢ J) => b' (p.1.1, ⟨p.1.2, p.2.2⟩))
      (b'.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _))) ?_
    intro p
    exact (hbJ p.1.1 p.1.2 p.2.2).symm
  refine ⟨b, ?_, hlift, d, fun s r h => ?_⟩
  · intro p hp
    have hloc := (D.lattice_smooth).2.2 (b p)
    set L := hloc.localInverse
    have hfp : f p = D.lattice.mkQ (b p) := (hlift p.1 p.2 hp.2).symm
    have hL : ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞ L (f p) := by
      rw [hfp]
      exact hloc.localInverse_contMDiffAt
    have hcomp : ContDiffWithinAt ℝ ∞ (L ∘ f) (Set.univ ×ˢ J) p :=
      contMDiffWithinAt_iff_contDiffWithinAt.mp (hL.comp_contMDiffWithinAt p (hf p hp))
    apply hcomp.congr_of_eventuallyEq_of_mem _ hp
    have hnear : ∀ᶠ q in 𝓝[Set.univ ×ˢ J] p, b q ∈ L.target :=
      hcont p hp (L.open_target.mem_nhds hloc.localInverse_mem_target)
    filter_upwards [hnear, self_mem_nhdsWithin] with q hq hqJ
    rw [Function.comp_apply, ← hlift q.1 q.2 hqJ.2]
    exact (hloc.localInverse_left_inv hq).symm
  · rw [hbJ s r h, hbJ (s + 1) r h]
    exact hd s ⟨r, h⟩

/-- Two smooth families over an interval with the same class at one parameter are joined by a
smooth joint translation isotopy. -/
theorem interval_joint_smooth_isotopy (D : Data E) [DiscreteTopology D.lattice]
    (J : Set ℝ) (hJ : OrdConnected J) (r₀ : J)
    (f g : C(ℝ × J, D.Fibre))
    (hf : ∀ s r, f (s + 1, r) = D.fibreMonodromy (f (s, r)))
    (hg : ∀ s r, g (s + 1, r) = D.fibreMonodromy (g (s, r)))
    (F G : ℝ × ℝ → D.Fibre)
    (hF : ∀ s (r : J), F (s, (r : ℝ)) = f (s, r)) (hG : ∀ s (r : J), G (s, (r : ℝ)) = g (s, r))
    (hFs : ContMDiffOn (𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ, E)) ∞ F (Set.univ ×ˢ J))
    (hGs : ContMDiffOn (𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ, E)) ∞ G (Set.univ ×ˢ J))
    (heq : D.defect (D.familySection f hf r₀) = D.defect (D.familySection g hg r₀)) :
    ∃ H : ℝ × (ℝ × ℝ) → D.Fibre,
      ContMDiffOn (𝓘(ℝ, ℝ × (ℝ × ℝ))) (𝓘(ℝ, E)) ∞ H (Icc 0 1 ×ˢ (Set.univ ×ˢ J)) ∧
      (∀ s r, r ∈ J → H (0, s, r) = F (s, r)) ∧
      (∀ s r, r ∈ J → H (1, s, r) = G (s, r)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ s r, r ∈ J → H (t, s + 1, r) = D.fibreMonodromy (H (t, s, r)) := by
  have hFe : ∀ s r, r ∈ J → F (s + 1, r) = D.fibreMonodromy (F (s, r)) := by
    intro s r h
    rw [hF (s + 1) ⟨r, h⟩, hF s ⟨r, h⟩, hf]
  have hGe : ∀ s r, r ∈ J → G (s + 1, r) = D.fibreMonodromy (G (s, r)) := by
    intro s r h
    rw [hG (s + 1) ⟨r, h⟩, hG s ⟨r, h⟩, hg]
  obtain ⟨bF, hbFs, hbF, dF, hdF⟩ := D.interval_smooth_lift J hJ ⟨r₀.1, r₀.2⟩ F hFs hFe
  obtain ⟨bG, hbGs, hbG, dG, hdG⟩ := D.interval_smooth_lift J hJ ⟨r₀.1, r₀.2⟩ G hGs hGe
  have hline : ∀ (b : ℝ × ℝ → E), ContDiffOn ℝ ∞ b (Set.univ ×ˢ J) →
      Continuous (fun s : ℝ => b (s, (r₀ : ℝ))) := fun b hb =>
    hb.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
      (fun s => ⟨Set.mem_univ _, r₀.2⟩)
  let sf : C(ℝ, E) := ⟨fun s => bF (s, r₀), hline bF hbFs⟩
  let sg : C(ℝ, E) := ⟨fun s => bG (s, r₀), hline bG hbGs⟩
  obtain ⟨l, hl⟩ := D.exists_adjust heq (bf := sf) (bg := sg)
    (fun s => by
      change D.lattice.mkQ (bF (s, r₀)) = f (s, r₀)
      rw [hbF s r₀ r₀.2, hF])
    (fun s => by
      change D.lattice.mkQ (bG (s, r₀)) = g (s, r₀)
      rw [hbG s r₀ r₀.2, hG])
    (fun s => hdF s r₀ r₀.2) (fun s => hdG s r₀ r₀.2)
  have hl' : ∀ s r, r ∈ J → (bG (s + 1, r) + l) - D.monodromy (bG (s, r) + l) = dF := by
    intro s r h
    rw [lift_change D (fun s => bG (s, r)), hdG s r h, ← hl 0]
    have := lift_change D (fun s => bG (s, (r₀ : ℝ))) l 0
    change _ = bG (0 + 1, (r₀ : ℝ)) + ↑l - D.monodromy (bG (0, (r₀ : ℝ)) + ↑l)
    rw [this, hdG 0 r₀ r₀.2]
  have hl0 : D.lattice.mkQ (l : E) = 0 := (Submodule.Quotient.mk_eq_zero D.lattice).mpr l.2
  refine ⟨fun p => D.lattice.mkQ ((1 - p.1) • bF p.2 + p.1 • (bG p.2 + l)), ?_,
    fun s r h => ?_, fun s r h => ?_, fun t _ s r h => ?_⟩
  · have hmaps : Set.MapsTo (Prod.snd : ℝ × (ℝ × ℝ) → ℝ × ℝ) (Icc (0 : ℝ) 1 ×ˢ (Set.univ ×ˢ J))
        (Set.univ ×ˢ J) := fun p hp => hp.2
    have hinner : ContDiffOn ℝ ∞
        (fun p : ℝ × (ℝ × ℝ) => (1 - p.1) • bF p.2 + p.1 • (bG p.2 + l))
        (Icc 0 1 ×ˢ (Set.univ ×ˢ J)) :=
      ((contDiffOn_const.sub contDiffOn_fst).smul (hbFs.comp contDiff_snd.contDiffOn hmaps)).add
        (contDiffOn_fst.smul ((hbGs.comp contDiff_snd.contDiffOn hmaps).add contDiffOn_const))
    exact (D.lattice_smooth).2.1.comp_contMDiffOn hinner.contMDiffOn
  · change D.lattice.mkQ ((1 - 0) • bF (s, r) + (0 : ℝ) • (bG (s, r) + l)) = F (s, r)
    rw [sub_zero, one_smul, zero_smul, add_zero, hbF s r h]
  · change D.lattice.mkQ ((1 - 1) • bF (s, r) + (1 : ℝ) • (bG (s, r) + l)) = G (s, r)
    rw [sub_self, one_smul, zero_smul, zero_add, map_add, hbG s r h, hl0, add_zero]
  · exact D.interpolate_covariant (fun s => bF (s, r)) (fun s => bG (s, r) + l) dF
      (fun s => hdF s r h) (fun s => hl' s r h) t s

/-! ### Characters, naturality and integral scope -/

/-- A monodromy-invariant character of the lattice induces a character of the coinvariants. -/
def character (D : Data E) (g : D.lattice →+ ℤ)
    (hg : ∀ l, g (D.integral l) = g l) : D.Coinvariants →+ ℤ :=
  (D.image.liftQ g.toIntLinearMap (by
    rintro _ ⟨l, rfl⟩
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_coe,
      map_sub, AddMonoidHom.coe_toIntLinearMap, hg, sub_self])).toAddMonoidHom

theorem character_mk (D : Data E) (g : D.lattice →+ ℤ)
    (hg : ∀ l, g (D.integral l) = g l) (d : D.lattice) :
    D.character g hg (D.image.mkQ d) = g d :=
  rfl

/-- A family of fibre homeomorphisms intertwining the affine monodromies descends to the mapping
tori. -/
theorem descend_zpow {E' : Type v} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (D : Data E)
    (D' : Data E') (c : E) (c' : E') (Φ : ℝ → D.Fibre ≃ₜ D'.Fibre)
    (hcomm : ∀ s x, Φ (s + 1) (D.affine c x) = D'.affine c' (Φ s x)) (n : ℤ) (s : ℝ)
    (x : D.Fibre) : Φ (s + n) ((D.affine c ^ n) x) = (D'.affine c' ^ n) (Φ s x) := by
  induction n using Int.induction_on generalizing s x with
  | zero => simp
  | succ n ih =>
    have h1 : s + (((n : ℤ) + 1 : ℤ) : ℝ) = (s + ((n : ℤ) : ℝ)) + 1 := by push_cast; ring
    rw [h1, add_comm (n : ℤ) 1, zpow_add, zpow_add, zpow_one, zpow_one, Homeomorph.mul_apply,
      Homeomorph.mul_apply, hcomm, ih]
  | pred n ih =>
    have h1 : s + (((-n : ℤ) - 1 : ℤ) : ℝ) = (s - 1) + ((-n : ℤ) : ℝ) := by push_cast; ring
    rw [h1, zpow_sub_one, zpow_sub_one, Homeomorph.mul_apply, Homeomorph.mul_apply, ih]
    congr 1
    have h2 := hcomm (s - 1) ((D.affine c).symm x)
    rw [sub_add_cancel, Homeomorph.apply_symm_apply] at h2
    have h3 : ∀ y, (D'.affine c')⁻¹ y = (D'.affine c').symm y := fun _ => rfl
    have h4 : ∀ y, (D.affine c)⁻¹ y = (D.affine c).symm y := fun _ => rfl
    rw [h3, h4, h2, Homeomorph.symm_apply_apply]

/-- A family of fibre homeomorphisms, jointly continuous with their inverses and intertwining the
affine monodromies, descends to a homeomorphism of the mapping tori. -/
def descend {E' : Type v} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (D : Data E)
    (D' : Data E') (c : E) (c' : E') (Φ : ℝ → D.Fibre ≃ₜ D'.Fibre)
    (hΦ : Continuous fun p : D.Fibre × ℝ => Φ p.2 p.1)
    (hΦ' : Continuous fun p : D'.Fibre × ℝ => (Φ p.2).symm p.1)
    (hcomm : ∀ s x, Φ (s + 1) (D.affine c x) = D'.affine c' (Φ s x)) :
    D.Total c ≃ₜ D'.Total c' where
  toFun := Quotient.lift (fun p : D.Fibre × ℝ => D'.point c' (Φ p.2 p.1) p.2) (by
    rintro ⟨x, s⟩ ⟨y, t⟩ h
    obtain ⟨n, rfl, rfl⟩ := (D.point_eq_point_iff c x y s t).mp (Quotient.sound h)
    exact (D'.point_eq_point_iff c' _ _ _ _).mpr ⟨n, rfl, (descend_zpow D D' c c' Φ hcomm n s x)⟩)
  invFun := Quotient.lift (fun p : D'.Fibre × ℝ => D.point c ((Φ p.2).symm p.1) p.2) (by
    rintro ⟨x, s⟩ ⟨y, t⟩ h
    obtain ⟨n, rfl, rfl⟩ := (D'.point_eq_point_iff c' x y s t).mp (Quotient.sound h)
    apply (D.point_eq_point_iff c _ _ _ _).mpr ⟨n, rfl, ?_⟩
    apply (Φ (s + n)).injective
    rw [Homeomorph.apply_symm_apply, descend_zpow D D' c c' Φ hcomm n s,
      Homeomorph.apply_symm_apply])
  left_inv z := by
    obtain ⟨x, s, rfl⟩ := D.point_surjective c z
    change D.point c ((Φ s).symm (Φ s x)) s = D.point c x s
    rw [Homeomorph.symm_apply_apply]
  right_inv z := by
    obtain ⟨x, s, rfl⟩ := D'.point_surjective c' z
    change D'.point c' (Φ s ((Φ s).symm x)) s = D'.point c' x s
    rw [Homeomorph.apply_symm_apply]
  continuous_toFun := ((D'.continuous_point c').comp (hΦ.prodMk continuous_snd)).quotient_lift _
  continuous_invFun := ((D.continuous_point c).comp (hΦ'.prodMk continuous_snd)).quotient_lift _

theorem descend_point {E' : Type v} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (D : Data E)
    (D' : Data E') (c : E) (c' : E') (Φ : ℝ → D.Fibre ≃ₜ D'.Fibre)
    (hΦ : Continuous fun p : D.Fibre × ℝ => Φ p.2 p.1)
    (hΦ' : Continuous fun p : D'.Fibre × ℝ => (Φ p.2).symm p.1)
    (hcomm : ∀ s x, Φ (s + 1) (D.affine c x) = D'.affine c' (Φ s x)) (x : D.Fibre) (s : ℝ) :
    D.descend D' c c' Φ hΦ hΦ' hcomm (D.point c x s) = D'.point c' (Φ s x) s :=
  rfl

section Naturality

variable {E' : Type v} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- A linear isomorphism of lattice data intertwining the monodromies. -/
structure Intertwiner (D : Data E) (D' : Data E') where
  /-- The real linear isomorphism. -/
  realMap : E ≃L[ℝ] E'
  /-- Its restriction to the lattices. -/
  latticeMap : D.lattice ≃ₗ[ℤ] D'.lattice
  /-- The restriction agrees with the real map. -/
  latticeMap_apply : ∀ l, (latticeMap l : E') = realMap l
  /-- The real map intertwines the monodromies. -/
  commute : ∀ x, realMap (D.monodromy x) = D'.monodromy (realMap x)

namespace Intertwiner

variable {D : Data E} {D' : Data E'}

/-- The real map carries the lattice onto the lattice. -/
theorem map_lattice (L : Intertwiner D D') :
    D.lattice.map ((L.realMap.toLinearEquiv.restrictScalars ℤ : E ≃ₗ[ℤ] E') : E →ₗ[ℤ] E') =
      D'.lattice := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change L.realMap x ∈ D'.lattice
    rw [← L.latticeMap_apply ⟨x, hx⟩]
    exact (L.latticeMap ⟨x, hx⟩).2
  · intro hy
    refine ⟨(L.latticeMap.symm ⟨y, hy⟩ : E), (L.latticeMap.symm ⟨y, hy⟩).2, ?_⟩
    change L.realMap (L.latticeMap.symm ⟨y, hy⟩ : E) = y
    rw [← L.latticeMap_apply, LinearEquiv.apply_symm_apply]

/-- The isomorphism of tori induced by an intertwiner. -/
def fibreMap (L : Intertwiner D D') : D.Fibre ≃ₜ+ D'.Fibre where
  toAddEquiv :=
    (Submodule.Quotient.equiv D.lattice D'.lattice
      (L.realMap.toLinearEquiv.restrictScalars ℤ) L.map_lattice).toAddEquiv
  continuous_toFun := by
    apply (Submodule.isQuotientMap_mkQ D.lattice).continuous_iff.mpr
    exact (Submodule.continuous_mkQ D'.lattice).comp L.realMap.continuous
  continuous_invFun := by
    apply (Submodule.isQuotientMap_mkQ D'.lattice).continuous_iff.mpr
    exact (Submodule.continuous_mkQ D.lattice).comp L.realMap.symm.continuous

/-- The lattice map intertwines the integral monodromies. -/
theorem latticeMap_integral (L : Intertwiner D D') (l : D.lattice) :
    L.latticeMap (D.integral l) = D'.integral (L.latticeMap l) := by
  apply Subtype.ext
  rw [L.latticeMap_apply, D.integral_apply, L.commute, D'.integral_apply, L.latticeMap_apply]

/-- The lattice map carries `(I - M) Λ` onto `(I - M') Λ'`. -/
theorem map_image (L : Intertwiner D D') :
    D.image.map (L.latticeMap : D.lattice →ₗ[ℤ] D'.lattice) = D'.image := by
  ext y
  constructor
  · rintro ⟨_, ⟨l, rfl⟩, rfl⟩
    refine ⟨L.latticeMap l, ?_⟩
    simp [L.latticeMap_integral]
  · rintro ⟨l, rfl⟩
    refine ⟨_, ⟨L.latticeMap.symm l, rfl⟩, ?_⟩
    have := L.latticeMap_integral (L.latticeMap.symm l)
    rw [LinearEquiv.apply_symm_apply] at this
    simp [this]

/-- The isomorphism of coinvariants induced by an intertwiner. -/
def coinvariantMap (L : Intertwiner D D') : D.Coinvariants ≃+ D'.Coinvariants :=
  (Submodule.Quotient.equiv D.image D'.image L.latticeMap L.map_image).toAddEquiv

theorem fibreMap_mk (L : Intertwiner D D') (x : E) :
    L.fibreMap (D.lattice.mkQ x) = D'.lattice.mkQ (L.realMap x) :=
  rfl

theorem coinvariantMap_mk (L : Intertwiner D D') (d : D.lattice) :
    L.coinvariantMap (D.image.mkQ d) = D'.image.mkQ (L.latticeMap d) :=
  rfl

/-- The torus maps intertwine the torus monodromies. -/
theorem fibreMap_monodromy (L : Intertwiner D D') (x : D.Fibre) :
    L.fibreMap (D.fibreMonodromy x) = D'.fibreMonodromy (L.fibreMap x) := by
  obtain ⟨x, rfl⟩ := D.lattice.mkQ_surjective x
  rw [fibreMonodromy_mk, fibreMap_mk, fibreMap_mk, fibreMonodromy_mk, L.commute]

/-- The image of a translation section under an intertwiner. -/
def sectionMap (L : Intertwiner D D') (f : D.Section) : D'.Section :=
  ⟨⟨fun s => L.fibreMap (f.1 s), L.fibreMap.continuous.comp f.1.continuous⟩, fun s => by
    change L.fibreMap (f.1 (s + 1)) = D'.fibreMonodromy (L.fibreMap (f.1 s))
    rw [f.2 s, fibreMap_monodromy]⟩

theorem sectionMap_apply (L : Intertwiner D D') (f : D.Section) (s : ℝ) :
    (L.sectionMap f).1 s = L.fibreMap (f.1 s) :=
  rfl

/-- The defect is natural under intertwiners. -/
theorem defect_natural [DiscreteTopology D.lattice] [DiscreteTopology D'.lattice]
    (L : Intertwiner D D') (f : D.Section) :
    D'.defect (L.sectionMap f) = L.coinvariantMap (D.defect f) := by
  obtain ⟨b, hb⟩ := D.exists_lift f
  obtain ⟨d, hd⟩ := D.defect_constant f b hb
  rw [D.defect_lift f b hb d hd, coinvariantMap_mk]
  apply D'.defect_lift (L.sectionMap f) ⟨fun s => L.realMap (b s),
    L.realMap.continuous.comp b.continuous⟩ (fun s => by
      change D'.lattice.mkQ (L.realMap (b s)) = L.fibreMap (f.1 s)
      rw [← hb, fibreMap_mk])
  intro s
  change L.realMap (b (s + 1)) - D'.monodromy (L.realMap (b s)) = _
  rw [← L.commute, ← map_sub, hd, L.latticeMap_apply]

/-- The affine change of coordinates `[x, s] ↦ [L x + [a], s]` between affine mapping tori, for
`L c + a - M' a - c' ∈ Λ'`. -/
def affineConjugacy (L : Intertwiner D D') (c : E) (c' a : E')
    (h : L.realMap c + a - D'.monodromy a - c' ∈ D'.lattice) : D.Total c ≃ₜ D'.Total c' :=
  D.descend D' c c' (fun _ => L.fibreMap.toHomeomorph.trans (Homeomorph.addRight
      (D'.lattice.mkQ a)))
    (((L.fibreMap.continuous.comp continuous_fst).add continuous_const))
    (by
      change Continuous (fun p : D'.Fibre × ℝ => L.fibreMap.symm (p.1 + -D'.lattice.mkQ a))
      exact L.fibreMap.symm.continuous.comp (continuous_fst.add continuous_const))
    (by
      intro s x
      obtain ⟨x, rfl⟩ := D.lattice.mkQ_surjective x
      change D'.lattice.mkQ (L.realMap (D.monodromy x + c) + a) =
        D'.lattice.mkQ (D'.monodromy (L.realMap x + a) + c')
      apply (Submodule.Quotient.eq D'.lattice).mpr
      have : L.realMap (D.monodromy x + c) + a - (D'.monodromy (L.realMap x + a) + c') =
          L.realMap c + a - D'.monodromy a - c' := by
        rw [map_add, map_add, L.commute]
        abel
      rw [this]
      exact h)

theorem affineConjugacy_mk (L : Intertwiner D D') (c : E) (c' a : E')
    (h : L.realMap c + a - D'.monodromy a - c' ∈ D'.lattice) (x : D.Fibre) (s : ℝ) :
    L.affineConjugacy c c' a h (D.point c x s) =
      D'.point c' (L.fibreMap x + D'.lattice.mkQ a) s :=
  rfl

/-- Conjugating a translation by an affine change of coordinates gives the translation by the
image section. -/
theorem affineConjugacy_translation (L : Intertwiner D D') (c : E) (c' a : E')
    (h : L.realMap c + a - D'.monodromy a - c' ∈ D'.lattice) (f : D.Section) (z : D.Total c) :
    L.affineConjugacy c c' a h (D.translation c f z) =
      D'.translation c' (L.sectionMap f) (L.affineConjugacy c c' a h z) := by
  obtain ⟨x, s, rfl⟩ := D.point_surjective c z
  rw [translation_mk, affineConjugacy_mk, affineConjugacy_mk, translation_mk, sectionMap_apply,
    map_add]
  congr 1
  abel

end Intertwiner

end Naturality

/-- The first-coordinate character on `ℤ²` is not injective. -/
theorem identity_character_not_injective : ¬ Function.Injective (fun z : ℤ × ℤ => z.1) := by
  intro h
  have := @h (0, 0) (0, 1) rfl
  simp at this

/-- For `M = -1` on `ℤ` the coinvariants are `ℤ / 2`. -/
def neg_identity_coinvariants :
    (ℤ ⧸ LinearMap.range (LinearMap.id - (-LinearMap.id : ℤ →ₗ[ℤ] ℤ))) ≃+ ZMod 2 :=
  (Submodule.quotEquivOfEq _ (Ideal.span {((2 : ℕ) : ℤ)}) (by
    ext z
    simp only [LinearMap.mem_range, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.neg_apply, sub_neg_eq_add, LinearMap.add_apply, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y, by push_cast; ring⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y, by push_cast; ring⟩)).toAddEquiv.trans
    (Int.quotientSpanNatEquivZMod 2).toAddEquiv

theorem neg_identity_coinvariants_mk (z : ℤ) :
    neg_identity_coinvariants (Submodule.Quotient.mk z) = (z : ZMod 2) :=
  rfl

/-- Reversing a relative comparison negates its defect, and composing comparisons adds them. -/
theorem relative_defect_laws (D : Data E) [DiscreteTopology D.lattice] (f g : D.Section) :
    D.defect (-f) = -D.defect f ∧ D.defect (f + g) = D.defect f + D.defect g :=
  ⟨D.defectHom.map_neg f, D.defectHom.map_add f g⟩

end Data

end MappingTorus.LatticeModel

end
