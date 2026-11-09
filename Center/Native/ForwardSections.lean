/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.ForwardStalks
import Center.Native.CharacterSection
import Lib.Topology.Sheaves.FiniteComplementExtension
import Lib.Topology.Sheaves.OpenRestriction.StalkCriterion

/-!
# Column zero of the forward page: the global sections of `F_b = Rᵇ f_* ℤ`

For `b = 1, 2, 3` (indexed by `i : Fin 3`, `b = i + 1`) the actual global restriction map

  `R_b = ζ_b r_b : Γ(B, F_b) → Γ(U, F_b) ≅ ℤ`

is restriction to the regular locus `U = regularOpen` followed by the fixed marking of the regular
sections (`regularSectionsEquivInt`) (textbook P017a).

* `regularRestriction ℓ i` is `R_b`; `nearbyGlobalCoordinate ℓ i` is the same marking read on the
  global sections `Γ(B, j_* j^* F_b) = Γ(U, F_b)` of the nearby extension, and
  `nearbyGlobalCoordinate_unit` says that the restriction unit `ρ_b` followed by this coordinate is
  `R_b`.  `nearbyIntegerGerm ℓ i y n` is the germ at `y` of the nearby section with coordinate `n`.
* `finiteBasePoint j` are the two cone points `[t₁ i]` and `[i]` of the base, and
  `regularOpen_complement` says that the regular locus is the complement of the cusp and these two
  points.
* `regularRestriction_injective`: `R_b` is injective as soon as every stalk of `ρ_b` is injective
  (textbook P017a: "injectivity follows from the injective stalk units (F), (C) and ordinary
  regular restriction"); `stalkUnit_injective_from_fibre_squares` derives the injectivity of the
  stalk units at the three singular points from the commuting squares (F), (C) with bijective
  evaluations and injective specializations, and at the regular points from the restriction
  isomorphism.  `regularRestriction_injective_from_models` is the same with the literal model
  evaluations and marked specializations.
* `singularBasePoint j`, `singularMonodromy j`: the cusp and the two cone points with their
  monodromies `a₀, a₁, a₂`; `singularCommonGenerator j i` is the marked generator `g_b` of the
  invariant line, of infinite order (`singularCommonGenerator_infinite`).
-/

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Center.Native
open scoped ContinuousMap

universe u v w

namespace Center.Native.ForwardPage

/-! ## The global restriction map and the nearby coordinate -/

/-- The actual global restriction map `R_b = ζ_b r_b : Γ(B, F_b) → ℤ`: restriction to the regular
locus followed by the fixed marking of the regular sections (textbook P017a). -/
def regularRestriction (ℓ : ℤ) (i : Fin 3) :
    (directImage ℓ (i.val + 1)).obj.obj (op ⊤) →+ ℤ :=
  (regularSectionsEquivInt ℓ i).toAddMonoidHom.comp
    ((TopCat.Sheaf.OpenRestriction.restrictionGlobalEquiv regularOpen (directImage ℓ (i.val + 1))).symm.toAddMonoidHom.comp
      ((directImage ℓ (i.val + 1)).obj.map (homOfLE (show regularOpen ≤ ⊤ from le_top)).op).hom)

/-- The marking of the global sections `Γ(B, j_* j^* F_b) = Γ(U, F_b) ≅ ℤ` of the nearby
extension. -/
def nearbyGlobalCoordinate (ℓ : ℤ) (i : Fin 3) :
    ((TopCat.Sheaf.OpenRestriction.nearbyExtension regularOpen).obj (directImage ℓ (i.val + 1))).obj.obj (op ⊤) ≃+ ℤ :=
  ((TopCat.Sheaf.OpenRestriction.nearbyExtensionObjIso regularOpen (directImage ℓ (i.val + 1)) ⊤).addCommGroupIsoToAddEquiv.trans
    (((directImage ℓ (i.val + 1)).obj.mapIso
      (eqToIso (congrArg op (top_inf_eq regularOpen)))).addCommGroupIsoToAddEquiv)).trans
    ((TopCat.Sheaf.OpenRestriction.restrictionGlobalEquiv regularOpen (directImage ℓ (i.val + 1))).symm.trans
      (regularSectionsEquivInt ℓ i))

/-- The restriction unit `ρ_b` on global sections followed by the nearby coordinate is the global
restriction map `R_b`. -/
theorem nearbyGlobalCoordinate_unit (ℓ : ℤ) (i : Fin 3)
    (x : (directImage ℓ (i.val + 1)).obj.obj (op ⊤)) :
    nearbyGlobalCoordinate ℓ i ((restrictionUnit ℓ (i.val + 1)).hom.app (op ⊤) x) =
    regularRestriction ℓ i x := by
  let F := directImage ℓ (i.val + 1)
  have h := TopCat.Sheaf.OpenRestriction.nearbyExtensionObjIso_hom_nearbyRestrictionUnit_app
    regularOpen F ⊤ x
  change (regularSectionsEquivInt ℓ i)
      ((TopCat.Sheaf.OpenRestriction.restrictionGlobalEquiv regularOpen F).symm
        (F.obj.map (eqToHom (congrArg op (top_inf_eq regularOpen)))
          ((TopCat.Sheaf.OpenRestriction.nearbyExtensionObjIso regularOpen F ⊤).hom
            (((TopCat.Sheaf.OpenRestriction.nearbyRestrictionUnit regularOpen).app F).hom.app
              (op ⊤) x)))) =
    (regularSectionsEquivInt ℓ i)
      ((TopCat.Sheaf.OpenRestriction.restrictionGlobalEquiv regularOpen F).symm
        (F.obj.map (homOfLE (show regularOpen ≤ ⊤ from le_top)).op x))
  rw [h]
  congr 2
  change (F.presheaf.map (homOfLE inf_le_left).op ≫
      F.presheaf.map (eqToHom (congrArg op (top_inf_eq regularOpen)))) x = _
  rw [← F.presheaf.map_comp]
  rfl

/-- The germ at `y` of the nearby section with coordinate `n`. -/
def nearbyIntegerGerm (ℓ : ℤ) (i : Fin 3) (y : CompactBase) (n : ℤ) :
    TopCat.Sheaf.OpenRestriction.nearbySectionsStalk regularOpen (directImage ℓ (i.val + 1)) y :=
  ((TopCat.Sheaf.OpenRestriction.nearbyExtension regularOpen).obj (directImage ℓ (i.val + 1))).presheaf.germ
    ⊤ y (by trivial) ((nearbyGlobalCoordinate ℓ i).symm n)

/-- `R_b` is injective as soon as every stalk of the restriction unit `ρ_b` is injective
(textbook P017a). -/
theorem regularRestriction_injective (ℓ : ℤ) (i : Fin 3)
    (N04b_N05b : ∀ y : CompactBase,
      Function.Injective (stalkUnit ℓ (i.val + 1) y)) :
    Function.Injective (regularRestriction ℓ i) := by
  have htop := TopCat.Presheaf.app_injective_of_stalkFunctor_map_injective
    (restrictionUnit ℓ (i.val + 1)).hom ⊤ (fun y _ => N04b_N05b y)
  intro x x' hxx'
  rw [← nearbyGlobalCoordinate_unit, ← nearbyGlobalCoordinate_unit] at hxx'
  exact htop ((nearbyGlobalCoordinate ℓ i).injective hxx')

/-! ## The singular points of the base -/

/-- The two cone points `[t₁ i]` (order three) and `[i]` (order four) of the base. -/
def finiteBasePoint (j : Fin 2) : CompactBase :=
  (![((baseMk ⟨t₁ * Complex.I, by simp [t₁_pos]⟩ : BaseOrbifold) : CompactBase),
    ((baseMk ⟨Complex.I, by simp⟩ : BaseOrbifold) : CompactBase)] : Fin 2 → CompactBase) j

/-- The cone points are the exceptional finite values of the base. -/
private theorem finiteBasePoint_eq_finiteValue (j : Fin 2) : finiteBasePoint j = CharacterSection.finiteValue j := by
  fin_cases j <;> rfl

/-- The two cone points are distinct. -/
theorem finiteBasePoint_injective : Function.Injective finiteBasePoint := by
  intro j k hjk
  rw [finiteBasePoint_eq_finiteValue, finiteBasePoint_eq_finiteValue] at hjk
  fin_cases j <;> fin_cases k
  · rfl
  · exact absurd hjk CharacterSection.exceptionalValues_distinct.2.2
  · exact absurd hjk.symm CharacterSection.exceptionalValues_distinct.2.2
  · rfl

/-- The regular locus is the complement of the cusp and the two cone points. -/
theorem regularOpen_complement (y : CompactBase) :
    y ∉ regularOpen ↔ y = cuspPoint ∨ ∃ j : Fin 2, y = finiteBasePoint j := by
  have h : y ∈ (regularOpen : Set CompactBase) ↔ y ∈ ((CharacterSection.exceptionalValues : Set CompactBase)ᶜ) := by
    rw [Center.Native.CharacterSection.regularOpen_complement]
  change ¬ y ∈ (regularOpen : Set CompactBase) ↔ _
  rw [h, Set.notMem_compl_iff]
  simp only [CharacterSection.exceptionalValues, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff, Fin.exists_fin_two, finiteBasePoint_eq_finiteValue]

/-- The cusp is not a cone point. -/
private theorem cuspPoint_ne_finiteBasePoint (j : Fin 2) : cuspPoint ≠ finiteBasePoint j := by
  rw [finiteBasePoint_eq_finiteValue]
  fin_cases j
  · exact CharacterSection.exceptionalValues_distinct.1
  · exact CharacterSection.exceptionalValues_distinct.2.1

/-- A stalk map of `AddCommGrpCat` that composes with a bijection to an injection is injective. -/
private theorem injective_of_comp_eq {A A' B B' : AddCommGrpCat.{0}} (s : A ⟶ B) (ν : B ⟶ B')
    (e : A ⟶ A') (P : A' ⟶ B') (hsq : s ≫ ν = e ≫ P) (he : Function.Injective e)
    (hP : Function.Injective P) : Function.Injective s := by
  intro a a' haa'
  apply he
  apply hP
  have h₁ := ConcreteCategory.congr_hom hsq a
  have h₂ := ConcreteCategory.congr_hom hsq a'
  simp only [ConcreteCategory.comp_apply] at h₁ h₂
  rw [← h₁, ← h₂, haa']

/-- The restriction unit is an isomorphism on the stalks at regular points. -/
private theorem stalkUnit_isIso_of_mem (ℓ : ℤ) (b : ℕ) (y : CompactBase) (hy : y ∈ regularOpen) :
    IsIso (stalkUnit ℓ b y) :=
  TopCat.Sheaf.OpenRestriction.nearbyStalkUnit_isIso_of_mem regularOpen (directImage ℓ b) y hy

/-- The stalk units at all points are injective, given the commuting squares (F), (C) at the
three singular points with bijective evaluations and injective specializations (textbook
P017a). -/
theorem stalkUnit_injective_from_fibre_squares (ℓ : ℤ) (i : Fin 3)
    (A : Fin 3 → AddCommGrpCat.{0}) (B : Fin 3 → AddCommGrpCat.{0})
    (e : ∀ j : Fin 3, (directImage ℓ (i.val + 1)).presheaf.stalk
      ((![cuspPoint, finiteBasePoint 0, finiteBasePoint 1] : Fin 3 → CompactBase) j) ⟶ A j)
    (ν : ∀ j : Fin 3, TopCat.Sheaf.OpenRestriction.nearbySectionsStalk regularOpen
      (directImage ℓ (i.val + 1)) ((![cuspPoint, finiteBasePoint 0, finiteBasePoint 1] : Fin 3 → CompactBase) j) ⟶ B j)
    (P : ∀ j : Fin 3, A j ⟶ B j)
    (N04_N05 : ∀ j, Function.Bijective (e j))
    (N04a_N05b : ∀ j, stalkUnit ℓ (i.val + 1)
      ((![cuspPoint, finiteBasePoint 0, finiteBasePoint 1] : Fin 3 → CompactBase) j) ≫ ν j = e j ≫ P j)
    (N04b_N05a : ∀ j, Function.Injective (P j)) :
    ∀ y : CompactBase, Function.Injective (stalkUnit ℓ (i.val + 1) y) := by
  have hsing : ∀ j : Fin 3, Function.Injective (stalkUnit ℓ (i.val + 1)
      ((![cuspPoint, finiteBasePoint 0, finiteBasePoint 1] : Fin 3 → CompactBase) j)) := fun j =>
    injective_of_comp_eq _ _ _ _ (N04a_N05b j) (N04_N05 j).1 (N04b_N05a j)
  intro y
  by_cases hy : y ∈ regularOpen
  · have := stalkUnit_isIso_of_mem ℓ (i.val + 1) y hy
    exact (ConcreteCategory.bijective_of_isIso (stalkUnit ℓ (i.val + 1) y)).1
  · rcases (regularOpen_complement y).mp hy with rfl | ⟨j, rfl⟩
    · exact hsing 0
    · fin_cases j
      · exact hsing 1
      · exact hsing 2

/-- `R_b` is injective, from the commuting squares (F), (C) at the singular points (textbook
P017a). -/
theorem regularRestriction_injective_from_fibre_squares (ℓ : ℤ) (i : Fin 3)
    (A : Fin 3 → AddCommGrpCat.{0}) (B : Fin 3 → AddCommGrpCat.{0})
    (e : ∀ j : Fin 3, (directImage ℓ (i.val + 1)).presheaf.stalk
      ((![cuspPoint, finiteBasePoint 0, finiteBasePoint 1] : Fin 3 → CompactBase) j) ⟶ A j)
    (ν : ∀ j : Fin 3, TopCat.Sheaf.OpenRestriction.nearbySectionsStalk regularOpen
      (directImage ℓ (i.val + 1)) ((![cuspPoint, finiteBasePoint 0, finiteBasePoint 1] : Fin 3 → CompactBase) j) ⟶ B j)
    (P : ∀ j : Fin 3, A j ⟶ B j)
    (N04_N05 : ∀ j, Function.Bijective (e j))
    (N04a_N05b : ∀ j, stalkUnit ℓ (i.val + 1)
      ((![cuspPoint, finiteBasePoint 0, finiteBasePoint 1] : Fin 3 → CompactBase) j) ≫ ν j = e j ≫ P j)
    (N04b_N05a : ∀ j, Function.Injective (P j)) :
    Function.Injective (regularRestriction ℓ i) :=
  regularRestriction_injective ℓ i
    (stalkUnit_injective_from_fibre_squares ℓ i A B e ν P N04_N05 N04a_N05b N04b_N05a)

/-- The three singular points of the base: the cusp and the two cone points. -/
def singularBasePoint (j : Fin 3) : CompactBase :=
  (![cuspPoint, finiteBasePoint 0, finiteBasePoint 1] : Fin 3 → CompactBase) j

/-- The monodromies `a₀, a₁, a₂` at the cusp and the two cone points. -/
def singularMonodromy (j : Fin 3) : Γ :=
  (![a₀, a₁, a₂] : Fin 3 → Γ) j

/-- The marked generator `g_b` (`γ`, `q`, `γuw`) of the `Γ`-invariant line, as an element of the
invariants of the local monodromy. -/
def singularCommonGenerator (j : Fin 3) (i : Fin 3) : monodromyInvariants (singularMonodromy j) (i.val + 1) :=
  ⟨((torusInvariantsEquivInt i).symm 1).val,
    ((torusInvariantsEquivInt i).symm 1).property (singularMonodromy j)⟩

/-- The marked generator has infinite order. -/
theorem singularCommonGenerator_infinite (j i : Fin 3) :
    Function.Injective (fun n : ℤ => n • singularCommonGenerator j i) := by
  intro n m hnm
  have hval : ((torusInvariantsEquivInt i).symm n).val = ((torusInvariantsEquivInt i).symm m).val := by
    have h := congrArg Subtype.val hnm
    simp only [AddSubgroup.coe_zsmul, singularCommonGenerator] at h
    rw [show n = n • (1 : ℤ) by simp, show m = m • (1 : ℤ) by simp, map_zsmul, map_zsmul]
    simpa using h
  exact (torusInvariantsEquivInt i).symm.injective (Subtype.ext hval)

/-- The positive-degree model evaluation at a point is bijective under the cofinal bijectivity
of the fibre evaluations. -/
private theorem modelSingularEvaluationPositive_bijective_of_cofinal (ℓ : ℤ)
    (C1 : ProjectionTopology ℓ) (y : CompactBase) (S : Type) [TopologicalSpace S] [T2Space S]
    [MetrizableSpace S]
    (hS : S ≃ₜ CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre.Fibre
      (toricCuspCap.projectionHom ℓ) y)
    (hLC : LocallyContractibleSpace S) (q : ℕ)
    (hcof : ∀ (U : Opens CompactBase), y ∈ U → ∃ (V : Opens CompactBase) (_hVU : V ≤ U)
      (hyV : y ∈ V), Function.Bijective (literalFibreOpenEvaluation ℓ C1 y (q + 1) V hyV)) :
    Function.Bijective (modelSingularEvaluationPositive ℓ C1 y S hS hLC q) := by
  have h₁ := finiteModelEvaluation_bijective ℓ C1 y S hS (q + 1) hcof
  have h₂ := ConcreteCategory.bijective_of_isIso
    (TopCat.SingularCochainSheaf.constantSheafCohomologyIsoSingular (TopCat.of S) IntCoeff hLC q).hom
  have h : ⇑(modelSingularEvaluationPositive ℓ C1 y S hS hLC q) =
      ⇑(TopCat.SingularCochainSheaf.constantSheafCohomologyIsoSingular (TopCat.of S) IntCoeff hLC q).hom ∘
        ⇑(finiteModelEvaluation ℓ C1 y S hS (q + 1)) := by
    funext x
    exact ConcreteCategory.comp_apply _ _ x
  rw [h]
  exact h₂.comp h₁

/-- `R_b` is injective, from the literal model evaluations at the singular points: they are
bijective under the cofinal bijectivity of the fibre evaluations, and the marked
specializations are injective (textbook P017a with the inputs (F), (C)). -/
theorem regularRestriction_injective_from_models (ℓ : ℤ) (C1 : ProjectionTopology ℓ) (i : Fin 3)
    (S : Fin 3 → Type) [∀ j, TopologicalSpace (S j)] [∀ j, T2Space (S j)] [∀ j, MetrizableSpace (S j)]
    (hS : ∀ j, S j ≃ₜ CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre.Fibre
      (toricCuspCap.projectionHom ℓ) (singularBasePoint j))
    (hLC : ∀ j, LocallyContractibleSpace (S j))
    (π : ∀ j, C(Torus 4, S j))
    (hπ : ∀ j x, π j (torusActionMap (singularMonodromy j) x) = π j x)
    (ν : ∀ j, TopCat.Sheaf.OpenRestriction.nearbySectionsStalk regularOpen
      (directImage ℓ (i.val + 1)) (singularBasePoint j) ⟶
      AddCommGrpCat.of (monodromyInvariants (singularMonodromy j) (i.val + 1)))
    (RF_RC_cofinal : ∀ j (U : Opens CompactBase), singularBasePoint j ∈ U →
      ∃ (V : Opens CompactBase) (_hVU : V ≤ U) (hyV : singularBasePoint j ∈ V),
        Function.Bijective (literalFibreOpenEvaluation ℓ C1 (singularBasePoint j) (i.val + 1) V hyV))
    (RF_RC_square : ∀ j, stalkUnit ℓ (i.val + 1) (singularBasePoint j) ≫ ν j =
      modelSingularEvaluationPositive ℓ C1 (singularBasePoint j) (S j) (hS j) (hLC j) i.val ≫
        AddCommGrpCat.ofHom (markedSpecialization (singularMonodromy j) (i.val + 1) (S j) (π j) (hπ j)))
    (RF_RC_injective : ∀ j, Function.Injective
      (markedSpecialization (singularMonodromy j) (i.val + 1) (S j) (π j) (hπ j))) :
    Function.Injective (regularRestriction ℓ i) :=
  regularRestriction_injective_from_fibre_squares ℓ i
    (fun j => AddCommGrpCat.of (singularModelCohomology (S j) (i.val + 1)))
    (fun j => AddCommGrpCat.of (monodromyInvariants (singularMonodromy j) (i.val + 1)))
    (fun j => modelSingularEvaluationPositive ℓ C1 (singularBasePoint j) (S j) (hS j) (hLC j) i.val)
    ν
    (fun j => AddCommGrpCat.ofHom
      (markedSpecialization (singularMonodromy j) (i.val + 1) (S j) (π j) (hπ j)))
    (fun j => modelSingularEvaluationPositive_bijective_of_cofinal ℓ C1 (singularBasePoint j)
      (S j) (hS j) (hLC j) i.val (RF_RC_cofinal j))
    RF_RC_square RF_RC_injective

/-! ## The image of the global restriction map -/

/-- The restriction unit is a monomorphism of sheaves as soon as its stalks are injective. -/
private theorem restrictionUnit_mono (ℓ : ℤ) (b : ℕ)
    (hinj : ∀ y : CompactBase, Function.Injective (stalkUnit ℓ b y)) :
    Mono (restrictionUnit ℓ b) := by
  have : ∀ y : CompactBase, Mono ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map
      (restrictionUnit ℓ b).hom) := fun y =>
    (AddCommGrpCat.mono_iff_injective _).2 (hinj y)
  exact TopCat.Presheaf.mono_of_stalk_mono _

/-- The germ of the image of a global section under the restriction unit is the integer germ of
its global restriction value. -/
private theorem nearbyIntegerGerm_regularRestriction (ℓ : ℤ) (i : Fin 3) (y : CompactBase)
    (x : (directImage ℓ (i.val + 1)).obj.obj (op ⊤)) :
    nearbyIntegerGerm ℓ i y (regularRestriction ℓ i x) =
      stalkUnit ℓ (i.val + 1) y
        ((directImage ℓ (i.val + 1)).presheaf.germ ⊤ y (by trivial) x) := by
  unfold nearbyIntegerGerm
  rw [← nearbyGlobalCoordinate_unit, AddEquiv.symm_apply_apply]
  have h := ConcreteCategory.congr_hom (TopCat.Sheaf.OpenRestriction.germ_nearbyStalkUnit
    regularOpen (directImage ℓ (i.val + 1)) y ⊤ (by trivial)) x
  simp only [ConcreteCategory.comp_apply] at h
  exact h.symm

set_option linter.unusedVariables false in
/-- The image of `R_b` is `k_b ℤ` once the integer germs in the image of the stalk units are
described by the two divisibility conditions at two points (textbook P017, P017a: the
intersection of the two finite-point conditions; `k = lcm`). -/
theorem regularRestriction_range (ℓ : ℤ) (i : Fin 3)
    (y₁ y₂ : CompactBase) (hpoints : y₁ ≠ y₂)
    (hinj : ∀ y : CompactBase, Function.Injective (stalkUnit ℓ (i.val + 1) y))
    (hlocal : ∀ (y : CompactBase) (n : ℤ),
      nearbyIntegerGerm ℓ i y n ∈ (stalkUnit ℓ (i.val + 1) y).hom.range ↔
      ((y = y₁ → ((![3, 1, 1] : Fin 3 → ℤ) i) ∣ n) ∧
       (y = y₂ → ((![4, 2, 2] : Fin 3 → ℤ) i) ∣ n))) :
    (regularRestriction ℓ i).range = AddSubgroup.zmultiples ((![12, 2, 2] : Fin 3 → ℤ) i) := by
  have := restrictionUnit_mono ℓ (i.val + 1) hinj
  have hlcm : ∀ n : ℤ, ((![3, 1, 1] : Fin 3 → ℤ) i ∣ n ∧ (![4, 2, 2] : Fin 3 → ℤ) i ∣ n) ↔
      (![12, 2, 2] : Fin 3 → ℤ) i ∣ n := by
    intro n
    fin_cases i
    all_goals simp
    omega
  ext n
  rw [Int.mem_zmultiples_iff, ← hlcm]
  constructor
  · rintro ⟨x, rfl⟩
    have hmem : ∀ y, nearbyIntegerGerm ℓ i y (regularRestriction ℓ i x) ∈
        (stalkUnit ℓ (i.val + 1) y).hom.range := fun y =>
      ⟨_, (nearbyIntegerGerm_regularRestriction ℓ i y x).symm⟩
    exact ⟨((hlocal y₁ _).mp (hmem y₁)).1 rfl, ((hlocal y₂ _).mp (hmem y₂)).2 rfl⟩
  · rintro ⟨h₁, h₂⟩
    obtain ⟨x, hx⟩ := (TopCat.Presheaf.globalSection_mem_range_iff_stalkwise
      (restrictionUnit ℓ (i.val + 1)) ((nearbyGlobalCoordinate ℓ i).symm n)).mpr (fun y => by
        obtain ⟨s, hs⟩ := (hlocal y n).mpr ⟨fun _ => h₁, fun _ => h₂⟩
        exact ⟨s, hs⟩)
    refine ⟨x, ?_⟩
    rw [← nearbyGlobalCoordinate_unit]
    exact (congrArg (nearbyGlobalCoordinate ℓ i) hx).trans (AddEquiv.apply_symm_apply _ _)

set_option linter.unusedVariables false in
/-- The integer germs in the image of the stalk units, from the squares (F), (C): no condition
at regular points and at the cusp (whose specialization is onto), and divisibility by the
common-line index at the two cone points (textbook P017a). -/
theorem nearbyIntegerGerm_mem_range (ℓ : ℤ) (i : Fin 3)
    (A : Fin 3 → AddCommGrpCat.{0}) (B : Fin 3 → AddCommGrpCat.{0})
    (e : ∀ j : Fin 3, (directImage ℓ (i.val + 1)).presheaf.stalk
      ((![cuspPoint, finiteBasePoint 0, finiteBasePoint 1] : Fin 3 → CompactBase) j) ⟶ A j)
    (ν : ∀ j : Fin 3, TopCat.Sheaf.OpenRestriction.nearbySectionsStalk regularOpen
      (directImage ℓ (i.val + 1)) ((![cuspPoint, finiteBasePoint 0, finiteBasePoint 1] : Fin 3 → CompactBase) j) ⟶ B j)
    (P : ∀ j : Fin 3, A j ⟶ B j)
    (N04_N05 : ∀ j, Function.Bijective (e j))
    (N04a_N05b : ∀ j, stalkUnit ℓ (i.val + 1)
      ((![cuspPoint, finiteBasePoint 0, finiteBasePoint 1] : Fin 3 → CompactBase) j) ≫ ν j = e j ≫ P j)
    (N04b_N05a : ∀ j, Function.Injective (P j))
    (hν : ∀ j, Function.Bijective (ν j))
    (g : ∀ j : Fin 3, B j)
    (hg : ∀ j : Fin 3, Function.Injective (fun n : ℤ => n • g j))
    (hmark : ∀ (j : Fin 3) (n : ℤ), ν j (nearbyIntegerGerm ℓ i
      ((![cuspPoint, finiteBasePoint 0, finiteBasePoint 1] : Fin 3 → CompactBase) j) n) = n • g j)
    (Cusp_N39 : Function.Surjective (P 0))
    (Cone_N35_N48 : ∀ j : Fin 2,
      (P j.succ).hom.range ⊓ AddSubgroup.zmultiples (g j.succ) =
        AddSubgroup.zmultiples (((![![3, 1, 1], ![4, 2, 2]] : Fin 2 → Fin 3 → ℤ) j i) • g j.succ))
    (y : CompactBase) (n : ℤ) :
    nearbyIntegerGerm ℓ i y n ∈ (stalkUnit ℓ (i.val + 1) y).hom.range ↔
      ((y = finiteBasePoint 0 → ((![3, 1, 1] : Fin 3 → ℤ) i) ∣ n) ∧
       (y = finiteBasePoint 1 → ((![4, 2, 2] : Fin 3 → ℤ) i) ∣ n)) := by
  -- membership at a singular point is membership of `n • g` in the image of the specialization
  have hsing : ∀ j : Fin 3, nearbyIntegerGerm ℓ i
      ((![cuspPoint, finiteBasePoint 0, finiteBasePoint 1] : Fin 3 → CompactBase) j) n ∈
        (stalkUnit ℓ (i.val + 1)
          ((![cuspPoint, finiteBasePoint 0, finiteBasePoint 1] : Fin 3 → CompactBase) j)).hom.range ↔
      n • g j ∈ (P j).hom.range := by
    intro j
    rw [← hmark j n]
    constructor
    · rintro ⟨s, hs⟩
      refine ⟨e j s, ?_⟩
      have h := ConcreteCategory.congr_hom (N04a_N05b j) s
      simp only [ConcreteCategory.comp_apply] at h
      change (P j) (e j s) = _
      rw [← h]
      exact congrArg (ν j) hs
    · rintro ⟨a, ha⟩
      obtain ⟨s, rfl⟩ := (N04_N05 j).2 a
      refine ⟨s, (hν j).1 ?_⟩
      have h := ConcreteCategory.congr_hom (N04a_N05b j) s
      simp only [ConcreteCategory.comp_apply] at h
      exact h.trans ha
  -- at a cone point, membership is divisibility by the common-line index
  have hcone : ∀ j : Fin 2, n • g j.succ ∈ (P j.succ).hom.range ↔
      ((![![3, 1, 1], ![4, 2, 2]] : Fin 2 → Fin 3 → ℤ) j i) ∣ n := by
    intro j
    have hz : n • g j.succ ∈ AddSubgroup.zmultiples (g j.succ) := ⟨n, rfl⟩
    constructor
    · intro hn
      have : n • g j.succ ∈ AddSubgroup.zmultiples
          (((![![3, 1, 1], ![4, 2, 2]] : Fin 2 → Fin 3 → ℤ) j i) • g j.succ) := by
        rw [← Cone_N35_N48 j]
        exact ⟨hn, hz⟩
      obtain ⟨m, hm⟩ := this
      refine ⟨m, hg j.succ ?_⟩
      change m • _ • g j.succ = n • g j.succ at hm
      change n • g j.succ = (_ * m) • g j.succ
      rw [mul_smul, smul_comm]
      exact hm.symm
    · rintro ⟨m, rfl⟩
      have : (((![![3, 1, 1], ![4, 2, 2]] : Fin 2 → Fin 3 → ℤ) j i) * m) • g j.succ ∈
          (P j.succ).hom.range ⊓ AddSubgroup.zmultiples (g j.succ) := by
        rw [Cone_N35_N48 j]
        refine ⟨m, ?_⟩
        change m • _ • g j.succ = (_ * m) • g j.succ
        rw [mul_smul, smul_comm]
      exact this.1
  have hne : ∀ j : Fin 2, cuspPoint ≠ finiteBasePoint j := cuspPoint_ne_finiteBasePoint
  have h01 : finiteBasePoint 0 ≠ finiteBasePoint 1 := fun h => by
    have := finiteBasePoint_injective h
    exact absurd this (by decide)
  by_cases hy : y ∈ regularOpen
  · have := stalkUnit_isIso_of_mem ℓ (i.val + 1) y hy
    have hy₀ : y ≠ finiteBasePoint 0 := fun h =>
      ((regularOpen_complement y).mpr (Or.inr ⟨0, h⟩)) hy
    have hy₁ : y ≠ finiteBasePoint 1 := fun h =>
      ((regularOpen_complement y).mpr (Or.inr ⟨1, h⟩)) hy
    simp only [hy₀, hy₁, false_implies, and_self, iff_true]
    exact (ConcreteCategory.bijective_of_isIso (stalkUnit ℓ (i.val + 1) y)).2 _
  · rcases (regularOpen_complement y).mp hy with rfl | ⟨j, rfl⟩
    · simp only [hne 0, hne 1, false_implies, and_self, iff_true]
      exact (hsing 0).mpr (Cusp_N39 _)
    · fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue, true_implies, h01, false_implies, and_true]
        exact (hsing 1).trans (hcone 0)
      · simp only [Fin.mk_one, Fin.isValue, h01.symm, false_implies, true_implies, true_and]
        exact (hsing 2).trans (hcone 1)

/-- The image of `R_b` is `k_b ℤ`, `(k₁, k₂, k₃) = (12, 2, 2)`, from the squares (F), (C)
(textbook P017a). -/
theorem regularRestriction_range_from_fibre_squares (ℓ : ℤ) (i : Fin 3)
    (A : Fin 3 → AddCommGrpCat.{0}) (B : Fin 3 → AddCommGrpCat.{0})
    (e : ∀ j : Fin 3, (directImage ℓ (i.val + 1)).presheaf.stalk
      ((![cuspPoint, finiteBasePoint 0, finiteBasePoint 1] : Fin 3 → CompactBase) j) ⟶ A j)
    (ν : ∀ j : Fin 3, TopCat.Sheaf.OpenRestriction.nearbySectionsStalk regularOpen
      (directImage ℓ (i.val + 1)) ((![cuspPoint, finiteBasePoint 0, finiteBasePoint 1] : Fin 3 → CompactBase) j) ⟶ B j)
    (P : ∀ j : Fin 3, A j ⟶ B j)
    (N04_N05 : ∀ j, Function.Bijective (e j))
    (N04a_N05b : ∀ j, stalkUnit ℓ (i.val + 1)
      ((![cuspPoint, finiteBasePoint 0, finiteBasePoint 1] : Fin 3 → CompactBase) j) ≫ ν j = e j ≫ P j)
    (N04b_N05a : ∀ j, Function.Injective (P j))
    (hν : ∀ j, Function.Bijective (ν j))
    (g : ∀ j : Fin 3, B j)
    (hg : ∀ j : Fin 3, Function.Injective (fun n : ℤ => n • g j))
    (hmark : ∀ (j : Fin 3) (n : ℤ), ν j (nearbyIntegerGerm ℓ i
      ((![cuspPoint, finiteBasePoint 0, finiteBasePoint 1] : Fin 3 → CompactBase) j) n) = n • g j)
    (Cusp_N39 : Function.Surjective (P 0))
    (Cone_N35_N48 : ∀ j : Fin 2,
      (P j.succ).hom.range ⊓ AddSubgroup.zmultiples (g j.succ) =
        AddSubgroup.zmultiples (((![![3, 1, 1], ![4, 2, 2]] : Fin 2 → Fin 3 → ℤ) j i) • g j.succ)) :
    (regularRestriction ℓ i).range = AddSubgroup.zmultiples ((![12, 2, 2] : Fin 3 → ℤ) i) :=
  regularRestriction_range ℓ i (finiteBasePoint 0) (finiteBasePoint 1)
    (fun h => by have := finiteBasePoint_injective h; omega)
    (stalkUnit_injective_from_fibre_squares ℓ i A B e ν P N04_N05 N04a_N05b N04b_N05a)
    (nearbyIntegerGerm_mem_range ℓ i A B e ν P N04_N05 N04a_N05b N04b_N05a hν g hg hmark Cusp_N39 Cone_N35_N48)

/-- A marking of the nearby stalk sending the germ of `1` to the generator `g_b` sends the germ
of `n` to `n • g_b`. -/
theorem nearbyIntegerGerm_marked (ℓ : ℤ) (i j : Fin 3)
    (ν : TopCat.Sheaf.OpenRestriction.nearbySectionsStalk regularOpen
      (directImage ℓ (i.val + 1)) (singularBasePoint j) ⟶
      AddCommGrpCat.of (monodromyInvariants (singularMonodromy j) (i.val + 1)))
    (hν : ν (nearbyIntegerGerm ℓ i (singularBasePoint j) 1) = singularCommonGenerator j i) (n : ℤ) :
    ν (nearbyIntegerGerm ℓ i (singularBasePoint j) n) = n • singularCommonGenerator j i := by
  have hgerm : nearbyIntegerGerm ℓ i (singularBasePoint j) n =
      n • nearbyIntegerGerm ℓ i (singularBasePoint j) 1 := by
    unfold nearbyIntegerGerm
    rw [← map_zsmul, ← map_zsmul, smul_eq_mul, mul_one]
  rw [hgerm, map_zsmul, hν]

/-- The image of `R_b` is `k_b ℤ`, from the literal model evaluations and marked
specializations at the singular points (textbook P017a with the inputs (F), (C)). -/
theorem regularRestriction_range_from_models (ℓ : ℤ) (C1 : ProjectionTopology ℓ) (i : Fin 3)
    (S : Fin 3 → Type) [∀ j, TopologicalSpace (S j)] [∀ j, T2Space (S j)] [∀ j, MetrizableSpace (S j)]
    (hS : ∀ j, S j ≃ₜ CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre.Fibre
      (toricCuspCap.projectionHom ℓ) (singularBasePoint j))
    (hLC : ∀ j, LocallyContractibleSpace (S j))
    (π : ∀ j, C(Torus 4, S j))
    (hπ : ∀ j x, π j (torusActionMap (singularMonodromy j) x) = π j x)
    (ν : ∀ j, TopCat.Sheaf.OpenRestriction.nearbySectionsStalk regularOpen
      (directImage ℓ (i.val + 1)) (singularBasePoint j) ⟶
      AddCommGrpCat.of (monodromyInvariants (singularMonodromy j) (i.val + 1)))
    (RF_RC_cofinal : ∀ j (U : Opens CompactBase), singularBasePoint j ∈ U →
      ∃ (V : Opens CompactBase) (_hVU : V ≤ U) (hyV : singularBasePoint j ∈ V),
        Function.Bijective (literalFibreOpenEvaluation ℓ C1 (singularBasePoint j) (i.val + 1) V hyV))
    (RF_RC_square : ∀ j, stalkUnit ℓ (i.val + 1) (singularBasePoint j) ≫ ν j =
      modelSingularEvaluationPositive ℓ C1 (singularBasePoint j) (S j) (hS j) (hLC j) i.val ≫
        AddCommGrpCat.ofHom (markedSpecialization (singularMonodromy j) (i.val + 1) (S j) (π j) (hπ j)))
    (RF_RC_injective : ∀ j, Function.Injective
      (markedSpecialization (singularMonodromy j) (i.val + 1) (S j) (π j) (hπ j)))
    (RF_RC_nearby_bijective : ∀ j, Function.Bijective (ν j))
    (RF_RC_germ_one : ∀ j, ν j (nearbyIntegerGerm ℓ i (singularBasePoint j) 1) = singularCommonGenerator j i)
    (Cusp_N39 : Function.Surjective (markedSpecialization (singularMonodromy 0) (i.val + 1) (S 0) (π 0) (hπ 0)))
    (Cone_N35_N48 : ∀ j : Fin 2,
      (markedSpecialization (singularMonodromy j.succ) (i.val + 1) (S j.succ) (π j.succ) (hπ j.succ)).range ⊓
        AddSubgroup.zmultiples (singularCommonGenerator j.succ i) =
      AddSubgroup.zmultiples (((![![3, 1, 1], ![4, 2, 2]] : Fin 2 → Fin 3 → ℤ) j i) • singularCommonGenerator j.succ i)) :
    (regularRestriction ℓ i).range = AddSubgroup.zmultiples ((![12, 2, 2] : Fin 3 → ℤ) i) :=
  regularRestriction_range_from_fibre_squares ℓ i
    (fun j => AddCommGrpCat.of (singularModelCohomology (S j) (i.val + 1)))
    (fun j => AddCommGrpCat.of (monodromyInvariants (singularMonodromy j) (i.val + 1)))
    (fun j => modelSingularEvaluationPositive ℓ C1 (singularBasePoint j) (S j) (hS j) (hLC j) i.val)
    ν
    (fun j => AddCommGrpCat.ofHom
      (markedSpecialization (singularMonodromy j) (i.val + 1) (S j) (π j) (hπ j)))
    (fun j => modelSingularEvaluationPositive_bijective_of_cofinal ℓ C1 (singularBasePoint j)
      (S j) (hS j) (hLC j) i.val (RF_RC_cofinal j))
    RF_RC_square RF_RC_injective RF_RC_nearby_bijective
    (fun j => singularCommonGenerator j i) (fun j => singularCommonGenerator_infinite j i)
    (fun j n => nearbyIntegerGerm_marked ℓ i j (ν j) (RF_RC_germ_one j) n)
    Cusp_N39 Cone_N35_N48

/-! ## The source coordinates -/

/-- Every value of `R_b` is divisible by `k_b` once its image is `k_b ℤ`. -/
private theorem regularRestriction_dvd (ℓ : ℤ) (i : Fin 3)
    (h_range : (regularRestriction ℓ i).range = AddSubgroup.zmultiples ((![12, 2, 2] : Fin 3 → ℤ) i))
    (x : (directImage ℓ (i.val + 1)).obj.obj (op ⊤)) :
    (![12, 2, 2] : Fin 3 → ℤ) i ∣ regularRestriction ℓ i x := by
  have h : regularRestriction ℓ i x ∈ (regularRestriction ℓ i).range := ⟨x, rfl⟩
  rw [h_range] at h
  exact Int.mem_zmultiples_iff.mp h

/-- The source coordinate `s_b : Γ(B, F_b) → ℤ`, `R_b(x) = k_b s_b(x)`, from the injectivity and
the image of `R_b` (textbook P017a). -/
def sourceCoordinate (ℓ : ℤ) (i : Fin 3)
    (h_inj : Function.Injective (regularRestriction ℓ i))
    (h_range : (regularRestriction ℓ i).range = AddSubgroup.zmultiples ((![12, 2, 2] : Fin 3 → ℤ) i)) :
    (directImage ℓ (i.val + 1)).obj.obj (op ⊤) ≃+ ℤ :=
  have hk : (![12, 2, 2] : Fin 3 → ℤ) i ≠ 0 := by fin_cases i <;> decide
  have hdvd : ∀ x, (![12, 2, 2] : Fin 3 → ℤ) i ∣ regularRestriction ℓ i x :=
    regularRestriction_dvd ℓ i h_range
  AddEquiv.ofBijective
    ({ toFun := fun x => regularRestriction ℓ i x / (![12, 2, 2] : Fin 3 → ℤ) i
       map_zero' := by simp
       map_add' := fun x y => by
         rw [map_add, Int.add_ediv_of_dvd_left (hdvd x)] } :
      (directImage ℓ (i.val + 1)).obj.obj (op ⊤) →+ ℤ)
    ⟨fun x y hxy => h_inj (by
        change regularRestriction ℓ i x / _ = regularRestriction ℓ i y / _ at hxy
        rw [← Int.mul_ediv_cancel' (hdvd x), ← Int.mul_ediv_cancel' (hdvd y), hxy]),
      fun n => by
        obtain ⟨x, hx⟩ : (![12, 2, 2] : Fin 3 → ℤ) i * n ∈ (regularRestriction ℓ i).range := by
          rw [h_range]
          exact Int.mem_zmultiples_iff.mpr (dvd_mul_right _ _)
        refine ⟨x, ?_⟩
        change regularRestriction ℓ i x / _ = n
        rw [hx, Int.mul_ediv_cancel_left _ hk]⟩

/-- `R_b(x) = k_b s_b(x)`. -/
theorem sourceCoordinate_mul (ℓ : ℤ) (i : Fin 3)
    (h_inj : Function.Injective (regularRestriction ℓ i))
    (h_range : (regularRestriction ℓ i).range = AddSubgroup.zmultiples ((![12, 2, 2] : Fin 3 → ℤ) i))
    (x : (directImage ℓ (i.val + 1)).obj.obj (op ⊤)) :
    ((![12, 2, 2] : Fin 3 → ℤ) i) * sourceCoordinate ℓ i h_inj h_range x =
      regularRestriction ℓ i x :=
  show _ * (regularRestriction ℓ i x / _) = _ from
    Int.mul_ediv_cancel' (regularRestriction_dvd ℓ i h_range x)

/-- `s_b⁻¹(n) = n a_b` with `a_b = s_b⁻¹(1)`. -/
theorem sourceCoordinate_symm (ℓ : ℤ) (i : Fin 3)
    (h_inj : Function.Injective (regularRestriction ℓ i))
    (h_range : (regularRestriction ℓ i).range = AddSubgroup.zmultiples ((![12, 2, 2] : Fin 3 → ℤ) i)) (n : ℤ) :
    (sourceCoordinate ℓ i h_inj h_range).symm n =
      n • (sourceCoordinate ℓ i h_inj h_range).symm 1 := by
  rw [← map_zsmul, smul_eq_mul, mul_one]

/-- The source coordinate on the Leray term `E₂^{0,b} = H⁰(B, F_b)`. -/
def sourceLerayCoordinate (ℓ : ℤ) (i : Fin 3)
    (hinj : Function.Injective (regularRestriction ℓ i))
    (hrange : (regularRestriction ℓ i).range = AddSubgroup.zmultiples ((![12, 2, 2] : Fin 3 → ℤ) i)) :
    toricCuspCap.E₂ ℓ 0 i.succ ≃ₗ[ℤ] ℤ :=
  ((CategoryTheory.Sheaf.H.equiv₀ (directImage ℓ (i.val + 1)) isTerminalTop).trans
    (sourceCoordinate ℓ i hinj hrange)).toIntLinearEquiv

/-- The Leray source class of coordinate `n` restricts to `k_b n`. -/
theorem sourceLerayCoordinate_normalization (ℓ : ℤ) (i : Fin 3)
    (hinj : Function.Injective (regularRestriction ℓ i))
    (hrange : (regularRestriction ℓ i).range = AddSubgroup.zmultiples ((![12, 2, 2] : Fin 3 → ℤ) i))
    (n : ℤ) :
    regularRestriction ℓ i
      (CategoryTheory.Sheaf.H.equiv₀ (directImage ℓ (i.val + 1)) isTerminalTop
        ((sourceLerayCoordinate ℓ i hinj hrange).symm n)) =
    ((![12, 2, 2] : Fin 3 → ℤ) i) * n := by
  have h : CategoryTheory.Sheaf.H.equiv₀ (directImage ℓ (i.val + 1)) isTerminalTop
      ((sourceLerayCoordinate ℓ i hinj hrange).symm n) = (sourceCoordinate ℓ i hinj hrange).symm n := by
    change CategoryTheory.Sheaf.H.equiv₀ (directImage ℓ (i.val + 1)) isTerminalTop
      ((CategoryTheory.Sheaf.H.equiv₀ (directImage ℓ (i.val + 1)) isTerminalTop).symm
        ((sourceCoordinate ℓ i hinj hrange).symm n)) = _
    exact Equiv.apply_symm_apply _ _
  rw [h, ← sourceCoordinate_mul ℓ i hinj hrange, AddEquiv.apply_symm_apply]

/-- The source class `a_b` on the second page of the Leray spectral sequence. -/
def sourcePageClass (ℓ : ℤ) (hinj : ∀ i : Fin 3, Function.Injective (regularRestriction ℓ i))
    (hrange : ∀ i : Fin 3, (regularRestriction ℓ i).range = AddSubgroup.zmultiples ((![12, 2, 2] : Fin 3 → ℤ) i)) (i : Fin 3) :
    ((toricCuspCap.spectralSequence ℓ).page 2).X (0, i.val + 1) :=
  (toricCuspCap.pageTwoTermEquivLeray ℓ 0 i.succ).symm
    ((sourceLerayCoordinate ℓ i (hinj i) (hrange i)).symm 1)

/-- The source coordinates at the framing `ℓ = 0`. -/
def sectionsAtZero
    (hinj : ∀ i : Fin 3, Function.Injective (regularRestriction 0 i))
    (hrange : ∀ i : Fin 3, (regularRestriction 0 i).range = AddSubgroup.zmultiples ((![12, 2, 2] : Fin 3 → ℤ) i)) :
    ∀ i : Fin 3, toricCuspCap.E₂ 0 0 i.succ ≃ₗ[ℤ] ℤ :=
  fun i => sourceLerayCoordinate 0 i (hinj i) (hrange i)

end Center.Native.ForwardPage
