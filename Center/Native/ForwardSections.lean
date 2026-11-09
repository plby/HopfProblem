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

end Center.Native.ForwardPage
