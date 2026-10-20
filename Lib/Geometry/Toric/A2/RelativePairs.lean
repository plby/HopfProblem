/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularHomology.Torus
import Lib.AlgebraicTopology.SingularHomology.Relative.Excision
import Lib.AlgebraicTopology.SingularHomology.Relative.Functoriality
import Lib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Lib.Geometry.Toric.A2.Collapse
import Lib.Geometry.Toric.A2.Model
import Lib.Geometry.Toric.A2.Normalization
import Lib.Geometry.Toric.A2.PolarSurface

/-!
# Good pairs and natural relative quotients

Relative singular chains `C(X, A) = coker(C(A) → C(X))`, reduced chains
`C̃(X) = ker(C(X) → C(pt))`, the collapse `X/A` of a subset, and the comparison
`C(X, A) → C̃(X/A)`, `c ↦ q_* c - (const)_* c`.  For a good pair (a closed nonempty subset with a
neighbourhood deformation retracting onto it) the comparison is a quasi-isomorphism (Hatcher,
*Algebraic Topology*, Proposition 2.22): `(X, A) → (X, U)` and `(X/A, pt) → (X/A, U/A)` are
isomorphisms by the five lemma, the latter pairs are excised to the complements of `A` and of the
point, which are homeomorphic, and the pointed relative complex of `X/A` is the reduced complex.
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2

open RelativeSingularHomology SingularChains SingularMayerVietoris

/-! ### Relative chains as a cokernel -/

def inclusion {X : Type} [TopologicalSpace X] (A : Set X) : C(A,X) := ⟨Subtype.val,continuous_subtype_val⟩
abbrev RelativeComplex {X : Type} [TopologicalSpace X] (A : Set X) := cokernel (SingularChains.singularChainMap (inclusion A))
abbrev HR {X : Type} [TopologicalSpace X] (A : Set X) (n : ℕ) := (RelativeComplex A).homology n

theorem inclusion_eq {X : Type} [TopologicalSpace X] (A : Set X) : inclusion A = subtypeInclusion A := rfl

def relativeSequence {X : Type} [TopologicalSpace X] (A : Set X) : ShortComplex (ChainComplex (ModuleCat ℤ) ℕ) :=
  ShortComplex.mk (SingularChains.singularChainMap (inclusion A))
    (cokernel.π (SingularChains.singularChainMap (inclusion A))) (cokernel.condition _)

theorem relativeSequence_shortExact {X : Type} [TopologicalSpace X] (A : Set X) :
  (relativeSequence A).ShortExact := by
  have hmono : Mono (SingularChains.singularChainMap (inclusion A)) := (pairSequence_shortExact A).mono_f
  have hex : (relativeSequence A).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
  have he : Epi (relativeSequence A).g := epi_of_isColimit_cofork (colimit.isColimit _)
  exact ShortComplex.ShortExact.mk' hex hmono he

def relativeBoundary {X : Type} [TopologicalSpace X] (A : Set X) (n : ℕ) : HR A (n+1) →ₗ[ℤ] H A n :=
  ((relativeSequence_shortExact A).δ (n+1) n (by simp)).hom

theorem chainMap_inclusion_comp {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (A : Set X) (B : Set Y) (h : Set.MapsTo f A B) :
    SingularChains.singularChainMap (inclusion A) ≫ SingularChains.singularChainMap f =
      SingularChains.singularChainMap (pairRestrict f h) ≫ SingularChains.singularChainMap (inclusion B) := by
  rw [← singularChainMap_comp, ← singularChainMap_comp]
  rfl

def relativeComplexMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (f : C(X,Y)) (A : Set X) (B : Set Y) (h : Set.MapsTo f A B) : RelativeComplex A ⟶ RelativeComplex B :=
  cokernel.map _ _ (SingularChains.singularChainMap (pairRestrict f h)) (SingularChains.singularChainMap f)
    (chainMap_inclusion_comp f A B h)

theorem relativeComplexMap_quotient {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (f : C(X,Y)) (A : Set X) (B : Set Y) (h : Set.MapsTo f A B) :
  cokernel.π (SingularChains.singularChainMap (inclusion A)) ≫ relativeComplexMap f A B h =
    SingularChains.singularChainMap f ≫ cokernel.π (SingularChains.singularChainMap (inclusion B)) := by
  simp [relativeComplexMap]

abbrev relativeMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (f : C(X,Y)) (A : Set X) (B : Set Y) (h : Set.MapsTo f A B) (n : ℕ) :=
  (HomologicalComplex.homologyMap (relativeComplexMap f A B h) n).hom

def relativeClass {X : Type} [TopologicalSpace X] (A : Set X) (n : ℕ)
  (c : SingularChains.Chains X n)
  (hc : ((RelativeComplex A).d n (n-1)).hom
    (((cokernel.π (SingularChains.singularChainMap (inclusion A))).f n).hom c) = 0) : HR A n :=
  SingularMayerVietoris.ModuleHomology.cycleClass (RelativeComplex A) n
    (SingularMayerVietoris.ModuleHomology.mkCycle _ _ _ hc)

/-! ### Comparison with the quotient by supported chains -/

/-- The cokernel relative complex is the quotient by the chains supported in the subset. -/
def relativeComplexIso {X : Type} [TopologicalSpace X] (A : Set X) :
    RelativeComplex A ≅ relativeComplex X A :=
  (colimit.isColimit _).coconePointUniqueUpToIso
    ((pairSequence_shortExact A).gIsCokernel)

theorem π_relativeComplexIso {X : Type} [TopologicalSpace X] (A : Set X) :
    cokernel.π (SingularChains.singularChainMap (inclusion A)) ≫ (relativeComplexIso A).hom =
      relativeProjection X A := by
  have := (colimit.isColimit (parallelPair (SingularChains.singularChainMap (inclusion A)) 0)).comp_coconePointUniqueUpToIso_hom
    ((pairSequence_shortExact A).gIsCokernel) WalkingParallelPair.one
  exact this

theorem relativeComplexIso_naturality {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (A : Set X) (B : Set Y) (h : Set.MapsTo f A B) :
    relativeComplexMap f A B h ≫ (relativeComplexIso B).hom =
      (relativeComplexIso A).hom ≫ relativeChainMap f h := by
  rw [← cancel_epi (cokernel.π _), ← Category.assoc, relativeComplexMap_quotient, Category.assoc,
    π_relativeComplexIso, ← Category.assoc, π_relativeComplexIso]
  exact (relativeProjection_relativeChainMap f h).symm

/-! ### Good pairs and collapsed subsets -/

def GoodPair {X : Type} [TopologicalSpace X] (A : Set X) : Prop :=
  IsClosed A ∧ A.Nonempty ∧ ∃ U : Opens X, ∃ h : A ⊆ U,
    ∃ R : C(U,A), (∀ a : A, R ⟨a.1,h a.2⟩ = a) ∧
    ∃ H : ContinuousMap.Homotopy
      ((⟨fun a : A => (⟨a.1,h a.2⟩ : U), by fun_prop⟩ : C(A,U)).comp R)
      (ContinuousMap.id U), ∀ t (a : A), H (t,⟨a.1,h a.2⟩) = ⟨a.1,h a.2⟩
def collapseSubset {X : Type} [TopologicalSpace X] (A : Set X) : Setoid X where
  r x y := x=y ∨ x∈A ∧ y∈A
  iseqv := by
    refine ⟨fun x => Or.inl rfl, ?_, ?_⟩
    · rintro x y (h | ⟨hx, hy⟩)
      · exact Or.inl h.symm
      · exact Or.inr ⟨hy, hx⟩
    · rintro x y z (rfl | ⟨hx, hy⟩) (rfl | ⟨hy', hz⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hy', hz⟩
      · exact Or.inr ⟨hx, hy⟩
      · exact Or.inr ⟨hx, hz⟩
def QuotientPair {X : Type} [TopologicalSpace X] (A : Set X) := Quotient (collapseSubset A)
instance topologyQuotientPair {X : Type} [TopologicalSpace X] (A : Set X) : TopologicalSpace (QuotientPair A) := inferInstanceAs (TopologicalSpace (Quotient _))

def augmentation (X : Type) [TopologicalSpace X] : C(X,PUnit) := ⟨fun _ => PUnit.unit,continuous_const⟩
abbrev ReducedComplex (X : Type) [TopologicalSpace X] := kernel (SingularChains.singularChainMap (augmentation X))
abbrev RH (X : Type) [TopologicalSpace X] (n : ℕ) := (ReducedComplex X).homology n

theorem augmentation_comp {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y)) :
    (augmentation Y).comp f = augmentation X := rfl

def reducedComplexMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y)) : ReducedComplex X ⟶ ReducedComplex Y :=
  kernel.lift _ (kernel.ι _ ≫ SingularChains.singularChainMap f) (by
    rw [Category.assoc, ← singularChainMap_comp, augmentation_comp, kernel.condition])
theorem reducedComplexMap_inclusion {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y)) :
  reducedComplexMap f ≫ kernel.ι (SingularChains.singularChainMap (augmentation Y)) =
  kernel.ι (SingularChains.singularChainMap (augmentation X)) ≫ SingularChains.singularChainMap f :=
  kernel.lift_ι _ _ _
abbrev RHmap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y)) (n : ℕ) :=
  (HomologicalComplex.homologyMap (reducedComplexMap f) n).hom
def quotientPoint {X : Type} [TopologicalSpace X] (A : Set X) (hA : A.Nonempty) : QuotientPair A := Quotient.mk _ hA.choose
def quotientProjection {X : Type} [TopologicalSpace X] (A : Set X) : C(X,QuotientPair A) := ⟨Quotient.mk _,continuous_quotient_mk'⟩
def quotientPairMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (f : C(X,Y)) (A : Set X) (B : Set Y) (h : Set.MapsTo f A B) : C(QuotientPair A,QuotientPair B) :=
  ⟨Quotient.map f (by
    rintro x y (rfl | ⟨hx, hy⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨h hx, h hy⟩), Continuous.quotient_map' f.continuous _⟩
theorem quotientPairMap_mk {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (f : C(X,Y)) (A : Set X) (B : Set Y) (h : Set.MapsTo f A B) (x : X) :
  quotientPairMap f A B h (Quotient.mk _ x) = Quotient.mk _ (f x) := rfl

/-- The constant map onto the collapsed point. -/
def constPoint {X : Type} [TopologicalSpace X] (A : Set X) (hA : A.Nonempty) : C(X,QuotientPair A) :=
  ⟨fun _ : X => quotientPoint A hA,continuous_const⟩

theorem quotientProjection_eq_point {X : Type} [TopologicalSpace X] {A : Set X} (hA : A.Nonempty)
    {x : X} (hx : x ∈ A) : quotientProjection A x = quotientPoint A hA :=
  Quotient.sound (Or.inr ⟨hx, hA.choose_spec⟩)

theorem quotientProjection_eq_point_iff {X : Type} [TopologicalSpace X] {A : Set X} (hA : A.Nonempty)
    (x : X) : quotientProjection A x = quotientPoint A hA ↔ x ∈ A := by
  constructor
  · intro h
    rcases Quotient.exact h with h | ⟨hx, -⟩
    · rw [h]; exact hA.choose_spec
    · exact hx
  · exact quotientProjection_eq_point hA

theorem quotientProjection_comp_inclusion {X : Type} [TopologicalSpace X] (A : Set X) (hA : A.Nonempty) :
    (quotientProjection A).comp (inclusion A) = (constPoint A hA).comp (inclusion A) := by
  ext a; exact quotientProjection_eq_point hA a.2

def relativeReducedComparison {X : Type} [TopologicalSpace X] (A : Set X) (hA : A.Nonempty) :
  RelativeComplex A ⟶ ReducedComplex (QuotientPair A) :=
  cokernel.desc _ (kernel.lift _ (SingularChains.singularChainMap (quotientProjection A) -
      SingularChains.singularChainMap (constPoint A hA)) (by
    rw [Preadditive.sub_comp, ← singularChainMap_comp, ← singularChainMap_comp, augmentation_comp,
      augmentation_comp, sub_self])) (by
    rw [← cancel_mono (kernel.ι _), Category.assoc, kernel.lift_ι, zero_comp, Preadditive.comp_sub,
      ← singularChainMap_comp, ← singularChainMap_comp, quotientProjection_comp_inclusion A hA, sub_self])

theorem relativeReducedComparison_chain {X : Type} [TopologicalSpace X] (A : Set X) (hA : A.Nonempty) :
  cokernel.π (SingularChains.singularChainMap (inclusion A)) ≫ relativeReducedComparison A hA ≫
    kernel.ι (SingularChains.singularChainMap (augmentation (QuotientPair A))) =
  SingularChains.singularChainMap (quotientProjection A) -
    SingularChains.singularChainMap (⟨fun _ : X => quotientPoint A hA,continuous_const⟩ : C(X,QuotientPair A)) := by
  rw [← Category.assoc, relativeReducedComparison, cokernel.π_desc, kernel.lift_ι]
  rfl

/-! ### The pointed relative complex is the reduced complex -/

section Pointed

variable {Y : Type} [TopologicalSpace Y] (y₀ : Y)

/-- The constant map at a point. -/
def constAt : C(Y, Y) := ⟨fun _ => y₀, continuous_const⟩

/-- The point as a map from the one-point space. -/
def pointMap : C(PUnit, Y) := ⟨fun _ => y₀, continuous_const⟩

/-- The constant map into the point subset. -/
def constIntoPoint : C(Y, ({y₀} : Set Y)) := ⟨fun _ => ⟨y₀, rfl⟩, continuous_const⟩

theorem constAt_eq_aug : constAt y₀ = (pointMap y₀).comp (augmentation Y) := rfl

theorem constAt_eq_incl : constAt y₀ = (inclusion ({y₀} : Set Y)).comp (constIntoPoint y₀) := rfl

theorem inclusion_point_comp : (constAt y₀).comp (inclusion ({y₀} : Set Y)) = inclusion ({y₀} : Set Y) := by
  ext a; exact a.2.symm

/-- The comparison `C(Y, y₀) → C̃(Y)`, `c ↦ c - (const)_* c`. -/
def pointedComparison : RelativeComplex ({y₀} : Set Y) ⟶ ReducedComplex Y :=
  cokernel.desc _ (kernel.lift _ (𝟙 _ - SingularChains.singularChainMap (constAt y₀)) (by
    rw [Preadditive.sub_comp, Category.id_comp, ← singularChainMap_comp]
    exact sub_self _)) (by
    rw [← cancel_mono (kernel.ι _), Category.assoc, kernel.lift_ι, zero_comp, Preadditive.comp_sub,
      Category.comp_id, ← singularChainMap_comp, inclusion_point_comp, sub_self])

/-- Its inverse `C̃(Y) → C(Y) → C(Y, y₀)`. -/
def pointedComparisonInv : ReducedComplex Y ⟶ RelativeComplex ({y₀} : Set Y) :=
  kernel.ι _ ≫ cokernel.π _

theorem pointedComparison_inv_hom :
    pointedComparisonInv y₀ ≫ pointedComparison y₀ = 𝟙 _ := by
  rw [← cancel_mono (kernel.ι _)]
  simp only [pointedComparison, pointedComparisonInv, Category.assoc, cokernel.π_desc_assoc,
    kernel.lift_ι, Category.id_comp, Preadditive.comp_sub, Category.comp_id]
  have hc : SingularChains.singularChainMap (constAt y₀) =
      SingularChains.singularChainMap (augmentation Y) ≫ SingularChains.singularChainMap (pointMap y₀) := by
    rw [constAt_eq_aug, singularChainMap_comp]
  rw [hc, ← Category.assoc, kernel.condition, zero_comp, sub_zero]

theorem pointedComparison_hom_inv :
    pointedComparison y₀ ≫ pointedComparisonInv y₀ = 𝟙 _ := by
  rw [← cancel_epi (cokernel.π _)]
  simp only [pointedComparison, pointedComparisonInv, cokernel.π_desc_assoc, kernel.lift_ι_assoc,
    Category.comp_id, Preadditive.sub_comp, Category.id_comp]
  have hc : SingularChains.singularChainMap (constAt y₀) =
      SingularChains.singularChainMap (constIntoPoint y₀) ≫
        SingularChains.singularChainMap (inclusion ({y₀} : Set Y)) := by
    rw [constAt_eq_incl, singularChainMap_comp]
  rw [hc, Category.assoc, cokernel.condition, comp_zero, sub_zero]

instance pointedComparison_isIso : IsIso (pointedComparison y₀) :=
  ⟨⟨pointedComparisonInv y₀, pointedComparison_hom_inv y₀, pointedComparison_inv_hom y₀⟩⟩

end Pointed

theorem quotientProjection_mapsTo {X : Type} [TopologicalSpace X] (A : Set X) (hA : A.Nonempty) :
    Set.MapsTo (quotientProjection A) A ({quotientPoint A hA} : Set (QuotientPair A)) :=
  fun _ hx => quotientProjection_eq_point hA hx

theorem constAt_comp_quotientProjection {X : Type} [TopologicalSpace X] (A : Set X) (hA : A.Nonempty) :
    (constAt (quotientPoint A hA)).comp (quotientProjection A) = constPoint A hA := rfl

/-- The comparison factors through the quotient map of pairs `(X, A) → (X/A, pt)`. -/
theorem relativeReducedComparison_eq {X : Type} [TopologicalSpace X] (A : Set X) (hA : A.Nonempty) :
    relativeReducedComparison A hA = (relativeComplexIso A).hom ≫
      relativeChainMap (quotientProjection A) (quotientProjection_mapsTo A hA) ≫
      (relativeComplexIso _).inv ≫ pointedComparison (quotientPoint A hA) := by
  rw [← cancel_epi (cokernel.π _), ← cancel_mono (kernel.ι _)]
  have e1 := π_relativeComplexIso A
  have e2 : relativeProjection (QuotientPair A) ({quotientPoint A hA} : Set (QuotientPair A)) ≫
      (relativeComplexIso _).inv = cokernel.π _ := by
    rw [← π_relativeComplexIso, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  calc cokernel.π _ ≫ relativeReducedComparison A hA ≫ kernel.ι _
      = SingularChains.singularChainMap (quotientProjection A) -
          SingularChains.singularChainMap (constPoint A hA) := relativeReducedComparison_chain A hA
    _ = SingularChains.singularChainMap (quotientProjection A) ≫
          (𝟙 _ - SingularChains.singularChainMap (constAt (quotientPoint A hA))) := by
        rw [Preadditive.comp_sub, Category.comp_id, ← singularChainMap_comp,
          constAt_comp_quotientProjection]
    _ = _ := by
        rw [reassoc_of% e1, reassoc_of% (relativeProjection_relativeChainMap (quotientProjection A)
          (quotientProjection_mapsTo A hA)), reassoc_of% e2]
        simp [pointedComparison]

/-! ### Good pairs: the quotient map is a relative homology isomorphism -/

section GoodPairTheorem

variable {X : Type} [TopologicalSpace X] {A : Set X}

theorem isQuotientMap_quotientProjection : IsQuotientMap (quotientProjection A) :=
  isQuotientMap_quotient_mk'

theorem quotientProjection_surjective : Function.Surjective (quotientProjection A) :=
  Quotient.mk_surjective

theorem quotientProjection_eq_iff (x x' : X) :
    quotientProjection A x = quotientProjection A x' ↔ x = x' ∨ x ∈ A ∧ x' ∈ A :=
  Quotient.eq

/-- A subset containing `A` or disjoint from it is saturated. -/
theorem preimage_image_quotientProjection {S : Set X} (hS : A ⊆ S ∨ Disjoint S A) :
    quotientProjection A ⁻¹' (quotientProjection A '' S) = S := by
  ext x
  simp only [mem_preimage, mem_image]
  constructor
  · rintro ⟨s, hs, e⟩
    rcases (quotientProjection_eq_iff s x).mp e with rfl | ⟨hsA, hxA⟩
    · exact hs
    · rcases hS with h | h
      · exact h hxA
      · exact absurd hsA (Set.disjoint_left.mp h hs)
  · intro hx; exact ⟨x, hx, rfl⟩

theorem isOpen_image_quotientProjection {S : Set X} (hS : A ⊆ S ∨ Disjoint S A) (ho : IsOpen S) :
    IsOpen (quotientProjection A '' S) := by
  rw [← isQuotientMap_quotientProjection.isOpen_preimage, preimage_image_quotientProjection hS]; exact ho

theorem image_quotientProjection_compl (hA : A.Nonempty) :
    quotientProjection A '' Aᶜ = ({quotientPoint A hA} : Set (QuotientPair A))ᶜ := by
  ext w
  obtain ⟨x, rfl⟩ := quotientProjection_surjective w
  simp only [mem_image, mem_compl_iff, mem_singleton_iff]
  constructor
  · rintro ⟨y, hy, e⟩ h
    rw [← e] at h
    exact hy ((quotientProjection_eq_point_iff hA y).mp h)
  · intro h
    refine ⟨x, fun hx => h ?_, rfl⟩
    exact quotientProjection_eq_point hA hx

/-- The quotient map is a homeomorphism off the collapsed subset. -/
def complementHomeo (hAc : IsClosed A) (hA : A.Nonempty) :
    (Aᶜ : Set X) ≃ₜ (({quotientPoint A hA} : Set (QuotientPair A))ᶜ : Set (QuotientPair A)) :=
  have hmaps : Set.MapsTo (quotientProjection A) Aᶜ ({quotientPoint A hA}ᶜ) := by
    intro x hx h; exact hx ((quotientProjection_eq_point_iff hA x).mp h)
  have hinj : Function.Injective (hmaps.restrict (quotientProjection A) Aᶜ _) := by
    intro x y e
    have := (quotientProjection_eq_iff x.1 y.1).mp (congrArg Subtype.val e)
    rcases this with h | ⟨hx, -⟩
    · exact Subtype.ext h
    · exact absurd hx x.2
  have hsurj : Function.Surjective (hmaps.restrict (quotientProjection A) Aᶜ _) := by
    rintro ⟨w, hw⟩
    rw [← image_quotientProjection_compl hA] at hw
    obtain ⟨x, hx, rfl⟩ := hw
    exact ⟨⟨x, hx⟩, rfl⟩
  have hopen : IsOpenMap (hmaps.restrict (quotientProjection A) Aᶜ _) := by
    intro V hV
    obtain ⟨V', hV', rfl⟩ := isOpen_induced_iff.mp hV
    have : hmaps.restrict (quotientProjection A) Aᶜ _ '' (Subtype.val ⁻¹' V') =
        Subtype.val ⁻¹' (quotientProjection A '' (V' ∩ Aᶜ)) := by
      ext ⟨w, hw⟩
      simp only [mem_image, mem_preimage, Subtype.exists, MapsTo.restrict, Subtype.map, Subtype.mk.injEq,
        mem_inter_iff]
      constructor
      · rintro ⟨x, hx, hxV, rfl⟩; exact ⟨x, ⟨hxV, hx⟩, rfl⟩
      · rintro ⟨x, ⟨hxV, hx⟩, rfl⟩; exact ⟨x, hx, hxV, rfl⟩
    rw [this]
    refine IsOpen.preimage continuous_subtype_val ?_
    exact isOpen_image_quotientProjection (Or.inr (Set.disjoint_left.mpr fun _ h => h.2))
      (hV'.inter hAc.isOpen_compl)
  (Equiv.ofBijective _ ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen
    ((quotientProjection A).continuous.restrict hmaps) hopen

theorem complementHomeo_apply_coe (hAc : IsClosed A) (hA : A.Nonempty) (x : (Aᶜ : Set X)) :
    (complementHomeo hAc hA x).1 = quotientProjection A x.1 := rfl

theorem complementHomeo_comp (hAc : IsClosed A) (hA : A.Nonempty) :
    (subtypeInclusion (({quotientPoint A hA} : Set (QuotientPair A))ᶜ)).comp
      (complementHomeo hAc hA : C(_, _)) = (quotientProjection A).comp (subtypeInclusion Aᶜ) := by
  ext x
  exact complementHomeo_apply_coe hAc hA x

/-- A map of pairs is a relative homology isomorphism when it restricts to a homeomorphism of
excised complements compatible with the traces. -/
theorem relativeHomologyMap_bijective_of_excised_homeomorph {Y : Type} [TopologicalSpace Y]
    (f : C(X, Y)) {U : Set X} {U' : Set Y} (hf : MapsTo f U U') {V : Set X} {V' : Set Y}
    (e : V ≃ₜ V') (hcomm : ∀ x, (e x).1 = f x.1) (he : ∀ x, x ∈ trace U V ↔ e x ∈ trace U' V')
    {n : ℕ}
    (bX : Function.Bijective (relativeHomologyMap (subtypeInclusion V)
      (mapsTo_subtypeInclusion_trace U V) n))
    (bY : Function.Bijective (relativeHomologyMap (subtypeInclusion V')
      (mapsTo_subtypeInclusion_trace U' V') n)) :
    Function.Bijective (relativeHomologyMap f hf n) := by
  have be := relativeHomologyMap_bijective_of_homeomorph e he n
  have hc : (subtypeInclusion V').comp (e : C(V, V')) = f.comp (subtypeInclusion V) := by
    ext x; exact hcomm x
  have hsq := (relativeHomologyMap_comp (e : C(V, V')) (subtypeInclusion V')
      (fun x hx => (he x).mp hx) (mapsTo_subtypeInclusion_trace U' V')
      (fun x hx => (he x).mp hx) n).trans
    ((relativeHomologyMap_congr hc _ (fun x hx => hf hx) n).trans
    (relativeHomologyMap_comp (subtypeInclusion V) f (mapsTo_subtypeInclusion_trace U V) hf
      (fun x hx => hf hx) n).symm)
  have := congrArg DFunLike.coe hsq
  simp only [LinearMap.coe_comp] at this
  rw [← Function.Bijective.of_comp_iff _ bX, ← this]
  exact bY.comp be

/-- The homotopy-invariance input of the five lemma: a homotopy equivalence induces bijections. -/
theorem singularHomologyMap_bijective_of_homotopyEquiv {Y Z : Type} [TopologicalSpace Y]
    [TopologicalSpace Z] (e : Y ≃ₕ Z) (n : ℕ) :
    Function.Bijective (singularHomologyMap e.toFun n) :=
  (SingularHomology.homotopyEquivHomologyEquiv e n).bijective

theorem singularHomologyMap_id_bijective' {Y : Type} [TopologicalSpace Y] (n : ℕ) :
    Function.Bijective (singularHomologyMap (ContinuousMap.id Y) n) :=
  singularHomologyMap_bijective_of_homotopyEquiv (ContinuousMap.HomotopyEquiv.refl Y) n

/-- Points identified by the collapse stay identified along a homotopy fixing the subset. -/
theorem quotientProjection_homotopy_eq {U : Set X} (hAU : A ⊆ U) {K : C(unitInterval × U, U)}
    (hK : ∀ t (a : A), K (t, ⟨a.1, hAU a.2⟩) = ⟨a.1, hAU a.2⟩) (t : unitInterval) (x y : U)
    (hxy : quotientProjection A x.1 = quotientProjection A y.1) :
    quotientProjection A (K (t, x)).1 = quotientProjection A (K (t, y)).1 := by
  rcases (quotientProjection_eq_iff x.1 y.1).mp hxy with h | ⟨hx, hy⟩
  · rw [Subtype.ext h]
  · have ex : K (t, x) = x := hK t ⟨x.1, hx⟩
    have ey : K (t, y) = y := hK t ⟨y.1, hy⟩
    rw [ex, ey]; exact hxy

/-- **Good pairs** (Hatcher, Proposition 2.22): the collapse `(X, A) → (X/A, pt)` is an
isomorphism on relative homology. -/
theorem goodPair_quotient_bijective (hA : GoodPair A) (n : ℕ) :
    Function.Bijective
      (relativeHomologyMap (quotientProjection A) (quotientProjection_mapsTo A hA.2.1) n) := by
  have hne : A.Nonempty := hA.2.1
  obtain ⟨hcl, -, U, hAU, R, hR, H, hH⟩ := hA
  have hUsat : quotientProjection A ⁻¹' (quotientProjection A '' (U : Set X)) = U :=
    preimage_image_quotientProjection (Or.inl hAU)
  have hUo' : IsOpen (quotientProjection A '' (U : Set X)) :=
    isOpen_image_quotientProjection (Or.inl hAU) U.isOpen
  have hptU' : ({quotientPoint A hne} : Set (QuotientPair A)) ⊆ quotientProjection A '' (U : Set X) := by
    rintro _ rfl
    exact ⟨hne.some, hAU hne.some_mem, quotientProjection_eq_point hne hne.some_mem⟩
  -- (X, A) → (X, U)
  have h1 : MapsTo (ContinuousMap.id X) A U := hAU
  have hb1 : Function.Bijective (relativeHomologyMap (ContinuousMap.id X) h1 n) := by
    refine relativeHomologyMap_bijective_of_bijective _ h1 singularHomologyMap_id_bijective' ?_ n
    intro m
    let e : A ≃ₕ U :=
      { toFun := pairRestrict (ContinuousMap.id X) h1
        invFun := R
        left_inv := by
          have : R.comp (pairRestrict (ContinuousMap.id X) h1) = ContinuousMap.id A := by
            ext a; exact congrArg Subtype.val (hR a)
          rw [this]
        right_inv := ⟨H⟩ }
    exact singularHomologyMap_bijective_of_homotopyEquiv e m
  -- (X/A, pt) → (X/A, U/A)
  have h2 : MapsTo (ContinuousMap.id (QuotientPair A)) {quotientPoint A hne}
      (quotientProjection A '' (U : Set X)) := hptU'
  have hb2 : Function.Bijective (relativeHomologyMap (ContinuousMap.id _) h2 n) := by
    refine relativeHomologyMap_bijective_of_bijective _ h2 singularHomologyMap_id_bijective' ?_ n
    intro m
    have hmemU : ∀ x : quotientProjection A ⁻¹' (quotientProjection A '' (U : Set X)),
        x.1 ∈ (U : Set X) := fun x => (Set.ext_iff.mp hUsat x.1).mp x.2
    have hsec : ∀ w : quotientProjection A '' (U : Set X),
        ∃ x : U, quotientProjection A x.1 = w.1 := fun w => by
      obtain ⟨x, hx, e⟩ := w.2; exact ⟨⟨x, hx⟩, e⟩
    let g : unitInterval × quotientProjection A '' (U : Set X) → quotientProjection A '' (U : Set X) :=
      fun p => ⟨quotientProjection A (H (p.1, (hsec p.2).choose)).1, _, (H _).2, rfl⟩
    have hg : ∀ (t : unitInterval) (x : U),
        g (t, ⟨quotientProjection A x.1, x.1, x.2, rfl⟩) =
          ⟨quotientProjection A (H (t, x)).1, _, (H _).2, rfl⟩ := by
      intro t x
      apply Subtype.ext
      exact quotientProjection_homotopy_eq hAU (K := H.toContinuousMap) hH t _ _
        (hsec ⟨quotientProjection A x.1, x.1, x.2, rfl⟩).choose_spec
    have hgc : Continuous g := by
      refine (isQuotientMap_quotientProjection.restrictPreimage_isOpen hUo').continuous_lift_prod_right ?_
      have : (fun p : unitInterval × quotientProjection A ⁻¹' (quotientProjection A '' (U : Set X)) =>
          g (p.1, (quotientProjection A '' (U : Set X)).restrictPreimage (quotientProjection A) p.2)) =
          fun p => ⟨quotientProjection A (H (p.1, ⟨p.2.1, hmemU p.2⟩)).1, _, (H _).2, rfl⟩ := by
        funext p; exact hg p.1 ⟨p.2.1, hmemU p.2⟩
      rw [this]
      refine Continuous.subtype_mk ((quotientProjection A).continuous.comp
        (continuous_subtype_val.comp (H.continuous.comp ?_))) _
      exact continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
    let c : C(quotientProjection A '' (U : Set X), ({quotientPoint A hne} : Set (QuotientPair A))) :=
      ⟨fun _ => ⟨quotientPoint A hne, rfl⟩, continuous_const⟩
    let e : ({quotientPoint A hne} : Set (QuotientPair A)) ≃ₕ quotientProjection A '' (U : Set X) :=
      { toFun := pairRestrict (ContinuousMap.id _) h2
        invFun := c
        left_inv := by
          have : c.comp (pairRestrict (ContinuousMap.id _) h2) = ContinuousMap.id _ := by
            ext ⟨w, hw⟩; exact hw.symm
          rw [this]
        right_inv := by
          refine ⟨{ toFun := g, continuous_toFun := hgc, map_zero_left := ?_, map_one_left := ?_ }⟩
          · intro w
            apply Subtype.ext
            have h0 := H.apply_zero (hsec w).choose
            simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk] at h0
            show quotientProjection A (H (0, (hsec w).choose)).1 = quotientPoint A hne
            rw [h0]
            exact quotientProjection_eq_point hne (R (hsec w).choose).2
          · intro w
            apply Subtype.ext
            have h1' := H.apply_one (hsec w).choose
            show quotientProjection A (H (1, (hsec w).choose)).1 = w.1
            rw [h1']
            exact (hsec w).choose_spec }
    exact singularHomologyMap_bijective_of_homotopyEquiv e m
  -- excision of `(X, U)` to `Aᶜ` and of `(X/A, U/A)` to the complement of the point
  have hcX : (U : Set X) ∪ Aᶜ = univ := by
    ext x
    simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
    by_cases hx : x ∈ A
    · exact Or.inl (hAU hx)
    · exact Or.inr hx
  have hcQ : quotientProjection A '' (U : Set X) ∪ ({quotientPoint A hne} : Set (QuotientPair A))ᶜ =
      univ := by
    ext w; by_cases hw : w = quotientPoint A hne
    · simp only [mem_union, mem_univ, iff_true]; exact Or.inl (hptU' hw)
    · simp [hw]
  have bX := excision_bijective (U : Set X) Aᶜ U.isOpen hcl.isOpen_compl hcX n
  have hpto : IsOpen (({quotientPoint A hne} : Set (QuotientPair A))ᶜ) := by
    rw [← image_quotientProjection_compl hne]
    exact isOpen_image_quotientProjection (Or.inr (Set.disjoint_left.mpr fun _ h => h))
      hcl.isOpen_compl
  have bQ := excision_bijective _ _ hUo' hpto hcQ n
  let e := complementHomeo hcl hne
  have he : ∀ x, x ∈ trace (U : Set X) Aᶜ ↔
      e x ∈ trace (quotientProjection A '' (U : Set X)) ({quotientPoint A hne}ᶜ) := by
    intro x
    simp only [mem_trace]
    exact (Set.ext_iff.mp hUsat x.1).symm
  have hqU : MapsTo (quotientProjection A) (U : Set X) (quotientProjection A '' (U : Set X)) :=
    fun x hx => ⟨x, hx, rfl⟩
  have bU : Function.Bijective (relativeHomologyMap (quotientProjection A) hqU n) :=
    relativeHomologyMap_bijective_of_excised_homeomorph (quotientProjection A) hqU e
      (complementHomeo_apply_coe hcl hne) he bX bQ
  have hlow := (relativeHomologyMap_comp _ _ (quotientProjection_mapsTo A hne) h2
      (h2.comp (quotientProjection_mapsTo A hne)) n).trans
    (relativeHomologyMap_comp _ _ h1 hqU (h2.comp (quotientProjection_mapsTo A hne)) n).symm
  have := congrArg DFunLike.coe hlow
  simp only [LinearMap.coe_comp] at this
  rw [← Function.Bijective.of_comp_iff' hb2, this]
  exact bU.comp hb1

theorem homologyLinearMap_bijective_of_isIso {K L : ChainComplex (ModuleCat ℤ) ℕ} (f : K ⟶ L)
    [IsIso f] (n : ℕ) : Function.Bijective (homologyLinearMap f n) :=
  (asIso (HomologicalComplex.homologyMap f n)).toLinearEquiv.bijective

/-- For a good pair the comparison `C(X, A) → C̃(X/A)` is an isomorphism on homology. -/
theorem relativeReducedComparison_bijective (hA : GoodPair A) (n : ℕ) :
    Function.Bijective (HomologicalComplex.homologyMap (relativeReducedComparison A hA.2.1) n).hom := by
  show Function.Bijective (homologyLinearMap _ n)
  rw [relativeReducedComparison_eq, homologyLinearMap_comp, homologyLinearMap_comp,
    homologyLinearMap_comp, LinearMap.coe_comp, LinearMap.coe_comp, LinearMap.coe_comp]
  exact (homologyLinearMap_bijective_of_isIso _ n).comp ((homologyLinearMap_bijective_of_isIso _ n).comp
    ((goodPair_quotient_bijective hA n).comp (homologyLinearMap_bijective_of_isIso _ n)))

end GoodPairTheorem

/-- **Good pairs** (Hatcher, Proposition 2.22): `H_n(X, A) ≅ H̃_n(X/A)`. -/
def goodPairReducedEquiv {X : Type} [TopologicalSpace X] (A : Set X) (hA : GoodPair A) (n : ℕ) :
    HR A n ≃ₗ[ℤ] RH (QuotientPair A) n :=
  LinearEquiv.ofBijective _ (relativeReducedComparison_bijective hA n)

theorem goodPairReducedEquiv_map {X : Type} [TopologicalSpace X] (A : Set X) (hA : GoodPair A) (n : ℕ) :
    (goodPairReducedEquiv A hA n).toLinearMap =
      (HomologicalComplex.homologyMap (relativeReducedComparison A hA.2.1) n).hom := rfl

theorem relativeReducedComparison_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (A : Set X) (B : Set Y) (hA : A.Nonempty) (hB : B.Nonempty) (h : Set.MapsTo f A B) :
    relativeComplexMap f A B h ≫ relativeReducedComparison B hB =
      relativeReducedComparison A hA ≫ reducedComplexMap (quotientPairMap f A B h) := by
  rw [← cancel_epi (cokernel.π _), ← cancel_mono (kernel.ι _)]
  simp only [Category.assoc, reducedComplexMap_inclusion]
  rw [reassoc_of% (relativeComplexMap_quotient f A B h), relativeReducedComparison_chain,
    reassoc_of% (relativeReducedComparison_chain A hA), Preadditive.comp_sub, Preadditive.sub_comp,
    ← singularChainMap_comp, ← singularChainMap_comp, ← singularChainMap_comp,
    ← singularChainMap_comp]
  congr 2
  ext x
  exact (quotientProjection_eq_point hB (h hA.choose_spec)).symm

theorem goodPairReducedEquiv_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (A : Set X) (B : Set Y) (hA : GoodPair A) (hB : GoodPair B) (h : Set.MapsTo f A B)
    (n : ℕ) (a : HR A n) :
    goodPairReducedEquiv B hB n (relativeMap f A B h n a) =
      RHmap (quotientPairMap f A B h) n (goodPairReducedEquiv A hA n a) := by
  show homologyLinearMap _ n (homologyLinearMap _ n a) = homologyLinearMap _ n (homologyLinearMap _ n a)
  rw [← LinearMap.comp_apply, ← homologyLinearMap_comp, ← LinearMap.comp_apply,
    ← homologyLinearMap_comp, relativeReducedComparison_natural f A B hA.2.1 hB.2.1 h]

end Geometry.Toric.A2
