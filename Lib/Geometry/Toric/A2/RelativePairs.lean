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
import Lib.AlgebraicTopology.Hurewicz.PrismOperator.CrossProductPoint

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

/-! ### Collars -/

section Collars

variable {X : Type} [TopologicalSpace X]

/-- An open neighbourhood `U` of `A` with a deformation `G` of `U` into `A` fixing `A`. -/
def IsCollar (A U : Set X) (G : unitInterval × U → U) : Prop :=
  IsOpen U ∧ A ⊆ U ∧ Continuous G ∧ (∀ u, G (1, u) = u) ∧ (∀ u, (G (0, u)).1 ∈ A) ∧
    ∀ t (u : U), u.1 ∈ A → G (t, u) = u

theorem goodPair_of_collar {A U : Set X} {G : unitInterval × U → U} (hcl : IsClosed A)
    (hne : A.Nonempty) (hG : IsCollar A U G) : GoodPair A := by
  obtain ⟨hU, hAU, hc, h1, h0, hfix⟩ := hG
  refine ⟨hcl, hne, ⟨U, hU⟩, hAU,
    ⟨fun u => ⟨(G (0, u)).1, h0 u⟩,
      (continuous_subtype_val.comp (hc.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩,
    fun a => Subtype.ext (by
      show (G (0, ⟨a.1, hAU a.2⟩)).1 = a.1
      rw [hfix 0 _ a.2]),
    { toFun := G, continuous_toFun := hc, map_zero_left := fun u => rfl, map_one_left := h1 },
    fun t a => hfix t ⟨a.1, hAU a.2⟩ a.2⟩

/-- Collars descend along quotient maps whose only identifications lie over `A`. -/
theorem collar_descend_mem {Z : Type} [TopologicalSpace Z] {π : Z → X} (hπ : IsQuotientMap π)
    {A : Set X} {B V : Set Z} {G : unitInterval × V → V} (hB : π ⁻¹' A = B) (hG : IsCollar B V G)
    (hfib : ∀ z ∈ V, ∀ z', π z = π z' → z = z' ∨ π z ∈ A) :
    ∃ G' : unitInterval × (π '' V) → π '' V, IsCollar A (π '' V) G' := by
  obtain ⟨hV, hBV, hc, h1, h0, hfix⟩ := hG
  subst hB
  have hsat : π ⁻¹' (π '' V) = V := by
    ext z
    refine ⟨?_, fun hz => ⟨z, hz, rfl⟩⟩
    rintro ⟨v, hv, e⟩
    rcases hfib v hv z e with rfl | hA
    · exact hv
    · exact hBV (show π z ∈ A from e ▸ hA)
  have hUo : IsOpen (π '' V) := by rw [← hπ.isOpen_preimage, hsat]; exact hV
  have hsec : ∀ w : π '' V, ∃ v : V, π v.1 = w.1 := fun w => by
    obtain ⟨v, hv, e⟩ := w.2; exact ⟨⟨v, hv⟩, e⟩
  have hcomp : ∀ t (v v' : V), π v.1 = π v'.1 → π (G (t, v)).1 = π (G (t, v')).1 := by
    intro t v v' e
    rcases hfib v.1 v.2 v'.1 e with h | hA
    · rw [Subtype.ext h]
    · have hA' : π v'.1 ∈ A := e ▸ hA
      rw [hfix t v hA, hfix t v' hA']; exact e
  let G' : unitInterval × π '' V → π '' V :=
    fun p => ⟨π (G (p.1, (hsec p.2).choose)).1, _, (G _).2, rfl⟩
  have hmemV : ∀ z : π ⁻¹' (π '' V), z.1 ∈ V := fun z => (Set.ext_iff.mp hsat z.1).mp z.2
  have hg : ∀ t (v : V), G' (t, ⟨π v.1, v.1, v.2, rfl⟩) = ⟨π (G (t, v)).1, _, (G _).2, rfl⟩ := by
    intro t v
    exact Subtype.ext (hcomp t _ _ (hsec ⟨π v.1, v.1, v.2, rfl⟩).choose_spec)
  refine ⟨G', hUo, fun x hx => ?_, ?_, fun w => ?_, fun w => ?_, fun t w hw => ?_⟩
  · obtain ⟨z, rfl⟩ := hπ.surjective x
    exact ⟨z, hBV hx, rfl⟩
  · refine (hπ.restrictPreimage_isOpen hUo).continuous_lift_prod_right ?_
    have : (fun p : unitInterval × π ⁻¹' (π '' V) =>
        G' (p.1, (π '' V).restrictPreimage π p.2)) =
        fun p => ⟨π (G (p.1, ⟨p.2.1, hmemV p.2⟩)).1, _, (G _).2, rfl⟩ := by
      funext p; exact hg p.1 ⟨p.2.1, hmemV p.2⟩
    rw [this]
    refine Continuous.subtype_mk (hπ.continuous.comp (continuous_subtype_val.comp (hc.comp ?_))) _
    exact continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  · apply Subtype.ext
    show π (G (1, (hsec w).choose)).1 = w.1
    rw [h1]; exact (hsec w).choose_spec
  · show π (G (0, (hsec w).choose)).1 ∈ A
    exact h0 _
  · apply Subtype.ext
    show π (G (t, (hsec w).choose)).1 = w.1
    have hA : (hsec w).choose.1 ∈ π ⁻¹' A := by
      show π _ ∈ A; rw [(hsec w).choose_spec]; exact hw
    rw [hfix t _ hA]; exact (hsec w).choose_spec

theorem collar_descend {Z : Type} [TopologicalSpace Z] {π : Z → X} (hπ : IsQuotientMap π)
    {A : Set X} {B V : Set Z} {G : unitInterval × V → V} (hB : π ⁻¹' A = B) (hG : IsCollar B V G)
    (hfib : ∀ z z', π z = π z' → z = z' ∨ π z ∈ A) :
    ∃ (U : Set X) (G' : unitInterval × U → U), IsCollar A U G' := by
  obtain ⟨G', hG'⟩ := collar_descend_mem hπ hB hG fun z _ z' e => hfib z z' e
  exact ⟨_, G', hG'⟩

/-- A collar of a point is a contractible neighbourhood. -/
theorem contractibleSpace_of_collar {x : X} {U : Set X} {G : unitInterval × U → U}
    (hG : IsCollar {x} U G) : ContractibleSpace U := by
  obtain ⟨hUo, hpU, hc, h1, h0, -⟩ := hG
  have : Nonempty U := ⟨⟨x, hpU rfl⟩⟩
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨⟨x, hpU rfl⟩, ⟨(ContinuousMap.Homotopy.symm
    { toFun := G, continuous_toFun := hc, map_zero_left := fun u => ?_, map_one_left := h1 })⟩⟩
  exact Subtype.ext (h0 u)

/-- Collars along a homeomorphism. -/
theorem collar_homeomorph {Z : Type} [TopologicalSpace Z] (e : Z ≃ₜ X) {A : Set X} {B V : Set Z}
    {G : unitInterval × V → V} (hB : e ⁻¹' A = B) (hG : IsCollar B V G) :
    ∃ (U : Set X) (G' : unitInterval × U → U), IsCollar A U G' :=
  collar_descend e.isQuotientMap hB hG fun _ _ h => Or.inl (e.injective h)

/-- The product of a collar with a space. -/
theorem collar_prod (T : Type) [TopologicalSpace T] {A U : Set X} {G : unitInterval × U → U}
    (hG : IsCollar A U G) :
    IsCollar (Prod.fst ⁻¹' A : Set (X × T)) (Prod.fst ⁻¹' U)
      (fun p => ⟨((G (p.1, ⟨p.2.1.1, p.2.2⟩)).1, p.2.1.2), (G _).2⟩) := by
  obtain ⟨hU, hAU, hc, h1, h0, hfix⟩ := hG
  refine ⟨hU.preimage continuous_fst, fun x hx => hAU hx, ?_, fun u => ?_, fun u => h0 _,
    fun t u hu => ?_⟩
  · refine Continuous.subtype_mk (Continuous.prodMk (continuous_subtype_val.comp (hc.comp ?_))
      (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))) _
    exact continuous_fst.prodMk ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
  · apply Subtype.ext
    show ((G (1, _)).1, u.1.2) = u.1
    rw [h1]
  · apply Subtype.ext
    show ((G (t, _)).1, u.1.2) = u.1
    rw [hfix t ⟨u.1.1, u.2⟩ hu]

end Collars

/-! ### Quotient pairs of compact Hausdorff spaces -/

section CompactQuotient

variable {X : Type} [TopologicalSpace X]

instance compactSpace_quotientPair [CompactSpace X] (A : Set X) : CompactSpace (QuotientPair A) :=
  inferInstanceAs (CompactSpace (Quotient _))

theorem separate_quotientPair [NormalSpace X] [T1Space X] {A : Set X} (hA : IsClosed A) {x : X}
    (hx : x ∉ A) (w : QuotientPair A) (hw : quotientProjection A x ≠ w) :
    ∃ U V : Set (QuotientPair A), IsOpen U ∧ IsOpen V ∧ quotientProjection A x ∈ U ∧ w ∈ V ∧
      Disjoint U V := by
  obtain ⟨y, rfl⟩ := quotientProjection_surjective w
  have hxy : x ≠ y := fun e => hw (e ▸ rfl)
  by_cases hy : y ∈ A
  · obtain ⟨U, V, hU, hV, hxU, hAV, hUV⟩ :=
      normal_separation isClosed_singleton hA (Set.disjoint_singleton_left.mpr hx)
    have hUA : Disjoint U A := Set.disjoint_of_subset_right hAV hUV
    refine ⟨quotientProjection A '' U, quotientProjection A '' V,
      isOpen_image_quotientProjection (Or.inr hUA) hU, isOpen_image_quotientProjection (Or.inl hAV) hV,
      ⟨x, hxU rfl, rfl⟩, ⟨y, hAV hy, rfl⟩, ?_⟩
    rw [Set.disjoint_iff]
    rintro _ ⟨⟨u, hu, rfl⟩, hv⟩
    have : u ∈ quotientProjection A ⁻¹' (quotientProjection A '' V) := hv
    rw [preimage_image_quotientProjection (Or.inl hAV)] at this
    exact Set.disjoint_left.mp hUV hu this
  · obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hxy
    have dU : Disjoint (U ∩ Aᶜ) A := Set.disjoint_left.mpr fun _ h => h.2
    have dV : Disjoint (V ∩ Aᶜ) A := Set.disjoint_left.mpr fun _ h => h.2
    refine ⟨quotientProjection A '' (U ∩ Aᶜ), quotientProjection A '' (V ∩ Aᶜ),
      isOpen_image_quotientProjection (Or.inr dU) (hU.inter hA.isOpen_compl),
      isOpen_image_quotientProjection (Or.inr dV) (hV.inter hA.isOpen_compl),
      ⟨x, ⟨hxU, hx⟩, rfl⟩, ⟨y, ⟨hyV, hy⟩, rfl⟩, ?_⟩
    rw [Set.disjoint_iff]
    rintro _ ⟨⟨u, hu, rfl⟩, hv⟩
    have : u ∈ quotientProjection A ⁻¹' (quotientProjection A '' (V ∩ Aᶜ)) := hv
    rw [preimage_image_quotientProjection (Or.inr dV)] at this
    exact Set.disjoint_left.mp hUV hu.1 this.1

instance t2Space_quotientPair [NormalSpace X] [T1Space X] {A : Set X} [Fact (IsClosed A)] :
    T2Space (QuotientPair A) := by
  refine ⟨fun w w' hne => ?_⟩
  obtain ⟨x, rfl⟩ := quotientProjection_surjective w
  obtain ⟨x', rfl⟩ := quotientProjection_surjective w'
  by_cases hx : x ∈ A
  · have hx' : x' ∉ A := fun hx' => hne ((quotientProjection_eq_iff x x').mpr (Or.inr ⟨hx, hx'⟩))
    obtain ⟨U, V, hU, hV, h1, h2, hUV⟩ :=
      separate_quotientPair (Fact.out : IsClosed A) hx' _ (Ne.symm hne)
    exact ⟨V, U, hV, hU, h2, h1, hUV.symm⟩
  · exact separate_quotientPair (Fact.out : IsClosed A) hx _ hne

/-- A surjection of compact Hausdorff spaces that is injective off `A = f⁻¹(B)` induces a
homeomorphism of the collapses. -/
def quotientPairHomeo {Y : Type} [TopologicalSpace Y] [CompactSpace X] [CompactSpace Y]
    [T2Space Y] (f : C(X, Y)) (A : Set X) (B : Set Y) (hB : IsClosed B) (hf : f ⁻¹' B = A)
    (hsurj : Function.Surjective f) (hinj : ∀ x x', f x = f x' → x = x' ∨ f x ∈ B) :
    QuotientPair A ≃ₜ QuotientPair B :=
  haveI : Fact (IsClosed B) := ⟨hB⟩
  have hmaps : Set.MapsTo f A B := fun x hx => by rw [← hf] at hx; exact hx
  @Continuous.homeoOfEquivCompactToT2 _ _ _ _ _ _
    (Equiv.ofBijective (quotientPairMap f A B hmaps)
      ⟨fun w w' e => by
        obtain ⟨x, rfl⟩ := quotientProjection_surjective w
        obtain ⟨x', rfl⟩ := quotientProjection_surjective w'
        have e' : f x = f x' ∨ f x ∈ B ∧ f x' ∈ B := (quotientProjection_eq_iff (f x) (f x')).mp e
        apply (quotientProjection_eq_iff x x').mpr
        have hx : f x ∈ B → x ∈ A := fun h => by rw [← hf]; exact h
        have hx' : f x' ∈ B → x' ∈ A := fun h => by rw [← hf]; exact h
        rcases e' with e' | ⟨h1, h2⟩
        · rcases hinj x x' e' with h | h
          · exact Or.inl h
          · exact Or.inr ⟨hx h, hx' (e' ▸ h)⟩
        · exact Or.inr ⟨hx h1, hx' h2⟩,
       fun w => by
        obtain ⟨y, rfl⟩ := quotientProjection_surjective w
        obtain ⟨x, rfl⟩ := hsurj y
        exact ⟨quotientProjection A x, rfl⟩⟩)
    (quotientPairMap f A B hmaps).continuous

theorem quotientPairHomeo_mk {Y : Type} [TopologicalSpace Y] [CompactSpace X] [CompactSpace Y]
    [T2Space Y] (f : C(X, Y)) (A : Set X) (B : Set Y) (hB : IsClosed B) (hf : f ⁻¹' B = A)
    (hsurj : Function.Surjective f) (hinj : ∀ x x', f x = f x' → x = x' ∨ f x ∈ B) (x : X) :
    quotientPairHomeo f A B hB hf hsurj hinj (Quotient.mk _ x) = Quotient.mk _ (f x) := rfl

end CompactQuotient

/-! ### The collars of the polygon, the central fibre and the four-torus -/

section ModelCollars

/-- The gauge-one boundary of the planar hexagon. -/
def regionBoundary : Set hexagonRegion := {p | hexGauge p.1 = 1}

/-- The radial collar `{gauge > 1/2}` of the planar hexagon. -/
def regionCollarSet : Set hexagonRegion := {p | 1 / 2 < hexGauge p.1}

theorem mem_hexagonRegion_iff (p : ℝ × ℝ) : p ∈ hexagonRegion ↔ hexGauge p ≤ 1 := by
  rw [hexagonRegion_eq]; rfl

theorem regionCollar_gauge (t : ℝ) (x : ℝ × ℝ) (ht : t ≤ 1) (hg : 0 < hexGauge x) (ht0 : 0 ≤ t) :
    hexGauge (((1 - t) / hexGauge x + t) • x) = (1 - t) + t * hexGauge x := by
  rw [hexGauge_smul (by have := div_nonneg (sub_nonneg.mpr ht) hg.le; linarith)]
  field_simp

theorem regionCollar_mem (t : unitInterval) (u : regionCollarSet) :
    ((1 - t.1) / hexGauge u.1.1 + t.1) • u.1.1 ∈ hexagonRegion ∧
      1 / 2 < hexGauge (((1 - t.1) / hexGauge u.1.1 + t.1) • u.1.1) := by
  have hg : 1 / 2 < hexGauge u.1.1 := u.2
  have hg1 : hexGauge u.1.1 ≤ 1 := hexGauge_le_one_of_mem u.1.2
  have e := regionCollar_gauge t.1 u.1.1 t.2.2 (by linarith) t.2.1
  have ht0 := t.2.1; have ht1 := t.2.2
  refine ⟨?_, ?_⟩
  · exact (mem_hexagonRegion_iff _).mpr (by rw [e]; nlinarith)
  · rw [e]; nlinarith

/-- The radial deformation of the collar onto the boundary. -/
def regionCollar (p : unitInterval × regionCollarSet) : regionCollarSet :=
  ⟨⟨_, (regionCollar_mem p.1 p.2).1⟩, (regionCollar_mem p.1 p.2).2⟩

theorem isCollar_region : IsCollar regionBoundary regionCollarSet regionCollar := by
  have hpos : ∀ u : regionCollarSet, hexGauge u.1.1 ≠ 0 := fun u => by
    have : 1 / 2 < hexGauge u.1.1 := u.2; linarith
  refine ⟨isOpen_lt continuous_const (continuous_hexGauge.comp continuous_subtype_val),
    fun p hp => show 1 / 2 < hexGauge p.1 by rw [hp]; norm_num, ?_, fun u => ?_, fun u => ?_,
    fun t u hu => ?_⟩
  · refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    have hx : Continuous fun p : unitInterval × regionCollarSet => p.2.1.1 :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
    have ht : Continuous fun p : unitInterval × regionCollarSet => p.1.1 :=
      continuous_subtype_val.comp continuous_fst
    exact (((continuous_const.sub ht).div (continuous_hexGauge.comp hx) fun p => hpos p.2).add ht).smul hx
  · apply Subtype.ext; apply Subtype.ext
    show ((1 - (1 : ℝ)) / hexGauge u.1.1 + 1) • u.1.1 = u.1.1
    simp
  · show hexGauge (((1 - (0 : ℝ)) / hexGauge u.1.1 + 0) • u.1.1) = 1
    rw [regionCollar_gauge 0 u.1.1 zero_le_one (by have : 1 / 2 < hexGauge u.1.1 := u.2; linarith) le_rfl]
    ring
  · apply Subtype.ext; apply Subtype.ext
    have hu' : hexGauge u.1.1 = 1 := hu
    show ((1 - t.1) / hexGauge u.1.1 + t.1) • u.1.1 = u.1.1
    rw [hu']; simp

theorem preimage_boundaryHex [ModelHypotheses] : hexagonHomeo.symm ⁻¹' boundaryHex = regionBoundary := by
  ext p
  show hexagonHomeo.symm p ∈ boundaryHex ↔ hexGauge p.1 = 1
  rw [mem_boundaryHex_iff_hexGauge, ← hexagonHomeo_apply, Homeomorph.apply_symm_apply]

theorem isClosed_boundaryHex [ModelHypotheses] : IsClosed boundaryHex := by
  have : boundaryHex = (fun h : Hexagon => hexGauge (hexagonHomeo h).1) ⁻¹' {1} := by
    ext h; rw [mem_preimage, mem_singleton_iff, hexagonHomeo_apply, mem_boundaryHex_iff_hexGauge]
  rw [this]
  exact isClosed_singleton.preimage (continuous_hexGauge.comp (continuous_subtype_val.comp
    hexagonHomeo.continuous))

theorem boundaryHex_nonempty [ModelHypotheses] : boundaryHex.Nonempty := by
  have hm : ((1 : ℝ), (0 : ℝ)) ∈ hexagonRegion := by
    rw [hexagonRegion_eq]; show hexGauge _ ≤ 1; simp [hexGauge]
  refine ⟨hexagonHomeo.symm ⟨_, hm⟩, ?_⟩
  have : (⟨_, hm⟩ : hexagonRegion) ∈ hexagonHomeo.symm ⁻¹' boundaryHex := by
    rw [preimage_boundaryHex]; show hexGauge _ = 1; simp [hexGauge]
  exact this

theorem exists_collar_hexagon [ModelHypotheses] :
    ∃ (U : Set Hexagon) (G : unitInterval × U → U), IsCollar boundaryHex U G :=
  collar_homeomorph hexagonHomeo.symm preimage_boundaryHex isCollar_region

/-- Points of the polygon times the torus with the same image in the central fibre are equal or
lie over the double locus. -/
theorem polarQ_fibre [ModelHypotheses] (x x' : Hexagon × Tf) (e : polarQ x = polarQ x') :
    x = x' ∨ polarQ x ∈ doubleLocus := by
  obtain ⟨h, y⟩ := x
  obtain ⟨h', y'⟩ := x'
  by_cases hb : ∃ k, h.1 ∈ boundaryCurve k
  · exact Or.inr ((polarQ_mem_doubleLocus_iff h y).mpr hb)
  left
  have hnb : ∀ k, h.1 ∉ boundaryCurve k := fun k hk => hb ⟨k, hk⟩
  obtain ⟨μ, hh', h2, hcase⟩ := polar_fibre h h' y y' e
  rcases hcase with rfl | ⟨k, -, hk⟩
  · rw [deck_zero_apply] at hh' h2
    have hhh : h' = h := Subtype.ext (Subtype.ext hh')
    subst hhh
    obtain ⟨σ, xx, hxx, hxs⟩ := h'.2
    rw [← hxs] at h2
    have hph := (positive_torusAct_eq hxx hxx h2).2
    have hst : y - y' ∈ stabilizer h' := mem_stabilizer_of_phase h' _ fun m hm => hph m (by
      rw [← hxs] at hm; exact hm)
    rw [stabilizer_eq_bot h' hnb, AddSubgroup.mem_bot, sub_eq_zero] at hst
    rw [hst]
  · exact absurd hk (hnb k)

theorem polarQ_preimage_doubleLocus [ModelHypotheses] :
    polarQ ⁻¹' doubleLocus = {x : Hexagon × Tf | x.1 ∈ boundaryHex} := by
  ext x; exact polarQ_mem_doubleLocus_iff x.1 x.2

theorem isClosed_doubleLocus [ModelHypotheses] : IsClosed doubleLocus := by
  rw [← isQuotientMap_polarQ.isCoinducing.isClosed_preimage, polarQ_preimage_doubleLocus]
  exact isClosed_boundaryHex.preimage continuous_fst

instance compactSpace_W [ModelHypotheses] : CompactSpace W :=
  polarQ_surjective.compactSpace polarQ.continuous

/-- The polygon times the torus, mapped to the four-torus. -/
def polygonF [ModelHypotheses] : C(Hexagon × Tf, F) :=
  (productF : C(TB × Tf, F)).comp ⟨fun x => (baseHexagon x.1, x.2), by fun_prop⟩

theorem collapse_polygonF [ModelHypotheses] (x : Hexagon × Tf) : collapse (polygonF x) = polarQ x :=
  collapse_polar x.1 x.2

theorem baseHexagon_eq [ModelHypotheses] (h : Hexagon) (y : Tf) :
    baseHexagon h = baseProjection (polarQ (h, y)) := by
  rw [baseProjection_polarQ, ← baseProjection_polarQ h 0]
  show baseProjection (normalization h.1) = baseProjection (normalization (polarSurface (h, 0)))
  rw [polarSurface_zero]

theorem baseHexagon_surjective [ModelHypotheses] : Function.Surjective baseHexagon := by
  intro z
  obtain ⟨⟨h, y⟩, e⟩ := polarQ_surjective (collapse (productF (z, 0)))
  refine ⟨h, ?_⟩
  rw [baseHexagon_eq h y, e]
  exact collapse_strata.2.2.1 z 0

theorem polygonF_surjective [ModelHypotheses] : Function.Surjective polygonF := by
  intro x
  obtain ⟨⟨z, y⟩, rfl⟩ := productF.surjective x
  obtain ⟨h, rfl⟩ := baseHexagon_surjective z
  exact ⟨(h, y), rfl⟩

theorem isQuotientMap_polygonF [ModelHypotheses] : IsQuotientMap polygonF :=
  IsClosedMap.isQuotientMap polygonF.continuous.isClosedMap polygonF.continuous polygonF_surjective

theorem collapse_surjective [ModelHypotheses] : Function.Surjective collapse := fun w => by
  obtain ⟨x, rfl⟩ := polarQ_surjective w
  exact ⟨polygonF x, collapse_polygonF x⟩

theorem collapse_fibre [ModelHypotheses] (x x' : F) (e : collapse x = collapse x') :
    x = x' ∨ collapse x ∈ doubleLocus := by
  by_cases hx : collapse x ∈ doubleLocus
  · exact Or.inr hx
  · left
    have hx' : collapse x' ∉ doubleLocus := e ▸ hx
    have := (isHomeomorph_iff_continuous_isClosedMap_bijective.mp collapse_strata.2.2.2.2).2.2.1
      (a₁ := ⟨x, hx⟩) (a₂ := ⟨x', hx'⟩) (Subtype.ext e)
    exact congrArg Subtype.val this

end ModelCollars

theorem collapse_goodPairs [ModelHypotheses] : GoodPair doubleLocus ∧ GoodPair (collapse ⁻¹' doubleLocus) ∧ GoodPair {x : Hexagon × Tf | x.1 ∈ boundaryHex} := by
  obtain ⟨U, G, hG⟩ := exists_collar_hexagon
  have hP := collar_prod Tf hG
  have hne : ({x : Hexagon × Tf | x.1 ∈ boundaryHex}).Nonempty :=
    ⟨(boundaryHex_nonempty.some, 0), boundaryHex_nonempty.some_mem⟩
  have hDne : doubleLocus.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨polarQ x, (polarQ_mem_doubleLocus_iff x.1 x.2).mpr hx⟩
  refine ⟨?_, ?_, goodPair_of_collar (isClosed_boundaryHex.preimage continuous_fst) hne hP⟩
  · obtain ⟨U', G', hG'⟩ := collar_descend isQuotientMap_polarQ polarQ_preimage_doubleLocus hP
      polarQ_fibre
    exact goodPair_of_collar isClosed_doubleLocus hDne hG'
  · have hB : polygonF ⁻¹' (collapse ⁻¹' doubleLocus) = {x : Hexagon × Tf | x.1 ∈ boundaryHex} := by
      ext x
      show collapse (polygonF x) ∈ doubleLocus ↔ _
      rw [collapse_polygonF]; exact polarQ_mem_doubleLocus_iff x.1 x.2
    obtain ⟨U', G', hG'⟩ := collar_descend isQuotientMap_polygonF hB hP fun x x' e => by
      rcases polarQ_fibre x x' (by rw [← collapse_polygonF, ← collapse_polygonF, e]) with h | h
      · exact Or.inl h
      · right; show collapse (polygonF x) ∈ doubleLocus; rw [collapse_polygonF]; exact h
    obtain ⟨w, hw⟩ := hDne
    obtain ⟨x, rfl⟩ := collapse_surjective w
    exact goodPair_of_collar (isClosed_doubleLocus.preimage collapse.continuous) ⟨x, hw⟩ hG'

def collapse_quotientHomeo [ModelHypotheses] : QuotientPair (collapse ⁻¹' doubleLocus) ≃ₜ QuotientPair doubleLocus :=
  quotientPairHomeo collapse _ _ isClosed_doubleLocus rfl collapse_surjective collapse_fibre

theorem collapse_quotientHomeo_mk [ModelHypotheses] (x : F) : collapse_quotientHomeo (Quotient.mk _ x) = Quotient.mk _ (collapse x) := rfl

def polygon_quotientHomeo [ModelHypotheses] : QuotientPair {x : Hexagon × Tf | x.1 ∈ boundaryHex} ≃ₜ QuotientPair doubleLocus :=
  quotientPairHomeo polarQ _ _ isClosed_doubleLocus polarQ_preimage_doubleLocus polarQ_surjective
    polarQ_fibre

theorem polygon_quotientHomeo_mk [ModelHypotheses] (h : Hexagon) (y : Tf) :
  polygon_quotientHomeo (Quotient.mk _ (h,y)) = Quotient.mk _ (normalization (polarSurface (h,y))) := rfl

theorem reducedComplexMap_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) :
    reducedComplexMap (g.comp f) = reducedComplexMap f ≫ reducedComplexMap g := by
  rw [← cancel_mono (kernel.ι _), Category.assoc, reducedComplexMap_inclusion,
    reducedComplexMap_inclusion, reassoc_of% (reducedComplexMap_inclusion f)]
  exact congrArg _ (singularChainMap_comp f g)

theorem reducedComplexMap_id (X : Type) [TopologicalSpace X] :
    reducedComplexMap (ContinuousMap.id X) = 𝟙 _ := by
  rw [← cancel_mono (kernel.ι _), reducedComplexMap_inclusion, singularChainMap_id, Category.comp_id,
    Category.id_comp]

instance reducedComplexMap_isIso {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : IsIso (reducedComplexMap (e : C(X, Y))) :=
  ⟨⟨reducedComplexMap (e.symm : C(Y, X)),
    by rw [← reducedComplexMap_comp, ← reducedComplexMap_id]; congr 1; ext; simp,
    by rw [← reducedComplexMap_comp, ← reducedComplexMap_id]; congr 1; ext; simp⟩⟩

theorem RHmap_bijective_of_homeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (e : X ≃ₜ Y) (he : ∀ x, e x = f x) (n : ℕ) : Function.Bijective (RHmap f n) := by
  have : f = (e : C(X, Y)) := by ext x; exact (he x).symm
  subst this
  exact homologyLinearMap_bijective_of_isIso _ n

theorem collapse_relativeMap_bijective [ModelHypotheses] (n : ℕ) :
    Function.Bijective (relativeMap collapse (collapse ⁻¹' doubleLocus) doubleLocus
      (by intro x hx; exact hx) n) := by
  have hG := collapse_goodPairs
  have hn := goodPairReducedEquiv_natural collapse _ _ hG.2.1 hG.1 (by intro x hx; exact hx) n
  have hR : Function.Bijective (RHmap (quotientPairMap collapse (collapse ⁻¹' doubleLocus) doubleLocus
      (by intro x hx; exact hx)) n) :=
    RHmap_bijective_of_homeomorph _ collapse_quotientHomeo (fun w => by
      obtain ⟨x, rfl⟩ := quotientProjection_surjective w
      exact (collapse_quotientHomeo_mk x).trans (quotientPairMap_mk _ _ _ _ x).symm) n
  have : (relativeMap collapse (collapse ⁻¹' doubleLocus) doubleLocus (by intro x hx; exact hx) n) =
      (goodPairReducedEquiv _ hG.1 n).symm ∘ (RHmap (quotientPairMap collapse _ _
        (by intro x hx; exact hx)) n) ∘ (goodPairReducedEquiv _ hG.2.1 n) := by
    funext a
    simp only [Function.comp_apply]
    rw [← hn, LinearEquiv.symm_apply_apply]
  rw [this]
  exact (goodPairReducedEquiv _ hG.1 n).symm.bijective.comp (hR.comp (goodPairReducedEquiv _ _ n).bijective)

def collapseRelativeEquiv [ModelHypotheses] (n : ℕ) : HR (collapse ⁻¹' doubleLocus) n ≃ₗ[ℤ] HR doubleLocus n :=
  LinearEquiv.ofBijective _ (collapse_relativeMap_bijective n)

theorem collapseRelativeEquiv_map [ModelHypotheses] (n : ℕ) :
  (collapseRelativeEquiv n).toLinearMap = relativeMap collapse (collapse ⁻¹' doubleLocus) doubleLocus (by intro x hx; exact hx) n := rfl

/-! ### The polygon chain -/

section PolygonChain

variable [ModelHypotheses]

/-- The unit interval as a path. -/
def unitPath : Path (0 : unitInterval) 1 where
  toFun := id
  continuous_toFun := continuous_id
  source' := rfl
  target' := rfl

/-- The centre of the polygon. -/
def hexCenter : Hexagon :=
  hexagonHomeo.symm ⟨(0, 0), by rw [mem_hexagonRegion_iff]; simp [hexGauge]⟩

theorem hexScale_mem (s : unitInterval) (h : Hexagon) :
    (1 - s.1) • (hexagonHomeo h).1 ∈ hexagonRegion := by
  rw [mem_hexagonRegion_iff, hexGauge_smul (sub_nonneg.mpr s.2.2)]
  have := hexGauge_le_one_of_mem (hexagonHomeo h).2
  have := le_trans (norm_nonneg _) (norm_le_hexGauge (hexagonHomeo h).1)
  nlinarith [s.2.1, s.2.2]

/-- The radial contraction of the polygon onto its centre. -/
def hexScale : C(unitInterval × Hexagon, Hexagon) :=
  ⟨fun p => hexagonHomeo.symm ⟨_, hexScale_mem p.1 p.2⟩, by
    refine hexagonHomeo.symm.continuous.comp (Continuous.subtype_mk ?_ _)
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp (hexagonHomeo.continuous.comp continuous_snd)))⟩

theorem hexScale_zero : hexScale.comp (SingularHomology.crossInsertLeft 0) = ContinuousMap.id Hexagon := by
  ext1 h
  show hexagonHomeo.symm ⟨(1 - (0 : ℝ)) • (hexagonHomeo h).1, _⟩ = h
  simp only [sub_zero, one_smul, Subtype.coe_eta, Homeomorph.symm_apply_apply]

theorem hexScale_one : hexScale.comp (SingularHomology.crossInsertLeft 1) = ContinuousMap.const Hexagon hexCenter := by
  ext1 h
  show hexagonHomeo.symm ⟨(1 - (1 : ℝ)) • (hexagonHomeo h).1, _⟩ = hexCenter
  simp only [sub_self, zero_smul]
  rfl

/-- The cone from the centre over the `k`-th edge. -/
def edgeCone (k : Fin 6) : Chains Hexagon 2 :=
  inducedChain hexScale 2 (SingularHomology.crossProductEdge unitInterval Hexagon 1
    (pathChain unitPath) (simplexChain Hexagon 1 (hexagonEdge k)))

/-- The radial segment from a point to the centre. -/
def hexSegment (h : Hexagon) : Chains Hexagon 1 :=
  inducedChain (hexScale.comp (SingularHomology.crossInsertRight h)) 1 (pathChain unitPath)

/-- The endpoints of the edges. -/
def edgeStart (k : Fin 6) : Hexagon := hexagonEdge k (stdSimplex.vertex (S := ℝ) (0 : Fin 2))
def edgeEnd (k : Fin 6) : Hexagon := hexagonEdge k (stdSimplex.vertex (S := ℝ) (1 : Fin 2))

theorem edge_boundary (k : Fin 6) :
    ((singularComplex Hexagon).d 1 0).hom (simplexChain Hexagon 1 (hexagonEdge k)) =
      pointChain (edgeEnd k) - pointChain (edgeStart k) := by
  show boundaryOne Hexagon _ = _
  rw [boundaryOne_simplex]
  congr 1
  · congr 1; ext1 x; simp [edgeEnd]
  · congr 1; ext1 x; simp [edgeStart]

theorem edgeCone_boundary (k : Fin 6) :
    ((singularComplex Hexagon).d 2 1).hom (edgeCone k) =
      simplexChain Hexagon 1 (ContinuousMap.const _ hexCenter) - simplexChain Hexagon 1 (hexagonEdge k) -
        (hexSegment (edgeEnd k) - hexSegment (edgeStart k)) := by
  have hp : boundaryOne unitInterval (pathChain unitPath) = pointChain 1 - pointChain 0 :=
    boundaryOne_pathChain unitPath
  rw [edgeCone, ← inducedChain_boundary, SingularHomology.crossProductEdge_boundary 0]
  have hd : ((singularComplex unitInterval).d 1 0).hom (pathChain unitPath) = pointChain 1 - pointChain 0 := hp
  rw [hd, edge_boundary]
  simp only [map_sub, LinearMap.sub_apply, SingularHomology.crossProductZeroLeft_pointChain,
    Hurewicz.DegreeTwo.crossProductEdge_point_right]
  have e1 : inducedChain hexScale 1 (inducedChain (SingularHomology.crossInsertLeft 1) (0 + 1)
      (simplexChain Hexagon 1 (hexagonEdge k))) = simplexChain Hexagon 1 (ContinuousMap.const _ hexCenter) := by
    show inducedChain hexScale 1 (inducedChain (SingularHomology.crossInsertLeft 1) 1 _) = _
    rw [← LinearMap.comp_apply, ← inducedChain_comp, hexScale_one, inducedChain_simplex]
    rfl
  have e0 : inducedChain hexScale 1 (inducedChain (SingularHomology.crossInsertLeft 0) (0 + 1)
      (simplexChain Hexagon 1 (hexagonEdge k))) = simplexChain Hexagon 1 (hexagonEdge k) := by
    show inducedChain hexScale 1 (inducedChain (SingularHomology.crossInsertLeft 0) 1 _) = _
    rw [← LinearMap.comp_apply, ← inducedChain_comp, hexScale_zero, inducedChain_simplex]
    rfl
  have hs : ∀ h : Hexagon, inducedChain hexScale 1 (inducedChain (SingularHomology.crossInsertRight h) 1
      (pathChain unitPath)) = hexSegment h := fun h => by
    rw [hexSegment, ← LinearMap.comp_apply, ← inducedChain_comp]
  rw [e1, e0, hs, hs]

/-- The polygon chain: the signed cones over the six edges. -/
def polygonChainDef : Chains Hexagon 2 := -∑ k : Fin 6, (-1 : ℤ) ^ (k.1 + 1) • edgeCone k

theorem edgeEnd_eq_vertex (k : Fin 6) : (edgeEnd k).1 = vertexPt (curveSouth k) := by
  have : (edgeEnd k).1 = (boundaryParam k (projectiveSouth 0)).1 := by
    show (boundaryParam k _).1 = _
    congr 2
  rw [this, boundaryParam_val, curveMap_south, curveSouthPt_zero]

theorem edgeStart_eq_vertex (k : Fin 6) : (edgeStart k).1 = vertexPt (curveNorth k) := by
  have : (edgeStart k).1 = (boundaryParam k (projectiveNorth 0)).1 := by
    show (boundaryParam k _).1 = _
    congr 2
  rw [this, boundaryParam_val, curveMap_north, curveNorthPt_zero]

theorem edge_vertices :
    edgeEnd 0 = edgeEnd 1 ∧ edgeStart 1 = edgeStart 2 ∧ edgeEnd 2 = edgeEnd 3 ∧
      edgeStart 3 = edgeStart 4 ∧ edgeEnd 4 = edgeEnd 5 ∧ edgeStart 5 = edgeStart 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply Subtype.ext <;> apply Subtype.ext <;>
    simp only [edgeEnd_eq_vertex, edgeStart_eq_vertex] <;> rfl

theorem polygonChainDef_boundary :
    ((singularComplex Hexagon).d 2 1).hom polygonChainDef =
      ∑ k : Fin 6, (-1 : ℤ) ^ (k.1 + 1) • simplexChain Hexagon 1 (hexagonEdge k) := by
  obtain ⟨h01, h12, h23, h34, h45, h50⟩ := edge_vertices
  rw [polygonChainDef, map_neg, map_sum]
  simp only [map_zsmul, edgeCone_boundary]
  simp only [Fin.sum_univ_six, Fin.val_zero, Fin.val_one, Fin.val_two]
  rw [← h01, ← h12, ← h23, ← h34, ← h45, ← h50]
  norm_num
  abel

end PolygonChain

def polygonChain [ModelHypotheses] : SingularChains.Chains Hexagon 2 := polygonChainDef
theorem polygonChain_boundary [ModelHypotheses] :
  ((SingularChains.singularComplex Hexagon).d 2 1).hom polygonChain =
    ∑ k : Fin 6, (-1:ℤ)^(k.1+1) • SingularChains.simplexChain Hexagon 1 (hexagonEdge k) :=
  polygonChainDef_boundary

end Geometry.Toric.A2
