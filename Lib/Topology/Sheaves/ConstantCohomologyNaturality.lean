/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.CategoryTheory.Sites.Leray.FibreStalkEvaluation.CofinalCriterion
public import Lib.Topology.Sheaves.CofinalNeighborhoodEvaluation
public import Lib.Topology.Sheaves.SingularCochainSheaf.Pullback.FiniteClosedPositive
public import Lib.AlgebraicTopology.SingularCochains.Generators
public import Mathlib.Topology.LocallyConstant.Algebra

/-!
# Naturality of constant-sheaf cohomology under arbitrary continuous maps

For a continuous map `f : X → Y` and an abelian group `A`, inverse image of sheaves of abelian
groups is exact and carries the constant sheaf `A_Y` to `A_X`.  Applying the exact functor `f⁻¹`
to Ext classes therefore gives the contravariant map `f^* : Hʳ(Y; A) → Hʳ(X; A)` on
constant-sheaf cohomology, with no closedness, finiteness or separation hypothesis on `f`
(Bredon, *Sheaf Theory*, II.8; Iversen, *Cohomology of Sheaves*, II.5).
-/

@[expose] public section

set_option warningAsError true
set_option autoImplicit false

noncomputable section

universe u v w

open CategoryTheory
attribute [local instance] Classical.propDecidable
open scoped BigOperators Matrix
open TopologicalSpace Opposite
open CategoryTheory.Limits CategoryTheory.Abelian
open AlgebraicTopology
open CategoryTheory.Sheaf.Leray
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre
open TopCat.Presheaf
open scoped ContinuousMap

namespace ConstantCohomologyNaturality

/-- Sheaf cohomology `Hʳ(X; A)` of the constant sheaf `A_X`, as an abelian group. -/
abbrev constantCohomology (X : TopCat.{u}) (A : AddCommGrpCat.{u}) (r : ℕ) : AddCommGrpCat.{u} :=
  AddCommGrpCat.of (CategoryTheory.Sheaf.H.{u} (TopCat.ConstantSheaf.sheaf X A) r)

section InverseImage

variable {X Y : TopCat.{u}} (f : X ⟶ Y)

/-- Inverse image `f⁻¹` of sheaves of abelian groups along a continuous map. -/
abbrev inverseImage : TopCat.Sheaf AddCommGrpCat.{u} Y ⥤ TopCat.Sheaf AddCommGrpCat.{u} X :=
  TopCat.Sheaf.pullback AddCommGrpCat.{u} f

/-- The adjunction `f⁻¹ ⊣ f_*`. -/
abbrev inverseImageAdjunction :
    inverseImage f ⊣ TopCat.Sheaf.pushforward AddCommGrpCat.{u} f :=
  TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f

attribute [local instance] reflectsLimits_of_reflectsIsomorphisms in
/-- Inverse image is left exact: it is the sheafification of a left Kan extension along the
representably flat functor `Opens.map f`. -/
instance inverseImage_preservesFiniteLimits : PreservesFiniteLimits (inverseImage f) := by
  dsimp only [inverseImage, TopCat.Sheaf.pullback]
  apply Functor.sheafPullbackConstruction.preservesFiniteLimits

/-- Inverse image is right exact, being a left adjoint. -/
instance inverseImage_preservesFiniteColimits : PreservesFiniteColimits (inverseImage f) :=
  have := (inverseImageAdjunction f).leftAdjoint_preservesColimits
  PreservesColimitsOfSize.preservesFiniteColimits.{u, u} (inverseImage f)

/-- Inverse image is additive, being a left adjoint between preadditive categories. -/
instance inverseImage_additive : (inverseImage f).Additive :=
  (inverseImageAdjunction f).left_adjoint_additive

end InverseImage

section ExtComparison

variable {C : Type*} [Category C] [Abelian C] [HasExt.{w} C]
  {D : Type*} [Category D] [Abelian D] [HasExt.{w} D]
  {E : Type*} [Category E] [Abelian E] [HasExt.{w} E]

/-- Two successive endpoint comparisons along exact functors, each followed by a coefficient
morphism, form the endpoint comparison along an isomorphic composite functor. -/
theorem comparison_comp_comparison
    (R : C ⥤ D) [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    (S : D ⥤ E) [S.Additive] [PreservesFiniteLimits S] [PreservesFiniteColimits S]
    (Q : C ⥤ E) [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
    (ρ : R ⋙ S ≅ Q) [EnoughInjectives C] {V F : C} {A G : D} {B H : E}
    (η : A ⟶ R.obj V) (ν : B ⟶ S.obj A) (μ : B ⟶ Q.obj V)
    (hμ : ν ≫ S.map η ≫ ρ.hom.app V = μ)
    (a : R.obj F ⟶ G) (b : S.obj G ⟶ H) (c : Q.obj F ⟶ H)
    (hc : ρ.hom.app F ≫ c = S.map a ≫ b) {n : ℕ} (α : Ext.{w} V F n) :
    (Ext.ExactFunctorComparison.map S ν G n
        ((Ext.ExactFunctorComparison.map R η F n α).comp (Ext.mk₀ a) (add_zero n))).comp
      (Ext.mk₀ b) (add_zero n) =
    (Ext.ExactFunctorComparison.map Q μ F n α).comp (Ext.mk₀ c) (add_zero n) := by
  rw [Ext.ExactFunctorComparison.map_naturality, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀, ← hc, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero,
    Ext.ExactFunctorComparison.comp_natTrans R S Q ρ.hom η ν μ hμ]

/-- An endpoint comparison along an exact functor isomorphic to the identity, with endpoint and
coefficient morphisms matching the isomorphism, is the identity. -/
theorem comparison_id (R : C ⥤ C) [R.Additive] [PreservesFiniteLimits R]
    [PreservesFiniteColimits R] (ρ : R ≅ 𝟭 C) [EnoughInjectives C] {V F : C}
    (η : V ⟶ R.obj V) (hη : η ≫ ρ.hom.app V = 𝟙 V) {n : ℕ} (α : Ext.{w} V F n) :
    (Ext.ExactFunctorComparison.map R η F n α).comp (Ext.mk₀ (ρ.hom.app F)) (add_zero n) = α :=
  Ext.ExactFunctorComparison.natTrans_id R ρ.hom η hη α

/-- Transport of an endpoint comparison along an isomorphism of exact functors. -/
theorem comparison_natIso (R S : C ⥤ D)
    [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    [S.Additive] [PreservesFiniteLimits S] [PreservesFiniteColimits S]
    (e : R ≅ S) [EnoughInjectives C] {V F : C} {P G : D} (η : P ⟶ R.obj V) (η' : P ⟶ S.obj V)
    (hη : η ≫ e.hom.app V = η') (c : R.obj F ⟶ G) {n : ℕ} (α : Ext.{w} V F n) :
    (Ext.ExactFunctorComparison.map R η F n α).comp (Ext.mk₀ c) (add_zero n) =
      (Ext.ExactFunctorComparison.map S η' F n α).comp (Ext.mk₀ (e.inv.app F ≫ c)) (add_zero n) := by
  rw [← hη, ← Ext.ExactFunctorComparison.natTrans R S e.hom η α, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀, Iso.hom_inv_id_app_assoc]

/-- Postcomposition with an isomorphism is bijective on Ext groups. -/
theorem comp_mk₀_iso_bijective {P F G : D} (c : F ≅ G) (n : ℕ) :
    Function.Bijective (fun x : Ext.{w} P F n => x.comp (Ext.mk₀ c.hom) (add_zero n)) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun y => y.comp (Ext.mk₀ c.inv) (add_zero n), fun x => ?_, fun y => ?_⟩
  · dsimp only
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Iso.hom_inv_id, Ext.comp_mk₀_id]
  · dsimp only
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Iso.inv_hom_id, Ext.comp_mk₀_id]

/-- An endpoint comparison along a left adjoint `L`, followed by the comparison along its exact
right adjoint `R`, is postcomposition with the adjoint transpose of the coefficient morphism. -/
theorem comparison_adjunction (L : C ⥤ D) (R : D ⥤ C)
    [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    (adj : L ⊣ R) [EnoughInjectives C] {P F Q' : C} {Q G : D}
    (η : Q ⟶ L.obj P) (ν : Q' ⟶ R.obj Q) (μ : Q' ⟶ P) (hν : ν ≫ R.map η = μ ≫ adj.unit.app P)
    (a : L.obj F ⟶ G) {n : ℕ} (α : Ext.{w} P F n) :
    Ext.ExactFunctorComparison.map R ν G n
        ((Ext.ExactFunctorComparison.map L η F n α).comp (Ext.mk₀ a) (add_zero n)) =
      (Ext.mk₀ μ).comp (α.comp (Ext.mk₀ (adj.unit.app F ≫ R.map a)) (add_zero n)) (zero_add n) := by
  rw [Ext.ExactFunctorComparison.map_naturality, Ext.ExactFunctorComparison.comp, hν,
    ← Ext.ExactFunctorComparison.natTrans (𝟭 C) (L ⋙ R) adj.unit μ α,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
  change ((Ext.mk₀ μ).comp (α.mapExactFunctor (𝟭 C)) (zero_add n)).comp _ _ = _
  rw [Ext.mapExactFunctor_id, Ext.comp_assoc_of_third_deg_zero]

end ExtComparison

/-- A five-step diagram chase used for composing unit sections. -/
theorem chain_eq {C : Type*} [Category C] {A₀ A₁ A₂ A₃ A₄ A₅ B₃ B₄ : C}
    (ug : A₀ ⟶ A₁) (a : A₁ ⟶ A₂) (uh : A₂ ⟶ A₃) (b : A₃ ⟶ A₄) (ρ : A₄ ⟶ A₅)
    (uh' : A₁ ⟶ B₃) (a' : B₃ ⟶ A₃) (d : B₃ ⟶ A₄) (ρ' : B₃ ⟶ B₄) (e : B₄ ⟶ A₅)
    (U : A₀ ⟶ B₄) (c : B₄ ⟶ A₅)
    (h₁ : a ≫ uh = uh' ≫ a') (h₂ : a' ≫ b = d) (h₃ : d ≫ ρ = ρ' ≫ e)
    (h₄ : ug ≫ uh' ≫ ρ' = U) (h₅ : e = c) :
    (ug ≫ a) ≫ ((uh ≫ b) ≫ ρ) = U ≫ c := by
  subst h₂ h₅ h₄
  simp only [Category.assoc] at h₃ ⊢
  rw [reassoc_of% h₁, h₃]

/-- A four-step diagram chase used for open restrictions. -/
theorem chain_eq_id {C : Type*} [Category C] {A B₁ B₂ C₁ D₁ : C}
    (u : A ⟶ B₁) (pr : B₁ ⟶ C₁) (eT : C₁ ⟶ D₁) (E : D₁ ⟶ A) (eV : B₁ ⟶ B₂) (qr : B₂ ⟶ D₁)
    (cm : A ⟶ B₂) (h₁ : pr ≫ eT = eV ≫ qr) (h₂ : u ≫ eV = cm) (h₃ : cm ≫ qr ≫ E = 𝟙 A) :
    u ≫ pr ≫ eT ≫ E = 𝟙 A := by
  rw [← h₃, ← h₂, reassoc_of% h₁, Category.assoc]

/-- Composing a naturality square with a three-step identification. -/
theorem square_three {C : Type*} [Category C] {H₀ H₁ G₀ G₁ K₀ K₁ L₀ L₁ : C}
    (p : H₀ ⟶ H₁) (eR : H₁ ⟶ G₁) (eS : H₀ ⟶ G₀) (hE : G₀ ⟶ G₁)
    (zR : G₁ ⟶ K₁) (rX : K₁ ⟶ L₁) (zS : G₀ ⟶ K₀) (rY : K₀ ⟶ L₀) (g : L₀ ⟶ L₁)
    (h₁ : p ≫ eR = eS ≫ hE) (h₂ : hE ≫ zR ≫ rX = zS ≫ rY ≫ g) :
    p ≫ ((eR ≫ zR) ≫ rX) = ((eS ≫ zS) ≫ rY) ≫ g := by
  simp only [Category.assoc]
  rw [reassoc_of% h₁, h₂]

/-- Composing a naturality square with a two-step identification. -/
theorem square_two {C : Type*} [Category C] {H₀ H₁ G₀ G₁ L₀ L₁ : C}
    (p : H₀ ⟶ H₁) (e : H₁ ⟶ G₁) (e' : H₀ ⟶ G₀) (q : G₀ ⟶ G₁)
    (r : G₁ ⟶ L₁) (r' : G₀ ⟶ L₀) (g : L₀ ⟶ L₁)
    (h₁ : p ≫ e = e' ≫ q) (h₂ : q ≫ r = r' ≫ g) :
    p ≫ (e ≫ r) = (e' ≫ r') ≫ g := by
  rw [← Category.assoc, h₁, Category.assoc, h₂, Category.assoc]

/-- Postcomposing an equation of two-fold composites. -/
theorem comp_comp_eq {C : Type*} [Category C] {P Q Q' R S : C} {a : P ⟶ Q} {b : Q ⟶ R}
    {a' : P ⟶ Q'} {b' : Q' ⟶ R} (h : a ≫ b = a' ≫ b') (k : R ⟶ S) :
    a ≫ b ≫ k = a' ≫ b' ≫ k := by
  rw [← Category.assoc, h, Category.assoc]

section CrossNaturality

open CategoryTheory.Abelian.Ext

universe u₁ v₁ u₂ v₂

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasExt.{w} C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [HasExt.{w} D]
  (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {V : C} {P : D} (η : P ⟶ G.obj V)

/-- The map of first short exact sequences from the image of a length-two resolution to a
resolution receiving a map from that image. -/
def crossFirstMap (R : AcyclicResolutionH1 (C := C)) (R' : AcyclicResolutionH1 (C := D))
    (ψ : AcyclicResolutionH1.Hom (R.map G) R') : R.first.map G ⟶ R'.first where
  τ₁ := ψ.augmentation
  τ₂ := ψ.complex.τ₁
  τ₃ := kernelComparison R.complex.g G ≫ ψ.cyclesMap
  comm₁₂ := ψ.comm
  comm₂₃ := by
    have h₁ : G.map R.toCycles ≫ kernelComparison R.complex.g G = (R.map G).toCycles := by
      apply (cancel_mono (kernel.ι (R.map G).complex.g)).mp
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (fun k => G.map R.toCycles ≫ k)
        (kernelComparison_comp_ι R.complex.g G)).trans ?_
      refine (G.map_comp _ _).symm.trans ?_
      refine (congrArg G.map R.toCycles_ι).trans ?_
      exact ((R.map G).toCycles_ι).symm
    have h₂ := ψ.toCycles_naturality
    change ψ.complex.τ₁ ≫ R'.toCycles =
      G.map R.toCycles ≫ kernelComparison R.complex.g G ≫ ψ.cyclesMap
    rw [← h₂, ← h₁]
    exact Category.assoc _ _ _

/-- Cross naturality of the degree-one acyclic-resolution comparison: an endpoint comparison
along an exact functor followed by a map of resolutions out of the image. -/
theorem crossExtOneIso_naturality (R : AcyclicResolutionH1 (C := C))
    (R' : AcyclicResolutionH1 (C := D)) (ψ : AcyclicResolutionH1.Hom (R.map G) R')
    [Subsingleton (Ext V R.complex.X₁ 1)] [Subsingleton (Ext P R'.complex.X₁ 1)] :
    (AcyclicResolutionH1.comparisonHom G η R.F 1 ≫ (extFunctorObj P 1).map ψ.augmentation) ≫
        (R'.extOneIso P).hom =
      (R.extOneIso V).hom ≫
        ShortComplex.homologyMap (AcyclicResolutionH1.extZeroMap G η R ≫ ψ.extZeroMap P) := by
  have : Epi (AddCommGrpCat.ofHom (connecting V R.first_shortExact 0)) :=
    (AddCommGrpCat.epi_iff_surjective _).mpr (connecting_surjective V R.first_shortExact 0)
  let k : AddCommGrpCat.of (Ext V R.cycles 0) ⟶ AddCommGrpCat.of (Ext P R'.cycles 0) :=
    AcyclicResolutionH1.comparisonHom G η R.cycles 0 ≫
      (extFunctorObj P 0).map (kernelComparison R.complex.g G ≫ ψ.cyclesMap)
  have hmap : (R.first.map G).ShortExact := R.first_shortExact.map_of_exact G
  have hc : k ≫ AddCommGrpCat.ofHom (connecting P R'.first_shortExact 0) =
      AddCommGrpCat.ofHom (connecting V R.first_shortExact 0) ≫
        (AcyclicResolutionH1.comparisonHom G η R.F 1 ≫
          (extFunctorObj P 1).map ψ.augmentation) := by
    ext x
    have h₁ := connecting_naturality P hmap R'.first_shortExact (crossFirstMap G R R' ψ) 0
      (ExactFunctorComparison.map G η R.cycles 0 x)
    have h₂ := ExactFunctorComparison.map_connecting G η R.first_shortExact x
    change connecting P R'.first_shortExact 0
        ((ExactFunctorComparison.map G η R.cycles 0 x).comp
          (mk₀ (kernelComparison R.complex.g G ≫ ψ.cyclesMap)) (add_zero 0)) =
      (ExactFunctorComparison.map G η R.F 1 (x.comp R.first_shortExact.extClass rfl)).comp
        (mk₀ ψ.augmentation) (add_zero 1)
    rw [h₂]
    exact h₁
  have hk : k ≫ R'.extCycleMap P =
      R.extCycleMap V ≫
        ShortComplex.cyclesMap (AcyclicResolutionH1.extZeroMap G η R ≫ ψ.extZeroMap P) := by
    apply (cancel_mono (R'.extZeroComplex P).iCycles).mp
    rw [Category.assoc, R'.extCycleMap_i, Category.assoc, ShortComplex.cyclesMap_i,
      AcyclicResolutionH1.extCycleMap_i_assoc]
    ext x
    change ((ExactFunctorComparison.map G η R.cycles 0 x).comp
        (mk₀ (kernelComparison R.complex.g G ≫ ψ.cyclesMap)) (add_zero 0)).comp
          (mk₀ (kernel.ι R'.complex.g)) (add_zero 0) =
      (ExactFunctorComparison.map G η R.complex.X₂ 0
        (x.comp (mk₀ (kernel.ι R.complex.g)) (add_zero 0))).comp
          (mk₀ ψ.complex.τ₂) (add_zero 0)
    rw [ExactFunctorComparison.map_naturality, Ext.comp_assoc_of_third_deg_zero,
      Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
    have hmor : (kernelComparison R.complex.g G ≫ ψ.cyclesMap) ≫ kernel.ι R'.complex.g =
        G.map (kernel.ι R.complex.g) ≫ ψ.complex.τ₂ := by
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (fun k => kernelComparison R.complex.g G ≫ k) ψ.cyclesMap_ι).trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      exact congrArg (fun k => k ≫ ψ.complex.τ₂) (kernelComparison_comp_ι R.complex.g G)
    exact congrArg (fun e => (ExactFunctorComparison.map G η R.cycles 0 x).comp e (add_zero 0))
      ((congrArg mk₀ hmor).trans (Ext.mk₀_comp_mk₀ _ _).symm)
  refine AcyclicResolutionH1.comparison_naturality_of_epi
    (AddCommGrpCat.ofHom (connecting V R.first_shortExact 0))
    (AddCommGrpCat.ofHom (connecting P R'.first_shortExact 0))
    (R.extOneIso V).hom (R'.extOneIso P).hom
    (R.extCycleMap V ≫ (R.extZeroComplex V).homologyπ)
    (R'.extCycleMap P ≫ (R'.extZeroComplex P).homologyπ) k _ _ hc
    (R.extOneIso_connecting_cycle V) (R'.extOneIso_connecting_cycle P) ?_
  rw [reassoc_of% hk, Category.assoc, ShortComplex.homologyπ_naturality]

/-- The cross comparison `Extⁿ(V, S.Z j) ⟶ Extⁿ(P, R.Z j)` attached to an exact functor and a map
of indexed resolutions out of the image. -/
abbrev crossHom (S : AcyclicResolution (C := C)) (R : AcyclicResolution (C := D))
    (φ : AcyclicResolution.Hom (S.map G) R) (j n : ℕ) :
    (extFunctorObj V n).obj (S.Z j) ⟶ (extFunctorObj P n).obj (R.Z j) :=
  AcyclicResolutionH1.comparisonHom G η (S.Z j) n ≫ (extFunctorObj P n).map (φ.z j)

/-- The cross comparison commutes with the connecting maps of the first steps. -/
theorem crossHom_connecting (S : AcyclicResolution (C := C)) (R : AcyclicResolution (C := D))
    (φ : AcyclicResolution.Hom (S.map G) R) (n : ℕ) :
    crossHom G η S R φ 1 n ≫ AddCommGrpCat.ofHom (connecting P (R.shortExact 0) n) =
      AddCommGrpCat.ofHom (connecting V (S.shortExact 0) n) ≫ crossHom G η S R φ 0 (n + 1) := by
  ext x
  have h₁ := connecting_naturality P ((S.shortExact 0).map_of_exact G) (R.shortExact 0)
    (φ.stepMap 0) n (ExactFunctorComparison.map G η (S.Z 1) n x)
  have h₂ := ExactFunctorComparison.map_connecting G η (S.shortExact 0) x
  change connecting P (R.shortExact 0) n
      ((ExactFunctorComparison.map G η (S.Z 1) n x).comp (mk₀ (φ.z 1)) (add_zero n)) =
    (ExactFunctorComparison.map G η (S.Z 0) (n + 1) (x.comp (S.shortExact 0).extClass rfl)).comp
      (mk₀ (φ.z 0)) (add_zero (n + 1))
  rw [h₂]
  exact h₁

set_option backward.isDefEq.respectTransparency false in
/-- Cross naturality of the iterated dimension shifts. -/
theorem crossShiftIso_naturality (S : AcyclicResolution (C := C))
    (R : AcyclicResolution (C := D)) (φ : AcyclicResolution.Hom (S.map G) R)
    (hS : S.IsAcyclicFor V) (hR : R.IsAcyclicFor P) (n : ℕ) :
    crossHom G η S R φ 0 (n + 1) ≫ (R.shiftIso P hR n).hom =
      (S.shiftIso V hS n).hom ≫ crossHom G η S R φ n 1 := by
  induction n generalizing S R with
  | zero =>
      rw [S.shiftIso_zero, R.shiftIso_zero]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
  | succ n ih =>
      let _ : Subsingleton (Ext V (S.X 0) (n + 1)) := hS 0 (n + 1) (Nat.succ_pos n)
      let _ : Subsingleton (Ext V (S.X 0) ((n + 1) + 1)) := hS 0 ((n + 1) + 1) (Nat.succ_pos _)
      let _ : Subsingleton (Ext P (R.X 0) (n + 1)) := hR 0 (n + 1) (Nat.succ_pos n)
      let _ : Subsingleton (Ext P (R.X 0) ((n + 1) + 1)) := hR 0 ((n + 1) + 1) (Nat.succ_pos _)
      let a := crossHom G η S R φ 0 ((n + 1) + 1)
      let b := crossHom G η S R φ 1 (n + 1)
      let dS := connectingIso V (S.shortExact 0) (n + 1)
      let dR := connectingIso P (R.shortExact 0) (n + 1)
      have hd : a ≫ dR.inv = dS.inv ≫ b := by
        have hhom : b ≫ dR.hom = dS.hom ≫ a := crossHom_connecting G η S R φ (n + 1)
        apply (cancel_mono dR.hom).mp
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, hhom,
          ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      have ht := ih S.tail R.tail φ.tail (S.isAcyclicFor_tail V hS) (R.isAcyclicFor_tail P hR)
      change a ≫ (dR.inv ≫ (R.tail.shiftIso P (R.isAcyclicFor_tail P hR) n).hom) =
        (dS.inv ≫ (S.tail.shiftIso V (S.isAcyclicFor_tail V hS) n).hom) ≫
          crossHom G η S R φ (n + 1) 1
      rw [← Category.assoc, hd, Category.assoc]
      exact congrArg (fun k => dS.inv ≫ k) ht

/-- A map of indexed resolutions out of the image restricts to a map of degree-one truncations. -/
def truncHom (S : AcyclicResolution (C := C)) (R : AcyclicResolution (C := D))
    (φ : AcyclicResolution.Hom (S.map G) R) (n : ℕ) :
    AcyclicResolutionH1.Hom ((S.trunc n).map G) (R.trunc n) where
  augmentation := φ.z n
  complex :=
    { τ₁ := φ.x n
      τ₂ := φ.x (n + 1)
      τ₃ := φ.x (n + 2)
      comm₁₂ := by
        have h := φ.d_naturality n
        rw [AcyclicResolution.map_d] at h
        exact h
      comm₂₃ := by
        have h := φ.d_naturality (n + 1)
        rw [AcyclicResolution.map_d] at h
        exact h }
  comm := φ.comm_i n

/-- The termwise comparison of evaluated complexes attached to a map of resolutions out of the
image. -/
abbrev crossEvaluatedMap (S : AcyclicResolution (C := C)) (R : AcyclicResolution (C := D))
    (φ : AcyclicResolution.Hom (S.map G) R) :
    S.evaluatedComplex V ⟶ R.evaluatedComplex P :=
  AcyclicResolution.evaluatedComplexMap G η S ≫ φ.evaluatedComplexMap P

set_option backward.isDefEq.respectTransparency false in
/-- Cross naturality of the local all-degree comparison. -/
theorem crossLocalExtIso_naturality (S : AcyclicResolution (C := C))
    (R : AcyclicResolution (C := D)) (φ : AcyclicResolution.Hom (S.map G) R)
    (hS : S.IsAcyclicFor V) (hR : R.IsAcyclicFor P) (n : ℕ) :
    crossHom G η S R φ 0 (n + 1) ≫ (R.localExtIso P hR n).hom =
      (S.localExtIso V hS n).hom ≫
        ShortComplex.homologyMap (AcyclicResolutionH1.extZeroMap G η (S.trunc n) ≫
          (truncHom G S R φ n).extZeroMap P) := by
  let _ : Subsingleton (Ext V (S.trunc n).complex.X₁ 1) := hS n 1 Nat.zero_lt_one
  let _ : Subsingleton (Ext P (R.trunc n).complex.X₁ 1) := hR n 1 Nat.zero_lt_one
  have hs := crossShiftIso_naturality G η S R φ hS hR n
  have ho := crossExtOneIso_naturality G η (S.trunc n) (R.trunc n) (truncHom G S R φ n)
  change crossHom G η S R φ 0 (n + 1) ≫
      ((R.shiftIso P hR n).hom ≫ ((R.trunc n).extOneIso P).hom) =
    ((S.shiftIso V hS n).hom ≫ ((S.trunc n).extOneIso V).hom) ≫ _
  rw [← Category.assoc, hs, Category.assoc, Category.assoc]
  exact congrArg (fun k => (S.shiftIso V hS n).hom ≫ k) ho

set_option backward.isDefEq.respectTransparency false in
/-- The truncated window map is the window of the termwise evaluated comparison. -/
theorem crossWindow (S : AcyclicResolution (C := C)) (R : AcyclicResolution (C := D))
    (φ : AcyclicResolution.Hom (S.map G) R) (n : ℕ) :
    (AcyclicResolutionH1.extZeroMap G η (S.trunc n) ≫ (truncHom G S R φ n).extZeroMap P) ≫
        (R.evaluatedLocalIso P n).hom =
      (S.evaluatedLocalIso V n).hom ≫
        (HomologicalComplex.shortComplexFunctor' AddCommGrpCat (ComplexShape.up ℕ)
          n (n + 1) ((n + 1) + 1)).map (crossEvaluatedMap G η S R φ) := by
  ext <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- Cross naturality of the all-positive-degree acyclic-resolution comparison. -/
theorem crossExtIsoHomology_naturality (S : AcyclicResolution (C := C))
    (R : AcyclicResolution (C := D)) (φ : AcyclicResolution.Hom (S.map G) R)
    (hS : S.IsAcyclicFor V) (hR : R.IsAcyclicFor P) (n : ℕ) :
    crossHom G η S R φ 0 (n + 1) ≫ (R.extIsoHomology P hR n).hom =
      (S.extIsoHomology V hS n).hom ≫
        HomologicalComplex.homologyMap (crossEvaluatedMap G η S R φ) (n + 1) := by
  let m := AcyclicResolutionH1.extZeroMap G η (S.trunc n) ≫ (truncHom G S R φ n).extZeroMap P
  let E := crossEvaluatedMap G η S R φ
  have h₁ := crossLocalExtIso_naturality G η S R φ hS hR n
  have h₂ : ShortComplex.homologyMap m ≫
        (ShortComplex.homologyMapIso (R.evaluatedLocalIso P n)).hom =
      (ShortComplex.homologyMapIso (S.evaluatedLocalIso V n)).hom ≫
        ShortComplex.homologyMap
          ((HomologicalComplex.shortComplexFunctor' AddCommGrpCat (ComplexShape.up ℕ)
            n (n + 1) ((n + 1) + 1)).map E) := by
    let H := ShortComplex.homologyFunctor AddCommGrpCat
    change H.map m ≫ H.map (R.evaluatedLocalIso P n).hom =
      H.map (S.evaluatedLocalIso V n).hom ≫ H.map _
    rw [← H.map_comp, ← H.map_comp, crossWindow]
  have h₃ : ShortComplex.homologyMap
        ((HomologicalComplex.shortComplexFunctor' AddCommGrpCat (ComplexShape.up ℕ)
          n (n + 1) ((n + 1) + 1)).map E) ≫
        ((R.evaluatedComplex P).homologyIsoSc' n (n + 1) ((n + 1) + 1)
          (by simp) (by simp)).inv =
      ((S.evaluatedComplex V).homologyIsoSc' n (n + 1) ((n + 1) + 1) (by simp) (by simp)).inv ≫
        HomologicalComplex.homologyMap E (n + 1) := by
    have hh := HomologicalComplex.homologyIsoSc'_hom_naturality E n (n + 1) ((n + 1) + 1)
      (by simp) (by simp)
    rw [Iso.comp_inv_eq, Category.assoc, hh, Iso.inv_hom_id_assoc]
  change crossHom G η S R φ 0 (n + 1) ≫ ((R.localExtIso P hR n).hom ≫
      (ShortComplex.homologyMapIso (R.evaluatedLocalIso P n)).hom ≫
      ((R.evaluatedComplex P).homologyIsoSc' n (n + 1) ((n + 1) + 1) (by simp) (by simp)).inv) =
    ((S.localExtIso V hS n).hom ≫ (ShortComplex.homologyMapIso (S.evaluatedLocalIso V n)).hom ≫
      ((S.evaluatedComplex V).homologyIsoSc' n (n + 1) ((n + 1) + 1)
        (by simp) (by simp)).inv) ≫ HomologicalComplex.homologyMap E (n + 1)
  rw [← Category.assoc, h₁, Category.assoc, reassoc_of% h₂, h₃]
  simp only [Category.assoc]

omit [HasExt.{w} D] in
set_option backward.isDefEq.respectTransparency false in
/-- A map of indexed resolutions into the resolution of an exact augmented complex is determined
by a chain map and its augmentation: the maps of cycle objects are the induced kernel lifts. -/
def homToExactAugmented (S : AcyclicResolution (C := D))
    (E : ExactAugmentedCochainComplex (C := D)) (x : ∀ n, S.X n ⟶ E.complex.X n)
    (z₀ : S.Z 0 ⟶ E.F) (hx : ∀ n, x n ≫ E.complex.d n (n + 1) = S.d n ≫ x (n + 1))
    (h₀ : z₀ ≫ E.ι = S.i 0 ≫ x 0) : AcyclicResolution.Hom S E.toAcyclicResolution where
  z n := match n with
    | 0 => z₀
    | n + 1 => kernel.lift (E.complex.d (n + 1) (n + 2)) (S.i (n + 1) ≫ x (n + 1)) (by
        rw [Category.assoc, hx (n + 1), ← Category.assoc, S.i_d, Limits.zero_comp])
  x := x
  comm_i n := match n with
    | 0 => h₀
    | n + 1 => kernel.lift_ι _ _ _
  comm_p n := by
    have := E.mono_i (n + 1)
    apply (cancel_mono (E.i (n + 1))).mp
    change (x n ≫ E.p n) ≫ E.i (n + 1) = (S.p n ≫ kernel.lift _ _ _) ≫ kernel.ι _
    rw [Category.assoc, E.p_i, hx n, Category.assoc, kernel.lift_ι, AcyclicResolution.d,
      Category.assoc]

end CrossNaturality

section ConstantComparison

/-- Global sections over the whole space. -/
abbrev globalSections (X : TopCat.{u}) : TopCat.Sheaf AddCommGrpCat.{u} X ⥤ AddCommGrpCat.{u} :=
  (sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (op ⊤)

/-- The constant-sheaf functor `B ↦ B_X`. -/
abbrev constantFunctor (X : TopCat.{u}) : AddCommGrpCat.{u} ⥤ TopCat.Sheaf AddCommGrpCat.{u} X :=
  constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}

/-- The constant sheaf functor is left adjoint to global sections. -/
abbrev constantAdjunction (X : TopCat.{u}) : constantFunctor X ⊣ globalSections X :=
  constantSheafAdj (Opens.grothendieckTopology X) AddCommGrpCat.{u} isTerminalTop

variable {X Y : TopCat.{u}} (f : X ⟶ Y)

/-- The composite `B ↦ f⁻¹(B_Y)` is left adjoint to global sections on `X`, since global
sections of `f_*G` are the global sections of `G`. -/
def constantInverseImageAdjunction : constantFunctor Y ⋙ inverseImage f ⊣ globalSections X :=
  (constantAdjunction Y).comp (inverseImageAdjunction f)

/-- The canonical identification `B_X ≅ f⁻¹(B_Y)`, natural in the coefficient group: both
functors are left adjoint to global sections on `X`. -/
def constantInverseImageIso : constantFunctor X ≅ constantFunctor Y ⋙ inverseImage f :=
  (constantAdjunction X).leftAdjointUniq (constantInverseImageAdjunction f)

/-- Morphisms out of a constant sheaf are determined by their value on global sections. -/
theorem constant_hom_ext {X : TopCat.{u}} {B : AddCommGrpCat.{u}} {G : TopCat.Sheaf AddCommGrpCat.{u} X}
    (φ ψ : (constantFunctor X).obj B ⟶ G)
    (h : (constantAdjunction X).unit.app B ≫ (globalSections X).map φ =
      (constantAdjunction X).unit.app B ≫ (globalSections X).map ψ) : φ = ψ := by
  apply ((constantAdjunction X).homEquiv B G).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  exact h

/-- The defining property of `B_X ≅ f⁻¹(B_Y)` on global sections: it is the unit of `f⁻¹ ⊣ f_*`
on the constant sheaf `B_Y`. -/
theorem unit_constantInverseImageIso_hom (B : AddCommGrpCat.{u}) :
    (constantAdjunction X).unit.app B ≫
        (globalSections X).map ((constantInverseImageIso f).hom.app B) =
      (constantAdjunction Y).unit.app B ≫
        (globalSections Y).map ((inverseImageAdjunction f).unit.app ((constantFunctor Y).obj B)) := by
  rw [constantInverseImageIso, Adjunction.unit_leftAdjointUniq_hom_app]
  exact Adjunction.comp_unit_app _ _ B

end ConstantComparison

/-- The contravariant map `f^* : Hʳ(Y; A) → Hʳ(X; A)` of constant-sheaf cohomology along an
arbitrary continuous map: apply the exact inverse-image functor to an Ext class and identify
`f⁻¹ℤ_Y ≅ ℤ_X` and `f⁻¹A_Y ≅ A_X`. -/
def pullback {X Y : TopCat.{u}} (f : X ⟶ Y) (A : AddCommGrpCat.{u}) (r : ℕ) :
    constantCohomology Y A r ⟶ constantCohomology X A r :=
  AddCommGrpCat.ofHom
    (((Ext.mk₀ ((constantInverseImageIso f).inv.app A)).postcomp
        ((constantFunctor X).obj (AddCommGrpCat.of (ULift ℤ))) (add_zero r)).comp
      (Ext.ExactFunctorComparison.map (inverseImage f)
        ((constantInverseImageIso f).hom.app (AddCommGrpCat.of (ULift ℤ)))
        (TopCat.ConstantSheaf.sheaf Y A) r))

/-- The defining formula of `f^*` on an Ext class. -/
theorem pullback_apply {X Y : TopCat.{u}} (f : X ⟶ Y) (A : AddCommGrpCat.{u}) (r : ℕ)
    (e : constantCohomology Y A r) :
    pullback f A r e =
      (Ext.ExactFunctorComparison.map (inverseImage f)
        ((constantInverseImageIso f).hom.app (AddCommGrpCat.of (ULift ℤ)))
        (TopCat.ConstantSheaf.sheaf Y A) r e).comp
        (Ext.mk₀ ((constantInverseImageIso f).inv.app A)) (add_zero r) := rfl

section Composition

variable {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- Inverse image along a composite is the composite of inverse images: both are left adjoint
to `(f ≫ g)_* = g_* ∘ f_*`. -/
def inverseImageCompIso : inverseImage g ⋙ inverseImage f ≅ inverseImage (f ≫ g) :=
  ((inverseImageAdjunction g).comp (inverseImageAdjunction f)).leftAdjointUniq
    (inverseImageAdjunction (f ≫ g) :
      inverseImage (f ≫ g) ⊣
        TopCat.Sheaf.pushforward AddCommGrpCat.{u} f ⋙ TopCat.Sheaf.pushforward AddCommGrpCat.{u} g)

/-- The composite identification of inverse images is compatible with the units. -/
theorem unit_inverseImageCompIso_hom (K : TopCat.Sheaf AddCommGrpCat.{u} Z) :
    (inverseImageAdjunction g).unit.app K ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat.{u} g).map
          ((inverseImageAdjunction f).unit.app ((inverseImage g).obj K)) ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat.{u} (f ≫ g)).map
          ((inverseImageCompIso f g).hom.app K) =
      (inverseImageAdjunction (f ≫ g)).unit.app K := by
  have h := Adjunction.unit_leftAdjointUniq_hom_app
    ((inverseImageAdjunction g).comp (inverseImageAdjunction f))
    (inverseImageAdjunction (f ≫ g) :
      inverseImage (f ≫ g) ⊣
        TopCat.Sheaf.pushforward AddCommGrpCat.{u} f ⋙ TopCat.Sheaf.pushforward AddCommGrpCat.{u} g) K
  rw [Adjunction.comp_unit_app] at h
  refine Eq.trans ?_ h
  simp only [Category.assoc]
  rfl

/-- The constant-sheaf identifications are compatible with composition of maps. -/
@[reassoc]
theorem constantInverseImageIso_comp (B : AddCommGrpCat.{u}) :
    (constantInverseImageIso (f ≫ g)).hom.app B =
      (constantInverseImageIso f).hom.app B ≫
        (inverseImage f).map ((constantInverseImageIso g).hom.app B) ≫
          (inverseImageCompIso f g).hom.app ((constantFunctor Z).obj B) := by
  apply constant_hom_ext
  have h1 : (globalSections Y).map ((inverseImageAdjunction f).unit.app ((constantFunctor Y).obj B)) ≫
      (globalSections X).map ((inverseImage f).map ((constantInverseImageIso g).hom.app B)) =
      (globalSections Y).map ((constantInverseImageIso g).hom.app B) ≫
        (globalSections Y).map
          ((inverseImageAdjunction f).unit.app ((inverseImage g).obj ((constantFunctor Z).obj B))) := by
    change (globalSections Y).map _ ≫ (globalSections Y).map
        ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).map
          ((inverseImage f).map ((constantInverseImageIso g).hom.app B))) = _
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    exact ((inverseImageAdjunction f).unit.naturality _).symm
  calc ((constantAdjunction X).unit.app B ≫
        (globalSections X).map ((constantInverseImageIso (f ≫ g)).hom.app B) : (B ⟶ (globalSections X).obj ((inverseImage (f ≫ g)).obj ((constantFunctor Z).obj B))))
      = ((constantAdjunction Z).unit.app B ≫ (globalSections Z).map
          ((inverseImageAdjunction (f ≫ g)).unit.app ((constantFunctor Z).obj B)) : (B ⟶ (globalSections X).obj ((inverseImage (f ≫ g)).obj ((constantFunctor Z).obj B)))) :=
        unit_constantInverseImageIso_hom (f ≫ g) B
    _ = ((constantAdjunction Z).unit.app B ≫
          (globalSections Z).map ((inverseImageAdjunction g).unit.app ((constantFunctor Z).obj B)) ≫
          (globalSections Y).map ((inverseImageAdjunction f).unit.app
            ((inverseImage g).obj ((constantFunctor Z).obj B))) ≫
          (globalSections X).map ((inverseImageCompIso f g).hom.app ((constantFunctor Z).obj B)) : (B ⟶ (globalSections X).obj ((inverseImage (f ≫ g)).obj ((constantFunctor Z).obj B)))) := by
        rw [← unit_inverseImageCompIso_hom f g]
        simp only [Functor.map_comp]
        rfl
    _ = ((constantAdjunction Y).unit.app B ≫
          (globalSections Y).map ((constantInverseImageIso g).hom.app B) ≫
          (globalSections Y).map ((inverseImageAdjunction f).unit.app
            ((inverseImage g).obj ((constantFunctor Z).obj B))) ≫
          (globalSections X).map ((inverseImageCompIso f g).hom.app ((constantFunctor Z).obj B)) : (B ⟶ (globalSections X).obj ((inverseImage (f ≫ g)).obj ((constantFunctor Z).obj B)))) := by
        exact (comp_comp_eq (unit_constantInverseImageIso_hom g B) _).symm
    _ = ((constantAdjunction Y).unit.app B ≫
          (globalSections Y).map ((inverseImageAdjunction f).unit.app ((constantFunctor Y).obj B)) ≫
          (globalSections X).map ((inverseImage f).map ((constantInverseImageIso g).hom.app B)) ≫
          (globalSections X).map ((inverseImageCompIso f g).hom.app ((constantFunctor Z).obj B)) : (B ⟶ (globalSections X).obj ((inverseImage (f ≫ g)).obj ((constantFunctor Z).obj B)))) := by
        exact congrArg (fun k => (constantAdjunction Y).unit.app B ≫ k) (comp_comp_eq h1 _).symm
    _ = ((constantAdjunction X).unit.app B ≫
          (globalSections X).map ((constantInverseImageIso f).hom.app B) ≫
          (globalSections X).map ((inverseImage f).map ((constantInverseImageIso g).hom.app B)) ≫
          (globalSections X).map ((inverseImageCompIso f g).hom.app ((constantFunctor Z).obj B)) : (B ⟶ (globalSections X).obj ((inverseImage (f ≫ g)).obj ((constantFunctor Z).obj B)))) := by
        exact (comp_comp_eq (unit_constantInverseImageIso_hom f B) _).symm
    _ = _ := by simp only [Functor.map_comp]

/-- The inverse form of `constantInverseImageIso_comp` on coefficients. -/
theorem constantInverseImageIso_comp_inv (A : AddCommGrpCat.{u}) :
    (inverseImageCompIso f g).hom.app ((constantFunctor Z).obj A) ≫
        (constantInverseImageIso (f ≫ g)).inv.app A =
      (inverseImage f).map ((constantInverseImageIso g).inv.app A) ≫
        (constantInverseImageIso f).inv.app A := by
  rw [← Iso.app_inv, Iso.comp_inv_eq, Iso.app_hom, constantInverseImageIso_comp]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  rw [← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]

end Composition

section Identity

variable (X : TopCat.{u})

/-- Inverse image along the identity is the identity functor. -/
def inverseImageIdIso : inverseImage (𝟙 X) ≅ 𝟭 _ :=
  (inverseImageAdjunction (𝟙 X)).leftAdjointUniq
    (Adjunction.id : 𝟭 (TopCat.Sheaf AddCommGrpCat.{u} X) ⊣
      TopCat.Sheaf.pushforward AddCommGrpCat.{u} (𝟙 X))

/-- The constant-sheaf identification along the identity is inverse to `inverseImageIdIso`. -/
theorem constantInverseImageIso_id (B : AddCommGrpCat.{u}) :
    (constantInverseImageIso (𝟙 X)).hom.app B ≫
        (inverseImageIdIso X).hom.app ((constantFunctor X).obj B) = 𝟙 _ := by
  apply constant_hom_ext
  have h := Adjunction.unit_leftAdjointUniq_hom_app (inverseImageAdjunction (𝟙 X))
    (Adjunction.id : 𝟭 (TopCat.Sheaf AddCommGrpCat.{u} X) ⊣
      TopCat.Sheaf.pushforward AddCommGrpCat.{u} (𝟙 X)) ((constantFunctor X).obj B)
  rw [Functor.map_comp, ← Category.assoc, unit_constantInverseImageIso_hom]
  refine (Category.assoc _ _ _).trans
    (congrArg (fun k => (constantAdjunction X).unit.app B ≫ k) ?_)
  refine (Functor.map_comp (globalSections X) _ _).symm.trans ?_
  exact congrArg (globalSections X).map h

end Identity

/-- Contravariant functoriality: `(f ≫ g)^* = g^* ≫ f^*`. -/
theorem pullback_comp {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (A : AddCommGrpCat.{u}) (r : ℕ) : pullback (f ≫ g) A r = pullback g A r ≫ pullback f A r := by
  ext e
  change pullback (f ≫ g) A r e = pullback f A r (pullback g A r e)
  have hμ := (constantInverseImageIso_comp f g (AddCommGrpCat.of (ULift ℤ))).symm
  have hc := constantInverseImageIso_comp_inv f g A
  exact (comparison_comp_comparison (inverseImage g) (inverseImage f) (inverseImage (f ≫ g))
    (inverseImageCompIso f g) _ _ _ hμ _ _ _ hc e).symm

/-- The identity map induces the identity on cohomology. -/
theorem pullback_id (X : TopCat.{u}) (A : AddCommGrpCat.{u}) (r : ℕ) : pullback (𝟙 X) A r = 𝟙 _ := by
  ext e
  change pullback (𝟙 X) A r e = e
  have hinv : (constantInverseImageIso (𝟙 X)).inv.app A =
      (inverseImageIdIso X).hom.app ((constantFunctor X).obj A) := by
    rw [← Iso.app_inv]
    exact Iso.inv_ext (constantInverseImageIso_id X A)
  rw [pullback_apply, hinv]
  exact comparison_id (inverseImage (𝟙 X)) (inverseImageIdIso X) _
    (constantInverseImageIso_id X _) e

section Unit

variable {X Y : TopCat.{u}} (f : X ⟶ Y)

/-- The unit of the constant-sheaf adjunction is the constant global section. -/
theorem constantAdjunction_unit_app (X : TopCat.{u}) (A : AddCommGrpCat.{u}) :
    (constantAdjunction X).unit.app A = (TopCat.ConstantSheaf.unit X A).app (op ⊤) := by
  simp [constantAdjunction, constantSheafAdj, Adjunction.comp_unit_app]
  rfl

/-- The adjoint transpose of `f⁻¹A_Y ≅ A_X` is the canonical map `A_Y ⟶ f_*A_X`. -/
theorem unit_pushforward_constantInverseImageIso_inv (A : AddCommGrpCat.{u}) :
    (inverseImageAdjunction f).unit.app ((constantFunctor Y).obj A) ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).map ((constantInverseImageIso f).inv.app A) =
      TopCat.ConstantSheaf.pushforwardHom A f := by
  apply constant_hom_ext
  have h1 : ((constantAdjunction Y).unit.app A ≫ (globalSections Y).map
      ((inverseImageAdjunction f).unit.app ((constantFunctor Y).obj A) ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).map
          ((constantInverseImageIso f).inv.app A)) :
        A ⟶ (globalSections X).obj ((constantFunctor X).obj A)) =
      (constantAdjunction X).unit.app A := by
    calc ((constantAdjunction Y).unit.app A ≫ (globalSections Y).map
          ((inverseImageAdjunction f).unit.app ((constantFunctor Y).obj A) ≫
            (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).map
              ((constantInverseImageIso f).inv.app A)) :
            A ⟶ (globalSections X).obj ((constantFunctor X).obj A))
        = (constantAdjunction Y).unit.app A ≫ (globalSections Y).map
            ((inverseImageAdjunction f).unit.app ((constantFunctor Y).obj A)) ≫
            (globalSections X).map ((constantInverseImageIso f).inv.app A) := by
          rw [Functor.map_comp]
          rfl
      _ = (constantAdjunction X).unit.app A ≫
            (globalSections X).map ((constantInverseImageIso f).hom.app A) ≫
            (globalSections X).map ((constantInverseImageIso f).inv.app A) :=
          (comp_comp_eq (unit_constantInverseImageIso_hom f A) _).symm
      _ = (constantAdjunction X).unit.app A := by
          rw [← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
          exact Category.comp_id _
  have h2 : (constantAdjunction Y).unit.app A ≫
      (globalSections Y).map (TopCat.ConstantSheaf.pushforwardHom A f) =
      (constantAdjunction X).unit.app A := by
    rw [constantAdjunction_unit_app, constantAdjunction_unit_app]
    ext a
    exact TopCat.ConstantSheaf.pushforwardHom_app_unit A f ⊤ a
  exact h1.trans h2.symm

end Unit

section DegreeZero

variable (X : TopCat.{u}) (A : AddCommGrpCat.{u})

/-- A global section of the constant sheaf `A_X` as a locally constant function. -/
def globalValue (s : (TopCat.ConstantSheaf.sheaf X A).obj.obj (op ⊤)) : LocallyConstant X A where
  toFun x := TopCat.ConstantSheaf.sectionValue ⊤ s ⟨x, trivial⟩
  isLocallyConstant := (TopCat.ConstantSheaf.sectionValue_isLocallyConstant ⊤ s).comp_continuous
    (continuous_id.subtype_mk _)

/-- The value of a global section at a point. -/
theorem globalValue_apply (s : (TopCat.ConstantSheaf.sheaf X A).obj.obj (op ⊤)) (x : X) :
    globalValue X A s x = TopCat.ConstantSheaf.sectionValue ⊤ s ⟨x, trivial⟩ := rfl

/-- Values of global sections are additive. -/
theorem globalValue_add (s t : (TopCat.ConstantSheaf.sheaf X A).obj.obj (op ⊤)) :
    globalValue X A (s + t) = globalValue X A s + globalValue X A t := by
  ext x
  simp [globalValue_apply, TopCat.ConstantSheaf.sectionValue, map_add]

/-- A global section of `A_X` is determined by its values. -/
theorem globalValue_injective : Function.Injective (globalValue X A) := by
  intro s t h
  apply TopCat.Presheaf.section_ext (TopCat.ConstantSheaf.sheaf X A) ⊤ s t
  intro x hx
  exact (TopCat.ConstantSheaf.stalkEquiv X A x).injective (DFunLike.congr_fun h x)

private theorem germ_unit_eq {U : Opens X} {a b : A} (x : X) (hx : x ∈ U) (hab : a = b) :
    TopCat.Presheaf.germ (TopCat.ConstantSheaf.sheaf X A).obj U x hx
        ((TopCat.ConstantSheaf.unit X A).app (op U) a) =
      TopCat.Presheaf.germ (TopCat.ConstantSheaf.sheaf X A).obj U x hx
        ((TopCat.ConstantSheaf.unit X A).app (op U) b) := by
  rw [hab]

private theorem map_unit {U V : Opens X} (i : V ⟶ U) (a : A) :
    (TopCat.ConstantSheaf.sheaf X A).obj.map i.op ((TopCat.ConstantSheaf.unit X A).app (op U) a) =
      (TopCat.ConstantSheaf.unit X A).app (op V) a :=
  (ConcreteCategory.congr_hom ((TopCat.ConstantSheaf.unit X A).naturality i.op) a).symm

/-- Every locally constant function is the value function of a global section: the constant
sections on its fibres glue. -/
theorem globalValue_surjective : Function.Surjective (globalValue X A) := by
  intro c
  let U : X → Opens X := fun x => ⟨c ⁻¹' {c x}, c.isLocallyConstant.isOpen_fiber _⟩
  let sf : ∀ x : X, (TopCat.ConstantSheaf.sheaf X A).obj.obj (op (U x)) :=
    fun x => (TopCat.ConstantSheaf.unit X A).app (op (U x)) (c x)
  have hcompat : TopCat.Presheaf.IsCompatible (TopCat.ConstantSheaf.sheaf X A).obj U sf := by
    intro x y
    dsimp only [sf]
    rw [map_unit, map_unit]
    apply TopCat.Presheaf.section_ext (TopCat.ConstantSheaf.sheaf X A)
    intro z hz
    apply germ_unit_eq
    exact hz.1.symm.trans hz.2
  obtain ⟨s, hs, -⟩ := (TopCat.ConstantSheaf.sheaf X A).existsUnique_gluing' U ⊤
    (fun x => homOfLE le_top) (fun x _ => Opens.mem_iSup.mpr ⟨x, rfl⟩) sf hcompat
  refine ⟨s, ?_⟩
  ext x
  rw [globalValue_apply]
  have h := TopCat.ConstantSheaf.sectionValue_restrict (homOfLE (le_top : U x ≤ ⊤)) s
    ⟨x, (rfl : c x = c x)⟩
  rw [hs x] at h
  exact h.symm.trans (TopCat.ConstantSheaf.sectionValue_unit _ _ _)

/-- Global sections of `A_X` are the locally constant functions `X → A`. -/
def globalSectionsEquiv :
    (TopCat.ConstantSheaf.sheaf X A).obj.obj (op ⊤) ≃+ LocallyConstant X A :=
  AddEquiv.ofBijective (AddMonoidHom.mk' (globalValue X A) (globalValue_add X A))
    ⟨globalValue_injective X A, globalValue_surjective X A⟩

/-- `H⁰(X; A) ≅ LocallyConstant X A`: degree-zero cohomology of `A_X` is its group of global
sections, i.e. of locally constant functions. -/
def zeroSections : constantCohomology X A 0 ≃+ LocallyConstant X A :=
  (CategoryTheory.Sheaf.H.equiv₀ (TopCat.ConstantSheaf.sheaf X A)
    (show IsTerminal (⊤ : Opens X) from isTerminalTop)).trans (globalSectionsEquiv X A)

/-- Degree-zero cohomology classes are evaluated on the constant global section `1` of `ℤ_X`. -/
theorem equiv₀_mk₀ {F : TopCat.Sheaf AddCommGrpCat.{u} X}
    (ψ : (constantFunctor X).obj (AddCommGrpCat.of (ULift ℤ)) ⟶ F) :
    CategoryTheory.Sheaf.H.equiv₀ F (show IsTerminal (⊤ : Opens X) from isTerminalTop)
        (Ext.mk₀ (C := TopCat.Sheaf AddCommGrpCat.{u} X) ψ) =
      ((constantAdjunction X).unit.app (AddCommGrpCat.of (ULift ℤ)) ≫
        (globalSections X).map ψ) (ULift.up 1) := by
  have h : Ext.addEquiv₀ (C := TopCat.Sheaf AddCommGrpCat.{u} X) (Ext.mk₀ ψ : Ext.{u} _ _ 0) = ψ :=
    Ext.addEquiv₀.apply_symm_apply ψ
  exact congrArg (fun φ => ((constantAdjunction X).unit.app (AddCommGrpCat.of (ULift ℤ)) ≫
    (globalSections X).map φ) (ULift.up 1)) h

/-- Every section of a constant sheaf is constant near each point of its domain. -/
theorem exists_unit_restriction {U : Opens X} (s : (TopCat.ConstantSheaf.sheaf X A).obj.obj (op U))
    (x : X) (hx : x ∈ U) :
    ∃ (V : Opens X) (hVU : V ≤ U) (a : A), x ∈ V ∧
      (TopCat.ConstantSheaf.unit X A).app (op V) a =
        (TopCat.ConstantSheaf.sheaf X A).obj.map (homOfLE hVU).op s := by
  have hloc : TopCat.Presheaf.IsLocallySurjective (TopCat.ConstantSheaf.unit X A) := by
    change CategoryTheory.Presheaf.IsLocallySurjective
      (Opens.grothendieckTopology X)
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X)
        (TopCat.ConstantSheaf.presheaf X A))
    infer_instance
  obtain ⟨V, hVU, ⟨a, ha⟩, hxV⟩ :=
    (TopCat.Presheaf.isLocallySurjective_iff (TopCat.ConstantSheaf.unit X A)).mp hloc U s x hx
  exact ⟨V, hVU, a, hxV, ha⟩

end DegreeZero

/-- The canonical map `A_Y ⟶ f_*A_X` sends a section to its composite with `f`, pointwise. -/
theorem sectionValue_pushforwardHom {X Y : TopCat.{u}} (f : X ⟶ Y) (A : AddCommGrpCat.{u})
    (U : Opens Y) (s : (TopCat.ConstantSheaf.sheaf Y A).obj.obj (op U))
    (x : (Opens.map f).obj U) :
    TopCat.ConstantSheaf.sectionValue ((Opens.map f).obj U)
        ((TopCat.ConstantSheaf.pushforwardHom A f).hom.app (op U) s) x =
      TopCat.ConstantSheaf.sectionValue U s ⟨f x.1, x.2⟩ := by
  obtain ⟨V, hVU, a, hxV, ha⟩ := exists_unit_restriction Y A s (f x.1) x.2
  have hY : TopCat.ConstantSheaf.sectionValue U s ⟨f x.1, x.2⟩ = a := by
    rw [← TopCat.ConstantSheaf.sectionValue_unit V a ⟨f x.1, hxV⟩, ha,
      TopCat.ConstantSheaf.sectionValue_restrict]
  have hnat := ConcreteCategory.congr_hom
    ((TopCat.ConstantSheaf.pushforwardHom A f).hom.naturality (homOfLE hVU).op) s
  have hX : TopCat.ConstantSheaf.sectionValue ((Opens.map f).obj V)
      ((TopCat.ConstantSheaf.pushforwardHom A f).hom.app (op V)
        ((TopCat.ConstantSheaf.sheaf Y A).obj.map (homOfLE hVU).op s)) ⟨x.1, hxV⟩ = a := by
    rw [← ha, TopCat.ConstantSheaf.pushforwardHom_app_unit, TopCat.ConstantSheaf.sectionValue_unit]
  rw [hY, ← hX]
  change _ = TopCat.ConstantSheaf.sectionValue ((Opens.map f).obj V)
    ((CategoryTheory.ConcreteCategory.hom
      ((TopCat.ConstantSheaf.sheaf Y A).obj.map (homOfLE hVU).op ≫
        (TopCat.ConstantSheaf.pushforwardHom A f).hom.app (op V))) s) ⟨x.1, hxV⟩
  rw [hnat]
  exact (TopCat.ConstantSheaf.sectionValue_restrict ((Opens.map f).map (homOfLE hVU)) _
    ⟨x.1, hxV⟩).symm


/-- In degree zero, `f^*` is the image of a sheaf morphism under inverse image. -/
theorem pullback_mk₀ {X Y : TopCat.{u}} (f : X ⟶ Y) (A : AddCommGrpCat.{u})
    (φ : (constantFunctor Y).obj (AddCommGrpCat.of (ULift ℤ)) ⟶ (constantFunctor Y).obj A) :
    pullback f A 0 (Ext.mk₀ (C := TopCat.Sheaf AddCommGrpCat.{u} Y) φ) =
      Ext.mk₀ (C := TopCat.Sheaf AddCommGrpCat.{u} X)
        ((constantInverseImageIso f).hom.app (AddCommGrpCat.of (ULift ℤ)) ≫
          (inverseImage f).map φ ≫ (constantInverseImageIso f).inv.app A) := by
  have h1 := Ext.ExactFunctorComparison.map_mk₀ (inverseImage f)
    ((constantInverseImageIso f).hom.app (AddCommGrpCat.of (ULift ℤ))) φ
  have h2 := Ext.mk₀_comp_mk₀
    ((constantInverseImageIso f).hom.app (AddCommGrpCat.of (ULift ℤ)) ≫ (inverseImage f).map φ)
    ((constantInverseImageIso f).inv.app A)
  exact (congrArg (fun e => e.comp (Ext.mk₀ ((constantInverseImageIso f).inv.app A)) (add_zero 0))
    h1).trans (h2.trans (congrArg Ext.mk₀ (Category.assoc _ _ _)))

/-- On global sections, the inverse image of a morphism of constant sheaves is the morphism
followed by the canonical map `A_Y ⟶ f_*A_X`. -/
theorem globalSections_inverseImage_map {X Y : TopCat.{u}} (f : X ⟶ Y) (B A : AddCommGrpCat.{u})
    (φ : (constantFunctor Y).obj B ⟶ (constantFunctor Y).obj A) :
    ((constantAdjunction X).unit.app B ≫ (globalSections X).map
        ((constantInverseImageIso f).hom.app B ≫ (inverseImage f).map φ ≫
          (constantInverseImageIso f).inv.app A) :
        B ⟶ (globalSections X).obj ((constantFunctor X).obj A)) =
      (constantAdjunction Y).unit.app B ≫ (globalSections Y).map φ ≫
        (globalSections Y).map (TopCat.ConstantSheaf.pushforwardHom A f) := by
  have hnat : (globalSections Y).map
      ((inverseImageAdjunction f).unit.app ((constantFunctor Y).obj B)) ≫
      (globalSections X).map ((inverseImage f).map φ) =
      (globalSections Y).map φ ≫ (globalSections Y).map
        ((inverseImageAdjunction f).unit.app ((constantFunctor Y).obj A)) := by
    change (globalSections Y).map _ ≫ (globalSections Y).map
        ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).map ((inverseImage f).map φ)) = _
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    exact ((inverseImageAdjunction f).unit.naturality _).symm
  have hpf : (globalSections Y).map
      ((inverseImageAdjunction f).unit.app ((constantFunctor Y).obj A)) ≫
      (globalSections X).map ((constantInverseImageIso f).inv.app A) =
      (globalSections Y).map (TopCat.ConstantSheaf.pushforwardHom A f) := by
    rw [← unit_pushforward_constantInverseImageIso_inv f A, Functor.map_comp]
    rfl
  calc ((constantAdjunction X).unit.app B ≫ (globalSections X).map
        ((constantInverseImageIso f).hom.app B ≫ (inverseImage f).map φ ≫
          (constantInverseImageIso f).inv.app A) :
        B ⟶ (globalSections X).obj ((constantFunctor X).obj A))
      = ((constantAdjunction X).unit.app B ≫
          (globalSections X).map ((constantInverseImageIso f).hom.app B) ≫
          (globalSections X).map ((inverseImage f).map φ) ≫
          (globalSections X).map ((constantInverseImageIso f).inv.app A) : (B ⟶ (globalSections X).obj ((constantFunctor X).obj A))) := by
        simp only [Functor.map_comp]
    _ = ((constantAdjunction Y).unit.app B ≫ (globalSections Y).map
          ((inverseImageAdjunction f).unit.app ((constantFunctor Y).obj B)) ≫
          (globalSections X).map ((inverseImage f).map φ) ≫
          (globalSections X).map ((constantInverseImageIso f).inv.app A) : (B ⟶ (globalSections X).obj ((constantFunctor X).obj A))) :=
        comp_comp_eq (unit_constantInverseImageIso_hom f B) _
    _ = ((constantAdjunction Y).unit.app B ≫ (globalSections Y).map φ ≫
          (globalSections Y).map
            ((inverseImageAdjunction f).unit.app ((constantFunctor Y).obj A)) ≫
          (globalSections X).map ((constantInverseImageIso f).inv.app A) : (B ⟶ (globalSections X).obj ((constantFunctor X).obj A))) :=
        congrArg (fun k => (constantAdjunction Y).unit.app B ≫ k) (comp_comp_eq hnat _)
    _ = ((constantAdjunction Y).unit.app B ≫ (globalSections Y).map φ ≫
          (globalSections Y).map (TopCat.ConstantSheaf.pushforwardHom A f) : (B ⟶ (globalSections X).obj ((constantFunctor X).obj A))) := by
        rw [hpf]

/-- In degree zero, `f^*` is composition of locally constant functions with `f`. -/
theorem pullback_zero {X Y : TopCat.{u}} (f : X ⟶ Y) (A : AddCommGrpCat.{u})
    (s : constantCohomology Y A 0) :
    zeroSections X A (pullback f A 0 s) = LocallyConstant.comap f.hom (zeroSections Y A s) := by
  obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective (C := TopCat.Sheaf AddCommGrpCat.{u} Y) _ _).2 s
  ext x
  change globalValue X A (CategoryTheory.Sheaf.H.equiv₀ _ _
      (pullback f A 0 (Ext.mk₀ (C := TopCat.Sheaf AddCommGrpCat.{u} Y) φ))) x =
    globalValue Y A (CategoryTheory.Sheaf.H.equiv₀ _ _
      (Ext.mk₀ (C := TopCat.Sheaf AddCommGrpCat.{u} Y) φ)) (f x)
  rw [pullback_mk₀, equiv₀_mk₀, equiv₀_mk₀]
  refine (congrArg (fun k : AddCommGrpCat.of (ULift ℤ) ⟶
      (globalSections X).obj ((constantFunctor X).obj A) => globalValue X A (k (ULift.up 1)) x)
    (globalSections_inverseImage_map f _ A φ)).trans ?_
  exact sectionValue_pushforwardHom f A ⊤ _ ⟨x, trivial⟩

/-- Pulling back the Ext comparison along `g` (with constant coefficients) along a further map
`h` is the Ext comparison along `h ≫ g`. -/
theorem pullback_comparison {S T X : TopCat.{u}} (h : S ⟶ T) (g : T ⟶ X) (A : AddCommGrpCat.{u})
    {P : TopCat.Sheaf AddCommGrpCat.{u} X}
    (η : TopCat.ConstantSheaf.integralSheaf T ⟶ (inverseImage g).obj P) {n : ℕ}
    (α : Ext.{u} P (TopCat.ConstantSheaf.sheaf X A) n) :
    pullback h A n ((Ext.ExactFunctorComparison.map (inverseImage g) η
        (TopCat.ConstantSheaf.sheaf X A) n α).comp
          (Ext.mk₀ ((constantInverseImageIso g).inv.app A)) (add_zero n)) =
      (Ext.ExactFunctorComparison.map (inverseImage (h ≫ g))
        ((constantInverseImageIso h).hom.app (AddCommGrpCat.of (ULift ℤ)) ≫
          (inverseImage h).map η ≫ (inverseImageCompIso h g).hom.app P)
        (TopCat.ConstantSheaf.sheaf X A) n α).comp
          (Ext.mk₀ ((constantInverseImageIso (h ≫ g)).inv.app A)) (add_zero n) :=
  comparison_comp_comparison (inverseImage g) (inverseImage h) (inverseImage (h ≫ g))
    (inverseImageCompIso h g) η _ _ rfl _ _ _ (constantInverseImageIso_comp_inv h g A) α

section OpenRestriction

open TopCat.Sheaf.OpenRestriction

variable {X : TopCat.{u}} (V : Opens X)

/-- Restriction of presheaves to an open subspace is left adjoint to pushforward along its
inclusion, by precomposition with the adjunction `openImage ⊣ Opens.map` on opens. -/
def presheafRestrictionAdjunction :
    (Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj (openImage V).op ⊣
      (Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj (Opens.map (inclusion V)).op :=
  Adjunction.whiskerLeft _ (inclusion_isOpenEmbedding V).isOpenMap.adjunction.op

/-- Restriction of sheaves to an open subspace is left adjoint to pushforward along its
inclusion. -/
def restrictionAdjunction :
    restriction V ⊣ TopCat.Sheaf.pushforward AddCommGrpCat.{u} (inclusion V) :=
  (presheafRestrictionAdjunction V).restrictFullyFaithful
    (fullyFaithfulSheafToPresheaf _ _) (fullyFaithfulSheafToPresheaf _ _)
    (Iso.refl _) (Iso.refl _)

/-- The inverse image along the inclusion of an open subspace is restriction to it. -/
def inverseImageRestrictionIso : inverseImage (inclusion V) ≅ restriction V :=
  (inverseImageAdjunction (inclusion V)).leftAdjointUniq (restrictionAdjunction V)

/-- The identification `j⁻¹ ≅ (-)|_V` is compatible with the units. -/
theorem unit_inverseImageRestrictionIso_hom (G : TopCat.Sheaf AddCommGrpCat.{u} X) :
    (inverseImageAdjunction (inclusion V)).unit.app G ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat.{u} (inclusion V)).map
          ((inverseImageRestrictionIso V).hom.app G) =
      (restrictionAdjunction V).unit.app G :=
  Adjunction.unit_leftAdjointUniq_hom_app _ _ G

end OpenRestriction

section UnitSection

open TopCat.Sheaf.OpenRestriction

/-- Morphisms out of `ℤ_X` are represented by the image of the generator in global sections. -/
theorem integralHomGlobalEquiv_eq {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (h : TopCat.ConstantSheaf.integralSheaf X ⟶ F) :
    TopCat.ConstantSheaf.integralHomGlobalEquiv X F h =
      ((constantAdjunction X).unit.app (AddCommGrpCat.of (ULift ℤ)) ≫
        (globalSections X).map h) (ULift.up 1) := rfl

variable {T X : TopCat.{u}} (g : T ⟶ X)

/-- If `g` maps into `W`, the preimage of `W` is the whole space. -/
theorem top_le_map (W : Opens X) (hW : ∀ t, g t ∈ W) : (⊤ : Opens T) ≤ (Opens.map g).obj W :=
  fun t _ => hW t

/-- The unit of `g⁻¹ ⊣ g_*` on a section over an open `W` containing the image of `g`, as a
global section of the inverse image. -/
def unitSection (W : Opens X) (hW : ∀ t, g t ∈ W) (M : TopCat.Sheaf AddCommGrpCat.{u} X) :
    M.obj.obj (op W) ⟶ (globalSections T).obj ((inverseImage g).obj M) :=
  ((inverseImageAdjunction g).unit.app M).hom.app (op W) ≫
    ((inverseImage g).obj M).obj.map (homOfLE (top_le_map g W hW)).op

/-- Unit sections are natural in the sheaf. -/
@[reassoc]
theorem unitSection_naturality (W : Opens X) (hW : ∀ t, g t ∈ W)
    {M N : TopCat.Sheaf AddCommGrpCat.{u} X} (h : M ⟶ N) :
    unitSection g W hW M ≫ (globalSections T).map ((inverseImage g).map h) =
      h.hom.app (op W) ≫ unitSection g W hW N := by
  have hu : ((inverseImageAdjunction g).unit.app M).hom.app (op W) ≫
      ((inverseImage g).map h).hom.app (op ((Opens.map g).obj W)) =
      h.hom.app (op W) ≫ ((inverseImageAdjunction g).unit.app N).hom.app (op W) :=
    (congrArg (fun k => k.hom.app (op W)) ((inverseImageAdjunction g).unit.naturality h)).symm
  have hn := ((inverseImage g).map h).hom.naturality (homOfLE (top_le_map g W hW)).op
  dsimp only [unitSection]
  calc (((inverseImageAdjunction g).unit.app M).hom.app (op W) ≫
        ((inverseImage g).obj M).obj.map (homOfLE (top_le_map g W hW)).op) ≫
        (globalSections T).map ((inverseImage g).map h)
      = ((inverseImageAdjunction g).unit.app M).hom.app (op W) ≫
        ((inverseImage g).map h).hom.app (op ((Opens.map g).obj W)) ≫
        ((inverseImage g).obj N).obj.map (homOfLE (top_le_map g W hW)).op :=
        (Category.assoc _ _ _).trans (congrArg (fun k => _ ≫ k) hn)
    _ = _ := comp_comp_eq hu _

/-- Unit sections are compatible with restriction to a smaller open containing the image. -/
@[reassoc]
theorem unitSection_restrict {W W' : Opens X} (hle : W' ≤ W) (hW : ∀ t, g t ∈ W)
    (hW' : ∀ t, g t ∈ W') (M : TopCat.Sheaf AddCommGrpCat.{u} X) :
    M.obj.map (homOfLE hle).op ≫ unitSection g W' hW' M = unitSection g W hW M := by
  have hn := ((inverseImageAdjunction g).unit.app M).hom.naturality (homOfLE hle).op
  dsimp only [unitSection]
  calc M.obj.map (homOfLE hle).op ≫ ((inverseImageAdjunction g).unit.app M).hom.app (op W') ≫
        ((inverseImage g).obj M).obj.map (homOfLE (top_le_map g W' hW')).op
      = (((inverseImageAdjunction g).unit.app M).hom.app (op W) ≫
          ((inverseImage g).obj M).obj.map ((Opens.map g).map (homOfLE hle)).op) ≫
        ((inverseImage g).obj M).obj.map (homOfLE (top_le_map g W' hW')).op :=
        (Category.assoc _ _ _).symm.trans (congrArg (fun k => k ≫ _) hn)
    _ = ((inverseImageAdjunction g).unit.app M).hom.app (op W) ≫
          ((inverseImage g).obj M).obj.map (homOfLE (top_le_map g W hW)).op :=
        (Category.assoc _ _ _).trans (congrArg (fun k => _ ≫ k)
          ((CategoryTheory.Functor.map_comp _ _ _).symm.trans (congrArg _ (Subsingleton.elim _ _))))

/-- Over the whole space, unit sections are the global sections of the unit. -/
theorem unitSection_top (M : TopCat.Sheaf AddCommGrpCat.{u} X) :
    unitSection g ⊤ (fun _ => trivial) M =
      (globalSections X).map ((inverseImageAdjunction g).unit.app M) := by
  dsimp only [unitSection]
  have h1 : (homOfLE (top_le_map g ⊤ fun _ => trivial)).op = 𝟙 (op (⊤ : Opens T)) :=
    Subsingleton.elim _ _
  rw [h1]
  exact (congrArg (fun k => _ ≫ k) (((inverseImage g).obj M).obj.map_id _)).trans
    (Category.comp_id _)

/-- Unit sections compose along composite maps. -/
theorem unitSection_comp {S : TopCat.{u}} (h : S ⟶ T) (W : Opens X) (hW : ∀ t, g t ∈ W)
    (M : TopCat.Sheaf AddCommGrpCat.{u} X) :
    unitSection g W hW M ≫ unitSection h ⊤ (fun _ => trivial) ((inverseImage g).obj M) ≫
        (globalSections S).map ((inverseImageCompIso h g).hom.app M) =
      unitSection (h ≫ g) W (fun s => hW (h s)) M := by
  have hcomp := congrArg (fun k => k.hom.app (op W)) (unit_inverseImageCompIso_hom h g M)
  have hn₁ := ((inverseImageAdjunction h).unit.app ((inverseImage g).obj M)).hom.naturality
    (homOfLE (top_le_map g W hW)).op
  have hn₂ := ((inverseImageCompIso h g).hom.app M).hom.naturality
    (homOfLE (top_le_map h ⊤ fun _ => trivial) ≫ (Opens.map h).map (homOfLE (top_le_map g W hW))).op
  dsimp only [unitSection]
  exact chain_eq _ _ _ _ _ _ _ _ _ _ _ _ hn₁
    ((((inverseImage h).obj ((inverseImage g).obj M)).obj.map_comp
      ((Opens.map h).map (homOfLE (top_le_map g W hW))).op
      (homOfLE (top_le_map h ⊤ fun _ => trivial)).op).symm) hn₂ hcomp
    (congrArg _ (Subsingleton.elim _ _))

end UnitSection


section Representing

/-- The inclusion of an open subspace lands in it. -/
theorem inclusion_mem {X : TopCat.{u}} (V : Opens X) :
    ∀ t, TopCat.Sheaf.OpenRestriction.inclusion V t ∈ V := fun x => x.2

open TopCat.Sheaf.OpenRestriction

variable {T X : TopCat.{u}} (g : T ⟶ X)

/-- The tautological section of the free sheaf on `V` over `V`. -/
def tautSection (V : Opens X) : (freeOpen V).obj.obj (op V) :=
  freeHomEquiv V (freeOpen V) (𝟙 _)

/-- For a map `g` into an open `V`, the canonical morphism `ℤ_T ⟶ g⁻¹(ℤ_V^X)` from the constant
sheaf to the inverse image of the free sheaf on `V`: its global section is the unit image of the
tautological section. -/
def inverseImageUnit (V : Opens X) (hV : ∀ t, g t ∈ V) :
    TopCat.ConstantSheaf.integralSheaf T ⟶ (inverseImage g).obj (freeOpen V) :=
  (TopCat.ConstantSheaf.integralHomGlobalEquiv T _).symm
    (unitSection g V hV (freeOpen V) (tautSection V))

/-- The section represented by `inverseImageUnit` followed by the inverse image of a map out of the
free sheaf. -/
theorem integralHomGlobalEquiv_inverseImageUnit_comp (V : Opens X) (hV : ∀ t, g t ∈ V)
    {G : TopCat.Sheaf AddCommGrpCat.{u} X} (h : freeOpen V ⟶ G) :
    TopCat.ConstantSheaf.integralHomGlobalEquiv T _ (inverseImageUnit g V hV ≫ (inverseImage g).map h) =
      unitSection g V hV G (freeHomEquiv V G h) := by
  rw [TopCat.ConstantSheaf.integralHomGlobalEquiv_naturality, inverseImageUnit,
    AddEquiv.apply_symm_apply]
  have hn := ConcreteCategory.congr_hom (unitSection_naturality g V hV h) (tautSection V)
  refine hn.trans (congrArg (unitSection g V hV G) ?_)
  exact ((freeHomEquiv_naturality V (𝟙 _) h).symm.trans
    (congrArg (freeHomEquiv V G) (Category.id_comp h)))

/-- On global sections, `B_T ≅ g⁻¹B_X` followed by the inverse image of a morphism out of `B_X`
is the morphism followed by the unit of `g⁻¹ ⊣ g_*`. -/
theorem unit_constantInverseImageIso_comp_map (B : AddCommGrpCat.{u})
    {M : TopCat.Sheaf AddCommGrpCat.{u} X} (φ : (constantFunctor X).obj B ⟶ M) :
    ((constantAdjunction T).unit.app B ≫ (globalSections T).map
        ((constantInverseImageIso g).hom.app B ≫ (inverseImage g).map φ) :
        B ⟶ (globalSections T).obj ((inverseImage g).obj M)) =
      (constantAdjunction X).unit.app B ≫ (globalSections X).map φ ≫
        (globalSections X).map ((inverseImageAdjunction g).unit.app M) := by
  have hnat : (globalSections X).map
      ((inverseImageAdjunction g).unit.app ((constantFunctor X).obj B)) ≫
      (globalSections T).map ((inverseImage g).map φ) =
      (globalSections X).map φ ≫ (globalSections X).map
        ((inverseImageAdjunction g).unit.app M) := by
    change (globalSections X).map _ ≫ (globalSections X).map
        ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} g).map ((inverseImage g).map φ)) = _
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    exact ((inverseImageAdjunction g).unit.naturality _).symm
  calc ((constantAdjunction T).unit.app B ≫ (globalSections T).map
        ((constantInverseImageIso g).hom.app B ≫ (inverseImage g).map φ) :
        B ⟶ (globalSections T).obj ((inverseImage g).obj M))
      = ((constantAdjunction T).unit.app B ≫
          (globalSections T).map ((constantInverseImageIso g).hom.app B) ≫
          (globalSections T).map ((inverseImage g).map φ) :
          B ⟶ (globalSections T).obj ((inverseImage g).obj M)) := by
        rw [Functor.map_comp]
    _ = ((constantAdjunction X).unit.app B ≫ (globalSections X).map
          ((inverseImageAdjunction g).unit.app ((constantFunctor X).obj B)) ≫
          (globalSections T).map ((inverseImage g).map φ) :
          B ⟶ (globalSections T).obj ((inverseImage g).obj M)) :=
        comp_comp_eq (unit_constantInverseImageIso_hom g B) _
    _ = _ := congrArg (fun k => (constantAdjunction X).unit.app B ≫ k) hnat

/-- The section represented by `ℤ_T ≅ g⁻¹ℤ_X` followed by the inverse image of a morphism out of
`ℤ_X` is the unit image of the represented section. -/
theorem integralHomGlobalEquiv_constantInverseImageIso_comp {M : TopCat.Sheaf AddCommGrpCat.{u} X}
    (φ : TopCat.ConstantSheaf.integralSheaf X ⟶ M) :
    TopCat.ConstantSheaf.integralHomGlobalEquiv T _
        ((constantInverseImageIso g).hom.app (AddCommGrpCat.of (ULift ℤ)) ≫ (inverseImage g).map φ) =
      unitSection g ⊤ (fun _ => trivial) M (TopCat.ConstantSheaf.integralHomGlobalEquiv X M φ) := by
  have h := ConcreteCategory.congr_hom
    (unit_constantInverseImageIso_comp_map g (AddCommGrpCat.of (ULift ℤ)) φ) (ULift.up 1)
  rw [integralHomGlobalEquiv_eq, h, unitSection_top, integralHomGlobalEquiv_eq]
  rfl

/-- Composition law for the units into inverse images of free sheaves. -/
theorem inverseImageUnit_comp {S : TopCat.{u}} (h : S ⟶ T) (V : Opens X) (hV : ∀ t, g t ∈ V) :
    inverseImageUnit (h ≫ g) V (fun s => hV (h s)) =
      (constantInverseImageIso h).hom.app (AddCommGrpCat.of (ULift ℤ)) ≫
        (inverseImage h).map (inverseImageUnit g V hV) ≫
          (inverseImageCompIso h g).hom.app (freeOpen V) := by
  apply (TopCat.ConstantSheaf.integralHomGlobalEquiv S _).injective
  rw [inverseImageUnit, AddEquiv.apply_symm_apply, ← Category.assoc,
    TopCat.ConstantSheaf.integralHomGlobalEquiv_naturality,
    integralHomGlobalEquiv_constantInverseImageIso_comp, inverseImageUnit,
    AddEquiv.apply_symm_apply, ← unitSection_comp]
  rfl

/-- For the inclusion of an open subspace, the unit into the inverse image of the free sheaf is
the representing unit of open restriction. -/
theorem inverseImageUnit_inclusion (V : Opens X) :
    inverseImageUnit (inclusion V) V (inclusion_mem V) ≫
        (inverseImageRestrictionIso V).hom.app (freeOpen V) = representingUnit V := by
  apply (TopCat.ConstantSheaf.integralHomGlobalEquiv (TopCat.of V)
    ((restriction V).obj (freeOpen V))).injective
  apply (restrictionGlobalEquiv V (freeOpen V)).injective
  have hη : TopCat.ConstantSheaf.integralHomGlobalEquiv (TopCat.of V) _
      (inverseImageUnit (inclusion V) V (inclusion_mem V)) =
      unitSection (inclusion V) V (inclusion_mem V) (freeOpen V) (tautSection V) :=
    AddEquiv.apply_symm_apply _ _
  rw [representingUnit, homRestrictionEquiv_sections,
    TopCat.ConstantSheaf.integralHomGlobalEquiv_naturality, hη]
  have hn := ((inverseImageRestrictionIso V).hom.app (freeOpen V)).hom.naturality
    (homOfLE (top_le_map (inclusion V) V fun x => x.2)).op
  have hu := congrArg (fun k => k.hom.app (op V)) (unit_inverseImageRestrictionIso_hom V (freeOpen V))
  refine congrArg (fun k => (ConcreteCategory.hom k) (tautSection V))
    (chain_eq_id _ _ _ _ _ _ _ hn hu ?_)
  show (freeOpen V).obj.map _ ≫ (freeOpen V).obj.map _ ≫ (freeOpen V).obj.map _ = _
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  exact (congrArg _ (Subsingleton.elim _ _)).trans (CategoryTheory.Functor.map_id _ _)

/-- Restricting the free sheaf on `V` to a smaller open `W ⊆ V` containing the image. -/
theorem inverseImageUnit_restrict {W V : Opens X} (h : W ≤ V) (hW : ∀ t, g t ∈ W) :
    inverseImageUnit g W hW ≫
        (inverseImage g).map ((CategoryTheory.Sheaf.Leray.freeOpenFunctor X).map (homOfLE h)) =
      inverseImageUnit g V (fun t => h (hW t)) := by
  apply (TopCat.ConstantSheaf.integralHomGlobalEquiv T _).injective
  rw [integralHomGlobalEquiv_inverseImageUnit_comp]
  have hη : TopCat.ConstantSheaf.integralHomGlobalEquiv T _
      (inverseImageUnit g V (fun t => h (hW t))) =
      unitSection g V (fun t => h (hW t)) (freeOpen V) (tautSection V) :=
    AddEquiv.apply_symm_apply _ _
  refine Eq.trans ?_ hη.symm
  have hf := (congrArg (freeHomEquiv W (freeOpen V)) (Category.comp_id _)).symm.trans
    (freeHomEquiv_naturality_open (homOfLE h) (freeOpen V) (𝟙 _))
  refine (congrArg (unitSection g W hW (freeOpen V)) hf).trans ?_
  exact ConcreteCategory.congr_hom (unitSection_restrict g h (fun t => h (hW t)) hW (freeOpen V))
    (tautSection V)

end Representing

section OpenComparison

open TopCat.Sheaf.OpenRestriction

variable {X : TopCat.{u}} (A : AddCommGrpCat.{u}) (n : ℕ)

/-- The inclusion `W ⊆ V` of open subspaces as a continuous map. -/
def opensInclusion {W V : Opens X} (h : W ≤ V) : TopCat.of W ⟶ TopCat.of V :=
  TopCat.ofHom ⟨fun x => ⟨x.val, h x.property⟩, continuous_subtype_val.subtype_mk _⟩

/-- The comparison `Hⁿ(V, A_X) ⟶ Hⁿ(V; A)` from the value at `V` of the cohomology presheaf of
`A_X` to constant-sheaf cohomology of the subspace `V`, induced by inverse image along the
inclusion. -/
def openComparison (V : Opens X) :
    CategoryTheory.Sheaf.H'.{u} (TopCat.ConstantSheaf.sheaf X A) n V ⟶
      constantCohomology (TopCat.of V) A n :=
  AddCommGrpCat.ofHom
    (((Ext.mk₀ ((constantInverseImageIso (inclusion V)).inv.app A)).postcomp
        ((constantFunctor (TopCat.of V)).obj (AddCommGrpCat.of (ULift ℤ))) (add_zero n)).comp
      (Ext.ExactFunctorComparison.map (inverseImage (inclusion V))
        (inverseImageUnit (inclusion V) V (inclusion_mem V)) (TopCat.ConstantSheaf.sheaf X A) n))

/-- The defining formula of the open comparison. -/
theorem openComparison_apply (V : Opens X)
    (α : CategoryTheory.Sheaf.H'.{u} (TopCat.ConstantSheaf.sheaf X A) n V) :
    openComparison A n V α =
      (Ext.ExactFunctorComparison.map (inverseImage (inclusion V))
        (inverseImageUnit (inclusion V) V (inclusion_mem V)) (TopCat.ConstantSheaf.sheaf X A) n α).comp
        (Ext.mk₀ ((constantInverseImageIso (inclusion V)).inv.app A)) (add_zero n) := rfl

/-- The comparison is open restriction followed by the coefficient identification
`(A_X)|_V ≅ A_V`. -/
theorem openComparison_eq (V : Opens X)
    (α : CategoryTheory.Sheaf.H'.{u} (TopCat.ConstantSheaf.sheaf X A) n V) :
    openComparison A n V α =
      (cohomologyForward V (TopCat.ConstantSheaf.sheaf X A) n α).comp
        (Ext.mk₀ ((inverseImageRestrictionIso V).inv.app (TopCat.ConstantSheaf.sheaf X A) ≫
          (constantInverseImageIso (inclusion V)).inv.app A)) (add_zero n) := by
  exact comparison_natIso (inverseImage (inclusion V)) (restriction V) (inverseImageRestrictionIso V)
    _ _ (inverseImageUnit_inclusion V) _ α

/-- The comparison is bijective. -/
theorem openComparison_bijective (V : Opens X) : Function.Bijective (openComparison A n V) := by
  have h : ⇑(openComparison A n V) = (fun x => x.comp (Ext.mk₀
      (((inverseImageRestrictionIso V).app (TopCat.ConstantSheaf.sheaf X A)).symm ≪≫
        ((constantInverseImageIso (inclusion V)).app A).symm).hom) (add_zero n)) ∘
      cohomologyForward V (TopCat.ConstantSheaf.sheaf X A) n :=
    funext (openComparison_eq A n V)
  rw [h]
  exact (comp_mk₀_iso_bijective _ n).comp (cohomologyForward_bijective V _ n)

/-- The comparison carries restriction of the cohomology presheaf to pullback along the
inclusion of open subspaces. -/
theorem openComparison_naturality {W V : Opens X} (h : W ≤ V)
    (α : Ext.{u} (C := TopCat.Sheaf AddCommGrpCat.{u} X)
      ((CategoryTheory.Sheaf.Leray.freeOpenFunctor X).obj V) (TopCat.ConstantSheaf.sheaf X A) n) :
    openComparison A n W
        ((CategoryTheory.Sheaf.cohomologyPresheaf (TopCat.ConstantSheaf.sheaf X A) n).map
          (homOfLE h).op α) =
      pullback (opensInclusion h) A n (openComparison A n V α) := by
  let ι := (CategoryTheory.Sheaf.Leray.freeOpenFunctor X).map (homOfLE h)
  let κW := (constantInverseImageIso (inclusion W)).inv.app A
  show ((Ext.ExactFunctorComparison.map (inverseImage (inclusion W))
      (inverseImageUnit (inclusion W) W (inclusion_mem W)) (TopCat.ConstantSheaf.sheaf X A) n
      ((Ext.mk₀ (C := TopCat.Sheaf AddCommGrpCat.{u} X) ι).comp α (zero_add n))).comp
      (Ext.mk₀ κW) (add_zero n) : constantCohomology (TopCat.of W) A n) =
    pullback (opensInclusion h) A n (openComparison A n V α)
  rw [Ext.ExactFunctorComparison.precompose, inverseImageUnit_restrict]
  refine Eq.trans ?_ (congrArg (fun e => pullback (opensInclusion h) A n e)
    (openComparison_apply A n V α)).symm
  rw [pullback_comparison, ← inverseImageUnit_comp]
  rfl

end OpenComparison

section StalkColimit

open TopCat.Sheaf.OpenRestriction

/-- The inclusion `f⁻¹U ⊆ f⁻¹V` of inverse images of opens `U ⊆ V`. -/
def preimageInclusion {X Y : TopCat.{u}} (f : X ⟶ Y) {U V : Opens Y} (h : U ≤ V) :
    TopCat.of ((Opens.map f).obj U) ⟶ TopCat.of ((Opens.map f).obj V) :=
  TopCat.ofHom ⟨fun x => ⟨x.val, h x.property⟩, continuous_subtype_val.subtype_mk _⟩

/-- The inclusion of an inverse image into itself is the identity. -/
theorem preimageInclusion_id {X Y : TopCat.{u}} (f : X ⟶ Y) (U : Opens Y) :
    preimageInclusion f (le_refl U) = 𝟙 _ := rfl

/-- Inclusions of inverse images compose. -/
theorem preimageInclusion_comp {X Y : TopCat.{u}} (f : X ⟶ Y) {U V W : Opens Y} (h : U ≤ V)
    (h' : V ≤ W) :
    preimageInclusion f (h.trans h') = preimageInclusion f h ≫ preimageInclusion f h' := rfl

/-- The presheaf `V ↦ Hʳ(f⁻¹V; A)` on `Y`, with restriction maps the pullbacks along the inclusions
of inverse images. -/
def intrinsicPresheaf {X Y : TopCat.{u}} (f : X ⟶ Y) (A : AddCommGrpCat.{u}) (r : ℕ) :
    TopCat.Presheaf AddCommGrpCat.{u} Y where
  obj U := constantCohomology (TopCat.of ((Opens.map f).obj U.unop)) A r
  map h := pullback (preimageInclusion f (leOfHom h.unop)) A r
  map_id U := (congrArg (fun k => pullback k A r) (preimageInclusion_id f U.unop)).trans
    (pullback_id _ A r)
  map_comp h h' := (congrArg (fun k => pullback k A r)
    (preimageInclusion_comp f (leOfHom h'.unop) (leOfHom h.unop))).trans
      (pullback_comp _ _ A r)

/-- The sections of the intrinsic presheaf over `U` are `Hʳ(f⁻¹U; A)`. -/
theorem intrinsicPresheaf_obj {X Y : TopCat.{u}} (f : X ⟶ Y) (A : AddCommGrpCat.{u}) (r : ℕ)
    (U : Opens Y) :
    (intrinsicPresheaf f A r).obj (op U) =
      constantCohomology (TopCat.of ((Opens.map f).obj U)) A r :=
  rfl

/-- `Hʳ(f⁻¹V, A_X) ≅ Hʳ(f⁻¹V; A)` as presheaves on `Y`: the cohomology presheaf of `A_X` on
inverse images is the intrinsic presheaf. -/
def sourceCohomologyIntrinsicIso {X Y : TopCat.{u}} (f : X ⟶ Y) (A : AddCommGrpCat.{u}) (r : ℕ) :
    sourceCohomologyPresheaf (F := TopCat.ConstantSheaf.sheaf X A) f r ≅ intrinsicPresheaf f A r :=
  NatIso.ofComponents
    (fun U => (AddEquiv.ofBijective (openComparison A r ((Opens.map f).obj U.unop)).hom
      (openComparison_bijective A r _)).toAddCommGrpIso)
    (fun {U U'} h => by
      ext α
      exact openComparison_naturality A r ((Opens.map f).monotone (leOfHom h.unop)) α)

/-- In degree zero the cohomology presheaf is the presheaf of sections. -/
theorem zeroEquiv_naturality {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    {W V : Opens X} (h : W ≤ V) (α : CategoryTheory.Sheaf.H'.{u} F 0 V) :
    zeroEquiv W F ((CategoryTheory.Sheaf.cohomologyPresheaf F 0).map (homOfLE h).op α) =
      F.obj.map (homOfLE h).op (zeroEquiv V F α) := by
  obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective (C := TopCat.Sheaf AddCommGrpCat.{u} X) _ _).2 α
  have h₁ : (CategoryTheory.Sheaf.cohomologyPresheaf F 0).map (homOfLE h).op
      (Ext.mk₀ (C := TopCat.Sheaf AddCommGrpCat.{u} X) φ) =
      Ext.mk₀ (C := TopCat.Sheaf AddCommGrpCat.{u} X)
        ((CategoryTheory.Sheaf.Leray.freeOpenFunctor X).map (homOfLE h) ≫ φ) :=
    Ext.mk₀_comp_mk₀ _ _
  have h₂ : ∀ {P : TopCat.Sheaf AddCommGrpCat.{u} X} (ψ : P ⟶ F),
      Ext.addEquiv₀ (C := TopCat.Sheaf AddCommGrpCat.{u} X) (Ext.mk₀ ψ : Ext.{u} _ _ 0) = ψ :=
    fun ψ => Ext.addEquiv₀.apply_symm_apply ψ
  rw [h₁]
  change freeHomEquiv W F (Ext.addEquiv₀ _) = F.obj.map (homOfLE h).op
    (freeHomEquiv V F (Ext.addEquiv₀ _))
  rw [h₂, h₂]
  exact freeHomEquiv_naturality_open (homOfLE h) F φ

/-- The degree-zero cohomology presheaf on inverse images is the pushforward of the sheaf. -/
def sourceCohomologyZeroIso {X Y : TopCat.{u}} (f : X ⟶ Y) (F : TopCat.Sheaf AddCommGrpCat.{u} X) :
    ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).obj F).obj ≅
      sourceCohomologyPresheaf (F := F) f 0 :=
  NatIso.ofComponents
    (fun U => (zeroEquiv ((Opens.map f).obj U.unop) F).symm.toAddCommGrpIso)
    (fun {U U'} h => by
      ext s
      apply (zeroEquiv ((Opens.map f).obj U'.unop) F).injective
      refine Eq.trans ?_ (zeroEquiv_naturality F ((Opens.map f).monotone (leOfHom h.unop))
        ((zeroEquiv ((Opens.map f).obj U.unop) F).symm s)).symm
      exact ((zeroEquiv _ F).apply_symm_apply _).trans
        (congrArg (F.obj.map _) ((zeroEquiv _ F).apply_symm_apply s).symm))

/-- The stalk of `Rʳf_*A_X` at `y` is the neighbourhood colimit `colim_{V ∋ y} Hʳ(f⁻¹V; A)`:
in degree zero through `R⁰f_* = f_*`, in positive degree through the proved resolution
normalization, followed in both cases by the identification of the cohomology presheaf on inverse
images with the intrinsic presheaf. -/
def derivedStalkIso {X Y : TopCat.{u}} (f : X ⟶ Y) (y : Y) (A : AddCommGrpCat.{u})
    (I : InjectiveResolution (TopCat.ConstantSheaf.sheaf X A)) (r : ℕ) :
    TopCat.Presheaf.stalk (higherDirectImageSheaf f (TopCat.ConstantSheaf.sheaf X A) r).obj y ≅
      TopCat.Presheaf.stalk (intrinsicPresheaf f A r) y :=
  match r with
  | 0 =>
      (TopCat.Sheaf.forget AddCommGrpCat.{u} Y ⋙
          TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).mapIso
          ((pushforward f).rightDerivedZeroIsoSelf.app (TopCat.ConstantSheaf.sheaf X A)) ≪≫
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).mapIso
          (sourceCohomologyZeroIso f (TopCat.ConstantSheaf.sheaf X A) ≪≫
            sourceCohomologyIntrinsicIso f A 0)
  | n + 1 =>
      canonicalDerivedStalkIsoPositive f y I n ≪≫
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).mapIso
          (sourceCohomologyIntrinsicIso f A (n + 1))

/-- The positive-degree stalk comparison with the cohomology presheaf on inverse images, with the
proved resolution normalization supplied. -/
def nativeDerivedStalkIsoPositive {X Y : TopCat.{u}} (f : X ⟶ Y) (y : Y)
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) (I : InjectiveResolution F) (n : ℕ) :
    TopCat.Presheaf.stalk (higherDirectImageSheaf f F (n + 1)).obj y ≅
      TopCat.Presheaf.stalk (sourceCohomologyPresheaf (F := F) f (n + 1)) y :=
  canonicalDerivedStalkIsoPositive f y I n

/-- The positive-degree stalk comparison is the canonical one. -/
theorem nativeDerivedStalkIsoPositive_eq {X Y : TopCat.{u}} (f : X ⟶ Y) (y : Y)
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) (I : InjectiveResolution F) (n : ℕ) :
    nativeDerivedStalkIsoPositive f y F I n = canonicalDerivedStalkIsoPositive f y I n :=
  rfl

/-- The germ at `y` of a degree-zero neighbourhood class, as an element of the stalk of
`R⁰f_*A_X`. -/
def zeroNeighborhoodGerm {X Y : TopCat.{u}} (f : X ⟶ Y) (y : Y) (A : AddCommGrpCat.{u})
    (I : InjectiveResolution (TopCat.ConstantSheaf.sheaf X A))
    (U : Opens Y) (hy : y ∈ U) :
    constantCohomology (TopCat.of ((Opens.map f).obj U)) A 0 ⟶
      TopCat.Presheaf.stalk (higherDirectImageSheaf f (TopCat.ConstantSheaf.sheaf X A) 0).obj y :=
  (intrinsicPresheaf f A 0).germ U y hy ≫ (derivedStalkIso f y A I 0).inv

/-- The stalk comparison sends a degree-zero neighbourhood germ to the germ of the same
neighbourhood class. -/
theorem derivedStalkIso_zero_germ {X Y : TopCat.{u}} (f : X ⟶ Y) (y : Y) (A : AddCommGrpCat.{u})
    (I : InjectiveResolution (TopCat.ConstantSheaf.sheaf X A))
    (U : Opens Y) (hy : y ∈ U)
    (s : constantCohomology (TopCat.of ((Opens.map f).obj U)) A 0) :
    (derivedStalkIso f y A I 0).hom (zeroNeighborhoodGerm f y A I U hy s) =
      (intrinsicPresheaf f A 0).germ U y hy s := by
  have h : ((intrinsicPresheaf f A 0).germ U y hy ≫ (derivedStalkIso f y A I 0).inv) ≫
      (derivedStalkIso f y A I 0).hom = (intrinsicPresheaf f A 0).germ U y hy := by
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact ConcreteCategory.congr_hom h s

end StalkColimit

section FibreEvaluation

/-- The inclusion of the fibre `f⁻¹{y}` into the inverse image of a neighbourhood of `y`. -/
def fibreIntoPreimage {X Y : TopCat.{u}} (f : X ⟶ Y) (y : Y) (U : Opens Y) (hy : y ∈ U) :
    TopCat.of (Fibre f y) ⟶ TopCat.of ((Opens.map f).obj U) :=
  TopCat.ofHom ⟨fun x => ⟨x.val, by
      change f x.val ∈ U
      rw [Set.mem_singleton_iff.mp x.property]
      exact hy⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- The fibre inclusion is the literal inclusion of points. -/
theorem fibreIntoPreimage_val {X Y : TopCat.{u}} (f : X ⟶ Y) (y : Y) (U : Opens Y) (hy : y ∈ U)
    (x : Fibre f y) : (fibreIntoPreimage f y U hy x).val = x.val :=
  rfl

/-- Evaluation of a neighbourhood class on the fibre: pullback along the literal fibre
inclusion. -/
def neighborhoodEvaluation {X Y : TopCat.{u}} (f : X ⟶ Y) (y : Y) (A : AddCommGrpCat.{u}) (r : ℕ)
    (U : Opens Y) (hy : y ∈ U) :
    (intrinsicPresheaf f A r).obj (op U) ⟶ constantCohomology (TopCat.of (Fibre f y)) A r :=
  pullback (fibreIntoPreimage f y U hy) A r

/-- Fibre evaluation is compatible with shrinking the neighbourhood. -/
theorem neighborhoodEvaluation_restrict {X Y : TopCat.{u}} (f : X ⟶ Y) (y : Y)
    (A : AddCommGrpCat.{u}) (r : ℕ)
    (U V : Opens Y) (hVU : V ≤ U) (hy : y ∈ V) :
    (intrinsicPresheaf f A r).map (homOfLE hVU).op ≫ neighborhoodEvaluation f y A r V hy =
      neighborhoodEvaluation f y A r U (hVU hy) :=
  (pullback_comp (fibreIntoPreimage f y V hy) (preimageInclusion f hVU) A r).symm

/-- The fibre evaluations on all neighbourhoods of `y` form a compatible family. -/
def evaluationData {X Y : TopCat.{u}} (f : X ⟶ Y) (y : Y) (A : AddCommGrpCat.{u}) (r : ℕ) :
    CompatibleNeighborhoodEvaluation (intrinsicPresheaf f A r) y
      (constantCohomology (TopCat.of (Fibre f y)) A r) where
  app U := neighborhoodEvaluation f y A r U.1 U.2
  naturality {U V} i := neighborhoodEvaluation_restrict f y A r V.1 U.1 (leOfHom i) U.2

/-- The canonical evaluation `(Rʳf_*A_X)_y ⟶ Hʳ(f⁻¹{y}; A)` in every degree: the stalk
comparison followed by the colimit of the fibre evaluations. -/
def canonicalEvaluation {X Y : TopCat.{u}} (f : X ⟶ Y) (y : Y) (A : AddCommGrpCat.{u})
    (I : InjectiveResolution (TopCat.ConstantSheaf.sheaf X A)) (r : ℕ) :
    TopCat.Presheaf.stalk (higherDirectImageSheaf f (TopCat.ConstantSheaf.sheaf X A) r).obj y ⟶
      constantCohomology (TopCat.of (Fibre f y)) A r :=
  (derivedStalkIso f y A I r).hom ≫
    CompatibleNeighborhoodEvaluation.stalkMap (intrinsicPresheaf f A r) y
      (constantCohomology (TopCat.of (Fibre f y)) A r) (evaluationData f y A r)

/-- In degree zero the canonical evaluation restricts a locally constant neighbourhood
representative to the fibre. -/
theorem canonicalEvaluation_zero {X Y : TopCat.{u}} (f : X ⟶ Y) (y : Y) (A : AddCommGrpCat.{u})
    (I : InjectiveResolution (TopCat.ConstantSheaf.sheaf X A))
    (U : Opens Y) (hy : y ∈ U)
    (s : constantCohomology (TopCat.of ((Opens.map f).obj U)) A 0) :
    zeroSections (TopCat.of (Fibre f y)) A
      (canonicalEvaluation f y A I 0 (zeroNeighborhoodGerm f y A I U hy s)) =
      LocallyConstant.comap (fibreIntoPreimage f y U hy).hom
        (zeroSections (TopCat.of ((Opens.map f).obj U)) A s) := by
  have h : canonicalEvaluation f y A I 0 (zeroNeighborhoodGerm f y A I U hy s) =
      neighborhoodEvaluation f y A 0 U hy s := by
    change CompatibleNeighborhoodEvaluation.stalkMap (intrinsicPresheaf f A 0) y _
      (evaluationData f y A 0) ((derivedStalkIso f y A I 0).hom
        (zeroNeighborhoodGerm f y A I U hy s)) = _
    rw [derivedStalkIso_zero_germ]
    exact CompatibleNeighborhoodEvaluation.stalkMap_germ (intrinsicPresheaf f A 0) y _
      (evaluationData f y A 0) U hy s
  rw [h]
  exact pullback_zero (fibreIntoPreimage f y U hy) A s

end FibreEvaluation

section FiniteClosed

/-- `pushforwardHom` followed by `f_*` of `ℤ_X ≅ f⁻¹ℤ_Y` is the unit of `f⁻¹ ⊣ f_*`. -/
theorem pushforwardHom_comp_constantInverseImageIso_hom {X Y : TopCat.{u}} (f : X ⟶ Y)
    (B : AddCommGrpCat.{u}) :
    TopCat.ConstantSheaf.pushforwardHom B f ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).map ((constantInverseImageIso f).hom.app B) =
      (inverseImageAdjunction f).unit.app ((constantFunctor Y).obj B) := by
  rw [← unit_pushforward_constantInverseImageIso_inv, Category.assoc, ← Functor.map_comp,
    Iso.inv_hom_id_app]
  exact (congrArg _ ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).map_id _)).trans
    (Category.comp_id _)

/-- For a closed map with finite fibres, the pullback along inverse images is the pullback through
the exact pushforward. -/
theorem pullback_finiteClosed {X Y : TopCat.{u}} (f : X ⟶ Y) [T2Space X]
    (hf : IsClosedMap f) (hfinite : ∀ y : Y, (f ⁻¹' ({y} : Set Y)).Finite)
    (A : AddCommGrpCat.{u}) (r : ℕ) :
    pullback f A r = TopCat.ConstantSheafCohomology.pullback f hf hfinite A r := by
  let _ := (TopCat.FiniteClosedPushforward.pushforward_preservesFiniteLimitsAndColimits
    f hf hfinite).1
  let _ := TopCat.FiniteClosedPushforward.pushforward_preservesFiniteColimits f hf hfinite
  ext e
  apply (TopCat.FiniteClosedPushforward.cohomologyForward_bijective f hf hfinite _ r).injective
  have h2 := ConcreteCategory.congr_hom
    (TopCat.ConstantSheafCohomology.pullback_forward f hf hfinite A r) e
  refine Eq.trans ?_ h2.symm
  have hν : TopCat.ConstantSheaf.pushforwardHom (AddCommGrpCat.of (ULift ℤ)) f ≫
      (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).map
        ((constantInverseImageIso f).hom.app (AddCommGrpCat.of (ULift ℤ))) =
      𝟙 _ ≫ (inverseImageAdjunction f).unit.app
        ((constantFunctor Y).obj (AddCommGrpCat.of (ULift ℤ))) := by
    rw [Category.id_comp]
    exact pushforwardHom_comp_constantInverseImageIso_hom f _
  refine (comparison_adjunction (inverseImage f) (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f)
    (inverseImageAdjunction f) _ _ _ hν ((constantInverseImageIso f).inv.app A) e).trans ?_
  rw [unit_pushforward_constantInverseImageIso_inv]
  exact Ext.mk₀_id_comp _

open TopCat.Sheaf.OpenRestriction in
/-- The neighbourhood endpoint `ℤ_V^X ⟶ i_*ℤ_T` followed by `i_*` of the unit into the inverse
image is the unit of `i⁻¹ ⊣ i_*` on the free sheaf. -/
theorem neighborhoodUnit_comp_inverseImageUnit {T X : TopCat.{u}} (i : T ⟶ X) (V : Opens X)
    (hV : ∀ t, i t ∈ V) :
    neighborhoodUnit i V hV ≫
        (TopCat.Sheaf.pushforward AddCommGrpCat.{u} i).map (inverseImageUnit i V hV) =
      (inverseImageAdjunction i).unit.app (freeOpen V) := by
  apply (freeHomEquiv V _).injective
  refine Eq.trans ?_ ((congrArg (freeHomEquiv V _) (Category.id_comp _)).symm.trans
    (freeHomEquiv_naturality V (𝟙 _) ((inverseImageAdjunction i).unit.app (freeOpen V)))).symm
  change (inverseImageUnit i V hV).hom.app (op ((Opens.map i).obj V))
      (freeHomEquiv V _ (neighborhoodUnit i V hV)) =
    ((inverseImageAdjunction i).unit.app (freeOpen V)).hom.app (op V) (tautSection V)
  let e : op ((Opens.map i).obj V) ⟶ op (⊤ : Opens T) :=
    eqToHom (congrArg op (inverseImage_eq_top i V hV))
  let P := ((inverseImage i).obj (freeOpen V)).obj
  have hinj : Function.Injective (P.map e) := by
    have : IsIso (P.map e) := inferInstance
    exact ((ConcreteCategory.isIso_iff_bijective _).mp this).1
  apply hinj
  have hs : (TopCat.ConstantSheaf.integralSheaf T).obj.map e
      (freeHomEquiv V _ (neighborhoodUnit i V hV)) =
      TopCat.ConstantSheaf.integralHomGlobalEquiv T _ (𝟙 _) :=
    neighborhoodHomEquiv_sections i V hV _ (𝟙 _)
  have hn := ConcreteCategory.congr_hom ((inverseImageUnit i V hV).hom.naturality e)
    (freeHomEquiv V _ (neighborhoodUnit i V hV))
  refine hn.symm.trans ?_
  refine (congrArg (fun z => (inverseImageUnit i V hV).hom.app (op ⊤) z) hs).trans ?_
  refine (TopCat.ConstantSheaf.integralHomGlobalEquiv_naturality T (𝟙 _)
    (inverseImageUnit i V hV)).symm.trans ?_
  refine (congrArg (TopCat.ConstantSheaf.integralHomGlobalEquiv T _)
    (Category.id_comp (inverseImageUnit i V hV))).trans ?_
  refine (AddEquiv.apply_symm_apply _ _).trans ?_
  change P.map (homOfLE (top_le_map i V hV)).op
      (((inverseImageAdjunction i).unit.app (freeOpen V)).hom.app (op V) (tautSection V)) = _
  exact congrArg (fun k => P.map k
    (((inverseImageAdjunction i).unit.app (freeOpen V)).hom.app (op V) (tautSection V)))
    (Subsingleton.elim _ _)

end FiniteClosed

section PositiveEvaluation

open TopCat.Sheaf.OpenRestriction TopCat.FiniteClosedPushforward

/-- On a neighbourhood class, the fibre evaluation of its open comparison is the literal
finite-closed restriction of the class to the fibre. -/
theorem neighborhoodEvaluation_openComparison {X Y : TopCat.{u}} (f : X ⟶ Y) (y : Y)
    [T2Space X] [T1Space Y] (A : AddCommGrpCat.{u}) (n : ℕ) (U : Opens Y) (hy : y ∈ U)
    (α : Ext.{u} (C := TopCat.Sheaf AddCommGrpCat.{u} X)
      ((CategoryTheory.Sheaf.Leray.freeOpenFunctor X).obj ((Opens.map f).obj U))
      (TopCat.ConstantSheaf.sheaf X A) n) :
    neighborhoodEvaluation f y A n U hy (openComparison A n ((Opens.map f).obj U) α) =
      cohomologyEvaluation (fibreInclusion f y)
        (fibreInclusion_isClosedMap f y) (fibreInclusion_finite_fibres f y)
        (TopCat.ConstantSheaf.pushforwardHom A (fibreInclusion f y))
        ((Opens.map f).obj U)
        (fibre_mem_preimage (fibreInclusion f y) f y (map_fibreInclusion f y) U hy) n α := by
  let i := fibreInclusion f y
  let hi := fibreInclusion_isClosedMap f y
  let hfin := fibreInclusion_finite_fibres f y
  let V := (Opens.map f).obj U
  let hV := fibre_mem_preimage (fibreInclusion f y) f y (map_fibreInclusion f y) U hy
  let _ := (pushforward_preservesFiniteLimitsAndColimits i hi hfin).1
  let _ := pushforward_preservesFiniteColimits i hi hfin
  -- the left side is the comparison along the fibre inclusion
  have hL : neighborhoodEvaluation f y A n U hy (openComparison A n V α) =
      (Ext.ExactFunctorComparison.map (inverseImage i) (inverseImageUnit i V hV)
        (TopCat.ConstantSheaf.sheaf X A) n α).comp
        (Ext.mk₀ ((constantInverseImageIso i).inv.app A)) (add_zero n) := by
    refine (congrArg (fun e => pullback (fibreIntoPreimage f y U hy) A n e)
      (openComparison_apply A n V α)).trans ?_
    rw [pullback_comparison, ← inverseImageUnit_comp]
    rfl
  rw [hL]
  have hν : neighborhoodUnit i V hV ≫
      (TopCat.Sheaf.pushforward AddCommGrpCat.{u} i).map (inverseImageUnit i V hV) =
      𝟙 _ ≫ (inverseImageAdjunction i).unit.app (freeOpen V) := by
    rw [Category.id_comp]
    exact neighborhoodUnit_comp_inverseImageUnit i V hV
  have hF : neighborhoodCohomologyForward i V hV hi hfin
      (TopCat.ConstantSheaf.sheaf (TopCat.of (Fibre f y)) A) n
      ((Ext.ExactFunctorComparison.map (inverseImage i) (inverseImageUnit i V hV)
        (TopCat.ConstantSheaf.sheaf X A) n α).comp
        (Ext.mk₀ ((constantInverseImageIso i).inv.app A)) (add_zero n)) =
      (coefficientMap i (TopCat.ConstantSheaf.pushforwardHom A i) n).app (op V) α := by
    refine (comparison_adjunction (inverseImage i) (TopCat.Sheaf.pushforward AddCommGrpCat.{u} i)
      (inverseImageAdjunction i) _ _ _ hν ((constantInverseImageIso i).inv.app A) α).trans ?_
    rw [unit_pushforward_constantInverseImageIso_inv]
    exact Ext.mk₀_id_comp _
  refine Eq.trans ?_ (cohomologyEvaluation_apply i hi hfin _ V hV n α).symm
  exact ((neighborhoodCohomologyEquiv i V hV hi hfin
      (TopCat.ConstantSheaf.sheaf (TopCat.of (Fibre f y)) A) n).apply_symm_apply _).symm.trans
    (congrArg (neighborhoodCohomologyEquiv i V hV hi hfin
      (TopCat.ConstantSheaf.sheaf (TopCat.of (Fibre f y)) A) n) hF)

/-- In positive degree the canonical evaluation is the positive-degree finite-closed fibre
evaluation, under the same resolution normalization. -/
theorem canonicalEvaluation_positive {X Y : TopCat.{u}} (f : X ⟶ Y) (y : Y) [T2Space X] [T1Space Y]
    (A : AddCommGrpCat.{u}) (I : InjectiveResolution (TopCat.ConstantSheaf.sheaf X A)) (n : ℕ) :
    canonicalEvaluation f y A I (n + 1) = canonicalStalkToFibrePositive f y A I n := by
  have hstalk : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).map
        (sourceCohomologyIntrinsicIso f A (n + 1)).hom ≫
      CompatibleNeighborhoodEvaluation.stalkMap (intrinsicPresheaf f A (n + 1)) y
        (constantCohomology (TopCat.of (Fibre f y)) A (n + 1)) (evaluationData f y A (n + 1)) =
      presheafStalkEvaluation (fibreInclusion f y)
        (fibreInclusion_isClosedMap f y) (fibreInclusion_finite_fibres f y)
        (TopCat.ConstantSheaf.pushforwardHom A (fibreInclusion f y))
        f y (map_fibreInclusion f y) (n + 1) := by
    apply TopCat.Presheaf.stalk_hom_ext
    intro U hy
    refine (TopCat.Presheaf.stalkFunctor_map_germ_assoc U y hy _ _).trans ?_
    refine Eq.trans ?_ (presheafStalkEvaluation_germ (fibreInclusion f y)
      (fibreInclusion_isClosedMap f y) (fibreInclusion_finite_fibres f y)
      (TopCat.ConstantSheaf.pushforwardHom A (fibreInclusion f y))
      f y (map_fibreInclusion f y) (n + 1) U hy).symm
    ext α
    refine (CompatibleNeighborhoodEvaluation.stalkMap_germ (intrinsicPresheaf f A (n + 1)) y _
      (evaluationData f y A (n + 1)) U hy _).trans ?_
    exact neighborhoodEvaluation_openComparison f y A (n + 1) U hy α
  exact (Category.assoc _ _ _).trans
    (congrArg (fun k => (canonicalDerivedStalkIsoPositive f y I n).hom ≫ k) hstalk)

end PositiveEvaluation

section SingularComparison

/-- `H^{n+1}(X; A) ≅ H^{n+1}_sing(X; A)` for a locally contractible metrizable space: the
augmentation comparison through the sheafified singular-cochain resolution. -/
def positiveComparison (X : TopCat.{0}) (A : AddCommGrpCat.{0})
    (hLC : LocallyContractibleSpace X) [MetrizableSpace X] (n : ℕ) :
    constantCohomology X A (n + 1) ≅ (SingularCochains.complex X A).homology (n + 1) :=
  TopCat.SingularCochainSheaf.constantSheafCohomologyIsoSingular X A hLC n

section DegreeZeroSingular

open TopCat.SingularSmallChains

variable {Z : Type} [TopologicalSpace Z]

/-- The `i`-th face inclusion of the standard `1`-simplex. -/
def edgeFace (i : Fin 2) : C(stdSimplex ℝ (Fin 1), stdSimplex ℝ (Fin 2)) :=
  ⟨stdSimplex.map (SimplexCategory.δ (n := 0) i), by continuity⟩

/-- The standard `0`-simplex is a point. -/
theorem stdSimplex_zero_eq (p : stdSimplex ℝ (Fin 1)) : p = stdSimplex.vertex 0 := by
  ext j
  fin_cases j
  simp

/-- A singular `0`-simplex is the constant simplex at its point. -/
theorem zeroSimplex_eq_const (σ : SingularSimplex Z 0) :
    σ = ContinuousMap.const _ (σ (stdSimplex.vertex 0)) := by
  ext p
  rw [stdSimplex_zero_eq p]
  rfl

/-- The faces of a singular `1`-simplex are the constant simplices at its vertices. -/
theorem edge_comp_face (τ : SingularSimplex Z 1) (i : Fin 2) :
    τ.comp (edgeFace i) =
      ContinuousMap.const _ (τ (stdSimplex.vertex (SimplexCategory.δ (n := 0) i 0))) := by
  rw [zeroSimplex_eq_const (τ.comp (edgeFace i))]
  congr 1
  change τ (stdSimplex.map _ (stdSimplex.vertex 0)) = _
  rw [stdSimplex.map_vertex]

/-- The singular boundary of a `1`-simplex is the difference of its two faces. -/
theorem chains_d_simplexChain_one (τ : SingularSimplex Z 1) :
    ((AlgebraicTopology.SingularCochains.chains Z).d 1 0).hom (simplexChain Z 1 τ) =
      simplexChain Z 0 (τ.comp (edgeFace 0)) - simplexChain Z 0 (τ.comp (edgeFace 1)) := by
  have h := (singularSet Z).ιChainComplex_d (R := ModuleCat.of ℤ ℤ) (n := 0) (simplexIndex Z 1 τ)
  let ev : (ModuleCat.of ℤ ℤ ⟶ ((singularSet Z).chainComplex (ModuleCat.of ℤ ℤ)).X 0) →+
      ((singularSet Z).chainComplex (ModuleCat.of ℤ ℤ)).X 0 :=
    { toFun := fun f => f.hom 1
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have he := congrArg ev h
  rw [map_sum] at he
  simp only [map_zsmul] at he
  refine he.trans ?_
  change (∑ i : Fin 2, _) = _
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_zsmul,
    ← sub_eq_add_neg]
  rfl

variable (X : TopCat.{0}) (A : AddCommGrpCat.{0})

/-- The singular `0`-cochain whose value on a `0`-simplex is the value of `c` at its point. -/
def valueCochain (c : X → A) : SingularCochains.Cochains X A 0 :=
  SingularCochains.cochainFromValues A 0 (fun σ => c (σ (stdSimplex.vertex 0)))

/-- The value cochain at the constant simplex at `x` is `c x`. -/
theorem valueCochain_const (c : X → A) (x : X) :
    valueCochain X A c (simplexChain X 0 (ContinuousMap.const _ x)) = c x :=
  SingularCochains.cochainFromValues_simplex A 0 _ _

/-- The singular coboundary of a `0`-cochain on a `1`-simplex is the difference of its values on
the two faces. -/
theorem complex_d_zero_apply (w : SingularCochains.Cochains X A 0) (τ : SingularSimplex X 1) :
    (show SingularCochains.Cochains X A 1 from (SingularCochains.complex X A).d 0 1 w)
        (simplexChain X 1 τ) =
      w (simplexChain X 0 (τ.comp (edgeFace 0))) - w (simplexChain X 0 (τ.comp (edgeFace 1))) := by
  change w (((SingularCochains.chains X).d 1 0).hom (simplexChain X 1 τ)) = _
  rw [chains_d_simplexChain_one, map_sub]

/-- The value cochain of a locally constant function is a cocycle. -/
theorem valueCochain_cocycle (c : LocallyConstant X A) :
    (SingularCochains.complex X A).d 0 1 (valueCochain X A c) = 0 := by
  apply SingularCochains.cochain_ext A 1
  intro τ
  rw [complex_d_zero_apply, edge_comp_face, edge_comp_face, valueCochain_const,
    valueCochain_const]
  have : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_stdSimplex ℝ (Fin 2)).isPreconnected
  have hc := (c.isLocallyConstant.comp_continuous τ.continuous).apply_eq_of_preconnectedSpace
    (stdSimplex.vertex (SimplexCategory.δ (n := 0) 0 0))
    (stdSimplex.vertex (SimplexCategory.δ (n := 0) 1 0))
  exact (sub_eq_zero.mpr hc).trans rfl

/-- The singular `1`-simplex traced by a path. -/
def pathSimplex {a b : X} (γ : Path a b) : SingularSimplex X 1 :=
  γ.toContinuousMap.comp
    ⟨fun p => ⟨p.1 1, stdSimplex.zero_le p 1, stdSimplex.le_one p 1⟩,
      ((continuous_apply 1).comp continuous_subtype_val).subtype_mk _⟩

/-- The two faces of the simplex of a path are its endpoints. -/
theorem pathSimplex_face_zero {a b : X} (γ : Path a b) :
    (pathSimplex X γ).comp (edgeFace 0) = ContinuousMap.const _ b := by
  rw [edge_comp_face]
  congr 1
  have h : SimplexCategory.δ (n := 0) 0 0 = 1 := rfl
  have hp : (⟨(stdSimplex.vertex (S := ℝ) (SimplexCategory.δ (n := 0) 0 0) : Fin 2 → ℝ) 1,
      stdSimplex.zero_le _ 1, stdSimplex.le_one _ 1⟩ : unitInterval) = 1 := by
    apply Subtype.ext
    simp [h]
  exact (congrArg γ hp).trans γ.target

/-- The second face of the simplex of a path is its starting point. -/
theorem pathSimplex_face_one {a b : X} (γ : Path a b) :
    (pathSimplex X γ).comp (edgeFace 1) = ContinuousMap.const _ a := by
  rw [edge_comp_face]
  congr 1
  have h : SimplexCategory.δ (n := 0) 1 0 = 0 := rfl
  have hp : (⟨(stdSimplex.vertex (S := ℝ) (SimplexCategory.δ (n := 0) 1 0) : Fin 2 → ℝ) 1,
      stdSimplex.zero_le _ 1, stdSimplex.le_one _ 1⟩ : unitInterval) = 0 := by
    apply Subtype.ext
    simp [h]
  exact (congrArg γ hp).trans γ.source

/-- A `0`-cocycle takes the same value at the two endpoints of a path. -/
theorem cocycle_path (w : SingularCochains.Cochains X A 0)
    (hw : (SingularCochains.complex X A).d 0 1 w = 0) {a b : X} (γ : Path a b) :
    w (simplexChain X 0 (ContinuousMap.const _ a)) =
      w (simplexChain X 0 (ContinuousMap.const _ b)) := by
  have h := congrArg (fun z : SingularCochains.Cochains X A 1 => z (simplexChain X 1 (pathSimplex X γ)))
    hw
  simp only at h
  rw [complex_d_zero_apply, pathSimplex_face_zero, pathSimplex_face_one] at h
  exact (sub_eq_zero.mp h).symm

/-- On a locally contractible space the values of a `0`-cocycle at points form a locally constant
function. -/
theorem cocycle_isLocallyConstant (hLC : LocallyContractibleSpace X)
    (w : SingularCochains.Cochains X A 0) (hw : (SingularCochains.complex X A).d 0 1 w = 0) :
    IsLocallyConstant (fun x : X => w (simplexChain X 0 (ContinuousMap.const _ x))) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  obtain ⟨V, hVU, hV, y, ⟨H⟩⟩ := hLC x Set.univ Filter.univ_mem
  filter_upwards [hV] with v hv
  have hv' := cocycle_path X A w hw ((H.evalAt ⟨v, hv⟩).map continuous_subtype_val)
  have hx' := cocycle_path X A w hw ((H.evalAt ⟨x, mem_of_mem_nhds hV⟩).map continuous_subtype_val)
  exact hv'.trans hx'.symm

/-- The value cochain as a homomorphism of abelian groups out of the locally constant functions. -/
def valueHom : AddCommGrpCat.of (LocallyConstant X A) ⟶ (SingularCochains.complex X A).X 0 :=
  AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun c => valueCochain X A c) (fun c c' => by
    apply SingularCochains.cochain_ext A 0
    intro σ
    show valueCochain X A (c + c') (simplexChain X 0 σ) =
      valueCochain X A c (simplexChain X 0 σ) + valueCochain X A c' (simplexChain X 0 σ)
    simp only [valueCochain, SingularCochains.cochainFromValues_simplex, Pi.add_apply]))

/-- The value cochains of locally constant functions, as degree-zero singular cocycles. -/
def valueCycles : AddCommGrpCat.of (LocallyConstant X A) ⟶ (SingularCochains.complex X A).cycles 0 :=
  (SingularCochains.complex X A).liftCycles (valueHom X A) 1 (by simp) (by
    ext c
    exact valueCochain_cocycle X A c)

end DegreeZeroSingular

/-- The singular zero-cocycle of a locally constant function: its value on the `0`-simplex at a
point is the value of the function there. -/
def locallyConstantCocycle (X : TopCat.{0}) (A : AddCommGrpCat.{0})
    (c : LocallyConstant X A) : (SingularCochains.complex X A).cycles 0 :=
  valueCycles X A c

/-- The value cocycle takes the value `c x` on the `0`-simplex at `x`. -/
theorem locallyConstantCocycle_value (X : TopCat.{0}) (A : AddCommGrpCat.{0})
    (c : LocallyConstant X A) (x : X) :
    (show SingularCochains.Cochains X A 0 from
      (SingularCochains.complex X A).iCycles 0 (locallyConstantCocycle X A c))
      (TopCat.SingularSmallChains.simplexChain X 0 (ContinuousMap.const _ x)) = c x := by
  have h := ConcreteCategory.congr_hom
    ((SingularCochains.complex X A).liftCycles_i (valueHom X A) 1 (by simp) (by
      ext c
      exact valueCochain_cocycle X A c)) c
  exact (congrArg (fun w : SingularCochains.Cochains X A 0 =>
    w (TopCat.SingularSmallChains.simplexChain X 0 (ContinuousMap.const _ x))) h).trans
    (valueCochain_const X A c x)


/-- On a locally contractible space, the locally constant functions are exactly the singular
zero-cocycles. -/
theorem valueCycles_bijective (X : TopCat.{0}) (A : AddCommGrpCat.{0})
    (hLC : LocallyContractibleSpace X) : Function.Bijective (valueCycles X A) := by
  constructor
  · intro c c' h
    ext x
    rw [← locallyConstantCocycle_value X A c x, ← locallyConstantCocycle_value X A c' x]
    exact congrArg (fun z => (show SingularCochains.Cochains X A 0 from
      (SingularCochains.complex X A).iCycles 0 z)
        (TopCat.SingularSmallChains.simplexChain X 0 (ContinuousMap.const _ x))) h
  · intro z
    let w : SingularCochains.Cochains X A 0 := (SingularCochains.complex X A).iCycles 0 z
    have hw : (SingularCochains.complex X A).d 0 1 w = 0 :=
      ConcreteCategory.congr_hom ((SingularCochains.complex X A).iCycles_d 0 1) z
    let g : LocallyConstant X A := ⟨fun x => w (TopCat.SingularSmallChains.simplexChain X 0
      (ContinuousMap.const _ x)), cocycle_isLocallyConstant X A hLC w hw⟩
    refine ⟨g, ?_⟩
    apply (AddCommGrpCat.mono_iff_injective ((SingularCochains.complex X A).iCycles 0)).mp
      inferInstance
    apply SingularCochains.cochain_ext A 0
    intro σ
    refine (congrArg (fun v : SingularCochains.Cochains X A 0 =>
      v (TopCat.SingularSmallChains.simplexChain X 0 σ)) (ConcreteCategory.congr_hom
        ((SingularCochains.complex X A).liftCycles_i (valueHom X A) 1 (by simp) (by
          ext c
          exact valueCochain_cocycle X A c)) g)).trans ?_
    change valueCochain X A g (TopCat.SingularSmallChains.simplexChain X 0 σ) =
      w (TopCat.SingularSmallChains.simplexChain X 0 σ)
    rw [zeroSimplex_eq_const σ, valueCochain_const]
    rfl

/-- `H⁰(X; A) ≅ H⁰_sing(X; A)` for a locally contractible space: a locally constant function goes
to its value cocycle. -/
def zeroComparison (X : TopCat.{0}) (A : AddCommGrpCat.{0})
    (hLC : LocallyContractibleSpace X) [MetrizableSpace X] :
    constantCohomology X A 0 ≅ (SingularCochains.complex X A).homology 0 :=
  (zeroSections X A).toAddCommGrpIso ≪≫
    (AddEquiv.ofBijective (valueCycles X A).hom (valueCycles_bijective X A hLC)).toAddCommGrpIso ≪≫
      (SingularCochains.complex X A).isoHomologyπ₀

/-- The degree-zero comparison sends a class to the cohomology class of the value cocycle of its
locally constant function. -/
theorem zeroComparison_value (X : TopCat.{0}) (A : AddCommGrpCat.{0})
    (hLC : LocallyContractibleSpace X) [MetrizableSpace X]
    (s : constantCohomology X A 0) :
    (zeroComparison X A hLC).hom s =
      (SingularCochains.complex X A).homologyπ 0
        (locallyConstantCocycle X A (zeroSections X A s)) :=
  rfl

/-- The comparison `Hʳ(X; A) ≅ Hʳ_sing(X; A)` in every degree: the degree-zero comparison at
`r = 0` and the augmentation comparison in positive degree. -/
def comparison (X : TopCat.{0}) (A : AddCommGrpCat.{0})
    (hLC : LocallyContractibleSpace X) [MetrizableSpace X] (r : ℕ) :
    constantCohomology X A r ≅ (SingularCochains.complex X A).homology r :=
  match r with
  | 0 => zeroComparison X A hLC
  | n + 1 => positiveComparison X A hLC n

/-- The comparison in degree zero. -/
theorem comparison_zero (X : TopCat.{0}) (A : AddCommGrpCat.{0})
    (hLC : LocallyContractibleSpace X) [MetrizableSpace X] :
    comparison X A hLC 0 = zeroComparison X A hLC :=
  rfl

/-- The comparison in positive degree. -/
theorem comparison_succ (X : TopCat.{0}) (A : AddCommGrpCat.{0})
    (hLC : LocallyContractibleSpace X) [MetrizableSpace X] (n : ℕ) :
    comparison X A hLC (n + 1) = positiveComparison X A hLC n :=
  rfl

section PositiveNaturality

open CategoryTheory.Abelian.Ext TopCat.SingularCochainSheaf

variable {X Y : TopCat.{0}} (f : X ⟶ Y) (A : AddCommGrpCat.{0})

/-- The adjoint transpose `f⁻¹𝒮ⁿ_Y ⟶ 𝒮ⁿ_X` of the pullback of singular-cochain sheaves. -/
def cochainTranspose (n : ℕ) : (inverseImage f).obj (sheaf Y A n) ⟶ sheaf X A n :=
  ((inverseImageAdjunction f).homEquiv _ _).symm (cochainPullback f A n)

/-- The transposes commute with the coboundaries. -/
theorem cochainTranspose_d (n : ℕ) :
    cochainTranspose f A n ≫ sheafDifferential X A n (n + 1) =
      (inverseImage f).map (sheafDifferential Y A n (n + 1)) ≫ cochainTranspose f A (n + 1) := by
  apply ((inverseImageAdjunction f).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_left, cochainTranspose,
    cochainTranspose, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact cochainPullback_d f A n (n + 1)

/-- The transposes commute with the augmentations, under `f⁻¹A_Y ≅ A_X`. -/
theorem cochainTranspose_augmentation :
    (constantInverseImageIso f).inv.app A ≫ sheafAugmentation X A =
      (inverseImage f).map (sheafAugmentation Y A) ≫ cochainTranspose f A 0 := by
  apply ((inverseImageAdjunction f).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_left, cochainTranspose,
    Equiv.apply_symm_apply, Adjunction.homEquiv_unit, unit_pushforward_constantInverseImageIso_inv]
  exact (cochainPullback_augmentation f A).symm

/-- The map from the inverse image of the singular-cochain resolution on `Y` to the
singular-cochain resolution on `X`. -/
def resolutionInverseImageHom (hX : LocallyContractibleSpace X) (hY : LocallyContractibleSpace Y) :
    AcyclicResolution.Hom ((resolution Y A hY).map (inverseImage f)) (resolution X A hX) :=
  homToExactAugmented ((resolution Y A hY).map (inverseImage f)) (exactAugmentedComplex X A hX)
    (cochainTranspose f A) ((constantInverseImageIso f).inv.app A)
    (fun n => by
      rw [AcyclicResolution.map_d, resolution_d]
      exact cochainTranspose_d f A n)
    (cochainTranspose_augmentation f A)

/-- A degree-zero class of an arbitrary sheaf, as a global section: the morphism out of `ℤ_X`
evaluated on the generator. -/
theorem h0GlobalIso_mk₀ {Z : TopCat.{0}} (N : TopCat.Sheaf AddCommGrpCat.{0} Z)
    (ψ : (constantFunctor Z).obj (AddCommGrpCat.of (ULift ℤ)) ⟶ N) :
    (TopCat.SheafH1.h0GlobalIso N).hom (Ext.mk₀ (C := TopCat.Sheaf AddCommGrpCat.{0} Z) ψ) =
      ((constantAdjunction Z).unit.app (AddCommGrpCat.of (ULift ℤ)) ≫
        (globalSections Z).map ψ) (ULift.up 1) := by
  have h := ConcreteCategory.congr_hom (TopCat.SheafH1.h0GlobalIso_naturality ψ)
    (Ext.mk₀ (C := TopCat.Sheaf AddCommGrpCat.{0} Z) (𝟙 _))
  have h₁ : (extFunctorObj (TopCat.ConstantSheaf.integralSheaf Z) 0).map ψ
      (Ext.mk₀ (C := TopCat.Sheaf AddCommGrpCat.{0} Z) (𝟙 _)) =
      Ext.mk₀ (C := TopCat.Sheaf AddCommGrpCat.{0} Z) ψ :=
    (Ext.mk₀_comp_mk₀ _ _).trans (congrArg _ (Category.id_comp ψ))
  have h₂ := equiv₀_mk₀ Z (F := TopCat.ConstantSheaf.integralSheaf Z) (𝟙 _)
  refine (congrArg (TopCat.SheafH1.h0GlobalIso N).hom h₁).symm.trans (h.trans ?_)
  have h₃ : (constantAdjunction Z).unit.app (AddCommGrpCat.of (ULift ℤ)) ≫
      (globalSections Z).map (𝟙 ((constantFunctor Z).obj (AddCommGrpCat.of (ULift ℤ)))) =
      (constantAdjunction Z).unit.app (AddCommGrpCat.of (ULift ℤ)) := by
    rw [CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  exact congrArg (fun z => ((globalSections Z).map ψ) z)
    (h₂.trans (congrArg (fun k => k (ULift.up 1)) h₃))

/-- In degree zero, the comparison along inverse image is, on global sections, the unit of
`f⁻¹ ⊣ f_*`. -/
theorem h0GlobalIso_comparison (M : TopCat.Sheaf AddCommGrpCat.{0} Y) :
    AcyclicResolutionH1.comparisonHom (inverseImage f)
        ((constantInverseImageIso f).hom.app (AddCommGrpCat.of (ULift ℤ))) M 0 ≫
        (TopCat.SheafH1.h0GlobalIso ((inverseImage f).obj M)).hom =
      (TopCat.SheafH1.h0GlobalIso M).hom ≫
        (globalSections Y).map ((inverseImageAdjunction f).unit.app M) := by
  ext g
  obtain ⟨g', rfl⟩ := (Ext.mk₀_bijective (C := TopCat.Sheaf AddCommGrpCat.{0} Y) _ _).2 g
  have e₁ := Ext.ExactFunctorComparison.map_mk₀ (inverseImage f)
    ((constantInverseImageIso f).hom.app (AddCommGrpCat.of (ULift ℤ))) g'
  change (TopCat.SheafH1.h0GlobalIso ((inverseImage f).obj M)).hom
      (Ext.ExactFunctorComparison.map (inverseImage f)
        ((constantInverseImageIso f).hom.app (AddCommGrpCat.of (ULift ℤ))) M 0 (Ext.mk₀ g')) =
    ((inverseImageAdjunction f).unit.app M).hom.app (op ⊤)
      ((TopCat.SheafH1.h0GlobalIso M).hom (Ext.mk₀ g'))
  have t₁ := congrArg (TopCat.SheafH1.h0GlobalIso ((inverseImage f).obj M)).hom e₁
  have t₂ := h0GlobalIso_mk₀ ((inverseImage f).obj M)
    ((constantInverseImageIso f).hom.app (AddCommGrpCat.of (ULift ℤ)) ≫ (inverseImage f).map g')
  have t₃ := ConcreteCategory.congr_hom (unit_constantInverseImageIso_comp_map f _ g') (ULift.up 1)
  have t₄ := congrArg (fun z => ((inverseImageAdjunction f).unit.app M).hom.app (op ⊤) z)
    (h0GlobalIso_mk₀ M g').symm
  exact t₁.trans (t₂.trans (t₃.trans t₄))

/-- On global sections, the comparison induced by the resolution map is the pullback of
singular cochains. -/
theorem resolutionInverseImageHom_global (hX : LocallyContractibleSpace X)
    (hY : LocallyContractibleSpace Y) (i : ℕ) :
    (crossEvaluatedMap (inverseImage f)
        ((constantInverseImageIso f).hom.app (AddCommGrpCat.of (ULift ℤ)))
        (resolution Y A hY) (resolution X A hX) (resolutionInverseImageHom f A hX hY)).f i ≫
        (TopCat.SheafCohomology.AcyclicResolution.extZeroGlobalIso (resolution X A hX)).hom.f i =
      (TopCat.SheafCohomology.AcyclicResolution.extZeroGlobalIso (resolution Y A hY)).hom.f i ≫
        (globalSheafPullback f A).f i := by
  have hn := TopCat.SheafH1.h0GlobalIso_naturality (cochainTranspose f A i)
  have hc := h0GlobalIso_comparison f (sheaf Y A i)
  have h₂ : (globalSections Y).map ((inverseImageAdjunction f).unit.app (sheaf Y A i)) ≫
      (globalSections X).map (cochainTranspose f A i) =
      (globalSections Y).map (cochainPullback f A i) := by
    change (globalSections Y).map _ ≫ (globalSections Y).map
      ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} f).map (cochainTranspose f A i)) = _
    rw [← Functor.map_comp]
    congr 1
    exact ((inverseImageAdjunction f).homEquiv_unit _ _ _).symm.trans
      (Equiv.apply_symm_apply _ _)
  change (AcyclicResolutionH1.comparisonHom (inverseImage f)
      ((constantInverseImageIso f).hom.app (AddCommGrpCat.of (ULift ℤ))) (sheaf Y A i) 0 ≫
      (extFunctorObj (TopCat.ConstantSheaf.integralSheaf X) 0).map (cochainTranspose f A i)) ≫
      (TopCat.SheafH1.h0GlobalIso (sheaf X A i)).hom =
    (TopCat.SheafH1.h0GlobalIso (sheaf Y A i)).hom ≫ (globalSections Y).map (cochainPullback f A i)
  exact (Category.assoc _ _ _).trans ((congrArg (fun k => AcyclicResolutionH1.comparisonHom
    (inverseImage f) ((constantInverseImageIso f).hom.app (AddCommGrpCat.of (ULift ℤ)))
      (sheaf Y A i) 0 ≫ k) hn).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (fun k => k ≫ (globalSections X).map (cochainTranspose f A i)) hc).trans
          ((Category.assoc _ _ _).trans
            (congrArg (fun k => (TopCat.SheafH1.h0GlobalIso (sheaf Y A i)).hom ≫ k) h₂)))))

/-- In positive degree, pullback on constant-sheaf cohomology commutes with the identification
with the cohomology of global singular-cochain sections. -/
theorem pullback_constantSheafGlobalIso (hX : LocallyContractibleSpace X)
    (hY : LocallyContractibleSpace Y) [MetrizableSpace X] [MetrizableSpace Y] (n : ℕ) :
    pullback f A (n + 1) ≫ (constantSheafGlobalIso X A hX n).hom =
      (constantSheafGlobalIso Y A hY n).hom ≫
        HomologicalComplex.homologyMap (globalSheafPullback f A) (n + 1) := by
  let S := resolution Y A hY
  let R := resolution X A hX
  let φ := resolutionInverseImageHom f A hX hY
  let η := (constantInverseImageIso f).hom.app (AddCommGrpCat.of (ULift ℤ))
  let E := crossEvaluatedMap (inverseImage f) η S R φ
  have hc := crossExtIsoHomology_naturality (inverseImage f) η S R φ
    (TopCat.SheafCohomology.AcyclicResolution.isAcyclicFor S (resolution_isAcyclic Y A hY))
    (TopCat.SheafCohomology.AcyclicResolution.isAcyclicFor R (resolution_isAcyclic X A hX)) n
  have hcomplex : E ≫ (TopCat.SheafCohomology.AcyclicResolution.extZeroGlobalIso R).hom ≫
        (resolutionGlobalComplexIso X A hX).hom =
      (TopCat.SheafCohomology.AcyclicResolution.extZeroGlobalIso S).hom ≫
        (resolutionGlobalComplexIso Y A hY).hom ≫ globalSheafPullback f A := by
    apply HomologicalComplex.hom_ext
    intro i
    have h := resolutionInverseImageHom_global f A hX hY i
    have hrX : (resolutionGlobalComplexIso X A hX).hom.f i = 𝟙 _ :=
      (TopCat.Sheaf.globalSectionsFunctor X).map_id _
    have hrY : (resolutionGlobalComplexIso Y A hY).hom.f i = 𝟙 _ :=
      (TopCat.Sheaf.globalSectionsFunctor Y).map_id _
    change E.f i ≫ (TopCat.SheafCohomology.AcyclicResolution.extZeroGlobalIso R).hom.f i ≫
        (resolutionGlobalComplexIso X A hX).hom.f i =
      (TopCat.SheafCohomology.AcyclicResolution.extZeroGlobalIso S).hom.f i ≫
        (resolutionGlobalComplexIso Y A hY).hom.f i ≫ (globalSheafPullback f A).f i
    rw [hrX, hrY]
    exact (congrArg (fun k => E.f i ≫ k) (Category.comp_id _)).trans (h.trans
      (congrArg (fun k => (TopCat.SheafCohomology.AcyclicResolution.extZeroGlobalIso S).hom.f i ≫ k)
        (Category.id_comp _)).symm)
  have h₂ := congrArg (fun k => HomologicalComplex.homologyMap k (n + 1)) hcomplex
  simp only [HomologicalComplex.homologyMap_comp] at h₂
  exact square_three _ _ _ _ _ _ _ _ _ hc h₂

end PositiveNaturality

/-- Singular pullback of the value cocycle of a locally constant function is the value cocycle of
its composite. -/
theorem cyclesMap_locallyConstantCocycle {X Y : TopCat.{0}} (f : X ⟶ Y) (A : AddCommGrpCat.{0})
    (c : LocallyConstant Y A) :
    HomologicalComplex.cyclesMap (SingularCochains.pullback A f.hom) 0
        (locallyConstantCocycle Y A c) =
      locallyConstantCocycle X A (LocallyConstant.comap f.hom c) := by
  apply (AddCommGrpCat.mono_iff_injective ((SingularCochains.complex X A).iCycles 0)).mp
    inferInstance
  have h₁ := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (SingularCochains.pullback A f.hom) 0)
    (locallyConstantCocycle Y A c)
  refine h₁.trans ?_
  apply SingularCochains.cochain_ext A 0
  intro σ
  refine (SingularCochains.pullback_simplex A f.hom 0 _ σ).trans ?_
  have hY := ConcreteCategory.congr_hom
    ((SingularCochains.complex Y A).liftCycles_i (valueHom Y A) 1 (by simp) (by
      ext c
      exact valueCochain_cocycle Y A c)) c
  have hX := ConcreteCategory.congr_hom
    ((SingularCochains.complex X A).liftCycles_i (valueHom X A) 1 (by simp) (by
      ext c
      exact valueCochain_cocycle X A c)) (LocallyConstant.comap f.hom c)
  refine (congrArg (fun w : SingularCochains.Cochains Y A 0 =>
    w (TopCat.SingularSmallChains.simplexChain Y 0 (f.hom.comp σ))) hY).trans ?_
  refine Eq.trans ?_ (congrArg (fun w : SingularCochains.Cochains X A 0 =>
    w (TopCat.SingularSmallChains.simplexChain X 0 σ)) hX).symm
  change valueCochain Y A c _ = valueCochain X A (LocallyConstant.comap f.hom c) _
  simp only [valueCochain, SingularCochains.cochainFromValues_simplex]
  rfl

/-- The comparison with singular cohomology is natural for arbitrary continuous maps between
locally contractible metrizable spaces. -/
theorem comparison_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) (A : AddCommGrpCat.{0})
    (hX : LocallyContractibleSpace X) (hY : LocallyContractibleSpace Y)
    [MetrizableSpace X] [MetrizableSpace Y] (r : ℕ) :
    pullback f A r ≫ (comparison X A hX r).hom =
      (comparison Y A hY r).hom ≫
        HomologicalComplex.homologyMap (SingularCochains.pullback A f.hom) r := by
  cases r with
  | zero =>
      ext s
      change (zeroComparison X A hX).hom (pullback f A 0 s) =
        HomologicalComplex.homologyMap (SingularCochains.pullback A f.hom) 0
          ((zeroComparison Y A hY).hom s)
      rw [zeroComparison_value, zeroComparison_value, pullback_zero,
        ← cyclesMap_locallyConstantCocycle]
      exact (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
        (SingularCochains.pullback A f.hom) 0) _).symm
  | succ n =>
      exact TopCat.SingularCochainSheaf.constantSheafCohomologyIsoSingular_naturality_of_global
        f A hX hY n (pullback f A (n + 1))
        (pullback_constantSheafGlobalIso f A hX hY n)

section Coefficients

open TopCat.SingularCochainSheaf

variable {A B : AddCommGrpCat.{0}} (e : A ⟶ B)

/-- Postcomposition of singular cochains with a coefficient homomorphism, in one degree. -/
def cochainCoefficient (Z : Type) [TopologicalSpace Z] (n : ℕ) :
    (SingularCochains.complex Z A).X n ⟶ (SingularCochains.complex Z B).X n :=
  AddCommGrpCat.ofHom
    { toFun := fun c => e.hom.comp (show SingularCochains.Cochains Z A n from c)
      map_zero' := by ext; simp
      map_add' := fun c c' => by ext; simp }

/-- Postcomposition with a coefficient homomorphism, as a map of singular cochain complexes. -/
def coefficientComplexMap (Z : Type) [TopologicalSpace Z] :
    SingularCochains.complex Z A ⟶ SingularCochains.complex Z B where
  f n := cochainCoefficient e Z n
  comm' i j _ := by
    ext c
    rfl

/-- Coefficient postcomposition commutes with singular pullback. -/
theorem pullback_coefficient {Z W : Type} [TopologicalSpace Z] [TopologicalSpace W] (g : C(Z, W))
    (n : ℕ) :
    (SingularCochains.pullback A g).f n ≫ cochainCoefficient e Z n =
      cochainCoefficient e W n ≫ (SingularCochains.pullback B g).f n := by
  ext c
  rfl

/-- Coefficient postcomposition on the singular-cochain presheaf in degree `n`. -/
def presheafCoefficient (X : TopCat.{0}) (n : ℕ) : presheaf X A n ⟶ presheaf X B n where
  app U := cochainCoefficient e U.unop n
  naturality _ _ _ := (pullback_coefficient e _ n).symm

theorem presheafCoefficient_d (X : TopCat.{0}) (i j : ℕ) :
    presheafCoefficient e X i ≫ differential X B i j =
      differential X A i j ≫ presheafCoefficient e X j := by
  ext U c
  rfl

theorem presheafAugmentation_coefficient (X : TopCat.{0}) :
    presheafAugmentation X A ≫ presheafCoefficient e X 0 =
      (Functor.const _).map e ≫ presheafAugmentation X B := by
  ext U a
  apply AddMonoidHom.ext
  intro c
  change e ((((TopCat.SingularCochainSheaf.chainAugmentation U).hom c : ℤ)) • a) =
    ((TopCat.SingularCochainSheaf.chainAugmentation U).hom c : ℤ) • e a
  exact map_zsmul e.hom _ a

/-- Coefficient postcomposition on the singular-cochain sheaf in degree `n`. -/
def sheafCoefficient (X : TopCat.{0}) (n : ℕ) : sheaf X A n ⟶ sheaf X B n :=
  (TopCat.Sheaf.sheafification X).map (presheafCoefficient e X n)

theorem sheafCoefficient_d (X : TopCat.{0}) (i j : ℕ) :
    sheafCoefficient e X i ≫ sheafDifferential X B i j =
      sheafDifferential X A i j ≫ sheafCoefficient e X j := by
  simp only [sheafCoefficient, sheafDifferential, ← Functor.map_comp, presheafCoefficient_d]

theorem sheafAugmentation_coefficient (X : TopCat.{0}) :
    sheafAugmentation X A ≫ sheafCoefficient e X 0 =
      (constantFunctor X).map e ≫ sheafAugmentation X B := by
  exact ((TopCat.Sheaf.sheafification X).map_comp _ _).symm.trans
    ((congrArg (TopCat.Sheaf.sheafification X).map (presheafAugmentation_coefficient e X)).trans
      ((TopCat.Sheaf.sheafification X).map_comp _ _))

/-- Coefficient postcomposition as a map of singular-cochain resolutions. -/
def resolutionCoefficientHom (X : TopCat.{0}) (hX : LocallyContractibleSpace X) :
    CategoryTheory.Abelian.Ext.AcyclicResolution.Hom (resolution X A hX) (resolution X B hX) :=
  homToExactAugmented (resolution X A hX) (exactAugmentedComplex X B hX) (sheafCoefficient e X)
    ((constantFunctor X).map e)
    (fun n => by
      rw [resolution_d]
      exact sheafCoefficient_d e X n (n + 1))
    (sheafAugmentation_coefficient e X).symm

/-- Coefficient postcomposition on global sections of singular-cochain sheaves. -/
def globalCoefficient (X : TopCat.{0}) : globalCochainComplex X A ⟶ globalCochainComplex X B where
  f n := (sheafCoefficient e X n).hom.app (op ⊤)
  comm' i j _ := NatTrans.congr_app
    (congrArg (fun θ : sheaf X A i ⟶ sheaf X B j => θ.hom) (sheafCoefficient_d e X i j)) (op ⊤)

/-- The identification of sheaf cohomology with the cohomology of global singular-cochain sections
is natural in the coefficients. -/
theorem constantSheafGlobalIso_coefficient (X : TopCat.{0}) (hX : LocallyContractibleSpace X)
    [MetrizableSpace X] (n : ℕ) :
    AddCommGrpCat.ofHom (CategoryTheory.Sheaf.H.map ((constantFunctor X).map e) (n + 1)) ≫
        (constantSheafGlobalIso X B hX n).hom =
      (constantSheafGlobalIso X A hX n).hom ≫
        HomologicalComplex.homologyMap (globalCoefficient e X) (n + 1) := by
  have h₁ := TopCat.SheafCohomology.AcyclicResolution.Hom.extIsoGlobalHomology_naturality
    (resolutionCoefficientHom e X hX) (resolution_isAcyclic X A hX) (resolution_isAcyclic X B hX) n
  have hcomplex : TopCat.SheafCohomology.AcyclicResolution.Hom.globalComplexMap
        (resolutionCoefficientHom e X hX) ≫ (resolutionGlobalComplexIso X B hX).hom =
      (resolutionGlobalComplexIso X A hX).hom ≫ globalCoefficient e X := by
    apply HomologicalComplex.hom_ext
    intro i
    have hrA : (resolutionGlobalComplexIso X A hX).hom.f i = 𝟙 _ :=
      (TopCat.Sheaf.globalSectionsFunctor X).map_id _
    have hrB : (resolutionGlobalComplexIso X B hX).hom.f i = 𝟙 _ :=
      (TopCat.Sheaf.globalSectionsFunctor X).map_id _
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, hrA, hrB]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  have h₂ := congrArg (fun k => HomologicalComplex.homologyMap k (n + 1)) hcomplex
  simp only [HomologicalComplex.homologyMap_comp] at h₂
  exact square_two _ _ _ _ _ _ _ h₁ h₂

/-- The comparison from singular cochains to global sections of their sheafification is natural in
the coefficients. -/
theorem globalCochainComparison_coefficient (X : TopCat.{0}) :
    coefficientComplexMap e X ≫ globalCochainComparison X B =
      globalCochainComparison X A ≫ globalCoefficient e X := by
  apply HomologicalComplex.hom_ext
  intro n
  change cochainCoefficient e X n ≫ globalCochainUnit X B n =
    globalCochainUnit X A n ≫ (sheafCoefficient e X n).hom.app (op ⊤)
  have hu := NatTrans.congr_app (toSheafify_naturality (Opens.grothendieckTopology X)
    (presheafCoefficient e X n)) (op ⊤)
  change cochainCoefficient e X n ≫
      (SingularCochains.pullback B (⟨Subtype.val, continuous_subtype_val⟩ : C((⊤ : Opens X), X))).f n ≫
        (unit X B n).app (op ⊤) =
    ((SingularCochains.pullback A (⟨Subtype.val, continuous_subtype_val⟩ : C((⊤ : Opens X), X))).f n ≫
      (unit X A n).app (op ⊤)) ≫ (sheafCoefficient e X n).hom.app (op ⊤)
  have hp := pullback_coefficient e
    (⟨Subtype.val, continuous_subtype_val⟩ : C((⊤ : Opens X), X)) n
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun k => k ≫ (unit X B n).app (op ⊤)) hp.symm).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (fun k => (SingularCochains.pullback A
          (⟨Subtype.val, continuous_subtype_val⟩ : C((⊤ : Opens X), X))).f n ≫ k) hu).trans
          (Category.assoc _ _ _).symm)))

/-- In positive degree, the comparison with singular cohomology is natural in the coefficients. -/
theorem constantSheafCohomologyIsoSingular_coefficient (X : TopCat.{0})
    (hX : LocallyContractibleSpace X) [MetrizableSpace X] (n : ℕ) :
    AddCommGrpCat.ofHom (CategoryTheory.Sheaf.H.map ((constantFunctor X).map e) (n + 1)) ≫
        (constantSheafCohomologyIsoSingular X B hX n).hom =
      (constantSheafCohomologyIsoSingular X A hX n).hom ≫
        HomologicalComplex.homologyMap (coefficientComplexMap e X) (n + 1) := by
  have : IsIso (HomologicalComplex.homologyMap (globalCochainComparison X B) (n + 1)) :=
    globalCochainComparison_homology_isIso_succ_of_metrizable X B n
  apply (cancel_mono (HomologicalComplex.homologyMap (globalCochainComparison X B) (n + 1))).mp
  rw [Category.assoc, constantSheafCohomologyIsoSingular_global, constantSheafGlobalIso_coefficient,
    Category.assoc, ← HomologicalComplex.homologyMap_comp, globalCochainComparison_coefficient,
    HomologicalComplex.homologyMap_comp, ← Category.assoc, constantSheafCohomologyIsoSingular_global]

/-- A coefficient homomorphism acts pointwise on sections of constant sheaves. -/
theorem sectionValue_constantMap {X : TopCat.{0}} (U : Opens X)
    (t : (TopCat.ConstantSheaf.sheaf X A).obj.obj (op U)) (x : U) :
    TopCat.ConstantSheaf.sectionValue U (((constantFunctor X).map e).hom.app (op U) t) x =
      e (TopCat.ConstantSheaf.sectionValue U t x) := by
  obtain ⟨V, hVU, a, hxV, ha⟩ := exists_unit_restriction X A t x.1 x.2
  have hunit : ((constantFunctor X).map e).hom.app (op V)
      ((TopCat.ConstantSheaf.unit X A).app (op V) a) = (TopCat.ConstantSheaf.unit X B).app (op V) (e a) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (toSheafify_naturality
      (Opens.grothendieckTopology X) ((Functor.const _).map e)) (op V)) a).symm
  have hnat := ConcreteCategory.congr_hom
    (((constantFunctor X).map e).hom.naturality (homOfLE hVU).op) t
  have h₁ : TopCat.ConstantSheaf.sectionValue U t x = a := by
    rw [← TopCat.ConstantSheaf.sectionValue_restrict (homOfLE hVU) t ⟨x.1, hxV⟩, ← ha,
      TopCat.ConstantSheaf.sectionValue_unit]
  rw [h₁, ← TopCat.ConstantSheaf.sectionValue_restrict (homOfLE hVU) _ ⟨x.1, hxV⟩]
  refine (congrArg (fun z => TopCat.ConstantSheaf.sectionValue V z ⟨x.1, hxV⟩) hnat.symm).trans ?_
  change TopCat.ConstantSheaf.sectionValue V (((constantFunctor X).map e).hom.app (op V)
    ((TopCat.ConstantSheaf.sheaf X A).obj.map (homOfLE hVU).op t)) ⟨x.1, hxV⟩ = _
  rw [← ha, hunit, TopCat.ConstantSheaf.sectionValue_unit]

/-- In degree zero, a coefficient homomorphism acts on locally constant functions by
postcomposition. -/
theorem zeroSections_coefficient (X : TopCat.{0}) (s : constantCohomology X A 0) :
    zeroSections X B ((AddCommGrpCat.ofHom (CategoryTheory.Sheaf.H.map
        ((constantFunctor X).map e) 0)) s) =
      (zeroSections X A s).map e.hom := by
  ext x
  have h := CategoryTheory.Sheaf.H.equiv₀_naturality
    (show IsTerminal (⊤ : Opens X) from isTerminalTop) ((constantFunctor X).map e) s
  change globalValue X B (CategoryTheory.Sheaf.H.equiv₀ _ _
    (CategoryTheory.Sheaf.H.map ((constantFunctor X).map e) 0 s)) x =
      e (globalValue X A (CategoryTheory.Sheaf.H.equiv₀ _ _ s) x)
  rw [← h]
  exact sectionValue_constantMap e ⊤ _ ⟨x, trivial⟩

/-- Coefficient postcomposition of the value cocycle of a locally constant function. -/
theorem cyclesMap_coefficient_locallyConstantCocycle (X : TopCat.{0}) (c : LocallyConstant X A) :
    HomologicalComplex.cyclesMap (coefficientComplexMap e X) 0 (locallyConstantCocycle X A c) =
      locallyConstantCocycle X B (c.map e.hom) := by
  apply (AddCommGrpCat.mono_iff_injective ((SingularCochains.complex X B).iCycles 0)).mp
    inferInstance
  have h₁ := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (coefficientComplexMap e X) 0) (locallyConstantCocycle X A c)
  refine h₁.trans ?_
  have hA := ConcreteCategory.congr_hom
    ((SingularCochains.complex X A).liftCycles_i (valueHom X A) 1 (by simp) (by
      ext c
      exact valueCochain_cocycle X A c)) c
  have hB := ConcreteCategory.congr_hom
    ((SingularCochains.complex X B).liftCycles_i (valueHom X B) 1 (by simp) (by
      ext c
      exact valueCochain_cocycle X B c)) (c.map e.hom)
  refine (congrArg (cochainCoefficient e X 0) hA).trans (Eq.trans ?_ hB.symm)
  apply SingularCochains.cochain_ext B 0
  intro σ
  change e (valueCochain X A c _) = valueCochain X B (c.map e.hom) _
  simp only [valueCochain, SingularCochains.cochainFromValues_simplex]
  rfl

end Coefficients

/-- Postcomposition of singular cochains with a coefficient isomorphism. -/
def coefficientMap (X : TopCat.{0}) {A B : AddCommGrpCat.{0}} (e : A ≅ B) :
    SingularCochains.complex X A ⟶ SingularCochains.complex X B :=
  coefficientComplexMap e.hom X

/-- The coefficient map postcomposes cochains with the coefficient isomorphism. -/
theorem coefficientMap_apply (X : TopCat.{0}) {A B : AddCommGrpCat.{0}} (e : A ≅ B)
    (n : ℕ) (c : (SingularCochains.complex X A).X n)
    (z : (SingularCochains.chains X).X n) :
    (show SingularCochains.Cochains X B n from (coefficientMap X e).f n c) z =
      e.hom ((show SingularCochains.Cochains X A n from c) z) :=
  rfl

/-- The comparison with singular cohomology is natural in the coefficient group. -/
theorem comparison_coefficient (X : TopCat.{0}) {A B : AddCommGrpCat.{0}} (e : A ≅ B)
    (hX : LocallyContractibleSpace X) [MetrizableSpace X] (r : ℕ) :
    AddCommGrpCat.ofHom (CategoryTheory.Sheaf.H.map
      ((CategoryTheory.constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map e.hom) r) ≫
      (comparison X B hX r).hom =
      (comparison X A hX r).hom ≫ HomologicalComplex.homologyMap (coefficientMap X e) r := by
  cases r with
  | zero =>
      ext s
      change (zeroComparison X B hX).hom _ = HomologicalComplex.homologyMap
        (coefficientMap X e) 0 ((zeroComparison X A hX).hom s)
      rw [zeroComparison_value, zeroComparison_value]
      refine (congrArg (fun c => (SingularCochains.complex X B).homologyπ 0
        (locallyConstantCocycle X B c)) (zeroSections_coefficient e.hom X s)).trans ?_
      rw [← cyclesMap_coefficient_locallyConstantCocycle]
      exact (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
        (coefficientMap X e) 0) _).symm
  | succ n =>
      exact constantSheafCohomologyIsoSingular_coefficient e.hom X hX n


end SingularComparison

section Cofinal

/-- Cofinal lift-and-kill criterion: if every neighbourhood contains a smaller one on which the
evaluation is bijective, the induced map out of the stalk is an isomorphism. -/
theorem cofinalEvaluation_isIso {X : TopCat.{u}}
    (F : TopCat.Presheaf AddCommGrpCat.{u} X) (x : X) (A : AddCommGrpCat.{u})
    (D : CompatibleNeighborhoodEvaluation F x A)
    (hlocal : ∀ (U : Opens X) (_hx : x ∈ U),
      ∃ (V : Opens X) (_hVU : V ≤ U) (hxV : x ∈ V), Function.Bijective (D.app ⟨V, hxV⟩)) :
    IsIso (CompatibleNeighborhoodEvaluation.stalkMap F x A D) :=
  CompatibleNeighborhoodEvaluation.stalkMap_isIso_of_cofinal F x A D hlocal

/-- In positive degree, a cofinal supply of neighbourhoods on which restriction to the fibre is
bijective makes the canonical stalk-to-fibre map an isomorphism. -/
theorem positiveCofinal_isIso {X Y : TopCat.{u}} (f : X ⟶ Y) (y : Y)
    [T2Space X] [T1Space Y] (A : AddCommGrpCat.{u})
    (I : InjectiveResolution (TopCat.ConstantSheaf.sheaf X A)) (n : ℕ)
    (hlocal : ∀ (U : Opens Y) (_hy : y ∈ U),
      ∃ (V : Opens Y) (_hVU : V ≤ U) (hyV : y ∈ V),
        Function.Bijective
          (cohomologyEvaluation (fibreInclusion f y)
            (fibreInclusion_isClosedMap f y) (fibreInclusion_finite_fibres f y)
            (TopCat.ConstantSheaf.pushforwardHom A (fibreInclusion f y))
            ((Opens.map f).obj V)
            (fibre_mem_preimage (fibreInclusion f y) f y
              (map_fibreInclusion f y) V hyV) (n + 1))) :
    IsIso (canonicalStalkToFibrePositive f y A I n) :=
  canonicalStalkToFibrePositive_isIso_of_cofinal_bijective f y A I n hlocal

end Cofinal

/-! ## The identity pushforward of a constant sheaf -/

section IdentityPushforward

/-- The canonical map `A_X ⟶ (𝟙 X)_* A_X` is bijective on the sections over every open set: it
preserves the values of sections, which determine them. -/
private theorem pushforwardHom_id_app_bijective (X : TopCat.{0}) (A : AddCommGrpCat.{0})
    (U : (Opens X)ᵒᵖ) :
    Function.Bijective ((TopCat.ConstantSheaf.pushforwardHom A (𝟙 X)).hom.app U) := by
  constructor
  · intro s t hst
    apply TopCat.Presheaf.section_ext (TopCat.ConstantSheaf.sheaf X A) U.unop s t
    intro x hx
    apply (TopCat.ConstantSheaf.stalkEquiv X A x).injective
    have h₁ := ConstantCohomologyNaturality.sectionValue_pushforwardHom (𝟙 X) A U.unop s ⟨x, hx⟩
    have h₂ := ConstantCohomologyNaturality.sectionValue_pushforwardHom (𝟙 X) A U.unop t ⟨x, hx⟩
    change TopCat.ConstantSheaf.sectionValue U.unop s ⟨x, hx⟩ =
      TopCat.ConstantSheaf.sectionValue U.unop t ⟨x, hx⟩
    exact h₁.symm.trans ((congrArg (fun r => TopCat.ConstantSheaf.sectionValue _ r ⟨x, hx⟩) hst).trans h₂)
  · intro t
    refine ⟨t, ?_⟩
    apply TopCat.Presheaf.section_ext (TopCat.ConstantSheaf.sheaf X A) _ _ t
    intro x hx
    apply (TopCat.ConstantSheaf.stalkEquiv X A x).injective
    exact ConstantCohomologyNaturality.sectionValue_pushforwardHom (𝟙 X) A U.unop t ⟨x, hx⟩

/-- The canonical map `A_X ⟶ (𝟙 X)_* A_X` is an isomorphism of sheaves. -/
theorem pushforwardHom_id_isIso (X : TopCat.{0}) (A : AddCommGrpCat.{0}) :
    IsIso (TopCat.ConstantSheaf.pushforwardHom A (𝟙 X)) := by
  have : ∀ U, IsIso ((TopCat.ConstantSheaf.pushforwardHom A (𝟙 X)).hom.app U) := fun U =>
    (ConcreteCategory.isIso_iff_bijective _).mpr (pushforwardHom_id_app_bijective X A U)
  have : IsIso (TopCat.ConstantSheaf.pushforwardHom A (𝟙 X)).hom := NatIso.isIso_of_isIso_app _
  have : IsIso ((sheafToPresheaf _ _).map (TopCat.ConstantSheaf.pushforwardHom A (𝟙 X))) :=
    inferInstanceAs (IsIso (TopCat.ConstantSheaf.pushforwardHom A (𝟙 X)).hom)
  exact isIso_of_fully_faithful (sheafToPresheaf _ _) _

end IdentityPushforward

/-! ## Degree-zero classes on a neighbourhood of a finite closed subspace -/

section NeighborhoodDegreeZero

/-- A degree-zero class on a neighbourhood `V` of a finite closed subspace `i : T → X`,
restricted to the subspace, is the class of a global section `g₀` of `G` as soon as the section
of `i_* G` over `V` that it represents is `g₀`. -/
theorem neighborhoodCohomologyEquiv_zero_eq {T X : TopCat.{0}} [T2Space T] (i : T ⟶ X)
    (hi : IsClosedMap i) (hfinite : ∀ x : X, (i ⁻¹' ({x} : Set X)).Finite)
    (V : Opens X) (hV : ∀ t : T, i t ∈ V)
    {F : TopCat.Sheaf AddCommGrpCat.{0} X} {G : TopCat.Sheaf AddCommGrpCat.{0} T}
    (κ : F ⟶ (TopCat.Sheaf.pushforward AddCommGrpCat.{0} i).obj G)
    (φ : TopCat.Sheaf.OpenRestriction.freeOpen V ⟶ F) (g₀ : G.obj.obj (op ⊤))
    (h : CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.sectionsEquiv i V hV G
      (κ.hom.app (op V) (TopCat.Sheaf.OpenRestriction.freeHomEquiv V F φ)) = g₀) :
    CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.neighborhoodCohomologyEquiv i V hV hi hfinite G 0
        (CategoryTheory.Abelian.Ext.mk₀ (φ ≫ κ)) =
      (CategoryTheory.Sheaf.H.equiv₀ G (isTerminalTop : IsTerminal (⊤ : Opens T))).symm g₀ := by
  have := (TopCat.FiniteClosedPushforward.pushforward_preservesFiniteLimitsAndColimits i hi hfinite).1
  have := TopCat.FiniteClosedPushforward.pushforward_preservesFiniteColimits i hi hfinite
  -- the class `(H.equiv₀ G).symm g₀` is `mk₀ ψ` for the morphism `ψ : ℤ_T ⟶ G` with section `g₀`
  let x : CategoryTheory.Sheaf.H.{0} G 0 :=
    (CategoryTheory.Sheaf.H.equiv₀ G (isTerminalTop : IsTerminal (⊤ : Opens T))).symm g₀
  let ψ : TopCat.ConstantSheaf.integralSheaf T ⟶ G :=
    @CategoryTheory.Abelian.Ext.addEquiv₀ (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}) _ _
      (IsGrothendieckAbelian.hasExt _) _ _ x
  have hmk : (CategoryTheory.Sheaf.H.equiv₀ G (isTerminalTop : IsTerminal (⊤ : Opens T))).symm g₀ =
      CategoryTheory.Abelian.Ext.mk₀ ψ :=
    (CategoryTheory.Abelian.Ext.mk₀_addEquiv₀_apply x).symm
  have hψval : TopCat.ConstantSheaf.integralHomGlobalEquiv T G ψ = g₀ := by
    change CategoryTheory.Sheaf.H.equiv₀ G (isTerminalTop : IsTerminal (⊤ : Opens T))
      ((CategoryTheory.Sheaf.H.equiv₀ G (isTerminalTop : IsTerminal (⊤ : Opens T))).symm g₀) = g₀
    exact AddEquiv.apply_symm_apply _ _
  have hnhe : CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.neighborhoodHomEquiv i V hV G ψ =
      φ ≫ κ := by
    apply (TopCat.Sheaf.OpenRestriction.freeHomEquiv V _).injective
    apply (CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.sectionsEquiv i V hV G).injective
    exact (CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.neighborhoodHomEquiv_sections i V hV G _).trans
      (hψval.trans (h.symm.trans (congrArg
        (CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.sectionsEquiv i V hV G)
        (TopCat.Sheaf.OpenRestriction.freeHomEquiv_naturality V φ κ).symm)))
  have key : CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.neighborhoodCohomologyForward i V hV hi
      hfinite G 0 (CategoryTheory.Abelian.Ext.mk₀ ψ) =
      CategoryTheory.Abelian.Ext.mk₀ (φ ≫ κ) := by
    change CategoryTheory.Abelian.Ext.ExactFunctorComparison.map
      (TopCat.Sheaf.pushforward AddCommGrpCat.{0} i)
      (CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.neighborhoodUnit i V hV) G 0
      (CategoryTheory.Abelian.Ext.mk₀ _) = _
    exact (CategoryTheory.Abelian.Ext.ExactFunctorComparison.map_mk₀ _ _ _).trans
      (congrArg CategoryTheory.Abelian.Ext.mk₀
        ((CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.neighborhoodUnit_comp i V hV _).trans hnhe))
  have e₁ : CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.neighborhoodCohomologyEquiv i V hV hi
      hfinite G 0 (CategoryTheory.Abelian.Ext.mk₀ (φ ≫ κ)) =
      CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.neighborhoodCohomologyEquiv i V hV hi hfinite G 0
        (CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.neighborhoodCohomologyForward i V hV hi
          hfinite G 0 (CategoryTheory.Abelian.Ext.mk₀ ψ)) :=
    congrArg _ key.symm
  have e₂ : CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.neighborhoodCohomologyEquiv i V hV hi
      hfinite G 0 (CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.neighborhoodCohomologyForward i V hV
        hi hfinite G 0 (CategoryTheory.Abelian.Ext.mk₀ ψ)) =
      (CategoryTheory.Abelian.Ext.mk₀ ψ : CategoryTheory.Sheaf.H.{0} G 0) := by
    exact (CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.neighborhoodCohomologyEquiv i V hV hi
      hfinite G 0).apply_symm_apply (CategoryTheory.Abelian.Ext.mk₀ ψ)
  exact e₁.trans (e₂.trans hmk.symm)

end NeighborhoodDegreeZero

end ConstantCohomologyNaturality

end
