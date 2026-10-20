/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.CategoryTheory.Sites.Leray.FibreStalkEvaluation.ConstantPointFibre
import Lib.CategoryTheory.Sites.Leray.FibreStalkEvaluation.OpenRestrictionComposition
import Mathlib.Topology.Homotopy.LocallyContractible
import Lib.Topology.Homotopy.LocalCollapse.Retraction

/-!
# Cofinal retractions of preimages onto a point fibre

For a continuous `f : X → Y` and a point `p`, suppose a family of open neighbourhoods `V_ε` of
`p` is cofinal, that their complete preimages are homeomorphic to the tubes `{ρ < ε}` of a space
`Z` and the point fibre to the zero set `{ρ = 0}`, compatibly with the actual inclusions, and
that `ρ` admits a compatible retraction (`CompatibleRetraction`).  Transporting the
retractions through these homeomorphisms gives, for each small `ε`, a strong deformation
retraction of `f⁻¹(V_ε)` onto `f⁻¹{p}` whose homotopy inverse is the literal inclusion
(`cofinalRetractions_of_tubes`), nested and compatible for `ε ≤ δ` because all of them are
restrictions of one homotopy (`CompatibleFibreRetractions`).  With metrizability and bases of
contractible open neighbourhoods of the fibre and of the preimages, this is the cofinal criterion
used for the stalk evaluation (`CofinalRetractions`, `CompatibleFibreRetractions.metricComparison`).

## Main definitions

* `Geometry.Toric.A2.CofinalRetractions`: the inclusion form of the cofinal criterion.
* `Geometry.Toric.A2.CompatibleFibreRetractions`: compatible strong retractions of the
  preimages of a cofinal family onto the point fibre.
* `Geometry.Toric.A2.cofinalRetractions_of_tubes`: transport of a compatible retraction of the
  tubes through homeomorphisms commuting with the inclusions.
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre

set_option linter.unusedVariables false in
/-- The inclusion form of the cofinal criterion: the point fibre is metrizable and has a basis
of contractible open neighbourhoods, and every neighbourhood of `p` contains one whose preimage
has the same properties and is homotopy equivalent to the fibre with the literal inclusion as
homotopy inverse. -/
structure CofinalRetractions {X Y : TopCat.{0}} (f : X ⟶ Y) (p : Y) : Prop where
  fibre_lc : LocallyContractibleSpace (Fibre f p)
  fibre_metric : MetrizableSpace (Fibre f p)
  fibre_contractible_basis : ∀ (x : Fibre f p) (U : Opens (Fibre f p)), x∈U →
    ∃ V : Opens (Fibre f p), x∈V ∧ V≤U ∧ ContractibleSpace V
  cofinal : ∀ U : Opens Y, p∈U → ∃ (V : Opens Y) (hVU : V≤U) (hpV : p∈V),
    MetrizableSpace ((Opens.map f).obj V) ∧ LocallyContractibleSpace ((Opens.map f).obj V) ∧
    (∀ (x : (Opens.map f).obj V) (A : Opens ((Opens.map f).obj V)), x∈A →
      ∃ B : Opens ((Opens.map f).obj V), x∈B ∧ B≤A ∧ ContractibleSpace B) ∧
    ∃ e : ((Opens.map f).obj V) ≃ₕ Fibre f p,
      e.symm.toFun = (induced (fibreInclusion f p) ((Opens.map f).obj V)
        (fibre_mem_preimage _ _ _ (map_fibreInclusion _ _) V hpV)).hom

/-- Compatible strong deformation retractions of the preimages of a cofinal family of
neighbourhoods `neighbourhood ε` of `p` onto the point fibre, nested in `ε`. -/
structure CompatibleFibreRetractions {X Y : TopCat.{0}} (f : X ⟶ Y) (p : Y) where
  bound : ℝ
  bound_pos : 0<bound
  neighbourhood : ℝ → Opens Y
  contains : ∀ ε, 0<ε → ε<bound → p∈neighbourhood ε
  cofinal : ∀ U : Opens Y, p∈U → ∀ δ, 0<δ → ∃ ε, 0<ε ∧ ε < min δ bound ∧ neighbourhood ε≤U
  nested : ∀ ε δ, 0<ε → ε≤δ → δ<bound → (Opens.map f).obj (neighbourhood ε)≤(Opens.map f).obj (neighbourhood δ)
  retraction : ∀ ε (hε : 0<ε) (hR : ε<bound),
    StrongRetraction (induced (fibreInclusion f p) ((Opens.map f).obj (neighbourhood ε))
      (fibre_mem_preimage _ _ _ (map_fibreInclusion _ _) _ (contains ε hε hR))).hom
  compatible_map : ∀ ε δ (hε : 0<ε) (hεδ : ε≤δ) (hδ : δ<bound)
    (x : (Opens.map f).obj (neighbourhood ε)),
    (retraction δ (lt_of_lt_of_le hε hεδ) hδ).map ⟨x.1,nested ε δ hε hεδ hδ x.2⟩ =
    (retraction ε hε (lt_of_le_of_lt hεδ hδ)).map x
  compatible_homotopy : ∀ ε δ (hε : 0<ε) (hεδ : ε≤δ) (hδ : δ<bound) t
    (x : (Opens.map f).obj (neighbourhood ε)),
    ((retraction δ (lt_of_lt_of_le hε hεδ) hδ).homotopy (t,⟨x.1,nested ε δ hε hεδ hδ x.2⟩)).1 =
    ((retraction ε hε (lt_of_le_of_lt hεδ hδ)).homotopy (t,x)).1

section Tubes

/-- The data of tubes homeomorphic to the preimages of a cofinal family, compatibly with the
inclusions. -/
structure TubeData {X Y : TopCat.{0}} (f : X ⟶ Y) (p : Y) {Z : Type} [TopologicalSpace Z]
    (ρ : C(Z,ℝ)) (R : CompatibleRetraction ρ) (κ : C(Z,X)) (V : ℝ → Opens Y) where
  hp : ∀ ε, 0<ε → ε<R.bound → p∈V ε
  e0 : {z : Z // ρ z=0} ≃ₜ Fibre f p
  he0 : ∀ z, (e0 z).1=κ z.1
  e : ∀ ε : ℝ, 0<ε → ε<R.bound → {z : Z // ρ z<ε} ≃ₜ ((Opens.map f).obj (V ε))
  he : ∀ ε hε hR z, (e ε hε hR z).1=κ z.1

namespace TubeData

variable {X Y : TopCat.{0}} {f : X ⟶ Y} {p : Y} {Z : Type} [TopologicalSpace Z]
  {ρ : C(Z,ℝ)} {R : CompatibleRetraction ρ} {κ : C(Z,X)} {V : ℝ → Opens Y}
  (T : TubeData f p ρ R κ V)

/-- The induced inclusion of the fibre into the preimage of `V ε`. -/
abbrev inclusion (ε : ℝ) (hε : 0<ε) (hR : ε<R.bound) :
    C(Fibre f p, (Opens.map f).obj (V ε)) :=
  (induced (fibreInclusion f p) ((Opens.map f).obj (V ε))
    (fibre_mem_preimage _ _ _ (map_fibreInclusion _ _) _ (T.hp ε hε hR))).hom

theorem inclusion_val (ε : ℝ) (hε : 0<ε) (hR : ε<R.bound) (w : Fibre f p) :
    (T.inclusion ε hε hR w).1 = w.1 := rfl

/-- The inverse homeomorphism is determined by the underlying point. -/
theorem symm_e_eq (ε : ℝ) (hε : 0<ε) (hR : ε<R.bound) (x : (Opens.map f).obj (V ε))
    (z : {z : Z // ρ z<ε}) (h : x.1 = κ z.1) : (T.e ε hε hR).symm x = z := by
  rw [Homeomorph.symm_apply_eq]
  refine Subtype.ext ?_
  rw [T.he, h]

/-- Every fibre point is the image of a zero point with the same underlying point. -/
theorem exists_zero_eq (w : Fibre f p) : ∃ z : {z : Z // ρ z=0}, T.e0 z = w ∧ w.1 = κ z.1 :=
  ⟨T.e0.symm w, T.e0.apply_symm_apply w, by rw [← T.he0, T.e0.apply_symm_apply]⟩

/-- The transported retraction of the preimage of `V ε` onto the fibre. -/
def map (ε : ℝ) (hε : 0<ε) (hR : ε<R.bound) :
    C((Opens.map f).obj (V ε), Fibre f p) :=
  ⟨fun x => T.e0 (R.retraction ε ⟨hε, le_of_lt hR⟩ ((T.e ε hε hR).symm x)),
    T.e0.continuous.comp ((R.retraction ε ⟨hε, le_of_lt hR⟩).continuous.comp
      (T.e ε hε hR).symm.continuous)⟩

theorem map_val (ε : ℝ) (hε : 0<ε) (hR : ε<R.bound) (x : (Opens.map f).obj (V ε))
    (z : {z : Z // ρ z<ε}) (h : x.1 = κ z.1) :
    (T.map ε hε hR x).1 = κ (R.homotopy (1, z.1)) := by
  show (T.e0 (R.retraction ε ⟨hε, le_of_lt hR⟩ ((T.e ε hε hR).symm x))).1 = _
  rw [T.symm_e_eq ε hε hR x z h, T.he0]
  rfl

/-- The transported homotopy from the inclusion of the retraction to the identity. -/
def homotopyMap (ε : ℝ) (hε : 0<ε) (hR : ε<R.bound) :
    C(unitInterval × (Opens.map f).obj (V ε), (Opens.map f).obj (V ε)) :=
  ⟨fun q => T.e ε hε hR (R.tubeHomotopy ε ⟨hε, le_of_lt hR⟩ (q.1, (T.e ε hε hR).symm q.2)),
    (T.e ε hε hR).continuous.comp ((R.tubeHomotopy ε ⟨hε, le_of_lt hR⟩).continuous.comp
      (continuous_fst.prodMk ((T.e ε hε hR).symm.continuous.comp continuous_snd)))⟩

theorem homotopyMap_val (ε : ℝ) (hε : 0<ε) (hR : ε<R.bound) (t : unitInterval)
    (x : (Opens.map f).obj (V ε)) (z : {z : Z // ρ z<ε}) (h : x.1 = κ z.1) :
    (T.homotopyMap ε hε hR (t, x)).1 = κ (R.homotopy (unitInterval.symm t, z.1)) := by
  show (T.e ε hε hR (R.tubeHomotopy ε ⟨hε, le_of_lt hR⟩ (t, (T.e ε hε hR).symm x))).1 = _
  rw [T.symm_e_eq ε hε hR x z h, T.he]
  rfl

theorem symm_e_self (ε : ℝ) (hε : 0<ε) (hR : ε<R.bound) (x : (Opens.map f).obj (V ε)) :
    x.1 = κ ((T.e ε hε hR).symm x).1 := by
  rw [← T.he ε hε hR, Homeomorph.apply_symm_apply]

/-- The transported strong retraction of the preimage of `V ε` onto the fibre. -/
def retraction (ε : ℝ) (hε : 0<ε) (hR : ε<R.bound) :
    StrongRetraction (T.inclusion ε hε hR) where
  map := T.map ε hε hR
  retract := by
    refine ContinuousMap.ext fun w => ?_
    obtain ⟨z0, hz0, hw⟩ := T.exists_zero_eq w
    show T.e0 (R.retraction ε ⟨hε, le_of_lt hR⟩ ((T.e ε hε hR).symm (T.inclusion ε hε hR w))) = w
    rw [T.symm_e_eq ε hε hR _ ⟨z0.1, by rw [z0.2]; exact hε⟩ hw]
    have : R.retraction ε ⟨hε, le_of_lt hR⟩ ⟨z0.1, by rw [z0.2]; exact hε⟩ = z0 :=
      Subtype.ext (R.fixes 1 z0.1 z0.2)
    rw [this, hz0]
  homotopy :=
    { toFun := T.homotopyMap ε hε hR
      continuous_toFun := (T.homotopyMap ε hε hR).continuous
      map_zero_left := fun x => by
        refine Subtype.ext ?_
        rw [T.homotopyMap_val ε hε hR 0 x ((T.e ε hε hR).symm x) (T.symm_e_self ε hε hR x)]
        show _ = (T.map ε hε hR x).1
        rw [T.map_val ε hε hR x ((T.e ε hε hR).symm x) (T.symm_e_self ε hε hR x),
          unitInterval.symm_zero]
      map_one_left := fun x => by
        show T.e ε hε hR (R.tubeHomotopy ε ⟨hε, le_of_lt hR⟩ (1, (T.e ε hε hR).symm x)) = x
        rw [(R.tubeHomotopy ε ⟨hε, le_of_lt hR⟩).apply_one, ContinuousMap.id_apply,
          Homeomorph.apply_symm_apply] }
  fixed := fun t w => by
    obtain ⟨z0, hz0, hw⟩ := T.exists_zero_eq w
    refine Subtype.ext ?_
    show (T.homotopyMap ε hε hR (t, T.inclusion ε hε hR w)).1 = w.1
    rw [T.homotopyMap_val ε hε hR t _ ⟨z0.1, by rw [z0.2]; exact hε⟩ hw, R.fixes _ z0.1 z0.2, hw]

include T in
/-- The preimages are nested: `f⁻¹(V ε) ⊆ f⁻¹(V δ)` for `ε ≤ δ`. -/
theorem preimage_nested (ε δ : ℝ) (hε : 0<ε) (hεδ : ε≤δ) (hδ : δ<R.bound) :
    (Opens.map f).obj (V ε) ≤ (Opens.map f).obj (V δ) := by
  intro x hx
  obtain ⟨z, hz⟩ := (T.e ε hε (lt_of_le_of_lt hεδ hδ)).surjective ⟨x, hx⟩
  have h1 : x = κ z.1 := by
    rw [← T.he ε hε (lt_of_le_of_lt hεδ hδ) z, hz]
  have h2 := (T.e δ (lt_of_lt_of_le hε hεδ) hδ ⟨z.1, lt_of_lt_of_le z.2 hεδ⟩).2
  rw [T.he δ (lt_of_lt_of_le hε hεδ) hδ] at h2
  rw [h1]
  exact h2

end TubeData

end Tubes

def cofinalRetractions_of_tubes {X Y : TopCat.{0}} {Z : Type} [TopologicalSpace Z]
  (f : X ⟶ Y) (p : Y) (ρ : C(Z,ℝ)) (R : CompatibleRetraction ρ)
  (κ : C(Z,X)) (V : ℝ → Opens Y)
  (hp : ∀ ε, 0<ε → ε<R.bound → p∈V ε)
  (hV : ∀ U : Opens Y, p∈U → ∀ δ : ℝ, 0<δ → ∃ ε : ℝ, 0<ε ∧ ε < min δ R.bound ∧ V ε≤U)
  (e0 : {z : Z // ρ z=0} ≃ₜ Fibre f p) (he0 : ∀ z, (e0 z).1=κ z.1)
  (e : ∀ ε : ℝ, 0<ε → ε<R.bound → {z : Z // ρ z<ε} ≃ₜ ((Opens.map f).obj (V ε)))
  (he : ∀ ε hε hR z, (e ε hε hR z).1=κ z.1) : CompatibleFibreRetractions f p :=
  let T : TubeData f p ρ R κ V := ⟨hp, e0, he0, e, he⟩
  { bound := R.bound
    bound_pos := R.bound_pos
    neighbourhood := V
    contains := hp
    cofinal := hV
    nested := fun ε δ hε hεδ hδ => T.preimage_nested ε δ hε hεδ hδ
    retraction := fun ε hε hR => T.retraction ε hε hR
    compatible_map := fun ε δ hε hεδ hδ x => by
      refine Subtype.ext ?_
      have hx := T.symm_e_self ε hε (lt_of_le_of_lt hεδ hδ) x
      show (T.map δ _ hδ _).1 = (T.map ε hε _ x).1
      rw [T.map_val ε hε _ x _ hx,
        T.map_val δ _ hδ _ ⟨((T.e ε hε (lt_of_le_of_lt hεδ hδ)).symm x).1,
          lt_of_lt_of_le ((T.e ε hε (lt_of_le_of_lt hεδ hδ)).symm x).2 hεδ⟩ hx]
    compatible_homotopy := fun ε δ hε hεδ hδ t x => by
      have hx := T.symm_e_self ε hε (lt_of_le_of_lt hεδ hδ) x
      show (T.homotopyMap δ _ hδ (t, _)).1 = (T.homotopyMap ε hε _ (t, x)).1
      rw [T.homotopyMap_val ε hε _ t x _ hx,
        T.homotopyMap_val δ _ hδ t _ ⟨((T.e ε hε (lt_of_le_of_lt hεδ hδ)).symm x).1,
          lt_of_lt_of_le ((T.e ε hε (lt_of_le_of_lt hεδ hδ)).symm x).2 hεδ⟩ hx] }

theorem cofinalRetractions_of_tubes_value {X Y : TopCat.{0}} {Z : Type} [TopologicalSpace Z]
  (f : X ⟶ Y) (p : Y) (ρ : C(Z,ℝ)) (R : CompatibleRetraction ρ)
  (κ : C(Z,X)) (V : ℝ → Opens Y)
  (hp : ∀ ε, 0<ε → ε<R.bound → p∈V ε)
  (hV : ∀ U : Opens Y, p∈U → ∀ δ : ℝ, 0<δ → ∃ ε : ℝ, 0<ε ∧ ε < min δ R.bound ∧ V ε≤U)
  (e0 : {z : Z // ρ z=0} ≃ₜ Fibre f p) (he0 : ∀ z, (e0 z).1=κ z.1)
  (e : ∀ ε : ℝ, 0<ε → ε<R.bound → {z : Z // ρ z<ε} ≃ₜ ((Opens.map f).obj (V ε)))
  (he : ∀ ε hε hR z, (e ε hε hR z).1=κ z.1) :
  let K := cofinalRetractions_of_tubes f p ρ R κ V hp hV e0 he0 e he
  K.bound=R.bound ∧ K.neighbourhood=V ∧
  ∀ ε (hε : 0<ε) (hK : ε<K.bound) (hR : ε<R.bound) (x : (Opens.map f).obj (K.neighbourhood ε))
    (z : {z : Z // ρ z<ε}), x.1=(e ε hε hR z).1 →
    ((K.retraction ε hε hK).map x).1=κ (R.homotopy (1,z.1)) ∧
    ∀ t : unitInterval, ((K.retraction ε hε hK).homotopy (t,x)).1=κ (R.homotopy (unitInterval.symm t,z.1)) := by
  intro K
  refine ⟨rfl, rfl, fun ε hε hK hR x z hx => ?_⟩
  have hx' : x.1 = κ z.1 := by rw [hx, he]
  let T : TubeData f p ρ R κ V := ⟨hp, e0, he0, e, he⟩
  exact ⟨T.map_val ε hε hR x z hx', fun t => T.homotopyMap_val ε hε hR t x z hx'⟩

/-- Bases of contractible open neighbourhoods transport along homeomorphisms. -/
theorem contractible_basis_of_homeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y)
    (hX : ∀ (x : X) (U : Opens X), x ∈ U → ∃ V : Opens X, x ∈ V ∧ V ≤ U ∧ ContractibleSpace V) :
    ∀ (y : Y) (U : Opens Y), y ∈ U → ∃ V : Opens Y, y ∈ V ∧ V ≤ U ∧ ContractibleSpace V := by
  intro y U hy
  obtain ⟨V, hxV, hVU, hVc⟩ := hX (h.symm y) ⟨h ⁻¹' U, U.isOpen.preimage h.continuous⟩
    (by show h (h.symm y) ∈ U; rwa [h.apply_symm_apply])
  refine ⟨⟨h '' V, h.isOpenMap V V.isOpen⟩, ⟨h.symm y, hxV, h.apply_symm_apply y⟩, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact hVU hv
  · exact (h.image (V : Set X)).symm.contractibleSpace

theorem CompatibleFibreRetractions.metricComparison {X Y : TopCat.{0}} (f : X ⟶ Y) (p : Y)
  (K : CompatibleFibreRetractions f p)
  (hf : MetrizableSpace (Fibre f p) ∧ LocallyContractibleSpace (Fibre f p))
  (ht : ∀ ε, 0<ε → ε<K.bound → MetrizableSpace ((Opens.map f).obj (K.neighbourhood ε)) ∧
    LocallyContractibleSpace ((Opens.map f).obj (K.neighbourhood ε)))
  (hf_basis : ∀ (x : Fibre f p) (U : Opens (Fibre f p)), x∈U →
    ∃ V : Opens (Fibre f p), x∈V ∧ V≤U ∧ ContractibleSpace V)
  (ht_basis : ∀ ε, 0<ε → ε<K.bound →
    ∀ (x : (Opens.map f).obj (K.neighbourhood ε))
      (U : Opens ((Opens.map f).obj (K.neighbourhood ε))), x∈U →
      ∃ V : Opens ((Opens.map f).obj (K.neighbourhood ε)),
        x∈V ∧ V≤U ∧ ContractibleSpace V) : CofinalRetractions f p where
  fibre_lc := hf.2
  fibre_metric := hf.1
  fibre_contractible_basis := hf_basis
  cofinal U hU := by
    obtain ⟨ε, hε, hεb, hVU⟩ := K.cofinal U hU K.bound K.bound_pos
    have hR : ε < K.bound := lt_of_lt_of_le hεb (min_le_right _ _)
    refine ⟨K.neighbourhood ε, hVU, K.contains ε hε hR, (ht ε hε hR).1, (ht ε hε hR).2,
      ht_basis ε hε hR, ?_⟩
    let S := K.retraction ε hε hR
    refine ⟨{ toFun := S.map
              invFun := (induced (fibreInclusion f p) ((Opens.map f).obj (K.neighbourhood ε))
                (fibre_mem_preimage _ _ _ (map_fibreInclusion _ _) _ (K.contains ε hε hR))).hom
              left_inv := ⟨S.homotopy⟩
              right_inv := by rw [S.retract] }, rfl⟩

end Geometry.Toric.A2
