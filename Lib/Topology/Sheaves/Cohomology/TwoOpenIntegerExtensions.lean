/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Topology.Sheaves.Cohomology.IntegerExtensions
public import Lib.Topology.Sheaves.Cohomology.ParabolicFiniteAlgebra
public import Lib.Topology.Sheaves.SingularCochainSheaf.Vanishing

/-!
# Two local lifts of an extension and their difference

Let `L` carry two-open parabolic data and let `0 → L → A → ℤ_U → 0` be an extension.  On each
piece `Vₛ` the trivialization identifies `L` with the constant sheaf `M`, whose positive-degree
cohomology vanishes because `Vₛ` is contractible, locally contractible and metrizable; so `1`
lifts to sections `tₛ ∈ A(Vₛ)` (Hatcher, *Algebraic Topology*, §3.1, Ex. 3.1.17 for
contractible spaces; Bredon, *Sheaf Theory*, III.1).  On each overlap component `Oₖ` the
difference `t₀ - t₁` lies in `L(Oₖ)`, and its first coordinate is a cochain `c ∈ M³`.  Changing the
lifts by the constant sections `a₀, a₁` changes `c` by the two-open coboundary `(a₀ - T_k a₁)_k`.
This is the degree-one Mayer–Vietoris construction on one chosen extension.

## Main definitions

* `TopCat.Sheaf.Parabolic.TwoOpenLiftDifference`: two lifts and the sections of `L` on the
  overlap components given by their difference, with its cochain.

## Main results

* `TopCat.Sheaf.Parabolic.twoOpenLifts`, `integerExtensionTwoOpenDifference`.
* `TopCat.Sheaf.Parabolic.integerExtensionTwoOpenDifference_change`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped ContinuousMap
open TopCat.Sheaf.OpenRestriction
universe u

namespace TopCat.Sheaf.Parabolic

/-- Two lifts of `1` over the two pieces, and the sections of `L` over the three overlap
components whose images are the differences of the restricted lifts. -/
structure TwoOpenLiftDifference {X : TopCat.{0}} (U : Opens X)
    {M : Type} [AddCommGroup M] (ρ : FreeGroup (Fin 2) →* Multiplicative (M ≃+ M))
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U)) (D : TwoOpenParabolicData U L ρ)
    (E : IntegerExtension L) where
  lift : ∀ s, E.Lift (D.geometry.piece s)
  difference : ∀ k, Sections L (D.geometry.overlap k)
  injection_difference : ∀ k, E.injection.hom.app (op (D.geometry.overlap k)) (difference k) =
    sectionRestrict E.middle (D.geometry.overlap_le k 0) (lift 0).value -
      sectionRestrict E.middle (D.geometry.overlap_le k 1) (lift 1).value

/-- The cochain `c ∈ M³` of first coordinates of the three differences. -/
def TwoOpenLiftDifference.cochain {X : TopCat.{0}} {U : Opens X}
    {M : Type} [AddCommGroup M] {ρ : FreeGroup (Fin 2) →* Multiplicative (M ≃+ M)}
    {L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U)} {D : TwoOpenParabolicData U L ρ}
    {E : IntegerExtension L} (d : TwoOpenLiftDifference U ρ L D E) : Fin 3 → M :=
  fun k => D.coefficients.coordinate 0 (D.geometry.overlap k)
    (D.geometry.overlap_le k 0) (D.geometry.overlap_connected k) (d.difference k)

/-- The first map of a short exact sequence of sheaves is injective on sections. -/
private theorem sections_injective {X : TopCat.{0}}
    {T : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} X)} (hT : T.ShortExact) (W : Opens X) :
    Function.Injective (T.f.hom.app (op W)) := by
  have : Mono T.f.hom :=
    (CategoryTheory.Sheaf.Hom.mono_iff_presheaf_mono
      (Opens.grothendieckTopology X) AddCommGrpCat T.f).mp hT.mono_f
  exact (AddCommGrpCat.mono_iff_injective _).1 inferInstance

/-- A section of the middle term killed by the second map comes from the first term. -/
private theorem exists_sections_eq {X : TopCat.{0}}
    {T : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} X)} (hT : T.ShortExact) (W : Opens X)
    (y : T.X₂.obj.obj (op W)) (hy : T.g.hom.app (op W) y = 0) :
    ∃ x : T.X₁.obj.obj (op W), T.f.hom.app (op W) x = y := by
  let F := TopCat.Sheaf.forget AddCommGrpCat.{0} X
  let E := (CategoryTheory.evaluation (Opens X)ᵒᵖ AddCommGrpCat.{0}).obj (op W)
  have : Mono T.f := hT.mono_f
  have hF : (T.map F).Exact :=
    hT.exact.map_of_mono_of_preservesKernel F hT.mono_f (by infer_instance)
  have : Mono ((T.map F).f) := Functor.map_mono F T.f
  have : E.PreservesZeroMorphisms := by
    dsimp only [E]
    infer_instance
  have : PreservesFiniteLimits E := by
    dsimp only [E]
    infer_instance
  have hE : PreservesLimit (parallelPair (T.map F).g 0) E := by infer_instance
  have hFE : ((T.map F).map E).Exact :=
    hF.map_of_mono_of_preservesKernel E (by infer_instance) hE
  exact (((T.map F).map E).ab_exact_iff).1 hFE y hy

/-- The constant section `1` restricts to `1`. -/
private theorem integerOne_restrict' {X : TopCat.{0}} {V W : Opens X} (h : W ≤ V) :
    sectionRestrict (TopCat.ConstantSheaf.integralSheaf X) h (integerOne V) = integerOne W :=
  (ConcreteCategory.congr_hom
    ((TopCat.ConstantSheaf.unit X (AddCommGrpCat.of (ULift.{0} ℤ))).naturality
      (homOfLE h).op) (ULift.up 1)).symm

/-- A morphism of sheaves commutes with restriction of sections. -/
private theorem hom_sectionRestrict {X : TopCat.{0}} {F G : TopCat.Sheaf AddCommGrpCat.{0} X}
    (f : F ⟶ G) {V W : Opens X} (h : W ≤ V) (t : Sections F V) :
    f.hom.app (op W) (sectionRestrict F h t) = sectionRestrict G h (f.hom.app (op V) t) :=
  f.hom.naturality_apply (homOfLE h).op t

/-- An isomorphism of sheaves transports the vanishing of `H¹`. -/
private theorem hOne_subsingleton_of_iso {Y : TopCat.{0}}
    {F G : TopCat.Sheaf AddCommGrpCat.{0} Y} (e : F ≅ G)
    (hG : Subsingleton (CategoryTheory.Sheaf.H.{0} G 1)) :
    Subsingleton (CategoryTheory.Sheaf.H.{0} F 1) := by
  refine ⟨fun x y => ?_⟩
  have hback : ∀ t : CategoryTheory.Sheaf.H.{0} F 1,
      t = CategoryTheory.Sheaf.H.map e.inv 1 (CategoryTheory.Sheaf.H.map e.hom 1 t) := by
    intro t
    have h := CategoryTheory.Sheaf.H.map_comp_apply (n := 1) e.hom e.inv t
    erw [e.hom_inv_id, CategoryTheory.Sheaf.H.map_id_apply] at h
    exact h
  rw [hback x, hback y, Subsingleton.elim (CategoryTheory.Sheaf.H.map e.hom 1 x)
    (CategoryTheory.Sheaf.H.map e.hom 1 y)]

/-- The positive-degree cohomology of `L` on a piece vanishes. -/
theorem piece_hOne_subsingleton {X : TopCat.{0}} (U : Opens X) {M : Type} [AddCommGroup M]
    (ρ : FreeGroup (Fin 2) →* Multiplicative (M ≃+ M))
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U)) (D : TwoOpenParabolicData U L ρ)
    (s : Fin 2) :
    Subsingleton (CategoryTheory.Sheaf.H.{0} ((restriction (D.geometry.piece s)).obj L) 1) := by
  have : ContractibleSpace (TopCat.of (D.geometry.piece s)) := D.geometry.contractible s
  have : MetrizableSpace (TopCat.of (D.geometry.piece s)) := D.geometry.metrizable s
  have hC := TopCat.SingularCochainSheaf.constantSheafCohomology_succ_subsingleton_of_contractible
    (TopCat.of (D.geometry.piece s)) (AddCommGrpCat.of M) (D.geometry.locallyContractible s) 0
  exact hOne_subsingleton_of_iso (D.coefficients.trivialization s) hC

/-- The section `1` lifts over both pieces. -/
theorem twoOpenLifts {X : TopCat.{0}} (U : Opens X) {M : Type} [AddCommGroup M]
    (ρ : FreeGroup (Fin 2) →* Multiplicative (M ≃+ M))
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U)) (D : TwoOpenParabolicData U L ρ)
    (E : IntegerExtension L) : Nonempty (∀ s, E.Lift (D.geometry.piece s)) :=
  ⟨fun s => (integerExtension_lift_of_hOne_subsingleton E (D.geometry.piece s)
    (piece_hOne_subsingleton U ρ L D s)).some⟩

/-- Two lifts over the pieces determine their differences on the overlap components. -/
theorem integerExtensionTwoOpenDifference {X : TopCat.{0}} (U : Opens X) {M : Type}
    [AddCommGroup M]
    (ρ : FreeGroup (Fin 2) →* Multiplicative (M ≃+ M))
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U)) (D : TwoOpenParabolicData U L ρ)
    (E : IntegerExtension L) (t : ∀ s, E.Lift (D.geometry.piece s)) :
    ∃ d : TwoOpenLiftDifference U ρ L D E, d.lift = t := by
  have hk : ∀ k, ∃ x : Sections L (D.geometry.overlap k),
      E.injection.hom.app (op (D.geometry.overlap k)) x =
        sectionRestrict E.middle (D.geometry.overlap_le k 0) (t 0).value -
          sectionRestrict E.middle (D.geometry.overlap_le k 1) (t 1).value := by
    intro k
    apply exists_sections_eq E.exact
    change E.projection.hom.app _ _ = 0
    rw [map_sub, hom_sectionRestrict, hom_sectionRestrict, (t 0).projection_eq,
      (t 1).projection_eq, integerOne_restrict', integerOne_restrict', sub_self]
  choose x hx using hk
  exact ⟨⟨t, x, hx⟩, rfl⟩

/-- Changing the two lifts by the constant sections `a₀, a₁` changes the cochain by the two-open
coboundary of `(a₀, a₁)`. -/
theorem integerExtensionTwoOpenDifference_change {X : TopCat.{0}} (U : Opens X)
    {M : Type} [AddCommGroup M] (ρ : FreeGroup (Fin 2) →* Multiplicative (M ≃+ M))
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U)) (D : TwoOpenParabolicData U L ρ)
    (E : IntegerExtension L) (d d' : TwoOpenLiftDifference U ρ L D E) (a : Fin 2 → M)
    (ha : ∀ s, (d'.lift s).value = (d.lift s).value +
      E.injection.hom.app (op (D.geometry.piece s))
        ((D.coefficients.coordinate s (D.geometry.piece s) le_rfl (D.geometry.connected s)).symm (a s))) :
    d'.cochain = d.cochain + twoOpenCoboundary ρ (a 0) (a 1) := by
  funext k
  let e : ∀ s, Sections L (D.geometry.piece s) := fun s =>
    (D.coefficients.coordinate s (D.geometry.piece s) le_rfl (D.geometry.connected s)).symm (a s)
  have hdiff : d'.difference k = d.difference k +
      sectionRestrict L (D.geometry.overlap_le k 0) (e 0) -
        sectionRestrict L (D.geometry.overlap_le k 1) (e 1) := by
    apply sections_injective E.exact
    change E.injection.hom.app _ _ = E.injection.hom.app _ _
    rw [map_sub, map_add, d'.injection_difference, d.injection_difference, ha 0, ha 1, map_add,
      map_add, hom_sectionRestrict, hom_sectionRestrict]
    abel
  have h0 : D.coefficients.coordinate 0 (D.geometry.overlap k) (D.geometry.overlap_le k 0)
      (D.geometry.overlap_connected k) (sectionRestrict L (D.geometry.overlap_le k 0) (e 0)) =
      a 0 := by
    rw [D.coefficients.coordinate_restrict 0 (D.geometry.piece 0) (D.geometry.overlap k) le_rfl
      (D.geometry.overlap_le k 0) (D.geometry.connected 0) (D.geometry.overlap_connected k) (e 0)]
    exact AddEquiv.apply_symm_apply _ _
  have h1 : D.coefficients.coordinate 0 (D.geometry.overlap k) (D.geometry.overlap_le k 0)
      (D.geometry.overlap_connected k) (sectionRestrict L (D.geometry.overlap_le k 1) (e 1)) =
      transition ρ k (a 1) := by
    rw [D.coefficients.transition_eq k,
      D.coefficients.coordinate_restrict 1 (D.geometry.piece 1) (D.geometry.overlap k) le_rfl
      (D.geometry.overlap_le k 1) (D.geometry.connected 1) (D.geometry.overlap_connected k) (e 1)]
    exact congrArg (transition ρ k) (AddEquiv.apply_symm_apply _ _)
  change D.coefficients.coordinate 0 _ _ _ (d'.difference k) =
    D.coefficients.coordinate 0 _ _ _ (d.difference k) + (a 0 - transition ρ k (a 1))
  rw [hdiff, map_sub, map_add, h0, h1]
  abel

end TopCat.Sheaf.Parabolic
