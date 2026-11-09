/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.Cusp.Filling
import Lib.Topology.Gluing.CompactCompletion
import Lib.Geometry.Complex.Gluing
import Lib.Geometry.Complex.Quotient

/-!
# Holomorphic completions and corrected caps

A completion datum whose open piece and cap carry complex structures with holomorphic overlap
is a complex manifold (`RealizationFunctor.Completion.analyticAtlas`) on which the projection is
holomorphic when both projections are. Shrinking the cap to an open subset which together with
the overlap covers the cap does not change the glued space (`shrinkHomeomorph`), biholomorphically
(`shrinkHomeomorph_bihol`), and the comparisons between such shrinkings are coherent.

Two corrections which agree on a disc define the same corrected toric action on the tube of that
radius, hence the same filled quotient (`PeriodRealization.correctedCapMap`), biholomorphically
for any quotient structures; and the filled quotient at a smaller radius is the part of smaller
height of the filled quotient at a larger radius (`correctedCapRestriction`).
-/

set_option autoImplicit false
set_option maxRecDepth 3000

noncomputable section

open Set Function Topology Manifold
open scoped ContDiff

universe u v w

namespace RealizationFunctor

namespace Completion

section Shrink

variable {A O C : Type u} [TopologicalSpace A] [TopologicalSpace O] [TopologicalSpace C]

/-- The comparison map of a shrunk gluing to the gluing. -/
private def shrinkMap (e : A → O) (j : A → C) (U : TopologicalSpace.Opens C) :
    _root_.Glue (fun a : {a : A // j a ∈ U} => e a.val)
      (fun a : {a : A // j a ∈ U} => (⟨j a.val,a.property⟩ : U)) → _root_.Glue e j :=
  _root_.Glue.lift (fun x => _root_.Glue.inl e j x) (fun y : U => _root_.Glue.inr e j y.val)
    (fun a => _root_.Glue.inl_eq_inr e j a.val)

private theorem shrinkMap_bijective (e : A → O) (j : A → C)
    (he : IsOpenEmbedding e) (hj : IsOpenEmbedding j)
    (U : TopologicalSpace.Opens C) (hcover : (U : Set C) ∪ Set.range j = Set.univ) :
    Function.Bijective (shrinkMap e j U) := by
  refine ⟨_root_.Glue.lift_injective _ _ _ (_root_.Glue.inl_injective he.injective hj.injective)
    (fun y y' h => Subtype.ext (_root_.Glue.inr_injective he.injective hj.injective h))
    (fun x y h => ?_), _root_.Glue.lift_surjective _ _ _ ?_⟩
  · obtain ⟨a, rfl, ha⟩ := (ComplexManifold.glue_inl_eq_inr_iff he.injective hj.injective x y.val).1 h
    exact ⟨⟨a, ha ▸ y.property⟩, rfl, Subtype.ext ha.symm⟩
  · apply Set.eq_univ_of_forall
    intro z
    rcases _root_.Glue.exists_rep z with ⟨x, rfl⟩ | ⟨y, hy, rfl⟩
    · exact Or.inl ⟨x, rfl⟩
    · have hyU : y ∈ (U : Set C) := by
        have := hcover ▸ Set.mem_univ y
        rcases this with h | h
        · exact h
        · exact absurd h hy
      exact Or.inr ⟨⟨y, hyU⟩, rfl⟩

private theorem shrinkMap_open (e : A → O) (j : A → C)
    (he : IsOpenEmbedding e) (hj : IsOpenEmbedding j)
    (U : TopologicalSpace.Opens C) : IsOpenMap (shrinkMap e j U) := by
  intro W hW
  have hset : shrinkMap e j U '' W =
      _root_.Glue.inl e j '' (_root_.Glue.inl _ _ ⁻¹' W) ∪
        _root_.Glue.inr e j '' (Subtype.val '' (_root_.Glue.inr
          (fun a : {a : A // j a ∈ U} => e a.val)
          (fun a : {a : A // j a ∈ U} => (⟨j a.val,a.property⟩ : U)) ⁻¹' W)) := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      rcases _root_.Glue.exists_rep w with ⟨x, rfl⟩ | ⟨y, -, rfl⟩
      · exact Or.inl ⟨x, hw, rfl⟩
      · exact Or.inr ⟨y.val, ⟨y, hw, rfl⟩, rfl⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨_, ⟨y, hy, rfl⟩, rfl⟩)
      · exact ⟨_, hx, rfl⟩
      · exact ⟨_, hy, rfl⟩
  rw [hset]
  refine (_root_.Glue.isOpenMap_inl he hj _ (hW.preimage (_root_.Glue.continuous_inl _ _))).union
    (_root_.Glue.isOpenMap_inr he hj _ ?_)
  exact U.isOpen.isOpenMap_subtype_val _ (hW.preimage (_root_.Glue.continuous_inr _ _))

private theorem shrinkMap_continuous (e : A → O) (j : A → C)
    (U : TopologicalSpace.Opens C) : Continuous (shrinkMap e j U) :=
  _root_.Glue.continuous_lift _ _ _ (_root_.Glue.continuous_inl e j)
    ((_root_.Glue.continuous_inr e j).comp continuous_subtype_val)

/-- A shrunk gluing of complex manifolds with holomorphic overlap has holomorphic overlap. -/
private theorem shrink_overlap {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E O] [ChartedSpace E C] [IsManifold 𝓘(ℂ, E) 1 O] [IsManifold 𝓘(ℂ, E) 1 C]
    (e : A → O) (j : A → C) (he : IsOpenEmbedding e) (hj : IsOpenEmbedding j)
    (h : _root_.ComplexManifold.overlapHolomorphic (E := E) he hj)
    (U : TopologicalSpace.Opens C)
    (heU : IsOpenEmbedding (fun a : {a : A // j a ∈ U} => e a.val))
    (hjU : IsOpenEmbedding (fun a : {a : A // j a ∈ U} => (⟨j a.val,a.property⟩ : U))) :
    _root_.ComplexManifold.overlapHolomorphic (E := E) heU hjU := by
  by_cases hA : Nonempty {a : A // j a ∈ U}
  · haveI := hA
    haveI : Nonempty A := ⟨hA.some.val⟩
    haveI : Nonempty O := ⟨e hA.some.val⟩
    haveI : Nonempty C := ⟨j hA.some.val⟩
    haveI : Nonempty U := ⟨⟨j hA.some.val, hA.some.property⟩⟩
    obtain ⟨hLR, hRL⟩ := (_root_.ComplexManifold.overlapHolomorphic_iff he hj).1 h
    rw [_root_.ComplexManifold.overlapHolomorphic_iff heU hjU]
    constructor
    · rintro _ ⟨q, rfl⟩
      refine ContMDiffAt.contMDiffWithinAt ?_
      have hcont : ContinuousAt (_root_.Glue.transitionLR heU
          (fun a : {a : A // j a ∈ U} => (⟨j a.val,a.property⟩ : U))) (e q.val) := by
        have hmem : e q.val ∈ (heU.toOpenPartialHomeomorph _).target := by
          rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
          exact ⟨q, rfl⟩
        exact hjU.continuous.continuousAt.comp
          ((heU.toOpenPartialHomeomorph _).continuousAt_symm hmem)
      refine _root_.ComplexManifold.contMDiffAt_of_isLocalDiffeomorphAt_comp
        (_root_.ComplexManifold.open_inclusion U _) hcont ?_
      have hbig : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (_root_.Glue.transitionLR he j) (e q.val) :=
        (hLR (e q.val) ⟨q.val, rfl⟩).contMDiffAt (he.isOpen_range.mem_nhds ⟨q.val, rfl⟩)
      refine hbig.congr_of_eventuallyEq ?_
      filter_upwards [heU.isOpen_range.mem_nhds ⟨q, rfl⟩] with x hx
      obtain ⟨q', rfl⟩ := hx
      change ((_root_.Glue.transitionLR heU _ (e q'.val) : U) : C) = _
      have h1 := _root_.Glue.transitionLR_apply
        (f := fun a : {a : A // j a ∈ U} => (⟨j a.val,a.property⟩ : U)) heU q'
      have h2 := _root_.Glue.transitionLR_apply (f := j) he q'.val
      rw [h1, h2]
    · have hEq : Set.EqOn (_root_.Glue.transitionRL hjU (fun a : {a : A // j a ∈ U} => e a.val))
          (_root_.Glue.transitionRL hj e ∘ Subtype.val) (Set.range
            (fun a : {a : A // j a ∈ U} => (⟨j a.val,a.property⟩ : U))) := by
        rintro _ ⟨q, rfl⟩
        have h1 := _root_.Glue.transitionRL_apply
          (e := fun a : {a : A // j a ∈ U} => e a.val) hjU q
        have h2 := _root_.Glue.transitionRL_apply (e := e) hj q.val
        rw [h1, Function.comp_apply, h2]
      refine ContMDiffOn.congr ?_ hEq
      refine hRL.comp contMDiff_subtype_val.contMDiffOn ?_
      rintro _ ⟨q, rfl⟩
      exact ⟨q.val, rfl⟩
  · refine ⟨fun x => ?_, fun x => ?_⟩
    · obtain ⟨_, q, -⟩ := x
      exact absurd ⟨q⟩ hA
    · obtain ⟨_, q, -⟩ := x
      exact absurd ⟨q⟩ hA

end Shrink

end Completion


namespace Completion
open ComplexGeometry
def analyticAtlas {A O C B : Type u} [TopologicalSpace A] [TopologicalSpace O]
    [TopologicalSpace C] [TopologicalSpace B] (D : Datum A O C B)
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (aO : Atlas E O) (aC : Atlas E C)
    (h : letI := aO.charts; letI := aC.charts
      _root_.ComplexManifold.overlapHolomorphic (E := E) D.e_open D.j_open) :
    Atlas E (Space D) :=
  letI := aO.charts
  letI := aC.charts
  haveI := aO.manifold
  haveI := aC.manifold
  ⟨_root_.ComplexManifold.glueAtlas (E := E) D.e_open D.j_open,
    (_root_.ComplexManifold.holomorphic_gluing D.e_open D.j_open h).1⟩
end Completion

namespace Completion
open ComplexGeometry
theorem analyticAtlas_charts {A O C B : Type u} [TopologicalSpace A] [TopologicalSpace O]
    [TopologicalSpace C] [TopologicalSpace B] (D : Datum A O C B)
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (aO : Atlas E O) (aC : Atlas E C)
    (h : letI := aO.charts; letI := aC.charts
      _root_.ComplexManifold.overlapHolomorphic (E := E) D.e_open D.j_open) :
    letI := aO.charts; letI := aC.charts
    (analyticAtlas D aO aC h).charts =
      _root_.ComplexManifold.glueAtlas (E := E) D.e_open D.j_open := rfl
end Completion

namespace Completion
open ComplexGeometry
theorem analyticProjection {A O C B : Type u} [TopologicalSpace A] [TopologicalSpace O]
    [TopologicalSpace C] [TopologicalSpace B] (D : Datum A O C B)
    {E F : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (aO : Atlas E O) (aC : Atlas E C) (aB : Atlas F B)
    (h : letI := aO.charts; letI := aC.charts
      _root_.ComplexManifold.overlapHolomorphic (E := E) D.e_open D.j_open)
    (ho : Hol aO.charts aB.charts D.openProjection)
    (hc : Hol aC.charts aB.charts D.capProjection) :
    Hol (analyticAtlas D aO aC h).charts aB.charts (projection D) := by
  letI := aO.charts
  letI := aC.charts
  letI := aB.charts
  haveI := aO.manifold
  haveI := aC.manifold
  haveI := aB.manifold
  exact _root_.ComplexManifold.holomorphic_glue_lift D.e_open D.j_open h _ _ D.overlap ho hc
end Completion

namespace Completion
open ComplexGeometry
def shrinkHomeomorph {A O C : Type u} [TopologicalSpace A] [TopologicalSpace O]
    [TopologicalSpace C] (e : A → O) (j : A → C)
    (he : IsOpenEmbedding e) (hj : IsOpenEmbedding j)
    (U : TopologicalSpace.Opens C) (hcover : (U : Set C) ∪ Set.range j = Set.univ) :
    _root_.Glue (fun a : {a : A // j a ∈ U} => e a.val)
      (fun a : {a : A // j a ∈ U} => (⟨j a.val,a.property⟩ : U)) ≃ₜ _root_.Glue e j :=
  (Equiv.ofBijective _ (shrinkMap_bijective e j he hj U hcover)).toHomeomorphOfContinuousOpen
    (shrinkMap_continuous e j U) (shrinkMap_open e j he hj U)
end Completion

namespace Completion
open ComplexGeometry
theorem shrinkHomeomorph_values {A O C : Type u} [TopologicalSpace A] [TopologicalSpace O]
    [TopologicalSpace C] (e : A → O) (j : A → C)
    (he : IsOpenEmbedding e) (hj : IsOpenEmbedding j)
    (U : TopologicalSpace.Opens C) (hcover : (U : Set C) ∪ Set.range j = Set.univ) :
    (∀ x, shrinkHomeomorph e j he hj U hcover (_root_.Glue.inl _ _ x) = _root_.Glue.inl e j x) ∧
    (∀ x : U, shrinkHomeomorph e j he hj U hcover (_root_.Glue.inr _ _ x) = _root_.Glue.inr e j x.val) :=
  ⟨fun _ => rfl, fun _ => rfl⟩
end Completion

namespace PeriodRealization

open ComplexGeometry ComplexGeometry.CuspFilling

section CorrectedCap

variable {g : ℕ} {ι : Type u}

/-- Equal actions give homeomorphic orbit spaces, by the identity on representatives. -/
private def actionCongr {G X : Type*} [Group G] [TopologicalSpace X] {i j : MulAction G X}
    (h : i = j) :
    (letI := i; MulAction.orbitRel.Quotient G X) ≃ₜ (letI := j; MulAction.orbitRel.Quotient G X) where
  toFun := @Quotient.map' _ _ (@MulAction.orbitRel G X _ i) (@MulAction.orbitRel G X _ j) id
    (fun a b hab => by subst h; exact hab)
  invFun := @Quotient.map' _ _ (@MulAction.orbitRel G X _ j) (@MulAction.orbitRel G X _ i) id
    (fun a b hab => by subst h; exact hab)
  left_inv := fun x => Quotient.inductionOn' x fun _ => rfl
  right_inv := fun x => Quotient.inductionOn' x fun _ => rfl
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp continuous_id)
  continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp continuous_id)

/-- The unit values of two corrections agreeing on a disc agree on that disc. -/
private theorem unitValue_congr (C D : Correction g) (R S : ℝ) (hC : R ≤ C.radius)
    (hD : S ≤ D.radius) (h : ∀ q : ℂ, ‖q‖ < min R S → C.value q = D.value q)
    (ell : Fin g → ℤ) (q : ℂ) (hq : ‖q‖ < min R S) :
    toricUnitValue R (correctionUnits C R hC) ell q =
      toricUnitValue S (correctionUnits D S hD) ell q := by
  funext k
  unfold toricUnitValue
  rw [dif_pos (lt_of_lt_of_le hq (min_le_left _ _)), dif_pos (lt_of_lt_of_le hq (min_le_right _ _))]
  apply Units.ext
  change Complex.exp (2*Real.pi*Complex.I*(C.value q).mulVec (fun i => (ell i:ℂ)) k) =
    Complex.exp (2*Real.pi*Complex.I*(D.value q).mulVec (fun i => (ell i:ℂ)) k)
  rw [h q hq]

/-- The corrected shears of two corrections agreeing on a disc agree at points of smaller
height. -/
private theorem shear_congr (P : PeriodicFan g ι) (C D : Correction g) (R S : ℝ)
    (hC : R ≤ C.radius) (hD : S ≤ D.radius) (h : ∀ q : ℂ, ‖q‖ < min R S → C.value q = D.value q)
    (ell : Fin g → ℤ) (x : ToricFanSpace P.fan)
    (hx : ‖toricHeight P.fan P.heightOne x‖ < min R S) :
    toricUnitShear P.fan P.heightOne P.block P.shears R (correctionUnits C R hC) ell x =
      toricUnitShear P.fan P.heightOne P.block P.shears S (correctionUnits D S hD) ell x := by
  obtain ⟨i, p, rfl⟩ := toricChartMap_covered P.fan x
  rw [toricUnitShear_chart, toricUnitShear_chart, unitValue_congr C D R S hC hD h ell _ hx]

private theorem action_congr (P : PeriodicFan g ι) (C D : Correction g) (R : ℝ)
    (hC : R ≤ C.radius) (hD : R ≤ D.radius) (h : ∀ q : ℂ, ‖q‖ < R → C.value q = D.value q) :
    correctedAction P C R hC = correctedAction P D R hD := by
  apply MulAction.ext
  funext m x
  apply Subtype.ext
  change toricUnitShear P.fan P.heightOne P.block P.shears R (correctionUnits C R hC) m.toAdd x.val =
    toricUnitShear P.fan P.heightOne P.block P.shears R (correctionUnits D R hD) m.toAdd x.val
  exact shear_congr P C D R R hC hD (fun q hq => h q (by simpa using hq)) m.toAdd x.val
    (by simpa using x.property)

/-- The inclusion of the tube of a smaller radius. -/
private def tubeIncl (P : PeriodicFan g ι) {R S : ℝ} (hSR : S ≤ R)
    (t : ToricTube P.fan P.heightOne S) : ToricTube P.fan P.heightOne R :=
  ⟨t.val, t.property.trans_le hSR⟩

private theorem tubeIncl_smul (P : PeriodicFan g ι) (C : Correction g) {R S : ℝ}
    (hR : R ≤ C.radius) (hS : S ≤ C.radius) (hSR : S ≤ R) (m : Multiplicative (Fin g → ℤ))
    (t : ToricTube P.fan P.heightOne S) :
    tubeIncl P hSR (letI := correctedAction P C S hS; m • t) =
      (letI := correctedAction P C R hR; m • tubeIncl P hSR t) := by
  apply Subtype.ext
  change toricUnitShear P.fan P.heightOne P.block P.shears S (correctionUnits C S hS) m.toAdd t.val =
    toricUnitShear P.fan P.heightOne P.block P.shears R (correctionUnits C R hR) m.toAdd t.val
  exact shear_congr P C C S R hS hR (fun _ _ => rfl) m.toAdd t.val
    (lt_min t.property (t.property.trans_le hSR))

private theorem tubeIncl_localDiffeomorph (P : PeriodicFan g ι) {R S : ℝ} (hSR : S ≤ R) :
    letI := (toricTubeAtlas P.fan P.heightOne S).charts
    letI := (toricTubeAtlas P.fan P.heightOne R).charts
    IsLocalDiffeomorph 𝓘(ℂ,Fin (g+1) → ℂ) 𝓘(ℂ,Fin (g+1) → ℂ) 1 (tubeIncl P hSR) := by
  letI := (toricTubeAtlas P.fan P.heightOne S).charts
  letI := (toricTubeAtlas P.fan P.heightOne R).charts
  letI := (toricFanAtlas P.fan).charts
  intro t
  have hS := toricTube_inclusion_localBiholomorphic P.fan P.heightOne S
  have hR := toricTube_inclusion_localBiholomorphic P.fan P.heightOne R
  exact ComplexGeometry.cusp_localDiffeomorph_cancel (X := ToricTube P.fan P.heightOne S)
    (Y := ToricTube P.fan P.heightOne R) (Z := ToricFanSpace P.fan) (f := tubeIncl P hSR)
    (g := Subtype.val) Subtype.val_injective (hS t) (hR _)

end CorrectedCap

end PeriodRealization

namespace PeriodRealization
open ComplexGeometry
def correctedCapMap {g : ℕ} {ι : Type u} (P : ComplexGeometry.CuspFilling.PeriodicFan g ι)
    (C D : ComplexGeometry.CuspFilling.Correction g) (R : ℝ)
    (hC : R ≤ C.radius) (hD : R ≤ D.radius)
    (h : ∀ q : ℂ, ‖q‖ < R → C.value q = D.value q) :
    ComplexGeometry.CuspFilling.Filled P C R hC ≃ₜ ComplexGeometry.CuspFilling.Filled P D R hD :=
  actionCongr (action_congr P C D R hC hD h)
end PeriodRealization

namespace PeriodRealization
open ComplexGeometry
theorem correctedCapMap_mk {g : ℕ} {ι : Type u} (P : ComplexGeometry.CuspFilling.PeriodicFan g ι)
    (C D : ComplexGeometry.CuspFilling.Correction g) (R : ℝ)
    (hC : R ≤ C.radius) (hD : R ≤ D.radius)
    (h : ∀ q : ℂ, ‖q‖ < R → C.value q = D.value q)
    (x : ToricTube P.fan P.heightOne R) :
    correctedCapMap P C D R hC hD h (ComplexGeometry.CuspFilling.filledMk P C R hC x) =
      ComplexGeometry.CuspFilling.filledMk P D R hD x := rfl
end PeriodRealization

namespace PeriodRealization
open ComplexGeometry
theorem correctedCapMap_bihol {g : ℕ} {ι : Type u} (P : ComplexGeometry.CuspFilling.PeriodicFan g ι)
    (C D : ComplexGeometry.CuspFilling.Correction g) (R : ℝ)
    (hC : R ≤ C.radius) (hD : R ≤ D.radius)
    (h : ∀ q : ℂ, ‖q‖ < R → C.value q = D.value q)
    (aC : Atlas (Fin (g+1) → ℂ) (ComplexGeometry.CuspFilling.Filled P C R hC))
    (aD : Atlas (Fin (g+1) → ℂ) (ComplexGeometry.CuspFilling.Filled P D R hD))
    (qC : letI := (toricTubeAtlas P.fan P.heightOne R).charts; letI := aC.charts
      IsLocalDiffeomorph 𝓘(ℂ,Fin (g+1) → ℂ) 𝓘(ℂ,Fin (g+1) → ℂ) 1 (ComplexGeometry.CuspFilling.filledMk P C R hC))
    (qD : letI := (toricTubeAtlas P.fan P.heightOne R).charts; letI := aD.charts
      IsLocalDiffeomorph 𝓘(ℂ,Fin (g+1) → ℂ) 𝓘(ℂ,Fin (g+1) → ℂ) 1 (ComplexGeometry.CuspFilling.filledMk P D R hD)) :
    Bihol aC.charts aD.charts (correctedCapMap P C D R hC hD h) := by
  letI := (toricTubeAtlas P.fan P.heightOne R).charts
  letI := aC.charts
  letI := aD.charts
  refine ⟨fun y => ?_, fun y => ?_⟩
  · obtain ⟨x, rfl⟩ : ∃ x, ComplexGeometry.CuspFilling.filledMk P C R hC x = y := by
      letI := ComplexGeometry.CuspFilling.correctedAction P C R hC
      exact Quotient.exists_rep y
    exact ComplexManifold.contMDiffAt_of_comp_isLocalDiffeomorphAt (qC x) (qD.contMDiff x)
  · obtain ⟨x, rfl⟩ : ∃ x, ComplexGeometry.CuspFilling.filledMk P D R hD x = y := by
      letI := ComplexGeometry.CuspFilling.correctedAction P D R hD
      exact Quotient.exists_rep y
    exact ComplexManifold.contMDiffAt_of_comp_isLocalDiffeomorphAt (qD x) (qC.contMDiff x)
end PeriodRealization

namespace PeriodRealization
open ComplexGeometry
theorem correctedCapMap_composition {g : ℕ} {ι : Type u} (P : ComplexGeometry.CuspFilling.PeriodicFan g ι)
    (C D F : ComplexGeometry.CuspFilling.Correction g) (R : ℝ)
    (hC : R ≤ C.radius) (hD : R ≤ D.radius) (hF : R ≤ F.radius)
    (h : ∀ q : ℂ, ‖q‖ < R → C.value q = D.value q)
    (k : ∀ q : ℂ, ‖q‖ < R → D.value q = F.value q) :
    (correctedCapMap P C D R hC hD h).trans (correctedCapMap P D F R hD hF k) =
      correctedCapMap P C F R hC hF (fun q hq => (h q hq).trans (k q hq)) ∧
    correctedCapMap P C C R hC hC (fun _ _ => rfl) = Homeomorph.refl _ := by
  refine ⟨Homeomorph.ext fun y => ?_, Homeomorph.ext fun y => ?_⟩
  · obtain ⟨x, rfl⟩ : ∃ x, ComplexGeometry.CuspFilling.filledMk P C R hC x = y := by
      letI := ComplexGeometry.CuspFilling.correctedAction P C R hC
      exact Quotient.exists_rep y
    rfl
  · obtain ⟨x, rfl⟩ : ∃ x, ComplexGeometry.CuspFilling.filledMk P C R hC x = y := by
      letI := ComplexGeometry.CuspFilling.correctedAction P C R hC
      exact Quotient.exists_rep y
    rfl
end PeriodRealization

namespace Completion
open ComplexGeometry
theorem shrinkHomeomorph_bihol {A O C : Type u} [TopologicalSpace A] [TopologicalSpace O]
    [TopologicalSpace C] (e : A → O) (j : A → C)
    (he : IsOpenEmbedding e) (hj : IsOpenEmbedding j)
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (aO : Atlas E O) (aC : Atlas E C)
    (h : letI := aO.charts; letI := aC.charts
      _root_.ComplexManifold.overlapHolomorphic (E := E) he hj)
    (U : TopologicalSpace.Opens C) (hcover : (U : Set C) ∪ Set.range j = Set.univ)
    (heU : IsOpenEmbedding (fun a : {a : A // j a ∈ U} => e a.val))
    (hjU : IsOpenEmbedding (fun a : {a : A // j a ∈ U} => (⟨j a.val,a.property⟩ : U))) :
    letI := aO.charts; letI := aC.charts
    Bihol (_root_.ComplexManifold.glueAtlas (E := E) heU hjU)
      (_root_.ComplexManifold.glueAtlas (E := E) he hj)
      (shrinkHomeomorph e j he hj U hcover) := by
  letI := aO.charts
  letI := aC.charts
  haveI := aO.manifold
  haveI := aC.manifold
  have hsmall := shrink_overlap e j he hj h U heU hjU
  letI := _root_.ComplexManifold.glueAtlas (E := E) he hj
  obtain ⟨hman, hL, hR⟩ := _root_.ComplexManifold.holomorphic_gluing he hj h
  haveI := hman
  have hh : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (fun y : U => _root_.Glue.inr e j y.val) :=
    fun y => IsLocalDiffeomorphAt.comp (K := 𝓘(ℂ, E)) (P := _root_.Glue e j)
      (_root_.ComplexManifold.open_inclusion U y) (hR y.val)
  obtain ⟨hinj, hsurj⟩ := shrinkMap_bijective e j he hj U hcover
  obtain ⟨d, hd⟩ := _root_.ComplexManifold.glueDiffeomorph heU hjU hsmall
    (fun x => _root_.Glue.inl e j x) (fun y : U => _root_.Glue.inr e j y.val)
    (fun a => _root_.Glue.inl_eq_inr e j a.val) hL hh
    (_root_.Glue.inl_injective he.injective hj.injective)
    (fun y y' hyy => Subtype.ext (_root_.Glue.inr_injective he.injective hj.injective hyy))
    (by
      apply Set.eq_univ_of_forall
      intro z
      obtain ⟨w, rfl⟩ := hsurj z
      rcases _root_.Glue.exists_rep w with ⟨x, rfl⟩ | ⟨y, -, rfl⟩
      · exact Or.inl ⟨x, rfl⟩
      · exact Or.inr ⟨y, rfl⟩)
    (fun x y hxy => by
      obtain ⟨a, rfl, ha⟩ :=
        (ComplexManifold.glue_inl_eq_inr_iff he.injective hj.injective x y.val).1 hxy
      exact ⟨⟨a, ha ▸ y.property⟩, rfl, Subtype.ext ha.symm⟩)
  letI := _root_.ComplexManifold.glueAtlas (E := E) heU hjU
  have hfun : (shrinkHomeomorph e j he hj U hcover : _ → _) = d := hd.symm
  have hfun' : ((shrinkHomeomorph e j he hj U hcover).symm : _ → _) = d.symm := by
    funext z
    apply (shrinkHomeomorph e j he hj U hcover).injective
    rw [Homeomorph.apply_symm_apply, congrFun hfun, Diffeomorph.apply_symm_apply]
  refine ⟨?_, ?_⟩
  · change ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (shrinkHomeomorph e j he hj U hcover)
    rw [hfun]
    exact d.contMDiff
  · change ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (shrinkHomeomorph e j he hj U hcover).symm
    rw [hfun']
    exact d.symm.contMDiff
end Completion

namespace Completion
open ComplexGeometry
abbrev RestrictedSpace {A O C : Type u} [TopologicalSpace A] [TopologicalSpace O]
    [TopologicalSpace C] (e : A → O) (j : A → C) (U : TopologicalSpace.Opens C) :=
    _root_.Glue (fun a : {a : A // j a ∈ U} => e a.val)
      (fun a : {a : A // j a ∈ U} => (⟨j a.val,a.property⟩ : U))
end Completion

namespace Completion
open ComplexGeometry
def shrinkingComparison {A O C : Type u} [TopologicalSpace A] [TopologicalSpace O]
    [TopologicalSpace C] (e : A → O) (j : A → C)
    (he : IsOpenEmbedding e) (hj : IsOpenEmbedding j)
    (U V : TopologicalSpace.Opens C)
    (hU : (U : Set C) ∪ Set.range j = Set.univ) (hV : (V : Set C) ∪ Set.range j = Set.univ) :
    RestrictedSpace e j U ≃ₜ RestrictedSpace e j V :=
    (shrinkHomeomorph e j he hj U hU).trans (shrinkHomeomorph e j he hj V hV).symm
end Completion

namespace Completion
open ComplexGeometry
theorem shrinkingComparison_coherence {A O C : Type u} [TopologicalSpace A] [TopologicalSpace O]
    [TopologicalSpace C] (e : A → O) (j : A → C)
    (he : IsOpenEmbedding e) (hj : IsOpenEmbedding j)
    (U V W : TopologicalSpace.Opens C)
    (hU : (U : Set C) ∪ Set.range j = Set.univ) (hV : (V : Set C) ∪ Set.range j = Set.univ)
    (hW : (W : Set C) ∪ Set.range j = Set.univ) :
    (shrinkingComparison e j he hj U V hU hV).trans (shrinkingComparison e j he hj V W hV hW) =
      shrinkingComparison e j he hj U W hU hW ∧
    shrinkingComparison e j he hj U U hU hU = Homeomorph.refl _ := by
  refine ⟨Homeomorph.ext fun x => ?_, Homeomorph.ext fun x => ?_⟩
  · simp only [shrinkingComparison, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
  · simp only [shrinkingComparison, Homeomorph.trans_apply, Homeomorph.symm_apply_apply,
      Homeomorph.refl_apply, id_eq]
end Completion

namespace PeriodRealization
open ComplexGeometry
theorem correctedCapRestriction {g : ℕ} {ι : Type u} (P : ComplexGeometry.CuspFilling.PeriodicFan g ι)
    (C : ComplexGeometry.CuspFilling.Correction g) (R S : ℝ)
    (hR : R ≤ C.radius) (hS : S ≤ C.radius) (hSR : S ≤ R)
    (aR : Atlas (Fin (g+1) → ℂ) (ComplexGeometry.CuspFilling.Filled P C R hR))
    (aS : Atlas (Fin (g+1) → ℂ) (ComplexGeometry.CuspFilling.Filled P C S hS))
    (qR : letI := (toricTubeAtlas P.fan P.heightOne R).charts; letI := aR.charts
      IsLocalDiffeomorph 𝓘(ℂ,Fin (g+1) → ℂ) 𝓘(ℂ,Fin (g+1) → ℂ) 1 (ComplexGeometry.CuspFilling.filledMk P C R hR))
    (qS : letI := (toricTubeAtlas P.fan P.heightOne S).charts; letI := aS.charts
      IsLocalDiffeomorph 𝓘(ℂ,Fin (g+1) → ℂ) 𝓘(ℂ,Fin (g+1) → ℂ) 1 (ComplexGeometry.CuspFilling.filledMk P C S hS))
    (hh : Continuous (fun x => (ComplexGeometry.CuspFilling.filledHeight P C R hR x).val)) :
    let U : TopologicalSpace.Opens (ComplexGeometry.CuspFilling.Filled P C R hR) :=
      ⟨{x | ‖(ComplexGeometry.CuspFilling.filledHeight P C R hR x).val‖ < S}, isOpen_lt hh.norm continuous_const⟩
    letI := aR.charts
    ∃ e : ComplexGeometry.CuspFilling.Filled P C S hS ≃ₜ U,
      Bihol aS.charts (inferInstance : ChartedSpace (Fin (g+1) → ℂ) U) e ∧
      ∀ t : ToricTube P.fan P.heightOne S,
        (e (ComplexGeometry.CuspFilling.filledMk P C S hS t)).val =
          ComplexGeometry.CuspFilling.filledMk P C R hR ⟨t.val,t.property.trans_le hSR⟩ := by
  intro U
  letI := aR.charts
  haveI := aR.manifold
  letI := (toricTubeAtlas P.fan P.heightOne S).charts
  letI := (toricTubeAtlas P.fan P.heightOne R).charts
  letI := ComplexGeometry.CuspFilling.correctedAction P C S hS
  haveI : ContinuousConstSMul (Multiplicative (Fin g → ℤ)) (ToricTube P.fan P.heightOne S) :=
    ⟨fun m => (correctedToricAction P.fan P.heightOne P.block P.shears S
      (ComplexGeometry.CuspFilling.correctionUnits C S hS) m.toAdd).continuous⟩
  let ψ : ToricTube P.fan P.heightOne S → U := fun t =>
    ⟨ComplexGeometry.CuspFilling.filledMk P C R hR (tubeIncl P hSR t), t.property⟩
  have hincl := tubeIncl_localDiffeomorph P hSR
  have hψ' : IsLocalDiffeomorph 𝓘(ℂ,Fin (g+1) → ℂ) 𝓘(ℂ,Fin (g+1) → ℂ) 1
      (ComplexGeometry.CuspFilling.filledMk P C R hR ∘ tubeIncl P hSR) :=
    fun t => IsLocalDiffeomorphAt.comp (K := 𝓘(ℂ,Fin (g+1) → ℂ))
      (P := ComplexGeometry.CuspFilling.Filled P C R hR) (hincl t) (qR _)
  have hψ : IsLocalDiffeomorph 𝓘(ℂ,Fin (g+1) → ℂ) 𝓘(ℂ,Fin (g+1) → ℂ) 1 ψ := fun t =>
    ComplexGeometry.cusp_localDiffeomorph_cancel (X := ToricTube P.fan P.heightOne S)
      (Y := U) (Z := ComplexGeometry.CuspFilling.Filled P C R hR) (f := ψ) (g := Subtype.val)
      Subtype.val_injective (hψ' t) (ComplexManifold.open_inclusion U (ψ t))
  have hinj : Function.Injective (tubeIncl P hSR) :=
    fun a b hab => Subtype.ext (by have h' := congrArg Subtype.val hab; exact h')
  let e : ComplexGeometry.CuspFilling.Filled P C S hS ≃ₜ U :=
    ComplexManifold.orbitHomeomorph (G := Multiplicative (Fin g → ℤ)) ψ
    (IsLocalDiffeomorph.contMDiff hψ).continuous (IsLocalDiffeomorph.isOpenMap hψ)
    (by
      rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ : ∃ x, ComplexGeometry.CuspFilling.filledMk P C R hR x = y := by
        letI := ComplexGeometry.CuspFilling.correctedAction P C R hR
        exact Quotient.exists_rep y
      exact ⟨⟨x.val, hy⟩, rfl⟩)
    (by
      intro a b
      constructor
      · intro hab
        have h1 := congrArg Subtype.val hab
        letI := ComplexGeometry.CuspFilling.correctedAction P C R hR
        obtain ⟨m, hm⟩ := Quotient.exact h1.symm
        refine ⟨m, hinj ?_⟩
        rw [tubeIncl_smul P C hR hS hSR]
        exact hm.symm
      · rintro ⟨m, rfl⟩
        apply Subtype.ext
        change ComplexGeometry.CuspFilling.filledMk P C R hR (tubeIncl P hSR a) =
          ComplexGeometry.CuspFilling.filledMk P C R hR (tubeIncl P hSR (m • a))
        rw [tubeIncl_smul P C hR hS hSR]
        letI := ComplexGeometry.CuspFilling.correctedAction P C R hR
        exact Quotient.sound ⟨m⁻¹, by
          show m⁻¹ • m • tubeIncl P hSR a = tubeIncl P hSR a
          rw [inv_smul_smul]⟩)
  refine ⟨e, ⟨fun y => ?_, fun u => ?_⟩, fun t => rfl⟩
  · letI := aS.charts
    obtain ⟨t, rfl⟩ : ∃ t, ComplexGeometry.CuspFilling.filledMk P C S hS t = y :=
      Quotient.exists_rep y
    exact ComplexManifold.contMDiffAt_of_comp_isLocalDiffeomorphAt (qS t)
      (IsLocalDiffeomorph.contMDiff hψ t)
  · letI := aS.charts
    obtain ⟨y, rfl⟩ := e.surjective u
    obtain ⟨t, rfl⟩ : ∃ t, ComplexGeometry.CuspFilling.filledMk P C S hS t = y :=
      Quotient.exists_rep y
    have hc : ContMDiffAt 𝓘(ℂ,Fin (g+1) → ℂ) 𝓘(ℂ,Fin (g+1) → ℂ) 1 (e.symm ∘ ψ) t :=
      (qS.contMDiff t).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t' =>
          e.symm_apply_apply (ComplexGeometry.CuspFilling.filledMk P C S hS t'))
    exact ComplexManifold.contMDiffAt_of_comp_isLocalDiffeomorphAt (φ := ψ) (hψ t) hc
end PeriodRealization
end RealizationFunctor
