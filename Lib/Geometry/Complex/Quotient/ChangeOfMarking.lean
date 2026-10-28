/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.PeriodQuotient
import Lib.Topology.Covering.Quotient

/-!
# Free proper quotients and change of marking

A group acting freely by biholomorphisms on a finite-dimensional, Hausdorff, locally compact,
second countable complex manifold, with finitely many transporters between any two compact sets,
has a Hausdorff second countable orbit space; the orbit map is a quotient covering and the
quotient carries the complex structure for which the projection is locally biholomorphic.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix Pointwise
set_option autoImplicit false
universe u v w a b
namespace ComplexGeometry
section ProperQuotient
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {X : Type v} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable {G : Type w} [Group G] [MulAction G X]
variable (a : Atlas E X) (hG : ∀ g : G, Hol a.charts a.charts (fun x : X => g • x))
variable (hf : ∀ (g : G) (x : X), g • x = x → g = 1)
variable (hp : ∀ K L : Set X, IsCompact K → IsCompact L → {g : G | (g • K ∩ L).Nonempty}.Finite)
include a hG hf hp in
/-- A free action by biholomorphisms with finitely many transporters between compact sets has a
Hausdorff, second countable orbit space, and the orbit map is a quotient covering map. -/
theorem compact_pair_quotient :
    IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel G X)) G ∧
      T2Space (MulAction.orbitRel.Quotient G X) ∧
      SecondCountableTopology (MulAction.orbitRel.Quotient G X) := by
  have _ : ContinuousConstSMul G X := ⟨fun g => by
    let _ := a.charts
    exact (hG g).continuous⟩
  have _ : ProperlyDiscontinuousSMul G X := ⟨fun {K L} hK hL => by
    simpa only [Set.image_smul] using hp K L hK hL⟩
  have _ : IsCancelSMul G X := isCancelSMul_iff_eq_one_of_smul_eq.mpr hf
  exact ⟨isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul,
    t2Space_of_properlyDiscontinuousSMul_of_t2Space,
    ContinuousConstSMul.secondCountableTopology⟩

/-- The complex structure on the orbit space of a free action with finitely many transporters
between compact sets. -/
def compactPairQuotientAtlas : Atlas E (MulAction.orbitRel.Quotient G X) :=
  quotientAtlas a (compact_pair_quotient a hG hf hp).1 hG

/-- The orbit map and its local inverses are holomorphic for the quotient structure. -/
theorem compactPairQuotientAtlas_local :
    Hol a.charts (compactPairQuotientAtlas a hG hf hp).charts (Quotient.mk (MulAction.orbitRel G X)) ∧
    ∀ x : X, HolOn (compactPairQuotientAtlas a hG hf hp).charts a.charts
      (CoveringQuotient.localInverse (compact_pair_quotient a hG hf hp).1 x)
      (CoveringQuotient.localInverse (compact_pair_quotient a hG hf hp).1 x).source :=
  quotient_locally_biholomorphic a (compact_pair_quotient a hG hf hp).1 hG
end ProperQuotient
/-- The inverse of an equivariant homeomorphism is equivariant along the inverse isomorphism. -/
private theorem symm_equivariant {X : Type w} {Y : Type a} [TopologicalSpace X] [TopologicalSpace Y]
    {G : Type b} {H : Type u} [Group G] [Group H] [MulAction G X] [MulAction H Y]
    (j : X ≃ₜ Y) (θ : G ≃* H) (heq : ∀ g x, j (g • x) = θ g • j x) (h : H) (y : Y) :
    j.symm (h • y) = θ.symm h • j.symm y := by
  apply j.injective
  rw [heq, j.apply_symm_apply, θ.apply_symm_apply, j.apply_symm_apply]

section Descent
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℂ F]
variable {X : Type w} {Y : Type a} [TopologicalSpace X] [TopologicalSpace Y]
variable {G : Type b} {H : Type u} [Group G] [Group H] [MulAction G X] [MulAction H Y]
variable (aX : Atlas E X) (aY : Atlas F Y)
variable (hG : ∀ g : G, Hol aX.charts aX.charts (fun x : X => g • x))
variable (hH : ∀ h : H, Hol aY.charts aY.charts (fun y : Y => h • y))
variable (qX : IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel G X)) G)
variable (qY : IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel H Y)) H)
variable (j : X ≃ₜ Y) (θ : G ≃* H) (heq : ∀ g x, j (g • x) = θ g • j x)

/-- An equivariant homeomorphism `j` along a group isomorphism `θ` descends to a homeomorphism
of the orbit spaces. -/
def equivariantQuotientHomeomorph (j : X ≃ₜ Y) (θ : G ≃* H)
    (heq : ∀ g x, j (g • x) = θ g • j x) : MulAction.orbitRel.Quotient G X ≃ₜ MulAction.orbitRel.Quotient H Y where
  toFun := Quotient.map' j fun x x' ⟨g, hg⟩ => ⟨θ g, by
    change θ g • j x' = j x
    rw [← heq]; exact congrArg j hg⟩
  invFun := Quotient.map' j.symm fun y y' ⟨h, hh⟩ => ⟨θ.symm h, by
    change θ.symm h • j.symm y' = j.symm y
    rw [← symm_equivariant j θ heq]; exact congrArg j.symm hh⟩
  left_inv := fun z => Quotient.inductionOn' z fun x => by
    simp only [Quotient.map'_mk'', Homeomorph.symm_apply_apply]
  right_inv := fun z => Quotient.inductionOn' z fun y => by
    simp only [Quotient.map'_mk'', Homeomorph.apply_symm_apply]
  continuous_toFun := Continuous.quotient_map' j.continuous _
  continuous_invFun := Continuous.quotient_map' j.symm.continuous _

theorem equivariantQuotientHomeomorph_mk (x : X) :
    equivariantQuotientHomeomorph j θ heq (Quotient.mk (MulAction.orbitRel G X) x) =
      Quotient.mk (MulAction.orbitRel H Y) (j x) := rfl

/-- The descended homeomorphism of an equivariant biholomorphism is biholomorphic for the
quotient structures. -/
theorem equivariantQuotient_biholomorphic (hj : Bihol aX.charts aY.charts j) :
    Bihol (quotientAtlas aX qX hG).charts (quotientAtlas aY qY hH).charts
      (equivariantQuotientHomeomorph j θ heq) := by
  have hX := (quotient_locally_biholomorphic aX qX hG).1
  have hY := (quotient_locally_biholomorphic aY qY hH).1
  refine ⟨(quotient_hol_iff aX qX hG _ _).2 ?_, (quotient_hol_iff aY qY hH _ _).2 ?_⟩
  · have : (equivariantQuotientHomeomorph j θ heq) ∘ Quotient.mk (MulAction.orbitRel G X) =
        Quotient.mk (MulAction.orbitRel H Y) ∘ j := rfl
    rw [this]
    let _ := aX.charts
    let _ := aY.charts
    let _ := (quotientAtlas aY qY hH).charts
    exact ContMDiff.comp (I' := 𝓘(ℂ, F)) hY hj.1
  · have : (equivariantQuotientHomeomorph j θ heq).symm ∘ Quotient.mk (MulAction.orbitRel H Y) =
        Quotient.mk (MulAction.orbitRel G X) ∘ j.symm := rfl
    rw [this]
    let _ := aX.charts
    let _ := aY.charts
    let _ := (quotientAtlas aX qX hG).charts
    exact ContMDiff.comp (I' := 𝓘(ℂ, E)) hX hj.2

/-- The descended homeomorphism respects base maps compatible with `j`. -/
theorem equivariantQuotient_base {B : Type v} (p : X → B) (p' : Y → B)
    (pbar : MulAction.orbitRel.Quotient G X → B) (pbar' : MulAction.orbitRel.Quotient H Y → B)
    (hp : ∀ x, pbar (Quotient.mk _ x) = p x) (hp' : ∀ y, pbar' (Quotient.mk _ y) = p' y)
    (hj : ∀ x, p' (j x) = p x) :
    pbar' ∘ equivariantQuotientHomeomorph j θ heq = pbar := by
  funext z
  induction z using Quotient.inductionOn' with
  | h x =>
    change pbar' (Quotient.mk _ (j x)) = pbar (Quotient.mk _ x)
    rw [hp', hp, hj]

include j θ heq in
/-- Freeness and finiteness of compact transporters are invariant under equivariant
homeomorphism. -/
theorem conjugacy_free_proper
    (hf : ∀ (g : G) (x : X), g • x = x → g = 1)
    (hp : ∀ K L : Set X, IsCompact K → IsCompact L → {g : G | (g • K ∩ L).Nonempty}.Finite) :
    (∀ (h : H) (y : Y), h • y = y → h = 1) ∧
    (∀ K L : Set Y, IsCompact K → IsCompact L → {h : H | (h • K ∩ L).Nonempty}.Finite) := by
  refine ⟨fun h y hy => ?_, fun K L hK hL => ?_⟩
  · have hx : θ.symm h • j.symm y = j.symm y := by
      rw [← symm_equivariant j θ heq, hy]
    have := hf _ _ hx
    rw [← θ.apply_symm_apply h, this, map_one]
  · have hfin := hp (j.symm '' K) (j.symm '' L) (hK.image j.symm.continuous)
      (hL.image j.symm.continuous)
    refine (hfin.preimage θ.symm.injective.injOn).subset fun h hh => ?_
    obtain ⟨y, ⟨k, hk, rfl⟩, hyL⟩ := hh
    refine ⟨j.symm (h • k), ⟨j.symm k, ⟨k, hk, rfl⟩, ?_⟩, ⟨h • k, hyL, rfl⟩⟩
    change θ.symm h • j.symm k = j.symm (h • k)
    rw [symm_equivariant j θ heq]
end Descent
end ComplexGeometry
end
