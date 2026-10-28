/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.ProperQuotient
import Lib.Geometry.Complex.BaseChange

/-!
# Quotients of precisely invariant open subsets

Let `G` act freely, properly discontinuously and holomorphically on a complex manifold `M`, let
`H ≤ G` be a subgroup and let `U ⊆ M` be an `H`-invariant open subset with `g U ∩ U ≠ ∅` only for
`g ∈ H`. Then `H` acts on `U` (`restrictedAction`, `restrictedAction_formula`) freely and properly
discontinuously (`restrictedAction_free_proper`), so `U / H` carries the quotient complex structure
(`preciselyInvariantAtlas`). Sending an `H`-orbit to its `G`-orbit identifies `U / H` with the open
image of `U` in `M / G` (`preciselyInvariantImage`, `preciselyInvariantHomeomorph`,
`preciselyInvariantHomeomorph_mk`), and this identification is biholomorphic for the restricted
quotient structure (`preciselyInvariant_biholomorphic`).
-/

noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace
open scoped ContDiff ComplexConjugate Matrix MatrixGroups
set_option autoImplicit false
universe u v w uB uE uV uW uF uG
namespace ComplexGeometry.Finite
section Restriction
variable {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (a : Atlas E M) (G : Type w) [Group G] [MulAction G M] [ContinuousConstSMul G M]
variable [ProperlyDiscontinuousSMul G M] [IsCancelSMul G M]
variable (hG : ∀ g : G, Hol a.charts a.charts (fun x : M => g • x))
variable (H : Subgroup G) (U : Opens M)
variable (hU : ∀ h : H, ∀ x ∈ U, (h:G) • x ∈ U)
variable (hprecise : ∀ g : G, ¬ Disjoint ((fun x : M => g • x) '' (U:Set M)) U → g ∈ H)
/-- The action of the subgroup `H` on its invariant open subset `U`. -/
def restrictedAction (H : Subgroup G) (U : Opens M)
    (hU : ∀ h : H, ∀ x ∈ U, (h:G) • x ∈ U) : MulAction H U where
  smul h x := ⟨(h:G) • x.val, hU h x x.2⟩
  one_smul x := Subtype.ext (by
    show ((1 : H) : G) • x.val = x.val
    rw [Subgroup.coe_one, one_smul])
  mul_smul h k x := Subtype.ext (by
    show ((h*k : H) : G) • x.val = (h:G) • ((k:G) • x.val)
    rw [Subgroup.coe_mul, mul_smul])

/-- The subgroup acts on the invariant subset through the ambient action. -/
theorem restrictedAction_formula (h : H) (x : U) :
    letI := restrictedAction (G := G) H U hU
    ((h • x : U) : M)=(h:G) • x.val := rfl

omit [T2Space M] [SecondCountableTopology M] [ProperlyDiscontinuousSMul G M] [IsCancelSMul G M] in
private theorem restricted_continuousConstSMul :
    letI := restrictedAction (G := G) H U hU
    ContinuousConstSMul H U := by
  let _i := restrictedAction (G := G) H U hU
  exact ⟨fun h => ((continuous_const_smul (h:G)).comp continuous_subtype_val).subtype_mk _⟩

omit [T2Space M] [SecondCountableTopology M] [ProperlyDiscontinuousSMul G M] [IsCancelSMul G M]
  [ContinuousConstSMul G M] [FiniteDimensional ℂ E] in
include hG in
private theorem restricted_holomorphic :
    letI := restrictedAction (G := G) H U hU
    ∀ h : H, Hol (restrictedAtlas a U).charts (restrictedAtlas a U).charts
      (fun x : U => h • x) := by
  let _i := restrictedAction (G := G) H U hU
  intro h
  refine (hol_restricted_iff a U (restrictedAtlas a U) _).2 ?_
  have h₁ := hG (h:G)
  have h₂ := restriction_holomorphic a U
  unfold Hol at h₁ h₂ ⊢
  let _a := a.charts
  let _r := (restrictedAtlas a U).charts
  exact h₁.comp h₂

/-- The restricted action of the subgroup is free and properly discontinuous. -/
theorem restrictedAction_free_proper [ProperlyDiscontinuousSMul G M] [IsCancelSMul G M] :
    letI := restrictedAction (G := G) H U hU
    IsCancelSMul H U ∧ ProperlyDiscontinuousSMul H U := by
  let _i := restrictedAction (G := G) H U hU
  have hc : IsCancelSMul H U :=
    { left_cancel' := fun h x y hxy =>
        Subtype.ext (IsCancelSMul.left_cancel (h:G) x.val y.val (congrArg Subtype.val hxy))
      right_cancel' := fun h k x hx => Subtype.ext
        (IsCancelSMul.right_cancel (h:G) (k:G) x.val (congrArg Subtype.val hx)) }
  refine ⟨hc, ⟨fun {K L} hK hL => ?_⟩⟩
  have hfin := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := G)
    (hK.image continuous_subtype_val) (hL.image continuous_subtype_val)
  refine (hfin.preimage Subtype.val_injective.injOn).subset ?_
  rintro h ⟨_, ⟨x, hx, rfl⟩, hxL⟩
  exact ⟨(h:G) • x.val, ⟨x.val, ⟨x, hx, rfl⟩, rfl⟩, ⟨_, hxL, rfl⟩⟩

/-- The quotient complex structure on `U / H`. -/
def preciselyInvariantAtlas (a : Atlas E M) (G : Type w) [Group G] [MulAction G M]
    [ContinuousConstSMul G M] [ProperlyDiscontinuousSMul G M] [IsCancelSMul G M]
    [T2Space M] [SecondCountableTopology M] [FiniteDimensional ℂ E]
    (hG : ∀ g : G, Hol a.charts a.charts (fun x : M => g • x))
    (H : Subgroup G) (U : Opens M) (hU : ∀ h : H, ∀ x ∈ U, (h:G) • x ∈ U) :
    letI := restrictedAction (G := G) H U hU
    Atlas E (MulAction.orbitRel.Quotient H U) :=
  letI := restrictedAction (G := G) H U hU
  haveI := restricted_continuousConstSMul G H U hU
  haveI := (restrictedAction_free_proper G H U hU).1
  haveI := (restrictedAction_free_proper G H U hU).2
  properAtlas (restrictedAtlas a U) H (restricted_holomorphic a G hG H U hU)

/-- The image of `U` in the orbit space `M / G`, an open subset. -/
def preciselyInvariantImage (G : Type w) [Group G] [MulAction G M] [ContinuousConstSMul G M]
    (U : Opens M) : Opens (MulAction.orbitRel.Quotient G M) :=
  ⟨Quotient.mk (MulAction.orbitRel G M) '' (U:Set M),
    MulAction.isOpenQuotientMap_quotientMk.isOpenMap _ U.isOpen⟩

/-- Sending an `H`-orbit in `U` to its `G`-orbit identifies `U / H` with the image of `U` in
`M / G`. -/
def preciselyInvariantHomeomorph (G : Type w) [Group G] [MulAction G M] [ContinuousConstSMul G M]
    (H : Subgroup G) (U : Opens M) (hU : ∀ h : H, ∀ x ∈ U, (h:G) • x ∈ U)
    (hprecise : ∀ g : G, ¬ Disjoint ((fun x : M => g • x) '' (U:Set M)) U → g ∈ H) :
    letI := restrictedAction (G := G) H U hU
    MulAction.orbitRel.Quotient H U ≃ₜ preciselyInvariantImage G U :=
  letI := restrictedAction (G := G) H U hU
  let Φ : MulAction.orbitRel.Quotient H U → preciselyInvariantImage G U :=
    Quotient.lift (fun x : U => (⟨Quotient.mk (MulAction.orbitRel G M) x.val, x.val, x.2, rfl⟩ :
      preciselyInvariantImage G U)) (fun x y hxy => by
        obtain ⟨h, hh⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 hxy)
        apply Subtype.ext
        show Quotient.mk (MulAction.orbitRel G M) x.val = Quotient.mk (MulAction.orbitRel G M) y.val
        rw [← hh]
        exact Quotient.sound (MulAction.orbitRel_apply.2 ⟨(h:G), rfl⟩))
  have hinj : Function.Injective Φ := by
    intro p p'
    induction p using Quotient.inductionOn with
    | h x =>
    induction p' using Quotient.inductionOn with
    | h y =>
    intro hxy
    have h' : Quotient.mk (MulAction.orbitRel G M) x.val =
        Quotient.mk (MulAction.orbitRel G M) y.val := congrArg Subtype.val hxy
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.exact h'))
    have hgH : g ∈ H := hprecise g (Set.not_disjoint_iff.2 ⟨x.val, ⟨y.val, y.2, hg⟩, x.2⟩)
    apply Quotient.sound
    show MulAction.orbitRel H U x y
    exact MulAction.orbitRel_apply.2 ⟨⟨g, hgH⟩, Subtype.ext hg⟩
  have hsurj : Function.Surjective Φ := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨Quotient.mk _ ⟨x, hx⟩, rfl⟩
  have hcont : Continuous Φ :=
    Continuous.quotient_lift ((continuous_quotient_mk'.comp continuous_subtype_val).subtype_mk _) _
  have hopen : IsOpenMap Φ := by
    intro V hV
    have hpre : IsOpen ((Quotient.mk (MulAction.orbitRel H U)) ⁻¹' V) :=
      hV.preimage continuous_quotient_mk'
    have hA : IsOpen (Subtype.val '' ((Quotient.mk (MulAction.orbitRel H U)) ⁻¹' V)) :=
      U.isOpen.isOpenMap_subtype_val _ hpre
    have hB := (MulAction.isOpenQuotientMap_quotientMk (Γ := G) (T := M)).isOpenMap _ hA
    have heq : Φ '' V = Subtype.val ⁻¹' (Quotient.mk (MulAction.orbitRel G M) ''
        (Subtype.val '' ((Quotient.mk (MulAction.orbitRel H U)) ⁻¹' V))) := by
      ext ⟨z, hz⟩
      constructor
      · rintro ⟨p, hp, hpz⟩
        induction p using Quotient.inductionOn with
        | h x => exact ⟨x.val, ⟨x, hp, rfl⟩, congrArg Subtype.val hpz⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, hxz⟩
        exact ⟨Quotient.mk _ x, hx, Subtype.ext hxz⟩
    rw [heq]
    exact hB.preimage continuous_subtype_val
  (Equiv.ofBijective Φ ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen hcont hopen

/-- The identification sends the `H`-orbit of `x` to its `G`-orbit. -/
theorem preciselyInvariantHomeomorph_mk (x : U) :
    letI := restrictedAction (G := G) H U hU
    (preciselyInvariantHomeomorph G H U hU hprecise (Quotient.mk _ x)).val =
      Quotient.mk (MulAction.orbitRel G M) x.val := rfl

/-- The identification of `U / H` with the image of `U` in `M / G` is biholomorphic. -/
theorem preciselyInvariant_biholomorphic :
    letI := restrictedAction (G := G) H U hU
    Bihol (preciselyInvariantAtlas a G hG H U hU).charts
      (restrictedAtlas (properAtlas a G hG) (preciselyInvariantImage G U)).charts
      (preciselyInvariantHomeomorph G H U hU hprecise) := by
  let _i := restrictedAction (G := G) H U hU
  have _s := restricted_continuousConstSMul G H U hU
  have _f := (restrictedAction_free_proper G H U hU).1
  have _p := (restrictedAction_free_proper G H U hU).2
  have hHcov := (properAtlas_cover (restrictedAtlas a U) H (restricted_holomorphic a G hG H U hU)).1
  have hGcov := (properAtlas_cover a G hG).1
  let _a := a.charts
  have _am := a.manifold
  let _g := (properAtlas a G hG).charts
  have _gm := (properAtlas a G hG).manifold
  -- the projection restricted to `U`, into the image of `U`
  have hψ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) 1
      (fun x : U => (⟨Quotient.mk (MulAction.orbitRel G M) x.val, x.val, x.2, rfl⟩ :
        preciselyInvariantImage G U)) :=
    ComplexManifold.IsLocalDiffeomorph.restrictOpens hGcov U (preciselyInvariantImage G U)
      (fun x hx => ⟨x, hx, rfl⟩)
  let _h := (preciselyInvariantAtlas a G hG H U hU).charts
  constructor
  · refine (properAtlas_descent (restrictedAtlas a U) H (restricted_holomorphic a G hG H U hU)
      (restrictedAtlas (properAtlas a G hG) (preciselyInvariantImage G U)) _).2 ?_
    exact hψ.contMDiff
  · show ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (preciselyInvariantHomeomorph G H U hU hprecise).symm
    intro y
    obtain ⟨_, x, hx, rfl⟩ := y
    have hcomp : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) 1
        ((preciselyInvariantHomeomorph G H U hU hprecise).symm ∘
          (fun x : U => (⟨Quotient.mk (MulAction.orbitRel G M) x.val, x.val, x.2, rfl⟩ :
            preciselyInvariantImage G U))) ⟨x, hx⟩ := by
      have heq : ((preciselyInvariantHomeomorph G H U hU hprecise).symm ∘
          (fun x : U => (⟨Quotient.mk (MulAction.orbitRel G M) x.val, x.val, x.2, rfl⟩ :
            preciselyInvariantImage G U))) = Quotient.mk (MulAction.orbitRel H U) := by
        funext x
        rw [Function.comp_apply, Homeomorph.symm_apply_eq]
        rfl
      rw [heq]
      exact (hHcov ⟨x, hx⟩).contMDiffAt
    exact ComplexManifold.contMDiffAt_of_comp_isLocalDiffeomorphAt (hψ ⟨x, hx⟩) hcomp
end Restriction
end ComplexGeometry.Finite
end
