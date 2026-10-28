/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.GroupTheory.FreeProduct.Torsion
import Lib.Topology.Covering.Quotient

/-!
# Free proper diagonal actions of free products of groups

Let a free product `∗ᵢ Hᵢ` act properly discontinuously on a locally compact Hausdorff space `B`,
and act on a Hausdorff space `X` over `B` through an equivariant continuous map `p : X → B`.  If
every factor acts freely on `X`, the whole group acts freely: an element fixing a point fixes its
image in `B`, so it has finite order, hence it is conjugate to an element of a factor
(`Monoid.CoprodI.nontrivial_torsion_conjugate_factor`), which fixes a translate of the point.
Returning group elements for compact sets of `X` return for their compact images in `B`, so the
action on `X` is properly discontinuous, and the orbit projection of `X` is a quotient covering map
(the neighbourhoods are pulled back from compact neighbourhoods in `B`, so no local compactness of
`X` is needed).
-/

universe u v w

noncomputable section

set_option autoImplicit false

open Set Function Filter Topology
open scoped ContDiff Manifold BigOperators Matrix

namespace FreeProductDiagonal

variable {ι : Type u} {H : ι → Type v} [∀ i, Group (H i)]
variable {B X : Type w} [TopologicalSpace B] [TopologicalSpace X]
variable [T2Space B] [LocallyCompactSpace B] [T2Space X]
variable [MulAction (Monoid.CoprodI H) B] [MulAction (Monoid.CoprodI H) X]
variable [ContinuousConstSMul (Monoid.CoprodI H) B]
variable [ContinuousConstSMul (Monoid.CoprodI H) X]
variable [ProperlyDiscontinuousSMul (Monoid.CoprodI H) B]

omit [TopologicalSpace X] [T2Space B] [LocallyCompactSpace B] [T2Space X]
  [ContinuousConstSMul (Monoid.CoprodI H) B] [ContinuousConstSMul (Monoid.CoprodI H) X] in
/-- An element of the free product fixing a point of `X` is trivial. -/
private theorem eq_one_of_smul_eq (p : X → B)
    (heq : ∀ (g : _root_.Monoid.CoprodI H) (x : X), p (g • x)=g • p x)
    (hfactor : ∀ i (h : H i) (x : X), _root_.Monoid.CoprodI.of (M := H) h • x=x → h=1)
    (g : Monoid.CoprodI H) (x : X) (hx : g • x = x) : g = 1 := by
  have hb : g • p x = p x := by rw [← heq, hx]
  have hfin : ((MulAction.stabilizer (Monoid.CoprodI H) (p x) : Subgroup _) : Set _).Finite :=
    (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Monoid.CoprodI H)
      isCompact_singleton isCompact_singleton).subset fun γ hγ =>
        ⟨p x, ⟨p x, rfl, hγ⟩, rfl⟩
  have := hfin.to_subtype
  have hord : IsOfFinOrder g :=
    MonoidHom.isOfFinOrder (MulAction.stabilizer (Monoid.CoprodI H) (p x)).subtype
      (isOfFinOrder_of_finite (⟨g, hb⟩ : MulAction.stabilizer (Monoid.CoprodI H) (p x)))
  by_contra hne
  obtain ⟨i, h, a, hh, rfl⟩ := Monoid.CoprodI.nontrivial_torsion_conjugate_factor g hord hne
  apply hh
  apply hfactor i h (a⁻¹ • x)
  calc Monoid.CoprodI.of h • a⁻¹ • x
      = a⁻¹ • ((a * Monoid.CoprodI.of h * a⁻¹) • x) := by
        simp only [mul_smul, inv_smul_smul]
    _ = a⁻¹ • x := by rw [hx]

set_option linter.unusedSectionVars false in
/-- If every factor acts freely on `X` over a properly discontinuous action on `B`, the free
product acts freely and properly discontinuously on `X`. -/
theorem free_proper_diagonal (p : X → B) (hp : Continuous p)
    (heq : ∀ (g : _root_.Monoid.CoprodI H) (x : X), p (g • x)=g • p x)
    (hfactor : ∀ i (h : H i) (x : X), _root_.Monoid.CoprodI.of (M := H) h • x=x → h=1) :
  IsCancelSMul (Monoid.CoprodI H) X ∧ ProperlyDiscontinuousSMul (Monoid.CoprodI H) X := by
  refine ⟨isCancelSMul_iff_eq_one_of_smul_eq.2 fun g x hx => eq_one_of_smul_eq p heq hfactor g x hx,
    ⟨fun {K L} hK hL => ?_⟩⟩
  refine (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (hK.image hp)
    (hL.image hp)).subset ?_
  rintro γ ⟨_, ⟨z, hz, rfl⟩, hγz⟩
  exact ⟨p (γ • z), ⟨p z, mem_image_of_mem p hz, (heq γ z).symm⟩, mem_image_of_mem p hγz⟩

set_option linter.unusedSectionVars false in
/-- Under the same hypotheses the orbit projection of `X` is a quotient covering map. -/
theorem quotient_cover (p : X → B) (hp : Continuous p)
    (heq : ∀ (g : _root_.Monoid.CoprodI H) (x : X), p (g • x)=g • p x)
    (hfactor : ∀ i (h : H i) (x : X), _root_.Monoid.CoprodI.of (M := H) h • x=x → h=1) :
  IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel (Monoid.CoprodI H) X)) (Monoid.CoprodI H) := by
  have hfree := eq_one_of_smul_eq p heq hfactor
  refine
    { toIsQuotientMap := isQuotientMap_quotient_mk'
      toContinuousConstSMul := inferInstance
      apply_eq_iff_mem_orbit := Quotient.eq''
      disjoint := fun e => ?_ }
  obtain ⟨V, V_cpt, V_nhd⟩ := exists_compact_mem_nhds (p e)
  let Γ₀ := {γ : Monoid.CoprodI H | ((γ • ·) '' V ∩ V).Nonempty ∧ γ • e ≠ e}
  have : Finite Γ₀ :=
    (ProperlyDiscontinuousSMul.finite_disjoint_inter_image V_cpt V_cpt).subset fun _ ↦ And.left
  choose u v hu hv u_v_disjoint using fun γ : Γ₀ ↦ t2_separation_nhds γ.2.2
  refine ⟨p ⁻¹' V ∩ ⋂ γ : Γ₀, (γ.1 • ·) ⁻¹' u γ ∩ v γ,
    inter_mem (hp.continuousAt V_nhd) (iInter_mem.mpr fun γ ↦
      inter_mem ((continuous_const_smul _).continuousAt <| hu γ) (hv γ)), fun γ hγ ↦ ?_⟩
  obtain ⟨_, ⟨z, hz, rfl⟩, hγz⟩ := hγ
  apply hfree γ e
  by_contra h
  rw [mem_inter_iff, mem_iInter] at hz hγz
  have hV : (γ • p z) ∈ V := by
    have := hγz.1
    simp only [mem_preimage, heq] at this
    exact this
  let γ' : Γ₀ := ⟨γ, ⟨_, ⟨p z, hz.1, rfl⟩, hV⟩, h⟩
  exact (u_v_disjoint γ').le_bot ⟨(hz.2 γ').1, (hγz.2 γ').2⟩

end FreeProductDiagonal
