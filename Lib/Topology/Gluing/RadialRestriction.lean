/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Topology.MappingTorus.RadialCap
import Lib.Topology.Gluing.TruncatedEnd
import Lib.Topology.Gluing.DiagramComparison

/-!
# Restricting a radial gluing to an annulus

Let `O` be glued to a radial cap `C` along `e : A × (0, 1) → O` and `j ∘ τ⁻¹`, where `j` is the
collar of the cap and `τ` a radius-preserving homeomorphism. For `0 < r₀ < r₁ < 1`, the same space
is obtained by gluing only `O ∖ e(A × (0, r₀])` to `{t < r₁}` along the annulus
`A × (r₀, r₁)` (`restrictionHomeomorph`): the comparison map is a continuous open bijection.
-/

noncomputable section
set_option autoImplicit false
open Set

namespace RadialCap
section
universe u v w
variable {A : Type u} [TopologicalSpace A] [CompactSpace A]
    {O : Type v} [TopologicalSpace O] [T2Space O] {C : Type w} [TopologicalSpace C]

/-- The complement in `O` of the truncated end `e(A × (0, r₀])`. -/
abbrev openPart (e : A × MappingTorus.RadialTranslation.Radius → O) (r₀ : ℝ) :=
  {x : O // x ∉ e '' {z | (z.2 : ℝ) ≤ r₀}}

/-- The subcap `{t < r₁}`. -/
abbrev capPart (cap : Data A C) (r₁ : ℝ) := {x : C // cap.height x < r₁}

/-- The annulus `A × (r₀, r₁)`. -/
abbrev annulus (A : Type u) [TopologicalSpace A] (r₀ r₁ : ℝ) :=
  {z : A × MappingTorus.RadialTranslation.Radius // r₀ < (z.2 : ℝ) ∧ (z.2 : ℝ) < r₁}

/-- The collar embedding restricted to the annulus, into the complement of the truncated end. -/
def restrictedOpen (e : A × MappingTorus.RadialTranslation.Radius → O) (he : Topology.IsEmbedding e)
    (r₀ r₁ : ℝ) : annulus A r₀ r₁ → openPart e r₀ := fun a =>
  ⟨e a.1, by
    rintro ⟨z, hz, hez⟩
    rw [he.injective hez] at hz
    exact absurd a.2.1 (not_lt.mpr hz)⟩

/-- The twisted cap collar restricted to the annulus, into the subcap `{t < r₁}`. -/
def restrictedCap (cap : Data A C) (tau : (A × MappingTorus.RadialTranslation.Radius) ≃ₜ (A × MappingTorus.RadialTranslation.Radius))
    (htau : ∀ z, (tau z).2 = z.2) (r₀ r₁ : ℝ) : annulus A r₀ r₁ → capPart cap r₁ := fun a =>
  ⟨cap.collar (tau.symm a.1), by
    have h := htau (tau.symm a.1)
    rw [Homeomorph.apply_symm_apply] at h
    rw [cap.height_collar, ← h]
    exact a.2.2⟩

theorem restrictedOpen_val (e : A × MappingTorus.RadialTranslation.Radius → O) (he : Topology.IsEmbedding e)
    (r₀ r₁ : ℝ) (a : annulus A r₀ r₁) : (restrictedOpen e he r₀ r₁ a).1 = e a.1 :=
  rfl

theorem restrictedCap_val (cap : Data A C) (tau : (A × MappingTorus.RadialTranslation.Radius) ≃ₜ (A × MappingTorus.RadialTranslation.Radius))
    (htau : ∀ z, (tau z).2 = z.2) (r₀ r₁ : ℝ) (a : annulus A r₀ r₁) :
    (restrictedCap cap tau htau r₀ r₁ a).1 = cap.collar (tau.symm a.1) :=
  rfl

omit [CompactSpace A] [T2Space O] in
private theorem symm_radius (tau : (A × MappingTorus.RadialTranslation.Radius) ≃ₜ (A × MappingTorus.RadialTranslation.Radius))
    (htau : ∀ z, (tau z).2 = z.2) (z : A × MappingTorus.RadialTranslation.Radius) : (tau.symm z).2 = z.2 := by
  have h := htau (tau.symm z)
  rw [Homeomorph.apply_symm_apply] at h
  exact h.symm

omit [CompactSpace A] [T2Space O] in
private theorem isOpen_annulus (r₀ r₁ : ℝ) :
    IsOpen {z : A × MappingTorus.RadialTranslation.Radius | r₀ < (z.2 : ℝ) ∧ (z.2 : ℝ) < r₁} :=
  (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)).inter
    (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)

omit [CompactSpace A] [T2Space O] in
private theorem isOpenEmbedding_restrictedCap (cap : Data A C)
    (tau : (A × MappingTorus.RadialTranslation.Radius) ≃ₜ (A × MappingTorus.RadialTranslation.Radius)) (htau : ∀ z, (tau z).2 = z.2) (r₀ r₁ : ℝ) :
    Topology.IsOpenEmbedding (restrictedCap cap tau htau r₀ r₁) := by
  have hP : IsOpen {x : C | cap.height x < r₁} :=
    isOpen_lt cap.height.continuous continuous_const
  rw [← Topology.IsOpenEmbedding.of_comp_iff _ hP.isOpenEmbedding_subtypeVal]
  exact cap.embedding.comp (tau.symm.isOpenEmbedding.comp
    (isOpen_annulus r₀ r₁).isOpenEmbedding_subtypeVal)

/-- The comparison of the gluing over the annulus with the full gluing. -/
def restrictionHomeomorph {A : Type u} [TopologicalSpace A] [CompactSpace A]
    {O : Type v} [TopologicalSpace O] [T2Space O] {C : Type w} [TopologicalSpace C]
    (e : A × MappingTorus.RadialTranslation.Radius → O) (he : Topology.IsOpenEmbedding e)
    (cap : Data A C) (tau : (A × MappingTorus.RadialTranslation.Radius) ≃ₜ (A × MappingTorus.RadialTranslation.Radius)) (htau : ∀ z, (tau z).2 = z.2)
    (rho : ℝ) (hrho : 0 < rho) (hrho1 : rho < 1)
    (hclosed : IsClosed (e '' {z | (z.2 : ℝ) ≤ rho}))
    (r₀ r₁ : ℝ) (hr₀ : 0 < r₀) (hrr : r₀ < r₁) (hr₁ : r₁ < 1) :
    Glue (restrictedOpen e he.isEmbedding r₀ r₁) (restrictedCap cap tau htau r₀ r₁) ≃ₜ
      Glue e (cap.collar ∘ tau.symm) := by
  classical
  let g := cap.collar ∘ tau.symm
  have hg : Topology.IsOpenEmbedding g := cap.embedding.comp tau.symm.isOpenEmbedding
  have hPo : IsOpen {x : O | x ∉ e '' {z | (z.2 : ℝ) ≤ r₀}} :=
    (isClosed_truncated_end e he.isEmbedding rho hrho hclosed r₀
      (hrr.trans hr₁)).isOpen_compl
  have hPc : IsOpen {x : C | cap.height x < r₁} :=
    isOpen_lt cap.height.continuous continuous_const
  let F := Glue.lift (e := restrictedOpen e he.isEmbedding r₀ r₁)
    (f := restrictedCap cap tau htau r₀ r₁) (fun x : openPart e r₀ => Glue.inl e g x.1)
    (fun y : capPart cap r₁ => Glue.inr e g y.1)
    (fun a : annulus A r₀ r₁ => Glue.inl_eq_inr e g a.1)
  have hinj : Function.Injective F := by
    refine Glue.lift_injective _ _ _
      ((Glue.inl_injective he.injective hg.injective).comp Subtype.val_injective)
      ((Glue.inr_injective he.injective hg.injective).comp Subtype.val_injective) ?_
    intro x y hxy
    rcases (Glue.mk_eq_mk_iff he.injective hg.injective).mp hxy with h | ⟨q, hq, hq'⟩ | ⟨q, hq, _⟩
    · exact absurd h Sum.inl_ne_inr
    · have hx : x.1 = e q := Sum.inl_injective hq
      have hy : y.1 = g q := Sum.inr_injective hq'
      have h0 : r₀ < (q.2 : ℝ) := by
        by_contra h
        exact x.2 ⟨q, not_lt.mp h, hx.symm⟩
      have h1 : (q.2 : ℝ) < r₁ := by
        have := y.2
        rw [hy] at this
        change cap.height (cap.collar (tau.symm q)) < r₁ at this
        rwa [cap.height_collar, symm_radius tau htau] at this
      exact ⟨⟨q, h0, h1⟩, Subtype.ext hx, Subtype.ext hy⟩
    · exact absurd hq Sum.inr_ne_inl
  have hsurj : Function.Surjective F := by
    refine Glue.lift_surjective _ _ _ (Set.eq_univ_of_forall fun z => ?_)
    obtain ⟨a, rfl⟩ := Glue.mk_surjective e g z
    rcases a with o | c
    · by_cases ho : o ∈ e '' {z | (z.2 : ℝ) ≤ r₀}
      · obtain ⟨x, hx, rfl⟩ := ho
        refine Or.inr ⟨⟨g x, ?_⟩, (Glue.inl_eq_inr e g x).symm⟩
        change cap.height (cap.collar (tau.symm x)) < r₁
        rw [cap.height_collar, symm_radius tau htau]
        exact lt_of_le_of_lt hx hrr
      · exact Or.inl ⟨⟨o, ho⟩, rfl⟩
    · by_cases hc : cap.height c < r₁
      · exact Or.inr ⟨⟨c, hc⟩, rfl⟩
      · have hne : c ∈ Set.range cap.collar := by
          rw [cap.range_collar]
          exact fun h0 => hc (by rw [h0]; exact hr₀.trans hrr)
        obtain ⟨z, rfl⟩ := hne
        rw [cap.height_collar] at hc
        have hgz : g (tau z) = cap.collar z := by
          change cap.collar (tau.symm (tau z)) = _
          rw [Homeomorph.symm_apply_apply]
        refine Or.inl ⟨⟨e (tau z), ?_⟩, ?_⟩
        · rintro ⟨w, hw, hew⟩
          rw [he.injective hew] at hw
          change ((tau z).2 : ℝ) ≤ r₀ at hw
          rw [htau] at hw
          exact hc (lt_of_le_of_lt hw hrr)
        · change Glue.inl e g (e (tau z)) = Glue.mk e g (Sum.inr (cap.collar z))
          rw [Glue.inl_eq_inr, hgz]
          rfl
  have hcont : Continuous F := Glue.continuous_lift _ _ _
    ((Glue.continuous_inl e g).comp continuous_subtype_val)
    ((Glue.continuous_inr e g).comp continuous_subtype_val)
  have hopen : IsOpenMap F := by
    intro W hW
    have hW' : F '' W = Glue.inl e g '' (Subtype.val '' (Glue.inl _ _ ⁻¹' W)) ∪
        Glue.inr e g '' (Subtype.val '' (Glue.inr _ _ ⁻¹' W)) := by
      ext w
      constructor
      · rintro ⟨v, hv, rfl⟩
        obtain ⟨a, rfl⟩ := Glue.mk_surjective _ _ v
        rcases a with x | y
        · exact Or.inl ⟨x.1, ⟨x, hv, rfl⟩, rfl⟩
        · exact Or.inr ⟨y.1, ⟨y, hv, rfl⟩, rfl⟩
      · rintro (⟨_, ⟨x, hx, rfl⟩, rfl⟩ | ⟨_, ⟨y, hy, rfl⟩, rfl⟩)
        · exact ⟨_, hx, rfl⟩
        · exact ⟨_, hy, rfl⟩
    rw [hW']
    exact (Glue.isOpenMap_inl he hg _ (hPo.isOpenMap_subtype_val _
        (hW.preimage (Glue.continuous_inl _ _)))).union
      (Glue.isOpenMap_inr he hg _ (hPc.isOpenMap_subtype_val _
        (hW.preimage (Glue.continuous_inr _ _))))
  exact (Equiv.ofBijective F ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen hcont hopen

theorem restrictionHomeomorph_values (e : A × MappingTorus.RadialTranslation.Radius → O) (he : Topology.IsOpenEmbedding e)
    (cap : Data A C) (tau : (A × MappingTorus.RadialTranslation.Radius) ≃ₜ (A × MappingTorus.RadialTranslation.Radius)) (htau : ∀ z, (tau z).2 = z.2)
    (rho : ℝ) (hrho : 0 < rho) (hrho1 : rho < 1)
    (hclosed : IsClosed (e '' {z | (z.2 : ℝ) ≤ rho}))
    (r₀ r₁ : ℝ) (hr₀ : 0 < r₀) (hrr : r₀ < r₁) (hr₁ : r₁ < 1) :
    let H := restrictionHomeomorph e he cap tau htau rho hrho hrho1 hclosed r₀ r₁ hr₀ hrr hr₁
    (∀ x, H (Glue.inl _ _ x) = Glue.inl _ _ x.1) ∧
    (∀ x, H (Glue.inr _ _ x) = Glue.inr _ _ x.1) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

end
end RadialCap
