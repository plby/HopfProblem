/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.Topology.Gluing.OpenEmbedding
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-!
# Extending an end isotopy to the exterior

Let `e : A × (0, a) → O` be an open product end whose truncations `e(A × (0, d])` are closed for
small `d`, lying over an angle-radius base, and let `Ψ_r` be a family of homeomorphisms of `A`
over the angle, continuous with its inverses in `(r, x)`. If one `Ψ_b` is isotopic to the identity
over the angle, then there is a homeomorphism of `O` over the base which is `e(x, r) ↦ e(Ψ_r x, r)`
on a smaller end and the identity outside a larger end: between the two radii it runs through
`Ψ_r` up to `Ψ_b` and then back to the identity along the isotopy.
-/

noncomputable section
open Set Function Topology

namespace ComplexGeometry.CuspFilling

universe u v w

/-- The radius interval `(0, a)`. -/
abbrev Radius (a : ℝ) := Set.Ioo (0:ℝ) a

/-- Two homeomorphisms are isotopic through homeomorphisms over a map `p`. -/
def IsotopyOver {A : Type u} [TopologicalSpace A] {B : Type w}
    (p : A → B) (f g : A ≃ₜ A) : Prop :=
  ∃ I : Set.Icc (0:ℝ) 1 → (A ≃ₜ A),
    Continuous (fun z : Set.Icc (0:ℝ) 1 × A => I z.1 z.2) ∧
    Continuous (fun z : Set.Icc (0:ℝ) 1 × A => (I z.1).symm z.2) ∧
    I ⟨0,by constructor <;> norm_num⟩=f ∧ I ⟨1,by constructor <;> norm_num⟩=g ∧ ∀ u x, p (I u x)=p x

/-- A homeomorphism of a product end given radius by radius, continuous with its inverse. -/
private def radialHomeomorph {A : Type u} [TopologicalSpace A] {a : ℝ}
    (Φ : Radius a → (A ≃ₜ A))
    (hΦ : Continuous (fun z : Radius a × A => Φ z.1 z.2))
    (hΦinv : Continuous (fun z : Radius a × A => (Φ z.1).symm z.2)) :
    (A × Radius a) ≃ₜ (A × Radius a) where
  toFun z := (Φ z.2 z.1,z.2)
  invFun z := ((Φ z.2).symm z.1,z.2)
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := (hΦ.comp (continuous_snd.prodMk continuous_fst)).prodMk continuous_snd
  continuous_invFun := (hΦinv.comp (continuous_snd.prodMk continuous_fst)).prodMk continuous_snd

/-- The map `y ↦ e (g (e⁻¹ y))` on the range of `e`, the identity elsewhere. -/
private def endMap {A : Type u} [TopologicalSpace A] {O : Type v} [TopologicalSpace O]
    {a : ℝ} (e : A × Radius a → O) (he : IsOpenEmbedding e) (g : (A × Radius a) ≃ₜ (A × Radius a))
    (y : O) : O := by
  classical
  exact if h : y ∈ range e then e (g (he.isEmbedding.toHomeomorph.symm ⟨y,h⟩)) else y

private theorem endMap_e {A : Type u} [TopologicalSpace A] {O : Type v} [TopologicalSpace O]
    {a : ℝ} (e : A × Radius a → O) (he : IsOpenEmbedding e) (g : (A × Radius a) ≃ₜ (A × Radius a))
    (z : A × Radius a) : endMap e he g (e z)=e (g z) := by
  classical
  have h : (⟨e z,mem_range_self z⟩ : range e)=he.isEmbedding.toHomeomorph z := rfl
  simp only [endMap,dif_pos (mem_range_self z),h,Homeomorph.symm_apply_apply]

private theorem endMap_out {A : Type u} [TopologicalSpace A] {O : Type v} [TopologicalSpace O]
    {a : ℝ} (e : A × Radius a → O) (he : IsOpenEmbedding e) (g : (A × Radius a) ≃ₜ (A × Radius a))
    (y : O) (hy : y ∉ range e) : endMap e he g y=y := by
  classical
  simp only [endMap,dif_neg hy]

private theorem endMap_inv {A : Type u} [TopologicalSpace A] {O : Type v} [TopologicalSpace O]
    {a : ℝ} (e : A × Radius a → O) (he : IsOpenEmbedding e) (g : (A × Radius a) ≃ₜ (A × Radius a))
    (y : O) : endMap e he g.symm (endMap e he g y)=y := by
  by_cases hy : y ∈ range e
  · obtain ⟨z,rfl⟩ := hy
    rw [endMap_e,endMap_e,Homeomorph.symm_apply_apply]
  · rw [endMap_out e he g y hy,endMap_out e he g.symm y hy]

private theorem endMap_continuous {A : Type u} [TopologicalSpace A] {O : Type v} [TopologicalSpace O]
    {a : ℝ} (e : A × Radius a → O) (he : IsOpenEmbedding e) (g : (A × Radius a) ≃ₜ (A × Radius a))
    (m : ℝ) (hm : IsClosed (e '' {z | z.2.val ≤ m}))
    (hg : ∀ z : A × Radius a, m < z.2.val → g z=z) : Continuous (endMap e he g) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ range e
  · have hon : ContinuousOn (endMap e he g) (range e) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hr : (range e).domRestrict (endMap e he g)=
          e ∘ g ∘ he.isEmbedding.toHomeomorph.symm := by
        funext w
        obtain ⟨_,z,rfl⟩ := w
        have h : (⟨e z,mem_range_self z⟩ : range e)=he.isEmbedding.toHomeomorph z := rfl
        change endMap e he g (e z)=e (g (he.isEmbedding.toHomeomorph.symm ⟨e z,mem_range_self z⟩))
        rw [endMap_e,h,Homeomorph.symm_apply_apply]
      rw [hr]
      exact he.continuous.comp (g.continuous.comp he.isEmbedding.toHomeomorph.symm.continuous)
    exact hon.continuousAt (he.isOpen_range.mem_nhds hy)
  · have hyW : y ∈ (e '' {z | z.2.val ≤ m})ᶜ := fun h => hy (image_subset_range _ _ h)
    have hev : endMap e he g =ᶠ[𝓝 y] id := by
      filter_upwards [hm.isOpen_compl.mem_nhds hyW] with w hw
      by_cases hwr : w ∈ range e
      · obtain ⟨z,rfl⟩ := hwr
        have hz : m < z.2.val := by
          by_contra hz
          exact hw ⟨z,not_lt.1 hz,rfl⟩
        rw [endMap_e,hg z hz]
        rfl
      · exact endMap_out e he g w hwr
    exact continuousAt_id.congr hev.symm

/-- A homeomorphism of an open end which is the identity beyond a closed truncation extends by the
identity. -/
private def endExtension {A : Type u} [TopologicalSpace A] {O : Type v} [TopologicalSpace O]
    {a : ℝ} (e : A × Radius a → O) (he : IsOpenEmbedding e) (G : (A × Radius a) ≃ₜ (A × Radius a))
    (m : ℝ) (hm : IsClosed (e '' {z | z.2.val ≤ m}))
    (hG : ∀ z : A × Radius a, m < z.2.val → G z=z) (hG' : ∀ z : A × Radius a, m < z.2.val → G.symm z=z) :
    O ≃ₜ O where
  toFun := endMap e he G
  invFun := endMap e he G.symm
  left_inv := endMap_inv e he G
  right_inv := fun y => by simpa only [Homeomorph.symm_symm] using endMap_inv e he G.symm y
  continuous_toFun := endMap_continuous e he G m hm hG
  continuous_invFun := endMap_continuous e he G.symm m hm hG'

private theorem endExtension_e {A : Type u} [TopologicalSpace A] {O : Type v} [TopologicalSpace O]
    {a : ℝ} (e : A × Radius a → O) (he : IsOpenEmbedding e) (G : (A × Radius a) ≃ₜ (A × Radius a))
    (m : ℝ) (hm : IsClosed (e '' {z | z.2.val ≤ m}))
    (hG : ∀ z : A × Radius a, m < z.2.val → G z=z) (hG' : ∀ z : A × Radius a, m < z.2.val → G.symm z=z)
    (z : A × Radius a) : endExtension e he G m hm hG hG' (e z)=e (G z) :=
  endMap_e e he G z

private theorem endExtension_out {A : Type u} [TopologicalSpace A] {O : Type v} [TopologicalSpace O]
    {a : ℝ} (e : A × Radius a → O) (he : IsOpenEmbedding e) (G : (A × Radius a) ≃ₜ (A × Radius a))
    (m : ℝ) (hm : IsClosed (e '' {z | z.2.val ≤ m}))
    (hG : ∀ z : A × Radius a, m < z.2.val → G z=z) (hG' : ∀ z : A × Radius a, m < z.2.val → G.symm z=z)
    (y : O) (hy : y ∉ range e) : endExtension e he G m hm hG hG' y=y :=
  endMap_out e he G y hy

/-- A family over the angle with one member isotopic to the identity extends from a small end to a
homeomorphism of the exterior over the base, the identity outside a larger end. -/
theorem extend_end_isotopy {A : Type u} [TopologicalSpace A] [CompactSpace A]
    {O : Type v} [TopologicalSpace O] {B : Type w} [TopologicalSpace B]
    (a : ℝ) (ha : 0 < a) (θ : A → AddCircle (1:ℝ)) (hθ : Continuous θ)
    (e : A × Radius a → O) (he : IsOpenEmbedding e)
    (closed : ∃ d₀ : ℝ, 0 < d₀ ∧ d₀ < a ∧ ∀ d : ℝ, 0 < d → d ≤ d₀ →
      IsClosed (e '' {z | z.2.val ≤ d}))
    (p : O → B) (β : AddCircle (1:ℝ) × Radius a → B)
    (hp : ∀ z, p (e z)=β (θ z.1,z.2))
    (Ψ : Radius a → (A ≃ₜ A))
    (hΨ : Continuous (fun z : Radius a × A => Ψ z.1 z.2))
    (hΨinv : Continuous (fun z : Radius a × A => (Ψ z.1).symm z.2))
    (hover : ∀ r x, θ (Ψ r x)=θ x)
    (b : Radius a) (hb : IsotopyOver θ (Homeomorph.refl A) (Ψ b)) :
    ∃ b' d : ℝ, 0 < b' ∧ b' ≤ b.val ∧ b' < d ∧ d < a ∧ ∃ K : O ≃ₜ O,
      (∀ x, p (K x)=p x) ∧
      (∀ x r, r.val ≤ b' → K (e (x,r))=e (Ψ r x,r)) ∧
      ∀ x ∉ e '' {z | z.2.val < d}, K x=x := by
  classical
  obtain ⟨d₀,hd₀,hd₀a,hcl⟩ := closed
  obtain ⟨I,hIc,hIinv,hI0,hI1,hIθ⟩ := hb
  set m := min b.val d₀ with hm
  have hm0 : 0 < m := lt_min b.property.1 hd₀
  have hmb : m ≤ b.val := min_le_left _ _
  have hmd : m ≤ d₀ := min_le_right _ _
  have hma : m < a := lt_of_le_of_lt hmd hd₀a
  set b' := m/2 with hb'
  set c := 3*m/4 with hc
  have hb'0 : 0 < b' := by rw [hb']; linarith
  have hb'c : b' < c := by rw [hb',hc]; linarith
  have hcm : c < m := by rw [hc]; linarith
  -- the reparametrisations
  let σ : ℝ → ℝ := fun r => max b' (min b.val (b'+(r-b')*(b.val-b')/(c-b')))
  have hσ (r : ℝ) : σ r ∈ Radius a :=
    ⟨lt_of_lt_of_le hb'0 (le_max_left _ _),
      lt_of_le_of_lt (max_le (by linarith) (min_le_left _ _)) b.property.2⟩
  have hσc : Continuous σ := by fun_prop
  have hσb' : σ b'=b' := by
    simp only [σ,sub_self,zero_mul,zero_div,add_zero]
    exact max_eq_left (min_le_iff.2 (Or.inr le_rfl))
  have hσc' : σ c=b.val := by
    have hcb : c - b' ≠ 0 := by linarith
    have hin : b'+(c-b')*(b.val-b')/(c-b')=b.val := by field_simp; ring
    simp only [σ]
    rw [hin,min_self]
    exact max_eq_right (by linarith)
  let τ : ℝ → Set.Icc (0:ℝ) 1 := fun r => Set.projIcc 0 1 zero_le_one ((m-r)/(m-c))
  have hτc : Continuous τ := continuous_projIcc.comp (by fun_prop)
  have hτm : τ m=⟨0,by constructor <;> norm_num⟩ := by
    simp only [τ,sub_self,zero_div]
    exact Set.projIcc_left _
  have hτc' : τ c=⟨1,by constructor <;> norm_num⟩ := by
    have hmc : m - c ≠ 0 := by linarith
    simp only [τ,div_self hmc]
    exact Set.projIcc_right _
  -- the radial family
  let Φ : Radius a → (A ≃ₜ A) := fun r =>
    if r.val ≤ b' then Ψ r else if r.val ≤ c then Ψ ⟨σ r.val,hσ r.val⟩ else
      if r.val ≤ m then I (τ r.val) else Homeomorph.refl A
  have hpieces (f₁ f₂ f₃ f₄ : Radius a × A → A) (h₁ : Continuous f₁) (h₂ : Continuous f₂)
      (h₃ : Continuous f₃) (h₄ : Continuous f₄)
      (e₁ : ∀ z : Radius a × A, z.1.val=b' → f₁ z=f₂ z)
      (e₂ : ∀ z : Radius a × A, z.1.val=c → f₂ z=f₃ z)
      (e₃ : ∀ z : Radius a × A, z.1.val=m → f₃ z=f₄ z) :
      Continuous (fun z : Radius a × A => if z.1.val ≤ b' then f₁ z else if z.1.val ≤ c then f₂ z else
        if z.1.val ≤ m then f₃ z else f₄ z) := by
    have hr : Continuous (fun z : Radius a × A => z.1.val) := continuous_subtype_val.comp continuous_fst
    refine Continuous.if_le h₁ (Continuous.if_le h₂ (Continuous.if_le h₃ h₄ hr continuous_const ?_)
      hr continuous_const ?_) hr continuous_const ?_
    · intro z hz; exact e₃ z hz
    · intro z hz
      rw [if_pos (by rw [hz]; exact hcm.le)]
      exact e₂ z hz
    · intro z hz
      rw [if_pos (by rw [hz]; exact hb'c.le)]
      exact e₁ z hz
  have hΦeq (z : Radius a × A) : Φ z.1 z.2=if z.1.val ≤ b' then Ψ z.1 z.2 else if z.1.val ≤ c then
      Ψ ⟨σ z.1.val,hσ z.1.val⟩ z.2 else if z.1.val ≤ m then I (τ z.1.val) z.2 else z.2 := by
    simp only [Φ]; split_ifs <;> rfl
  have hΦeq' (z : Radius a × A) : (Φ z.1).symm z.2=if z.1.val ≤ b' then (Ψ z.1).symm z.2 else
      if z.1.val ≤ c then (Ψ ⟨σ z.1.val,hσ z.1.val⟩).symm z.2 else
      if z.1.val ≤ m then (I (τ z.1.val)).symm z.2 else z.2 := by
    simp only [Φ]; split_ifs <;> rfl
  have hσr : Continuous (fun z : Radius a × A => (⟨σ z.1.val,hσ z.1.val⟩ : Radius a)) :=
    Continuous.subtype_mk (hσc.comp (continuous_subtype_val.comp continuous_fst)) _
  have hτr : Continuous (fun z : Radius a × A => τ z.1.val) :=
    hτc.comp (continuous_subtype_val.comp continuous_fst)
  have hΨb (r : Radius a) (hr : r.val=b') : (⟨σ r.val,hσ r.val⟩ : Radius a)=r := by
    apply Subtype.ext; simp only; rw [hr,hσb']
  have hΨc (r : Radius a) (hr : r.val=c) : (⟨σ r.val,hσ r.val⟩ : Radius a)=b := by
    apply Subtype.ext; simp only; rw [hr,hσc']
  have hΦc : Continuous (fun z : Radius a × A => Φ z.1 z.2) := by
    simp only [hΦeq]
    refine hpieces _ _ _ _ hΨ (hΨ.comp (hσr.prodMk continuous_snd)) (hIc.comp (hτr.prodMk continuous_snd))
      continuous_snd ?_ ?_ ?_
    · intro z hz; simp only [hΨb z.1 hz]
    · intro z hz; rw [hΨc z.1 hz]; simp only [hz,hτc',hI1]
    · intro z hz; simp only [hz,hτm,hI0,Homeomorph.refl_apply]; rfl
  have hΦc' : Continuous (fun z : Radius a × A => (Φ z.1).symm z.2) := by
    simp only [hΦeq']
    refine hpieces _ _ _ _ hΨinv (hΨinv.comp (hσr.prodMk continuous_snd))
      (hIinv.comp (hτr.prodMk continuous_snd)) continuous_snd ?_ ?_ ?_
    · intro z hz; simp only [hΨb z.1 hz]
    · intro z hz; rw [hΨc z.1 hz]; simp only [hz,hτc',hI1]
    · intro z hz; simp only [hz,hτm,hI0,Homeomorph.refl_symm,Homeomorph.refl_apply]; rfl
  let G := radialHomeomorph Φ hΦc hΦc'
  have hΦm (r : Radius a) (hr : m < r.val) : Φ r=Homeomorph.refl A := by
    simp only [Φ,if_neg (not_le.2 (lt_trans (lt_trans hb'c hcm) hr)),if_neg (not_le.2 (lt_trans hcm hr)),
      if_neg (not_le.2 hr)]
  have hG (z : A × Radius a) (hz : m < z.2.val) : G z=z := by
    change (Φ z.2 z.1,z.2)=z
    rw [hΦm z.2 hz]; rfl
  have hG' (z : A × Radius a) (hz : m < z.2.val) : G.symm z=z := by
    change ((Φ z.2).symm z.1,z.2)=z
    rw [hΦm z.2 hz]; rfl
  have hmcl := hcl m hm0 hmd
  let K := endExtension e he G m hmcl hG hG'
  have hθΦ (r : Radius a) (x : A) : θ (Φ r x)=θ x := by
    simp only [Φ]; split_ifs
    · exact hover _ _
    · exact hover _ _
    · exact hIθ _ _
    · rfl
  refine ⟨b',(m+a)/2,hb'0,by rw [hb']; linarith,by rw [hb']; linarith,by linarith,K,?_,?_,?_⟩
  · intro y
    by_cases hy : y ∈ range e
    · obtain ⟨⟨x,r⟩,rfl⟩ := hy
      change p (endExtension e he G m hmcl hG hG' (e (x,r)))=_
      rw [endExtension_e,hp,hp]
      change β (θ (Φ r x),r)=_
      rw [hθΦ]
    · change p (endExtension e he G m hmcl hG hG' y)=_
      rw [endExtension_out _ _ _ _ _ _ _ y hy]
  · intro x r hr
    change endExtension e he G m hmcl hG hG' (e (x,r))=_
    rw [endExtension_e]
    change e (Φ r x,r)=_
    simp only [Φ,if_pos hr]
  · intro y hy
    change endExtension e he G m hmcl hG hG' y=y
    by_cases hyr : y ∈ range e
    · obtain ⟨z,rfl⟩ := hyr
      have hz : m < z.2.val := by
        by_contra hz
        exact hy ⟨z,lt_of_le_of_lt (not_lt.1 hz) (by linarith),rfl⟩
      rw [endExtension_e,hG z hz]
    · exact endExtension_out _ _ _ _ _ _ _ y hyr

end ComplexGeometry.CuspFilling
end
