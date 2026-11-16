/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.Topology.Gluing.EndIsotopy

/-!
# Comparing two completions of an exterior

Let an exterior `O` with an open product end `e` be completed by two caps `N`, `N'` along their
punctured parts, and let `H : N ≃ₜ N'` be a homeomorphism over the base which on the punctured
parts is `f(x, r) ↦ f'(Ψ_r x, r)`. If one `Ψ_b` is isotopic to the identity over the angle, the two
completions are homeomorphic over the base: extend the end isotopy to a homeomorphism `K` of the
exterior (`extend_end_isotopy`), and use `K` on the exterior and `H` on the part of the cap of
radius below the radius where `K` is `e(x, r) ↦ e(Ψ_r x, r)`; the remaining points of the cap already
belong to the exterior.

Two completions by different caps are homeomorphic by a given homeomorphism `K` of the exteriors
and a homeomorphism `C` of open subcaps which cover their caps together with the collars, when `K`
and `C` agree on the collar points of the subcap (`compare_capped_completions`).
-/

noncomputable section
open Set Function Topology

namespace ComplexGeometry.CuspFilling

universe u v w z z'

section CapMap

variable {A : Type u} [TopologicalSpace A] {O : Type v} [TopologicalSpace O]
  {N : Type z} [TopologicalSpace N] {N' : Type z'} [TopologicalSpace N'] {a : ℝ}

/-- The cap part of the comparison: `H` below the radius `b'`, and `K` read through the end above. -/
private def capPart (e : A × Radius a → O) (f : A × Radius a → N) (hf : IsOpenEmbedding f)
    (f' : A × Radius a → N') (r : C(N,ℝ)) (hfull : Set.range f={x | r x ≠ 0})
    (b' : ℝ) (hb' : 0 < b') (K : O ≃ₜ O) (H : N ≃ₜ N') (n : N) : Glue e f' := by
  classical
  exact if hn : r n < b' then Glue.inr e f' (H n) else
    Glue.inl e f' (K (e (hf.isEmbedding.toHomeomorph.symm
      ⟨n,by rw [hfull]; exact ne_of_gt (lt_of_lt_of_le hb' (not_lt.1 hn))⟩)))

private theorem capPart_lt (e : A × Radius a → O) (f : A × Radius a → N) (hf : IsOpenEmbedding f)
    (f' : A × Radius a → N') (r : C(N,ℝ)) (hfull : Set.range f={x | r x ≠ 0})
    (b' : ℝ) (hb' : 0 < b') (K : O ≃ₜ O) (H : N ≃ₜ N') (n : N) (hn : r n < b') :
    capPart e f hf f' r hfull b' hb' K H n=Glue.inr e f' (H n) := by
  classical
  simp only [capPart,dif_pos hn]

private theorem capPart_f (e : A × Radius a → O) (f : A × Radius a → N) (hf : IsOpenEmbedding f)
    (f' : A × Radius a → N') (r : C(N,ℝ)) (hfull : Set.range f={x | r x ≠ 0})
    (hfr : ∀ z, r (f z)=z.2.val) (b' : ℝ) (hb' : 0 < b') (K : O ≃ₜ O) (H : N ≃ₜ N')
    (hcompat : ∀ z : A × Radius a, z.2.val < b' → Glue.inl e f' (K (e z))=Glue.inr e f' (H (f z)))
    (w : A × Radius a) :
    capPart e f hf f' r hfull b' hb' K H (f w)=Glue.inl e f' (K (e w)) := by
  classical
  by_cases hw : r (f w) < b'
  · rw [capPart_lt _ _ _ _ _ _ _ _ _ _ _ hw]
    rw [hfr] at hw
    exact (hcompat w hw).symm
  · have h : (⟨f w,mem_range_self w⟩ : Set.range f)=hf.isEmbedding.toHomeomorph w := rfl
    simp only [capPart,dif_neg hw,h,Homeomorph.symm_apply_apply]

private theorem capPart_continuous (e : A × Radius a → O) (he : IsOpenEmbedding e) (f : A × Radius a → N)
    (hf : IsOpenEmbedding f) (f' : A × Radius a → N') (r : C(N,ℝ))
    (hfull : Set.range f={x | r x ≠ 0}) (hfr : ∀ z, r (f z)=z.2.val) (b' : ℝ) (hb' : 0 < b')
    (K : O ≃ₜ O) (H : N ≃ₜ N')
    (hcompat : ∀ z : A × Radius a, z.2.val < b' → Glue.inl e f' (K (e z))=Glue.inr e f' (H (f z))) :
    Continuous (capPart e f hf f' r hfull b' hb' K H) := by
  rw [continuous_iff_continuousAt]
  intro n
  by_cases hn : r n < b'
  · have hev : capPart e f hf f' r hfull b' hb' K H =ᶠ[𝓝 n] fun m => Glue.inr e f' (H m) := by
      filter_upwards [(isOpen_lt r.continuous continuous_const).mem_nhds hn] with m hm
      exact capPart_lt _ _ _ _ _ _ _ _ _ _ _ hm
    exact (((Glue.continuous_inr e f').comp H.continuous).continuousAt).congr hev.symm
  · have hrange : n ∈ Set.range f := by
      rw [hfull]; exact ne_of_gt (lt_of_lt_of_le hb' (not_lt.1 hn))
    have hon : ContinuousOn (capPart e f hf f' r hfull b' hb' K H) (Set.range f) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hr : (Set.range f).domRestrict (capPart e f hf f' r hfull b' hb' K H)=
          Glue.inl e f' ∘ K ∘ e ∘ hf.isEmbedding.toHomeomorph.symm := by
        funext m
        obtain ⟨_,w,rfl⟩ := m
        have h : (⟨f w,mem_range_self w⟩ : Set.range f)=hf.isEmbedding.toHomeomorph w := rfl
        change capPart e f hf f' r hfull b' hb' K H (f w)=
          Glue.inl e f' (K (e (hf.isEmbedding.toHomeomorph.symm ⟨f w,mem_range_self w⟩)))
        rw [capPart_f e f hf f' r hfull hfr b' hb' K H hcompat,h,Homeomorph.symm_apply_apply]
      rw [hr]
      exact (Glue.continuous_inl e f').comp (K.continuous.comp (he.continuous.comp
        hf.isEmbedding.toHomeomorph.symm.continuous))
    exact hon.continuousAt (hf.isOpen_range.mem_nhds hrange)

end CapMap

/-- The completions of an exterior by two caps related by a homeomorphism over the base which on
the punctured parts is an end family isotopic to the identity are homeomorphic over the base. -/
theorem compare_completions {A : Type u} [TopologicalSpace A] [CompactSpace A]
    {O : Type v} [TopologicalSpace O] {B : Type w} [TopologicalSpace B]
    {N : Type z} [TopologicalSpace N] {N' : Type z'} [TopologicalSpace N']
    (a : ℝ) (ha : 0 < a) (θ : A → AddCircle (1:ℝ)) (hθ : Continuous θ)
    (e : A × Radius a → O) (he : IsOpenEmbedding e)
    (closed : ∃ d₀ : ℝ, 0 < d₀ ∧ d₀ < a ∧ ∀ d : ℝ, 0 < d → d ≤ d₀ →
      IsClosed (e '' {z | z.2.val ≤ d}))
    (p : O → B) (β : AddCircle (1:ℝ) × Radius a → B)
    (hp : ∀ z, p (e z)=β (θ z.1,z.2))
    (f : A × Radius a → N) (hf : IsOpenEmbedding f)
    (f' : A × Radius a → N') (hf' : IsOpenEmbedding f')
    (r : C(N,ℝ)) (r' : C(N',ℝ))
    (hr : ∀ x, 0 ≤ r x ∧ r x < a) (hr' : ∀ x, 0 ≤ r' x ∧ r' x < a)
    (hfr : ∀ z, r (f z)=z.2.val) (hfr' : ∀ z, r' (f' z)=z.2.val)
    (hfull : Set.range f={x | r x ≠ 0}) (hfull' : Set.range f'={x | r' x ≠ 0})
    (pN : N → B) (pN' : N' → B) (p₀ : B)
    (hzero : ∀ x, r x=0 → pN x=p₀) (hzero' : ∀ x, r' x=0 → pN' x=p₀)
    (hglue : ∀ z, p (e z)=pN (f z)) (hglue' : ∀ z, p (e z)=pN' (f' z))
    (H : N ≃ₜ N') (hH : ∀ x, pN' (H x)=pN x ∧ r' (H x)=r x)
    (Ψ : Radius a → (A ≃ₜ A))
    (hΨ : Continuous (fun z : Radius a × A => Ψ z.1 z.2))
    (hΨinv : Continuous (fun z : Radius a × A => (Ψ z.1).symm z.2))
    (hover : ∀ r x, θ (Ψ r x)=θ x)
    (hdifference : ∀ x r, H (f (x,r))=f' (Ψ r x,r))
    (b : Radius a) (hb : IsotopyOver θ (Homeomorph.refl A) (Ψ b)) :
    ∃ K : Glue e f ≃ₜ Glue e f',
      ∀ x, Glue.lift p pN' hglue' (K x)=Glue.lift p pN hglue x := by
  classical
  obtain ⟨b',d,hb'0,-,-,-,K,hK,hKe,-⟩ :=
    extend_end_isotopy a ha θ hθ e he closed p β hp Ψ hΨ hΨinv hover b hb
  -- the two compatibilities on the radii below `b'`
  have hcompat : ∀ z : A × Radius a, z.2.val < b' →
      Glue.inl e f' (K (e z))=Glue.inr e f' (H (f z)) := by
    rintro ⟨x,t⟩ ht
    rw [hKe x t ht.le,hdifference]
    exact Glue.inl_eq_inr e f' (Ψ t x,t)
  have hcompat' : ∀ z : A × Radius a, z.2.val < b' →
      Glue.inl e f (K.symm (e z))=Glue.inr e f (H.symm (f' z)) := by
    rintro ⟨y,t⟩ ht
    have h1 : K.symm (e (y,t))=e ((Ψ t).symm y,t) := by
      rw [Homeomorph.symm_apply_eq,hKe _ t ht.le,Homeomorph.apply_symm_apply]
    have h2 : H.symm (f' (y,t))=f ((Ψ t).symm y,t) := by
      rw [Homeomorph.symm_apply_eq,hdifference,Homeomorph.apply_symm_apply]
    rw [h1,h2]
    exact Glue.inl_eq_inr e f ((Ψ t).symm y,t)
  let c := capPart e f hf f' r hfull b' hb'0 K H
  let c' := capPart e f' hf' f r' hfull' b' hb'0 K.symm H.symm
  have hc_f := capPart_f e f hf f' r hfull hfr b' hb'0 K H hcompat
  have hc_f' := capPart_f e f' hf' f r' hfull' hfr' b' hb'0 K.symm H.symm hcompat'
  let Φ : Glue e f → Glue e f' := Glue.lift (fun y => Glue.inl e f' (K y)) c fun q => (hc_f q).symm
  let Φ' : Glue e f' → Glue e f :=
    Glue.lift (fun y => Glue.inl e f (K.symm y)) c' fun q => (hc_f' q).symm
  have hΦc : Continuous Φ := Glue.continuous_lift _ _ _
    ((Glue.continuous_inl e f').comp K.continuous)
    (capPart_continuous e he f hf f' r hfull hfr b' hb'0 K H hcompat)
  have hΦc' : Continuous Φ' := Glue.continuous_lift _ _ _
    ((Glue.continuous_inl e f).comp K.symm.continuous)
    (capPart_continuous e he f' hf' f r' hfull' hfr' b' hb'0 K.symm H.symm hcompat')
  -- the cap part away from the small radii is read through the end
  have hfar (n : N) (hn : ¬ r n < b') : ∃ w, f w=n := by
    have : n ∈ Set.range f := by
      rw [hfull]; exact ne_of_gt (lt_of_lt_of_le hb'0 (not_lt.1 hn))
    exact this
  have hfar' (n : N') (hn : ¬ r' n < b') : ∃ w, f' w=n := by
    have : n ∈ Set.range f' := by
      rw [hfull']; exact ne_of_gt (lt_of_lt_of_le hb'0 (not_lt.1 hn))
    exact this
  have hleft (w : Glue e f) : Φ' (Φ w)=w := by
    induction w using Quot.ind with
    | mk s =>
    rcases s with y | n
    · change Φ' (Glue.inl e f' (K y))=Glue.inl e f y
      change Glue.inl e f (K.symm (K y))=_
      rw [Homeomorph.symm_apply_apply]
    · change Φ' (c n)=Glue.inr e f n
      by_cases hn : r n < b'
      · rw [show c n=Glue.inr e f' (H n) from capPart_lt _ _ _ _ _ _ _ _ _ _ _ hn]
        change c' (H n)=_
        rw [show c' (H n)=Glue.inr e f (H.symm (H n)) from
          capPart_lt _ _ _ _ _ _ _ _ _ _ _ (by rw [(hH n).2]; exact hn),Homeomorph.symm_apply_apply]
      · obtain ⟨w,rfl⟩ := hfar n hn
        rw [show c (f w)=Glue.inl e f' (K (e w)) from hc_f w]
        change Glue.inl e f (K.symm (K (e w)))=_
        rw [Homeomorph.symm_apply_apply]
        exact Glue.inl_eq_inr e f w
  have hright (w : Glue e f') : Φ (Φ' w)=w := by
    induction w using Quot.ind with
    | mk s =>
    rcases s with y | n
    · change Φ (Glue.inl e f (K.symm y))=Glue.inl e f' y
      change Glue.inl e f' (K (K.symm y))=_
      rw [Homeomorph.apply_symm_apply]
    · change Φ (c' n)=Glue.inr e f' n
      by_cases hn : r' n < b'
      · rw [show c' n=Glue.inr e f (H.symm n) from capPart_lt _ _ _ _ _ _ _ _ _ _ _ hn]
        change c (H.symm n)=_
        have hr0 : r (H.symm n) < b' := by
          rw [← (hH (H.symm n)).2,Homeomorph.apply_symm_apply]; exact hn
        rw [show c (H.symm n)=Glue.inr e f' (H (H.symm n)) from
          capPart_lt _ _ _ _ _ _ _ _ _ _ _ hr0,Homeomorph.apply_symm_apply]
      · obtain ⟨w,rfl⟩ := hfar' n hn
        rw [show c' (f' w)=Glue.inl e f (K.symm (e w)) from hc_f' w]
        change Glue.inl e f' (K (K.symm (e w)))=_
        rw [Homeomorph.apply_symm_apply]
        exact Glue.inl_eq_inr e f' w
  refine ⟨⟨⟨Φ,Φ',hleft,hright⟩,hΦc,hΦc'⟩,fun w => ?_⟩
  induction w using Quot.ind with
  | mk s =>
  rcases s with y | n
  · change p (K y)=p y
    exact hK y
  · change Glue.lift p pN' hglue' (c n)=pN n
    by_cases hn : r n < b'
    · rw [show c n=Glue.inr e f' (H n) from capPart_lt _ _ _ _ _ _ _ _ _ _ _ hn]
      exact (hH n).1
    · obtain ⟨w,rfl⟩ := hfar n hn
      rw [show c (f w)=Glue.inl e f' (K (e w)) from hc_f w]
      change p (K (e w))=_
      rw [hK,hglue]


section CapComparison

open Classical in
/-- The cap part of a comparison of two completions: on the collar, the exterior homeomorphism
read through the end; elsewhere (inside the subcap `U`), the cap map. -/
private def capCompare {A O N A' O' N' : Type*} (e : A → O) (f : A → N) (e' : A' → O')
    (f' : A' → N') (U : Set N) (hcover : U ∪ range f = univ) (K : O → O') (C : U → N')
    (n : N) : Glue e' f' :=
  if h : n ∈ range f then Glue.inl e' f' (K (e h.choose)) else
    Glue.inr e' f' (C ⟨n, ((mem_union _ _ _).mp (hcover ▸ mem_univ n)).resolve_right h⟩)

private theorem capCompare_f {A O N A' O' N' : Type*} (e : A → O) (f : A → N) (e' : A' → O')
    (f' : A' → N') (U : Set N) (hcover : U ∪ range f = univ) (K : O → O') (C : U → N')
    (hf : Injective f) (a : A) :
    capCompare e f e' f' U hcover K C (f a) = Glue.inl e' f' (K (e a)) := by
  have h : f a ∈ range f := mem_range_self a
  rw [capCompare, dif_pos h, hf h.choose_spec]

private theorem capCompare_mem {A O N A' O' N' : Type*} (e : A → O) (f : A → N) (e' : A' → O')
    (f' : A' → N') (U : Set N) (hcover : U ∪ range f = univ) (K : O → O') (C : U → N')
    (hf : Injective f)
    (hcompat : ∀ a (h : f a ∈ U), Glue.inl e' f' (K (e a)) = Glue.inr e' f' (C ⟨f a, h⟩))
    {n : N} (hn : n ∈ U) :
    capCompare e f e' f' U hcover K C n = Glue.inr e' f' (C ⟨n, hn⟩) := by
  by_cases hr : n ∈ range f
  · obtain ⟨a, rfl⟩ := hr
    rw [capCompare_f e f e' f' U hcover K C hf a]
    exact hcompat a hn
  · rw [capCompare, dif_neg hr]

private theorem continuous_capCompare {A O N A' O' N' : Type*} [TopologicalSpace A]
    [TopologicalSpace O] [TopologicalSpace N] [TopologicalSpace O'] [TopologicalSpace N']
    (e : A → O) (he : Continuous e) (f : A → N) (hf : IsOpenEmbedding f) (e' : A' → O')
    (f' : A' → N') (U : Set N) (hU : IsOpen U) (hcover : U ∪ range f = univ) (K : O → O')
    (hK : Continuous K) (C : U → N') (hC : Continuous C)
    (hcompat : ∀ a (h : f a ∈ U), Glue.inl e' f' (K (e a)) = Glue.inr e' f' (C ⟨f a, h⟩)) :
    Continuous (capCompare e f e' f' U hcover K C) := by
  rw [continuous_iff_continuousAt]
  intro n
  by_cases hn : n ∈ U
  · have hon : ContinuousOn (capCompare e f e' f' U hcover K C) U := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hr : U.domRestrict (capCompare e f e' f' U hcover K C) = Glue.inr e' f' ∘ C := by
        funext m
        exact capCompare_mem e f e' f' U hcover K C hf.injective hcompat m.2
      rw [hr]
      exact (Glue.continuous_inr e' f').comp hC
    exact hon.continuousAt (hU.mem_nhds hn)
  · have hr : n ∈ range f := ((mem_union _ _ _).mp (hcover ▸ mem_univ n)).resolve_left hn
    have hon : ContinuousOn (capCompare e f e' f' U hcover K C) (range f) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hr' : (range f).domRestrict (capCompare e f e' f' U hcover K C) =
          Glue.inl e' f' ∘ K ∘ e ∘ hf.isEmbedding.toHomeomorph.symm := by
        funext m
        obtain ⟨_, a, rfl⟩ := m
        have h : (⟨f a, mem_range_self a⟩ : range f) = hf.isEmbedding.toHomeomorph a := rfl
        change capCompare e f e' f' U hcover K C (f a) =
          Glue.inl e' f' (K (e (hf.isEmbedding.toHomeomorph.symm ⟨f a, mem_range_self a⟩)))
        rw [capCompare_f e f e' f' U hcover K C hf.injective, h, Homeomorph.symm_apply_apply]
      rw [hr']
      exact (Glue.continuous_inl e' f').comp
        (hK.comp (he.comp hf.isEmbedding.toHomeomorph.symm.continuous))
    exact hon.continuousAt (hf.isOpen_range.mem_nhds hr)

end CapComparison

/-- Two completions `O ∪_f N` and `O' ∪_{f'} N'` along open embeddings are homeomorphic through a
homeomorphism `K` of the exteriors and a homeomorphism `C` from an open subcap `U ⊆ N` onto an open
subcap `V ⊆ N'`, when each subcap covers its cap together with the collar, `K` and `C` agree on
the collar points of `U`, and a point of `U` whose image lies on the collar of `N'` lies on the
collar of `N`: `K` on the exterior, `C` on `U`, and `K` read through the ends on the collar. -/
theorem compare_capped_completions {A O N A' O' N' : Type*} [TopologicalSpace A]
    [TopologicalSpace O] [TopologicalSpace N] [TopologicalSpace A'] [TopologicalSpace O']
    [TopologicalSpace N']
    (e : A → O) (he : IsOpenEmbedding e) (f : A → N) (hf : IsOpenEmbedding f)
    (e' : A' → O') (he' : IsOpenEmbedding e') (f' : A' → N') (hf' : IsOpenEmbedding f')
    (U : Set N) (hU : IsOpen U) (V : Set N') (hV : IsOpen V) (C : U ≃ₜ V)
    (hcover : U ∪ range f = univ) (hcover' : V ∪ range f' = univ) (K : O ≃ₜ O')
    (hcompat : ∀ a (h : f a ∈ U), Glue.inl e' f' (K (e a)) = Glue.inr e' f' (C ⟨f a, h⟩).val)
    (hcore : ∀ n : U, (C n).val ∈ range f' → n.val ∈ range f) :
    ∃ H : Glue e f ≃ₜ Glue e' f', (∀ x, H (Glue.inl e f x) = Glue.inl e' f' (K x)) ∧
      ∀ n (hn : n ∈ U), H (Glue.inr e f n) = Glue.inr e' f' (C ⟨n, hn⟩).val := by
  have hcompat' : ∀ a' (h : f' a' ∈ V),
      Glue.inl e f (K.symm (e' a')) = Glue.inr e f (C.symm ⟨f' a', h⟩).val := by
    intro a' h
    set n := C.symm ⟨f' a', h⟩ with hn
    have hCn : C n = ⟨f' a', h⟩ := C.apply_symm_apply _
    obtain ⟨a, ha⟩ := hcore n (by rw [hCn]; exact mem_range_self a')
    have hfa : f a ∈ U := by rw [ha]; exact n.2
    have hsub : (⟨f a, hfa⟩ : U) = n := Subtype.ext ha
    have h1 := hcompat a hfa
    rw [hsub, hCn, ← Glue.inl_eq_inr e' f' a'] at h1
    have h2 := Glue.inl_injective he'.injective hf'.injective h1
    rw [← h2, Homeomorph.symm_apply_apply, ← ha]
    exact Glue.inl_eq_inr e f a
  let c := capCompare e f e' f' U hcover K (fun n => (C n).val)
  let c' := capCompare e' f' e f V hcover' K.symm (fun n => (C.symm n).val)
  have hc_f : ∀ a, c (f a) = Glue.inl e' f' (K (e a)) :=
    capCompare_f e f e' f' U hcover K (fun n => (C n).val) hf.injective
  have hc_f' : ∀ a, c' (f' a) = Glue.inl e f (K.symm (e' a)) :=
    capCompare_f e' f' e f V hcover' K.symm (fun n => (C.symm n).val) hf'.injective
  have hc_U : ∀ {n : N} (hn : n ∈ U), c n = Glue.inr e' f' (C ⟨n, hn⟩).val := fun hn =>
    capCompare_mem e f e' f' U hcover K (fun n => (C n).val) hf.injective hcompat hn
  have hc_V : ∀ {n : N'} (hn : n ∈ V), c' n = Glue.inr e f (C.symm ⟨n, hn⟩).val := fun hn =>
    capCompare_mem e' f' e f V hcover' K.symm (fun n => (C.symm n).val) hf'.injective hcompat' hn
  let Φ : Glue e f → Glue e' f' :=
    Glue.lift (fun y => Glue.inl e' f' (K y)) c fun q => (hc_f q).symm
  let Φ' : Glue e' f' → Glue e f :=
    Glue.lift (fun y => Glue.inl e f (K.symm y)) c' fun q => (hc_f' q).symm
  have hΦc : Continuous Φ := Glue.continuous_lift _ _ _
    ((Glue.continuous_inl e' f').comp K.continuous)
    (continuous_capCompare e he.continuous f hf e' f' U hU hcover K K.continuous _
      (continuous_subtype_val.comp C.continuous) hcompat)
  have hΦc' : Continuous Φ' := Glue.continuous_lift _ _ _
    ((Glue.continuous_inl e f).comp K.symm.continuous)
    (continuous_capCompare e' he'.continuous f' hf' e f V hV hcover' K.symm K.symm.continuous _
      (continuous_subtype_val.comp C.symm.continuous) hcompat')
  have hleft (w : Glue e f) : Φ' (Φ w) = w := by
    induction w using Quot.ind with
    | mk s =>
    rcases s with y | n
    · change Glue.inl e f (K.symm (K y)) = _
      rw [Homeomorph.symm_apply_apply]
      rfl
    · change Φ' (c n) = Glue.inr e f n
      by_cases hr : n ∈ range f
      · obtain ⟨a, rfl⟩ := hr
        rw [hc_f a]
        change Glue.inl e f (K.symm (K (e a))) = _
        rw [Homeomorph.symm_apply_apply]
        exact Glue.inl_eq_inr e f a
      · have hn : n ∈ U := ((mem_union _ _ _).mp (hcover ▸ mem_univ n)).resolve_right hr
        rw [hc_U hn]
        change c' (C ⟨n, hn⟩).val = _
        rw [hc_V (C ⟨n, hn⟩).2]
        simp only [Subtype.coe_eta, Homeomorph.symm_apply_apply]
  have hright (w : Glue e' f') : Φ (Φ' w) = w := by
    induction w using Quot.ind with
    | mk s =>
    rcases s with y | n
    · change Glue.inl e' f' (K (K.symm y)) = _
      rw [Homeomorph.apply_symm_apply]
      rfl
    · change Φ (c' n) = Glue.inr e' f' n
      by_cases hr : n ∈ range f'
      · obtain ⟨a, rfl⟩ := hr
        rw [hc_f' a]
        change Glue.inl e' f' (K (K.symm (e' a))) = _
        rw [Homeomorph.apply_symm_apply]
        exact Glue.inl_eq_inr e' f' a
      · have hn : n ∈ V := ((mem_union _ _ _).mp (hcover' ▸ mem_univ n)).resolve_right hr
        rw [hc_V hn]
        change c (C.symm ⟨n, hn⟩).val = _
        rw [hc_U (C.symm ⟨n, hn⟩).2]
        simp only [Subtype.coe_eta, Homeomorph.apply_symm_apply]
  exact ⟨⟨⟨Φ, Φ', hleft, hright⟩, hΦc, hΦc'⟩, fun x => rfl, fun n hn => hc_U hn⟩

end ComplexGeometry.CuspFilling
end
