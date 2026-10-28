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

end ComplexGeometry.CuspFilling
end
