/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module

public import Lib.Algebra.MarkedLatticeExtensions.Basic
public import Mathlib.CategoryTheory.Groupoid.Basic
public import Mathlib.CategoryTheory.Equivalence

/-!
# Gauge changes and the reconstruction groupoids

Replacing the splitting vector `s` by `s + t` changes a presentation by the simultaneous gauge
`η g ↦ η g + (R g t - t)`, `m_i ↦ m_i - c_i t` (`gauge`), and every vector of charge one is
reached exactly once. More generally an isomorphism of presentations is a kernel isomorphism
together with a shift; these are exactly the marked isomorphisms of the reconstructions
(`all_isomorphisms`), and reconstruction is an equivalence of the two groupoids
(`reconstructionEquivalence`).
-/

@[expose] public noncomputable section

open CategoryTheory
namespace MarkedLatticeExtension
universe u v w
variable {G K L I : Type u} [Group G] [AddCommGroup K] [AddCommGroup L]
variable {R : Type v} [CommRing R] {M M' : Type u}
    [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M']

/-- The gauge change of a presentation by a kernel vector `t`: the presentation obtained by
moving the splitting vector from `s` to `s + t`. -/
def gauge (P : Presentation G K I) (t : K) : Presentation G K I where
  R := P.R
  eta g := P.eta g + (P.R g t - t)
  cocycle g h := by
    rw [P.cocycle, map_mul, LinearEquiv.mul_apply, map_add, map_sub]
    abel
  charge := P.charge
  mark i := P.mark i - P.charge i • t

/-- The coordinate change `(k, n) ↦ (k - n t, n)` of `K × ℤ`. -/
def gaugeMap (t : K) : (K × ℤ) ≃+ (K × ℤ) where
  toFun x := (x.1 - x.2 • t,x.2)
  invFun x := (x.1 + x.2 • t,x.2)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  map_add' x y := by ext <;> simp [add_smul]; abel

/-- The marked isomorphism between the reconstruction of a presentation and that of its gauge
change. -/
def gaugeIso (P : Presentation G K I) (t : K) :
    MarkedIso (reconstruct P) (reconstruct (gauge P t)) where
  kernelEquiv := AddEquiv.refl K
  totalEquiv := gaugeMap t
  inl_comm k := by
    change ((k, (0 : ℤ)).1 - (0 : ℤ) • t, (0 : ℤ)) = (k, 0); simp
  charge_comm x := rfl
  action_comm g x := by
    change (P.R g x.1 + x.2 • P.eta g - x.2 • t, x.2) =
      (P.R g (x.1 - x.2 • t) + x.2 • (P.eta g + (P.R g t - t)), x.2)
    simp only [map_sub, map_zsmul, smul_add, smul_sub]
    congr 1; abel
  mark_comm i := rfl

theorem presentation_ext (P P' : Presentation G K I) (hR : P.R = P'.R)
    (heta : ∀ g, P.eta g = P'.eta g) (hc : ∀ i, P.charge i = P'.charge i)
    (hm : ∀ i, P.mark i = P'.mark i) : P = P' := by
  obtain ⟨R1, eta1, c1, ch1, m1⟩ := P
  obtain ⟨R2, eta2, c2, ch2, m2⟩ := P'
  simp only at hR
  subst hR
  have h1 : eta1 = eta2 := funext heta
  have h2 : ch1 = ch2 := funext hc
  have h3 : m1 = m2 := funext hm
  subst h1 h2 h3
  rfl

theorem splitting_change (E : MarkedExtension G K L I) (s : L)
    (hs : E.rightHom s = 1) (t : K) :
    ∃ hs' : E.rightHom (s + E.inl t) = 1,
      extract E (s + E.inl t) hs' = gauge (extract E s hs) t ∧
      (gaugeMap t).trans (splitEquiv E (s + E.inl t) hs') = splitEquiv E s hs := by
  have hs' : E.rightHom (s + E.inl t) = 1 := by
    rw [map_add, AddGroupExtension.rightHom_inl, hs, add_zero]
  refine ⟨hs', ?_, ?_⟩
  · have e1 := extract_equations E s hs
    have e2 := extract_equations E (s + E.inl t) hs'
    have heta : ∀ g, (extract E (s + E.inl t) hs').eta g =
        (extract E s hs).eta g + (E.R g t - t) := fun g => by
      apply E.inl_injective
      rw [e2.1]
      simp only [map_add, map_sub]
      rw [e1.1, ← E.inl_equivariant]
      abel
    have hmark : ∀ i, (extract E (s + E.inl t) hs').mark i =
        (extract E s hs).mark i - E.rightHom (E.mark i) • t := fun i => by
      apply E.inl_injective
      rw [e2.2.1, map_sub, e1.2.1, map_zsmul, smul_add]
      abel
    exact presentation_ext _ _ rfl heta (fun _ => rfl) hmark
  · ext ⟨k, n⟩
    change E.inl (k - n • t) + n • (s + E.inl t) = E.inl k + n • s
    rw [map_sub, map_zsmul, smul_add]
    abel

theorem splitting_torsor (E : MarkedExtension G K L I) (s : L)
    (hs : E.rightHom s = 1) (s' : L) (hs' : E.rightHom s' = 1) :
    ∃! t : K, s' = s + E.inl t := by
  have hmem : s' - s ∈ E.rightHom.ker := by
    simp [AddMonoidHom.mem_ker, hs, hs']
  rw [← E.range_inl_eq_ker_rightHom] at hmem
  obtain ⟨t, ht⟩ := hmem
  refine ⟨t, show s' = s + E.inl t by rw [ht]; abel, fun t' ht' => E.inl_injective ?_⟩
  rw [ht, ht']; abel

theorem gauge_data (P : Presentation G K I) (t : K) (g : G) (i : I) :
    (gauge P t).R = P.R ∧ (gauge P t).eta g = P.eta g + (P.R g t-t) ∧
    (gauge P t).mark i = P.mark i-P.charge i • t ∧ (gauge P t).charge i = P.charge i :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem gaugeMap_apply (t : K) (x : K × ℤ) : gaugeMap t x = (x.1-x.2 • t,x.2) := rfl

end MarkedLatticeExtension
open CategoryTheory
namespace MarkedLatticeExtension
universe u v w
variable {G K L I : Type u} [Group G] [AddCommGroup K] [AddCommGroup L]
variable {R : Type v} [CommRing R] {M M' : Type u}
    [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M']

/-- An isomorphism of presentations: a kernel isomorphism and a shift relating the actions,
cocycles, charges and marks. -/
structure PresentationIso {K' : Type u} [AddCommGroup K']
    (P : Presentation G K I) (P' : Presentation G K' I) where
  kernelEquiv : K ≃+ K'
  shift : K'
  action_comm : ∀ g k, kernelEquiv (P.R g k) = P'.R g (kernelEquiv k)
  eta_comm : ∀ g, P'.eta g = kernelEquiv (P.eta g) + (P'.R g shift - shift)
  charge_comm : ∀ i, P'.charge i = P.charge i
  mark_comm : ∀ i, P'.mark i = kernelEquiv (P.mark i) - P.charge i • shift

/-- The map `(k, n) ↦ (f k - n t, n)` of `K × ℤ` to `K' × ℤ`. -/
def comparisonMap {K' : Type u} [AddCommGroup K'] (f : K ≃+ K') (t : K') :
    (K × ℤ) ≃+ (K' × ℤ) where
  toFun x := (f x.1 - x.2 • t,x.2)
  invFun x := (f.symm (x.1 + x.2 • t),x.2)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  map_add' x y := by ext <;> simp [add_smul]; abel

/-- The marked isomorphism of reconstructions defined by an isomorphism of presentations. -/
def comparisonIso {K' : Type u} [AddCommGroup K']
    {P : Presentation G K I} {P' : Presentation G K' I}
    (c : PresentationIso P P') : MarkedIso (reconstruct P) (reconstruct P') where
  kernelEquiv := c.kernelEquiv
  totalEquiv := comparisonMap c.kernelEquiv c.shift
  inl_comm k := by
    change (c.kernelEquiv k - (0 : ℤ) • c.shift, (0 : ℤ)) = (c.kernelEquiv k, 0); simp
  charge_comm x := rfl
  action_comm g x := by
    change (c.kernelEquiv (P.R g x.1 + x.2 • P.eta g) - x.2 • c.shift, x.2) =
      (P'.R g (c.kernelEquiv x.1 - x.2 • c.shift) + x.2 • P'.eta g, x.2)
    rw [c.eta_comm, map_add, map_zsmul, c.action_comm]
    simp only [map_sub, map_zsmul, smul_add, smul_sub]
    congr 1; abel
  mark_comm i := by
    change (c.kernelEquiv (P.mark i) - P.charge i • c.shift, P.charge i) =
      (P'.mark i, P'.charge i)
    rw [c.mark_comm, c.charge_comm]

theorem comparison_coherence {K' K'' : Type u} [AddCommGroup K'] [AddCommGroup K'']
    (f : K ≃+ K') (f' : K' ≃+ K'') (t : K') (t' : K'') :
    (comparisonMap f t).trans (comparisonMap f' t') =
      comparisonMap (f.trans f') (f' t + t') ∧
    (comparisonMap f t).symm = comparisonMap f.symm (-f.symm t) ∧
    comparisonMap (AddEquiv.refl K) 0 = AddEquiv.refl (K × ℤ) := by
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨k, n⟩
    · change f' (f k - n • t) - n • t' = f' (f k) - n • (f' t + t')
      rw [map_sub, map_zsmul, smul_add]; abel
    · rfl
  · ext ⟨k, n⟩
    · change f.symm (k + n • t) = f.symm k - n • -f.symm t
      rw [map_add, map_zsmul, smul_neg, sub_neg_eq_add]
    · rfl
  · ext ⟨k, n⟩
    · change k - n • (0 : K) = k; simp
    · rfl

theorem gauge_coherence (P : Presentation G K I) (t t' : K) :
    gauge (gauge P t) t' = gauge P (t + t') ∧ gauge P 0 = P ∧
    (gaugeMap t).trans (gaugeMap t') = gaugeMap (t + t') := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨R1, eta1, c1, ch1, m1⟩ := P
    simp only [gauge, Presentation.mk.injEq, true_and]
    refine ⟨funext fun g => ?_, funext fun i => ?_⟩
    · change eta1 g + (R1 g t - t) + (R1 g t' - t') = eta1 g + (R1 g (t + t') - (t + t'))
      rw [map_add]; abel
    · change m1 i - ch1 i • t - ch1 i • t' = m1 i - ch1 i • (t + t')
      rw [smul_add]; abel
  · obtain ⟨R1, eta1, c1, ch1, m1⟩ := P
    simp only [gauge, Presentation.mk.injEq, true_and]
    refine ⟨funext fun g => ?_, funext fun i => ?_⟩ <;> simp
  · ext ⟨k, n⟩
    · change k - n • t - n • t' = k - n • (t + t')
      rw [smul_add]; abel
    · rfl

theorem comparisonMap_apply {K' : Type u} [AddCommGroup K'] (f : K ≃+ K') (t : K')
    (x : K × ℤ) : comparisonMap f t x = (f x.1-x.2 • t,x.2) := rfl

end MarkedLatticeExtension
open CategoryTheory
namespace MarkedLatticeExtension
universe u v w
variable {G K L I : Type u} [Group G] [AddCommGroup K] [AddCommGroup L]
variable {R : Type v} [CommRing R] {M M' : Type u}
    [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M']

/-- A presentation on a small abelian group, as an object of the presentation groupoid. -/
structure PresentationObject (G I : Type u) [Group G] where
  carrier : Type u
  [abelian : AddCommGroup carrier]
  data : Presentation G carrier I
attribute [instance] PresentationObject.abelian

/-- A marked extension of small abelian groups, as an object of the extension groupoid. -/
structure ExtensionObject (G I : Type u) [Group G] where
  kernel : Type u
  total : Type u
  [kernelAbelian : AddCommGroup kernel]
  [totalAbelian : AddCommGroup total]
  data : MarkedExtension G kernel total I
attribute [instance] ExtensionObject.kernelAbelian ExtensionObject.totalAbelian

theorem presentationIso_ext {K' : Type u} [AddCommGroup K']
    {P : Presentation G K I} {P' : Presentation G K' I} {c c' : PresentationIso P P'}
    (h1 : c.kernelEquiv = c'.kernelEquiv) (h2 : c.shift = c'.shift) : c = c' := by
  cases c; cases c'; cases h1; cases h2; rfl

theorem markedIso_ext {K' L' K'' L'' : Type u} [AddCommGroup K'] [AddCommGroup L']
    [AddCommGroup K''] [AddCommGroup L'']
    {E : MarkedExtension G K' L' I} {E' : MarkedExtension G K'' L'' I} {e e' : MarkedIso E E'}
    (h1 : e.kernelEquiv = e'.kernelEquiv) (h2 : e.totalEquiv = e'.totalEquiv) : e = e' := by
  cases e; cases e'; cases h1; cases h2; rfl

/-- The identity isomorphism of a presentation. -/
def presentationIsoRefl (P : Presentation G K I) : PresentationIso P P where
  kernelEquiv := AddEquiv.refl K
  shift := 0
  action_comm _ _ := rfl
  eta_comm _ := by simp
  charge_comm _ := rfl
  mark_comm _ := by simp

/-- The composite of two isomorphisms of presentations. -/
def presentationIsoTrans {K' K'' : Type u} [AddCommGroup K'] [AddCommGroup K'']
    {P : Presentation G K I} {P' : Presentation G K' I} {P'' : Presentation G K'' I}
    (f : PresentationIso P P') (g : PresentationIso P' P'') : PresentationIso P P'' where
  kernelEquiv := f.kernelEquiv.trans g.kernelEquiv
  shift := g.kernelEquiv f.shift + g.shift
  action_comm x k := by
    simp only [AddEquiv.trans_apply]; rw [f.action_comm, g.action_comm]
  eta_comm x := by
    simp only [AddEquiv.trans_apply]
    rw [g.eta_comm, f.eta_comm, map_add, map_sub, g.action_comm, map_add]
    abel
  charge_comm i := by rw [g.charge_comm, f.charge_comm]
  mark_comm i := by
    simp only [AddEquiv.trans_apply]
    rw [g.mark_comm, f.mark_comm, f.charge_comm, map_sub, map_zsmul, smul_add]
    abel

/-- The inverse of an isomorphism of presentations. -/
def presentationIsoSymm {K' : Type u} [AddCommGroup K']
    {P : Presentation G K I} {P' : Presentation G K' I}
    (f : PresentationIso P P') : PresentationIso P' P where
  kernelEquiv := f.kernelEquiv.symm
  shift := -f.kernelEquiv.symm f.shift
  action_comm x k := by
    apply f.kernelEquiv.injective
    rw [AddEquiv.apply_symm_apply, f.action_comm, AddEquiv.apply_symm_apply]
  eta_comm x := by
    apply f.kernelEquiv.injective
    rw [f.eta_comm, map_add, AddEquiv.apply_symm_apply, map_sub, f.action_comm, map_neg,
      map_neg, AddEquiv.apply_symm_apply]
    abel
  charge_comm i := (f.charge_comm i).symm
  mark_comm i := by
    apply f.kernelEquiv.injective
    rw [f.mark_comm, map_sub, AddEquiv.apply_symm_apply, map_zsmul, map_neg,
      AddEquiv.apply_symm_apply, f.charge_comm, smul_neg, sub_neg_eq_add, sub_add_cancel]

/-- The identity marked isomorphism. -/
def markedIsoRefl {K' L' : Type u} [AddCommGroup K'] [AddCommGroup L']
    (E : MarkedExtension G K' L' I) : MarkedIso E E where
  kernelEquiv := AddEquiv.refl K'
  totalEquiv := AddEquiv.refl L'
  inl_comm _ := rfl
  charge_comm _ := rfl
  action_comm _ _ := rfl
  mark_comm _ := rfl

/-- The composite of two marked isomorphisms. -/
def markedIsoTrans {K' L' K'' L'' K''' L''' : Type u} [AddCommGroup K']
    [AddCommGroup L'] [AddCommGroup K''] [AddCommGroup L''] [AddCommGroup K''']
    [AddCommGroup L''']
    {E : MarkedExtension G K' L' I} {E' : MarkedExtension G K'' L'' I}
    {E'' : MarkedExtension G K''' L''' I}
    (f : MarkedIso E E') (g : MarkedIso E' E'') : MarkedIso E E'' where
  kernelEquiv := f.kernelEquiv.trans g.kernelEquiv
  totalEquiv := f.totalEquiv.trans g.totalEquiv
  inl_comm k := by simp only [AddEquiv.trans_apply]; rw [f.inl_comm, g.inl_comm]
  charge_comm x := by simp only [AddEquiv.trans_apply]; rw [g.charge_comm, f.charge_comm]
  action_comm x y := by simp only [AddEquiv.trans_apply]; rw [f.action_comm, g.action_comm]
  mark_comm i := by simp only [AddEquiv.trans_apply]; rw [f.mark_comm, g.mark_comm]

/-- The inverse of a marked isomorphism. -/
def markedIsoSymm {K' L' K'' L'' : Type u} [AddCommGroup K'] [AddCommGroup L']
    [AddCommGroup K''] [AddCommGroup L'']
    {E : MarkedExtension G K' L' I} {E' : MarkedExtension G K'' L'' I}
    (f : MarkedIso E E') : MarkedIso E' E where
  kernelEquiv := f.kernelEquiv.symm
  totalEquiv := f.totalEquiv.symm
  inl_comm k := by
    rw [AddEquiv.symm_apply_eq, f.inl_comm, AddEquiv.apply_symm_apply]
  charge_comm x := by
    rw [← f.charge_comm, AddEquiv.apply_symm_apply]
  action_comm x y := by
    rw [AddEquiv.symm_apply_eq, f.action_comm, AddEquiv.apply_symm_apply]
  mark_comm i := by
    rw [AddEquiv.symm_apply_eq, f.mark_comm]

/-- A marked isomorphism of reconstructions is `(k, n) ↦ (f k + n a, n)` with `(a, 1)` the image
of `(0, 1)`. -/
theorem markedIso_reconstruct_totalEquiv {K' : Type u} [AddCommGroup K']
    {P : Presentation G K I} {P' : Presentation G K' I}
    (e : MarkedIso (reconstruct P) (reconstruct P')) (x : K × ℤ) :
    e.totalEquiv x = (e.kernelEquiv x.1 + x.2 • (e.totalEquiv (0, 1)).1, x.2) := by
  obtain ⟨k, n⟩ := x
  have hc : (e.totalEquiv (0, 1)).2 = 1 := e.charge_comm (0, 1)
  have hx : ((k, n) : K × ℤ) = (reconstruct P).inl k + n • ((0 : K), (1 : ℤ)) := by
    change (k, n) = (k, 0) + n • (0, 1); ext <;> simp
  conv_lhs => rw [hx, map_add, map_zsmul, e.inl_comm]
  change (e.kernelEquiv k, 0) + n • e.totalEquiv (0, 1) = _
  ext
  · simp
  · simp [hc]

/-- The isomorphism of presentations underlying a marked isomorphism of reconstructions: the
kernel isomorphism, and the shift `-a` read off from `(0, 1) ↦ (a, 1)`. -/
def presentationIsoOfMarkedIso {K' : Type u} [AddCommGroup K']
    {P : Presentation G K I} {P' : Presentation G K' I}
    (e : MarkedIso (reconstruct P) (reconstruct P')) : PresentationIso P P' where
  kernelEquiv := e.kernelEquiv
  shift := -(e.totalEquiv (0, 1)).1
  action_comm g k := by
    have h := congrArg Prod.fst (e.action_comm g (k, 0))
    rw [markedIso_reconstruct_totalEquiv e ((reconstruct P).A g (k, 0)),
      markedIso_reconstruct_totalEquiv e (k, 0), reconstruct_apply, reconstruct_apply] at h
    simpa using h
  eta_comm g := by
    have h := congrArg Prod.fst (e.action_comm g (0, 1))
    rw [markedIso_reconstruct_totalEquiv e ((reconstruct P).A g (0, 1)),
      markedIso_reconstruct_totalEquiv e (0, 1), reconstruct_apply, reconstruct_apply] at h
    simp only [map_zero, zero_add, one_smul] at h
    rw [eq_sub_of_add_eq' h.symm, map_neg]
    abel
  charge_comm i := by
    have h := congrArg Prod.snd (e.mark_comm i)
    rw [markedIso_reconstruct_totalEquiv e ((reconstruct P).mark i)] at h
    exact h.symm
  mark_comm i := by
    have h := congrArg Prod.fst (e.mark_comm i)
    rw [markedIso_reconstruct_totalEquiv e ((reconstruct P).mark i)] at h
    change e.kernelEquiv (P.mark i) + P.charge i • (e.totalEquiv (0, 1)).1 = P'.mark i at h
    rw [← h, smul_neg, sub_neg_eq_add]

theorem comparisonIso_presentationIsoOfMarkedIso {K' : Type u} [AddCommGroup K']
    {P : Presentation G K I} {P' : Presentation G K' I}
    (e : MarkedIso (reconstruct P) (reconstruct P')) :
    comparisonIso (presentationIsoOfMarkedIso e) = e := by
  refine markedIso_ext rfl ?_
  ext x
  · change e.kernelEquiv x.1 - x.2 • -(e.totalEquiv (0, 1)).1 = (e.totalEquiv x).1
    rw [markedIso_reconstruct_totalEquiv e x, smul_neg, sub_neg_eq_add]
  · exact (e.charge_comm x).symm

theorem presentationIsoOfMarkedIso_comparisonIso {K' : Type u} [AddCommGroup K']
    {P : Presentation G K I} {P' : Presentation G K' I} (c : PresentationIso P P') :
    presentationIsoOfMarkedIso (comparisonIso c) = c := by
  refine presentationIso_ext rfl ?_
  change -(c.kernelEquiv 0 - (1 : ℤ) • c.shift) = c.shift
  simp

instance presentationGroupoid : Groupoid (PresentationObject G I) where
  Hom P P' := PresentationIso P.data P'.data
  id P := presentationIsoRefl P.data
  comp f g := presentationIsoTrans f g
  id_comp f := presentationIso_ext rfl (by
    change f.kernelEquiv 0 + f.shift = f.shift; simp)
  comp_id f := presentationIso_ext rfl (by
    change AddEquiv.refl _ f.shift + 0 = f.shift; simp)
  assoc f g h := presentationIso_ext rfl (by
    change h.kernelEquiv (g.kernelEquiv f.shift + g.shift) + h.shift =
      h.kernelEquiv (g.kernelEquiv f.shift) + (h.kernelEquiv g.shift + h.shift)
    rw [map_add, add_assoc])
  inv f := presentationIsoSymm f
  inv_comp f := presentationIso_ext (by ext; simp [presentationIsoSymm, presentationIsoTrans,
      presentationIsoRefl]) (by
    change f.kernelEquiv (-f.kernelEquiv.symm f.shift) + f.shift = 0; simp)
  comp_inv f := presentationIso_ext (by ext; simp [presentationIsoSymm, presentationIsoTrans,
      presentationIsoRefl]) (by
    change f.kernelEquiv.symm f.shift + -f.kernelEquiv.symm f.shift = 0; simp)

instance extensionGroupoid : Groupoid (ExtensionObject G I) where
  Hom E E' := MarkedIso E.data E'.data
  id E := markedIsoRefl E.data
  comp f g := markedIsoTrans f g
  id_comp f := markedIso_ext rfl rfl
  comp_id f := markedIso_ext rfl rfl
  assoc f g h := markedIso_ext rfl rfl
  inv f := markedIsoSymm f
  inv_comp f := markedIso_ext (by ext; simp [markedIsoSymm, markedIsoTrans, markedIsoRefl])
    (by ext; simp [markedIsoSymm, markedIsoTrans, markedIsoRefl])
  comp_inv f := markedIso_ext (by ext; simp [markedIsoSymm, markedIsoTrans, markedIsoRefl])
    (by ext; simp [markedIsoSymm, markedIsoTrans, markedIsoRefl])

/-- Reconstruction as a functor from presentations to marked extensions. -/
def reconstructionFunctor : PresentationObject G I ⥤ ExtensionObject G I where
  obj P := { kernel := P.carrier, total := P.carrier × ℤ, data := reconstruct P.data }
  map c := comparisonIso c
  map_id P := markedIso_ext rfl (comparison_coherence
    (AddEquiv.refl P.carrier) (AddEquiv.refl P.carrier) 0 0).2.2
  map_comp f g := markedIso_ext rfl (comparison_coherence
    f.kernelEquiv g.kernelEquiv f.shift g.shift).1.symm

/-- Reconstruction is an equivalence between the groupoid of presentations and the groupoid of
marked extensions. -/
def reconstructionEquivalence : PresentationObject G I ≌ ExtensionObject G I :=
  haveI : (reconstructionFunctor (G := G) (I := I)).Faithful :=
    ⟨fun {P P'} f g h => by
      rw [← presentationIsoOfMarkedIso_comparisonIso f,
        ← presentationIsoOfMarkedIso_comparisonIso g]
      exact congrArg presentationIsoOfMarkedIso h⟩
  haveI : (reconstructionFunctor (G := G) (I := I)).Full :=
    ⟨fun {P P'} e => ⟨presentationIsoOfMarkedIso e, comparisonIso_presentationIsoOfMarkedIso e⟩⟩
  haveI : (reconstructionFunctor (G := G) (I := I)).EssSurj :=
    ⟨fun E => by
      obtain ⟨s, hs⟩ := E.data.rightHom_surjective 1
      exact ⟨⟨E.kernel, extract E.data s hs⟩,
        ⟨asIso (show reconstructionFunctor.obj ⟨E.kernel, extract E.data s hs⟩ ⟶ E from
          reconstructionIso E.data s hs)⟩⟩⟩
  haveI : (reconstructionFunctor (G := G) (I := I)).IsEquivalence := {}
  reconstructionFunctor.asEquivalence

theorem reconstructionEquivalence_functor :
    (reconstructionEquivalence (G := G) (I := I)).functor = reconstructionFunctor := rfl

/-- All marked isomorphisms between reconstructions come from isomorphisms of presentations. -/
def all_isomorphisms {K' : Type u} [AddCommGroup K']
    (P : Presentation G K I) (P' : Presentation G K' I) :
    PresentationIso P P' ≃ MarkedIso (reconstruct P) (reconstruct P') where
  toFun c := comparisonIso c
  invFun e := presentationIsoOfMarkedIso e
  left_inv c := presentationIsoOfMarkedIso_comparisonIso c
  right_inv e := comparisonIso_presentationIsoOfMarkedIso e

theorem all_isomorphisms_apply {K' : Type u} [AddCommGroup K']
    (P : Presentation G K I) (P' : Presentation G K' I) (c : PresentationIso P P') :
    all_isomorphisms P P' c = comparisonIso c := rfl

/-- The restriction of a presentation along a group homomorphism and a reindexing of marks. -/
def restrictPresentation {G' I' : Type u} [Group G']
    (phi : G' →* G) (j : I' → I) (P : Presentation G K I) : Presentation G' K I' where
  R := P.R.comp phi
  eta g := P.eta (phi g)
  cocycle g h := by rw [map_mul, P.cocycle]; rfl
  charge i := P.charge (j i)
  mark i := P.mark (j i)

theorem restrict_gauge {G' I' : Type u} [Group G'] (phi : G' →* G) (j : I' → I)
    (P : Presentation G K I) (t : K) :
    restrictPresentation phi j (gauge P t) = gauge (restrictPresentation phi j P) t := rfl

theorem fixed_ends_iso_iff (P P' : Presentation G K I) (hR : P'.R = P.R) :
    (∃ e : MarkedIso (reconstruct P) (reconstruct P'), e.kernelEquiv = AddEquiv.refl K) ↔
      ∃ t, P' = gauge P t := by
  constructor
  · rintro ⟨e, he⟩
    let c := presentationIsoOfMarkedIso e
    have hk : c.kernelEquiv = AddEquiv.refl K := he
    refine ⟨c.shift, ?_⟩
    obtain ⟨R1, eta1, c1, ch1, m1⟩ := P
    obtain ⟨R2, eta2, c2, ch2, m2⟩ := P'
    simp only at hR
    subst hR
    simp only [gauge, Presentation.mk.injEq, true_and]
    refine ⟨funext fun g => ?_, funext fun i => c.charge_comm i, funext fun i => ?_⟩
    · have := c.eta_comm g
      rw [hk] at this
      exact this
    · have := c.mark_comm i
      rw [hk] at this
      exact this
  · rintro ⟨t, rfl⟩
    exact ⟨gaugeIso P t, rfl⟩

theorem presentation_groupoid_composition (P P' P'' : PresentationObject G I)
    (f : P ⟶ P') (g : P' ⟶ P'') :
    (f ≫ g).kernelEquiv = f.kernelEquiv.trans g.kernelEquiv ∧
    (f ≫ g).shift = g.kernelEquiv f.shift + g.shift ∧
    (𝟙 P : P ⟶ P).kernelEquiv = AddEquiv.refl P.carrier ∧ (𝟙 P : P ⟶ P).shift = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem extension_groupoid_composition (E E' E'' : ExtensionObject G I)
    (f : E ⟶ E') (g : E' ⟶ E'') :
    (f ≫ g).totalEquiv = f.totalEquiv.trans g.totalEquiv ∧
    (f ≫ g).kernelEquiv = f.kernelEquiv.trans g.kernelEquiv ∧
    (𝟙 E : E ⟶ E).totalEquiv = AddEquiv.refl E.total :=
  ⟨rfl, rfl, rfl⟩

theorem reconstructionFunctor_obj (P : PresentationObject G I) :
    (reconstructionFunctor.obj P).data = reconstruct P.data := rfl

theorem reconstructionFunctor_map {P P' : PresentationObject G I} (f : P ⟶ P') :
    reconstructionFunctor.map f = comparisonIso f := rfl

theorem restrict_reconstruct_data {G' I' : Type u} [Group G'] (phi : G' →* G) (j : I' → I)
    (P : Presentation G K I) (g : G') (x : K × ℤ) (i : I') :
    (reconstruct (restrictPresentation phi j P)).A g x = (reconstruct P).A (phi g) x ∧
    (reconstruct (restrictPresentation phi j P)).mark i = (reconstruct P).mark (j i) :=
  ⟨rfl, rfl⟩

end MarkedLatticeExtension
