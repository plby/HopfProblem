/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Extending collar isotopies by the identity

An isotopy of a space is a family of homeomorphisms indexed by `[0, 1]`, jointly continuous with
its inverses and starting at the identity.  If `i : X → Y` is an open embedding and a family of
homeomorphisms of `X` is the identity off a set `C` whose image is closed in `Y`, then the family
extends by the identity to `Y`: on the open image of `i` it is conjugated by `i`, and on the open
complement of `i '' C` it is the identity.  This applies to a boundary collar `A × [0, a)` of a
Hausdorff space when the isotopy is supported in the compact part `A × [0, b]`.
-/

universe u v w

noncomputable section

open Set Function Topology

namespace Collar

/-- An isotopy of `A`: a family of homeomorphisms indexed by `[0, 1]`, jointly continuous with
its inverses, starting at the identity. -/
structure Isotopy (A : Type u) [TopologicalSpace A] where
  /-- The homeomorphisms of the isotopy. -/
  maps : unitInterval → A ≃ₜ A
  /-- Joint continuity of the evaluation. -/
  eval : Continuous (fun z : unitInterval × A => maps z.1 z.2)
  /-- Joint continuity of the inverse evaluation. -/
  invEval : Continuous (fun z : unitInterval × A => (maps z.1).symm z.2)
  /-- The isotopy starts at the identity. -/
  initial : maps 0 = Homeomorph.refl A

section Extension

variable {T X Y : Type*} [TopologicalSpace T] [TopologicalSpace X] [TopologicalSpace Y]

open Classical in
/-- The extension by the identity of a map of `X`, through an open embedding `i : X → Y`. -/
def extendMap (i : X → Y) (hi : IsOpenEmbedding i) (φ : X → X) (y : Y) : Y :=
  if h : y ∈ Set.range i then i (φ (hi.isEmbedding.toHomeomorph.symm ⟨y, h⟩)) else y

theorem extendMap_apply (i : X → Y) (hi : IsOpenEmbedding i) (φ : X → X) (x : X) :
    extendMap i hi φ (i x) = i (φ x) := by
  rw [extendMap, dif_pos (Set.mem_range_self x)]
  congr 2
  exact hi.isEmbedding.toHomeomorph.symm_apply_eq.mpr (Subtype.ext rfl)

theorem extendMap_of_not_mem (i : X → Y) (hi : IsOpenEmbedding i) (φ : X → X) {y : Y}
    (hy : y ∉ Set.range i) : extendMap i hi φ y = y := by
  rw [extendMap, dif_neg hy]

/-- The extension is the identity off the image of a set outside which the map is the
identity. -/
theorem extendMap_of_not_mem_image (i : X → Y) (hi : IsOpenEmbedding i) (φ : X → X) (C : Set X)
    (hφ : ∀ x, x ∉ C → φ x = x) {y : Y} (hy : y ∉ i '' C) : extendMap i hi φ y = y := by
  by_cases h : y ∈ Set.range i
  · obtain ⟨x, rfl⟩ := h
    rw [extendMap_apply, hφ x (fun hx => hy ⟨x, hx, rfl⟩)]
  · exact extendMap_of_not_mem i hi φ h

/-- A family of maps of `X`, jointly continuous and the identity off `C` with `i '' C` closed,
extends by the identity to a jointly continuous family of maps of `Y`. -/
theorem continuous_extendMap (i : X → Y) (hi : IsOpenEmbedding i) (C : Set X)
    (hC : IsClosed (i '' C)) (φ : T → X → X) (hφ : Continuous fun z : T × X => φ z.1 z.2)
    (hs : ∀ t x, x ∉ C → φ t x = x) :
    Continuous fun z : T × Y => extendMap i hi (φ z.1) z.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, y⟩
  by_cases hy : y ∈ Set.range i
  · obtain ⟨x, rfl⟩ := hy
    have hemb : IsOpenEmbedding (Prod.map (id : T → T) i) := IsOpenEmbedding.id.prodMap hi
    have h := (hemb.isInducing.continuousAt_iff' (g := fun z : T × Y => extendMap i hi (φ z.1) z.2)
      (x := (t, x)) (hemb.isOpen_range.mem_nhds (Set.mem_range_self _))).mp
    apply h
    have : (fun z : T × Y => extendMap i hi (φ z.1) z.2) ∘ Prod.map id i =
        fun z : T × X => i (φ z.1 z.2) := by
      funext z
      exact extendMap_apply i hi _ z.2
    rw [this]
    exact (hi.continuous.comp hφ).continuousAt
  · have hy' : y ∉ i '' C := fun h => hy (Set.image_subset_range i C h)
    have hopen : IsOpen (Set.univ ×ˢ (i '' C)ᶜ : Set (T × Y)) := isOpen_univ.prod hC.isOpen_compl
    refine continuous_snd.continuousAt.congr ?_
    filter_upwards [hopen.mem_nhds ⟨Set.mem_univ t, hy'⟩] with z hz
    exact (extendMap_of_not_mem_image i hi (φ z.1) C (hs z.1) hz.2).symm

/-- A homeomorphism of `X` which is the identity off `C`, with `i '' C` closed, extended by the
identity to `Y`. -/
def extendHomeomorph (i : X → Y) (hi : IsOpenEmbedding i) (C : Set X) (hC : IsClosed (i '' C))
    (φ : X ≃ₜ X) (hs : ∀ x, x ∉ C → φ x = x) : Y ≃ₜ Y where
  toFun := extendMap i hi φ
  invFun := extendMap i hi φ.symm
  left_inv y := by
    by_cases hy : y ∈ Set.range i
    · obtain ⟨x, rfl⟩ := hy
      rw [extendMap_apply, extendMap_apply, Homeomorph.symm_apply_apply]
    · rw [extendMap_of_not_mem i hi _ hy, extendMap_of_not_mem i hi _ hy]
  right_inv y := by
    by_cases hy : y ∈ Set.range i
    · obtain ⟨x, rfl⟩ := hy
      rw [extendMap_apply, extendMap_apply, Homeomorph.apply_symm_apply]
    · rw [extendMap_of_not_mem i hi _ hy, extendMap_of_not_mem i hi _ hy]
  continuous_toFun := (continuous_extendMap (T := Unit) i hi C hC (fun _ => φ)
    (φ.continuous.comp continuous_snd) (fun _ => hs)).comp ((continuous_const : Continuous fun _ : Y => ()).prodMk continuous_id)
  continuous_invFun := (continuous_extendMap (T := Unit) i hi C hC (fun _ => φ.symm)
    (φ.symm.continuous.comp continuous_snd) (fun _ x hx => by
      conv_lhs => rw [← hs x hx]
      exact φ.symm_apply_apply x)).comp ((continuous_const : Continuous fun _ : Y => ()).prodMk continuous_id)

theorem extendHomeomorph_apply (i : X → Y) (hi : IsOpenEmbedding i) (C : Set X)
    (hC : IsClosed (i '' C)) (φ : X ≃ₜ X) (hs : ∀ x, x ∉ C → φ x = x) (y : Y) :
    extendHomeomorph i hi C hC φ hs y = extendMap i hi φ y :=
  rfl

theorem extendHomeomorph_symm_apply (i : X → Y) (hi : IsOpenEmbedding i) (C : Set X)
    (hC : IsClosed (i '' C)) (φ : X ≃ₜ X) (hs : ∀ x, x ∉ C → φ x = x) (y : Y) :
    (extendHomeomorph i hi C hC φ hs).symm y = extendMap i hi φ.symm y :=
  rfl

/-- A homeomorphism which is the identity off a set is so for its inverse. -/
theorem symm_apply_of_not_mem {C : Set X} (φ : X ≃ₜ X) (hs : ∀ x, x ∉ C → φ x = x) :
    ∀ x, x ∉ C → φ.symm x = x := by
  intro x hx
  conv_lhs => rw [← hs x hx]
  exact φ.symm_apply_apply x

/-- A family of homeomorphisms of `X`, jointly continuous with its inverses and the identity off
`C` with `i '' C` closed, extends by the identity to such a family on `Y`. -/
theorem extend_family (i : X → Y) (hi : IsOpenEmbedding i) (C : Set X) (hC : IsClosed (i '' C))
    (φ : T → X ≃ₜ X) (hφ : Continuous fun z : T × X => φ z.1 z.2)
    (hφ' : Continuous fun z : T × X => (φ z.1).symm z.2) (hs : ∀ t x, x ∉ C → φ t x = x) :
    ∃ ψ : T → Y ≃ₜ Y, Continuous (fun z : T × Y => ψ z.1 z.2) ∧
      Continuous (fun z : T × Y => (ψ z.1).symm z.2) ∧ (∀ t x, ψ t (i x) = i (φ t x)) ∧
      ∀ t y, y ∉ i '' C → ψ t y = y :=
  ⟨fun t => extendHomeomorph i hi C hC (φ t) (hs t),
    continuous_extendMap i hi C hC (fun t => φ t) hφ hs,
    continuous_extendMap i hi C hC (fun t => (φ t).symm) hφ'
      (fun t => symm_apply_of_not_mem (φ t) (hs t)),
    fun t x => extendMap_apply i hi _ x,
    fun t y hy => extendMap_of_not_mem_image i hi _ C (hs t) hy⟩

end Extension

/-- An isotopy of a boundary collar `A × [0, a)` of a Hausdorff space, preserving the collar
parameter and supported in `A × [0, b]` with `A` compact, extends by the identity to an isotopy
of the whole space. -/
theorem boundary_extension {A : Type u} [TopologicalSpace A] [CompactSpace A]
    {Y : Type v} [TopologicalSpace Y] [T2Space Y] (a b : ℝ) (hb : 0 < b) (hba : b < a)
    (i : A × Ico (0 : ℝ) a → Y) (hi : IsOpenEmbedding i)
    (J : Isotopy (A × Ico (0 : ℝ) a))
    (hr : ∀ t z, (J.maps t z).2 = z.2)
    (hs : ∀ t z, b ≤ (z.2 : ℝ) → J.maps t z = z) :
    ∃ K : Isotopy Y, (∀ t z, K.maps t (i z) = i (J.maps t z)) ∧
      ∀ t y, y ∉ Set.range i → K.maps t y = y := by
  let C : Set (A × Ico (0 : ℝ) a) := {z | (z.2 : ℝ) ≤ b}
  have hCc : IsCompact C := by
    let g : A × Icc (0 : ℝ) b → A × Ico (0 : ℝ) a :=
      fun z => (z.1, ⟨z.2, z.2.2.1, lt_of_le_of_lt z.2.2.2 hba⟩)
    have hg : Continuous g :=
      continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
    have : C = Set.range g := by
      ext ⟨x, r, hr0, hra⟩
      constructor
      · intro h
        exact ⟨(x, ⟨r, hr0, h⟩), rfl⟩
      · rintro ⟨⟨x', r', hr'⟩, h⟩
        have h2 : r' = r := congrArg (fun z : A × Ico (0 : ℝ) a => (z.2 : ℝ)) h
        change r ≤ b
        rw [← h2]
        exact hr'.2
    rw [this]
    exact isCompact_range hg
  have hC : IsClosed (i '' C) := (hCc.image hi.continuous).isClosed
  obtain ⟨ψ, hψ, hψ', hψi, hψo⟩ := extend_family i hi C hC J.maps J.eval J.invEval
    (fun t z hz => hs t z (le_of_lt (not_le.mp hz)))
  have hid : ∀ t y, y ∉ Set.range i → ψ t y = y := fun t y hy =>
    hψo t y (fun h => hy (Set.image_subset_range i C h))
  refine ⟨⟨ψ, hψ, hψ', ?_⟩, hψi, hid⟩
  ext y
  by_cases hy : y ∈ Set.range i
  · obtain ⟨x, rfl⟩ := hy
    rw [hψi, J.initial]
    rfl
  · exact hid 0 y hy

/-- An isotopy of an open end `A × (0, a)` of a Hausdorff space, preserving the end parameter and
the identity from the radius `d` on, extends by the identity when the truncated end
`A × (0, d]` has closed image. -/
theorem open_end_extension {A : Type u} [TopologicalSpace A]
    {O : Type v} [TopologicalSpace O] [T2Space O]
    (a d : ℝ) (hd : 0 < d) (hda : d < a)
    (e : A × Ioo (0 : ℝ) a → O) (he : IsOpenEmbedding e)
    (hc : IsClosed (e '' {z | (z.2 : ℝ) ≤ d}))
    (J : Isotopy (A × Ioo (0 : ℝ) a))
    (hr : ∀ t z, (J.maps t z).2 = z.2)
    (hs : ∀ t z, d ≤ (z.2 : ℝ) → J.maps t z = z) :
    ∃ K : Isotopy O, (∀ t z, K.maps t (e z) = e (J.maps t z)) ∧
      ∀ t y, y ∉ e '' {z | (z.2 : ℝ) ≤ d} → K.maps t y = y := by
  obtain ⟨ψ, hψ, hψ', hψi, hψo⟩ := extend_family e he _ hc J.maps J.eval J.invEval
    (fun t z hz => hs t z (le_of_lt (not_le.mp hz)))
  refine ⟨⟨ψ, hψ, hψ', ?_⟩, hψi, hψo⟩
  ext y
  by_cases hy : y ∈ Set.range e
  · obtain ⟨x, rfl⟩ := hy
    rw [hψi, J.initial]
    rfl
  · exact hψo 0 y (fun h => hy (Set.image_subset_range e _ h))

/-- On an open end `A × (0, a)` with closed truncation, a continuous family `J_r` of
homeomorphisms of a compact `A`, joined at the radius `b` to the identity by an isotopy, extends
to a homeomorphism agreeing with `J_r` for `r ≤ b` and equal to the identity off the truncation;
it preserves the end parameter and any map `p` preserved by the family and the isotopy. -/
theorem end_family_extension {A : Type u} [TopologicalSpace A] [CompactSpace A]
    {S : Type v} [TopologicalSpace S] (p : A → S)
    {O : Type w} [TopologicalSpace O] [T2Space O]
    (a b d : ℝ) (hb : 0 < b) (hbd : b < d) (hda : d < a)
    (e : A × Ioo (0 : ℝ) a → O) (he : IsOpenEmbedding e)
    (hc : IsClosed (e '' {z | (z.2 : ℝ) ≤ d}))
    (J : Ioo (0 : ℝ) a → A ≃ₜ A)
    (hJ : Continuous (fun z : Ioo (0 : ℝ) a × A => J z.1 z.2))
    (hJi : Continuous (fun z : Ioo (0 : ℝ) a × A => (J z.1).symm z.2))
    (hJp : ∀ r x, p (J r x) = p x) (I : Isotopy A)
    (hIb : I.maps 1 = J ⟨b, hb, lt_trans hbd hda⟩)
    (hIp : ∀ t x, p (I.maps t x) = p x) :
    ∃ K : O ≃ₜ O,
      (∀ x (r : Ioo (0 : ℝ) a), (r : ℝ) ≤ b → K (e (x, r)) = e (J r x, r)) ∧
      (∀ y, y ∉ e '' {z | (z.2 : ℝ) ≤ d} → K y = y) ∧
      ∀ x r, ∃ x', K (e (x, r)) = e (x', r) ∧ p x' = p x := by
  classical
  let χ : ℝ → unitInterval := fun r => Set.projIcc 0 1 zero_le_one ((d - r) / (d - b))
  have hχc : Continuous χ :=
    continuous_projIcc.comp ((continuous_const.sub continuous_id).div_const _)
  have hχb : χ b = 1 := by
    change Set.projIcc 0 1 zero_le_one ((d - b) / (d - b)) = 1
    rw [div_self (by linarith)]
    exact Set.projIcc_right zero_le_one
  have hχd : ∀ r, d ≤ r → χ r = 0 := by
    intro r hr
    apply Set.projIcc_of_le_left
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have hJb : ∀ r : Ioo (0 : ℝ) a, (r : ℝ) = b → J r = I.maps (χ r) := by
    intro r hr
    have : r = ⟨b, hb, lt_trans hbd hda⟩ := Subtype.ext hr
    rw [this, ← hIb]
    change I.maps 1 = I.maps (χ b)
    rw [hχb]
  let f : A × Ioo (0 : ℝ) a → A × Ioo (0 : ℝ) a := fun z =>
    if (z.2 : ℝ) ≤ b then (J z.2 z.1, z.2) else (I.maps (χ z.2) z.1, z.2)
  let g : A × Ioo (0 : ℝ) a → A × Ioo (0 : ℝ) a := fun z =>
    if (z.2 : ℝ) ≤ b then ((J z.2).symm z.1, z.2) else ((I.maps (χ z.2)).symm z.1, z.2)
  have hf : Continuous f := by
    apply Continuous.if_le
    · exact (hJ.comp (continuous_snd.prodMk continuous_fst)).prodMk continuous_snd
    · exact (I.eval.comp ((hχc.comp (continuous_subtype_val.comp continuous_snd)).prodMk
        continuous_fst)).prodMk continuous_snd
    · exact continuous_subtype_val.comp continuous_snd
    · exact continuous_const
    · intro z hz
      rw [hJb z.2 hz]
  have hg : Continuous g := by
    apply Continuous.if_le
    · exact (hJi.comp (continuous_snd.prodMk continuous_fst)).prodMk continuous_snd
    · exact (I.invEval.comp ((hχc.comp (continuous_subtype_val.comp continuous_snd)).prodMk
        continuous_fst)).prodMk continuous_snd
    · exact continuous_subtype_val.comp continuous_snd
    · exact continuous_const
    · intro z hz
      rw [hJb z.2 hz]
  have hgf : ∀ z, g (f z) = z := by
    rintro ⟨x, r⟩
    by_cases hr : (r : ℝ) ≤ b
    · simp only [f, g, if_pos hr, Homeomorph.symm_apply_apply]
    · simp only [f, g, if_neg hr, Homeomorph.symm_apply_apply]
  have hfg : ∀ z, f (g z) = z := by
    rintro ⟨x, r⟩
    by_cases hr : (r : ℝ) ≤ b
    · simp only [f, g, if_pos hr, Homeomorph.apply_symm_apply]
    · simp only [f, g, if_neg hr, Homeomorph.apply_symm_apply]
  let φ : (A × Ioo (0 : ℝ) a) ≃ₜ (A × Ioo (0 : ℝ) a) :=
    { toFun := f, invFun := g, left_inv := hgf, right_inv := hfg,
      continuous_toFun := hf, continuous_invFun := hg }
  have hs : ∀ z, z ∉ {z : A × Ioo (0 : ℝ) a | (z.2 : ℝ) ≤ d} → φ z = z := by
    rintro ⟨x, r⟩ hz
    have hrd : d < (r : ℝ) := not_le.mp hz
    change f (x, r) = (x, r)
    simp only [f, if_neg (show ¬ (r : ℝ) ≤ b by linarith), hχd r hrd.le, I.initial]
    rfl
  refine ⟨extendHomeomorph e he _ hc φ hs, fun x r hr => ?_, fun y hy => ?_, fun x r => ?_⟩
  · rw [extendHomeomorph_apply, extendMap_apply]
    change e (f (x, r)) = _
    simp only [f, if_pos hr]
  · exact extendMap_of_not_mem_image e he φ _ hs hy
  · rw [extendHomeomorph_apply, extendMap_apply]
    change ∃ x', e (f (x, r)) = e (x', r) ∧ p x' = p x
    by_cases hr : (r : ℝ) ≤ b
    · simp only [f, if_pos hr]
      exact ⟨_, rfl, hJp r x⟩
    · simp only [f, if_neg hr]
      exact ⟨_, rfl, hIp _ x⟩

end Collar

end
