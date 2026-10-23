/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Algebra.MarkedExtension
import Lib.Algebra.MarkedLatticeExtensions.Quotients
import Center.Native.BaseFaithful
import Center.Native.DeckGroupCharacter

/-!
# The native deck group as an affine lattice extension

The deck group of the native affine data, realized on `ℍ × ℝ⁴` through the faithful base action,
is the deck group `⟨Λ, ã₁, ã₂⟩` of the open center (`nativeDeckEquiv`), with translations and lifts
matching (`native_deck_comparisons`). Its orbit quotient is the open center
(`nativeOrbitHomeomorph`), also in the coordinates of any splitting along a vector of charge one,
compatibly with gauge changes (`nativeSplitOrbitHomeomorph`, `native_split_gauge_quotient`).
-/

noncomputable section

open scoped TensorProduct

open CategoryTheory

namespace Center.Native.Algebra

open MarkedLatticeExtension

universe u v w

/-- Homeomorphisms of `ℍ` as permutations. -/
def homeomorphToPerm : (UpperHalfPlane ≃ₜ UpperHalfPlane) →* Equiv.Perm UpperHalfPlane where
  toFun f := f.toEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The identification of the free product of the native data with `Γ`. -/
def nativeCFPEquiv : CyclicFreeProduct nativeAffineData.order ≃* Center.Native.Γ :=
  binaryCyclicEquiv 3 4

theorem nativeCFPEquiv_apply (g : CyclicFreeProduct nativeAffineData.order) :
    nativeCFPEquiv g = binaryCyclicEquiv 3 4 g := rfl

theorem nativeCFPEquiv_gen_zero :
    nativeCFPEquiv (cyclicGenerator nativeAffineData.order 0) = Center.Native.a₁ :=
  (binaryCyclicEquiv_generators 3 4).1

theorem nativeCFPEquiv_gen_one :
    nativeCFPEquiv (cyclicGenerator nativeAffineData.order 1) = Center.Native.a₂ :=
  (binaryCyclicEquiv_generators 3 4).2

/-- The base action of the free product on `ℍ`. -/
def nativeBasePerm : CyclicFreeProduct nativeAffineData.order →* Equiv.Perm UpperHalfPlane :=
  homeomorphToPerm.comp (Center.Native.baseAction.comp nativeCFPEquiv.toMonoidHom)

theorem nativeBasePerm_apply (g : CyclicFreeProduct nativeAffineData.order) (h : UpperHalfPlane) :
    nativeBasePerm g h = Center.Native.baseAction (binaryCyclicEquiv 3 4 g) h := rfl

/-- The homology matrix of a free-product element. -/
abbrev nativeMatrix (g : CyclicFreeProduct nativeAffineData.order) : GL (Fin 4) ℤ :=
  Center.Native.homologyRep (nativeCFPEquiv g)

theorem nativeRealEquiv_realAction (g : CyclicFreeProduct nativeAffineData.order)
    (y : RealSpace Center.Native.Λ) :
    nativeRealEquiv (realAction nativeAffineData g y) =
      (Center.Native.realMat (nativeMatrix g : Center.Native.M4)).mulVec (nativeRealEquiv y) :=
  native_input_comparisons.2.2.2.2.2.1 g y

/-- The realization of a deck element on `ℍ × ℝ⁴`. -/
def nativeRealizeHomeo (x : Deck nativeAffineData) :
    Center.Native.Total 4 ≃ₜ Center.Native.Total 4 :=
  (Center.Native.baseAction (nativeCFPEquiv x.base)).prodCongr
    (Center.Native.affineHomeo (nativeMatrix x.base : Center.Native.M4)
      ((nativeMatrix x.base)⁻¹ : GL (Fin 4) ℤ).val (nativeMatrix x.base).mul_inv
      (nativeMatrix x.base).inv_mul (nativeRealEquiv x.shift))

theorem nativeRealizeHomeo_apply (x : Deck nativeAffineData) (p : Center.Native.Total 4) :
    nativeRealizeHomeo x p = (Center.Native.baseAction (nativeCFPEquiv x.base) p.1,
      (Center.Native.realMat (nativeMatrix x.base : Center.Native.M4)).mulVec p.2 +
        nativeRealEquiv x.shift) := rfl

/-- The realization of the deck group on `ℍ × ℝ⁴`. -/
def nativeRealize : Deck nativeAffineData →* (Center.Native.Total 4 ≃ₜ Center.Native.Total 4) where
  toFun := nativeRealizeHomeo
  map_one' := by
    refine Homeomorph.ext fun p => Prod.ext ?_ ?_
    · change Center.Native.baseAction (nativeCFPEquiv 1) p.1 = p.1
      rw [map_one, map_one]
      rfl
    · change (Center.Native.realMat (nativeMatrix 1 : Center.Native.M4)).mulVec p.2 +
        nativeRealEquiv 0 = p.2
      rw [map_zero, add_zero, nativeMatrix, map_one, map_one, Units.val_one,
        Center.Native.realMat_one, Matrix.one_mulVec]
  map_mul' x y := by
    refine Homeomorph.ext fun p => Prod.ext ?_ ?_
    · change Center.Native.baseAction (nativeCFPEquiv (x.base * y.base)) p.1 =
        Center.Native.baseAction (nativeCFPEquiv x.base)
          (Center.Native.baseAction (nativeCFPEquiv y.base) p.1)
      rw [map_mul, map_mul]
      rfl
    · change (Center.Native.realMat (nativeMatrix (x.base * y.base) : Center.Native.M4)).mulVec p.2 +
        nativeRealEquiv (x.shift + realAction nativeAffineData x.base y.shift) =
        (Center.Native.realMat (nativeMatrix x.base : Center.Native.M4)).mulVec
          ((Center.Native.realMat (nativeMatrix y.base : Center.Native.M4)).mulVec p.2 +
            nativeRealEquiv y.shift) + nativeRealEquiv x.shift
      rw [map_add, nativeRealEquiv_realAction, Matrix.mulVec_add, Matrix.mulVec_mulVec,
        ← Center.Native.realMat_mul, nativeMatrix, map_mul, map_mul, Units.val_mul]
      abel

theorem nativeRealize_translation (k : Center.Native.Λ) :
    nativeRealize (translation nativeAffineData (Multiplicative.ofAdd k)) =
      Center.Native.translationHomeo k := by
  refine Homeomorph.ext fun p => Prod.ext ?_ ?_
  · change Center.Native.baseAction (nativeCFPEquiv 1) p.1 = p.1
    rw [map_one, map_one]
    rfl
  · change (Center.Native.realMat (nativeMatrix 1 : Center.Native.M4)).mulVec p.2 +
      nativeRealEquiv (latticeInclusion k) = p.2 + Center.Native.realVec k
    rw [nativeMatrix, map_one, map_one, Units.val_one, Center.Native.realMat_one, Matrix.one_mulVec,
      latticeInclusion_apply, nativeRealEquiv_tmul, one_smul]

theorem nativeRealEquiv_affineShift (i : Fin 2) :
    nativeRealEquiv (affineShift nativeAffineData i) =
      (nativeAffineData.order i : ℝ)⁻¹ • Center.Native.realVec (nativeAffineData.vector i) := by
  rw [affineShift, map_smul, latticeInclusion_apply, nativeRealEquiv_tmul, one_smul]

theorem nativeRealize_finiteLift_zero :
    nativeRealize (finiteLift nativeAffineData 0) = Center.Native.paperData.liftHomeo₁ := by
  refine Homeomorph.ext fun p => Prod.ext ?_ ?_
  · rfl
  · change (Center.Native.realMat (nativeMatrix (cyclicGenerator nativeAffineData.order 0) :
      Center.Native.M4)).mulVec p.2 + nativeRealEquiv (affineShift nativeAffineData 0) =
      (Center.Native.realMat Center.Native.A₁).mulVec p.2 + Center.Native.paperData.shift₁
    rw [nativeRealEquiv_affineShift, nativeMatrix, nativeCFPEquiv_gen_zero]
    change (Center.Native.realMat (Center.Native.homologyRep Center.Native.a₁ :
      Center.Native.M4)).mulVec p.2 + _ = _
    rw [Center.Native.homologyRep_a₁, Center.Native.A₁gl_val, Center.Native.LatticeData.shift₁]
    change _ + ((3 : ℕ) : ℝ)⁻¹ • Center.Native.realVec Center.Native.v₁ =
      _ + (1 / 3 : ℝ) • Center.Native.realVec Center.Native.v₁
    norm_num

theorem nativeRealize_finiteLift_one :
    nativeRealize (finiteLift nativeAffineData 1) = Center.Native.paperData.liftHomeo₂ := by
  refine Homeomorph.ext fun p => Prod.ext ?_ ?_
  · rfl
  · change (Center.Native.realMat (nativeMatrix (cyclicGenerator nativeAffineData.order 1) :
      Center.Native.M4)).mulVec p.2 + nativeRealEquiv (affineShift nativeAffineData 1) =
      (Center.Native.realMat Center.Native.A₂).mulVec p.2 + Center.Native.paperData.shift₂
    rw [nativeRealEquiv_affineShift, nativeMatrix, nativeCFPEquiv_gen_one]
    change (Center.Native.realMat (Center.Native.homologyRep Center.Native.a₂ :
      Center.Native.M4)).mulVec p.2 + _ = _
    rw [Center.Native.homologyRep_a₂, Center.Native.A₂gl_val, Center.Native.LatticeData.shift₂]
    change _ + ((4 : ℕ) : ℝ)⁻¹ • Center.Native.realVec Center.Native.v₂ =
      _ + (1 / 4 : ℝ) • Center.Native.realVec Center.Native.v₂
    norm_num

theorem nativeRealize_injective : Function.Injective nativeRealize := by
  rw [injective_iff_map_eq_one]
  intro x hx
  have h := fun p => congrArg (fun f : Center.Native.Total 4 ≃ₜ Center.Native.Total 4 => f p) hx
  have hb : x.base = 1 := by
    have h1 : Center.Native.baseAction (nativeCFPEquiv x.base) = 1 := by
      refine Homeomorph.ext fun z => ?_
      exact congrArg Prod.fst (h (z, 0))
    have h2 : nativeCFPEquiv x.base = 1 :=
      Center.Native.baseAction_injective (h1.trans (map_one _).symm)
    exact (MulEquiv.map_eq_one_iff _).1 h2
  have hs : x.shift = 0 := by
    have := congrArg Prod.snd (h (UpperHalfPlane.I, 0))
    change (Center.Native.realMat (nativeMatrix x.base : Center.Native.M4)).mulVec 0 +
      nativeRealEquiv x.shift = 0 at this
    rw [Matrix.mulVec_zero, zero_add] at this
    exact nativeRealEquiv.injective (this.trans (map_zero _).symm)
  exact deck_ext hb hs

theorem nativeRealize_range : nativeRealize.range = Center.Native.DeckGroup := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    obtain ⟨k, w, rfl⟩ := deck_normal_form_exists nativeAffineData x
    rw [map_mul]
    refine mul_mem ?_ ?_
    · rw [nativeRealize_translation]
      exact Center.Native.paperData.translationHomeo_mem k
    · rw [liftedReducedWord, map_list_prod]
      refine Subgroup.list_prod_mem _ ?_
      simp only [List.mem_map]
      rintro _ ⟨_, ⟨a, -, rfl⟩, rfl⟩
      rw [map_pow]
      have key : ∀ i, nativeRealize (finiteLift nativeAffineData i) ∈ Center.Native.DeckGroup := by
        rw [Fin.forall_fin_two, nativeRealize_finiteLift_zero, nativeRealize_finiteLift_one]
        exact ⟨Center.Native.paperData.liftHomeo₁_mem, Center.Native.paperData.liftHomeo₂_mem⟩
      exact pow_mem (key a.1) _
  · refine Subgroup.closure_le _ |>.2 ?_
    rintro _ (⟨k, rfl⟩ | h | h)
    · exact ⟨_, nativeRealize_translation k⟩
    · rw [Set.mem_singleton_iff.1 h]; exact ⟨_, nativeRealize_finiteLift_zero⟩
    · rw [Set.mem_singleton_iff.1 h]; exact ⟨_, nativeRealize_finiteLift_one⟩

/-- The deck group of the native affine data is the deck group of the open center. -/
def nativeDeckEquiv : Deck nativeAffineData ≃* Center.Native.DeckGroup :=
  (MonoidHom.ofInjective nativeRealize_injective).trans (MulEquiv.subgroupCongr nativeRealize_range)

/-- The projection of the deck group of the open center to `Γ`. -/
def nativeDeckProjection : Center.Native.DeckGroup →* Center.Native.Γ :=
  ((binaryCyclicEquiv 3 4).toMonoidHom.comp (deckProjection nativeAffineData)).comp
    nativeDeckEquiv.symm.toMonoidHom

theorem coe_nativeDeckEquiv (x : Deck nativeAffineData) :
    (nativeDeckEquiv x : Center.Native.Total 4 ≃ₜ Center.Native.Total 4) = nativeRealize x := rfl

theorem native_deck_comparisons :
    (∀ x : Deck nativeAffineData, ∀ h y,
      (nativeDeckEquiv x : Center.Native.Total 4 ≃ₜ Center.Native.Total 4) (h,nativeRealEquiv y) =
        (Center.Native.baseAction (binaryCyclicEquiv 3 4 x.base) h,
          nativeRealEquiv (realAction nativeAffineData x.base y + x.shift))) ∧
    (∀ k, nativeDeckEquiv (translation nativeAffineData (Multiplicative.ofAdd k)) = Center.Native.dTrans k) ∧
    nativeDeckEquiv (finiteLift nativeAffineData 0) = Center.Native.dLift₁ ∧
    nativeDeckEquiv (finiteLift nativeAffineData 1) = Center.Native.dLift₂ ∧
    (∀ x, nativeDeckProjection (nativeDeckEquiv x) = binaryCyclicEquiv 3 4 x.base) ∧
    nativeRealEquiv (affineShift nativeAffineData 0) = Center.Native.paperData.shift₁ ∧
    nativeRealEquiv (affineShift nativeAffineData 1) = Center.Native.paperData.shift₂ := by
  refine ⟨fun x h y => ?_, fun k => Subtype.ext (nativeRealize_translation k),
    Subtype.ext nativeRealize_finiteLift_zero, Subtype.ext nativeRealize_finiteLift_one,
    fun x => ?_, ?_, ?_⟩
  · rw [coe_nativeDeckEquiv]
    change (Center.Native.baseAction (nativeCFPEquiv x.base) h,
      (Center.Native.realMat (nativeMatrix x.base : Center.Native.M4)).mulVec (nativeRealEquiv y) +
        nativeRealEquiv x.shift) = (Center.Native.baseAction (nativeCFPEquiv x.base) h, _)
    rw [map_add, nativeRealEquiv_realAction]
  · simp [nativeDeckProjection]
    rfl
  · rw [nativeRealEquiv_affineShift, Center.Native.LatticeData.shift₁]
    change ((3 : ℕ) : ℝ)⁻¹ • Center.Native.realVec Center.Native.v₁ =
      (1 / 3 : ℝ) • Center.Native.realVec Center.Native.v₁
    norm_num
  · rw [nativeRealEquiv_affineShift, Center.Native.LatticeData.shift₂]
    change ((4 : ℕ) : ℝ)⁻¹ • Center.Native.realVec Center.Native.v₂ =
      (1 / 4 : ℝ) • Center.Native.realVec Center.Native.v₂
    norm_num

end Center.Native.Algebra

open scoped TensorProduct

open CategoryTheory

namespace Center.Native.Algebra

open MarkedLatticeExtension

universe u v w

/-- The coordinates `ℍ × (ℝ ⊗ Λ) ≃ ℍ × ℝ⁴`. -/
def nativeProductHomeomorph :
    (UpperHalfPlane × RealSpace Center.Native.Λ) ≃ₜ Center.Native.Total 4 :=
  (Homeomorph.refl UpperHalfPlane).prodCongr nativeRealHomeomorph

theorem nativeProduct_equivariant (x : Deck nativeAffineData)
    (p : UpperHalfPlane × RealSpace Center.Native.Λ) :
    nativeProductHomeomorph (deckRealization nativeAffineData nativeBasePerm x p) =
      nativeDeckEquiv x • nativeProductHomeomorph p := by
  rw [Center.Native.LatticeData.deckGroup_smul_def]
  obtain ⟨h, y⟩ := p
  exact (native_deck_comparisons.1 x h y).symm

/-- The orbit quotient of the realized deck group is the open center. -/
def nativeOrbitHomeomorph :
    Quotient (orbitRelation (deckRealization nativeAffineData nativeBasePerm)) ≃ₜ Center.Native.OpenCenter where
  toFun := Quotient.map' nativeProductHomeomorph (fun p q ⟨g, hg⟩ =>
    ⟨(nativeDeckEquiv g)⁻¹, by
      rw [← hg, nativeProduct_equivariant]
      exact inv_smul_smul (nativeDeckEquiv g) _⟩)
  invFun := Quotient.map' nativeProductHomeomorph.symm (fun a b ⟨g, hg⟩ =>
    ⟨nativeDeckEquiv.symm g⁻¹, by
      apply nativeProductHomeomorph.injective
      rw [nativeProduct_equivariant, Homeomorph.apply_symm_apply, MulEquiv.apply_symm_apply,
        Homeomorph.apply_symm_apply, ← hg, inv_smul_smul]⟩)
  left_inv := by
    rintro ⟨x⟩
    exact congrArg (Quot.mk _) (nativeProductHomeomorph.symm_apply_apply x)
  right_inv := by
    rintro ⟨x⟩
    exact congrArg (Quot.mk _) (nativeProductHomeomorph.apply_symm_apply x)
  continuous_toFun := Continuous.quotient_map' nativeProductHomeomorph.continuous _
  continuous_invFun := Continuous.quotient_map' nativeProductHomeomorph.symm.continuous _

theorem nativeOrbitHomeomorph_mk (h : UpperHalfPlane) (x : RealSpace Center.Native.Λ) :
    nativeOrbitHomeomorph (Quotient.mk _ (h,x)) = Center.Native.openCenterMk (h,nativeRealEquiv x) := rfl

/-- The native affine data in the coordinates `ker γ × ℤ` of a splitting along `s`. -/
def nativeSplitAffineData (s : Center.Native.Λ) (hs : Center.Native.γ s = 1) :
    FiniteAffineData (LinearMap.ker Center.Native.γ × ℤ) where
  order := ![3,4]
  order_ge_two i := by fin_cases i <;> decide
  linear i := (reconstruct (nativePresentation s hs)).A (![Center.Native.a₁,Center.Native.a₂] i)
  power i := by
    fin_cases i
    · change (reconstruct (nativePresentation s hs)).A Center.Native.a₁ ^ 3 = 1
      rw [← map_pow, Center.Native.a₁_pow_three, map_one]
    · change (reconstruct (nativePresentation s hs)).A Center.Native.a₂ ^ 4 = 1
      rw [← map_pow, Center.Native.a₂_pow_four, map_one]
  vector := (reconstruct (nativePresentation s hs)).mark
  fixed i := by
    apply (nativeReconstruction s hs).totalEquiv.injective
    rw [(nativeReconstruction s hs).action_comm, (nativeReconstruction s hs).mark_comm]
    fin_cases i
    · exact nativeAffineData.fixed 0
    · exact nativeAffineData.fixed 1

/-- The splitting identifies the split affine data with the native affine data. -/
def nativeSplitAffineIso (s : Center.Native.Λ) (hs : Center.Native.γ s = 1) :
    AffineDataIso (nativeSplitAffineData s hs) nativeAffineData where
  lattice := (nativeReconstruction s hs).totalEquiv
  order_eq := rfl
  linear_comm i k := by
    fin_cases i
    · exact (nativeReconstruction s hs).action_comm Center.Native.a₁ k
    · exact (nativeReconstruction s hs).action_comm Center.Native.a₂ k
  vector_comm i := (nativeReconstruction s hs).mark_comm i

/-- The orbit quotient in split coordinates is the open center. -/
def nativeSplitOrbitHomeomorph (s : Center.Native.Λ) (hs : Center.Native.γ s = 1) :
    Quotient (orbitRelation (deckRealization (nativeSplitAffineData s hs) nativeBasePerm)) ≃ₜ
      Center.Native.OpenCenter :=
  (equivariantOrbitHomeomorph (deckRealization (nativeSplitAffineData s hs) nativeBasePerm)
    (deckRealization nativeAffineData nativeBasePerm) (deckMap (nativeSplitAffineIso s hs))
    ((Homeomorph.refl UpperHalfPlane).prodCongr
      (realHomeomorph (nativeSplitAffineIso s hs).lattice))
    (fun g x => deckMap_product_equivariant (nativeSplitAffineIso s hs) nativeBasePerm
      nativeBasePerm (fun _ => rfl) g x)).trans nativeOrbitHomeomorph

theorem nativeSplitOrbitHomeomorph_mk (s : Center.Native.Λ) (hs : Center.Native.γ s = 1)
    (h : UpperHalfPlane) (x : RealSpace (LinearMap.ker Center.Native.γ × ℤ)) :
    nativeSplitOrbitHomeomorph s hs (Quotient.mk _ (h,x)) =
      Center.Native.openCenterMk (h,nativeRealEquiv (realEquiv (nativeReconstruction s hs).totalEquiv x)) :=
  rfl

theorem native_split_gauge_quotient (s : Center.Native.Λ) (hs : Center.Native.γ s = 1)
    (t : LinearMap.ker Center.Native.γ) (hs' : Center.Native.γ (s+t) = 1)
    (h : UpperHalfPlane) (x : RealSpace (LinearMap.ker Center.Native.γ × ℤ)) :
    nativeSplitOrbitHomeomorph (s+t) hs' (Quotient.mk _ (h,realEquiv (gaugeMap t) x)) =
      nativeSplitOrbitHomeomorph s hs (Quotient.mk _ (h,x)) := by
  rw [nativeSplitOrbitHomeomorph_mk, nativeSplitOrbitHomeomorph_mk, ← realEquiv_trans_apply,
    (native_gauge_comparison s hs t hs').2]

end Center.Native.Algebra
