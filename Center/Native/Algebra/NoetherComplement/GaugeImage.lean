/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Algebra.NoetherComplement.GaugeGenerator
import Center.Native.Algebra.NoetherComplement.Deck
import Lib.Topology.Algebra.AffineTranslationConjugacy
import Lib.Topology.Gluing.DiagramComparison
import Center.Native.ToricClosed
import Lib.Topology.Covering.OrbitComparison

/-!
# The image of the gauge

The cusp classes of global equivariant translations are exactly the classes `(0, n)`
(`boundaryClass_range`): the first coordinate vanishes, and multiples of the gauge translation
realize every `n`. The gauge section `h` defines the fibre translation `Φ(z, x) = (z, x + h(z))` of
`ℍ × ℝ⁴` (`gaugeProductHomeomorph`); it commutes with the lattice translations, fixes `ã₂` and
conjugates `ã₁` to `t(c₁) ã₁` (`gauge_conjugacy`). Hence `Φ` normalizes the deck group and
descends to a homeomorphism of the open center over the base (`gaugeOpenHomeomorph`), which
transports every closed toric center to the gluing along the gauged cusp end
(`gaugeGluingHomeomorph`).
-/

noncomputable section
set_option autoImplicit false
open Set

namespace Center.Native.Algebra.NoetherComplement
section
open _root_.Center.Native _root_.Center.Native.Algebra Module
open _root_.MarkedLatticeExtension
open scoped BigOperators ContDiff Manifold

open _root_.Center.Native.Algebra.MappingTorusTranslations

private theorem boundaryClass_zsmul (n : ℤ) (f : GlobalTranslations) (r : Collar) :
    boundaryClass (n • f) r = n • boundaryClass f r := by
  have h : cuspRestriction (n • f) r = n • cuspRestriction f r := by
    apply Subtype.ext
    ext s
    rfl
  rw [boundaryClass, boundaryClass, h, ← nativeData.defectHom_apply, map_zsmul,
    nativeData.defectHom_apply, map_zsmul]

/-- The cusp classes of global equivariant translations are the classes `(0, n)`. -/
theorem boundaryClass_range (r : Collar) :
    Set.range (fun f : GlobalTranslations => boundaryClass f r) = {z : ℤ × ℤ | z.1 = 0} := by
  ext z
  constructor
  · rintro ⟨f, rfl⟩
    exact (boundaryClass_containment f r r).1
  · intro hz
    refine ⟨(-z.2) • gaugeTranslation, ?_⟩
    change boundaryClass ((-z.2) • gaugeTranslation) r = z
    rw [boundaryClass_zsmul, gaugeTranslation_values.2 r]
    ext
    · simp [show z.1 = 0 from hz]
    · simp

/-- The gauge translation `(z, x) ↦ (z, x + h(z))` of `ℍ × ℝ⁴`. -/
def gaugeProductHomeomorph : Total 4 ≃ₜ Total 4 :=
  AffineTranslation.translationConjugacy gaugeSection

theorem gaugeProductHomeomorph_values (z : UpperHalfPlane) (x : E 4) :
    gaugeProductHomeomorph (z,x) = (z,x+gaugeSection z) ∧
    gaugeProductHomeomorph.symm (z,x) = (z,x-gaugeSection z) :=
  AffineTranslation.translationConjugacy_values gaugeSection z x

private theorem gauge_apply (p : Total 4) :
    gaugeProductHomeomorph p = (p.1, p.2 + gaugeSection p.1) :=
  (gaugeProductHomeomorph_values p.1 p.2).1

private theorem gauge_inv_apply (p : Total 4) :
    gaugeProductHomeomorph⁻¹ p = (p.1, p.2 - gaugeSection p.1) :=
  (gaugeProductHomeomorph_values p.1 p.2).2

private theorem section_a₁ (z : UpperHalfPlane) :
    gaugeSection (baseAction a₁ z) = (realMat A₁).mulVec (gaugeSection z) + realVec ![0,1,-2,0] := by
  have h := gaugeSection_equivariant a₁ z
  rw [(global_action_values _ _ 0).1, homologyRep_a₁, A₁gl_val, gaugeCocycle_values.1] at h
  exact h

private theorem section_a₂ (z : UpperHalfPlane) :
    gaugeSection (baseAction a₂ z) = (realMat A₂).mulVec (gaugeSection z) := by
  have h := gaugeSection_equivariant a₂ z
  rw [(global_action_values _ _ 0).1, homologyRep_a₂, A₂gl_val, gaugeCocycle_values.2.1] at h
  rw [show (baseAction a₂ z) = a₂ • z from rfl, h, ZeroMemClass.coe_zero,
    show realVec (0 : Λ) = 0 from funext fun _ => by simp [realVec], add_zero]

private theorem lift₁_apply (p : Total 4) :
    liftHomeo₁ p = (baseAction a₁ p.1, (realMat A₁).mulVec p.2 + paperData.shift₁) :=
  paperData.liftHomeo₁_apply p

private theorem lift₂_apply (p : Total 4) :
    liftHomeo₂ p = (baseAction a₂ p.1, (realMat A₂).mulVec p.2 + paperData.shift₂) :=
  paperData.liftHomeo₂_apply p

/-- The gauge commutes with translations, fixes `ã₂`, conjugates `ã₁` to `t(c₁) ã₁`, and keeps
the first coordinate. -/
theorem gauge_conjugacy :
    (∀ l : Λ, gaugeProductHomeomorph * translationHomeo l * gaugeProductHomeomorph⁻¹ = translationHomeo l) ∧
    gaugeProductHomeomorph * liftHomeo₁ * gaugeProductHomeomorph⁻¹ =
      translationHomeo ![0,1,-2,0] * liftHomeo₁ ∧
    gaugeProductHomeomorph * liftHomeo₂ * gaugeProductHomeomorph⁻¹ = liftHomeo₂ ∧
    (translationHomeo ![0,1,-2,0] * liftHomeo₁) ^ 3 = translationHomeo v₁ ∧
    (∀ z x, (gaugeProductHomeomorph (z,x)).2 0 = x 0) := by
  have htrans : ∀ l : Λ, gaugeProductHomeomorph * translationHomeo l * gaugeProductHomeomorph⁻¹ =
      translationHomeo l := by
    intro l
    ext1 ⟨z, x⟩
    simp only [Homeomorph.mul_apply, gauge_inv_apply, translationHomeo_apply, gauge_apply]
    refine Prod.ext rfl ?_
    change x - gaugeSection z + realVec l + gaugeSection z = x + realVec l
    abel
  have h₁ : gaugeProductHomeomorph * liftHomeo₁ * gaugeProductHomeomorph⁻¹ =
      translationHomeo ![0,1,-2,0] * liftHomeo₁ := by
    ext1 ⟨z, x⟩
    simp only [Homeomorph.mul_apply, gauge_inv_apply, translationHomeo_apply, gauge_apply,
      lift₁_apply]
    refine Prod.ext rfl ?_
    change (realMat A₁).mulVec (x - gaugeSection z) + paperData.shift₁ +
      gaugeSection (baseAction a₁ z) = (realMat A₁).mulVec x + paperData.shift₁ + realVec ![0,1,-2,0]
    rw [section_a₁, Matrix.mulVec_sub]
    abel
  have h₂ : gaugeProductHomeomorph * liftHomeo₂ * gaugeProductHomeomorph⁻¹ = liftHomeo₂ := by
    ext1 ⟨z, x⟩
    simp only [Homeomorph.mul_apply, gauge_inv_apply, gauge_apply, lift₂_apply]
    refine Prod.ext rfl ?_
    change (realMat A₂).mulVec (x - gaugeSection z) + paperData.shift₂ +
      gaugeSection (baseAction a₂ z) = (realMat A₂).mulVec x + paperData.shift₂
    rw [section_a₂, Matrix.mulVec_sub]
    abel
  refine ⟨htrans, h₁, h₂, ?_, fun z x => ?_⟩
  · rw [← h₁, conj_pow, liftHomeo₁_pow_three, htrans]
  · rw [gauge_apply]
    change x 0 + gaugeSection z 0 = x 0
    rw [gaugeSection_charge, add_zero]

/-- Conjugation by the gauge maps the deck group into itself, in both directions. -/
private theorem gauge_normalizes (e : Total 4 ≃ₜ Total 4) (he : e ∈ DeckGroup) :
    gaugeProductHomeomorph * e * gaugeProductHomeomorph⁻¹ ∈ DeckGroup ∧
    gaugeProductHomeomorph⁻¹ * e * gaugeProductHomeomorph ∈ DeckGroup := by
  obtain ⟨htrans, h₁, h₂, -, -⟩ := gauge_conjugacy
  have itrans : ∀ l : Λ, gaugeProductHomeomorph⁻¹ * translationHomeo l * gaugeProductHomeomorph =
      translationHomeo l := by
    intro l
    ext1 ⟨z, x⟩
    simp only [Homeomorph.mul_apply, gauge_inv_apply, translationHomeo_apply, gauge_apply]
    refine Prod.ext rfl ?_
    change x + gaugeSection z + realVec l - gaugeSection z = x + realVec l
    abel
  have i₁ : gaugeProductHomeomorph⁻¹ * liftHomeo₁ * gaugeProductHomeomorph =
      translationHomeo (-![0,1,-2,0]) * liftHomeo₁ := by
    ext1 ⟨z, x⟩
    simp only [Homeomorph.mul_apply, gauge_inv_apply, translationHomeo_apply, gauge_apply,
      lift₁_apply]
    refine Prod.ext rfl ?_
    change (realMat A₁).mulVec (x + gaugeSection z) + paperData.shift₁ -
      gaugeSection (baseAction a₁ z) =
        (realMat A₁).mulVec x + paperData.shift₁ + realVec (-![0,1,-2,0])
    rw [section_a₁, Matrix.mulVec_add, show realVec (-![0,1,-2,0] : Λ) = -realVec ![0,1,-2,0] from
      funext fun _ => by simp [realVec]]
    abel
  have i₂ : gaugeProductHomeomorph⁻¹ * liftHomeo₂ * gaugeProductHomeomorph = liftHomeo₂ := by
    ext1 ⟨z, x⟩
    simp only [Homeomorph.mul_apply, gauge_inv_apply, gauge_apply, lift₂_apply]
    refine Prod.ext rfl ?_
    change (realMat A₂).mulVec (x + gaugeSection z) + paperData.shift₂ -
      gaugeSection (baseAction a₂ z) = (realMat A₂).mulVec x + paperData.shift₂
    rw [section_a₂, Matrix.mulVec_add]
    abel
  constructor
  · revert e
    change DeckGroup ≤ DeckGroup.comap (MulAut.conj gaugeProductHomeomorph).toMonoidHom
    refine (Subgroup.closure_le _).mpr ?_
    rintro e (⟨l, rfl⟩ | he)
    · change gaugeProductHomeomorph * translationHomeo l * gaugeProductHomeomorph⁻¹ ∈ DeckGroup
      rw [htrans]
      exact paperData.translationHomeo_mem l
    · rcases he with rfl | rfl
      · change gaugeProductHomeomorph * liftHomeo₁ * gaugeProductHomeomorph⁻¹ ∈ DeckGroup
        rw [h₁]
        exact DeckGroup.mul_mem (paperData.translationHomeo_mem _) paperData.liftHomeo₁_mem
      · change gaugeProductHomeomorph * liftHomeo₂ * gaugeProductHomeomorph⁻¹ ∈ DeckGroup
        rw [h₂]
        exact paperData.liftHomeo₂_mem
  · revert e
    change DeckGroup ≤ DeckGroup.comap (MulAut.conj gaugeProductHomeomorph⁻¹).toMonoidHom
    refine (Subgroup.closure_le _).mpr ?_
    rintro e (⟨l, rfl⟩ | he)
    · change gaugeProductHomeomorph⁻¹ * translationHomeo l * gaugeProductHomeomorph⁻¹⁻¹ ∈ DeckGroup
      rw [inv_inv, itrans]
      exact paperData.translationHomeo_mem l
    · rcases he with rfl | rfl
      · change gaugeProductHomeomorph⁻¹ * liftHomeo₁ * gaugeProductHomeomorph⁻¹⁻¹ ∈ DeckGroup
        rw [inv_inv, i₁]
        exact DeckGroup.mul_mem (paperData.translationHomeo_mem _) paperData.liftHomeo₁_mem
      · change gaugeProductHomeomorph⁻¹ * liftHomeo₂ * gaugeProductHomeomorph⁻¹⁻¹ ∈ DeckGroup
        rw [inv_inv, i₂]
        exact paperData.liftHomeo₂_mem

/-- The gauge descends to the open center. -/
def gaugeOpenHomeomorph : OpenCenter ≃ₜ OpenCenter :=
  OrbitComparison.relationHomeomorph (MulAction.orbitRel DeckGroup (Total 4))
    (MulAction.orbitRel DeckGroup (Total 4)) gaugeProductHomeomorph (by
      intro p q
      rw [MulAction.orbitRel_apply, MulAction.orbitRel_apply, MulAction.mem_orbit_iff,
        MulAction.mem_orbit_iff]
      constructor
      · rintro ⟨e, rfl⟩
        refine ⟨⟨_, (gauge_normalizes e e.2).1⟩, ?_⟩
        change (gaugeProductHomeomorph * (e : Total 4 ≃ₜ Total 4) * gaugeProductHomeomorph⁻¹)
          (gaugeProductHomeomorph q) = gaugeProductHomeomorph ((e : Total 4 ≃ₜ Total 4) q)
        simp only [Homeomorph.mul_apply]
        rw [show gaugeProductHomeomorph⁻¹ (gaugeProductHomeomorph q) = q from
          gaugeProductHomeomorph.symm_apply_apply q]
      · rintro ⟨e, he⟩
        refine ⟨⟨_, (gauge_normalizes e e.2).2⟩, ?_⟩
        change (gaugeProductHomeomorph⁻¹ * (e : Total 4 ≃ₜ Total 4) * gaugeProductHomeomorph) q = p
        rw [Homeomorph.mul_apply, Homeomorph.mul_apply]
        change gaugeProductHomeomorph.symm (e • gaugeProductHomeomorph q) = p
        rw [he, Homeomorph.symm_apply_apply])

theorem gaugeOpenHomeomorph_mk (z : UpperHalfPlane) (x : E 4) :
    gaugeOpenHomeomorph (openCenterMk (z,x)) = openCenterMk (z,x + gaugeSection z) := by
  change Quotient.mk _ (gaugeProductHomeomorph (z,x)) = _
  rw [(gaugeProductHomeomorph_values z x).1]
  rfl

theorem gaugeOpenHomeomorph_base (x : OpenCenter) :
    baseProjection (gaugeOpenHomeomorph x) = baseProjection x := by
  induction x using Quotient.inductionOn with
  | h p =>
    obtain ⟨z, y⟩ := p
    change baseProjection (gaugeOpenHomeomorph (openCenterMk (z,y))) = baseProjection (openCenterMk (z,y))
    rw [gaugeOpenHomeomorph_mk]
    exact (baseProjection_openCenterMk _).trans (baseProjection_openCenterMk _).symm

/-- The closed toric center glued along the gauged cusp end. -/
def gaugeGluingHomeomorph (ell : ℤ) : ToricClosed ell ≃ₜ
    Glue (gaugeOpenHomeomorph ∘ toricCuspCap.cuspEnd) (toricCuspCap.shearedCollar ell) :=
  Glue.diagramHomeomorph toricCuspCap.cuspEnd (toricCuspCap.shearedCollar ell)
    (gaugeOpenHomeomorph ∘ toricCuspCap.cuspEnd) (toricCuspCap.shearedCollar ell)
    (Equiv.refl _) gaugeOpenHomeomorph (Homeomorph.refl _) (fun _ => rfl) (fun _ => rfl)

theorem gaugeGluingHomeomorph_values (ell : ℤ) :
    (∀ x : OpenCenter,
      gaugeGluingHomeomorph ell (toricCuspCap.inclusion ell x) =
        Glue.inl _ _ (gaugeOpenHomeomorph x)) ∧
    (∀ y : ToricCap.Cap,
      gaugeGluingHomeomorph ell (toricCuspCap.capInclusion ell y) = Glue.inr _ _ y) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

end
end Center.Native.Algebra.NoetherComplement
