/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Topology.MappingTorus.UnrollingCohomology
import Lib.RepresentationTheory.CyclicIntegralAlgebra

/-!
# The image of the unrolling in the product splitting

Let `f^m = 1`, `m > 0`, and let `I^r ⊂ H^r(𝕋 × X) = H^r(X) ⊕ t H^{r-1}(X)` be the image of the
unrolling `p^*`. The source transformation `D([t], x) = ([t - 1/m], f x)` satisfies `p D = p`, and
the translation of the circle is homotopic to the identity, so `D^*` acts on the splitting by
`f^* ⊕ f^*`. Hence `I^r` lies in the invariants, projects onto the invariants of `H^r(X)`
(restriction to the fibre), and meets the vertical summand in `t N(H^{r-1}(X))`. If the kernel
of the norm `N` lies in `(f^* - 1)H^{r-1}(X)`, then `p^*` is injective.

## Main results

* `MappingTorusCohomology.productImage`, `deckSource`, `unrolling_deckSource`,
  `productEquiv_deckSource`.
* `MappingTorusCohomology.image_invariants`, `image_horizontal`, `image_vertical`,
  `unrolling_injective`.
-/

noncomputable section
universe u v w
open CategoryTheory TopologicalSpace Opposite AlgebraicTopology Topology
open scoped BigOperators Matrix ContinuousMap
open SingularIntegralCohomology RelativeSingularCohomology

namespace MappingTorusCohomology

/-- The image of the unrolling in the product splitting `H^{n+1}(X) × H^n(X)`. -/
def productImage {X : Type} [TopologicalSpace X] (f : X ≃ₜ X) (m : ℕ) (hm : 0 < m)
    (hf : f^m=1) (n : ℕ) : Submodule ℤ (Coh (TopCat.of X) (n+1) × Coh (TopCat.of X) n) :=
    LinearMap.range ((productEquiv X n).toLinearMap.comp (pullback (TopCat.ofHom (unrolling f m hm hf)) (n+1)))

/-! ### The product splitting on the two summands -/

section Splitting

variable {X : Type} [TopologicalSpace X]

theorem productEquiv_fst (n : ℕ) (y : Coh (circleProduct X) (n + 1)) :
    (productEquiv X n y).1 = pullback (TopCat.ofHom (zeroSection X)) (n + 1) y := by
  conv_rhs => rw [← (productEquiv X n).symm_apply_apply y]
  rw [productEquiv_symm, map_add, zeroSection_snd, zeroSection_vertical, add_zero]

theorem productEquiv_vertical (n : ℕ) (b : Coh (TopCat.of X) n) :
    productEquiv X n (vertical X n b) = (0, b) := by
  apply (productEquiv X n).symm.injective
  rw [LinearEquiv.symm_apply_apply, productEquiv_symm, map_zero, zero_add]

theorem vertical_injective (n : ℕ) : Function.Injective (vertical X n) := by
  intro b b' h
  have := congrArg (fun y => (productEquiv X n y).2) h
  simp only [productEquiv_vertical] at this
  exact this

end Splitting

/-! ### The source transformation -/

set_option linter.unusedVariables false in
/-- The source transformation `D([t], x) = ([t - 1/m], f x)`. -/
def deckSource {X : Type} [TopologicalSpace X] (f : X ≃ₜ X) (m : ℕ) (hm : 0 < m) :
    C(MappingTorus.Circle × X,MappingTorus.Circle × X) :=
  ⟨fun p => (p.1 - ((1 / (m : ℝ) : ℝ) : MappingTorus.Circle), f p.2),
    (continuous_fst.sub continuous_const).prodMk (f.continuous.comp continuous_snd)⟩

theorem deckSource_apply {X : Type} [TopologicalSpace X] (f : X ≃ₜ X) (m : ℕ) (hm : 0 < m)
    (t : MappingTorus.Circle) (x : X) : deckSource f m hm (t,x) = (t-((1/(m : ℝ) : ℝ) : MappingTorus.Circle),f x) :=
  rfl

theorem unrolling_deckSource {X : Type} [TopologicalSpace X] (f : X ≃ₜ X) (m : ℕ) (hm : 0 < m) (hf : f^m=1) :
    (unrolling f m hm hf).comp (deckSource f m hm) = unrolling f m hm hf := by
  ext ⟨c, x⟩
  induction c using QuotientAddGroup.induction_on with
  | H u =>
    change unrolling f m hm hf (((u : ℝ) : MappingTorus.Circle) - ((1 / (m : ℝ) : ℝ) :
      MappingTorus.Circle), f x) = unrolling f m hm hf ((u : MappingTorus.Circle), x)
    rw [← AddCircle.coe_sub, unrolling_real, unrolling_real]
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    rw [mul_sub, mul_one_div_cancel hm', MappingTorus.mk_sub_one]

theorem pullback_deckSource_timeClass {X : Type} [TopologicalSpace X] (f : X ≃ₜ X) (m : ℕ)
    (hm : 0 < m) :
    pullback (TopCat.ofHom (deckSource f m hm)) 1 (timeClass X) = timeClass X := by
  rw [timeClass, ← LinearMap.comp_apply, ← SingularIntegralCohomology.pullback_comp]
  have hcomp : TopCat.ofHom (deckSource f m hm) ≫
      TopCat.ofHom (ContinuousMap.fst : C(MappingTorus.Circle × X, MappingTorus.Circle)) =
      TopCat.ofHom (ContinuousMap.fst : C(MappingTorus.Circle × X, MappingTorus.Circle)) ≫
        TopCat.ofHom (PeriodTorusHigherHomology.CirclePaths.circleTranslation (-(1 / (m : ℝ)))) := by
    ext p
    change p.1 - ((1 / (m : ℝ) : ℝ) : MappingTorus.Circle) =
      ((-(1 / (m : ℝ)) : ℝ) : MappingTorus.Circle) + p.1
    rw [AddCircle.coe_neg, sub_eq_neg_add]
  rw [hcomp, SingularIntegralCohomology.pullback_comp, LinearMap.comp_apply]
  have hrot : pullback (TopCat.ofHom (PeriodTorusHigherHomology.CirclePaths.circleTranslation
      (-(1 / (m : ℝ))))) 1 circleGenerator = circleGenerator := by
    rw [pullback_homotopy (f := TopCat.ofHom (PeriodTorusHigherHomology.CirclePaths.circleTranslation
      (-(1 / (m : ℝ))))) (g := 𝟙 _)
      (PeriodTorusHigherHomology.CirclePaths.circleTranslationHomotopy (-(1 / (m : ℝ)))),
      SingularIntegralCohomology.pullback_id]
    rfl
  rw [hrot]

theorem productEquiv_deckSource {X : Type} [TopologicalSpace X] (f : X ≃ₜ X) (m : ℕ) (hm : 0 < m)
    (n : ℕ) (a : Coh (circleProduct X) (n+1)) :
    productEquiv X n (pullback (TopCat.ofHom (deckSource f m hm)) (n+1) a) =
      (pullback (TopCat.ofHom (f : C(X,X))) (n+1) (productEquiv X n a).1,
        pullback (TopCat.ofHom (f : C(X,X))) n (productEquiv X n a).2) := by
  set a₁ := (productEquiv X n a).1
  set a₂ := (productEquiv X n a).2
  have ha : a = pullback (TopCat.ofHom ContinuousMap.snd) (n + 1) a₁ + vertical X n a₂ := by
    rw [← productEquiv_symm, LinearEquiv.symm_apply_apply]
  have hsnd : ∀ k (b : Coh (TopCat.of X) k), pullback (TopCat.ofHom (deckSource f m hm)) k
      (pullback (TopCat.ofHom (ContinuousMap.snd : C(MappingTorus.Circle × X, X))) k b) =
      pullback (TopCat.ofHom (ContinuousMap.snd : C(MappingTorus.Circle × X, X))) k
        (pullback (TopCat.ofHom (f : C(X, X))) k b) := by
    intro k b
    rw [← LinearMap.comp_apply, ← SingularIntegralCohomology.pullback_comp, ← LinearMap.comp_apply,
      ← SingularIntegralCohomology.pullback_comp]
    rfl
  apply (productEquiv X n).symm.injective
  rw [LinearEquiv.symm_apply_apply, productEquiv_symm, ha, map_add, hsnd, vertical_apply,
    vertical_apply, pullback_cupProduct, pullback_deckSource_timeClass, hsnd]

theorem image_invariants {X : Type} [TopologicalSpace X] (f : X ≃ₜ X) (m : ℕ) (hm : 0 < m)
    (hf : f^m=1) (n : ℕ) : productImage f m hm hf n ≤ (invariants f (n+1)).prod (invariants f n) := by
  rintro _ ⟨z, rfl⟩
  have hD : pullback (TopCat.ofHom (deckSource f m hm)) (n + 1)
      (pullback (TopCat.ofHom (unrolling f m hm hf)) (n + 1) z) =
      pullback (TopCat.ofHom (unrolling f m hm hf)) (n + 1) z := by
    rw [← LinearMap.comp_apply, ← SingularIntegralCohomology.pullback_comp]
    congr 2
    exact congrArg TopCat.ofHom (unrolling_deckSource f m hm hf)
  have h := productEquiv_deckSource f m hm n (pullback (TopCat.ofHom (unrolling f m hm hf)) (n + 1) z)
  rw [hD] at h
  constructor
  · change difference f (n + 1) _ = 0
    rw [difference, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
    exact (congrArg Prod.fst h).symm
  · change difference f n _ = 0
    rw [difference, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
    exact (congrArg Prod.snd h).symm

theorem image_horizontal {X : Type} [TopologicalSpace X] (f : X ≃ₜ X) (m : ℕ) (hm : 0 < m)
    (hf : f^m=1) (n : ℕ) :
    (productImage f m hm hf n).map (LinearMap.fst ℤ _ _) = invariants f (n+1) := by
  apply le_antisymm
  · rintro _ ⟨y, hy, rfl⟩
    exact (image_invariants f m hm hf n hy).1
  · intro a ha
    rw [← (wang_exact f (n + 1)).2.2] at ha
    obtain ⟨z, rfl⟩ := ha
    refine ⟨_, ⟨z, rfl⟩, ?_⟩
    change (productEquiv X n (pullback (TopCat.ofHom (unrolling f m hm hf)) (n + 1) z)).1 = _
    rw [productEquiv_fst, ← LinearMap.comp_apply, unrolling_restriction]

theorem image_vertical {X : Type} [TopologicalSpace X] (f : X ≃ₜ X) (m : ℕ) (hm : 0 < m)
    (hf : f^m=1) (n : ℕ) (v : Coh (TopCat.of X) n) :
    (0,v) ∈ productImage f m hm hf n ↔ v ∈ LinearMap.range (norm (pullback (TopCat.ofHom (f : C(X,X))) n) m) := by
  constructor
  · rintro ⟨z, hz⟩
    change productEquiv X n (pullback (TopCat.ofHom (unrolling f m hm hf)) (n + 1) z) = (0, v) at hz
    have hres : restriction f (n + 1) z = 0 := by
      rw [← unrolling_restriction f m hm hf, LinearMap.comp_apply, ← productEquiv_fst, hz]
    have hz' : z ∈ LinearMap.range (connecting f n) := by
      rw [(wang_exact f n).2.1]
      exact hres
    obtain ⟨u, rfl⟩ := hz'
    rw [unrolling_connecting, productEquiv_vertical] at hz
    exact ⟨u, (congrArg Prod.snd hz)⟩
  · rintro ⟨u, rfl⟩
    refine ⟨connecting f n u, ?_⟩
    change productEquiv X n (pullback (TopCat.ofHom (unrolling f m hm hf)) (n + 1) _) = _
    rw [unrolling_connecting, productEquiv_vertical]

theorem unrolling_injective {X : Type} [TopologicalSpace X] (f : X ≃ₜ X) (m : ℕ) (hm : 0 < m)
    (hf : f^m=1) (n : ℕ) (hN : LinearMap.ker (norm (pullback (TopCat.ofHom (f : C(X,X))) n) m) ≤
      LinearMap.range (difference f n)) :
    Function.Injective (pullback (TopCat.ofHom (unrolling f m hm hf)) (n+1)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  have hres : restriction f (n + 1) z = 0 := by
    rw [← unrolling_restriction f m hm hf, LinearMap.comp_apply, hz, map_zero]
  have hz' : z ∈ LinearMap.range (connecting f n) := by
    rw [(wang_exact f n).2.1]
    exact hres
  obtain ⟨u, rfl⟩ := hz'
  rw [unrolling_connecting] at hz
  have hNu : norm (pullback (TopCat.ofHom (f : C(X,X))) n) m u = 0 :=
    vertical_injective n (hz.trans (map_zero _).symm)
  have hu : u ∈ LinearMap.range (difference f n) := hN hNu
  rw [(wang_exact f n).1] at hu
  exact hu

end MappingTorusCohomology
