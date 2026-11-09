/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.ToricClosed
import Center.Native.ForwardPageGeometry
import Lib.AlgebraicTopology.SingularCochains.CapProduct.Cup
import Lib.AlgebraicTopology.SingularCochains.H1Character

/-!
# The two local lifts of `12γ` and their overlap equation

Over an open set `A` of the base whose piece is the open center, with fundamental group
identified with the deck group, and an open set `D` whose piece is the cusp neighbourhood, with
fundamental group identified with the cap lattice `Λ / ⟨e_w, e_δ⟩`, the characters
`χ : DeckGroup → ℤ` and `12γ̄ : Λ / ⟨e_w, e_δ⟩ → ℤ`, `l ↦ 12 l₀`, give degree-one classes
`α ∈ H¹(f⁻¹A; ℤ)` and `β ∈ H¹(f⁻¹D; ℤ)` (textbook P035, P035a), by the character-to-class map
`H¹(X; ℤ) ≅ Hom(π₁ X, ℤ)` of a path-connected space.

On the overlap `M = f⁻¹(A ⊓ D)` with winding character `θ` through the collar projection, the two
characters agree on the kernel of `θ` (the translation loops, where both are `l ↦ 12 l₀`) and
differ by `p` on the meridian.  Hence `ι_A^* α - ι_D^* β = f_C^*(p θ)` in `H¹(M; ℤ)`, both sides
being detected by their values on loops.
-/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Center.Native
open scoped ContinuousMap
universe u v w

namespace Center.Native.ForwardPage

/-! ## The two local lifts -/

/-- The classes `(α, β) = (cl(χ φ_O), cl(χ_N)) ∈ H¹(f⁻¹A; ℤ) × H¹(f⁻¹D; ℤ)` of the deck character
read through `φ_O` and of a character `χ_N` of the fundamental group of `f⁻¹D`. -/
def markedCharacterClasses (ℓ : ℤ) (A D : Opens CompactBase)
    (xO : piece ℓ A) (xN : piece ℓ D)
    [PathConnectedSpace (piece ℓ A)] [PathConnectedSpace (piece ℓ D)]
    (φO : FundamentalGroup (piece ℓ A) xO ≃* DeckGroup)
    (χN : FundamentalGroup (piece ℓ D) xN →* Multiplicative ℤ) :
    AlgebraicTopology.SingularCochains.integralCohomology (piece ℓ A) 1 ×
    AlgebraicTopology.SingularCochains.integralCohomology (piece ℓ D) 1 :=
  (AlgebraicTopology.SingularCochains.h1ClassOfPi1 xO
      (deckCharacter.comp φO.toMonoidHom),
    AlgebraicTopology.SingularCochains.h1ClassOfPi1 xN χN)

/-- The character `12γ̄ : Λ / ⟨e_w, e_δ⟩ → ℤ`, `l ↦ 12 l₀`; it is well defined since `e_w` and
`e_δ` have vanishing first coordinate. -/
def capCharacterAdd : capLattice →+ ℤ :=
  QuotientAddGroup.lift capLatticeRelations
    { toFun := fun l : Λ => 12 * l 0
      map_zero' := by simp
      map_add' := by intros; simp only [Pi.add_apply]; ring }
    (by
      refine (AddSubgroup.closure_le _).mpr ?_
      rintro _ (rfl | rfl) <;> simp [ew, eδ])

/-- The character `12γ̄` of the cap lattice, written multiplicatively. -/
def capCharacter : Multiplicative capLattice →* Multiplicative ℤ :=
  capCharacterAdd.toMultiplicative

/-- On the image of `l ∈ Λ` the cap character is `12 l₀`. -/
theorem capCharacter_quotient (l : Λ) :
    capCharacter (capLatticeQuotient (Multiplicative.ofAdd l)) =
      Multiplicative.ofAdd (12 * l 0) :=
  rfl

/-- The cap character read on the fundamental group of `f⁻¹D` through `φ_N`. -/
def markedCapCharacter (ℓ : ℤ) (D : Opens CompactBase) (x : piece ℓ D)
    (φN : FundamentalGroup (piece ℓ D) x ≃* Multiplicative capLattice) :
    FundamentalGroup (piece ℓ D) x →* Multiplicative ℤ :=
  capCharacter.comp φN.toMonoidHom

/-- The two local lifts `(α, β) = (cl(χ φ_O), cl(12γ̄ φ_N))` of `12γ`. -/
def markedCharacterClassesFromCap (ℓ : ℤ) (A D : Opens CompactBase)
    (xO : piece ℓ A) (xN : piece ℓ D)
    [PathConnectedSpace (piece ℓ A)] [PathConnectedSpace (piece ℓ D)]
    (φO : FundamentalGroup (piece ℓ A) xO ≃* DeckGroup)
    (φN : FundamentalGroup (piece ℓ D) xN ≃* Multiplicative capLattice) :
    AlgebraicTopology.SingularCochains.integralCohomology (piece ℓ A) 1 ×
    AlgebraicTopology.SingularCochains.integralCohomology (piece ℓ D) 1 :=
  markedCharacterClasses ℓ A D xO xN φO (markedCapCharacter ℓ D xN φN)

/-! ## The overlap equation on the collar -/

/-- Two characters of a group which agree on the kernel of a character `θ` and differ by `c` on an
element `μ` with `θ(μ) = 1` differ by `c θ`: write `g = (g μ^{-θ(g)}) μ^{θ(g)}`. -/
private theorem sub_eq_mul_of_eqOn_ker {G : Type*} [Group G] (θ α β : G →* Multiplicative ℤ)
    (μ : G) (c : ℤ) (hμ : θ μ = Multiplicative.ofAdd 1) (hker : ∀ g, θ g = 1 → α g = β g)
    (hperiod : (α μ).toAdd - (β μ).toAdd = c) (g : G) :
    (α g).toAdd - (β g).toAdd = c * (θ g).toAdd := by
  have key := hker (g * μ ^ (-(θ g).toAdd)) (by
    rw [map_mul, map_zpow, hμ]
    apply Multiplicative.toAdd.injective
    simp)
  have h := congrArg Multiplicative.toAdd key
  simp only [map_mul, map_zpow, toAdd_mul, toAdd_zpow, smul_eq_mul] at h
  linear_combination h + (θ g).toAdd * hperiod

/-- **Overlap equation for characters.**  On the overlap `M = f⁻¹(A ⊓ D)`, let `θ` be the winding
character through the collar projection, with `θ(μ) = 1` on a meridian `μ`.  If the two
characters `α = χ φ_O ι_A` and `β = χ_N ι_D` agree on the kernel of `θ` and differ by `p` on `μ`,
then `α - β = p θ`. -/
theorem overlapCharacter_equation (ℓ : ℤ) (A D : Opens CompactBase) (x : piece ℓ (A ⊓ D))
    [PathConnectedSpace (piece ℓ A)] [PathConnectedSpace (piece ℓ D)]
    [PathConnectedSpace (piece ℓ (A ⊓ D))] [PathConnectedSpace ↥(A ⊓ D)]
    (φO : FundamentalGroup (piece ℓ A) (pieceInclusion ℓ inf_le_left x) ≃* DeckGroup)
    (χN : FundamentalGroup (piece ℓ D) (pieceInclusion ℓ inf_le_right x) →* Multiplicative ℤ)
    (χC : FundamentalGroup ↥(A ⊓ D) (pieceProjection ℓ (A ⊓ D) x) →* Multiplicative ℤ)
    (μ : FundamentalGroup (piece ℓ (A ⊓ D)) x)
    (hμ : (χC.comp (FundamentalGroup.map (pieceProjection ℓ (A ⊓ D)) x)) μ = Multiplicative.ofAdd 1)
    (hker : ∀ g, (χC.comp (FundamentalGroup.map (pieceProjection ℓ (A ⊓ D)) x)) g = 1 → ((deckCharacter.comp φO.toMonoidHom).comp (FundamentalGroup.map (pieceInclusion ℓ inf_le_left) x)) g = (χN.comp (FundamentalGroup.map (pieceInclusion ℓ inf_le_right) x)) g)
    (hperiod : (((deckCharacter.comp φO.toMonoidHom).comp (FundamentalGroup.map (pieceInclusion ℓ inf_le_left) x)) μ).toAdd - ((χN.comp (FundamentalGroup.map (pieceInclusion ℓ inf_le_right) x)) μ).toAdd = p ℓ)
    (g : FundamentalGroup (piece ℓ (A ⊓ D)) x) :
    (((deckCharacter.comp φO.toMonoidHom).comp (FundamentalGroup.map (pieceInclusion ℓ inf_le_left) x)) g).toAdd - ((χN.comp (FundamentalGroup.map (pieceInclusion ℓ inf_le_right) x)) g).toAdd = p ℓ * ((χC.comp (FundamentalGroup.map (pieceProjection ℓ (A ⊓ D)) x)) g).toAdd := by
  exact sub_eq_mul_of_eqOn_ker _ _ _ μ (p ℓ) hμ hker hperiod g

/-- **Overlap equation in cohomology** (textbook P035a): under the hypotheses of
`overlapCharacter_equation`, `ι_A^* α - ι_D^* β = f_C^*(p θ)` in `H¹(M; ℤ)`, both sides being
detected by their values on loops. -/
theorem overlapCohomology_equation (ℓ : ℤ) (A D : Opens CompactBase) (x : piece ℓ (A ⊓ D))
    [PathConnectedSpace (piece ℓ A)] [PathConnectedSpace (piece ℓ D)]
    [PathConnectedSpace (piece ℓ (A ⊓ D))] [PathConnectedSpace ↥(A ⊓ D)]
    (φO : FundamentalGroup (piece ℓ A) (pieceInclusion ℓ inf_le_left x) ≃* DeckGroup)
    (χN : FundamentalGroup (piece ℓ D) (pieceInclusion ℓ inf_le_right x) →* Multiplicative ℤ)
    (χC : FundamentalGroup ↥(A ⊓ D) (pieceProjection ℓ (A ⊓ D) x) →* Multiplicative ℤ)
    (μ : FundamentalGroup (piece ℓ (A ⊓ D)) x)
    (hμ : (χC.comp (FundamentalGroup.map (pieceProjection ℓ (A ⊓ D)) x)) μ = Multiplicative.ofAdd 1)
    (hker : ∀ g, (χC.comp (FundamentalGroup.map (pieceProjection ℓ (A ⊓ D)) x)) g = 1 → ((deckCharacter.comp φO.toMonoidHom).comp (FundamentalGroup.map (pieceInclusion ℓ inf_le_left) x)) g = (χN.comp (FundamentalGroup.map (pieceInclusion ℓ inf_le_right) x)) g)
    (hperiod : (((deckCharacter.comp φO.toMonoidHom).comp (FundamentalGroup.map (pieceInclusion ℓ inf_le_left) x)) μ).toAdd - ((χN.comp (FundamentalGroup.map (pieceInclusion ℓ inf_le_right) x)) μ).toAdd = p ℓ) :
    HomologicalComplex.homologyMap (AlgebraicTopology.SingularCochains.pullback (AddCommGrpCat.of ℤ)
      (pieceInclusion ℓ inf_le_left)) 1
      (AlgebraicTopology.SingularCochains.h1ClassOfPi1 (pieceInclusion ℓ inf_le_left x) (deckCharacter.comp φO.toMonoidHom)) -
    HomologicalComplex.homologyMap (AlgebraicTopology.SingularCochains.pullback (AddCommGrpCat.of ℤ)
      (pieceInclusion ℓ inf_le_right)) 1
      (AlgebraicTopology.SingularCochains.h1ClassOfPi1 (pieceInclusion ℓ inf_le_right x) χN) =
    HomologicalComplex.homologyMap (AlgebraicTopology.SingularCochains.pullback (AddCommGrpCat.of ℤ)
      (pieceProjection ℓ (A ⊓ D))) 1
      (p ℓ • AlgebraicTopology.SingularCochains.h1ClassOfPi1 (pieceProjection ℓ (A ⊓ D) x) χC) := by
  rw [map_zsmul, AlgebraicTopology.SingularCochains.h1ClassOfPi1_naturality,
    AlgebraicTopology.SingularCochains.h1ClassOfPi1_naturality,
    AlgebraicTopology.SingularCochains.h1ClassOfPi1_naturality]
  apply AlgebraicTopology.SingularCochains.h1_ext_loops x
  intro γ
  rw [map_sub, map_zsmul]
  erw [LinearMap.sub_apply, LinearMap.smul_apply]
  rw [
    AlgebraicTopology.SingularCochains.h1ClassOfPi1_loop,
    AlgebraicTopology.SingularCochains.h1ClassOfPi1_loop,
    AlgebraicTopology.SingularCochains.h1ClassOfPi1_loop, smul_eq_mul]
  exact overlapCharacter_equation ℓ A D x φO χN χC μ hμ hker hperiod ⟦γ⟧

/-- The marked hypotheses of the overlap: the winding of the collar has kernel the translation
loops, on which both characters are `l ↦ 12 l₀`, and on the meridian they are `p` and `0`. -/
private theorem marked_overlap_hypotheses (ℓ : ℤ) (A D : Opens CompactBase)
    (x : piece ℓ (A ⊓ D)) (GM : Type) [Group GM]
    (φO : FundamentalGroup (piece ℓ A) (pieceInclusion ℓ inf_le_left x) ≃* DeckGroup)
    (φN : FundamentalGroup (piece ℓ D) (pieceInclusion ℓ inf_le_right x) ≃* Multiplicative capLattice)
    (φM : FundamentalGroup (piece ℓ (A ⊓ D)) x ≃* GM)
    (φC : FundamentalGroup ↥(A ⊓ D) (pieceProjection ℓ (A ⊓ D) x) ≃* Multiplicative ℤ)
    (a : GM →* DeckGroup) (b : GM →* Multiplicative capLattice)
    (w : GM →* Multiplicative ℤ) (t : Multiplicative Λ →* GM) (μ : GM)
    (RB_left : φO.toMonoidHom.comp (FundamentalGroup.map (pieceInclusion ℓ inf_le_left) x) = a.comp φM.toMonoidHom)
    (RB_right : φN.toMonoidHom.comp (FundamentalGroup.map (pieceInclusion ℓ inf_le_right) x) = b.comp φM.toMonoidHom)
    (RB_winding : φC.toMonoidHom.comp (FundamentalGroup.map (pieceProjection ℓ (A ⊓ D)) x) = w.comp φM.toMonoidHom)
    (RB_kernel : w.ker = t.range)
    (RB_meridian : w μ = Multiplicative.ofAdd 1)
    (RB_translation_left : ∀ l : Λ, a (t (Multiplicative.ofAdd l)) = dTrans l)
    (RB_translation_right : ∀ l : Λ, b (t (Multiplicative.ofAdd l)) = capLatticeQuotient (Multiplicative.ofAdd l))
    (RB_meridian_left : a μ = meridianRelator ℓ) (RB_meridian_right : b μ = 1) :
    (φC.toMonoidHom.comp (FundamentalGroup.map (pieceProjection ℓ (A ⊓ D)) x)) (φM.symm μ) =
        Multiplicative.ofAdd 1 ∧
      (∀ g, (φC.toMonoidHom.comp (FundamentalGroup.map (pieceProjection ℓ (A ⊓ D)) x)) g = 1 →
        ((deckCharacter.comp φO.toMonoidHom).comp
          (FundamentalGroup.map (pieceInclusion ℓ inf_le_left) x)) g =
        ((capCharacter.comp φN.toMonoidHom).comp
          (FundamentalGroup.map (pieceInclusion ℓ inf_le_right) x)) g) ∧
      (((deckCharacter.comp φO.toMonoidHom).comp
          (FundamentalGroup.map (pieceInclusion ℓ inf_le_left) x)) (φM.symm μ)).toAdd -
        (((capCharacter.comp φN.toMonoidHom).comp
          (FundamentalGroup.map (pieceInclusion ℓ inf_le_right) x)) (φM.symm μ)).toAdd = p ℓ := by
  have hO : ∀ g, φO ((FundamentalGroup.map (pieceInclusion ℓ inf_le_left) x) g) = a (φM g) :=
    fun g => DFunLike.congr_fun RB_left g
  have hN : ∀ g, φN ((FundamentalGroup.map (pieceInclusion ℓ inf_le_right) x) g) = b (φM g) :=
    fun g => DFunLike.congr_fun RB_right g
  have hC : ∀ g, φC ((FundamentalGroup.map (pieceProjection ℓ (A ⊓ D)) x) g) = w (φM g) :=
    fun g => DFunLike.congr_fun RB_winding g
  refine ⟨?_, ?_, ?_⟩
  · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    rw [hC, MulEquiv.apply_symm_apply, RB_meridian]
  · intro g hg
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at hg ⊢
    rw [hC] at hg
    obtain ⟨l, hl⟩ : φM g ∈ t.range := RB_kernel ▸ hg
    obtain ⟨l, rfl⟩ := Multiplicative.ofAdd.surjective l
    rw [hO, hN, ← hl, RB_translation_left, RB_translation_right, deckCharacter_dTrans,
      capCharacter_quotient]
  · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    rw [hO, hN, MulEquiv.apply_symm_apply, RB_meridian_left, RB_meridian_right,
      deckCharacter_meridianRelator, map_one, toAdd_ofAdd, toAdd_one, sub_zero]

/-- **Overlap equation on every collar loop** (textbook P035a): through the marked
fundamental-group identifications, `χ φ_O ι_A - 12γ̄ φ_N ι_D = p θ` on `π₁(M)`. -/
theorem markedOverlapCharacter_equation (ℓ : ℤ) (A D : Opens CompactBase) (x : piece ℓ (A ⊓ D))
    (GM : Type) [Group GM]
    (φO : FundamentalGroup (piece ℓ A) (pieceInclusion ℓ inf_le_left x) ≃* DeckGroup)
    (φN : FundamentalGroup (piece ℓ D) (pieceInclusion ℓ inf_le_right x) ≃* Multiplicative capLattice)
    (φM : FundamentalGroup (piece ℓ (A ⊓ D)) x ≃* GM)
    (φC : FundamentalGroup ↥(A ⊓ D) (pieceProjection ℓ (A ⊓ D) x) ≃* Multiplicative ℤ)
    (a : GM →* DeckGroup) (b : GM →* Multiplicative capLattice)
    (w : GM →* Multiplicative ℤ) (t : Multiplicative Λ →* GM) (μ : GM)
    (RB_left : φO.toMonoidHom.comp (FundamentalGroup.map (pieceInclusion ℓ inf_le_left) x) = a.comp φM.toMonoidHom)
    (RB_right : φN.toMonoidHom.comp (FundamentalGroup.map (pieceInclusion ℓ inf_le_right) x) = b.comp φM.toMonoidHom)
    (RB_winding : φC.toMonoidHom.comp (FundamentalGroup.map (pieceProjection ℓ (A ⊓ D)) x) = w.comp φM.toMonoidHom)
    (RB_kernel : w.ker = t.range)
    (RB_meridian : w μ = Multiplicative.ofAdd 1)
    (RB_translation_left : ∀ l : Λ, a (t (Multiplicative.ofAdd l)) = dTrans l)
    (RB_translation_right : ∀ l : Λ, b (t (Multiplicative.ofAdd l)) = capLatticeQuotient (Multiplicative.ofAdd l))
    (RB_meridian_left : a μ = meridianRelator ℓ) (RB_meridian_right : b μ = 1) (g : FundamentalGroup (piece ℓ (A ⊓ D)) x) :
    (deckCharacter (φO ((FundamentalGroup.map (pieceInclusion ℓ inf_le_left) x) g))).toAdd -
      (capCharacter (φN ((FundamentalGroup.map (pieceInclusion ℓ inf_le_right) x) g))).toAdd =
    p ℓ * (φC ((FundamentalGroup.map (pieceProjection ℓ (A ⊓ D)) x) g)).toAdd := by
  obtain ⟨hμ, hker, hperiod⟩ := marked_overlap_hypotheses ℓ A D x GM φO φN φM φC a b w t μ
    RB_left RB_right RB_winding RB_kernel RB_meridian RB_translation_left RB_translation_right
    RB_meridian_left RB_meridian_right
  exact sub_eq_mul_of_eqOn_ker _ _ _ (φM.symm μ) (p ℓ) hμ hker hperiod g

/-- **Overlap equation in cohomology on every collar loop** (textbook P035a):
`ι_A^* α - ι_D^* β = f_C^*(p θ)` for the two local lifts `α = cl(χ φ_O)`, `β = cl(12γ̄ φ_N)`. -/
theorem markedOverlapCohomology_equation (ℓ : ℤ) (A D : Opens CompactBase) (x : piece ℓ (A ⊓ D))
    (GM : Type) [Group GM]
    (φO : FundamentalGroup (piece ℓ A) (pieceInclusion ℓ inf_le_left x) ≃* DeckGroup)
    (φN : FundamentalGroup (piece ℓ D) (pieceInclusion ℓ inf_le_right x) ≃* Multiplicative capLattice)
    (φM : FundamentalGroup (piece ℓ (A ⊓ D)) x ≃* GM)
    (φC : FundamentalGroup ↥(A ⊓ D) (pieceProjection ℓ (A ⊓ D) x) ≃* Multiplicative ℤ)
    (a : GM →* DeckGroup) (b : GM →* Multiplicative capLattice)
    (w : GM →* Multiplicative ℤ) (t : Multiplicative Λ →* GM) (μ : GM)
    (RB_left : φO.toMonoidHom.comp (FundamentalGroup.map (pieceInclusion ℓ inf_le_left) x) = a.comp φM.toMonoidHom)
    (RB_right : φN.toMonoidHom.comp (FundamentalGroup.map (pieceInclusion ℓ inf_le_right) x) = b.comp φM.toMonoidHom)
    (RB_winding : φC.toMonoidHom.comp (FundamentalGroup.map (pieceProjection ℓ (A ⊓ D)) x) = w.comp φM.toMonoidHom)
    (RB_kernel : w.ker = t.range)
    (RB_meridian : w μ = Multiplicative.ofAdd 1)
    (RB_translation_left : ∀ l : Λ, a (t (Multiplicative.ofAdd l)) = dTrans l)
    (RB_translation_right : ∀ l : Λ, b (t (Multiplicative.ofAdd l)) = capLatticeQuotient (Multiplicative.ofAdd l))
    (RB_meridian_left : a μ = meridianRelator ℓ) (RB_meridian_right : b μ = 1)
    [PathConnectedSpace (piece ℓ A)] [PathConnectedSpace (piece ℓ D)]
    [PathConnectedSpace (piece ℓ (A ⊓ D))] [PathConnectedSpace ↥(A ⊓ D)] :
    HomologicalComplex.homologyMap (AlgebraicTopology.SingularCochains.pullback (AddCommGrpCat.of ℤ)
      (pieceInclusion ℓ inf_le_left)) 1
      (AlgebraicTopology.SingularCochains.h1ClassOfPi1 (pieceInclusion ℓ inf_le_left x) (deckCharacter.comp φO.toMonoidHom)) -
    HomologicalComplex.homologyMap (AlgebraicTopology.SingularCochains.pullback (AddCommGrpCat.of ℤ)
      (pieceInclusion ℓ inf_le_right)) 1
      (AlgebraicTopology.SingularCochains.h1ClassOfPi1 (pieceInclusion ℓ inf_le_right x) (capCharacter.comp φN.toMonoidHom)) =
    HomologicalComplex.homologyMap (AlgebraicTopology.SingularCochains.pullback (AddCommGrpCat.of ℤ)
      (pieceProjection ℓ (A ⊓ D))) 1
      (p ℓ • AlgebraicTopology.SingularCochains.h1ClassOfPi1 (pieceProjection ℓ (A ⊓ D) x) φC.toMonoidHom) := by
  obtain ⟨hμ, hker, hperiod⟩ := marked_overlap_hypotheses ℓ A D x GM φO φN φM φC a b w t μ
    RB_left RB_right RB_winding RB_kernel RB_meridian RB_translation_left RB_translation_right
    RB_meridian_left RB_meridian_right
  exact overlapCohomology_equation ℓ A D x φO (capCharacter.comp φN.toMonoidHom) φC.toMonoidHom
    (φM.symm μ) hμ hker hperiod

end Center.Native.ForwardPage
