/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.ToricClosed
import Center.Native.FinitePointCharts
import Lib.Topology.Connected.Preimage
import Lib.Topology.Sheaves.StalkwiseSectionRange

/-!
# The projection `X_ℓ → ℍ/Γ ∪ {cusp}`: topology, pieces and the degree-zero direct image

The forward Leray page of the projection `f = toricProjection ℓ : X_ℓ → B` rests on a list of
topological properties of `f` (textbook P004, input C1): `f` is continuous, proper and surjective
with connected fibres, and `X_ℓ` is locally contractible and Hausdorff with every open subspace
paracompact.  This list is recorded as the proposition `ProjectionTopology ℓ`; the statements
below that need it take it as an explicit argument.

* `directImage ℓ b` is the higher direct image `Rᵇ f_* ℤ` on the compactified base.
* `piece ℓ U` is the inverse image `f⁻¹ U` of an open set of the base, with its inclusions
  `pieceInclusion` and its projection `pieceProjection` to `U` (textbook P007: the open center
  `O = f⁻¹ A`, the cusp neighbourhood `N = f⁻¹ D` and the collar `M = f⁻¹ (A ∩ D)`).
* `capLattice` is the cap lattice `Λ / ⟨e_w, e_δ⟩`, the target of the cap's fundamental group.
* `literalMarkedGroupValues` records the marked values on fundamental groups (textbook P007): on
  the collar group, the translation loops `t_λ` go to the deck translations in the open center
  and to their classes in the cap lattice, the meridian goes to the meridian relator and to `1`,
  and the winding character takes the value `1` on the meridian with kernel the translations.
* `inverseImage_pathConnected`: under C1 the inverse image of a connected open set of the base is
  path connected (textbook P034b).
* `degreeZeroUnit ℓ : ℤ_B → R⁰ f_* ℤ` is the unit of the degree-zero direct image; under C1 it is
  an isomorphism on every stalk and hence an isomorphism (textbook P022: `F₀ = ℤ_B`), because
  small connected open sets of the base `B ≅ S²` have connected inverse images.
* `directImage_isZero_above_four`: `F_b = 0` for `b > 4` as soon as its stalks vanish on the
  regular locus, at the cone points and at the cusp (textbook P022a), a sheaf with vanishing stalks
  being zero.
-/

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits TopologicalSpace Center.Native
open scoped ContinuousMap

universe u v w

namespace Center.Native.ForwardPage

/-- The topological input C1 for the projection `f : X_ℓ → B`: `f` is continuous, proper and
surjective with connected fibres, and `X_ℓ` is locally contractible, hereditarily paracompact and
Hausdorff. -/
def ProjectionTopology (ℓ : ℤ) : Prop :=
  Continuous (toricProjection ℓ) ∧ IsProperMap (toricProjection ℓ) ∧
    Function.Surjective (toricProjection ℓ) ∧
    (∀ y : CompactBase, IsConnected ((toricProjection ℓ) ⁻¹' {y})) ∧
    LocallyContractibleSpace (ToricClosed ℓ) ∧
    (∀ U : Opens (ToricClosed ℓ), ParacompactSpace U) ∧ T2Space (ToricClosed ℓ)

/-- The topological input C1, read off at the framing `ℓ` from its statement for every framing. -/
theorem projection_topology (C1 : ∀ ℓ : ℤ, ProjectionTopology ℓ) (ℓ : ℤ) :
    ProjectionTopology ℓ :=
  C1 ℓ

/-- The higher direct image `Rᵇ f_* ℤ` of the integral sheaf along `f : X_ℓ → B`. -/
abbrev directImage (ℓ : ℤ) (b : ℕ) : TopCat.Sheaf AddCommGrpCat.{0} CompactBaseCat :=
  CategoryTheory.Sheaf.Leray.higherDirectImageSheaf (toricCuspCap.projectionHom ℓ)
    (toricCuspCap.Coefficients ℓ) b

/-! ## Pieces over open sets of the base -/

/-- The inverse image `f⁻¹ U ⊆ X_ℓ` of an open set `U` of the base. -/
abbrev piece (ℓ : ℤ) (U : Opens CompactBase) : Type :=
  {x : ToricClosed ℓ // toricProjection ℓ x ∈ U}

/-- The inclusion `f⁻¹ U ⊆ f⁻¹ V` for `U ≤ V`. -/
def pieceInclusion (ℓ : ℤ) {U V : Opens CompactBase} (h : U ≤ V) :
    C(piece ℓ U, piece ℓ V) :=
  { toFun := fun x => ⟨x.val, h x.property⟩
    continuous_toFun := continuous_subtype_val.subtype_mk _ }

/-- The inclusion squares of the pieces `O = f⁻¹ A`, `N = f⁻¹ D` and `M = f⁻¹ (A ∩ D)`: spaces
identified with the pieces, whose maps agree with the piece inclusions and with the projection
under these identifications, satisfy the three square equations. -/
theorem literalInclusionSquares (ℓ : ℤ) (A D : Opens CompactBase)
    (O N M : Type) [TopologicalSpace O] [TopologicalSpace N] [TopologicalSpace M]
    (hO : O ≃ₜ piece ℓ A) (hN : N ≃ₜ piece ℓ D) (hM : M ≃ₜ piece ℓ (A ⊓ D))
    (a : C(M, O)) (b : C(M, N)) (pr : C(M, (A ⊓ D : Opens CompactBase)))
    (RB_left : ∀ x, hO (a x) = pieceInclusion ℓ inf_le_left (hM x))
    (RB_right : ∀ x, hN (b x) = pieceInclusion ℓ inf_le_right (hM x))
    (RB_projection : ∀ x, toricProjection ℓ (hM x).val = (pr x).val) :
    (∀ x, hO (a x) = pieceInclusion ℓ inf_le_left (hM x)) ∧
    (∀ x, hN (b x) = pieceInclusion ℓ inf_le_right (hM x)) ∧
    (∀ x, toricProjection ℓ (hM x).val = (pr x).val) :=
  ⟨RB_left, RB_right, RB_projection⟩

/-- The projection `f⁻¹ U → U`. -/
def pieceProjection (ℓ : ℤ) (U : Opens CompactBase) : C(piece ℓ U, U) :=
  { toFun := fun x => ⟨toricProjection ℓ x.val, x.property⟩
    continuous_toFun := ((continuous_toricProjection ℓ).comp continuous_subtype_val).subtype_mk _ }

/-! ## Marked fundamental-group values -/

/-- The inclusion squares on fundamental groups, read through identifications of the three
fundamental groups with given groups. -/
theorem basedInclusionSquares (ℓ : ℤ) (A D : Opens CompactBase)
    (x : piece ℓ (A ⊓ D)) (GO GN GM : Type) [Group GO] [Group GN] [Group GM]
    (φO : FundamentalGroup (piece ℓ A) (pieceInclusion ℓ inf_le_left x) ≃* GO)
    (φN : FundamentalGroup (piece ℓ D) (pieceInclusion ℓ inf_le_right x) ≃* GN)
    (φM : FundamentalGroup (piece ℓ (A ⊓ D)) x ≃* GM)
    (a : GM →* GO) (b : GM →* GN)
    (RB_left : φO.toMonoidHom.comp (FundamentalGroup.map (pieceInclusion ℓ inf_le_left) x) =
      a.comp φM.toMonoidHom)
    (RB_right : φN.toMonoidHom.comp (FundamentalGroup.map (pieceInclusion ℓ inf_le_right) x) =
      b.comp φM.toMonoidHom) :
    φO.toMonoidHom.comp (FundamentalGroup.map (pieceInclusion ℓ inf_le_left) x) =
        a.comp φM.toMonoidHom ∧
      φN.toMonoidHom.comp (FundamentalGroup.map (pieceInclusion ℓ inf_le_right) x) =
        b.comp φM.toMonoidHom :=
  ⟨RB_left, RB_right⟩

/-- The relations `⟨e_w, e_δ⟩ ≤ Λ` of the cap lattice. -/
def capLatticeRelations : AddSubgroup Λ :=
  AddSubgroup.closure {ew, eδ}

/-- The cap lattice `Λ / ⟨e_w, e_δ⟩`. -/
abbrev capLattice : Type :=
  Λ ⧸ capLatticeRelations

/-- The quotient map `Λ → Λ / ⟨e_w, e_δ⟩`, written multiplicatively. -/
def capLatticeQuotient : Multiplicative Λ →* Multiplicative capLattice :=
  (QuotientAddGroup.mk' capLatticeRelations).toMultiplicative

/-- The marked values on fundamental groups of the open center, the cusp neighbourhood and the
collar (textbook P007): through identifications of the open-center group with the deck group, of
the cap group with the cap lattice, of the punctured disc group with `ℤ`, and of the collar group
with a group `G_M`, the inclusions and the projection become `a`, `b` and the winding character
`w`, the translation loops `t_λ` go to the deck translations and to their cap classes, and the
meridian `μ` goes to the meridian relator, to `1` and to the winding generator, with the kernel
of `w` the translations. -/
theorem literalMarkedGroupValues (ℓ : ℤ) (A D : Opens CompactBase) (x : piece ℓ (A ⊓ D))
    (GM : Type) [Group GM]
    (φO : FundamentalGroup (piece ℓ A) (pieceInclusion ℓ inf_le_left x) ≃* DeckGroup)
    (φN : FundamentalGroup (piece ℓ D) (pieceInclusion ℓ inf_le_right x) ≃*
      Multiplicative capLattice)
    (φM : FundamentalGroup (piece ℓ (A ⊓ D)) x ≃* GM)
    (φC : FundamentalGroup ↥(A ⊓ D) (pieceProjection ℓ (A ⊓ D) x) ≃* Multiplicative ℤ)
    (a : GM →* DeckGroup) (b : GM →* Multiplicative capLattice)
    (w : GM →* Multiplicative ℤ) (t : Multiplicative Λ →* GM) (μ : GM)
    (RB_left : φO.toMonoidHom.comp (FundamentalGroup.map (pieceInclusion ℓ inf_le_left) x) =
      a.comp φM.toMonoidHom)
    (RB_right : φN.toMonoidHom.comp (FundamentalGroup.map (pieceInclusion ℓ inf_le_right) x) =
      b.comp φM.toMonoidHom)
    (RB_winding : φC.toMonoidHom.comp (FundamentalGroup.map (pieceProjection ℓ (A ⊓ D)) x) =
      w.comp φM.toMonoidHom)
    (RB_kernel : w.ker = t.range)
    (RB_meridian : w μ = Multiplicative.ofAdd 1)
    (RB_translation_left : ∀ l : Λ, a (t (Multiplicative.ofAdd l)) = dTrans l)
    (RB_translation_right : ∀ l : Λ,
      b (t (Multiplicative.ofAdd l)) = capLatticeQuotient (Multiplicative.ofAdd l))
    (RB_meridian_left : a μ = meridianRelator ℓ) (RB_meridian_right : b μ = 1) :
    (∀ g : GM, φO ((FundamentalGroup.map (pieceInclusion ℓ inf_le_left) x) (φM.symm g)) = a g ∧
      φN ((FundamentalGroup.map (pieceInclusion ℓ inf_le_right) x) (φM.symm g)) = b g ∧
      φC ((FundamentalGroup.map (pieceProjection ℓ (A ⊓ D)) x) (φM.symm g)) = w g) ∧
    (∀ l : Λ, a (t (Multiplicative.ofAdd l)) = dTrans l ∧
      b (t (Multiplicative.ofAdd l)) = capLatticeQuotient (Multiplicative.ofAdd l)) ∧
    a μ = meridianRelator ℓ ∧ b μ = 1 ∧ w μ = Multiplicative.ofAdd 1 ∧ w.ker = t.range := by
  refine ⟨fun g => ⟨?_, ?_, ?_⟩, fun l => ⟨RB_translation_left l, RB_translation_right l⟩,
    RB_meridian_left, RB_meridian_right, RB_meridian, RB_kernel⟩
  · simpa using DFunLike.congr_fun RB_left (φM.symm g)
  · simpa using DFunLike.congr_fun RB_right (φM.symm g)
  · simpa using DFunLike.congr_fun RB_winding (φM.symm g)

/-! ## Connected inverse images -/

/-- Under the topological input C1, the inverse image of a connected open set of the base is path
connected: `f` is a proper surjection with connected fibres and `X_ℓ` is locally path connected,
being locally contractible. -/
theorem inverseImage_pathConnected (ℓ : ℤ)
    (C1 : ProjectionTopology ℓ) (U : Opens CompactBase) (hU : IsConnected (U : Set CompactBase)) :
    IsPathConnected ((toricProjection ℓ) ⁻¹' (U : Set CompactBase)) := by
  have : T2Space (ToricClosed ℓ) := C1.2.2.2.2.2.2
  have : LocallyPathConnectedSpace (ToricClosed ℓ) :=
    Topology.locallyPathConnectedSpace_of_locallyContractible C1.2.2.2.2.1
  exact Topology.isPathConnected_preimage_open_of_proper_connectedFibres
    (toricProjection ℓ) C1.2.1 C1.2.2.1 C1.2.2.2.1 U U.isOpen hU

/-! ## The degree-zero direct image -/

/-- The unit `ℤ_B → R⁰ f_* ℤ`: the canonical map from the constant sheaf on the base to the
pushforward of the constant sheaf, followed by the comparison of a functor with its zeroth right
derived functor. -/
def degreeZeroUnit (ℓ : ℤ) : baseUnitSheaf ⟶ directImage ℓ 0 :=
  TopCat.ConstantSheaf.pushforwardHom IntegralCoefficients (toricCuspCap.projectionHom ℓ) ≫
    (CategoryTheory.Sheaf.Leray.pushforward (toricCuspCap.projectionHom ℓ)).toRightDerivedZero.app
      (toricCuspCap.Coefficients ℓ)

/-- The compactified base is locally connected, being homeomorphic to the two-sphere. -/
private theorem locallyConnectedSpace_compactBase : LocallyConnectedSpace CompactBase :=
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have : LocallyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  compactBaseHomeomorphSphere.locallyConnectedSpace

/-- Under C1 the degree-zero unit is an isomorphism: the inverse image of every connected open
set of the locally connected base is connected. -/
private theorem degreeZeroUnit_isIso_of_connected (ℓ : ℤ) (C1 : ProjectionTopology ℓ) :
    IsIso (degreeZeroUnit ℓ) := by
  have : LocallyConnectedSpace CompactBaseCat := locallyConnectedSpace_compactBase
  have : IsIso (TopCat.ConstantSheaf.pushforwardHom IntegralCoefficients
      (toricCuspCap.projectionHom ℓ)) :=
    TopCat.ConstantSheaf.pushforwardHom_isIso _ _ fun U hU =>
      (inverseImage_pathConnected ℓ C1 U hU).isConnected
  unfold degreeZeroUnit
  infer_instance

/-- Under C1 the degree-zero unit is an isomorphism on the stalk at every point of the base. -/
theorem degreeZeroUnit_stalk_isIso (ℓ : ℤ) (C1 : ProjectionTopology ℓ) (y : CompactBase) :
    IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map (degreeZeroUnit ℓ).hom) := by
  have := degreeZeroUnit_isIso_of_connected ℓ C1
  have : IsIso (degreeZeroUnit ℓ).hom :=
    (TopCat.Sheaf.forget AddCommGrpCat.{0} CompactBaseCat).map_isIso (degreeZeroUnit ℓ)
  infer_instance

/-- Under C1 the degree-zero unit `ℤ_B → R⁰ f_* ℤ` is an isomorphism. -/
theorem degreeZeroUnit_isIso (ℓ : ℤ) (C1 : ProjectionTopology ℓ) :
    IsIso (degreeZeroUnit ℓ) := by
  have : ∀ y : CompactBase, IsIso
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map (degreeZeroUnit ℓ).hom) :=
    degreeZeroUnit_stalk_isIso ℓ C1
  exact TopCat.Presheaf.isIso_of_stalkFunctor_map_iso (degreeZeroUnit ℓ)

/-! ## Upper-degree vanishing -/

set_option linter.unusedVariables false in
/-- `F_b = 0` for `b > 4`: a sheaf of abelian groups whose stalks all vanish is zero, and the
stalks of `F_b` vanish on the regular locus, at the cone points and at the cusp (textbook P022a;
the vanishing at the special points is supplied as the cone-point and cusp-fibre inputs). -/
theorem directImage_isZero_above_four (ℓ : ℤ) (b : ℕ) (hb : 4 < b)
    (regular : ∀ y : regularOpen, IsZero ((directImage ℓ b).presheaf.stalk y.val))
    (Cone_N32_N45 : ∀ y : CompactBase, y ∉ regularOpen → y ≠ cuspPoint →
      IsZero ((directImage ℓ b).presheaf.stalk y))
    (Cusp_N17_N39_N48 : IsZero ((directImage ℓ b).presheaf.stalk cuspPoint)) :
    IsZero (directImage ℓ b) := by
  apply TopCat.Sheaf.isZero_of_stalks (directImage ℓ b)
  intro y
  by_cases hy : y ∈ regularOpen
  · exact regular ⟨y, hy⟩
  · by_cases hc : y = cuspPoint
    · subst y
      exact Cusp_N17_N39_N48
    · exact Cone_N32_N45 y hy hc

end Center.Native.ForwardPage
