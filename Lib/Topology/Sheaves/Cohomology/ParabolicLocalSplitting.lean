/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Topology.Sheaves.Cohomology.TwoOpenIntegerExtensions

/-!
# Local splitting at the punctures and parabolicity

Let `0 → j_*L → A → ℤ_X → 0` be an extension on the sphere and restrict it to `U`.  Near each
puncture `pᵢ` the section `1` lifts to `A`, hence over a small chart disc `Dᵢ,ₙ`; restricted to
the punctured disc it is a third lift `t`, defined on both sectors at once.  On the sector
`Σᵢ,ₙ,ₛ ⊆ Vₛ` the difference of the chosen lift `tₛ` and `t` lies in `L`, with coordinate `aₛ`
in the gauge of `Vₛ`.  On the two overlap pieces, lying in `O_{e(i,0)}` and `O_{e(i,1)}`, the
difference `t₀ - t₁` is the difference of these two sections, so the restriction and gauge
diagrams give `c_{e(i,e)} = a₀ - T_{e(i,e)} a₁` for both edges.  By the explicit peripheral
formulas, the crossed cocycle of `c` takes its three peripheral values in the images of
`Sᵢ - 1`: it is parabolic (Shimura, *Introduction to the Arithmetic Theory of Automorphic
Functions*, §8.1).

## Main results

* `TopCat.Sheaf.Parabolic.integerExtensionTwoOpenDifference_local`.
* `TopCat.Sheaf.Parabolic.integerExtensionTwoOpenDifference_parabolic`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped ContinuousMap
open TopCat.Sheaf.OpenRestriction
universe u

namespace TopCat.Sheaf.Parabolic

/-- The first map of a short exact sequence of sheaves is injective on sections. -/
private theorem sections_injective {X : TopCat.{0}}
    {T : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} X)} (hT : T.ShortExact) (W : Opens X) :
    Function.Injective (T.f.hom.app (op W)) := by
  have : Mono T.f.hom :=
    (CategoryTheory.Sheaf.Hom.mono_iff_presheaf_mono
      (Opens.grothendieckTopology X) AddCommGrpCat T.f).mp hT.mono_f
  exact (AddCommGrpCat.mono_iff_injective _).1 inferInstance

/-- A section of the middle term killed by the second map comes from the first term. -/
private theorem exists_sections_eq {X : TopCat.{0}}
    {T : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} X)} (hT : T.ShortExact) (W : Opens X)
    (y : T.X₂.obj.obj (op W)) (hy : T.g.hom.app (op W) y = 0) :
    ∃ x : T.X₁.obj.obj (op W), T.f.hom.app (op W) x = y := by
  let F := TopCat.Sheaf.forget AddCommGrpCat.{0} X
  let E := (CategoryTheory.evaluation (Opens X)ᵒᵖ AddCommGrpCat.{0}).obj (op W)
  have : Mono T.f := hT.mono_f
  have hF : (T.map F).Exact :=
    hT.exact.map_of_mono_of_preservesKernel F hT.mono_f (by infer_instance)
  have : Mono ((T.map F).f) := Functor.map_mono F T.f
  have : E.PreservesZeroMorphisms := by
    dsimp only [E]
    infer_instance
  have : PreservesFiniteLimits E := by
    dsimp only [E]
    infer_instance
  have hE : PreservesLimit (parallelPair (T.map F).g 0) E := by infer_instance
  have hFE : ((T.map F).map E).Exact :=
    hF.map_of_mono_of_preservesKernel E (by infer_instance) hE
  exact (((T.map F).map E).ab_exact_iff).1 hFE y hy

/-- The constant section `1` restricts to `1`. -/
private theorem integerOne_restrict' {X : TopCat.{0}} {V W : Opens X} (h : W ≤ V) :
    sectionRestrict (TopCat.ConstantSheaf.integralSheaf X) h (integerOne V) = integerOne W :=
  (ConcreteCategory.congr_hom
    ((TopCat.ConstantSheaf.unit X (AddCommGrpCat.of (ULift.{0} ℤ))).naturality
      (homOfLE h).op) (ULift.up 1)).symm

/-- A morphism of sheaves commutes with restriction of sections. -/
private theorem hom_sectionRestrict {X : TopCat.{0}} {F G : TopCat.Sheaf AddCommGrpCat.{0} X}
    (f : F ⟶ G) {V W : Opens X} (h : W ≤ V) (t : Sections F V) :
    f.hom.app (op W) (sectionRestrict F h t) = sectionRestrict G h (f.hom.app (op V) t) :=
  f.hom.naturality_apply (homOfLE h).op t

/-- Restriction of sections is transitive. -/
private theorem sectionRestrict_sectionRestrict {X : TopCat.{0}}
    (F : TopCat.Sheaf AddCommGrpCat.{0} X) {V W Z : Opens X} (h₁ : W ≤ V) (h₂ : Z ≤ W)
    (t : Sections F V) :
    sectionRestrict F h₂ (sectionRestrict F h₁ t) = sectionRestrict F (h₂.trans h₁) t := by
  change ((F.obj.map (homOfLE h₁).op) ≫ F.obj.map (homOfLE h₂).op) t = _
  rw [← Functor.map_comp]
  rfl

/-- On a connected subopen of an overlap component, the two coordinates differ by the
transition of that component. -/
private theorem coordinate_transition {X : TopCat.{0}} {U : Opens X} {M : Type}
    [AddCommGroup M] {ρ : FreeGroup (Fin 2) →* Multiplicative (M ≃+ M)}
    {L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U)} (D : TwoOpenParabolicData U L ρ)
    (k : Fin 3) (W : Opens U) (hW : W ≤ D.geometry.overlap k) (hC : ConnectedSpace W)
    (w : Sections L W) :
    D.coefficients.coordinate 0 W (hW.trans (D.geometry.overlap_le k 0)) hC w =
      transition ρ k (D.coefficients.coordinate 1 W (hW.trans (D.geometry.overlap_le k 1)) hC w) := by
  let c₀ := D.coefficients.coordinate 0 (D.geometry.overlap k) (D.geometry.overlap_le k 0)
    (D.geometry.overlap_connected k)
  let t := c₀.symm (D.coefficients.coordinate 0 W (hW.trans (D.geometry.overlap_le k 0)) hC w)
  have h0 := D.coefficients.coordinate_restrict 0 (D.geometry.overlap k) W
    (D.geometry.overlap_le k 0) hW (D.geometry.overlap_connected k) hC t
  have h1 := D.coefficients.coordinate_restrict 1 (D.geometry.overlap k) W
    (D.geometry.overlap_le k 1) hW (D.geometry.overlap_connected k) hC t
  have hw : sectionRestrict L hW t = w := by
    apply (D.coefficients.coordinate 0 W (hW.trans (D.geometry.overlap_le k 0)) hC).injective
    rw [h0]
    exact c₀.apply_symm_apply _
  rw [← hw, h0, h1]
  exact D.coefficients.transition_eq k t

/-- A lift of `1` near a puncture makes the cochain a two-open coboundary on both peripheral
edges of that puncture. -/
theorem integerExtensionTwoOpenDifference_local {X : TopCat.{0}} (U : Opens X)
    {M : Type} [AddCommGroup M] (ρ : FreeGroup (Fin 2) →* Multiplicative (M ≃+ M))
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U)) (D : TwoOpenParabolicData U L ρ)
    (E : IntegerExtension (directImage U L)) (R : RestrictedIntegerExtension U L E)
    (d : TwoOpenLiftDifference U ρ L D R.extension) (i : Fin 3) (n : ℕ)
    (t : E.Lift (D.geometry.smallDisc i n)) :
    ∃ x y : M, ∀ e : Fin 2, d.cochain (peripheralEdge i e) =
      x - transition ρ (peripheralEdge i e) y := by
  let G := D.geometry
  let P := puncturedDiscOpen U (G.smallDisc i n)
  have hP : (openImage U).obj P ≤ G.smallDisc i n := by
    rintro _ ⟨z, hz, rfl⟩
    exact hz
  let A := R.extension
  -- the third lift, on the punctured small disc
  let t' : Sections A.middle P :=
    R.middleIso.inv.hom.app (op P) (sectionRestrict E.middle hP t.value)
  have ht' : A.projection.hom.app (op P) t' = integerOne (X := TopCat.of U) P := by
    have h := congrArg (fun φ => φ.hom.app (op P) t') R.projection_eq
    refine h.trans ?_
    change R.quotientIso.hom.hom.app (op P) (E.projection.hom.app (op ((openImage U).obj P))
      (R.middleIso.hom.hom.app (op P) (R.middleIso.inv.hom.app (op P)
        (sectionRestrict E.middle hP t.value)))) = _
    have hmid : R.middleIso.hom.hom.app (op P) (R.middleIso.inv.hom.app (op P)
        (sectionRestrict E.middle hP t.value)) = sectionRestrict E.middle hP t.value :=
      congrArg (fun φ => φ.hom.app (op P) (sectionRestrict E.middle hP t.value))
        R.middleIso.inv_hom_id
    rw [hmid, hom_sectionRestrict, t.projection_eq, integerOne_restrict']
    exact R.quotient_one P
  -- the sectors lie in the punctured disc
  have hsec : ∀ s, G.sector i n s ≤ P := by
    intro s
    show G.sector i n s ≤ puncturedDiscOpen U (G.smallDisc i n)
    rw [← G.sector_cover i n]
    fin_cases s
    · exact le_sup_left
    · exact le_sup_right
  -- the sections of `L` on the sectors given by the differences with the third lift
  have hu : ∀ s, ∃ u : Sections L (G.sector i n s),
      A.injection.hom.app (op (G.sector i n s)) u =
        sectionRestrict A.middle (G.sector_le_piece i n s) (d.lift s).value -
          sectionRestrict A.middle (hsec s) t' := by
    intro s
    apply exists_sections_eq A.exact
    change A.projection.hom.app _ _ = 0
    rw [map_sub, hom_sectionRestrict, hom_sectionRestrict, (d.lift s).projection_eq, ht',
      integerOne_restrict', integerOne_restrict', sub_self]
  choose u hu using hu
  let a : Fin 2 → M := fun s => D.coefficients.coordinate s (G.sector i n s)
    (G.sector_le_piece i n s) (G.sector_connected i n s) (u s)
  refine ⟨a 0, a 1, fun e => ?_⟩
  let k := peripheralEdge i e
  let W := G.sectorOverlap i n e
  have hWk : W ≤ G.overlap k := G.sectorOverlap_le_overlap i n e
  have hW : ∀ s, W ≤ G.sector i n s := fun s => G.sectorOverlap_le_sector i n e s
  -- on the overlap piece, the difference is the difference of the two sector sections
  have hdiff : sectionRestrict L hWk (d.difference k) =
      sectionRestrict L (hW 0) (u 0) - sectionRestrict L (hW 1) (u 1) := by
    apply sections_injective A.exact
    change A.injection.hom.app _ _ = A.injection.hom.app _ _
    rw [map_sub, hom_sectionRestrict, hom_sectionRestrict, hom_sectionRestrict,
      d.injection_difference, hu 0, hu 1, map_sub, map_sub, map_sub,
      sectionRestrict_sectionRestrict, sectionRestrict_sectionRestrict,
      sectionRestrict_sectionRestrict, sectionRestrict_sectionRestrict,
      sectionRestrict_sectionRestrict, sectionRestrict_sectionRestrict]
    abel
  have hc : d.cochain k = D.coefficients.coordinate 0 W (hWk.trans (G.overlap_le k 0))
      (G.sectorOverlap_connected i n e) (sectionRestrict L hWk (d.difference k)) :=
    (D.coefficients.coordinate_restrict 0 (G.overlap k) W (G.overlap_le k 0) hWk
      (G.overlap_connected k) (G.sectorOverlap_connected i n e) (d.difference k)).symm
  have ha0 : D.coefficients.coordinate 0 W (hWk.trans (G.overlap_le k 0))
      (G.sectorOverlap_connected i n e) (sectionRestrict L (hW 0) (u 0)) = a 0 :=
    D.coefficients.coordinate_restrict 0 (G.sector i n 0) W (G.sector_le_piece i n 0) (hW 0)
      (G.sector_connected i n 0) (G.sectorOverlap_connected i n e) (u 0)
  have ha1 : D.coefficients.coordinate 0 W (hWk.trans (G.overlap_le k 0))
      (G.sectorOverlap_connected i n e) (sectionRestrict L (hW 1) (u 1)) =
      transition ρ k (a 1) := by
    rw [coordinate_transition D k W hWk (G.sectorOverlap_connected i n e)]
    exact congrArg (transition ρ k)
      (D.coefficients.coordinate_restrict 1 (G.sector i n 1) W (G.sector_le_piece i n 1) (hW 1)
        (G.sector_connected i n 1) (G.sectorOverlap_connected i n e) (u 1))
  change d.cochain k = a 0 - transition ρ k (a 1)
  rw [hc, hdiff, map_sub, ha0, ha1]

/-- The action of an inverse is the inverse of the action. -/
private theorem action_inv {M : Type} [AddCommGroup M]
    (ρ : FreeGroup (Fin 2) →* Multiplicative (M ≃+ M)) (g : FreeGroup (Fin 2)) (z : M) :
    (ρ g⁻¹).toAdd z = ((ρ g).toAdd).symm z := by
  apply (ρ g).toAdd.injective
  rw [AddEquiv.apply_symm_apply, ← AddEquiv.Parabolic.action_mul, mul_inv_cancel,
    AddEquiv.Parabolic.action_one]

/-- The cocycle of the difference cochain of two lifts is parabolic. -/
theorem integerExtensionTwoOpenDifference_parabolic {X : TopCat.{0}} (U : Opens X)
    {M : Type} [AddCommGroup M] (ρ : FreeGroup (Fin 2) →* Multiplicative (M ≃+ M))
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U)) (D : TwoOpenParabolicData U L ρ)
    (E : IntegerExtension (directImage U L)) (R : RestrictedIntegerExtension U L E)
    (d : TwoOpenLiftDifference U ρ L D R.extension) :
    twoOpenCocycle ρ d.cochain ∈ AddEquiv.Parabolic.parabolicCocycles ρ := by
  refine ⟨twoOpenCocycle_crossed ρ d.cochain, fun i => ?_⟩
  obtain ⟨V, hV, ⟨tV⟩⟩ := integerExtension_localLift E (D.geometry.points i)
  obtain ⟨n, hn⟩ := D.geometry.smallDisc_cofinal i V hV
  let t : E.Lift (D.geometry.smallDisc i n) :=
    ⟨sectionRestrict E.middle hn tV.value, by
      rw [hom_sectionRestrict, tV.projection_eq, integerOne_restrict']⟩
  obtain ⟨x, y, hxy⟩ := integerExtensionTwoOpenDifference_local U ρ L D E R d i n t
  have hper := congrFun (twoOpenCocycle_peripheral ρ d.cochain) i
  rw [hper]
  refine ⟨-y, ?_⟩
  have e0 := hxy 0
  have e1 := hxy 1
  have hT0 : ∀ z : M, transition ρ 0 z = z := fun z => rfl
  have hT1 : ∀ z : M, transition ρ 1 z = (ρ (FreeGroup.of 0)).toAdd z := fun z => rfl
  have hT2 : ∀ z : M, transition ρ 2 z =
      (ρ (FreeGroup.of 0)).toAdd ((ρ (FreeGroup.of 1)).toAdd z) := fun z =>
    AddEquiv.Parabolic.action_mul ρ _ _ z
  fin_cases i
  · change d.cochain 2 = x - transition ρ 2 y at e0
    change d.cochain 0 = x - transition ρ 0 y at e1
    change (ρ (FreeGroup.of 0 * FreeGroup.of 1)⁻¹).toAdd (-y) - -y =
      -(transition ρ 2).symm (d.cochain 2 - d.cochain 0)
    rw [action_inv, e0, e1, hT0, map_neg]
    change -((transition ρ 2).symm y) - -y = _
    rw [show x - transition ρ 2 y - (x - y) = y - transition ρ 2 y by abel, map_sub,
      AddEquiv.symm_apply_apply]
    abel
  · change d.cochain 0 = x - transition ρ 0 y at e0
    change d.cochain 1 = x - transition ρ 1 y at e1
    change (ρ (FreeGroup.of 0)).toAdd (-y) - -y = d.cochain 1 - d.cochain 0
    rw [e0, e1, hT0, hT1, map_neg]
    abel
  · change d.cochain 1 = x - transition ρ 1 y at e0
    change d.cochain 2 = x - transition ρ 2 y at e1
    change (ρ (FreeGroup.of 1)).toAdd (-y) - -y = (transition ρ 1).symm (d.cochain 2 - d.cochain 1)
    rw [e0, e1, show x - transition ρ 2 y - (x - transition ρ 1 y) =
      transition ρ 1 (y - (ρ (FreeGroup.of 1)).toAdd y) by simp only [map_sub, hT2, hT1]; abel,
      AddEquiv.symm_apply_apply, map_neg]
    abel

end TopCat.Sheaf.Parabolic
