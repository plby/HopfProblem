/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.CategoryTheory.Sites.Leray.FibreStalkEvaluation.CofinalCriterion
import Lib.CategoryTheory.Sites.Leray.FibreStalkEvaluation.ConstantEvaluationBijective
import Lib.Topology.Sheaves.SingularCochainSheaf.Pullback.FiniteClosedPositive
import Center.Native.RegularFibre
import Center.Native.LerayPage

/-!
# The stalk formula over the regular locus

For a regular point `[z] ∈ ℍ/Γ ⊆ S²` (trivial stabiliser) the stalk of the higher direct image
`Rᵇ(projection ℓ)_* ℤ` at `[z]` is the cohomology of the fibre `T⁴`:

  `(Rᵇ f_* ℤ)_{[z]} ≅ Hᵇ(f⁻¹[z]; ℤ)`,   `b ≥ 1`   (`regularStalkToFibre_isIso`),

through `Lib`'s canonical map `canonicalStalkToFibrePositive` (the colimit over the neighbourhoods
`V ∋ [z]` of the restrictions `Hᵇ(f⁻¹V; ℤ) → Hᵇ(f⁻¹[z]; ℤ)`).  `Lib`'s cofinal criterion
(`Lib/CategoryTheory/Sites/Leray/FibreStalkEvaluation/CofinalCriterion.lean`, Godement II.4.11)
reduces this to: every neighbourhood of `[z]` contains one, `V`, on which the restriction to the
fibre is bijective.  The neighbourhoods are the images of small Euclidean discs `U₁ ∋ z` in `ℍ`,
free (translates disjoint) and contractible; over them `f⁻¹V ≅ U₁ × T⁴`
(`Center/Native/RegularFibre.lean`), the fibre inclusion `T⁴ → U₁ × T⁴` is a homotopy
equivalence, and homotopy invariance of singular cohomology together with the sheaf–singular
comparison on the locally contractible metrizable spaces `f⁻¹V` and `T⁴`
(`Lib/Topology/Sheaves/SingularCochainSheaf/Pullback/FiniteClosedPositive.lean`) make the
restriction bijective.

This is step (i), part 2, of the left-edge coordinates of P9 (`Center/reports/native/ITEM-26.md`);
the identification of the stalks with `∧ᵇ ℤ⁴` and of the restricted sheaf with the local system
of the principal cover `ℍ° → B°` is part 3.  It holds for every framing `ℓ`.

Everything in this module is proved.
-/

open UpperHalfPlane Topology Set
open CategoryTheory TopologicalSpace
open scoped ContinuousMap
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre
open CategoryTheory.Sheaf.Leray.ConstantFibreEvaluationNormalization

noncomputable section

attribute [local instance] HasDerivedCategory.standard

namespace Center.Native

/-! ## Euclidean discs in `ℍ` -/

/-- The Euclidean disc of radius `r` around `z` in `ℍ`. -/
def disc (z : ℍ) (r : ℝ) : Set ℍ := {w | dist (w : ℂ) (z : ℂ) < r}

theorem isOpen_disc (z : ℍ) (r : ℝ) : IsOpen (disc z r) :=
  Metric.isOpen_ball.preimage UpperHalfPlane.isOpenEmbedding_coe.continuous

theorem mem_disc_self (z : ℍ) {r : ℝ} (hr : 0 < r) : z ∈ disc z r := by
  simp [disc, hr]

theorem disc_mono (z : ℍ) {r r' : ℝ} (h : r' ≤ r) : disc z r' ⊆ disc z r :=
  fun _ hw => lt_of_lt_of_le hw h

/-- Every open neighbourhood of `z` in `ℍ` contains a Euclidean disc. -/
theorem exists_disc_subset {z : ℍ} {O : Set ℍ} (hO : IsOpen O) (hz : z ∈ O) :
    ∃ r, 0 < r ∧ disc z r ⊆ O := by
  rw [UpperHalfPlane.isOpenEmbedding_coe.isInducing.isOpen_iff] at hO
  obtain ⟨O', hO', rfl⟩ := hO
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hO' z hz
  exact ⟨r, hr, fun w hw => hball hw⟩

/-- For `r ≤ im z` the disc is the whole Euclidean ball of `ℂ`. -/
theorem coe_image_disc (z : ℍ) {r : ℝ} (hr : r ≤ z.im) :
    ((↑) : ℍ → ℂ) '' disc z r = Metric.ball (z : ℂ) r := by
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact hv
  · intro hw
    have him : 0 < w.im := by
      have h1 : |w.im - (z : ℂ).im| ≤ ‖w - z‖ := by
        have := Complex.abs_im_le_norm (w - z)
        rwa [Complex.sub_im] at this
      have h2 : ‖w - (z : ℂ)‖ < r := by rwa [Metric.mem_ball, Complex.dist_eq] at hw
      rw [UpperHalfPlane.coe_im] at h1
      have := (abs_sub_lt_iff.mp (lt_of_le_of_lt h1 h2)).2
      linarith
    exact ⟨⟨w, him⟩, hw, rfl⟩

/-- A small Euclidean disc in `ℍ` is contractible. -/
theorem contractibleSpace_disc (z : ℍ) {r : ℝ} (hr : 0 < r) (hr' : r ≤ z.im) :
    ContractibleSpace (disc z r) := by
  have e : disc z r ≃ₜ Metric.ball (z : ℂ) r :=
    (UpperHalfPlane.isOpenEmbedding_coe.isEmbedding.homeomorphImage (disc z r)).trans
      (Homeomorph.setCongr (coe_image_disc z hr'))
  have : ContractibleSpace (Metric.ball (z : ℂ) r) :=
    (convex_ball (z : ℂ) r).contractibleSpace ⟨z, Metric.mem_ball_self hr⟩
  exact e.contractibleSpace

/-! ## The fibre inclusion into a contractible product -/

/-- The constant map at a point of a contractible space is homotopic to the identity. -/
theorem const_homotopic_id (S : Type*) [TopologicalSpace S] [ContractibleSpace S] (s : S) :
    (ContinuousMap.const S s).Homotopic (ContinuousMap.id S) := by
  obtain ⟨p, hp⟩ := id_nullhomotopic S
  have hsp : (ContinuousMap.const S s).Homotopic (ContinuousMap.const S p) :=
    ContinuousMap.homotopic_const_iff.2 (PathConnectedSpace.joined s p)
  exact hsp.trans hp.symm

/-- The projection `S × X → X` from a contractible factor is a homotopy equivalence, with inverse
the slice `x ↦ (s, x)`. -/
def productHomotopyEquiv (S X : Type*) [TopologicalSpace S] [TopologicalSpace X]
    [ContractibleSpace S] (s : S) : (S × X) ≃ₕ X where
  toFun := ContinuousMap.snd
  invFun := (ContinuousMap.const X s).prodMk (ContinuousMap.id X)
  left_inv := (const_homotopic_id S s).prodMap (.refl (ContinuousMap.id X))
  right_inv := .refl (ContinuousMap.id X)

/-! ## The cofinal family of product neighbourhoods -/

/-- The integral coefficients of the Leray page. -/
abbrev IntCoeff : AddCommGrpCat.{0} := AddCommGrpCat.of (ULift.{0} ℤ)

instance toricClosed_metrizableSpace (ℓ : ℤ) : MetrizableSpace (ToricClosed ℓ) :=
  inferInstance

/-- Every neighbourhood of a regular point `[z]` of the compactified base contains a smaller one,
the image of a free contractible disc around `z`, on which the restriction from the cohomology
of the preimage to the cohomology of the fibre `f⁻¹[z]` is bijective in positive degrees. -/
theorem cofinalEvaluation_bijective (ℓ : ℤ) {z : ℍ} (hz : z ∈ regularLocus) (n : ℕ) :
    ∀ (U : Opens CompactBaseCat) (_ : ((baseMk z : BaseOrbifold) : CompactBase) ∈ U),
      ∃ (V : Opens CompactBaseCat) (_ : V ≤ U)
        (hyV : ((baseMk z : BaseOrbifold) : CompactBase) ∈ V),
        Function.Bijective
          (cohomologyEvaluation
            (fibreInclusion (toricCuspCap.projectionHom ℓ) (baseMk z : CompactBase))
            (fibreInclusion_isClosedMap _ _) (fibreInclusion_finite_fibres _ _)
            (TopCat.ConstantSheaf.pushforwardHom IntCoeff (fibreInclusion _ _))
            ((Opens.map (toricCuspCap.projectionHom ℓ)).obj V)
            (fibre_mem_preimage (fibreInclusion _ _) _ _ (map_fibreInclusion _ _) V hyV)
            (n + 1)) := by
  intro U hU
  set f := toricCuspCap.projectionHom ℓ
  set y : CompactBase := ((baseMk z : BaseOrbifold) : CompactBase)
  -- the preimage of `U` in `ℍ`, a free open inside it, a contractible disc inside that
  have hcont : Continuous fun w : ℍ => ((baseMk w : BaseOrbifold) : CompactBase) :=
    OnePoint.continuous_coe.comp continuous_baseMk
  have hO : IsOpen ((fun w : ℍ => ((baseMk w : BaseOrbifold) : CompactBase)) ⁻¹' (U : Set CompactBase)) :=
    U.isOpen.preimage hcont
  obtain ⟨U₀, hU₀, hzU₀, hU₀O⟩ := exists_isFreeOpen_subset hz (hO.mem_nhds hU)
  obtain ⟨r, hr, hdisc⟩ := exists_disc_subset hU₀.isOpen hzU₀
  set r' := min r z.im with hr'
  have hr'pos : 0 < r' := lt_min hr z.im_pos
  have hr'im : r' ≤ z.im := min_le_right _ _
  set U₁ := disc z r' with hU₁def
  have hU₁sub : U₁ ⊆ U₀ := (disc_mono z (min_le_left _ _)).trans hdisc
  have hU₁ : IsFreeOpen U₁ := hU₀.mono (isOpen_disc z r') hU₁sub
  have hzU₁ : z ∈ U₁ := mem_disc_self z hr'pos
  have : ContractibleSpace U₁ := contractibleSpace_disc z hr'pos hr'im
  have : StronglyLocallyContractibleSpace U₁ := (isOpen_disc z r').stronglyLocallyContractibleSpace
  let V : Opens CompactBaseCat := ⟨(↑) '' (baseMk '' U₁), isOpen_coe_image_baseMk_image (isOpen_disc z r')⟩
  have hVU : V ≤ U := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact hU₀O (hU₁sub hw)
  have hyV : y ∈ V := ⟨baseMk z, ⟨z, hzU₁, rfl⟩, rfl⟩
  refine ⟨V, hVU, hyV, ?_⟩
  let u : U₁ := ⟨z, hzU₁⟩
  -- the preimage of `V` is the product `U₁ × T⁴`, the fibre is `T⁴`
  let W : Opens (toricCuspCap.GluedCat ℓ) := (Opens.map f).obj V
  let i := fibreInclusion f y
  have hW : ∀ t, i t ∈ W := fibre_mem_preimage i f y (map_fibreInclusion f y) V hyV
  let eW : W ≃ₜ U₁ × Torus 4 :=
    (Homeomorph.setCongr (Set.ext fun _ => Iff.rfl)).trans (closedLocalTrivHomeo ℓ hU₁).symm
  let eF : Torus 4 ≃ₜ Fibre f y := regularFibreHomeo ℓ hU₁ u
  have : StronglyLocallyContractibleSpace W := eW.isOpenEmbedding.stronglyLocallyContractibleSpace
  have : StronglyLocallyContractibleSpace (Fibre f y) :=
    eF.symm.isOpenEmbedding.stronglyLocallyContractibleSpace
  have : LocallyConnectedSpace (TopCat.of W) := inferInstanceAs (LocallyConnectedSpace W)
  -- the fibre inclusion is the inverse of a homotopy equivalence `W ≃ₕ fibre`
  let e : W ≃ₕ Fibre f y :=
    eW.toHomotopyEquiv.trans ((productHomotopyEquiv U₁ (Torus 4) u).trans eF.toHomotopyEquiv)
  have he : e.symm.toFun = (induced i W hW).hom := by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    change (eW.symm (u, eF.symm x) : toricCuspCap.Glued ℓ) = (x : toricCuspCap.Glued ℓ)
    change (closedLocalTrivHomeo ℓ hU₁ (u, eF.symm x) : toricCuspCap.Glued ℓ) = _
    rw [closedLocalTrivHomeo_apply_val]
    change (eF (eF.symm x) : toricCuspCap.Glued ℓ) = _
    rw [eF.apply_symm_apply]
  have : IsIso (HomologicalComplex.homologyMap
      (AlgebraicTopology.SingularCochains.pullback IntCoeff (induced i W hW).hom) (n + 1)) := by
    rw [← he]
    change IsIso (AlgebraicTopology.SingularCochains.homotopyEquivCohomologyIso IntCoeff e (n + 1)).inv
    infer_instance
  have : IsIso (TopCat.ConstantSheafCohomology.pullback (induced i W hW)
      (induced_isClosedMap i W hW (fibreInclusion_isClosedMap f y))
      (induced_finite_fibres i W hW (fibreInclusion_finite_fibres f y)) IntCoeff (n + 1)) :=
    TopCat.SingularCochainSheaf.constantSheafCohomology_pullback_isIso_of_singular
      (induced i W hW) (induced_isClosedMap i W hW (fibreInclusion_isClosedMap f y))
      (induced_finite_fibres i W hW (fibreInclusion_finite_fibres f y)) IntCoeff
      StronglyLocallyContractibleSpace.locallyContractible
      StronglyLocallyContractibleSpace.locallyContractible n
  exact canonicalConstantEvaluation_bijective_of_pullback_isIso i W hW
    (fibreInclusion_isClosedMap f y) (fibreInclusion_finite_fibres f y) IntCoeff (n + 1)

/-- **The stalk formula over the regular locus**: for a regular point `[z]` and `b = n + 1 ≥ 1`,
the canonical map from the stalk of `Rᵇ(projection ℓ)_* ℤ` at `[z]` to `Hᵇ(f⁻¹[z]; ℤ)` is an
isomorphism. -/
theorem regularStalkToFibre_isIso (ℓ : ℤ) {z : ℍ} (hz : z ∈ regularLocus) (n : ℕ) :
    IsIso (canonicalStalkToFibrePositive (toricCuspCap.projectionHom ℓ)
      ((baseMk z : BaseOrbifold) : CompactBase) IntCoeff (toricCuspCap.Resolution ℓ) n) :=
  canonicalStalkToFibrePositive_isIso_of_cofinal_bijective _ _ IntCoeff _ n
    (cofinalEvaluation_bijective ℓ hz n)

end Center.Native

end
