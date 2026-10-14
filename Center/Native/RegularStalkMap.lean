/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Topology.Sheaves.OpenRestrictionStalk
import Lib.Topology.Sheaves.PrincipalCoverLocalSystem.Comparison
import Lib.Topology.Sheaves.SingularCochainSheaf.ComparisonPositive
import Center.Native.RegularStalk
import Center.Native.RegularConnected
import Center.Native.TorusCohomologyAction

/-!
# The stalk comparison of `Rᵇ f_* ℤ` with the cohomology of the fibre torus over the regular locus

Over the regular open `B° ⊆ S²` the higher direct image `Rᵇ(projection ℓ)_* ℤ` (`b = n + 1 ≥ 1`) is
compared, stalk by stalk, with the `Γ`-module `Hᵇ(T⁴; ℤ)` of `Center/Native/TorusCohomologyAction.lean`:
at a regular point `z ∈ ℍ°` the stalk map

  `(Rᵇ f_* ℤ|_{B°})_{[z]} ≅ (Rᵇ f_* ℤ)_{[z]} → Hᵇ(f⁻¹[z]; ℤ) ≅ Hᵇ_sing(f⁻¹[z]; ℤ) → Hᵇ_sing(T⁴; ℤ)`

is the restriction stalk isomorphism (`Lib/Topology/Sheaves/OpenRestrictionStalk.lean`), the
stalk-to-fibre map (an isomorphism, `Center/Native/RegularStalk.lean`), the sheaf–singular
comparison on the locally contractible fibre, and the pullback along the fibre map
`fibreAt ℓ z : T⁴ ≃ₜ f⁻¹[z]` (`Center/Native/RegularFibre.lean`).  These are the `stalkMap`s of
`Lib`'s `PrincipalCoverLocalSystem.StalkComparisonData` for the principal cover `ℍ° → B°`
(`regularMkOpen`); each is an isomorphism (`stalkMap_isIso`), and they are equivariant for the
deck action (`stalkMap_smul`: the fibre maps at `z` and `g • z` differ by `torusAction g`,
`fibreAt_smul`).  The remaining field, local constancy along sections, is
`Center/Native/RegularLocalConstancy.lean`.

Everything in this module is proved.
-/

open UpperHalfPlane Topology Set
open CategoryTheory TopologicalSpace
open CategoryTheory.Sheaf.Leray
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre
open TopCat.Sheaf.OpenRestriction
open scoped ContinuousMap

noncomputable section

attribute [local instance] HasDerivedCategory.standard

namespace Center.Native

/-! ## The regular open of the compactified base and the principal cover over it -/

/-- The regular open `B° ⊆ S² = ℍ/Γ ∪ {cusp}`. -/
def regularOpen : Opens CompactBaseCat :=
  ⟨(↑) '' regularBase, OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_regularBase⟩

theorem mem_regularOpen_iff {y : CompactBase} :
    y ∈ regularOpen ↔ ∃ z ∈ regularLocus, ((baseMk z : BaseOrbifold) : CompactBase) = y := by
  constructor
  · rintro ⟨b, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨baseMk z, ⟨z, hz, rfl⟩, rfl⟩

/-- The quotient map `ℍ° → B°`, with `B°` inside the compactified base. -/
def regularMkOpen (z : regularLocus) : regularOpen :=
  ⟨((baseMk z.1 : BaseOrbifold) : CompactBase), ⟨baseMk z.1, ⟨z.1, z.2, rfl⟩, rfl⟩⟩

@[simp] theorem regularMkOpen_val (z : regularLocus) :
    (regularMkOpen z : CompactBase) = ((baseMk z.1 : BaseOrbifold) : CompactBase) := rfl

/-- `B° ⊆ ℍ/Γ` and `B° ⊆ S²` are the same space. -/
def regularBaseHomeo : regularBase ≃ₜ regularOpen :=
  (OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage regularBase).trans
    (Homeomorph.setCongr rfl)

theorem regularMkOpen_eq : regularMkOpen = regularBaseHomeo ∘ regularMk := by
  funext z
  rfl

/-- `ℍ° → B° ⊆ S²` is a quotient covering map with group `Γ`. -/
theorem isQuotientCoveringMap_regularMkOpen : IsQuotientCoveringMap regularMkOpen Γ := by
  rw [regularMkOpen_eq]
  exact isQuotientCoveringMap_regularMk.homeomorph_comp regularBaseHomeo

theorem regularMkOpen_smul (g : Γ) (z : regularLocus) : regularMkOpen (g • z) = regularMkOpen z :=
  isQuotientCoveringMap_regularMkOpen.map_smul g

/-! ## The sheaf and the coefficient module -/

variable (ℓ : ℤ) (n : ℕ)

/-- The projection `f : X_ℓ → S²`. -/
abbrev projHom : toricCuspCap.GluedCat ℓ ⟶ CompactBaseCat := toricCuspCap.projectionHom ℓ

/-- The higher direct image `R^{n+1} f_* ℤ` on `S²`. -/
abbrev DirectImage : AbelianSheaf CompactBaseCat :=
  higherDirectImageSheaf (projHom ℓ) (toricCuspCap.Coefficients ℓ) (n + 1)

/-- The higher direct image restricted to the regular open `B°`. -/
abbrev RegularSheaf : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of regularOpen) :=
  (restriction regularOpen).obj (DirectImage ℓ n)

/-- The fibre of `f` over a point of the compactified base. -/
abbrev FibreOver (y : CompactBase) : Type := Fibre (projHom ℓ) y

/-- The fibre over a regular point is strongly locally contractible (it is `T⁴`). -/
theorem fibreOver_stronglyLocallyContractible (y : regularOpen) :
    StronglyLocallyContractibleSpace (FibreOver ℓ y.1) := by
  obtain ⟨z, hz, hy⟩ := mem_regularOpen_iff.mp y.2
  obtain ⟨U, hU, hzU⟩ := exists_isFreeOpen_mem hz
  have e : Torus 4 ≃ₜ FibreOver ℓ y.1 := by
    rw [← hy]
    exact regularFibreHomeo ℓ hU ⟨z, hzU⟩
  exact e.symm.isOpenEmbedding.stronglyLocallyContractibleSpace

theorem fibreOver_locallyContractible (y : regularOpen) :
    LocallyContractibleSpace (FibreOver ℓ y.1) :=
  letI := fibreOver_stronglyLocallyContractible ℓ y
  StronglyLocallyContractibleSpace.locallyContractible

/-- The fibre map `fibreAt ℓ z : T⁴ → f⁻¹[z]` as a continuous map into the literal fibre. -/
def fibreAtMap (z : ℍ) : C(Torus 4, FibreOver ℓ ((baseMk z : BaseOrbifold) : CompactBase)) :=
  ⟨fun x => ⟨fibreAt ℓ z x, toricProjection_fibreAt ℓ z x⟩,
    (continuous_fibreAt ℓ z).subtype_mk _⟩

@[simp] theorem fibreAtMap_apply_val (z : ℍ) (x : Torus 4) :
    ((fibreAtMap ℓ z x : FibreOver ℓ _) : ToricClosed ℓ) = fibreAt ℓ z x := rfl

/-! ## The stalk maps -/

/-- The stalk comparison at a regular point `y`, through a continuous map `φ : T⁴ → f⁻¹ y`:
restriction stalk, stalk-to-fibre, sheaf–singular comparison, pullback along `φ`. -/
def stalkMapAt (y : regularOpen) (φ : C(Torus 4, FibreOver ℓ y.1)) :
    (RegularSheaf ℓ n).presheaf.stalk y ⟶ AddCommGrpCat.of (TorusCohomology (n + 1)) :=
  (stalkIso regularOpen (DirectImage ℓ n) y).inv ≫
    canonicalStalkToFibrePositive (projHom ℓ) y.1 IntCoeff (toricCuspCap.Resolution ℓ) n ≫
    (TopCat.SingularCochainSheaf.constantSheafCohomologyIsoSingular (TopCat.of (FibreOver ℓ y.1))
      IntCoeff (fibreOver_locallyContractible ℓ y) n).hom ≫
    HomologicalComplex.homologyMap (AlgebraicTopology.SingularCochains.pullback IntCoeff φ) (n + 1)

/-- The stalk map of the comparison data at `z ∈ ℍ°`: through the fibre map at `z`. -/
def stalkMap (z : regularLocus) :
    (RegularSheaf ℓ n).presheaf.stalk (regularMkOpen z) ⟶ AddCommGrpCat.of (TorusCohomology (n + 1)) :=
  stalkMapAt ℓ n (regularMkOpen z) (fibreAtMap ℓ z.1)

/-- Precomposing the fibre map with a torus map is postcomposing the stalk map with the pullback. -/
theorem stalkMapAt_comp (y : regularOpen) (φ : C(Torus 4, FibreOver ℓ y.1)) (τ : C(Torus 4, Torus 4)) :
    stalkMapAt ℓ n y (φ.comp τ) =
      stalkMapAt ℓ n y φ ≫
        HomologicalComplex.homologyMap (AlgebraicTopology.SingularCochains.pullback IntCoeff τ) (n + 1) := by
  unfold stalkMapAt
  rw [AlgebraicTopology.SingularCochains.pullback_comp, HomologicalComplex.homologyMap_comp]
  rfl

/-- The pullback along a homeomorphism `T⁴ ≃ₜ f⁻¹ y` is an isomorphism on singular cohomology. -/
theorem pullback_isIso_of_homeomorph (y : regularOpen) (e : Torus 4 ≃ₜ FibreOver ℓ y.1) :
    IsIso (HomologicalComplex.homologyMap
      (AlgebraicTopology.SingularCochains.pullback IntCoeff (e : C(Torus 4, FibreOver ℓ y.1))) (n + 1)) := by
  change IsIso (AlgebraicTopology.SingularCochains.homotopyEquivCohomologyIso IntCoeff
    e.toHomotopyEquiv (n + 1)).hom
  infer_instance

/-- At a regular point the stalk map through a homeomorphism onto the fibre is an isomorphism. -/
theorem stalkMapAt_isIso {z : ℍ} (hz : z ∈ regularLocus)
    (y : regularOpen) (hy : y.1 = ((baseMk z : BaseOrbifold) : CompactBase))
    (e : Torus 4 ≃ₜ FibreOver ℓ y.1) :
    IsIso (stalkMapAt ℓ n y (e : C(Torus 4, FibreOver ℓ y.1))) := by
  unfold stalkMapAt
  have h1 : IsIso (canonicalStalkToFibrePositive (projHom ℓ) y.1 IntCoeff
      (toricCuspCap.Resolution ℓ) n) := by
    obtain ⟨y, hy'⟩ := y
    simp only at hy
    subst hy
    exact regularStalkToFibre_isIso ℓ hz n
  have h2 := pullback_isIso_of_homeomorph ℓ n y e
  refine @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance ?_
  refine @IsIso.comp_isIso _ _ _ _ _ _ _ h1 ?_
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance h2

/-- The fibre over a regular point `[u]` as the literal fibre of `f`, homeomorphic to `T⁴`. -/
def fibreOverHomeo {U : Set ℍ} (hU : IsFreeOpen U) (u : U) :
    Torus 4 ≃ₜ FibreOver ℓ ((baseMk u.1 : BaseOrbifold) : CompactBase) :=
  (regularFibreHomeo ℓ hU u).trans (Homeomorph.setCongr (Set.ext fun _ => Iff.rfl))

/-- The fibre map at a regular point is the homeomorphism `fibreOverHomeo`. -/
theorem fibreAtMap_eq_fibreOverHomeo {U : Set ℍ} (hU : IsFreeOpen U) (u : U) :
    fibreAtMap ℓ u.1 = ((fibreOverHomeo ℓ hU u : Torus 4 ≃ₜ _) : C(Torus 4, _)) := by
  ext x
  rw [fibreAtMap_apply_val]
  exact (regularFibreHomeo_apply_val' ℓ hU u x).symm

/-- **Every stalk map is an isomorphism.** -/
theorem stalkMap_isIso (z : regularLocus) : IsIso (stalkMap ℓ n z) := by
  obtain ⟨U, hU, hzU⟩ := exists_isFreeOpen_mem z.2
  have h : fibreAtMap ℓ z.1 = ((fibreOverHomeo ℓ hU ⟨z.1, hzU⟩ : Torus 4 ≃ₜ _) : C(Torus 4, _)) :=
    fibreAtMap_eq_fibreOverHomeo ℓ hU ⟨z.1, hzU⟩
  unfold stalkMap
  rw [h]
  exact stalkMapAt_isIso ℓ n z.2 (regularMkOpen z) rfl _

/-! ## Equivariance -/

/-- The fibre map at `g • z` is the fibre map at `z` after `torusAction g⁻¹`, as maps to `X_ℓ`. -/
theorem fibreAtMap_smul_val (g : Γ) (z : ℍ) (x : Torus 4) :
    ((fibreAtMap ℓ (g • z) x : FibreOver ℓ _) : ToricClosed ℓ) =
      ((fibreAtMap ℓ z (paperData.torusAction g⁻¹ x) : FibreOver ℓ _) : ToricClosed ℓ) := by
  simp only [fibreAtMap_apply_val]
  conv_lhs => rw [show x = paperData.torusAction g (paperData.torusAction g⁻¹ x) by
    rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]]
  exact fibreAt_smul ℓ g z (paperData.torusAction g⁻¹ x)

/-- Equivariance of the stalk maps on germs: for two equal regular points and fibre maps
differing by `torusAction g⁻¹`, the stalk maps differ by the action of `g`. -/
theorem stalkMapAt_germ_smul {y y' : regularOpen} (h : y' = y) (g : Γ)
    (φ : C(Torus 4, FibreOver ℓ y.1)) (φ' : C(Torus 4, FibreOver ℓ y'.1))
    (hφ : ∀ x, ((φ' x : FibreOver ℓ y'.1) : ToricClosed ℓ) =
      ((φ (paperData.torusAction g⁻¹ x) : FibreOver ℓ y.1) : ToricClosed ℓ))
    (U : Opens regularOpen) (hy : y ∈ U) (hy' : y' ∈ U)
    (s : (RegularSheaf ℓ n).obj.obj (Opposite.op U)) :
    stalkMapAt ℓ n y' φ' ((RegularSheaf ℓ n).presheaf.germ U y' hy' s) =
      g • stalkMapAt ℓ n y φ ((RegularSheaf ℓ n).presheaf.germ U y hy s) := by
  subst h
  have hφ' : φ' = φ.comp (torusActionMap g⁻¹) := by
    ext x
    exact hφ x
  rw [hφ', stalkMapAt_comp]
  rfl

/-- **The stalk maps are deck-equivariant** (the field `section_equivariant` of the comparison
data). -/
theorem stalkMap_smul (U : Opens regularOpen) (s : (RegularSheaf ℓ n).obj.obj (Opposite.op U))
    (g : Γ) (e : PrincipalCoverLocalSystem.LiftedOpen regularMkOpen U) :
    stalkMap ℓ n (g • e.1)
        ((RegularSheaf ℓ n).presheaf.germ U (regularMkOpen (g • e.1))
          (by simpa only [isQuotientCoveringMap_regularMkOpen.map_smul] using e.2) s) =
      g • stalkMap ℓ n e.1 ((RegularSheaf ℓ n).presheaf.germ U (regularMkOpen e.1) e.2 s) :=
  stalkMapAt_germ_smul ℓ n (regularMkOpen_smul g e.1) g (fibreAtMap ℓ e.1.1)
    (fibreAtMap ℓ (g • e.1).1) (fun x => fibreAtMap_smul_val ℓ g e.1.1 x) U e.2 _ s

end Center.Native

end
