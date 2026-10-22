/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularCochains.IntegralRing.CoefficientComparison
import Lib.AlgebraicTopology.SingularCochains.CoverTransfer
import Lib.Topology.Sheaves.OpenRestriction.StalkUnit
import Lib.Topology.Sheaves.FiniteComplementExtension
import Lib.Topology.Sheaves.Cohomology.AcyclicResolutionH1
import Center.Native.TorusInvariants
import Center.Native.FinitePointCharts

/-!
# The character section of `R³f_*ℤ` at zero framing

Over the regular base `B° ⊆ S² = ℍ/Γ ∪ {cusp}` the higher direct image `F = R³f_*ℤ` of the
projection of the zero member is the regular local system, whose global sections are `ℤ`
(`regularSectionsEquivInt`); under the comparison with the invariant fibre cohomology the
generator is the class `γ ⌣ u ⌣ w ∈ H³(T⁴; ℤ)^Γ`. The **regular section** `s` is the inverse
image of `1`; it has infinite order (`regularSection_infiniteOrder`), and `regularFibreClass`
is its fibre class `g ∈ H³(T⁴; ℤ)`.

The complement of `B°` consists of the cusp and the two finite singular values, the images of
the elliptic fixed points `p₁ = t₁ i`, `p₂ = i` of `Γ` (`exceptionalValues`,
`regularOpen_complement`): a point of `ℍ` has nontrivial stabiliser exactly when it is a
`Γ`-translate of `p₁` or `p₂` (`notMem_regularLocus_iff`, from proper discontinuity and the
conjugacy of finite-order elements into the cyclic factors), and the two images are distinct
because their stabilisers have orders `3` and `4` (`baseMk_point_ne`).

At a finite singular value `z_i` the local data (`FiniteComparison i`) are the identification
`α_i` of the stalk `F_{z_i}` with `H³(S_i; ℤ)`, `S_i = T⁴/C_{m_i}` the native principal quotient,
the identification `β_i` of the nearby germs with the `C_{m_i}`-invariant classes of `H³(T⁴; ℤ)`,
the square `ι_i β_i u_{z_i} = π_i^* α_i`, the germ equation `ι_i β_i s̄ = g`, and the invariance of
`g` under `C_{m_i}`. The transfer of `g` along `π_i` then lifts `m_i s̄_{z_i}` to the stalk
(`finiteLift_three`, `finiteLift_four`): `π_i^* tr(g) = m_i g` since `g` is invariant. With a lift
of a positive multiple `m₀ s̄` at the cusp (`CuspLift`), the extension across finitely many points
gives a nonzero global section restricting to `12 m₀ s` (`exists_globalSection_of_localLifts`),
and through `E₂^{0,3} ≅ H⁰(B, R³f_*ℤ) ≅ Γ(B, F)` the literal page term `E₂^{0,3}` of the
zero member is nontrivial (`pageTwo_zeroThree_nontrivial_of_globalSection`).
-/

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TopologicalSpace Opposite
open TopCat.Sheaf.OpenRestriction
open SingularIntegralCohomology
open scoped BigOperators UpperHalfPlane

attribute [local instance] HasDerivedCategory.standard Classical.propDecidable

namespace Center.Native

namespace CharacterSection

/-! ## The regular section and its fibre class -/

/-- The regular section: the inverse image of `1` under the rank-one coordinate on the sections
of `R³f_*ℤ` over the regular base. -/
def regularSection : RegularSections 0 2 := (regularSectionsEquivInt 0 2).symm 1

/-- The regular section has infinite order. -/
theorem regularSection_infiniteOrder (n : ℕ) (hn : 0 < n) : n • regularSection ≠ 0 := by
  intro h
  have h' := congrArg (regularSectionsEquivInt 0 2) h
  rw [map_nsmul, map_zero, regularSection, AddEquiv.apply_symm_apply, nsmul_eq_mul, mul_one] at h'
  omega

/-- Under the comparison with the invariant fibre cohomology, the regular section is the
generator `γ ⌣ u ⌣ w` of `H³(T⁴; ℤ)^Γ`. -/
theorem regularSection_invariantCoordinate :
    regularSectionsEquivInvariants 0 2 regularSection = torusInvariantsThreeEquivInt.symm 1 :=
  (regularSectionsEquivInvariants 0 2).apply_symm_apply (torusInvariantsThreeEquivInt.symm 1)

/-- The regular section as a section of `R³f_*ℤ` over the regular open of the base. -/
def regularSectionOnOpen : (DirectImage 0 2).presheaf.obj (op regularOpen) :=
  (DirectImage 0 2).presheaf.map
    (eqToHom (Opens.isOpenEmbedding_obj_top regularOpen).symm).op regularSection

/-- The regular section as a global section of `j_*j^*(R³f_*ℤ)`, `j : B° → S²`. -/
def nearbySection : ((nearbyExtension regularOpen).obj (DirectImage 0 2)).presheaf.obj (op ⊤) :=
  (nearbyExtensionObjIso regularOpen (DirectImage 0 2) ⊤).inv
    ((DirectImage 0 2).presheaf.map (homOfLE inf_le_right).op regularSectionOnOpen)

/-- The germ `s̄_z` of the regular section at a point `z` of the base, as a nearby germ. -/
def nearbyGerm (z : CompactBase) : nearbySectionsStalk regularOpen (DirectImage 0 2) z :=
  ((nearbyExtension regularOpen).obj (DirectImage 0 2)).presheaf.germ ⊤ z (by trivial)
    nearbySection

/-- The fibre class `g = γ ⌣ u ⌣ w ∈ H³(T⁴; ℤ)` of the regular section. -/
def regularFibreClass : Coh (TopCat.of (Torus 4)) 3 :=
  coefficientNormalization (TopCat.of (Torus 4)) 3
    (regularSectionsEquivInvariants 0 2 regularSection).val

/-! ## The exceptional values -/

/-- The image in the compactified base of the elliptic fixed point `pᵢ`. -/
def finiteValue (i : Fin 2) : CompactBase :=
  (baseMk (FinitePoint.Charts.point i) : BaseOrbifold)

/-- The cusp and the two finite singular values. -/
def exceptionalValues : Finset CompactBase := {cuspPoint, finiteValue 0, finiteValue 1}

/-- The stabiliser of `pᵢ` in `Γ` has order `mᵢ`. -/
theorem card_stabilizer_point (i : Fin 2) :
    Nat.card (MulAction.stabilizer Γ (FinitePoint.Charts.point i)) = FinitePoint.order i := by
  rw [← Nat.card_congr (FinitePoint.Charts.stabilizerEquiv i).toEquiv,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- The two elliptic fixed points are not in the same `Γ`-orbit: their stabilisers have orders
`3` and `4`. -/
theorem baseMk_point_ne :
    baseMk (FinitePoint.Charts.point 0) ≠ baseMk (FinitePoint.Charts.point 1) := by
  intro h
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (Quotient.exact h)
  have h0 := card_stabilizer_point 0
  have e := Subgroup.equivMapOfInjective (MulAction.stabilizer Γ (FinitePoint.Charts.point 1))
    (MulAut.conj g).toMonoidHom (MulAut.conj g).injective
  rw [← hg, MulAction.stabilizer_smul_eq_stabilizer_map_conj, ← Nat.card_congr e.toEquiv,
    card_stabilizer_point 1] at h0
  simp [FinitePoint.order] at h0

/-- A `Γ`-translate of an elliptic fixed point has nontrivial stabiliser. -/
theorem smul_point_notMem_regularLocus (i : Fin 2) (g : Γ) :
    g • FinitePoint.Charts.point i ∉ regularLocus := by
  intro hreg
  have h := (mem_regularLocus_iff.mp hreg) (g * FinitePoint.Charts.gen i * g⁻¹) (by
    rw [mul_smul, mul_smul, inv_smul_smul, FinitePoint.Charts.gen_smul_point])
  exact FinitePoint.Charts.gen_pow_ne_one i 1 one_pos
    (by fin_cases i <;> simp [FinitePoint.order]) (by rw [pow_one]; exact conj_eq_one_iff.mp h)

/-- A point of `ℍ` with nontrivial stabiliser is a `Γ`-translate of an elliptic fixed point: the
stabilising element has finite order, hence is conjugate to a nontrivial power of `a₁` or `a₂`,
whose only fixed point is `p₁` resp. `p₂`. -/
theorem exists_eq_smul_point_of_notMem_regularLocus {z : ℍ} (hz : z ∉ regularLocus) :
    ∃ (i : Fin 2) (u : Γ), z = u • FinitePoint.Charts.point i := by
  rw [mem_regularLocus_iff] at hz
  obtain ⟨g, hgz, hg⟩ : ∃ g : Γ, g • z = z ∧ g ≠ 1 := by
    by_contra hcon
    exact hz fun g hgz => by_contra fun hg => hcon ⟨g, hgz, hg⟩
  obtain ⟨u, hu⟩ :=
    baseFixedPointConjugate_of_properlyDiscontinuous inferInstance g hg ⟨z, hgz⟩
  rcases hu with ⟨k, hk0, hk, rfl⟩ | ⟨k, hk0, hk, rfl⟩
  · refine ⟨0, u, ?_⟩
    have hfix : a₁ ^ k • (u⁻¹ • z) = u⁻¹ • z := by
      have := congrArg (fun w : ℍ => u⁻¹ • w) hgz
      simpa only [mul_smul, inv_smul_smul] using this
    have hfix' : FinitePoint.Charts.gen 0 ^ k • (u⁻¹ • z) = u⁻¹ • z := by
      simpa [FinitePoint.Charts.gen] using hfix
    exact inv_smul_eq_iff.mp (FinitePoint.Charts.gen_pow_smul_eq_self 0 k hk0
      (by simpa [FinitePoint.order] using hk) hfix')
  · refine ⟨1, u, ?_⟩
    have hfix : a₂ ^ k • (u⁻¹ • z) = u⁻¹ • z := by
      have := congrArg (fun w : ℍ => u⁻¹ • w) hgz
      simpa only [mul_smul, inv_smul_smul] using this
    have hfix' : FinitePoint.Charts.gen 1 ^ k • (u⁻¹ • z) = u⁻¹ • z := by
      simpa [FinitePoint.Charts.gen] using hfix
    exact inv_smul_eq_iff.mp (FinitePoint.Charts.gen_pow_smul_eq_self 1 k hk0
      (by simpa [FinitePoint.order] using hk) hfix')

/-- A point of `ℍ` is singular exactly when its image in `ℍ/Γ` is the image of an elliptic
fixed point. -/
theorem notMem_regularLocus_iff (z : ℍ) :
    z ∉ regularLocus ↔ ∃ i : Fin 2, baseMk z = baseMk (FinitePoint.Charts.point i) := by
  constructor
  · intro hz
    obtain ⟨i, u, rfl⟩ := exists_eq_smul_point_of_notMem_regularLocus hz
    exact ⟨i, baseMk_smul u _⟩
  · rintro ⟨i, h⟩
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (Quotient.exact h)
    rw [← hg]
    exact smul_point_notMem_regularLocus i g

/-- A point of `ℍ/Γ ⊆ S²` lies in the regular open exactly when it is the image of a regular
point of `ℍ`. -/
theorem coe_baseMk_mem_regularOpen_iff (z : ℍ) :
    ((baseMk z : BaseOrbifold) : CompactBase) ∈ regularOpen ↔ z ∈ regularLocus := by
  rw [mem_regularOpen_iff]
  constructor
  · rintro ⟨z', hz', h⟩
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (Quotient.exact (OnePoint.coe_injective h))
    rw [← inv_smul_smul g z, hg]
    exact smul_mem_regularLocus hz' g⁻¹
  · intro hz
    exact ⟨z, hz, rfl⟩

/-- The cusp and the two finite singular values are pairwise distinct. -/
theorem exceptionalValues_distinct :
    cuspPoint ≠ finiteValue 0 ∧ cuspPoint ≠ finiteValue 1 ∧ finiteValue 0 ≠ finiteValue 1 :=
  ⟨OnePoint.infty_ne_coe _, OnePoint.infty_ne_coe _,
    fun h => baseMk_point_ne (OnePoint.coe_injective h)⟩

/-- The regular open is the complement of the exceptional values. -/
theorem regularOpen_complement :
    (regularOpen : Set CompactBase) = (exceptionalValues : Set CompactBase)ᶜ := by
  ext y
  simp only [exceptionalValues, Finset.coe_insert, Finset.coe_singleton, Set.mem_compl_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  induction y using OnePoint.rec with
  | infty =>
    exact iff_of_false (fun h => by
        obtain ⟨z, -, hz⟩ := mem_regularOpen_iff.mp h
        exact OnePoint.coe_ne_infty _ hz)
      (fun h => h.1 rfl)
  | coe b =>
    obtain ⟨z, rfl⟩ := baseMk_surjective b
    rw [SetLike.mem_coe, coe_baseMk_mem_regularOpen_iff]
    constructor
    · intro hz
      refine ⟨OnePoint.coe_ne_infty _, ?_, ?_⟩
      · intro h
        exact (notMem_regularLocus_iff z).mpr ⟨0, OnePoint.coe_injective h⟩ hz
      · intro h
        exact (notMem_regularLocus_iff z).mpr ⟨1, OnePoint.coe_injective h⟩ hz
    · rintro ⟨-, h0, h1⟩
      by_contra hz
      obtain ⟨i, hi⟩ := (notMem_regularLocus_iff z).mp hz
      fin_cases i
      · exact h0 (congrArg (fun b : BaseOrbifold => (b : CompactBase)) hi)
      · exact h1 (congrArg (fun b : BaseOrbifold => (b : CompactBase)) hi)

/-! ## The finite-point comparisons -/

/-- The classes of `H³(T⁴; ℤ)` invariant under the cyclic group `C_{mᵢ}` of the native principal
quotient `πᵢ : T⁴ → Sᵢ`. -/
def finiteInvariantClasses (i : Fin 2) : AddSubgroup (Coh (TopCat.of (Torus 4)) 3) :=
  ⨅ c : Multiplicative (ZMod (FinitePoint.order i)),
    ((SingularIntegralCohomology.pullback
      (TopCat.ofHom ⟨fun x : Torus 4 => c • x, continuous_const_smul c⟩) 3 -
        LinearMap.id).toAddMonoidHom).ker

/-- The local comparison data at the finite singular value `zᵢ`: `αᵢ : F_{zᵢ} ≅ H³(Sᵢ; ℤ)`,
`βᵢ` from the nearby germs to the `C_{mᵢ}`-invariant classes, the square `ιᵢ βᵢ u_{zᵢ} = πᵢ^* αᵢ`
for the restriction unit `u_{zᵢ}`, the germ equation `ιᵢ βᵢ s̄_{zᵢ} = g`, and the invariance of
`g` under `C_{mᵢ}`. -/
structure FiniteComparison (i : Fin 2) where
  alpha : (DirectImage 0 2).presheaf.stalk (finiteValue i) ≃+
    Coh (TopCat.of (FinitePoint.Space i)) 3
  beta : nearbySectionsStalk regularOpen (DirectImage 0 2) (finiteValue i) ≃+
    finiteInvariantClasses i
  square : ∀ a : (DirectImage 0 2).presheaf.stalk (finiteValue i),
    (beta (nearbyStalkUnit regularOpen (DirectImage 0 2) (finiteValue i) a)).val =
      SingularIntegralCohomology.pullback (TopCat.ofHom (FinitePoint.orbitMap i)) 3 (alpha a)
  section_eq : (beta (nearbyGerm (finiteValue i))).val = regularFibreClass
  action_invariant : ∀ c : Multiplicative (ZMod (FinitePoint.order i)),
    SingularIntegralCohomology.pullback
      (TopCat.ofHom ⟨fun x : Torus 4 => c • x, continuous_const_smul c⟩) 3
        regularFibreClass = regularFibreClass

/-- The lift `aᵢ = αᵢ⁻¹(trᵢ(g))` of the stalk at `zᵢ`: the inverse image under `αᵢ` of the transfer
of the fibre class along `πᵢ`. -/
def finiteLift (i : Fin 2) (F : FiniteComparison i) :
    (DirectImage 0 2).presheaf.stalk (finiteValue i) :=
  F.alpha.symm (SingularCohomologyCoverTransfer.cohomologyTransfer
    (TopCat.ofHom (FinitePoint.orbitMap i)) (FinitePoint.order i) (FinitePoint.order_pos i)
    (FinitePoint.orbitMap_cover i).isCoveringMap (FinitePoint.orbitMap_degree i) 3
    regularFibreClass)

/-- `πᵢ^* trᵢ(g) = mᵢ g`: the fibre class is invariant under `C_{mᵢ}`. -/
theorem pullback_transfer_regularFibreClass (i : Fin 2) (F : FiniteComparison i) :
    SingularIntegralCohomology.pullback (TopCat.ofHom (FinitePoint.orbitMap i)) 3
      (SingularCohomologyCoverTransfer.cohomologyTransfer
        (TopCat.ofHom (FinitePoint.orbitMap i)) (FinitePoint.order i) (FinitePoint.order_pos i)
        (FinitePoint.orbitMap_cover i).isCoveringMap (FinitePoint.orbitMap_degree i) 3
        regularFibreClass) = FinitePoint.order i • regularFibreClass :=
  SingularCohomologyCoverTransfer.pullback_transfer_of_invariant
    (TopCat.ofHom (FinitePoint.orbitMap i)) (FinitePoint.order i) (FinitePoint.order_pos i)
    (FinitePoint.orbitMap_cover i).isCoveringMap (FinitePoint.orbitMap_degree i) 3
    (Multiplicative (ZMod (FinitePoint.order i))) (FinitePoint.orbitMap_cover i)
    (by rw [Fintype.card_multiplicative, ZMod.card]) regularFibreClass F.action_invariant

/-- The unit carries the lift at `zᵢ` to `mᵢ` times the germ of the regular section: through the
injective comparison `ιᵢ βᵢ`, both sides are `πᵢ^* trᵢ(g) = mᵢ g`. -/
theorem nearbyStalkUnit_finiteLift (i : Fin 2) (F : FiniteComparison i) :
    nearbyStalkUnit regularOpen (DirectImage 0 2) (finiteValue i) (finiteLift i F) =
      FinitePoint.order i • nearbyGerm (finiteValue i) := by
  apply F.beta.injective
  apply Subtype.ext
  rw [F.square, map_nsmul, AddSubgroup.coe_nsmul, F.section_eq, finiteLift,
    AddEquiv.apply_symm_apply, pullback_transfer_regularFibreClass i F]

/-- The lift at the order-three point: `u_{z₁}(a₁) = 3 s̄_{z₁}`. -/
theorem finiteLift_three (F : FiniteComparison 0) :
    nearbyStalkUnit regularOpen (DirectImage 0 2) (finiteValue 0) (finiteLift 0 F) =
      3 • nearbyGerm (finiteValue 0) :=
  nearbyStalkUnit_finiteLift 0 F

/-- The lift at the order-four point: `u_{z₂}(a₂) = 4 s̄_{z₂}`. -/
theorem finiteLift_four (F : FiniteComparison 1) :
    nearbyStalkUnit regularOpen (DirectImage 0 2) (finiteValue 1) (finiteLift 1 F) =
      4 • nearbyGerm (finiteValue 1) :=
  nearbyStalkUnit_finiteLift 1 F

/-! ## The cusp lift and the global section -/

/-- The cusp lift: a positive multiple `m₀ s̄_{z₀}` of the germ of the regular section at the cusp
lifts along the unit to the stalk `F_{z₀}`. -/
def CuspLift : Prop :=
  ∃ m₀ : ℕ, 0 < m₀ ∧ ∃ a₀ : (DirectImage 0 2).presheaf.stalk cuspPoint,
    nearbyStalkUnit regularOpen (DirectImage 0 2) cuspPoint a₀ = m₀ • nearbyGerm cuspPoint

/-- With the two finite comparisons and a cusp lift of `m₀ s̄_{z₀}`, the multiple `12 m₀ s` of the
regular section is the restriction of a nonzero global section of `R³f_*ℤ`: the extension across
the three exceptional values with multipliers `m₀, 3, 4`. -/
theorem exists_globalSection_of_localLifts
    (F₃ : FiniteComparison 0) (F₄ : FiniteComparison 1)
    (m₀ : ℕ) (hm₀ : 0 < m₀) (a₀ : (DirectImage 0 2).presheaf.stalk cuspPoint)
    (ha₀ : nearbyStalkUnit regularOpen (DirectImage 0 2) cuspPoint a₀ =
      m₀ • nearbyGerm cuspPoint) :
    ∃ σ : (DirectImage 0 2).presheaf.obj (op ⊤),
      (DirectImage 0 2).presheaf.map (homOfLE le_top).op σ =
        (12 * m₀) • regularSectionOnOpen ∧ σ ≠ 0 := by
  obtain ⟨hc0, hc1, h01⟩ := exceptionalValues_distinct
  let m : CompactBase → ℕ := fun z =>
    if z = cuspPoint then m₀ else if z = finiteValue 0 then 3 else 4
  have hprod : ∏ z ∈ exceptionalValues, m z = 12 * m₀ := by
    rw [exceptionalValues, Finset.prod_insert (by simp [hc0, hc1]),
      Finset.prod_insert (by simp [h01]), Finset.prod_singleton]
    simp only [m, if_pos rfl, if_neg (Ne.symm hc0), if_neg (Ne.symm hc1), if_neg (Ne.symm h01),
      if_true]
    omega
  have hs : ∀ n : ℕ, 0 < n → n • regularSectionOnOpen ≠ 0 := by
    intro n hn h
    apply regularSection_infiniteOrder n hn
    have hinj : Function.Injective ((DirectImage 0 2).presheaf.map
        (eqToHom (Opens.isOpenEmbedding_obj_top regularOpen).symm).op) :=
      (ConcreteCategory.bijective_of_isIso _).1
    apply hinj
    refine (map_nsmul (ConcreteCategory.hom ((DirectImage 0 2).presheaf.map
      (eqToHom (Opens.isOpenEmbedding_obj_top regularOpen).symm).op)) n regularSection).trans ?_
    exact h.trans (map_zero _).symm
  have ht : (nearbyExtensionObjIso regularOpen (DirectImage 0 2) ⊤).hom nearbySection =
      (DirectImage 0 2).presheaf.map (homOfLE inf_le_right).op regularSectionOnOpen := by
    have h := ConcreteCategory.congr_hom
      (nearbyExtensionObjIso regularOpen (DirectImage 0 2) ⊤).inv_hom_id
      ((DirectImage 0 2).presheaf.map (homOfLE inf_le_right).op regularSectionOnOpen)
    simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at h
    exact h
  have hm : ∀ z ∈ exceptionalValues, 0 < m z := by
    intro z _
    simp only [m]
    split_ifs <;> omega
  have hlift : ∀ z ∈ exceptionalValues, ∃ a : (DirectImage 0 2).presheaf.stalk z,
      nearbyStalkUnit regularOpen (DirectImage 0 2) z a = m z •
        ((nearbyExtension regularOpen).obj (DirectImage 0 2)).presheaf.germ ⊤ z (by trivial)
          nearbySection := by
    intro z hz
    simp only [exceptionalValues, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨a₀, ?_⟩
      simp only [m, if_pos rfl]
      exact ha₀
    · refine ⟨finiteLift 0 F₃, ?_⟩
      simp only [m, if_neg (Ne.symm hc0)]
      exact finiteLift_three F₃
    · refine ⟨finiteLift 1 F₄, ?_⟩
      simp only [m, if_neg (Ne.symm hc1), if_neg (Ne.symm h01)]
      exact finiteLift_four F₄
  obtain ⟨-, σ, hσ, hne⟩ := TopCat.Sheaf.exists_nonzero_multiple_extension exceptionalValues
    regularOpen regularOpen_complement (DirectImage 0 2) regularSectionOnOpen hs nearbySection ht
    m hm hlift
  refine ⟨σ, ?_, hne⟩
  rw [hσ, hprod]

/-! ## The literal page term `E₂^{0,3}` and the global sections -/

/-- `E₂^{0,3}(0) ≅ H⁰(B, R³f_*ℤ) ≅ Γ(B, R³f_*ℤ)`: the literal page term of the zero member is
the group of global sections of `R³f_*ℤ`. -/
def _root_.Center.Native.pageTwo_zeroThree_equiv_globalSections :
    toricCuspCap.PageTwoTerm 0 0 3 ≃+ (DirectImage 0 2).presheaf.obj (op ⊤) :=
  (toricCuspCap.pageTwoTermEquivLeray 0 0 3).toAddEquiv.trans
    (TopCat.SheafH1.h0GlobalIso (DirectImage 0 2)).addCommGroupIsoToAddEquiv

/-- A nonzero global section of `R³f_*ℤ` makes the literal page term `E₂^{0,3}(0)` nontrivial. -/
theorem _root_.Center.Native.pageTwo_zeroThree_nontrivial_of_globalSection
    (σ : (DirectImage 0 2).presheaf.obj (op ⊤)) (hσ : σ ≠ 0) :
    Nontrivial (toricCuspCap.PageTwoTerm 0 0 3) :=
  ⟨⟨pageTwo_zeroThree_equiv_globalSections.symm σ, 0, fun h =>
    hσ (by simpa using congrArg pageTwo_zeroThree_equiv_globalSections h)⟩⟩

end CharacterSection

end Center.Native

end
