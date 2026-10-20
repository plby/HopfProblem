/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.CuspFibre.Stalk
import Center.Native.CuspFibre.Geometry
import Lib.Topology.Compactification.OnePoint.EndBasis
import Lib.Topology.Homotopy.CofinalRetraction

/-!
# The Clemens neighbourhoods of the native cusp

For every integer framing `ℓ`, the cusp sets `V_ε = {cusp} ∪ (deep end of depth `< ε`)` are
cofinal among the neighbourhoods of the cusp point (`endNeighbourhood_cofinal` on the restricted
base end), their complete preimages under the projection of `X_ℓ` are the tubes `{|t| < ε}` of
the toric cap and the point fibre is the central fibre `W`, by the literal cap inclusion
(`nativeTubeHomeo`, `projectionFibreHomeo`), and the cap carries the compatible Clemens
retraction (`nativeRetraction`).  Transporting the retractions through these identifications
(`cofinalRetractions_of_tubes`) gives compatible strong deformation retractions of the preimages
onto the point fibre whose homotopy inverses are the literal inclusions
(`nativeCompatibleFibreRetractions`); with the metrics and contractible bases of the fibre and
the tubes this is the cofinal criterion (`nativeCofinalRetractions`) and the hypotheses
`ClemensNeighbourhoods ℓ` of the stalk comparison (`clemensNeighbourhoods`).
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Center.Native.CuspFibre

open ToricCap
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre

/-! ### The restricted base end -/

/-- The cusp end of the base restricted to depth below `1/2`. -/
def restrictedEnd : C(AddCircle (1:ℝ) × Set.Ioo (0:ℝ) (1/2), BaseOrbifold) :=
  ⟨fun x => baseCuspEnd (1/2) (by norm_num) (x.1, ⟨x.2.1, x.2.2.1, x.2.2.2.trans (by norm_num)⟩), by
    show Continuous (baseCuspEnd (1/2) (by norm_num) ∘ fun x : AddCircle (1:ℝ) × Set.Ioo (0:ℝ) (1/2) =>
      ((x.1, ⟨x.2.1, x.2.2.1, x.2.2.2.trans (by norm_num)⟩) : Circle₁ × Collar))
    exact (continuous_baseCuspEnd _ _).comp (continuous_fst.prodMk
      ((continuous_subtype_val.comp continuous_snd).subtype_mk _))⟩

theorem restrictedEnd_apply (x : AddCircle (1:ℝ) × Set.Ioo (0:ℝ) (1/2)) :
    restrictedEnd x = baseCuspEnd (1/2) (by norm_num)
      (x.1, ⟨x.2.1, x.2.2.1, x.2.2.2.trans (by norm_num)⟩) := rfl

theorem restrictedEnd_isOpenEmbedding : IsOpenEmbedding restrictedEnd := by
  have hst : Set.Ioo (0:ℝ) (1/2) ⊆ Set.Ioo (0:ℝ) 1 := Set.Ioo_subset_Ioo_right (by norm_num)
  have hincl : IsOpenEmbedding (Set.inclusion hst) :=
    Topology.IsOpenEmbedding.inclusion hst (isOpen_Ioo.preimage continuous_subtype_val)
  have h : (restrictedEnd : AddCircle (1:ℝ) × Set.Ioo (0:ℝ) (1/2) → BaseOrbifold) =
      baseCuspEnd (1/2) (by norm_num) ∘ Prod.map id (Set.inclusion hst) := rfl
  rw [h]
  exact (baseCuspEnd_isOpenEmbedding (by norm_num) (horoballPreciselyInvariant le_rfl)).comp
    (IsOpenEmbedding.id.prodMap hincl)

theorem restrictedEnd_image_lt {ε : ℝ} (hε : ε ≤ 1/2) :
    restrictedEnd '' {x | x.2.1 < ε} = nativeEnd ε := by
  ext b
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(x.1, ⟨x.2.1, x.2.2.1, x.2.2.2.trans (by norm_num)⟩), hx, (restrictedEnd_apply x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    have hx' : (x.2 : ℝ) < ε := hx
    refine ⟨(x.1, ⟨x.2.1, x.2.2.1, hx'.trans_le hε⟩), hx', ?_⟩
    rw [restrictedEnd_apply]

theorem restrictedEnd_image_le {ε : ℝ} (hε : ε < 1/2) :
    restrictedEnd '' {x | x.2.1 ≤ ε} = nativeClosedEnd ε := by
  ext b
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(x.1, ⟨x.2.1, x.2.2.1, x.2.2.2.trans (by norm_num)⟩), hx, (restrictedEnd_apply x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    have hx' : (x.2 : ℝ) ≤ ε := hx
    refine ⟨(x.1, ⟨x.2.1, x.2.2.1, hx'.trans_lt hε⟩), hx', ?_⟩
    rw [restrictedEnd_apply]

theorem endNeighbourhood_restrictedEnd {ε : ℝ} (hε : ε ≤ 1/2) :
    _root_.Geometry.Toric.A2.endNeighbourhood restrictedEnd ε = nativeCuspSet ε := by
  rw [_root_.Geometry.Toric.A2.endNeighbourhood, restrictedEnd_image_lt hε]
  rfl

/-- The cusp sets of small depth are cofinal among the neighbourhoods of the cusp point, with
any prescribed bound on the depth. -/
theorem nativeCuspSet_cofinal (U : Opens CompactBaseCat) (hU : cuspPoint ∈ U) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < min (1/2) δ ∧ nativeCuspSet ε ⊆ U := by
  have hb := native_base_inputs
  have := hb.1
  have := hb.2.1
  obtain ⟨ε, hε, hεmin, -, hsub⟩ := _root_.Geometry.Toric.A2.endNeighbourhood_cofinal (1/2)
    (by norm_num) restrictedEnd restrictedEnd_isOpenEmbedding
    (fun ε hε hε' => by
      rw [restrictedEnd_image_lt (le_of_lt hε')]
      exact (hb.2.2.2.1 ε hε (le_of_lt hε')).1)
    (fun ε hε hε' => by
      rw [restrictedEnd_image_le hε']
      exact (hb.2.2.2.1 ε hε (le_of_lt hε')).2)
    U hU δ hδ
  refine ⟨ε, hε, hεmin, ?_⟩
  rw [← endNeighbourhood_restrictedEnd (le_of_lt (hεmin.trans_le (min_le_left _ _)))]
  exact hsub

/-! ### The compatible fibre retractions -/

/-- The depth clamped into `(0, 1/2)`. -/
def clampDepth (ε : ℝ) : ℝ := if 0 < ε ∧ ε < 1/2 then ε else 1/4

theorem clampDepth_mem (ε : ℝ) : 0 < clampDepth ε ∧ clampDepth ε < 1/2 := by
  unfold clampDepth
  split_ifs with h
  · exact h
  · norm_num

theorem clampDepth_eq {ε : ℝ} (h : 0 < ε ∧ ε < 1/2) : clampDepth ε = ε := by
  unfold clampDepth
  rw [if_pos h]

/-- The cusp open set of clamped depth. -/
def cuspOpen (ε : ℝ) : Opens CompactBaseCat := nativeCuspOpen (clampDepth ε) (clampDepth_mem ε)

theorem cuspOpen_eq {ε : ℝ} (h : 0 < ε ∧ ε < 1/2) : cuspOpen ε = nativeCuspOpen ε h := by
  unfold cuspOpen
  refine Opens.ext ?_
  show nativeCuspSet (clampDepth ε) = nativeCuspSet ε
  rw [clampDepth_eq h]

/-- The modulus of the height of the cap as a continuous function. -/
abbrev capModulus : C(Cap, ℝ) := ⟨fun x => ‖capHeight x‖, continuous_capHeight.norm⟩

theorem nativeRetraction_bound : nativeRetraction.bound < 1/2 :=
  letI := nativeModelHypotheses
  _root_.Geometry.Toric.A2.clemensRetraction_small

/-- The central fibre as the zero set of the modulus of the height. -/
def zeroSetHomeo : {z : Cap // capModulus z = 0} ≃ₜ W :=
  (Homeomorph.refl Cap).subtype fun z => by
    show ‖capHeight z‖ = 0 ↔ capHeight z = 0
    exact norm_eq_zero

/-- The homeomorphism of the tube of depth `ε` with the preimage of the cusp open set of
clamped depth. -/
def tubeHomeo (ℓ : ℤ) (ε : ℝ) (hε : 0 < ε) (hR : ε < nativeRetraction.bound) :
    {z : Cap // capModulus z < ε} ≃ₜ
      ((Opens.map (toricCuspCap.projectionHom ℓ)).obj (cuspOpen ε)) :=
  (nativeTubeHomeo ℓ ε ⟨hε, hR.trans nativeRetraction_bound⟩).trans
    (Homeomorph.setCongr (by rw [cuspOpen_eq ⟨hε, hR.trans nativeRetraction_bound⟩]))

theorem tubeHomeo_val (ℓ : ℤ) (ε : ℝ) (hε : 0 < ε) (hR : ε < nativeRetraction.bound)
    (z : {z : Cap // capModulus z < ε}) :
    (tubeHomeo ℓ ε hε hR z).1 = toricCuspCap.capInclusion ℓ z.1 := rfl

def nativeCompatibleFibreRetractions (ℓ : ℤ) : _root_.Geometry.Toric.A2.CompatibleFibreRetractions
  (_root_.Center.Native.toricCuspCap.projectionHom ℓ) _root_.Center.Native.cuspPoint :=
  _root_.Geometry.Toric.A2.cofinalRetractions_of_tubes (toricCuspCap.projectionHom ℓ) cuspPoint
    capModulus nativeRetraction
    (ContinuousMap.mk (toricCuspCap.capInclusion ℓ) (toricCuspCap.continuous_capInclusion ℓ))
    cuspOpen
    (fun ε hε hR => by
      rw [cuspOpen_eq ⟨hε, hR.trans nativeRetraction_bound⟩]
      exact Or.inl rfl)
    (fun U hU δ hδ => by
      obtain ⟨ε, hε, hεmin, hsub⟩ := nativeCuspSet_cofinal U hU (min δ nativeRetraction.bound)
        (lt_min hδ nativeRetraction.bound_pos)
      have h1 : ε < 1/2 := hεmin.trans_le (min_le_left _ _)
      have h2 : ε < min δ nativeRetraction.bound := hεmin.trans_le (min_le_right _ _)
      refine ⟨ε, hε, h2, ?_⟩
      rw [cuspOpen_eq ⟨hε, h1⟩]
      exact hsub)
    (zeroSetHomeo.trans (projectionFibreHomeo ℓ)) (fun z => rfl)
    (fun ε hε hR => tubeHomeo ℓ ε hε hR) (fun ε hε hR z => rfl)

theorem nativeCofinalRetractions (ℓ : ℤ) : _root_.Geometry.Toric.A2.CofinalRetractions
  (_root_.Center.Native.toricCuspCap.projectionHom ℓ) _root_.Center.Native.cuspPoint := by
  have hloc := native_local_topology
  have hW : ∀ (x : W) (U : Opens W), x ∈ U → ∃ V : Opens W, x ∈ V ∧ V ≤ U ∧ ContractibleSpace V := by
    have := nativeModelHypotheses
    exact _root_.Geometry.Toric.A2.contractible_basis_of_homeomorph nativeFibreEquiv
      _root_.Geometry.Toric.A2.fibre_contractible_basis
  refine _root_.Geometry.Toric.A2.CompatibleFibreRetractions.metricComparison _ _
    (nativeCompatibleFibreRetractions ℓ)
    ⟨(projectionFibreHomeo ℓ).symm.isEmbedding.metrizableSpace,
      _root_.Geometry.Toric.A2.locallyContractibleSpace_of_homeomorph (projectionFibreHomeo ℓ)
        hloc.2.1⟩
    (fun ε hε hR => ?_)
    (_root_.Geometry.Toric.A2.contractible_basis_of_homeomorph (projectionFibreHomeo ℓ) hW)
    (fun ε hε hR => ?_)
  · show MetrizableSpace ((Opens.map (toricCuspCap.projectionHom ℓ)).obj (cuspOpen ε)) ∧
      LocallyContractibleSpace ((Opens.map (toricCuspCap.projectionHom ℓ)).obj (cuspOpen ε))
    rw [cuspOpen_eq ⟨hε, hR.trans nativeRetraction_bound⟩]
    exact nativeTubeHomeo_local_topology ℓ ε _
  · show ∀ (x : (Opens.map (toricCuspCap.projectionHom ℓ)).obj (cuspOpen ε))
      (U : Opens ((Opens.map (toricCuspCap.projectionHom ℓ)).obj (cuspOpen ε))), x ∈ U →
      ∃ V : Opens ((Opens.map (toricCuspCap.projectionHom ℓ)).obj (cuspOpen ε)),
        x ∈ V ∧ V ≤ U ∧ ContractibleSpace V
    have := nativeModelHypotheses
    have htube : ∀ (x : _root_.Geometry.Toric.A2.TubeAt ε)
        (U : Opens (_root_.Geometry.Toric.A2.TubeAt ε)), x ∈ U →
        ∃ V : Opens (_root_.Geometry.Toric.A2.TubeAt ε), x ∈ V ∧ V ≤ U ∧ ContractibleSpace V :=
      _root_.Geometry.Toric.A2.tube_contractible_basis ε
    let e : _root_.Geometry.Toric.A2.TubeAt ε ≃ₜ {p : Cap // ‖capHeight p‖ < ε} :=
      nativeCapEquiv.subtype fun p => by rw [nativeCapEquiv_q]
    exact _root_.Geometry.Toric.A2.contractible_basis_of_homeomorph
      (e.trans (tubeHomeo ℓ ε hε hR)) htube

set_option linter.defProp false in
def clemensNeighbourhoods (ℓ : ℤ) : _root_.Center.Native.CuspFibre.ClemensNeighbourhoods ℓ where
  fibre_locallyContractible := (nativeCofinalRetractions ℓ).fibre_lc
  cofinal U hU := by
    obtain ⟨V, hVU, hpV, -, -, -, e, he⟩ := (nativeCofinalRetractions ℓ).cofinal U hU
    exact ⟨V, hVU, hpV, e, he⟩

theorem clemensNeighbourhoods_fibre (ℓ : ℤ) :
  LocallyContractibleSpace (CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre.Fibre
    (_root_.Center.Native.toricCuspCap.projectionHom ℓ) _root_.Center.Native.cuspPoint) :=
  (clemensNeighbourhoods ℓ).fibre_locallyContractible

end Center.Native.CuspFibre
