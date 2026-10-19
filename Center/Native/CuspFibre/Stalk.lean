/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.CuspFibre.Topology
import Center.Native.RegularStalk
import Center.Native.NoTransfer.LocallyContractible

/-!
# Cusp stalk evaluation from a cofinal family of retractions

If the literal cusp fibre is locally contractible and its inclusions into a cofinal family
of neighbourhood preimages are homotopy equivalences, the canonical positive-degree stalk
evaluation is an isomorphism. The homeomorphism with the cap's central fibre then identifies
the stalk with singular cohomology of that concrete space.
-/

noncomputable section

open CategoryTheory Topology TopologicalSpace
open scoped ContinuousMap
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre
open CategoryTheory.Sheaf.Leray.ConstantFibreEvaluationNormalization

attribute [local instance] HasDerivedCategory.standard

namespace Center.Native.CuspFibre

/-- Integral singular cohomology of the concrete central fibre. -/
abbrev Cohomology (b : ℕ) : Type :=
  (AlgebraicTopology.SingularCochains.complex W IntCoeff).homology b

/-- Geometric conditions on a cofinal family of cusp neighbourhoods: local contractibility
of the fibre and homotopy equivalences whose inverse maps are the actual inclusions. -/
structure ClemensNeighbourhoods (ℓ : ℤ) : Prop where
  fibre_locallyContractible : LocallyContractibleSpace
    (Fibre (toricCuspCap.projectionHom ℓ) cuspPoint)
  cofinal : ∀ (U : Opens CompactBaseCat), cuspPoint ∈ U →
    ∃ (V : Opens CompactBaseCat) (_ : V ≤ U) (hyV : cuspPoint ∈ V),
      ∃ e : ((Opens.map (toricCuspCap.projectionHom ℓ)).obj V) ≃ₕ
          Fibre (toricCuspCap.projectionHom ℓ) cuspPoint,
        e.symm.toFun =
          (induced (fibreInclusion (toricCuspCap.projectionHom ℓ) cuspPoint)
            ((Opens.map (toricCuspCap.projectionHom ℓ)).obj V)
            (fibre_mem_preimage _ _ _ (map_fibreInclusion _ _) V hyV)).hom

/-- Retraction neighbourhoods give bijective evaluation of constant-sheaf cohomology. -/
theorem cofinalEvaluation_bijective {ℓ : ℤ} (H : ClemensNeighbourhoods ℓ) (n : ℕ) :
    ∀ (U : Opens CompactBaseCat) (_ : cuspPoint ∈ U),
      ∃ (V : Opens CompactBaseCat) (_ : V ≤ U) (hyV : cuspPoint ∈ V),
        Function.Bijective
          (cohomologyEvaluation
            (fibreInclusion (toricCuspCap.projectionHom ℓ) cuspPoint)
            (fibreInclusion_isClosedMap _ _) (fibreInclusion_finite_fibres _ _)
            (TopCat.ConstantSheaf.pushforwardHom IntCoeff (fibreInclusion _ _))
            ((Opens.map (toricCuspCap.projectionHom ℓ)).obj V)
            (fibre_mem_preimage (fibreInclusion _ _) _ _ (map_fibreInclusion _ _) V hyV)
            (n + 1)) := by
  intro U hU
  obtain ⟨V, hVU, hyV, e, he⟩ := H.cofinal U hU
  refine ⟨V, hVU, hyV, ?_⟩
  let f := toricCuspCap.projectionHom ℓ
  let i := fibreInclusion f cuspPoint
  let O : Opens (toricCuspCap.GluedCat ℓ) := (Opens.map f).obj V
  have hO : ∀ t, i t ∈ O := fibre_mem_preimage i f cuspPoint (map_fibreInclusion f cuspPoint) V hyV
  letI : ChartedSpace ModelSpace (ToricClosed ℓ) :=
    ToricCap.gluedChartedSpaceAll (1 / 2) le_rfl ℓ
  letI : StronglyLocallyContractibleSpace ModelSpace :=
    normedSpaceStronglyLocallyContractible _
  letI : StronglyLocallyContractibleSpace (ToricClosed ℓ) :=
    chartedSpaceStronglyLocallyContractible ModelSpace _
  letI : StronglyLocallyContractibleSpace O := O.isOpen.stronglyLocallyContractibleSpace
  have : LocallyConnectedSpace (TopCat.of O) := inferInstanceAs (LocallyConnectedSpace O)
  have : IsIso (HomologicalComplex.homologyMap
      (AlgebraicTopology.SingularCochains.pullback IntCoeff (induced i O hO).hom) (n + 1)) := by
    rw [← he]
    change IsIso (AlgebraicTopology.SingularCochains.homotopyEquivCohomologyIso IntCoeff e (n + 1)).inv
    infer_instance
  have : IsIso (TopCat.ConstantSheafCohomology.pullback (induced i O hO)
      (induced_isClosedMap i O hO (fibreInclusion_isClosedMap f cuspPoint))
      (induced_finite_fibres i O hO (fibreInclusion_finite_fibres f cuspPoint)) IntCoeff (n + 1)) :=
    TopCat.SingularCochainSheaf.constantSheafCohomology_pullback_isIso_of_singular
      (induced i O hO) (induced_isClosedMap i O hO (fibreInclusion_isClosedMap f cuspPoint))
      (induced_finite_fibres i O hO (fibreInclusion_finite_fibres f cuspPoint)) IntCoeff
      H.fibre_locallyContractible StronglyLocallyContractibleSpace.locallyContractible n
  exact canonicalConstantEvaluation_bijective_of_pullback_isIso i O hO
    (fibreInclusion_isClosedMap f cuspPoint) (fibreInclusion_finite_fibres f cuspPoint)
    IntCoeff (n + 1)

/-- The canonical cusp stalk map is an isomorphism under the geometric retraction conditions. -/
theorem cuspStalkToFibre_isIso {ℓ : ℤ} (H : ClemensNeighbourhoods ℓ) (n : ℕ) :
    IsIso (canonicalStalkToFibrePositive (toricCuspCap.projectionHom ℓ)
      cuspPoint IntCoeff (toricCuspCap.Resolution ℓ) n) :=
  canonicalStalkToFibrePositive_isIso_of_cofinal_bijective _ _ IntCoeff _ n
    (cofinalEvaluation_bijective H n)

/-- The positive-degree stalk identified with singular cohomology of the cap's central fibre,
using canonical evaluation, sheaf-to-singular comparison, and the cap inclusion. -/
def cuspStalkEquiv {ℓ : ℤ} (H : ClemensNeighbourhoods ℓ) (n : ℕ) :
    (TopCat.Presheaf.stalk
      (CategoryTheory.Sheaf.Leray.higherDirectImageSheaf (toricCuspCap.projectionHom ℓ)
        (toricCuspCap.Coefficients ℓ) (n + 1)).obj cuspPoint : AddCommGrpCat) ≃+ Cohomology (n + 1) := by
  letI := cuspStalkToFibre_isIso H n
  exact ((asIso (canonicalStalkToFibrePositive (toricCuspCap.projectionHom ℓ)
      cuspPoint IntCoeff (toricCuspCap.Resolution ℓ) n)) ≪≫
    TopCat.SingularCochainSheaf.constantSheafCohomologyIsoSingular _ IntCoeff
      H.fibre_locallyContractible n ≪≫
    AlgebraicTopology.SingularCochains.homotopyEquivCohomologyIso IntCoeff
      (projectionFibreHomeo ℓ).toHomotopyEquiv (n + 1)).addCommGroupIsoToAddEquiv

end Center.Native.CuspFibre
