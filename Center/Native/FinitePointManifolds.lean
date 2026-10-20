/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularHomology.OrientedManifold
import Center.Native.FinitePointMappingTori

/-!
# The two finite cone-point quotients as manifolds

The torus `T⁴ = (ℝ/ℤ)⁴` carries the atlas transported from `ℝ⁴` along the covering by the
lattice translations, and the quotient `Sᵢ = T⁴/Cᵢ` the atlas transported from the torus along
the orbit covering (P003: the quotient restrictions of the orbit map on neighbourhoods with
disjoint translates are the charts).  Both are analytic manifolds: the deck transformations are
translations of `ℝ⁴` and the affine maps `x ↦ Aᵢ x + vᵢ/mᵢ` of the torus.  `Sᵢ` is compact,
connected, second countable and Hausdorff.
-/

noncomputable section
universe u v w
open CategoryTheory
attribute [local instance] Classical.propDecidable
open scoped BigOperators Matrix
open Center.Native.FinitePoint SingularIntegralCohomology IntegralCellularCohomology
  OrientedManifoldCohomology
open scoped Manifold ContDiff

namespace Center.Native.FinitePoint.Manifolds

/-- The atlas of the torus transported from `ℝ⁴`. -/
instance torusAtlas : ChartedSpace (Fin 4 → ℝ) (torus 4) :=
  EquivariantQuotientGeometry.unitTorusAtlas 4

/-- The torus is an analytic manifold. -/
instance torusSmooth : IsManifold 𝓘(ℝ, Fin 4 → ℝ) ⊤ (torus 4) :=
  EquivariantQuotientGeometry.unitTorusSmooth 4

/-- The affine map `x ↦ A x + v/m` of the torus lifts to the affine map of `ℝ⁴`. -/
theorem affineCap_unitTorusMk (A : Center.Native.M4) (v : Center.Native.Λ) (m : ℕ)
    (x : Fin 4 → ℝ) :
    Center.Native.affineCap A v m (EquivariantQuotientGeometry.unitTorusMk 4 x) =
      EquivariantQuotientGeometry.unitTorusMk 4
        ((A.map (Int.cast : ℤ → ℝ)).mulVec x + fun i => (v i : ℝ) / m) := by
  change Center.Native.affineCap A v m (Center.Native.toTorus x) =
    Center.Native.toTorus ((A.map (Int.cast : ℤ → ℝ)).mulVec x + fun i => (v i : ℝ) / m)
  rw [Center.Native.affineCap, Center.Native.intAct_toTorus, Center.Native.capTranslation]
  funext i
  simp [Center.Native.toTorus]

/-- The affine maps `x ↦ A x + v/m` of the torus are analytic. -/
theorem contMDiff_affineCap (A : Center.Native.M4) (v : Center.Native.Λ) (m : ℕ) :
    ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) ⊤ (Center.Native.affineCap A v m) :=
  EquivariantQuotientGeometry.unitTorus_contMDiff_of_lift 4 ⊤
    (L := fun x => (A.map (Int.cast : ℤ → ℝ)).mulVec x + fun i => (v i : ℝ) / m)
    ((LinearMap.toContinuousLinearMap (A.map (Int.cast : ℤ → ℝ)).mulVecLin).contDiff.add
      contDiff_const)
    (affineCap_unitTorusMk A v m)

/-- The action of `Cᵢ` on the torus is by analytic maps. -/
theorem contMDiff_cyclicAction (i : Fin 2) (g : Multiplicative (ZMod (order i))) :
    ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) ⊤ (fun x : Center.Native.Torus 4 => g • x) := by
  have hg : g = Multiplicative.ofAdd (((Multiplicative.toAdd g).val : ℕ) : ZMod (order i)) := by
    rw [ZMod.natCast_zmod_val]; rfl
  have hfun : (fun x : Center.Native.Torus 4 => g • x) =
      (generatorMap i)^[(Multiplicative.toAdd g).val] := by
    funext x
    change cyclicAction i g x = _
    have h1 : cyclicAction i g x = cyclicAction i
        (Multiplicative.ofAdd (((Multiplicative.toAdd g).val : ℕ) : ZMod (order i))) x := by
      rw [← hg]
    rw [h1, cyclicAction_nat, generatorMap_iterate]
    congr 2
    funext j
    ring
  rw [hfun]
  induction (Multiplicative.toAdd g).val with
  | zero => exact contMDiff_id
  | succ k ih =>
    rw [Function.iterate_succ']
    exact (contMDiff_affineCap _ _ _).comp ih

/-- The atlas of `Sᵢ` transported from the torus along the orbit covering. -/
instance spaceAtlas (i : Fin 2) : ChartedSpace (Fin 4 → ℝ) (Space i) :=
  EquivariantQuotientGeometry.quotientAtlas _ (E := Fin 4 → ℝ) (cyclicAction_free i)

/-- `Sᵢ` is an analytic manifold: the deck transformations are the affine maps of the torus. -/
instance spaceSmooth (i : Fin 2) : IsManifold 𝓘(ℝ, Fin 4 → ℝ) ⊤ (Space i) :=
  CoveringQuotient.isManifold (EquivariantQuotientGeometry.finiteFreeCover _ (cyclicAction_free i))
    ⊤ (contMDiff_cyclicAction i)

/-- `Sᵢ` is second countable. -/
instance spaceSecondCountable (i : Fin 2) : SecondCountableTopology (Space i) :=
  ContinuousConstSMul.secondCountableTopology

/-- `Sᵢ` is Hausdorff. -/
instance spaceT2 (i : Fin 2) : T2Space (Space i) :=
  inferInstance

end Center.Native.FinitePoint.Manifolds

end
