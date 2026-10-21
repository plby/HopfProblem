/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.Atlas
import Lib.Topology.Covering.Quotient
import Lib.Topology.Covering.InvariantSubset

/-!
# Holomorphic quotients by free properly discontinuous actions

The quotient of a complex manifold by a holomorphic quotient covering map carries the complex
structure `CoveringQuotient.chartedSpace`, for which the projection is a holomorphic local
diffeomorphism (`quotient_isManifold`, with the sheets `quotientSheet`); this structure is
characterized by that property (`quotient_atlas_unique`).
-/

open Set Function Filter Manifold Topology
open scoped ContDiff

noncomputable section
universe u v w a b c d

namespace ComplexManifold

/-! ## Holomorphic quotient and uniqueness -/


section N08
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]
  {Q : Type w} [TopologicalSpace Q] {G : Type a} [Group G] [MulAction G M]
  {q : M → Q}

set_option linter.overlappingInstances false in
/-- The sheet of the quotient covering over a point: the inverse of the local inverse of the
projection, as a partial biholomorphism. -/
def quotientSheet [IsManifold 𝓘(ℂ, E) 1 M] (hq : IsQuotientCoveringMap q G)
    (hG : ∀ g : G, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (fun x : M => g • x)) (x : M) :
    letI := CoveringQuotient.chartedSpace (E := E) hq
    PartialDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) M Q 1 :=
  letI := CoveringQuotient.chartedSpace (E := E) hq
  { toPartialEquiv := (CoveringQuotient.localInverse hq x).symm.toPartialEquiv
    open_source := (CoveringQuotient.localInverse hq x).open_target
    open_target := (CoveringQuotient.localInverse hq x).open_source
    contMDiffOn_toFun := by
      change ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (CoveringQuotient.localInverse hq x).symm
        (CoveringQuotient.localInverse hq x).target
      rw [CoveringQuotient.localInverse_symm]
      exact (CoveringQuotient.contMDiff_project hq 1 hG).contMDiffOn
    contMDiffOn_invFun := CoveringQuotient.localInverse_holomorphic hq 1 hG x }

/-- The quotient of a complex manifold by a holomorphic quotient covering is a complex manifold,
and the projection is a holomorphic local diffeomorphism. -/
theorem quotient_isManifold (hq : IsQuotientCoveringMap q G)
    (hG : ∀ g : G, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (fun x : M => g • x)) :
    letI := CoveringQuotient.chartedSpace (E := E) hq
    IsManifold 𝓘(ℂ, E) 1 Q ∧ IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) 1 q := by
  let _i := CoveringQuotient.chartedSpace (E := E) hq
  refine ⟨CoveringQuotient.isManifold hq 1 hG, fun x => ?_⟩
  refine ⟨quotientSheet hq hG x,
    hq.isCoveringMap.isLocalHomeomorph.self_mem_localInverseAt_target, fun y _ => ?_⟩
  change q y = (CoveringQuotient.localInverse hq x).symm y
  rw [CoveringQuotient.localInverse_symm]

/-- Two complex structures on the quotient for which the projection is a holomorphic local
diffeomorphism have the same maximal atlas. -/
theorem quotient_atlas_unique (c₁ c₂ : ChartedSpace E Q)
    (hq : Function.Surjective q)
    (h₁ : letI := c₁; IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) 1 q)
    (h₂ : letI := c₂; IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) 1 q)
    (hm₁ : letI := c₁; IsManifold 𝓘(ℂ, E) 1 Q)
    (hm₂ : letI := c₂; IsManifold 𝓘(ℂ, E) 1 Q) :
    maxAtlas (contDiffGroupoid 1 𝓘(ℂ, E)) c₁ =
      maxAtlas (contDiffGroupoid 1 𝓘(ℂ, E)) c₂ := by
  have h₁c : @ContMDiff ℂ _ E _ _ E _ 𝓘(ℂ, E) M _ _ E _ _ E _ 𝓘(ℂ, E) Q _ c₁ 1 q := by
    let _i := c₁; exact IsLocalDiffeomorph.contMDiff h₁
  have h₂c : @ContMDiff ℂ _ E _ _ E _ 𝓘(ℂ, E) M _ _ E _ _ E _ 𝓘(ℂ, E) Q _ c₂ 1 q := by
    let _i := c₂; exact IsLocalDiffeomorph.contMDiff h₂
  refine maxAtlas_eq_of_contMDiff_id c₁ c₂ hm₁ hm₂ ?_ ?_
  · intro y
    obtain ⟨x, rfl⟩ := hq y
    exact @contMDiffAt_of_comp_isLocalDiffeomorphAt E _ _ E _ _ M _ _ Q _ c₁ 1 E _ _ Q _ c₂
      q id x (h₁ x) (h₂c x)
  · intro y
    obtain ⟨x, rfl⟩ := hq y
    exact @contMDiffAt_of_comp_isLocalDiffeomorphAt E _ _ E _ _ M _ _ Q _ c₂ 1 E _ _ Q _ c₁
      q id x (h₂ x) (h₁c x)

/-- The sheet over `x` is the inverse of the local inverse of the projection. -/
theorem quotientSheet_representation (hq : IsQuotientCoveringMap q G)
    (hG : ∀ g : G, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (fun x : M => g • x)) (x : M) :
    letI := CoveringQuotient.chartedSpace (E := E) hq
    (quotientSheet hq hG x).toPartialEquiv =
      (CoveringQuotient.localInverse hq x).symm.toPartialEquiv := rfl
end N08

end ComplexManifold

end
