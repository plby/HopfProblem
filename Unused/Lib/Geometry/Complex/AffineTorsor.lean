/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.Geometry.Complex.AffineTorsor

/-!
# Unused source text of `Lib.Geometry.Complex.AffineTorsor`

The affine maps of fibre tori were shown holomorphic through the transport of the fibre tori
from `F ⧸ L_b Λ`; they are now shown holomorphic by descent through the quotient coverings of the
fibres. The old proof of `fibre_affine_hol` is kept verbatim below as text.
-/

/-
The old statement and proof of `ComplexGeometry.fibre_affine_hol` (section of `fibreLinear`, with `[T2Space B] [SecondCountableTopology B]`, the action of `G` on `B`, `{Λ} [DiscreteTopology Λ] [IsZLattice ℝ Λ]` and `(D : AffineTorusData P (G := G) Λ)`):

/-- An affine map of fibre tori induced by affine torus data is holomorphic. -/
theorem fibre_affine_hol (g : G) (b : B) (s : V ⧸ Λ) :
    Hol (fibreTorusAtlas P Λ b).charts (fibreTorusAtlas P Λ (g • b)).charts
      (fun x => latticeLinearMap Λ (D.linear g).toContinuousLinearMap
        (fun y hy => (D.lattice g y).mp hy) x + s) := by
  let χ₁ := frameRealEquiv P (frameAt P b) b (mem_frameAt_domain P b)
  let χ₂ := frameRealEquiv P (frameAt P (g • b)) (g • b) (mem_frameAt_domain P (g • b))
  let K₁ := Λ.map ((χ₁.toLinearEquiv.restrictScalars ℤ).toLinearMap)
  let K₂ := Λ.map ((χ₂.toLinearEquiv.restrictScalars ℤ).toLinearMap)
  haveI : DiscreteTopology K₁ := map_discreteTopology χ₁ Λ
  haveI : DiscreteTopology K₂ := map_discreteTopology χ₂ Λ
  let h₁ : (F ⧸ K₁) ≃ₜ (V ⧸ Λ) := (quotientHomeomorph χ₁ Λ).symm
  let h₂ : (F ⧸ K₂) ≃ₜ (V ⧸ Λ) := (quotientHomeomorph χ₂ Λ).symm
  -- the three pieces with explicitly named structures
  have hp₁ : Hol (fibreTorusAtlas P Λ b).charts (DiscreteQuotient.chartedSpace K₁) h₁.symm := by
    let _t := ManifoldAtlasTransport.chartedSpace (H := F) h₁
    obtain ⟨D₁, hD₁⟩ := ComplexManifold.transport_biholomorph (E := F) (M := F ⧸ K₁) h₁
    have := D₁.symm.contMDiff
    have hfun : (h₁.symm : V ⧸ Λ → F ⧸ K₁) = D₁.symm := by
      funext x; rw [← Diffeomorph.coe_toHomeomorph_symm, hD₁]
    rw [hfun]
    exact this
  have hp₃ : Hol (DiscreteQuotient.chartedSpace K₂) (fibreTorusAtlas P Λ (g • b)).charts h₂ := by
    let _t := ManifoldAtlasTransport.chartedSpace (H := F) h₂
    obtain ⟨D₂, hD₂⟩ := ComplexManifold.transport_biholomorph (E := F) (M := F ⧸ K₂) h₂
    have := D₂.contMDiff
    have hfun : (h₂ : F ⧸ K₂ → V ⧸ Λ) = D₂ := by
      funext x; rw [← Diffeomorph.coe_toHomeomorph, hD₂]
    rw [hfun]
    exact this
  let lat := fun x : V ⧸ Λ => latticeLinearMap Λ (D.linear g).toContinuousLinearMap
    (fun y hy => (D.lattice g y).mp hy) x
  have hp₂ : Hol (DiscreteQuotient.chartedSpace K₁) (DiscreteQuotient.chartedSpace K₂)
      (fun u => h₂.symm (lat (h₁ u))) := by
    refine DiscreteQuotient.contMDiff_of_comp_mkQ K₁ 𝓘(ℂ, F) 1 ?_
    have h₄ : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) 1 (K₂.mkQ ∘ fibreLinear P D g b) :=
      (DiscreteQuotient.contMDiff_mkQ K₂ 1).comp (fibreLinear P D g b).contDiff.contMDiff
    convert h₄ using 1
    funext w
    rfl
  have hp₄ : Hol (fibreTorusAtlas P Λ (g • b)).charts (fibreTorusAtlas P Λ (g • b)).charts
      (fun x : V ⧸ Λ => x + s) := by
    let _f := (fibreTorusAtlas P Λ (g • b)).charts
    haveI := (torus_fibres P Λ (g • b)).2.2.1
    exact (contMDiff_add 𝓘(ℂ, F) 1).comp (contMDiff_id.prodMk contMDiff_const)
  have hc := holComp _ _ _ hp₄ (holComp _ _ _ hp₃ (holComp _ _ _ hp₂ hp₁))
  convert hc using 1
  funext x
  simp only [Function.comp_apply, Homeomorph.apply_symm_apply]
  rfl
-/
