/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.Geometry.Complex.Surface.RotationChart

/-!
# Replaced proof text of `Lib.Geometry.Complex.Surface.RotationChart`

The proof of `ComplexGeometry.rotationChart_exists` constructed the inverse chart of the averaged
coordinate `F` inline from the inverse function theorem; it now applies
`ComplexGeometry.holomorphic_inverse_chart`. The replaced lines are kept verbatim below, as
source text (they are a fragment of a tactic proof, not a declaration).
-/

/-
In `ComplexGeometry.rotationChart_exists`, between the averaged coordinate and the averaged chart:

  -- the inverse function theorem
  have hFc : ContDiffAt ℂ 1 F 0 := hF.contDiffAt (hD.mem_nhds h0D)
  have hFstrict : HasStrictDerivAt F 1 0 := by
    have := hFc.hasStrictDerivAt one_ne_zero
    rwa [hFd.deriv] at this
  let D' : Set ℂ := D ∩ deriv F ⁻¹' {0}ᶜ
  have hD' : IsOpen D' :=
    (hF.continuousOn_deriv_of_isOpen hD le_rfl).isOpen_inter_preimage hD isClosed_singleton.isOpen_compl
  have h0D' : (0 : ℂ) ∈ D' := ⟨h0D, by
    show deriv F 0 ∉ ({0} : Set ℂ)
    rw [hFd.deriv]
    exact one_ne_zero⟩
  let ψ₁ := (hFstrict.hasStrictFDerivAt_equiv one_ne_zero).toOpenPartialHomeomorph F
  let ψ := ψ₁.restrOpen D' hD'
  have hψsrc : ψ.source ⊆ D' := fun z hz => hz.2
  have h0ψ : (0 : ℂ) ∈ ψ.source :=
    ⟨(hFstrict.hasStrictFDerivAt_equiv one_ne_zero).mem_toOpenPartialHomeomorph_source, h0D'⟩
  have hψhol : ContDiffOn ℂ 1 ψ ψ.source := hF.mono fun z hz => (hψsrc hz).1
  have hψshol : ContDiffOn ℂ 1 ψ.symm ψ.target := by
    have hdiff : DifferentiableOn ℂ ψ.symm ψ.target := fun w hw => by
      have hx := ψ.map_target hw
      have hne : deriv F (ψ.symm w) ≠ 0 := (hψsrc hx).2
      have hder : HasDerivAt ψ (deriv F (ψ.symm w)) (ψ.symm w) :=
        ((hF.contDiffAt (hD.mem_nhds (hψsrc hx).1)).differentiableAt one_ne_zero).hasDerivAt
      exact (ψ.hasDerivAt_symm hw hne hder).differentiableAt.differentiableWithinAt
    exact hdiff.contDiffOn ψ.open_target
-/
