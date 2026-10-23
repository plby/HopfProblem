/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Algebra.ProjectorExchange.Inverse

/-!
# Conjugacy of projector–exchange pairs on lattices of rank two

The linear isomorphism matching two exchange bases intertwines the pairs, so any two
projector–exchange pairs on lattices of rank two are conjugate.
-/

@[expose] public noncomputable section

universe u v w x
set_option autoImplicit false
open Module
open scoped TensorProduct
namespace ProjectorExchange

/-- The linear isomorphism carrying one exchange basis to another. -/
def intertwiningIso {E : Type v} {E' : Type w}
    [AddCommGroup E] [Module ℤ E] [AddCommGroup E'] [Module ℤ E']
    (s : Pair (Module.End ℤ E)) (t : Pair (Module.End ℤ E'))
    (b : Basis (Fin 1) ℤ (LinearMap.range s.P))
    (c : Basis (Fin 1) ℤ (LinearMap.range t.P)) : E ≃ₗ[ℤ] E' :=
  (exchangeBasis s b).equiv (exchangeBasis t c) (Equiv.refl (Fin 2))

/-- The isomorphism of exchange bases intertwines the pairs and carries the generators and their
images under `F` to each other. -/
theorem intertwiningIso_spec {E : Type v} {E' : Type w}
    [AddCommGroup E] [Module ℤ E] [AddCommGroup E'] [Module ℤ E']
    (s : Pair (Module.End ℤ E)) (t : Pair (Module.End ℤ E'))
    (b : Basis (Fin 1) ℤ (LinearMap.range s.P))
    (c : Basis (Fin 1) ℤ (LinearMap.range t.P)) :
    Intertwines s t (intertwiningIso s t b c).toLinearMap ∧
    intertwiningIso s t b c (b 0) = (c 0 : E') ∧
    intertwiningIso s t b c (s.F (b 0)) = t.F (c 0) := by
  have hb : ∀ i, intertwiningIso s t b c (exchangeBasis s b i) = exchangeBasis t c i := fun i => by
    simp [intertwiningIso, Basis.equiv_apply]
  obtain ⟨sP0, sP1, sF0, sF1⟩ := exchangeBasis_action s b
  obtain ⟨tP0, tP1, tF0, tF1⟩ := exchangeBasis_action t c
  obtain ⟨b0, b1⟩ := exchangeBasis_apply s b
  obtain ⟨c0, c1⟩ := exchangeBasis_apply t c
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · refine (exchangeBasis s b).ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, sP0, hb, tP0]
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, sP1, hb, tP1, map_zero]
  · refine (exchangeBasis s b).ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, sF0, hb, tF0]
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, sF1, hb, tF1]
  · rw [← b0, hb, c0]
  · rw [← b1, hb, c1]

/-- Any two projector–exchange pairs on lattices of rank two are conjugate. -/
theorem exists_intertwiningIso {E : Type v} {E' : Type w}
    [AddCommGroup E] [Module ℤ E] [Module.Free ℤ E] [Module.Finite ℤ E]
    [AddCommGroup E'] [Module ℤ E'] [Module.Free ℤ E'] [Module.Finite ℤ E']
    (s : Pair (Module.End ℤ E)) (t : Pair (Module.End ℤ E'))
    (hE : Module.finrank ℤ E = 2) (hE' : Module.finrank ℤ E' = 2) :
    ∃ h : E ≃ₗ[ℤ] E', Intertwines s t h.toLinearMap := by
  obtain ⟨b⟩ := exists_range_basis s hE
  obtain ⟨c⟩ := exists_range_basis t hE'
  exact ⟨intertwiningIso s t b c, (intertwiningIso_spec s t b c).1⟩

end ProjectorExchange
