/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Topology.Sheaves.PrincipalCoverLocalSystem

/-!
# Coefficient maps of principal local systems

An equivariant homomorphism of coefficient modules `M → N` induces a morphism between the local
systems of a principal cover `E → U` with these coefficients, by applying the homomorphism to the
values of the equivariant locally constant sections.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

open scoped ContinuousMap Topology

namespace TopCat.Sheaf.OrientedSurface

/-! ## Coefficient maps of principal local systems -/

/-- The morphism of local systems of a principal cover induced by an equivariant homomorphism of
coefficients: compose each equivariant locally constant section with the homomorphism. -/
def principalCoefficientMap {U G E M N : Type} [TopologicalSpace U] [Group G] [TopologicalSpace E] [MulAction G E]
    [AddCommGroup M] [AddCommGroup N] [DistribMulAction G M] [DistribMulAction G N]
    (p : E → U) (hp : IsQuotientCoveringMap p G)
    (φ : M →+ N) (hφ : ∀ (g : G) (a : M), φ (g • a) = g • φ a) :
    PrincipalCoverLocalSystem.sheaf (M := M) p hp ⟶ PrincipalCoverLocalSystem.sheaf (M := N) p hp :=
  ⟨{ app := fun V => AddCommGrpCat.ofHom
        { toFun := fun z => ⟨z.val.map φ, fun g e => by
            change φ (z.val _) = g • φ (z.val e)
            rw [z.property g e, hφ]⟩
          map_zero' := by
            apply Subtype.ext
            ext e
            exact map_zero φ
          map_add' := fun x y => by
            apply Subtype.ext
            ext e
            exact map_add φ _ _ }
     naturality := fun V W i => by
        ext z
        rfl }⟩

/-- The induced morphism of principal local systems applies the coefficient homomorphism to the
values of a section. -/
theorem principalCoefficientMap_value {U G E M N : Type} [TopologicalSpace U] [Group G] [TopologicalSpace E] [MulAction G E]
    [AddCommGroup M] [AddCommGroup N] [DistribMulAction G M] [DistribMulAction G N]
    (p : E → U) (hp : IsQuotientCoveringMap p G)
    (φ : M →+ N) (hφ : ∀ (g : G) (a : M), φ (g • a) = g • φ a)
    (V : Opens U) (z : (PrincipalCoverLocalSystem.sheaf (M := M) p hp).obj.obj (op V))
    (e : PrincipalCoverLocalSystem.LiftedOpen p V) :
    (((principalCoefficientMap p hp φ hφ).hom.app (op V) z).val e) = φ (z.val e) :=
  rfl

end TopCat.Sheaf.OrientedSurface
