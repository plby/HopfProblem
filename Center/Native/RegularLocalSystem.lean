/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.RegularLocalConstancy

/-!
# `Rᵇ f_* ℤ` over the regular locus is the local system of `ℍ° → B°`, and its global sections

The three fields of `Lib`'s `PrincipalCoverLocalSystem.StalkComparisonData` are now in hand for
the principal cover `regularMkOpen : ℍ° → B°`, the sheaf `Rᵇ(projection ℓ)_* ℤ|_{B°}` (`b = n + 1`)
and the `Γ`-module `Hᵇ(T⁴; ℤ)` with the contragredient action:

* the stalk maps `stalkMap z`, isomorphisms (`Center/Native/RegularStalkMap.lean`),
* their deck equivariance (`stalkMap_smul`, same module),
* their local constancy along sections (`Center/Native/RegularLocalConstancy.lean`).

Hence (Whitehead VI.2, `Lib/Topology/Sheaves/PrincipalCoverLocalSystem/Comparison.lean`) the
descended morphism `Rᵇ f_* ℤ|_{B°} → L(Hᵇ(T⁴))` into the local system is an isomorphism
(`comparisonHom_isIso`), and since `ℍ°` is connected (`Center/Native/RegularConnected.lean`) the
global sections of the local system are the invariants (`Lib`'s
`globalSectionsEquivInvariantCoefficients`):

  `Γ(B°, Rᵇ f_* ℤ) ≃+ Hᵇ(T⁴; ℤ)^Γ`   (`regularSectionsEquivInvariants`).

This completes step (i) of the left-edge coordinates of P9 (`Center/reports/native/ITEM-26.md`)
except for the identification `Hᵇ(T⁴; ℤ)^Γ ≅ ℤ` for `b = 1, 2, 3` through `∧ᵇ V` and the lattice
tables (`Center/Native/LatticeTable*.lean`), which is the algebraic half of step (i).

Everything in this module is proved.
-/

open CategoryTheory TopologicalSpace Opposite
open PrincipalCoverLocalSystem

noncomputable section

attribute [local instance] HasDerivedCategory.standard

namespace Center.Native

variable (ℓ : ℤ) (n : ℕ)

set_option maxHeartbeats 2000000 in
/-- The comparison data of `Rᵇ f_* ℤ|_{B°}` with the local system of `ℍ° → B°` with coefficients
`Hᵇ(T⁴; ℤ)`. -/
def regularComparisonData :
    StalkComparisonData (M := TorusCohomology (n + 1)) regularMkOpen
      isQuotientCoveringMap_regularMkOpen (RegularSheaf ℓ n) where
  stalkMap z := stalkMap ℓ n z
  section_isLocallyConstant U s := stalkMap_germ_isLocallyConstant ℓ n U s
  section_equivariant U s g e := stalkMap_smul ℓ n U s g e

/-- **Over the regular locus, `Rᵇ f_* ℤ` is the local system of the principal cover `ℍ° → B°`
with coefficients `Hᵇ(T⁴; ℤ)`**: the comparison morphism is an isomorphism of sheaves. -/
theorem comparisonHom_isIso : IsIso (regularComparisonData ℓ n).hom := by
  have : ∀ z : regularLocus, IsIso ((regularComparisonData ℓ n).stalkMap z) :=
    fun z => stalkMap_isIso ℓ n z
  exact (regularComparisonData ℓ n).hom_isIso

/-- The local system `L(Hᵇ(T⁴; ℤ))` of `ℍ° → B°`. -/
abbrev RegularLocalSystem : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of regularOpen) :=
  sheaf (M := TorusCohomology (n + 1)) regularMkOpen isQuotientCoveringMap_regularMkOpen

/-- The isomorphism `Rᵇ f_* ℤ|_{B°} ≅ L(Hᵇ(T⁴; ℤ))`. -/
def regularSheafIso : RegularSheaf ℓ n ≅ RegularLocalSystem n :=
  letI := comparisonHom_isIso ℓ n
  asIso (regularComparisonData ℓ n).hom

/-- The global sections of `Rᵇ f_* ℤ` over the regular locus, as an additive group. -/
abbrev RegularSections : Type :=
  (RegularSheaf ℓ n).obj.obj (op (⊤ : Opens regularOpen))

/-- The `Γ`-invariants of `Hᵇ(T⁴; ℤ)`. -/
abbrev TorusInvariants : AddSubgroup (TorusCohomology (n + 1)) :=
  invariantCoefficients (G := Γ) (M := TorusCohomology (n + 1))

/-- The isomorphism on sections over the whole regular locus. -/
def regularSectionsIso :
    (RegularSheaf ℓ n).obj.obj (op (⊤ : Opens regularOpen)) ≅
      (RegularLocalSystem n).obj.obj (op (⊤ : Opens regularOpen)) :=
  ((sheafToPresheaf _ _).mapIso (regularSheafIso ℓ n)).app (op ⊤)

/-- **The global sections of `Rᵇ f_* ℤ` over the regular locus are the `Γ`-invariants of
`Hᵇ(T⁴; ℤ)`**, `Γ(B°, Rᵇ f_* ℤ) ≃+ Hᵇ(T⁴; ℤ)^Γ` (Lemma 4.7's regular part). -/
def regularSectionsEquivInvariants : RegularSections ℓ n ≃+ TorusInvariants n :=
  (regularSectionsIso ℓ n).addCommGroupIsoToAddEquiv.trans
    (globalSectionsEquivInvariantCoefficients regularMkOpen isQuotientCoveringMap_regularMkOpen)

end Center.Native

end
