/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Center.Proof.Topology.Sheaves.Cohomology.SphereTwo
import W4W1.CenterBaseProjectiveDimensionConsumer

/-!
Application to the zero-center projection (CD17, TEXTBOOK 2784–2823).
The compactified triangle base is equipped with its established homeomorphism to the
standard two-sphere. The projection is the original `CenterFamily.projectionHom 0`;
its integer coefficient and `BaseUnitSheaf` are the native constant sheaves on the
source and base, respectively, applied to `ULift ℤ`. Cohomology here is literal
right-derived global sections; Ext is derived in its second variable.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TopologicalSpace Opposite
open CategoryTheory.Sheaf.Leray TopCat.SheafCohomology
open W4W1.CenterBaseProjectiveDimensionConsumer

local instance : ((sheafSections (Opens.grothendieckTopology (TopCat.of Base))
    AddCommGrpCat.{0}).obj (op ⊤)).Additive :=
  inferInstanceAs ((sheafToPresheaf (Opens.grothendieckTopology (TopCat.of Base))
    AddCommGrpCat.{0} ⋙ (evaluation _ _).obj (op ⊤)).Additive)
local instance : HasExt.{0}
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (TopCat.of Base)) AddCommGrpCat.{0}) :=
  hasExt_of_enoughInjectives.{0,0,1} _
local instance : PreservesFiniteLimits
    ((sheafSections (Opens.grothendieckTopology (TopCat.of Base)) AddCommGrpCat.{0}).obj
      (op ⊤)) :=
  inferInstanceAs (PreservesFiniteLimits
    (sheafToPresheaf (Opens.grothendieckTopology (TopCat.of Base)) AddCommGrpCat.{0} ⋙
      (evaluation _ _).obj (op ⊤)))

namespace W4W1.CenterBaseCohomologicalDimension

/-- CD17 A1: the same base homeomorphism supplies the sphere vanishing theorem.
Its paracompact Hausdorff and covering-dimension conclusions give zero cohomology
for every abelian coefficient sheaf in every degree at least three; no new
geometric argument about the center family is needed. -/
theorem derivedGlobalSections_isZero
    (F : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of Base))
    {a : ℕ} (ha : 3 ≤ a) :
    IsZero ((((sheafSections (Opens.grothendieckTopology (TopCat.of Base))
      AddCommGrpCat.{0}).obj (op ⊤)).rightDerived a).obj F) :=
  TopCat.Sheaf.derivedGlobalSections_isZero_of_homeomorph_sphereTwo
    W4W1.CenterR0H2Coordinate.baseSphereHomeomorph F ha

/- CD17 U1: the source sheaf category has enough injectives. Pushforward along
the original zero projection is additive and preserves finite limits, as also
provided by its pullback/pushforward adjunction. Applying it to an injective
resolution of the original integer sheaf and taking degree-b homology computes
`higherDirectImageSheaf` by `higherDirectImageResolutionIso`, for every b.
Thus every such object is an abelian sheaf on this base, and `R1` is exactly
the degree-one object of this construction. -/

/-- CD17 A2: substitute the actual degree-one higher direct image into uniform
vanishing separately in degrees three and four. Both outputs are retained as
the particular cohomological receipt needed for the lower-page argument. -/
theorem r1_derivedGlobalSections_three_four_isZero :
    IsZero ((((sheafSections (Opens.grothendieckTopology (TopCat.of Base))
      AddCommGrpCat.{0}).obj (op ⊤)).rightDerived 3).obj R1) ∧
    IsZero ((((sheafSections (Opens.grothendieckTopology (TopCat.of Base))
      AddCommGrpCat.{0}).obj (op ⊤)).rightDerived 4).obj R1) :=
  TopCat.Sheaf.higherDirectImage_one_derivedGlobalSections_three_four_isZero_of_homeomorph_sphereTwo
    W4W1.CenterR0H2Coordinate.baseSphereHomeomorph
    (W4W1.CenterPageEntrance.centerProjection 0)

/-- CD17 A3: substitution in every nonnegative direct-image degree gives the
stronger cutoff above column two for the displayed actual-derived Leray terms.
This does not identify native E₂ carriers with derived sections or construct a
new spectral sequence. No constancy, local constancy, freeness, finite rank or
constructibility hypothesis is imposed on these higher direct images. -/
theorem higherDirectImage_derivedGlobalSections_isZero
    (b : ℕ) {a : ℕ} (ha : 2 < a) :
    IsZero ((((sheafSections (Opens.grothendieckTopology (TopCat.of Base))
      AddCommGrpCat.{0}).obj (op ⊤)).rightDerived a).obj
        (higherDirectImageSheaf (W4W1.CenterPageEntrance.centerProjection 0)
          (W4W1.CenterPageEntrance.integralCoefficients 0) b)) :=
  TopCat.Sheaf.higherDirectImage_derivedGlobalSections_isZero_of_homeomorph_sphereTwo
    W4W1.CenterR0H2Coordinate.baseSphereHomeomorph
    (W4W1.CenterPageEntrance.centerProjection 0)
    (W4W1.CenterPageEntrance.integralCoefficients 0) b ha

/- CD17 U2: for every coefficient F and every degree a, use the already fixed
`extFunctorObjIsoDerivedGlobalSections (TopCat.of Base) a`. Its component Φ has
source `AddCommGrpCat.of (Ext.{0} BaseUnitSheaf F a)` and target the literal
degree-a right-derived sections object. This is the same normalized comparison
in all degrees, including its fixed degree-zero identification. Its hom and inv
are natural in coefficient maps; both commute with the connecting maps of the
original short exact sequence, by the existing hom/inv connecting theorems.
For a ≥ 3, transport the uniform zero target through Φ (`IsZero.of_iso`), and
then use `AddCommGrpCat.subsingleton_of_isZero`: every such native Ext group
vanishes. The FREE sphere projective-dimension theorem packages precisely this
uniform-vanishing and fixed-comparison argument. -/

/-- CD17 A4: the constant integer sheaf on this actual base has projective
dimension less than three, in the native Ext-vanishing sense. The first variable
is fixed to `BaseUnitSheaf`, while every second-variable coefficient and every
degree at least three are quantified. This does not bound the injective dimensions
of all coefficients or vary all first variables, and does not assert a length-two
projective resolution or assume enough projectives. -/
theorem baseUnitSheaf_hasProjectiveDimensionLT_three :
    HasProjectiveDimensionLT BaseUnitSheaf 3 :=
  TopCat.Sheaf.hasProjectiveDimensionLT_three_of_homeomorph_sphereTwo
    W4W1.CenterR0H2Coordinate.baseSphereHomeomorph

/- CD17 U3: apply the same Φ components to R1 in degrees three and four.
Each of the two actual-derived zero objects from A2 transports through its Φ
to the corresponding native Ext subsingleton, spelled `OffAxisThreeOne` and
`OffAxisFourOne`. Conversely, either independently supplied native subsingleton
gives an `IsZero` source via `AddCommGrpCat.isZero_of_subsingleton`, and transport
through that same Φ inverse gives the corresponding actual-derived zero target.
Both inverse laws hold in both degrees; coefficient naturality and compatibility
with original connecting maps are those of U2. These are isomorphic presentations,
not an equality of native Sheaf.H/E₂ and actual-derived carriers. The categorical
formulation does not replace the separately retained coefficient substitutions.

CD17 U4: the existing conditional consumer takes exactly A4. It supplies both
native off-axis vanishings, `lowerPagePackaging` and the lower-transfer condition.
The packaging's page is the existing `lowerPage` applied to that same bound.
Invoking its circuit theorem therefore yields all six arrows on that same page,
for every integer family parameter, without introducing a page or packaging alias. -/

/-- CD17 A5: discharge the single premise of the established conditional
topological receipt and invoke it with its previously stated meaning. No world
arrow is used to prove the bound or proved afresh here; this is not an independent
recognition proof. It adds no smooth or analytic realization theorem and makes no
assertion that the six-sphere admits a complex structure. Any separate analytic
realization retains its own hypotheses. -/
theorem fullCircuit (ell : ℤ) :
    (W4W1.W4 ell → W4W1.W3 ell) ∧
    (W4W1.W3 ell → W4W1.W2 (W4W1.CenterFamily.CenterSpace ell)
      (lowerPage baseUnitSheaf_hasProjectiveDimensionLT_three)) ∧
    (W4W1.W2 (W4W1.CenterFamily.CenterSpace ell)
      (lowerPage baseUnitSheaf_hasProjectiveDimensionLT_three) →
      W4W1.W1 (W4W1.CenterFamily.CenterSpace ell)) ∧
    (W4W1.W1 (W4W1.CenterFamily.CenterSpace ell) →
      W4W1.W2 (W4W1.CenterFamily.CenterSpace ell)
        (lowerPage baseUnitSheaf_hasProjectiveDimensionLT_three)) ∧
    (W4W1.W2 (W4W1.CenterFamily.CenterSpace ell)
      (lowerPage baseUnitSheaf_hasProjectiveDimensionLT_three) → W4W1.W3 ell) ∧
    (W4W1.W3 ell → W4W1.W4 ell) :=
  fullCircuit_of_projectiveDimensionLT ell baseUnitSheaf_hasProjectiveDimensionLT_three

end W4W1.CenterBaseCohomologicalDimension
