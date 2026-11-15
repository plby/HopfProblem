/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.Topology.Sheaves.Cohomology.ParabolicGluing

/-!
# An unused lemma of the parabolic gluing

The injectivity on sections of the first map of a short exact sequence of sheaves
(`sections_injective`), a private lemma of `Lib.Topology.Sheaves.Cohomology.ParabolicGluing` that
nothing uses, moved here verbatim.  It is the universe-0 case of
`TopologicalSpace.OpenCover.FullCech.sections_injective_of_shortExact`.
-/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped ContinuousMap
open TopCat.Sheaf.OpenRestriction
universe u

namespace TopCat.Sheaf.Parabolic

/-- The first map of a short exact sequence of sheaves is injective on sections. -/
private theorem sections_injective {X : TopCat.{0}}
    {T : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} X)} (hT : T.ShortExact) (W : Opens X) :
    Function.Injective (T.f.hom.app (op W)) := by
  have : Mono T.f.hom :=
    (CategoryTheory.Sheaf.Hom.mono_iff_presheaf_mono
      (Opens.grothendieckTopology X) AddCommGrpCat T.f).mp hT.mono_f
  exact (AddCommGrpCat.mono_iff_injective _).1 inferInstance

#print axioms sections_injective

end TopCat.Sheaf.Parabolic
