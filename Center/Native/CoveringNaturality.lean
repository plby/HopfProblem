/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.Topology.Homotopy.Lifting

/-!
# Naturality of the fundamental group of a quotient covering

For a quotient covering map `p : E → X` with group `G`, Mathlib identifies `π₁(X, x)` with `Gᵐᵒᵖ`
through the monodromy at a chosen lift `e` of `x` (`IsQuotientCoveringMap.fundamentalGroupEquiv`).
This module records that the identification is natural: for a second quotient covering
`p' : E' → X'` with group `G'`, a continuous map `F : E → E'` over `f : X → X'` which is
equivariant along a homomorphism `φ : G →* G'`, the induced map `π₁(X, x) → π₁(X', f x)` is `φ`
under the two identifications at `e` and `F e`.

The proof lifts a loop `γ` at `x` to a path in `E` from `e` to `g • e` (`g` the monodromy), maps
it by `F` to a path in `E'` from `F e` to `φ g • F e` lying over `f ∘ γ`, and reads off the
monodromy of `f ∘ γ` at `F e` by uniqueness of lifts.

Everything in this module is proved.  (A candidate for `Lib`; it stays here pending the owner's
decision on the promotion list.)
-/

open Topology

namespace IsQuotientCoveringMap

variable {E X E' X' : Type*} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace E']
  [TopologicalSpace X'] {G G' : Type*} [Group G] [Group G'] [MulAction G E] [MulAction G' E']
  {p : E → X} {p' : E' → X'} (hp : IsQuotientCoveringMap p G) (hp' : IsQuotientCoveringMap p' G')

omit [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace E'] [TopologicalSpace X'] in
/-- The image of a lift under a map of coverings is a lift of the image. -/
theorem map_mem_preimage {f : X → X'} {F : E → E'} (hpf : ∀ e, p' (F e) = f (p e)) {x : X}
    (e : p ⁻¹' {x}) : F e ∈ p' ⁻¹' {f x} := by
  rw [Set.mem_preimage, Set.mem_singleton_iff, hpf, e.2]

/-- **Naturality of the monodromy identification.**  For a map of quotient coverings `(F, f)`
equivariant along `φ : G →* G'`, the fundamental-group map induced by `f` corresponds to `φ`
under the identifications `π₁(X, x) → Gᵐᵒᵖ` at `e` and `π₁(X', f x) → G'ᵐᵒᵖ` at `F e`. -/
theorem fundamentalGroupToMulOpposite_map (F : C(E, E')) (f : C(X, X')) (φ : G →* G')
    (hpf : ∀ e, p' (F e) = f (p e)) (hF : ∀ (g : G) (e : E), F (g • e) = φ g • F e)
    {x : X} (e : p ⁻¹' {x}) (γ : FundamentalGroup X x) :
    hp'.fundamentalGroupToMulOpposite ⟨F e, map_mem_preimage hpf e⟩ (FundamentalGroup.map f x γ) =
      MulOpposite.op (φ (hp.fundamentalGroupToMulOpposite e γ).unop) := by
  rw [fundamentalGroupToMulOpposite_apply_eq_Iff]
  set g := (hp.fundamentalGroupToMulOpposite e γ).unop with hg
  have hmono : g • (e : E) = hp.isCoveringMap.monodromy γ e :=
    hp.unop_fundamentalGroupToMulOpposite_smul
  -- the lifted loop, mapped by `F`, is a path from `F e` to `φ g • F e` over `f ∘ γ`
  let Γ : Path.Homotopic.Quotient (e : E) (hp.isCoveringMap.monodromy γ e : E) :=
    hp.isCoveringMap.liftPathQuotient γ e
  have hend : F (hp.isCoveringMap.monodromy γ e : E) = φ g • F e := by
    rw [← hmono, hF]
  let ey : p' ⁻¹' {f x} := ⟨φ g • F e, by
    rw [Set.mem_preimage, Set.mem_singleton_iff, hp'.map_smul, hpf, e.2]⟩
  change (ey : E') = _
  symm
  refine congrArg Subtype.val (hp'.isCoveringMap.monodromy_eq_of_map_eq
    (γ := FundamentalGroup.map f x γ) (ex := ⟨F e, map_mem_preimage hpf e⟩) (ey := ey)
    ((Γ.map F).cast rfl hend.symm) ?_)
  have hcomp : (⟨p', hp'.continuous⟩ : C(E', X')).comp F = f.comp ⟨p, hp.continuous⟩ := by
    ext e; exact hpf e
  apply eq_of_heq
  have h1 : ((Γ.map F).cast rfl hend.symm).map ⟨p', hp'.continuous⟩ ≍
      Γ.map ((⟨p', hp'.continuous⟩ : C(E', X')).comp F) := by
    rw [Path.Homotopic.Quotient.map_cast, Path.Homotopic.Quotient.map_comp]
    exact Path.Homotopic.Quotient.cast_heq _ _
  have h2 : Γ.map ((⟨p', hp'.continuous⟩ : C(E', X')).comp F) ≍
      Γ.map (f.comp ⟨p, hp.continuous⟩) := by
    rw [hcomp]
  have h3 : Γ.map (f.comp ⟨p, hp.continuous⟩) ≍
      (Path.Homotopic.Quotient.map γ f : Path.Homotopic.Quotient (f x) (f x)) := by
    rw [Path.Homotopic.Quotient.map_comp, hp.isCoveringMap.map_liftPathQuotient]
    erw [Path.Homotopic.Quotient.map_cast]
    exact Path.Homotopic.Quotient.cast_heq _ _
  have h4 : Path.Homotopic.Quotient.cast
      (FundamentalGroup.map f x γ : Path.Homotopic.Quotient (f x) (f x))
      (⟨F e, map_mem_preimage hpf e⟩ : p' ⁻¹' {f x}).2 ey.2 ≍
      (Path.Homotopic.Quotient.map γ f : Path.Homotopic.Quotient (f x) (f x)) :=
    Path.Homotopic.Quotient.cast_heq _ _
  exact h1.trans (h2.trans (h3.trans h4.symm))

/-- The naturality statement with the target base point given by an equation `f x = y` and an
arbitrary lift `e'` of `y` equal to `F e`. -/
theorem fundamentalGroupToMulOpposite_mapOfEq (F : C(E, E')) (f : C(X, X')) (φ : G →* G')
    (hpf : ∀ e, p' (F e) = f (p e)) (hF : ∀ (g : G) (e : E), F (g • e) = φ g • F e)
    {x : X} (e : p ⁻¹' {x}) {y : X'} (hy : f x = y) (e' : p' ⁻¹' {y}) (he' : (e' : E') = F e)
    (γ : FundamentalGroup X x) :
    hp'.fundamentalGroupToMulOpposite e' (FundamentalGroup.mapOfEq f hy γ) =
      MulOpposite.op (φ (hp.fundamentalGroupToMulOpposite e γ).unop) := by
  subst hy
  have : e' = ⟨F e, map_mem_preimage hpf e⟩ := Subtype.ext he'
  subst this
  rw [← fundamentalGroupToMulOpposite_map hp hp' F f φ hpf hF e γ]
  congr 1
  rw [FundamentalGroup.mapOfEq_apply]
  exact Path.Homotopic.Quotient.cast_rfl_rfl _

end IsQuotientCoveringMap
