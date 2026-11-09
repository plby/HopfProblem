/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Topology.Sheaves.Cohomology.Cech.DirectedSystem
public import Lib.Topology.Sheaves.Cohomology.Cech.FullLocalRefinement
public import Lib.Topology.Sheaves.Cohomology.Cech.FullRefinement
public import Lib.Topology.Sheaves.Cohomology.Cech.Hypercohomology
public import Lib.Topology.Sheaves.Cohomology.Cech.LocalLifting
public import Lib.Topology.Sheaves.Cohomology.Cech.TotalComparison
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Data.Int.ConditionallyCompleteOrder
public import Mathlib.Topology.Sheaves.Abelian

/-!
# The connecting map of refined total Čech cohomology

For a short exact sequence `0 → X₁ → X₂ → X₃ → 0` of bounded below complexes of sheaves of abelian
groups on a compact Hausdorff space, this file constructs the connecting map
`H^n_ref(X₃) → H^{n+1}_ref(X₁)` of refined total Čech cohomology. A total cocycle `z` of
`Tot C(𝒰, X₃)` lifts, after passing to a refinement `r : 𝒱 → 𝒰`, to a total cochain `b` of
`Tot C(𝒱, X₂)`: the components of `z` are lifted one Čech degree at a time, since `X₂ → X₃` is an
epimorphism of sheaves and only finitely many Čech degrees occur. The total differential `D b` is
killed by `X₂ → X₃`, so it is the image of a unique total cocycle `a` of `Tot C(𝒱, X₁)`, sections
of a short exact sequence of sheaves being left exact; `[z]` goes to the refined class of `[a]`.
The class does not depend on the lift: two lifts on a common refinement differ, up to the
coboundary relating the two refinements of `z`, by the image of a total cochain `t` with values in
`X₁`, and then the two choices of `a` differ by `D t`.

The construction is carried out for any sequence `K₁ → K₂ → K₃` of complexes of presheaves which
is sectionwise left exact, whose second map lifts full Čech cochains after refinement, and whose
third term is bounded below (`IsSectionwiseShortExact`).

Also: the comparison `H^n_ref(K) → H^n(Γ(X, J))` for a complex `K` of sheaves and an injective
resolution `K → J`, and the sequence of complexes of global sections of a short complex of
complexes of sheaves, short exact when the rows are split.

## Main definitions

* `sheafTotalComparison`, `sectionSequence`
* `IsSectionwiseShortExact`, `IsBoundaryLift`
* `IsSectionwiseShortExact.totalBoundary`, `refinedTotalBoundary`
* `IsSectionwiseShortExact.totalSequence`, `sectionAugmentationMap`

## Main results

* `sectionSequence_shortExact`
* `IsSectionwiseShortExact.toRefinedTotal_eq_of_isBoundaryLift`: independence of the lift data.
* `refinedTotalBoundary_apply_of_isBoundaryLift`, `refinedTotalBoundary_representative`: the
  connecting map on representatives.
* `twoTotalBoundary_compare`: two comparison squares for connecting maps compose.
* `refinedTotalBoundary_compare`: the comparison maps with the global sections of injective
  resolutions intertwine the connecting maps.

## References

* R. Godement, *Topologie algébrique et théorie des faisceaux*, II.5.9–5.10
* G. E. Bredon, *Sheaf Theory*, III.4
-/

@[expose] public noncomputable section

set_option warningAsError true
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u v w

namespace TopologicalSpace.OpenCover.FullCech

/-! ## The comparison for complexes of sheaves -/

/-- The comparison `H^n_ref(K) → H^n(Γ(X, J))` for a complex `K` of sheaves and a bounded below
injective resolution `g : K → J`, through the counit `(K^♭)^sh ≅ K` of sheafification. -/
def sheafTotalComparison {X : TopCat.{u}} [CompactSpace X] [T2Space X] (K J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ) (g : K ⟶ J) [QuasiIso g]
    (bK bJ : ℤ) (hK : ∀ n, n < bK → IsZero (K.X n))
    (hJ : ∀ n, n < bJ → IsZero (J.X n)) (hI : ∀ n, Injective (J.X n)) (n : ℤ) :
    refinedTotalCohomology (underlyingComplex K) n ⟶ (sectionsIntegerComplex J ⊤).homology n :=
  by
  let α := (sheafificationCounitIso K).hom ≫ g
  letI : QuasiIso α := by dsimp [α]; infer_instance
  exact totalComparison (underlyingComplex K) bK
    (by intro n hn; exact (TopCat.Sheaf.forget AddCommGrpCat.{u} X).map_isZero (hK n hn))
    (by intro n; exact (TopCat.Sheaf.isTerminalOfEmpty (K.X n)).isZero)
    J α bJ hJ hI n

/-- Two comparison squares for connecting maps compose. -/
theorem twoTotalBoundary_compare {X : TopCat.{u}} [CompactSpace X] [T2Space X] (A C E : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ)
    (J_A J_C J_E : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ)
    (α_A : A ⟶ J_A) (α_C : C ⟶ J_C) (α_E : E ⟶ J_E)
    [QuasiIso α_A] [QuasiIso α_C] [QuasiIso α_E]
    (bound jbound : ℤ)
    (hA : ∀ k, k < bound → IsZero (A.X k))
    (hC : ∀ k, k < bound → IsZero (C.X k))
    (hE : ∀ k, k < bound → IsZero (E.X k))
    (hJA : ∀ k, k < jbound → IsZero (J_A.X k))
    (hJC : ∀ k, k < jbound → IsZero (J_C.X k))
    (hJE : ∀ k, k < jbound → IsZero (J_E.X k))
    (hIA : ∀ k, Injective (J_A.X k))
    (hIC : ∀ k, Injective (J_C.X k))
    (hIE : ∀ k, Injective (J_E.X k)) (n : ℤ)
    (δ₁ : refinedTotalCohomology (underlyingComplex C) (n + 1) ⟶ refinedTotalCohomology (underlyingComplex A) (n + 1 + 1))
    (δ₂ : refinedTotalCohomology (underlyingComplex E) n ⟶ refinedTotalCohomology (underlyingComplex C) (n + 1))
    (d₁ : (sectionsIntegerComplex J_C ⊤).homology (n + 1) ⟶ (sectionsIntegerComplex J_A ⊤).homology (n + 1 + 1))
    (d₂ : (sectionsIntegerComplex J_E ⊤).homology n ⟶ (sectionsIntegerComplex J_C ⊤).homology (n + 1))
    (h₁ : δ₁ ≫ sheafTotalComparison A J_A α_A bound jbound hA hJA hIA (n + 1 + 1) = sheafTotalComparison C J_C α_C bound jbound hC hJC hIC (n + 1) ≫ d₁)
    (h₂ : δ₂ ≫ sheafTotalComparison C J_C α_C bound jbound hC hJC hIC (n + 1) = sheafTotalComparison E J_E α_E bound jbound hE hJE hIE n ≫ d₂) :
    (δ₂ ≫ δ₁) ≫ sheafTotalComparison A J_A α_A bound jbound hA hJA hIA (n + 1 + 1) = sheafTotalComparison E J_E α_E bound jbound hE hJE hIE n ≫ (d₂ ≫ d₁) := by
  rw [Category.assoc, h₁, ← Category.assoc δ₂, h₂, Category.assoc]

/-! ## The sequence of global sections -/

/-- The sequence of complexes of global sections of a short complex of complexes of sheaves. -/
def sectionSequence {X : TopCat.{u}} (S : ShortComplex (CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ)) :
    ShortComplex (CochainComplex AddCommGrpCat.{u} ℤ) :=
  ShortComplex.mk (sectionsIntegerMap S.f ⊤) (sectionsIntegerMap S.g ⊤) (by
    apply HomologicalComplex.hom_ext
    intro n
    exact congrArg (fun φ => φ.hom.app (op ⊤)) (congrArg (fun ψ => HomologicalComplex.Hom.f ψ n) S.zero))

/-- A degreewise split short exact sequence of complexes of sheaves stays short exact on global
sections. -/
theorem sectionSequence_shortExact {X : TopCat.{u}} (S : ShortComplex (CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ))
    (hS : ∀ n : ℤ, (ShortComplex.map S (HomologicalComplex.eval (TopCat.Sheaf AddCommGrpCat.{u} X) (ComplexShape.up ℤ) n)).Splitting) : (sectionSequence S).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  have : (TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
      (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op ⊤)).Additive := ⟨fun {_ _} _ _ => rfl⟩
  exact ((hS n).map (TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙
    (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op ⊤))).shortExact


/-! ## Sections of a short exact sequence of complexes of sheaves -/

/-- A short exact sequence of complexes is short exact in every degree. -/
theorem degreewise_shortExact {X : TopCat.{u}}
    {S : ShortComplex (CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ)} (hS : S.ShortExact)
    (k : ℤ) :
    (S.map (HomologicalComplex.eval (TopCat.Sheaf AddCommGrpCat.{u} X) (ComplexShape.up ℤ) k)).ShortExact :=
  (HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hS k

/-- The first map of a short exact sequence of sheaves is injective on sections. -/
theorem sections_injective_of_shortExact {X : TopCat.{u}}
    {T : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X)} (hT : T.ShortExact) (W : Opens X) :
    Function.Injective (T.f.hom.app (op W)) := by
  have : Mono T.f.hom :=
    (CategoryTheory.Sheaf.Hom.mono_iff_presheaf_mono
      (Opens.grothendieckTopology X) AddCommGrpCat T.f).mp hT.mono_f
  exact (AddCommGrpCat.mono_iff_injective _).1 inferInstance

/-- A section of the middle term of a short exact sequence of sheaves killed by the second map is
the image of a section of the first term. -/
theorem exists_sections_eq_of_shortExact {X : TopCat.{u}}
    {T : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X)} (hT : T.ShortExact) (W : Opens X)
    (y : T.X₂.obj.obj (op W)) (hy : T.g.hom.app (op W) y = 0) :
    ∃ x : T.X₁.obj.obj (op W), T.f.hom.app (op W) x = y := by
  let F := TopCat.Sheaf.forget AddCommGrpCat.{u} X
  let E := (CategoryTheory.evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op W)
  let _ : Mono T.f := hT.mono_f
  have hF : (T.map F).Exact :=
    hT.exact.map_of_mono_of_preservesKernel F hT.mono_f (by infer_instance)
  let _ : Mono ((T.map F).f) := Functor.map_mono F T.f
  let _ : E.PreservesZeroMorphisms := by
    dsimp only [E]
    infer_instance
  let _ : PreservesFiniteLimits E := by
    dsimp only [E]
    infer_instance
  have hE : PreservesLimit (parallelPair (T.map F).g 0) E := by infer_instance
  have hFE : ((T.map F).map E).Exact :=
    hF.map_of_mono_of_preservesKernel E (by infer_instance) hE
  exact (((T.map F).map E).ab_exact_iff).1 hFE y hy

/-- An element of a zero abelian group is zero. -/
private theorem eq_zero_of_isZero'' {G : AddCommGrpCat.{u}} (h : IsZero G) (x : G) : x = 0 := by
  have : Subsingleton G := AddCommGrpCat.subsingleton_of_isZero h
  exact Subsingleton.elim _ _

/-- After refinement, a full Čech cochain with values in the target of an epimorphism of sheaves
lifts along it. -/
theorem exists_refinement_coefficientMap_eq {X : TopCat.{u}} [ParacompactSpace X] [T2Space X]
    {B C : TopCat.Sheaf AddCommGrpCat.{u} X} (f : B ⟶ C) [Epi f]
    (U : SetOpenCover X) (a : ℕ)
    (c : cochains U.family ((TopCat.Sheaf.forget AddCommGrpCat.{u} X).obj C) a) :
    ∃ (V : SetOpenCover X) (r : Refinement V.family U.family)
      (b : cochains V.family ((TopCat.Sheaf.forget AddCommGrpCat.{u} X).obj B) a),
      coefficientMap V.family ((TopCat.Sheaf.forget AddCommGrpCat.{u} X).map f) a b =
        refine r ((TopCat.Sheaf.forget AddCommGrpCat.{u} X).obj C) a c := by
  obtain ⟨V, r, hr⟩ :=
    SetOpenCover.exists_refinement_fullCech_refine_eq_zero_of_isLocallyZero_of_isZero_empty
      (TopCat.Sheaf.sectionQuotientPresheaf f) (TopCat.Sheaf.sectionQuotientPresheaf_isLocallyZero f)
      (TopCat.Sheaf.sectionQuotientPresheaf_empty_isZero f) U a
      (coefficientMap U.family (TopCat.Sheaf.sectionQuotientPresheafProjection f) a c)
  have hr' : coefficientMap V.family (TopCat.Sheaf.sectionQuotientPresheafProjection f) a
      (refine r C.obj a c) = 0 := by
    have e := DFunLike.congr_fun (refine_coefficientMap r C.obj a _
      (TopCat.Sheaf.sectionQuotientPresheafProjection f)) c
    exact e.symm.trans hr
  have hcomp : ∀ j, ∃ b, f.hom.app (op _) b = refine r C.obj a c j := fun j => by
    have hj := congrFun hr' j
    change QuotientAddGroup.mk' (AddMonoidHom.range (f.hom.app _).hom) (refine r C.obj a c j) = 0
      at hj
    exact (QuotientAddGroup.eq_zero_iff _).1 hj
  choose b hb using hcomp
  exact ⟨V, r, b, funext hb⟩

/-! ## Sectionwise short exact sequences of complexes of presheaves -/

/-- A sequence `K₁ → K₂ → K₃` of complexes of presheaves which is sectionwise left exact, whose
second map lifts full Čech cochains after refinement, and whose third term is bounded below. The
complexes of presheaves underlying a short exact sequence of bounded below complexes of sheaves
on a paracompact Hausdorff space form such a sequence. -/
structure IsSectionwiseShortExact {X : TopCat.{u}}
    {K₁ K₂ K₃ : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ} (f : K₁ ⟶ K₂) (g : K₂ ⟶ K₃) :
    Prop where
  /-- The first map is injective on sections. -/
  injective : ∀ (j : ℤ) (W : Opens X), Function.Injective ((f.f j).app (op W))
  /-- A section killed by the second map comes from the first term. -/
  exact : ∀ (j : ℤ) (W : Opens X) (y : (K₂.X j).obj (op W)), (g.f j).app (op W) y = 0 →
    ∃ x : (K₁.X j).obj (op W), (f.f j).app (op W) x = y
  /-- The two maps compose to zero on sections. -/
  zero : ∀ (j : ℤ) (W : Opens X) (x : (K₁.X j).obj (op W)), (g.f j).app (op W) ((f.f j).app (op W) x) = 0
  /-- After refinement, every full Čech cochain with values in the third term lifts. -/
  lift : ∀ (j : ℤ) (a : ℕ) (U : SetOpenCover X) (c : cochains U.family (K₃.X j) a),
    ∃ (V : SetOpenCover X) (r : Refinement V.family U.family) (b : cochains V.family (K₂.X j) a),
      coefficientMap V.family (g.f j) a b = refine r (K₃.X j) a c
  /-- The third term vanishes in low degrees. -/
  bounded : ∃ bound : ℤ, ∀ j, j < bound → ∀ (W : Opens X) (x : (K₃.X j).obj (op W)), x = 0

/-- The complexes of presheaves underlying a short exact sequence of complexes of sheaves on a
paracompact Hausdorff space, with bounded below third term, form a sectionwise short exact
sequence. -/
theorem isSectionwiseShortExact_of_shortExact {X : TopCat.{u}} [ParacompactSpace X] [T2Space X]
    {S : ShortComplex (CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ)} (hS : S.ShortExact)
    (bound : ℤ) (hbound : ∀ k, k < bound → IsZero (S.X₃.X k)) :
    IsSectionwiseShortExact (((TopCat.Sheaf.forget AddCommGrpCat.{u} X).mapHomologicalComplex (ComplexShape.up ℤ)).map S.f) (((TopCat.Sheaf.forget AddCommGrpCat.{u} X).mapHomologicalComplex (ComplexShape.up ℤ)).map S.g) where
  injective j W := sections_injective_of_shortExact (degreewise_shortExact hS j) W
  exact j W y hy := exists_sections_eq_of_shortExact (degreewise_shortExact hS j) W y hy
  zero j W x := by
    have e := congrArg (fun φ : S.X₁ ⟶ S.X₃ => (φ.f j).hom.app (op W) x) S.zero
    exact e
  lift j a U c := by
    have : Epi (S.g.f j) := (degreewise_shortExact hS j).epi_g
    exact exists_refinement_coefficientMap_eq (S.g.f j) U a c
  bounded := ⟨bound, fun j hj W x => eq_zero_of_isZero''
    (((TopCat.Sheaf.forget AddCommGrpCat.{u} X).map_isZero (hbound j hj)).obj (op W)) x⟩

section Generic

variable {X : TopCat.{u}} {K₁ K₂ K₃ : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ}
  {f : K₁ ⟶ K₂} {g : K₂ ⟶ K₃}

/-- Change of coefficients along the first map is injective on total cochains. -/
theorem IsSectionwiseShortExact.totalCoefficient_injective (hE : IsSectionwiseShortExact f g)
    (V : SetOpenCover X) (k : ℤ) : Function.Injective (totalCoefficient V.family f k) := by
  intro x y hxy
  refine DFinsupp.ext fun p => funext fun i => hE.injective (k - p) _ ?_
  have h := congrArg (fun t : totalTerm V.family K₂ k => t p i) hxy
  simp only [totalCoefficient_apply] at h
  exact h

/-- A total cochain killed by change of coefficients along the second map comes from the first
term. -/
theorem IsSectionwiseShortExact.exists_totalCoefficient_eq (hE : IsSectionwiseShortExact f g)
    (V : SetOpenCover X) (k : ℤ) (c : totalTerm V.family K₂ k)
    (hc : totalCoefficient V.family g k c = 0) :
    ∃ a : totalTerm V.family K₁ k, totalCoefficient V.family f k a = c := by
  classical
  have hcomp : ∀ (p : ℕ) (i : Fin (p + 1) → V.Index), (g.f (k - p)).app _ (c p i) = 0 := by
    intro p i
    have h := congrArg (fun t : totalTerm V.family K₃ k => t p i) hc
    simp only [totalCoefficient_apply] at h
    exact h
  let L : ∀ p : ℕ, cochains V.family (K₂.X (k - p)) p → cochains V.family (K₁.X (k - p)) p :=
    fun p y i => if h : ∃ t, (f.f (k - p)).app (op (IndexTuple.intersection V.family i)) t = y i
      then h.choose else 0
  have hL : ∀ (p : ℕ) (y : cochains V.family (K₂.X (k - p)) p) (i : Fin (p + 1) → V.Index),
      (∃ t, (f.f (k - p)).app (op (IndexTuple.intersection V.family i)) t = y i) →
      (f.f (k - p)).app _ (L p y i) = y i := by
    intro p y i h
    simp only [L, dif_pos h]
    exact h.choose_spec
  have hL0 : ∀ p, L p 0 = 0 := fun p => funext fun i =>
    hE.injective (k - p) _ ((hL p 0 i ⟨0, map_zero _⟩).trans (map_zero _).symm)
  refine ⟨DFinsupp.mapRange L hL0 c, DFinsupp.ext fun p => funext fun i => ?_⟩
  rw [totalCoefficient_apply, DFinsupp.mapRange_apply]
  exact hL p (c p) i (hE.exact (k - p) _ (c p i) (hcomp p i))

/-- The two coefficient maps compose to zero on total cochains. -/
theorem IsSectionwiseShortExact.totalCoefficient_totalCoefficient (hE : IsSectionwiseShortExact f g)
    (V : SetOpenCover X) (k : ℤ) (a : totalTerm V.family K₁ k) :
    totalCoefficient V.family g k (totalCoefficient V.family f k a) = 0 := by
  refine DFinsupp.ext fun p => funext fun i => ?_
  rw [totalCoefficient_apply, totalCoefficient_apply]
  exact hE.zero (k - p) _ (a p i)

/-- After refinement, every total cochain with values in the third term lifts along the second
map. The components are lifted one Čech degree at a time; only finitely many Čech degrees occur
since the third term is bounded below. -/
theorem IsSectionwiseShortExact.exists_refinement_totalCoefficient_eq
    (hE : IsSectionwiseShortExact f g) (k : ℤ) (U : SetOpenCover X) (z : totalTerm U.family K₃ k) :
    ∃ (V : SetOpenCover X) (r : Refinement V.family U.family) (b : totalTerm V.family K₂ k),
      totalCoefficient V.family g k b = refineTotal r K₃ k z := by
  obtain ⟨bound, hbound⟩ := hE.bounded
  have key : ∀ m : ℕ, ∃ (V : SetOpenCover X) (r : Refinement V.family U.family)
      (b : totalTerm V.family K₂ k), ∀ p, p < m →
        totalCoefficient V.family g k b p = refineTotal r K₃ k z p := by
    intro m
    induction m with
    | zero => exact ⟨U, Refinement.refl _, 0, fun p hp => absurd hp (Nat.not_lt_zero _)⟩
    | succ m ih =>
      obtain ⟨V, r, b, hb⟩ := ih
      obtain ⟨W, s, e, he⟩ := hE.lift (k - m) m V
        (refineTotal r K₃ k z m - totalCoefficient V.family g k b m)
      refine ⟨W, r.comp s, refineTotal s K₂ k b +
        DirectSum.of (fun p : ℕ => cochains W.family (K₂.X (k - p)) p) m e, fun p hp => ?_⟩
      rw [map_add, ← refineTotal_totalCoefficient, DirectSum.add_apply, refineTotal_apply,
        totalCoefficient_apply W.family g k (DirectSum.of _ m e) p, refineTotal_comp,
        refineTotal_apply s K₃ k (refineTotal r K₃ k z) p]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hp | rfl
      · rw [hb p hp, DirectSum.of_eq_of_ne _ _ _ (by omega), map_zero, add_zero]
      · rw [DirectSum.of_eq_same, he, map_sub, add_sub_cancel]
  obtain ⟨V, r, b, hb⟩ := key ((k - bound + 1).toNat)
  refine ⟨V, r, b, DFinsupp.ext fun p => ?_⟩
  by_cases hp : p < (k - bound + 1).toNat
  · exact hb p hp
  · funext i
    exact (hbound (k - p) (by omega) _ _).trans (hbound (k - p) (by omega) _ _).symm

end Generic

/-! ## Elements of cochain complexes of abelian groups -/

section Elements

variable {K L : CochainComplex AddCommGrpCat.{u} ℤ}

/-- A morphism of complexes commutes with the differentials, on elements. -/
theorem hom_f_d_apply (φ : K ⟶ L) (i j : ℤ) (x : K.X i) :
    φ.f j (K.d i j x) = L.d i j (φ.f i x) := by
  have e := ConcreteCategory.congr_hom (φ.comm i j) x
  simp only [ConcreteCategory.comp_apply] at e
  exact e.symm

/-- The differential squares to zero, on elements. -/
theorem d_d_apply (K : CochainComplex AddCommGrpCat.{u} ℤ) (i j k : ℤ) (x : K.X i) :
    K.d j k (K.d i j x) = 0 := by
  rw [← ConcreteCategory.comp_apply, K.d_comp_d]
  rfl

/-- The inclusion of the cycles is injective. -/
theorem iCycles_injective (K : CochainComplex AddCommGrpCat.{u} ℤ) (i : ℤ) :
    Function.Injective (K.iCycles i) :=
  (AddCommGrpCat.mono_iff_injective _).1 inferInstance

/-- Cycles are killed by the differential, on elements. -/
theorem d_iCycles_apply (K : CochainComplex AddCommGrpCat.{u} ℤ) (i j : ℤ) (z : K.cycles i) :
    K.d i j (K.iCycles i z) = 0 := by
  rw [← ConcreteCategory.comp_apply, K.iCycles_d]
  rfl

/-- An element killed by the differential is a cycle. -/
theorem exists_iCycles_eq (K : CochainComplex AddCommGrpCat.{u} ℤ) (i : ℤ) (x : K.X i)
    (hx : K.d i (i + 1) x = 0) : ∃ z : K.cycles i, K.iCycles i z = x := by
  have hx' : x ∈ AddMonoidHom.ker (K.sc i).g.hom := by
    change K.d i ((ComplexShape.up ℤ).next i) x = 0
    rw [CochainComplex.next]
    exact hx
  exact ⟨(K.sc i).abCyclesIso.inv ⟨x, hx'⟩, (K.sc i).abCyclesIso_inv_apply_iCycles ⟨x, hx'⟩⟩

/-- Two cycles differing by a boundary have the same homology class. -/
theorem homologyπ_eq_of_sub (K : CochainComplex AddCommGrpCat.{u} ℤ) (m i : ℤ) (z z' : K.cycles i)
    (w : K.X m) (h : K.iCycles i z - K.iCycles i z' = K.d m i w) :
    K.homologyπ i z = K.homologyπ i z' := by
  have e : z - z' = K.toCycles m i w := iCycles_injective K i (by
    rw [map_sub, h]
    have e' := ConcreteCategory.congr_hom (K.toCycles_i m i) w
    simp only [ConcreteCategory.comp_apply] at e'
    exact e'.symm)
  rw [← sub_eq_zero, ← map_sub, e, ← ConcreteCategory.comp_apply, K.toCycles_comp_homologyπ]
  rfl

/-- The map induced on homology by a morphism of complexes, on classes of cycles. -/
theorem homologyMap_homologyπ_apply (φ : K ⟶ L) (i : ℤ) (z : K.cycles i) :
    HomologicalComplex.homologyMap φ i (K.homologyπ i z) =
      L.homologyπ i (HomologicalComplex.cyclesMap φ i z) := by
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    HomologicalComplex.homologyπ_naturality]

/-- The map induced on cycles by a morphism of complexes, on elements. -/
theorem iCycles_cyclesMap_apply (φ : K ⟶ L) (i : ℤ) (z : K.cycles i) :
    L.iCycles i (HomologicalComplex.cyclesMap φ i z) = φ.f i (K.iCycles i z) := by
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    HomologicalComplex.cyclesMap_i]

end Elements

/-! ## Refinement maps on elements -/

section Refinements

variable {X : TopCat.{u}}

/-- Refinement along a composite refinement, on elements. -/
theorem refinementMap_comp_apply {U V W : SetOpenCover X} (r : Refinement V.family U.family)
    (s : Refinement W.family V.family) (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ)
    (n : ℤ) (x : (totalComplex U.family K).X n) :
    (refinementMap (r.comp s) K).f n x = (refinementMap s K).f n ((refinementMap r K).f n x) := by
  rw [← refinementMap_comp]
  rfl

/-- Refinement along the identity refinement, on elements. -/
theorem refinementMap_refl_apply (U : SetOpenCover X)
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) (n : ℤ)
    (x : (totalComplex U.family K).X n) :
    (refinementMap (Refinement.refl U.family) K).f n x = x := by
  rw [refinementMap_id]
  rfl

/-- Refinement commutes with change of coefficients, on elements. -/
theorem refinementMap_totalCoefficientMap_apply
    {K L : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ} (g : K ⟶ L)
    {U V : SetOpenCover X} (r : Refinement V.family U.family) (n : ℤ)
    (x : (totalComplex U.family K).X n) :
    (totalCoefficientMap g V).f n ((refinementMap r K).f n x) =
      (refinementMap r L).f n ((totalCoefficientMap g U).f n x) := by
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f,
    ← HomologicalComplex.comp_f, refinementMap_totalCoefficientMap]

/-- The class of a refined total cocycle in the refined total cohomology is the class of the
original cocycle. -/
theorem toRefinedTotal_homologyMap_refinementMap
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) (n : ℤ) {U V : SetOpenCover X}
    (r : Refinement V.family U.family) (x : (totalComplex U.family K).homology n) :
    toRefinedTotal K n V (HomologicalComplex.homologyMap (refinementMap r K) n x) =
      toRefinedTotal K n U x := by
  have hUV : U ≤ V := ⟨r⟩
  rw [← homologyMap_refinementMap_eq (SetOpenCover.refinementOfLE (homOfLE hUV).le) r]
  exact colimit.w_apply (cohomologySystem K n) (homOfLE hUV) x

/-- Two refinements of a total cocycle differ by a total coboundary. -/
theorem exists_refinementMap_sub_eq_d {U V : SetOpenCover X}
    (r s : Refinement V.family U.family) (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ)
    (m n : ℤ) (hmn : m + 1 = n) (z : (totalComplex U.family K).X n)
    (hz : (totalComplex U.family K).d n (n + 1) z = 0) :
    ∃ w : (totalComplex V.family K).X m,
      (refinementMap r K).f n z - (refinementMap s K).f n z = (totalComplex V.family K).d m n w := by
  let H := refinementHomotopy r K s
  have e := H.comm n
  rw [dNext_eq H.hom (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl),
    prevD_eq H.hom (show (ComplexShape.up ℤ).Rel m n from hmn)] at e
  refine ⟨H.hom n m z, ?_⟩
  have e' := ConcreteCategory.congr_hom e z
  simp only [AddCommGrpCat.hom_add_apply, ConcreteCategory.comp_apply] at e'
  rw [e', hz, map_zero, zero_add, add_sub_cancel_right]

end Refinements

/-! ## The connecting map of a sectionwise short exact sequence -/

section Generic

variable {X : TopCat.{u}} {K₁ K₂ K₃ : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ}
  {f : K₁ ⟶ K₂} {g : K₂ ⟶ K₃}

/-- Lift data for the connecting map: on a refinement `r : 𝒱 → 𝒰`, a total cochain `b` with
values in `K₂` lifting `r^* z`, and a total cochain `a` with values in `K₁` whose image is `D b`. -/
def IsBoundaryLift (f : K₁ ⟶ K₂) (g : K₂ ⟶ K₃) {U V : SetOpenCover X}
    (r : Refinement V.family U.family) (n : ℤ) (z : (totalComplex U.family K₃).X n)
    (b : (totalComplex V.family K₂).X n) (a : (totalComplex V.family K₁).X (n + 1)) : Prop :=
  (totalCoefficientMap g V).f n b = (refinementMap r K₃).f n z ∧
    (totalCoefficientMap f V).f (n + 1) a = (totalComplex V.family K₂).d n (n + 1) b

/-- Change of coefficients along the first map is injective on total complexes. -/
theorem IsSectionwiseShortExact.totalCoefficientMap_injective (hE : IsSectionwiseShortExact f g)
    (V : SetOpenCover X) (k : ℤ) : Function.Injective ((totalCoefficientMap f V).f k) :=
  hE.totalCoefficient_injective V k

/-- After refinement, every total cochain with values in the third term lifts along the second
map. -/
theorem IsSectionwiseShortExact.exists_refinement_totalCoefficientMap_eq
    (hE : IsSectionwiseShortExact f g) (k : ℤ) (U : SetOpenCover X)
    (z : (totalComplex U.family K₃).X k) :
    ∃ (V : SetOpenCover X) (r : Refinement V.family U.family) (b : (totalComplex V.family K₂).X k),
      (totalCoefficientMap g V).f k b = (refinementMap r K₃).f k z :=
  hE.exists_refinement_totalCoefficient_eq k U z

/-- A total cochain killed by change of coefficients along the second map comes from the first
term. -/
theorem IsSectionwiseShortExact.exists_totalCoefficientMap_eq (hE : IsSectionwiseShortExact f g)
    (V : SetOpenCover X) (k : ℤ) (c : (totalComplex V.family K₂).X k)
    (hc : (totalCoefficientMap g V).f k c = 0) :
    ∃ a : (totalComplex V.family K₁).X k, (totalCoefficientMap f V).f k a = c :=
  hE.exists_totalCoefficient_eq V k c hc

/-- The second component of lift data is a total cocycle. -/
theorem IsBoundaryLift.d_eq_zero (hE : IsSectionwiseShortExact f g) {U V : SetOpenCover X}
    {r : Refinement V.family U.family} {n : ℤ} {z : (totalComplex U.family K₃).X n}
    {b : (totalComplex V.family K₂).X n} {a : (totalComplex V.family K₁).X (n + 1)}
    (h : IsBoundaryLift f g r n z b a) : (totalComplex V.family K₁).d (n + 1) (n + 1 + 1) a = 0 := by
  apply hE.totalCoefficientMap_injective V (n + 1 + 1)
  rw [hom_f_d_apply, h.2, d_d_apply, map_zero]

/-- Lift data exists for every total cocycle, over a refinement of any given refinement. -/
theorem IsSectionwiseShortExact.exists_isBoundaryLift (hE : IsSectionwiseShortExact f g)
    {U : SetOpenCover X} (n : ℤ) (z : (totalComplex U.family K₃).X n)
    (hz : (totalComplex U.family K₃).d n (n + 1) z = 0) (V₀ : SetOpenCover X)
    (r₀ : Refinement V₀.family U.family) :
    ∃ (V : SetOpenCover X) (s : Refinement V.family V₀.family) (b : (totalComplex V.family K₂).X n)
      (a : (totalComplex V.family K₁).X (n + 1)), IsBoundaryLift f g (r₀.comp s) n z b a := by
  obtain ⟨V, s, b, hb⟩ := hE.exists_refinement_totalCoefficientMap_eq n V₀
    ((refinementMap r₀ K₃).f n z)
  have hb' : (totalCoefficientMap g V).f n b = (refinementMap (r₀.comp s) K₃).f n z := by
    rw [refinementMap_comp_apply]
    exact hb
  have hdb : (totalCoefficientMap g V).f (n + 1) ((totalComplex V.family K₂).d n (n + 1) b) = 0 := by
    rw [hom_f_d_apply, hb', ← hom_f_d_apply, hz, map_zero]
  obtain ⟨a, ha⟩ := hE.exists_totalCoefficientMap_eq V (n + 1) _ hdb
  exact ⟨V, s, b, a, hb', ha⟩

/-- Lift data pulls back along a further refinement. -/
theorem IsBoundaryLift.refine {U V W : SetOpenCover X} {r : Refinement V.family U.family} {n : ℤ}
    {z : (totalComplex U.family K₃).X n} {b : (totalComplex V.family K₂).X n}
    {a : (totalComplex V.family K₁).X (n + 1)} (h : IsBoundaryLift f g r n z b a)
    (s : Refinement W.family V.family) :
    IsBoundaryLift f g (r.comp s) n z ((refinementMap s K₂).f n b)
      ((refinementMap s K₁).f (n + 1) a) := by
  constructor
  · rw [refinementMap_totalCoefficientMap_apply, h.1, refinementMap_comp_apply]
  · rw [refinementMap_totalCoefficientMap_apply, h.2, hom_f_d_apply]

/-- Lift data is additive. -/
theorem IsBoundaryLift.add {U V : SetOpenCover X} {r : Refinement V.family U.family} {n : ℤ}
    {z z' : (totalComplex U.family K₃).X n} {b b' : (totalComplex V.family K₂).X n}
    {a a' : (totalComplex V.family K₁).X (n + 1)} (h : IsBoundaryLift f g r n z b a)
    (h' : IsBoundaryLift f g r n z' b' a') : IsBoundaryLift f g r n (z + z') (b + b') (a + a') :=
  ⟨by rw [map_add, map_add, h.1, h'.1], by rw [map_add, map_add, h.2, h'.2]⟩

/-- Lift data for a refined cocycle is lift data for the original cocycle. -/
theorem IsBoundaryLift.of_refinementMap {U U' V : SetOpenCover X}
    (ρ : Refinement U'.family U.family) {r : Refinement V.family U'.family} {n : ℤ}
    {z : (totalComplex U.family K₃).X n} {b : (totalComplex V.family K₂).X n}
    {a : (totalComplex V.family K₁).X (n + 1)}
    (h : IsBoundaryLift f g r n ((refinementMap ρ K₃).f n z) b a) :
    IsBoundaryLift f g (ρ.comp r) n z b a :=
  ⟨by rw [h.1, refinementMap_comp_apply], h.2⟩

/-- **Independence of the lift data.** Two lifts of the same total cocycle, on two refinements,
give the same refined total cohomology class: on a common refinement they differ, up to the
coboundary relating the two refinements of the cocycle, by the image of a total cochain with values
in `K₁`, whose differential relates the two classes. -/
theorem IsSectionwiseShortExact.toRefinedTotal_eq_of_isBoundaryLift (hE : IsSectionwiseShortExact f g)
    {U : SetOpenCover X} {n : ℤ} {z : (totalComplex U.family K₃).X n}
    (hz : (totalComplex U.family K₃).d n (n + 1) z = 0) {V V' : SetOpenCover X}
    {r : Refinement V.family U.family} {r' : Refinement V'.family U.family}
    {b : (totalComplex V.family K₂).X n} {a : (totalComplex V.family K₁).X (n + 1)}
    {b' : (totalComplex V'.family K₂).X n} {a' : (totalComplex V'.family K₁).X (n + 1)}
    (h : IsBoundaryLift f g r n z b a) (h' : IsBoundaryLift f g r' n z b' a')
    (za : (totalComplex V.family K₁).cycles (n + 1))
    (hza : (totalComplex V.family K₁).iCycles (n + 1) za = a)
    (za' : (totalComplex V'.family K₁).cycles (n + 1))
    (hza' : (totalComplex V'.family K₁).iCycles (n + 1) za' = a') :
    toRefinedTotal K₁ (n + 1) V ((totalComplex V.family K₁).homologyπ (n + 1) za) =
      toRefinedTotal K₁ (n + 1) V' ((totalComplex V'.family K₁).homologyπ (n + 1) za') := by
  let s := SetOpenCover.commonRefinementLeft V V'
  let s' := SetOpenCover.commonRefinementRight V V'
  obtain ⟨w, hw⟩ := exists_refinementMap_sub_eq_d (r.comp s) (r'.comp s') K₃ (n - 1) n (by omega)
    z hz
  obtain ⟨W', t, c, hc⟩ := hE.exists_refinement_totalCoefficientMap_eq (n - 1) _ w
  have h₁ := (h.refine s).refine t
  have h₂ := (h'.refine s').refine t
  have hβ : (totalCoefficientMap g W').f n
      ((refinementMap t K₂).f n ((refinementMap s K₂).f n b) -
        (refinementMap t K₂).f n ((refinementMap s' K₂).f n b') -
        (totalComplex W'.family K₂).d (n - 1) n c) = 0 := by
    rw [map_sub, map_sub, h₁.1, h₂.1, hom_f_d_apply, hc, ← hom_f_d_apply, ← hw, map_sub,
      refinementMap_comp_apply (r.comp s) t, refinementMap_comp_apply (r'.comp s') t, sub_self]
  obtain ⟨γ, hγ⟩ := hE.exists_totalCoefficientMap_eq W' n _ hβ
  have hγ' : (refinementMap t K₁).f (n + 1) ((refinementMap s K₁).f (n + 1) a) -
      (refinementMap t K₁).f (n + 1) ((refinementMap s' K₁).f (n + 1) a') =
        (totalComplex W'.family K₁).d n (n + 1) γ := by
    apply hE.totalCoefficientMap_injective W' (n + 1)
    rw [map_sub, h₁.2, h₂.2, hom_f_d_apply, hγ, map_sub, map_sub, d_d_apply, sub_zero]
  have key : ∀ {V₀ : SetOpenCover X} (ρ : Refinement W'.family V₀.family)
      (x : (totalComplex V₀.family K₁).cycles (n + 1)),
      toRefinedTotal K₁ (n + 1) V₀ ((totalComplex V₀.family K₁).homologyπ (n + 1) x) =
        toRefinedTotal K₁ (n + 1) W' ((totalComplex W'.family K₁).homologyπ (n + 1)
          (HomologicalComplex.cyclesMap (refinementMap ρ K₁) (n + 1) x)) := by
    intro V₀ ρ x
    rw [← homologyMap_homologyπ_apply, toRefinedTotal_homologyMap_refinementMap]
  rw [key (s.comp t) za, key (s'.comp t) za']
  refine congrArg _ (homologyπ_eq_of_sub _ n (n + 1) _ _ γ ?_)
  rw [iCycles_cyclesMap_apply, iCycles_cyclesMap_apply, hza, hza', refinementMap_comp_apply,
    refinementMap_comp_apply]
  exact hγ'

/-- Every total cocycle has a connecting class: the class of the second component of any lift
data. -/
theorem IsSectionwiseShortExact.exists_boundaryValue (hE : IsSectionwiseShortExact f g)
    {U : SetOpenCover X} (n : ℤ) (z : (totalComplex U.family K₃).X n)
    (hz : (totalComplex U.family K₃).d n (n + 1) z = 0) :
    ∃ c : refinedTotalCohomology K₁ (n + 1), ∀ (V : SetOpenCover X)
      (r : Refinement V.family U.family) (b : (totalComplex V.family K₂).X n)
      (a : (totalComplex V.family K₁).X (n + 1)), IsBoundaryLift f g r n z b a →
      ∀ za : (totalComplex V.family K₁).cycles (n + 1),
        (totalComplex V.family K₁).iCycles (n + 1) za = a →
        toRefinedTotal K₁ (n + 1) V ((totalComplex V.family K₁).homologyπ (n + 1) za) = c := by
  obtain ⟨V, s, b, a, h⟩ := hE.exists_isBoundaryLift n z hz U (Refinement.refl _)
  obtain ⟨za, hza⟩ := exists_iCycles_eq _ (n + 1) a (h.d_eq_zero hE)
  exact ⟨_, fun V' r' b' a' h' za' hza' =>
    hE.toRefinedTotal_eq_of_isBoundaryLift hz h' h za' hza' za hza⟩

/-- The connecting class of a total cocycle. -/
def IsSectionwiseShortExact.boundaryValue (hE : IsSectionwiseShortExact f g) (n : ℤ)
    (U : SetOpenCover X) (z : (totalComplex U.family K₃).cycles n) :
    refinedTotalCohomology K₁ (n + 1) :=
  Classical.choose (hE.exists_boundaryValue n _ (d_iCycles_apply _ n (n + 1) z))

/-- The connecting class of a total cocycle is the class of the second component of any lift
data. -/
theorem IsSectionwiseShortExact.boundaryValue_eq (hE : IsSectionwiseShortExact f g) {n : ℤ}
    {U : SetOpenCover X} (z : (totalComplex U.family K₃).cycles n) {V : SetOpenCover X}
    (r : Refinement V.family U.family) (b : (totalComplex V.family K₂).X n)
    (a : (totalComplex V.family K₁).X (n + 1))
    (h : IsBoundaryLift f g r n ((totalComplex U.family K₃).iCycles n z) b a)
    (za : (totalComplex V.family K₁).cycles (n + 1))
    (hza : (totalComplex V.family K₁).iCycles (n + 1) za = a) :
    hE.boundaryValue n U z =
      toRefinedTotal K₁ (n + 1) V ((totalComplex V.family K₁).homologyπ (n + 1) za) :=
  (Classical.choose_spec (hE.exists_boundaryValue n _ (d_iCycles_apply _ n (n + 1) z))
    V r b a h za hza).symm

/-- The connecting class of a total coboundary vanishes. -/
theorem IsSectionwiseShortExact.boundaryValue_eq_zero (hE : IsSectionwiseShortExact f g) {n : ℤ}
    {U : SetOpenCover X} (z : (totalComplex U.family K₃).cycles n) (m : ℤ)
    (w : (totalComplex U.family K₃).X m)
    (hzw : (totalComplex U.family K₃).iCycles n z = (totalComplex U.family K₃).d m n w) :
    hE.boundaryValue n U z = 0 := by
  obtain ⟨V, s, c, hc⟩ := hE.exists_refinement_totalCoefficientMap_eq m U w
  have h : IsBoundaryLift f g s n ((totalComplex U.family K₃).iCycles n z)
      ((totalComplex V.family K₂).d m n c) 0 :=
    ⟨by rw [hom_f_d_apply, hc, ← hom_f_d_apply, hzw], by rw [map_zero, d_d_apply]⟩
  rw [hE.boundaryValue_eq z s _ 0 h 0 (map_zero _), map_zero, map_zero]

/-- The connecting map on total cocycles of one cover. -/
def IsSectionwiseShortExact.coverBoundaryCycles (hE : IsSectionwiseShortExact f g) (n : ℤ)
    (U : SetOpenCover X) :
    (totalComplex U.family K₃).cycles n ⟶ refinedTotalCohomology K₁ (n + 1) :=
  AddCommGrpCat.ofHom
    { toFun := fun z : (totalComplex U.family K₃).cycles n => hE.boundaryValue n U z
      map_zero' := hE.boundaryValue_eq_zero 0 n 0 (by rw [map_zero, map_zero])
      map_add' := fun (z₁ z₂ : (totalComplex U.family K₃).cycles n) => by
        obtain ⟨V₁, s₁, b₁, a₁, h₁⟩ := hE.exists_isBoundaryLift n _
          (d_iCycles_apply _ n (n + 1) z₁) U (Refinement.refl _)
        obtain ⟨V₂, s₂, b₂, a₂, h₂⟩ := hE.exists_isBoundaryLift n _
          (d_iCycles_apply _ n (n + 1) z₂) V₁ ((Refinement.refl _).comp s₁)
        have h₁' := h₁.refine s₂
        have h₁₂ : IsBoundaryLift f g (((Refinement.refl _).comp s₁).comp s₂) n
            ((totalComplex U.family K₃).iCycles n (z₁ + z₂))
            ((refinementMap s₂ K₂).f n b₁ + b₂) ((refinementMap s₂ K₁).f (n + 1) a₁ + a₂) :=
          (congrArg (fun t : (totalComplex U.family K₃).X n => IsBoundaryLift f g
            (((Refinement.refl _).comp s₁).comp s₂) n t ((refinementMap s₂ K₂).f n b₁ + b₂)
            ((refinementMap s₂ K₁).f (n + 1) a₁ + a₂)) (map_add _ z₁ z₂)).mpr (h₁'.add h₂)
        obtain ⟨za₁, hza₁⟩ := exists_iCycles_eq _ (n + 1) _ (h₁'.d_eq_zero hE)
        obtain ⟨za₂, hza₂⟩ := exists_iCycles_eq _ (n + 1) _ (h₂.d_eq_zero hE)
        refine (hE.boundaryValue_eq (z₁ + z₂) _ _ _ h₁₂ (za₁ + za₂)
          (by rw [map_add, hza₁, hza₂])).trans ?_
        rw [hE.boundaryValue_eq z₁ _ _ _ h₁' za₁ hza₁, hE.boundaryValue_eq z₂ _ _ _ h₂ za₂ hza₂,
          map_add, map_add] }

/-- The connecting map on the total cohomology of one cover. -/
def IsSectionwiseShortExact.coverBoundary (hE : IsSectionwiseShortExact f g) (n : ℤ)
    (U : SetOpenCover X) :
    (totalComplex U.family K₃).homology n ⟶ refinedTotalCohomology K₁ (n + 1) :=
  ((totalComplex U.family K₃).sc n).descHomology (hE.coverBoundaryCycles n U) (by
    apply AddCommGrpCat.hom_ext
    refine AddMonoidHom.ext fun x => ?_
    change hE.boundaryValue n U (((totalComplex U.family K₃).sc n).toCycles x) = 0
    refine hE.boundaryValue_eq_zero _ _ x ?_
    have e := ConcreteCategory.congr_hom (((totalComplex U.family K₃).sc n).toCycles_i) x
    exact e)

/-- The connecting map of one cover on the class of a total cocycle. -/
theorem IsSectionwiseShortExact.coverBoundary_homologyπ (hE : IsSectionwiseShortExact f g)
    (n : ℤ) (U : SetOpenCover X) (z : (totalComplex U.family K₃).cycles n) :
    hE.coverBoundary n U ((totalComplex U.family K₃).homologyπ n z) = hE.boundaryValue n U z :=
  ConcreteCategory.congr_hom
    (((totalComplex U.family K₃).sc n).π_descHomology (hE.coverBoundaryCycles n U) _) z

/-- The connecting maps of the covers are compatible with refinement. -/
theorem IsSectionwiseShortExact.coverBoundary_naturality (hE : IsSectionwiseShortExact f g)
    (n : ℤ) {U U' : SetOpenCover X} (ρ : Refinement U'.family U.family) :
    HomologicalComplex.homologyMap (refinementMap ρ K₃) n ≫ hE.coverBoundary n U' =
      hE.coverBoundary n U := by
  apply AddCommGrpCat.hom_ext
  refine AddMonoidHom.ext fun x => ?_
  obtain ⟨z, rfl⟩ := (AddCommGrpCat.epi_iff_surjective _).1
    (inferInstance : Epi ((totalComplex U.family K₃).homologyπ n)) x
  change hE.coverBoundary n U' (HomologicalComplex.homologyMap (refinementMap ρ K₃) n
    ((totalComplex U.family K₃).homologyπ n z)) = _
  rw [homologyMap_homologyπ_apply, coverBoundary_homologyπ, coverBoundary_homologyπ]
  obtain ⟨V, s, b, a, h⟩ := hE.exists_isBoundaryLift n _
    (d_iCycles_apply _ n (n + 1) (HomologicalComplex.cyclesMap (refinementMap ρ K₃) n z)) U'
    (Refinement.refl _)
  obtain ⟨za, hza⟩ := exists_iCycles_eq _ (n + 1) a (h.d_eq_zero hE)
  have h' : IsBoundaryLift f g (ρ.comp ((Refinement.refl _).comp s)) n
      ((totalComplex U.family K₃).iCycles n z) b a := by
    rw [iCycles_cyclesMap_apply] at h
    exact h.of_refinementMap ρ
  rw [hE.boundaryValue_eq _ _ _ _ h za hza, hE.boundaryValue_eq _ _ _ _ h' za hza]

/-- The cocone of the connecting maps of the covers. -/
def IsSectionwiseShortExact.boundaryCocone (hE : IsSectionwiseShortExact f g) (n : ℤ) :
    Cocone (cohomologySystem K₃ n) where
  pt := refinedTotalCohomology K₁ (n + 1)
  ι :=
    { app := fun U => hE.coverBoundary n U
      naturality := fun _ _ h =>
        (hE.coverBoundary_naturality n (SetOpenCover.refinementOfLE h.le)).trans
          (Category.comp_id _).symm }

/-- The connecting map `H^n_ref(K₃) → H^{n+1}_ref(K₁)` of refined total cohomology. -/
def IsSectionwiseShortExact.totalBoundary (hE : IsSectionwiseShortExact f g) (n : ℤ) :
    refinedTotalCohomology K₃ n ⟶ refinedTotalCohomology K₁ (n + 1) :=
  colimit.desc (cohomologySystem K₃ n) (hE.boundaryCocone n)

/-- On one cover the connecting map of refined total cohomology is the connecting map of the
cover. -/
theorem IsSectionwiseShortExact.toRefinedTotal_comp_totalBoundary (hE : IsSectionwiseShortExact f g)
    (n : ℤ) (U : SetOpenCover X) :
    toRefinedTotal K₃ n U ≫ hE.totalBoundary n = hE.coverBoundary n U :=
  colimit.ι_desc _ _

/-- The connecting map of refined total cohomology sends the class of a total cocycle to the
class of the second component of any lift data. -/
theorem IsSectionwiseShortExact.totalBoundary_apply_of_isBoundaryLift
    (hE : IsSectionwiseShortExact f g) {n : ℤ} {U : SetOpenCover X}
    (z : (totalComplex U.family K₃).cycles n) {V : SetOpenCover X}
    (r : Refinement V.family U.family) (b : (totalComplex V.family K₂).X n)
    (a : (totalComplex V.family K₁).X (n + 1))
    (h : IsBoundaryLift f g r n ((totalComplex U.family K₃).iCycles n z) b a)
    (za : (totalComplex V.family K₁).cycles (n + 1))
    (hza : (totalComplex V.family K₁).iCycles (n + 1) za = a) :
    hE.totalBoundary n (toRefinedTotal K₃ n U ((totalComplex U.family K₃).homologyπ n z)) =
      toRefinedTotal K₁ (n + 1) V ((totalComplex V.family K₁).homologyπ (n + 1) za) := by
  rw [← ConcreteCategory.comp_apply, toRefinedTotal_comp_totalBoundary, coverBoundary_homologyπ,
    hE.boundaryValue_eq z r b a h za hza]

end Generic

/-! ## The connecting map for a short exact sequence of complexes of sheaves -/

/-- The connecting map `H^n_ref(S.X₃) → H^{n+1}_ref(S.X₁)` of refined total cohomology for a
short exact sequence `0 → X₁ → X₂ → X₃ → 0` of bounded below complexes of sheaves on a compact
Hausdorff space. A total cocycle `z` lifts after refinement to a total cochain `b` with values in
`X₂`; its total differential is the image of a total cocycle `a` with values in `X₁`, and `[z]`
goes to the refined class of `[a]`. -/
def refinedTotalBoundary {X : TopCat.{u}} [CompactSpace X] [T2Space X] (S : ShortComplex (CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ)) (hS : S.ShortExact)
    (bound : ℤ) (hbound : ∀ k, k < bound → IsZero (S.X₁.X k) ∧ IsZero (S.X₂.X k) ∧ IsZero (S.X₃.X k)) (n : ℤ) :
    refinedTotalCohomology (underlyingComplex S.X₃) n ⟶
      refinedTotalCohomology (underlyingComplex S.X₁) (n + 1) :=
  (isSectionwiseShortExact_of_shortExact hS bound (fun k hk => (hbound k hk).2.2)).totalBoundary n

/-- On one cover the connecting map of refined total cohomology is the connecting map of the
cover. -/
theorem toRefinedTotal_comp_refinedTotalBoundary {X : TopCat.{u}} [CompactSpace X] [T2Space X]
    (S : ShortComplex (CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ)) (hS : S.ShortExact)
    (bound : ℤ)
    (hbound : ∀ k, k < bound → IsZero (S.X₁.X k) ∧ IsZero (S.X₂.X k) ∧ IsZero (S.X₃.X k))
    (n : ℤ) (U : SetOpenCover X) :
    toRefinedTotal (underlyingComplex S.X₃) n U ≫ refinedTotalBoundary S hS bound hbound n =
      (isSectionwiseShortExact_of_shortExact hS bound
        (fun k hk => (hbound k hk).2.2)).coverBoundary n U :=
  (isSectionwiseShortExact_of_shortExact hS bound
    (fun k hk => (hbound k hk).2.2)).toRefinedTotal_comp_totalBoundary n U

/-- The connecting map of refined total cohomology sends the class of a total cocycle `z` to the
refined class of `a`, for any lift data `(b, a)` of `z` on any refinement. -/
theorem refinedTotalBoundary_apply_of_isBoundaryLift {X : TopCat.{u}} [CompactSpace X] [T2Space X]
    (S : ShortComplex (CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ)) (hS : S.ShortExact)
    (bound : ℤ)
    (hbound : ∀ k, k < bound → IsZero (S.X₁.X k) ∧ IsZero (S.X₂.X k) ∧ IsZero (S.X₃.X k))
    (n : ℤ) {U : SetOpenCover X} (z : (totalComplex U.family (underlyingComplex S.X₃)).cycles n)
    {V : SetOpenCover X} (r : Refinement V.family U.family)
    (b : (totalComplex V.family (underlyingComplex S.X₂)).X n)
    (a : (totalComplex V.family (underlyingComplex S.X₁)).X (n + 1))
    (h : IsBoundaryLift (((TopCat.Sheaf.forget AddCommGrpCat.{u} X).mapHomologicalComplex (ComplexShape.up ℤ)).map S.f) (((TopCat.Sheaf.forget AddCommGrpCat.{u} X).mapHomologicalComplex (ComplexShape.up ℤ)).map S.g) r n ((totalComplex U.family (underlyingComplex S.X₃)).iCycles n z) b a)
    (za : (totalComplex V.family (underlyingComplex S.X₁)).cycles (n + 1))
    (hza : (totalComplex V.family (underlyingComplex S.X₁)).iCycles (n + 1) za = a) :
    refinedTotalBoundary S hS bound hbound n
        (toRefinedTotal (underlyingComplex S.X₃) n U
          ((totalComplex U.family (underlyingComplex S.X₃)).homologyπ n z)) =
      toRefinedTotal (underlyingComplex S.X₁) (n + 1) V
        ((totalComplex V.family (underlyingComplex S.X₁)).homologyπ (n + 1) za) :=
  (isSectionwiseShortExact_of_shortExact hS bound
    (fun k hk => (hbound k hk).2.2)).totalBoundary_apply_of_isBoundaryLift z r b a h za hza

set_option linter.unusedVariables false in
/-- The representative formula: if a total cocycle `z` on `𝒰` lifts to `b` on `𝒰` itself and
`D b` is the image of `a`, the connecting map sends `[z]` to the refined class of `[a]`. -/
theorem refinedTotalBoundary_representative {X : TopCat.{u}} [CompactSpace X] [T2Space X] (S : ShortComplex (CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ)) (hS : S.ShortExact)
    (bound : ℤ) (hbound : ∀ k, k < bound → IsZero (S.X₁.X k) ∧ IsZero (S.X₂.X k) ∧ IsZero (S.X₃.X k)) (n : ℤ)
    (U : TopologicalSpace.OpenCover.SetOpenCover X)
    (z : (totalComplex U.family (underlyingComplex S.X₃)).X n)
    (hz : (totalComplex U.family (underlyingComplex S.X₃)).d n (n + 1) z = 0)
    (b : (totalComplex U.family (underlyingComplex S.X₂)).X n)
    (hb : (totalCoefficientMap
      (((TopCat.Sheaf.forget AddCommGrpCat.{u} X).mapHomologicalComplex (ComplexShape.up ℤ)).map S.g) U).f n b = z)
    (a : (totalComplex U.family (underlyingComplex S.X₁)).X (n + 1))
    (ha : (totalCoefficientMap
      (((TopCat.Sheaf.forget AddCommGrpCat.{u} X).mapHomologicalComplex (ComplexShape.up ℤ)).map S.f) U).f (n + 1) a =
      (totalComplex U.family (underlyingComplex S.X₂)).d n (n + 1) b)
    (za : (totalComplex U.family (underlyingComplex S.X₁)).cycles (n + 1))
    (hza : (totalComplex U.family (underlyingComplex S.X₁)).iCycles (n + 1) za = a)
    (zz : (totalComplex U.family (underlyingComplex S.X₃)).cycles n)
    (hzz : (totalComplex U.family (underlyingComplex S.X₃)).iCycles n zz = z) :
    refinedTotalBoundary S hS bound hbound n
      (toRefinedTotal (underlyingComplex S.X₃) n U
        ((totalComplex U.family (underlyingComplex S.X₃)).homologyπ n zz)) =
    toRefinedTotal (underlyingComplex S.X₁) (n + 1) U
      ((totalComplex U.family (underlyingComplex S.X₁)).homologyπ (n + 1) za) :=
  refinedTotalBoundary_apply_of_isBoundaryLift S hS bound hbound n zz (Refinement.refl U.family) b a
    ⟨(hb.trans hzz.symm).trans (refinementMap_refl_apply U _ n _).symm, ha⟩ za hza

section Connecting

/-- The identity functor, regarded as the forgetful functor of abelian groups. -/
@[reducible] private def selfForget' : HasForget₂ AddCommGrpCat.{u} AddCommGrpCat.{u} where
  forget₂ := 𝟭 _
  forget_comp := rfl

attribute [local instance] selfForget'

private theorem selfForget'_additive : (forget₂ AddCommGrpCat.{u} AddCommGrpCat.{u}).Additive :=
  inferInstanceAs (𝟭 AddCommGrpCat.{u}).Additive

attribute [local instance] selfForget'_additive

private theorem selfForget'_preservesHomology :
    (forget₂ AddCommGrpCat.{u} AddCommGrpCat.{u}).PreservesHomology :=
  inferInstanceAs (𝟭 AddCommGrpCat.{u}).PreservesHomology

attribute [local instance] selfForget'_preservesHomology

/-- The connecting map of a short exact sequence of cochain complexes of abelian groups on the
class of a cycle `z`: if `b` lifts `z` and `D b` is the image of the cycle `a`, the class of `z`
goes to the class of `a`. -/
theorem shortExact_δ_homologyπ {T : ShortComplex (CochainComplex AddCommGrpCat.{u} ℤ)}
    (hT : T.ShortExact) (n : ℤ) (z : T.X₃.cycles n) (b : T.X₂.X n) (a : T.X₁.cycles (n + 1))
    (hb : T.g.f n b = T.X₃.iCycles n z)
    (ha : T.f.f (n + 1) (T.X₁.iCycles (n + 1) a) = T.X₂.d n (n + 1) b) :
    hT.δ n (n + 1) rfl (T.X₃.homologyπ n z) = T.X₁.homologyπ (n + 1) a := by
  have h := hT.δ_apply n (n + 1) rfl (T.X₃.iCycles n z) (d_iCycles_apply _ n (n + 1) z) b hb
    (T.X₁.iCycles (n + 1) a) ha (n + 1 + 1) (CochainComplex.next ℤ (n + 1))
  have e₃ : T.X₃.cyclesMk (C := AddCommGrpCat.{u}) (T.X₃.iCycles n z) (n + 1)
      ((ComplexShape.up ℤ).next_eq' rfl) (d_iCycles_apply _ n (n + 1) z) = z :=
    iCycles_injective _ n (HomologicalComplex.i_cyclesMk T.X₃ (C := AddCommGrpCat.{u}) _ _ _ _)
  have e₁ : T.X₁.cyclesMk (C := AddCommGrpCat.{u}) (T.X₁.iCycles (n + 1) a) (n + 1 + 1)
      (CochainComplex.next ℤ (n + 1))
      (ShortComplex.ShortExact.d_eq_zero_of_f_eq_d_apply hT _ _ b _ ha _) = a :=
    iCycles_injective _ (n + 1)
      (HomologicalComplex.i_cyclesMk T.X₁ (C := AddCommGrpCat.{u}) _ _ _ _)
  rw [e₃, e₁] at h
  exact h

end Connecting

/-- The connecting maps of two short exact sequences of cochain complexes of abelian groups
related by a morphism which is an isomorphism on the homology of the outer terms. -/
theorem δ_inv_naturality {S₁ S₂ : ShortComplex (CochainComplex AddCommGrpCat.{u} ℤ)} (φ : S₁ ⟶ S₂)
    (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact) (n : ℤ)
    (h₁ : IsIso (HomologicalComplex.homologyMap φ.τ₁ (n + 1)))
    (h₃ : IsIso (HomologicalComplex.homologyMap φ.τ₃ n)) :
    inv (HomologicalComplex.homologyMap φ.τ₃ n) ≫ hS₁.δ n (n + 1) rfl =
      hS₂.δ n (n + 1) rfl ≫ inv (HomologicalComplex.homologyMap φ.τ₁ (n + 1)) := by
  rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv]
  exact HomologicalComplex.HomologySequence.δ_naturality φ hS₁ hS₂ n (n + 1) rfl

section Generic

variable {X : TopCat.{u}} {K₁ K₂ K₃ : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ}
  {f : K₁ ⟶ K₂} {g : K₂ ⟶ K₃}

/-- Change of coefficients along two composites agreeing as morphisms of complexes, on
elements. -/
theorem totalCoefficientMap_apply_of_comp_eq
    {L₁ L₂ L₃ : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ}
    {φ₁ : K₁ ⟶ L₁} {ψ₁ : L₁ ⟶ L₃} {φ₂ : K₁ ⟶ L₂} {ψ₂ : L₂ ⟶ L₃} (h : φ₁ ≫ ψ₁ = φ₂ ≫ ψ₂)
    (V : SetOpenCover X) (k : ℤ) (x : (totalComplex V.family K₁).X k) :
    (totalCoefficientMap ψ₁ V).f k ((totalCoefficientMap φ₁ V).f k x) =
      (totalCoefficientMap ψ₂ V).f k ((totalCoefficientMap φ₂ V).f k x) := by
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f,
    ← HomologicalComplex.comp_f, ← totalCoefficientMap_comp, ← totalCoefficientMap_comp, h]

/-- The sequence of total complexes `Tot C(𝒱, K₁) → Tot C(𝒱, K₂) → Tot C(𝒱, K₃)` of a
sectionwise short exact sequence. -/
def IsSectionwiseShortExact.totalSequence (hE : IsSectionwiseShortExact f g) (V : SetOpenCover X) :
    ShortComplex (CochainComplex AddCommGrpCat.{u} ℤ) :=
  ShortComplex.mk (totalCoefficientMap f V) (totalCoefficientMap g V) (by
    apply HomologicalComplex.hom_ext
    intro k
    apply AddCommGrpCat.hom_ext
    refine AddMonoidHom.ext fun x => ?_
    exact hE.totalCoefficient_totalCoefficient V k x)

/-- If the second map has a degreewise section, the sequence of total complexes is short exact. -/
theorem IsSectionwiseShortExact.totalSequence_shortExact (hE : IsSectionwiseShortExact f g)
    (σ : ∀ j, K₃.X j ⟶ K₂.X j) (hσ : ∀ j, σ j ≫ g.f j = 𝟙 _) (V : SetOpenCover X) :
    (hE.totalSequence V).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro k
  have hmono : Mono ((hE.totalSequence V).map
      (HomologicalComplex.eval AddCommGrpCat.{u} (ComplexShape.up ℤ) k)).f :=
    (AddCommGrpCat.mono_iff_injective _).2 (hE.totalCoefficientMap_injective V k)
  have hepi : Epi ((hE.totalSequence V).map
      (HomologicalComplex.eval AddCommGrpCat.{u} (ComplexShape.up ℤ) k)).g := by
    refine (AddCommGrpCat.epi_iff_surjective _).2 fun (c : totalTerm V.family K₃ k) => ?_
    refine ⟨DFinsupp.mapRange (fun p => coefficientMap V.family (σ (k - p)) p)
      (fun p => map_zero _) c, DFinsupp.ext fun p => funext fun i => ?_⟩
    change totalCoefficient V.family g k _ p i = c p i
    rw [totalCoefficient_apply, DFinsupp.mapRange_apply]
    have e := congrArg (fun φ => φ.app (op (IndexTuple.intersection V.family i)) (c p i))
      (hσ (k - p))
    exact e
  refine ShortComplex.ShortExact.mk' ?_ hmono hepi
  refine (ShortComplex.ab_exact_iff _).2 fun y hy => ?_
  exact hE.exists_totalCoefficientMap_eq V k y hy

/-- **The connecting map of total complexes on representatives.** For a morphism of sectionwise
short exact sequences `K → L` with `L` degreewise split, and lift data `(b, a)` of a total cocycle
`z` on a refinement `𝒱`, the connecting map of `Tot C(𝒱, L)` sends the class of the image of
`z` to the class of the image of `a`. -/
theorem IsSectionwiseShortExact.totalSequence_δ_of_isBoundaryLift
    {L₁ L₂ L₃ : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ}
    {f' : L₁ ⟶ L₂} {g' : L₂ ⟶ L₃} (hE' : IsSectionwiseShortExact f' g')
    (σ : ∀ j, L₃.X j ⟶ L₂.X j) (hσ : ∀ j, σ j ≫ g'.f j = 𝟙 _)
    (α₁ : K₁ ⟶ L₁) (α₂ : K₂ ⟶ L₂) (α₃ : K₃ ⟶ L₃) (h₁₂ : f ≫ α₂ = α₁ ≫ f')
    (h₂₃ : g ≫ α₃ = α₂ ≫ g') {n : ℤ} {U : SetOpenCover X}
    (z : (totalComplex U.family K₃).cycles n) {V : SetOpenCover X}
    (r : Refinement V.family U.family) (b : (totalComplex V.family K₂).X n)
    (a : (totalComplex V.family K₁).X (n + 1))
    (h : IsBoundaryLift f g r n ((totalComplex U.family K₃).iCycles n z) b a)
    (za : (totalComplex V.family K₁).cycles (n + 1))
    (hza : (totalComplex V.family K₁).iCycles (n + 1) za = a) :
    (hE'.totalSequence_shortExact σ hσ V).δ n (n + 1) rfl
        (HomologicalComplex.homologyMap (totalCoefficientMap α₃ V) n
          (HomologicalComplex.homologyMap (refinementMap r K₃) n
            ((totalComplex U.family K₃).homologyπ n z))) =
      HomologicalComplex.homologyMap (totalCoefficientMap α₁ V) (n + 1)
        ((totalComplex V.family K₁).homologyπ (n + 1) za) := by
  rw [homologyMap_homologyπ_apply, homologyMap_homologyπ_apply, homologyMap_homologyπ_apply]
  refine shortExact_δ_homologyπ (hE'.totalSequence_shortExact σ hσ V) n _
    ((totalCoefficientMap α₂ V).f n b) _ ?_ ?_
  · change (totalCoefficientMap g' V).f n ((totalCoefficientMap α₂ V).f n b) =
      (totalComplex V.family L₃).iCycles n _
    rw [iCycles_cyclesMap_apply, iCycles_cyclesMap_apply,
      ← totalCoefficientMap_apply_of_comp_eq h₂₃, h.1]
  · change (totalCoefficientMap f' V).f (n + 1) ((totalComplex V.family L₁).iCycles (n + 1) _) =
      (totalComplex V.family L₂).d n (n + 1) ((totalCoefficientMap α₂ V).f n b)
    rw [iCycles_cyclesMap_apply, hza, ← totalCoefficientMap_apply_of_comp_eq h₁₂, h.2,
      hom_f_d_apply]

end Generic

/-! ## Comparison of the connecting maps -/

/-- The unit of sheafification followed by the underlying counit is the identity, for a complex
of sheaves. -/
theorem sheafificationUnit_comp_counit {X : TopCat.{u}}
    (K : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ) :
    sheafificationUnit (underlyingComplex K) ≫
      ((TopCat.Sheaf.forget AddCommGrpCat.{u} X).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (sheafificationCounitIso K).hom = 𝟙 _ := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  exact (sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{u}).right_triangle_components
    (K.X n)

/-- On one cover the comparison `H^n_ref(K) → H^n(Γ(X, J))` of a complex of sheaves is
`H^n(aug_J)⁻¹ ∘ H^n(C(𝒰, g))`. -/
theorem toRefinedTotal_comp_sheafTotalComparison {X : TopCat.{u}} [CompactSpace X] [T2Space X]
    (K J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ) (g : K ⟶ J) [QuasiIso g]
    (bK bJ : ℤ) (hK : ∀ n, n < bK → IsZero (K.X n))
    (hJ : ∀ n, n < bJ → IsZero (J.X n)) (hI : ∀ n, Injective (J.X n)) (n : ℤ)
    (U : SetOpenCover X) :
    toRefinedTotal (underlyingComplex K) n U ≫ sheafTotalComparison K J g bK bJ hK hJ hI n =
      HomologicalComplex.homologyMap (totalCoefficientMap
        (((TopCat.Sheaf.forget AddCommGrpCat.{u} X).mapHomologicalComplex (ComplexShape.up ℤ)).map g)
          U) n ≫
      @CategoryTheory.inv _ _ _ _ (HomologicalComplex.homologyMap (sectionAugmentation J U) n)
        (sectionAugmentation_isIso J bJ hJ hI U n) := by
  have e : sheafificationUnit (underlyingComplex K) ≫
      ((TopCat.Sheaf.forget AddCommGrpCat.{u} X).mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((sheafificationCounitIso K).hom ≫ g) =
      ((TopCat.Sheaf.forget AddCommGrpCat.{u} X).mapHomologicalComplex (ComplexShape.up ℤ)).map g := by
    refine (congrArg (fun ψ => sheafificationUnit (underlyingComplex K) ≫ ψ)
      (Functor.map_comp _ _ _)).trans ((Category.assoc _ _ _).symm.trans ?_)
    exact (congrArg (fun ψ => ψ ≫ ((TopCat.Sheaf.forget AddCommGrpCat.{u} X).mapHomologicalComplex
      (ComplexShape.up ℤ)).map g) (sheafificationUnit_comp_counit K)).trans (Category.id_comp _)
  have : QuasiIso ((sheafificationCounitIso K).hom ≫ g) := by infer_instance
  refine (totalComparison_on_cover (underlyingComplex K) bK
    (by intro n hn; exact (TopCat.Sheaf.forget AddCommGrpCat.{u} X).map_isZero (hK n hn))
    (by intro n; exact (TopCat.Sheaf.isTerminalOfEmpty (K.X n)).isZero)
    J ((sheafificationCounitIso K).hom ≫ g) bJ hJ hI n U).trans ?_
  exact congrArg (fun ψ => HomologicalComplex.homologyMap (totalCoefficientMap ψ U) n ≫
    @CategoryTheory.inv _ _ _ _ (HomologicalComplex.homologyMap (sectionAugmentation J U) n)
      (sectionAugmentation_isIso J bJ hJ hI U n)) e

/-- The augmentations `Γ(X, J) → Tot C(𝒱, J)` form a morphism from the sequence of global
sections of a short complex of complexes of sheaves to the sequence of total complexes. -/
def sectionAugmentationMap {X : TopCat.{u}}
    (J : ShortComplex (CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ))
    (hE : IsSectionwiseShortExact
      (((TopCat.Sheaf.forget AddCommGrpCat.{u} X).mapHomologicalComplex (ComplexShape.up ℤ)).map J.f)
      (((TopCat.Sheaf.forget AddCommGrpCat.{u} X).mapHomologicalComplex (ComplexShape.up ℤ)).map J.g))
    (V : SetOpenCover X) : sectionSequence J ⟶ hE.totalSequence V where
  τ₁ := sectionAugmentation J.X₁ V
  τ₂ := sectionAugmentation J.X₂ V
  τ₃ := sectionAugmentation J.X₃ V
  comm₁₂ := sectionAugmentation_naturality J.f V
  comm₂₃ := sectionAugmentation_naturality J.g V

/-- **The connecting maps of refined total cohomology and of global sections of injective
resolutions agree.** For degreewise quasi-isomorphisms `α : S → J` from a short exact sequence of
bounded below complexes of sheaves to a short exact sequence of bounded below injective complexes
with degreewise split rows, the comparison maps intertwine the connecting map of refined total
cohomology with the connecting map of the global sections of `J`. -/
theorem refinedTotalBoundary_compare {X : TopCat.{u}} [CompactSpace X] [T2Space X] (S : ShortComplex (CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ)) (hS : S.ShortExact)
    (bound : ℤ) (hbound : ∀ k, k < bound → IsZero (S.X₁.X k) ∧ IsZero (S.X₂.X k) ∧ IsZero (S.X₃.X k)) (J : ShortComplex (CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ)) (hJsplit : ∀ n : ℤ, (ShortComplex.map J (HomologicalComplex.eval (TopCat.Sheaf AddCommGrpCat.{u} X) (ComplexShape.up ℤ) n)).Splitting)
    (α : S ⟶ J) [QuasiIso α.τ₁] [QuasiIso α.τ₂] [QuasiIso α.τ₃]
    (jbound : ℤ) (hJbound : ∀ k, k < jbound → IsZero (J.X₁.X k) ∧ IsZero (J.X₂.X k) ∧ IsZero (J.X₃.X k))
    (hJI : ∀ k, Injective (J.X₁.X k) ∧ Injective (J.X₂.X k) ∧ Injective (J.X₃.X k)) (n : ℤ) :
    refinedTotalBoundary S hS bound hbound n ≫ sheafTotalComparison S.X₁ J.X₁ α.τ₁ bound jbound (fun k hk => (hbound k hk).1) (fun k hk => (hJbound k hk).1) (fun k => (hJI k).1) (n + 1) =
      sheafTotalComparison S.X₃ J.X₃ α.τ₃ bound jbound (fun k hk => (hbound k hk).2.2) (fun k hk => (hJbound k hk).2.2) (fun k => (hJI k).2.2) n ≫ (sectionSequence_shortExact J hJsplit).δ n (n + 1) rfl := by
  let F := (TopCat.Sheaf.forget AddCommGrpCat.{u} X).mapHomologicalComplex (ComplexShape.up ℤ)
  have hJ : J.ShortExact :=
    HomologicalComplex.shortExact_of_degreewise_shortExact J (fun k => (hJsplit k).shortExact)
  let hE := isSectionwiseShortExact_of_shortExact hS bound (fun k hk => (hbound k hk).2.2)
  let hE' := isSectionwiseShortExact_of_shortExact hJ jbound (fun k hk => (hJbound k hk).2.2)
  let σ : ∀ j, (underlyingComplex J.X₃).X j ⟶ (underlyingComplex J.X₂).X j :=
    fun j => (TopCat.Sheaf.forget AddCommGrpCat.{u} X).map (hJsplit j).s
  have hσ : ∀ j, σ j ≫ (F.map J.g).f j = 𝟙 _ := fun j =>
    ((TopCat.Sheaf.forget AddCommGrpCat.{u} X).map_comp _ _).symm.trans
      ((congrArg (TopCat.Sheaf.forget AddCommGrpCat.{u} X).map (hJsplit j).s_g).trans
        ((TopCat.Sheaf.forget AddCommGrpCat.{u} X).map_id _))
  have h₁₂ : F.map S.f ≫ F.map α.τ₂ = F.map α.τ₁ ≫ F.map J.f := by
    rw [← F.map_comp, ← F.map_comp, α.comm₁₂]
  have h₂₃ : F.map S.g ≫ F.map α.τ₃ = F.map α.τ₂ ≫ F.map J.g := by
    rw [← F.map_comp, ← F.map_comp, α.comm₂₃]
  apply colimit.hom_ext
  intro U
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  refine (congrArg (fun ψ => ψ ≫ _)
    (toRefinedTotal_comp_refinedTotalBoundary S hS bound hbound n U)).trans ?_
  apply AddCommGrpCat.hom_ext
  refine AddMonoidHom.ext fun x => ?_
  obtain ⟨z, rfl⟩ := homologyπ_surjective _ n x
  obtain ⟨V, s, b, a, h⟩ := hE.exists_isBoundaryLift n _ (d_iCycles_apply _ n (n + 1) z) U
    (Refinement.refl _)
  obtain ⟨za, hza⟩ := exists_iCycles_eq _ (n + 1) a (h.d_eq_zero hE)
  have hT := hE'.totalSequence_shortExact σ hσ V
  have hδ := hE'.totalSequence_δ_of_isBoundaryLift σ hσ (F.map α.τ₁) (F.map α.τ₂)
    (F.map α.τ₃) h₁₂ h₂₃ z _ b a h za hza
  have hnat := ConcreteCategory.congr_hom (δ_inv_naturality (sectionAugmentationMap J hE' V)
    (sectionSequence_shortExact J hJsplit) hT n
    (sectionAugmentation_isIso J.X₁ jbound (fun k hk => (hJbound k hk).1) (fun k => (hJI k).1) V
      (n + 1))
    (sectionAugmentation_isIso J.X₃ jbound (fun k hk => (hJbound k hk).2.2) (fun k => (hJI k).2.2)
      V n))
    (HomologicalComplex.homologyMap (totalCoefficientMap (F.map α.τ₃) V) n
      (HomologicalComplex.homologyMap (refinementMap ((Refinement.refl _).comp s) _) n
        ((totalComplex U.family (underlyingComplex S.X₃)).homologyπ n z)))
  have e₁ := hE.boundaryValue_eq z _ b a h za hza
  have e₂ := ConcreteCategory.congr_hom (toRefinedTotal_comp_sheafTotalComparison S.X₁ J.X₁ α.τ₁
    bound jbound (fun k hk => (hbound k hk).1) (fun k hk => (hJbound k hk).1) (fun k => (hJI k).1)
    (n + 1) V) ((totalComplex V.family (underlyingComplex S.X₁)).homologyπ (n + 1) za)
  have e₃ := toRefinedTotal_homologyMap_refinementMap (underlyingComplex S.X₃) n
    ((Refinement.refl _).comp s) ((totalComplex U.family (underlyingComplex S.X₃)).homologyπ n z)
  have e₄ := ConcreteCategory.congr_hom (toRefinedTotal_comp_sheafTotalComparison S.X₃ J.X₃ α.τ₃
    bound jbound (fun k hk => (hbound k hk).2.2) (fun k hk => (hJbound k hk).2.2)
    (fun k => (hJI k).2.2) n V)
    (HomologicalComplex.homologyMap (refinementMap ((Refinement.refl _).comp s) _) n
        ((totalComplex U.family (underlyingComplex S.X₃)).homologyπ n z))
  refine (congrArg (sheafTotalComparison S.X₁ J.X₁ α.τ₁ bound jbound (fun k hk => (hbound k hk).1)
    (fun k hk => (hJbound k hk).1) (fun k => (hJI k).1) (n + 1))
      ((hE.coverBoundary_homologyπ n U z).trans e₁)).trans (e₂.trans ?_)
  refine (congrArg _ hδ.symm).trans (hnat.symm.trans ?_)
  refine congrArg ((sectionSequence_shortExact J hJsplit).δ n (n + 1) rfl) (e₄.symm.trans ?_)
  exact congrArg (sheafTotalComparison S.X₃ J.X₃ α.τ₃ bound jbound (fun k hk => (hbound k hk).2.2)
    (fun k hk => (hJbound k hk).2.2) (fun k => (hJI k).2.2) n) e₃

end TopologicalSpace.OpenCover.FullCech
