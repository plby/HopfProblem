/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.ForwardPageGeometry
import Center.Native.ForwardSections
import Lib.CategoryTheory.Sites.Leray.MultiplicativeD2
import Lib.AlgebraicTopology.SingularCochains.TorusCupProduct
import Center.Native.ForwardTorusMarking
import Center.Native.ForwardClutching
import Center.Native.ForwardTargets
import Lib.Topology.Sheaves.Cohomology.CutPairing
import Lib.CategoryTheory.Sites.Leray.SingularCupUnit

/-!
# Products on the second page of the forward Leray spectral sequence

For the projection `f : X_ℓ → B` the literal page product
`m_{a,b;c,d} : E₂^{a,b} × E₂^{c,d} → E₂^{a+c,b+d}` (textbook P032a, P039a) is the singular page
product of the resolution Leray spectral sequence transported along the page-two comparison;
it is defined under the topological input C1, which supplies local contractibility, Hausdorffness
and hereditary paracompactness of `X_ℓ` (`pageProduct`).

The product `E₂^{0,2} × E₂^{0,3} → E₂^{0,5} = H⁰(B, F₅)` is zero as soon as `F₅ = 0`
(`degree_five_product_zero`, textbook P039a, P041).

The first source product is `m(a₁, a₂) = 12 a₃` (`source_one_cup_two`, textbook P039a): through the
regular stalk cup formula and the cup marking of the fibre torus it is `12γ ⌣ 2q = 24γuw` against
`R₃(a₃) = 2`.

The four mixed products of source and target classes over a fixed three-puncture cut (textbook
P039a) are `t₀a₂ = 24t₂`, `a₁t₁ = 12t₂`, `t₁a₃ = -2t₄` and `a₂t₂ = 2t₄`
(`target_zero_cup_source_two_geometric`, `source_one_cup_target_one_geometric`,
`target_one_cup_source_three_geometric`, `source_two_cup_target_two_geometric`).  In the ordered
basis `γ, u, w, δ` of `H¹(T⁴; ℤ)` the source sections restrict to `12γ`, `2q`, `2γuw`
(`q = uw + 6γδ`), the targets are `1, [δ], [γδ], [γuwδ]`, and `[uw] = 6[γδ]` in `(∧² V)_G`:
`t₀a₂ = 2[q] = 24[γδ]`, `a₁t₁ = 12γδ`, `t₁a₃ = δ ∧ 2γuw = -2γuwδ`, `a₂t₂ = 2q ∧ γδ = 2γuwδ`.
-/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Center.Native
universe u v w

namespace Center.Native.ForwardPage

/-- The literal page product `m_{a,b;c,d} : E₂^{a,b} × E₂^{c,d} → E₂^{e,g}` for `a + c = e`,
`b + d = g` of the Leray spectral sequence of `f : X_ℓ → B` (textbook P032a, P039a). -/
def pageProduct (ℓ : ℤ) (C1 : ProjectionTopology ℓ)
    (a b c d e g : ℕ) (ha : a + c = e) (hb : b + d = g) :
    (((toricCuspCap.spectralSequence ℓ).page 2).X (a, b)) →ₗ[ℤ] (((toricCuspCap.spectralSequence ℓ).page 2).X (c, d)) →ₗ[ℤ] (((toricCuspCap.spectralSequence ℓ).page 2).X (e, g)) :=
  by
  letI : T2Space (ToricClosed ℓ) := C1.2.2.2.2.2.2
  letI : ∀ V : Opens (ToricClosed ℓ), ParacompactSpace V := C1.2.2.2.2.2.1
  exact CategoryTheory.Sheaf.Leray.SingularComparison.literalPageProduct
    (toricCuspCap.projectionHom ℓ) C1.2.2.2.2.1 (toricCuspCap.Resolution ℓ) a b c d e g ha hb

/-- `m_{0,2;0,3}(x, y) = 0` in `E₂^{0,5} = H⁰(B, F₅)`: the sheaf `F₅` is zero (textbook P039a,
P041; P022a). -/
theorem degree_five_product_zero (ℓ : ℤ)
    (hF5 : IsZero (directImage ℓ 5)) (C1 : ProjectionTopology ℓ)
    (x : (((toricCuspCap.spectralSequence ℓ).page 2).X (0, 2))) (y : (((toricCuspCap.spectralSequence ℓ).page 2).X (0, 3))) :
    pageProduct ℓ C1 0 2 0 3 0 5 rfl rfl x y = 0 := by
  have hsec : Subsingleton ((directImage ℓ 5).obj.obj (op ⊤)) :=
    AddCommGrpCat.subsingleton_of_isZero
      (((sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op ⊤))).map_isZero hF5)
  apply (CategoryTheory.Sheaf.Leray.resolutionPostnikovE₂AddEquiv (toricCuspCap.projectionHom ℓ)
    (toricCuspCap.Resolution ℓ) 0 5).injective
  apply (CategoryTheory.Sheaf.H.equiv₀ (directImage ℓ 5) isTerminalTop).injective
  exact Subsingleton.elim _ _

/-! ## The first source product -/

/-- The coordinate functional `xⱼ : ℤ⁴ → ℤ`. -/
private abbrev cf (j : Fin 4) : Module.Dual ℤ (Fin 4 → ℤ) := LinearMap.proj j

/-- The wedge `x_{k 0} ∧ ⋯ ∧ x_{k (b-1)}` of coordinate functionals. -/
private abbrev cw (b : ℕ) (k : Fin b → Fin 4) : ⋀[ℤ]^b (Module.Dual ℤ (Fin 4 → ℤ)) :=
  exteriorPower.ιMulti ℤ b (fun a => cf (k a))

/-- The exterior class `γ = x₀ ∈ ⋀¹ Hom(ℤ⁴, ℤ)`. -/
private def exG : ⋀[ℤ]^1 (Module.Dual ℤ (Fin 4 → ℤ)) := cw 1 ![0]

/-- The exterior class `q = x₁ ∧ x₂ + 6 x₀ ∧ x₃ ∈ ⋀² Hom(ℤ⁴, ℤ)` (`q = uw + 6γδ`). -/
private def exQ : ⋀[ℤ]^2 (Module.Dual ℤ (Fin 4 → ℤ)) := cw 2 ![1, 2] + (6 : ℤ) • cw 2 ![0, 3]

/-- The exterior class `γuw = x₀ ∧ x₁ ∧ x₂ ∈ ⋀³ Hom(ℤ⁴, ℤ)`. -/
private def exH : ⋀[ℤ]^3 (Module.Dual ℤ (Fin 4 → ℤ)) := cw 3 ![0, 1, 2]

/-- The Pascal embeddings of the one-element subsets of the four coordinates. -/
private theorem emb_one : ∀ (i : Fin 4) (a : Fin 1),
    SingularIntegralCohomology.coordinateEmbedding 4 1 i a = ![3, 2, 1, 0] i := by decide

/-- The Pascal embeddings of the two-element subsets of the four coordinates. -/
private theorem emb_two : ∀ (i : Fin 6) (a : Fin 2),
    SingularIntegralCohomology.coordinateEmbedding 4 2 i a =
      ![![2, 3], ![1, 3], ![1, 2], ![0, 3], ![0, 2], ![0, 1]] i a := by decide

/-- The Pascal embeddings of the three-element subsets of the four coordinates. -/
private theorem emb_three : ∀ (i : Fin 4) (a : Fin 3),
    SingularIntegralCohomology.coordinateEmbedding 4 3 i a =
      ![![1, 2, 3], ![0, 2, 3], ![0, 1, 3], ![0, 1, 2]] i a := by decide

/-- The determinant coordinate of a wedge of coordinate functionals is the determinant of the
incidence matrix with the Pascal subset. -/
private theorem detCoord_cw (b : ℕ) (k : Fin b → Fin 4) (i : Fin ((4 : ℕ).choose b)) :
    PeriodTorusHigherHomology.determinantCoordinate 4 b (cw b k) i =
      Matrix.det (Matrix.of fun a c : Fin b =>
        if k a = SingularIntegralCohomology.coordinateEmbedding 4 b i c then (1 : ℤ) else 0) := by
  rw [cw, PeriodTorusHigherHomology.determinantCoordinate_ιMulti,
    SingularIntegralCohomology.coordinateTorusMatrix_eq]
  rfl

/-- The determinant coordinates of `γ` are the reversed coordinates of `vγ`. -/
private theorem detCoord_exG (i : Fin ((4 : ℕ).choose 1)) :
    PeriodTorusHigherHomology.determinantCoordinate 4 1 exG i = (vγ ∘ Fin.rev) i := by
  rw [exG, detCoord_cw, Matrix.det_unique]
  fin_cases i <;> decide

/-- The determinant coordinates of `q` are the reversed coordinates of the vector `q`. -/
private theorem detCoord_exQ (i : Fin ((4 : ℕ).choose 2)) :
    PeriodTorusHigherHomology.determinantCoordinate 4 2 exQ i = (q ∘ Fin.rev) i := by
  rw [exQ, map_add, map_zsmul, Pi.add_apply, Pi.smul_apply, detCoord_cw, detCoord_cw,
    Matrix.det_fin_two, Matrix.det_fin_two]
  fin_cases i <;> decide

/-- The determinant coordinates of `γuw` are the reversed coordinates of the vector `γuw`. -/
private theorem detCoord_exH (i : Fin ((4 : ℕ).choose 3)) :
    PeriodTorusHigherHomology.determinantCoordinate 4 3 exH i = (γuw ∘ Fin.rev) i := by
  rw [exH, detCoord_cw, Matrix.det_fin_three]
  fin_cases i <;> decide

/-- `Φ(γ) ⌣ Φ(q) = Φ(γuw)`: `γ ∧ (uw + 6γδ) = γuw` since `γ ∧ γ = 0`. -/
private theorem cup_exG_exQ :
    AlgebraicTopology.SingularCochains.cohomologyCup (Torus 4) 1 2
      (PeriodTorusHigherHomology.exteriorCohomology 4 1 exG)
      (PeriodTorusHigherHomology.exteriorCohomology 4 2 exQ) =
    PeriodTorusHigherHomology.exteriorCohomology 4 3 exH := by
  have h1 := PeriodTorusHigherHomology.exteriorCohomology_cup 4 1 2
    (fun a => cf (![0] a)) (fun a => cf (![1, 2] a))
  have h2 := PeriodTorusHigherHomology.exteriorCohomology_cup 4 1 2
    (fun a => cf (![0] a)) (fun a => cf (![0, 3] a))
  have e1 : Fin.append (fun a => cf (![0] a)) (fun a => cf (![1, 2] a)) =
      fun a => cf (![0, 1, 2] a) := by
    funext a; fin_cases a <;> rfl
  have e2 : exteriorPower.ιMulti ℤ (1 + 2)
      (Fin.append (fun a => cf (![0] a)) (fun a => cf (![0, 3] a))) = 0 :=
    (exteriorPower.ιMulti ℤ (1 + 2)).map_eq_zero_of_eq _ (i := 0) (j := 1) (by rfl) (by decide)
  rw [e1] at h1
  rw [e2, map_zero] at h2
  rw [exQ, map_add, map_zsmul, map_add, map_zsmul, exG]
  rw [h1, h2, smul_zero, add_zero]
  rfl


/-- The dual coordinate vector of an invariant degree-one class is its coordinate times `vγ`. -/
private theorem invariantOne_vector (m : TorusInvariants 0) :
    dualCoords (PeriodTorusHigherHomology.coordinateH1Equiv 4).symm (torusCohomologyDual 0 m.1) =
      torusInvariantsEquivInt 0 m • vγ := by
  have h := congrArg Subtype.val ((torusInvariantsEquivInt 0).symm_apply_apply m)
  rw [← h]
  generalize torusInvariantsEquivInt 0 m = c
  exact ((torusCohomologyDual 0).trans
    (dualCoords (PeriodTorusHigherHomology.coordinateH1Equiv 4).symm).toAddEquiv).apply_symm_apply
      (c • vγ)

/-- The dual coordinate vector of an invariant degree-two class is its coordinate times `q`. -/
private theorem invariantTwo_vector (m : TorusInvariants 1) :
    dualCoords PeriodTorusHigherHomology.coordinateTorusH2Coordinates (torusCohomologyDual 1 m.1) =
      torusInvariantsEquivInt 1 m • q := by
  have h := congrArg Subtype.val ((torusInvariantsEquivInt 1).symm_apply_apply m)
  rw [← h]
  generalize torusInvariantsEquivInt 1 m = c
  exact ((torusCohomologyDual 1).trans
    (dualCoords PeriodTorusHigherHomology.coordinateTorusH2Coordinates).toAddEquiv).apply_symm_apply
      (c • q)

/-- The coordinate of an invariant degree-three class is its first dual coordinate. -/
private theorem invariantThree_coordinate (m : TorusInvariants 2) :
    torusInvariantsEquivInt 2 m =
      dualCoords PeriodTorusHigherHomology.coordinateTorusH3Coordinates (torusCohomologyDual 2 m.1) 0 :=
  rfl

/-- The regular locus is nonempty: otherwise the regular sections, a sheaf on the empty space,
would vanish, but they are `ℤ`. -/
private theorem regularLocus_nonempty (ℓ : ℤ) : Nonempty regularLocus := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hbot : (⊤ : Opens regularOpen) = ⊥ := by
    ext y
    obtain ⟨z, hz, -⟩ := mem_regularOpen_iff.mp y.2
    exact (h.false ⟨z, hz⟩).elim
  have hz : IsZero ((RegularSheaf ℓ ((0 : Fin 3) : ℕ)).obj.obj (op (⊤ : Opens regularOpen))) :=
    ((RegularSheaf ℓ ((0 : Fin 3) : ℕ)).isTerminalOfEqEmpty hbot).isZero
  have hs : Subsingleton (RegularSections ℓ ((0 : Fin 3) : ℕ)) := AddCommGrpCat.subsingleton_of_isZero hz
  have h1 : (regularSectionsEquivInt ℓ 0).symm 1 = (regularSectionsEquivInt ℓ 0).symm 0 :=
    Subsingleton.elim _ _
  exact one_ne_zero ((regularSectionsEquivInt ℓ 0).symm.injective h1)

/-- The germ at a regular point of the restriction of a global section of `Rⁿ⁺¹f_*ℤ` to the
regular open is the restriction-stalk image of its germ. -/
private theorem germ_restrictionGlobalEquiv (ℓ : ℤ) (k : ℕ) (z : regularLocus)
    (x : (directImage ℓ (k + 1)).obj.obj (op ⊤)) :
    (RegularSheaf ℓ k).presheaf.germ ⊤ (regularMkOpen z) trivial
      ((TopCat.Sheaf.OpenRestriction.restrictionGlobalEquiv regularOpen (directImage ℓ (k + 1))).symm
        ((directImage ℓ (k + 1)).obj.map (homOfLE (show regularOpen ≤ ⊤ from le_top)).op x)) =
    (TopCat.Sheaf.OpenRestriction.stalkIso regularOpen (DirectImage ℓ k) (regularMkOpen z)).hom
      ((directImage ℓ (k + 1)).presheaf.germ ⊤ ((baseMk z.1 : BaseOrbifold) : CompactBase) trivial x) := by
  have h := TopCat.Sheaf.OpenRestriction.stalkIso_inv_germ regularOpen (DirectImage ℓ k) ⊤
    (regularMkOpen z) trivial
    ((TopCat.Sheaf.OpenRestriction.restrictionGlobalEquiv regularOpen (directImage ℓ (k + 1))).symm
      ((directImage ℓ (k + 1)).obj.map (homOfLE (show regularOpen ≤ ⊤ from le_top)).op x))
  have h2 := congrArg (TopCat.Sheaf.OpenRestriction.stalkIso regularOpen (DirectImage ℓ k)
    (regularMkOpen z)).hom h
  erw [Iso.inv_hom_id_apply] at h2
  refine h2.trans ?_
  congr 1
  change (directImage ℓ (k + 1)).presheaf.germ ((TopCat.Sheaf.OpenRestriction.openImage regularOpen).obj ⊤)
      _ _ ((directImage ℓ (k + 1)).presheaf.map
        (homOfLE (le_of_eq (TopCat.Sheaf.OpenRestriction.openImage_top regularOpen))).op
        ((directImage ℓ (k + 1)).presheaf.map (homOfLE (show regularOpen ≤ ⊤ from le_top)).op x)) = _
  rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
  rfl


/-- The marked evaluation of an invariant degree-one class is its coordinate times `γ`. -/
private theorem invariantOne_marked (m : TorusInvariants 0) :
    markedTorusEvaluation 1 m.1 = torusInvariantsEquivInt 0 m • exG := by
  apply (PeriodTorusHigherHomology.determinantCoordinate 4 1).injective
  funext i
  rw [markedTorusEvaluation_coordinates_1, map_zsmul, Pi.smul_apply, detCoord_exG]
  exact congrFun (invariantOne_vector m) (Fin.rev i)

/-- The marked evaluation of an invariant degree-two class is its coordinate times `q`. -/
private theorem invariantTwo_marked (m : TorusInvariants 1) :
    markedTorusEvaluation 2 m.1 = torusInvariantsEquivInt 1 m • exQ := by
  apply (PeriodTorusHigherHomology.determinantCoordinate 4 2).injective
  funext i
  rw [markedTorusEvaluation_coordinates_2, map_zsmul, Pi.smul_apply, detCoord_exQ]
  exact congrFun (invariantTwo_vector m) (Fin.rev i)

/-- The coordinate of an invariant degree-three class is the determinant coordinate of its marked
evaluation on the subtorus of the first three coordinates. -/
private theorem invariantThree_marked (m : TorusInvariants 2) :
    torusInvariantsEquivInt 2 m =
      PeriodTorusHigherHomology.determinantCoordinate 4 3 (markedTorusEvaluation 3 m.1) ⟨3, by decide⟩ := by
  rw [markedTorusEvaluation_coordinates_3, invariantThree_coordinate]
  rfl

/-- Integer cohomology of the fibre torus is the exterior class of the marked evaluation. -/
private theorem torusCoefficientEquiv_eq_exterior (b : ℕ) (y : TorusCohomology b) :
    torusCoefficientEquiv b y =
      PeriodTorusHigherHomology.exteriorCohomology 4 b (markedTorusEvaluation b y) := by
  obtain ⟨x, rfl⟩ := (markedExteriorCohomology b).surjective y
  rw [markedTorusEvaluation_cup, markedExteriorCohomology, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]

/-- A class whose integer cohomology is `Φ(x)` has marked evaluation `x`. -/
private theorem markedTorusEvaluation_eq (b : ℕ) (y : TorusCohomology b)
    (x : ⋀[ℤ]^b (Module.Dual ℤ (Fin 4 → ℤ)))
    (h : torusCoefficientEquiv b y = PeriodTorusHigherHomology.exteriorCohomology 4 b x) :
    markedTorusEvaluation b y = x := by
  rw [markedTorusEvaluation, LinearMap.comp_apply, LinearEquiv.coe_coe, h,
    PeriodTorusHigherHomology.evaluationMarking_exteriorCohomology]

/-- The global restriction map `R_b` of a section is the coordinate of an invariant class, which
is the stalk value of the section at any regular point (stated up to the degree of the stalk
map, `k = b - 1`). -/
private theorem regularRestriction_stalk (ℓ : ℤ) (i : Fin 3) (z : regularLocus) (k : ℕ)
    (hk : (i : ℕ) = k) (x : (directImage ℓ (i.val + 1)).obj.obj (op ⊤))
    (x' : (directImage ℓ (k + 1)).obj.obj (op ⊤)) (hx : HEq x x') :
    ∃ m : TorusInvariants i, regularRestriction ℓ i x = torusInvariantsEquivInt i m ∧
      HEq (m : TorusCohomology (i + 1)) (stalkMap ℓ k z
        ((TopCat.Sheaf.OpenRestriction.stalkIso regularOpen (DirectImage ℓ k) (regularMkOpen z)).hom
          ((directImage ℓ (k + 1)).presheaf.germ ⊤ ((baseMk z.1 : BaseOrbifold) : CompactBase)
            trivial x'))) := by
  subst hk
  obtain rfl := eq_of_heq hx
  refine ⟨regularSectionsEquivInvariants ℓ i
    ((TopCat.Sheaf.OpenRestriction.restrictionGlobalEquiv regularOpen (directImage ℓ (i.val + 1))).symm
      ((directImage ℓ (i.val + 1)).obj.map (homOfLE (show regularOpen ≤ ⊤ from le_top)).op x)), rfl,
    heq_of_eq ?_⟩
  rw [regularSectionsEquivInvariants_stalkMap ℓ i _ z, germ_restrictionGlobalEquiv]

/-- The Leray term of the source page class `a_b` is the source class of coordinate one. -/
private theorem pageTwoTermEquivLeray_sourcePageClass (ℓ : ℤ)
    (hinj : ∀ i : Fin 3, Function.Injective (regularRestriction ℓ i))
    (hrange : ∀ i : Fin 3, (regularRestriction ℓ i).range = AddSubgroup.zmultiples ((![12, 2, 2] : Fin 3 → ℤ) i))
    (i : Fin 3) :
    (toricCuspCap.pageTwoTermEquivLeray ℓ 0 i.succ) (sourcePageClass ℓ hinj hrange i) =
      (sourceLerayCoordinate ℓ i (hinj i) (hrange i)).symm 1 := by
  rw [sourcePageClass, LinearEquiv.apply_symm_apply]

/-- The global section of the Leray source class of coordinate one is the source section `s_b⁻¹(1)`. -/
private theorem equiv₀_sourceLerayCoordinate_symm (ℓ : ℤ) (i : Fin 3)
    (hinj : Function.Injective (regularRestriction ℓ i))
    (hrange : (regularRestriction ℓ i).range = AddSubgroup.zmultiples ((![12, 2, 2] : Fin 3 → ℤ) i)) :
    CategoryTheory.Sheaf.H.equiv₀ (directImage ℓ (i.val + 1)) isTerminalTop
      ((sourceLerayCoordinate ℓ i hinj hrange).symm 1) = (sourceCoordinate ℓ i hinj hrange).symm 1 := by
  change CategoryTheory.Sheaf.H.equiv₀ (directImage ℓ (i.val + 1)) isTerminalTop
    ((CategoryTheory.Sheaf.H.equiv₀ (directImage ℓ (i.val + 1)) isTerminalTop).symm
      ((sourceCoordinate ℓ i hinj hrange).symm 1)) = _
  exact Equiv.apply_symm_apply _ _

/-- `R_b(s_b⁻¹(1)) = k_b`. -/
private theorem regularRestriction_sourceSection (ℓ : ℤ) (i : Fin 3)
    (hinj : Function.Injective (regularRestriction ℓ i))
    (hrange : (regularRestriction ℓ i).range = AddSubgroup.zmultiples ((![12, 2, 2] : Fin 3 → ℤ) i)) :
    regularRestriction ℓ i ((sourceCoordinate ℓ i hinj hrange).symm 1) = (![12, 2, 2] : Fin 3 → ℤ) i := by
  rw [← sourceCoordinate_mul ℓ i hinj hrange, AddEquiv.apply_symm_apply, mul_one]

/-- The sheaf cup product of the source sections `s₁ = s⁻¹(1)` and `s₂ = s⁻¹(1)` is `12 s₃`. -/
private theorem sheafCup_sourceSections (ℓ : ℤ) (C1 : ProjectionTopology ℓ)
    (hinj : ∀ i : Fin 3, Function.Injective (regularRestriction ℓ i))
    (hrange : ∀ i : Fin 3, (regularRestriction ℓ i).range = AddSubgroup.zmultiples ((![12, 2, 2] : Fin 3 → ℤ) i)) :
    letI : T2Space (ToricClosed ℓ) := C1.2.2.2.2.2.2
    letI : ∀ W : Opens (ToricClosed ℓ), ParacompactSpace W := C1.2.2.2.2.2.1
    (CategoryTheory.Sheaf.Leray.SingularComparison.sheafCup (toricCuspCap.projectionHom ℓ)
    C1.2.2.2.2.1 (toricCuspCap.Resolution ℓ) 1 2).val ⊤
      ((sourceCoordinate ℓ 0 (hinj 0) (hrange 0)).symm 1)
      ((sourceCoordinate ℓ 1 (hinj 1) (hrange 1)).symm 1) =
    (12 : ℤ) • (sourceCoordinate ℓ 2 (hinj 2) (hrange 2)).symm 1 := by
  let _ : T2Space (ToricClosed ℓ) := C1.2.2.2.2.2.2
  let _ : ∀ W : Opens (ToricClosed ℓ), ParacompactSpace W := C1.2.2.2.2.2.1
  obtain ⟨z⟩ := regularLocus_nonempty ℓ
  obtain ⟨m₀, hR₀, hm₀⟩ := regularRestriction_stalk ℓ 0 z 0 rfl
    ((sourceCoordinate ℓ 0 (hinj 0) (hrange 0)).symm 1)
    ((sourceCoordinate ℓ 0 (hinj 0) (hrange 0)).symm 1) HEq.rfl
  obtain ⟨m₁, hR₁, hm₁⟩ := regularRestriction_stalk ℓ 1 z 1 rfl
    ((sourceCoordinate ℓ 1 (hinj 1) (hrange 1)).symm 1)
    ((sourceCoordinate ℓ 1 (hinj 1) (hrange 1)).symm 1) HEq.rfl
  obtain ⟨m₂, hR₂, hm₂⟩ := regularRestriction_stalk ℓ 2 z (0 + 1 + 1) rfl
    ((CategoryTheory.Sheaf.Leray.SingularComparison.sheafCup (toricCuspCap.projectionHom ℓ)
      C1.2.2.2.2.1 (toricCuspCap.Resolution ℓ) 1 2).val ⊤
      ((sourceCoordinate ℓ 0 (hinj 0) (hrange 0)).symm 1)
      ((sourceCoordinate ℓ 1 (hinj 1) (hrange 1)).symm 1))
    ((CategoryTheory.Sheaf.Leray.SingularComparison.sheafCup (toricCuspCap.projectionHom ℓ)
      C1.2.2.2.2.1 (toricCuspCap.Resolution ℓ) (0 + 1) (1 + 1)).val ⊤
      ((sourceCoordinate ℓ 0 (hinj 0) (hrange 0)).symm 1)
      ((sourceCoordinate ℓ 1 (hinj 1) (hrange 1)).symm 1)) HEq.rfl
  have c₀ : torusInvariantsEquivInt 0 m₀ = 12 :=
    hR₀.symm.trans (regularRestriction_sourceSection ℓ 0 (hinj 0) (hrange 0))
  have c₁ : torusInvariantsEquivInt 1 m₁ = 2 :=
    hR₁.symm.trans (regularRestriction_sourceSection ℓ 1 (hinj 1) (hrange 1))
  have τ₀ : markedTorusEvaluation 1 m₀.1 = (12 : ℤ) • exG := by
    rw [invariantOne_marked, c₀]
  have τ₁ : markedTorusEvaluation 2 m₁.1 = (2 : ℤ) • exQ := by
    rw [invariantTwo_marked, c₁]
  have hcup := regularStalk_sheafCup ℓ C1 0 1 ⊤ z trivial
    ((sourceCoordinate ℓ 0 (hinj 0) (hrange 0)).symm 1)
    ((sourceCoordinate ℓ 1 (hinj 1) (hrange 1)).symm 1)
  rw [← eq_of_heq hm₂, ← eq_of_heq hm₁, ← eq_of_heq hm₀] at hcup
  have hc : torusCoefficientEquiv 3 m₂.1 =
      AlgebraicTopology.SingularCochains.cohomologyCup (Torus 4) 1 2
        (torusCoefficientEquiv 1 m₀.1) (torusCoefficientEquiv 2 m₁.1) := hcup
  rw [torusCoefficientEquiv_eq_exterior 1 m₀.1, torusCoefficientEquiv_eq_exterior 2 m₁.1, τ₀, τ₁]
    at hc
  simp only [map_zsmul, LinearMap.smul_apply, cup_exG_exQ, smul_smul] at hc
  have τ₂ : markedTorusEvaluation 3 m₂.1 = ((2 : ℤ) * 12) • exH := by
    apply markedTorusEvaluation_eq
    rw [hc, map_zsmul]
  apply hinj 2
  rw [map_zsmul, regularRestriction_sourceSection, hR₂, invariantThree_marked, τ₂, map_zsmul,
    Pi.smul_apply, detCoord_exH]
  decide

/-- `m_{0,1;0,2}(a₁, a₂) = 12 a₃`: by the left-section formula of the page product the product
is the sheaf cup product of the source sections; on a regular stalk it restricts to
`12γ ⌣ 2q = 24 γuw`, and `a₃` restricts to `2 γuw`, so injectivity of `R₃` gives the coefficient
`12` (textbook P039a). -/
theorem source_one_cup_two (ℓ : ℤ) (C1 : ProjectionTopology ℓ) (hinj : ∀ i : Fin 3, Function.Injective (regularRestriction ℓ i))
    (hrange : ∀ i : Fin 3, (regularRestriction ℓ i).range = AddSubgroup.zmultiples ((![12, 2, 2] : Fin 3 → ℤ) i)) :
    pageProduct ℓ C1 0 1 0 2 0 3 rfl rfl
      (sourcePageClass ℓ hinj hrange 0) (sourcePageClass ℓ hinj hrange 1) =
    (12 : ℤ) • sourcePageClass ℓ hinj hrange 2 := by
  let _ : T2Space (ToricClosed ℓ) := C1.2.2.2.2.2.2
  let _ : ∀ V : Opens (ToricClosed ℓ), ParacompactSpace V := C1.2.2.2.2.2.1
  have hμ := sheafCup_sourceSections ℓ C1 hinj hrange
  have e0 : CategoryTheory.Sheaf.Leray.resolutionPostnikovE₂AddEquiv (toricCuspCap.projectionHom ℓ)
      (toricCuspCap.Resolution ℓ) 0 1 (sourcePageClass ℓ hinj hrange 0) =
      (sourceLerayCoordinate ℓ 0 (hinj 0) (hrange 0)).symm 1 :=
    pageTwoTermEquivLeray_sourcePageClass ℓ hinj hrange 0
  have e1 : CategoryTheory.Sheaf.Leray.resolutionPostnikovE₂AddEquiv (toricCuspCap.projectionHom ℓ)
      (toricCuspCap.Resolution ℓ) 0 2 (sourcePageClass ℓ hinj hrange 1) =
      (sourceLerayCoordinate ℓ 1 (hinj 1) (hrange 1)).symm 1 :=
    pageTwoTermEquivLeray_sourcePageClass ℓ hinj hrange 1
  have e2 : CategoryTheory.Sheaf.Leray.resolutionPostnikovE₂AddEquiv (toricCuspCap.projectionHom ℓ)
      (toricCuspCap.Resolution ℓ) 0 (1 + 2) (sourcePageClass ℓ hinj hrange 2) =
      (sourceLerayCoordinate ℓ 2 (hinj 2) (hrange 2)).symm 1 :=
    pageTwoTermEquivLeray_sourcePageClass ℓ hinj hrange 2
  apply (CategoryTheory.Sheaf.Leray.resolutionPostnikovE₂AddEquiv (toricCuspCap.projectionHom ℓ)
    (toricCuspCap.Resolution ℓ) 0 (1 + 2)).injective
  have hL := CategoryTheory.Sheaf.Leray.SingularComparison.literalPageProduct_left_section
    (toricCuspCap.projectionHom ℓ) C1.2.2.2.2.1 (toricCuspCap.Resolution ℓ) 0 1 2
    (sourcePageClass ℓ hinj hrange 0) (sourcePageClass ℓ hinj hrange 1)
  refine hL.trans ?_
  rw [pow_zero, one_smul, map_zsmul, e0, e1, e2]
  apply (CategoryTheory.Sheaf.H.equiv₀ (directImage ℓ (1 + 2)) isTerminalTop).injective
  refine (CategoryTheory.Sheaf.H.equiv₀_naturality _ _ _).symm.trans ?_
  have q0 : CategoryTheory.Sheaf.H.equiv₀ (directImage ℓ 1) isTerminalTop
      ((sourceLerayCoordinate ℓ 0 (hinj 0) (hrange 0)).symm 1) =
      (sourceCoordinate ℓ 0 (hinj 0) (hrange 0)).symm 1 :=
    equiv₀_sourceLerayCoordinate_symm ℓ 0 (hinj 0) (hrange 0)
  have q1 : CategoryTheory.Sheaf.H.equiv₀ (directImage ℓ 2) isTerminalTop
      ((sourceLerayCoordinate ℓ 1 (hinj 1) (hrange 1)).symm 1) =
      (sourceCoordinate ℓ 1 (hinj 1) (hrange 1)).symm 1 :=
    equiv₀_sourceLerayCoordinate_symm ℓ 1 (hinj 1) (hrange 1)
  have q2 : CategoryTheory.Sheaf.H.equiv₀ (directImage ℓ (1 + 2)) isTerminalTop
      ((sourceLerayCoordinate ℓ 2 (hinj 2) (hrange 2)).symm 1) =
      (sourceCoordinate ℓ 2 (hinj 2) (hrange 2)).symm 1 :=
    equiv₀_sourceLerayCoordinate_symm ℓ 2 (hinj 2) (hrange 2)
  rw [map_zsmul, q0, q1, q2]
  have hid : (directImage ℓ 1).obj.map (homOfLE (show (⊤ : Opens CompactBase) ≤ ⊤ from le_top)).op
      ((sourceCoordinate ℓ 0 (hinj 0) (hrange 0)).symm 1) =
      (sourceCoordinate ℓ 0 (hinj 0) (hrange 0)).symm 1 := by
    rw [show (homOfLE (show (⊤ : Opens CompactBase) ≤ ⊤ from le_top)).op = 𝟙 (op ⊤) from rfl,
      CategoryTheory.Functor.map_id]
    rfl
  change (CategoryTheory.Sheaf.Leray.SingularComparison.sheafCup (toricCuspCap.projectionHom ℓ)
      C1.2.2.2.2.1 (toricCuspCap.Resolution ℓ) 1 2).val ⊤
      ((directImage ℓ 1).obj.map (homOfLE (show (⊤ : Opens CompactBase) ≤ ⊤ from le_top)).op
        ((sourceCoordinate ℓ 0 (hinj 0) (hrange 0)).symm 1))
      ((sourceCoordinate ℓ 1 (hinj 1) (hrange 1)).symm 1) = _
  rw [hid]
  exact hμ

/-! ## The mixed products of source and target classes

The four mixed products `t₀a₂`, `a₁t₁`, `t₁a₃`, `a₂t₂` (textbook P039a) are computed over a fixed
three-puncture cut: the section formulas of the page product turn each into the map induced on
`H²` by pairing with a source section; over `B°` that pairing covers a cup product with the
regular stalk value of the section (regular stalk cup formula, degree-zero unit); the top
comparison of the cut is natural in such coefficient maps; and the lattice factor of the
induced map on coinvariants is an exterior computation in the basis `γ, u, w, δ`. -/

/-- Sections of a composite of sheaf morphisms. -/
private theorem sheafHom_comp_apply {X : TopCat.{0}} {F G H : TopCat.Sheaf AddCommGrpCat.{0} X} (f : F ⟶ G)
    (g : G ⟶ H) (V : (Opens X)ᵒᵖ) (s : F.obj.obj V) :
    (f ≫ g).hom.app V s = g.hom.app V (f.hom.app V s) := rfl

/-- Sections of the restriction of a sheaf morphism to an open subspace. -/
private theorem restriction_map_apply {X : TopCat.{0}} (U : Opens X) {F G : TopCat.Sheaf AddCommGrpCat.{0} X}
    (f : F ⟶ G) (V : Opens U)
    (s : ((TopCat.Sheaf.OpenRestriction.restriction U).obj F).obj.obj (op V)) :
    ((TopCat.Sheaf.OpenRestriction.restriction U).map f).hom.app (op V) s =
      f.hom.app (op ((TopCat.Sheaf.OpenRestriction.openImage U).obj V)) s := rfl

/-- In positive degrees the marking of `F_{k+1}|_{B°}` is the comparison morphism. -/
private theorem regularMarkedIso_succ (ℓ : ℤ) (C1 : ProjectionTopology ℓ) (k : ℕ) :
    (regularMarkedIso ℓ C1 (k + 1)).hom = (regularComparisonData ℓ k).hom := rfl

/-- The value at a lift of the morphism descended from stalk comparison data. -/
private theorem stalkComparisonData_hom_value {G : Type} {E X M : Type} [Group G] [TopologicalSpace E]
    [TopologicalSpace X] [MulAction G E] [AddCommGroup M] [DistribMulAction G M] {p : E → X}
    {hp : IsQuotientCoveringMap p G} {F : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of X)}
    (D : PrincipalCoverLocalSystem.StalkComparisonData (M := M) p hp F) (V : Opens X)
    (y : F.obj.obj (op V)) (e : PrincipalCoverLocalSystem.LiftedOpen p V) :
    ((D.hom).hom.app (op V) y).val e = D.stalkMap e.1 (F.presheaf.germ V (p e.1) e.2 y) := rfl

/-- The stalk maps of the regular comparison data. -/
private theorem regularComparisonData_stalkMap (ℓ : ℤ) (k : ℕ) (z : regularLocus) :
    (regularComparisonData ℓ k).stalkMap z = stalkMap ℓ k z := rfl

/-- The germ of a section of `F|_U` is the restriction-stalk image of its germ in `F`. -/
private theorem germ_restriction_eq {X : TopCat.{0}} (U : Opens X) (F : TopCat.Sheaf AddCommGrpCat.{0} X)
    (V : Opens U) (x : U) (hx : x ∈ V)
    (s : F.obj.obj (Opposite.op ((TopCat.Sheaf.OpenRestriction.openImage U).obj V))) :
    ((TopCat.Sheaf.OpenRestriction.restriction U).obj F).presheaf.germ V x hx s =
      (TopCat.Sheaf.OpenRestriction.stalkIso U F x).hom
        (F.presheaf.germ ((TopCat.Sheaf.OpenRestriction.openImage U).obj V)
          ((TopCat.Sheaf.OpenRestriction.inclusion U) x)
          (TopCat.Sheaf.OpenRestriction.inclusion_mem_openImage U V x hx) s) := by
  rw [← TopCat.Sheaf.OpenRestriction.stalkIso_inv_germ, Iso.inv_hom_id_apply]

/-- The germ at a regular point of a section of `F_{k+1}|_{B°}` is the restriction-stalk image of
its germ in `F_{k+1}`. -/
private theorem regular_germ_eq (ℓ : ℤ) (k : ℕ) (V : Opens regularOpen) (z : regularLocus) (hz : regularMkOpen z ∈ V)
    (s : ((TopCat.Sheaf.OpenRestriction.restriction regularOpen).obj (directImage ℓ (k + 1))).obj.obj (op V)) :
    ((TopCat.Sheaf.OpenRestriction.restriction regularOpen).obj (directImage ℓ (k + 1))).presheaf.germ V
        (regularMkOpen z) hz s =
      (TopCat.Sheaf.OpenRestriction.stalkIso regularOpen (DirectImage ℓ k) (regularMkOpen z)).hom
        ((directImage ℓ (k + 1)).presheaf.germ ((TopCat.Sheaf.OpenRestriction.openImage regularOpen).obj V)
          ((baseMk z.1 : BaseOrbifold) : CompactBase)
          (TopCat.Sheaf.OpenRestriction.inclusion_mem_openImage regularOpen V (regularMkOpen z) hz) s) := by
  have h := TopCat.Sheaf.OpenRestriction.stalkIso_inv_germ regularOpen (directImage ℓ (k + 1)) V
    (regularMkOpen z) hz s
  have h2 := congrArg
    (TopCat.Sheaf.OpenRestriction.stalkIso regularOpen (directImage ℓ (k + 1)) (regularMkOpen z)).hom h
  rw [Iso.inv_hom_id_apply] at h2
  exact h2

/-- `regular_germ_eq` for a section typed in `F_{k+1}`. -/
private theorem regular_germ_eq' (ℓ : ℤ) (k : ℕ) (V : Opens regularOpen) (z : regularLocus) (hz : regularMkOpen z ∈ V)
    (s : (directImage ℓ (k + 1)).obj.obj (op ((TopCat.Sheaf.OpenRestriction.openImage regularOpen).obj V))) :
    ((TopCat.Sheaf.OpenRestriction.restriction regularOpen).obj (directImage ℓ (k + 1))).presheaf.germ V
        (regularMkOpen z) hz s =
      (TopCat.Sheaf.OpenRestriction.stalkIso regularOpen (DirectImage ℓ k) (regularMkOpen z)).hom
        ((directImage ℓ (k + 1)).presheaf.germ ((TopCat.Sheaf.OpenRestriction.openImage regularOpen).obj V)
          ((baseMk z.1 : BaseOrbifold) : CompactBase)
          (TopCat.Sheaf.OpenRestriction.inclusion_mem_openImage regularOpen V (regularMkOpen z) hz) s) :=
  regular_germ_eq ℓ k V z hz s

/-- Fixed-cut coefficient naturality in lattice coordinates: a morphism `F_b ⟶ F_c` whose
restriction to `B°` covers an equivariant coefficient map `φ` multiplies target lattice
coordinates by `K` if `φ` does so on coefficient classes. -/
private theorem targetComparison_map_coordinate (ℓ : ℤ) (C1 : ProjectionTopology ℓ)
    (C : TopCat.Sheaf.OrientedSurface.ThreePunctureCut CompactBaseCat regularOpen)
    (e₀ : regularLocus)
    (paths : ∀ i : Fin 2, Path (regularMkOpen e₀)
      (TopCat.Sheaf.OrientedSurface.ThreePunctureCut.faceCentre regularOpen C i))
    (i j : Fin 4) (f : directImage ℓ (targetDegree i) ⟶ directImage ℓ (targetDegree j))
    (φ : TorusCohomology (targetDegree i) →+ TorusCohomology (targetDegree j))
    (hφ : ∀ (g : Γ) (a : TorusCohomology (targetDegree i)), φ (g • a) = g • φ a)
    (hmark : (TopCat.Sheaf.OpenRestriction.restriction regularOpen).map f ≫
        (regularMarkedIso ℓ C1 (targetDegree j)).hom =
      (regularMarkedIso ℓ C1 (targetDegree i)).hom ≫
        TopCat.Sheaf.OrientedSurface.principalCoefficientMap regularMkOpen
          isQuotientCoveringMap_regularMkOpen φ hφ)
    (K : ℤ)
    (hK : ∀ w, targetLatticeCoordinate j (nativeCoefficientClass j (φ w)) =
      K * targetLatticeCoordinate i (nativeCoefficientClass i w))
    (z : CategoryTheory.Sheaf.H.{0} (directImage ℓ (targetDegree i)) 2) :
    targetLatticeCoordinate j (targetComparison ℓ j (nativeTopComparison ℓ C1 C e₀ paths j)
      (CategoryTheory.Sheaf.H.map f 2 z)) =
    K * targetLatticeCoordinate i (targetComparison ℓ i (nativeTopComparison ℓ C1 C e₀ paths i) z) := by
  have h := TopCat.Sheaf.OrientedSurface.cutTopComparison_restriction_natural regularOpen
    regularMkOpen isQuotientCoveringMap_regularMkOpen e₀ C paths _ _ f
    (regularMarkedIso ℓ C1 (targetDegree i)) (regularMarkedIso ℓ C1 (targetDegree j)) φ hφ hmark z
  change targetLatticeCoordinate j (nativeCoinvariantMarking j (TopCat.Sheaf.OrientedSurface.cutTopComparison regularOpen C
    regularMkOpen isQuotientCoveringMap_regularMkOpen e₀ _
    (regularMarkedIso ℓ C1 (targetDegree j)) paths
      (CategoryTheory.Sheaf.H.map ((TopCat.Sheaf.OpenRestriction.nearbyRestrictionUnit regularOpen).app _) 2
        (CategoryTheory.Sheaf.H.map f 2 z)))) =
    K * targetLatticeCoordinate i (nativeCoinvariantMarking i (TopCat.Sheaf.OrientedSurface.cutTopComparison regularOpen C
    regularMkOpen isQuotientCoveringMap_regularMkOpen e₀ _
    (regularMarkedIso ℓ C1 (targetDegree i)) paths
      (CategoryTheory.Sheaf.H.map ((TopCat.Sheaf.OpenRestriction.nearbyRestrictionUnit regularOpen).app _) 2 z)))
  rw [h]
  generalize TopCat.Sheaf.OrientedSurface.cutTopComparison regularOpen C
    regularMkOpen isQuotientCoveringMap_regularMkOpen e₀ _
    (regularMarkedIso ℓ C1 (targetDegree i)) paths
      (CategoryTheory.Sheaf.H.map ((TopCat.Sheaf.OpenRestriction.nearbyRestrictionUnit regularOpen).app _) 2 z) = c
  induction c using QuotientAddGroup.induction_on with
  | H w => exact hK w

/-- A page class whose Leray term is the image of a target class under a coefficient morphism
covering a coefficient map of lattice factor `K` is `K` times the target class. -/
private theorem pageProduct_coefficient (ℓ : ℤ) (C1 : ProjectionTopology ℓ)
    (C : TopCat.Sheaf.OrientedSurface.ThreePunctureCut CompactBaseCat regularOpen)
    (e₀ : regularLocus)
    (paths : ∀ i : Fin 2, Path (regularMkOpen e₀)
      (TopCat.Sheaf.OrientedSurface.ThreePunctureCut.faceCentre regularOpen C i))
    (i j : Fin 4) (f : directImage ℓ (targetDegree i) ⟶ directImage ℓ (targetDegree j))
    (φ : TorusCohomology (targetDegree i) →+ TorusCohomology (targetDegree j))
    (hφ : ∀ (g : Γ) (a : TorusCohomology (targetDegree i)), φ (g • a) = g • φ a)
    (hmark : (TopCat.Sheaf.OpenRestriction.restriction regularOpen).map f ≫
        (regularMarkedIso ℓ C1 (targetDegree j)).hom =
      (regularMarkedIso ℓ C1 (targetDegree i)).hom ≫
        TopCat.Sheaf.OrientedSurface.principalCoefficientMap regularMkOpen
          isQuotientCoveringMap_regularMkOpen φ hφ)
    (K : ℤ)
    (hK : ∀ w, targetLatticeCoordinate j (nativeCoefficientClass j (φ w)) =
      K * targetLatticeCoordinate i (nativeCoefficientClass i w))
    (x : ((toricCuspCap.spectralSequence ℓ).page 2).X (2, targetDegree j))
    (hx : CategoryTheory.Sheaf.Leray.resolutionPostnikovE₂AddEquiv (toricCuspCap.projectionHom ℓ)
      (toricCuspCap.Resolution ℓ) 2 (targetDegree j) x =
      CategoryTheory.Sheaf.H.map f 2
        (targetClass ℓ i (nativeTopComparison ℓ C1 C e₀ paths i) (nativeH2Family ℓ i))) :
    x = K • targetPageClass ℓ j (nativeTopComparison ℓ C1 C e₀ paths j) (nativeH2Family ℓ j) := by
  apply (CategoryTheory.Sheaf.Leray.resolutionPostnikovE₂AddEquiv (toricCuspCap.projectionHom ℓ)
    (toricCuspCap.Resolution ℓ) 2 (targetDegree j)).injective
  rw [hx, map_zsmul, targetPageClass, AddEquiv.apply_symm_apply]
  apply (targetCoordinate ℓ j (nativeTopComparison ℓ C1 C e₀ paths j) (nativeH2Family ℓ j)).injective
  rw [map_zsmul, targetClass_coordinate]
  change targetLatticeCoordinate j (targetComparison ℓ j (nativeTopComparison ℓ C1 C e₀ paths j)
    (CategoryTheory.Sheaf.H.map f 2
      (targetClass ℓ i (nativeTopComparison ℓ C1 C e₀ paths i) (nativeH2Family ℓ i)))) = K • 1
  rw [targetComparison_map_coordinate ℓ C1 C e₀ paths i j f φ hφ hmark K hK]
  change K * targetCoordinate ℓ i (nativeTopComparison ℓ C1 C e₀ paths i) (nativeH2Family ℓ i)
    (targetClass ℓ i (nativeTopComparison ℓ C1 C e₀ paths i) (nativeH2Family ℓ i)) = K • 1
  rw [targetClass_coordinate, smul_eq_mul]

/-- The source section `s_b = s_b⁻¹(1)` has, at every regular point, the stalk value of one
invariant class of coordinate `k_b`. -/
private theorem sourceSection_invariant (ℓ : ℤ) (i : Fin 3)
    (hinj : Function.Injective (regularRestriction ℓ i))
    (hrange : (regularRestriction ℓ i).range = AddSubgroup.zmultiples ((![12, 2, 2] : Fin 3 → ℤ) i)) :
    ∃ m : TorusInvariants i, torusInvariantsEquivInt i m = (![12, 2, 2] : Fin 3 → ℤ) i ∧
      ∀ z : regularLocus, stalkMap ℓ i z
        ((TopCat.Sheaf.OpenRestriction.stalkIso regularOpen (DirectImage ℓ i) (regularMkOpen z)).hom
          ((directImage ℓ (i.val + 1)).presheaf.germ ⊤ ((baseMk z.1 : BaseOrbifold) : CompactBase)
            trivial ((sourceCoordinate ℓ i hinj hrange).symm 1))) = m.1 := by
  refine ⟨regularSectionsEquivInvariants ℓ i
    ((TopCat.Sheaf.OpenRestriction.restrictionGlobalEquiv regularOpen (directImage ℓ (i.val + 1))).symm
      ((directImage ℓ (i.val + 1)).obj.map (homOfLE (show regularOpen ≤ ⊤ from le_top)).op
        ((sourceCoordinate ℓ i hinj hrange).symm 1))),
    regularRestriction_sourceSection ℓ i hinj hrange, fun z => ?_⟩
  rw [regularSectionsEquivInvariants_stalkMap ℓ i _ z, germ_restrictionGlobalEquiv]

/-- The lattice coordinate of a degree-zero coefficient class is its degree-zero coordinate. -/
private theorem tlc_zero (m : TorusCohomology 0) :
    targetLatticeCoordinate 0 (nativeCoefficientClass 0 m) = torusZeroCoordinate m := rfl

/-- The lattice coordinate of a degree-two coefficient class is the `(γδ, uw)` coordinate
`z_(γδ) + 6 z_(uw)` of its marked evaluation. -/
private theorem tlc_two (u : TorusCohomology 2) :
    targetLatticeCoordinate 2 (nativeCoefficientClass 2 u) =
      PeriodTorusHigherHomology.determinantCoordinate 4 2 (markedTorusEvaluation 2 u) ⟨3, by decide⟩ +
        6 * PeriodTorusHigherHomology.determinantCoordinate 4 2 (markedTorusEvaluation 2 u) ⟨2, by decide⟩ := by
  rw [markedTorusEvaluation_coordinates_2]
  rfl

/-! ### `t₀ a₂ = 24 t₂` -/

/-- Sections of the right pairing with a global section. -/
private theorem rightSectionMorphism_apply {Y : TopCat.{0}} (F G H : TopCat.Sheaf AddCommGrpCat.{0} Y)
    (μ : CategoryTheory.Sheaf.Leray.SingularComparison.SheafBilinear F G H) (y : G.obj.obj (op ⊤))
    (V : Opens Y) (x : F.obj.obj (op V)) :
    (CategoryTheory.Sheaf.Leray.SingularComparison.rightSectionMorphism F G H μ y).hom.app (op V) x =
      μ.val V x (G.obj.map (homOfLE (show V ≤ ⊤ from le_top)).op y) := rfl

/-- Multiplication of a fixed class by the degree-zero coordinate, `m ↦ ⟨m⟩ • a`. -/
private def zeroCup (b : ℕ) (a : TorusCohomology b) : TorusCohomology 0 →+ TorusCohomology b where
  toFun m := torusZeroCoordinate m • a
  map_zero' := by rw [map_zero, zero_smul]
  map_add' x y := by rw [map_add, add_smul]

/-- The value of `zeroCup`. -/
private theorem zeroCup_apply (b : ℕ) (a : TorusCohomology b) (m : TorusCohomology 0) :
    zeroCup b a m = torusZeroCoordinate m • a := rfl

/-- `zeroCup` with an invariant class is `Γ`-equivariant: `Γ` acts trivially on `H⁰`. -/
private theorem zeroCup_equivariant (b : ℕ) (a : TorusCohomology b) (ha : ∀ g : Γ, g • a = a)
    (g : Γ) (m : TorusCohomology 0) : zeroCup b a (g • m) = g • zeroCup b a m := by
  rw [zeroCup_apply, zeroCup_apply, torusZero_smul, smul_comm, ha]

/-- Over `B°`, right pairing of `F₀` with a global section of `F₂` whose regular stalk value is
the invariant class `a` covers the coefficient map `m ↦ ⟨m⟩ • a`: near every regular point a
section of `F₀ = ℤ` is a constant `k`, and the degree-zero unit acts by `μ(k, x) = k • x`
(`sheafCup_constantBaseUnit_two`). -/
private theorem zeroSection_marking (ℓ : ℤ) (C1 : ProjectionTopology ℓ)
    (y : (directImage ℓ 2).obj.obj (op ⊤)) (a : TorusCohomology 2)
    (hy : ∀ z : regularLocus, stalkMap ℓ 1 z
      ((TopCat.Sheaf.OpenRestriction.stalkIso regularOpen (DirectImage ℓ 1) (regularMkOpen z)).hom
        ((directImage ℓ 2).presheaf.germ ⊤ ((baseMk z.1 : BaseOrbifold) : CompactBase) trivial y)) = a)
    (ha : ∀ g : Γ, g • a = a) :
    letI : T2Space (ToricClosed ℓ) := C1.2.2.2.2.2.2
    letI : ∀ W : Opens (ToricClosed ℓ), ParacompactSpace W := C1.2.2.2.2.2.1
    (TopCat.Sheaf.OpenRestriction.restriction regularOpen).map
      (CategoryTheory.Sheaf.Leray.SingularComparison.rightSectionMorphism (directImage ℓ 0)
        (directImage ℓ 2) (directImage ℓ (1 + 1))
        (CategoryTheory.Sheaf.Leray.SingularComparison.sheafCup (toricCuspCap.projectionHom ℓ)
          C1.2.2.2.2.1 (toricCuspCap.Resolution ℓ) 0 2) y) ≫
        (regularMarkedIso ℓ C1 (1 + 1)).hom =
      (regularMarkedIso ℓ C1 0).hom ≫
        TopCat.Sheaf.OrientedSurface.principalCoefficientMap regularMkOpen
          isQuotientCoveringMap_regularMkOpen (zeroCup 2 a) (zeroCup_equivariant 2 a ha) := by
  let _ : T2Space (ToricClosed ℓ) := C1.2.2.2.2.2.2
  let _ : ∀ W : Opens (ToricClosed ℓ), ParacompactSpace W := C1.2.2.2.2.2.1
  have := degreeZeroUnit_isIso ℓ C1
  rw [← cancel_epi ((TopCat.Sheaf.OpenRestriction.restriction regularOpen).map (degreeZeroUnit ℓ))]
  rw [regularMarkedIso_succ ℓ C1 1]
  rw [show regularMarkedIso ℓ C1 0 = zeroRegularMarkedIso ℓ C1 from rfl]
  unfold zeroRegularMarkedIso
  rw [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv, asIso_inv, asIso_hom]
  conv_rhs => rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, IsIso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp]
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  obtain ⟨V⟩ := V
  apply ConcreteCategory.hom_ext
  intro t
  apply Subtype.ext
  apply LocallyConstant.ext
  intro e
  rw [sheafHom_comp_apply, sheafHom_comp_apply, sheafHom_comp_apply,
    TopCat.Sheaf.OrientedSurface.principalCoefficientMap_value,
    stalkComparisonData_hom_value, stalkComparisonData_hom_value, regularComparisonData_stalkMap,
    restriction_map_apply, restriction_map_apply, zeroCup_apply]
  show _ = torusZeroCoordinate (torusZeroCoordinate.symm (AddEquiv.ulift
    ((TopCat.ConstantSheaf.stalkIso CompactBaseCat (AddCommGrpCat.of (ULift.{0} ℤ))
      (regularMkOpen e.1).val).hom
      ((TopCat.Sheaf.OpenRestriction.stalkIso regularOpen baseUnitSheaf (regularMkOpen e.1)).inv
        (((TopCat.Sheaf.OpenRestriction.restriction regularOpen).obj baseUnitSheaf).presheaf.germ V
          (regularMkOpen e.1) e.2 t))))) • a
  rw [AddEquiv.apply_symm_apply]
  erw [TopCat.Sheaf.OpenRestriction.stalkIso_inv_germ]
  rw [regular_germ_eq']
  let oV := (TopCat.Sheaf.OpenRestriction.openImage regularOpen).obj V
  let P : CompactBase := ((baseMk e.1.1 : BaseOrbifold) : CompactBase)
  have hP : P ∈ oV :=
    TopCat.Sheaf.OpenRestriction.inclusion_mem_openImage regularOpen V (regularMkOpen e.1) e.2
  obtain ⟨W, hWV, ⟨k⟩, hPW, ht⟩ := ConstantCohomologyNaturality.exists_unit_restriction CompactBaseCat
    (AddCommGrpCat.of (ULift.{0} ℤ)) t P hP
  have hval : TopCat.ConstantSheaf.sectionValue oV t ⟨P, hP⟩ = ULift.up k := by
    rw [← TopCat.ConstantSheaf.sectionValue_restrict (homOfLE hWV) t ⟨P, hPW⟩, ← ht,
      TopCat.ConstantSheaf.sectionValue_unit]
  have hunit : (directImage ℓ 0).obj.map (homOfLE hWV).op ((degreeZeroUnit ℓ).hom.app (op oV) t) =
      (CategoryTheory.CochainComplex.MappingFibre.constantBaseUnit (toricCuspCap.projectionHom ℓ)).hom.app
        (op W) ((CategoryTheory.toSheafify (Opens.grothendieckTopology CompactBaseCat)
          ((Functor.const (Opens CompactBaseCat)ᵒᵖ).obj
            (AddCommGrpCat.of (ULift.{0} ℤ)))).app (op W) (ULift.up k)) := by
    refine (NatTrans.naturality_apply (degreeZeroUnit ℓ).hom (homOfLE hWV).op t).symm.trans ?_
    erw [← ht]
    rfl
  have hgerm : (directImage ℓ (1 + 1)).presheaf.germ oV P hP
      ((CategoryTheory.Sheaf.Leray.SingularComparison.sheafCup (toricCuspCap.projectionHom ℓ)
        C1.2.2.2.2.1 (toricCuspCap.Resolution ℓ) 0 2).val oV ((degreeZeroUnit ℓ).hom.app (op oV) t)
        ((directImage ℓ 2).obj.map (homOfLE (show oV ≤ ⊤ from le_top)).op y)) =
      k • (directImage ℓ 2).presheaf.germ ⊤ P trivial y := by
    rw [← TopCat.Presheaf.germ_res_apply _ (homOfLE hWV) P hPW]
    erw [(CategoryTheory.Sheaf.Leray.SingularComparison.sheafCup (toricCuspCap.projectionHom ℓ)
      C1.2.2.2.2.1 (toricCuspCap.Resolution ℓ) 0 2).property]
    rw [hunit, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
    erw [CategoryTheory.Sheaf.Leray.SingularComparison.sheafCup_constantBaseUnit_two]
    rw [map_zsmul]
    exact congrArg (k • ·) (TopCat.Presheaf.germ_res_apply _ _ P hPW y)
  have hR : (TopCat.ConstantSheaf.stalkIso CompactBaseCat (AddCommGrpCat.of (ULift.{0} ℤ))
      (regularMkOpen e.1).val).hom (baseUnitSheaf.presheaf.germ oV
        ((TopCat.Sheaf.OpenRestriction.inclusion regularOpen) (regularMkOpen e.1)) hP t) = ULift.up k := by
    have h1 := TopCat.Presheaf.germ_res_apply baseUnitSheaf.presheaf (homOfLE hWV)
      ((TopCat.Sheaf.OpenRestriction.inclusion regularOpen) (regularMkOpen e.1)) hPW t
    have h2 := ConcreteCategory.congr_hom
      (TopCat.ConstantSheaf.unit_germ_stalkIso_hom CompactBaseCat (AddCommGrpCat.of (ULift.{0} ℤ))
        ((TopCat.Sheaf.OpenRestriction.inclusion regularOpen) (regularMkOpen e.1)) W hPW)
      (ULift.up k)
    rw [← h1]
    erw [← ht]
    exact h2
  rw [rightSectionMorphism_apply, hgerm, hR]
  erw [map_zsmul, map_zsmul, hy]
  rfl

/-- The lattice factor of `m ↦ ⟨m⟩ • a` for `τ(a) = 2q`, from `ℤ` to `(∧² V)_G`: the
`(γδ, uw)` coordinate of `2q = 2uw + 12γδ` is `12 + 6 · 2 = 24`. -/
private theorem zeroTwo_lattice (a : TorusCohomology 2) (hτ : markedTorusEvaluation 2 a = (2 : ℤ) • exQ)
    (m : TorusCohomology 0) :
    targetLatticeCoordinate 2 (nativeCoefficientClass 2 (zeroCup 2 a m)) =
      24 * targetLatticeCoordinate 0 (nativeCoefficientClass 0 m) := by
  have h3 : (q ∘ Fin.rev) (⟨3, by decide⟩ : Fin ((4 : ℕ).choose 2)) = 6 := by decide
  have h2 : (q ∘ Fin.rev) (⟨2, by decide⟩ : Fin ((4 : ℕ).choose 2)) = 1 := by decide
  rw [zeroCup_apply, tlc_two, tlc_zero, map_zsmul, hτ, smul_smul, map_zsmul, Pi.smul_apply,
    Pi.smul_apply, detCoord_exQ, detCoord_exQ, h3, h2, smul_eq_mul, smul_eq_mul]
  ring

/-- `m_{2,0;0,2}(t₀, a₂) = 24 t₂` over a fixed cut (textbook P039a): by the right-section formula
the product is pairing with the source section `s₂`; by the degree-zero unit
(`sheafCup_constantBaseUnit_two`) this pairing sends the constant section `k` of `F₀ = ℤ` to
`k s₂`, whose regular stalk value is `2kq`; under the top comparison of the cut it is
`n ↦ n · 2q` on the coinvariants, and `[q] = 12[γδ]`, so `t₀` goes to `24 [γδ]`, the class of
`24 t₂`. -/
theorem target_zero_cup_source_two_geometric (ℓ : ℤ) (C1 : ProjectionTopology ℓ)
    (C : TopCat.Sheaf.OrientedSurface.ThreePunctureCut CompactBaseCat regularOpen)
    (e₀ : regularLocus)
    (paths : ∀ i : Fin 2, Path (regularMkOpen e₀)
      (TopCat.Sheaf.OrientedSurface.ThreePunctureCut.faceCentre regularOpen C i)) 
    
    
    (hinj : ∀ i : Fin 3, Function.Injective (regularRestriction ℓ i))
    (hrange : ∀ i : Fin 3, (regularRestriction ℓ i).range = AddSubgroup.zmultiples ((![12, 2, 2] : Fin 3 → ℤ) i))
     :
    pageProduct ℓ C1 2 0 0 2 2 2 rfl rfl (targetPageClass ℓ 0 ((nativeTopComparison ℓ C1 C e₀ paths) 0) ((nativeH2Family ℓ) 0)) (sourcePageClass ℓ hinj hrange 1) = (24 : ℤ) • (targetPageClass ℓ 2 ((nativeTopComparison ℓ C1 C e₀ paths) 2) ((nativeH2Family ℓ) 2)) := by
  let _ : T2Space (ToricClosed ℓ) := C1.2.2.2.2.2.2
  let _ : ∀ V : Opens (ToricClosed ℓ), ParacompactSpace V := C1.2.2.2.2.2.1
  obtain ⟨m, hm, hz⟩ := sourceSection_invariant ℓ 1 (hinj 1) (hrange 1)
  have ha : ∀ g : Γ, g • m.1 = m.1 := m.2
  have hτ : markedTorusEvaluation 2 m.1 = (2 : ℤ) • exQ := by
    rw [invariantTwo_marked, hm]
    rfl
  refine pageProduct_coefficient ℓ C1 C e₀ paths 0 2
    (CategoryTheory.Sheaf.Leray.SingularComparison.rightSectionMorphism (directImage ℓ 0)
      (directImage ℓ 2) (directImage ℓ (1 + 1))
      (CategoryTheory.Sheaf.Leray.SingularComparison.sheafCup (toricCuspCap.projectionHom ℓ)
        C1.2.2.2.2.1 (toricCuspCap.Resolution ℓ) 0 2)
      ((sourceCoordinate ℓ 1 (hinj 1) (hrange 1)).symm 1))
    (zeroCup 2 m.1) (zeroCup_equivariant 2 m.1 ha)
    (zeroSection_marking ℓ C1 _ m.1 hz ha) 24 (fun w => zeroTwo_lattice m.1 hτ w) _ ?_
  have e1 : CategoryTheory.Sheaf.Leray.resolutionPostnikovE₂AddEquiv (toricCuspCap.projectionHom ℓ)
      (toricCuspCap.Resolution ℓ) 0 2 (sourcePageClass ℓ hinj hrange 1) =
      (sourceLerayCoordinate ℓ 1 (hinj 1) (hrange 1)).symm 1 :=
    pageTwoTermEquivLeray_sourcePageClass ℓ hinj hrange 1
  have q1 : CategoryTheory.Sheaf.H.equiv₀ (directImage ℓ 2) isTerminalTop
      ((sourceLerayCoordinate ℓ 1 (hinj 1) (hrange 1)).symm 1) =
      (sourceCoordinate ℓ 1 (hinj 1) (hrange 1)).symm 1 :=
    equiv₀_sourceLerayCoordinate_symm ℓ 1 (hinj 1) (hrange 1)
  have hR := CategoryTheory.Sheaf.Leray.SingularComparison.literalPageProduct_right_section
    (toricCuspCap.projectionHom ℓ) C1.2.2.2.2.1 (toricCuspCap.Resolution ℓ) 2 0 2
    (targetPageClass ℓ 0 ((nativeTopComparison ℓ C1 C e₀ paths) 0) ((nativeH2Family ℓ) 0))
    (sourcePageClass ℓ hinj hrange 1)
  refine hR.trans ?_
  rw [e1, q1, targetPageClass]
  exact congrArg (CategoryTheory.Sheaf.H.map _ 2)
    ((CategoryTheory.Sheaf.Leray.resolutionPostnikovE₂AddEquiv (toricCuspCap.projectionHom ℓ)
      (toricCuspCap.Resolution ℓ) 2 (targetDegree 0)).apply_symm_apply _)

/-! ### `a₁ t₁ = 12 t₂` -/

/-- The coefficient isomorphism commutes with the action of `Γ`. -/
private theorem torusCoefficientEquiv_smul (b : ℕ) (g : Γ) (a : TorusCohomology b) :
    torusCoefficientEquiv b (g • a) =
      HomologicalComplex.homologyMap
        (AlgebraicTopology.SingularCochains.pullback (AddCommGrpCat.of ℤ) (torusActionMap g⁻¹)) b
          (torusCoefficientEquiv b a) := by
  have h : AlgebraicTopology.SingularCochains.pullback IntCoeff (torusActionMap g⁻¹) ≫
      (AlgebraicTopology.SingularCochains.coefficientIso (Torus 4)
        (A := IntCoeff) (B := AddCommGrpCat.of ℤ) AddEquiv.ulift).hom =
      (AlgebraicTopology.SingularCochains.coefficientIso (Torus 4)
        (A := IntCoeff) (B := AddCommGrpCat.of ℤ) AddEquiv.ulift).hom ≫
      AlgebraicTopology.SingularCochains.pullback (AddCommGrpCat.of ℤ) (torusActionMap g⁻¹) := by
    ext n c
    rfl
  have h2 := congrArg (fun f => HomologicalComplex.homologyMap f b) h
  simp only [HomologicalComplex.homologyMap_comp] at h2
  exact ConcreteCategory.congr_hom h2 a

/-- The cup product on the fibre torus is `Γ`-equivariant. -/
private theorem torusCup_smul (b c : ℕ) (g : Γ) (a : TorusCohomology b) (w : TorusCohomology c) :
    (torusCoefficientEquiv (b + c)).symm
      (AlgebraicTopology.SingularCochains.cohomologyCup (Torus 4) b c (torusCoefficientEquiv b (g • a))
        (torusCoefficientEquiv c (g • w))) =
    g • (torusCoefficientEquiv (b + c)).symm
      (AlgebraicTopology.SingularCochains.cohomologyCup (Torus 4) b c (torusCoefficientEquiv b a)
        (torusCoefficientEquiv c w)) := by
  apply (torusCoefficientEquiv (b + c)).injective
  rw [LinearEquiv.apply_symm_apply, torusCoefficientEquiv_smul (b + c), LinearEquiv.apply_symm_apply,
    torusCoefficientEquiv_smul b, torusCoefficientEquiv_smul c,
    AlgebraicTopology.SingularCochains.cohomologyCup_pullback]

/-- Cup product with a fixed class on the left, `w ↦ a ⌣ w`, on the integral cohomology of the
fibre torus. -/
private def leftCup (b c : ℕ) (a : TorusCohomology b) : TorusCohomology c →+ TorusCohomology (b + c) where
  toFun w := (torusCoefficientEquiv (b + c)).symm
    (AlgebraicTopology.SingularCochains.cohomologyCup (Torus 4) b c (torusCoefficientEquiv b a)
      (torusCoefficientEquiv c w))
  map_zero' := by simp
  map_add' x y := by simp

/-- The value of `leftCup`. -/
private theorem leftCup_apply (b c : ℕ) (a : TorusCohomology b) (w : TorusCohomology c) :
    leftCup b c a w = (torusCoefficientEquiv (b + c)).symm
      (AlgebraicTopology.SingularCochains.cohomologyCup (Torus 4) b c (torusCoefficientEquiv b a)
        (torusCoefficientEquiv c w)) := rfl

/-- Cup product on the left with an invariant class is `Γ`-equivariant. -/
private theorem leftCup_equivariant (b c : ℕ) (a : TorusCohomology b) (ha : ∀ g : Γ, g • a = a)
    (g : Γ) (w : TorusCohomology c) : leftCup b c a (g • w) = g • leftCup b c a w := by
  change _ = g • (torusCoefficientEquiv (b + c)).symm _
  rw [← torusCup_smul, ha]
  rfl

/-- Sections of the left pairing with a global section. -/
private theorem leftSectionMorphism_apply {Y : TopCat.{0}} (F G H : TopCat.Sheaf AddCommGrpCat.{0} Y)
    (μ : CategoryTheory.Sheaf.Leray.SingularComparison.SheafBilinear F G H) (x : F.obj.obj (op ⊤))
    (V : Opens Y) (y : G.obj.obj (op V)) :
    (CategoryTheory.Sheaf.Leray.SingularComparison.leftSectionMorphism F G H μ x).hom.app (op V) y =
      μ.val V (F.obj.map (homOfLE (show V ≤ ⊤ from le_top)).op x) y := rfl

/-- Over `B°`, left pairing with a global section of `F_{n+1}` whose regular stalk value is the
invariant class `a` covers the coefficient map `w ↦ a ⌣ w` (regular stalk cup formula). -/
private theorem leftSection_marking (ℓ : ℤ) (C1 : ProjectionTopology ℓ) (n m : ℕ)
    (x : (directImage ℓ (n + 1)).obj.obj (op ⊤)) (a : TorusCohomology (n + 1))
    (hx : ∀ z : regularLocus, stalkMap ℓ n z
      ((TopCat.Sheaf.OpenRestriction.stalkIso regularOpen (DirectImage ℓ n) (regularMkOpen z)).hom
        ((directImage ℓ (n + 1)).presheaf.germ ⊤ ((baseMk z.1 : BaseOrbifold) : CompactBase) trivial x)) = a)
    (ha : ∀ g : Γ, g • a = a) :
    letI : T2Space (ToricClosed ℓ) := C1.2.2.2.2.2.2
    letI : ∀ W : Opens (ToricClosed ℓ), ParacompactSpace W := C1.2.2.2.2.2.1
    (TopCat.Sheaf.OpenRestriction.restriction regularOpen).map
      (CategoryTheory.Sheaf.Leray.SingularComparison.leftSectionMorphism (directImage ℓ (n + 1))
        (directImage ℓ (m + 1)) (directImage ℓ ((n + 1) + (m + 1)))
        (CategoryTheory.Sheaf.Leray.SingularComparison.sheafCup (toricCuspCap.projectionHom ℓ)
          C1.2.2.2.2.1 (toricCuspCap.Resolution ℓ) (n + 1) (m + 1)) x) ≫
        (regularMarkedIso ℓ C1 ((n + 1) + (m + 1))).hom =
      (regularMarkedIso ℓ C1 (m + 1)).hom ≫
        TopCat.Sheaf.OrientedSurface.principalCoefficientMap regularMkOpen
          isQuotientCoveringMap_regularMkOpen (leftCup (n + 1) (m + 1) a)
          (leftCup_equivariant (n + 1) (m + 1) a ha) := by
  let _ : T2Space (ToricClosed ℓ) := C1.2.2.2.2.2.2
  let _ : ∀ W : Opens (ToricClosed ℓ), ParacompactSpace W := C1.2.2.2.2.2.1
  erw [regularMarkedIso_succ ℓ C1 (n + 1 + m), regularMarkedIso_succ ℓ C1 m]
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  obtain ⟨V⟩ := V
  apply ConcreteCategory.hom_ext
  intro s
  apply Subtype.ext
  apply LocallyConstant.ext
  intro e
  rw [sheafHom_comp_apply, sheafHom_comp_apply, TopCat.Sheaf.OrientedSurface.principalCoefficientMap_value,
    stalkComparisonData_hom_value, stalkComparisonData_hom_value, regularComparisonData_stalkMap,
    regularComparisonData_stalkMap, restriction_map_apply]
  rw [leftCup_apply, LinearEquiv.eq_symm_apply, germ_restriction_eq, regular_germ_eq]
  erw [leftSectionMorphism_apply]
  refine (regularStalk_sheafCup ℓ C1 n m ((TopCat.Sheaf.OpenRestriction.openImage regularOpen).obj V)
    e.1 (TopCat.Sheaf.OpenRestriction.inclusion_mem_openImage regularOpen V (regularMkOpen e.1) e.2)
    _ s).trans ?_
  have hres : (directImage ℓ (n + 1)).presheaf.germ ((TopCat.Sheaf.OpenRestriction.openImage regularOpen).obj V)
      ((baseMk e.1.1 : BaseOrbifold) : CompactBase)
      (TopCat.Sheaf.OpenRestriction.inclusion_mem_openImage regularOpen V (regularMkOpen e.1) e.2)
      ((directImage ℓ (n + 1)).obj.map (homOfLE (show (TopCat.Sheaf.OpenRestriction.openImage
        regularOpen).obj V ≤ ⊤ from le_top)).op x) =
      (directImage ℓ (n + 1)).presheaf.germ ⊤ ((baseMk e.1.1 : BaseOrbifold) : CompactBase) trivial x :=
    TopCat.Presheaf.germ_res_apply (directImage ℓ (n + 1)).presheaf _ _ _ x
  rw [hres, hx]

/-- The lattice coordinate of a degree-one coefficient class is the `δ` coordinate of its marked
evaluation. -/
private theorem tlc_one (w : TorusCohomology 1) :
    targetLatticeCoordinate 1 (nativeCoefficientClass 1 w) =
      PeriodTorusHigherHomology.determinantCoordinate 4 1 (markedTorusEvaluation 1 w) ⟨0, by decide⟩ := by
  rw [markedTorusEvaluation_coordinates_1]
  rfl

/-- The exterior product transported from the cup product: `Φ⁻¹(Φ A ⌣ Φ X)`. -/
private def wedgeE (b c : ℕ) : ⋀[ℤ]^b (Module.Dual ℤ (Fin 4 → ℤ)) →ₗ[ℤ]
    ⋀[ℤ]^c (Module.Dual ℤ (Fin 4 → ℤ)) →ₗ[ℤ] ⋀[ℤ]^(b + c) (Module.Dual ℤ (Fin 4 → ℤ)) :=
  LinearMap.compl₁₂ (LinearMap.compr₂ (AlgebraicTopology.SingularCochains.cohomologyCup (Torus 4) b c)
    (PeriodTorusHigherHomology.exteriorCohomology 4 (b + c)).symm.toLinearMap)
    (PeriodTorusHigherHomology.exteriorCohomology 4 b).toLinearMap
    (PeriodTorusHigherHomology.exteriorCohomology 4 c).toLinearMap

/-- The value of `wedgeE`. -/
private theorem wedgeE_apply (b c : ℕ) (A : ⋀[ℤ]^b (Module.Dual ℤ (Fin 4 → ℤ)))
    (X : ⋀[ℤ]^c (Module.Dual ℤ (Fin 4 → ℤ))) :
    wedgeE b c A X = (PeriodTorusHigherHomology.exteriorCohomology 4 (b + c)).symm
      (AlgebraicTopology.SingularCochains.cohomologyCup (Torus 4) b c
        (PeriodTorusHigherHomology.exteriorCohomology 4 b A)
        (PeriodTorusHigherHomology.exteriorCohomology 4 c X)) := rfl

/-- On coordinate wedges, `wedgeE` is concatenation of the coordinate lists. -/
private theorem wedgeE_cw (b c : ℕ) (k : Fin b → Fin 4) (k' : Fin c → Fin 4) :
    wedgeE b c (cw b k) (cw c k') = cw (b + c) (Fin.append k k') := by
  rw [wedgeE_apply, cw, cw, PeriodTorusHigherHomology.exteriorCohomology_cup,
    LinearEquiv.symm_apply_apply, cw]
  congr 1
  funext a
  refine Fin.addCases (fun i => ?_) (fun i => ?_) a
  · rw [Fin.append_left, Fin.append_left]
  · rw [Fin.append_right, Fin.append_right]

/-- The marked evaluation of `a ⌣ w` is the exterior product of the marked evaluations. -/
private theorem markedTorusEvaluation_leftCup (b c : ℕ) (a : TorusCohomology b) (w : TorusCohomology c) :
    markedTorusEvaluation (b + c) (leftCup b c a w) =
      wedgeE b c (markedTorusEvaluation b a) (markedTorusEvaluation c w) := by
  apply markedTorusEvaluation_eq
  rw [leftCup_apply, LinearEquiv.apply_symm_apply, wedgeE_apply, LinearEquiv.apply_symm_apply,
    ← torusCoefficientEquiv_eq_exterior, ← torusCoefficientEquiv_eq_exterior]

/-- Every element of `⋀ᵇ`, `b = 1, 2`, is the combination of the coordinate wedges with its
determinant coordinates. -/
private theorem expand_one (x : ⋀[ℤ]^1 (Module.Dual ℤ (Fin 4 → ℤ))) :
    x = ∑ i : Fin ((4 : ℕ).choose 1), PeriodTorusHigherHomology.determinantCoordinate 4 1 x i •
      cw 1 (fun a => SingularIntegralCohomology.coordinateEmbedding 4 1 i a) := by
  have hδ : ∀ i j : Fin ((4 : ℕ).choose 1), PeriodTorusHigherHomology.determinantCoordinate 4 1
      (cw 1 (fun a => SingularIntegralCohomology.coordinateEmbedding 4 1 i a)) j = if j = i then 1 else 0 := by
    intro i j
    rw [detCoord_cw, Matrix.det_unique]
    fin_cases i <;> fin_cases j <;> decide
  apply (PeriodTorusHigherHomology.determinantCoordinate 4 1).injective
  funext j
  simp only [map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hδ, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- A linear functional on `⋀¹` in the coordinate basis. -/
private theorem functional_expand_one (L : ⋀[ℤ]^1 (Module.Dual ℤ (Fin 4 → ℤ)) →ₗ[ℤ] ℤ)
    (X : ⋀[ℤ]^1 (Module.Dual ℤ (Fin 4 → ℤ))) :
    L X = ∑ i : Fin ((4 : ℕ).choose 1), PeriodTorusHigherHomology.determinantCoordinate 4 1 X i *
      L (cw 1 (fun a => SingularIntegralCohomology.coordinateEmbedding 4 1 i a)) := by
  conv_lhs => rw [expand_one X]
  simp only [map_sum, map_zsmul, smul_eq_mul]

/-- The `(γδ, uw)` coordinate functional `z_(γδ) + 6 z_(uw)` on `⋀²`. -/
private def twoFunctional : ⋀[ℤ]^2 (Module.Dual ℤ (Fin 4 → ℤ)) →ₗ[ℤ] ℤ :=
  (LinearMap.proj (⟨3, by decide⟩ : Fin ((4 : ℕ).choose 2)) +
    (6 : ℤ) • LinearMap.proj (⟨2, by decide⟩ : Fin ((4 : ℕ).choose 2))) ∘ₗ
    (PeriodTorusHigherHomology.determinantCoordinate 4 2).toLinearMap

/-- The value of `twoFunctional`. -/
private theorem twoFunctional_apply (Y : ⋀[ℤ]^2 (Module.Dual ℤ (Fin 4 → ℤ))) :
    twoFunctional Y = PeriodTorusHigherHomology.determinantCoordinate 4 2 Y ⟨3, by decide⟩ +
      6 * PeriodTorusHigherHomology.determinantCoordinate 4 2 Y ⟨2, by decide⟩ := rfl

/-- `12γ ∧ X` has `(γδ, uw)` coordinate `12` times the `δ` coordinate of `X`. -/
private theorem coefficient_leftOneOne (X : ⋀[ℤ]^1 (Module.Dual ℤ (Fin 4 → ℤ))) :
    twoFunctional (wedgeE 1 1 ((12 : ℤ) • exG) X) =
      12 * PeriodTorusHigherHomology.determinantCoordinate 4 1 X ⟨0, by decide⟩ := by
  have hL : ∀ i : Fin ((4 : ℕ).choose 1),
      (twoFunctional ∘ₗ wedgeE 1 1 ((12 : ℤ) • exG))
        (cw 1 (fun a => SingularIntegralCohomology.coordinateEmbedding 4 1 i a)) =
      if i = ⟨0, by decide⟩ then 12 else 0 := by
    intro i
    rw [LinearMap.comp_apply, map_zsmul, LinearMap.smul_apply, exG, wedgeE_cw, map_zsmul,
      twoFunctional_apply, detCoord_cw, detCoord_cw, Matrix.det_fin_two, Matrix.det_fin_two]
    fin_cases i <;> decide
  change (twoFunctional ∘ₗ wedgeE 1 1 ((12 : ℤ) • exG)) X = _
  rw [functional_expand_one, Finset.sum_eq_single (⟨0, by decide⟩ : Fin ((4 : ℕ).choose 1))]
  · rw [hL, if_pos rfl, mul_comm]
  · intro i _ hi
    rw [hL, if_neg hi, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The lattice factor of `w ↦ a ⌣ w` for `τ(a) = 12γ`, from `V_G` to `(∧² V)_G`. -/
private theorem leftOneOne_lattice (a : TorusCohomology 1) (hτ : markedTorusEvaluation 1 a = (12 : ℤ) • exG)
    (w : TorusCohomology 1) :
    targetLatticeCoordinate 2 (nativeCoefficientClass 2 (leftCup 1 1 a w)) =
      12 * targetLatticeCoordinate 1 (nativeCoefficientClass 1 w) := by
  rw [tlc_two, tlc_one, ← twoFunctional_apply]
  refine (congrArg twoFunctional (markedTorusEvaluation_leftCup 1 1 a w)).trans ?_
  rw [hτ, coefficient_leftOneOne]

/-- `m_{0,1;2,1}(a₁, t₁) = 12 t₂` over a fixed cut (textbook P039a): by the left-section formula
the product is pairing with the source section `s₁`, whose regular stalk value is `12γ`; under
the top comparison of the cut this pairing is `w ↦ 12γ ∧ w` on the coinvariants, which sends
the class `[δ]` of `t₁` to `12[γδ]`, the class of `12 t₂`. -/
theorem source_one_cup_target_one_geometric (ℓ : ℤ) (C1 : ProjectionTopology ℓ)
    (C : TopCat.Sheaf.OrientedSurface.ThreePunctureCut CompactBaseCat regularOpen)
    (e₀ : regularLocus)
    (paths : ∀ i : Fin 2, Path (regularMkOpen e₀)
      (TopCat.Sheaf.OrientedSurface.ThreePunctureCut.faceCentre regularOpen C i)) 
    
    
    (hinj : ∀ i : Fin 3, Function.Injective (regularRestriction ℓ i))
    (hrange : ∀ i : Fin 3, (regularRestriction ℓ i).range = AddSubgroup.zmultiples ((![12, 2, 2] : Fin 3 → ℤ) i))
     :
    pageProduct ℓ C1 0 1 2 1 2 2 rfl rfl (sourcePageClass ℓ hinj hrange 0) (targetPageClass ℓ 1 ((nativeTopComparison ℓ C1 C e₀ paths) 1) ((nativeH2Family ℓ) 1)) = (12 : ℤ) • (targetPageClass ℓ 2 ((nativeTopComparison ℓ C1 C e₀ paths) 2) ((nativeH2Family ℓ) 2)) := by
  let _ : T2Space (ToricClosed ℓ) := C1.2.2.2.2.2.2
  let _ : ∀ V : Opens (ToricClosed ℓ), ParacompactSpace V := C1.2.2.2.2.2.1
  obtain ⟨m, hm, hz⟩ := sourceSection_invariant ℓ 0 (hinj 0) (hrange 0)
  have ha : ∀ g : Γ, g • m.1 = m.1 := m.2
  have hτ : markedTorusEvaluation 1 m.1 = (12 : ℤ) • exG := by
    rw [invariantOne_marked, hm]
    rfl
  refine pageProduct_coefficient ℓ C1 C e₀ paths 1 2
    (CategoryTheory.Sheaf.Leray.SingularComparison.leftSectionMorphism (directImage ℓ (0 + 1))
      (directImage ℓ (0 + 1)) (directImage ℓ ((0 + 1) + (0 + 1)))
      (CategoryTheory.Sheaf.Leray.SingularComparison.sheafCup (toricCuspCap.projectionHom ℓ)
        C1.2.2.2.2.1 (toricCuspCap.Resolution ℓ) (0 + 1) (0 + 1))
      ((sourceCoordinate ℓ 0 (hinj 0) (hrange 0)).symm 1))
    (leftCup 1 1 m.1) (leftCup_equivariant 1 1 m.1 ha)
    (leftSection_marking ℓ C1 0 0 _ m.1 hz ha) 12 (fun w => ?_) _ ?_
  · exact leftOneOne_lattice m.1 hτ w
  · have e0 : CategoryTheory.Sheaf.Leray.resolutionPostnikovE₂AddEquiv (toricCuspCap.projectionHom ℓ)
        (toricCuspCap.Resolution ℓ) 0 1 (sourcePageClass ℓ hinj hrange 0) =
        (sourceLerayCoordinate ℓ 0 (hinj 0) (hrange 0)).symm 1 :=
      pageTwoTermEquivLeray_sourcePageClass ℓ hinj hrange 0
    have hL := CategoryTheory.Sheaf.Leray.SingularComparison.literalPageProduct_left_section
      (toricCuspCap.projectionHom ℓ) C1.2.2.2.2.1 (toricCuspCap.Resolution ℓ) 2 1 1
      (sourcePageClass ℓ hinj hrange 0)
      (targetPageClass ℓ 1 ((nativeTopComparison ℓ C1 C e₀ paths) 1) ((nativeH2Family ℓ) 1))
    have q0 : CategoryTheory.Sheaf.H.equiv₀ (directImage ℓ 1) isTerminalTop
        ((sourceLerayCoordinate ℓ 0 (hinj 0) (hrange 0)).symm 1) =
        (sourceCoordinate ℓ 0 (hinj 0) (hrange 0)).symm 1 :=
      equiv₀_sourceLerayCoordinate_symm ℓ 0 (hinj 0) (hrange 0)
    refine hL.trans ?_
    rw [show ((-1 : ℤ) ^ (1 * 2)) = 1 by norm_num, one_smul, e0, q0, targetPageClass]
    exact congrArg (CategoryTheory.Sheaf.H.map _ 2)
      ((CategoryTheory.Sheaf.Leray.resolutionPostnikovE₂AddEquiv (toricCuspCap.projectionHom ℓ)
        (toricCuspCap.Resolution ℓ) 2 (targetDegree 1)).apply_symm_apply _)

/-! ### `a₂ t₂ = 2 t₄` -/

/-- Every element of `⋀²` is the combination of the coordinate wedges with its determinant
coordinates. -/
private theorem expand_two (x : ⋀[ℤ]^2 (Module.Dual ℤ (Fin 4 → ℤ))) :
    x = ∑ i : Fin ((4 : ℕ).choose 2), PeriodTorusHigherHomology.determinantCoordinate 4 2 x i •
      cw 2 (fun a => SingularIntegralCohomology.coordinateEmbedding 4 2 i a) := by
  have hδ : ∀ i j : Fin ((4 : ℕ).choose 2), PeriodTorusHigherHomology.determinantCoordinate 4 2
      (cw 2 (fun a => SingularIntegralCohomology.coordinateEmbedding 4 2 i a)) j = if j = i then 1 else 0 := by
    intro i j
    rw [detCoord_cw, Matrix.det_fin_two]
    fin_cases i <;> fin_cases j <;> decide
  apply (PeriodTorusHigherHomology.determinantCoordinate 4 2).injective
  funext j
  simp only [map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hδ, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- A linear functional on `⋀²` in the coordinate basis. -/
private theorem functional_expand_two (L : ⋀[ℤ]^2 (Module.Dual ℤ (Fin 4 → ℤ)) →ₗ[ℤ] ℤ)
    (X : ⋀[ℤ]^2 (Module.Dual ℤ (Fin 4 → ℤ))) :
    L X = ∑ i : Fin ((4 : ℕ).choose 2), PeriodTorusHigherHomology.determinantCoordinate 4 2 X i *
      L (cw 2 (fun a => SingularIntegralCohomology.coordinateEmbedding 4 2 i a)) := by
  conv_lhs => rw [expand_two X]
  simp only [map_sum, map_zsmul, smul_eq_mul]

/-- The lattice coordinate of a degree-four coefficient class is the volume coordinate of its
marked evaluation. -/
private theorem tlc_four (u : TorusCohomology 4) :
    targetLatticeCoordinate 3 (nativeCoefficientClass 3 u) =
      PeriodTorusHigherHomology.determinantCoordinate 4 4 (markedTorusEvaluation 4 u) ⟨0, by decide⟩ := by
  rw [markedTorusEvaluation_subtorus 3 u ⟨0, by decide⟩]
  rfl

/-- The volume coordinate functional on `⋀⁴`. -/
private def fourFunctional : ⋀[ℤ]^4 (Module.Dual ℤ (Fin 4 → ℤ)) →ₗ[ℤ] ℤ :=
  LinearMap.proj (⟨0, by decide⟩ : Fin ((4 : ℕ).choose 4)) ∘ₗ
    (PeriodTorusHigherHomology.determinantCoordinate 4 4).toLinearMap

/-- The value of `fourFunctional`. -/
private theorem fourFunctional_apply (Y : ⋀[ℤ]^4 (Module.Dual ℤ (Fin 4 → ℤ))) :
    fourFunctional Y = PeriodTorusHigherHomology.determinantCoordinate 4 4 Y ⟨0, by decide⟩ := rfl

/-- `2q ∧ X` has volume coordinate `2` times the `(γδ, uw)` coordinate of `X`: `uw ∧ γδ` and
`γδ ∧ uw` are both `+γuwδ` (two transpositions). -/
private theorem coefficient_leftTwoTwo (X : ⋀[ℤ]^2 (Module.Dual ℤ (Fin 4 → ℤ))) :
    fourFunctional (wedgeE 2 2 ((2 : ℤ) • exQ) X) = 2 * twoFunctional X := by
  have hL : ∀ i : Fin ((4 : ℕ).choose 2),
      (fourFunctional ∘ₗ wedgeE 2 2 ((2 : ℤ) • exQ))
        (cw 2 (fun a => SingularIntegralCohomology.coordinateEmbedding 4 2 i a)) =
      2 * twoFunctional (cw 2 (fun a => SingularIntegralCohomology.coordinateEmbedding 4 2 i a)) := by
    intro i
    simp only [LinearMap.comp_apply, map_zsmul, map_add, LinearMap.smul_apply, LinearMap.add_apply,
      exQ, wedgeE_cw, fourFunctional_apply, twoFunctional_apply, smul_eq_mul, detCoord_cw]
    fin_cases i <;> decide
  change (fourFunctional ∘ₗ wedgeE 2 2 ((2 : ℤ) • exQ)) X = _
  rw [functional_expand_two, functional_expand_two twoFunctional X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hL]
  ring

/-- The lattice factor of `w ↦ a ⌣ w` for `τ(a) = 2q`, from `(∧² V)_G` to the volume line. -/
private theorem leftTwoTwo_lattice (a : TorusCohomology 2) (hτ : markedTorusEvaluation 2 a = (2 : ℤ) • exQ)
    (w : TorusCohomology 2) :
    targetLatticeCoordinate 3 (nativeCoefficientClass 3 (leftCup 2 2 a w)) =
      2 * targetLatticeCoordinate 2 (nativeCoefficientClass 2 w) := by
  refine (tlc_four (leftCup 2 2 a w)).trans ?_
  rw [tlc_two, ← fourFunctional_apply, ← twoFunctional_apply]
  have h : markedTorusEvaluation (2 + 2) (leftCup 2 2 a w) =
      wedgeE 2 2 (markedTorusEvaluation 2 a) (markedTorusEvaluation 2 w) :=
    markedTorusEvaluation_leftCup 2 2 a w
  erw [h]
  rw [hτ, coefficient_leftTwoTwo]

/-- `m_{0,2;2,2}(a₂, t₂) = 2 t₄` over a fixed cut (textbook P039a): by the left-section formula
the product is pairing with the source section `s₂`, whose regular stalk value is `2q`; under
the top comparison of the cut this pairing is `w ↦ 2q ∧ w`, which sends the class `[γδ]` of
`t₂` to `2[γuwδ]`, the class of `2 t₄`. -/
theorem source_two_cup_target_two_geometric (ℓ : ℤ) (C1 : ProjectionTopology ℓ)
    (C : TopCat.Sheaf.OrientedSurface.ThreePunctureCut CompactBaseCat regularOpen)
    (e₀ : regularLocus)
    (paths : ∀ i : Fin 2, Path (regularMkOpen e₀)
      (TopCat.Sheaf.OrientedSurface.ThreePunctureCut.faceCentre regularOpen C i)) 
    
    
    (hinj : ∀ i : Fin 3, Function.Injective (regularRestriction ℓ i))
    (hrange : ∀ i : Fin 3, (regularRestriction ℓ i).range = AddSubgroup.zmultiples ((![12, 2, 2] : Fin 3 → ℤ) i))
     :
    pageProduct ℓ C1 0 2 2 2 2 4 rfl rfl (sourcePageClass ℓ hinj hrange 1) (targetPageClass ℓ 2 ((nativeTopComparison ℓ C1 C e₀ paths) 2) ((nativeH2Family ℓ) 2)) = (2 : ℤ) • (targetPageClass ℓ 3 ((nativeTopComparison ℓ C1 C e₀ paths) 3) ((nativeH2Family ℓ) 3)) := by
  let _ : T2Space (ToricClosed ℓ) := C1.2.2.2.2.2.2
  let _ : ∀ V : Opens (ToricClosed ℓ), ParacompactSpace V := C1.2.2.2.2.2.1
  obtain ⟨m, hm, hz⟩ := sourceSection_invariant ℓ 1 (hinj 1) (hrange 1)
  have ha : ∀ g : Γ, g • m.1 = m.1 := m.2
  have hτ : markedTorusEvaluation 2 m.1 = (2 : ℤ) • exQ := by
    rw [invariantTwo_marked, hm]
    rfl
  refine pageProduct_coefficient ℓ C1 C e₀ paths 2 3
    (CategoryTheory.Sheaf.Leray.SingularComparison.leftSectionMorphism (directImage ℓ (1 + 1))
      (directImage ℓ (1 + 1)) (directImage ℓ ((1 + 1) + (1 + 1)))
      (CategoryTheory.Sheaf.Leray.SingularComparison.sheafCup (toricCuspCap.projectionHom ℓ)
        C1.2.2.2.2.1 (toricCuspCap.Resolution ℓ) (1 + 1) (1 + 1))
      ((sourceCoordinate ℓ 1 (hinj 1) (hrange 1)).symm 1))
    (leftCup 2 2 m.1) (leftCup_equivariant 2 2 m.1 ha)
    (leftSection_marking ℓ C1 1 1 _ m.1 hz ha) 2 (fun w => leftTwoTwo_lattice m.1 hτ w) _ ?_
  have e1 : CategoryTheory.Sheaf.Leray.resolutionPostnikovE₂AddEquiv (toricCuspCap.projectionHom ℓ)
      (toricCuspCap.Resolution ℓ) 0 2 (sourcePageClass ℓ hinj hrange 1) =
      (sourceLerayCoordinate ℓ 1 (hinj 1) (hrange 1)).symm 1 :=
    pageTwoTermEquivLeray_sourcePageClass ℓ hinj hrange 1
  have q1 : CategoryTheory.Sheaf.H.equiv₀ (directImage ℓ 2) isTerminalTop
      ((sourceLerayCoordinate ℓ 1 (hinj 1) (hrange 1)).symm 1) =
      (sourceCoordinate ℓ 1 (hinj 1) (hrange 1)).symm 1 :=
    equiv₀_sourceLerayCoordinate_symm ℓ 1 (hinj 1) (hrange 1)
  have hL := CategoryTheory.Sheaf.Leray.SingularComparison.literalPageProduct_left_section
    (toricCuspCap.projectionHom ℓ) C1.2.2.2.2.1 (toricCuspCap.Resolution ℓ) 2 2 2
    (sourcePageClass ℓ hinj hrange 1)
    (targetPageClass ℓ 2 ((nativeTopComparison ℓ C1 C e₀ paths) 2) ((nativeH2Family ℓ) 2))
  refine hL.trans ?_
  rw [show ((-1 : ℤ) ^ (2 * 2)) = 1 by norm_num, one_smul, e1, q1, targetPageClass]
  exact congrArg (CategoryTheory.Sheaf.H.map _ 2)
    ((CategoryTheory.Sheaf.Leray.resolutionPostnikovE₂AddEquiv (toricCuspCap.projectionHom ℓ)
      (toricCuspCap.Resolution ℓ) 2 (targetDegree 2)).apply_symm_apply _)

/-! ### `t₁ a₃ = -2 t₄` -/

/-- Cup product with a fixed class on the right, `w ↦ w ⌣ a`. -/
private def rightCup (b c : ℕ) (a : TorusCohomology c) : TorusCohomology b →+ TorusCohomology (b + c) where
  toFun w := (torusCoefficientEquiv (b + c)).symm
    (AlgebraicTopology.SingularCochains.cohomologyCup (Torus 4) b c (torusCoefficientEquiv b w)
      (torusCoefficientEquiv c a))
  map_zero' := by simp
  map_add' x y := by simp

/-- The value of `rightCup`. -/
private theorem rightCup_apply (b c : ℕ) (a : TorusCohomology c) (w : TorusCohomology b) :
    rightCup b c a w = (torusCoefficientEquiv (b + c)).symm
      (AlgebraicTopology.SingularCochains.cohomologyCup (Torus 4) b c (torusCoefficientEquiv b w)
        (torusCoefficientEquiv c a)) := rfl

/-- Cup product on the right with an invariant class is `Γ`-equivariant. -/
private theorem rightCup_equivariant (b c : ℕ) (a : TorusCohomology c) (ha : ∀ g : Γ, g • a = a)
    (g : Γ) (w : TorusCohomology b) : rightCup b c a (g • w) = g • rightCup b c a w := by
  change _ = g • (torusCoefficientEquiv (b + c)).symm _
  rw [← torusCup_smul, ha]
  rfl

/-- Over `B°`, right pairing with a global section of `F_{m+1}` whose regular stalk value is the
invariant class `a` covers the coefficient map `w ↦ w ⌣ a` (regular stalk cup formula). -/
private theorem rightSection_marking (ℓ : ℤ) (C1 : ProjectionTopology ℓ) (n m : ℕ)
    (y : (directImage ℓ (m + 1)).obj.obj (op ⊤)) (a : TorusCohomology (m + 1))
    (hy : ∀ z : regularLocus, stalkMap ℓ m z
      ((TopCat.Sheaf.OpenRestriction.stalkIso regularOpen (DirectImage ℓ m) (regularMkOpen z)).hom
        ((directImage ℓ (m + 1)).presheaf.germ ⊤ ((baseMk z.1 : BaseOrbifold) : CompactBase) trivial y)) = a)
    (ha : ∀ g : Γ, g • a = a) :
    letI : T2Space (ToricClosed ℓ) := C1.2.2.2.2.2.2
    letI : ∀ W : Opens (ToricClosed ℓ), ParacompactSpace W := C1.2.2.2.2.2.1
    (TopCat.Sheaf.OpenRestriction.restriction regularOpen).map
      (CategoryTheory.Sheaf.Leray.SingularComparison.rightSectionMorphism (directImage ℓ (n + 1))
        (directImage ℓ (m + 1)) (directImage ℓ ((n + 1) + (m + 1)))
        (CategoryTheory.Sheaf.Leray.SingularComparison.sheafCup (toricCuspCap.projectionHom ℓ)
          C1.2.2.2.2.1 (toricCuspCap.Resolution ℓ) (n + 1) (m + 1)) y) ≫
        (regularMarkedIso ℓ C1 ((n + 1) + (m + 1))).hom =
      (regularMarkedIso ℓ C1 (n + 1)).hom ≫
        TopCat.Sheaf.OrientedSurface.principalCoefficientMap regularMkOpen
          isQuotientCoveringMap_regularMkOpen (rightCup (n + 1) (m + 1) a)
          (rightCup_equivariant (n + 1) (m + 1) a ha) := by
  let _ : T2Space (ToricClosed ℓ) := C1.2.2.2.2.2.2
  let _ : ∀ W : Opens (ToricClosed ℓ), ParacompactSpace W := C1.2.2.2.2.2.1
  erw [regularMarkedIso_succ ℓ C1 (n + 1 + m), regularMarkedIso_succ ℓ C1 n]
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  obtain ⟨V⟩ := V
  apply ConcreteCategory.hom_ext
  intro s
  apply Subtype.ext
  apply LocallyConstant.ext
  intro e
  rw [sheafHom_comp_apply, sheafHom_comp_apply, TopCat.Sheaf.OrientedSurface.principalCoefficientMap_value,
    stalkComparisonData_hom_value, stalkComparisonData_hom_value, regularComparisonData_stalkMap,
    regularComparisonData_stalkMap, restriction_map_apply]
  rw [rightCup_apply, LinearEquiv.eq_symm_apply, germ_restriction_eq, regular_germ_eq]
  erw [rightSectionMorphism_apply]
  refine (regularStalk_sheafCup ℓ C1 n m ((TopCat.Sheaf.OpenRestriction.openImage regularOpen).obj V)
    e.1 (TopCat.Sheaf.OpenRestriction.inclusion_mem_openImage regularOpen V (regularMkOpen e.1) e.2)
    s _).trans ?_
  have hres : (directImage ℓ (m + 1)).presheaf.germ ((TopCat.Sheaf.OpenRestriction.openImage regularOpen).obj V)
      ((baseMk e.1.1 : BaseOrbifold) : CompactBase)
      (TopCat.Sheaf.OpenRestriction.inclusion_mem_openImage regularOpen V (regularMkOpen e.1) e.2)
      ((directImage ℓ (m + 1)).obj.map (homOfLE (show (TopCat.Sheaf.OpenRestriction.openImage
        regularOpen).obj V ≤ ⊤ from le_top)).op y) =
      (directImage ℓ (m + 1)).presheaf.germ ⊤ ((baseMk e.1.1 : BaseOrbifold) : CompactBase) trivial y :=
    TopCat.Presheaf.germ_res_apply (directImage ℓ (m + 1)).presheaf _ _ _ y
  rw [hres, hy]

/-- The marked evaluation of `w ⌣ a` is the exterior product of the marked evaluations. -/
private theorem markedTorusEvaluation_rightCup (b c : ℕ) (a : TorusCohomology c) (w : TorusCohomology b) :
    markedTorusEvaluation (b + c) (rightCup b c a w) =
      wedgeE b c (markedTorusEvaluation b w) (markedTorusEvaluation c a) := by
  apply markedTorusEvaluation_eq
  rw [rightCup_apply, LinearEquiv.apply_symm_apply, wedgeE_apply, LinearEquiv.apply_symm_apply,
    ← torusCoefficientEquiv_eq_exterior, ← torusCoefficientEquiv_eq_exterior]

/-- The dual coordinate vector of an invariant degree-three class is its coordinate times `γuw`. -/
private theorem invariantThree_vector (m : TorusInvariants 2) :
    dualCoords PeriodTorusHigherHomology.coordinateTorusH3Coordinates (torusCohomologyDual 2 m.1) =
      torusInvariantsEquivInt 2 m • γuw := by
  have h := congrArg Subtype.val ((torusInvariantsEquivInt 2).symm_apply_apply m)
  rw [← h]
  generalize torusInvariantsEquivInt 2 m = c
  exact ((torusCohomologyDual 2).trans
    (dualCoords PeriodTorusHigherHomology.coordinateTorusH3Coordinates).toAddEquiv).apply_symm_apply
      (c • γuw)

/-- The marked evaluation of an invariant degree-three class is its coordinate times `γuw`. -/
private theorem invariantThree_marked' (m : TorusInvariants 2) :
    markedTorusEvaluation 3 m.1 = torusInvariantsEquivInt 2 m • exH := by
  apply (PeriodTorusHigherHomology.determinantCoordinate 4 3).injective
  funext i
  rw [markedTorusEvaluation_coordinates_3, map_zsmul, Pi.smul_apply, detCoord_exH]
  exact congrFun (invariantThree_vector m) (Fin.rev i)

/-- `X ∧ 2γuw` has volume coordinate `-2` times the `δ` coordinate of `X`: `δ ∧ γuw = -γuwδ`
(three transpositions). -/
private theorem coefficient_rightOneThree (X : ⋀[ℤ]^1 (Module.Dual ℤ (Fin 4 → ℤ))) :
    fourFunctional (wedgeE 1 3 X ((2 : ℤ) • exH)) =
      -2 * PeriodTorusHigherHomology.determinantCoordinate 4 1 X ⟨0, by decide⟩ := by
  have hL : ∀ i : Fin ((4 : ℕ).choose 1),
      (fourFunctional ∘ₗ (wedgeE 1 3).flip ((2 : ℤ) • exH))
        (cw 1 (fun a => SingularIntegralCohomology.coordinateEmbedding 4 1 i a)) =
      if i = ⟨0, by decide⟩ then -2 else 0 := by
    intro i
    simp only [LinearMap.comp_apply, map_zsmul, LinearMap.smul_apply, LinearMap.flip_apply, exH,
      wedgeE_cw, fourFunctional_apply, smul_eq_mul, detCoord_cw]
    fin_cases i <;> decide
  change (fourFunctional ∘ₗ (wedgeE 1 3).flip ((2 : ℤ) • exH)) X = _
  rw [functional_expand_one, Finset.sum_eq_single (⟨0, by decide⟩ : Fin ((4 : ℕ).choose 1))]
  · rw [hL, if_pos rfl, mul_comm]
  · intro i _ hi
    rw [hL, if_neg hi, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The lattice factor of `w ↦ w ⌣ a` for `τ(a) = 2γuw`, from `V_G` to the volume line. -/
private theorem rightOneThree_lattice (a : TorusCohomology 3) (hτ : markedTorusEvaluation 3 a = (2 : ℤ) • exH)
    (w : TorusCohomology 1) :
    targetLatticeCoordinate 3 (nativeCoefficientClass 3 (rightCup 1 3 a w)) =
      -2 * targetLatticeCoordinate 1 (nativeCoefficientClass 1 w) := by
  refine (tlc_four (rightCup 1 3 a w)).trans ?_
  rw [tlc_one, ← fourFunctional_apply]
  have h : markedTorusEvaluation (1 + 3) (rightCup 1 3 a w) =
      wedgeE 1 3 (markedTorusEvaluation 1 w) (markedTorusEvaluation 3 a) :=
    markedTorusEvaluation_rightCup 1 3 a w
  erw [h]
  rw [hτ, coefficient_rightOneThree]

/-- `m_{2,1;0,3}(t₁, a₃) = -2 t₄` over a fixed cut (textbook P039a): by the right-section formula
the product is pairing with the source section `s₃`, whose regular stalk value is `2γuw`; under
the top comparison of the cut this pairing is `w ↦ w ∧ 2γuw`, which sends the class `[δ]` of
`t₁` to `2 δ ∧ γuw = -2[γuwδ]`, the class of `-2 t₄`. -/
theorem target_one_cup_source_three_geometric (ℓ : ℤ) (C1 : ProjectionTopology ℓ)
    (C : TopCat.Sheaf.OrientedSurface.ThreePunctureCut CompactBaseCat regularOpen)
    (e₀ : regularLocus)
    (paths : ∀ i : Fin 2, Path (regularMkOpen e₀)
      (TopCat.Sheaf.OrientedSurface.ThreePunctureCut.faceCentre regularOpen C i)) 
    
    
    (hinj : ∀ i : Fin 3, Function.Injective (regularRestriction ℓ i))
    (hrange : ∀ i : Fin 3, (regularRestriction ℓ i).range = AddSubgroup.zmultiples ((![12, 2, 2] : Fin 3 → ℤ) i))
     :
    pageProduct ℓ C1 2 1 0 3 2 4 rfl rfl (targetPageClass ℓ 1 ((nativeTopComparison ℓ C1 C e₀ paths) 1) ((nativeH2Family ℓ) 1)) (sourcePageClass ℓ hinj hrange 2) = (-2 : ℤ) • (targetPageClass ℓ 3 ((nativeTopComparison ℓ C1 C e₀ paths) 3) ((nativeH2Family ℓ) 3)) := by
  let _ : T2Space (ToricClosed ℓ) := C1.2.2.2.2.2.2
  let _ : ∀ V : Opens (ToricClosed ℓ), ParacompactSpace V := C1.2.2.2.2.2.1
  obtain ⟨m, hm, hz⟩ := sourceSection_invariant ℓ 2 (hinj 2) (hrange 2)
  have ha : ∀ g : Γ, g • m.1 = m.1 := m.2
  have hτ : markedTorusEvaluation 3 m.1 = (2 : ℤ) • exH := by
    rw [invariantThree_marked', hm]
    rfl
  refine pageProduct_coefficient ℓ C1 C e₀ paths 1 3
    (CategoryTheory.Sheaf.Leray.SingularComparison.rightSectionMorphism (directImage ℓ (0 + 1))
      (directImage ℓ (2 + 1)) (directImage ℓ ((0 + 1) + (2 + 1)))
      (CategoryTheory.Sheaf.Leray.SingularComparison.sheafCup (toricCuspCap.projectionHom ℓ)
        C1.2.2.2.2.1 (toricCuspCap.Resolution ℓ) (0 + 1) (2 + 1))
      ((sourceCoordinate ℓ 2 (hinj 2) (hrange 2)).symm 1))
    (rightCup 1 3 m.1) (rightCup_equivariant 1 3 m.1 ha)
    (rightSection_marking ℓ C1 0 2 _ m.1 hz ha) (-2) (fun w => rightOneThree_lattice m.1 hτ w) _ ?_
  have e2 : CategoryTheory.Sheaf.Leray.resolutionPostnikovE₂AddEquiv (toricCuspCap.projectionHom ℓ)
      (toricCuspCap.Resolution ℓ) 0 3 (sourcePageClass ℓ hinj hrange 2) =
      (sourceLerayCoordinate ℓ 2 (hinj 2) (hrange 2)).symm 1 :=
    pageTwoTermEquivLeray_sourcePageClass ℓ hinj hrange 2
  have q2 : CategoryTheory.Sheaf.H.equiv₀ (directImage ℓ 3) isTerminalTop
      ((sourceLerayCoordinate ℓ 2 (hinj 2) (hrange 2)).symm 1) =
      (sourceCoordinate ℓ 2 (hinj 2) (hrange 2)).symm 1 :=
    equiv₀_sourceLerayCoordinate_symm ℓ 2 (hinj 2) (hrange 2)
  have hR := CategoryTheory.Sheaf.Leray.SingularComparison.literalPageProduct_right_section
    (toricCuspCap.projectionHom ℓ) C1.2.2.2.2.1 (toricCuspCap.Resolution ℓ) 2 1 3
    (targetPageClass ℓ 1 ((nativeTopComparison ℓ C1 C e₀ paths) 1) ((nativeH2Family ℓ) 1))
    (sourcePageClass ℓ hinj hrange 2)
  refine hR.trans ?_
  rw [e2, q2, targetPageClass]
  exact congrArg (CategoryTheory.Sheaf.H.map _ 2)
    ((CategoryTheory.Sheaf.Leray.resolutionPostnikovE₂AddEquiv (toricCuspCap.projectionHom ℓ)
      (toricCuspCap.Resolution ℓ) 2 (targetDegree 1)).apply_symm_apply _)

end Center.Native.ForwardPage
