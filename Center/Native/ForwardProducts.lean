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

end Center.Native.ForwardPage
