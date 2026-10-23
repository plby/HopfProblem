/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.Affine.Quotient

/-! # Fibres of affine quotients with an exact translation kernel -/

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace ComplexGeometry
universe uB uE uV uW uF uG uT
section
variable {B : Type uB} [TopologicalSpace B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {a : Atlas E B} {G : Type uG} [Group G] [MulAction G B]
variable {T : Type uT} [Group T] [MulAction T B]
variable (D : ConstantAffineAction a V T) (Λ : Submodule ℤ V)
structure ExactLatticeExtension where
  project : T →* G
  surjective : Function.Surjective project
  translations : Multiplicative Λ →* T
  injective : Function.Injective translations
  kernel : project.ker = translations.range
  base : ∀ g : T, ∀ b : B, g • b = project g • b
  base_kernel : ∀ g : T, (∀ b : B, g • b = b) ↔ g ∈ translations.range
  translation_linear : ∀ v : Λ, D.linear (translations (Multiplicative.ofAdd v)) =
    ContinuousLinearEquiv.refl ℝ V
  translation_shift : ∀ v : Λ, D.shift (translations (Multiplicative.ofAdd v)) = v.val
variable (K : ExactLatticeExtension (G := G) D Λ)

/-- The affine map on the real vector space associated with an element of the extension. -/
def extensionAffine (g : T) (v : V) : V := D.linear g v + D.shift g

theorem extensionAffine_one (v : V) : extensionAffine D 1 v = v := by
  simp [extensionAffine, D.shift_one]
  rfl

theorem extensionAffine_mul (g h : T) (v : V) :
    extensionAffine D (g*h) v = extensionAffine D g (extensionAffine D h v) := by
  simp only [extensionAffine, D.shift_mul, map_mul, map_add]
  change D.linear g (D.linear h v) + (D.linear g (D.shift h) + D.shift g) =
    (D.linear g (D.linear h v) + D.linear g (D.shift h)) + D.shift g
  abel

theorem extensionAffine_translation (v : Λ) (w : V) :
    extensionAffine D (K.translations (Multiplicative.ofAdd v)) w = w + v.val := by
  simp only [extensionAffine, K.translation_linear, K.translation_shift, ContinuousLinearEquiv.refl_apply]

/-- Elements with the same image differ by a lattice translation on the left. -/
theorem extension_same_projection (g h : T) (he : K.project g = K.project h) :
    ∃ v : Λ, g = K.translations (Multiplicative.ofAdd v) * h := by
  have hk : g*h⁻¹ ∈ K.project.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, he, mul_inv_cancel]
  rw [K.kernel] at hk
  obtain ⟨v,hv⟩ := hk
  exact ⟨Multiplicative.toAdd v, by rw [ofAdd_toAdd, hv, inv_mul_cancel_right]⟩

include K
/-- Conjugating a translation transports its vector by the linear part. -/
theorem extension_linear_mem (g : T) {v : V} (hv : v ∈ Λ) : D.linear g v ∈ Λ := by
  let t := K.translations (Multiplicative.ofAdd (⟨v,hv⟩ : Λ))
  have ht : K.project t = 1 := by
    apply MonoidHom.mem_ker.mp
    rw [K.kernel]
    exact ⟨_,rfl⟩
  obtain ⟨w,hw⟩ := extension_same_projection D Λ K (g*t*g⁻¹) 1 (by simp [ht])
  have he := congrArg (fun k => extensionAffine D k 0) hw
  rw [mul_one, extensionAffine_translation] at he
  have hc : extensionAffine D (g*t*g⁻¹) 0 = D.linear g v := by
    rw [extensionAffine_mul, extensionAffine_mul, extensionAffine_translation]
    change D.linear g (extensionAffine D g⁻¹ 0 + v) + D.shift g = D.linear g v
    rw [map_add, add_right_comm]
    have hi : D.linear g (extensionAffine D g⁻¹ 0) + D.shift g = 0 := by
      rw [← extensionAffine, ← extensionAffine_mul, mul_inv_cancel, extensionAffine_one]
    rw [hi, zero_add]
  rw [hc, zero_add] at he
  exact he.symm ▸ w.property

theorem extension_lattice_invariant (g : T) (v : V) :
    v ∈ Λ ↔ D.linear g v ∈ Λ := by
  constructor
  · exact extension_linear_mem D Λ K g
  · intro hv
    have h := extension_linear_mem D Λ K g⁻¹ hv
    rw [map_inv] at h
    change (D.linear g).symm (D.linear g v) ∈ Λ at h
    simpa using h

def extensionProjection [FiniteDimensional ℂ E] [FiniteDimensional ℝ V] (K : ExactLatticeExtension (G := G) D Λ) : ConstantAffineQuotient D → MulAction.orbitRel.Quotient G B :=
  letI := D.action
  Quotient.map Prod.fst (by
    rintro p q ⟨g,hg⟩
    refine ⟨K.project g, ?_⟩
    change K.project g • q.1 = p.1
    rw [← K.base]
    exact congrArg Prod.fst hg)

theorem extensionProjection_mk (b : B) (v : V) :
    extensionProjection D Λ K (constantAffineMk D (b,v)) = Quotient.mk _ b := rfl

/-- An affine element descends to the quotient by the invariant lattice. -/
def extensionTorusMap (g : T) : (V ⧸ Λ) → (V ⧸ Λ) :=
  Quotient.lift (fun v => Λ.mkQ (extensionAffine D g v)) (by
    intro v w hvw
    apply (Submodule.Quotient.eq Λ).mpr
    have hvw' : v-w ∈ Λ := (Submodule.quotientRel_def Λ).mp hvw
    have he : extensionAffine D g v - extensionAffine D g w = D.linear g (v-w) := by
      simp only [extensionAffine, map_sub]
      abel
    rw [he]
    exact (extension_lattice_invariant D Λ K g (v-w)).mp hvw')

theorem extensionTorusMap_mk (g : T) (v : V) :
    extensionTorusMap D Λ K g (Λ.mkQ v) = Λ.mkQ (extensionAffine D g v) := rfl

/-- The descended map depends only on the image in the quotient group. -/
theorem extensionTorusMap_eq (g h : T) (he : K.project g = K.project h) :
    extensionTorusMap D Λ K g = extensionTorusMap D Λ K h := by
  obtain ⟨w,rfl⟩ := extension_same_projection D Λ K g h he
  funext v
  induction v using Submodule.Quotient.induction_on with | H v =>
    change Λ.mkQ (extensionAffine D (K.translations (Multiplicative.ofAdd w) * h) v) = Λ.mkQ (extensionAffine D h v)
    rw [extensionAffine_mul, extensionAffine_translation]
    rw [map_add]
    simp

/-- The affine quotient action obtained by choosing lifts in the extension. -/
def extensionTorusAction : MulAction G (V ⧸ Λ) where
  smul g := extensionTorusMap D Λ K (K.surjective g).choose
  one_smul v := by
    change extensionTorusMap D Λ K (K.surjective 1).choose v = v
    have he := extensionTorusMap_eq D Λ K (K.surjective 1).choose 1 (by
      rw [(K.surjective 1).choose_spec, map_one])
    rw [he]
    induction v using Submodule.Quotient.induction_on with | H v =>
      change Λ.mkQ (extensionAffine D 1 v) = Λ.mkQ v
      rw [extensionAffine_one]
  mul_smul g h v := by
    change extensionTorusMap D Λ K (K.surjective (g*h)).choose v =
      extensionTorusMap D Λ K (K.surjective g).choose (extensionTorusMap D Λ K (K.surjective h).choose v)
    have he := extensionTorusMap_eq D Λ K (K.surjective (g*h)).choose
      ((K.surjective g).choose * (K.surjective h).choose) (by
        rw [(K.surjective (g*h)).choose_spec, map_mul,
          (K.surjective g).choose_spec, (K.surjective h).choose_spec])
    rw [he]
    induction v using Submodule.Quotient.induction_on with | H v =>
      change Λ.mkQ (extensionAffine D ((K.surjective g).choose * (K.surjective h).choose) v) =
        Λ.mkQ (extensionAffine D (K.surjective g).choose (extensionAffine D (K.surjective h).choose v))
      rw [extensionAffine_mul]

def residualLatticeAction [FiniteDimensional ℂ E] [FiniteDimensional ℝ V] (K : ExactLatticeExtension (G := G) D Λ) (b : B) :
    MulAction (MulAction.stabilizer G b) (V ⧸ Λ) :=
  letI := extensionTorusAction D Λ K
  inferInstance

theorem residualLatticeAction_apply (b : B) (g : MulAction.stabilizer G b)
    (lift : T) (hlift : K.project lift = g.val) (v : V) :
    letI := residualLatticeAction D Λ K b
    g • Λ.mkQ v = Λ.mkQ (D.linear lift v + D.shift lift) := by
  change extensionTorusMap D Λ K (K.surjective g.val).choose (Λ.mkQ v) = _
  rw [extensionTorusMap_eq D Λ K _ lift ((K.surjective g.val).choose_spec.trans hlift.symm)]
  rfl

def ResidualLatticeFibre (b : B) : Type uV :=
  letI := residualLatticeAction D Λ K b
  MulAction.orbitRel.Quotient (MulAction.stabilizer G b) (V ⧸ Λ)
instance residualLatticeFibreTopology (b : B) : TopologicalSpace (ResidualLatticeFibre D Λ K b) := by
  unfold ResidualLatticeFibre
  letI := residualLatticeAction D Λ K b
  infer_instance
def residualLatticeMk (b : B) (v : V) : ResidualLatticeFibre D Λ K b :=
  letI := residualLatticeAction D Λ K b
  Quotient.mk _ (Λ.mkQ v)
def ExtensionFibre (b : B) :=
  {x : ConstantAffineQuotient D // extensionProjection D Λ K x = Quotient.mk _ b}
instance extensionFibreTopology (b : B) : TopologicalSpace (ExtensionFibre D Λ K b) :=
  inferInstanceAs (TopologicalSpace {x : ConstantAffineQuotient D //
    extensionProjection D Λ K x = Quotient.mk _ b})

/-- A lattice translation fixes every point of the base. -/
theorem extension_translation_base (v : Λ) (b : B) :
    K.translations (Multiplicative.ofAdd v) • b = b := by
  apply (K.base_kernel _).2 ⟨Multiplicative.ofAdd v,rfl⟩

omit K in
/-- Equality in the total affine quotient is equality up to an affine element. -/
theorem constantAffineMk_eq_iff (b c : B) (v w : V) :
    constantAffineMk D (b,v) = constantAffineMk D (c,w) ↔
      ∃ g : T, g • c = b ∧ extensionAffine D g w = v := by
  change Quotient.mk _ (b,v) = Quotient.mk _ (c,w) ↔ _
  rw [Quotient.eq]
  constructor
  · rintro ⟨g,hg⟩
    exact ⟨g,congrArg Prod.fst hg,congrArg Prod.snd hg⟩
  · rintro ⟨g,hb,hv⟩
    exact ⟨g,Prod.ext hb hv⟩

/-- Lattice-equivalent vectors determine the same point over a fixed base point. -/
theorem constantAffineMk_lattice (b : B) (v w : V) (h : Λ.mkQ v = Λ.mkQ w) :
    constantAffineMk D (b,v) = constantAffineMk D (b,w) := by
  have hvw : v-w ∈ Λ := (Submodule.Quotient.eq Λ).1 h
  refine (constantAffineMk_eq_iff D b b v w).2
    ⟨K.translations (Multiplicative.ofAdd (⟨v-w,hvw⟩ : Λ)), extension_translation_base D Λ K _ b, ?_⟩
  rw [extensionAffine_translation]
  dsimp
  abel

/-- The map from the lattice quotient into the total affine quotient over a base point. -/
def extensionFibreTorusMap (b : B) : (V ⧸ Λ) → ConstantAffineQuotient D :=
  Quotient.lift (fun v => constantAffineMk D (b,v)) (fun v w h =>
    constantAffineMk_lattice D Λ K b v w (Quotient.sound h))

theorem extensionFibreTorusMap_project (b : B) (v : V ⧸ Λ) :
    extensionProjection D Λ K (extensionFibreTorusMap D Λ K b v) = Quotient.mk _ b := by
  induction v using Submodule.Quotient.induction_on with | H v => rfl

/-- Two vectors give the same total point exactly when their lattice classes are in the same residual orbit. -/
theorem extensionFibreTorusMap_eq_iff (b : B) (v w : V ⧸ Λ) :
    extensionFibreTorusMap D Λ K b v = extensionFibreTorusMap D Λ K b w ↔
      letI := residualLatticeAction D Λ K b
      ∃ g : MulAction.stabilizer G b, g • w = v := by
  letI := residualLatticeAction D Λ K b
  induction v using Submodule.Quotient.induction_on with | H v =>
    induction w using Submodule.Quotient.induction_on with | H w =>
      change constantAffineMk D (b,v) = constantAffineMk D (b,w) ↔
        ∃ g : MulAction.stabilizer G b, g • Λ.mkQ w = Λ.mkQ v
      constructor
      · intro h
        obtain ⟨t,ht,he⟩ := (constantAffineMk_eq_iff D b b v w).1 h
        let g : MulAction.stabilizer G b := ⟨K.project t, by change K.project t • b = b; rw [← K.base]; exact ht⟩
        exact ⟨g, by rw [residualLatticeAction_apply D Λ K b g t rfl, ← extensionAffine, he]⟩
      · rintro ⟨g,hg⟩
        obtain ⟨t,ht⟩ := K.surjective g.val
        rw [residualLatticeAction_apply D Λ K b g t ht] at hg
        change constantAffineMk D (b,v) = constantAffineMk D (b,w)
        calc
          constantAffineMk D (b,v) = constantAffineMk D (b,extensionAffine D t w) :=
            constantAffineMk_lattice D Λ K b v _ hg.symm
          _ = constantAffineMk D (b,w) := (constantAffineMk_eq_iff D b b _ w).2
            ⟨t, by rw [K.base,ht]; exact g.property, rfl⟩

def residualFibreMap (b : B) : ResidualLatticeFibre D Λ K b → ExtensionFibre D Λ K b := by
  letI := residualLatticeAction D Λ K b
  exact Quotient.lift
    (fun v => ⟨extensionFibreTorusMap D Λ K b v, extensionFibreTorusMap_project D Λ K b v⟩)
    (fun v w h => Subtype.ext ((extensionFibreTorusMap_eq_iff D Λ K b v w).2 h))

theorem residualFibreMap_mk (b : B) (v : V) :
    (residualFibreMap D Λ K b (residualLatticeMk D Λ K b v)).val = constantAffineMk D (b,v) := rfl

theorem residualFibreMap_injective (b : B) : Function.Injective (residualFibreMap D Λ K b) := by
  letI := residualLatticeAction D Λ K b
  rintro ⟨v⟩ ⟨w⟩ h
  exact Quotient.sound ((extensionFibreTorusMap_eq_iff D Λ K b v w).1 (congrArg Subtype.val h))

theorem residualFibreMap_surjective (b : B) : Function.Surjective (residualFibreMap D Λ K b) := by
  rintro ⟨x,hx⟩
  induction x using Quotient.inductionOn with | _ p =>
    obtain ⟨g,hg⟩ := Quotient.exact hx
    obtain ⟨t,ht⟩ := K.surjective g
    refine ⟨residualLatticeMk D Λ K b (extensionAffine D t⁻¹ p.2), Subtype.ext ?_⟩
    apply (constantAffineMk_eq_iff D _ _ _ _).2
    refine ⟨t⁻¹, ?_, rfl⟩
    change g • b = p.1 at hg
    rw [← hg, ← ht, ← K.base, inv_smul_smul]

theorem residualLatticeAction_free (totalFree : letI := D.action; IsCancelSMul T (B × V)) (b : B) :
    letI := residualLatticeAction D Λ K b
    IsCancelSMul (MulAction.stabilizer G b) (V ⧸ Λ) := by
  letI := residualLatticeAction D Λ K b
  apply isCancelSMul_iff_eq_one_of_smul_eq.2
  intro g v hv
  induction v using Submodule.Quotient.induction_on with | H v =>
    obtain ⟨t,ht⟩ := K.surjective g.val
    change g • Λ.mkQ v = Λ.mkQ v at hv
    rw [residualLatticeAction_apply D Λ K b g t ht] at hv
    have hw : v - extensionAffine D t v ∈ Λ := (Submodule.Quotient.eq Λ).1 hv.symm
    let w : Λ := ⟨v-extensionAffine D t v,hw⟩
    let u := K.translations (Multiplicative.ofAdd w) * t
    have hu : u = 1 := by
      letI := D.action
      letI := totalFree
      apply IsCancelSMul.right_cancel u 1 (b,v)
      rw [one_smul]
      apply Prod.ext
      · change (K.translations (Multiplicative.ofAdd w) * t) • b = b
        rw [mul_smul, K.base t, ht, g.property, extension_translation_base]
      · change extensionAffine D u v = v
        rw [extensionAffine_mul, extensionAffine_translation]
        dsimp [w]
        abel
    apply Subtype.ext
    have hproj : K.project (K.translations (Multiplicative.ofAdd w)) = 1 :=
      MonoidHom.mem_ker.mp (K.kernel ▸ (show K.translations (Multiplicative.ofAdd w) ∈ K.translations.range from ⟨_,rfl⟩))
    have h := congrArg K.project hu
    simpa [u,map_mul,hproj,ht] using h

/-- The inclusion of the lattice quotient over a fixed base point is continuous. -/
theorem extensionFibreTorusMap_continuous (b : B) : Continuous (extensionFibreTorusMap D Λ K b) := by
  letI := D.action
  exact continuous_quot_lift _ (continuous_quot_mk.comp (continuous_const.prodMk continuous_id))

/-- The map from the residual quotient to the actual fibre is continuous. -/
theorem residualFibreMap_continuous (b : B) : Continuous (residualFibreMap D Λ K b) := by
  letI := residualLatticeAction D Λ K b
  exact continuous_quot_lift _ ((extensionFibreTorusMap_continuous D Λ K b).subtype_mk _)
end
section
variable {B : Type uB} [TopologicalSpace B] [T2Space B] [LocallyCompactSpace B] [SecondCountableTopology B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
variable {a : Atlas E B} {R : RealForm V W}
variable {G : Type uG} [Group G] [MulAction G B]
variable {T : Type uT} [Group T] [MulAction T B]
variable (D : ConstantAffineAction a V T) (Λ : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
variable (K : ExactLatticeExtension (G := G) D Λ)
variable (totalFree : letI := D.action; IsCancelSMul T (B × V))
variable (totalProper : letI := D.action; ProperlyDiscontinuousSMul T (B × V))

def extensionFibreHomeomorph [T2Space B] [LocallyCompactSpace B] [SecondCountableTopology B]
    [FiniteDimensional ℂ E] [FiniteDimensional ℝ V] [DiscreteTopology Λ] [IsZLattice ℝ Λ] (totalFree : letI := D.action; IsCancelSMul T (B × V))
    (totalProper : letI := D.action; ProperlyDiscontinuousSMul T (B × V)) (b : B) :
    ResidualLatticeFibre D Λ K b ≃ₜ ExtensionFibre D Λ K b := by
  letI := lattice_compactSpace Λ
  letI : CompactSpace (ResidualLatticeFibre D Λ K b) := by
    unfold ResidualLatticeFibre
    infer_instance
  letI := D.action
  letI : T2Space (ConstantAffineQuotient D) := (constantAffineQuotient_topology D totalFree totalProper).2.1
  letI : T2Space (ExtensionFibre D Λ K b) := inferInstanceAs
    (T2Space {x : ConstantAffineQuotient D // extensionProjection D Λ K x = Quotient.mk _ b})
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (residualFibreMap D Λ K b)
    ⟨residualFibreMap_injective D Λ K b,residualFibreMap_surjective D Λ K b⟩)
      (residualFibreMap_continuous D Λ K b)

theorem extensionFibreHomeomorph_mk (b : B) (v : V) :
    (extensionFibreHomeomorph D Λ K totalFree totalProper b (residualLatticeMk D Λ K b v)).val =
      constantAffineMk D (b,v) := rfl
variable (P : HolomorphicPeriodFamily F a R)
variable (hP : ∀ g : T, Covariant P P (fun b => g • b) (D.linear g).toContinuousLinearMap)
include hP

/-- An affine element fixing a base point is holomorphic on the corresponding vector fibre. -/
theorem extensionAffine_fibre_holomorphic (b : B) (t : T) (ht : t • b = b) :
    Hol (fibreAtlas P b).charts (fibreAtlas P b).charts (extensionAffine D t) := by
  let Q := frameAt P b
  let χ := frameRealEquiv P Q b (mem_frameAt_domain P b)
  obtain ⟨C,-,hC⟩ := linear_covariance P P (fun b => t • b) (D.base_holomorphic t)
    (D.linear t).toContinuousLinearMap (hP t) Q Q
  have hb : b ∈ (Q.domain : Set B) ∩ (fun b => t • b) ⁻¹' Q.domain := by
    refine ⟨mem_frameAt_domain P b, ?_⟩
    change t • b ∈ Q.domain
    rw [ht]
    exact mem_frameAt_domain P b
  have hc (v : V) : χ (D.linear t v) = C b (χ v) := by
    have h := hC b hb (R.embed v)
    rw [ht, complexify_embed] at h
    exact h
  intro v
  refine @ComplexManifold.contMDiffAt_of_chartRep F _ _ F _ _ V _ (fibreAtlas P b).charts V _
    (fibreAtlas P b).charts 1 (extensionAffine D t) v
    ((D.linear t).continuous.add continuous_const).continuousAt ?_
  have he : ((@chartAt F _ V _ (fibreAtlas P b).charts (extensionAffine D t v)) ∘
      extensionAffine D t ∘ (@chartAt F _ V _ (fibreAtlas P b).charts v).symm) =
      fun w => C b w + χ (D.shift t) := by
    funext w
    change χ (D.linear t (χ.symm w) + D.shift t) = C b w + χ (D.shift t)
    rw [map_add, hc, ContinuousLinearEquiv.apply_symm_apply]
  rw [he]
  exact ((C b).contDiff.add contDiff_const).contDiffAt

theorem residualLatticeAction_holomorphic (b : B) (g : MulAction.stabilizer G b) :
    letI := residualLatticeAction D Λ K b
    Hol (fibreTorusAtlas P Λ b).charts (fibreTorusAtlas P Λ b).charts (fun v : V ⧸ Λ => g • v) := by
  letI := residualLatticeAction D Λ K b
  obtain ⟨t,ht⟩ := K.surjective g.val
  have htb : t • b = b := by rw [K.base, ht]; exact g.property
  apply (quotient_hol_iff (fibreAtlas P b)
    (IsAddQuotientCoveringMap.toMultiplicative (Λ.mkQ : V → V ⧸ Λ) Λ.toAddSubgroup (mkQ_isAddQuotientCoveringMap Λ))
    (fun h : Multiplicative Λ.toAddSubgroup => fibre_translation_holomorphic P b (Multiplicative.toAdd h).val)
    (fibreTorusAtlas P Λ b) (fun v => g • v)).2
  letI := (fibreAtlas P b).charts
  letI := (fibreTorusAtlas P Λ b).charts
  exact ((fibreTorus_cover_holomorphic P Λ b).comp
    (extensionAffine_fibre_holomorphic D P hP b t htb)).congr fun v =>
      residualLatticeAction_apply D Λ K b g t ht v

/-- The inclusion of a lattice fibre into the affine quotient is holomorphic. -/
theorem extensionFibreTorusMap_holomorphic (b : B) :
    Hol (fibreTorusAtlas P Λ b).charts (constantAffineQuotientAtlas D totalFree totalProper P hP).charts
      (extensionFibreTorusMap D Λ K b) := by
  apply (quotient_hol_iff (fibreAtlas P b)
    (IsAddQuotientCoveringMap.toMultiplicative (Λ.mkQ : V → V ⧸ Λ) Λ.toAddSubgroup (mkQ_isAddQuotientCoveringMap Λ))
    (fun h : Multiplicative Λ.toAddSubgroup => fibre_translation_holomorphic P b (Multiplicative.toAdd h).val)
    (constantAffineQuotientAtlas D totalFree totalProper P hP) (extensionFibreTorusMap D Λ K b)).2
  letI := (fibreAtlas P b).charts
  letI := (vectorAtlas P).charts
  letI := (constantAffineQuotientAtlas D totalFree totalProper P hP).charts
  exact (constantAffineQuotientAtlas_projection D totalFree totalProper P hP).comp
    ((vector_sections_fibres P).2 b)

theorem extensionFibre_complex (b : B) [Finite (MulAction.stabilizer G b)] :
    ∃ c : Atlas F (ExtensionFibre D Λ K b), ∃ d : Atlas F (ResidualLatticeFibre D Λ K b),
      Bihol d.charts c.charts (extensionFibreHomeomorph D Λ K totalFree totalProper b) ∧
      Hol c.charts (constantAffineQuotientAtlas D totalFree totalProper P hP).charts
        (Subtype.val : ExtensionFibre D Λ K b → ConstantAffineQuotient D) ∧
      (letI := residualLatticeAction D Λ K b
       Hol (fibreTorusAtlas P Λ b).charts d.charts
         (Quotient.mk (MulAction.orbitRel (MulAction.stabilizer G b) (V ⧸ Λ)))) ∧
      CompactSpace (ExtensionFibre D Λ K b) := by
  letI := residualLatticeAction D Λ K b
  letI := lattice_compactSpace Λ
  letI := (fibreTorusAtlas P Λ b).charts
  letI : IsClosed (Λ.toAddSubgroup : Set V) := AddSubgroup.isClosed_of_discrete
  letI : T2Space (V ⧸ Λ) := inferInstanceAs (T2Space (V ⧸ Λ.toAddSubgroup))
  letI : ContinuousConstSMul (MulAction.stabilizer G b) (V ⧸ Λ) :=
    ⟨fun g => (residualLatticeAction_holomorphic D Λ K P hP b g).continuous⟩
  letI := residualLatticeAction_free D Λ K totalFree b
  let hq := (free_quotient_topology (G := MulAction.stabilizer G b) (M := V ⧸ Λ)).1
  let hG := residualLatticeAction_holomorphic D Λ K P hP b
  let d : Atlas F (ResidualLatticeFibre D Λ K b) := quotientAtlas (fibreTorusAtlas P Λ b) hq hG
  let e := extensionFibreHomeomorph D Λ K totalFree totalProper b
  letI := d.charts
  letI := d.manifold
  let c : Atlas F (ExtensionFibre D Λ K b) :=
    ⟨ManifoldAtlasTransport.chartedSpace (H := F) e, ManifoldAtlasTransport.isManifold 𝓘(ℂ, F) 1 e⟩
  letI := c.charts
  have hbi : Bihol d.charts c.charts e := by
    obtain ⟨ed,hed⟩ := ComplexManifold.transport_biholomorph (E := F) e
    exact ⟨by simpa only [Hol, ← Diffeomorph.coe_toHomeomorph,hed] using ed.contMDiff,
      by simpa only [Hol, ← Diffeomorph.coe_toHomeomorph_symm,hed] using ed.symm.contMDiff⟩
  refine ⟨c,d,hbi,?_,(quotient_locally_biholomorphic (fibreTorusAtlas P Λ b) hq hG).1,?_⟩
  · letI := (constantAffineQuotientAtlas D totalFree totalProper P hP).charts
    have hr : Hol d.charts (constantAffineQuotientAtlas D totalFree totalProper P hP).charts
        (fun x => (e x).val) :=
      (quotient_hol_iff (fibreTorusAtlas P Λ b) hq hG
        (constantAffineQuotientAtlas D totalFree totalProper P hP) _).2
          (extensionFibreTorusMap_holomorphic D Λ K totalFree totalProper P hP b)
    exact (hr.comp hbi.2).congr fun x => by simp
  · letI : CompactSpace (ResidualLatticeFibre D Λ K b) := by
      unfold ResidualLatticeFibre
      infer_instance
    exact e.compactSpace

include totalFree totalProper
theorem extensionFibre_no_stabilizer (b : B) (hb : MulAction.stabilizer G b = ⊥) :
    ∃ e : (V ⧸ Λ) ≃ₜ ExtensionFibre D Λ K b,
      (∀ v, (e (Λ.mkQ v)).val = constantAffineMk D (b,v)) ∧
      ∃ c : Atlas F (ExtensionFibre D Λ K b), Bihol (fibreTorusAtlas P Λ b).charts c.charts e := by
  letI := residualLatticeAction D Λ K b
  letI := lattice_compactSpace Λ
  letI := D.action
  letI : T2Space (ConstantAffineQuotient D) := (constantAffineQuotient_topology D totalFree totalProper).2.1
  letI : T2Space (ExtensionFibre D Λ K b) := inferInstanceAs
    (T2Space {x : ConstantAffineQuotient D // extensionProjection D Λ K x = Quotient.mk _ b})
  let f : (V ⧸ Λ) → ExtensionFibre D Λ K b :=
    fun v => ⟨extensionFibreTorusMap D Λ K b v,extensionFibreTorusMap_project D Λ K b v⟩
  have hf : Function.Bijective f := by
    constructor
    · intro v w he
      obtain ⟨g,hg⟩ := (extensionFibreTorusMap_eq_iff D Λ K b v w).1 (congrArg Subtype.val he)
      have hg1 : g = 1 := by
        apply Subtype.ext
        change (g : G) = 1
        simpa only [hb,Subgroup.mem_bot] using g.property
      simpa only [hg1,one_smul] using hg.symm
    · intro x
      obtain ⟨q,hq⟩ := residualFibreMap_surjective D Λ K b x
      induction q using Quotient.inductionOn with | _ v => exact ⟨v,hq⟩
  have hfc : Continuous f := (extensionFibreTorusMap_continuous D Λ K b).subtype_mk _
  let e : (V ⧸ Λ) ≃ₜ ExtensionFibre D Λ K b :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf) hfc
  letI := (fibreTorusAtlas P Λ b).charts
  letI := (fibreTorusAtlas P Λ b).manifold
  let c : Atlas F (ExtensionFibre D Λ K b) :=
    ⟨ManifoldAtlasTransport.chartedSpace (H := F) e,ManifoldAtlasTransport.isManifold 𝓘(ℂ, F) 1 e⟩
  letI := c.charts
  refine ⟨e, fun v => rfl, c, ?_⟩
  obtain ⟨ed,hed⟩ := ComplexManifold.transport_biholomorph (E := F) e
  exact ⟨by simpa only [Hol, ← Diffeomorph.coe_toHomeomorph,hed] using ed.contMDiff,
    by simpa only [Hol, ← Diffeomorph.coe_toHomeomorph_symm,hed] using ed.symm.contMDiff⟩
end
end ComplexGeometry
end
