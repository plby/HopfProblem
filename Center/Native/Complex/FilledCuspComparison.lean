/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.CuspAttachment
import Center.Native.Complex.CommonHeightCollar
import Lib.Geometry.Complex.Cusp.RelativeDeformation
import Center.Native.Complex.CommonHeightRegluing

/-!
# The native common-height cap comparison

The zero-correction filled quotient of the native periodic fan is the natural cap over `‖t‖ < ρ`:
the zero-correction action is the pure shear, which `nativeFanHomeomorph` carries to the deck
translations of the triangles. Composing with the relative filled deformation of the filling
family from correction zero to correction one gives a homeomorphism from the natural cap over
`‖t‖ < ρ` onto the corrected filling of the native attachment, preserving the height, smooth in
both directions and preserving the crossing orders of the central divisor. On a prescribed
annulus, at the radius change `F(r) = exp (-2π/r)`, it is the native annular comparison: both
are the identity in real period coordinates `v ↦ ((v₂, v₃), -(v₀, v₁))`, since
`σ(θ, F(r)) = θ + i/r`. Every sufficiently small physical radius lies inside such an annulus.
-/

noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Matrix
namespace Center.Native.Complex.CuspFilling
open ComplexGeometry ComplexGeometry.CuspFilling
attribute [local instance] C5CorrectedFilling.topology

/-- (κ) In the native toric threefold the dense-torus point with coordinates `(u, q)` is the
torus point `(u₀, u₁, q)`. -/
private theorem nativeFanHomeomorph_dense (ρ : ℝ) (t : ToricOpen 2 ρ) :
    nativeFanHomeomorph (denseTorusPoint nativePeriodicFan ρ t).val =
      Center.Native.ToricCap.torusMk ![t.val.1 0, t.val.1 1, t.val.2] := by
  open Center.Native.ToricCap in
  set u : Fin 3 → ℂ := ![t.val.1 0, t.val.1 1, t.val.2] with hu_def
  have hu : ∀ k, u k ≠ 0 := by
    intro k
    fin_cases k
    · exact t.property.1 0
    · exact t.property.1 1
    · exact norm_pos_iff.mp t.property.2.1
  set z : Fin 3 → ℂ := fun i => monomial u (dual baseCone i)
  have hd : toricChartMap nativeSmoothFan (nativeConeIndex baseCone) (nativeChartCharacter baseCone z) =
      (denseTorusPoint nativePeriodicFan ρ t).val := by
    refine denseTorusPoint_of_characters nativePeriodicFan ρ t (nativeConeIndex baseCone) _ ?_
    intro m
    change charValue (baseCone, z) m.val = _
    rw [charValue_eq_monomial baseCone hu]
    simp [monomial, Fin.prod_univ_three, Fin.prod_univ_two, u]
  rw [← hd, nativeFanHomeomorph_chart]
  rfl

section ZeroCorrection
open Center.Native.ToricCap

/-- The cone of a triangle is its ray cone. -/
private theorem coneIndex_val (σ : Tri) : (nativeConeIndex σ).val = nativeRayCone σ Finset.univ := by
  obtain ⟨a, b, d⟩ := σ
  change nativeFaceCone a b (!d) Finset.univ = _
  rw [← nativeRayCone_faceCone, Bool.not_not]

/-- The shear by `ℓ` sends the cone of `σ` to the cone of `σ` translated by `(ℓ₁, -ℓ₀)`. -/
private theorem perm_coneIndex (ell : Fin 2 → ℤ) (σ : Tri) :
    nativeFanShears.permutation (Multiplicative.ofAdd ell) (nativeConeIndex σ) =
      nativeConeIndex (shift (ell 1, -ell 0) σ) := by
  apply Subtype.ext
  change realLatticeShear Center.Native.B₀ ell '' (nativeConeIndex σ).val = _
  rw [coneIndex_val, coneIndex_val, nativeRayCone_shear]

/-- The shear pullback of a character pairs with `v` as the character with the translated `v`. -/
private theorem dot_shearCharacter (ell : Fin 2 → ℤ) (m v : Fin 3 → ℤ) :
    dotProduct (shearCharacter Center.Native.B₀ ell m) v =
      dotProduct m (latticeShift (ell 1, -ell 0) v) := by
  simp only [dotProduct, Fin.sum_univ_castSucc, shearCharacter, Fin.lastCases_castSucc,
    Fin.lastCases_last]
  simp [latticeShift, Center.Native.B₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- With zero correction all units are trivial. -/
private theorem zero_units (C : Correction 2) (ρ : ℝ) (hρ : ρ ≤ C.radius) (ell : Fin 2 → ℤ)
    (q : ℂ) (j : Fin 2) : (correctionUnits (scaledCorrection C 0) ρ hρ).value ell q j = 1 := by
  change Complex.exp (2*Real.pi*Complex.I*(((0:ℝ):ℂ) • C.value q).mulVec (fun i => (ell i:ℂ)) j) = 1
  simp

/-- With zero correction the action of `ℓ` on a chart point of `σ` is the same chart point of
the translated triangle. -/
private theorem zero_action_chart (C : Correction 2) (ρ : ℝ) (hρ : ρ ≤ C.radius) (ell : Fin 2 → ℤ)
    (σ : Tri) (z : Fin 3 → ℂ)
    (hp : ‖toricHeight nativeSmoothFan nativeFanHeightOne
      (toricChartMap nativeSmoothFan (nativeConeIndex σ) (nativeChartCharacter σ z))‖ < ρ) :
    (correctedToricAction nativeSmoothFan nativeFanHeightOne Center.Native.B₀ nativeFanShears ρ
      (correctionUnits (scaledCorrection C 0) ρ hρ) ell ⟨_, hp⟩).val =
      toricChartMap nativeSmoothFan (nativeConeIndex (shift (ell 1, -ell 0) σ))
        (nativeChartCharacter (shift (ell 1, -ell 0) σ) z) := by
  rw [correctedToricAction_chart]
  apply toricChartMap_eq_of_characters nativeSmoothFan (perm_coneIndex ell σ)
  intro m hm hm'
  rw [correctedChartAction_character]
  simp only [zero_units, one_zpow, Finset.prod_const_one, one_mul]
  change ∏ j, z j ^ dotProduct (shearCharacter Center.Native.B₀ ell m) (ray σ j) =
    ∏ j, z j ^ dotProduct m (ray (shift (ell 1, -ell 0) σ) j)
  simp only [dot_shearCharacter, ray_shift]

/-- With zero correction the action of `ℓ` is the deck translation by `(ℓ₁, -ℓ₀)`. -/
private theorem zero_action (C : Correction 2) (ρ : ℝ) (hρ : ρ ≤ C.radius) (ell : Fin 2 → ℤ)
    (x : ToricTube nativeSmoothFan nativeFanHeightOne ρ) :
    nativeFanHomeomorph (correctedToricAction nativeSmoothFan nativeFanHeightOne Center.Native.B₀
      nativeFanShears ρ (correctionUnits (scaledCorrection C 0) ρ hρ) ell x).val =
      deckAct (ell 1, -ell 0) (nativeFanHomeomorph x.val) := by
  obtain ⟨⟨σ, z⟩, hz⟩ := toric_surjective (nativeFanHomeomorph x.val)
  have hx : toricChartMap nativeSmoothFan (nativeConeIndex σ) (nativeChartCharacter σ z) = x.val :=
    nativeFanHomeomorph.injective (by rw [nativeFanHomeomorph_chart]; exact hz)
  obtain ⟨xv, hxv⟩ := x
  subst hx
  rw [zero_action_chart, nativeFanHomeomorph_chart, nativeFanHomeomorph_chart, deckAct_chart]

section Descent
variable (C : Correction 2) (ρ : ℝ) (hρ : ρ ≤ C.radius) (hρ1 : ρ ≤ 1)

/-- The point of the native tube over a point of the toric height tube. -/
private def tubeLift (x : ToricTube nativeSmoothFan nativeFanHeightOne ρ) : Tube :=
  ⟨nativeFanHomeomorph x.val, by
    change ‖height (nativeFanHomeomorph x.val)‖ < 1
    rw [nativeFanHomeomorph_height]
    exact x.property.trans_le hρ1⟩

/-- The point of the natural cap over a point of the toric height tube. -/
private def zeroLift (x : ToricTube nativeSmoothFan nativeFanHeightOne ρ) :
    NativeFilledNeighborhood ρ :=
  ⟨capMk (tubeLift ρ hρ1 x), by
    change ‖height (nativeFanHomeomorph x.val)‖ < ρ
    rw [nativeFanHomeomorph_height]
    exact x.property⟩

/-- The comparison descends to the filled quotient with zero correction. -/
private def zeroMap : Filled nativePeriodicFan (scaledCorrection C 0) ρ hρ → NativeFilledNeighborhood ρ :=
  letI := correctedAction nativePeriodicFan (scaledCorrection C 0) ρ hρ
  Quotient.lift (zeroLift ρ hρ1) (by
    rintro x y ⟨m, rfl⟩
    apply Subtype.ext
    change capMk (tubeLift ρ hρ1 (m • y)) = capMk (tubeLift ρ hρ1 y)
    refine (capMk_eq_iff _ _).mpr ⟨Multiplicative.ofAdd (m.toAdd 1, -m.toAdd 0), ?_⟩
    apply Subtype.ext
    exact (zero_action C ρ hρ m.toAdd y).symm)

private theorem zeroMap_injective : Injective (zeroMap C ρ hρ hρ1) := by
  let _ := correctedAction nativePeriodicFan (scaledCorrection C 0) ρ hρ
  intro p p' h
  obtain ⟨x, rfl⟩ : ∃ x, filledMk nativePeriodicFan (scaledCorrection C 0) ρ hρ x = p :=
    Quotient.exists_rep p
  obtain ⟨x', rfl⟩ : ∃ x, filledMk nativePeriodicFan (scaledCorrection C 0) ρ hρ x = p' :=
    Quotient.exists_rep p'
  have h' : capMk (tubeLift ρ hρ1 x) = capMk (tubeLift ρ hρ1 x') := congrArg Subtype.val h
  obtain ⟨g, hg⟩ := (capMk_eq_iff _ _).mp h'
  set ell : Fin 2 → ℤ := ![-(Multiplicative.toAdd g).2, (Multiplicative.toAdd g).1]
  have he : (ell 1, -ell 0) = Multiplicative.toAdd g := by simp [ell]
  have hx : Multiplicative.ofAdd ell • x' = x := by
    apply Subtype.ext
    apply nativeFanHomeomorph.injective
    change nativeFanHomeomorph (correctedToricAction nativeSmoothFan nativeFanHeightOne
      Center.Native.B₀ nativeFanShears ρ (correctionUnits (scaledCorrection C 0) ρ hρ) ell x').val = _
    refine (zero_action C ρ hρ ell x').trans ?_
    rw [he]
    exact congrArg Subtype.val hg
  exact Quotient.sound ⟨_, hx⟩

private theorem zeroMap_surjective : Surjective (zeroMap C ρ hρ hρ1) := by
  rintro ⟨w, hw⟩
  obtain ⟨y, rfl⟩ := capMk_surjective w
  have hy : ‖toricHeight nativeSmoothFan nativeFanHeightOne (nativeFanHomeomorph.symm y.val)‖ < ρ := by
    rw [← nativeFanHomeomorph_height, Homeomorph.apply_symm_apply]
    exact hw
  refine ⟨filledMk nativePeriodicFan (scaledCorrection C 0) ρ hρ ⟨_, hy⟩, ?_⟩
  apply Subtype.ext
  change capMk (tubeLift ρ hρ1 ⟨_, hy⟩) = capMk y
  congr 1
  apply Subtype.ext
  exact Homeomorph.apply_symm_apply _ _

private theorem continuous_zeroLift : Continuous (zeroLift ρ hρ1) :=
  (continuous_capMk.comp ((nativeFanHomeomorph.continuous.comp continuous_subtype_val).subtype_mk
    _)).subtype_mk _

private theorem continuous_zeroMap : Continuous (zeroMap C ρ hρ hρ1) :=
  continuous_quot_lift _ (continuous_zeroLift ρ hρ1)

private theorem isOpenMap_zeroLift : IsOpenMap (zeroLift ρ hρ1) := by
  have hV : IsOpenEmbedding (Subtype.val : NativeFilledNeighborhood ρ → Cap) :=
    (isOpen_lt continuous_capHeight.norm continuous_const).isOpenEmbedding_subtypeVal
  have hT : IsOpenEmbedding (Subtype.val : Tube → Threefold) :=
    isOpen_tubeSet.isOpenEmbedding_subtypeVal
  have hS : IsOpenEmbedding
      (Subtype.val : ToricTube nativeSmoothFan nativeFanHeightOne ρ → ToricFanSpace nativeSmoothFan) :=
    (toricTubeOpen nativeSmoothFan nativeFanHeightOne ρ).isOpen.isOpenEmbedding_subtypeVal
  have h1 : IsOpenMap (tubeLift ρ hρ1) := by
    exact (hT.isOpenMap_iff (f := tubeLift ρ hρ1)).mpr
      (nativeFanHomeomorph.isOpenMap.comp hS.isOpenMap)
  exact (hV.isOpenMap_iff (f := zeroLift ρ hρ1)).mpr (isOpenMap_capMk.comp h1)

private theorem isOpenMap_zeroMap : IsOpenMap (zeroMap C ρ hρ hρ1) := by
  let _ := correctedAction nativePeriodicFan (scaledCorrection C 0) ρ hρ
  intro U hU
  have he : zeroMap C ρ hρ hρ1 '' U =
      zeroLift ρ hρ1 '' (filledMk nativePeriodicFan (scaledCorrection C 0) ρ hρ ⁻¹' U) := by
    ext w
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨x, rfl⟩ : ∃ x, filledMk nativePeriodicFan (scaledCorrection C 0) ρ hρ x = p :=
        Quotient.exists_rep p
      exact ⟨x, hp, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, hx, rfl⟩
  rw [he]
  exact isOpenMap_zeroLift ρ hρ1 _ (hU.preimage continuous_quot_mk)

/-- The homeomorphism of the zero-corrected filled quotient with the natural cap over `‖t‖ < ρ`. -/
private def zeroHomeomorph :
    Filled nativePeriodicFan (scaledCorrection C 0) ρ hρ ≃ₜ NativeFilledNeighborhood ρ :=
  (Equiv.ofBijective _ ⟨zeroMap_injective C ρ hρ hρ1, zeroMap_surjective C ρ hρ hρ1⟩).toHomeomorphOfContinuousOpen
    (continuous_zeroMap C ρ hρ hρ1) (isOpenMap_zeroMap C ρ hρ hρ1)

private theorem tubeLift_holomorphic :
    letI := (toricTubeAtlas nativeSmoothFan nativeFanHeightOne ρ).charts
    ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 (tubeLift ρ hρ1) := by
  let _ := (toricFanAtlas nativeSmoothFan).charts
  have _ := (toricFanAtlas nativeSmoothFan).manifold
  let _ := (toricTubeAtlas nativeSmoothFan nativeFanHeightOne ρ).charts
  have _ := native_natural_complex.1
  refine (ComplexManifold.holomorphic_into_open_iff tubeOpens (tubeLift ρ hρ1)).mpr ?_
  exact nativeFanHomeomorph_holomorphic.1.comp
    (toricTube_inclusion_localBiholomorphic nativeSmoothFan nativeFanHeightOne ρ).contMDiff

private theorem zeroLift_holomorphic :
    Hol (toricTubeAtlas nativeSmoothFan nativeFanHeightOne ρ).charts (naturalFilledAtlas ρ).charts
      (zeroLift ρ hρ1) := by
  refine (hol_restricted_iff naturalCapAtlas
    ⟨{x | ‖capHeight x‖ < ρ}, isOpen_lt continuous_capHeight.norm continuous_const⟩
    (toricTubeAtlas nativeSmoothFan nativeFanHeightOne ρ) (zeroLift ρ hρ1)).mpr ?_
  let _ := (toricTubeAtlas nativeSmoothFan nativeFanHeightOne ρ).charts
  change ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 (capMk ∘ tubeLift ρ hρ1)
  have _ := native_natural_complex.2.1
  exact native_natural_complex.2.2.2.2.2.1.comp (tubeLift_holomorphic ρ hρ1)

private theorem symmLift_holomorphic (W : TopologicalSpace.Opens Tube)
    (ψ : W → ToricTube nativeSmoothFan nativeFanHeightOne ρ)
    (hψ : ∀ y, (ψ y).val = nativeFanHomeomorph.symm y.val.val) :
    Hol (TopologicalSpace.Opens.instChartedSpace (H := Fin 3 → ℂ) W)
      (toricTubeAtlas nativeSmoothFan nativeFanHeightOne ρ).charts ψ := by
  let _ := (toricFanAtlas nativeSmoothFan).charts
  have _ := (toricFanAtlas nativeSmoothFan).manifold
  let _ := (toricTubeAtlas nativeSmoothFan nativeFanHeightOne ρ).charts
  unfold Hol
  refine (ComplexManifold.holomorphic_into_open_iff
    (toricTubeOpen nativeSmoothFan nativeFanHeightOne ρ) ψ).mpr ?_
  exact (nativeFanHomeomorph_holomorphic.2.comp
    ((contMDiff_subtype_val (U := tubeOpens)).comp (contMDiff_subtype_val (U := W)))).congr hψ

end Descent

end ZeroCorrection

/-- (Z) The filled quotient with zero correction is the natural cap over `‖t‖ < ρ`. -/
private theorem nativeZeroFilled (C : Correction 2) (ρ : ℝ) (hρ : ρ ≤ C.radius) (hρ1 : ρ ≤ 1) (ε : ℝ)
    (A : FillingData nativePeriodicFan C ρ hρ ε) (ha : (0:ℝ) ∈ Set.Icc (-ε) (1+ε)) :
    ∃ Z : Filled nativePeriodicFan (scaledCorrection C 0) ρ hρ ≃ₜ NativeFilledNeighborhood ρ,
      (∀ x, Center.Native.ToricCap.capHeight (Z x).val =
        (filledHeight nativePeriodicFan (scaledCorrection C 0) ρ hρ x).val) ∧
      Bihol (A.atlas 0 ha).charts (naturalFilledAtlas ρ).charts Z ∧
      ∀ (x : ToricTube nativeSmoothFan nativeFanHeightOne ρ)
        (hx : ‖Center.Native.ToricCap.height (nativeFanHomeomorph x.val)‖ < 1),
        (Z (filledMk nativePeriodicFan (scaledCorrection C 0) ρ hρ x)).val =
          Center.Native.ToricCap.capMk ⟨nativeFanHomeomorph x.val, hx⟩ := by
  open Center.Native.ToricCap in
  set Z := zeroHomeomorph C ρ hρ hρ1
  refine ⟨Z, ?_, ⟨?_, ?_⟩, fun x hx => rfl⟩
  · intro p
    obtain ⟨x, rfl⟩ : ∃ x, filledMk nativePeriodicFan (scaledCorrection C 0) ρ hρ x = p :=
      Quotient.exists_rep p
    exact nativeFanHomeomorph_height x.val
  · let _ := (toricTubeAtlas nativePeriodicFan.fan nativePeriodicFan.heightOne ρ).charts
    let _ := (A.atlas 0 ha).charts
    let _ := (naturalFilledAtlas ρ).charts
    intro p
    obtain ⟨x, rfl⟩ : ∃ x, filledMk nativePeriodicFan (scaledCorrection C 0) ρ hρ x = p :=
      Quotient.exists_rep p
    exact ComplexManifold.contMDiffAt_of_comp_isLocalDiffeomorphAt (A.quotient_local 0 ha x)
      (zeroLift_holomorphic ρ hρ1 x)
  · let _ := (A.atlas 0 ha).charts
    let _ := (toricTubeAtlas nativePeriodicFan.fan nativePeriodicFan.heightOne ρ).charts
    have _ := native_natural_complex.1
    have _ := native_natural_complex.2.1
    let V : TopologicalSpace.Opens Cap :=
      ⟨{x | ‖capHeight x‖ < ρ}, isOpen_lt continuous_capHeight.norm continuous_const⟩
    let W : TopologicalSpace.Opens Tube :=
      ⟨capMk ⁻¹' (V : Set Cap), V.isOpen.preimage continuous_capMk⟩
    intro w
    let g : Cap → Filled nativePeriodicFan (scaledCorrection C 0) ρ hρ := fun p =>
      if h : ‖capHeight p‖ < ρ then Z.symm ⟨p, h⟩ else Z.symm w
    have hψ : ∀ y : W, ‖toricHeight nativeSmoothFan nativeFanHeightOne
        (nativeFanHomeomorph.symm y.val.val)‖ < ρ := by
      intro y
      rw [← nativeFanHomeomorph_height, Homeomorph.apply_symm_apply]
      exact y.property
    let ψ : W → ToricTube nativePeriodicFan.fan nativePeriodicFan.heightOne ρ := fun y =>
      ⟨nativeFanHomeomorph.symm y.val.val, hψ y⟩
    have hψh := symmLift_holomorphic ρ W ψ (fun _ => rfl)
    have hW : ContMDiffOn 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 (g ∘ capMk) (W : Set Tube) := by
      refine (ComplexManifold.holomorphic_on_open_iff W (g ∘ capMk)).mpr ?_
      have heq : (fun y : W => (g ∘ capMk) y) =
          filledMk nativePeriodicFan (scaledCorrection C 0) ρ hρ ∘ ψ := by
        funext y
        show (if h : ‖capHeight (capMk y.val)‖ < ρ then Z.symm ⟨capMk y.val, h⟩ else Z.symm w) =
          filledMk nativePeriodicFan (scaledCorrection C 0) ρ hρ (ψ y)
        rw [dif_pos (show ‖capHeight (capMk y.val)‖ < ρ from y.property)]
        apply Z.symm_apply_eq.mpr
        apply Subtype.ext
        change capMk y.val = capMk (tubeLift ρ hρ1 (ψ y))
        congr 1
        apply Subtype.ext
        exact (Homeomorph.apply_symm_apply _ _).symm
      rw [heq]
      exact (A.quotient_holomorphic 0 ha).comp hψh
    have hg : ContMDiffOn 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 g (V : Set Cap) :=
      CoveringQuotient.contMDiffOn_of_comp isQuotientCoveringMap_capMk 𝓘(ℂ, Fin 3 → ℂ) 1
        V.isOpen hW
    have hgw := hg.contMDiffAt (V.isOpen.mem_nhds w.property)
    have h1 := (contMDiffAt_subtype_iff (U := V) (x := w)).mpr hgw
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w' => ?_)
    show _ = dite _ _ _
    rw [dif_pos (show ‖capHeight w'.val‖ < ρ from w'.property)]
    rfl

/-- A comparison of the natural cap over `‖t‖ < ρ` with the corrected filling of a native
attachment of height radius `ρ`, at common height, prescribed on an annulus. -/
structure NativeFilledComparison (c : ℂ) (hc : AdmissibleConstant c) where
  attachment : NativeAttachment c hc
  annulus : NativeAnnularParameters c
  native_radius : annulus.R=1/2
  annulus_inside : annulus.outer < attachment.radius
  comparison : NativeFilledNeighborhood attachment.filling.radius ≃ₜ attachment.filling.Space
  height : ∀ x, (attachment.filling.height (comparison x)).val=
    Center.Native.ToricCap.capHeight x.val
  smooth : Smooth (naturalFilledAtlas attachment.filling.radius).charts attachment.filling.atlas.charts comparison
  smooth_symm : Smooth attachment.filling.atlas.charts (naturalFilledAtlas attachment.filling.radius).charts comparison.symm
  strata : ∀ (x : NativeFilledNeighborhood attachment.filling.radius) k,
    CrossingAt naturalCapAtlas Center.Native.ToricCap.capHeight x.val k ↔
    CrossingAt attachment.filling.atlas (fun y => (attachment.filling.height y).val) (comparison x) k
  annular_formula : ∀ p : NativeBoundaryAnnulus annulus,
    comparison ⟨commonHeightAnnularCollar annulus p,by
      rw [attachment.common_radius]
      exact commonHeightAnnularCollar_mem annulus attachment.radius annulus_inside p⟩=
      (attachment.filling.punctured.symm ⟨
        (nativeAnnularComparison annulus hc (nativeCollarAnnulusHomeomorph annulus p)).val,by
          rw [attachment.common_radius]
          exact commonHeightAnnularComparison_mem hc annulus native_radius attachment.radius annulus_inside p⟩).val

/-- Crossings are transported by a biholomorphism preserving the function. -/
private theorem crossingAt_of_bihol {d : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (A : Atlas (Fin d → ℂ) X) (B : Atlas (Fin d → ℂ) Y) (h : X → ℂ) (h' : Y → ℂ)
    (f : X ≃ₜ Y) (hf : Bihol A.charts B.charts f) (hh : ∀ x, h' (f x) = h x) (x : X) (k : ℕ)
    (hx : CrossingAt B h' (f x) k) : CrossingAt A h x k := by
  obtain ⟨hk, hkd, φ, hxφ, hφ, hφi, hz, hp⟩ := hx
  let _ := A.charts
  let _ := B.charts
  refine ⟨hk, hkd, f.toOpenPartialHomeomorph.trans φ, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨trivial, hxφ⟩
  · have h1 : ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) 1 φ φ.source := by
      let _ := B.charts; exact hφ
    have h2 := hf.1
    unfold HolOn Hol at *
    let _ := A.charts
    let _ := B.charts
    exact h1.comp h2.contMDiffOn fun y hy => hy.2
  · have h1 := hφi
    have h2 := hf.2
    unfold HolOn Hol at *
    let _ := A.charts
    let _ := B.charts
    intro w hw
    exact (h2 (φ.symm w)).comp_contMDiffWithinAt w ((h1 w hw.1).mono fun v hv => hv.1)
  · intro i hi
    exact hz i hi
  · intro y hy
    rw [← hh y]
    exact hp (f y) hy.2

/-- Crossings are invariant under biholomorphisms preserving the function. -/
private theorem crossingAt_bihol_iff {d : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (A : Atlas (Fin d → ℂ) X) (B : Atlas (Fin d → ℂ) Y) (h : X → ℂ) (h' : Y → ℂ)
    (f : X ≃ₜ Y) (hf : Bihol A.charts B.charts f) (hh : ∀ x, h' (f x) = h x) (x : X) (k : ℕ) :
    CrossingAt A h x k ↔ CrossingAt B h' (f x) k := by
  refine ⟨fun hx => ?_, crossingAt_of_bihol A B h h' f hf hh x k⟩
  have hf' : Bihol B.charts A.charts f.symm := ⟨hf.2, by simpa only [Homeomorph.symm_symm] using hf.1⟩
  have hh' : ∀ y, h (f.symm y) = h' y := fun y => by rw [← hh (f.symm y), f.apply_symm_apply]
  exact crossingAt_of_bihol B A h' h f.symm hf' hh' (f x) k (by simpa only [f.symm_apply_apply] using hx)


/-- Crossings are local: they agree for a function and its restriction to an open subset. -/
private theorem crossingAt_restricted_iff {d : ℕ} {X : Type*} [TopologicalSpace X]
    (A : Atlas (Fin d → ℂ) X) (U : TopologicalSpace.Opens X) (h : X → ℂ) (x : U) (k : ℕ) :
    CrossingAt (restrictedAtlas A U) (fun y => h y.val) x k ↔ CrossingAt A h x.val k := by
  let _ := A.charts
  have := A.manifold
  have hU : Nonempty U := ⟨x⟩
  have hemb : IsOpenEmbedding (Subtype.val : U → X) := U.isOpen.isOpenEmbedding_subtypeVal
  constructor
  · rintro ⟨hk, hkd, ψ, hxψ, hψ, hψi, hz, hp⟩
    have hψ' : ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) 1 ψ ψ.source := hψ
    have hψi' : ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) 1 ψ.symm ψ.target := hψi
    refine ⟨hk, hkd, ψ.lift_openEmbedding hemb, ⟨x, hxψ, rfl⟩, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨u, hu, rfl⟩
      refine ContMDiffAt.contMDiffWithinAt ?_
      apply ComplexManifold.contMDiffAt_of_comp_isLocalDiffeomorphAt
        (ComplexManifold.open_inclusion U u)
      refine (hψ'.contMDiffAt (ψ.open_source.mem_nhds hu)).congr_of_eventuallyEq ?_
      filter_upwards [ψ.open_source.mem_nhds hu] with v _
      exact OpenPartialHomeomorph.lift_openEmbedding_apply ψ hemb
    · intro w hw
      exact (contMDiff_subtype_val.contMDiffAt).comp_contMDiffWithinAt w (hψi' w hw)
    · intro i hi
      have := hz i hi
      rwa [OpenPartialHomeomorph.lift_openEmbedding_apply]
    · rintro _ ⟨u, hu, rfl⟩
      rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
      exact hp u hu
  · rintro ⟨hk, hkd, φ, hxφ, hφ, hφi, hz, hp⟩
    have hφ' : ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) 1 φ φ.source := hφ
    have hφi' : ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) 1 φ.symm φ.target := hφi
    let ψ := φ.subtypeRestr hU
    have hψs : ψ.source = Subtype.val ⁻¹' φ.source := φ.subtypeRestr_source hU
    refine ⟨hk, hkd, ψ, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hψs]; exact hxφ
    · refine hφ'.comp (contMDiff_subtype_val (U := U)).contMDiffOn ?_
      intro y hy; rw [hψs] at hy; exact hy
    · intro w hw
      refine ContMDiffAt.contMDiffWithinAt ?_
      have hwφ : w ∈ φ.target := φ.subtypeRestr_target_subset hU hw
      have h1 : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) 1 φ.symm w :=
        hφi'.contMDiffAt (φ.open_target.mem_nhds hwφ)
      have h2 : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) 1 (fun v => (ψ.symm v).val) w := by
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [ψ.open_target.mem_nhds hw] with w' hw'
        exact φ.subtypeRestr_symm_apply hU hw'
      exact ComplexManifold.contMDiffAt_of_isLocalDiffeomorphAt_comp
        (ComplexManifold.open_inclusion U (ψ.symm w)) (ψ.continuousAt_symm hw) h2
    · intro i hi
      exact hz i hi
    · intro y hy
      rw [hψs] at hy
      exact hp y.val hy


/-- The collar point of the natural cap at any radius, in the coordinates `param`. -/
private theorem collar_period_formula (θ : ℝ) (r : Center.Native.Collar) (x : Center.Native.E 4) :
    Center.Native.ToricCap.collar (nativeBoundaryMk θ x, r) =
      nativeCapPeriodPoint θ r (x - (fun i => (nativeCuspPolynomial θ i).re)) := by
  rw [nativeBoundaryMk, Center.Native.ToricCap.collar_mk_toTorus]
  have he : Center.Native.ToricCap.isotopy θ = -(fun i => (nativeCuspPolynomial θ i).re) := by
    rw [Center.Native.ToricCap.isotopy, nativeCuspShift_coordinates]
    ext i
    fin_cases i <;> simp [Center.Native.ToricCap.nilpotent, nativeCuspPolynomial,
      pow_two, Complex.mul_re, Complex.sub_re] <;> ring
  unfold Center.Native.ToricCap.collarLift nativeCapPeriodPoint
  congr 1
  apply Subtype.ext
  simp only [Center.Native.ToricCap.collarTube_val, Center.Native.ToricCap.affineParam, he,
    sub_eq_add_neg]

/-- The real period coordinates `(n, m) = ((v₂, v₃), -(v₀, v₁))` of a fibre vector `v`. -/
private def periodN (v : Center.Native.E 4) : Fin 2 → ℝ := ![v 2, v 3]
private def periodM (v : Center.Native.E 4) : Fin 2 → ℝ := ![-v 0, -v 1]

private theorem periodMatrix_zero_coords (C : Correction 2) (ζ : ℂ) (v : Center.Native.E 4) :
    (fun j => ((periodN v j : ℝ) : ℂ) + (ComplexGeometry.CuspFilling.periodMatrix Center.Native.B₀ C 0 ζ).mulVec
        (fun i => ((periodM v i : ℝ) : ℂ)) j) =
      nativeUncorrectedPeriod ζ (realForm.embed v) := by
  ext j
  fin_cases j <;> simp [periodN, periodM, ComplexGeometry.CuspFilling.periodMatrix, nativeUncorrectedPeriod, Center.Native.B₀,
    realForm, piOfRealCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

private theorem periodMatrix_one_coords (c : ℂ) (hc : AdmissibleConstant c) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hr₀D : r₀ ≤ (nativeCuspPeriodData c hc).radius) (ζ : ℂ) (v : Center.Native.E 4) :
    (fun j => ((periodN v j : ℝ) : ℂ) + (ComplexGeometry.CuspFilling.periodMatrix Center.Native.B₀
        (nativeCorrection c hc r₀ hr₀ hr₀D) 1 ζ).mulVec (fun i => ((periodM v i : ℝ) : ℂ)) j) =
      nativeLogPeriodMap c ζ (realForm.embed v) := by
  ext j
  rw [nativeLogPeriodMap_apply]
  fin_cases j <;> simp [periodN, periodM, ComplexGeometry.CuspFilling.periodMatrix, nativeLogPeriodMatrix, nativeCorrection,
    nativeToricCorrection, Center.Native.B₀, realForm, piOfRealCLM, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Fin.sum_univ_four] <;> ring


private theorem bihol_symm' {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (cX : ChartedSpace E₁ X) (cY : ChartedSpace E₂ Y) {f : X ≃ₜ Y} (hf : Bihol cX cY f) :
    Bihol cY cX f.symm :=
  ⟨hf.2, by simpa only [Homeomorph.symm_symm] using hf.1⟩

/-- For every bound `s > 0` and every sufficiently small physical radius there is a
common-height comparison of height radius below `s` whose prescribed annulus contains it. -/
private theorem native_filled_comparison_core (c : ℂ) (hc : AdmissibleConstant c) (s : ℝ)
    (hs : 0 < s) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r_b : ℝ, 0 < r_b → r_b < ε →
      ∃ D : NativeFilledComparison c hc,
        (D.annulus.inner < r_b ∧ r_b < D.annulus.outer) ∧ D.attachment.filling.radius < s := by
  let r₀ := min (min (nativeCuspPeriodData c hc).radius
    (Real.exp (-2*Real.pi*cuspChartHeight)/2)) s
  have hr₀ : 0 < r₀ := lt_min (lt_min (nativeCuspPeriodData c hc).positive (by positivity)) hs
  have hr₀D : r₀ ≤ (nativeCuspPeriodData c hc).radius := (min_le_left _ _).trans (min_le_left _ _)
  obtain ⟨ρ, hρ, hρ0, hρlt, ⟨A⟩⟩ :=
    filling_exists nativePeriodicFan (nativeCorrection c hc r₀ hr₀ hr₀D) 1 one_pos
  have hρY : ρ < Real.exp (-2*Real.pi*cuspChartHeight) :=
    (hρlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))).trans (half_lt_self (Real.exp_pos _))
  have hρs : ρ < s := hρlt.trans_le (min_le_right _ _)
  obtain ⟨hδ0, hδ1, hδρ⟩ := attachmentRadius_spec hρ0 hρY
  have hFδ : commonHeightRadius (attachmentRadius ρ) = ρ := hδρ
  refine ⟨attachmentRadius ρ, hδ0, fun r_b hb0 hbδ => ?_⟩
  have houter : (r_b + attachmentRadius ρ)/2 < attachmentRadius ρ := by linarith
  have hinner : r_b/2 < (r_b + attachmentRadius ρ)/2 := by linarith
  have hρD : ρ < (nativeCuspData c).radius := hρlt.trans_le hr₀D
  let P : NativeAnnularParameters c :=
    { R := 1/2, half_le := le_rfl, inner := r_b/2, outer := (r_b + attachmentRadius ρ)/2,
      inner_positive := half_pos hb0, ordered := hinner,
      outer_less_one := houter.trans hδ1,
      disc := by
        intro t ht
        have ht0 : 0 < t := (half_pos hb0).trans_le ht.1
        have h1 : commonHeightRadius t < commonHeightRadius (attachmentRadius ρ) :=
          commonHeightRadius_strictMono ht0 hδ0 (ht.2.trans_lt houter)
        rw [hFδ] at h1
        have he : Real.exp (-4*Real.pi*(1/2)/t) = commonHeightRadius t := by
          rw [commonHeightRadius]; congr 1; ring
        rw [he]
        exact h1.trans hρD }
  have hPi : 0 < P.inner := P.inner_positive
  have hr : 0 < commonHeightRadius P.inner := commonHeightRadius_pos _
  have hrs : commonHeightRadius P.inner < commonHeightRadius P.outer :=
    commonHeightRadius_strictMono hPi (hPi.trans P.ordered) P.ordered
  have hs : commonHeightRadius P.outer < ρ := by
    rw [← hFδ]; exact commonHeightRadius_strictMono (hPi.trans P.ordered) hδ0 houter
  obtain ⟨Dfm, hDs, hDsi, hDh, hDc, hDr⟩ := relative_filled_deformation nativePeriodicFan
    (nativeCorrection c hc r₀ hr₀ hr₀D) ρ hρ 1 one_pos A _ _ hr hrs hs
  have hρ1 : ρ ≤ 1 := (hρlt.trans_le hr₀D).le.trans (nativeCuspPeriodData c hc).less_one.le
  obtain ⟨Z, hZh, hZb, hZf⟩ := nativeZeroFilled (nativeCorrection c hc r₀ hr₀ hr₀D) ρ hρ hρ1 1 A
    (by norm_num)
  refine ⟨{ attachment := nativeAttachmentOf c hc hr₀ hr₀D hρ hρ0 hρlt hρY A
            annulus := P
            native_radius := rfl
            annulus_inside := houter
            comparison := Z.symm.trans Dfm
            height := ?_
            smooth := ?_
            smooth_symm := ?_
            strata := ?_
            annular_formula := ?_ }, ⟨half_lt_self hb0, show r_b < (r_b + attachmentRadius ρ)/2 by linarith⟩,
    hρs⟩
  · intro x
    change (filledHeight nativePeriodicFan (scaledCorrection (nativeCorrection c hc r₀ hr₀ hr₀D) 1) ρ hρ
      (Dfm (Z.symm x))).val = _
    refine (hDh _).trans ((hZh _).symm.trans ?_)
    exact congrArg (fun y : NativeFilledNeighborhood ρ => Center.Native.ToricCap.capHeight y.val)
      (Z.apply_symm_apply x)
  · -- smoothness of `Dfm ∘ Z⁻¹`
    let _ := (naturalFilledAtlas ρ).charts
    have := (naturalFilledAtlas ρ).manifold
    let _ := (A.atlas 0 (by norm_num)).charts
    have := (A.atlas 0 (by norm_num)).manifold
    have hZs : ContMDiff 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) ∞ Z.symm :=
      ComplexManifold.contMDiff_real_of_holomorphic hZb.2
    let _ := (A.atlas 1 (by norm_num)).charts
    have hD : ContMDiff 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) ∞ Dfm := hDs
    change Smooth (naturalFilledAtlas ρ).charts (A.atlas 1 (by norm_num)).charts (Dfm ∘ Z.symm)
    exact hD.comp hZs
  · let _ := (naturalFilledAtlas ρ).charts
    have := (naturalFilledAtlas ρ).manifold
    let _ := (A.atlas 0 (by norm_num)).charts
    have := (A.atlas 0 (by norm_num)).manifold
    have hZs : ContMDiff 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) ∞ Z :=
      ComplexManifold.contMDiff_real_of_holomorphic hZb.1
    let _ := (A.atlas 1 (by norm_num)).charts
    have hD : ContMDiff 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) ∞ Dfm.symm := hDsi
    change Smooth (A.atlas 1 (by norm_num)).charts (naturalFilledAtlas ρ).charts (Z ∘ Dfm.symm)
    exact hZs.comp hD
  · intro x k
    change CrossingAt naturalCapAtlas Center.Native.ToricCap.capHeight x.val k ↔
      CrossingAt (A.atlas 1 (by norm_num))
        (fun y => (filledHeight nativePeriodicFan (scaledCorrection (nativeCorrection c hc r₀ hr₀ hr₀D) 1)
          ρ hρ y).val) (Dfm (Z.symm x)) k
    have h1 := crossingAt_restricted_iff naturalCapAtlas
      ⟨{x | ‖Center.Native.ToricCap.capHeight x‖ < ρ},
        isOpen_lt Center.Native.ToricCap.continuous_capHeight.norm continuous_const⟩
      Center.Native.ToricCap.capHeight x k
    have hZ' : Bihol (naturalFilledAtlas ρ).charts (A.atlas 0 (by norm_num)).charts Z.symm :=
      bihol_symm' _ _ hZb
    have hh : ∀ y : NativeFilledNeighborhood ρ,
        (filledHeight nativePeriodicFan (scaledCorrection (nativeCorrection c hc r₀ hr₀ hr₀D) 0)
          ρ hρ (Z.symm y)).val = Center.Native.ToricCap.capHeight y.val := fun y => by
      refine (hZh _).symm.trans ?_
      exact congrArg (fun w : NativeFilledNeighborhood ρ => Center.Native.ToricCap.capHeight w.val)
        (Z.apply_symm_apply y)
    have h2 := crossingAt_bihol_iff (naturalFilledAtlas ρ) (A.atlas 0 (by norm_num))
      (fun y => Center.Native.ToricCap.capHeight y.val)
      (fun y => (filledHeight nativePeriodicFan (scaledCorrection (nativeCorrection c hc r₀ hr₀ hr₀D) 0)
        ρ hρ y).val) Z.symm hZ' hh x k
    exact h1.symm.trans (h2.trans (hDc (Z.symm x) k))
  · rintro ⟨b, r⟩
    obtain ⟨⟨u, θ⟩, rfl⟩ := Quotient.exists_rep b
    obtain ⟨x, rfl⟩ := Center.Native.toTorus_surjective u
    have hb : (Quotient.mk _ (Center.Native.toTorus x, θ) : Center.Native.MappingTorus) =
        nativeBoundaryMk θ x := rfl
    have hr0 : 0 < r.val := P.inner_positive.trans r.property.1
    set v : Center.Native.E 4 := x - fun i => (nativeCuspPolynomial θ i).re with hv
    set ζ : ℂ := nativeS (1/2) θ r.val with hζ
    have hqn : ‖Complex.exp (2*Real.pi*Complex.I*ζ)‖ = commonHeightRadius r.val := by
      rw [cuspExp_norm, commonHeightRadius]
      congr 1
      simp only [hζ, nativeS, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, zero_mul, one_mul, zero_add]
      push_cast
      rw [show ((2:ℂ)*(1/2)/r.val).re = 1/r.val by
        rw [show ((2:ℂ)*(1/2)/r.val) = ((1/r.val : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]]
      ring
    have hqρ : ‖Complex.exp (2*Real.pi*Complex.I*ζ)‖ < ρ := by
      rw [hqn, ← hFδ]
      exact commonHeightRadius_strictMono hr0 hδ0 (r.property.2.trans houter)
    have hqI : ‖Complex.exp (2*Real.pi*Complex.I*ζ)‖ ∈
        Icc (commonHeightRadius P.inner) (commonHeightRadius P.outer) := by
      rw [hqn]
      exact ⟨(commonHeightRadius_strictMono hPi hr0 r.property.1).le,
        (commonHeightRadius_strictMono hr0 (hPi.trans P.ordered) r.property.2).le⟩
    -- the zero-correction side
    have hZ0 : (Z (realPeriodPoint nativePeriodicFan (nativeCorrection c hc r₀ hr₀ hr₀D) ρ hρ 0 ζ hqρ
        (periodN v) (periodM v))).val =
        commonHeightAnnularCollar P (nativeBoundaryMk θ x, r) := by
      have hZd : ∀ (t : ToricOpen 2 ρ)
          (ht : ‖Center.Native.ToricCap.height
            (Center.Native.ToricCap.torusMk ![t.val.1 0, t.val.1 1, t.val.2])‖ < 1),
          (Z (filledMk nativePeriodicFan (scaledCorrection (nativeCorrection c hc r₀ hr₀ hr₀D) 0) ρ hρ
            (denseTorusPoint nativePeriodicFan ρ t))).val =
            Center.Native.ToricCap.capMk ⟨_, ht⟩ := by
        intro t ht
        have hx : ‖Center.Native.ToricCap.height
            (nativeFanHomeomorph (denseTorusPoint nativePeriodicFan ρ t).val)‖ < 1 := by
          rw [nativeFanHomeomorph_dense]; exact ht
        rw [hZf _ hx]
        exact congrArg Center.Native.ToricCap.capMk (Subtype.ext (nativeFanHomeomorph_dense ρ t))
      have hcoord : ∀ j : Fin 2, Complex.exp (2*Real.pi*Complex.I*
          nativeUncorrectedPeriod (nativeSigma θ (commonHeightRadius r.val)) (realForm.embed v) j) =
          Complex.exp (2*Real.pi*Complex.I*(((periodN v j : ℝ) : ℂ) +
            (ComplexGeometry.CuspFilling.periodMatrix Center.Native.B₀
              (nativeCorrection c hc r₀ hr₀ hr₀D) 0 ζ).mulVec (fun i => ((periodM v i : ℝ) : ℂ)) j)) := by
        intro j
        rw [commonHeightRadius, parameter_identity θ r.val hr0, ← hζ]
        exact congrArg (fun w => Complex.exp (2*Real.pi*Complex.I*w))
          (congrFun (periodMatrix_zero_coords (nativeCorrection c hc r₀ hr₀ hr₀D) ζ v) j).symm
      refine (hZd _ ?_).trans ?_
      · rw [Center.Native.ToricCap.height_torusMk (fun k => by
          fin_cases k <;> exact Complex.exp_ne_zero _)]
        exact hqρ.trans_le hρ1
      · unfold commonHeightAnnularCollar
        rw [collar_period_formula]
        unfold nativeCapPeriodPoint
        congr 1
        apply Subtype.ext
        change Center.Native.ToricCap.torusMk _ = Center.Native.ToricCap.torusMk _
        congr 1
        rw [nativeCollar_original_logarithms]
        ext j
        fin_cases j
        · exact (hcoord 0).symm
        · exact (hcoord 1).symm
        · change Complex.exp (2*Real.pi*Complex.I*ζ) = _
          rw [commonHeightCollarRadius]
          change _ = Complex.exp (2*Real.pi*Complex.I*nativeSigma θ (commonHeightRadius r.val))
          rw [commonHeightRadius, parameter_identity θ r.val hr0]
    -- the deformation
    have hD1 := hDr ζ hqρ hqI (periodN v) (periodM v)
    -- the corrected side
    have hne : (filledHeight nativePeriodicFan (scaledCorrection (nativeCorrection c hc r₀ hr₀ hr₀D) 1) ρ hρ
        (realPeriodPoint nativePeriodicFan (nativeCorrection c hc r₀ hr₀ hr₀D) ρ hρ 1 ζ hqρ
          (periodN v) (periodM v))).val ≠ 0 := by
      change toricHeight nativePeriodicFan.fan nativePeriodicFan.heightOne
        (denseTorusPoint nativePeriodicFan ρ _).val ≠ 0
      rw [toricHeight_dense]
      exact Complex.exp_ne_zero _
    have hNR : nativeCollarAnnulusHomeomorph P (nativeBoundaryMk θ x, r) = nativeRealPeriodPoint P θ r v :=
      Subtype.ext (by rw [nativeCollarAnnulusHomeomorph_apply, nativeCollar_formula]; rfl)
    have hP1 : ((nativeFilling c hc r₀ hr₀ hr₀D ρ hρ hρ0 hρlt 1 A (by norm_num)).punctured
        ⟨_, hne⟩).val =
        (nativeAnnularComparison P hc (nativeCollarAnnulusHomeomorph P (nativeBoundaryMk θ x, r))).val := by
      refine (nativeFilling_punctured c hc r₀ hr₀ hr₀D ρ hρ hρ0 hρlt 1 A (by norm_num) _ hne).trans ?_
      rw [hNR, (nativeAnnularComparison_real_period P hc θ r v).1]
      change cuspToricMk _ _ = cuspToricMk _ _
      congr 1
      apply Subtype.ext
      refine Prod.ext ?_ rfl
      funext j
      change Complex.exp _ = Complex.exp (2*Real.pi*Complex.I*nativeLogPeriodMap c ζ (realForm.embed v) j)
      rw [← periodMatrix_one_coords c hc hr₀ hr₀D ζ v]
      rfl
    -- conclusion
    have hZs : Z.symm ⟨commonHeightAnnularCollar P (nativeBoundaryMk θ x, r), by
        rw [← hZ0]; exact (Z _).property⟩ =
        realPeriodPoint nativePeriodicFan (nativeCorrection c hc r₀ hr₀ hr₀D) ρ hρ 0 ζ hqρ
          (periodN v) (periodM v) :=
      Z.symm_apply_eq.mpr (Subtype.ext hZ0.symm)
    have key : ∀ w : {q : CuspToricQuotient (nativeCuspPeriodData c hc) //
        ‖correctedCuspHeight hc q‖ < ρ},
        w.val = (nativeAnnularComparison P hc (nativeCollarAnnulusHomeomorph P (nativeBoundaryMk θ x, r))).val →
        ((nativeFilling c hc r₀ hr₀ hr₀D ρ hρ hρ0 hρlt 1 A (by norm_num)).punctured.symm w).val =
          realPeriodPoint nativePeriodicFan (nativeCorrection c hc r₀ hr₀ hr₀D) ρ hρ 1 ζ hqρ
            (periodN v) (periodM v) := by
      intro w hw
      rw [(nativeFilling c hc r₀ hr₀ hr₀D ρ hρ hρ0 hρlt 1 A (by norm_num)).punctured.symm_apply_eq.mpr
        (Subtype.ext (hw.trans hP1.symm))]
    change Dfm (Z.symm ⟨_, _⟩) = _
    rw [hb, hZs, hD1]
    exact (key _ rfl).symm

/-- For every sufficiently small physical radius there is a common-height comparison whose
prescribed annulus contains it. -/
theorem native_filled_comparison_at_radius (c : ℂ) (hc : AdmissibleConstant c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r_b : ℝ, 0 < r_b → r_b < ε →
      ∃ D : NativeFilledComparison c hc,
        D.annulus.inner < r_b ∧ r_b < D.annulus.outer := by
  obtain ⟨ε, hε, h⟩ := native_filled_comparison_core c hc 1 one_pos
  exact ⟨ε, hε, fun r_b hb hbε => (h r_b hb hbε).imp fun _ hD => hD.1⟩

/-- There are common-height comparisons of arbitrarily small height radius. -/
theorem native_filled_comparison_small (c : ℂ) (hc : AdmissibleConstant c) (s : ℝ) (hs : 0 < s) :
    ∃ D : NativeFilledComparison c hc, D.attachment.filling.radius < s := by
  obtain ⟨ε, hε, h⟩ := native_filled_comparison_core c hc s hs
  obtain ⟨D, -, hD⟩ := h (ε/2) (half_pos hε) (half_lt_self hε)
  exact ⟨D, hD⟩

/-- A common-height comparison exists. -/
theorem native_filled_comparison_exists (c : ℂ) (hc : AdmissibleConstant c) :
    Nonempty (NativeFilledComparison c hc) := by
  obtain ⟨ε, hε, h⟩ := native_filled_comparison_at_radius c hc
  obtain ⟨D, -⟩ := h (ε/2) (half_pos hε) (half_lt_self hε)
  exact ⟨D⟩

end Center.Native.Complex.CuspFilling
end
