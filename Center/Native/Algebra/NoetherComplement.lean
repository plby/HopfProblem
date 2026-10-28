/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Algebra.NoetherComplement.BaseData
import Center.Native.Algebra.NoetherComplement.InnerEnd
import Center.Native.Algebra.NoetherComplement.Character
import Center.Native.Algebra.NoetherComplement.Coordinates
import Center.Native.Algebra.NoetherComplement.Nonsplitting
import Center.Native.Algebra.NoetherComplement.Forms
import Center.Native.Algebra.NoetherComplement.FormDivisors
import Center.Native.Algebra.NoetherComplement.OpenComparison
import Center.Native.Algebra.NoetherComplement.FiniteCharts
import Center.Native.Algebra.NoetherComplement.Deck
import Center.Native.Algebra.NoetherComplement.KernelTorus
import Center.Native.Algebra.NoetherComplement.Cusp
import Center.Native.Algebra.NoetherComplement.Gauge
import Center.Native.Algebra.NoetherComplement.GaugeGenerator
import Center.Native.Algebra.NoetherComplement.GaugeImage
import Center.Native.Algebra.NoetherComplement.Residues
import Center.Native.Algebra.NoetherComplement.Collar
import Center.Native.Algebra.NoetherComplement.PuncturedCap
import Center.Native.Algebra.NoetherComplement.OverlapComparison
import Center.Native.Algebra.NoetherComplement.CapComparison
import Center.Native.Algebra.NoetherComplement.Reconstruction
import Center.Native.Algebra.NoetherComplement.SmoothComparison
import Center.Native.Algebra.NoetherComplement.Coherence
import Center.Native.Algebra.NoetherComplement.EqualWinding
import Center.Native.Algebra.NoetherComplement.MeridianDisc
import Center.Native.Algebra.NoetherComplement.Meridian
import Center.Native.Algebra.NoetherComplement.SignedCharge
import Center.Native.Algebra.NoetherComplement.CoreFlag
import Center.Native.Algebra.NoetherComplement.CorePairing
import Center.Native.Algebra.NoetherComplement.CoreInverse
import Center.Native.Algebra.NoetherComplement.Nilpotents
import Center.Native.Algebra.NoetherComplement.Nonfactorization
import Center.Native.Algebra.NoetherComplement.NativeCarrier

/-!
# The Noether complement export

The structure `Export` collects the data of the native Noether complement construction — the
signed character, the marked extension and its presentations, the exterior forms, the cusp shift
and untwisting polynomial, the retained cap and collar, the projector–exchange core and the
nilpotents — each with its defining equation, together with the certificates of all stages; the
construction provides it (`nativeNoetherComplement`, `native_noether_complement`).
-/

noncomputable section
set_option autoImplicit false
open Set

namespace Center.Native.Algebra.NoetherComplement
section
open _root_.Center.Native _root_.Center.Native.Algebra Module
open _root_.MarkedLatticeExtension
open scoped BigOperators ContDiff Manifold
open _root_.Center.Native.ProjectorExchangeCore
open _root_.Center.Native.Algebra.MappingTorusTranslations
open _root_.Center.Native.FinitePoint _root_.Center.Native.FinitePoint.Charts
/-- The data and certificates exported by the Noether complement construction. -/
structure Export where
  signedCharacter : Λ →ₗ[ℤ] ℤ
  signedCharacter_eq : signedCharacter = γ
  kernelLattice : Submodule ℤ Λ
  kernelLattice_eq : kernelLattice = LinearMap.ker γ
  kernelRepresentation : Γ →* Aut (LinearMap.ker γ)
  kernelRepresentation_eq : kernelRepresentation = nativeExtension.R
  markedExtension : MarkedExtension Γ (LinearMap.ker γ) Λ (Fin 2)
  markedExtension_eq : markedExtension = nativeExtension
  markedPresentation : Presentation Γ (LinearMap.ker γ) (Fin 2)
  markedPresentation_eq : markedPresentation = presentation
  extensionCocycle : Γ → LinearMap.ker γ
  extensionCocycle_eq : extensionCocycle = presentation.eta
  finiteCharges : Fin 2 → ℤ
  finiteCharges_eq : finiteCharges = presentation.charge
  finiteMarks : Fin 2 → LinearMap.ker γ
  finiteMarks_eq : finiteMarks = presentation.mark
  canonicalPresentation : Presentation Γ (LinearMap.ker γ) (Fin 2)
  canonicalPresentation_eq : canonicalPresentation = nativePresentation v₁ γ_v₁
  exteriorGenerator : ↥(⋀[ℤ]^2 V)
  exteriorGenerator_eq : exteriorGenerator = nativeBivector
  cohomologyForm : Matrix (Fin 4) (Fin 4) ℤ
  cohomologyForm_eq : cohomologyForm = nativeQ0
  homologyForm : Matrix (Fin 4) (Fin 4) ℤ
  homologyForm_eq : homologyForm = nativeQLambda
  affineShift : E 4
  affineShift_eq : affineShift = paperData.cuspShift
  untwistingPolynomial : ℝ → E 4
  untwistingPolynomial_eq : untwistingPolynomial = cuspPolynomial
  fullWinding : ℤ → nativeData.Coinvariants
  fullWinding_eq : fullWinding = fun ell => nativeData.defect (shearSection ell)
  retainedCap : Type
  retainedCap_eq : retainedCap = ToricCap.Cap
  retainedCollar : MappingTorus × Collar → ToricCap.Cap
  retainedCollar_eq : retainedCollar = ToricCap.collar
  cohomologyCore : Type
  cohomologyCore_eq : cohomologyCore = U_V
  homologyCore : Type
  homologyCore_eq : homologyCore = U_Lambda
  coreProjector : Module.End ℤ U_V
  coreProjector_eq : coreProjector = P
  coreExchange : Module.End ℤ U_V
  coreExchange_eq : coreExchange = F
  coreNilpotent : Module.End ℤ U_V
  coreNilpotent_eq : coreNilpotent = n
  fullHomologyNilpotent : Module.End ℤ Λ
  fullHomologyNilpotent_eq : fullHomologyNilpotent = N_Lambda
  fullCohomologyNilpotent : Module.End ℤ V
  fullCohomologyNilpotent_eq : fullCohomologyNilpotent = N_V
  modularQuotient : Γ →* Matrix.SpecialLinearGroup (Fin 2) ℤ
  modularQuotient_eq : modularQuotient = nativeCoordinateRep
  certificate_N29_base_geometry : Function.Injective baseAction ∧
      EquivariantAffine.PreciseSlices Γ UpperHalfPlane ∧
      T2Space (MulAction.orbitRel.Quotient Γ UpperHalfPlane) ∧
      ParacompactSpace (MulAction.orbitRel.Quotient Γ UpperHalfPlane)
  certificate_N29_finite_input : (0 < (3 : ℕ)) ∧ (0 < (4 : ℕ)) ∧
      A₁ ^ 3 = 1 ∧ A₂ ^ 4 = 1 ∧ A₁.mulVec v₁ = v₁ ∧ A₂.mulVec v₂ = v₂
  certificate_N30_native_inner_end : T2Space OpenCenter ∧
      Topology.IsOpenEmbedding toricCuspCap.cuspEnd ∧
      IsClosed (toricCuspCap.cuspEnd '' {z | (z.2 : ℝ) ≤ 1 / 2})
  certificate_N31_signed_character_unique : ∀ (alpha : Λ →ₗ[ℤ] ℤ)
      (hinv : ∀ g x, alpha ((homologyRep g : M4).mulVec x) = alpha x)
      (hunit : alpha v₁ = 1),
      alpha = γ
  certificate_N31_kernelBasis_values : ((kernelBasis 0 : LinearMap.ker γ) : Λ) = eu ∧
      ((kernelBasis 1 : LinearMap.ker γ) : Λ) = ew ∧
      ((kernelBasis 2 : LinearMap.ker γ) : Λ) = eδ
  certificate_N31_kernel_primitive : NoZeroSMulDivisors ℤ (Λ ⧸ LinearMap.ker γ)
  certificate_N32_marked_coordinates : (presentation.eta a₁ : Λ) = ![0,6,-6,-2] ∧
      (presentation.eta a₂ : Λ) = ![0,0,-6,3] ∧
      (presentation.eta a₀ : Λ) = -eδ ∧
      presentation.charge = ![1,-1] ∧
      (presentation.mark 0 : Λ) = ![0,2,-4,0] ∧
      (presentation.mark 1 : Λ) = ![0,-3,3,0]
  certificate_N32_finite_norms : (∑ j ∈ Finset.range 3, (nativeExtension.R a₁ ^ j) (presentation.eta a₁)) = 0 ∧
      (∑ j ∈ Finset.range 4, (nativeExtension.R a₂ ^ j) (presentation.eta a₂)) = 0 ∧
      (∀ i : Fin 2, nativeExtension.R (![a₁,a₂] i) (presentation.mark i) - presentation.mark i +
        presentation.charge i • presentation.eta (![a₁,a₂] i) = 0)
  certificate_N32_cusp_framing_coordinates : ∀ (ell : ℤ),
      (nativeReconstruction eγ γ_eγ).totalEquiv (0,ell) = ell • eγ
  certificate_N34_canonical_view : let P := nativePresentation v₁ γ_v₁
      P.eta a₁ = 0 ∧ (P.eta a₂ : Λ) = ![0,2,0,-1] ∧
      P.mark 0 = 0 ∧ (P.mark 1 : Λ) = ![0,-1,-1,0] ∧
      (∀ ell : ℤ, (nativeReconstruction v₁ γ_v₁).totalEquiv.symm (ell • eγ) =
        (-ell • (presentation.mark 0),ell))
  certificate_N34_fixed_lattices : ∀ (x : Λ),
      (A₁.mulVec x = x ↔ ∃ a d : ℤ, x = a • v₁ + d • eδ) ∧
      (A₂.mulVec x = x ↔ ∃ a d : ℤ, x = a • (-v₂) + d • eδ) ∧
      ((∀ g, (homologyRep g : M4).mulVec x = x) ↔ ∃ d : ℤ, x = d • eδ)
  certificate_N34_cocycle_infinite_order : ∀ (r : ℤ) (t : LinearMap.ker γ)
      (h : ∀ g, r • presentation.eta g = nativeExtension.R g t - t),
      r = 0
  certificate_N34_finite_factor_splittings : (∃ s : Λ, γ s = 1 ∧ A₁.mulVec s = s) ∧
      (∃ s : Λ, γ s = 1 ∧ A₂.mulVec s = s)
  certificate_N35_signed_exterior : nativeBivector = exteriorPower.ιMulti ℤ 2 ![Pi.single 1 1,Pi.single 2 1] +
        6 • exteriorPower.ιMulti ℤ 2 ![Pi.single 0 1,Pi.single 3 1] ∧
      exteriorPower.wedge ℤ 2 2 nativeBivector nativeBivector = 12 • nativeVolume 0 ∧
      nativeQ0 = !![0,0,0,1;0,0,6,0;0,-6,0,0;-1,0,0,0]
  certificate_N36_form_arithmetic : nativeQLambda * nativeQ0 = -(6 : ℤ) • (1 : M4) ∧
      nativeQ0.det = 36 ∧ nativeQLambda.det = 36 ∧
      ¬ IsUnit nativeQ0.det ∧ ¬ IsUnit nativeQLambda.det ∧
      (∀ Q ∈ ({nativeQ0,nativeQLambda} : Set M4),
        ∃ U V : Matrix.GeneralLinearGroup (Fin 4) ℤ,
          (U : M4) * Q * (V : M4) = Matrix.diagonal ![1,1,6,6])
  certificate_N37_splitTorusEquiv_mk : ∀ (s : Λ) (hs : γ s = 1) (x : RealSpace (LinearMap.ker γ × ℤ)),
      splitTorusEquiv s hs (MarkedLatticeExtension.torusMk x) =
        toTorus (nativeRealEquiv (realEquiv (nativeReconstruction s hs).totalEquiv x))
  certificate_N37_split_open_over_base : ∀ (s : Λ) (hs : γ s = 1) (z : UpperHalfPlane)
      (x : RealSpace (LinearMap.ker γ × ℤ)),
      baseProjection (nativeSplitOrbitHomeomorph s hs (Quotient.mk _ (z,x))) = baseMk z
  certificate_N38_splitFiniteChart_mk : ∀ (s : Λ) (hs : γ s = 1) (i : Fin 2) (r : Radius i)
      (z : _root_.Center.Native.FinitePoint.Charts.disc i r) (x : Torus 4),
      nativeSplitOrbitHomeomorph s hs (splitFiniteChart s hs i r (sourceMk i r (z,x))) =
        localTriv (_root_.Center.Native.FinitePoint.Charts.disc i r) (z,x)
  certificate_N38_splitFiniteChart_embedding : ∀ (s : Λ) (hs : γ s = 1) (i : Fin 2) (r : Radius i),
      Topology.IsOpenEmbedding (splitFiniteChart s hs i r)
  certificate_N38_finite_lift_marks : dLift₁ ^ 3 = dTrans v₁ ∧ dLift₂ ^ 4 = dTrans v₂
  certificate_N39_actual_deck_torsion_free : ∀ (g : DeckGroup) (h : IsOfFinOrder g),
      g = 1
  certificate_N39_actual_deck_nonsplit : ¬ ∃ s : Γ →* DeckGroup, nativeDeckProjection.comp s = MonoidHom.id Γ
  certificate_N39_character_values : (∀ l, deckCharacter (dTrans l) = Multiplicative.ofAdd (12 * γ l)) ∧
      deckCharacter dLift₁ = Multiplicative.ofAdd 4 ∧
      deckCharacter dLift₂ = Multiplicative.ofAdd (-3) ∧
      deckCharacter dLift₀ = Multiplicative.ofAdd (-1)
  certificate_N40_circleCharge_apply : ∀ (x : Torus 4),
      circleCharge x = x 0
  certificate_N40_kernelTorusEquiv_mk : ∀ (x : RealSpace (LinearMap.ker γ)),
      (kernelTorusEquiv (MarkedLatticeExtension.torusMk x) : Torus 4) =
        toTorus (nativeRealEquiv (realMap (LinearMap.ker γ).subtype.toAddMonoidHom x))
  certificate_N40_circleQuotient_mk : ∀ (x : Torus 4),
      circleQuotient (QuotientAddGroup.mk x) = circleCharge x
  certificate_N40_circle_affine_values : ∀ (x : Torus 4),
      circleCharge (intAct A₁ x + toTorus paperData.shift₁) = circleCharge x + (1 / 3 : ℝ) ∧
      circleCharge (intAct A₂ x + toTorus paperData.shift₂) = circleCharge x - (1 / 4 : ℝ) ∧
      circleCharge (cuspMap x) = circleCharge x - (1 / 12 : ℝ)
  certificate_N42_cusp_shift_values : paperData.cuspShift = (1 / 12 : ℝ) • ![-1,1,-1,4] ∧
      (M₀ℝ - 1).mulVec paperData.cuspShift = (1 / 12 : ℝ) • ![0,0,1,1]
  certificate_N42_cusp_polynomial_covariance : ∀ (s : ℝ),
      cuspPolynomial (s+1) = M₀ℝ.mulVec (cuspPolynomial s) + paperData.cuspShift
  certificate_N42_negative_native_isotopy : ∀ (s : ℝ),
      ToricCap.isotopy s = -cuspPolynomial s
  certificate_N42_no_constant_untwisting : ¬ ∃ x : E 4, ∃ l : Λ, paperData.cuspShift = (1-M₀ℝ).mulVec x + realVec l
  certificate_N45_global_action_values : ∀ (g : Γ) (x : Fin 4 → ℝ) (l : integerLattice),
      globalRealAction g x = (realMat (homologyRep g : M4)).mulVec x ∧
      (globalIntegralAction g l : Fin 4 → ℝ) = globalRealAction g l
  certificate_N45_cuspRestriction_apply : ∀ (f : GlobalTranslations) (r : Collar) (s : ℝ),
      (cuspRestriction f r).1 s = f.1 (horoPoint (1/2) (by norm_num) s r)
  certificate_N45_boundaryClass_containment : ∀ (f : GlobalTranslations) (r r' : Collar),
      (boundaryClass f r).1 = 0 ∧ boundaryClass f r = boundaryClass f r'
  certificate_N46_gaugeCocycle_values : (gaugeCocycle a₁ : Λ) = ![0,1,-2,0] ∧ gaugeCocycle a₂ = 0 ∧
      (gaugeCocycle a₀ : Λ) = ![0,-1,1,0] ∧
      (∀ g h, gaugeCocycle (g*h) = gaugeCocycle g + nativeExtension.R g (gaugeCocycle h))
  certificate_N46_gaugeSection_equivariant : ∀ (g : Γ) (z : UpperHalfPlane),
      gaugeSection (g • z) = globalRealAction g (gaugeSection z) + realVec (gaugeCocycle g : Λ)
  certificate_N46_gaugeSection_charge : ∀ (z : UpperHalfPlane),
      gaugeSection z 0 = 0
  certificate_N46_gaugeTranslation_values : (∀ z, gaugeTranslation.1 z = integerLattice.mkQ (gaugeSection z)) ∧
      (∀ r, boundaryClass gaugeTranslation r = (0,-1))
  certificate_N47_boundaryClass_range : ∀ (r : Collar),
      Set.range (fun f : GlobalTranslations => boundaryClass f r) = {z : ℤ × ℤ | z.1 = 0}
  certificate_N47_gaugeProductHomeomorph_values : ∀ (z : UpperHalfPlane) (x : E 4),
      gaugeProductHomeomorph (z,x) = (z,x+gaugeSection z) ∧
      gaugeProductHomeomorph.symm (z,x) = (z,x-gaugeSection z)
  certificate_N47_gauge_conjugacy : (∀ l : Λ, gaugeProductHomeomorph * translationHomeo l * gaugeProductHomeomorph⁻¹ = translationHomeo l) ∧
      gaugeProductHomeomorph * liftHomeo₁ * gaugeProductHomeomorph⁻¹ =
        translationHomeo ![0,1,-2,0] * liftHomeo₁ ∧
      gaugeProductHomeomorph * liftHomeo₂ * gaugeProductHomeomorph⁻¹ = liftHomeo₂ ∧
      (translationHomeo ![0,1,-2,0] * liftHomeo₁) ^ 3 = translationHomeo v₁ ∧
      (∀ z x, (gaugeProductHomeomorph (z,x)).2 0 = x 0)
  certificate_N47_gaugeOpenHomeomorph_mk : ∀ (z : UpperHalfPlane) (x : E 4),
      gaugeOpenHomeomorph (openCenterMk (z,x)) = openCenterMk (z,x + gaugeSection z)
  certificate_N47_gaugeOpenHomeomorph_base : ∀ (x : OpenCenter),
      baseProjection (gaugeOpenHomeomorph x) = baseProjection x
  certificate_N47_gaugeGluingHomeomorph_values : ∀ (ell : ℤ),
      (∀ x : OpenCenter,
        gaugeGluingHomeomorph ell (toricCuspCap.inclusion ell x) =
          Glue.inl _ _ (gaugeOpenHomeomorph x)) ∧
      (∀ y : ToricCap.Cap,
        gaugeGluingHomeomorph ell (toricCuspCap.capInclusion ell y) = Glue.inr _ _ y)
  certificate_N48_residueShear_apply : ∀ (z : ℤ) (x : Λ),
      residueShear z x = x - (z * γ x) • eδ
  certificate_N48_admissible_vectors : ∀ (x : Λ),
      (A₁.mulVec x = x ∧ γ x = 1 ↔ ∃ r : ℤ, x = v₁+r • eδ) ∧
      (A₂.mulVec x = x ∧ γ x = -1 ↔ ∃ r : ℤ, x = v₂+r • eδ)
  certificate_N48_residueShear_preserves : ∀ (z : ℤ),
      (∀ g x, residueShear z (nativeAction g x) = nativeAction g (residueShear z x)) ∧
      (∀ x, γ x = 0 → residueShear z x = x) ∧
      (∀ x y, dotProduct (residueShear z x) (nativeQLambda.mulVec (residueShear z y)) =
        dotProduct x (nativeQLambda.mulVec y)) ∧
      (∀ r : ℤ, residueShear z (v₁+r • eδ) = v₁+(r-z) • eδ) ∧
      (∀ r : ℤ, residueShear z (v₂+r • eδ) = v₂+(r+z) • eδ)
  certificate_N48_residue_orbit : ∀ (a b : ℤ),
      ((a-(4*a+3*b) : ℤ) : ZMod 3) = 0 ∧
      ((b+(4*a+3*b) : ℤ) : ZMod 4) = 0 ∧
      (∀ z : ℤ, ((z : ZMod 3) = 0 ∧ (z : ZMod 4) = 0) ↔ (12 : ℤ) ∣ z)
  certificate_N49_collar_formula : ∀ (x : E 4) (s : ℝ) (r : Collar),
      (ToricCap.collarTube x s r).1 = ToricCap.torusMk
        ![Complex.exp (2 * Real.pi * (x-cuspPolynomial s) 2 * Complex.I -
            (x-cuspPolynomial s) 1 * ToricCap.logHeight s r),
          Complex.exp (2 * Real.pi * (x-cuspPolynomial s) 3 * Complex.I +
            (x-cuspPolynomial s) 0 * ToricCap.logHeight s r),
          Complex.exp (ToricCap.logHeight s r)]
  certificate_N49_collar_deck_label : ∀ (x : E 4) (l : Λ) (s r : ℝ),
      ToricCap.affineParam (x + realVec l,s,r) =
        ToricCap.twist (-l 1,l 0) (ToricCap.affineParam (x,s,r))
  certificate_N49_retained_fan_rays : ∀ (a b : ℤ),
      ToricCap.ray (a,b,true) = ![![a,b,1],![a+1,b,1],![a,b+1,1]] ∧
      ToricCap.ray (a,b,false) = ![![a+1,b,1],![a,b+1,1],![a+1,b+1,1]]
  certificate_N50_nativeRadialCap_values : nativeRadialCap.collar = ToricCap.collar ∧
      (∀ x, nativeRadialCap.height x = ‖ToricCap.capHeight x‖)
  certificate_N50_puncturedCapHomeomorph_apply : ∀ (z : MappingTorus × Collar),
      (puncturedCapHomeomorph z).1 = ToricCap.collar z
  certificate_N52_overlapComparison_mk : ∀ (s : Λ) (hs : γ s = 1) (x : SplitTorus) (theta : ℝ) (r : Collar),
      overlapComparison s hs (Quotient.mk _ (x,theta),r) =
        (Quotient.mk'' (splitTorusEquiv s hs x,theta),r)
  certificate_N52_open_square : ∀ (s : Λ) (hs : γ s = 1) (a : SplitMappingTorus s hs × Collar),
      nativeSplitOrbitHomeomorph s hs (splitEnd s hs a) = toricCuspCap.cuspEnd (overlapComparison s hs a)
  certificate_N53_cap_square : ∀ (s : Λ) (hs : γ s = 1) (ell : ℤ) (a : SplitMappingTorus s hs × Collar),
      splitCollar s hs ((splitShear s hs ell).symm a) =
        toricCuspCap.shearedCollar ell (overlapComparison s hs a)
  certificate_N53_splitShear_conjugacy : ∀ (s : Λ) (hs : γ s = 1) (ell : ℤ) (a : SplitMappingTorus s hs × Collar),
      overlapComparison s hs (splitShear s hs ell a) =
        ((cuspShearHomeo ell).prodCongr (Homeomorph.refl Collar)) (overlapComparison s hs a)
  certificate_N54_reconstruction_values : ∀ (s : Λ) (hs : γ s = 1) (ell : ℤ),
      (∀ x, reconstructionHomeomorph s hs ell (Glue.inl _ _ x) =
        toricCuspCap.inclusion ell (nativeSplitOrbitHomeomorph s hs x)) ∧
      (∀ x, reconstructionHomeomorph s hs ell (Glue.inr _ _ x) = toricCuspCap.capInclusion ell x) ∧
      (∀ x, toricProjection ell (reconstructionHomeomorph s hs ell x) = reconstructedProjection s hs ell x)
  certificate_N54_reconstruction_unique : ∀ (s : Λ) (hs : γ s = 1) (ell : ℤ)
      (f : Reconstructed s hs ell → ToricClosed ell)
      (hl : ∀ x, f (Glue.inl _ _ x) = toricCuspCap.inclusion ell (nativeSplitOrbitHomeomorph s hs x))
      (hr : ∀ x, f (Glue.inr _ _ x) = toricCuspCap.capInclusion ell x),
      f = reconstructionHomeomorph s hs ell
  certificate_N55_splitEmbeddings : ∀ (s : Λ) (hs : γ s = 1),
      Topology.IsOpenEmbedding (splitEnd s hs) ∧
      Topology.IsOpenEmbedding (splitCollar s hs ∘ (splitShear s hs 0).symm)
  certificate_N55_reconstructed_zero_smooth : ∀ (s : Λ) (hs : γ s = 1),
      letI := reconstructedZeroCharts s hs
      letI : ChartedSpace ModelSpace (ToricClosed 0) := ToricCap.gluedChartedSpace (1/2) le_rfl
      ContMDiff (modelWithCornersSelf ℝ ModelSpace) (modelWithCornersSelf ℝ ModelSpace) ∞
        (reconstructionHomeomorph s hs 0) ∧
      ContMDiff (modelWithCornersSelf ℝ ModelSpace) (modelWithCornersSelf ℝ ModelSpace) ∞
        (reconstructionHomeomorph s hs 0).symm
  certificate_N56_splittingComparison_comp : ∀ (s t u : Λ) (hs : γ s = 1) (ht : γ t = 1) (hu : γ u = 1) (ell : ℤ),
      (splittingComparison s t hs ht ell).trans (splittingComparison t u ht hu ell) =
        splittingComparison s u hs hu ell
  certificate_N56_splittingComparison_identity : ∀ (s : Λ) (hs : γ s = 1) (ell : ℤ),
      splittingComparison s s hs hs ell = Homeomorph.refl _
  certificate_N56_extraction_inverse : ∀ (s : Λ) (hs : γ s = 1) (x : Λ),
      (nativeReconstruction s hs).totalEquiv ((nativeReconstruction s hs).totalEquiv.symm x) = x ∧
      x = (x - γ x • s) + γ x • s
  certificate_N57_native_equal_winding : ∀ (f g : C(ℝ × Collar,nativeData.Fibre))
      (hf : ∀ s r, f (s+1,r) = nativeData.fibreMonodromy (f (s,r)))
      (hg : ∀ s r, g (s+1,r) = nativeData.fibreMonodromy (g (s,r))) (r : Collar)
      (heq : nativeData.defect (nativeData.familySection f hf r) =
        nativeData.defect (nativeData.familySection g hg r)),
      Nonempty (Glue toricCuspCap.cuspEnd (ToricCap.collar ∘ (nativeFamilyTranslation f hf).symm) ≃ₜ
        Glue toricCuspCap.cuspEnd (ToricCap.collar ∘ (nativeFamilyTranslation g hg).symm))
  certificate_N57_native_equal_winding_piece_equations : ∀ (f g : C(ℝ × Collar,nativeData.Fibre))
      (hf : ∀ s r, f (s+1,r) = nativeData.fibreMonodromy (f (s,r)))
      (hg : ∀ s r, g (s+1,r) = nativeData.fibreMonodromy (g (s,r))) (r : Collar)
      (heq : nativeData.defect (nativeData.familySection f hf r) =
        nativeData.defect (nativeData.familySection g hg r)),
      ∃ r₀ r₁ : ℝ, 0 < r₀ ∧ r₀ < r₁ ∧ r₁ < 1 ∧
      ∃ psi : ToricCap.Cap ≃ₜ ToricCap.Cap,
      ∃ H : Glue toricCuspCap.cuspEnd (ToricCap.collar ∘ (nativeFamilyTranslation f hf).symm) ≃ₜ
        Glue toricCuspCap.cuspEnd (ToricCap.collar ∘ (nativeFamilyTranslation g hg).symm),
        (∀ y, ‖ToricCap.capHeight (psi y)‖ = ‖ToricCap.capHeight y‖) ∧
        (∃ eps : ℝ, 0 < eps ∧ ∀ y, ‖ToricCap.capHeight y‖ < eps → psi y = y) ∧
        (∀ x : OpenCenter, x ∉ toricCuspCap.cuspEnd '' {z | (z.2 : ℝ) ≤ r₀} →
          H (Glue.inl _ _ x) = Glue.inl _ _ x) ∧
        (∀ y : ToricCap.Cap, ‖ToricCap.capHeight y‖ < r₁ →
          H (Glue.inr _ _ y) = Glue.inr _ _ (psi y)) ∧
        (∀ a : MappingTorus × Collar,
          r₀ < (a.2 : ℝ) → (a.2 : ℝ) < r₁ →
          psi (ToricCap.collar ((nativeFamilyTranslation f hf).symm a)) =
            ToricCap.collar ((nativeFamilyTranslation g hg).symm a))
  certificate_N58_transverseDisc_chart : ∀ (t : ℂ) (ht : ‖t‖ < 1),
      ∃ y : ToricCap.Tube, y.1 = ToricCap.chart (0,0,true) ![t,1,1] ∧
        transverseDisc ⟨t,ht⟩ = ToricCap.capMk y
  certificate_N58_transverseDisc_continuous : Continuous transverseDisc
  certificate_N58_transverseDisc_height : ∀ (t : {t : ℂ // ‖t‖ < 1}),
      ToricCap.capHeight (transverseDisc t) = t
  certificate_N58_transverseDisc_boundary : ∀ (r : Collar) (theta : ℝ),
      ∃ ht : ‖(r : ℂ) * Complex.exp (2 * Real.pi * theta * Complex.I)‖ < 1,
        transverseDisc ⟨(r : ℂ) * Complex.exp (2 * Real.pi * theta * Complex.I),ht⟩ =
          ToricCap.collar (Quotient.mk'' (toTorus (cuspPolynomial theta),theta),r)
  certificate_N59_meridian_endpoint : ∀ (ell : ℤ) (r : Collar),
      (meridianLift ell r 0).2 = 0 ∧
      (meridianLift ell r 1).2 = paperData.cuspShift + realVec (ell • eγ) ∧
      meridianLift ell r 1 = (meridianRelator ell : Total 4 ≃ₜ Total 4) (meridianLift ell r 0)
  certificate_N59_meridian_disc_boundary : ∀ (ell : ℤ) (r : Collar) (theta : ℝ),
      toricCuspCap.inclusion ell (openCenterMk (meridianLift ell r theta)) =
        toricCuspCap.capInclusion ell
          (ToricCap.collar (Quotient.mk'' (toTorus (cuspPolynomial theta),theta),r))
  certificate_N59_meridian_disc_fills : ∀ (ell : ℤ) (r : Collar),
      ∃ d : C({z : ℂ // ‖z‖ ≤ 1},ToricClosed ell),
        ∀ theta : ℝ, ∀ h : ‖Complex.exp (2 * Real.pi * theta * Complex.I)‖ ≤ 1,
          d ⟨Complex.exp (2 * Real.pi * theta * Complex.I),h⟩ =
            toricCuspCap.inclusion ell (openCenterMk (meridianLift ell r theta))
  certificate_N60_geometric_charge : ∀ (ell : ℤ),
      deckCharacter (meridianRelator ell) = Multiplicative.ofAdd (p ell) ∧
      p ell = 12 * ell - 1 ∧ p ell = 12 * ell - 4 * ℓ₁ - 3 * ℓ₂ ∧
      (R ell).det = -p ell
  certificate_N60_signed_unit_framing : ℓ₁ = 1 ∧ ℓ₂ = -1 ∧ p 0 = -1 ∧
      (∀ ell : ℤ, ((p ell).natAbs = 1 ↔ ell = 0) ∧ (ell = 0 ↔ p ell = -1) ∧ p ell ≠ 1)
  certificate_N61_primitive_flag : deltaLine ≤ K ∧ gammaLine ≤ V0 ∧
      NoZeroSMulDivisors ℤ (Λ ⧸ deltaLine) ∧ NoZeroSMulDivisors ℤ (Λ ⧸ K) ∧
      NoZeroSMulDivisors ℤ (V ⧸ gammaLine) ∧ NoZeroSMulDivisors ℤ (V ⧸ V0)
  certificate_N61_annihilator_flag : ∀ (x : V),
      ((∀ y ∈ deltaLine, dotProduct x y = 0) ↔ x ∈ V0) ∧
      ((∀ y ∈ K, dotProduct x y = 0) ↔ x ∈ gammaLine)
  certificate_N63_intermediate_dual_matrices : LinearMap.toMatrix basisLambda basisLambda (actionLambda a₁ : Module.End ℤ U_Lambda) = !![0,1;-1,-1] ∧
      LinearMap.toMatrix basisLambda basisLambda (actionLambda a₂ : Module.End ℤ U_Lambda) = !![0,-1;1,0] ∧
      LinearMap.toMatrix basisLambda basisLambda (actionLambda a₀ : Module.End ℤ U_Lambda) = !![1,0;1,1]
  certificate_N65_native_primitive_inverse : LinearMap.range n = Submodule.span ℤ {basisV 0} ∧
      NoZeroSMulDivisors ℤ (U_V ⧸ LinearMap.range n) ∧
      IsCompl (LinearMap.range n) ((LinearMap.range n).map g4) ∧
      P = n * g4 ∧ F = g4 * (2 * (n * g4) - 1)
  certificate_N66_nilpotent_values : N_V ![0,0,0,1] = vγ ∧ N_V ![0,0,1,0] = -![0,1,0,0] ∧
      Module.finrank ℤ (LinearMap.range n) = 1 ∧ Module.finrank ℤ K = 3 ∧
      (A₁.mulVec ew) ∉ LinearMap.range N_Lambda ∧
      ¬ Nonempty (_root_.ProjectorExchange.Pair (Module.End ℤ K))
  certificate_N70_full_killed_word_matrix : (cohomologyRep nativeKilledWord : M4) = !![1,0,6,-6;0,1,0,1;0,0,1,0;0,0,0,1] ∧
      cohomologyRep nativeKilledWord ≠ 1 ∧ homologyRep nativeKilledWord ≠ 1
  certificate_N70_full_nonfactorization : (¬ ∃ F : Matrix.SpecialLinearGroup (Fin 2) ℤ →* Matrix.GeneralLinearGroup (Fin 4) ℤ,
        cohomologyRep = F.comp nativeCoordinateRep) ∧
      (¬ ∃ F : Matrix.SpecialLinearGroup (Fin 2) ℤ →* Matrix.GeneralLinearGroup (Fin 4) ℤ,
        homologyRep = F.comp nativeCoordinateRep)
  certificate_N70_full_functorial_obstruction : ∀ (F : Matrix.SpecialLinearGroup (Fin 2) ℤ →* Matrix.GeneralLinearGroup (Fin 4) ℤ)
      (c : Matrix.GeneralLinearGroup (Fin 4) ℤ),
      ¬ ∀ g : Γ, cohomologyRep g = c * F (nativeCoordinateRep g) * c⁻¹
  certificate_N71_retained_carrier : ∀ (ell : ℤ),
      closedCenter.Space ell = ToricClosed ell
  certificate_N71_retained_zero_signed : p 0 = -1
  core_surjective : Function.Surjective nativeCoordinateRep
  core_nonfaithful : ¬ Function.Injective actionV
/-- The native Noether complement export. -/
def nativeNoetherComplement : Export := {
  signedCharacter := γ
  signedCharacter_eq := rfl
  kernelLattice := LinearMap.ker γ
  kernelLattice_eq := rfl
  kernelRepresentation := nativeExtension.R
  kernelRepresentation_eq := rfl
  markedExtension := nativeExtension
  markedExtension_eq := rfl
  markedPresentation := presentation
  markedPresentation_eq := rfl
  extensionCocycle := presentation.eta
  extensionCocycle_eq := rfl
  finiteCharges := presentation.charge
  finiteCharges_eq := rfl
  finiteMarks := presentation.mark
  finiteMarks_eq := rfl
  canonicalPresentation := nativePresentation v₁ γ_v₁
  canonicalPresentation_eq := rfl
  exteriorGenerator := nativeBivector
  exteriorGenerator_eq := rfl
  cohomologyForm := nativeQ0
  cohomologyForm_eq := rfl
  homologyForm := nativeQLambda
  homologyForm_eq := rfl
  affineShift := paperData.cuspShift
  affineShift_eq := rfl
  untwistingPolynomial := cuspPolynomial
  untwistingPolynomial_eq := rfl
  fullWinding := fun ell => nativeData.defect (shearSection ell)
  fullWinding_eq := rfl
  retainedCap := ToricCap.Cap
  retainedCap_eq := rfl
  retainedCollar := ToricCap.collar
  retainedCollar_eq := rfl
  cohomologyCore := U_V
  cohomologyCore_eq := rfl
  homologyCore := U_Lambda
  homologyCore_eq := rfl
  coreProjector := P
  coreProjector_eq := rfl
  coreExchange := F
  coreExchange_eq := rfl
  coreNilpotent := n
  coreNilpotent_eq := rfl
  fullHomologyNilpotent := N_Lambda
  fullHomologyNilpotent_eq := rfl
  fullCohomologyNilpotent := N_V
  fullCohomologyNilpotent_eq := rfl
  modularQuotient := nativeCoordinateRep
  modularQuotient_eq := rfl
  certificate_N29_base_geometry := base_geometry
  certificate_N29_finite_input := finite_input
  certificate_N30_native_inner_end := native_inner_end
  certificate_N31_signed_character_unique := signed_character_unique
  certificate_N31_kernelBasis_values := kernelBasis_values
  certificate_N31_kernel_primitive := kernel_primitive
  certificate_N32_marked_coordinates := marked_coordinates
  certificate_N32_finite_norms := finite_norms
  certificate_N32_cusp_framing_coordinates := cusp_framing_coordinates
  certificate_N34_canonical_view := canonical_view
  certificate_N34_fixed_lattices := fixed_lattices
  certificate_N34_cocycle_infinite_order := cocycle_infinite_order
  certificate_N34_finite_factor_splittings := finite_factor_splittings
  certificate_N35_signed_exterior := signed_exterior
  certificate_N36_form_arithmetic := form_arithmetic
  certificate_N37_splitTorusEquiv_mk := splitTorusEquiv_mk
  certificate_N37_split_open_over_base := split_open_over_base
  certificate_N38_splitFiniteChart_mk := splitFiniteChart_mk
  certificate_N38_splitFiniteChart_embedding := splitFiniteChart_embedding
  certificate_N38_finite_lift_marks := finite_lift_marks
  certificate_N39_actual_deck_torsion_free := actual_deck_torsion_free
  certificate_N39_actual_deck_nonsplit := actual_deck_nonsplit
  certificate_N39_character_values := character_values
  certificate_N40_circleCharge_apply := circleCharge_apply
  certificate_N40_kernelTorusEquiv_mk := kernelTorusEquiv_mk
  certificate_N40_circleQuotient_mk := circleQuotient_mk
  certificate_N40_circle_affine_values := circle_affine_values
  certificate_N42_cusp_shift_values := cusp_shift_values
  certificate_N42_cusp_polynomial_covariance := cusp_polynomial_covariance
  certificate_N42_negative_native_isotopy := negative_native_isotopy
  certificate_N42_no_constant_untwisting := no_constant_untwisting
  certificate_N45_global_action_values := global_action_values
  certificate_N45_cuspRestriction_apply := cuspRestriction_apply
  certificate_N45_boundaryClass_containment := boundaryClass_containment
  certificate_N46_gaugeCocycle_values := gaugeCocycle_values
  certificate_N46_gaugeSection_equivariant := gaugeSection_equivariant
  certificate_N46_gaugeSection_charge := gaugeSection_charge
  certificate_N46_gaugeTranslation_values := gaugeTranslation_values
  certificate_N47_boundaryClass_range := boundaryClass_range
  certificate_N47_gaugeProductHomeomorph_values := gaugeProductHomeomorph_values
  certificate_N47_gauge_conjugacy := gauge_conjugacy
  certificate_N47_gaugeOpenHomeomorph_mk := gaugeOpenHomeomorph_mk
  certificate_N47_gaugeOpenHomeomorph_base := gaugeOpenHomeomorph_base
  certificate_N47_gaugeGluingHomeomorph_values := gaugeGluingHomeomorph_values
  certificate_N48_residueShear_apply := residueShear_apply
  certificate_N48_admissible_vectors := admissible_vectors
  certificate_N48_residueShear_preserves := residueShear_preserves
  certificate_N48_residue_orbit := residue_orbit
  certificate_N49_collar_formula := collar_formula
  certificate_N49_collar_deck_label := collar_deck_label
  certificate_N49_retained_fan_rays := retained_fan_rays
  certificate_N50_nativeRadialCap_values := nativeRadialCap_values
  certificate_N50_puncturedCapHomeomorph_apply := puncturedCapHomeomorph_apply
  certificate_N52_overlapComparison_mk := overlapComparison_mk
  certificate_N52_open_square := open_square
  certificate_N53_cap_square := cap_square
  certificate_N53_splitShear_conjugacy := splitShear_conjugacy
  certificate_N54_reconstruction_values := reconstruction_values
  certificate_N54_reconstruction_unique := reconstruction_unique
  certificate_N55_splitEmbeddings := splitEmbeddings
  certificate_N55_reconstructed_zero_smooth := reconstructed_zero_smooth
  certificate_N56_splittingComparison_comp := splittingComparison_comp
  certificate_N56_splittingComparison_identity := splittingComparison_identity
  certificate_N56_extraction_inverse := extraction_inverse
  certificate_N57_native_equal_winding := native_equal_winding
  certificate_N57_native_equal_winding_piece_equations := native_equal_winding_piece_equations
  certificate_N58_transverseDisc_chart := transverseDisc_chart
  certificate_N58_transverseDisc_continuous := transverseDisc_continuous
  certificate_N58_transverseDisc_height := transverseDisc_height
  certificate_N58_transverseDisc_boundary := transverseDisc_boundary
  certificate_N59_meridian_endpoint := meridian_endpoint
  certificate_N59_meridian_disc_boundary := meridian_disc_boundary
  certificate_N59_meridian_disc_fills := meridian_disc_fills
  certificate_N60_geometric_charge := geometric_charge
  certificate_N60_signed_unit_framing := signed_unit_framing
  certificate_N61_primitive_flag := primitive_flag
  certificate_N61_annihilator_flag := annihilator_flag
  certificate_N63_intermediate_dual_matrices := intermediate_dual_matrices
  certificate_N65_native_primitive_inverse := native_primitive_inverse
  certificate_N66_nilpotent_values := nilpotent_values
  certificate_N70_full_killed_word_matrix := full_killed_word_matrix
  certificate_N70_full_nonfactorization := full_nonfactorization
  certificate_N70_full_functorial_obstruction := full_functorial_obstruction
  certificate_N71_retained_carrier := retained_carrier
  certificate_N71_retained_zero_signed := retained_zero_signed
  core_surjective := nativeCoordinateRep_surjective.1
  core_nonfaithful := native_killed_word.2.2.2
}
/-- The Noether complement export is inhabited. -/
theorem native_noether_complement : Nonempty Export :=
  ⟨nativeNoetherComplement⟩
end
end Center.Native.Algebra.NoetherComplement
