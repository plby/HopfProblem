/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Topology.MappingTorus.Convention
import Lib.Topology.MappingTorus.TranslationCollar
import Lib.Geometry.Manifold.Gluing.OpenEmbedding
import Center.Native.ClosedCenterGluing
import Center.Native.ToricCap.CollarParam

/-!
# Translations of the native cusp mapping torus

The cusp monodromy `M₀` on `ℤ⁴ ⊂ ℝ⁴` (basis `(e_γ, e_u, e_w, e_δ)`) with `(M₀ - 1)(a, b, c, d) =
(0, 0, b, -a)` as lattice datum: its integral coinvariants are `ℤ²` through `[(a, b, c, d)] ↦ (a, b)`.
The affine mapping torus of `x ↦ M₀ x + c₀` is the native mapping torus `MT(g₀)`; the framing shear
`Γ_ℓ` is the translation by the reduced square-zero polynomial of `ℓ e_γ`, of full class `(ℓ, 0)`.
Translations of `MT(g₀)` are classified by their classes, continuously and smoothly; the affine
untwisting of the toric cap collar is the negative polynomial of `c₀`; the forward attachment
`φ₀ ∘ s_ℓ` has class `+(ℓ, 0)`; and translation attachments of equal class give homeomorphic
gluings, smooth ones for a supplied smooth exterior extension.
-/

universe u v w

noncomputable section

open Set Function Topology
open scoped ContDiff Manifold BigOperators

namespace Center.Native.Algebra.MappingTorusTranslations

open MappingTorus.LatticeModel
open MappingTorus.LatticeModel.Data
open _root_.Center.Native

/-! ### The native lattice datum -/

/-- The integer lattice `ℤ⁴ ⊂ ℝ⁴`. -/
def integerLattice : Submodule ℤ (Fin 4 → ℝ) :=
  Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 4)))

theorem mem_integerLattice (x : Fin 4 → ℝ) :
    x ∈ integerLattice ↔ ∃ z : Fin 4 → ℤ, ∀ i, x i = (z i : ℝ) := by
  rw [integerLattice, Module.Basis.mem_span_iff_repr_mem]
  simp only [Pi.basisFun_repr, Set.mem_range, algebraMap_int_eq, eq_intCast]
  constructor
  · intro h
    choose z hz using h
    exact ⟨z, fun i => (hz i).symm⟩
  · rintro ⟨z, hz⟩ i
    exact ⟨z i, (hz i).symm⟩

/-- The cusp monodromy on `ℝ⁴`. -/
def realMonodromy : (Fin 4 → ℝ) ≃L[ℝ] (Fin 4 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => M₀ℝ.mulVec x
      invFun := fun y => ![y 0, y 1, y 2 - y 1, y 0 + y 3]
      map_add' := fun x y => Matrix.mulVec_add _ _ _
      map_smul' := fun c x => Matrix.mulVec_smul _ _ _
      left_inv := fun x => by
        simp only [M₀ℝ_mulVec]
        funext i
        fin_cases i <;> simp
      right_inv := fun y => by
        simp only [M₀ℝ_mulVec]
        funext i
        fin_cases i <;> simp }

theorem realMonodromy_apply (x : Fin 4 → ℝ) : realMonodromy x = M₀ℝ.mulVec x :=
  rfl

/-- The cusp monodromy preserves the integer lattice, in both directions. -/
private theorem realMonodromy_mem {x : Fin 4 → ℝ} (hx : x ∈ integerLattice) :
    realMonodromy x ∈ integerLattice ∧ realMonodromy.symm x ∈ integerLattice := by
  obtain ⟨z, hz⟩ := (mem_integerLattice x).mp hx
  constructor
  · refine (mem_integerLattice _).mpr ⟨![z 0, z 1, z 1 + z 2, -z 0 + z 3], fun i => ?_⟩
    rw [realMonodromy_apply, M₀ℝ_mulVec]
    fin_cases i <;> simp [hz]
  · refine (mem_integerLattice _).mpr ⟨![z 0, z 1, z 2 - z 1, z 0 + z 3], fun i => ?_⟩
    change ![x 0, x 1, x 2 - x 1, x 0 + x 3] i = _
    fin_cases i <;> simp [hz]

/-- The cusp monodromy on `ℤ⁴`. -/
def integralMonodromy : integerLattice ≃ₗ[ℤ] integerLattice where
  toFun x := ⟨realMonodromy x, (realMonodromy_mem x.2).1⟩
  invFun x := ⟨realMonodromy.symm x, (realMonodromy_mem x.2).2⟩
  map_add' x y := Subtype.ext (map_add realMonodromy _ _)
  map_smul' c x := Subtype.ext (by
    change realMonodromy (c • (x : Fin 4 → ℝ)) = c • realMonodromy x
    exact map_zsmul realMonodromy c (x : Fin 4 → ℝ))
  left_inv x := Subtype.ext (realMonodromy.symm_apply_apply _)
  right_inv x := Subtype.ext (realMonodromy.apply_symm_apply _)

theorem integralMonodromy_apply (x : integerLattice) :
    (integralMonodromy x : Fin 4 → ℝ) = realMonodromy x :=
  rfl

/-- The native lattice datum. -/
abbrev nativeData : MappingTorus.LatticeModel.Data (Fin 4 → ℝ) :=
  ⟨integerLattice, realMonodromy, integralMonodromy, integralMonodromy_apply⟩

/-- The integer lattice is discrete. -/
def nativeDiscrete : DiscreteTopology integerLattice :=
  inferInstanceAs (DiscreteTopology (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 4)))))

attribute [instance] nativeDiscrete

/-- The integer lattice is a full lattice. -/
def nativeFull : IsZLattice ℝ integerLattice :=
  inferInstanceAs (IsZLattice ℝ (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 4)))))

attribute [instance] nativeFull

/-- Integer coordinates on the lattice. -/
def latticeCoordinates : (Fin 4 → ℤ) ≃ₗ[ℤ] integerLattice where
  toFun z := ⟨fun i => (z i : ℝ), (mem_integerLattice _).mpr ⟨z, fun _ => rfl⟩⟩
  invFun x := fun i => ⌊(x : Fin 4 → ℝ) i⌋
  map_add' z w := Subtype.ext (by funext i; simp)
  map_smul' c z := Subtype.ext (by funext i; simp)
  left_inv z := by
    funext i
    simp
  right_inv x := by
    apply Subtype.ext
    funext i
    obtain ⟨z, hz⟩ := (mem_integerLattice _).mp x.2
    simp only [hz, Int.floor_intCast]

theorem latticeCoordinates_apply (z : Fin 4 → ℤ) (i : Fin 4) :
    (latticeCoordinates z : Fin 4 → ℝ) i = (z i : ℝ) :=
  rfl

/-- The image `(I - M₀) ℤ⁴` is the set of lattice vectors with vanishing first two
coordinates. -/
theorem image_coordinates (x : integerLattice) :
    x ∈ nativeData.image ↔ (x : Fin 4 → ℝ) 0 = 0 ∧ (x : Fin 4 → ℝ) 1 = 0 := by
  constructor
  · rintro ⟨l, rfl⟩
    change (l : Fin 4 → ℝ) 0 - realMonodromy l 0 = 0 ∧ (l : Fin 4 → ℝ) 1 - realMonodromy l 1 = 0
    rw [realMonodromy_apply, M₀ℝ_mulVec]
    simp
  · rintro ⟨h0, h1⟩
    obtain ⟨z, hz⟩ := (mem_integerLattice _).mp x.2
    refine ⟨latticeCoordinates ![z 3, -z 2, 0, 0], ?_⟩
    apply Subtype.ext
    change (latticeCoordinates ![z 3, -z 2, 0, 0] : Fin 4 → ℝ) -
      realMonodromy (latticeCoordinates ![z 3, -z 2, 0, 0]) = x
    rw [realMonodromy_apply, M₀ℝ_mulVec]
    funext i
    fin_cases i <;> simp [latticeCoordinates_apply, hz, h0, h1] <;>
      simp_all

/-- The first two integer coordinates. -/
private def firstTwo : integerLattice →ₗ[ℤ] ℤ × ℤ :=
  (LinearMap.prod (LinearMap.proj 0) (LinearMap.proj 1)).comp
    latticeCoordinates.symm.toLinearMap

private theorem firstTwo_apply (x : integerLattice) :
    ((firstTwo x).1 : ℝ) = (x : Fin 4 → ℝ) 0 ∧ ((firstTwo x).2 : ℝ) = (x : Fin 4 → ℝ) 1 := by
  obtain ⟨z, rfl⟩ := latticeCoordinates.surjective x
  simp [firstTwo, latticeCoordinates_apply]

private theorem image_eq_ker : nativeData.image = LinearMap.ker firstTwo := by
  ext x
  rw [image_coordinates, LinearMap.mem_ker]
  obtain ⟨h1, h2⟩ := firstTwo_apply x
  constructor
  · rintro ⟨h0, h1'⟩
    rw [h0] at h1
    rw [h1'] at h2
    exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)
  · intro h
    rw [h] at h1 h2
    exact ⟨by simpa using h1.symm, by simpa using h2.symm⟩

private theorem firstTwo_surjective : Function.Surjective firstTwo := by
  rintro ⟨a, b⟩
  refine ⟨latticeCoordinates ![a, b, 0, 0], ?_⟩
  simp [firstTwo]

/-- The native coinvariants are `ℤ²` through the first two coordinates. -/
def coinvariantCoordinates : nativeData.Coinvariants ≃+ (ℤ × ℤ) :=
  ((Submodule.quotEquivOfEq _ _ image_eq_ker).trans
    (firstTwo.quotKerEquivOfSurjective firstTwo_surjective)).toAddEquiv

theorem coinvariantCoordinates_mk (z : Fin 4 → ℤ) :
    coinvariantCoordinates (nativeData.image.mkQ (latticeCoordinates z)) = (z 0, z 1) := by
  change firstTwo (latticeCoordinates z) = _
  simp [firstTwo]

/-! ### The native mapping torus and its framing shear -/

/-- `x ↦ [x]` as an additive map `ℝ⁴ → T⁴`. -/
private def toTorusHom : (Fin 4 → ℝ) →+ Torus 4 where
  toFun := toTorus
  map_zero' := by funext i; simp [toTorus]
  map_add' x y := by funext i; simp [toTorus]

private theorem toTorus_eq_iff (x y : Fin 4 → ℝ) :
    toTorus x = toTorus y ↔ x - y ∈ integerLattice := by
  rw [mem_integerLattice, ← sub_eq_zero, ← toTorus_sub]
  constructor
  · intro h
    have : ∀ i, ∃ z : ℤ, (x - y) i = z := by
      intro i
      have hi := congrFun h i
      obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hi
      exact ⟨n, by rw [← hn]; simp⟩
    choose z hz using this
    exact ⟨z, hz⟩
  · rintro ⟨z, hz⟩
    funext i
    exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨z i, by rw [hz i]; simp⟩

/-- The additive map `ℝ⁴ / ℤ⁴ → T⁴`. -/
private def fibreMap : nativeData.Fibre →+ Torus 4 :=
  (integerLattice.liftQ toTorusHom.toIntLinearMap (fun x hx => by
    rw [LinearMap.mem_ker]
    change toTorus x = 0
    rw [(toTorus_eq_iff x 0).mpr (by rw [sub_zero]; exact hx)]
    exact toTorusHom.map_zero)).toAddMonoidHom

private theorem fibreMap_mk (x : Fin 4 → ℝ) : fibreMap (integerLattice.mkQ x) = toTorus x :=
  rfl

private theorem fibreMap_continuous : Continuous fibreMap := by
  apply (Submodule.isQuotientMap_mkQ integerLattice).continuous_iff.mpr
  change Continuous toTorus
  exact continuous_pi fun i => (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply i)

private theorem fibreMap_bijective : Function.Bijective fibreMap := by
  constructor
  · intro y y' h
    obtain ⟨x, rfl⟩ := integerLattice.mkQ_surjective y
    obtain ⟨x', rfl⟩ := integerLattice.mkQ_surjective y'
    rw [fibreMap_mk, fibreMap_mk, toTorus_eq_iff] at h
    exact (Submodule.Quotient.eq integerLattice).mpr h
  · intro t
    have : ∀ i, ∃ r : ℝ, (r : AddCircle (1 : ℝ)) = t i := fun i => QuotientAddGroup.mk_surjective (t i)
    choose r hr using this
    exact ⟨integerLattice.mkQ r, funext hr⟩

/-- `ℝ⁴ / ℤ⁴` is the native torus `T⁴`. -/
def fibreCoordinates : nativeData.Fibre ≃ₜ+ _root_.Center.Native.Torus 4 :=
  haveI : CompactSpace nativeData.Fibre := nativeData.fibre_topology.2.2
  { toAddEquiv := AddEquiv.ofBijective fibreMap fibreMap_bijective
    continuous_toFun := fibreMap_continuous
    continuous_invFun := (Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective fibreMap fibreMap_bijective) fibreMap_continuous).symm.continuous }

theorem fibreCoordinates_mk (x : Fin 4 → ℝ) :
    fibreCoordinates (integerLattice.mkQ x) = toTorus x :=
  rfl

/-- The torus coordinates intertwine the affine torus map with the affine cusp map. -/
private theorem fibreCoordinates_affine (x : nativeData.Fibre) :
    fibreCoordinates (nativeData.affine paperData.cuspShift x) = cuspMap (fibreCoordinates x) := by
  obtain ⟨x, rfl⟩ := integerLattice.mkQ_surjective x
  rw [affine_apply, fibreMonodromy_mk, ← map_add, fibreCoordinates_mk, fibreCoordinates_mk,
    toTorus_add, cuspMap, intAct_toTorus]
  rfl

private theorem glue_zpow (n : ℤ) (x : nativeData.Fibre) (s : ℝ) :
    (glueHomeo ^ n) (fibreCoordinates x, s) =
      (fibreCoordinates ((nativeData.affine paperData.cuspShift ^ n) x), s + n) := by
  induction n using Int.induction_on generalizing x s with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, zpow_add_one, Homeomorph.mul_apply, Homeomorph.mul_apply, glueHomeo_apply,
      ← fibreCoordinates_affine, ih]
    simp only [Prod.mk.injEq, true_and]
    push_cast
    ring
  | pred n ih =>
    rw [zpow_sub_one, zpow_sub_one, Homeomorph.mul_apply, Homeomorph.mul_apply]
    have h1 : (glueHomeo)⁻¹ (fibreCoordinates x, s) =
        (fibreCoordinates ((nativeData.affine paperData.cuspShift)⁻¹ x), s - 1) := by
      apply glueHomeo.injective
      change glueHomeo (glueHomeo.symm _) = _
      rw [Homeomorph.apply_symm_apply, glueHomeo_apply, ← fibreCoordinates_affine]
      change _ = (fibreCoordinates ((nativeData.affine paperData.cuspShift)
        ((nativeData.affine paperData.cuspShift).symm x)), s - 1 + 1)
      rw [Homeomorph.apply_symm_apply, sub_add_cancel]
    rw [h1, ih]
    simp only [Prod.mk.injEq, true_and]
    push_cast
    ring

private theorem glue_mem (n : ℤ) : glueHomeo ^ n ∈ MonoidHom.range glueAction :=
  ⟨Multiplicative.ofAdd n, by simp [glueAction]⟩

/-- The affine mapping torus of the native datum is the native mapping torus `MT(g₀)`. -/
def nativeHomeomorph :
    nativeData.Total paperData.cuspShift ≃ₜ _root_.Center.Native.MappingTorus where
  toFun := Quotient.lift
    (fun p : nativeData.Fibre × ℝ =>
      (Quotient.mk'' (fibreCoordinates p.1, p.2) : _root_.Center.Native.MappingTorus))
    (by
      rintro ⟨x, s⟩ ⟨y, t⟩ h
      obtain ⟨n, rfl, rfl⟩ := (nativeData.point_eq_point_iff _ x y s t).mp (Quotient.sound h)
      apply Quotient.sound
      refine ⟨⟨glueHomeo ^ (-n), glue_mem (-n)⟩, ?_⟩
      change (glueHomeo ^ (-n)) (fibreCoordinates ((nativeData.affine paperData.cuspShift ^ n) x),
        s + n) = (fibreCoordinates x, s)
      rw [glue_zpow, ← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]
      simp)
  invFun := Quotient.lift
    (fun p : Torus 4 × ℝ => nativeData.point paperData.cuspShift (fibreCoordinates.symm p.1) p.2)
    (by
      rintro ⟨y, t⟩ ⟨y', t'⟩ h
      obtain ⟨⟨g, ⟨m, rfl⟩⟩, hg⟩ := h
      change (glueAction m) (y', t') = (y, t) at hg
      simp only [glueAction, zpowersHom_apply] at hg
      obtain ⟨x', rfl⟩ := fibreCoordinates.surjective y'
      rw [glue_zpow] at hg
      simp only [Prod.mk.injEq] at hg
      obtain ⟨rfl, rfl⟩ := hg
      simp only [ContinuousAddEquiv.symm_apply_apply]
      exact ((nativeData.point_eq_point_iff _ _ _ _ _).mpr ⟨m.toAdd, rfl, rfl⟩).symm)
  left_inv z := by
    obtain ⟨x, s, rfl⟩ := nativeData.point_surjective _ z
    change nativeData.point _ (fibreCoordinates.symm (fibreCoordinates x)) s = _
    rw [ContinuousAddEquiv.symm_apply_apply]
  right_inv z := by
    induction z using Quotient.inductionOn' with
    | h p =>
      change Quotient.mk'' (fibreCoordinates (fibreCoordinates.symm p.1), p.2) = _
      rw [ContinuousAddEquiv.apply_symm_apply]
  continuous_toFun := (continuous_quotient_mk'.comp ((fibreCoordinates.continuous.comp
    continuous_fst).prodMk continuous_snd)).quotient_lift _
  continuous_invFun := ((nativeData.continuous_point _).comp ((fibreCoordinates.symm.continuous.comp
    continuous_fst).prodMk continuous_snd)).quotient_lift _

theorem nativeHomeomorph_mk (x : nativeData.Fibre) (s : ℝ) :
    nativeHomeomorph (nativeData.point paperData.cuspShift x s) =
      Quotient.mk'' (fibreCoordinates x, s) :=
  rfl

/-- The framing shear `a_ℓ` reduced to the torus, as a translation section. -/
def shearSection (l : ℤ) : nativeData.Section :=
  ⟨⟨fun s => integerLattice.mkQ (shearVector l s),
    integerLattice.continuous_mkQ.comp (continuous_shearVector l)⟩, fun s => by
      change integerLattice.mkQ (shearVector l (s + 1)) =
        integerLattice.mkQ (realMonodromy (shearVector l s))
      apply (Submodule.Quotient.eq integerLattice).mpr
      rw [realMonodromy_apply, shearVector_succ]
      exact (mem_integerLattice _).mpr ⟨l • eγ, fun i => rfl⟩⟩

theorem shearSection_apply (l : ℤ) (s : ℝ) :
    (shearSection l).1 s = integerLattice.mkQ (shearVector l s) :=
  rfl

/-- The framing shear vector is the square-zero polynomial of `ℓ e_γ`. -/
theorem shear_polynomial (l : ℤ) (s : ℝ) :
    shearVector l s = polynomial realMonodromy (fun i => ((l • eγ) i : ℝ)) s := by
  have hv : (fun i => ((l • eγ) i : ℝ)) = ![(l : ℝ), 0, 0, 0] := by
    funext i
    fin_cases i <;> simp [eγ]
  rw [hv]
  simp only [polynomial, realMonodromy_apply, M₀ℝ_mulVec]
  funext i
  fin_cases i <;> simp [shearVector] <;> ring

/-- Under the identification with `MT(g₀)` the translation by the shear section is the framing
shear. -/
theorem native_shear_agreement (l : ℤ) (z : nativeData.Total paperData.cuspShift) :
    nativeHomeomorph (nativeData.translation paperData.cuspShift (shearSection l) z) =
      cuspShearHomeo l (nativeHomeomorph z) := by
  obtain ⟨x, s, rfl⟩ := nativeData.point_surjective _ z
  rw [translation_mk, nativeHomeomorph_mk, nativeHomeomorph_mk, cuspShearHomeo_apply,
    cuspShear_mk, shearSection_apply, map_add, fibreCoordinates_mk]
  rfl

/-- The framing shear has full class `(ℓ, 0)`. -/
theorem shear_full_class (l : ℤ) :
    coinvariantCoordinates (nativeData.defect (shearSection l)) = (l, 0) := by
  rw [nativeData.defect_lift (shearSection l) ⟨shearVector l, continuous_shearVector l⟩
    (fun s => rfl) (latticeCoordinates (l • eγ)) (fun s => by
      change shearVector l (s + 1) - realMonodromy (shearVector l s) = _
      rw [realMonodromy_apply, shearVector_succ]
      funext i
      rw [latticeCoordinates_apply]), coinvariantCoordinates_mk]
  simp [eγ]

/-! ### Classification and smooth structure -/

/-- The native translation of `MT(g₀)` by a translation section. -/
def nativeTranslation (f : nativeData.Section) :
    _root_.Center.Native.MappingTorus ≃ₜ _root_.Center.Native.MappingTorus :=
  nativeHomeomorph.symm.trans ((nativeData.translation paperData.cuspShift f).trans nativeHomeomorph)

/-- Two native translation sections have the same class exactly when their difference is isotopic
to zero. -/
theorem native_classification (f g : nativeData.Section) :
    coinvariantCoordinates (nativeData.defect f) = coinvariantCoordinates (nativeData.defect g) ↔
      nativeData.Isotopic (g - f) 0 := by
  rw [coinvariantCoordinates.injective.eq_iff, nativeData.isotopic_iff, ← defectHom_apply,
    ← defectHom_apply, ← defectHom_apply, ← defectHom_apply, map_sub, map_zero, sub_eq_zero,
    eq_comm]

/-- The difference of smooth translation sections is smooth. -/
private theorem sub_smooth (f g : nativeData.Section)
    (hf : ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, Fin 4 → ℝ)) ∞ f.1)
    (hg : ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, Fin 4 → ℝ)) ∞ g.1) :
    ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, Fin 4 → ℝ)) ∞ (g - f).1 := by
  intro s
  obtain ⟨F, hF, hFe⟩ := nativeData.exists_smooth_local_lift (𝓘(ℝ, ℝ)) (hf s)
  obtain ⟨G, hG, hGe⟩ := nativeData.exists_smooth_local_lift (𝓘(ℝ, ℝ)) (hg s)
  apply (((nativeData.lattice_smooth).2.1 _).comp s (hG.sub hF)).congr_of_eventuallyEq
  filter_upwards [hFe, hGe] with t ht ht'
  simp only [Function.comp_apply, map_sub, ht, ht', AddSubgroup.coe_sub, ContinuousMap.sub_apply]

/-- Two smooth native translation sections have the same class exactly when their difference is
smoothly isotopic to zero. -/
theorem native_smooth_classification (f g : nativeData.Section)
    (hf : ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, Fin 4 → ℝ)) ∞ f.1)
    (hg : ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, Fin 4 → ℝ)) ∞ g.1) :
    coinvariantCoordinates (nativeData.defect f) = coinvariantCoordinates (nativeData.defect g) ↔
      nativeData.SmoothIsotopic (g - f) 0 := by
  rw [nativeData.smoothIsotopic_iff (g - f) 0 (sub_smooth f g hf hg) contMDiff_const,
    coinvariantCoordinates.injective.eq_iff, ← defectHom_apply, ← defectHom_apply,
    ← defectHom_apply, ← defectHom_apply, map_sub, map_zero, sub_eq_zero, eq_comm]

attribute [local instance] MappingTorus.LatticeModel.Data.totalChartedSpace

/-- The charts of the native affine mapping torus. -/
@[instance_reducible]
def nativeTotalChartedSpace :
    ChartedSpace ((Fin 4 → ℝ) × ℝ) (nativeData.Total paperData.cuspShift) :=
  nativeData.totalChartedSpace paperData.cuspShift

attribute [instance] nativeTotalChartedSpace

/-- The charts of `MT(g₀)` pushed forward from the native affine mapping torus. -/
@[instance_reducible]
def nativeChartedSpace : ChartedSpace ((Fin 4 → ℝ) × ℝ) _root_.Center.Native.MappingTorus :=
  nativeHomeomorph.chartedSpace

attribute [instance] nativeChartedSpace

/-- The projection `ℝ⁴ × ℝ → MT(g₀)` is a local diffeomorphism, and the identification with the
native affine mapping torus is a diffeomorphism. -/
theorem native_chart_compatibility :
    IsLocalDiffeomorph (𝓘(ℝ, (Fin 4 → ℝ) × ℝ)) (𝓘(ℝ, (Fin 4 → ℝ) × ℝ)) ∞
      (fun p : (Fin 4 → ℝ) × ℝ =>
        (Quotient.mk'' (toTorus p.1, p.2) : _root_.Center.Native.MappingTorus)) ∧
    ContMDiff (𝓘(ℝ, (Fin 4 → ℝ) × ℝ)) (𝓘(ℝ, (Fin 4 → ℝ) × ℝ)) ∞ nativeHomeomorph ∧
    ContMDiff (𝓘(ℝ, (Fin 4 → ℝ) × ℝ)) (𝓘(ℝ, (Fin 4 → ℝ) × ℝ)) ∞ nativeHomeomorph.symm := by
  obtain ⟨hloc, hsymm⟩ :=
    Glue.pushed_homeomorph_smooth (I := 𝓘(ℝ, (Fin 4 → ℝ) × ℝ)) nativeHomeomorph
  refine ⟨fun p => ?_, hloc.contMDiff, hsymm⟩
  have hp := (nativeData.total_smooth paperData.cuspShift).2 p
  exact hp.comp (hg := hloc _)

/-- Native translations by smooth sections are diffeomorphisms. -/
theorem nativeTranslation_smooth (f : nativeData.Section)
    (hf : ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, Fin 4 → ℝ)) ∞ f.1) :
    ContMDiff (𝓘(ℝ, (Fin 4 → ℝ) × ℝ)) (𝓘(ℝ, (Fin 4 → ℝ) × ℝ)) ∞ (nativeTranslation f) ∧
    ContMDiff (𝓘(ℝ, (Fin 4 → ℝ) × ℝ)) (𝓘(ℝ, (Fin 4 → ℝ) × ℝ)) ∞ (nativeTranslation f).symm := by
  obtain ⟨_, h2, h3⟩ := native_chart_compatibility
  obtain ⟨hT, hTs⟩ := nativeData.translation_smooth paperData.cuspShift (𝓘(ℝ, ℝ))
    (fun _ : ℝ => f) (hf.comp contMDiff_snd)
  have hι : ContMDiff (𝓘(ℝ, (Fin 4 → ℝ) × ℝ)) ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, (Fin 4 → ℝ) × ℝ))) ∞
      (fun w : nativeData.Total paperData.cuspShift => ((0 : ℝ), w)) :=
    contMDiff_const.prodMk contMDiff_id
  exact ⟨h2.comp ((hT.comp hι).comp h3), h2.comp ((hTs.comp hι).comp h3)⟩

/-! ### The affine untwisting of the toric cap collar -/

/-- The toric cap isotopy is the negative square-zero polynomial of the cusp shift `c₀`. -/
theorem native_untwisting_polynomial (s : ℝ) :
    _root_.Center.Native.ToricCap.isotopy s = -polynomial realMonodromy paperData.cuspShift s := by
  have hN : realMonodromy paperData.cuspShift - paperData.cuspShift =
      _root_.Center.Native.ToricCap.nilpotent paperData.cuspShift := by
    rw [realMonodromy_apply, _root_.Center.Native.ToricCap.M₀ℝ_mulVec_eq, add_sub_cancel_left]
  rw [_root_.Center.Native.ToricCap.isotopy, polynomial, hN, neg_add, sub_eq_add_neg]

/-- The affine parametrization of the toric cap collar is the parametrization after untwisting by
the polynomial of `c₀`. -/
theorem native_affineParam (x : Fin 4 → ℝ) (s r : ℝ) :
    _root_.Center.Native.ToricCap.affineParam (x, s, r) =
      _root_.Center.Native.ToricCap.param (x - polynomial realMonodromy paperData.cuspShift s, s, r) := by
  rw [_root_.Center.Native.ToricCap.affineParam, native_untwisting_polynomial, sub_eq_add_neg]

/-! ### The forward attachment -/

/-- The cap is attached forward along `φ₀ ∘ s_ℓ`: the collar point `q` of the `ℓ`-th cap is the
cusp-end point of `(Γ_ℓ q₁, q₂)`, and the shear `Γ_ℓ` is the translation of class `+(ℓ, 0)`. -/
theorem forward_attachment (D : CuspCapData) (l : ℤ) (q : _root_.Center.Native.MappingTorus × Collar) :
    D.capInclusion l (D.collar q) = D.inclusion l (D.cuspEnd (cuspShear l q.1, q.2)) ∧
      coinvariantCoordinates (nativeData.defect (shearSection l)) = (l, 0) :=
  ⟨D.capInclusion_collar l q, shear_full_class l⟩

/-! ### Gluings along translation attachments -/

/-- The attachment of the cap to the open center along the cusp end composed with the translation
by a section. -/
def attachment (D : CuspCapData) (f : nativeData.Section) :
    _root_.Center.Native.MappingTorus × Collar → OpenCenter :=
  fun z => D.cuspEnd (nativeTranslation f z.1, z.2)

/-- The gluing of the cap to the open center along a translation attachment. -/
abbrev TranslationGluing (D : CuspCapData) (f : nativeData.Section) :=
  _root_.Glue (attachment D f) D.collar

private theorem continuous_attachment (D : CuspCapData) (f : nativeData.Section) :
    Continuous (attachment D f) :=
  D.cuspEnd_isOpenEmbedding.continuous.comp
    (((nativeTranslation f).continuous.comp continuous_fst).prodMk continuous_snd)

/-- Translation attachments of equal class give homeomorphic gluings, by a homeomorphism which is
the identity on an open subcap lying inside the inner part `r < b` of the collar, provided the
truncated end `r ≤ d` is closed in the open center. -/
theorem native_gluing_comparison (D : CuspCapData) (f g : nativeData.Section)
    (heq : nativeData.defect f = nativeData.defect g)
    (b d : ℝ) (hb : 0 < b) (hbd : b < d) (hd : d < 1)
    (hclosed : IsClosed (D.cuspEnd '' {z | (z.2 : ℝ) ≤ d}))
    (C' : Set D.Cap) (hopen : IsOpen C') (hcover : C' ∪ Set.range D.collar = Set.univ)
    (hinner : ∀ z, D.collar z ∈ C' → (z.2 : ℝ) < b) :
    ∃ H : TranslationGluing D f ≃ₜ TranslationGluing D g,
      ∀ x ∈ C', H (_root_.Glue.inr _ _ x) = _root_.Glue.inr _ _ x := by
  have hT2 : T2Space (nativeData.Total paperData.cuspShift) :=
    (nativeData.total_topology paperData.cuspShift).1
  -- the zero-class difference as a family over the radii
  let F : C(ℝ × Ioo (0 : ℝ) 1, nativeData.Fibre) :=
    ⟨fun p => (g - f).1 p.1, (g - f).1.continuous.comp continuous_fst⟩
  have hF : ∀ s r, F (s + 1, r) = nativeData.fibreMonodromy (F (s, r)) := fun s _ => (g - f).2 s
  have hFz : nativeData.defect (nativeData.familySection F hF ⟨b, hb, lt_trans hbd hd⟩) = 0 := by
    have : nativeData.familySection F hF ⟨b, hb, lt_trans hbd hd⟩ = g - f := rfl
    rw [this, ← defectHom_apply, map_sub, defectHom_apply, defectHom_apply, heq, sub_self]
  let S : Set (nativeData.Total paperData.cuspShift × Ioo (0 : ℝ) 1) := {z | (z.2 : ℝ) ≤ d}
  have hS : IsClosed (id '' S) := by
    rw [Set.image_id]
    exact isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const
  obtain ⟨J, hJ1, hJo, -⟩ := nativeData.joint_end_correction paperData.cuspShift 1 b d hb hbd hd
    id IsOpenEmbedding.id hS F hF hFz
  -- the end in the coordinates of the affine mapping torus
  let e : nativeData.Total paperData.cuspShift × Ioo (0 : ℝ) 1 → OpenCenter :=
    fun w => D.cuspEnd (nativeHomeomorph w.1, w.2)
  have he : IsOpenEmbedding e :=
    D.cuspEnd_isOpenEmbedding.comp (nativeHomeomorph.prodCongr (Homeomorph.refl _)).isOpenEmbedding
  have heS : e '' S = D.cuspEnd '' {z | (z.2 : ℝ) ≤ d} := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(nativeHomeomorph w.1, w.2), hw, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨(nativeHomeomorph.symm z.1, z.2), hz, ?_⟩
      simp only [e, Homeomorph.apply_symm_apply]
  have hJs : ∀ w, w ∉ S → J.maps 1 w = w := fun w hw =>
    hJo 1 w (by rw [Set.image_id]; exact hw)
  let K : OpenCenter ≃ₜ OpenCenter :=
    Collar.extendHomeomorph e he S (heS ▸ hclosed) (J.maps 1) hJs
  have hK : ∀ w, K (e w) = e (J.maps 1 w) := fun w =>
    Collar.extendMap_apply e he (J.maps 1) w
  have hagree : ∀ z, D.collar z ∈ C' → attachment D g z = K (attachment D f z) := by
    rintro ⟨m, r⟩ hz
    have hr : (r : ℝ) ≤ b := (hinner _ hz).le
    obtain ⟨x, s, hxs⟩ := nativeData.point_surjective paperData.cuspShift (nativeHomeomorph.symm m)
    have hm : m = nativeHomeomorph (nativeData.point paperData.cuspShift x s) := by
      rw [hxs, Homeomorph.apply_symm_apply]
    have hatt : ∀ h : nativeData.Section, attachment D h (m, r) =
        e (nativeData.point paperData.cuspShift (x + h.1 s) s, r) := by
      intro h
      simp only [attachment, e, nativeTranslation, Homeomorph.trans_apply, hm,
        Homeomorph.symm_apply_apply, translation_mk]
    rw [hatt f, hatt g, hK]
    have := hJ1 (x + f.1 s) s r hr
    simp only [id] at this
    rw [this]
    congr 3
    change x + g.1 s = x + f.1 s + (g.1 s - f.1 s)
    abel
  exact ⟨Glue.compareAlong (attachment D f) (attachment D g) (continuous_attachment D f)
    (continuous_attachment D g) D.collar D.collar_isOpenEmbedding C' hopen hcover K hagree,
    fun x hx => Glue.compareAlong_inr _ _ _ _ _ _ _ _ _ _ _ hx⟩

/-- Translation attachments which are local diffeomorphisms and agree up to a diffeomorphism `K`
of the open center over an open subcap give diffeomorphic gluings, by `K` on the open center and
the identity on the subcap. -/
theorem native_smooth_gluing_of_extension (D : CuspCapData) (f g : nativeData.Section)
    (heq : nativeData.defect f = nativeData.defect g)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [ChartedSpace H OpenCenter] [ChartedSpace H D.Cap]
    [ChartedSpace H (_root_.Center.Native.MappingTorus × _root_.Center.Native.Collar)]
    (hcf : IsLocalDiffeomorph I I ∞ D.collar)
    (haf : IsLocalDiffeomorph I I ∞ (attachment D f))
    (hag : IsLocalDiffeomorph I I ∞ (attachment D g))
    (C' : Set D.Cap) (hopen : IsOpen C') (hcover : C' ∪ Set.range D.collar = Set.univ)
    (K : OpenCenter ≃ₜ OpenCenter) (hK : ContMDiff I I ∞ K) (hKi : ContMDiff I I ∞ K.symm)
    (hagree : ∀ z, D.collar z ∈ C' → attachment D g z = K (attachment D f z))
    (Sf : Glue.SmoothCharts I (attachment D f) D.collar)
    (Sg : Glue.SmoothCharts I (attachment D g) D.collar) :
    letI := Sf.charts
    letI := Sg.charts
    ∃ F : TranslationGluing D f ≃ₜ TranslationGluing D g,
      ContMDiff I I ∞ F ∧ ContMDiff I I ∞ F.symm ∧
      (∀ x ∈ C', F (_root_.Glue.inr _ _ x) = _root_.Glue.inr _ _ x) ∧
      (∀ x : OpenCenter, F (_root_.Glue.inl _ _ x) = _root_.Glue.inl _ _ (K x)) := by
  letI := Sf.charts
  letI := Sg.charts
  have hagree' : ∀ z, D.collar z ∈ C' → attachment D f z = K.symm (attachment D g z) :=
    fun z hz => by rw [hagree z hz, Homeomorph.symm_apply_apply]
  refine ⟨Glue.compareAlong (attachment D f) (attachment D g) (continuous_attachment D f)
    (continuous_attachment D g) D.collar D.collar_isOpenEmbedding C' hopen hcover K hagree,
    ?_, ?_, fun x hx => Glue.compareAlong_inr _ _ _ _ _ _ _ _ _ _ _ hx, fun x => rfl⟩
  · exact Glue.smooth_of_piecewise I (attachment D f) D.collar Sf.left Sf.right _
      (Sg.left.contMDiff.comp hK)
      (Glue.contMDiff_capMap I _ _ haf.contMDiff D.collar D.collar_isOpenEmbedding hcf K hK C'
        hopen hcover hagree Sg.left Sg.right)
  · exact Glue.smooth_of_piecewise I (attachment D g) D.collar Sg.left Sg.right _
      (Sf.left.contMDiff.comp hKi)
      (Glue.contMDiff_capMap I _ _ hag.contMDiff D.collar D.collar_isOpenEmbedding hcf K.symm
        hKi C' hopen hcover hagree' Sf.left Sf.right)

end Center.Native.Algebra.MappingTorusTranslations

end
