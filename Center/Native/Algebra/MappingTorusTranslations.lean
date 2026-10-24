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

end Center.Native.Algebra.MappingTorusTranslations

end
