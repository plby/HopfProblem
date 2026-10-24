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

end Center.Native.Algebra.MappingTorusTranslations

end
