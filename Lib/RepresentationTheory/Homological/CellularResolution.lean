/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.RepresentationTheory.CyclicIntegralAlgebra
import Lib.AlgebraicTopology.CellularCohomology.Basic
import Mathlib.RepresentationTheory.Coinduced
import Mathlib.RepresentationTheory.Invariants

/-!
# Resolutions and coinduced coefficients

The integer-valued functions on a group `G` carry two actions, `(g · f)(h) = f(g⁻¹h)` and
`(g · f)(h) = f(hg)`, identified by `f ↦ (h ↦ f(h⁻¹))` (`leftFunctions`, `rightFunctions`,
`inversion`).  For a projective resolution `P → ℤ` of the trivial representation, the
`G`-maps `Pₙ → Fun(G, ℤ)` are the additive maps `Pₙ → ℤ` (evaluation at `1`), so the cohomology of
`Hom_G(P, Fun(G, ℤ))` is that of `Hom(P, ℤ)` with `P` regarded as a complex of abelian groups;
since `P` is a projective resolution of `ℤ` over `ℤ` too, it vanishes in positive degrees
(`coinduced_acyclic`, Brown, *Cohomology of Groups*, III.5–III.6).  In degree zero
`Hom_G(P, A)` has cohomology `A^G` (`zeroHomology`).
-/

noncomputable section
universe u v w
open CategoryTheory
attribute [local instance] Classical.propDecidable
open scoped BigOperators Matrix
open CategoryTheory.Limits
attribute [local instance 2000] Rep.hV2

namespace CellularResolution

/-- An additive map is linear for any `ℤ`-module structures. -/
def toLinearZ {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module ℤ M] [Module ℤ N]
    (f : M →+ N) : M →ₗ[ℤ] N where
  toFun := f
  map_add' := f.map_add
  map_smul' c x :=
    (congrArg f (int_smul_eq_zsmul ‹Module ℤ M› c x)).trans
      ((map_zsmul f c x).trans (int_smul_eq_zsmul ‹Module ℤ N› c (f x)).symm)

theorem toLinearZ_apply {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module ℤ M] [Module ℤ N]
    (f : M →+ N) (x : M) : toLinearZ f x = f x :=
  rfl

/-! ### Two actions on functions -/

/-- The representation `(g · f)(h) = f(g⁻¹ h)` on `G → ℤ`. -/
def leftRep (G : Type) [Group G] : Representation ℤ G (G → ℤ) where
  toFun g :=
    { toFun := fun f h => f (g⁻¹ * h)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    apply LinearMap.ext
    intro f
    funext h
    simp
  map_mul' g₁ g₂ := by
    apply LinearMap.ext
    intro f
    funext h
    simp [mul_assoc]

/-- The representation `(g · f)(h) = f(h g)` on `G → ℤ`. -/
def rightRep (G : Type) [Group G] : Representation ℤ G (G → ℤ) where
  toFun g :=
    { toFun := fun f h => f (h * g)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    apply LinearMap.ext
    intro f
    funext h
    simp
  map_mul' g₁ g₂ := by
    apply LinearMap.ext
    intro f
    funext h
    simp [mul_assoc]

/-- Integer functions on `G` with the left translation action. -/
def leftFunctions (G : Type) [Group G] : Rep.{0} ℤ G :=
  Rep.of (leftRep G)

/-- Integer functions on `G` with the right translation action. -/
def rightFunctions (G : Type) [Group G] : Rep.{0} ℤ G :=
  Rep.of (rightRep G)

/-- The underlying functions of `leftFunctions`. -/
def leftCoordinates (G : Type) [Group G] : leftFunctions G ≃ₗ[ℤ] (G → ℤ) :=
  LinearEquiv.refl ℤ (G → ℤ)

/-- The underlying functions of `rightFunctions`. -/
def rightCoordinates (G : Type) [Group G] : rightFunctions G ≃ₗ[ℤ] (G → ℤ) :=
  LinearEquiv.refl ℤ (G → ℤ)

theorem leftAction (G : Type) [Group G] (g h : G) (f : leftFunctions G) :
    leftCoordinates G ((leftFunctions G).ρ g f) h = leftCoordinates G f (g⁻¹*h) :=
  rfl

theorem rightAction (G : Type) [Group G] (g h : G) (f : rightFunctions G) :
    rightCoordinates G ((rightFunctions G).ρ g f) h = rightCoordinates G f (h*g) :=
  rfl

/-- Inversion of the argument, as an equivalence of the two representations. -/
def inversionEquiv (G : Type) [Group G] : (leftRep G).Equiv (rightRep G) :=
  Representation.Equiv.mk
    { toFun := fun f h => f h⁻¹
      invFun := fun f h => f h⁻¹
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun f => funext fun h => by simp
      right_inv := fun f => funext fun h => by simp }
    (fun g => by
      apply LinearMap.ext
      intro f
      funext h
      simp [leftRep, rightRep, mul_inv_rev])

/-- **The two coinduced conventions agree**: `f ↦ (h ↦ f(h⁻¹))`. -/
def inversion (G : Type) [Group G] : leftFunctions G ≅ rightFunctions G :=
  Rep.mkIso (inversionEquiv G)

theorem inversion_apply (G : Type) [Group G] (f : leftFunctions G) (h : G) :
    rightCoordinates G ((inversion G).hom.hom f) h = leftCoordinates G f h⁻¹ :=
  rfl

/-! ### Evaluation at the identity -/

/-- The underlying complex of abelian groups of a resolution. -/
abbrev forgotten (G : Type) [Group G] (P : ProjectiveResolution (Rep.trivial ℤ G ℤ)) : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  ((forget₂ (Rep.{0} ℤ G) (ModuleCat.{0} ℤ)).mapHomologicalComplex _).obj P.complex

section Evaluation

variable {G : Type} [Group G]

/-- The map `x ↦ (h ↦ φ(h⁻¹ x))` of an additive functional, as a `G`-map to `leftFunctions G`. -/
def coinducedMap (M : Rep.{0} ℤ G) (φ : M →ₗ[ℤ] ℤ) : M.ρ.IntertwiningMap (leftFunctions G).ρ :=
  LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    ((leftCoordinates G).symm.toLinearMap.comp (LinearMap.pi fun h => φ.comp (M.ρ h⁻¹)))
    (fun g x => funext fun h => by
      show φ (M.ρ h⁻¹ (M.ρ g x)) = φ (M.ρ (g⁻¹ * h)⁻¹ x)
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_rev, inv_inv])

/-- `G`-maps `M → Fun(G, ℤ)` are additive maps `M → ℤ`, by evaluation at `1`. -/
def evalEquiv (M : Rep.{0} ℤ G) :
    (M ⟶ leftFunctions G) ≃ₗ[ℤ] ((forget₂ (Rep.{0} ℤ G) (ModuleCat.{0} ℤ)).obj M ⟶ ModuleCat.of ℤ ℤ) where
  toFun f := ModuleCat.ofHom ((LinearMap.proj (1 : G)).comp ((leftCoordinates G).toLinearMap.comp
    f.hom.toLinearMap))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun φ := Rep.homEquiv.symm (coinducedMap M φ.hom)
  left_inv f := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    funext h
    show f.hom (M.ρ h⁻¹ x) 1 = f.hom x h
    rw [Rep.hom_comm_apply]
    show f.hom x (h⁻¹⁻¹ * 1) = f.hom x h
    rw [inv_inv, mul_one]
  right_inv φ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    show φ.hom (M.ρ (1 : G)⁻¹ x) = φ.hom x
    rw [inv_one, map_one, Module.End.one_apply]

/-- **Evaluation at the identity**: `Hom_G(P, Fun(G, ℤ)) ≅ Hom(P, ℤ)` as cochain complexes. -/
def evaluationIso (G : Type) [Group G] (P : ProjectiveResolution (Rep.trivial ℤ G ℤ)) :
    P.complex.linearYonedaObj ℤ (leftFunctions G) ≅
      (forgotten G P).linearYonedaObj ℤ (ModuleCat.of ℤ ℤ) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (evalEquiv (P.complex.X n)).toModuleIso)
    (fun i j _ => by
      rw [ChainComplex.linearYonedaObj_d, ChainComplex.linearYonedaObj_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro f
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      rfl)

theorem evaluationIso_apply (G : Type) [Group G] (P : ProjectiveResolution (Rep.trivial ℤ G ℤ)) (n : ℕ) (f : P.complex.X n ⟶ leftFunctions G) (x : P.complex.X n) :
    (show (forgotten G P).X n ⟶ ModuleCat.of ℤ ℤ from (evaluationIso G P).hom.f n f).hom x = leftCoordinates G (f.hom x) 1 :=
  rfl

theorem evaluationIso_inverse (G : Type) [Group G] (P : ProjectiveResolution (Rep.trivial ℤ G ℤ)) (n : ℕ)
    (f : (forgotten G P).X n ⟶ ModuleCat.of ℤ ℤ) (x : P.complex.X n) (h : G) :
    leftCoordinates G (((evaluationIso G P).inv.f n f).hom x) h = f ((P.complex.X n).ρ h⁻¹ x) :=
  rfl

end Evaluation

/-! ### The resolution as a resolution of abelian groups -/

/-- The terms of a projective resolution over `ℤ[G]` are projective `ℤ`-modules. -/
theorem forgotten_projective (G : Type) [Group G] (P : ProjectiveResolution (Rep.trivial ℤ G ℤ)) (n : ℕ) : Module.Projective ℤ (P.complex.X n) := by
  set M := P.complex.X n
  let π : Rep.free ℤ G M ⟶ M := Rep.freeLift ℤ G M id
  have hπ : Epi π := by
    rw [Rep.epi_iff_surjective]
    intro x
    refine ⟨Finsupp.single x (MonoidAlgebra.single 1 1), ?_⟩
    simp only [π]
    rw [Rep.freeLift, Rep.hom_ofHom, Representation.freeLift_single_single, map_one,
      Module.End.one_apply]
    exact MulAction.one_smul (self := M.hV2.toMulAction) x
  let s : M ⟶ Rep.free ℤ G M := Projective.factorThru (𝟙 M) π
  have hs : s ≫ π = 𝟙 M := Projective.factorThru_comp (𝟙 M) π
  exact Module.Projective.of_split (M := M →₀ MonoidAlgebra ℤ G) s.hom.toLinearMap
    π.hom.toLinearMap (by
      apply LinearMap.ext
      intro x
      exact congrArg (fun f : M ⟶ M => f.hom x) hs)

section Kernels

variable (G : Type) [Group G] (P : ProjectiveResolution (Rep.trivial ℤ G ℤ))

/-- The augmentation `P₀ → ℤ` as an additive map. -/
def augmentationScalar (G : Type) [Group G] (P : ProjectiveResolution (Rep.trivial ℤ G ℤ)) : P.complex.X 0 →ₗ[ℤ] ℤ :=
  (P.π.f 0).hom.toLinearMap

theorem augmentationScalar_apply (x : P.complex.X 0) :
    augmentationScalar G P x = (P.π.f 0).hom x :=
  rfl

theorem augmentationScalar_surjective : Function.Surjective (augmentationScalar G P) :=
  (Rep.epi_iff_surjective (P.π.f 0)).mp inferInstance

theorem augmentationScalar_d (y : P.complex.X 1) :
    augmentationScalar G P ((P.complex.d 1 0).hom y) = 0 :=
  congrArg (fun f : P.complex.X 1 ⟶ _ => f.hom y) (P.complex_d_comp_π_f_zero)

theorem augmentationScalar_smul (g : G) (x : P.complex.X 0) :
    augmentationScalar G P ((P.complex.X 0).ρ g x) = augmentationScalar G P x :=
  Rep.hom_comm_apply (P.π.f 0) g x

/-- A point of `P₀` over `1`. -/
def augmentationPoint : P.complex.X 0 :=
  (augmentationScalar_surjective G P 1).choose

theorem augmentationScalar_point : augmentationScalar G P (augmentationPoint G P) = 1 :=
  (augmentationScalar_surjective G P 1).choose_spec

/-- A section `ℤ → P₀` of the augmentation. -/
def augmentationSection (G : Type) [Group G] (P : ProjectiveResolution (Rep.trivial ℤ G ℤ)) : ℤ →ₗ[ℤ] P.complex.X 0 :=
  LinearMap.toSpanSingleton ℤ _ (augmentationPoint G P)

theorem augmentationScalar_section (a : ℤ) :
    augmentationScalar G P (augmentationSection G P a) = a := by
  rw [augmentationSection, LinearMap.toSpanSingleton_apply, LinearMap.map_smul,
    augmentationScalar_point, smul_eq_mul, mul_one]

theorem augmentationSection_rightInverse (G : Type) [Group G] (P : ProjectiveResolution (Rep.trivial ℤ G ℤ)) (a : ℤ) : (P.π.f 0).hom (augmentationSection G P a) = a :=
  augmentationScalar_section G P a

set_option linter.unusedVariables false in
/-- The kernel of the outgoing map of `Pₙ` (the augmentation in degree `0`). -/
def augmentedKernel (G : Type) [Group G] (P : ProjectiveResolution (Rep.trivial ℤ G ℤ)) (n : ℕ) : Submodule ℤ (P.complex.X n) :=
  if hn : n=0 then (P.π.f n).hom.toLinearMap.ker else (P.complex.d n (n-1)).hom.toLinearMap.ker

theorem mem_augmentedKernel_zero (x : P.complex.X 0) :
    x ∈ augmentedKernel G P 0 ↔ augmentationScalar G P x = 0 := by
  simp only [augmentedKernel]
  rfl

theorem mem_augmentedKernel_succ (k : ℕ) (x : P.complex.X (k + 1)) :
    x ∈ augmentedKernel G P (k + 1) ↔ (P.complex.d (k + 1) k).hom x = 0 := by
  simp only [augmentedKernel, dif_neg (Nat.succ_ne_zero k)]
  rfl

theorem d_mem_augmentedKernel (n : ℕ) (y : P.complex.X (n + 1)) :
    (P.complex.d (n + 1) n).hom y ∈ augmentedKernel G P n := by
  cases n with
  | zero =>
    rw [mem_augmentedKernel_zero]
    exact augmentationScalar_d G P y
  | succ k =>
    rw [mem_augmentedKernel_succ]
    exact congrArg (fun f : P.complex.X (k + 2) ⟶ _ => f.hom y) (P.complex.d_comp_d (k + 2) (k + 1) k)

/-- Every element of the kernel is a boundary. -/
theorem exists_d_eq (n : ℕ) (x : P.complex.X n) (hx : x ∈ augmentedKernel G P n) :
    ∃ y : P.complex.X (n + 1), (P.complex.d (n + 1) n).hom y = x := by
  cases n with
  | zero =>
    have hS := ShortComplex.exact_of_g_is_cokernel
      (ShortComplex.mk (P.complex.d 1 0) (P.π.f 0) P.complex_d_comp_π_f_zero)
      P.isColimitCokernelCofork
    have hS' := (hS.map (forget₂ (Rep.{0} ℤ G) (ModuleCat.{0} ℤ)))
    rw [ShortComplex.moduleCat_exact_iff] at hS'
    exact hS' x ((mem_augmentedKernel_zero G P x).mp hx)
  | succ k =>
    have hS' := ((P.exact_succ k).map (forget₂ (Rep.{0} ℤ G) (ModuleCat.{0} ℤ)))
    rw [ShortComplex.moduleCat_exact_iff] at hS'
    exact hS' x ((mem_augmentedKernel_succ G P k x).mp hx)

/-- The outgoing map of `Pₙ₊₁` onto the kernel in degree `n`. -/
def dToKernel (n : ℕ) : P.complex.X (n + 1) →+ augmentedKernel G P n where
  toFun y := ⟨(P.complex.d (n + 1) n).hom y, d_mem_augmentedKernel G P n y⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

theorem dToKernel_val (n : ℕ) (y : P.complex.X (n + 1)) :
    (dToKernel G P n y).1 = (P.complex.d (n + 1) n).hom y :=
  rfl

theorem dToKernel_surjective (n : ℕ) : Function.Surjective (dToKernel G P n) := by
  intro x
  obtain ⟨y, hy⟩ := exists_d_eq G P n x.1 x.2
  exact ⟨y, Subtype.ext hy⟩

/-- A retraction of `P₀` onto the kernel of the augmentation, `x ↦ x - ε(x) x₀`. -/
def retractionZero : P.complex.X 0 →+ augmentedKernel G P 0 where
  toFun x := ⟨x - augmentationSection G P (augmentationScalar G P x), by
    rw [mem_augmentedKernel_zero, map_sub, augmentationScalar_section, sub_self]⟩
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp only [map_add, Submodule.coe_add]; abel)

theorem retractionZero_apply (x : augmentedKernel G P 0) : retractionZero G P x.1 = x := by
  apply Subtype.ext
  show x.1 - augmentationSection G P (augmentationScalar G P x.1) = x.1
  rw [(mem_augmentedKernel_zero G P x.1).mp x.2, map_zero, sub_zero]

/-- Given a section of `Pₖ₊₁ → ker`, a retraction of `Pₖ₊₁` onto the next kernel. -/
def retractionSucc (k : ℕ) (s : augmentedKernel G P k →+ P.complex.X (k + 1))
    (hs : ∀ x, (P.complex.d (k + 1) k).hom (s x) = x.1) :
    P.complex.X (k + 1) →+ augmentedKernel G P (k + 1) where
  toFun x := ⟨x - s (dToKernel G P k x), by
    rw [mem_augmentedKernel_succ, map_sub, hs, dToKernel_val]
    exact sub_self _⟩
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp only [map_add, Submodule.coe_add]; abel)

theorem retractionSucc_apply (k : ℕ) (s : augmentedKernel G P k →+ P.complex.X (k + 1))
    (hs : ∀ x, (P.complex.d (k + 1) k).hom (s x) = x.1) (x : augmentedKernel G P (k + 1)) :
    retractionSucc G P k s hs x.1 = x := by
  apply Subtype.ext
  show x.1 - s (dToKernel G P k x.1) = x.1
  have : dToKernel G P k x.1 = 0 := Subtype.ext ((mem_augmentedKernel_succ G P k x.1).mp x.2)
  rw [this, map_zero, sub_zero]

/-- A section of `Pₙ₊₁ → ker` through projectivity of the kernel. -/
theorem exists_section (n : ℕ) (r : P.complex.X n →+ augmentedKernel G P n)
    (hr : ∀ x : augmentedKernel G P n, r x.1 = x) :
    ∃ s : augmentedKernel G P n →+ P.complex.X (n + 1),
      ∀ x, (P.complex.d (n + 1) n).hom (s x) = x.1 := by
  have := forgotten_projective G P n
  have : Module.Projective ℤ (augmentedKernel G P n) :=
    Module.Projective.of_split (toLinearZ (augmentedKernel G P n).subtype.toAddMonoidHom)
      (toLinearZ r) (LinearMap.ext fun x => hr x)
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (toLinearZ (dToKernel G P n))
    LinearMap.id (dToKernel_surjective G P n)
  exact ⟨s.toAddMonoidHom, fun x => congrArg Subtype.val (LinearMap.congr_fun hs x)⟩

/-- A section of `Pₙ₊₁ → ker` and a retraction of `Pₙ` onto `ker`, by induction on `n`. -/
def sectionData : (n : ℕ) → {sr : (augmentedKernel G P n →+ P.complex.X (n + 1)) ×
    (P.complex.X n →+ augmentedKernel G P n) //
      (∀ x, (P.complex.d (n + 1) n).hom (sr.1 x) = x.1) ∧ ∀ x : augmentedKernel G P n, sr.2 x.1 = x}
  | 0 =>
    ⟨((exists_section G P 0 (retractionZero G P) (retractionZero_apply G P)).choose,
      retractionZero G P),
      (exists_section G P 0 (retractionZero G P) (retractionZero_apply G P)).choose_spec,
      retractionZero_apply G P⟩
  | k + 1 =>
    let r := retractionSucc G P k (sectionData k).1.1 (sectionData k).2.1
    have hr : ∀ x : augmentedKernel G P (k + 1), r x.1 = x :=
      retractionSucc_apply G P k _ (sectionData k).2.1
    ⟨((exists_section G P (k + 1) r hr).choose, r), (exists_section G P (k + 1) r hr).choose_spec, hr⟩

/-- A section of the outgoing map of `Pₙ₊₁` onto the kernel in degree `n`. -/
def kernelSection (G : Type) [Group G] (P : ProjectiveResolution (Rep.trivial ℤ G ℤ)) (n : ℕ) : augmentedKernel G P n →ₗ[ℤ] P.complex.X (n+1) :=
  toLinearZ (sectionData G P n).1.1

theorem kernelSection_rightInverse (G : Type) [Group G] (P : ProjectiveResolution (Rep.trivial ℤ G ℤ)) (n : ℕ) (x : augmentedKernel G P n) :
    (P.complex.d (n+1) n).hom (kernelSection G P n x) = x.val :=
  (sectionData G P n).2.1 x

/-- A retraction of `Pₙ` onto the kernel in degree `n`. -/
def kernelRetraction (n : ℕ) : P.complex.X n →+ augmentedKernel G P n :=
  (sectionData G P n).1.2

theorem kernelRetraction_apply (n : ℕ) (x : augmentedKernel G P n) :
    kernelRetraction G P n x.1 = x :=
  (sectionData G P n).2.2 x

end Kernels

/-! ### Acyclicity of coinduced coefficients -/

/-- The cohomology of `Hom(P, ℤ)` vanishes in positive degrees. -/
theorem forgotten_dual_exactAt (G : Type) [Group G] (P : ProjectiveResolution (Rep.trivial ℤ G ℤ))
    (n : ℕ) : ((forgotten G P).linearYonedaObj ℤ (ModuleCat.of ℤ ℤ)).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro φ hφ
  let φ' : P.complex.X (n + 1) →ₗ[ℤ] ℤ := φ.hom
  have hφ' : ∀ y : P.complex.X (n + 2), φ' ((P.complex.d (n + 2) (n + 1)).hom y) = 0 := fun y =>
    congrArg (fun f : (forgotten G P).X (n + 2) ⟶ ModuleCat.of ℤ ℤ => f.hom y) hφ
  let ψ : P.complex.X n →+ ℤ :=
    φ'.toAddMonoidHom.comp ((kernelSection G P n).toAddMonoidHom.comp (kernelRetraction G P n))
  refine ⟨ModuleCat.ofHom (toLinearZ ψ), ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y'
  let y : P.complex.X (n + 1) := y'
  show φ' (kernelSection G P n (kernelRetraction G P n ((P.complex.d (n + 1) n).hom y))) = φ' y
  have hk : kernelRetraction G P n ((P.complex.d (n + 1) n).hom y) = dToKernel G P n y :=
    kernelRetraction_apply G P n (dToKernel G P n y)
  rw [hk]
  have hz : kernelSection G P n (dToKernel G P n y) - y ∈ augmentedKernel G P (n + 1) := by
    rw [mem_augmentedKernel_succ, map_sub, kernelSection_rightInverse, dToKernel_val]
    exact sub_self _
  obtain ⟨w, hw⟩ := exists_d_eq G P (n + 1) _ hz
  have h := hφ' w
  rw [hw, map_sub, sub_eq_zero] at h
  exact h

/-- **Coinduced coefficients are acyclic**: `Hⁿ(Hom_G(P, Fun(G, ℤ))) = 0` for `n > 0`. -/
theorem coinduced_acyclic (G : Type) [Group G] (P : ProjectiveResolution (Rep.trivial ℤ G ℤ)) (n : ℕ) (hn : 0 < n) :
    Subsingleton ((P.complex.linearYonedaObj ℤ (leftFunctions G)).homology n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h := (forgotten_dual_exactAt G P k).isZero_homology
  have h' := h.of_iso (HomologicalComplex.homologyMapIso (evaluationIso G P) (k + 1))
  exact ModuleCat.isZero_iff_subsingleton.mp h'

/-! ### Degree zero -/

section Zero

variable (G : Type) [Group G] (P : ProjectiveResolution (Rep.trivial ℤ G ℤ))

/-- The additive map `P₀ → A`, `x ↦ ε(x) a`. -/
def augmentationAdd (A : Rep.{0} ℤ G) (a : A.ρ.invariants) : P.complex.X 0 →+ A where
  toFun x := (augmentationScalar G P x) • a.val
  map_zero' := by rw [map_zero, zero_zsmul]
  map_add' x y := by
    rw [map_add]
    exact add_zsmul _ _ _

/-- The `G`-map `P₀ → A`, `x ↦ ε(x) a`, of an invariant `a`. -/
def augmentationHom (G : Type) [Group G] (P : ProjectiveResolution (Rep.trivial ℤ G ℤ)) (A : Rep.{0} ℤ G) (a : A.ρ.invariants) : P.complex.X 0 ⟶ A :=
  Rep.homEquiv.symm (LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (toLinearZ (augmentationAdd G P A a)) (fun g x => by
      show augmentationScalar G P ((P.complex.X 0).ρ g x) • a.val =
        A.ρ g (augmentationScalar G P x • a.val)
      rw [augmentationScalar_smul, map_zsmul, a.2 g]))

theorem augmentationHom_apply (G : Type) [Group G] (P : ProjectiveResolution (Rep.trivial ℤ G ℤ)) (A : Rep.{0} ℤ G) (a : A.ρ.invariants) (x : P.complex.X 0) :
    (augmentationHom G P A a).hom x = (augmentationScalar G P x) • a.val :=
  rfl

theorem augmentationHom_d (A : Rep.{0} ℤ G) (a : A.ρ.invariants) :
    P.complex.d 1 0 ≫ augmentationHom G P A a = 0 := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro y
  show augmentationScalar G P ((P.complex.d 1 0).hom y) • a.val = 0
  rw [augmentationScalar_d, zero_smul]

/-- The value at the point over `1` of a `G`-map killing the boundaries is invariant. -/
theorem value_mem_invariants (A : Rep.{0} ℤ G) (f : P.complex.X 0 ⟶ A)
    (hf : P.complex.d 1 0 ≫ f = 0) : f.hom (augmentationPoint G P) ∈ A.ρ.invariants := by
  intro g
  have hk : (P.complex.X 0).ρ g (augmentationPoint G P) - augmentationPoint G P ∈
      augmentedKernel G P 0 := by
    rw [mem_augmentedKernel_zero, map_sub, augmentationScalar_smul, sub_self]
  obtain ⟨y, hy⟩ := exists_d_eq G P 0 _ hk
  have h0 : f.hom ((P.complex.d 1 0).hom y) = 0 :=
    congrArg (fun φ : P.complex.X 1 ⟶ A => φ.hom y) hf
  rw [hy, map_sub, sub_eq_zero, Rep.hom_comm_apply] at h0
  exact h0

/-- A `G`-map killing the boundaries is determined by its value at the point over `1`. -/
theorem eq_augmentationHom (A : Rep.{0} ℤ G) (f : P.complex.X 0 ⟶ A)
    (hf : P.complex.d 1 0 ≫ f = 0) :
    f = augmentationHom G P A ⟨_, value_mem_invariants G P A f hf⟩ := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  show f.hom x = augmentationScalar G P x • f.hom (augmentationPoint G P)
  have hk : x - augmentationSection G P (augmentationScalar G P x) ∈ augmentedKernel G P 0 := by
    rw [mem_augmentedKernel_zero, map_sub, augmentationScalar_section, sub_self]
  obtain ⟨y, hy⟩ := exists_d_eq G P 0 _ hk
  have h0 : f.hom ((P.complex.d 1 0).hom y) = 0 :=
    congrArg (fun φ : P.complex.X 1 ⟶ A => φ.hom y) hf
  rw [hy, map_sub, sub_eq_zero, augmentationSection, LinearMap.toSpanSingleton_apply] at h0
  rw [h0]
  exact ((f.hom.toLinearMap.map_smul _ _).trans (int_smul_eq_zsmul _ _ _))

theorem mem_ker_d_zero (A : Rep.{0} ℤ G) (x : ((P.complex.linearYonedaObj ℤ A).sc 0).X₂) :
    x ∈ LinearMap.ker ((P.complex.linearYonedaObj ℤ A).sc 0).g.hom ↔
      P.complex.d 1 0 ≫ (show P.complex.X 0 ⟶ A from x) = 0 := by
  rw [LinearMap.mem_ker]
  change ((P.complex.linearYonedaObj ℤ A).d 0 ((ComplexShape.up ℕ).next 0)).hom x = 0 ↔ _
  rw [CochainComplex.next, ChainComplex.linearYonedaObj_d]
  rfl

/-- The cocycles in degree `0` of `Hom_G(P, A)` are the invariants of `A`. -/
def cyclesZeroEquiv (A : Rep.{0} ℤ G) :
    LinearMap.ker ((P.complex.linearYonedaObj ℤ A).sc 0).g.hom ≃ₗ[ℤ] A.ρ.invariants :=
  (show LinearMap.ker ((P.complex.linearYonedaObj ℤ A).sc 0).g.hom ≃+ A.ρ.invariants from
    { toFun := fun f => ⟨(show P.complex.X 0 ⟶ A from f.1).hom (augmentationPoint G P),
        value_mem_invariants G P A _ ((mem_ker_d_zero G P A f.1).mp f.2)⟩
      invFun := fun a => ⟨show ((P.complex.linearYonedaObj ℤ A).sc 0).X₂ from augmentationHom G P A a,
        (mem_ker_d_zero G P A _).mpr (augmentationHom_d G P A a)⟩
      left_inv := fun f => Subtype.ext (eq_augmentationHom G P A _
        ((mem_ker_d_zero G P A f.1).mp f.2)).symm
      right_inv := fun a => by
        apply Subtype.ext
        show augmentationScalar G P (augmentationPoint G P) • a.val = a.val
        rw [augmentationScalar_point, one_smul]
      map_add' := fun _ _ => rfl }).toIntLinearEquiv

/-- **Degree zero**: `H⁰(Hom_G(P, A)) ≅ A^G`. -/
def zeroHomology (G : Type) [Group G] (P : ProjectiveResolution (Rep.trivial ℤ G ℤ)) (A : Rep.{0} ℤ G) :
    (P.complex.linearYonedaObj ℤ A).homology 0 ≃ₗ[ℤ] A.ρ.invariants :=
  ((P.complex.linearYonedaObj ℤ A).isoHomologyπ₀.symm ≪≫
    ((P.complex.linearYonedaObj ℤ A).sc 0).moduleCatCyclesIso).toLinearEquiv.trans
    (cyclesZeroEquiv G P A)

end Zero

/-! ### The Hom double complex and its total complex

For a resolution `P` and a cochain complex `E` of representations, `B^{p,r} = Hom_G(P_p, E^r)` with
`d_h F = F ∘ ∂` and `d_v F = d ∘ F` is a commuting double complex (`doubleComplex`, rows indexed by
`r`), and its total complex `Totⁿ = ⊕_{p+r=n} B^{p,r}` has differential `d_h + (-1)^p d_v`
(`total`, `total_d`). -/

section Double

variable (G : Type) [Group G] (P : ProjectiveResolution (Rep.trivial ℤ G ℤ))
  (E : CochainComplex (Rep.{0} ℤ G) ℕ)

/-- Postcomposition with a map of coefficients, as a map of Hom complexes. -/
def postcompose {A B : Rep.{0} ℤ G} (f : A ⟶ B) :
    P.complex.linearYonedaObj ℤ A ⟶ P.complex.linearYonedaObj ℤ B where
  f n := ModuleCat.ofHom (Linear.rightComp ℤ (P.complex.X n) f)
  comm' i j _ := by
    rw [ChainComplex.linearYonedaObj_d, ChainComplex.linearYonedaObj_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro (g : P.complex.X i ⟶ A)
    exact Category.assoc (P.complex.d j i) g f

/-- **The Hom double complex** `Hom_G(P_p, E^r)`, as a cochain complex (in `r`) of cochain
complexes (in `p`). -/
def doubleComplex (G : Type) [Group G] (P : ProjectiveResolution (Rep.trivial ℤ G ℤ)) (E : CochainComplex (Rep.{0} ℤ G) ℕ) : CochainComplex (CochainComplex (ModuleCat.{0} ℤ) ℕ) ℕ :=
  CochainComplex.of (fun r => P.complex.linearYonedaObj ℤ (E.X r))
    (fun r => postcompose G P (E.d r (r + 1))) (fun r => by
      ext n : 1
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro (g : P.complex.X n ⟶ E.X r)
      show (g ≫ E.d r (r + 1)) ≫ E.d (r + 1) (r + 1 + 1) = (0 : P.complex.X n ⟶ E.X (r + 1 + 1))
      rw [Category.assoc, E.d_comp_d, Limits.comp_zero])

/-- The rows of the double complex are the Hom complexes `Hom_G(P, E^r)`. -/
def doubleRow (G : Type) [Group G] (P : ProjectiveResolution (Rep.trivial ℤ G ℤ)) (E : CochainComplex (Rep.{0} ℤ G) ℕ) (r : ℕ) :
    (doubleComplex G P E).X r ≅ P.complex.linearYonedaObj ℤ (E.X r) :=
  Iso.refl _

/-- The `(p, r)` component of a total cochain of degree `n = p + r`. -/
def componentAux (n p r : ℕ) (h : p + r = n)
    (z : ∀ q : Fin (n + 1), P.complex.X q.val ⟶ E.X (n - q.val)) : P.complex.X p ⟶ E.X r :=
  z ⟨p, by omega⟩ ≫ eqToHom (congrArg E.X (show n - p = r by omega))

theorem componentAux_add (n p r : ℕ) (h : p + r = n)
    (z w : ∀ q : Fin (n + 1), P.complex.X q.val ⟶ E.X (n - q.val)) :
    componentAux G P E n p r h (z + w) = componentAux G P E n p r h z + componentAux G P E n p r h w :=
  Preadditive.add_comp _ _ _ _ _ _

theorem componentAux_smul (n p r : ℕ) (h : p + r = n) (c : ℤ)
    (z : ∀ q : Fin (n + 1), P.complex.X q.val ⟶ E.X (n - q.val)) :
    componentAux G P E n p r h (c • z) = c • componentAux G P E n p r h z :=
  Linear.smul_comp _ _ _ c (z ⟨p, by omega⟩) _

/-- The differential of the total complex, `d_h + (-1)^p d_v`. -/
def totalDiff (n : ℕ) (z : ∀ q : Fin (n + 1), P.complex.X q.val ⟶ E.X (n - q.val)) :
    ∀ q : Fin (n + 2), P.complex.X q.val ⟶ E.X (n + 1 - q.val) := fun q =>
  (if hp : 0 < q.val then P.complex.d q.val (q.val - 1) ≫
      componentAux G P E n (q.val - 1) (n + 1 - q.val) (by omega) z else 0) +
    (-1 : ℤ) ^ q.val • (if hr : 0 < n + 1 - q.val then
      componentAux G P E n q.val (n + 1 - q.val - 1) (by omega) z ≫
        E.d (n + 1 - q.val - 1) (n + 1 - q.val) else 0)

theorem totalDiff_add (n : ℕ) (z w : ∀ q : Fin (n + 1), P.complex.X q.val ⟶ E.X (n - q.val)) :
    totalDiff G P E n (z + w) = totalDiff G P E n z + totalDiff G P E n w := by
  funext q
  simp only [totalDiff, componentAux_add, Pi.add_apply]
  split_ifs <;> simp only [Preadditive.comp_add, Preadditive.add_comp, smul_add, zero_add] <;> abel

theorem totalDiff_smul (n : ℕ) (c : ℤ) (z : ∀ q : Fin (n + 1), P.complex.X q.val ⟶ E.X (n - q.val)) :
    totalDiff G P E n (c • z) = c • totalDiff G P E n z := by
  funext q
  simp only [totalDiff, componentAux_smul, Pi.smul_apply]
  split_ifs <;> simp [Linear.comp_smul, Linear.smul_comp, smul_add, smul_comm c ((-1 : ℤ) ^ q.val)]

/-- The differential of the total complex as a linear map. -/
def totalDiffLinear (n : ℕ) :
    (∀ q : Fin (n + 1), P.complex.X q.val ⟶ E.X (n - q.val)) →ₗ[ℤ]
      (∀ q : Fin (n + 2), P.complex.X q.val ⟶ E.X (n + 1 - q.val)) where
  toFun := totalDiff G P E n
  map_add' := totalDiff_add G P E n
  map_smul' := totalDiff_smul G P E n

theorem componentAux_totalDiff (n p r : ℕ) (h : p + r = n + 1)
    (z : ∀ q : Fin (n + 1), P.complex.X q.val ⟶ E.X (n - q.val)) :
    componentAux G P E (n + 1) p r h (totalDiff G P E n z) =
      (if hp : 0 < p then P.complex.d p (p-1) ≫ componentAux G P E n (p-1) r (by omega) z else 0) +
      (-1 : ℤ)^p • (if hr : 0 < r then componentAux G P E n p (r-1) (by omega) z ≫ E.d (r-1) r
        else 0) := by
  obtain rfl : r = n + 1 - p := by omega
  simp only [componentAux, eqToHom_refl, Category.comp_id]
  rfl

theorem componentAux_zero_eq (n : ℕ) (z : ∀ q : Fin (n + 1), P.complex.X q.val ⟶ E.X (n - q.val))
    (hz : ∀ p r (h : p + r = n), componentAux G P E n p r h z = 0) : z = 0 := by
  funext q
  have := hz q.val (n - q.val) (by omega)
  simpa [componentAux] using this

theorem totalDiff_totalDiff (n : ℕ) (z : ∀ q : Fin (n + 1), P.complex.X q.val ⟶ E.X (n - q.val)) :
    totalDiff G P E (n + 1) (totalDiff G P E n z) = 0 := by
  apply componentAux_zero_eq
  intro p r h
  simp only [componentAux_totalDiff]
  split_ifs <;> simp only [Preadditive.comp_add, Preadditive.add_comp, Linear.comp_smul,
    Linear.smul_comp, Category.assoc, HomologicalComplex.d_comp_d_assoc, HomologicalComplex.d_comp_d,
    Limits.comp_zero, Limits.zero_comp, smul_zero, add_zero, zero_add]
  all_goals first
    | rfl
    | (obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
       simp only [Nat.add_sub_cancel, pow_succ, mul_neg_one, neg_smul, add_neg_cancel]
       try simp)

/-- **The signed total complex** `Totⁿ = ⊕_{p+r=n} Hom_G(P_p, E^r)` with differential
`d_h + (-1)^p d_v`. -/
def total (G : Type) [Group G] (P : ProjectiveResolution (Rep.trivial ℤ G ℤ)) (E : CochainComplex (Rep.{0} ℤ G) ℕ) : CochainComplex (ModuleCat.{0} ℤ) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of ℤ (∀ q : Fin (n + 1), P.complex.X q.val ⟶ E.X (n - q.val)))
    (fun n => ModuleCat.ofHom (totalDiffLinear G P E n)) (fun n => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      exact totalDiff_totalDiff G P E n z)

/-- The coordinates of a total cochain. -/
def totalCoordinates (G : Type) [Group G] (P : ProjectiveResolution (Rep.trivial ℤ G ℤ)) (E : CochainComplex (Rep.{0} ℤ G) ℕ) (n : ℕ) :
    (total G P E).X n ≃ₗ[ℤ] (∀ p : Fin (n+1), P.complex.X p.val ⟶ E.X (n-p.val)) :=
  LinearEquiv.refl ℤ _

/-- The `(p, r)` component of a total cochain. -/
def component (G : Type) [Group G] (P : ProjectiveResolution (Rep.trivial ℤ G ℤ)) (E : CochainComplex (Rep.{0} ℤ G) ℕ) (n p r : ℕ) (h : p+r=n) :
    (total G P E).X n →ₗ[ℤ] (P.complex.X p ⟶ E.X r) where
  toFun z := componentAux G P E n p r h z
  map_add' := componentAux_add G P E n p r h
  map_smul' := componentAux_smul G P E n p r h

theorem component_coordinates (G : Type) [Group G] (P : ProjectiveResolution (Rep.trivial ℤ G ℤ)) (E : CochainComplex (Rep.{0} ℤ G) ℕ) (n p r : ℕ) (h : p+r=n) (z : (total G P E).X n) :
    component G P E n p r h z = cast (by rw [show n-p=r by omega]) (totalCoordinates G P E n z ⟨p,by omega⟩) := by
  obtain rfl : r = n - p := by omega
  show componentAux G P E n p (n - p) h z = _
  simp only [componentAux, eqToHom_refl, Category.comp_id, cast_eq]
  rfl

/-- **The component formula of the total differential**:
`(d z)_{p,r} = d_h z_{p-1,r} + (-1)^p d_v z_{p,r-1}`, absent components being zero. -/
theorem total_d (G : Type) [Group G] (P : ProjectiveResolution (Rep.trivial ℤ G ℤ)) (E : CochainComplex (Rep.{0} ℤ G) ℕ) (n p r : ℕ) (h : p+r=n+1) (z : (total G P E).X n) :
    component G P E (n+1) p r h ((total G P E).d n (n+1) z) =
      (if hp : 0 < p then P.complex.d p (p-1) ≫ component G P E n (p-1) r (by omega) z else 0) +
      (-1 : ℤ)^p • (if hr : 0 < r then component G P E n p (r-1) (by omega) z ≫ E.d (r-1) r else 0) := by
  have hd : (total G P E).d n (n + 1) = ModuleCat.ofHom (totalDiffLinear G P E n) := by
    exact CochainComplex.of_d
      (fun n => ModuleCat.of ℤ (∀ q : Fin (n + 1), P.complex.X q.val ⟶ E.X (n - q.val)))
      (fun n => ModuleCat.ofHom (totalDiffLinear G P E n)) n
  rw [hd]
  exact componentAux_totalDiff G P E n p r h z

end Double

/-! ## The cyclic case -/

section Cyclic

/-- Evaluation at `1` of a map out of the `q`-th term of the periodic resolution. -/
def periodicEval (G : Type) [CommGroup G] [Fintype G] (g : G)
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g) (A : Rep.{0} ℤ G) (q : ℕ) :
    ((CyclicIntegralAlgebra.periodicResolution ℤ g hg).complex.X q ⟶ A) →+ A :=
  ((CyclicIntegralAlgebra.periodicHomIso A g hg).hom.f q).hom.toAddMonoidHom

/-- The `(p, r)` component of a total cochain for the periodic resolution of a finite cyclic group,
evaluated at `1`. -/
def cyclicComponent (G : Type) [CommGroup G] [Fintype G] (g : G)
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g) (E : CochainComplex (Rep.{0} ℤ G) ℕ) (n p r : ℕ) (h : p+r=n) :
    (total G (CyclicIntegralAlgebra.periodicResolution ℤ g hg) E).X n →ₗ[ℤ] E.X r :=
  toLinearZ ((periodicEval G g hg (E.X r) p).comp
    (component G (CyclicIntegralAlgebra.periodicResolution ℤ g hg) E n p r h).toAddMonoidHom)

theorem cyclicComponent_periodic (G : Type) [CommGroup G] [Fintype G] (g : G)
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g) (E : CochainComplex (Rep.{0} ℤ G) ℕ) (n p r : ℕ) (h : p+r=n)
    (z : (total G (CyclicIntegralAlgebra.periodicResolution ℤ g hg) E).X n) :
    cyclicComponent G g hg E n p r h z =
      ((CyclicIntegralAlgebra.periodicHomIso (E.X r) g hg).hom.f p)
        (component G (CyclicIntegralAlgebra.periodicResolution ℤ g hg) E n p r h z) :=
  rfl

/-- Evaluation at `1` turns precomposition with the resolution differential into the periodic
differential. -/
theorem periodicEval_d (G : Type) [CommGroup G] [Fintype G] (g : G)
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g) (A : Rep.{0} ℤ G) (q : ℕ)
    (f : (CyclicIntegralAlgebra.periodicResolution ℤ g hg).complex.X q ⟶ A) :
    periodicEval G g hg A (q + 1)
        ((CyclicIntegralAlgebra.periodicResolution ℤ g hg).complex.d (q + 1) q ≫ f) =
      (if Even q then A.ρ g - 1 else ∑ j ∈ Finset.range (Fintype.card G), A.ρ (g ^ j))
        (periodicEval G g hg A q f) := by
  have hc := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    ((CyclicIntegralAlgebra.periodicHomIso A g hg).hom.comm q (q + 1))) f
  simp only [ModuleCat.hom_comp] at hc
  refine Eq.trans (Eq.trans rfl hc.symm) ?_
  show ((Rep.FiniteCyclicGroup.moduleCatCochainComplex A g).d q (q + 1)).hom
    (periodicEval G g hg A q f) = _
  rw [CyclicIntegralAlgebra.periodic_d]
  split_ifs with he
  · rfl
  · show A.norm.hom.toLinearMap (periodicEval G g hg A q f) = _
    rw [CyclicIntegralAlgebra.norm_generator_powers A g hg]
    simp only [map_pow]

theorem periodicEval_comp (G : Type) [CommGroup G] [Fintype G] (g : G)
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g) {A B : Rep.{0} ℤ G} (q : ℕ)
    (f : (CyclicIntegralAlgebra.periodicResolution ℤ g hg).complex.X q ⟶ A) (e : A ⟶ B) :
    periodicEval G g hg B q (f ≫ e) = e.hom (periodicEval G g hg A q f) :=
  rfl

theorem cyclicTotal_d (G : Type) [CommGroup G] [Fintype G] (g : G)
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g) (E : CochainComplex (Rep.{0} ℤ G) ℕ) (n p r : ℕ) (h : p+r=n+1)
    (z : (total G (CyclicIntegralAlgebra.periodicResolution ℤ g hg) E).X n) :
    cyclicComponent G g hg E (n+1) p r h
      ((total G (CyclicIntegralAlgebra.periodicResolution ℤ g hg) E).d n (n+1) z) =
    (if hp : 0<p then
      (if Even (p-1) then (E.X r).ρ g - 1 else ∑ j ∈ Finset.range (Fintype.card G), (E.X r).ρ (g^j))
        (cyclicComponent G g hg E n (p-1) r (by omega) z) else 0) +
    (-1 : ℤ)^p • (if hr : 0<r then (E.d (r-1) r).hom
      (cyclicComponent G g hg E n p (r-1) (by omega) z) else 0) := by
  change periodicEval G g hg (E.X r) p (component G _ E (n+1) p r h
    ((total G (CyclicIntegralAlgebra.periodicResolution ℤ g hg) E).d n (n+1) z)) = _
  rw [total_d, map_add]
  congr 1
  · rcases p with _ | q
    · simp
    · simp only [Nat.lt_add_one_iff, Nat.zero_le, dif_pos, Nat.add_sub_cancel]
      exact periodicEval_d G g hg (E.X r) q _
  · rw [map_zsmul]
    congr 1
    split_ifs
    · rfl
    · exact map_zero _

end Cyclic

end CellularResolution
