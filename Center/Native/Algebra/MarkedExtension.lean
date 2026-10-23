/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.GroupTheory.AffineLatticeExtension.Basic
import Center.Native.FinitePointLattices
import Center.Native.TriangleGroup
import Center.Native.OpenCenter

/-!
# The native homology lattice as a marked extension

The homology representation of `Γ = ℤ/3 * ℤ/4` on `Λ = ℤ⁴` with the primitive invariant character
`γ` and the marks `v₁, v₂` is a marked extension of `ℤ` by `ker γ` (`nativeExtension`), and
`(m, A, v) = ((3, 4), (A₁, A₂), (v₁, v₂))` is finite affine data (`nativeAffineData`). Its
realification is the coordinate space `E 4` (`nativeRealEquiv`). Splitting along `γ̃` gives the
cocycle `η(a₁) = (0, 6, -6, -2)`, `η(a₂) = (0, 0, -6, 3)`; splitting along `v₁` normalizes the
first mark and the first cocycle value to zero (`native_normalized_view`).
-/

noncomputable section

open scoped TensorProduct

open CategoryTheory

namespace Center.Native.Algebra

open MarkedLatticeExtension

universe u v w

/-- The homology monodromy as integral automorphisms of `Λ`. -/
def nativeAction : Center.Native.Γ →* MarkedLatticeExtension.Aut Center.Native.Λ :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv ℤ Center.Native.Λ).toMonoidHom.comp
    ((Matrix.GeneralLinearGroup.toLin).toMonoidHom.comp Center.Native.homologyRep)

theorem nativeAction_apply (g : Center.Native.Γ) (x : Center.Native.Λ) :
    nativeAction g x = (Center.Native.homologyRep g : Center.Native.M4).mulVec x := by
  simp [nativeAction, Matrix.GeneralLinearGroup.toLin, Matrix.toLin'_apply]

theorem γ_nativeAction (g : Center.Native.Γ) (x : Center.Native.Λ) :
    Center.Native.γ (nativeAction g x) = Center.Native.γ x := by
  rw [nativeAction_apply, Center.Native.γ_homologyRep]

/-- The restriction of the homology monodromy to `ker γ`. -/
def nativeKernelAction : Center.Native.Γ →* MarkedLatticeExtension.Aut (LinearMap.ker Center.Native.γ) where
  toFun g :=
    { toFun := fun k => ⟨nativeAction g k, by
        rw [LinearMap.mem_ker, γ_nativeAction]; exact k.2⟩
      invFun := fun k => ⟨(nativeAction g).symm k, by
        rw [LinearMap.mem_ker, ← γ_nativeAction g, LinearEquiv.apply_symm_apply]; exact k.2⟩
      map_add' := fun a b => Subtype.ext (map_add (nativeAction g) (a : Center.Native.Λ) b)
      map_smul' := fun n a => Subtype.ext (map_zsmul (nativeAction g) n (a : Center.Native.Λ))
      left_inv := fun k => by ext; simp
      right_inv := fun k => by ext; simp }
  map_one' := by ext; simp
  map_mul' := fun g g' => by ext; simp

/-- The native marked extension `0 → ker γ → Λ → ℤ → 0` with marks `v₁, v₂`. -/
def nativeExtension : MarkedExtension Center.Native.Γ (LinearMap.ker Center.Native.γ)
    Center.Native.Λ (Fin 2) where
  inl := (LinearMap.ker Center.Native.γ).subtype.toAddMonoidHom
  rightHom := Center.Native.γ.toAddMonoidHom
  inl_injective := Subtype.val_injective
  range_inl_eq_ker_rightHom := by
    ext x
    constructor
    · rintro ⟨k, rfl⟩
      exact k.2
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  rightHom_surjective n := ⟨n • Center.Native.eγ, by
    change Center.Native.γ (n • Center.Native.eγ) = n
    rw [map_zsmul, Center.Native.γ_eγ, smul_eq_mul, mul_one]⟩
  R := nativeKernelAction
  A := nativeAction
  inl_equivariant _ _ := rfl
  charge_invariant g x := γ_nativeAction g x
  mark := ![Center.Native.v₁,Center.Native.v₂]

/-- The native finite affine data `((3, 4), (A₁, A₂), (v₁, v₂))`. -/
def nativeAffineData : FiniteAffineData Center.Native.Λ where
  order := ![3,4]
  order_ge_two i := by fin_cases i <;> decide
  linear := ![nativeAction Center.Native.a₁,nativeAction Center.Native.a₂]
  power i := by
    fin_cases i
    · change nativeAction Center.Native.a₁ ^ 3 = 1
      rw [← map_pow, Center.Native.a₁_pow_three, map_one]
    · change nativeAction Center.Native.a₂ ^ 4 = 1
      rw [← map_pow, Center.Native.a₂_pow_four, map_one]
  vector := ![Center.Native.v₁,Center.Native.v₂]
  fixed i := by
    fin_cases i
    · change nativeAction Center.Native.a₁ Center.Native.v₁ = Center.Native.v₁
      rw [nativeAction_apply, Center.Native.homologyRep_a₁, Center.Native.A₁gl_val,
        Center.Native.A₁_mulVec_v₁]
    · change nativeAction Center.Native.a₂ Center.Native.v₂ = Center.Native.v₂
      rw [nativeAction_apply, Center.Native.homologyRep_a₂, Center.Native.A₂gl_val,
        Center.Native.A₂_mulVec_v₂]

/-- The realification `ℝ ⊗ Λ ≃ E 4`. -/
def nativeRealEquiv : RealSpace Center.Native.Λ ≃ₗ[ℝ] Center.Native.E 4 :=
  TensorProduct.piScalarRight ℤ ℝ ℝ (Fin 4)

theorem nativeRealEquiv_tmul (r : ℝ) (x : Center.Native.Λ) :
    nativeRealEquiv (r ⊗ₜ[ℤ] x) = r • Center.Native.realVec x := by
  funext j
  simp [nativeRealEquiv, Center.Native.realVec, zsmul_eq_mul, mul_comm]

/-- The realification as a homeomorphism. -/
def nativeRealHomeomorph : RealSpace Center.Native.Λ ≃ₜ Center.Native.E 4 :=
  haveI : IsModuleTopology ℝ (RealSpace Center.Native.Λ) := ⟨rfl⟩
  haveI : ContinuousAdd (RealSpace Center.Native.Λ) :=
    IsModuleTopology.toContinuousAdd ℝ (RealSpace Center.Native.Λ)
  { toEquiv := nativeRealEquiv.toEquiv
    continuous_toFun := IsModuleTopology.continuous_of_linearMap nativeRealEquiv.toLinearMap
    continuous_invFun :=
      IsModuleTopology.continuous_of_linearMap nativeRealEquiv.symm.toLinearMap }

theorem latticeAction_native :
    latticeAction nativeAffineData =
      nativeAction.comp (binaryCyclicEquiv 3 4).toMonoidHom := by
  apply Monoid.CoprodI.ext_hom
  rw [Fin.forall_fin_two]
  constructor
  · haveI : NeZero (nativeAffineData.order 0) := ⟨by decide⟩
    apply cyclic_hom_ext
    change latticeAction nativeAffineData (cyclicGenerator nativeAffineData.order 0) =
      nativeAction (binaryCyclicEquiv 3 4 (cyclicGenerator ![3,4] 0))
    rw [latticeAction_generator, (binaryCyclicEquiv_generators 3 4).1]
    rfl
  · haveI : NeZero (nativeAffineData.order 1) := ⟨by decide⟩
    apply cyclic_hom_ext
    change latticeAction nativeAffineData (cyclicGenerator nativeAffineData.order 1) =
      nativeAction (binaryCyclicEquiv 3 4 (cyclicGenerator ![3,4] 1))
    rw [latticeAction_generator, (binaryCyclicEquiv_generators 3 4).2]
    rfl

theorem native_input_comparisons :
    Function.Surjective Center.Native.γ ∧
    Center.Native.γ Center.Native.v₁ = 1 ∧ Center.Native.γ Center.Native.v₂ = -1 ∧
    (∀ g x, Center.Native.γ (nativeAction g x) = Center.Native.γ x) ∧
    (∀ x : RealSpace Center.Native.Λ, nativeRealHomeomorph x = nativeRealEquiv x) ∧
    (∀ g x, nativeRealEquiv (realAction nativeAffineData g x) =
      (Center.Native.realMat (Center.Native.homologyRep (binaryCyclicEquiv 3 4 g))).mulVec (nativeRealEquiv x)) ∧
    (∀ g k, ((nativeExtension.R g k : LinearMap.ker Center.Native.γ) : Center.Native.Λ) = nativeAction g k) := by
  refine ⟨fun n => ⟨n • Center.Native.eγ, by rw [map_zsmul, Center.Native.γ_eγ, smul_eq_mul,
    mul_one]⟩, Center.Native.γ_v₁, Center.Native.γ_v₂, γ_nativeAction, fun _ => rfl,
    fun g x => ?_, fun _ _ => rfl⟩
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r k =>
    rw [realAction, realEquiv_apply_tmul, nativeRealEquiv_tmul, nativeRealEquiv_tmul,
      Matrix.mulVec_smul, Center.Native.realMat_mulVec_realVec, latticeAction_native]
    rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, Matrix.mulVec_add]

theorem native_kernel_coordinates (i : Fin 2) (k : LinearMap.ker Center.Native.γ) :
    Center.Native.FinitePoint.Lattice.kernelCoordinates (nativeExtension.R (![Center.Native.a₁,Center.Native.a₂] i) k) =
      (Center.Native.FinitePoint.Lattice.kernelMatrix i).mulVec
        (Center.Native.FinitePoint.Lattice.kernelCoordinates k) := by
  have hk0 : (k : Center.Native.Λ) 0 = 0 := k.2
  have hk : (k : Center.Native.Λ) = ![0, (k : Center.Native.Λ) 1, (k : Center.Native.Λ) 2,
      (k : Center.Native.Λ) 3] := by
    funext j
    fin_cases j <;> simp [hk0]
  have hR : ((nativeExtension.R (![Center.Native.a₁,Center.Native.a₂] i) k :
      LinearMap.ker Center.Native.γ) : Center.Native.Λ) =
      (Center.Native.FinitePoint.matrix i).mulVec (k : Center.Native.Λ) := by
    change nativeAction _ _ = _
    rw [nativeAction_apply]
    fin_cases i
    · simp [Center.Native.FinitePoint.matrix]
    · simp [Center.Native.FinitePoint.matrix]
  set x : Fin 3 → ℤ := ![(k : Center.Native.Λ) 1, (k : Center.Native.Λ) 2, (k : Center.Native.Λ) 3]
  have h : (Center.Native.FinitePoint.matrix i).mulVec
      ![0, (k : Center.Native.Λ) 1, (k : Center.Native.Λ) 2, (k : Center.Native.Λ) 3] =
      ![0, (Center.Native.FinitePoint.Lattice.kernelMatrix i).mulVec x 0,
        (Center.Native.FinitePoint.Lattice.kernelMatrix i).mulVec x 1,
        (Center.Native.FinitePoint.Lattice.kernelMatrix i).mulVec x 2] :=
    Center.Native.FinitePoint.Lattice.kernelMatrix_restriction i x
  rw [Center.Native.FinitePoint.Lattice.kernelCoordinates_apply,
    Center.Native.FinitePoint.Lattice.kernelCoordinates_apply, hR, hk, h]
  funext j
  fin_cases j <;> rfl

theorem nativeExtension_data :
    nativeExtension.inl = (LinearMap.ker Center.Native.γ).subtype.toAddMonoidHom ∧
    nativeExtension.rightHom = Center.Native.γ.toAddMonoidHom ∧
    nativeExtension.A = nativeAction ∧ nativeExtension.mark = ![Center.Native.v₁,Center.Native.v₂] :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem nativeAffineData_values :
    nativeAffineData.order = ![3,4] ∧
    nativeAffineData.linear = ![nativeAction Center.Native.a₁,nativeAction Center.Native.a₂] ∧
    nativeAffineData.vector = ![Center.Native.v₁,Center.Native.v₂] :=
  ⟨rfl, rfl, rfl⟩

end Center.Native.Algebra

open scoped TensorProduct

open CategoryTheory

namespace Center.Native.Algebra

open MarkedLatticeExtension

universe u v w

/-- The presentation of the native extension in the splitting along `s`. -/
def nativePresentation (s : Center.Native.Λ) (hs : Center.Native.γ s = 1) :
    Presentation Center.Native.Γ (LinearMap.ker Center.Native.γ) (Fin 2) :=
  extract nativeExtension s hs

/-- The native extension recovered from its presentation. -/
def nativeReconstruction (s : Center.Native.Λ) (hs : Center.Native.γ s = 1) :
    MarkedIso (reconstruct (nativePresentation s hs)) nativeExtension := reconstructionIso nativeExtension s hs

theorem native_reconstruction_equations (s : Center.Native.Λ) (hs : Center.Native.γ s = 1) :
    (∀ k n, (nativeReconstruction s hs).totalEquiv (k,n) = (k : Center.Native.Λ) + n • s) ∧
    (∀ g x, (nativeReconstruction s hs).totalEquiv ((reconstruct (nativePresentation s hs)).A g x) =
      nativeAction g ((nativeReconstruction s hs).totalEquiv x)) ∧
    (∀ x, Center.Native.γ ((nativeReconstruction s hs).totalEquiv x) = x.2) ∧
    (∀ k, (nativeReconstruction s hs).totalEquiv (k,0) = k) ∧
    (∀ i, (nativeReconstruction s hs).totalEquiv ((nativePresentation s hs).mark i,
      (nativePresentation s hs).charge i) = nativeExtension.mark i) :=
  ⟨fun _ _ => rfl, fun g x => (nativeReconstruction s hs).action_comm g x,
    fun x => (nativeReconstruction s hs).charge_comm x,
    fun k => by
      change (k : Center.Native.Λ) + (0 : ℤ) • s = k
      rw [zero_smul, add_zero],
    fun i => (nativeReconstruction s hs).mark_comm i⟩

theorem extract_congr {G K L I : Type u} [Group G] [AddCommGroup K] [AddCommGroup L]
    (E : MarkedExtension G K L I) {s s' : L} (h : s = s') (hs : E.rightHom s = 1)
    (hs' : E.rightHom s' = 1) : extract E s hs = extract E s' hs' := by
  subst h
  rfl

theorem native_normalized_view :
    let P := nativePresentation Center.Native.eγ Center.Native.γ_eγ
    let Pstar := nativePresentation Center.Native.v₁ Center.Native.γ_v₁
    Pstar = gauge P (P.mark 0) ∧ Pstar.mark 0 = 0 ∧ Pstar.eta Center.Native.a₁ = 0 ∧
    ((P.eta Center.Native.a₁ : LinearMap.ker Center.Native.γ) : Center.Native.Λ) = ![0,6,-6,-2] ∧
    ((P.eta Center.Native.a₂ : LinearMap.ker Center.Native.γ) : Center.Native.Λ) = ![0,0,-6,3] := by
  intro P Pstar
  have eP := extract_equations nativeExtension Center.Native.eγ Center.Native.γ_eγ
  have eS := extract_equations nativeExtension Center.Native.v₁ Center.Native.γ_v₁
  have hmark : ((P.mark 0 : LinearMap.ker Center.Native.γ) : Center.Native.Λ) =
      Center.Native.v₁ - Center.Native.eγ := by
    have := eP.2.1 0
    change ((P.mark 0 : LinearMap.ker Center.Native.γ) : Center.Native.Λ) =
      Center.Native.v₁ - Center.Native.γ Center.Native.v₁ • Center.Native.eγ at this
    rw [this, Center.Native.γ_v₁, one_smul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨hs', h1, -⟩ := splitting_change nativeExtension Center.Native.eγ Center.Native.γ_eγ
      (P.mark 0)
    refine (extract_congr nativeExtension ?_ Center.Native.γ_v₁ hs').trans h1
    change Center.Native.v₁ = Center.Native.eγ + ((P.mark 0 : LinearMap.ker Center.Native.γ) :
      Center.Native.Λ)
    rw [hmark]
    abel
  · apply Subtype.ext
    have := eS.2.1 0
    change ((Pstar.mark 0 : LinearMap.ker Center.Native.γ) : Center.Native.Λ) =
      Center.Native.v₁ - Center.Native.γ Center.Native.v₁ • Center.Native.v₁ at this
    rw [this, Center.Native.γ_v₁, one_smul, sub_self]
    rfl
  · apply Subtype.ext
    have := eS.1 Center.Native.a₁
    change ((Pstar.eta Center.Native.a₁ : LinearMap.ker Center.Native.γ) : Center.Native.Λ) =
      nativeAction Center.Native.a₁ Center.Native.v₁ - Center.Native.v₁ at this
    rw [this, nativeAction_apply, Center.Native.homologyRep_a₁, Center.Native.A₁gl_val,
      Center.Native.A₁_mulVec_v₁, sub_self]
    rfl
  · have := eP.1 Center.Native.a₁
    change ((P.eta Center.Native.a₁ : LinearMap.ker Center.Native.γ) : Center.Native.Λ) =
      nativeAction Center.Native.a₁ Center.Native.eγ - Center.Native.eγ at this
    rw [this, nativeAction_apply, Center.Native.homologyRep_a₁, Center.Native.A₁gl_val]
    funext j
    fin_cases j <;> simp [Center.Native.A₁, Center.Native.eγ, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four]
  · have := eP.1 Center.Native.a₂
    change ((P.eta Center.Native.a₂ : LinearMap.ker Center.Native.γ) : Center.Native.Λ) =
      nativeAction Center.Native.a₂ Center.Native.eγ - Center.Native.eγ at this
    rw [this, nativeAction_apply, Center.Native.homologyRep_a₂, Center.Native.A₂gl_val]
    funext j
    fin_cases j <;> simp [Center.Native.A₂, Center.Native.eγ, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four]

theorem native_gauge_comparison (s : Center.Native.Λ) (hs : Center.Native.γ s = 1)
    (t : LinearMap.ker Center.Native.γ) (hs' : Center.Native.γ (s+t) = 1) :
    nativePresentation (s+t) hs' = gauge (nativePresentation s hs) t ∧
    (gaugeMap t).trans (nativeReconstruction (s+t) hs').totalEquiv =
      (nativeReconstruction s hs).totalEquiv := by
  obtain ⟨_, h1, h2⟩ := splitting_change nativeExtension s hs t
  exact ⟨h1, h2⟩

end Center.Native.Algebra
