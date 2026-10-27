/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Algebra.ProjectorExchange.Obstruction
import Center.Native.TriangleGroup
import Center.Native.LatticeTable

/-!
# The native projector–exchange core

The cohomology lattice `V = ℤ⁴` contains the flag `ℤ γ ⊂ V₀ = {x₃ = 0}`, the homology lattice
`Λ = ℤ⁴` the flag `ℤ δ̃ ⊂ K = ker γ`, both invariant. The rank-two quotients `U_V = V₀ / ℤ γ` and
`U_Λ = K / ℤ δ̃` carry the induced actions of `Γ`, have the coordinate bases `(ū, w̄)`, and are put
in perfect duality by the dot product (`evaluation`). On `U_V` the generators act by
`g₃ = !![-1,1;-1,0]`, `g₄ = !![0,-1;1,0]`, `g_∞ = !![1,-1;0,1]`; the elements
`n = g₃ g₄ - 1`, `P = n g₄`, `F = g₄ (2P - 1)` form the projector–exchange pair recovering the
triangle (`nativePair`, `native_recovery`), whose representation, orientation, exact orders,
coordinate representation onto `SL₂(ℤ)` and killed word are those of the general theory. The
full rank-four monodromies admit no such pair (`native_full_square_obstruction`,
`native_rank_obstruction_V`).
-/

noncomputable section

universe u v w x

open Module
open scoped TensorProduct

namespace Center.Native.ProjectorExchangeCore

/-! ## Invariance of the two flags -/

private theorem cohomology_last (g : Γ) (x : V) : ((cohomologyRep g : M4).mulVec x) 3 = x 3 := by
  induction g using gamma_induction generalizing x with
  | h1 => simp
  | ha₁ => rw [cohomologyRep_a₁, T₁gl_val]; simp [T₁, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  | ha₂ => rw [cohomologyRep_a₂, T₂gl_val]; simp [T₂, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  | hmul g h hg hh => rw [map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, hg, hh]

private theorem cohomology_vγ (g : Γ) : (cohomologyRep g : M4).mulVec vγ = vγ := by
  induction g using gamma_induction with
  | h1 => simp
  | ha₁ => rw [cohomologyRep_a₁, T₁gl_val]; decide
  | ha₂ => rw [cohomologyRep_a₂, T₂gl_val]; decide
  | hmul g h hg hh => rw [map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, hh, hg]

private theorem homology_first (g : Γ) (x : Λ) : ((homologyRep g : M4).mulVec x) 0 = x 0 :=
  γ_homologyRep g x

private theorem homology_eδ (g : Γ) : (homologyRep g : M4).mulVec eδ = eδ := by
  induction g using gamma_induction with
  | h1 => simp
  | ha₁ => rw [homologyRep_a₁, A₁gl_val]; decide
  | ha₂ => rw [homologyRep_a₂, A₂gl_val]; decide
  | hmul g h hg hh => rw [map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, hh, hg]

/-! ## The cohomology quotient `U_V` -/

/-- The hyperplane `x₃ = 0` of `V`. -/
def V0 : Submodule ℤ V := LinearMap.ker (LinearMap.proj (R := ℤ) (i := 3))

/-- The invariant line `ℤ γ`. -/
def gammaLine : Submodule ℤ V := Submodule.span ℤ {vγ}

/-- The line `ℤ γ` inside `V₀`. -/
def gammaInV0 : Submodule ℤ V0 := gammaLine.comap V0.subtype

/-- The quotient `U_V = V₀ / ℤ γ`. -/
abbrev U_V : Type := V0 ⧸ gammaInV0

/-- The quotient map `V₀ → U_V`. -/
def qV : V0 →ₗ[ℤ] U_V := gammaInV0.mkQ

/-- The vector `ũ ∈ V₀`. -/
def uV : V0 := ⟨![0,1,0,0], by change (0 : ℤ) = 0; rfl⟩

/-- The vector `w̃ ∈ V₀`. -/
def wV : V0 := ⟨![0,0,1,0], by change (0 : ℤ) = 0; rfl⟩

private theorem mem_V0 (x : V) : x ∈ V0 ↔ x 3 = 0 := Iff.rfl

private theorem mem_gammaLine (x : V) : x ∈ gammaLine ↔ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 := by
  rw [gammaLine, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    simp [vγ]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨x 0, ?_⟩
    funext i
    fin_cases i <;> simp [vγ, h1, h2, h3]

theorem V0_span : V0 = Submodule.span ℤ {vγ, (uV : V), (wV : V)} := by
  apply le_antisymm
  · intro x hx
    have hx3 : x 3 = 0 := hx
    have : x = x 0 • vγ + x 1 • (uV : V) + x 2 • (wV : V) := by
      funext i
      fin_cases i <;> simp [vγ, uV, wV, hx3]
    rw [this]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_) <;> simp
  · rw [Submodule.span_le]
    rintro _ (rfl | rfl | rfl)
    · change vγ 3 = 0; rfl
    · exact uV.2
    · exact wV.2

theorem gammaLine_le_V0 : gammaLine ≤ V0 := fun x hx => ((mem_gammaLine x).mp hx).2.2

theorem V0_invariant (g : Γ) (x : V) (hx : x ∈ V0) :
    (cohomologyRep g : M4).mulVec x ∈ V0 := by
  change ((cohomologyRep g : M4).mulVec x) 3 = 0
  rw [cohomology_last]
  exact hx

theorem gammaLine_invariant (g : Γ) (x : V) (hx : x ∈ gammaLine) :
    (cohomologyRep g : M4).mulVec x ∈ gammaLine := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
  rw [Matrix.mulVec_smul, cohomology_vγ]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- The coordinates `(x₁, x₂)` on `V₀`. -/
private def coordV : V0 →ₗ[ℤ] (Fin 2 → ℤ) where
  toFun x := ![x.1 1, x.1 2]
  map_add' x y := by funext i; fin_cases i <;> rfl
  map_smul' c x := by funext i; fin_cases i <;> rfl

private theorem ker_coordV : LinearMap.ker coordV = gammaInV0 := by
  ext x
  rw [LinearMap.mem_ker]
  change _ ↔ (x : V) ∈ gammaLine
  rw [mem_gammaLine]
  have hx3 : (x : V) 3 = 0 := x.2
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1, hx3⟩
  · rintro ⟨h1, h2, -⟩
    funext i
    fin_cases i
    · exact h1
    · exact h2

private theorem coordV_surjective : Function.Surjective coordV := fun c =>
  ⟨⟨![0, c 0, c 1, 0], by change (0 : ℤ) = 0; rfl⟩, by funext i; fin_cases i <;> rfl⟩

/-- The coordinate identification `U_V ≃ ℤ²`. -/
private def eV : U_V ≃ₗ[ℤ] (Fin 2 → ℤ) :=
  (Submodule.quotEquivOfEq _ _ ker_coordV.symm).trans
    (coordV.quotKerEquivOfSurjective coordV_surjective)

private theorem eV_qV (x : V0) : eV (qV x) = ![x.1 1, x.1 2] := rfl

/-- The basis `(ū, w̄)` of `U_V`. -/
def basisV : Basis (Fin 2) ℤ U_V := Basis.ofEquivFun eV

private theorem basisV_equivFun : basisV.equivFun = eV := Basis.equivFun_ofEquivFun eV

theorem basisV_coordinates (x : V0) : basisV.equivFun (qV x) = ![x.val 1,x.val 2] := by
  rw [basisV_equivFun]
  rfl

private theorem basisV_repr_qV (x : V0) (i : Fin 2) :
    basisV.repr (qV x) i = ![x.val 1,x.val 2] i := by
  rw [← Basis.equivFun_apply, basisV_coordinates]

theorem basisV_apply : basisV 0 = qV uV ∧ basisV 1 = qV wV := by
  constructor <;>
  · apply basisV.equivFun.injective
    funext i
    rw [Basis.equivFun_self, basisV_coordinates]
    fin_cases i <;> rfl

instance freeUV : Module.Free ℤ U_V := Module.Free.of_basis basisV

instance finiteUV : Module.Finite ℤ U_V := Module.Finite.of_basis basisV

theorem finrank_UV : Module.finrank ℤ U_V = 2 := by
  rw [Module.finrank_eq_card_basis basisV, Fintype.card_fin]

/-- The induced endomorphism of `U_V`. -/
private def endV (g : Γ) : Module.End ℤ U_V :=
  gammaInV0.mapQ gammaInV0
    ((Matrix.toLin' (cohomologyRep g : M4)).restrict (p := V0) (q := V0)
      (fun x hx => V0_invariant g x hx))
    (fun x hx => gammaLine_invariant g x hx)

private theorem endV_qV (g : Γ) (x : V0) :
    endV g (qV x) = qV ⟨(cohomologyRep g : M4).mulVec x, V0_invariant g x x.property⟩ :=
  rfl

private theorem endV_one : endV 1 = 1 := by
  apply Submodule.linearMap_qext
  ext x : 1
  change endV 1 (qV x) = qV x
  rw [endV_qV]
  congr 1
  apply Subtype.ext
  simp

private theorem endV_mul (g h : Γ) : endV (g * h) = endV g * endV h := by
  apply Submodule.linearMap_qext
  ext x : 1
  change endV (g * h) (qV x) = endV g (endV h (qV x))
  rw [endV_qV, endV_qV, endV_qV]
  congr 1
  apply Subtype.ext
  simp [Matrix.mulVec_mulVec]

/-- The action of `Γ` on `U_V`. -/
def actionV : Γ →* (Module.End ℤ U_V)ˣ where
  toFun g := ⟨endV g, endV g⁻¹, by rw [← endV_mul, mul_inv_cancel, endV_one],
    by rw [← endV_mul, inv_mul_cancel, endV_one]⟩
  map_one' := Units.ext endV_one
  map_mul' g h := Units.ext (endV_mul g h)

theorem actionV_quotient (g : Γ) (x : V0) :
    (actionV g : Module.End ℤ U_V) (qV x) =
      qV ⟨(cohomologyRep g : M4).mulVec x, V0_invariant g x x.property⟩ :=
  rfl

/-! ## The homology quotient `U_Λ` -/

/-- The kernel `K = ker γ`. -/
def K : Submodule ℤ Λ := LinearMap.ker γ

/-- The invariant line `ℤ δ̃`. -/
def deltaLine : Submodule ℤ Λ := Submodule.span ℤ {eδ}

/-- The line `ℤ δ̃` inside `K`. -/
def deltaInK : Submodule ℤ K := deltaLine.comap K.subtype

/-- The quotient `U_Λ = K / ℤ δ̃`. -/
abbrev U_Lambda : Type := K ⧸ deltaInK

/-- The quotient map `K → U_Λ`. -/
def qLambda : K →ₗ[ℤ] U_Lambda := deltaInK.mkQ

/-- The vector `ũ ∈ K`. -/
def euK : K := ⟨eu, by change (0 : ℤ) = 0; rfl⟩

/-- The vector `w̃ ∈ K`. -/
def ewK : K := ⟨ew, by change (0 : ℤ) = 0; rfl⟩

private theorem mem_deltaLine (x : Λ) : x ∈ deltaLine ↔ x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 := by
  rw [deltaLine, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    simp [eδ]
  · rintro ⟨h0, h1, h2⟩
    refine ⟨x 3, ?_⟩
    funext i
    fin_cases i <;> simp [eδ, h0, h1, h2]

theorem deltaLine_le_K : deltaLine ≤ K := fun x hx => ((mem_deltaLine x).mp hx).1

theorem K_invariant (g : Γ) (x : Λ) (hx : x ∈ K) :
    (homologyRep g : M4).mulVec x ∈ K := by
  change γ ((homologyRep g : M4).mulVec x) = 0
  rw [γ_homologyRep]
  exact hx

theorem deltaLine_invariant (g : Γ) (x : Λ) (hx : x ∈ deltaLine) :
    (homologyRep g : M4).mulVec x ∈ deltaLine := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
  rw [Matrix.mulVec_smul, homology_eδ]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- The coordinates `(x₁, x₂)` on `K`. -/
private def coordLambda : K →ₗ[ℤ] (Fin 2 → ℤ) where
  toFun x := ![x.1 1, x.1 2]
  map_add' x y := by funext i; fin_cases i <;> rfl
  map_smul' c x := by funext i; fin_cases i <;> rfl

private theorem ker_coordLambda : LinearMap.ker coordLambda = deltaInK := by
  ext x
  rw [LinearMap.mem_ker]
  change _ ↔ (x : Λ) ∈ deltaLine
  rw [mem_deltaLine]
  have hx0 : (x : Λ) 0 = 0 := x.2
  constructor
  · intro h
    exact ⟨hx0, congrFun h 0, congrFun h 1⟩
  · rintro ⟨-, h1, h2⟩
    funext i
    fin_cases i
    · exact h1
    · exact h2

private theorem coordLambda_surjective : Function.Surjective coordLambda := fun c =>
  ⟨⟨![0, c 0, c 1, 0], by change (0 : ℤ) = 0; rfl⟩, by funext i; fin_cases i <;> rfl⟩

/-- The coordinate identification `U_Λ ≃ ℤ²`. -/
private def eLambda : U_Lambda ≃ₗ[ℤ] (Fin 2 → ℤ) :=
  (Submodule.quotEquivOfEq _ _ ker_coordLambda.symm).trans
    (coordLambda.quotKerEquivOfSurjective coordLambda_surjective)

/-- The basis `(ū, w̄)` of `U_Λ`. -/
def basisLambda : Basis (Fin 2) ℤ U_Lambda := Basis.ofEquivFun eLambda

private theorem basisLambda_equivFun : basisLambda.equivFun = eLambda :=
  Basis.equivFun_ofEquivFun eLambda

theorem basisLambda_coordinates (x : K) :
    basisLambda.equivFun (qLambda x) = ![x.val 1,x.val 2] := by
  rw [basisLambda_equivFun]
  rfl

private theorem basisLambda_repr_qLambda (x : K) (i : Fin 2) :
    basisLambda.repr (qLambda x) i = ![x.val 1,x.val 2] i := by
  rw [← Basis.equivFun_apply, basisLambda_coordinates]

theorem basisLambda_apply : basisLambda 0 = qLambda euK ∧ basisLambda 1 = qLambda ewK := by
  constructor <;>
  · apply basisLambda.equivFun.injective
    funext i
    rw [Basis.equivFun_self, basisLambda_coordinates]
    fin_cases i <;> rfl

instance freeULambda : Module.Free ℤ U_Lambda := Module.Free.of_basis basisLambda

instance finiteULambda : Module.Finite ℤ U_Lambda := Module.Finite.of_basis basisLambda

/-- The induced endomorphism of `U_Λ`. -/
private def endLambda (g : Γ) : Module.End ℤ U_Lambda :=
  deltaInK.mapQ deltaInK
    ((Matrix.toLin' (homologyRep g : M4)).restrict (p := K) (q := K)
      (fun x hx => K_invariant g x hx))
    (fun x hx => deltaLine_invariant g x hx)

private theorem endLambda_qLambda (g : Γ) (x : K) :
    endLambda g (qLambda x) = qLambda ⟨(homologyRep g : M4).mulVec x, K_invariant g x x.property⟩ :=
  rfl

private theorem endLambda_one : endLambda 1 = 1 := by
  apply Submodule.linearMap_qext
  ext x : 1
  change endLambda 1 (qLambda x) = qLambda x
  rw [endLambda_qLambda]
  congr 1
  apply Subtype.ext
  simp

private theorem endLambda_mul (g h : Γ) : endLambda (g * h) = endLambda g * endLambda h := by
  apply Submodule.linearMap_qext
  ext x : 1
  change endLambda (g * h) (qLambda x) = endLambda g (endLambda h (qLambda x))
  rw [endLambda_qLambda, endLambda_qLambda, endLambda_qLambda]
  congr 1
  apply Subtype.ext
  simp [Matrix.mulVec_mulVec]

/-- The action of `Γ` on `U_Λ`. -/
def actionLambda : Γ →* (Module.End ℤ U_Lambda)ˣ where
  toFun g := ⟨endLambda g, endLambda g⁻¹, by rw [← endLambda_mul, mul_inv_cancel, endLambda_one],
    by rw [← endLambda_mul, inv_mul_cancel, endLambda_one]⟩
  map_one' := Units.ext endLambda_one
  map_mul' g h := Units.ext (endLambda_mul g h)

theorem actionLambda_quotient (g : Γ) (x : K) :
    (actionLambda g : Module.End ℤ U_Lambda) (qLambda x) =
      qLambda ⟨(homologyRep g : M4).mulVec x,K_invariant g x x.property⟩ :=
  rfl

/-! ## The evaluation pairing -/

/-- The pairing `U_V × U_Λ → ℤ` induced by the dot product. -/
def evaluation : U_V →ₗ[ℤ] U_Lambda →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (fun a b => eV a 0 * eLambda b 0 + eV a 1 * eLambda b 1)
    (fun a a' b => by simp only [map_add, Pi.add_apply]; ring)
    (fun c a b => by simp only [map_smul, Pi.smul_apply, smul_eq_mul]; ring)
    (fun a b b' => by simp only [map_add, Pi.add_apply]; ring)
    (fun c a b => by simp only [map_smul, Pi.smul_apply, smul_eq_mul]; ring)

theorem evaluation_quotient (x : V0) (y : K) :
    evaluation (qV x) (qLambda y) = dotProduct (x : V) (y : Λ) := by
  change eV (qV x) 0 * eLambda (qLambda y) 0 + eV (qV x) 1 * eLambda (qLambda y) 1 = _
  have hx3 : (x : V) 3 = 0 := x.2
  have hy0 : (y : Λ) 0 = 0 := y.2
  rw [dotProduct, Fin.sum_univ_four, hx3, hy0]
  change (x : V) 1 * (y : Λ) 1 + (x : V) 2 * (y : Λ) 2 = _
  ring

private theorem evaluation_coord (a : U_V) (b : U_Lambda) :
    evaluation a b = basisV.equivFun a 0 * basisLambda.equivFun b 0 +
      basisV.equivFun a 1 * basisLambda.equivFun b 1 := by
  rw [basisV_equivFun, basisLambda_equivFun]
  rfl

theorem evaluation_dual_basis (i j : Fin 2) :
    evaluation (basisV i) (basisLambda j) = if i = j then 1 else 0 := by
  rw [evaluation_coord, Basis.equivFun_self, Basis.equivFun_self]
  fin_cases i <;> fin_cases j <;> simp

/-- The pairing as an identification of `U_V` with the dual of `U_Λ`. -/
def evaluationEquiv : U_V ≃ₗ[ℤ] Module.Dual ℤ U_Lambda :=
  basisV.equiv basisLambda.dualBasis (Equiv.refl _)

theorem evaluationEquiv_apply (x : U_V) : evaluationEquiv x = evaluation x := by
  have h : evaluationEquiv.toLinearMap = evaluation := by
    refine basisV.ext fun i => ?_
    refine basisLambda.ext fun j => ?_
    change evaluationEquiv (basisV i) (basisLambda j) = evaluation (basisV i) (basisLambda j)
    rw [evaluationEquiv, Basis.equiv_apply, Equiv.refl_apply, Basis.dualBasis_apply_self,
      evaluation_dual_basis]
    all_goals by_cases h : i = j <;> simp [h, eq_comm]
  exact LinearMap.congr_fun h x

/-- The pairing as an identification of `U_Λ` with the dual of `U_V`. -/
def evaluationRightEquiv : U_Lambda ≃ₗ[ℤ] Module.Dual ℤ U_V :=
  basisLambda.equiv basisV.dualBasis (Equiv.refl _)

theorem evaluationRightEquiv_apply (y : U_Lambda) (x : U_V) :
    evaluationRightEquiv y x = evaluation x y := by
  have h : evaluationRightEquiv.toLinearMap = evaluation.flip := by
    refine basisLambda.ext fun j => ?_
    refine basisV.ext fun i => ?_
    change evaluationRightEquiv (basisLambda j) (basisV i) = evaluation (basisV i) (basisLambda j)
    rw [evaluationRightEquiv, Basis.equiv_apply, Equiv.refl_apply, Basis.dualBasis_apply_self,
      evaluation_dual_basis]
  exact LinearMap.congr_fun (LinearMap.congr_fun h y) x

theorem evaluation_invariant (g : Γ) (x : U_V) (y : U_Lambda) :
    evaluation ((actionV g : Module.End ℤ U_V) x) ((actionLambda g : Module.End ℤ U_Lambda) y) =
      evaluation x y := by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
  change evaluation ((actionV g : Module.End ℤ U_V) (qV x))
    ((actionLambda g : Module.End ℤ U_Lambda) (qLambda y)) = evaluation (qV x) (qLambda y)
  rw [actionV_quotient, actionLambda_quotient, evaluation_quotient, evaluation_quotient]
  change dotProduct ((cohomologyRep g : M4).mulVec x) ((homologyRep g : M4).mulVec y) =
    dotProduct (x : V) (y : Λ)
  have h1 : (cohomologyRep g : M4).transpose * (homologyRep g : M4) = 1 := by
    have := congrArg Matrix.transpose (homologyRep_transpose_mul_cohomologyRep g)
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at this
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, h1,
    Matrix.vecMul_one]

/-! ## Matrices of the quotient actions -/

private theorem toMatrix_actionV (g : Γ) :
    LinearMap.toMatrix basisV basisV (actionV g : Module.End ℤ U_V) =
      !![(cohomologyRep g : M4) 1 1, (cohomologyRep g : M4) 1 2;
        (cohomologyRep g : M4) 2 1, (cohomologyRep g : M4) 2 2] := by
  ext i j
  rw [LinearMap.toMatrix_apply, ← Basis.equivFun_apply]
  obtain ⟨hb0, hb1⟩ := basisV_apply
  fin_cases j <;> fin_cases i <;>
    simp [hb0, hb1, actionV_quotient, basisV_repr_qV, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, uV, wV]

private theorem toMatrix_actionLambda (g : Γ) :
    LinearMap.toMatrix basisLambda basisLambda (actionLambda g : Module.End ℤ U_Lambda) =
      !![(homologyRep g : M4) 1 1, (homologyRep g : M4) 1 2;
        (homologyRep g : M4) 2 1, (homologyRep g : M4) 2 2] := by
  ext i j
  rw [LinearMap.toMatrix_apply, ← Basis.equivFun_apply]
  obtain ⟨hb0, hb1⟩ := basisLambda_apply
  fin_cases j <;> fin_cases i <;>
    simp [hb0, hb1, actionLambda_quotient, basisLambda_repr_qLambda, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, euK, ewK, eu, ew]

/-- The order-three generator on `U_V`. -/
def g3 : Module.End ℤ U_V := actionV a₁

/-- The order-four generator on `U_V`. -/
def g4 : Module.End ℤ U_V := actionV a₂

/-- The peripheral generator on `U_V`. -/
def gInf : Module.End ℤ U_V := actionV a₀

theorem native_matrices :
    LinearMap.toMatrix basisV basisV g3 = !![-1,1;-1,0] ∧
    LinearMap.toMatrix basisV basisV g4 = !![0,-1;1,0] ∧
    LinearMap.toMatrix basisV basisV gInf = !![1,-1;0,1] := by
  refine ⟨?_, ?_, ?_⟩
  · rw [g3, toMatrix_actionV, cohomologyRep_a₁, T₁gl_val]; decide
  · rw [g4, toMatrix_actionV, cohomologyRep_a₂, T₂gl_val]; decide
  · rw [gInf, toMatrix_actionV, cohomologyRep_a₀]; decide

theorem native_descent (x : V0) :
    g3 (qV x) = qV ⟨T₁.mulVec x, by simpa only [cohomologyRep_a₁, T₁gl_val] using V0_invariant a₁ x x.property⟩ ∧
    g4 (qV x) = qV ⟨T₂.mulVec x, by simpa only [cohomologyRep_a₂, T₂gl_val] using V0_invariant a₂ x x.property⟩ ∧
    gInf (qV x) = qV ⟨T₀.mulVec x, by simpa only [cohomologyRep_a₀] using V0_invariant a₀ x x.property⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [g3, actionV_quotient]
    congr 2
    rw [cohomologyRep_a₁, T₁gl_val]
  · rw [g4, actionV_quotient]
    congr 2
    rw [cohomologyRep_a₂, T₂gl_val]
  · rw [gInf, actionV_quotient]
    congr 2
    rw [cohomologyRep_a₀]

/-! ## Dual transport -/

/-- The rotation `(a, b) ↦ (b, -a)` of coordinates. -/
private def rotEquiv : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun c := ![c 1, -c 0]
  invFun c := ![-c 1, c 0]
  map_add' c d := by funext i; fin_cases i <;> simp; ring
  map_smul' a c := by funext i; fin_cases i <;> simp
  left_inv c := by funext i; fin_cases i <;> simp
  right_inv c := by funext i; fin_cases i <;> simp

/-- The rotated basis `(w̄, -ū)` of `U_Λ`. -/
def rotatedBasisLambda : Basis (Fin 2) ℤ U_Lambda := Basis.ofEquivFun (eLambda.trans rotEquiv)

theorem rotatedBasisLambda_apply : rotatedBasisLambda 0 = basisLambda 1 ∧
    rotatedBasisLambda 1 = -basisLambda 0 := by
  have h : rotatedBasisLambda.equivFun = eLambda.trans rotEquiv :=
    Basis.equivFun_ofEquivFun _
  constructor
  · apply rotatedBasisLambda.equivFun.injective
    funext i
    rw [Basis.equivFun_self, h, LinearEquiv.trans_apply, ← basisLambda_equivFun]
    fin_cases i <;> simp [rotEquiv]
  · apply rotatedBasisLambda.equivFun.injective
    funext i
    rw [Basis.equivFun_self, h, LinearEquiv.trans_apply, ← basisLambda_equivFun, map_neg]
    fin_cases i <;> simp [rotEquiv]

theorem rotated_pairing_matrix :
    (fun i j : Fin 2 => evaluation (basisV i) (rotatedBasisLambda j)) = !![0,-1;1,0] := by
  funext i j
  fin_cases j
  · rw [Fin.zero_eta, rotatedBasisLambda_apply.1, evaluation_dual_basis]
    fin_cases i <;> rfl
  · rw [Fin.mk_one, rotatedBasisLambda_apply.2, map_neg, evaluation_dual_basis]
    fin_cases i <;> rfl

theorem native_full_transport (g : Γ) :
    (cohomologyRep g : M4) = ((homologyRep g⁻¹ : Matrix.GeneralLinearGroup (Fin 4) ℤ) : M4).transpose := by
  have h := homologyRep_transpose_mul_cohomologyRep g
  have hinv : (homologyRep g : M4) * (homologyRep g⁻¹ : M4) = 1 := by
    rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
  have hinvT : (homologyRep g⁻¹ : M4).transpose * (homologyRep g : M4).transpose = 1 := by
    rw [← Matrix.transpose_mul, hinv, Matrix.transpose_one]
  calc (cohomologyRep g : M4)
      = ((homologyRep g⁻¹ : M4).transpose * (homologyRep g : M4).transpose) *
          (cohomologyRep g : M4) := by rw [hinvT, Matrix.one_mul]
    _ = (homologyRep g⁻¹ : M4).transpose := by rw [Matrix.mul_assoc, h, Matrix.mul_one]

theorem native_dual_transport (g : Γ) :
    LinearMap.toMatrix basisV basisV (actionV g : Module.End ℤ U_V) =
      (LinearMap.toMatrix basisLambda basisLambda (actionLambda g⁻¹ : Module.End ℤ U_Lambda)).transpose := by
  rw [toMatrix_actionV, toMatrix_actionLambda, native_full_transport]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem det_actionLambda (g : Γ) :
    (LinearMap.toMatrix basisLambda basisLambda (actionLambda g : Module.End ℤ U_Lambda)).det = 1 := by
  induction g using gamma_induction with
  | h1 => simp
  | ha₁ => rw [toMatrix_actionLambda, homologyRep_a₁, A₁gl_val]; decide
  | ha₂ => rw [toMatrix_actionLambda, homologyRep_a₂, A₂gl_val]; decide
  | hmul g h hg hh => rw [map_mul, Units.val_mul, LinearMap.toMatrix_mul, Matrix.det_mul, hg, hh,
      mul_one]

private theorem toMatrix_rotated (f : Module.End ℤ U_Lambda) :
    LinearMap.toMatrix rotatedBasisLambda rotatedBasisLambda f =
      !![LinearMap.toMatrix basisLambda basisLambda f 1 1,
          -LinearMap.toMatrix basisLambda basisLambda f 1 0;
        -LinearMap.toMatrix basisLambda basisLambda f 0 1,
          LinearMap.toMatrix basisLambda basisLambda f 0 0] := by
  have h : rotatedBasisLambda.equivFun = eLambda.trans rotEquiv :=
    Basis.equivFun_ofEquivFun _
  have hcol : ∀ k l, eLambda (f (basisLambda k)) l = LinearMap.toMatrix basisLambda basisLambda f l k :=
    fun k l => by rw [← basisLambda_equivFun, Basis.equivFun_apply, LinearMap.toMatrix_apply]
  ext i j
  rw [LinearMap.toMatrix_apply, ← Basis.equivFun_apply, h, LinearEquiv.trans_apply]
  obtain ⟨r0, r1⟩ := rotatedBasisLambda_apply
  fin_cases j <;> fin_cases i <;> simp [r0, r1, rotEquiv, hcol]

theorem native_rotated_transport (g : Γ) :
    LinearMap.toMatrix rotatedBasisLambda rotatedBasisLambda (actionLambda g : Module.End ℤ U_Lambda) =
      LinearMap.toMatrix basisV basisV (actionV g : Module.End ℤ U_V) := by
  rw [native_dual_transport, toMatrix_rotated]
  set M := LinearMap.toMatrix basisLambda basisLambda (actionLambda g : Module.End ℤ U_Lambda)
  set N := LinearMap.toMatrix basisLambda basisLambda (actionLambda g⁻¹ : Module.End ℤ U_Lambda)
  have hNM : N * M = 1 := by
    rw [← LinearMap.toMatrix_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
      Units.val_one, LinearMap.toMatrix_one]
  have hN : N = M.adjugate := by
    calc N = N * (M * M.adjugate) := by
          rw [Matrix.mul_adjugate, det_actionLambda, one_smul, Matrix.mul_one]
      _ = M.adjugate := by rw [← Matrix.mul_assoc, hNM, Matrix.one_mul]
  rw [hN, Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The pullback of the `U_Λ` action to `U_V` along the evaluation duality. -/
def pullbackV (g : Γ) : Module.End ℤ U_V :=
  evaluationEquiv.symm.toLinearMap.comp
    ((actionLambda g : Module.End ℤ U_Lambda).dualMap.comp evaluationEquiv.toLinearMap)

theorem native_pullback_matrix (g : Γ) :
    LinearMap.toMatrix basisV basisV (pullbackV g) =
      (LinearMap.toMatrix basisLambda basisLambda (actionLambda g : Module.End ℤ U_Lambda)).transpose := by
  have hrepr : ∀ z i, basisV.repr z i = evaluation z (basisLambda i) := fun z i => by
    rw [evaluation_coord, Basis.equivFun_self, ← Basis.equivFun_apply]
    fin_cases i <;> simp
  have hpull : ∀ z y, evaluation (pullbackV g z) y =
      evaluation z ((actionLambda g : Module.End ℤ U_Lambda) y) := fun z y => by
    rw [← evaluationEquiv_apply, ← evaluationEquiv_apply]
    simp [pullbackV]
  have hcoord : ∀ j w, evaluation (basisV j) w = basisLambda.repr w j := fun j w => by
    rw [evaluation_coord, Basis.equivFun_self, ← Basis.equivFun_apply]
    fin_cases j <;> simp
  ext i j
  rw [LinearMap.toMatrix_apply, hrepr, hpull, hcoord, Matrix.transpose_apply,
    LinearMap.toMatrix_apply]

/-! ## The native pair -/

/-- The nilpotent `n = g₃ g₄ - 1`. -/
def n : Module.End ℤ U_V := g3 * g4 - 1

/-- The idempotent `P = n g₄`. -/
def P : Module.End ℤ U_V := n * g4

/-- The exchange `F = g₄ (2P - 1)`. -/
def F : Module.End ℤ U_V := g4 * (2 * P - 1)

private abbrev φV : Module.End ℤ U_V ≃ₐ[ℤ] Matrix (Fin 2) (Fin 2) ℤ :=
  LinearMap.toMatrixAlgEquiv basisV

private theorem φV_g3 : φV g3 = !![-1,1;-1,0] := native_matrices.1
private theorem φV_g4 : φV g4 = !![0,-1;1,0] := native_matrices.2.1
private theorem φV_gInf : φV gInf = !![1,-1;0,1] := native_matrices.2.2

private theorem φV_n : φV n = !![0,1;0,0] := by
  rw [n, map_sub, map_mul, map_one, φV_g3, φV_g4]; decide

private theorem φV_P : φV P = !![1,0;0,0] := by
  rw [P, map_mul, φV_n, φV_g4]; decide

private theorem φV_F : φV F = !![0,1;1,0] := by
  rw [F, map_mul, map_sub, map_mul, map_one, map_ofNat, φV_P, φV_g4]; decide

/-- The native projector–exchange pair `(P, F)` on `U_V`. -/
def nativePair : _root_.ProjectorExchange.Pair (Module.End ℤ U_V) where
  P := P
  F := F
  P_sq := φV.injective (by rw [map_pow, φV_P]; decide)
  F_sq := φV.injective (by rw [map_pow, map_one, φV_F]; decide)
  exchange := φV.injective (by rw [map_mul, map_mul, map_sub, map_one, φV_F, φV_P]; decide)

theorem native_recovery : _root_.ProjectorExchange.triangleThree nativePair = g3 ∧ _root_.ProjectorExchange.triangleFour nativePair = g4 ∧
    _root_.ProjectorExchange.coreNilpotent nativePair = n := by
  refine ⟨φV.injective ?_, φV.injective ?_, φV.injective ?_⟩
  · change φV (-P + P * F - F * P) = φV g3
    rw [map_sub, map_add, map_neg, map_mul, map_mul, φV_P, φV_F, φV_g3]; decide
  · change φV (F * (2 * P - 1)) = φV g4
    rw [map_mul, map_sub, map_mul, map_one, map_ofNat, φV_P, φV_F, φV_g4]; decide
  · change φV (P * F) = φV n
    rw [map_mul, φV_P, φV_F, φV_n]; decide

theorem native_pair_unique (s : _root_.ProjectorExchange.Pair (Module.End ℤ U_V))
    (h3 : _root_.ProjectorExchange.triangleThree s = g3) (h4 : _root_.ProjectorExchange.triangleFour s = g4) : s = nativePair := by
  obtain ⟨hP, hF⟩ := _root_.ProjectorExchange.recover_forward s
  rw [h3, h4] at hP hF
  exact _root_.ProjectorExchange.Pair.eq_of_P_F hP.symm hF.symm

theorem native_pair_matrices :
    LinearMap.toMatrix basisV basisV P = !![1,0;0,0] ∧
    LinearMap.toMatrix basisV basisV F = !![0,1;1,0] ∧
    LinearMap.toMatrix basisV basisV n = !![0,1;0,0] :=
  ⟨φV_P, φV_F, φV_n⟩


private theorem apply_basisV (f : Module.End ℤ U_V) (j : Fin 2) :
    f (basisV j) = ∑ i, LinearMap.toMatrix basisV basisV f i j • basisV i := by
  conv_lhs => rw [← Matrix.toLin_toMatrix basisV basisV f]
  rw [Matrix.toLin_self]

private theorem P_basisV : P (basisV 0) = basisV 0 ∧ P (basisV 1) = 0 := by
  constructor <;>
  · rw [apply_basisV, Fin.sum_univ_two]
    change (φV P) _ _ • _ + (φV P) _ _ • _ = _
    rw [φV_P]
    simp

private theorem F_basisV : F (basisV 0) = basisV 1 := by
  rw [apply_basisV, Fin.sum_univ_two]
  change (φV F) _ _ • _ + (φV F) _ _ • _ = _
  rw [φV_F]
  simp

private theorem basisV_zero_ne : basisV 0 ≠ 0 := basisV.ne_zero 0

theorem native_representation_injective : Function.Injective (_root_.ProjectorExchange.representation nativePair) := by
  rw [injective_iff_map_eq_zero]
  intro A hA
  rw [_root_.ProjectorExchange.representation_kernel] at hA
  ext i j
  have hmem : basisV 0 ∈ LinearMap.range nativePair.P := ⟨basisV 0, P_basisV.1⟩
  have h := (Module.mem_annihilator.mp (hA i j)) ⟨basisV 0, hmem⟩
  have h' : A i j • basisV 0 = 0 := congrArg Subtype.val h
  rcases smul_eq_zero.mp h' with h0 | h0
  · simpa using h0
  · exact absurd h0 basisV_zero_ne

/-- The image of the native representation is the full matrix algebra. -/
def nativeAlgebraEquiv : (_root_.ProjectorExchange.representation nativePair).range ≃ₐ[ℤ] Matrix (Fin 2) (Fin 2) ℤ :=
  (AlgEquiv.ofInjective _ native_representation_injective).symm

theorem nativeAlgebraEquiv_apply (M : Matrix (Fin 2) (Fin 2) ℤ) :
    nativeAlgebraEquiv ⟨_root_.ProjectorExchange.representation nativePair M, ⟨M,rfl⟩⟩ = M := by
  rw [nativeAlgebraEquiv, AlgEquiv.symm_apply_eq]
  rfl

private theorem range_P : LinearMap.range P = Submodule.span ℤ (Set.range (basisV ∘ ![0])) := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    have hz : z = basisV.repr z 0 • basisV 0 + basisV.repr z 1 • basisV 1 := by
      conv_lhs => rw [← basisV.sum_repr z]
      rw [Fin.sum_univ_two]
    rw [hz, map_add, map_smul, map_smul, P_basisV.1, P_basisV.2, smul_zero, add_zero]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    exact ⟨basisV 0, P_basisV.1⟩

/-- The generator `ū` of the range of `P`. -/
def rangeBasisV : Basis (Fin 1) ℤ (LinearMap.range P) :=
  (Basis.span (basisV.linearIndependent.comp ![0] (by decide))).map
    (LinearEquiv.ofEq _ _ range_P.symm)

theorem rangeBasisV_apply : (rangeBasisV 0 : U_V) = basisV 0 ∧
    _root_.ProjectorExchange.exchangeBasis nativePair rangeBasisV = basisV := by
  have h0 : (rangeBasisV 0 : U_V) = basisV 0 := by
    simp [rangeBasisV, Basis.span_apply]
  refine ⟨h0, Basis.eq_of_apply_eq fun i => ?_⟩
  obtain ⟨e0, e1⟩ := _root_.ProjectorExchange.exchangeBasis_apply nativePair rangeBasisV
  fin_cases i
  · exact e0.trans h0
  · refine e1.trans ?_
    change F (rangeBasisV 0 : U_V) = basisV 1
    rw [h0, F_basisV]

private theorem powersetCard_unique (S : Set.powersetCard (Fin 2) 2) :
    S = Set.powersetCard.ofFinEmbEquiv ((OrderIso.refl (Fin 2)).toOrderEmbedding) := by
  rw [← Equiv.symm_apply_eq]
  ext i : 1
  set f := Set.powersetCard.ofFinEmbEquiv.symm S
  have hv : (f 0 : ℕ) < f 1 := f.strictMono (by decide)
  have h1 := (f 1).isLt
  fin_cases i
  · exact Fin.ext (by simp; omega)
  · exact Fin.ext (by simp; omega)

private def powersetCardEquiv : Set.powersetCard (Fin 2) 2 ≃ Fin 1 where
  toFun _ := 0
  invFun _ := Set.powersetCard.ofFinEmbEquiv ((OrderIso.refl (Fin 2)).toOrderEmbedding)
  left_inv S := (powersetCard_unique S).symm
  right_inv _ := Subsingleton.elim _ _

/-- The orientation of `U_V` by `ū ∧ w̄`. -/
def orientationV : _root_.ProjectorExchange.IntegralOrientation U_V :=
  (basisV.exteriorPower 2).reindex powersetCardEquiv

theorem orientationV_apply : orientationV 0 = _root_.ProjectorExchange.basisVolume basisV := by
  rw [orientationV, Basis.reindex_apply, exteriorPower.basis_apply]
  simp only [exteriorPower.ιMulti_family, _root_.ProjectorExchange.basisVolume]
  congr 1
  set f := Set.powersetCard.ofFinEmbEquiv.symm (powersetCardEquiv.symm 0)
  have hv : (f 0 : ℕ) < f 1 := f.strictMono (by decide)
  have h1 := (f 1).isLt
  have e0 : f 0 = 0 := Fin.ext (by simp; omega)
  have e1 : f 1 = 1 := Fin.ext (by simp; omega)
  funext i; fin_cases i <;> simp [e0, e1]

theorem orientationV_sign : _root_.ProjectorExchange.orientationSign orientationV nativePair rangeBasisV = 1 := by
  change orientationV.repr (_root_.ProjectorExchange.basisVolume
    (_root_.ProjectorExchange.exchangeBasis nativePair rangeBasisV)) 0 = 1
  rw [rangeBasisV_apply.2, ← orientationV_apply, Basis.repr_self, Finsupp.single_eq_same]

theorem native_all_intertwiners {E : Type v} [AddCommGroup E] [Module ℤ E]
    [Module.Free ℤ E] [Module.Finite ℤ E] (hE : Module.finrank ℤ E = 2)
    (s : _root_.ProjectorExchange.Pair (Module.End ℤ E)) (h : U_V ≃ₗ[ℤ] E)
    (hh : _root_.ProjectorExchange.Intertwines nativePair s h.toLinearMap) (f : U_V →ₗ[ℤ] E) :
    _root_.ProjectorExchange.Intertwines nativePair s f ↔ ∃! k : ℤ, f = k • h.toLinearMap :=
  _root_.ProjectorExchange.intertwiner_eq_zsmul nativePair s finrank_UV hE h hh f

theorem native_two_isomorphisms {E : Type v} [AddCommGroup E] [Module ℤ E]
    [Module.Free ℤ E] [Module.Finite ℤ E] (hE : Module.finrank ℤ E = 2)
    (s : _root_.ProjectorExchange.Pair (Module.End ℤ E)) (h : U_V ≃ₗ[ℤ] E)
    (hh : _root_.ProjectorExchange.Intertwines nativePair s h.toLinearMap) (f : U_V ≃ₗ[ℤ] E) :
    _root_.ProjectorExchange.Intertwines nativePair s f.toLinearMap ↔
      f.toLinearMap = h.toLinearMap ∨ f.toLinearMap = -h.toLinearMap :=
  _root_.ProjectorExchange.intertwiningIso_eq_pm nativePair s finrank_UV hE h hh f

theorem native_neg_determinant {E : Type v} [AddCommGroup E] [Module ℤ E]
    (b : Basis (Fin 2) ℤ E) (h : U_V →ₗ[ℤ] E) :
    (LinearMap.toMatrix basisV b (-h)).det = (LinearMap.toMatrix basisV b h).det :=
  _root_.ProjectorExchange.neg_intertwiner_det basisV b h

theorem native_oriented_conjugacy {E : Type v} [AddCommGroup E] [Module ℤ E]
    (s : _root_.ProjectorExchange.Pair (Module.End ℤ E)) (b : Basis (Fin 1) ℤ (LinearMap.range s.P))
    (o : _root_.ProjectorExchange.IntegralOrientation E) :
    (∃ h : U_V ≃ₗ[ℤ] E, _root_.ProjectorExchange.Intertwines nativePair s h.toLinearMap ∧
      _root_.ProjectorExchange.PreservesOrientation orientationV o h) ↔ _root_.ProjectorExchange.orientationSign o s b = 1 := by
  rw [_root_.ProjectorExchange.oriented_conjugacy orientationV o nativePair s rangeBasisV b,
    orientationV_sign, eq_comm]

/-! ## The nilpotents -/

/-- The full cohomology nilpotent `T₀ - 1`. -/
def N_V : Module.End ℤ V := Matrix.toLin' (T₀ - 1)

/-- The nilpotent `g_∞ - 1` of `U_V`. -/
def descendedNV : Module.End ℤ U_V := gInf - 1

theorem N_V_preserves (x : V0) : N_V x ∈ V0 := by
  change (Matrix.toLin' (T₀ - 1) (x : V)) 3 = 0
  rw [Matrix.toLin'_apply]
  simp [T₀, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

theorem descendedNV_quotient (x : V0) :
    descendedNV (qV x) = qV ⟨N_V x,N_V_preserves x⟩ := by
  rw [descendedNV, LinearMap.sub_apply, (native_descent x).2.2, Module.End.one_apply, ← map_sub]
  congr 1
  apply Subtype.ext
  change T₀.mulVec (x : V) - (x : V) = Matrix.toLin' (T₀ - 1) (x : V)
  rw [Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec]

private theorem gInf_eq : gInf = 1 - n := φV.injective (by rw [map_sub, map_one, φV_gInf, φV_n]; decide)

theorem native_peripheral_sign : gInf = 1 - n ∧ n = -descendedNV := by
  refine ⟨gInf_eq, ?_⟩
  rw [descendedNV, gInf_eq]
  abel

/-- The full order-four cohomology monodromy. -/
def fullT2 : Module.End ℤ V := Matrix.toLin' T₂

/-- The full order-four homology monodromy. -/
def fullA2 : Module.End ℤ Λ := Matrix.toLin' A₂

/-- The full homology nilpotent `M₀ - 1`. -/
def N_Lambda : Module.End ℤ Λ := Matrix.toLin' (M₀ - 1)

private theorem fullT2_vγ : fullT2 vγ = vγ := by
  rw [fullT2, Matrix.toLin'_apply]; decide

private theorem fullA2_eδ : fullA2 eδ = eδ := by
  rw [fullA2, Matrix.toLin'_apply]; decide

theorem native_fixed_witnesses : fullT2 vγ = vγ ∧ (2 : ℤ) • vγ ≠ 0 ∧
    fullA2 eδ = eδ ∧ (2 : ℤ) • eδ ≠ 0 :=
  ⟨fullT2_vγ, by decide, fullA2_eδ, by decide⟩

theorem native_full_square_obstruction :
    (¬ ∃ (s : _root_.ProjectorExchange.Pair (Module.End ℤ V)) (h : V ≃ₗ[ℤ] V),
      fullT2 = h.toLinearMap * _root_.ProjectorExchange.triangleFour s * h.symm.toLinearMap) ∧
    (¬ ∃ (s : _root_.ProjectorExchange.Pair (Module.End ℤ Λ)) (h : Λ ≃ₗ[ℤ] Λ),
      fullA2 = h.toLinearMap * _root_.ProjectorExchange.triangleFour s * h.symm.toLinearMap) :=
  ⟨_root_.ProjectorExchange.not_conjugate_of_two_smul_ne_zero fullT2 vγ
      (by rw [pow_two, Module.End.mul_apply, fullT2_vγ, fullT2_vγ]) (by decide),
    _root_.ProjectorExchange.not_conjugate_of_two_smul_ne_zero fullA2 eδ
      (by rw [pow_two, Module.End.mul_apply, fullA2_eδ, fullA2_eδ]) (by decide)⟩

theorem native_scalar_obstruction (k : Type u) [Field k] [CharZero k] :
    (¬ ∃ (s : _root_.ProjectorExchange.Pair (Module.End k (k ⊗[ℤ] V))) (h : (k ⊗[ℤ] V) ≃ₗ[k] (k ⊗[ℤ] V)),
      fullT2.baseChange k = h.toLinearMap * _root_.ProjectorExchange.triangleFour s * h.symm.toLinearMap) ∧
    (¬ ∃ (s : _root_.ProjectorExchange.Pair (Module.End k (k ⊗[ℤ] Λ))) (h : (k ⊗[ℤ] Λ) ≃ₗ[k] (k ⊗[ℤ] Λ)),
      fullA2.baseChange k = h.toLinearMap * _root_.ProjectorExchange.triangleFour s * h.symm.toLinearMap) :=
  ⟨_root_.ProjectorExchange.scalarExtension_obstruction (k := k) fullT2 vγ (by decide)
      (Or.inl fullT2_vγ),
    _root_.ProjectorExchange.scalarExtension_obstruction (k := k) fullA2 eδ (by decide)
      (Or.inl fullA2_eδ)⟩

private theorem finrank_range_pair (A : Module.End ℤ (Fin 4 → ℤ)) (a b : Fin 4) (hab : a ≠ b)
    (h : LinearMap.range A = Submodule.span ℤ (Set.range (Pi.basisFun ℤ (Fin 4) ∘ ![a, b]))) :
    Module.finrank ℤ (LinearMap.range A) = 2 := by
  have hli : LinearIndependent ℤ (Pi.basisFun ℤ (Fin 4) ∘ ![a, b]) :=
    (Pi.basisFun ℤ (Fin 4)).linearIndependent.comp _ (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm])
  rw [h, finrank_span_eq_card hli, Fintype.card_fin]

private theorem range_N_V : LinearMap.range N_V =
    Submodule.span ℤ (Set.range (Pi.basisFun ℤ (Fin 4) ∘ ![0, 1])) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    have : N_V x = x 3 • Pi.basisFun ℤ (Fin 4) 0 + (-x 2) • Pi.basisFun ℤ (Fin 4) 1 := by
      rw [N_V, Matrix.toLin'_apply]
      funext i
      fin_cases i <;> simp [T₀, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.single_apply]
    rw [this]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · refine ⟨Pi.single 3 1, ?_⟩
      rw [N_V, Matrix.toLin'_apply]
      funext j; fin_cases j <;> simp [T₀, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.single_apply]
    · refine ⟨-Pi.single 2 1, ?_⟩
      rw [N_V, Matrix.toLin'_apply]
      funext j; fin_cases j <;> simp [T₀, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.single_apply]

private theorem range_N_Lambda : LinearMap.range N_Lambda =
    Submodule.span ℤ (Set.range (Pi.basisFun ℤ (Fin 4) ∘ ![2, 3])) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    have : N_Lambda x = x 1 • Pi.basisFun ℤ (Fin 4) 2 + (-x 0) • Pi.basisFun ℤ (Fin 4) 3 := by
      rw [N_Lambda, Matrix.toLin'_apply]
      funext i
      fin_cases i <;> simp [M₀, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.single_apply]
    rw [this]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · refine ⟨Pi.single 1 1, ?_⟩
      rw [N_Lambda, Matrix.toLin'_apply]
      funext j; fin_cases j <;> simp [M₀, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.single_apply]
    · refine ⟨-Pi.single 0 1, ?_⟩
      rw [N_Lambda, Matrix.toLin'_apply]
      funext j; fin_cases j <;> simp [M₀, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.single_apply]

theorem native_nilpotent_ranks : Module.finrank ℤ V = 4 ∧ Module.finrank ℤ Λ = 4 ∧
    Module.finrank ℤ (LinearMap.range N_V) = 2 ∧
    Module.finrank ℤ (LinearMap.range N_Lambda) = 2 :=
  ⟨Module.finrank_fin_fun ℤ, Module.finrank_fin_fun ℤ,
    finrank_range_pair N_V 0 1 (by decide) range_N_V,
    finrank_range_pair N_Lambda 2 3 (by decide) range_N_Lambda⟩

theorem native_rank_obstruction_V (s : _root_.ProjectorExchange.Pair (Module.End ℤ V))
    (hs : Module.finrank ℤ (LinearMap.range s.P) = 1) (h : V ≃ₗ[ℤ] V) :
    N_V ≠ h.toLinearMap * _root_.ProjectorExchange.coreNilpotent s * h.symm.toLinearMap ∧
    N_V ≠ -(h.toLinearMap * _root_.ProjectorExchange.coreNilpotent s * h.symm.toLinearMap) :=
  _root_.ProjectorExchange.rank_two_nilpotent_not_rank_one N_V native_nilpotent_ranks.2.2.1 s hs h

theorem native_rank_obstruction_Lambda (s : _root_.ProjectorExchange.Pair (Module.End ℤ Λ))
    (hs : Module.finrank ℤ (LinearMap.range s.P) = 1) (h : Λ ≃ₗ[ℤ] Λ) :
    N_Lambda ≠ h.toLinearMap * _root_.ProjectorExchange.coreNilpotent s * h.symm.toLinearMap ∧
    N_Lambda ≠ -(h.toLinearMap * _root_.ProjectorExchange.coreNilpotent s * h.symm.toLinearMap) :=
  _root_.ProjectorExchange.rank_two_nilpotent_not_rank_one N_Lambda native_nilpotent_ranks.2.2.2 s
    hs h

/-! ## Orders, the coordinate representation and the killed word -/

private theorem actionV_a₁ : actionV a₁ = _root_.ProjectorExchange.threeUnit nativePair :=
  Units.ext native_recovery.1.symm

private theorem actionV_a₂ : actionV a₂ = _root_.ProjectorExchange.fourUnit nativePair :=
  Units.ext native_recovery.2.1.symm

private theorem actionV_a₀ : actionV a₀ = _root_.ProjectorExchange.peripheralUnit nativePair := by
  apply Units.ext
  change gInf = 1 - _root_.ProjectorExchange.coreNilpotent nativePair
  rw [native_recovery.2.2, gInf_eq]

theorem native_exact_orders : orderOf (actionV a₁) = 3 ∧ orderOf (actionV a₂) = 4 ∧
    orderOf (actionV a₀) = 0 := by
  obtain ⟨h3, h4, -⟩ := _root_.ProjectorExchange.exact_finite_orders nativePair finrank_UV
  exact ⟨by rw [actionV_a₁, h3], by rw [actionV_a₂, h4], by
    rw [actionV_a₀, _root_.ProjectorExchange.peripheral_infinite_order nativePair finrank_UV]⟩

theorem native_peripheral_zpow (k : ℤ) :
    ((actionV a₀ ^ k : (Module.End ℤ U_V)ˣ) : Module.End ℤ U_V) = 1 - k • n := by
  rw [actionV_a₀, _root_.ProjectorExchange.peripheral_zpow, native_recovery.2.2]

/-- The coordinate representation of `Γ` in `SL₂(ℤ)`. -/
def nativeCoordinateRep : Γ →* Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  (_root_.ProjectorExchange.coordinateRepresentation nativePair rangeBasisV).comp _root_.ProjectorExchange.coreGroupEquivCoprod.symm.toMonoidHom

private theorem coreGroupEquivCoprod_symm :
    _root_.ProjectorExchange.coreGroupEquivCoprod.symm a₁ = _root_.ProjectorExchange.generatorThree ∧
    _root_.ProjectorExchange.coreGroupEquivCoprod.symm a₂ = _root_.ProjectorExchange.generatorFour := by
  obtain ⟨h3, h4, -⟩ := _root_.ProjectorExchange.coreGroupEquivCoprod_generators
  exact ⟨(MulEquiv.symm_apply_eq _).mpr h3.symm, (MulEquiv.symm_apply_eq _).mpr h4.symm⟩

theorem actionV_eq_generic (g : Γ) :
    actionV g = _root_.ProjectorExchange.triangleRepresentation nativePair (_root_.ProjectorExchange.coreGroupEquivCoprod.symm g) := by
  have h : actionV = (_root_.ProjectorExchange.triangleRepresentation nativePair).comp
      _root_.ProjectorExchange.coreGroupEquivCoprod.symm.toMonoidHom := by
    obtain ⟨g3', g4', -⟩ := _root_.ProjectorExchange.triangleRepresentation_generators nativePair
    apply Γ.hom_ext
    · rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, coreGroupEquivCoprod_symm.1, g3',
        actionV_a₁]
    · rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, coreGroupEquivCoprod_symm.2, g4',
        actionV_a₂]
  rw [h]
  rfl

theorem nativeCoordinateRep_apply (g : Γ) :
    (nativeCoordinateRep g : Matrix (Fin 2) (Fin 2) ℤ) =
      LinearMap.toMatrix basisV basisV (actionV g : Module.End ℤ U_V) := by
  refine (_root_.ProjectorExchange.coordinateRepresentation_apply nativePair rangeBasisV
    (_root_.ProjectorExchange.coreGroupEquivCoprod.symm g)).trans ?_
  rw [rangeBasisV_apply.2, actionV_eq_generic]

theorem nativeCoordinateRep_surjective : Function.Surjective nativeCoordinateRep ∧
    nativeCoordinateRep.range = ⊤ := by
  have hs : Function.Surjective nativeCoordinateRep :=
    (_root_.ProjectorExchange.range_eq_specialLinear nativePair rangeBasisV).1.comp
      _root_.ProjectorExchange.coreGroupEquivCoprod.symm.surjective
  exact ⟨hs, MonoidHom.range_eq_top.mpr hs⟩

/-- The word `a₁ a₂² a₁⁻¹ a₂⁻²`. -/
def nativeKilledWord : Γ := a₁ * a₂ ^ 2 * a₁⁻¹ * (a₂ ^ 2)⁻¹

private theorem killedWord_image :
    _root_.ProjectorExchange.coreGroupEquivCoprod _root_.ProjectorExchange.killedWord =
      nativeKilledWord := by
  obtain ⟨h3, h4, -⟩ := _root_.ProjectorExchange.coreGroupEquivCoprod_generators
  simp only [_root_.ProjectorExchange.killedWord, map_mul, map_inv, map_pow, h3, h4]
  rfl

theorem native_killed_word : nativeKilledWord ≠ 1 ∧ actionV nativeKilledWord = 1 ∧
    nativeCoordinateRep nativeKilledWord = 1 ∧ ¬ Function.Injective actionV := by
  have hsymm : _root_.ProjectorExchange.coreGroupEquivCoprod.symm nativeKilledWord =
      _root_.ProjectorExchange.killedWord := by
    rw [MulEquiv.symm_apply_eq, killedWord_image]
  have hact : actionV nativeKilledWord = 1 := by
    rw [actionV_eq_generic, hsymm]
    exact (_root_.ProjectorExchange.killedWord_mem_kernel nativePair).1
  have hne : nativeKilledWord ≠ 1 := by
    intro h
    apply _root_.ProjectorExchange.killedWord_ne_one
    rw [← hsymm, h, map_one]
  refine ⟨hne, hact, ?_, fun hinj => hne (hinj (hact.trans (map_one _).symm))⟩
  apply Subtype.ext
  rw [nativeCoordinateRep_apply, hact, Units.val_one, LinearMap.toMatrix_one]
  rfl

end Center.Native.ProjectorExchangeCore
