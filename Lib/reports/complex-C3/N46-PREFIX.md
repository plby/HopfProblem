# Checked prefix of the native boundary class

N46 is returned to Stage 5 for its frozen import visibility, as recorded in
[N46-RETURN.md](N46-RETURN.md). This is a checked eleven-output prefix, not a
completed boundary or a registered production module. Restore it only after
the import contract is amended and frozen. All earlier boundaries through N45
are complete; do not reimplement them.

The guarded wrapper checked this exact prefix with exit 0 at `95024b40`.
Its eleven axiom sets are permitted. The native peripheral linear map preserves
the original lattice, and the integral coinvariant quotient is the first two
coordinates. No hypothesis is introduced.

```lean
import Center.Native.Complex.AnnularComparison
noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace Center.Native.Complex
open ComplexGeometry
def nativeBoundaryT (c q : ℂ) : Fin 2 → ℂ :=
  (nativeCuspCorrection c q).mulVec nativeCuspFirstBlock+nativeCuspLastBlock-(1/2:ℂ) • nativeCuspNilpotentBlock
def nativeBoundaryV (c : ℂ) (R θ r : ℝ) : Fin 2 → ℂ :=
  let y := 2*R/r
  ((y^2/2:ℝ):ℂ) • nativeCuspNilpotentBlock+(Complex.I*y) • nativeBoundaryT c (nativeQ R θ r)
def nativeExplicitDelta (c : ℂ) (R θ r : ℝ) : Center.Native.E 4 :=
  let y := 2*R/r
  let C := nativeCuspCorrection c (nativeQ R θ r)
  let T := nativeBoundaryT c (nativeQ R θ r)
  let u := (-y • Center.Native.B₀.map (Int.cast : ℤ → ℝ)+C.map Complex.im)⁻¹.mulVec (fun j => y*(T j).re)
  let w := (y^2/2) • (fun j => (nativeCuspNilpotentBlock j).re) -
    y • (fun j => (T j).im)+(θ • Center.Native.B₀.map (Int.cast : ℤ → ℝ)-C.map Complex.re).mulVec u
  ![u 0,u 1,w 0,w 1]

private theorem nativeM0_real (x : Center.Native.E 4) :
    (Center.Native.realMat Center.Native.M₀).mulVec x= ![x 0,x 1,x 2+x 1,x 3-x 0] := by
  ext i
  fin_cases i <;> simp [Center.Native.realMat,Center.Native.M₀,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring

def nativePeripheralLinear : Center.Native.E 4 ≃L[ℝ] Center.Native.E 4 :=
  LinearEquiv.toContinuousLinearEquiv {
    toLinearMap := Matrix.mulVecLin (Center.Native.realMat Center.Native.M₀)
    invFun := fun x => ![x 0,x 1,x 2-x 1,x 3+x 0]
    left_inv := by
      intro x
      change ![((Center.Native.realMat Center.Native.M₀).mulVec x) 0,
        ((Center.Native.realMat Center.Native.M₀).mulVec x) 1,
        ((Center.Native.realMat Center.Native.M₀).mulVec x) 2-((Center.Native.realMat Center.Native.M₀).mulVec x) 1,
        ((Center.Native.realMat Center.Native.M₀).mulVec x) 3+((Center.Native.realMat Center.Native.M₀).mulVec x) 0]=x
      rw [nativeM0_real]
      ext i
      fin_cases i <;> simp
    right_inv := by
      intro x
      change (Center.Native.realMat Center.Native.M₀).mulVec _=x
      rw [nativeM0_real]
      ext i
      fin_cases i <;> simp }

theorem nativePeripheralLinear_apply (x : Center.Native.E 4) :
    nativePeripheralLinear x=(Center.Native.realMat Center.Native.M₀).mulVec x := rfl

theorem nativePeripheralLattice (x : Center.Native.E 4) : x ∈ nativeFullLattice ↔ nativePeripheralLinear x ∈ nativeFullLattice := by
  rw [nativeFullLattice_mem,nativeFullLattice_mem,nativePeripheralLinear_apply,nativeM0_real]
  constructor
  · rintro ⟨v,rfl⟩
    refine ⟨![v 0,v 1,v 2+v 1,v 3-v 0],?_⟩
    ext i
    fin_cases i <;> simp [Center.Native.realVec]
  · rintro ⟨v,hv⟩
    refine ⟨![v 0,v 1,v 2-v 1,v 3+v 0],?_⟩
    have h0 := congrFun hv 0
    have h1 := congrFun hv 1
    have h2 := congrFun hv 2
    have h3 := congrFun hv 3
    simp [Center.Native.realVec] at h0 h1 h2 h3
    ext i
    fin_cases i <;> simp [Center.Native.realVec,h0,h1] <;> linarith

def nativeCoinvariantRelations : Submodule ℤ (Fin 4 → ℤ) := (Matrix.toLin' (1-Center.Native.M₀)).range
abbrev NativeCoinvariants := (Fin 4 → ℤ) ⧸ nativeCoinvariantRelations

private theorem nativeCoinvariant_image (v : Fin 4 → ℤ) :
    (1-Center.Native.M₀).mulVec v= ![0,0,-v 1,v 0] := by
  ext i
  fin_cases i <;> simp [Center.Native.M₀,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Matrix.one_apply]

theorem nativeCoinvariantRelations_exact : nativeCoinvariantRelations=nativeLastPlane := by
  ext v
  rw [nativeLastPlane_mem]
  change (∃ x, (1-Center.Native.M₀).mulVec x=v) ↔ _
  constructor
  · rintro ⟨x,rfl⟩
    simp [nativeCoinvariant_image]
  · rintro ⟨h0,h1⟩
    refine ⟨![v 3,-v 2,0,0],?_⟩
    rw [nativeCoinvariant_image]
    ext i
    fin_cases i <;> simp [h0,h1]

private def nativeFirstCoordinates : (Fin 4 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) where
  toFun v := ![v 0,v 1]
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' a x := by ext i; fin_cases i <;> rfl

private theorem nativeFirstCoordinates_ker : nativeFirstCoordinates.ker=nativeCoinvariantRelations := by
  rw [nativeCoinvariantRelations_exact]
  ext x
  rw [nativeLastPlane_mem,LinearMap.mem_ker]
  change ![x 0,x 1]=0 ↔ _
  simp [funext_iff,Fin.forall_fin_succ]

private def nativeCoinvariantProjection : NativeCoinvariants →ₗ[ℤ] (Fin 2 → ℤ) :=
  nativeCoinvariantRelations.liftQ nativeFirstCoordinates (le_of_eq nativeFirstCoordinates_ker.symm)

private theorem nativeCoinvariantProjection_bijective : Bijective nativeCoinvariantProjection := by
  constructor
  · intro x y
    obtain ⟨x,rfl⟩ := nativeCoinvariantRelations.mkQ_surjective x
    obtain ⟨y,rfl⟩ := nativeCoinvariantRelations.mkQ_surjective y
    intro h
    apply (Submodule.Quotient.eq nativeCoinvariantRelations).mpr
    rw [← nativeFirstCoordinates_ker,LinearMap.mem_ker,map_sub]
    exact sub_eq_zero.mpr h
  · intro v
    refine ⟨nativeCoinvariantRelations.mkQ ![v 0,v 1,0,0],?_⟩
    change ![v 0,v 1]=v
    ext i
    fin_cases i <;> rfl

def nativeCoinvariantEquiv : NativeCoinvariants ≃ₗ[ℤ] (Fin 2 → ℤ) :=
  LinearEquiv.ofBijective nativeCoinvariantProjection nativeCoinvariantProjection_bijective

theorem nativeCoinvariantEquiv_mk (v : Fin 4 → ℤ) :
    nativeCoinvariantEquiv (nativeCoinvariantRelations.mkQ v)= ![v 0,v 1] := rfl


end Center.Native.Complex
end
```
