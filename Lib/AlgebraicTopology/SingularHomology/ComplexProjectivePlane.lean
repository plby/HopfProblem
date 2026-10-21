/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.Hurewicz.CubeChainDecomposition.CubeChain
import Lib.AlgebraicTopology.Hurewicz.HopfDegree
import Lib.AlgebraicTopology.SingularHomology.SphereHomology
import Lib.Geometry.Toric.A2.DoubleHomology
import Lib.Geometry.Toric.A2.ProjectiveLineHomology
import Lib.Geometry.Toric.A2.RelativePairs
import Lib.Geometry.Toric.A2.Surface

/-!
# Homology of the projective plane

The cube map `I⁴ → ℙ²`, `x ↦ [z₀ : z₁ : 1 - max |2xᵢ - 1|]` with `z₀ = (2x₀ - 1) + (2x₁ - 1)i` and
`z₁ = (2x₂ - 1) + (2x₃ - 1)i`, sends the boundary of the cube onto the projective line `z₂ = 0` and
is injective elsewhere; the radial collar of the cube boundary descends to a collar of the line.
Hence `ℙ²/ℙ¹` is the one-point collapse `I⁴/∂I⁴ ≅ S⁴` (and likewise `ℙ¹/pt ≅ S²`), and the exact
sequence of `(ℙ², ℙ¹)` gives `H_*(ℙ²) = ℤ` in degrees `0, 2, 4`.  The degree-two class is the
projective line, and the degree-four class is the pushed fundamental cube, whose image in
`H₄(S⁴)` is the cube class of the sphere, a generator by the Hurewicz theorem.
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2

open RelativeSingularHomology SingularChains SingularMayerVietoris

/-! ### The radial collar of the cube boundary -/

section CubeCollar

variable {n : ℕ}

theorem sup'_mul_const {ι : Type} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    s.sup' hs (fun i => f i * c) = s.sup' hs f * c := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun i hi => mul_le_mul_of_nonneg_right (Finset.le_sup' f hi) hc
  · obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' hs f
    rw [he]
    exact Finset.le_sup' (fun i => f i * c) hi

/-- The gauge `max |2xᵢ - 1|` of the cube. -/
def cubeGauge (x : Fin (n+1) → unitInterval) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => |2 * (x i : ℝ) - 1|)

theorem le_cubeGauge (x : Fin (n+1) → unitInterval) (i : Fin (n+1)) :
    |2 * (x i : ℝ) - 1| ≤ cubeGauge x :=
  Finset.le_sup' (fun i => |2 * (x i : ℝ) - 1|) (Finset.mem_univ i)

theorem cubeGauge_le_one (x : Fin (n+1) → unitInterval) : cubeGauge x ≤ 1 :=
  Finset.sup'_le _ _ fun i _ => abs_two_mul_sub_one_le (x i)

theorem cubeGauge_nonneg (x : Fin (n+1) → unitInterval) : 0 ≤ cubeGauge x :=
  le_trans (abs_nonneg _) (le_cubeGauge x 0)

theorem exists_cubeGauge (x : Fin (n+1) → unitInterval) : ∃ i, |2 * (x i : ℝ) - 1| = cubeGauge x := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => |2 * (x i : ℝ) - 1|)
  exact ⟨i, hi.symm⟩

theorem continuous_cubeGauge : Continuous (cubeGauge : (Fin (n+1) → unitInterval) → ℝ) := by
  unfold cubeGauge
  exact Continuous.finset_sup'_apply _ fun i _ => by fun_prop

theorem mem_cubeBoundary_iff (x : Fin (n+1) → unitInterval) :
    x ∈ Cube.boundary (Fin (n+1)) ↔ cubeGauge x = 1 := by
  constructor
  · rintro ⟨i, hi⟩
    refine le_antisymm (cubeGauge_le_one x) ?_
    rw [← abs_two_mul_sub_one_eq_one.mpr hi]
    exact le_cubeGauge x i
  · intro h
    obtain ⟨i, hi⟩ := exists_cubeGauge x
    exact ⟨i, abs_two_mul_sub_one_eq_one.mp (hi.trans h)⟩

/-- Radial scaling of the cube about its centre. -/
def cubeScale (l : ℝ) (x : Fin (n+1) → unitInterval) : Fin (n+1) → unitInterval := fun i => sqScale l (x i)

theorem cubeGauge_cubeScale {l : ℝ} (hl : 0 ≤ l) {x : Fin (n+1) → unitInterval} (h : l * cubeGauge x ≤ 1) :
    cubeGauge (cubeScale l x) = cubeGauge x * l := by
  have hv : ∀ i, |2 * ((cubeScale l x i : unitInterval) : ℝ) - 1| = |2 * (x i : ℝ) - 1| * l := fun i => by
    have hb : l * |2 * (x i).1 - 1| ≤ 1 := le_trans (mul_le_mul_of_nonneg_left (le_cubeGauge x i) hl) h
    show |2 * (sqScale l (x i)).1 - 1| = _
    rw [sqScale_val hl hb, show 2 * (1 / 2 + l * ((x i).1 - 1 / 2)) - 1 = l * (2 * (x i).1 - 1) by ring,
      abs_mul, abs_of_nonneg hl, mul_comm]
  unfold cubeGauge
  simp only [hv]
  exact sup'_mul_const _ _ _ hl

theorem cubeScale_one (x : Fin (n+1) → unitInterval) : cubeScale 1 x = x := by
  funext i
  apply Subtype.ext
  show (sqScale 1 (x i)).1 = (x i).1
  rw [sqScale_val zero_le_one (by rw [one_mul]; exact abs_two_mul_sub_one_le (x i))]
  ring

/-- The collar `{gauge > 1/2}` of the cube boundary. -/
def cubeCollarSet : Set (Fin (n+1) → unitInterval) := {x | 1 / 2 < cubeGauge x}

/-- The factor `(1 - τ)/g + τ`. -/
def cubeFactor (τ : unitInterval) (x : Fin (n+1) → unitInterval) : ℝ := (1 - τ.1) / cubeGauge x + τ.1

theorem cubeFactor_nonneg (τ : unitInterval) (x : (cubeCollarSet : Set (Fin (n+1) → unitInterval))) :
    0 ≤ cubeFactor τ x.1 := by
  have hg : 1 / 2 < cubeGauge x.1 := x.2
  have := τ.2.1; have := τ.2.2
  unfold cubeFactor
  have := div_nonneg (sub_nonneg.mpr τ.2.2) (by linarith : (0 : ℝ) ≤ cubeGauge x.1)
  linarith

theorem cubeFactor_mul (τ : unitInterval) (x : (cubeCollarSet : Set (Fin (n+1) → unitInterval))) :
    cubeFactor τ x.1 * cubeGauge x.1 = (1 - τ.1) + τ.1 * cubeGauge x.1 := by
  have hg : 1 / 2 < cubeGauge x.1 := x.2
  unfold cubeFactor
  field_simp

theorem cubeFactor_le (τ : unitInterval) (x : (cubeCollarSet : Set (Fin (n+1) → unitInterval))) :
    cubeFactor τ x.1 * cubeGauge x.1 ≤ 1 := by
  rw [cubeFactor_mul]
  have := cubeGauge_le_one x.1
  have := τ.2.1; have := τ.2.2
  nlinarith

theorem cubeGauge_collar (τ : unitInterval) (x : (cubeCollarSet : Set (Fin (n+1) → unitInterval))) :
    cubeGauge (cubeScale (cubeFactor τ x.1) x.1) = (1 - τ.1) + τ.1 * cubeGauge x.1 := by
  rw [cubeGauge_cubeScale (cubeFactor_nonneg τ x) (cubeFactor_le τ x), mul_comm, cubeFactor_mul]

/-- The radial deformation of the collar onto the cube boundary. -/
def cubeCollar (q : unitInterval × (cubeCollarSet : Set (Fin (n+1) → unitInterval))) :
    (cubeCollarSet : Set (Fin (n+1) → unitInterval)) :=
  ⟨cubeScale (cubeFactor q.1 q.2.1) q.2.1, by
    show 1 / 2 < cubeGauge _
    rw [cubeGauge_collar]
    have hg : 1 / 2 < cubeGauge q.2.1 := q.2.2
    have hg1 := cubeGauge_le_one q.2.1
    have := q.1.2.1; have := q.1.2.2
    nlinarith [mul_nonneg (sub_nonneg.mpr q.1.2.2) (sub_nonneg.mpr hg1)]⟩

theorem cubeFactor_eq_one (τ : unitInterval) (x : Fin (n+1) → unitInterval) (h : cubeGauge x = 1) :
    cubeFactor τ x = 1 := by
  unfold cubeFactor; rw [h]; ring

theorem isCollar_cube :
    IsCollar (Cube.boundary (Fin (n+1))) cubeCollarSet (cubeCollar (n := n)) := by
  have hpos : ∀ p : (cubeCollarSet : Set (Fin (n+1) → unitInterval)), cubeGauge p.1 ≠ 0 := fun p => by
    have : 1 / 2 < cubeGauge p.1 := p.2; linarith
  refine ⟨isOpen_lt continuous_const continuous_cubeGauge, fun p hp => ?_, ?_, fun u => ?_,
    fun u => ?_, fun t u hu => ?_⟩
  · show 1 / 2 < cubeGauge p; rw [(mem_cubeBoundary_iff p).mp hp]; norm_num
  · have hf : Continuous fun q : unitInterval × (cubeCollarSet : Set (Fin (n+1) → unitInterval)) =>
        cubeFactor q.1 q.2.1 := by
      unfold cubeFactor
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).div
        (continuous_cubeGauge.comp (continuous_subtype_val.comp continuous_snd)) fun q => hpos q.2).add
        (continuous_subtype_val.comp continuous_fst)
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact continuous_projIcc.comp (continuous_const.add (hf.mul
      ((continuous_subtype_val.comp ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))).sub
        continuous_const)))
  · apply Subtype.ext
    show cubeScale (cubeFactor 1 u.1) u.1 = u.1
    rw [show cubeFactor 1 u.1 = 1 by unfold cubeFactor; simp, cubeScale_one]
  · show cubeScale (cubeFactor 0 u.1) u.1 ∈ Cube.boundary (Fin (n+1))
    rw [mem_cubeBoundary_iff, cubeGauge_collar]
    simp
  · apply Subtype.ext
    show cubeScale (cubeFactor t u.1) u.1 = u.1
    rw [cubeFactor_eq_one t u.1 ((mem_cubeBoundary_iff _).mp hu), cubeScale_one]

theorem cubeBoundary_goodPair : GoodPair (Cube.boundary (Fin (n+1))) :=
  goodPair_of_collar (Hurewicz.CubeSphere.isClosed_cubeBoundaryN _) ⟨0, 0, Or.inl rfl⟩ isCollar_cube

end CubeCollar

/-! ### Collapses of the cube boundary -/

section CubeCollapse

variable {k : ℕ} {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A surjection from the cube identifying exactly the boundary points. -/
def IsCubeCollapse (f : C(Fin k → unitInterval, Y)) : Prop :=
  Function.Surjective f ∧
    ∀ x x', f x = f x' ↔ x = x' ∨ x ∈ Cube.boundary (Fin k) ∧ x' ∈ Cube.boundary (Fin k)

theorem IsCubeCollapse.isQuotientMap [T2Space Y] {f : C(Fin k → unitInterval, Y)}
    (hf : IsCubeCollapse f) : IsQuotientMap f :=
  IsClosedMap.isQuotientMap f.continuous.isClosedMap f.continuous hf.1

theorem IsCubeCollapse.compactSpace {f : C(Fin k → unitInterval, Y)} (hf : IsCubeCollapse f) :
    CompactSpace Y :=
  ⟨by rw [← hf.1.range_eq]; exact isCompact_range f.continuous⟩

/-- Two collapses of the cube boundary have homeomorphic targets. -/
def cubeCollapseHomeo [T2Space Y] [T2Space Z] (f : C(Fin k → unitInterval, Y))
    (g : C(Fin k → unitInterval, Z)) (hf : IsCubeCollapse f) (hg : IsCubeCollapse g) : Y ≃ₜ Z :=
  haveI : CompactSpace Y := hf.compactSpace
  let L : C(Y, Z) := hf.isQuotientMap.lift g fun x x' e => (hg.2 x x').mpr ((hf.2 x x').mp e)
  have hL : ∀ x, L (f x) = g x := fun x =>
    ContinuousMap.congr_fun (hf.isQuotientMap.lift_comp g fun x x' e => (hg.2 x x').mpr ((hf.2 x x').mp e)) x
  @Continuous.homeoOfEquivCompactToT2 _ _ _ _ _ _
    (Equiv.ofBijective L ⟨fun y y' e => by
        obtain ⟨x, rfl⟩ := hf.1 y
        obtain ⟨x', rfl⟩ := hf.1 y'
        rw [hL, hL] at e
        exact (hf.2 x x').mpr ((hg.2 x x').mp e),
      fun z => by
        obtain ⟨x, rfl⟩ := hg.1 z
        exact ⟨f x, hL x⟩⟩) L.continuous

theorem cubeCollapseHomeo_apply [T2Space Y] [T2Space Z] (f : C(Fin k → unitInterval, Y))
    (g : C(Fin k → unitInterval, Z)) (hf : IsCubeCollapse f) (hg : IsCubeCollapse g)
    (x : Fin k → unitInterval) : cubeCollapseHomeo f g hf hg (f x) = g x :=
  ContinuousMap.congr_fun (hf.isQuotientMap.lift_comp g fun x x' e => (hg.2 x x').mpr ((hf.2 x x').mp e)) x

/-- A map onto `X` collapsing the cube boundary onto `A` gives a collapse onto `X/A`. -/
theorem isCubeCollapse_quotient (f : C(Fin k → unitInterval, X)) (A : Set X)
    (hsurj : Function.Surjective f) (hpre : f ⁻¹' A = Cube.boundary (Fin k))
    (hinj : ∀ x x', f x = f x' → x = x' ∨ f x ∈ A) :
    IsCubeCollapse ((quotientProjection A).comp f) := by
  have hmem : ∀ x, f x ∈ A ↔ x ∈ Cube.boundary (Fin k) := fun x => by rw [← hpre]; rfl
  refine ⟨(quotientProjection_surjective (A := A)).comp hsurj, fun x x' => ?_⟩
  show quotientProjection A (f x) = quotientProjection A (f x') ↔ _
  rw [quotientProjection_eq_iff]
  constructor
  · rintro (e | ⟨h1, h2⟩)
    · rcases hinj x x' e with h | h
      · exact Or.inl h
      · exact Or.inr ⟨(hmem x).mp h, (hmem x').mp (e ▸ h)⟩
    · exact Or.inr ⟨(hmem x).mp h1, (hmem x').mp h2⟩
  · rintro (rfl | ⟨h1, h2⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨(hmem x).mpr h1, (hmem x').mpr h2⟩

theorem isCubeCollapse_sphere (m : ℕ) : IsCubeCollapse (SphereCube.quotient (m + 1)) :=
  ⟨SphereCube.quotient_surjective (Nat.succ_pos m), SphereCube.quotient_eq_iff (m + 1)⟩

theorem sphereQuotient_eq_point_iff (m : ℕ) (x : Fin (m + 1) → unitInterval) :
    SphereCube.quotient (m + 1) x = SphereCube.point (m + 1) ↔ x ∈ Cube.boundary (Fin (m + 1)) := by
  rw [← SphereCube.quotient_boundary (m + 1) 0 (SphereCube.zero_boundary (Nat.succ_pos m)),
    SphereCube.quotient_eq_iff]
  constructor
  · rintro (rfl | ⟨h, -⟩)
    · exact SphereCube.zero_boundary (Nat.succ_pos m)
    · exact h
  · intro h; exact Or.inr ⟨h, SphereCube.zero_boundary (Nat.succ_pos m)⟩

/-- The basepoint of a sphere has a collar. -/
theorem spherePoint_goodPair (m : ℕ) : GoodPair ({SphereCube.point (m + 1)} : Set (SphereCube.Sphere (m + 1))) := by
  obtain ⟨U, G, hG⟩ := collar_descend (isCubeCollapse_sphere m).isQuotientMap
    (A := {SphereCube.point (m + 1)}) (by ext x; exact sphereQuotient_eq_point_iff m x) isCollar_cube
    (fun x x' e => by
      rcases ((isCubeCollapse_sphere m).2 x x').mp e with h | ⟨h, -⟩
      · exact Or.inl h
      · exact Or.inr ((sphereQuotient_eq_point_iff m x).mpr h))
  exact goodPair_of_collar isClosed_singleton ⟨_, rfl⟩ hG

end CubeCollapse

/-! ### The projective plane, its line and its cube -/

section Plane

theorem lift3_ne_zero (v : Fin 2 → ℂ) (hv : v ≠ 0) : (![v 0, v 1, 0] : Fin 3 → ℂ) ≠ 0 := by
  intro h
  apply hv
  funext i
  fin_cases i
  · simpa using congrFun h 0
  · simpa using congrFun h 1

theorem hyperplaneVec_ne_zero (p : CP 1) : (![p.rep 0, p.rep 1, 0] : Fin 3 → ℂ) ≠ 0 :=
  lift3_ne_zero p.rep p.rep_nonzero

theorem hyperplane_mk (v : Fin 2 → ℂ) (hv : v ≠ 0) :
    Projectivization.mk ℂ ![(Projectivization.mk ℂ v hv).rep 0, (Projectivization.mk ℂ v hv).rep 1, 0]
      (hyperplaneVec_ne_zero _) = Projectivization.mk ℂ ![v 0, v 1, 0] (lift3_ne_zero v hv) := by
  obtain ⟨c, -, h⟩ := rep_projMk hv
  rw [projMk_eq_projMk_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [h] <;> ring

theorem continuous_hyperplane :
    Continuous (fun p : CP 1 => Projectivization.mk ℂ ![p.rep 0, p.rep 1, 0] (hyperplaneVec_ne_zero p)) := by
  rw [continuous_CP_iff]
  have : (fun p : CP 1 => Projectivization.mk ℂ ![p.rep 0, p.rep 1, 0] (hyperplaneVec_ne_zero p)) ∘
      Projectivization.mk' ℂ = fun v : {v : Fin 2 → ℂ // v ≠ 0} =>
        Projectivization.mk ℂ ![v.1 0, v.1 1, 0] (lift3_ne_zero v.1 v.2) := by
    funext v
    exact hyperplane_mk v.1 v.2
  rw [this]
  refine continuous_projMk ?_ _
  refine continuous_pi fun i => ?_
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    exact (continuous_apply 0).comp continuous_subtype_val
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact (continuous_apply 1).comp continuous_subtype_val
  · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
    exact continuous_const

theorem affineVec_ne_zero (z : Fin 2 → ℂ) : (![z 0, z 1, 1] : Fin 3 → ℂ) ≠ 0 := by
  intro h
  simpa using congrFun h 2

theorem continuous_affineVec : Continuous (fun z : Fin 2 → ℂ => (![z 0, z 1, 1] : Fin 3 → ℂ)) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]; exact continuous_apply 0
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]; exact continuous_apply 1
  · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]; exact continuous_const

/-- The real coordinates `2xᵢ - 1` of a cube point. -/
def cubeReal (x : Fin 4 → unitInterval) : Fin 4 → ℝ := fun i => 2 * (x i : ℝ) - 1

/-- The vector `[a₀ + a₁i : a₂ + a₃i : s]`. -/
def realVec (a : Fin 4 → ℝ) (s : ℝ) : Fin 3 → ℂ := ![⟨a 0, a 1⟩, ⟨a 2, a 3⟩, (s : ℂ)]

theorem cubeGauge_four (x : Fin 4 → unitInterval) :
    cubeGauge (n := 3) x = Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 4 => |2*(x i:ℝ)-1|) := rfl

theorem cubeVec_eq (x : Fin 4 → unitInterval) :
    (![((2*(x 0:ℝ)-1):ℂ)+((2*(x 1:ℝ)-1):ℂ)*Complex.I,
      ((2*(x 2:ℝ)-1):ℂ)+((2*(x 3:ℝ)-1):ℂ)*Complex.I,
      ((1-Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 4 => |2*(x i:ℝ)-1|) : ℝ):ℂ)] : Fin 3 → ℂ) =
      realVec (cubeReal x) (1 - cubeGauge (n := 3) x) := by
  funext i
  fin_cases i <;> simp [realVec, cubeReal, cubeGauge_four, Complex.ext_iff]

theorem realVec_ne_zero (a : Fin 4 → ℝ) (s : ℝ) (h : s ≠ 0 ∨ a ≠ 0) : realVec a s ≠ 0 := by
  intro e
  have h0 := congrFun e 0
  have h1 := congrFun e 1
  have h2 := congrFun e 2
  simp only [realVec, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, Complex.ext_iff,
    Complex.zero_re, Complex.zero_im] at h0 h1
  simp only [realVec, Matrix.cons_val, Pi.zero_apply, Complex.ofReal_eq_zero] at h2
  rcases h with h | h
  · exact h (by simpa using h2)
  · apply h
    funext i
    fin_cases i
    · exact h0.1
    · exact h0.2
    · simpa using h1.1
    · simpa using h1.2

theorem cubeVec_ne_zero (x : Fin 4 → unitInterval) :
    (![((2*(x 0:ℝ)-1):ℂ)+((2*(x 1:ℝ)-1):ℂ)*Complex.I,
      ((2*(x 2:ℝ)-1):ℂ)+((2*(x 3:ℝ)-1):ℂ)*Complex.I,
      ((1-Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 4 => |2*(x i:ℝ)-1|) : ℝ):ℂ)] : Fin 3 → ℂ) ≠ 0 := by
  rw [cubeVec_eq]
  apply realVec_ne_zero
  by_cases hg : cubeGauge (n := 3) x = 1
  · right
    intro h
    obtain ⟨i, hi⟩ := exists_cubeGauge (n := 3) x
    have := congrFun h i
    simp only [cubeReal, Pi.zero_apply] at this
    rw [this, hg] at hi
    norm_num at hi
  · left
    intro h
    exact hg (by linarith)

theorem continuous_cubeVec : Continuous (fun x : Fin 4 → unitInterval =>
    (![((2*(x 0:ℝ)-1):ℂ)+((2*(x 1:ℝ)-1):ℂ)*Complex.I,
      ((2*(x 2:ℝ)-1):ℂ)+((2*(x 3:ℝ)-1):ℂ)*Complex.I,
      ((1-Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 4 => |2*(x i:ℝ)-1|) : ℝ):ℂ)] : Fin 3 → ℂ)) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    fun_prop
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    fun_prop
  · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
    exact Complex.continuous_ofReal.comp (continuous_const.sub (continuous_cubeGauge (n := 3)))

end Plane

def projectiveHyperplane : C(CP 1,CP 2) :=
  ⟨fun p => Projectivization.mk ℂ ![p.rep 0,p.rep 1,0] (by exact hyperplaneVec_ne_zero p),by exact continuous_hyperplane⟩
def projectiveBasePoint : CP 1 := Projectivization.mk ℂ ![1,0] (by simp)
def projectiveAffinePlane : C((Fin 2 → ℂ),CP 2) :=
  ⟨fun z => Projectivization.mk ℂ ![z 0,z 1,1] (by exact affineVec_ne_zero z),by
    exact continuous_projMk continuous_affineVec affineVec_ne_zero⟩

def cubeProjectivePlane : C((Fin 4 → unitInterval),CP 2) :=
  ⟨fun x => Projectivization.mk ℂ
    ![((2*(x 0:ℝ)-1):ℂ)+((2*(x 1:ℝ)-1):ℂ)*Complex.I,
      ((2*(x 2:ℝ)-1):ℂ)+((2*(x 3:ℝ)-1):ℂ)*Complex.I,
      ((1-Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 4 => |2*(x i:ℝ)-1|) : ℝ):ℂ)]
    (by exact cubeVec_ne_zero x),by exact continuous_projMk continuous_cubeVec cubeVec_ne_zero⟩

/-! ### The line of the plane and the cube map -/

section PlaneGeometry

theorem mem_range_hyperplane_iff (q : CP 2) : q ∈ Set.range projectiveHyperplane ↔ q.rep 2 = 0 := by
  constructor
  · rintro ⟨p, rfl⟩
    show Projectivization.rep (Projectivization.mk ℂ (![p.rep 0, p.rep 1, 0] : Fin 3 → ℂ) _) 2 = 0
    rw [rep_projMk_eq_zero_iff]
    rfl
  · intro h
    have hv : (![q.rep 0, q.rep 1] : Fin 2 → ℂ) ≠ 0 := by
      intro e
      apply q.rep_nonzero
      funext i
      fin_cases i
      · simpa using congrFun e 0
      · simpa using congrFun e 1
      · exact h
    refine ⟨Projectivization.mk ℂ _ hv, ?_⟩
    show Projectivization.mk ℂ _ _ = q
    rw [hyperplane_mk]
    conv_rhs => rw [← projMk_rep q]
    rw [projMk_eq_projMk_iff]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h] <;> ring

theorem isClosed_line : IsClosed (Set.range projectiveHyperplane) :=
  (isCompact_range projectiveHyperplane.continuous).isClosed

instance fact_isClosed_line : Fact (IsClosed (Set.range projectiveHyperplane)) := ⟨isClosed_line⟩

theorem projectiveHyperplane_injective : Function.Injective projectiveHyperplane := by
  intro p q e
  change Projectivization.mk ℂ _ _ = Projectivization.mk ℂ _ _ at e
  rw [projMk_eq_projMk_iff] at e
  rw [← projMk_rep p, ← projMk_rep q, projMk_eq_projMk_iff]
  intro i j
  fin_cases i <;> fin_cases j
  · ring
  · simpa using e 0 1
  · simpa using e 1 0
  · ring

/-- The projective line onto the line of the plane. -/
def lineHomeo : CP 1 ≃ₜ Set.range projectiveHyperplane :=
  @Continuous.homeoOfEquivCompactToT2 _ _ _ _ _ _ (Equiv.ofInjective _ projectiveHyperplane_injective)
    (projectiveHyperplane.continuous.subtype_mk _)

theorem lineHomeo_apply (p : CP 1) : (lineHomeo p).1 = projectiveHyperplane p := rfl

theorem inclusion_comp_lineHomeo :
    (inclusion (Set.range projectiveHyperplane)).comp (lineHomeo : C(CP 1, _)) = projectiveHyperplane := by
  ext p; rfl

theorem cubePlane_eq (x : Fin 4 → unitInterval) :
    cubeProjectivePlane x = Projectivization.mk ℂ (realVec (cubeReal x) (1 - cubeGauge (n := 3) x))
      (by rw [← cubeVec_eq]; exact cubeVec_ne_zero x) := by
  show Projectivization.mk ℂ _ _ = _
  congr 1
  exact cubeVec_eq x

theorem realVec_two (a : Fin 4 → ℝ) (s : ℝ) : realVec a s 2 = (s : ℂ) := rfl

theorem cubePlane_mem_line_iff (x : Fin 4 → unitInterval) :
    cubeProjectivePlane x ∈ Set.range projectiveHyperplane ↔ x ∈ Cube.boundary (Fin 4) := by
  rw [mem_range_hyperplane_iff, cubePlane_eq, rep_projMk_eq_zero_iff, realVec_two,
    Complex.ofReal_eq_zero, sub_eq_zero, eq_comm]
  exact (mem_cubeBoundary_iff (n := 3) x).symm

theorem cubePlane_preimage :
    cubeProjectivePlane ⁻¹' Set.range projectiveHyperplane = Cube.boundary (Fin 4) := by
  ext x; exact cubePlane_mem_line_iff x

/-- Proportional vectors with nonzero last coordinates have proportional real parts. -/
theorem realVec_minor {a a' : Fin 4 → ℝ} {s s' : ℝ} (hv : realVec a s ≠ 0) (hv' : realVec a' s' ≠ 0)
    (e : Projectivization.mk ℂ (realVec a s) hv = Projectivization.mk ℂ (realVec a' s') hv') (j : Fin 4) :
    a j * s' = s * a' j := by
  rw [projMk_eq_projMk_iff] at e
  have e0 := e 0 2
  have e1 := e 1 2
  simp only [realVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.ext_iff,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at e0 e1
  fin_cases j
  · simpa using e0.1
  · simpa using e0.2
  · simpa using e1.1
  · simpa using e1.2

theorem cubePlane_fibre (x x' : Fin 4 → unitInterval) (e : cubeProjectivePlane x = cubeProjectivePlane x') :
    x = x' ∨ cubeProjectivePlane x ∈ Set.range projectiveHyperplane := by
  by_cases hg : cubeGauge (n := 3) x = 1
  · exact Or.inr ((cubePlane_mem_line_iff x).mpr ((mem_cubeBoundary_iff (n := 3) x).mpr hg))
  left
  have hg1 : cubeGauge (n := 3) x < 1 := lt_of_le_of_ne (cubeGauge_le_one x) hg
  have hg' : cubeGauge (n := 3) x' < 1 := by
    refine lt_of_le_of_ne (cubeGauge_le_one x') fun h => hg ?_
    rw [← mem_cubeBoundary_iff (n := 3), ← cubePlane_mem_line_iff, e, cubePlane_mem_line_iff,
      mem_cubeBoundary_iff (n := 3)]
    exact h
  rw [cubePlane_eq, cubePlane_eq] at e
  have hm := realVec_minor _ _ e
  set c := 1 - cubeGauge (n := 3) x with hc
  set c' := 1 - cubeGauge (n := 3) x' with hc'
  have hcpos : 0 < c := by linarith
  have hc'pos : 0 < c' := by linarith
  set l := c' / c with hl
  have hl0 : 0 ≤ l := div_nonneg hc'pos.le hcpos.le
  have hr : ∀ j, cubeReal x' j = cubeReal x j * l := fun j => by
    have := hm j
    rw [hl]; field_simp; linarith
  have hgl : cubeGauge (n := 3) x' = cubeGauge (n := 3) x * l := by
    have : ∀ j, |2 * (x' j : ℝ) - 1| = |2 * (x j : ℝ) - 1| * l := fun j => by
      have := hr j
      simp only [cubeReal] at this
      rw [this, abs_mul, abs_of_nonneg hl0]
    unfold cubeGauge
    simp only [this]
    exact sup'_mul_const _ _ _ hl0
  have hlc : l * c = c' := by rw [hl]; field_simp
  have hl1 : l = 1 := by
    have : l * (c + cubeGauge (n := 3) x) = 1 := by rw [mul_add, hlc, mul_comm, ← hgl, hc']; ring
    rw [hc] at this; simpa using this
  funext j
  apply Subtype.ext
  have := hr j
  simp only [cubeReal, hl1, mul_one] at this
  linarith

theorem half_mem {a D : ℝ} (hD : 0 < D) (h : |a| ≤ D) : (a / D + 1) / 2 ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 : |a / D| ≤ 1 := by rw [abs_div, abs_of_pos hD, div_le_one hD]; exact h
  have := abs_le.mp h1
  constructor <;> linarith [this.1, this.2]

/-- The real gauge `max |aᵢ|`. -/
def realGauge (a : Fin 4 → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i => |a i|)

theorem le_realGauge (a : Fin 4 → ℝ) (i : Fin 4) : |a i| ≤ realGauge a :=
  Finset.le_sup' (fun i => |a i|) (Finset.mem_univ i)

/-- The cube point `(aᵢ / D + 1)/2`, `D = s + max |aᵢ|`. -/
def cubePoint (a : Fin 4 → ℝ) (s : ℝ) (hD : 0 < s + realGauge a) (hs : 0 ≤ s) : Fin 4 → unitInterval :=
  fun i => ⟨(a i / (s + realGauge a) + 1) / 2, half_mem hD (by linarith [le_realGauge a i])⟩

theorem cubeReal_cubePoint (a : Fin 4 → ℝ) (s : ℝ) (hD : 0 < s + realGauge a) (hs : 0 ≤ s) (i : Fin 4) :
    cubeReal (cubePoint a s hD hs) i = a i * (s + realGauge a)⁻¹ := by
  simp only [cubeReal, cubePoint]; ring

theorem cubeGauge_cubePoint (a : Fin 4 → ℝ) (s : ℝ) (hD : 0 < s + realGauge a) (hs : 0 ≤ s) :
    cubeGauge (n := 3) (cubePoint a s hD hs) = realGauge a * (s + realGauge a)⁻¹ := by
  have : ∀ i, |2 * ((cubePoint a s hD hs i : unitInterval) : ℝ) - 1| = |a i| * (s + realGauge a)⁻¹ := fun i => by
    have := cubeReal_cubePoint a s hD hs i
    simp only [cubeReal] at this
    rw [this, abs_mul, abs_of_pos (inv_pos.mpr hD)]
  unfold cubeGauge
  simp only [this]
  exact sup'_mul_const _ _ _ (inv_pos.mpr hD).le

theorem cubePlane_cubePoint (a : Fin 4 → ℝ) (s : ℝ) (hD : 0 < s + realGauge a) (hs : 0 ≤ s)
    (hv : realVec a s ≠ 0) :
    cubeProjectivePlane (cubePoint a s hD hs) = Projectivization.mk ℂ (realVec a s) hv := by
  rw [cubePlane_eq, projMk_eq_projMk_iff]
  have hg := cubeGauge_cubePoint a s hD hs
  have hc : 1 - cubeGauge (n := 3) (cubePoint a s hD hs) = s * (s + realGauge a)⁻¹ := by
    rw [hg]; field_simp; ring
  have hr := cubeReal_cubePoint a s hD hs
  intro i j
  rw [hc]
  generalize (s + realGauge a)⁻¹ = t at hr ⊢
  fin_cases i <;> fin_cases j <;>
    simp [realVec, hr, Complex.ext_iff, Complex.mul_re, Complex.mul_im] <;> (try constructor) <;> ring

theorem realGauge_pos {a : Fin 4 → ℝ} (ha : a ≠ 0) : 0 < realGauge a := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
  exact lt_of_lt_of_le (abs_pos.mpr hi) (le_realGauge a i)

/-- The real coordinates of a pair of complex numbers. -/
def pairReal (u v : ℂ) : Fin 4 → ℝ := ![u.re, u.im, v.re, v.im]

theorem realVec_pairReal (u v : ℂ) (s : ℝ) : realVec (pairReal u v) s = ![u, v, (s : ℂ)] := by
  funext i
  fin_cases i <;> simp [realVec, pairReal]

theorem cubePlane_surjective : Function.Surjective cubeProjectivePlane := by
  intro q
  by_cases h2 : q.rep 2 = 0
  · have hne : pairReal (q.rep 0) (q.rep 1) ≠ 0 := by
      intro e
      apply q.rep_nonzero
      funext i
      fin_cases i
      · apply Complex.ext
        · simpa [pairReal] using congrFun e 0
        · simpa [pairReal] using congrFun e 1
      · apply Complex.ext
        · simpa [pairReal] using congrFun e 2
        · simpa [pairReal] using congrFun e 3
      · exact h2
    have hD : 0 < 0 + realGauge (pairReal (q.rep 0) (q.rep 1)) := by
      rw [zero_add]; exact realGauge_pos hne
    have hv : realVec (pairReal (q.rep 0) (q.rep 1)) 0 ≠ 0 := realVec_ne_zero _ _ (Or.inr hne)
    refine ⟨cubePoint _ 0 hD le_rfl, ?_⟩
    rw [cubePlane_cubePoint _ _ hD le_rfl hv]
    conv_rhs => rw [← projMk_rep q]
    rw [projMk_eq_projMk_iff, realVec_pairReal]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h2] <;> ring
  · set w := pairReal (q.rep 0 / q.rep 2) (q.rep 1 / q.rep 2)
    have hD : 0 < 1 + realGauge w := by
      have := le_trans (abs_nonneg _) (le_realGauge w 0); linarith
    have hv : realVec w 1 ≠ 0 := realVec_ne_zero _ _ (Or.inl one_ne_zero)
    refine ⟨cubePoint w 1 hD zero_le_one, ?_⟩
    rw [cubePlane_cubePoint _ _ hD zero_le_one hv]
    conv_rhs => rw [← projMk_rep q]
    rw [projMk_eq_projMk_iff, realVec_pairReal]
    intro i j
    fin_cases i <;> fin_cases j <;> simp <;> field_simp

theorem isCubeCollapse_plane :
    IsCubeCollapse ((quotientProjection (Set.range projectiveHyperplane)).comp cubeProjectivePlane) :=
  isCubeCollapse_quotient _ _ cubePlane_surjective cubePlane_preimage cubePlane_fibre

theorem isQuotientMap_cubePlane : IsQuotientMap cubeProjectivePlane :=
  IsClosedMap.isQuotientMap cubeProjectivePlane.continuous.isClosedMap cubeProjectivePlane.continuous
    cubePlane_surjective

theorem line_goodPair : GoodPair (Set.range projectiveHyperplane) := by
  obtain ⟨U, G, hG⟩ := collar_descend isQuotientMap_cubePlane cubePlane_preimage
    (isCollar_cube (n := 3)) cubePlane_fibre
  exact goodPair_of_collar isClosed_line ⟨_, ⟨projectiveBasePoint, rfl⟩⟩ hG

instance pathConnectedSpace_cube : PathConnectedSpace (Fin 4 → unitInterval) := by
  have : PathConnectedSpace unitInterval :=
    isPathConnected_iff_pathConnectedSpace.mp ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
  exact ⟨⟨0⟩, fun x y => ⟨Path.pi fun i => PathConnectedSpace.somePath (x i) (y i)⟩⟩

instance pathConnectedSpace_CP2 : PathConnectedSpace (CP 2) :=
  cubePlane_surjective.pathConnectedSpace cubeProjectivePlane.continuous

end PlaneGeometry

/-! ### The collapses of the line and of the plane -/

section Collapses

theorem squareProjectiveLine_eq (x : Fin 2 → unitInterval) :
    squareProjectiveLine x = squareLineMap ((x 0, x 1), ()) := by
  show squareProjectiveLine x = squareProjectiveLine (Hurewicz.DegreeTwo.squareCoordinates (x 0, x 1))
  congr 1
  funext i
  fin_cases i <;> simp [Hurewicz.DegreeTwo.squareCoordinates_zero, Hurewicz.DegreeTwo.squareCoordinates_one]

theorem squareProjectiveLine_eq_base_iff (x : Fin 2 → unitInterval) :
    squareProjectiveLine x = projectiveBasePoint ↔ x ∈ Cube.boundary (Fin 2) := by
  rw [squareProjectiveLine_eq, show projectiveBasePoint = lineBase from rfl, squareLineMap_eq_base_iff,
    ← mem_squareEdge_iff]
  show (x 0 = 0 ∨ x 0 = 1 ∨ x 1 = 0 ∨ x 1 = 1) ↔ ∃ i, x i = 0 ∨ x i = 1
  constructor
  · rintro (h | h | h | h)
    · exact ⟨0, Or.inl h⟩
    · exact ⟨0, Or.inr h⟩
    · exact ⟨1, Or.inl h⟩
    · exact ⟨1, Or.inr h⟩
  · rintro ⟨i, h⟩
    fin_cases i
    · rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases h with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))

theorem isCubeCollapse_line :
    IsCubeCollapse ((quotientProjection ({projectiveBasePoint} : Set (CP 1))).comp squareProjectiveLine) := by
  refine isCubeCollapse_quotient _ _ (fun p => ?_) ?_ (fun x x' e => ?_)
  · obtain ⟨⟨⟨s, t⟩, u⟩, rfl⟩ := squareLineMap_surjective p
    refine ⟨![s, t], ?_⟩
    rw [squareProjectiveLine_eq]
    rfl
  · ext x
    exact squareProjectiveLine_eq_base_iff x
  · rw [squareProjectiveLine_eq, squareProjectiveLine_eq] at e
    rw [squareProjectiveLine_eq]
    rcases squareLineMap_fibre _ _ e with h | h
    · left
      have h1 := congrArg (fun p => p.1.1) h
      have h2 := congrArg (fun p => p.1.2) h
      simp only at h1 h2
      funext i
      fin_cases i
      · exact h1
      · exact h2
    · exact Or.inr h

instance fact_isClosed_base : Fact (IsClosed ({projectiveBasePoint} : Set (CP 1))) := ⟨isClosed_singleton⟩

/-- `ℙ¹/[1 : 0] ≅ S²`. -/
def lineSphereHomeo : QuotientPair ({projectiveBasePoint} : Set (CP 1)) ≃ₜ SphereHomology.UnitSphere 2 :=
  cubeCollapseHomeo _ (SphereCube.quotient 2) isCubeCollapse_line (isCubeCollapse_sphere 1)

/-- `ℙ²/ℙ¹ ≅ S⁴`. -/
def planeSphereHomeo : QuotientPair (Set.range projectiveHyperplane) ≃ₜ SphereHomology.UnitSphere 4 :=
  cubeCollapseHomeo _ (SphereCube.quotient 4) isCubeCollapse_plane (isCubeCollapse_sphere 3)

theorem planeSphereHomeo_mk (x : Fin 4 → unitInterval) :
    planeSphereHomeo (Quotient.mk _ (cubeProjectivePlane x)) = SphereCube.quotient 4 x :=
  cubeCollapseHomeo_apply _ _ isCubeCollapse_plane (isCubeCollapse_sphere 3) x

theorem interior_gauge_lt {x : Fin 4 → unitInterval} (hx : x ∉ Cube.boundary (Fin 4)) :
    cubeGauge (n := 3) x < 1 :=
  lt_of_le_of_ne (cubeGauge_le_one x) fun h => hx ((mem_cubeBoundary_iff (n := 3) x).mpr h)

/-- The complex number `a + bi`. -/
def cpx (a b : ℝ) : ℂ := (a : ℂ) + (b : ℂ) * Complex.I

@[simp] theorem cpx_re (a b : ℝ) : (cpx a b).re = a := by simp [cpx]
@[simp] theorem cpx_im (a b : ℝ) : (cpx a b).im = b := by simp [cpx]

/-- The real affine coordinates `(2xᵢ - 1)/(1 - g)` of an interior cube point. -/
def interiorReal (x : ((Cube.boundary (Fin 4))ᶜ : Set (Fin 4 → unitInterval))) (j : Fin 4) : ℝ :=
  cubeReal x.1 j / (1 - cubeGauge (n := 3) x.1)

/-- The affine coordinates `[z₀ : z₁ : 1]` of an interior cube point. -/
def interiorAffine (x : ((Cube.boundary (Fin 4))ᶜ : Set (Fin 4 → unitInterval))) : Fin 2 → ℂ :=
  ![cpx (interiorReal x 0) (interiorReal x 1), cpx (interiorReal x 2) (interiorReal x 3)]

theorem affine_hD (z : Fin 2 → ℂ) : 0 < 1 + realGauge (pairReal (z 0) (z 1)) := by
  have := le_trans (abs_nonneg _) (le_realGauge (pairReal (z 0) (z 1)) 0); linarith

/-- The interior cube point of an affine point. -/
def affineCube (z : Fin 2 → ℂ) : Fin 4 → unitInterval :=
  cubePoint (pairReal (z 0) (z 1)) 1 (affine_hD z) zero_le_one

theorem affineCube_gauge_lt (z : Fin 2 → ℂ) : cubeGauge (n := 3) (affineCube z) < 1 := by
  rw [affineCube, cubeGauge_cubePoint, ← div_eq_mul_inv, div_lt_one (affine_hD z)]
  linarith

theorem affineCube_not_mem (z : Fin 2 → ℂ) : affineCube z ∉ Cube.boundary (Fin 4) := fun h =>
  (affineCube_gauge_lt z).ne ((mem_cubeBoundary_iff (n := 3) _).mp h)

theorem continuous_pairReal : Continuous (fun z : Fin 2 → ℂ => pairReal (z 0) (z 1)) := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp only [pairReal] <;> simp <;> fun_prop

theorem continuous_realGauge : Continuous realGauge := by
  unfold realGauge
  exact Continuous.finset_sup'_apply _ fun i _ => by fun_prop

/-- The interior of the four-cube is the affine plane. -/
def interiorAffineHomeo : ((Cube.boundary (Fin 4))ᶜ : Set (Fin 4 → unitInterval)) ≃ₜ (Fin 2 → ℂ) where
  toFun := interiorAffine
  invFun z := ⟨affineCube z, affineCube_not_mem z⟩
  left_inv x := by
    obtain ⟨x, hx⟩ := x
    apply Subtype.ext
    have hc : 0 < 1 - cubeGauge (n := 3) x := by linarith [interior_gauge_lt hx]
    have ha : pairReal (interiorAffine ⟨x, hx⟩ 0) (interiorAffine ⟨x, hx⟩ 1) =
        fun j => cubeReal x j * (1 - cubeGauge (n := 3) x)⁻¹ := by
      funext j
      fin_cases j <;> simp [pairReal, interiorAffine, interiorReal, div_eq_mul_inv]
    have hG : realGauge (fun j => cubeReal x j * (1 - cubeGauge (n := 3) x)⁻¹) =
        cubeGauge (n := 3) x * (1 - cubeGauge (n := 3) x)⁻¹ := by
      have : ∀ j, |cubeReal x j * (1 - cubeGauge (n := 3) x)⁻¹| =
          |cubeReal x j| * (1 - cubeGauge (n := 3) x)⁻¹ := fun j => by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hc)]
      unfold realGauge
      simp only [this]
      exact sup'_mul_const _ _ _ (inv_pos.mpr hc).le
    funext j
    apply Subtype.ext
    have h1 := cubeReal_cubePoint (pairReal (interiorAffine ⟨x, hx⟩ 0) (interiorAffine ⟨x, hx⟩ 1)) 1
      (affine_hD _) zero_le_one j
    have h2 : cubeReal (affineCube (interiorAffine ⟨x, hx⟩)) j = cubeReal x j := by
      rw [affineCube, h1]
      simp only [ha, hG]
      field_simp
      ring
    simp only [cubeReal] at h2
    linarith
  right_inv z := by
    have hD := affine_hD z
    have hr := cubeReal_cubePoint (pairReal (z 0) (z 1)) 1 hD zero_le_one
    have hg := cubeGauge_cubePoint (pairReal (z 0) (z 1)) 1 hD zero_le_one
    have hc : 1 - cubeGauge (n := 3) (affineCube z) = (1 + realGauge (pairReal (z 0) (z 1)))⁻¹ := by
      rw [affineCube, hg]; field_simp; ring
    have hq : ∀ j, cubeReal (affineCube z) j / (1 - cubeGauge (n := 3) (affineCube z)) =
        pairReal (z 0) (z 1) j := fun j => by
      rw [hc, affineCube, hr]; field_simp
    funext j
    fin_cases j
    · apply Complex.ext
      · simpa [interiorAffine, interiorReal, pairReal] using hq 0
      · simpa [interiorAffine, interiorReal, pairReal] using hq 1
    · apply Complex.ext
      · simpa [interiorAffine, interiorReal, pairReal] using hq 2
      · simpa [interiorAffine, interiorReal, pairReal] using hq 3
  continuous_toFun := by
    have hc : ∀ x : ((Cube.boundary (Fin 4))ᶜ : Set (Fin 4 → unitInterval)),
        1 - cubeGauge (n := 3) x.1 ≠ 0 := fun x => by linarith [interior_gauge_lt x.2]
    have hg : Continuous fun x : ((Cube.boundary (Fin 4))ᶜ : Set (Fin 4 → unitInterval)) =>
        1 - cubeGauge (n := 3) x.1 := continuous_const.sub (continuous_cubeGauge.comp continuous_subtype_val)
    have hr : ∀ j, Continuous fun x : ((Cube.boundary (Fin 4))ᶜ : Set (Fin 4 → unitInterval)) =>
        interiorReal x j := fun j => by
      refine Continuous.div ?_ hg hc
      exact (continuous_const.mul (continuous_subtype_val.comp
        ((continuous_apply j).comp continuous_subtype_val))).sub continuous_const
    refine continuous_pi fun i => ?_
    fin_cases i
    · simp only [interiorAffine, cpx, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      exact (Complex.continuous_ofReal.comp (hr 0)).add
        ((Complex.continuous_ofReal.comp (hr 1)).mul continuous_const)
    · simp only [interiorAffine, cpx, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact (Complex.continuous_ofReal.comp (hr 2)).add
        ((Complex.continuous_ofReal.comp (hr 3)).mul continuous_const)
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => Continuous.subtype_mk ?_ _) _
    have hD : ∀ z : Fin 2 → ℂ, 1 + realGauge (pairReal (z 0) (z 1)) ≠ 0 := fun z => (affine_hD z).ne'
    exact (((continuous_apply i).comp continuous_pairReal).div
      (continuous_const.add (continuous_realGauge.comp continuous_pairReal)) hD |>.add continuous_const).div_const _

theorem cubePlane_affineCube (z : Fin 2 → ℂ) : cubeProjectivePlane (affineCube z) = projectiveAffinePlane z := by
  rw [affineCube, cubePlane_cubePoint _ _ _ _ (realVec_ne_zero _ _ (Or.inl one_ne_zero))]
  show _ = Projectivization.mk ℂ _ _
  congr 1

/-- The collapse of the cube boundary onto the point at infinity of the affine plane. -/
def affineCollapse : C(Fin 4 → unitInterval, OnePoint (Fin 2 → ℂ)) :=
  (interiorAffineHomeo.onePointCongr : C(OnePoint _, OnePoint (Fin 2 → ℂ))).comp
    (OnePointCollapse.collapseMap (Cube.boundary (Fin 4)) (Hurewicz.CubeSphere.isClosed_cubeBoundaryN 4))

theorem isCubeCollapse_affine : IsCubeCollapse affineCollapse := by
  refine ⟨interiorAffineHomeo.onePointCongr.surjective.comp
    (OnePointCollapse.collapse_surjective _ ⟨0, 0, Or.inl rfl⟩), fun x x' => ?_⟩
  show interiorAffineHomeo.onePointCongr (OnePointCollapse.collapse _ x) =
    interiorAffineHomeo.onePointCongr (OnePointCollapse.collapse _ x') ↔ _
  rw [interiorAffineHomeo.onePointCongr.injective.eq_iff, OnePointCollapse.collapse_eq_iff]

theorem affineCollapse_affineCube (z : Fin 2 → ℂ) : affineCollapse (affineCube z) = OnePoint.some z := by
  show interiorAffineHomeo.onePointCongr (OnePointCollapse.collapse _ (affineCube z)) = _
  rw [OnePointCollapse.collapse_of_not_mem _ (affineCube_not_mem z)]
  exact congrArg OnePoint.some (interiorAffineHomeo.apply_symm_apply z)

end Collapses

theorem projective_goodPairs : GoodPair ({projectiveBasePoint} : Set (CP 1)) ∧ GoodPair (Set.range projectiveHyperplane) :=
  ⟨lineBase_goodPair, line_goodPair⟩

def projectiveLineQuotientSphere : QuotientPair ({projectiveBasePoint} : Set (CP 1)) ≃ₜ SphereHomology.UnitSphere 2 :=
  lineSphereHomeo
def projectivePlaneQuotientSphere : QuotientPair (Set.range projectiveHyperplane) ≃ₜ SphereHomology.UnitSphere 4 :=
  planeSphereHomeo
def projectivePlaneQuotientAffine : QuotientPair (Set.range projectiveHyperplane) ≃ₜ OnePoint (Fin 2 → ℂ) :=
  cubeCollapseHomeo _ affineCollapse isCubeCollapse_plane isCubeCollapse_affine
theorem projectivePlaneQuotientAffine_chart (z : Fin 2 → ℂ) :
  projectivePlaneQuotientAffine (Quotient.mk _ (projectiveAffinePlane z)) = OnePoint.some z := by
  rw [← cubePlane_affineCube, ← affineCollapse_affineCube]
  exact cubeCollapseHomeo_apply _ _ isCubeCollapse_plane isCubeCollapse_affine (affineCube z)


/-! ### Exact sequences of pairs -/

section PairSequence

variable {X : Type} [TopologicalSpace X] (A : Set X)

/-- The projection `H_n(X) → H_n(X, A)`. -/
abbrev pairProjection (n : ℕ) : H X n →ₗ[ℤ] HR A n := homologyLinearMap (relativeSequence A).g n

theorem pair_exact' (n : ℕ) (y : H X n) :
    pairProjection A n y = 0 ↔ ∃ b, Hmap (inclusion A) n b = y :=
  (SetLike.ext_iff.mp (exact_at_middleHomology (relativeSequence_shortExact A) n) y).symm

theorem pairInclusion_injective (n : ℕ) (h : Subsingleton (HR A (n+1))) :
    Function.Injective (Hmap (inclusion A) n) := by
  rw [← LinearMap.ker_eq_bot]
  show LinearMap.ker (homologyLinearMap (relativeSequence A).f n) = ⊥
  rw [← exact_at_leftHomology (relativeSequence_shortExact A) n, LinearMap.range_eq_bot]
  have : Subsingleton ((relativeSequence A).X₃.homology (n+1)) := h
  refine LinearMap.ext fun a => ?_
  rw [Subsingleton.elim a 0, map_zero]
  rfl

theorem pairProjection_surjective (n : ℕ) (h : Subsingleton (H A n)) :
    Function.Surjective (pairProjection A (n+1)) := by
  rw [← LinearMap.range_eq_top]
  show LinearMap.range (homologyLinearMap (relativeSequence A).g (n+1)) = ⊤
  have : Subsingleton ((relativeSequence A).X₁.homology n) := h
  rw [exact_at_rightHomology (relativeSequence_shortExact A) n]
  ext a
  simp only [LinearMap.mem_ker, Submodule.mem_top, iff_true]
  exact Subsingleton.elim _ _

theorem pairProjection_injective (n : ℕ) (h : Subsingleton (H A n)) :
    Function.Injective (pairProjection A n) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro y hy
  obtain ⟨b, rfl⟩ := (pair_exact' A n y).mp hy
  rw [Subsingleton.elim b 0, map_zero]

/-- `H_n(A) ≅ H_n(X)` when the neighbouring relative groups vanish. -/
def pairInclusionEquiv (n : ℕ) (h1 : Subsingleton (HR A (n+1))) (h0 : Subsingleton (HR A n)) :
    H A n ≃ₗ[ℤ] H X n :=
  LinearEquiv.ofBijective (Hmap (inclusion A) n) ⟨pairInclusion_injective A n h1, fun y =>
    (pair_exact' A n y).mp (Subsingleton.elim _ _)⟩

/-- `H_{n+1}(X) ≅ H_{n+1}(X, A)` when the neighbouring groups of `A` vanish. -/
def pairProjectionEquiv (n : ℕ) (h1 : Subsingleton (H A (n+1))) (h0 : Subsingleton (H A n)) :
    H X (n+1) ≃ₗ[ℤ] HR A (n+1) :=
  LinearEquiv.ofBijective (pairProjection A (n+1))
    ⟨pairProjection_injective A (n+1) h1, pairProjection_surjective A n h0⟩

theorem pair_subsingleton (n : ℕ) (h1 : Subsingleton (H A n)) (h2 : Subsingleton (HR A n)) :
    Subsingleton (H X n) := by
  have hz : ∀ y : H X n, y = 0 := fun y => by
    obtain ⟨b, rfl⟩ := (pair_exact' A n y).mp (Subsingleton.elim _ _)
    rw [Subsingleton.elim b 0, map_zero]
  exact ⟨fun y y' => by rw [hz y, hz y']⟩

end PairSequence

section PointPair

variable {Y : Type} [TopologicalSpace Y] (y₀ : Y)

theorem point_inclusion_injective (n : ℕ) : Function.Injective (Hmap (inclusion ({y₀} : Set Y)) n) := by
  have h : (constIntoPoint y₀).comp (inclusion ({y₀} : Set Y)) = ContinuousMap.id _ := by
    ext a; exact congrArg Subtype.val (Subtype.ext a.2.symm : (⟨y₀, rfl⟩ : ({y₀} : Set Y)) = a)
  intro a b e
  have := congrArg (Hmap (constIntoPoint y₀) n) e
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← SingularHomology.singularHomologyMap_comp, h,
    SingularHomology.singularHomologyMap_id] at this
  exact this

theorem point_relative_one (h : Subsingleton (H Y 1)) : Subsingleton (HR ({y₀} : Set Y) 1) := by
  have hS := relativeSequence_shortExact ({y₀} : Set Y)
  have hδ : ∀ a, connectingMap hS 0 a = 0 := fun a => by
    have hm : connectingMap hS 0 a ∈ LinearMap.ker (homologyLinearMap (relativeSequence ({y₀} : Set Y)).f 0) := by
      rw [← exact_at_leftHomology hS 0]; exact ⟨a, rfl⟩
    rw [LinearMap.mem_ker] at hm
    exact point_inclusion_injective y₀ 0 (hm.trans (map_zero _).symm)
  have hsurj : Function.Surjective (pairProjection ({y₀} : Set Y) 1) := by
    rw [← LinearMap.range_eq_top]
    show LinearMap.range (homologyLinearMap (relativeSequence ({y₀} : Set Y)).g (0+1)) = ⊤
    rw [exact_at_rightHomology hS 0]
    ext a
    simp [hδ a]
  exact hsurj.subsingleton

/-- `H_{n+2}(Y) ≅ H_{n+2}(Y, y₀)`. -/
def pointProjectionEquiv (n : ℕ) : H Y (n+2) ≃ₗ[ℤ] HR ({y₀} : Set Y) (n+2) :=
  pairProjectionEquiv _ (n+1) (SingularHomology.contractible_homology_subsingleton _ _ (by omega))
    (SingularHomology.contractible_homology_subsingleton _ _ (by omega))

end PointPair

/-- A collapse of a good pair onto a good pair is an isomorphism on relative homology. -/
theorem relativeMap_bijective_of_collapse {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [T2Space Y] (f : C(X, Y)) (A : Set X) (B : Set Y)
    (hA : GoodPair A) (hB : GoodPair B) (hpre : f ⁻¹' B = A) (hsurj : Function.Surjective f)
    (hinj : ∀ x x', f x = f x' → x = x' ∨ f x ∈ B) (h : Set.MapsTo f A B) (n : ℕ) :
    Function.Bijective (relativeMap f A B h n) := by
  have hn := goodPairReducedEquiv_natural f A B hA hB h n
  have hR : Function.Bijective (RHmap (quotientPairMap f A B h) n) :=
    RHmap_bijective_of_homeomorph _ (quotientPairHomeo f A B hB.1 hpre hsurj hinj) (fun w => by
      obtain ⟨x, rfl⟩ := quotientProjection_surjective w
      rfl) n
  have : (relativeMap f A B h n) =
      (goodPairReducedEquiv _ hB n).symm ∘ (RHmap (quotientPairMap f A B h) n) ∘
        (goodPairReducedEquiv _ hA n) := by
    funext a
    simp only [Function.comp_apply]
    rw [← hn, LinearEquiv.symm_apply_apply]
  rw [this]
  exact (goodPairReducedEquiv _ hB n).symm.bijective.comp (hR.comp (goodPairReducedEquiv _ _ n).bijective)

/-! ### The top class of the four-sphere -/

/-- The cube class of the four-sphere is a generator. -/
theorem sphereFour_unit :
    SphereHomology.unitSphereHomologyTopEquiv 3 (Hurewicz.cubeHomologyClass (SphereCube.quotientLoop 4)) *
      SphereHomology.unitSphereHomologyTopEquiv 3 (Hurewicz.cubeHomologyClass (SphereCube.quotientLoop 4)) = 1 := by
  have : SimplyConnectedSpace (SphereCube.Sphere 4) := EuclideanSphere.simplyConnectedSpace 2
  have hpi : ∀ j, 2 ≤ j → j < 1 + 3 → Subsingleton (π_ j (SphereCube.Sphere 4) (SphereCube.point 4)) :=
    fun j hj hjn => Hurewicz.sphere_pi_subsingleton_of_lt 4 j hj hjn _
  let hE := Hurewicz.hurewiczLinearEquiv (m := 1) (SphereCube.point 4) hpi
  set e := SphereHomology.unitSphereHomologyTopEquiv 3
  set c := Hurewicz.cubeHomologyClass (SphereCube.quotientLoop 4)
  set g0 := e.symm 1 with hg0
  obtain ⟨p, hp⟩ : ∃ p : GenLoop (Fin 4) (SphereCube.Sphere 4) (SphereCube.point 4),
      Hurewicz.cubeHomologyClass p = g0 := by
    refine Quotient.inductionOn (motive := fun a => hE (Additive.ofMul a) = g0 →
      ∃ p : GenLoop (Fin 4) (SphereCube.Sphere 4) (SphereCube.point 4), Hurewicz.cubeHomologyClass p = g0)
      (Additive.toMul (hE.symm g0)) (fun p hp => ⟨p, ?_⟩) (hE.apply_symm_apply g0)
    rw [← Hurewicz.hurewiczMap_representative]
    exact hp
  have hfac : Hmap (SphereCube.factorMap (by norm_num) p) 4 c = Hurewicz.cubeHomologyClass p :=
    SphereCube.factor_cubeHomologyClass_cycle (m := 2) p
  have hc : c = (e c) • g0 := by
    rw [hg0, ← map_zsmul e.symm, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
  have h1 : g0 = (e c) • Hmap (SphereCube.factorMap (by norm_num) p) 4 g0 := by
    rw [← map_zsmul, ← hc, hfac, hp]
  have h2 : (1 : ℤ) = e c * e (Hmap (SphereCube.factorMap (by norm_num) p) 4 g0) := by
    have := congrArg e h1
    rwa [map_zsmul, smul_eq_mul, hg0, LinearEquiv.apply_symm_apply] at this
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' h2.symm with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> norm_num

/-! ### The homology of the projective plane -/

section PlaneHomology

theorem isCubeCollapse_squareLine : IsCubeCollapse squareProjectiveLine := by
  refine ⟨fun p => ?_, fun x x' => ⟨fun e => ?_, ?_⟩⟩
  · obtain ⟨⟨⟨s, t⟩, u⟩, rfl⟩ := squareLineMap_surjective p
    exact ⟨![s, t], by rw [squareProjectiveLine_eq]; rfl⟩
  · have e' := e
    rw [squareProjectiveLine_eq, squareProjectiveLine_eq] at e'
    rcases squareLineMap_fibre _ _ e' with h | h
    · left
      have h1 := congrArg (fun p => p.1.1) h
      have h2 := congrArg (fun p => p.1.2) h
      simp only at h1 h2
      funext i
      fin_cases i
      · exact h1
      · exact h2
    · right
      have hb : squareProjectiveLine x = projectiveBasePoint := by rw [squareProjectiveLine_eq]; exact h
      exact ⟨(squareProjectiveLine_eq_base_iff x).mp hb, (squareProjectiveLine_eq_base_iff x').mp (e ▸ hb)⟩
  · rintro (rfl | ⟨h, h'⟩)
    · rfl
    · rw [(squareProjectiveLine_eq_base_iff x).mpr h, (squareProjectiveLine_eq_base_iff x').mpr h']

/-- `ℙ¹ ≅ S²`. -/
def projectiveLineSphere : CP 1 ≃ₜ SphereHomology.UnitSphere 2 :=
  cubeCollapseHomeo _ (SphereCube.quotient 2) isCubeCollapse_squareLine (isCubeCollapse_sphere 1)

theorem line_subsingleton (n : ℕ) (h0 : n ≠ 0) (h2 : n ≠ 2) :
    Subsingleton (H (Set.range projectiveHyperplane) n) := by
  have := SphereHomology.unitSphere_homology_subsingleton 1 n h0 h2
  exact (SingularHomology.homeomorphHomologyEquiv (lineHomeo.symm.trans projectiveLineSphere) n).injective.subsingleton

/-- The collapse `ℙ² → ℙ²/ℙ¹ ≅ S⁴`. -/
def planeCollapse : C(CP 2, SphereHomology.UnitSphere 4) :=
  (planeSphereHomeo : C(QuotientPair (Set.range projectiveHyperplane), SphereHomology.UnitSphere 4)).comp
    (quotientProjection (Set.range projectiveHyperplane))

theorem planeCollapse_cube (x : Fin 4 → unitInterval) :
    planeCollapse (cubeProjectivePlane x) = SphereCube.quotient 4 x :=
  planeSphereHomeo_mk x

theorem planeCollapse_comp : planeCollapse.comp cubeProjectivePlane = SphereCube.quotient 4 :=
  ContinuousMap.ext planeCollapse_cube

theorem planeCollapse_eq_point_iff (q : CP 2) :
    planeCollapse q = SphereCube.point 4 ↔ q ∈ Set.range projectiveHyperplane := by
  obtain ⟨x, rfl⟩ := cubePlane_surjective q
  rw [planeCollapse_cube]
  exact (sphereQuotient_eq_point_iff 3 x).trans (cubePlane_mem_line_iff x).symm

theorem planeCollapse_preimage :
    planeCollapse ⁻¹' {SphereCube.point 4} = Set.range projectiveHyperplane := by
  ext q; exact planeCollapse_eq_point_iff q

theorem planeCollapse_mapsTo :
    Set.MapsTo planeCollapse (Set.range projectiveHyperplane) {SphereCube.point 4} := fun q hq =>
  (planeCollapse_eq_point_iff q).mpr hq

theorem planeCollapse_surjective : Function.Surjective planeCollapse := fun w => by
  obtain ⟨x, rfl⟩ := SphereCube.quotient_surjective (by norm_num : 0 < 4) w
  exact ⟨_, planeCollapse_cube x⟩

theorem planeCollapse_fibre (q q' : CP 2) (e : planeCollapse q = planeCollapse q') :
    q = q' ∨ planeCollapse q ∈ ({SphereCube.point 4} : Set (SphereHomology.UnitSphere 4)) := by
  obtain ⟨x, rfl⟩ := cubePlane_surjective q
  obtain ⟨x', rfl⟩ := cubePlane_surjective q'
  rw [planeCollapse_cube, planeCollapse_cube] at e
  rcases (SphereCube.quotient_eq_iff 4 x x').mp e with rfl | ⟨h, -⟩
  · exact Or.inl rfl
  · right
    rw [planeCollapse_cube]
    exact (sphereQuotient_eq_point_iff 3 x).mpr h

/-- `H_n(ℙ², ℙ¹) ≅ H_n(S⁴, pt)`. -/
def planeRelEquiv (n : ℕ) :
    HR (Set.range projectiveHyperplane) n ≃ₗ[ℤ] HR ({SphereCube.point 4} : Set (SphereHomology.UnitSphere 4)) n :=
  LinearEquiv.ofBijective _ (relativeMap_bijective_of_collapse planeCollapse _ _ line_goodPair
    (spherePoint_goodPair 3) planeCollapse_preimage planeCollapse_surjective planeCollapse_fibre
    planeCollapse_mapsTo n)

theorem planeRel_one : Subsingleton (HR (Set.range projectiveHyperplane) 1) := by
  have : Subsingleton (HR ({SphereCube.point 4} : Set (SphereHomology.UnitSphere 4)) 1) :=
    point_relative_one _ (SphereHomology.unitSphere_homology_subsingleton 3 1 (by norm_num) (by norm_num))
  exact (planeRelEquiv 1).injective.subsingleton

theorem planeRel_high (k : ℕ) (hk : k + 2 ≠ 4) : Subsingleton (HR (Set.range projectiveHyperplane) (k + 2)) := by
  have := SphereHomology.unitSphere_homology_subsingleton 3 (k + 2) (by omega) hk
  have : Subsingleton (HR ({SphereCube.point 4} : Set (SphereHomology.UnitSphere 4)) (k + 2)) :=
    (pointProjectionEquiv (SphereCube.point 4) k).symm.injective.subsingleton
  exact (planeRelEquiv (k + 2)).injective.subsingleton

theorem cube_relative_cycle : ((RelativeComplex (Cube.boundary (Fin 4))).d 4 (4-1)).hom
    (((cokernel.π (SingularChains.singularChainMap (inclusion (Cube.boundary (Fin 4))))).f 4).hom
      (Hurewicz.fundamentalCubeChain 4)) = 0 := by
  have hs := Hurewicz.fundamentalCubeChain_boundary_supported 3
  rw [← subtypeInclusion_chain_range] at hs
  obtain ⟨z, hz⟩ := LinearMap.mem_range.mp hs
  exact relative_cycle_of_boundary _ 3 _ z hz

theorem cube_mapsTo : Set.MapsTo cubeProjectivePlane (Cube.boundary (Fin 4)) (Set.range projectiveHyperplane) :=
  fun x hx => (cubePlane_mem_line_iff x).mpr hx

theorem plane_relative_cycle : ((RelativeComplex (Set.range projectiveHyperplane)).d 4 (4-1)).hom
    (((cokernel.π (SingularChains.singularChainMap (inclusion (Set.range projectiveHyperplane)))).f 4).hom
      (SingularChains.inducedChain cubeProjectivePlane 4 (Hurewicz.fundamentalCubeChain 4))) = 0 :=
  (relativeMap_relativeClass cubeProjectivePlane _ _ cube_mapsTo 4 _ cube_relative_cycle).choose

/-- `H₄(ℙ²) ≅ H₄(ℙ², ℙ¹)`. -/
def planeTopEquiv : H (CP 2) 4 ≃ₗ[ℤ] HR (Set.range projectiveHyperplane) 4 :=
  pairProjectionEquiv _ 3 (line_subsingleton 4 (by norm_num) (by norm_num))
    (line_subsingleton 3 (by norm_num) (by norm_num))

/-- `H₂(ℙ¹) ≅ H₂(ℙ²)`. -/
def planeLineEquiv : H (Set.range projectiveHyperplane) 2 ≃ₗ[ℤ] H (CP 2) 2 :=
  pairInclusionEquiv _ 2 (planeRel_high 1 (by norm_num)) (planeRel_high 0 (by norm_num))

theorem plane_subsingleton (n : ℕ) (h0 : n ≠ 0) (h2 : n ≠ 2) (h4 : n ≠ 4) : Subsingleton (H (CP 2) n) := by
  refine pair_subsingleton (Set.range projectiveHyperplane) n (line_subsingleton n h0 h2) ?_
  rcases n with _ | _ | k
  · exact absurd rfl h0
  · exact planeRel_one
  · exact planeRel_high k h4

/-- The relative top class: the pushed fundamental cube. -/
def planeTopRel : HR (Set.range projectiveHyperplane) 4 :=
  relativeClass _ 4 (SingularChains.inducedChain cubeProjectivePlane 4 (Hurewicz.fundamentalCubeChain 4))
    plane_relative_cycle

/-- `H₄(S⁴) ≅ H₄(S⁴, pt)`. -/
def sphereTopEquiv : H (SphereHomology.UnitSphere 4) 4 ≃ₗ[ℤ]
    HR ({SphereCube.point 4} : Set (SphereHomology.UnitSphere 4)) 4 :=
  pointProjectionEquiv (SphereCube.point 4) 2

theorem sphere_projection_cube (h) :
    sphereTopEquiv (Hurewicz.cubeHomologyClass (SphereCube.quotientLoop 4)) =
      relativeClass ({SphereCube.point 4} : Set (SphereHomology.UnitSphere 4)) 4
        (SingularChains.inducedChain (SphereCube.quotient 4) 4 (Hurewicz.fundamentalCubeChain 4)) h := by
  show (HomologicalComplex.homologyMap (cokernel.π (SingularChains.singularChainMap
    (inclusion ({SphereCube.point 4} : Set (SphereHomology.UnitSphere 4))))) 4).hom
      (ModuleHomology.cycleClass _ 4 _) = _
  rw [ModuleHomology.homologyMap_cycleClass]
  apply congrArg
  apply Subtype.ext
  rw [ModuleHomology.mapCycles_val]
  rfl

theorem planeRel_topRel : ∃ h, planeRelEquiv 4 planeTopRel =
    relativeClass ({SphereCube.point 4} : Set (SphereHomology.UnitSphere 4)) 4
      (SingularChains.inducedChain (SphereCube.quotient 4) 4 (Hurewicz.fundamentalCubeChain 4)) h := by
  obtain ⟨h, e⟩ := relativeMap_relativeClass planeCollapse _ _ planeCollapse_mapsTo 4 _ plane_relative_cycle
  have hch : SingularChains.inducedChain planeCollapse 4
      (SingularChains.inducedChain cubeProjectivePlane 4 (Hurewicz.fundamentalCubeChain 4)) =
      SingularChains.inducedChain (SphereCube.quotient 4) 4 (Hurewicz.fundamentalCubeChain 4) := by
    rw [inducedChain_comp_apply, planeCollapse_comp]
  have h' := hch ▸ h
  exact ⟨h', e.trans (relativeClass_congr _ 4 hch h h')⟩

/-- The unit `±1` normalizing the top class. -/
def topSign : ℤˣ :=
  ⟨SphereHomology.unitSphereHomologyTopEquiv 3 (Hurewicz.cubeHomologyClass (SphereCube.quotientLoop 4)),
    SphereHomology.unitSphereHomologyTopEquiv 3 (Hurewicz.cubeHomologyClass (SphereCube.quotientLoop 4)),
    sphereFour_unit, sphereFour_unit⟩

/-- The degree-four coordinate. -/
def planeTopCoordinate : H (CP 2) 4 ≃ₗ[ℤ] ℤ :=
  planeTopEquiv.trans ((planeRelEquiv 4).trans (sphereTopEquiv.symm.trans
    ((SphereHomology.unitSphereHomologyTopEquiv 3).trans (LinearEquiv.smulOfUnit topSign))))

/-- The degree-two coordinate. -/
def planeLineCoordinate : H (CP 2) 2 ≃ₗ[ℤ] ℤ :=
  planeLineEquiv.symm.trans ((SingularHomology.homeomorphHomologyEquiv lineHomeo 2).symm.trans lineDegree)

theorem planeLineEquiv_apply (b : H (Set.range projectiveHyperplane) 2) :
    planeLineEquiv b = Hmap (inclusion (Set.range projectiveHyperplane)) 2 b := rfl

end PlaneHomology

def projectiveHomologyCoordinates (n : ℕ) : H (CP 2) n ≃ₗ[ℤ] (Fin (if n=0 ∨ n=2 ∨ n=4 then 1 else 0) → ℤ) :=
  match n with
  | 0 => (SingularHomology.connectedHomologyZeroEquiv (CP 2)).trans (LinearEquiv.funUnique (Fin 1) ℤ ℤ).symm
  | 1 =>
    haveI := plane_subsingleton 1 (by norm_num) (by norm_num) (by norm_num)
    haveI : IsEmpty (Fin (if 1=0 ∨ 1=2 ∨ 1=4 then 1 else 0)) := by show IsEmpty (Fin 0); infer_instance
    LinearEquiv.ofSubsingleton _ _
  | 2 => planeLineCoordinate.trans (LinearEquiv.funUnique (Fin 1) ℤ ℤ).symm
  | 3 =>
    haveI := plane_subsingleton 3 (by norm_num) (by norm_num) (by norm_num)
    haveI : IsEmpty (Fin (if 3=0 ∨ 3=2 ∨ 3=4 then 1 else 0)) := by show IsEmpty (Fin 0); infer_instance
    LinearEquiv.ofSubsingleton _ _
  | 4 => planeTopCoordinate.trans (LinearEquiv.funUnique (Fin 1) ℤ ℤ).symm
  | m + 5 =>
    haveI := plane_subsingleton (m + 5) (by omega) (by omega) (by omega)
    haveI : IsEmpty (Fin (if m+5=0 ∨ m+5=2 ∨ m+5=4 then 1 else 0)) := by
      simp only [if_neg (by omega : ¬(m+5=0 ∨ m+5=2 ∨ m+5=4))]; exact Fin.isEmpty'
    LinearEquiv.ofSubsingleton _ _

theorem projectiveHomologyCoordinates_two (x : H (CP 2) 2) :
    projectiveHomologyCoordinates 2 x = (LinearEquiv.funUnique (Fin 1) ℤ ℤ).symm (planeLineCoordinate x) := rfl

theorem projectiveHomologyCoordinates_four (x : H (CP 2) 4) :
    projectiveHomologyCoordinates 4 x = (LinearEquiv.funUnique (Fin 1) ℤ ℤ).symm (planeTopCoordinate x) := rfl

def projectiveTopClass : H (CP 2) 4 := planeTopEquiv.symm planeTopRel
theorem projectiveTopClass_relative : ∃ h,
  (HomologicalComplex.homologyMap (cokernel.π (SingularChains.singularChainMap (inclusion (Set.range projectiveHyperplane)))) 4).hom projectiveTopClass =
  relativeClass (Set.range projectiveHyperplane) 4
    (SingularChains.inducedChain cubeProjectivePlane 4 (Hurewicz.fundamentalCubeChain 4)) h :=
  ⟨plane_relative_cycle, planeTopEquiv.apply_symm_apply planeTopRel⟩

theorem projectiveHomologyCoordinates_line :
  projectiveHomologyCoordinates 2 (Hmap projectiveHyperplane 2 projectiveLineClass) = ![1] := by
  have h : planeLineEquiv.symm (Hmap projectiveHyperplane 2 projectiveLineClass) =
      Hmap (lineHomeo : C(CP 1, _)) 2 projectiveLineClass := by
    rw [LinearEquiv.symm_apply_eq, planeLineEquiv_apply, ← LinearMap.comp_apply, ← SingularHomology.singularHomologyMap_comp, inclusion_comp_lineHomeo]
  have h2 : planeLineCoordinate (Hmap projectiveHyperplane 2 projectiveLineClass) = 1 := by
    simp only [planeLineCoordinate, LinearEquiv.trans_apply, h]
    rw [show Hmap (lineHomeo : C(CP 1, _)) 2 projectiveLineClass =
      SingularHomology.homeomorphHomologyEquiv lineHomeo 2 projectiveLineClass from rfl,
      LinearEquiv.symm_apply_apply]
    exact lineDegree_projectiveLineClass
  rw [projectiveHomologyCoordinates_two, h2]
  funext i
  fin_cases i
  rfl

theorem projectiveHomologyCoordinates_top : projectiveHomologyCoordinates 4 projectiveTopClass = ![1] := by
  obtain ⟨h, hr⟩ := planeRel_topRel
  have h4 : planeTopCoordinate projectiveTopClass = 1 := by
    simp only [planeTopCoordinate, LinearEquiv.trans_apply, projectiveTopClass, LinearEquiv.apply_symm_apply]
    rw [hr, ← sphere_projection_cube h, LinearEquiv.symm_apply_apply]
    show topSign • (topSign : ℤ) = 1
    rw [Units.smul_def, smul_eq_mul]
    exact sphereFour_unit
  rw [projectiveHomologyCoordinates_four, h4]
  funext i
  fin_cases i
  rfl

end Geometry.Toric.A2
