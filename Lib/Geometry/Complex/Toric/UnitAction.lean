/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Analysis.Complex.RiemannMapping.TriangleQuotient
import Lib.Geometry.Complex.Cusp.ExponentialQuotient
import Lib.Geometry.Complex.Toric.CountableFan

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace ComplexGeometry
universe uI
variable {r : ℕ}
def heightCharacter (r : ℕ) : Fin (r+1) → ℤ := Pi.single (Fin.last r) 1
def latticeShear (B : Matrix (Fin r) (Fin r) ℤ) (ell : Fin r → ℤ)
    (v : Fin (r+1) → ℤ) : Fin (r+1) → ℤ :=
  Fin.lastCases (v (Fin.last r)) (fun j => v j.castSucc+v (Fin.last r)*(B.mulVec ell j))
def realLatticeShear (B : Matrix (Fin r) (Fin r) ℤ) (ell : Fin r → ℤ)
    (v : Fin (r+1) → ℝ) : Fin (r+1) → ℝ :=
  Fin.lastCases (v (Fin.last r)) (fun j => v j.castSucc+v (Fin.last r)*(B.mulVec ell j))
def shearCharacter (B : Matrix (Fin r) (Fin r) ℤ) (ell : Fin r → ℤ)
    (m : Fin (r+1) → ℤ) : Fin (r+1) → ℤ :=
  Fin.lastCases (m (Fin.last r)+∑ j, m j.castSucc*B.mulVec ell j) (fun j => m j.castSucc)
variable {ι : Type uI} (fan : SmoothFan (r+1) ι)
def HeightOneFan : Prop := ∀ i j, j.val < (fan.cone i).dimension → (fan.cone i).basis j (Fin.last r)=1
structure ShearInvariantFan (B : Matrix (Fin r) (Fin r) ℤ) where
  permutation : Multiplicative (Fin r → ℤ) →* Equiv.Perm ι
  cones : ∀ ell i, realLatticeShear B ell '' (fan.cone i).realCone =
    (fan.cone (permutation (Multiplicative.ofAdd ell) i)).realCone
structure HolomorphicUnitCocycle (r : ℕ) (ρ : ℝ) where
  value : (Fin r → ℤ) → ℂ → Fin r → ℂ
  holomorphic : ∀ ell j, AnalyticOnNhd ℂ (fun q => value ell q j) (Metric.ball 0 ρ)
  nonzero : ∀ ell q, ‖q‖ < ρ → ∀ j, value ell q j ≠ 0
  zero : ∀ q, ‖q‖ < ρ → ∀ j, value 0 q j=1
  add : ∀ ell μ q, ‖q‖ < ρ → ∀ j, value (ell+μ) q j=value ell q j*value μ q j

/-- The height character is nonnegative on every cone. -/
theorem heightCharacter_mem (hfan : HeightOneFan fan) (i : ι) :
    heightCharacter r ∈ (fan.cone i).characterMonoid := by
  intro j hj
  simpa [heightCharacter,dotProduct,Pi.single_apply,hfan i j hj] using (zero_le_one : (0:ℤ) ≤ 1)

def toricHeight (hfan : HeightOneFan fan) : ToricFanSpace fan → ℂ :=
  Quotient.lift (fun p => p.2 (Multiplicative.ofAdd ⟨heightCharacter r,heightCharacter_mem fan hfan p.1⟩))
    (by
      rintro ⟨i,p⟩ ⟨j,q⟩ ⟨k,hi,hj,x,hx,hy⟩
      rw [← hx,← hy]
      rfl)

theorem toricHeight_chart (hfan : HeightOneFan fan) (i : ι) (p : (fan.cone i).characterPoint) :
    toricHeight fan hfan (toricChartMap fan i p)=
      p (Multiplicative.ofAdd ⟨heightCharacter r,heightCharacter_mem fan hfan i⟩) := rfl

theorem toricHeight_holomorphic (hfan : HeightOneFan fan) :
    Hol (toricFanAtlas fan).charts complexCharts (toricHeight fan hfan) := by
  letI := (toricFanAtlas fan).charts
  intro x
  obtain ⟨i,p,rfl⟩ := toricChartMap_covered fan x
  letI := (fan.cone i).atlas.charts
  apply ComplexManifold.contMDiffAt_of_comp_isLocalDiffeomorphAt (toricChartMap_localDiffeomorph fan i p)
  exact (fan.cone i).characterEvaluation_holomorphic ⟨heightCharacter r,heightCharacter_mem fan hfan i⟩ p

def ToricTube (hfan : HeightOneFan fan) (ρ : ℝ) :=
  {x : ToricFanSpace fan // ‖toricHeight fan hfan x‖ < ρ}
instance toricTubeTopology (hfan : HeightOneFan fan) (ρ : ℝ) : TopologicalSpace (ToricTube fan hfan ρ) :=
  inferInstanceAs (TopologicalSpace {x : ToricFanSpace fan // ‖toricHeight fan hfan x‖ < ρ})

/-- The open domain on which the height lies in the prescribed disc. -/
def toricTubeOpen (hfan : HeightOneFan fan) (ρ : ℝ) : TopologicalSpace.Opens (ToricFanSpace fan) :=
  ⟨{x | ‖toricHeight fan hfan x‖ < ρ},by
    letI := (toricFanAtlas fan).charts
    exact isOpen_lt (toricHeight_holomorphic fan hfan).continuous.norm continuous_const⟩

def toricTubeAtlas (hfan : HeightOneFan fan) (ρ : ℝ) : Atlas (Fin (r+1) → ℂ) (ToricTube fan hfan ρ) := by
  letI := (toricFanAtlas fan).charts
  letI := (toricFanAtlas fan).manifold
  change Atlas (Fin (r+1) → ℂ) (toricTubeOpen fan hfan ρ)
  exact ⟨TopologicalSpace.Opens.instChartedSpace (toricTubeOpen fan hfan ρ),inferInstance⟩

theorem toricTube_inclusion_localBiholomorphic (hfan : HeightOneFan fan) (ρ : ℝ) :
    letI := (toricTubeAtlas fan hfan ρ).charts
    letI := (toricFanAtlas fan).charts
    IsLocalDiffeomorph (M := ToricTube fan hfan ρ) (N := ToricFanSpace fan)
      𝓘(ℂ, Fin (r + 1) → ℂ) 𝓘(ℂ, Fin (r + 1) → ℂ) 1
      (Subtype.val : ToricTube fan hfan ρ → ToricFanSpace fan) := by
  letI := (toricFanAtlas fan).charts
  letI := (toricFanAtlas fan).manifold
  exact ComplexManifold.open_inclusion (toricTubeOpen fan hfan ρ)

/-- The real shear is a linear automorphism. -/
def realShearEquiv (B : Matrix (Fin r) (Fin r) ℤ) (ell : Fin r → ℤ) :
    (Fin (r+1) → ℝ) ≃ₗ[ℝ] (Fin (r+1) → ℝ) where
  toFun := realLatticeShear B ell
  invFun := realLatticeShear B (-ell)
  map_add' := by
    intro v w
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [realLatticeShear] <;> ring
  map_smul' := by
    intro a v
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [realLatticeShear] <;> ring
  left_inv := by
    intro v
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [realLatticeShear,Matrix.mulVec_neg]
  right_inv := by
    intro v
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [realLatticeShear,Matrix.mulVec_neg]

/-- Pullback of an integral character is dual to the real shear. -/
theorem shearCharacter_pair (B : Matrix (Fin r) (Fin r) ℤ) (ell : Fin r → ℤ)
    (m : Fin (r+1) → ℤ) (v : Fin (r+1) → ℝ) :
    dotProduct (fun j => (shearCharacter B ell m j : ℝ)) v =
      dotProduct (fun j => (m j:ℝ)) (realLatticeShear B ell v) := by
  simp only [dotProduct,Fin.sum_univ_castSucc,shearCharacter,realLatticeShear,
    Fin.lastCases_castSucc,Fin.lastCases_last,Int.cast_add,Int.cast_sum,Int.cast_mul]
  simp only [mul_add,Finset.sum_add_distrib,add_mul,Finset.sum_mul]
  have he : (∑ j, (m j.castSucc:ℝ) * (B.mulVec ell j:ℝ) * v (Fin.last r)) =
      ∑ j, (m j.castSucc:ℝ) * (v (Fin.last r) * (B.mulVec ell j:ℝ)) := by
    apply Finset.sum_congr rfl
    intro j hj
    ring
  linear_combination he

/-- A character of the image cone pulls back to a character of the source cone. -/
theorem shearCharacter_mem (B : Matrix (Fin r) (Fin r) ℤ) (S : ShearInvariantFan fan B)
    (ell : Fin r → ℤ) (i : ι)
    (m : (fan.cone (S.permutation (Multiplicative.ofAdd ell) i)).characterMonoid) :
    shearCharacter B ell m.val ∈ (fan.cone i).characterMonoid := by
  intro j hj
  have hv := (fan.cone i).ray_mem j hj
  have hm := (fan.cone (S.permutation (Multiplicative.ofAdd ell) i)).character_nonneg m
    (realLatticeShear B ell (fun k => ((fan.cone i).basis j k:ℝ)))
    (by rw [← S.cones]; exact ⟨_,hv,rfl⟩)
  rw [← shearCharacter_pair] at hm
  have hm' : (0:ℝ) ≤ ((dotProduct (shearCharacter B ell m.val) ((fan.cone i).basis j):ℤ):ℝ) := by
    simpa only [dotProduct,Int.cast_sum,Int.cast_mul] using hm
  exact_mod_cast hm'

/-- The shear pullback is additive on integral characters. -/
theorem shearCharacter_add (B : Matrix (Fin r) (Fin r) ℤ) (ell : Fin r → ℤ)
    (m n : Fin (r+1) → ℤ) : shearCharacter B ell (m+n)=shearCharacter B ell m+shearCharacter B ell n := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [shearCharacter,add_mul,Finset.sum_add_distrib] <;> ring

/-- The shear fixes the height character. -/
theorem shearCharacter_height (B : Matrix (Fin r) (Fin r) ℤ) (ell : Fin r → ℤ) :
    shearCharacter B ell (heightCharacter r)=heightCharacter r := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [shearCharacter,heightCharacter]

/-- A unit scaling followed by a shear on one character chart. -/
def unitShearChart (B : Matrix (Fin r) (Fin r) ℤ) (S : ShearInvariantFan fan B)
    (ell : Fin r → ℤ) (i : ι) (a : Fin r → ℂˣ) (p : (fan.cone i).characterPoint) :
    (fan.cone (S.permutation (Multiplicative.ofAdd ell) i)).characterPoint where
  toFun := fun m =>
    (∏ j : Fin r, (a j:ℂ) ^ m.toAdd.val j.castSucc) *
      p (Multiplicative.ofAdd ⟨shearCharacter B ell m.toAdd.val,shearCharacter_mem fan B S ell i m.toAdd⟩)
  map_one' := by
    have hz : shearCharacter B ell (0:Fin (r+1) → ℤ)=0 := by ext j; refine Fin.lastCases ?_ (fun k => ?_) j <;> simp [shearCharacter]
    simp only [show (1:Multiplicative (fan.cone (S.permutation (Multiplicative.ofAdd ell) i)).characterMonoid).toAdd.val=0 from rfl]
    simp only [Pi.zero_apply,zpow_zero,Finset.prod_const_one,one_mul]
    have he : (Multiplicative.ofAdd ⟨shearCharacter B ell (0:Fin (r+1) → ℤ),shearCharacter_mem fan B S ell i 0⟩ : Multiplicative (fan.cone i).characterMonoid)=1 :=
      congrArg Multiplicative.ofAdd (Subtype.ext hz)
    rw [he,p.map_one]
  map_mul' := by
    intro m n
    change (∏ j, (a j:ℂ) ^
      (m.toAdd.val j.castSucc+n.toAdd.val j.castSucc)) * p (Multiplicative.ofAdd ⟨shearCharacter B ell (m.toAdd.val+n.toAdd.val),_⟩)=_
    simp only [zpow_add₀ (Units.ne_zero (a _)),Finset.prod_mul_distrib]
    have he : (Multiplicative.ofAdd ⟨shearCharacter B ell (m.toAdd.val+n.toAdd.val),shearCharacter_mem fan B S ell i (m.toAdd+n.toAdd)⟩ : Multiplicative (fan.cone i).characterMonoid)=
        Multiplicative.ofAdd ⟨shearCharacter B ell m.toAdd.val,shearCharacter_mem fan B S ell i m.toAdd⟩ *
        Multiplicative.ofAdd ⟨shearCharacter B ell n.toAdd.val,shearCharacter_mem fan B S ell i n.toAdd⟩ :=
      congrArg Multiplicative.ofAdd (Subtype.ext (shearCharacter_add B ell _ _))
    rw [he,p.map_mul]
    ring

def correctedChartAction (fan : SmoothFan (r+1) ι) (hfan : HeightOneFan fan)
    (B : Matrix (Fin r) (Fin r) ℤ) (S : ShearInvariantFan fan B) (ρ : ℝ)
    (U : HolomorphicUnitCocycle r ρ) (ell : Fin r → ℤ) (i : ι) (p : (fan.cone i).characterPoint)
    (hp : ‖toricHeight fan hfan (toricChartMap fan i p)‖ < ρ) :
    (fan.cone (S.permutation (Multiplicative.ofAdd ell) i)).characterPoint :=
  unitShearChart fan B S ell i
    (fun j => Units.mk0 (U.value ell (toricHeight fan hfan (toricChartMap fan i p)) j) (U.nonzero ell _ hp j)) p

theorem correctedChartAction_character (hfan : HeightOneFan fan)
    (B : Matrix (Fin r) (Fin r) ℤ) (S : ShearInvariantFan fan B) (ρ : ℝ)
    (U : HolomorphicUnitCocycle r ρ) (ell : Fin r → ℤ) (i : ι) (p : (fan.cone i).characterPoint)
    (hp : ‖toricHeight fan hfan (toricChartMap fan i p)‖ < ρ)
    (m : (fan.cone (S.permutation (Multiplicative.ofAdd ell) i)).characterMonoid) :
    correctedChartAction fan hfan B S ρ U ell i p hp (Multiplicative.ofAdd m) =
      (∏ j : Fin r, U.value ell (toricHeight fan hfan (toricChartMap fan i p)) j ^ m.val j.castSucc) *
        p (Multiplicative.ofAdd ⟨shearCharacter B ell m.val,shearCharacter_mem fan B S ell i m⟩) := rfl

/-- A linear shear preserves the face relation. -/
theorem shear_preserves_face (B : Matrix (Fin r) (Fin r) ℤ) (S : ShearInvariantFan fan B)
    (ell : Fin r → ℤ) {i j : ι} (h : (fan.cone i).IsFace (fan.cone j)) :
    (fan.cone (S.permutation (Multiplicative.ofAdd ell) i)).IsFace
      (fan.cone (S.permutation (Multiplicative.ofAdd ell) j)) := by
  obtain ⟨l,hl,he⟩ := h
  let e := realShearEquiv B ell
  refine ⟨l.comp e.symm.toLinearMap,?_,?_⟩
  · intro v hv
    rw [← S.cones] at hv
    obtain ⟨w,hw,rfl⟩ := hv
    change 0 ≤ l (e.symm (e w))
    rw [LinearEquiv.symm_apply_apply]
    exact hl w hw
  · rw [← S.cones,← S.cones,he]
    ext v
    constructor
    · rintro ⟨w,⟨hw,hlw⟩,rfl⟩
      refine ⟨⟨w,hw,rfl⟩,?_⟩
      change l (e.symm (e w))=0
      simpa using hlw
    · rintro ⟨⟨w,hw,rfl⟩,hlw⟩
      refine ⟨w,⟨hw,?_⟩,rfl⟩
      change l (e.symm (e w))=0 at hlw
      simpa using hlw

/-- The unit-scaled shear commutes with restriction from a face. -/
theorem unitShearChart_face (B : Matrix (Fin r) (Fin r) ℤ) (S : ShearInvariantFan fan B)
    (ell : Fin r → ℤ) {i j : ι} (h : (fan.cone i).IsFace (fan.cone j))
    (a : Fin r → ℂˣ) (p : (fan.cone i).characterPoint) :
    unitShearChart fan B S ell j a ((fan.cone i).faceEmbedding (fan.cone j) h p) =
      (fan.cone (S.permutation (Multiplicative.ofAdd ell) i)).faceEmbedding
        (fan.cone (S.permutation (Multiplicative.ofAdd ell) j))
        (shear_preserves_face fan B S ell h) (unitShearChart fan B S ell i a p) := by
  ext m
  rfl

/-- Unit-scaled shears leave the height character unchanged. -/
theorem unitShearChart_height (hfan : HeightOneFan fan)
    (B : Matrix (Fin r) (Fin r) ℤ) (S : ShearInvariantFan fan B)
    (ell : Fin r → ℤ) (i : ι) (a : Fin r → ℂˣ) (p : (fan.cone i).characterPoint) :
    toricHeight fan hfan (toricChartMap fan (S.permutation (Multiplicative.ofAdd ell) i)
      (unitShearChart fan B S ell i a p)) = toricHeight fan hfan (toricChartMap fan i p) := by
  simp only [toricHeight_chart,unitShearChart,MonoidHom.coe_mk,OneHom.coe_mk]
  change (∏ j, (a j:ℂ)^(heightCharacter r j.castSucc)) *
    p (Multiplicative.ofAdd ⟨shearCharacter B ell (heightCharacter r),shearCharacter_mem fan B S ell i ⟨heightCharacter r,heightCharacter_mem fan hfan _⟩⟩) =
    p (Multiplicative.ofAdd ⟨heightCharacter r,heightCharacter_mem fan hfan i⟩)
  have he : (⟨shearCharacter B ell (heightCharacter r),
      shearCharacter_mem fan B S ell i ⟨heightCharacter r,heightCharacter_mem fan hfan _⟩⟩ :
      (fan.cone i).characterMonoid) = ⟨heightCharacter r,heightCharacter_mem fan hfan i⟩ :=
    Subtype.ext (shearCharacter_height B ell)
  rw [he]
  simp [heightCharacter]

/-- The cocycle is extended by the trivial unit outside its disc. -/
def toricUnitValue (ρ : ℝ) (U : HolomorphicUnitCocycle r ρ) (ell : Fin r → ℤ)
    (q : ℂ) (j : Fin r) : ℂˣ :=
  if h : ‖q‖ < ρ then Units.mk0 (U.value ell q j) (U.nonzero ell q h j) else 1

/-- The character formula descends through all fan identifications. -/
def toricUnitShear (hfan : HeightOneFan fan) (B : Matrix (Fin r) (Fin r) ℤ)
    (S : ShearInvariantFan fan B) (ρ : ℝ) (U : HolomorphicUnitCocycle r ρ)
    (ell : Fin r → ℤ) : ToricFanSpace fan → ToricFanSpace fan :=
  Quotient.lift
    (fun p => toricChartMap fan (S.permutation (Multiplicative.ofAdd ell) p.1)
      (unitShearChart fan B S ell p.1
        (toricUnitValue ρ U ell (toricHeight fan hfan (toricChartMap fan p.1 p.2))) p.2))
    (by
      rintro ⟨i,p⟩ ⟨j,q⟩ ⟨k,hi,hj,x,hx,hy⟩
      dsimp only at hi hj hx hy ⊢
      have hheight : toricHeight fan hfan (toricChartMap fan i p)=
          toricHeight fan hfan (toricChartMap fan j q) := by
        rw [← hx,← hy]
        exact congrArg (toricHeight fan hfan) (toricChartMap_overlap fan i j k hi hj x)
      change toricChartMap fan _ (unitShearChart fan B S ell i _ p)=
        toricChartMap fan _ (unitShearChart fan B S ell j _ q)
      rw [hheight,← hx,← hy,unitShearChart_face,unitShearChart_face]
      exact toricChartMap_overlap fan _ _ _ (shear_preserves_face fan B S ell hi)
        (shear_preserves_face fan B S ell hj) _)

theorem toricUnitShear_chart (hfan : HeightOneFan fan) (B : Matrix (Fin r) (Fin r) ℤ)
    (S : ShearInvariantFan fan B) (ρ : ℝ) (U : HolomorphicUnitCocycle r ρ)
    (ell : Fin r → ℤ) (i : ι) (p : (fan.cone i).characterPoint) :
    toricUnitShear fan hfan B S ρ U ell (toricChartMap fan i p)=
      toricChartMap fan (S.permutation (Multiplicative.ofAdd ell) i)
        (unitShearChart fan B S ell i
          (toricUnitValue ρ U ell (toricHeight fan hfan (toricChartMap fan i p))) p) := rfl

theorem toricUnitShear_height (hfan : HeightOneFan fan) (B : Matrix (Fin r) (Fin r) ℤ)
    (S : ShearInvariantFan fan B) (ρ : ℝ) (U : HolomorphicUnitCocycle r ρ)
    (ell : Fin r → ℤ) (x : ToricFanSpace fan) :
    toricHeight fan hfan (toricUnitShear fan hfan B S ρ U ell x)=toricHeight fan hfan x := by
  obtain ⟨i,p,rfl⟩ := toricChartMap_covered fan x
  exact unitShearChart_height fan hfan B S ell i _ p

/-- Equal character values identify representatives with the same cone index. -/
theorem toricChartMap_eq_of_characters {i j : ι} (hij : i=j)
    (p : (fan.cone i).characterPoint) (q : (fan.cone j).characterPoint)
    (he : ∀ (m : Fin (r+1) → ℤ) (hi : m ∈ (fan.cone i).characterMonoid)
      (hj : m ∈ (fan.cone j).characterMonoid),
      p (Multiplicative.ofAdd ⟨m,hi⟩)=q (Multiplicative.ofAdd ⟨m,hj⟩)) :
    toricChartMap fan i p=toricChartMap fan j q := by
  subst j
  congr 1
  ext m
  exact he m.val m.property m.property

theorem shearCharacter_zero (B : Matrix (Fin r) (Fin r) ℤ) (m : Fin (r+1) → ℤ) :
    shearCharacter B 0 m=m := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [shearCharacter]

theorem shearCharacter_comp (B : Matrix (Fin r) (Fin r) ℤ) (ell μ : Fin r → ℤ)
    (m : Fin (r+1) → ℤ) :
    shearCharacter B μ (shearCharacter B ell m)=shearCharacter B (ell+μ) m := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;>
    simp [shearCharacter,Matrix.mulVec_add,mul_add,Finset.sum_add_distrib,add_assoc]

theorem toricUnitValue_zero (ρ : ℝ) (U : HolomorphicUnitCocycle r ρ) (q : ℂ) (j : Fin r) :
    toricUnitValue ρ U 0 q j=1 := by
  apply Units.ext
  by_cases hq : ‖q‖ < ρ <;> simp [toricUnitValue,hq,U.zero]

theorem toricUnitValue_add (ρ : ℝ) (U : HolomorphicUnitCocycle r ρ)
    (ell μ : Fin r → ℤ) (q : ℂ) (j : Fin r) :
    toricUnitValue ρ U (ell+μ) q j=toricUnitValue ρ U ell q j*toricUnitValue ρ U μ q j := by
  apply Units.ext
  by_cases hq : ‖q‖ < ρ <;> simp [toricUnitValue,hq,U.add]

theorem toricUnitShear_zero (hfan : HeightOneFan fan) (B : Matrix (Fin r) (Fin r) ℤ)
    (S : ShearInvariantFan fan B) (ρ : ℝ) (U : HolomorphicUnitCocycle r ρ) (x : ToricFanSpace fan) :
    toricUnitShear fan hfan B S ρ U 0 x=x := by
  obtain ⟨i,p,rfl⟩ := toricChartMap_covered fan x
  rw [toricUnitShear_chart]
  apply toricChartMap_eq_of_characters fan (by simp)
  intro m hm hm'
  change (∏ j, (toricUnitValue ρ U 0 (toricHeight fan hfan (toricChartMap fan i p)) j:ℂ)^m j.castSucc) *
    p (Multiplicative.ofAdd ⟨shearCharacter B 0 m,shearCharacter_mem fan B S 0 i ⟨m,hm⟩⟩) = _
  simp only [toricUnitValue_zero,Units.val_one,one_zpow,Finset.prod_const_one,one_mul]
  congr 2
  exact Subtype.ext (shearCharacter_zero B m)

theorem toricUnitShear_add (hfan : HeightOneFan fan) (B : Matrix (Fin r) (Fin r) ℤ)
    (S : ShearInvariantFan fan B) (ρ : ℝ) (U : HolomorphicUnitCocycle r ρ)
    (ell μ : Fin r → ℤ) (x : ToricFanSpace fan) :
    toricUnitShear fan hfan B S ρ U (ell+μ) x=
      toricUnitShear fan hfan B S ρ U ell (toricUnitShear fan hfan B S ρ U μ x) := by
  obtain ⟨i,p,rfl⟩ := toricChartMap_covered fan x
  rw [toricUnitShear_chart,toricUnitShear_chart,toricUnitShear_chart,unitShearChart_height]
  have hp : S.permutation (Multiplicative.ofAdd (ell+μ)) i=
      S.permutation (Multiplicative.ofAdd ell) (S.permutation (Multiplicative.ofAdd μ) i) := by
    change S.permutation (Multiplicative.ofAdd ell * Multiplicative.ofAdd μ) i = _
    rw [map_mul]
    rfl
  apply toricChartMap_eq_of_characters fan hp
  intro m hm hm'
  let q := toricHeight fan hfan (toricChartMap fan i p)
  change (∏ j, (toricUnitValue ρ U (ell+μ) q j:ℂ)^m j.castSucc) *
    p (Multiplicative.ofAdd ⟨shearCharacter B (ell+μ) m,_⟩) =
    (∏ j, (toricUnitValue ρ U ell q j:ℂ)^m j.castSucc) *
    ((∏ j, (toricUnitValue ρ U μ q j:ℂ)^(shearCharacter B ell m j.castSucc)) *
      p (Multiplicative.ofAdd ⟨shearCharacter B μ (shearCharacter B ell m),_⟩))
  have he : (⟨shearCharacter B μ (shearCharacter B ell m),
      shearCharacter_mem fan B S μ i ⟨shearCharacter B ell m,
        shearCharacter_mem fan B S ell (S.permutation (Multiplicative.ofAdd μ) i) ⟨m,hm'⟩⟩⟩ :
      (fan.cone i).characterMonoid) = ⟨shearCharacter B (ell+μ) m,shearCharacter_mem fan B S (ell+μ) i ⟨m,hm⟩⟩ :=
    Subtype.ext (shearCharacter_comp B ell μ m)
  rw [he]
  simp only [toricUnitValue_add,Units.val_mul,mul_zpow,Finset.prod_mul_distrib,shearCharacter,Fin.lastCases_castSucc]
  ring

/-- Each corrected character expression is holomorphic where the cocycle is defined. -/
theorem toricUnitShear_chart_holomorphicAt (hfan : HeightOneFan fan)
    (B : Matrix (Fin r) (Fin r) ℤ) (S : ShearInvariantFan fan B) (ρ : ℝ)
    (U : HolomorphicUnitCocycle r ρ) (ell : Fin r → ℤ) (i : ι)
    (p : (fan.cone i).characterPoint) (hp : ‖toricHeight fan hfan (toricChartMap fan i p)‖ < ρ) :
    letI := (fan.cone i).atlas.charts
    letI := (fan.cone (S.permutation (Multiplicative.ofAdd ell) i)).atlas.charts
    ContMDiffAt 𝓘(ℂ,Fin (r+1) → ℂ) 𝓘(ℂ,Fin (r+1) → ℂ) 1
      (fun w => unitShearChart fan B S ell i
        (toricUnitValue ρ U ell (toricHeight fan hfan (toricChartMap fan i w))) w) p := by
  let σ := fan.cone i
  let τ := fan.cone (S.permutation (Multiplicative.ofAdd ell) i)
  letI := σ.atlas.charts
  letI := τ.atlas.charts
  let q : σ.characterPoint → ℂ := fun w => toricHeight fan hfan (toricChartMap fan i w)
  let g : σ.characterPoint → τ.characterPoint := fun w =>
    unitShearChart fan B S ell i (toricUnitValue ρ U ell (q w)) w
  have hq : Hol σ.atlas.charts complexCharts q :=
    σ.characterEvaluation_holomorphic ⟨heightCharacter r,heightCharacter_mem fan hfan i⟩
  have hu (j : Fin r) : ContMDiffAt 𝓘(ℂ,Fin (r+1) → ℂ) 𝓘(ℂ) 1
      (fun w => (toricUnitValue ρ U ell (q w) j:ℂ)) p := by
    have hc := ((U.holomorphic ell j (q p) (by simpa using hp)).contDiffAt.contMDiffAt).comp p (hq p)
    apply hc.congr_of_eventuallyEq
    have he : ∀ᶠ w in 𝓝 p, ‖q w‖ < ρ :=
      (hq.continuous.norm.continuousAt).eventually (gt_mem_nhds hp)
    filter_upwards [he] with w hw
    change ‖q w‖ < ρ at hw
    simp [toricUnitValue,hw]
  have hcoords : ContMDiffAt 𝓘(ℂ,Fin (r+1) → ℂ) 𝓘(ℂ,Fin (r+1) → ℂ) 1
      (fun w => (τ.coordinateHomeomorph (g w)).val) p := by
    apply contMDiffAt_pi_space.mpr
    intro k
    let m := τ.characterCoordinate k
    have hv : ContMDiffAt 𝓘(ℂ,Fin (r+1) → ℂ) 𝓘(ℂ) 1
        (fun w => ∏ j, (toricUnitValue ρ U ell (q w) j:ℂ)^m.val j.castSucc) p := by
      apply ContMDiffAt.prod
      intro j hj
      exact ((analyticAt_id.zpow (Units.ne_zero (toricUnitValue ρ U ell (q p) j))).contDiffAt.contMDiffAt).comp p (hu j)
    exact hv.mul (σ.characterEvaluation_holomorphic
      ⟨shearCharacter B ell m.val,shearCharacter_mem fan B S ell i m⟩ p)
  have hgc : ContinuousAt g p := τ.coordinateHomeomorph.isEmbedding.continuousAt_iff.mpr
    (Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hcoords.continuousAt)
  exact ComplexManifold.contMDiffAt_of_isLocalDiffeomorphAt_comp
    (τ.coordinate_localDiffeomorph (g p)) hgc hcoords

/-- The descended unit shear is holomorphic on the height tube. -/
theorem toricUnitShear_holomorphicOn (hfan : HeightOneFan fan)
    (B : Matrix (Fin r) (Fin r) ℤ) (S : ShearInvariantFan fan B) (ρ : ℝ)
    (U : HolomorphicUnitCocycle r ρ) (ell : Fin r → ℤ) :
    HolOn (toricFanAtlas fan).charts (toricFanAtlas fan).charts
      (toricUnitShear fan hfan B S ρ U ell) (toricTubeOpen fan hfan ρ) := by
  letI := (toricFanAtlas fan).charts
  intro x hx
  obtain ⟨i,p,rfl⟩ := toricChartMap_covered fan x
  letI := (fan.cone i).atlas.charts
  letI := (fan.cone (S.permutation (Multiplicative.ofAdd ell) i)).atlas.charts
  apply ContMDiffAt.contMDiffWithinAt
  apply ComplexManifold.contMDiffAt_of_comp_isLocalDiffeomorphAt (toricChartMap_localDiffeomorph fan i p)
  exact ((toricChartMap_open fan _).2 _).comp p (toricUnitShear_chart_holomorphicAt fan hfan B S ρ U ell i p hx)

/-- The shear restricted to the invariant height tube. -/
def toricUnitTubeMap (hfan : HeightOneFan fan) (B : Matrix (Fin r) (Fin r) ℤ)
    (S : ShearInvariantFan fan B) (ρ : ℝ) (U : HolomorphicUnitCocycle r ρ)
    (ell : Fin r → ℤ) (x : ToricTube fan hfan ρ) : ToricTube fan hfan ρ :=
  ⟨toricUnitShear fan hfan B S ρ U ell x.val,by
    rw [toricUnitShear_height]
    exact x.property⟩

theorem toricUnitTubeMap_holomorphic (hfan : HeightOneFan fan)
    (B : Matrix (Fin r) (Fin r) ℤ) (S : ShearInvariantFan fan B) (ρ : ℝ)
    (U : HolomorphicUnitCocycle r ρ) (ell : Fin r → ℤ) :
    Hol (toricTubeAtlas fan hfan ρ).charts (toricTubeAtlas fan hfan ρ).charts
      (toricUnitTubeMap fan hfan B S ρ U ell) := by
  letI := (toricFanAtlas fan).charts
  letI := (toricFanAtlas fan).manifold
  letI := (toricTubeAtlas fan hfan ρ).charts
  apply (ComplexManifold.holomorphic_into_open_iff (toricTubeOpen fan hfan ρ) _).mpr
  exact (ComplexManifold.holomorphic_on_open_iff (toricTubeOpen fan hfan ρ) _).mp
    (toricUnitShear_holomorphicOn fan hfan B S ρ U ell)

def correctedToricAction (fan : SmoothFan (r+1) ι) (hfan : HeightOneFan fan)
    (B : Matrix (Fin r) (Fin r) ℤ) (S : ShearInvariantFan fan B) (ρ : ℝ)
    (U : HolomorphicUnitCocycle r ρ) (ell : Fin r → ℤ) : ToricTube fan hfan ρ ≃ₜ ToricTube fan hfan ρ where
  toFun := toricUnitTubeMap fan hfan B S ρ U ell
  invFun := toricUnitTubeMap fan hfan B S ρ U (-ell)
  left_inv := by
    intro x
    apply Subtype.ext
    change toricUnitShear fan hfan B S ρ U (-ell) (toricUnitShear fan hfan B S ρ U ell x.val)=x.val
    rw [← toricUnitShear_add,neg_add_cancel,toricUnitShear_zero]
  right_inv := by
    intro x
    apply Subtype.ext
    change toricUnitShear fan hfan B S ρ U ell (toricUnitShear fan hfan B S ρ U (-ell) x.val)=x.val
    rw [← toricUnitShear_add,add_neg_cancel,toricUnitShear_zero]
  continuous_toFun := by
    letI := (toricTubeAtlas fan hfan ρ).charts
    exact (toricUnitTubeMap_holomorphic fan hfan B S ρ U ell).continuous
  continuous_invFun := by
    letI := (toricTubeAtlas fan hfan ρ).charts
    exact (toricUnitTubeMap_holomorphic fan hfan B S ρ U (-ell)).continuous

theorem correctedToricAction_chart (hfan : HeightOneFan fan)
    (B : Matrix (Fin r) (Fin r) ℤ) (S : ShearInvariantFan fan B) (ρ : ℝ)
    (U : HolomorphicUnitCocycle r ρ) (ell : Fin r → ℤ) (i : ι) (p : (fan.cone i).characterPoint)
    (hp : ‖toricHeight fan hfan (toricChartMap fan i p)‖ < ρ) :
    (correctedToricAction fan hfan B S ρ U ell ⟨toricChartMap fan i p,hp⟩).val =
      toricChartMap fan (S.permutation (Multiplicative.ofAdd ell) i)
        (correctedChartAction fan hfan B S ρ U ell i p hp) := by
  change toricUnitShear fan hfan B S ρ U ell (toricChartMap fan i p)=_
  rw [toricUnitShear_chart]
  have hu : toricUnitValue ρ U ell (toricHeight fan hfan (toricChartMap fan i p)) =
      fun j => Units.mk0 (U.value ell (toricHeight fan hfan (toricChartMap fan i p)) j) (U.nonzero ell _ hp j) :=
    funext fun j => dif_pos hp
  rw [hu]
  rfl

theorem correctedToricAction_biholomorphic (hfan : HeightOneFan fan)
    (B : Matrix (Fin r) (Fin r) ℤ) (S : ShearInvariantFan fan B) (ρ : ℝ)
    (U : HolomorphicUnitCocycle r ρ) (ell : Fin r → ℤ) :
    Bihol (toricTubeAtlas fan hfan ρ).charts (toricTubeAtlas fan hfan ρ).charts
      (correctedToricAction fan hfan B S ρ U ell) :=
  ⟨toricUnitTubeMap_holomorphic fan hfan B S ρ U ell,toricUnitTubeMap_holomorphic fan hfan B S ρ U (-ell)⟩

theorem correctedToricAction_laws (hfan : HeightOneFan fan)
    (B : Matrix (Fin r) (Fin r) ℤ) (S : ShearInvariantFan fan B) (ρ : ℝ)
    (U : HolomorphicUnitCocycle r ρ) (ell μ : Fin r → ℤ) (x : ToricTube fan hfan ρ) :
    correctedToricAction fan hfan B S ρ U 0 x=x ∧
    correctedToricAction fan hfan B S ρ U (ell+μ) x =
      correctedToricAction fan hfan B S ρ U ell (correctedToricAction fan hfan B S ρ U μ x) ∧
    (correctedToricAction fan hfan B S ρ U ell).symm x=correctedToricAction fan hfan B S ρ U (-ell) x ∧
    toricHeight fan hfan (correctedToricAction fan hfan B S ρ U ell x).val=toricHeight fan hfan x.val :=
  ⟨Subtype.ext (toricUnitShear_zero fan hfan B S ρ U x.val),
    Subtype.ext (toricUnitShear_add fan hfan B S ρ U ell μ x.val),rfl,
    toricUnitShear_height fan hfan B S ρ U ell x.val⟩

theorem correctedChartAction_overlap (hfan : HeightOneFan fan)
    (B : Matrix (Fin r) (Fin r) ℤ) (S : ShearInvariantFan fan B) (ρ : ℝ)
    (U : HolomorphicUnitCocycle r ρ) (ell : Fin r → ℤ) (i j : ι)
    (p : (fan.cone i).characterPoint) (q : (fan.cone j).characterPoint)
    (hp : ‖toricHeight fan hfan (toricChartMap fan i p)‖ < ρ)
    (hq : ‖toricHeight fan hfan (toricChartMap fan j q)‖ < ρ)
    (heq : toricChartMap fan i p=toricChartMap fan j q) :
    toricChartMap fan (S.permutation (Multiplicative.ofAdd ell) i)
      (correctedChartAction fan hfan B S ρ U ell i p hp) =
    toricChartMap fan (S.permutation (Multiplicative.ofAdd ell) j)
      (correctedChartAction fan hfan B S ρ U ell j q hq) := by
  rw [← correctedToricAction_chart,← correctedToricAction_chart]
  exact congrArg (fun x : ToricTube fan hfan ρ => (correctedToricAction fan hfan B S ρ U ell x).val)
    (Subtype.ext heq)

end ComplexGeometry
end
