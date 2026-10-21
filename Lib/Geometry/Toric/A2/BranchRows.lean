/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularCochains.DualEvaluation.CoefficientNormalization
import Lib.AlgebraicTopology.SingularHomology.Chains
import Lib.AlgebraicTopology.SingularHomology.MayerVietoris.FormalChains
import Lib.Topology.Sheaves.ConstantPushforward
import Lib.Geometry.Toric.A2.Divisors
import Lib.Geometry.Toric.A2.Model
import Lib.Geometry.Toric.A2.Normalization
import Lib.Geometry.Toric.A2.RelativePairs
import Lib.Geometry.Toric.A2.Surface
import Lib.Geometry.Toric.A2.SurfaceHomology

/-!
# Branch rows

The two branch matrices of the central fibre and their primitive images, and the augmented
cochain complex of the full simplex on `k` vertices, which is exact for `k > 0`: the cochains are
functions on strictly increasing vertex tuples, the coboundary is the alternating face sum computed
on formal chains, and the cone on the first vertex is a contraction.
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2

open scoped ZeroObject
open SingularMayerVietoris

def branchZero : (Fin 3 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) :=
 { toFun := fun x => ![x 0-x 1+x 2,x 0-x 1+x 2], map_add' := by
    intro x y; funext i; fin_cases i <;> simp <;> ring, map_smul' := by
    intro c x; funext i; fin_cases i <;> simp <;> ring }
def branchTwo : (Fin 4 → ℤ) →ₗ[ℤ] (Fin 3 → ℤ) :=
 { toFun := fun x => ![-x 0+x 1+x 2+x 3,x 0-x 1-x 2-x 3,-x 0+x 1+x 2+x 3], map_add' := by
    intro x y; funext i; fin_cases i <;> simp <;> ring, map_smul' := by
    intro c x; funext i; fin_cases i <;> simp <;> ring }

/-- `(y₀, y₁) ↦ y₀ - y₁`. -/
def branchZeroCoker : (Fin 2 → ℤ) →ₗ[ℤ] ℤ where
  toFun y := y 0 - y 1
  map_add' x y := by simp; ring
  map_smul' c x := by simp; ring

/-- `(y₀, y₁, y₂) ↦ (y₀ + y₁, y₁ + y₂)`. -/
def branchTwoCoker : (Fin 3 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) where
  toFun y := ![y 0 + y 1, y 1 + y 2]
  map_add' x y := by funext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by funext i; fin_cases i <;> simp <;> ring

theorem branchZero_ker : LinearMap.ker branchZeroCoker = LinearMap.range branchZero := by
  ext y
  simp only [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro h
    have h' : y 0 - y 1 = 0 := h
    refine ⟨![y 0, 0, 0], ?_⟩
    funext i; fin_cases i <;> simp [branchZero]
    all_goals linarith
  · rintro ⟨x, rfl⟩
    show (branchZero x) 0 - (branchZero x) 1 = 0
    simp [branchZero]

theorem branchTwo_ker : LinearMap.ker branchTwoCoker = LinearMap.range branchTwo := by
  ext y
  simp only [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro h
    have h0 := congrFun h 0; have h1 := congrFun h 1
    simp [branchTwoCoker] at h0 h1
    refine ⟨![-y 0, 0, 0, 0], ?_⟩
    funext i; fin_cases i <;> simp [branchTwo] <;> linarith
  · rintro ⟨x, rfl⟩
    funext i; fin_cases i <;> simp [branchTwo, branchTwoCoker]

theorem branch_images_primitive :
  Module.IsTorsionFree ℤ ((Fin 2 → ℤ) ⧸ LinearMap.range branchZero) ∧
  Module.IsTorsionFree ℤ ((Fin 3 → ℤ) ⧸ LinearMap.range branchTwo) := by
  constructor
  · refine Function.Injective.moduleIsTorsionFree
      ((LinearMap.range branchZero).liftQ branchZeroCoker (by rw [← branchZero_ker])) ?_ (fun r m => by simp)
    rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, branchZero_ker, Submodule.mkQ_map_self]
  · refine Function.Injective.moduleIsTorsionFree
      ((LinearMap.range branchTwo).liftQ branchTwoCoker (by rw [← branchTwo_ker])) ?_ (fun r m => by simp)
    rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, branchTwo_ker, Submodule.mkQ_map_self]

abbrev BranchSimplex (k n : ℕ) := {a : Fin (n+1) → Fin k // StrictMono a}
abbrev BranchCochains (k n : ℕ) := BranchSimplex k n → ℤ

def branchFace {k n : ℕ} (a : BranchSimplex k (n+1)) (j : Fin (n+2)) : BranchSimplex k n :=
  ⟨a.1 ∘ j.succAbove,by exact a.2.comp (Fin.strictMono_succAbove j)⟩
def branchDifferential (k n : ℕ) : BranchCochains k n →ₗ[ℤ] BranchCochains k (n+1) where
  toFun f a := ∑ j : Fin (n+2), (-1:ℤ)^j.1 * f (branchFace a j)
  map_add' := by
    intro f g; funext a; simp [Finset.sum_add_distrib, mul_add]
  map_smul' := by
    intro c f; funext a; simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring

def branchAugmentedObject (k : ℕ) : ℕ → AddCommGrpCat
  | 0 => AddCommGrpCat.of ℤ
  | n+1 => AddCommGrpCat.of (BranchCochains k n)
def branchAugmentedDifferential (k : ℕ) (n : ℕ) : branchAugmentedObject k n ⟶ branchAugmentedObject k (n+1) :=
  match n with
  | 0 => AddCommGrpCat.ofHom { toFun := fun a _ => a, map_zero' := rfl, map_add' := by intros; rfl }
  | n+1 => AddCommGrpCat.ofHom (branchDifferential k n).toAddMonoidHom

/-! ### The coboundary on formal chains -/

section Formal

variable {k : ℕ}

/-- A cochain extended by zero to all vertex tuples. -/
def extCochain {n : ℕ} (f : BranchCochains k n) (v : Fin (n+1) → Fin k) : ℤ :=
  if h : StrictMono v then f ⟨v, h⟩ else 0

theorem extCochain_mk {n : ℕ} (f : BranchCochains k n) (a : BranchSimplex k n) : extCochain f a.1 = f a := by
  rw [extCochain, dif_pos a.2]

theorem branchDifferential_formal {n : ℕ} (f : BranchCochains k n) (v : Fin (n+2) → Fin k) (hv : StrictMono v) :
    branchDifferential k n f ⟨v, hv⟩ = formalLift (extCochain f) (formalBoundary (n+1) (formalSimplex v)) := by
  rw [formalBoundary_simplex, map_sum]
  show (∑ j : Fin (n+2), (-1:ℤ)^j.1 * f (branchFace ⟨v, hv⟩ j)) = _
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : formalLift (M := ℤ) (extCochain f) ((-1 : ℤ) ^ j.1 • formalSimplex (V := Fin k) (n := n+1) (v ∘ j.succAbove)) =
      (-1 : ℤ) ^ j.1 • formalLift (M := ℤ) (extCochain f) (formalSimplex (V := Fin k) (n := n+1) (v ∘ j.succAbove)) :=
    LinearMap.map_smul _ _ _
  rw [e, formalLift_simplex, smul_eq_mul]
  congr 1
  exact (extCochain_mk f (branchFace ⟨v, hv⟩ j)).symm

theorem branchDifferential_comp {n : ℕ} (f : BranchCochains k n) :
    branchDifferential k (n+1) (branchDifferential k n f) = 0 := by
  funext a
  obtain ⟨v, hv⟩ := a
  rw [branchDifferential_formal, Pi.zero_apply]
  have : formalLift (extCochain (branchDifferential k n f)) (formalBoundary (n+1+1) (formalSimplex v)) =
      formalLift (extCochain f) (formalBoundary (n+1) (formalBoundary (n+1+1) (formalSimplex v))) := by
    rw [formalBoundary_simplex, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, formalLift_simplex]
    congr 1
    have hs : StrictMono (v ∘ j.succAbove) := hv.comp (Fin.strictMono_succAbove j)
    rw [extCochain, dif_pos hs, branchDifferential_formal]
  rw [this, formalBoundary_boundary, map_zero]

end Formal

def branchSimplexComplex (k : ℕ) : CochainComplex AddCommGrpCat ℕ :=
  CochainComplex.of (branchAugmentedObject k) (branchAugmentedDifferential k) (by
    intro n
    cases n with
    | zero =>
      ext a
      show branchDifferential k 0 (fun _ => a) = 0
      funext b
      simp [branchDifferential, Fin.sum_univ_two]
      exact add_neg_cancel a
    | succ n =>
      ext f
      exact branchDifferential_comp f)

/-! ### Exactness: the cone on the first vertex -/

section Exact

variable {k : ℕ} (hk : 0 < k)

/-- The first vertex. -/
def vertex0 : Fin k := ⟨0, hk⟩

theorem cons_strictMono {n : ℕ} (a : Fin (n+1) → Fin k) (ha : StrictMono a) (h0 : vertex0 hk < a 0) :
    StrictMono (Fin.cons (vertex0 hk) a : Fin (n+2) → Fin k) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  refine Fin.cases ?_ (fun i => ?_) i
  · simpa using h0
  · simp only [Fin.cons_succ]
    show a (Fin.castSucc i) < a i.succ
    exact ha Fin.castSucc_lt_succ

theorem formalLift_ext_comp {n : ℕ} (x : BranchCochains k (n+1)) (b : Fin (n+2) → Fin k) :
    formalLift (M := ℤ) (fun w : Fin (n+1) → Fin k => extCochain x (Fin.cons (vertex0 hk) w))
      (formalBoundary (n+1) (formalSimplex b)) =
    formalLift (M := ℤ) (extCochain x) (formalCone (vertex0 hk) (n+1) (formalBoundary (n+1) (formalSimplex b))) := by
  rw [formalBoundary_simplex, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, formalLift_simplex, formalCone_simplex,
    formalLift_simplex]

/-- The cone contraction. -/
def coneCochain {n : ℕ} (x : BranchCochains k (n+1)) : BranchCochains k n :=
  fun a => extCochain x (Fin.cons (vertex0 hk) a.1)

theorem boundary_cons_zero {n : ℕ} (x : BranchCochains k (n+1)) (b : Fin (n+2) → Fin k)
    (h0 : b 0 = vertex0 hk) :
    formalLift (M := ℤ) (extCochain x) (formalBoundary (n+2) (formalSimplex (Fin.cons (vertex0 hk) b))) = 0 := by
  rw [formalBoundary_simplex, map_sum, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hz : ∀ i : Fin (n+1), formalLift (M := ℤ) (extCochain x)
      ((-1 : ℤ) ^ (i.succ.succ : Fin (n+3)).val •
        formalSimplex ((Fin.cons (vertex0 hk) b : Fin (n+3) → Fin k) ∘ (i.succ.succ : Fin (n+3)).succAbove)) = 0 := by
    intro i
    rw [LinearMap.map_smul, formalLift_simplex, extCochain, dif_neg, smul_zero]
    intro hs
    have := hs (show (0 : Fin (n+2)) < 1 from Fin.zero_lt_one)
    simp only [Function.comp_apply] at this
    have hA : Fin.castSucc (0 : Fin (n+2)) < i.succ.succ := by rw [Fin.lt_def]; simp
    have hB : Fin.castSucc (1 : Fin (n+2)) < i.succ.succ := by
      rw [Fin.lt_def]; simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_one]; omega
    rw [Fin.succAbove_of_castSucc_lt _ _ hA, Fin.succAbove_of_castSucc_lt _ _ hB] at this
    have e : (Fin.castSucc (1 : Fin (n+2)) : Fin (n+3)) = Fin.succ 0 := rfl
    rw [e, Fin.cons_succ, h0] at this
    exact lt_irrefl _ this
  rw [Finset.sum_eq_zero fun i _ => hz i, add_zero]
  have e0 : (Fin.cons (vertex0 hk) b : Fin (n+3) → Fin k) ∘ Fin.succAbove 0 = b := by
    funext i; simp
  have e1 : (Fin.cons (vertex0 hk) b : Fin (n+3) → Fin k) ∘ (Fin.succ 0).succAbove = b := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [h0]
    · simp [Fin.succAbove, Fin.lt_def]
  rw [LinearMap.map_smul, LinearMap.map_smul, e0, e1]
  simp

theorem cone_homotopy {n : ℕ} (x : BranchCochains k (n+1)) (b : BranchSimplex k (n+1)) :
    branchDifferential k n (coneCochain hk x) b =
      x b - formalLift (M := ℤ) (extCochain x) (formalBoundary (n+2) (formalSimplex (Fin.cons (vertex0 hk) b.1))) := by
  obtain ⟨b, hb⟩ := b
  rw [branchDifferential_formal]
  have h1 : formalLift (M := ℤ) (extCochain (coneCochain hk x)) (formalBoundary (n+1) (formalSimplex b)) =
      formalLift (M := ℤ) (fun w : Fin (n+1) → Fin k => extCochain x (Fin.cons (vertex0 hk) w))
        (formalBoundary (n+1) (formalSimplex b)) := by
    rw [formalBoundary_simplex, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.map_smul, LinearMap.map_smul, formalLift_simplex, formalLift_simplex,
      extCochain, dif_pos (hb.comp (Fin.strictMono_succAbove j))]
    rfl
  have hc := formalBoundary_cone (vertex0 hk) (n+1) (formalSimplex b)
  rw [formalCone_simplex] at hc
  have h2 : formalCone (vertex0 hk) (n+1) (formalBoundary (n+1) (formalSimplex b)) =
      formalSimplex b - formalBoundary (n+2) (formalSimplex (Fin.cons (vertex0 hk) b)) := by
    rw [hc]; abel
  rw [h1, formalLift_ext_comp, h2, map_sub, formalLift_simplex, extCochain_mk (a := ⟨b, hb⟩)]

theorem cocycle_exact {n : ℕ} (x : BranchCochains k (n+1)) (hx : branchDifferential k (n+1) x = 0) :
    branchDifferential k n (coneCochain hk x) = x := by
  funext b
  rw [cone_homotopy]
  by_cases h0 : b.1 0 = vertex0 hk
  · rw [boundary_cons_zero hk x b.1 h0, sub_zero]
  · have hlt : vertex0 hk < b.1 0 := lt_of_le_of_ne (Fin.mk_le_of_le_val (Nat.zero_le _)) (Ne.symm h0)
    have hs := cons_strictMono hk b.1 b.2 hlt
    rw [← branchDifferential_formal x _ hs, hx, Pi.zero_apply, sub_zero]

/-- The simplex on a single vertex. -/
def vertexSimplex (v : Fin k) : BranchSimplex k 0 :=
  ⟨fun _ => v, fun a b h => by exfalso; have := a.2; have := b.2; rw [Fin.lt_def] at h; omega⟩

theorem degree_zero_exact (x : BranchCochains k 0) (hx : branchDifferential k 0 x = 0) :
    x = fun _ => x (vertexSimplex (vertex0 hk)) := by
  funext a
  have ha : a = vertexSimplex (a.1 0) := by
    apply Subtype.ext; funext i; rw [show i = 0 from Fin.ext (by have := i.2; omega)]; rfl
  set v := a.1 0
  by_cases hv : v = vertex0 hk
  · rw [ha, hv]
  · have hlt : vertex0 hk < v := lt_of_le_of_ne (Fin.mk_le_of_le_val (Nat.zero_le _)) (Ne.symm hv)
    have hs : StrictMono (![vertex0 hk, v] : Fin 2 → Fin k) := by
      rw [Fin.strictMono_iff_lt_succ]; intro i; fin_cases i; simpa using hlt
    have := congrFun hx ⟨_, hs⟩
    simp only [branchDifferential, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
    rw [Fin.sum_univ_two] at this
    have e0 : branchFace ⟨_, hs⟩ 0 = a := by
      rw [ha]; apply Subtype.ext; funext i; rw [show i = 0 from Fin.ext (by have := i.2; omega)]; rfl
    have e1 : branchFace ⟨_, hs⟩ 1 = vertexSimplex (vertex0 hk) := by
      apply Subtype.ext; funext i; rw [show i = 0 from Fin.ext (by have := i.2; omega)]; rfl
    rw [e0, e1] at this
    simp at this
    linarith

end Exact

theorem branchSimplex_exact (k : ℕ) (hk : 0<k) (n : ℕ) : IsZero ((branchSimplexComplex k).homology n) := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]
  rcases n with _ | n
  · rw [HomologicalComplex.exactAt_iff' _ 0 0 1 (CochainComplex.prev_nat_zero) (by simp),
      ShortComplex.ab_exact_iff]
    intro x hx
    refine ⟨0, ?_⟩
    have hd : (branchSimplexComplex k).d 0 0 = 0 := (branchSimplexComplex k).shape 0 0 (by simp)
    change ((branchSimplexComplex k).d 0 0).hom 0 = x
    rw [hd]
    have hd1 : (branchSimplexComplex k).d 0 (0+1) = branchAugmentedDifferential k 0 := by unfold branchSimplexComplex; exact CochainComplex.of_d (α := ℕ) (V := AddCommGrpCat) _ _ _
    change ((branchSimplexComplex k).d 0 (0+1)).hom x = 0 at hx
    rw [hd1] at hx
    have := congrFun hx (vertexSimplex (vertex0 hk))
    exact this.symm
  · rw [HomologicalComplex.exactAt_iff' _ n (n+1) (n+1+1) (CochainComplex.prev_nat_succ n) (by simp),
      ShortComplex.ab_exact_iff]
    intro x hx
    have hd1 : (branchSimplexComplex k).d (n+1) (n+1+1) = branchAugmentedDifferential k (n+1) :=
      by unfold branchSimplexComplex; exact CochainComplex.of_d (α := ℕ) (V := AddCommGrpCat) _ _ _
    have hd0 : (branchSimplexComplex k).d n (n+1) = branchAugmentedDifferential k n :=
      by unfold branchSimplexComplex; exact CochainComplex.of_d (α := ℕ) (V := AddCommGrpCat) _ _ _
    change ((branchSimplexComplex k).d (n+1) (n+1+1)).hom x = 0 at hx
    rw [hd1] at hx
    change branchDifferential k n x = 0 at hx
    change ∃ y, ((branchSimplexComplex k).d n (n+1)).hom y = x
    rw [hd0]
    rcases n with _ | n
    · exact ⟨x (vertexSimplex (vertex0 hk)), (degree_zero_exact hk x hx).symm⟩
    · exact ⟨coneCochain hk x, cocycle_exact hk x hx⟩

abbrev FibreSheaf := TopCat.Sheaf AddCommGrpCat (TopCat.of W)
def doubleToW [ModelHypotheses] (k : Fin 3) : C(CP 1,W) := (inclusion doubleLocus).comp (doubleSphere k)
def tripleToW [ModelHypotheses] (i : Fin 2) : C(PUnit,W) :=
  ⟨fun _ => if i=0 then tripleP.1 else tripleQ.1,continuous_const⟩

abbrev normalizationSheaf [ModelHypotheses] : FibreSheaf :=
  (TopCat.Sheaf.pushforward AddCommGrpCat (TopCat.ofHom normalization)).obj
    (TopCat.ConstantSheaf.sheaf (TopCat.of S) Zcoeff)
abbrev doubleSheaf [ModelHypotheses] : FibreSheaf :=
  ∏ᶜ fun k : Fin 3 => (TopCat.Sheaf.pushforward AddCommGrpCat (TopCat.ofHom (doubleToW k))).obj
    (TopCat.ConstantSheaf.sheaf (TopCat.of (CP 1)) Zcoeff)
abbrev tripleSheaf [ModelHypotheses] : FibreSheaf :=
  ∏ᶜ fun k : Fin 2 => (TopCat.Sheaf.pushforward AddCommGrpCat (TopCat.ofHom (tripleToW k))).obj
    (TopCat.ConstantSheaf.sheaf (TopCat.of PUnit) Zcoeff)

def fibreSheafStalk (w : W) : FibreSheaf ⥤ AddCommGrpCat where
  obj F := TopCat.Presheaf.stalk F.obj w
  map f := (TopCat.Presheaf.stalkFunctor (X := TopCat.of W) AddCommGrpCat w).map f.hom
  map_id := by
    intro F
    exact (TopCat.Presheaf.stalkFunctor (X := TopCat.of W) AddCommGrpCat w).map_id F.obj
  map_comp := by
    intro F G H f g
    exact (TopCat.Presheaf.stalkFunctor (X := TopCat.of W) AddCommGrpCat w).map_comp f.hom g.hom
instance fibreSheafStalk_additive (w : W) : (fibreSheafStalk w).Additive := by
  refine ⟨fun {F G} f g => ?_⟩
  exact (TopCat.Presheaf.stalkFunctor (X := TopCat.of W) AddCommGrpCat w).map_add (f := f.hom) (g := g.hom)

def boundaryCohomologyRestriction [ModelHypotheses] (k : Fin 6) (a : Hco S 2) : ℤ :=
  (AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT.uliftIntCohomologyEvaluation
    (SingularChains.singularComplex (CP 1)) 1).hom
    (Hpull (⟨fun z => (boundaryParam k z).1,by fun_prop⟩ : C(CP 1,S)) 2 a) projectiveLineClass

def constantSectionValue (X : TopCat.{0}) (U : Opens X)
  (a : ((TopCat.ConstantSheaf.sheaf X Zcoeff).obj.obj (Opposite.op U) : AddCommGrpCat))
  (x : X) (hx : x∈U) : ℤ :=
  ((TopCat.ConstantSheaf.stalkIso X Zcoeff x).hom.hom
    ((TopCat.Presheaf.germ (TopCat.ConstantSheaf.sheaf X Zcoeff).obj U x hx).hom a)).down

def doubleSectionComponent [ModelHypotheses] (U : Opens W) (k : Fin 3)
  (a : (doubleSheaf.obj.obj (Opposite.op U) : AddCommGrpCat)) :
  ((TopCat.ConstantSheaf.sheaf (TopCat.of (CP 1)) Zcoeff).obj.obj
    (Opposite.op ((Opens.map (TopCat.ofHom (doubleToW k))).obj U)) : AddCommGrpCat) :=
  (((Pi.π (fun j : Fin 3 => (TopCat.Sheaf.pushforward AddCommGrpCat (TopCat.ofHom (doubleToW j))).obj
    (TopCat.ConstantSheaf.sheaf (TopCat.of (CP 1)) Zcoeff)) k).hom.app (Opposite.op U)).hom a)

def tripleSectionComponent [ModelHypotheses] (U : Opens W) (k : Fin 2)
  (a : (tripleSheaf.obj.obj (Opposite.op U) : AddCommGrpCat)) :
  ((TopCat.ConstantSheaf.sheaf (TopCat.of PUnit) Zcoeff).obj.obj
    (Opposite.op ((Opens.map (TopCat.ofHom (tripleToW k))).obj U)) : AddCommGrpCat) :=
  (((Pi.π (fun j : Fin 2 => (TopCat.Sheaf.pushforward AddCommGrpCat (TopCat.ofHom (tripleToW j))).obj
    (TopCat.ConstantSheaf.sheaf (TopCat.of PUnit) Zcoeff)) k).hom.app (Opposite.op U)).hom a)

end Geometry.Toric.A2
