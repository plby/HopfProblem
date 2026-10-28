/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.CuspInput
import Lib.Geometry.Complex.Toric.UnitAction
noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace Center.Native.Complex
open ComplexGeometry
def nativeUpRays (a b : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![a,a+1,a;b,b,b+1;1,1,1]
def nativeDownRays (a b : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![a+1,a,a+1;b,b+1,b+1;1,1,1]
theorem nativeFan_ordered_determinants (a b : ℤ) :
    (nativeUpRays a b).det=1 ∧ (nativeDownRays a b).det=-1 := by
  constructor <;> simp [nativeUpRays,nativeDownRays,Matrix.det_fin_three] <;> ring
def nativeFaceCone (a b : ℤ) (down : Bool) (J : Finset (Fin 3)) : Set (Fin 3 → ℝ) :=
  {v | ∃ t : Fin 3 → ℝ, (∀ i, 0 ≤ t i) ∧ (∀ i, i ∉ J → t i=0) ∧
    v=∑ i, t i • (fun j => ((if down then nativeDownRays a b else nativeUpRays a b) j i : ℝ))}
def NativeFanIndex := {S : Set (Fin 3 → ℝ) // ∃ a b : ℤ, ∃ down : Bool, ∃ J : Finset (Fin 3), S=nativeFaceCone a b down J}
instance nativeFanIndexCountable : Countable NativeFanIndex := by
  let f : (ℤ × ℤ × Bool × Finset (Fin 3)) → NativeFanIndex :=
    fun p => ⟨nativeFaceCone p.1 p.2.1 p.2.2.1 p.2.2.2,⟨p.1,p.2.1,p.2.2.1,p.2.2.2,rfl⟩⟩
  apply Function.Surjective.countable (f := f)
  intro i
  obtain ⟨a,b,d,J,h⟩ := i.property
  exact ⟨(a,b,d,J),Subtype.ext h.symm⟩

private def nativeRayBasis (a b : ℤ) (down : Bool) : Module.Basis (Fin 3) ℤ (Fin 3 → ℤ) :=
  (Pi.basisFun ℤ (Fin 3)).map
    (Matrix.toLinearEquiv (Pi.basisFun ℤ (Fin 3)) (if down then nativeDownRays a b else nativeUpRays a b) (by
      cases down <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · rw [(nativeFan_ordered_determinants a b).1]; exact isUnit_one
      · rw [(nativeFan_ordered_determinants a b).2]; exact isUnit_neg_one))

private theorem nativeRayBasis_apply (a b : ℤ) (down : Bool) (i j : Fin 3) :
    nativeRayBasis a b down i j=(if down then nativeDownRays a b else nativeUpRays a b) j i := by
  simp [nativeRayBasis,Matrix.toLinearEquiv_apply,Matrix.toLin_eq_toLin',Matrix.mulVec_single]

private theorem nativeFaceOrder_exists (J : Finset (Fin 3)) :
    ∃ e : Equiv.Perm (Fin 3), ∀ i, e i ∈ J ↔ i.val < J.card := by
  revert J
  decide

private def nativeFaceOrder (J : Finset (Fin 3)) : Equiv.Perm (Fin 3) :=
  Classical.choose (nativeFaceOrder_exists J)

private theorem nativeFaceOrder_mem (J : Finset (Fin 3)) (i : Fin 3) :
    nativeFaceOrder J i ∈ J ↔ i.val < J.card := Classical.choose_spec (nativeFaceOrder_exists J) i

private def nativeFaceSmoothCone (a b : ℤ) (down : Bool) (J : Finset (Fin 3)) : SmoothCone 3 where
  basis := (nativeRayBasis a b down).reindex (nativeFaceOrder J).symm
  dimension := J.card
  dimension_le := by simpa using Finset.card_le_univ J

private theorem nativeFaceSmoothCone_realCone (a b : ℤ) (down : Bool) (J : Finset (Fin 3)) :
    (nativeFaceSmoothCone a b down J).realCone=nativeFaceCone a b down J := by
  let e := nativeFaceOrder J
  have hb (i j : Fin 3) : (nativeFaceSmoothCone a b down J).basis i j=
      (if down then nativeDownRays a b else nativeUpRays a b) j (e i) := by
    simp [nativeFaceSmoothCone,Module.Basis.reindex_apply,e,nativeRayBasis_apply]
  ext v
  constructor
  · rintro ⟨t,ht,hs,hv⟩
    refine ⟨fun i => t (e.symm i),fun i => ht _,?_,?_⟩
    · intro i hi
      apply hs
      change J.card ≤ (e.symm i).val
      have h : e (e.symm i) ∈ J ↔ (e.symm i).val < J.card := nativeFaceOrder_mem J (e.symm i)
      rw [e.apply_symm_apply] at h
      exact le_of_not_gt (fun hlt => hi (h.mpr hlt))
    · rw [hv]
      simp only [hb]
      simpa only [e.symm_apply_apply] using (Equiv.sum_comp e (fun i => t (e.symm i) • fun j =>
        ((if down then nativeDownRays a b else nativeUpRays a b) j i : ℝ)))
  · rintro ⟨t,ht,hs,hv⟩
    refine ⟨fun i => t (e i),fun i => ht _,?_,?_⟩
    · intro i hi
      apply hs
      exact fun h => (not_lt_of_ge hi) ((nativeFaceOrder_mem J i).mp h)
    · rw [hv]
      simp only [hb]
      exact (Equiv.sum_comp e (fun i => t i • fun j =>
        ((if down then nativeDownRays a b else nativeUpRays a b) j i : ℝ))).symm

/-- The ray `i` of the cone over the triangle `σ`, as a real vector. -/
def nativeRealRay (σ : Center.Native.ToricCap.Tri) (i : Fin 3) : Fin 3 → ℝ :=
  fun j => (Center.Native.ToricCap.ray σ i j : ℝ)

/-- The face of the cone over the triangle `σ` spanned by the rays in `J`. -/
def nativeRayCone (σ : Center.Native.ToricCap.Tri) (J : Finset (Fin 3)) : Set (Fin 3 → ℝ) :=
  {v | ∃ t : Fin 3 → ℝ, (∀ i, 0 ≤ t i) ∧ (∀ i, i ∉ J → t i=0) ∧ v=∑ i, t i • nativeRealRay σ i}

/-- The face `J` of the cone over the triangle `(a, b, ¬d)` is the native face cone. -/
theorem nativeRayCone_faceCone (a b : ℤ) (d : Bool) (J : Finset (Fin 3)) :
    nativeRayCone (a,b,!d) J=nativeFaceCone a b d J := by
  have h (i : Fin 3) : nativeRealRay (a,b,!d) i=
      fun j => ((if d then nativeDownRays a b else nativeUpRays a b) j i : ℝ) := by
    funext j
    cases d <;> fin_cases i <;> fin_cases j <;>
      simp [nativeRealRay,Center.Native.ToricCap.ray,nativeUpRays,nativeDownRays]
  simp only [nativeRayCone,nativeFaceCone,h]

private theorem nativeRayCone_ray (σ : Center.Native.ToricCap.Tri) (J : Finset (Fin 3))
    (i : Fin 3) (hi : i ∈ J) : nativeRealRay σ i ∈ nativeRayCone σ J := by
  refine ⟨Pi.single i 1,?_,?_,?_⟩
  · intro j
    simp only [Pi.single_apply]
    split <;> norm_num
  · intro j hj
    have hji : j ≠ i := by rintro rfl; exact hj hi
    simp [hji]
  · simp [Pi.single_apply,ite_smul]

private theorem nativeRayCone_cut (σ : Center.Native.ToricCap.Tri) (J : Finset (Fin 3))
    (l : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (hl : ∀ v ∈ nativeRayCone σ J, 0 ≤ l v) :
    {v ∈ nativeRayCone σ J | l v=0}=
      nativeRayCone σ (J.filter (fun i => l (nativeRealRay σ i)=0)) := by
  classical
  have hnonneg (t : Fin 3 → ℝ) (ht : ∀ i,0 ≤ t i) (hs : ∀ i,i ∉ J → t i=0) (i : Fin 3) :
      0 ≤ t i*l (nativeRealRay σ i) := by
    by_cases hi : i ∈ J
    · exact mul_nonneg (ht i) (hl _ (nativeRayCone_ray σ J i hi))
    · rw [hs i hi,zero_mul]
  ext v
  constructor
  · rintro ⟨⟨t,ht,hs,hv⟩,hz⟩
    have hsum : ∑ i,t i*l (nativeRealRay σ i)=0 := by
      simpa only [hv,map_sum,map_smul,smul_eq_mul] using hz
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnonneg t ht hs i)).mp hsum
    refine ⟨t,ht,?_,hv⟩
    intro i hi
    by_cases hiJ : i ∈ J
    · have hlne : l (nativeRealRay σ i) ≠ 0 := by
        intro he
        exact hi (Finset.mem_filter.mpr ⟨hiJ,he⟩)
      exact (mul_eq_zero.mp (hzero i (Finset.mem_univ _))).resolve_right hlne
    · exact hs i hiJ
  · rintro ⟨t,ht,hs,hv⟩
    refine ⟨⟨t,ht,fun i hi => hs i (fun h => hi (Finset.mem_filter.mp h).1),hv⟩,?_⟩
    rw [hv,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i ∈ J.filter (fun i => l (nativeRealRay σ i)=0)
    · simp [map_smul,(Finset.mem_filter.mp hi).2]
    · rw [hs i hi,zero_smul,map_zero]

/-- The pairing with an integral dual vector, as a real linear form. -/
def nativeRayPair (m : Center.Native.ToricCap.M) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
  ∑ j : Fin 3, (m j : ℝ) • LinearMap.proj j

private theorem nativeRayPair_ray (m : Center.Native.ToricCap.M)
    (σ : Center.Native.ToricCap.Tri) (i : Fin 3) :
    nativeRayPair m (nativeRealRay σ i)=(Center.Native.ToricCap.pair m (Center.Native.ToricCap.ray σ i) : ℝ) := by
  simp [nativeRayPair,nativeRealRay,Center.Native.ToricCap.pair]

/-- The dual basis of a triangle pairs to the Kronecker delta with its rays. -/
theorem nativeRayDual_pair (σ : Center.Native.ToricCap.Tri) (i j : Fin 3) :
    nativeRayPair (Center.Native.ToricCap.dual σ i) (nativeRealRay σ j)=if i=j then 1 else 0 := by
  rw [nativeRayPair_ray,Center.Native.ToricCap.pair_dual_ray]
  split <;> simp

private theorem nativeRayCone_sum_mem (σ : Center.Native.ToricCap.Tri) (J : Finset (Fin 3))
    (f : Fin 3 → Fin 3 → ℝ) (hf : ∀ i,f i ∈ nativeRayCone σ J) :
    ∑ i,f i ∈ nativeRayCone σ J := by
  choose t ht hs he using hf
  refine ⟨fun j => ∑ i,t i j,fun j => Finset.sum_nonneg (fun i _ => ht i j),?_,?_⟩
  · intro j hj
    exact Finset.sum_eq_zero (fun i _ => hs i j hj)
  · simp only [he,Finset.sum_smul]
    exact Finset.sum_comm

private theorem nativeRayCone_zero (σ : Center.Native.ToricCap.Tri) (J : Finset (Fin 3)) :
    (0 : Fin 3 → ℝ) ∈ nativeRayCone σ J :=
  ⟨0,fun _ => le_rfl,fun _ _ => rfl,by simp⟩

private theorem nativeRayCone_smul_ray (σ : Center.Native.ToricCap.Tri) (J : Finset (Fin 3))
    (i : Fin 3) (hi : i ∈ J) (t : ℝ) (ht : 0 ≤ t) :
    t • nativeRealRay σ i ∈ nativeRayCone σ J := by
  refine ⟨Pi.single i t,?_,?_,?_⟩
  · intro j
    simp only [Pi.single_apply]
    split <;> simp_all
  · intro j hj
    have hji : j ≠ i := by rintro rfl; exact hj hi
    simp [hji]
  · simp [Pi.single_apply,ite_smul]

private theorem nativeRayCone_support (σ τ : Center.Native.ToricCap.Tri) (K : Finset (Fin 3))
    (t : Fin 3 → ℝ) (ht : ∀ i,0 ≤ t i)
    (hv : (∑ i,t i • nativeRealRay σ i) ∈ nativeRayCone τ K) :
    ∀ i,t i ≠ 0 → ∃ j ∈ K,nativeRealRay σ i=nativeRealRay τ j := by
  classical
  have hall (i : Fin 3) (hi : t i ≠ 0) : ∃ j,nativeRealRay σ i=nativeRealRay τ j := by
    by_contra h
    have hn : ∀ j,Center.Native.ToricCap.ray τ j ≠ Center.Native.ToricCap.ray σ i := by
      intro j he
      apply h
      exact ⟨j,funext (fun k => congrArg (Int.cast : ℤ → ℝ) (congrFun he k).symm)⟩
    obtain ⟨m,hmτ,hmσ,hmi⟩ := Center.Native.ToricCap.exists_separating τ σ i hn
    let l := nativeRayPair m
    have hσ (j : Fin 3) : 0 ≤ l (nativeRealRay σ j) := by
      rw [nativeRayPair_ray]
      exact_mod_cast hmσ j
    have hτ (j : Fin 3) : l (nativeRealRay τ j) ≤ 0 := by
      rw [nativeRayPair_ray]
      exact_mod_cast hmτ j
    have hi' : 0 < l (nativeRealRay σ i) := by
      rw [nativeRayPair_ray]
      exact_mod_cast hmi
    obtain ⟨u,hu,hus,he⟩ := hv
    have hle : ∑ j,t j*l (nativeRealRay σ j) ≤ 0 := by
      have he' := congrArg l he
      simp only [map_sum,map_smul,smul_eq_mul] at he'
      rw [he']
      exact Finset.sum_nonpos (fun j _ => mul_nonpos_of_nonneg_of_nonpos (hu j) (hτ j))
    have hterm : t i*l (nativeRealRay σ i) ≤ ∑ j,t j*l (nativeRealRay σ j) :=
      Finset.single_le_sum (fun j _ => mul_nonneg (ht j) (hσ j)) (Finset.mem_univ i)
    exact (not_lt_of_ge (hterm.trans hle)) (mul_pos (lt_of_le_of_ne (ht i) (Ne.symm hi)) hi')
  intro i hi
  obtain ⟨j,hij⟩ := hall i hi
  refine ⟨j,?_,hij⟩
  by_contra hj
  let l := nativeRayPair (Center.Native.ToricCap.dual τ j)
  have hli : l (nativeRealRay σ i)=1 := by rw [hij,nativeRayDual_pair]; simp
  have hlk (k : Fin 3) (hki : k ≠ i) : t k*l (nativeRealRay σ k)=0 := by
    by_cases hk : t k=0
    · rw [hk,zero_mul]
    obtain ⟨k',hkk'⟩ := hall k hk
    have hk'j : k' ≠ j := by
      intro h
      have he : nativeRealRay σ k=nativeRealRay σ i := hkk'.trans (h ▸ hij.symm)
      have he' : Center.Native.ToricCap.ray σ k=Center.Native.ToricCap.ray σ i := by
        ext a
        have h := congrFun he a
        dsimp [nativeRealRay] at h
        exact_mod_cast h
      exact hki (Center.Native.ToricCap.ray_injective σ he')
    rw [hkk',nativeRayDual_pair,if_neg (Ne.symm hk'j),mul_zero]
  obtain ⟨u,hu,hus,he⟩ := hv
  have he' := congrArg l he
  simp only [map_sum,map_smul,smul_eq_mul] at he'
  have hleft : ∑ k,t k*l (nativeRealRay σ k)=t i := by
    rw [Finset.sum_eq_single i (fun k _ hk => hlk k hk) (by simp),hli,mul_one]
  have hright : ∑ k,u k*l (nativeRealRay τ k)=0 := by
    apply Finset.sum_eq_zero
    intro k _
    rw [nativeRayDual_pair]
    by_cases hk : j=k
    · subst k
      rw [hus j hj,zero_mul]
    · rw [if_neg hk,mul_zero]
  exact hi (hleft.symm.trans (he'.trans hright))

private theorem nativeRayCone_inter (σ τ : Center.Native.ToricCap.Tri) (J K : Finset (Fin 3)) :
    nativeRayCone σ J ∩ nativeRayCone τ K=
      nativeRayCone σ (J.filter (fun i => ∃ j ∈ K,nativeRealRay σ i=nativeRealRay τ j)) := by
  classical
  ext v
  constructor
  · rintro ⟨⟨t,ht,hs,hv⟩,hτ⟩
    have hsup := nativeRayCone_support σ τ K t ht (hv ▸ hτ)
    refine ⟨t,ht,?_,hv⟩
    intro i hi
    by_cases hiJ : i ∈ J
    · by_contra hti
      exact hi (Finset.mem_filter.mpr ⟨hiJ,hsup i hti⟩)
    · exact hs i hiJ
  · rintro ⟨t,ht,hs,hv⟩
    refine ⟨⟨t,ht,fun i hi => hs i (fun h => hi (Finset.mem_filter.mp h).1),hv⟩,?_⟩
    rw [hv]
    apply nativeRayCone_sum_mem
    intro i
    by_cases hi : i ∈ J.filter (fun i => ∃ j ∈ K,nativeRealRay σ i=nativeRealRay τ j)
    · obtain ⟨j,hj,he⟩ := (Finset.mem_filter.mp hi).2
      rw [he]
      exact nativeRayCone_smul_ray τ K j hj (t i) (ht i)
    · rw [hs i hi,zero_smul]
      exact nativeRayCone_zero τ K

/-- A face of a triangle cone spanned by fewer rays is a face. -/
theorem nativeRayCone_isFace (σ : Center.Native.ToricCap.Tri) (J K : Finset (Fin 3))
    (hK : K ⊆ J) (C D : SmoothCone 3) (hC : C.realCone=nativeRayCone σ K)
    (hD : D.realCone=nativeRayCone σ J) : C.IsFace D := by
  classical
  let l : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := ∑ i ∈ J \ K,nativeRayPair (Center.Native.ToricCap.dual σ i)
  have hlray (j : Fin 3) : l (nativeRealRay σ j)=if j ∈ J \ K then 1 else 0 := by
    simp [l,nativeRayDual_pair]
  have hl : ∀ v ∈ nativeRayCone σ J,0 ≤ l v := by
    rintro v ⟨t,ht,hs,rfl⟩
    rw [map_sum]
    apply Finset.sum_nonneg
    intro i _
    rw [map_smul,smul_eq_mul,hlray]
    split <;> simp_all
  have he : J.filter (fun i => l (nativeRealRay σ i)=0)=K := by
    ext i
    simp only [Finset.mem_filter,hlray]
    by_cases hi : i ∈ K
    · simp [hi,hK hi]
    · by_cases hiJ : i ∈ J <;> simp [hi,hiJ]
  refine ⟨l,by simpa only [hD] using hl,?_⟩
  rw [hC,hD,nativeRayCone_cut σ J l hl,he]

private theorem nativeSmoothCone_exists (i : NativeFanIndex) :
    ∃ C : SmoothCone 3,C.realCone=i.val ∧ ∀ j,j.val<C.dimension → C.basis j 2=1 := by
  obtain ⟨a,b,d,J,he⟩ := i.property
  refine ⟨nativeFaceSmoothCone a b d J,(nativeFaceSmoothCone_realCone a b d J).trans he.symm,?_⟩
  intro j _hj
  simp only [nativeFaceSmoothCone,Module.Basis.reindex_apply,Equiv.symm_symm,nativeRayBasis_apply]
  generalize nativeFaceOrder J j = k
  cases d <;> fin_cases k <;> simp [nativeUpRays,nativeDownRays]

private def nativeFanCone (i : NativeFanIndex) : SmoothCone 3 :=
  Classical.choose (nativeSmoothCone_exists i)

private theorem nativeFanCone_eq (i : NativeFanIndex) : (nativeFanCone i).realCone=i.val :=
  (Classical.choose_spec (nativeSmoothCone_exists i)).1

private theorem nativeRayCone_index (σ : Center.Native.ToricCap.Tri) (J : Finset (Fin 3)) :
    ∃ i : NativeFanIndex,i.val=nativeRayCone σ J := by
  let d := !σ.2.2
  have he : nativeRayCone σ J=nativeFaceCone σ.1 σ.2.1 d J := by
    simpa [d] using nativeRayCone_faceCone σ.1 σ.2.1 d J
  exact ⟨⟨nativeRayCone σ J,σ.1,σ.2.1,d,J,he⟩,rfl⟩

private theorem nativeFanCone_faces (i : NativeFanIndex) (C : SmoothCone 3)
    (hC : C.IsFace (nativeFanCone i)) : ∃ j,(nativeFanCone j).realCone=C.realCone := by
  obtain ⟨a,b,d,J,hi⟩ := i.property
  let σ : Center.Native.ToricCap.Tri := (a,b,!d)
  have he : (nativeFanCone i).realCone=nativeRayCone σ J :=
    (nativeFanCone_eq i).trans (hi.trans (nativeRayCone_faceCone a b d J).symm)
  obtain ⟨l,hl,hcl⟩ := hC
  rw [he] at hl hcl
  obtain ⟨j,hj⟩ := nativeRayCone_index σ (J.filter (fun k => l (nativeRealRay σ k)=0))
  refine ⟨j,?_⟩
  rw [nativeFanCone_eq,hj,hcl,nativeRayCone_cut σ J l hl]

private theorem nativeFanCone_intersections (i j : NativeFanIndex) :
    ∃ k,(nativeFanCone k).IsFace (nativeFanCone i) ∧ (nativeFanCone k).IsFace (nativeFanCone j) ∧
      (nativeFanCone k).realCone=(nativeFanCone i).realCone ∩ (nativeFanCone j).realCone := by
  classical
  obtain ⟨a,b,d,J,hi⟩ := i.property
  obtain ⟨a',b',d',K,hj⟩ := j.property
  let σ : Center.Native.ToricCap.Tri := (a,b,!d)
  let τ : Center.Native.ToricCap.Tri := (a',b',!d')
  have heᵢ : (nativeFanCone i).realCone=nativeRayCone σ J :=
    (nativeFanCone_eq i).trans (hi.trans (nativeRayCone_faceCone a b d J).symm)
  have heⱼ : (nativeFanCone j).realCone=nativeRayCone τ K :=
    (nativeFanCone_eq j).trans (hj.trans (nativeRayCone_faceCone a' b' d' K).symm)
  let L := J.filter (fun u => ∃ v ∈ K,nativeRealRay σ u=nativeRealRay τ v)
  obtain ⟨k,hk⟩ := nativeRayCone_index σ L
  have hek : (nativeFanCone k).realCone=nativeRayCone σ L := (nativeFanCone_eq k).trans hk
  have hinter : (nativeFanCone k).realCone=(nativeFanCone i).realCone ∩ (nativeFanCone j).realCone := by
    rw [hek,heᵢ,heⱼ,nativeRayCone_inter]
  refine ⟨k,nativeRayCone_isFace σ J L (Finset.filter_subset _ _) _ _ hek heᵢ,?_,hinter⟩
  apply nativeRayCone_isFace τ K
    (K.filter (fun v => ∃ u ∈ J,nativeRealRay τ v=nativeRealRay σ u)) (Finset.filter_subset _ _) _ _ _ heⱼ
  rw [hinter,heᵢ,heⱼ,Set.inter_comm,nativeRayCone_inter]

def nativeSmoothFan : SmoothFan 3 NativeFanIndex := {
  cone := nativeFanCone
  injective := by
    intro i j h
    apply Subtype.ext
    simpa only [nativeFanCone_eq] using h
  faces := nativeFanCone_faces
  intersections := nativeFanCone_intersections }

theorem nativeSmoothFan_cones (i : NativeFanIndex) : (nativeSmoothFan.cone i).realCone=i.val :=
  nativeFanCone_eq i

def nativeFanHeightOne : HeightOneFan nativeSmoothFan := by
  intro i j hj
  exact (Classical.choose_spec (nativeSmoothCone_exists i)).2 j hj

private theorem nativeRealRay_shear (ell : Fin 2 → ℤ) (σ : Center.Native.ToricCap.Tri) (i : Fin 3) :
    realShearEquiv Center.Native.B₀ ell (nativeRealRay σ i)=
      nativeRealRay (Center.Native.ToricCap.shift (ell 1,-ell 0) σ) i := by
  have h := Center.Native.ToricCap.ray_shift (ell 1,-ell 0) σ i
  ext j
  change realLatticeShear Center.Native.B₀ ell (nativeRealRay σ i) j=_
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp only [realLatticeShear,Fin.lastCases_last]
    simp [nativeRealRay,h,Center.Native.ToricCap.latticeShift]
  · simp only [realLatticeShear,Fin.lastCases_castSucc]
    fin_cases k <;> simp [nativeRealRay,h,Center.Native.ToricCap.latticeShift,
      Center.Native.B₀,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]

/-- The lattice shear by `ℓ` translates the triangle cones by `(ℓ₁, -ℓ₀)`. -/
theorem nativeRayCone_shear (ell : Fin 2 → ℤ) (σ : Center.Native.ToricCap.Tri) (J : Finset (Fin 3)) :
    realLatticeShear Center.Native.B₀ ell '' nativeRayCone σ J=
      nativeRayCone (Center.Native.ToricCap.shift (ell 1,-ell 0) σ) J := by
  let S := realShearEquiv Center.Native.B₀ ell
  have hs (t : Fin 3 → ℝ) : S (∑ i,t i • nativeRealRay σ i)=
      ∑ i,t i • nativeRealRay (Center.Native.ToricCap.shift (ell 1,-ell 0) σ) i := by
    simp only [map_sum,map_smul,nativeRealRay_shear,S]
  ext v
  constructor
  · rintro ⟨w,⟨t,ht,hJ,rfl⟩,rfl⟩
    exact ⟨t,ht,hJ,hs t⟩
  · rintro ⟨t,ht,hJ,rfl⟩
    exact ⟨∑ i,t i • nativeRealRay σ i,⟨t,ht,hJ,rfl⟩,hs t⟩

private def nativeFanShift (ell : Fin 2 → ℤ) (i : NativeFanIndex) : NativeFanIndex :=
  ⟨realLatticeShear Center.Native.B₀ ell '' i.val,by
    obtain ⟨a,b,d,J,hi⟩ := i.property
    rw [hi,← nativeRayCone_faceCone,nativeRayCone_shear]
    refine ⟨a+ell 1,b-ell 0,d,J,?_⟩
    simpa [Center.Native.ToricCap.shift,sub_eq_add_neg] using
      nativeRayCone_faceCone (a+ell 1) (b-ell 0) d J⟩

private theorem nativeRealShear_zero (v : Fin 3 → ℝ) :
    realLatticeShear Center.Native.B₀ 0 v=v := by
  ext i
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp only [realLatticeShear,Fin.lastCases_last]
  · simp [realLatticeShear]

private theorem nativeRealShear_add (ell μ : Fin 2 → ℤ) (v : Fin 3 → ℝ) :
    realLatticeShear Center.Native.B₀ ell (realLatticeShear Center.Native.B₀ μ v)=
      realLatticeShear Center.Native.B₀ (ell+μ) v := by
  ext i
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp only [realLatticeShear,Fin.lastCases_last]
  · simp only [realLatticeShear,Fin.lastCases_castSucc,Fin.lastCases_last]
    fin_cases k <;> simp [Center.Native.B₀,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring

private theorem nativeFanShift_zero (i : NativeFanIndex) : nativeFanShift 0 i=i := by
  apply Subtype.ext
  change realLatticeShear Center.Native.B₀ 0 '' i.val=i.val
  simp only [show realLatticeShear Center.Native.B₀ 0=id from funext nativeRealShear_zero,Set.image_id]

private theorem nativeFanShift_add (ell μ : Fin 2 → ℤ) (i : NativeFanIndex) :
    nativeFanShift ell (nativeFanShift μ i)=nativeFanShift (ell+μ) i := by
  apply Subtype.ext
  change realLatticeShear Center.Native.B₀ ell '' (realLatticeShear Center.Native.B₀ μ '' i.val)=_
  rw [Set.image_image]
  congr 1
  funext v
  exact nativeRealShear_add ell μ v

private def nativeFanPermutation (ell : Fin 2 → ℤ) : Equiv.Perm NativeFanIndex where
  toFun := nativeFanShift ell
  invFun := nativeFanShift (-ell)
  left_inv i := by rw [nativeFanShift_add,neg_add_cancel,nativeFanShift_zero]
  right_inv i := by rw [nativeFanShift_add,add_neg_cancel,nativeFanShift_zero]

def nativeFanShears : ShearInvariantFan nativeSmoothFan Center.Native.B₀ := {
  permutation := {
    toFun := fun ell => nativeFanPermutation (Multiplicative.toAdd ell)
    map_one' := by ext i; exact nativeFanShift_zero i
    map_mul' := by
      intro ell μ
      ext i
      exact (nativeFanShift_add (Multiplicative.toAdd ell) (Multiplicative.toAdd μ) i).symm }
  cones := by
    intro ell i
    rw [nativeSmoothFan_cones,nativeSmoothFan_cones]
    rfl }

theorem nativeFan_translation_label (j : Fin 2 → ℤ) :
    -Center.Native.B₀.mulVec j = ![-j 1,j 0] := by
  ext i
  fin_cases i <;> simp [Center.Native.B₀,dotProduct,Fin.sum_univ_succ]

theorem nativeFan_translation_full : Function.Surjective (fun ell : Fin 2 → ℤ => Center.Native.B₀.mulVec ell) := by
  intro j
  refine ⟨![-j 1,j 0],?_⟩
  ext i
  fin_cases i <;> simp [Center.Native.B₀,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]

def nativeUnits (c : ℂ) (hc : AdmissibleConstant c) :
    HolomorphicUnitCocycle 2 (nativeCuspPeriodData c hc).radius where
  value := cuspUnit (nativeCuspPeriodData c hc)
  holomorphic := fun ell j => (cuspUnit_holomorphic_cocycle (nativeCuspPeriodData c hc) ell 0).1 j
  nonzero := fun ell q _ j => (cuspUnit_holomorphic_cocycle (nativeCuspPeriodData c hc) ell 0).2.1 q j
  zero := fun q _ j => (cuspUnit_holomorphic_cocycle (nativeCuspPeriodData c hc) 0 0).2.2.1 q j
  add := fun ell μ q _ j => (cuspUnit_holomorphic_cocycle (nativeCuspPeriodData c hc) ell μ).2.2.2 q j

theorem native_units_filled_chart_holomorphic (c : ℂ) (hc : AdmissibleConstant c) (ell : Fin 2 → ℤ) :
    Bihol (toricTubeAtlas nativeSmoothFan nativeFanHeightOne (nativeCuspPeriodData c hc).radius).charts
      (toricTubeAtlas nativeSmoothFan nativeFanHeightOne (nativeCuspPeriodData c hc).radius).charts
      (correctedToricAction nativeSmoothFan nativeFanHeightOne Center.Native.B₀ nativeFanShears
        (nativeCuspPeriodData c hc).radius (nativeUnits c hc) ell) :=
  correctedToricAction_biholomorphic nativeSmoothFan nativeFanHeightOne Center.Native.B₀ nativeFanShears
    (nativeCuspPeriodData c hc).radius (nativeUnits c hc) ell
end Center.Native.Complex

namespace Center.Native.Complex
open ComplexGeometry
theorem nativeFan_existing_rays (a b : ℤ) (i j : Fin 3) :
    nativeUpRays a b j i=Center.Native.ToricCap.ray (a,b,true) i j ∧
    nativeDownRays a b j i=Center.Native.ToricCap.ray (a,b,false) i j := by
  fin_cases i <;> fin_cases j <;> simp [nativeUpRays,nativeDownRays,Center.Native.ToricCap.ray]

theorem nativeFan_existing_latticeShift (j : Fin 2 → ℤ) (v : Fin 3 → ℤ) :
    latticeShear Center.Native.B₀ (-j) v=Center.Native.ToricCap.latticeShift (-j 1,j 0) v := by
  ext i
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp only [latticeShear,Fin.lastCases_last]
    rfl
  · simp only [latticeShear,Fin.lastCases_castSucc]
    fin_cases k <;> simp [Center.Native.ToricCap.latticeShift,Center.Native.B₀,
      Matrix.mulVec,dotProduct,Fin.sum_univ_succ]

end Center.Native.Complex
end
