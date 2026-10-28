import Lib.Geometry.Complex.Cusp.PeriodLattice
import Lib.Geometry.Complex.Cusp.ExponentialQuotient
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible

/-!
# Pure periods and the obstruction to discarding the correction

A biholomorphism of complex tori `ℂ^g / Λ → ℂ^h / Λ'` lifts to the universal covers; the
differences of the lift along lattice vectors are lattice vectors, so the lift is a real-linear map
plus a bounded periodic function, hence complex-affine on every complex line (Liouville), hence
affine: `v ↦ L v + b` with `L Λ = Λ'`. Conversely such affine maps descend. The same argument on the
fibres of a biholomorphism of logarithmic cusp quotients over the disc gives a holomorphic
`L(ζ)` with `L(ζ) [1, Q(ζ)] = [1, Q'(ζ)] S` for one integral unimodular `S`. For the period frames
`[1, ζ]` and `[1, ζ + diag(q, 0)]` this equation has no solution, although both have monodromy `-1`
and the same limit at `q = 0`.
-/

noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Matrix
namespace ComplexGeometry.CuspFilling

/-! ### Tori as complex manifolds -/

section Torus

variable {g : ℕ} (Λ : Submodule ℤ (Fin g → ℂ)) [DiscreteTopology Λ]

/-- The translations by a discrete lattice form a quotient covering. -/
private theorem lattice_covering :
    IsQuotientCoveringMap Λ.mkQ (Multiplicative Λ.toAddSubgroup) :=
  (AddSubgroup.isAddQuotientCoveringMap_of_comm Λ.toAddSubgroup
    (isDiscrete_iff_discreteTopology.2 ‹_›)).toMultiplicative _

omit [DiscreteTopology Λ] in
private theorem lattice_translation_holomorphic (γ : Multiplicative Λ.toAddSubgroup) :
    ContMDiff 𝓘(ℂ, Fin g → ℂ) 𝓘(ℂ, Fin g → ℂ) 1 (fun x : Fin g → ℂ => γ • x) := by
  have h : (fun x : Fin g → ℂ => γ • x)=
      fun x => ((Multiplicative.toAdd γ : Λ.toAddSubgroup) : Fin g → ℂ)+x := rfl
  rw [h]
  exact contMDiff_const.add contMDiff_id

end Torus

/-- The complex structure of a complex torus. -/
def latticeAtlas {g : ℕ} (Λ : Submodule ℤ (Fin g → ℂ))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] : Atlas (Fin g → ℂ) ((Fin g → ℂ) ⧸ Λ) :=
  quotientAtlas ⟨inferInstance,inferInstance⟩ (lattice_covering Λ) (lattice_translation_holomorphic Λ)

/-! ### Lifts through local biholomorphisms and Liouville on complex lines -/

section Lift
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E' N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace E' P]

/-- A continuous lift of a holomorphic map through a local biholomorphism is holomorphic. -/
private theorem holomorphic_lift {q : N → P} (hq : IsLocalDiffeomorph 𝓘(ℂ, E') 𝓘(ℂ, E') 1 q)
    {F : M → N} (hF : Continuous F) (h : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E') 1 (q ∘ F)) :
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E') 1 F := by
  intro x
  obtain ⟨Φ,hxΦ,heq⟩ := hq (F x)
  have hev : F =ᶠ[𝓝 x] Φ.toPartialEquiv.symm ∘ (q ∘ F) := by
    filter_upwards [hF.continuousAt.preimage_mem_nhds (Φ.open_source.mem_nhds hxΦ)] with y hy
    simp only [Function.comp_apply,heq hy]
    exact (Φ.left_inv hy).symm
  have hmem : q (F x) ∈ Φ.target := by rw [heq hxΦ]; exact Φ.map_source hxΦ
  have h1 : ContMDiffAt 𝓘(ℂ, E') 𝓘(ℂ, E') 1 Φ.toPartialEquiv.symm (q (F x)) :=
    (Φ.contMDiffOn_invFun _ hmem).contMDiffAt (Φ.open_target.mem_nhds hmem)
  exact (h1.comp x (h x)).congr_of_eventuallyEq hev

end Lift

/-- An entire function of linear growth is affine. -/
private theorem affine_of_linear_growth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] {φ : ℂ → V} (hφ : Differentiable ℂ φ) {C : ℝ}
    (hC : ∀ t, ‖φ t‖ ≤ C*(1+‖t‖)) (t : ℂ) : φ t=φ 0+t • (φ 1-φ 0) := by
  have hC0 : 0 ≤ C := by
    have h := hC 0
    simp only [norm_zero,add_zero,mul_one] at h
    exact (norm_nonneg _).trans h
  have hd : Differentiable ℂ (deriv φ) := fun z => ((hφ.analyticAt z).deriv).differentiableAt
  have hb : Bornology.IsBounded (range (deriv φ)) := by
    refine isBounded_iff_forall_norm_le.2 ⟨2*C,?_⟩
    rintro _ ⟨z,rfl⟩
    have hR : 0 < 1+‖z‖ := by positivity
    have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hφ.diffContOnCl
      (C := C*(2*(1+‖z‖))) fun w hw => by
        refine (hC w).trans (mul_le_mul_of_nonneg_left ?_ hC0)
        have : ‖w‖ ≤ ‖z‖+(1+‖z‖) := by
          have := norm_le_norm_add_norm_sub' w z
          rw [mem_sphere_iff_norm] at hw
          linarith
        linarith
    rwa [mul_div_assoc,mul_div_cancel_right₀ _ hR.ne',mul_comm] at h
  set c := deriv φ 0
  have hconst : ∀ z, deriv φ z=c := fun z => hd.apply_eq_apply_of_bounded hb z 0
  let ψ : ℂ → V := fun t => φ t-t • c
  have hψd : Differentiable ℂ ψ := hφ.sub (differentiable_id.smul_const c)
  have hψ : ∀ z, deriv ψ z=0 := by
    intro z
    have h1 : HasDerivAt ψ (deriv φ z-(1:ℂ) • c) z :=
      (hφ z).hasDerivAt.sub ((hasDerivAt_id z).smul_const c)
    rw [h1.deriv,hconst,one_smul,sub_self]
  have hψc := is_const_of_deriv_eq_zero hψd hψ
  have h0 : φ t-t • c=φ 0 := by
    have := hψc t 0
    simpa [ψ] using this
  have h1 : φ 1-(1:ℂ) • c=φ 0 := by
    have := hψc 1 0
    simpa [ψ] using this
  rw [one_smul] at h1
  have hc : c=φ 1-φ 0 := by rw [← h1]; abel
  rw [← hc]
  rw [← h0]
  abel

/-! ### Holomorphic maps of tori are affine -/

section TorusLift
variable {g h : ℕ} (Λ : Submodule ℤ (Fin g → ℂ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
  (Λ' : Submodule ℤ (Fin h → ℂ)) [DiscreteTopology Λ'] [IsZLattice ℝ Λ']

private theorem lattice_local :
    letI := (latticeAtlas Λ).charts
    IsLocalDiffeomorph 𝓘(ℂ, Fin g → ℂ) 𝓘(ℂ, Fin g → ℂ) 1 Λ.mkQ :=
  (ComplexManifold.quotient_isManifold (lattice_covering Λ) (lattice_translation_holomorphic Λ)).2

omit [IsZLattice ℝ Λ] in
/-- A continuous map into a lattice from a connected space is constant. -/
private theorem lattice_valued_constant {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    {D : Y → Fin g → ℂ} (hD : Continuous D) (hmem : ∀ y, D y ∈ Λ) (y y' : Y) : D y=D y' := by
  let D' : Y → Λ := fun y => ⟨D y,hmem y⟩
  have hc : Continuous D' := hD.subtype_mk _
  have := ((IsLocallyConstant.iff_continuous D').2 hc).apply_eq_of_preconnectedSpace y y'
  exact congrArg Subtype.val this

omit [IsZLattice ℝ Λ'] in
/-- A holomorphic map of vector spaces whose differences along a full lattice lie in a discrete
lattice is complex-affine. -/
private theorem equivariant_affine {F : (Fin g → ℂ) → (Fin h → ℂ)} (hFd : Differentiable ℂ F)
    (hmem : ∀ l ∈ Λ, ∀ x, F (x+l)-F x ∈ Λ') :
    ∃ L : (Fin g → ℂ) →L[ℂ] (Fin h → ℂ), ∀ x, F x=L x+F 0 := by
  -- lattice translations shift the lift by lattice vectors
  have hFc : Continuous F := hFd.continuous
  have hdiff : ∀ l ∈ Λ, ∀ x, F (x+l)=F x+(F l-F 0) := by
    intro l hl x
    have := lattice_valued_constant Λ' ((hFc.comp (continuous_id.add continuous_const)).sub
      hFc) (fun y => hmem l hl y) x 0
    have h2 : F (x+l)-F x=F l-F 0 := by simpa using this
    exact eq_add_of_sub_eq' h2
  -- the lattice homomorphism and its real-linear extension
  let A : Λ →+ (Fin h → ℂ) :=
    { toFun := fun l => F l-F 0
      map_zero' := by simp
      map_add' := fun l l' => by
        change F (l+l')-F 0=(F l-F 0)+(F l'-F 0)
        rw [add_comm (l : Fin g → ℂ),hdiff l l.property]
        abel }
  let bZ := Module.Free.chooseBasis ℤ Λ
  let b := bZ.ofZLatticeBasis ℝ Λ
  let At : (Fin g → ℂ) →ₗ[ℝ] (Fin h → ℂ) := b.constr ℝ fun i => A (bZ i)
  have hAt : ∀ l : Λ, At l=A l := by
    have hext : (At.restrictScalars ℤ).comp Λ.subtype=A.toIntLinearMap := bZ.ext fun i => by
      simp only [LinearMap.comp_apply,Submodule.subtype_apply,LinearMap.restrictScalars_apply,
        AddMonoidHom.coe_toIntLinearMap,At]
      rw [← Module.Basis.ofZLatticeBasis_apply ℝ Λ bZ i,Module.Basis.constr_basis]
    intro l
    exact LinearMap.congr_fun hext l
  have hAtc : Continuous At := LinearMap.continuous_of_finiteDimensional At
  let H : (Fin g → ℂ) → (Fin h → ℂ) := fun x => F x-At x
  have hHc : Continuous H := hFc.sub hAtc
  have hHper : ∀ l ∈ Λ, ∀ x, H (x+l)=H x := by
    intro l hl x
    have h1 := hAt ⟨l,hl⟩
    simp only [H,map_add,hdiff l hl x]
    change F x+(F l-F 0)-(At x+At l)=F x-At x
    rw [h1]
    change F x+(F l-F 0)-(At x+(F l-F 0))=F x-At x
    abel
  -- the periodic part is bounded
  obtain ⟨M,hM⟩ : ∃ M, ∀ x, ‖H x‖ ≤ M := by
    have hK : IsCompact (closure (ZSpan.fundamentalDomain b)) :=
      (ZSpan.fundamentalDomain_isBounded b).isCompact_closure
    obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hHc.continuousOn
    refine ⟨M,fun x => ?_⟩
    have hfl : (ZSpan.floor b x : Fin g → ℂ) ∈ Λ := by
      have h1 : (ZSpan.floor b x : Fin g → ℂ) ∈ Submodule.span ℤ (Set.range b) := (ZSpan.floor b x).2
      exact (congrArg (fun S : Submodule ℤ (Fin g → ℂ) => (ZSpan.floor b x : Fin g → ℂ) ∈ S)
        (Module.Basis.ofZLatticeBasis_span ℝ Λ bZ)).mp h1
    have hx : x=ZSpan.fract b x+ZSpan.floor b x := by rw [ZSpan.fract_apply]; abel
    rw [hx,hHper _ hfl]
    exact hM _ (subset_closure (ZSpan.fract_mem_fundamentalDomain b x))
  let Atc := LinearMap.toContinuousLinearMap At
  have hgrowth : ∀ x, ‖F x‖ ≤ ‖Atc‖*‖x‖+M := by
    intro x
    have h1 : F x=Atc x+H x := by simp only [H,Atc,LinearMap.coe_toContinuousLinearMap']; abel
    rw [h1]
    exact (norm_add_le _ _).trans (add_le_add (Atc.le_opNorm x) (hM x))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  -- the lift is complex-affine on every complex line
  have hline : ∀ x v : Fin g → ℂ, ∀ t : ℂ, F (x+t • v)=F x+t • (F (x+v)-F x) := by
    intro x v t
    have hφ : Differentiable ℂ (fun t : ℂ => F (x+t • v)) :=
      hFd.comp ((differentiable_const x).add (differentiable_id.smul_const v))
    have := affine_of_linear_growth hφ (C := ‖Atc‖*(‖x‖+‖v‖)+M) (fun t => by
      refine (hgrowth _).trans ?_
      have h1 : ‖x+t • v‖ ≤ (‖x‖+‖v‖)*(1+‖t‖) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul]
        nlinarith [norm_nonneg x,norm_nonneg v,norm_nonneg t]
      have h2 := mul_le_mul_of_nonneg_left h1 (norm_nonneg Atc)
      nlinarith [norm_nonneg t,norm_nonneg Atc,norm_nonneg x,norm_nonneg v]) t
    simpa using this
  -- hence linear up to translation
  have hsmul : ∀ (t : ℂ) x, F (t • x)-F 0=t • (F x-F 0) := by
    intro t x
    have := hline 0 x t
    simp only [zero_add] at this
    rw [this]
    abel
  have hadd : ∀ x y, F (x+y)-F 0=(F x-F 0)+(F y-F 0) := by
    intro x y
    have h1 := hline x (y-x) (1/2)
    have h2 := hsmul (1/2) (x+y)
    have he : x+(1/2:ℂ) • (y-x)=(1/2:ℂ) • (x+y) := by module
    rw [he,add_sub_cancel] at h1
    have h3 : F ((1/2:ℂ) • (x+y))=F 0+(1/2:ℂ) • (F (x+y)-F 0) := by rw [← h2]; abel
    rw [h3] at h1
    have h4 : (2:ℂ) • (F 0+(1/2:ℂ) • (F (x+y)-F 0))=(2:ℂ) • (F x+(1/2:ℂ) • (F y-F x)) := by rw [h1]
    simp only [smul_add,smul_sub,smul_smul] at h4
    norm_num at h4
    linear_combination (norm := module) h4
  let Lin : (Fin g → ℂ) →ₗ[ℂ] (Fin h → ℂ) :=
    { toFun := fun x => F x-F 0
      map_add' := hadd
      map_smul' := hsmul }
  refine ⟨LinearMap.toContinuousLinearMap Lin,fun x => ?_⟩
  change F x=(F x-F 0)+F 0
  abel


/-- A holomorphic map of tori lifts to a complex-affine map of the covering spaces. -/
private theorem torus_lift_affine (f : (Fin g → ℂ) ⧸ Λ → (Fin h → ℂ) ⧸ Λ')
    (hf : Hol (latticeAtlas Λ).charts (latticeAtlas Λ').charts f) :
    ∃ L : (Fin g → ℂ) →L[ℂ] (Fin h → ℂ), ∃ b : Fin h → ℂ,
      ∀ x, f (Λ.mkQ x)=Λ'.mkQ (L x+b) := by
  let _ := (latticeAtlas Λ).charts
  let _ := (latticeAtlas Λ').charts
  have hfc : Continuous f := ContMDiff.continuous (I := 𝓘(ℂ, Fin g → ℂ)) (I' := 𝓘(ℂ, Fin h → ℂ)) hf
  have hfq : Continuous (f ∘ Λ.mkQ) := hfc.comp continuous_quot_mk
  obtain ⟨e₀,he₀⟩ := Λ'.mkQ_surjective (f (Λ.mkQ 0))
  obtain ⟨F,⟨-,hFlift⟩,-⟩ := (lattice_covering Λ').isCoveringMap.existsUnique_continuousMap_lifts
    ⟨f ∘ Λ.mkQ,hfq⟩ 0 e₀ he₀
  have hF : ∀ x, Λ'.mkQ (F x)=f (Λ.mkQ x) := congrFun hFlift
  have hFh : ContMDiff 𝓘(ℂ, Fin g → ℂ) 𝓘(ℂ, Fin h → ℂ) 1 F := by
    refine holomorphic_lift (lattice_local Λ') F.continuous ?_
    have h1 : Λ'.mkQ ∘ F=f ∘ Λ.mkQ := funext hF
    rw [h1]
    exact (hf : ContMDiff 𝓘(ℂ, Fin g → ℂ) 𝓘(ℂ, Fin h → ℂ) 1 f).comp (lattice_local Λ).contMDiff
  have hFd : Differentiable ℂ F := (contMDiff_iff_contDiff.1 hFh).differentiable one_ne_zero
  have hmem : ∀ l ∈ Λ, ∀ y, F (y+l)-F y ∈ Λ' := fun l hl y => by
    rw [← Submodule.Quotient.eq]
    change Λ'.mkQ (F (y+l))=Λ'.mkQ (F y)
    rw [hF,hF]
    congr 1
    exact (Submodule.Quotient.eq Λ).2 (by simpa using hl)
  obtain ⟨L,hL⟩ := equivariant_affine Λ Λ' hFd hmem
  refine ⟨L,F 0,fun x => ?_⟩
  rw [← hF,hL x]

end TorusLift

/-- A biholomorphism of complex tori is induced by a complex-affine map carrying one lattice onto
the other. -/
theorem torus_affine_lift {g h : ℕ}
    (Λ : Submodule ℤ (Fin g → ℂ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (Λ' : Submodule ℤ (Fin h → ℂ)) [DiscreteTopology Λ'] [IsZLattice ℝ Λ']
    (f : ((Fin g → ℂ) ⧸ Λ) ≃ₜ ((Fin h → ℂ) ⧸ Λ'))
    (hf : Bihol (latticeAtlas Λ).charts (latticeAtlas Λ').charts f) :
    ∃ L : (Fin g → ℂ) ≃L[ℂ] (Fin h → ℂ), ∃ b : Fin h → ℂ,
      (∀ x, x ∈ Λ ↔ L x ∈ Λ') ∧ ∀ x, f (Λ.mkQ x)=Λ'.mkQ (L x+b) := by
  obtain ⟨L,b,hL⟩ := torus_lift_affine Λ Λ' f hf.1
  obtain ⟨L',b',hL'⟩ := torus_lift_affine Λ' Λ f.symm hf.2
  -- the two linear parts are inverse
  have hinv₁ : ∀ x, L' (L x)=x := by
    have hmem : ∀ x, L' (L x+b)+b'-x ∈ Λ := fun x => by
      rw [← Submodule.Quotient.eq]
      change Λ.mkQ (L' (L x+b)+b')=Λ.mkQ x
      rw [← hL',← hL,Homeomorph.symm_apply_apply]
    intro x
    have := lattice_valued_constant Λ (((L'.continuous.comp ((L.continuous.add continuous_const))).add
      continuous_const).sub continuous_id) hmem x 0
    have h2 : L' (L x+b)+b'-x=L' (L 0+b)+b'-0 := this
    rw [map_add,map_zero,zero_add] at h2
    linear_combination (norm := module) h2
  have hinv₂ : ∀ y, L (L' y)=y := by
    have hmem : ∀ y, L (L' y+b')+b-y ∈ Λ' := fun y => by
      rw [← Submodule.Quotient.eq]
      change Λ'.mkQ (L (L' y+b')+b)=Λ'.mkQ y
      rw [← hL,← hL',Homeomorph.apply_symm_apply]
    intro y
    have := lattice_valued_constant Λ' (((L.continuous.comp ((L'.continuous.add continuous_const))).add
      continuous_const).sub continuous_id) hmem y 0
    have h2 : L (L' y+b')+b-y=L (L' 0+b')+b-0 := this
    rw [map_add,map_zero,zero_add] at h2
    linear_combination (norm := module) h2
  refine ⟨ContinuousLinearEquiv.equivOfInverse L L' hinv₁ hinv₂,b,fun x => ?_,hL⟩
  change x ∈ Λ ↔ L x ∈ Λ'
  constructor
  · intro hx
    have h1 : Λ.mkQ x=Λ.mkQ 0 := (Submodule.Quotient.eq Λ).2 (by simpa using hx)
    have h2 := hL x
    rw [h1,hL 0,map_zero,zero_add] at h2
    have := (Submodule.Quotient.eq Λ').1 h2.symm
    simpa using this
  · intro hx
    have h1 : f (Λ.mkQ x)=f (Λ.mkQ 0) := by
      rw [hL,hL,map_zero,zero_add]
      exact (Submodule.Quotient.eq Λ').2 (by simpa using hx)
    have := (Submodule.Quotient.eq Λ).1 (f.injective h1)
    simpa using this

/-- A complex-affine map carrying one lattice onto the other descends to a biholomorphism of the
tori. -/
theorem torus_affine_descend {g h : ℕ}
    (Λ : Submodule ℤ (Fin g → ℂ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (Λ' : Submodule ℤ (Fin h → ℂ)) [DiscreteTopology Λ'] [IsZLattice ℝ Λ']
    (L : (Fin g → ℂ) ≃L[ℂ] (Fin h → ℂ)) (b : Fin h → ℂ)
    (hL : ∀ x, x ∈ Λ ↔ L x ∈ Λ') :
    ∃ f : ((Fin g → ℂ) ⧸ Λ) ≃ₜ ((Fin h → ℂ) ⧸ Λ'),
      Bihol (latticeAtlas Λ).charts (latticeAtlas Λ').charts f ∧
      ∀ x, f (Λ.mkQ x)=Λ'.mkQ (L x+b) := by
  have hL' : ∀ y, y ∈ Λ' ↔ L.symm y ∈ Λ := fun y => by
    rw [hL,ContinuousLinearEquiv.apply_symm_apply]
  let φ : (Fin g → ℂ) ⧸ Λ → (Fin h → ℂ) ⧸ Λ' := Quotient.lift (fun x => Λ'.mkQ (L x+b))
    fun x y hxy => (Submodule.Quotient.eq Λ').2 (by
      have : x-y ∈ Λ := (Submodule.quotientRel_def Λ).1 hxy
      simpa [map_sub] using (hL (x-y)).1 this)
  let ψ : (Fin h → ℂ) ⧸ Λ' → (Fin g → ℂ) ⧸ Λ := Quotient.lift (fun y => Λ.mkQ (L.symm (y-b)))
    fun x y hxy => (Submodule.Quotient.eq Λ).2 (by
      have : x-y ∈ Λ' := (Submodule.quotientRel_def Λ').1 hxy
      simpa [map_sub] using (hL' (x-y)).1 this)
  have hφ (x : Fin g → ℂ) : φ (Λ.mkQ x)=Λ'.mkQ (L x+b) := rfl
  have hψ (y : Fin h → ℂ) : ψ (Λ'.mkQ y)=Λ.mkQ (L.symm (y-b)) := rfl
  have hφc : Continuous φ := continuous_quot_lift _
    (continuous_quot_mk.comp (L.continuous.add continuous_const))
  have hψc : Continuous ψ := continuous_quot_lift _
    (continuous_quot_mk.comp (L.symm.continuous.comp (continuous_id.sub continuous_const)))
  let e : ((Fin g → ℂ) ⧸ Λ) ≃ₜ ((Fin h → ℂ) ⧸ Λ') :=
    { toFun := φ
      invFun := ψ
      left_inv := fun t => by
        induction t using Quotient.inductionOn with
        | h x =>
          change ψ (φ (Λ.mkQ x))=Λ.mkQ x
          rw [hφ,hψ,add_sub_cancel_right,ContinuousLinearEquiv.symm_apply_apply]
      right_inv := fun t => by
        induction t using Quotient.inductionOn with
        | h y =>
          change φ (ψ (Λ'.mkQ y))=Λ'.mkQ y
          rw [hψ,hφ,ContinuousLinearEquiv.apply_symm_apply,sub_add_cancel]
      continuous_toFun := hφc
      continuous_invFun := hψc }
  refine ⟨e,⟨?_,?_⟩,hφ⟩
  · let _ := (latticeAtlas Λ).charts
    let _ := (latticeAtlas Λ').charts
    refine (ComplexManifold.holomorphic_quotient_iff (lattice_covering Λ)
      (lattice_translation_holomorphic Λ) _).2 ?_
    have h1 : e ∘ Λ.mkQ=Λ'.mkQ ∘ fun x => L x+b := rfl
    rw [h1]
    exact (lattice_local Λ').contMDiff.comp (by
      have : ContDiff ℂ 1 (fun x => L x+b) := L.contDiff.add contDiff_const
      exact this.contMDiff)
  · let _ := (latticeAtlas Λ).charts
    let _ := (latticeAtlas Λ').charts
    refine (ComplexManifold.holomorphic_quotient_iff (lattice_covering Λ')
      (lattice_translation_holomorphic Λ') _).2 ?_
    have h1 : e.symm ∘ Λ'.mkQ=Λ.mkQ ∘ fun y => L.symm (y-b) := rfl
    rw [h1]
    exact (lattice_local Λ).contMDiff.comp (by
      have : ContDiff ℂ 1 (fun y => L.symm (y-b)) := L.symm.contDiff.comp (contDiff_id.sub contDiff_const)
      exact this.contMDiff)

/-! ### Pure periods, the height of the logarithmic quotient, marked rigidity -/

private theorem cast_mulVec {g : ℕ} (B : Matrix (Fin g) (Fin g) ℤ) (m : Fin g → ℤ) :
    (B.map (Int.cast : ℤ → ℂ)).mulVec (fun i => (m i:ℂ))=fun i => ((B.mulVec m) i:ℂ) := by
  funext i
  exact (RingHom.map_mulVec (Int.castRingHom ℂ) B m i).symm

/-- The integral periods of `ζ B` and of `ζ` agree for a unimodular integral `B`. -/
theorem pure_period_lattice {g : ℕ} (B : Matrix (Fin g) (Fin g) ℤ)
    (hB : IsUnit B.det) (ζ : ℂ) :
    periodLattice (ζ • B.map (Int.cast : ℤ → ℂ))=periodLattice (ζ • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  ext v
  constructor
  · rintro ⟨n,m,rfl⟩
    refine ⟨n,B.mulVec m,?_⟩
    rw [Matrix.smul_mulVec,Matrix.smul_mulVec,cast_mulVec,Matrix.one_mulVec]
  · rintro ⟨n,m,rfl⟩
    refine ⟨n,B⁻¹.mulVec m,?_⟩
    rw [Matrix.smul_mulVec,Matrix.smul_mulVec,cast_mulVec,Matrix.one_mulVec,Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hB,Matrix.one_mulVec]

/-- The height `exp (2πiζ)` of the logarithmic cusp quotient. -/
def logQuotientHeight {g : ℕ} (D : CuspPeriodData g) : CuspLogQuotient D → ℂ :=
  Quotient.lift (fun p : LogStrip (cuspHeight D) × (Fin g → ℂ) => Complex.exp (2*Real.pi*Complex.I*p.1.val))
    fun p q h => by
      obtain ⟨k,-,-,hk,-⟩ := h
      rw [hk]
      exact (cuspExp_add_int _ k).symm

theorem logQuotientHeight_mk {g : ℕ} (D : CuspPeriodData g)
    (p : LogStrip (cuspHeight D) × (Fin g → ℂ)) :
    logQuotientHeight D (cuspLogMk D p)=Complex.exp (2*Real.pi*Complex.I*p.1.val) := rfl

/-- A linear change of frame preserving the marked first block preserves the frame. -/
theorem marked_period_rigidity {g : ℕ} (Q Q' L : Matrix (Fin g) (Fin g) ℂ)
    (h : L * Matrix.fromCols (1 : Matrix (Fin g) (Fin g) ℂ) Q=Matrix.fromCols (1 : Matrix (Fin g) (Fin g) ℂ) Q') :
    L=1 ∧ Q=Q' := by
  rw [Matrix.mul_fromCols,Matrix.fromCols_ext_iff,Matrix.mul_one] at h
  obtain ⟨h1,h2⟩ := h
  subst h1
  exact ⟨rfl,by rwa [Matrix.one_mul] at h2⟩

/-! ### Lifting maps of logarithmic cusp quotients -/

section Family
variable {g : ℕ}

private theorem logStrip_convex (Y : ℝ) : Convex ℝ (logStripOpen Y : Set ℂ) := by
  intro x hx y hy a b ha hb hab
  change Y < (a • x+b • y).im
  have hx' : Y < x.im := hx
  have hy' : Y < y.im := hy
  rw [Complex.add_im,Complex.smul_im,Complex.smul_im,smul_eq_mul,smul_eq_mul]
  rcases ha.lt_or_eq with ha' | ha'
  · have h1 := mul_lt_mul_of_pos_left hx' ha'
    have h2 := mul_le_mul_of_nonneg_left hy'.le hb
    have h3 : a*Y+b*Y=Y := by rw [← add_mul,hab,one_mul]
    linarith
  · subst ha'
    simp only [zero_add] at hab
    subst hab
    linarith

private theorem logStrip_nonempty (Y : ℝ) : (logStripOpen Y : Set ℂ).Nonempty :=
  ⟨Complex.I*((Y+1:ℝ):ℂ),by
    change Y < (Complex.I*((Y+1:ℝ):ℂ)).im
    simp⟩

private theorem logStrip_contractible (Y : ℝ) : ContractibleSpace (LogStrip Y) :=
  (logStrip_convex Y).contractibleSpace (logStrip_nonempty Y)

private theorem logStrip_locallyPathConnected (Y : ℝ) : LocallyPathConnectedSpace (LogStrip Y) :=
  (logStripOpen Y).isOpen.locallyPathConnectedSpace

/-- A nowhere vanishing continuous function on a simply connected, locally path-connected space is
`exp (2πi w)` for a continuous `w`. -/
private theorem exp_lift {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] [Nonempty A] {u : A → ℂ} (hu : Continuous u)
    (h0 : ∀ a, u a ≠ 0) : ∃ w : A → ℂ, Continuous w ∧ ∀ a, Complex.exp (2*Real.pi*Complex.I*w a)=u a := by
  set c : ℂ := 2*Real.pi*Complex.I with hcdef
  have hc : c ≠ 0 := cuspPhase_ne_zero
  have hcov : IsCoveringMap (fun z : ℂ => (⟨Complex.exp (c*z),Complex.exp_ne_zero _⟩ : {z : ℂ // z ≠ 0})) :=
    Complex.isCoveringMap_exp.comp_homeomorph (Homeomorph.mulLeft₀ c hc)
  obtain ⟨a₀⟩ := ‹Nonempty A›
  let U : C(A, {z : ℂ // z ≠ 0}) := ⟨fun a => ⟨u a,h0 a⟩,hu.subtype_mk _⟩
  have hw₀ : Complex.exp (c*(Complex.log (u a₀)/c))=u a₀ := by
    rw [mul_div_cancel₀ _ hc,Complex.exp_log (h0 a₀)]
  obtain ⟨W,⟨-,hW⟩,-⟩ := hcov.existsUnique_continuousMap_lifts U a₀ _ (Subtype.ext hw₀)
  exact ⟨W,W.continuous,fun a => congrArg Subtype.val (congrFun hW a)⟩

/-- A continuous map of logarithmic cusp quotients lifts to the strips. -/
private theorem log_lift (D D' : CuspPeriodData g) (f : CuspLogQuotient D → CuspLogQuotient D')
    (hf : Continuous f) :
    ∃ F : LogStrip (cuspHeight D) × (Fin g → ℂ) → LogStrip (cuspHeight D') × (Fin g → ℂ),
      Continuous F ∧ ∀ x, cuspLogMk D' (F x)=f (cuspLogMk D x) := by
  have := logStrip_contractible (cuspHeight D)
  have := logStrip_locallyPathConnected (cuspHeight D)
  have hne : Nonempty (LogStrip (cuspHeight D) × (Fin g → ℂ)) :=
    ⟨(⟨_,(logStrip_nonempty (cuspHeight D)).some_mem⟩,0)⟩
  let G₀ : LogStrip (cuspHeight D) × (Fin g → ℂ) → CuspToricQuotient D' :=
    fun x => cuspExponentiation D' (f (cuspLogMk D x))
  have hG₀ : Continuous G₀ := (cuspExponentiation D').continuous.comp (hf.comp continuous_quot_mk)
  obtain ⟨x₀⟩ := hne
  obtain ⟨e₀,he₀⟩ : ∃ e₀ : ToricOpen g D'.radius, cuspToricMk D' e₀=G₀ x₀ := by
    let _ := cuspToricAction D'
    exact Quotient.exists_rep (G₀ x₀)
  let _ := cuspToricAction D'
  obtain ⟨Gt,⟨-,hGt⟩,-⟩ := (cuspToricMk_covering D').isCoveringMap.existsUnique_continuousMap_lifts
    ⟨G₀,hG₀⟩ x₀ e₀ he₀
  have hGtc : Continuous (fun x => (Gt x).val) := continuous_subtype_val.comp Gt.continuous
  have hw := fun j : Fin g => exp_lift (u := fun x => (Gt x).val.1 j)
    ((continuous_apply j).comp (continuous_fst.comp hGtc)) fun x => (Gt x).property.1 j
  choose w hwc hw using hw
  obtain ⟨z,hzc,hz⟩ := exp_lift (u := fun x => (Gt x).val.2) (continuous_snd.comp hGtc)
    fun x => norm_pos_iff.mp (Gt x).property.2.1
  have hzmem : ∀ x, z x ∈ logStripOpen (cuspHeight D') := by
    intro x
    have h1 : ‖(Gt x).val.2‖ < D'.radius := (Gt x).property.2.2
    rw [← hz x,cuspExp_norm,← Real.exp_log D'.positive,Real.exp_lt_exp] at h1
    change -Real.log D'.radius/(2*Real.pi) < (z x).im
    rw [div_lt_iff₀ (by positivity)]
    linarith
  refine ⟨fun x => (⟨z x,hzmem x⟩,fun j => w j x),(hzc.subtype_mk _).prodMk
    (continuous_pi fun j => hwc j),fun x => ?_⟩
  apply (cuspExponentiation D').injective
  change cuspToricMk D' (cuspExpPoint D' _)=G₀ x
  have : cuspExpPoint D' (⟨z x,hzmem x⟩,fun j => w j x)=Gt x := by
    apply Subtype.ext
    apply Prod.ext
    · funext j
      exact hw j x
    · exact hz x
  rw [this]
  exact congrFun hGt x

/-- A lift of a holomorphic map of logarithmic quotients is holomorphic. -/
private theorem log_lift_holomorphic (D D' : CuspPeriodData g) {f : CuspLogQuotient D → CuspLogQuotient D'}
    (hf : Hol (cuspLogAtlas D).charts (cuspLogAtlas D').charts f)
    {F : LogStrip (cuspHeight D) × (Fin g → ℂ) → LogStrip (cuspHeight D') × (Fin g → ℂ)}
    (hFc : Continuous F) (hF : ∀ x, cuspLogMk D' (F x)=f (cuspLogMk D x)) :
    ContMDiff (𝓘(ℂ, ℂ).prod 𝓘(ℂ, Fin g → ℂ)) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, Fin g → ℂ)) 1 F := by
  let _ := (cuspLogAtlas D).charts
  let _ := (cuspLogAtlas D').charts
  let _ := (logProductAtlas (F := Fin g → ℂ) (cuspHeight D)).charts
  let _ := (logProductAtlas (F := Fin g → ℂ) (cuspHeight D')).charts
  have h1 := holomorphic_lift (M := LogStrip (cuspHeight D) × (Fin g → ℂ))
    (cuspLogMk_localBiholomorphic D') hFc (by
      have he : cuspLogMk D' ∘ F=f ∘ cuspLogMk D := funext hF
      rw [he]
      exact (hf : ContMDiff 𝓘(ℂ, ℂ × (Fin g → ℂ)) 𝓘(ℂ, ℂ × (Fin g → ℂ)) 1 f).comp
        (cuspLogMk_localBiholomorphic D).contMDiff)
  rw [modelWithCornersSelf_prod] at h1
  exact h1

/-- The extension by zero of a function on the strip. -/
private def stripExt {Y : ℝ} {W : Type*} [Zero W] (φ : LogStrip Y → W) : ℂ → W := by
  classical
  exact fun ζ => if h : ζ ∈ logStripOpen Y then φ ⟨ζ,h⟩ else 0

private theorem stripExt_apply {Y : ℝ} {W : Type*} [Zero W] (φ : LogStrip Y → W) (s : LogStrip Y) :
    stripExt φ s.val=φ s := by
  unfold stripExt
  rw [dif_pos s.property]

/-- The fibrewise and strip-wise restrictions of a holomorphic map of the product are
holomorphic. -/
private theorem fibre_holomorphic {Y Y' : ℝ}
    {F : LogStrip Y × (Fin g → ℂ) → LogStrip Y' × (Fin g → ℂ)}
    (hF : ContMDiff (𝓘(ℂ, ℂ).prod 𝓘(ℂ, Fin g → ℂ)) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, Fin g → ℂ)) 1 F) :
    (∀ s, Differentiable ℂ (fun v => (F (s,v)).2)) ∧
    ∀ v, DifferentiableOn ℂ (stripExt fun s => (F (s,v)).2) (logStripOpen Y) := by
  constructor
  · intro s
    have h1 : ContMDiff 𝓘(ℂ, Fin g → ℂ) 𝓘(ℂ, Fin g → ℂ) 1 (fun v => (F (s,v)).2) :=
      contMDiff_snd.comp (hF.comp (contMDiff_const.prodMk contMDiff_id))
    exact (contMDiff_iff_contDiff.1 h1).differentiable one_ne_zero
  · intro v
    have h1 : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin g → ℂ) 1 (fun s : LogStrip Y => (F (s,v)).2) :=
      contMDiff_snd.comp (hF.comp (contMDiff_id.prodMk contMDiff_const))
    have h2 : (fun s : LogStrip Y => stripExt (fun s => (F (s,v)).2) s.val)=fun s => (F (s,v)).2 :=
      funext fun s => stripExt_apply _ s
    have h3 := (ComplexManifold.holomorphic_on_open_iff (logStripOpen Y)
      (stripExt fun s => (F (s,v)).2)).2 (by rw [h2]; exact h1)
    exact ((contMDiffOn_iff_contDiffOn.1 h3).differentiableOn one_ne_zero)

/-- A continuous integer-valued real function on a preconnected space is constant. -/
private theorem int_valued_constant {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    {φ : A → ℝ} (hφ : Continuous φ) (hint : ∀ a, ∃ n : ℤ, φ a=n) (a b : A) : φ a=φ b := by
  have key : ∀ a b : A, φ a < φ b → False := by
    intro a b hab
    obtain ⟨n,hn⟩ := hint a
    obtain ⟨m,hm⟩ := hint b
    have hnm' : n < m := by
      have : (n:ℝ) < m := by rw [← hn,← hm]; exact hab
      exact_mod_cast this
    have hnm : (n:ℝ)+1 ≤ m := by exact_mod_cast Int.add_one_le_iff.2 hnm'
    obtain ⟨c,-,hc⟩ := isPreconnected_univ.intermediate_value (mem_univ a) (mem_univ b)
      hφ.continuousOn (show φ a ≤ n+1/2 ∧ (n:ℝ)+1/2 ≤ φ b from
        ⟨by rw [hn]; linarith,by rw [hm]; linarith⟩)
    obtain ⟨k,hk⟩ := hint c
    rw [hk] at hc
    have h1 : (2*k:ℝ)=2*n+1 := by linarith
    have h2 : 2*k=2*n+1 := by exact_mod_cast h1
    omega
  rcases lt_trichotomy (φ a) (φ b) with h | h | h
  · exact (key a b h).elim
  · exact h
  · exact (key b a h).elim

private theorem strip_exp_mem (D : CuspPeriodData g) {s : ℂ} (hs : s ∈ logStripOpen (cuspHeight D)) :
    Complex.exp (2*Real.pi*Complex.I*s) ∈ Metric.ball (0:ℂ) D.radius := by
  rw [Metric.mem_ball,dist_zero_right,cuspExp_norm,← Real.exp_log D.positive,Real.exp_lt_exp]
  have hs' : -Real.log D.radius/(2*Real.pi) < s.im := hs
  rw [div_lt_iff₀ (by positivity)] at hs'
  linarith

/-- The graph matrix is continuous on the strip. -/
private theorem graph_continuousOn (D : CuspPeriodData g) :
    ContinuousOn (cuspGraphMatrix D) (logStripOpen (cuspHeight D)) := by
  intro s hs
  have hq := strip_exp_mem D hs
  have hcorr : ContinuousAt D.correction (Complex.exp (2*Real.pi*Complex.I*s)) :=
    continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ((D.holomorphic i j) _ hq).continuousAt
  have he : Continuous fun s : ℂ => Complex.exp (2*Real.pi*Complex.I*s) := by fun_prop
  have h2 : ContinuousAt (fun s : ℂ => D.correction (Complex.exp (2*Real.pi*Complex.I*s))) s :=
    ContinuousAt.comp (g := D.correction) hcorr he.continuousAt
  exact ((continuous_neg.smul continuous_const).continuousAt.add h2).continuousWithinAt

/-- The columns of the period frame `[1, Q]`. -/
private def frameColumn (Q : Matrix (Fin g) (Fin g) ℂ) (c : Fin g ⊕ Fin g) : Fin g → ℂ :=
  fun i => Matrix.fromCols (1 : Matrix (Fin g) (Fin g) ℂ) Q i c

private theorem frameColumn_mem (Q : Matrix (Fin g) (Fin g) ℂ) (c : Fin g ⊕ Fin g) :
    frameColumn Q c ∈ periodLattice Q := by
  rcases c with j | j
  · refine ⟨Pi.single j 1,0,?_⟩
    funext i
    simp [frameColumn,Matrix.one_apply,Pi.single_apply,eq_comm,Matrix.mulVec,dotProduct]
  · refine ⟨0,Pi.single j 1,?_⟩
    funext i
    simp [frameColumn,Matrix.mulVec,dotProduct,Pi.single_apply]

private theorem graph_nondegenerate (D : CuspPeriodData g) {s : ℂ} (hs : s ∈ logStripOpen (cuspHeight D)) :
    IsUnit ((cuspGraphMatrix D s).map Complex.im).det :=
  D.nondegenerate s hs

/-- The real period coordinates of a lattice vector depend continuously on the frame. -/
private theorem realCoords_continuous {A : Type*} [TopologicalSpace A]
    {Q : A → Matrix (Fin g) (Fin g) ℂ} (hQ : Continuous Q)
    (hnd : ∀ a, IsUnit ((Q a).map Complex.im).det) {w : A → Fin g → ℂ} (hw : Continuous w) :
    Continuous fun a => (realPeriodEquiv (Q a) (hnd a)).symm (w a) := by
  have hinv : Continuous fun a => ((Q a).map Complex.im)⁻¹ := by
    rw [continuous_iff_continuousAt]
    intro a
    refine ContinuousAt.comp (g := Inv.inv) (continuousAt_matrix_inv _ ?_)
      (hQ.matrix_map Complex.continuous_im).continuousAt
    have := NormedRing.inverse_continuousAt (hnd a).unit
    simpa using this
  have him : Continuous fun a => fun i => (w a i).im :=
    continuous_pi fun i => Complex.continuous_im.comp ((continuous_apply i).comp hw)
  have hre : Continuous fun a => fun i => (w a i).re :=
    continuous_pi fun i => Complex.continuous_re.comp ((continuous_apply i).comp hw)
  have hm : Continuous fun a => ((Q a).map Complex.im)⁻¹.mulVec (fun i => (w a i).im) :=
    hinv.matrix_mulVec him
  have h := fun a => (realPeriodEquiv_formula (Q a) (hnd a) 0 0 (w a)).2
  simp only [h]
  exact (hre.sub ((hQ.matrix_map Complex.continuous_re).matrix_mulVec hm)).prodMk hm

/-- Integer frame coordinates are determined by the frame. -/
private theorem frame_coords_injective {Q : Matrix (Fin g) (Fin g) ℂ}
    (hnd : IsUnit (Q.map Complex.im).det) {n m n' m' : Fin g → ℤ}
    (h : (fun i => (n i:ℂ))+Q.mulVec (fun i => (m i:ℂ))=(fun i => (n' i:ℂ))+Q.mulVec (fun i => (m' i:ℂ))) :
    n=n' ∧ m=m' := by
  have h1 : realPeriodEquiv Q hnd (fun i => (n i:ℝ),fun i => (m i:ℝ))=
      realPeriodEquiv Q hnd (fun i => (n' i:ℝ),fun i => (m' i:ℝ)) := by
    rw [(realPeriodEquiv_formula Q hnd _ _ 0).1,(realPeriodEquiv_formula Q hnd _ _ 0).1]
    simpa only [Complex.ofReal_intCast] using h
  have h2 := (realPeriodEquiv Q hnd).injective h1
  simp only [Prod.mk.injEq] at h2
  refine ⟨funext fun i => ?_,funext fun i => ?_⟩
  · exact_mod_cast congrFun h2.1 i
  · exact_mod_cast congrFun h2.2 i

/-- The frame equation of a holomorphic family of lattice-equivariant affine maps. -/
private theorem family_matrix (D D' : CuspPeriodData g) (hY : cuspHeight D'=cuspHeight D)
    (Φ : LogStrip (cuspHeight D) → (Fin g → ℂ) → (Fin g → ℂ))
    (hd : ∀ s, Differentiable ℂ (Φ s))
    (hdζ : ∀ v, DifferentiableOn ℂ (stripExt fun s => Φ s v) (logStripOpen (cuspHeight D)))
    (hper : ∀ s : LogStrip (cuspHeight D), ∀ l ∈ periodLattice (cuspGraphMatrix D s), ∀ v,
      Φ s (v+l)-Φ s v ∈ periodLattice (cuspGraphMatrix D' s)) :
    ∃ M : LogStrip (cuspHeight D) → Matrix (Fin g) (Fin g) ℂ,
      (∀ s v, (M s).mulVec v=Φ s v-Φ s 0) ∧
      (∀ i j, DifferentiableOn ℂ (stripExt fun s => M s i j) (logStripOpen (cuspHeight D))) ∧
      ∃ S : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, ∀ s,
        M s * Matrix.fromCols (1 : Matrix (Fin g) (Fin g) ℂ) (cuspGraphMatrix D s)=
          Matrix.fromCols (1 : Matrix (Fin g) (Fin g) ℂ) (cuspGraphMatrix D' s) *
            S.map (Int.cast : ℤ → ℂ) := by
  have hmem' : ∀ s : LogStrip (cuspHeight D), s.val ∈ logStripOpen (cuspHeight D') := fun s => by
    change cuspHeight D' < s.val.im
    rw [hY]
    exact s.property
  have hnd := fun s : LogStrip (cuspHeight D) => graph_nondegenerate D s.property
  have hnd' := fun s : LogStrip (cuspHeight D) => graph_nondegenerate D' (hmem' s)
  -- the linear parts
  have hlin : ∀ s, ∃ L : (Fin g → ℂ) →L[ℂ] (Fin g → ℂ), ∀ v, Φ s v=L v+Φ s 0 := by
    intro s
    obtain ⟨_,_,-⟩ := periodLattice_full _ (hnd s)
    obtain ⟨_,-⟩ := periodLattice_full _ (hnd' s)
    exact equivariant_affine (periodLattice (cuspGraphMatrix D s))
      (periodLattice (cuspGraphMatrix D' s)) (hd s) fun l hl v => hper s l hl v
  choose L hL using hlin
  let M : LogStrip (cuspHeight D) → Matrix (Fin g) (Fin g) ℂ :=
    fun s => LinearMap.toMatrix' ((L s : (Fin g → ℂ) →L[ℂ] (Fin g → ℂ)) : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ))
  have hM : ∀ s v, (M s).mulVec v=Φ s v-Φ s 0 := fun s v => by
    rw [LinearMap.toMatrix'_mulVec,hL s v]
    simp
  have hMe : ∀ s i j, M s i j=Φ s (Pi.single j 1) i-Φ s 0 i := fun s i j => by
    have := congrFun (hM s (Pi.single j 1)) i
    rw [Matrix.mulVec_single_one] at this
    simpa using this
  have hMd : ∀ i j, DifferentiableOn ℂ (stripExt fun s => M s i j) (logStripOpen (cuspHeight D)) := by
    intro i j
    have h := (hdζ (Pi.single j 1)).sub (hdζ 0)
    have h2 : DifferentiableOn ℂ (fun ζ => (stripExt (fun s => Φ s (Pi.single j 1)) ζ-
        stripExt (fun s => Φ s 0) ζ) i) (logStripOpen (cuspHeight D)) :=
      (differentiable_apply i).comp_differentiableOn h
    refine h2.congr fun ζ hζ => ?_
    have e1 := stripExt_apply (fun s => M s i j) ⟨ζ,hζ⟩
    have e2 := stripExt_apply (fun s => Φ s (Pi.single j 1)) ⟨ζ,hζ⟩
    have e3 := stripExt_apply (fun s => Φ s 0) ⟨ζ,hζ⟩
    simp only at e1 e2 e3
    rw [e1,e2,e3,hMe]
    rfl
  refine ⟨M,hM,hMd,?_⟩
  -- integer coordinates of the transported frame columns
  have hcol : ∀ (s : LogStrip (cuspHeight D)) c, (M s).mulVec (frameColumn (cuspGraphMatrix D s) c) ∈
      periodLattice (cuspGraphMatrix D' s) := fun s c => by
    rw [hM]
    have := hper s _ (frameColumn_mem _ c) 0
    simpa using this
  choose n m hnm using hcol
  let Sf : LogStrip (cuspHeight D) → Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
    fun s => Matrix.of fun r c => Sum.elim (n s c) (m s c) r
  have heq : ∀ s, M s * Matrix.fromCols (1 : Matrix (Fin g) (Fin g) ℂ) (cuspGraphMatrix D s)=
      Matrix.fromCols (1 : Matrix (Fin g) (Fin g) ℂ) (cuspGraphMatrix D' s) *
        (Sf s).map (Int.cast : ℤ → ℂ) := by
    intro s
    ext i c
    have h1 := congrFun (hnm s c) i
    simp only [Matrix.mulVec,dotProduct,frameColumn,Pi.add_apply] at h1
    simp only [Matrix.mul_apply,Fintype.sum_sum_type,Matrix.fromCols_apply_inl,
      Matrix.fromCols_apply_inr,Matrix.map_apply,Sf,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,
      Matrix.one_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    rw [h1]
  -- the coordinates are locally constant
  have hstrip : PreconnectedSpace (LogStrip (cuspHeight D)) := by
    have := logStrip_contractible (cuspHeight D)
    infer_instance
  have hQc : Continuous fun s : LogStrip (cuspHeight D) => cuspGraphMatrix D' s.val :=
    (graph_continuousOn D').comp_continuous continuous_subtype_val hmem'
  have hQc0 : Continuous fun s : LogStrip (cuspHeight D) => cuspGraphMatrix D s.val :=
    (graph_continuousOn D).comp_continuous continuous_subtype_val fun s => s.property
  have hMc : Continuous M := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    have := (hMd i j).continuousOn.comp_continuous continuous_subtype_val fun s => s.property
    refine this.congr fun s => ?_
    exact stripExt_apply (fun s => M s i j) s
  have hwc : ∀ c, Continuous fun s : LogStrip (cuspHeight D) =>
      (M s).mulVec (frameColumn (cuspGraphMatrix D s) c) := by
    intro c
    refine hMc.matrix_mulVec (continuous_pi fun i => ?_)
    rcases c with j | j
    · exact continuous_const
    · exact (hQc0.matrix_elem i j)
  have hcoords : ∀ (s : LogStrip (cuspHeight D)) c, (realPeriodEquiv (cuspGraphMatrix D' s) (hnd' s)).symm
      ((M s).mulVec (frameColumn (cuspGraphMatrix D s) c))=
        (fun i => (n s c i:ℝ),fun i => (m s c i:ℝ)) := by
    intro s c
    rw [ContinuousLinearEquiv.symm_apply_eq,(realPeriodEquiv_formula _ _ _ _ 0).1,hnm s c]
    simp only [Complex.ofReal_intCast]
  have hconst : ∀ s t, Sf s=Sf t := by
    intro s t
    ext r c
    have hc := realCoords_continuous hQc hnd' (hwc c)
    rcases r with i | i
    · have h := int_valued_constant (φ := fun s : LogStrip (cuspHeight D) =>
        ((realPeriodEquiv (cuspGraphMatrix D' s) (hnd' s)).symm
        ((M s).mulVec (frameColumn (cuspGraphMatrix D s) c))).1 i)
        ((continuous_apply i).comp (continuous_fst.comp hc))
        (fun s : LogStrip (cuspHeight D) => ⟨n s c i,by rw [hcoords]⟩) s t
      simp only [hcoords] at h
      exact_mod_cast h
    · have h := int_valued_constant (φ := fun s : LogStrip (cuspHeight D) =>
        ((realPeriodEquiv (cuspGraphMatrix D' s) (hnd' s)).symm
        ((M s).mulVec (frameColumn (cuspGraphMatrix D s) c))).2 i)
        ((continuous_apply i).comp (continuous_snd.comp hc))
        (fun s : LogStrip (cuspHeight D) => ⟨m s c i,by rw [hcoords]⟩) s t
      simp only [hcoords] at h
      exact_mod_cast h
  obtain ⟨s₀⟩ : Nonempty (LogStrip (cuspHeight D)) :=
    ⟨⟨_,(logStrip_nonempty (cuspHeight D)).some_mem⟩⟩
  exact ⟨Sf s₀,fun s => by rw [heq s,hconst s s₀]⟩

/-- Two points of one fibre are identified exactly by a period. -/
private theorem logMk_fibre_eq (E : CuspPeriodData g) (s : LogStrip (cuspHeight E)) (a b : Fin g → ℂ)
    (h : cuspLogMk E (s,a)=cuspLogMk E (s,b)) : b-a ∈ periodLattice (cuspGraphMatrix E s) := by
  obtain ⟨k,n,m,-,hv⟩ := Quotient.exact h
  refine ⟨n,m,?_⟩
  change b=a+_+_ at hv
  rw [hv]
  abel

private theorem logMk_period (E : CuspPeriodData g) (s : LogStrip (cuspHeight E)) (v : Fin g → ℂ)
    {l : Fin g → ℂ} (hl : l ∈ periodLattice (cuspGraphMatrix E s)) :
    cuspLogMk E (s,v+l)=cuspLogMk E (s,v) := by
  obtain ⟨n,m,rfl⟩ := hl
  have h : (cuspLogRelation E).r (s,v) (s,v+((fun i => (n i:ℂ))+(cuspGraphMatrix E s).mulVec (fun i => (m i:ℂ)))) :=
    ⟨0,n,m,by simp,by simp only; abel⟩
  exact (Quotient.sound h).symm

/-- An integer shift of the strip coordinate does not change the point. -/
private theorem logMk_shift (E : CuspPeriodData g) (s t : LogStrip (cuspHeight E)) (v : Fin g → ℂ)
    (k : ℤ) (hk : t.val=s.val+k) : cuspLogMk E (s,v)=cuspLogMk E (t,v) := by
  have h : (cuspLogRelation E).r (s,v) (t,v) := ⟨k,0,0,hk,by funext i; simp [Matrix.mulVec,dotProduct]⟩
  exact Quotient.sound h

/-- A matrix fixing every vector is the identity. -/
private theorem matrix_eq_one_of_mulVec {M : Matrix (Fin g) (Fin g) ℂ} (h : ∀ v, M.mulVec v=v) : M=1 := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  rw [Matrix.mulVec_single_one] at this
  simpa [Matrix.one_apply,Pi.single_apply,eq_comm] using this

end Family

/-- A biholomorphism of logarithmic cusp quotients over the disc changes the period frame by a
holomorphic invertible matrix and a constant integral unimodular matrix. -/
theorem family_integral_period_equation {g : ℕ} (D D' : CuspPeriodData g)
    (hρ : D.radius=D'.radius) (f : CuspLogQuotient D ≃ₜ CuspLogQuotient D')
    (hf : Bihol (cuspLogAtlas D).charts (cuspLogAtlas D').charts f)
    (hover : ∀ x, logQuotientHeight D' (f x)=logQuotientHeight D x) :
    ∃ S : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, IsUnit S.det ∧
      ∃ L : ℂ → Matrix (Fin g) (Fin g) ℂ,
        (∀ i j, DifferentiableOn ℂ (fun ζ => L ζ i j) (logStripOpen (cuspHeight D))) ∧
        ∀ ζ ∈ logStripOpen (cuspHeight D), IsUnit (L ζ).det ∧
          L ζ * Matrix.fromCols (1 : Matrix (Fin g) (Fin g) ℂ) (cuspGraphMatrix D ζ)=
            Matrix.fromCols (1 : Matrix (Fin g) (Fin g) ℂ) (cuspGraphMatrix D' ζ) * S.map (Int.cast : ℤ → ℂ) := by
  have hY : cuspHeight D'=cuspHeight D := by simp only [cuspHeight,hρ]
  let toS' : LogStrip (cuspHeight D) → LogStrip (cuspHeight D') := fun s =>
    ⟨s.val,by change cuspHeight D' < s.val.im; rw [hY]; exact s.property⟩
  let toS : LogStrip (cuspHeight D') → LogStrip (cuspHeight D) := fun s =>
    ⟨s.val,by change cuspHeight D < s.val.im; rw [← hY]; exact s.property⟩
  obtain ⟨F,hFc,hF⟩ := log_lift D D' f f.continuous
  obtain ⟨F',hF'c,hF'⟩ := log_lift D' D f.symm f.symm.continuous
  obtain ⟨hFd,hFdζ⟩ := fibre_holomorphic (log_lift_holomorphic D D' hf.1 hFc hF)
  obtain ⟨hF'd,hF'dζ⟩ := fibre_holomorphic (log_lift_holomorphic D' D hf.2 hF'c hF')
  let Φ : LogStrip (cuspHeight D) → (Fin g → ℂ) → (Fin g → ℂ) := fun s v => (F (s,v)).2
  let Φ' : LogStrip (cuspHeight D') → (Fin g → ℂ) → (Fin g → ℂ) := fun s v => (F' (s,v)).2
  -- the lifts preserve the strip coordinate up to an integer
  have hΦ : ∀ s v, cuspLogMk D' (toS' s,Φ s v)=f (cuspLogMk D (s,v)) := by
    intro s v
    have h1 : logQuotientHeight D' (cuspLogMk D' (F (s,v)))=logQuotientHeight D (cuspLogMk D (s,v)) := by
      rw [hF]; exact hover _
    rw [logQuotientHeight_mk,logQuotientHeight_mk] at h1
    obtain ⟨k,hk⟩ := (cuspExp_eq_iff _ _).1 h1
    rw [← hF]
    exact logMk_shift D' (toS' s) (F (s,v)).1 _ k hk
  have hΦ' : ∀ s v, cuspLogMk D (toS s,Φ' s v)=f.symm (cuspLogMk D' (s,v)) := by
    intro s v
    have h1 : logQuotientHeight D (cuspLogMk D (F' (s,v)))=logQuotientHeight D' (cuspLogMk D' (s,v)) := by
      rw [hF',← hover,Homeomorph.apply_symm_apply]
    rw [logQuotientHeight_mk,logQuotientHeight_mk] at h1
    obtain ⟨k,hk⟩ := (cuspExp_eq_iff _ _).1 h1
    rw [← hF']
    exact logMk_shift D (toS s) (F' (s,v)).1 _ k hk
  -- fibrewise periodicity
  have hper : ∀ s : LogStrip (cuspHeight D), ∀ l ∈ periodLattice (cuspGraphMatrix D s), ∀ v,
      Φ s (v+l)-Φ s v ∈ periodLattice (cuspGraphMatrix D' s) := by
    intro s l hl v
    have h1 : cuspLogMk D' (toS' s,Φ s v)=cuspLogMk D' (toS' s,Φ s (v+l)) := by
      rw [hΦ,hΦ,logMk_period D s v hl]
    exact logMk_fibre_eq D' (toS' s) _ _ h1
  have hper' : ∀ s : LogStrip (cuspHeight D'), ∀ l ∈ periodLattice (cuspGraphMatrix D' s), ∀ v,
      Φ' s (v+l)-Φ' s v ∈ periodLattice (cuspGraphMatrix D s) := by
    intro s l hl v
    have h1 : cuspLogMk D (toS s,Φ' s v)=cuspLogMk D (toS s,Φ' s (v+l)) := by
      rw [hΦ',hΦ',logMk_period D' s v hl]
    exact logMk_fibre_eq D (toS s) _ _ h1
  obtain ⟨M,hM,hMd,S,hS⟩ := family_matrix D D' hY Φ hFd hFdζ hper
  obtain ⟨M',hM',-,S',hS'⟩ := family_matrix D' D hY.symm Φ' hF'd hF'dζ hper'
  -- the two families are inverse on every fibre
  have hnd := fun s : LogStrip (cuspHeight D) => graph_nondegenerate D s.property
  have hnd' := fun s : LogStrip (cuspHeight D') => graph_nondegenerate D' s.property
  have hinv : ∀ s, M' (toS' s) * M s=1 := by
    intro s
    obtain ⟨_,-⟩ := periodLattice_full _ (hnd s)
    have hmem : ∀ v, Φ' (toS' s) (Φ s v)-v ∈ periodLattice (cuspGraphMatrix D s) := by
      intro v
      have h1 := hΦ' (toS' s) (Φ s v)
      rw [hΦ,Homeomorph.symm_apply_apply] at h1
      exact logMk_fibre_eq D s _ _ h1.symm
    have hc : Continuous fun v => Φ' (toS' s) (Φ s v)-v :=
      ((hF'd (toS' s)).continuous.comp (hFd s).continuous).sub continuous_id
    refine matrix_eq_one_of_mulVec fun v => ?_
    have h1 := lattice_valued_constant _ hc hmem v 0
    have e1 : ∀ w, Φ s w=M s *ᵥ w+Φ s 0 := fun w => by rw [hM]; abel
    have e2 : ∀ w, Φ' (toS' s) w=M' (toS' s) *ᵥ w+Φ' (toS' s) 0 := fun w => by rw [hM']; abel
    rw [e2 (Φ s v),e2 (Φ s 0),e1 v,Matrix.mulVec_add] at h1
    rw [← Matrix.mulVec_mulVec]
    linear_combination (norm := module) h1
  have hinv' : ∀ s, M s * M' (toS' s)=1 := by
    intro s
    obtain ⟨_,-⟩ := periodLattice_full _ (hnd' (toS' s))
    have hmem : ∀ w, Φ s (Φ' (toS' s) w)-w ∈ periodLattice (cuspGraphMatrix D' s) := by
      intro w
      have h1 := hΦ s (Φ' (toS' s) w)
      have hts : toS (toS' s)=s := rfl
      have h2 := hΦ' (toS' s) w
      rw [hts] at h2
      rw [h2,Homeomorph.apply_symm_apply] at h1
      exact logMk_fibre_eq D' (toS' s) _ _ h1.symm
    have hc : Continuous fun w => Φ s (Φ' (toS' s) w)-w :=
      ((hFd s).continuous.comp (hF'd (toS' s)).continuous).sub continuous_id
    refine matrix_eq_one_of_mulVec fun w => ?_
    have h1 := lattice_valued_constant _ hc hmem w 0
    have e1 : ∀ w, Φ s w=M s *ᵥ w+Φ s 0 := fun w => by rw [hM]; abel
    have e2 : ∀ w, Φ' (toS' s) w=M' (toS' s) *ᵥ w+Φ' (toS' s) 0 := fun w => by rw [hM']; abel
    rw [e1 (Φ' (toS' s) w),e1 (Φ' (toS' s) 0),e2 w,Matrix.mulVec_add] at h1
    rw [← Matrix.mulVec_mulVec]
    linear_combination (norm := module) h1
  -- integral frame coordinates are unique
  have hfr : ∀ s : LogStrip (cuspHeight D), ∀ X Z : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ,
      Matrix.fromCols (1 : Matrix (Fin g) (Fin g) ℂ) (cuspGraphMatrix D s) * X.map (Int.cast : ℤ → ℂ)=
        Matrix.fromCols (1 : Matrix (Fin g) (Fin g) ℂ) (cuspGraphMatrix D s) * Z.map (Int.cast : ℤ → ℂ) →
      X=Z := by
    intro s X Z h
    ext r c
    have key : (fun i => ((X (Sum.inl i) c : ℤ) : ℂ))+(cuspGraphMatrix D s).mulVec
        (fun j => ((X (Sum.inr j) c : ℤ) : ℂ))=(fun i => ((Z (Sum.inl i) c : ℤ) : ℂ))+
        (cuspGraphMatrix D s).mulVec (fun j => ((Z (Sum.inr j) c : ℤ) : ℂ)) := by
      funext i
      have := congrFun (congrFun h i) c
      simpa [Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply,Matrix.mulVec,dotProduct] using this
    obtain ⟨h1,h2⟩ := frame_coords_injective (hnd s) key
    rcases r with i | i
    · exact congrFun h1 i
    · exact congrFun h2 i
  obtain ⟨s₀⟩ : Nonempty (LogStrip (cuspHeight D)) :=
    ⟨⟨_,(logStrip_nonempty (cuspHeight D)).some_mem⟩⟩
  have hcast : ∀ X Z : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ,
      (X * Z).map (Int.cast : ℤ → ℂ)=X.map (Int.cast : ℤ → ℂ) * Z.map (Int.cast : ℤ → ℂ) :=
    fun X Z => Matrix.map_mul (f := Int.castRingHom ℂ)
  have hSS : S' * S=1 := by
    apply hfr s₀
    have e1 := hS s₀
    have e2 := hS' (toS' s₀)
    rw [hcast,Matrix.map_one _ Int.cast_zero Int.cast_one,Matrix.mul_one,← Matrix.mul_assoc]
    change Matrix.fromCols (1 : Matrix (Fin g) (Fin g) ℂ) (cuspGraphMatrix D (toS' s₀)) *
      S'.map (Int.cast : ℤ → ℂ) * S.map (Int.cast : ℤ → ℂ)=_
    rw [← e2,Matrix.mul_assoc]
    change M' (toS' s₀) * (Matrix.fromCols (1 : Matrix (Fin g) (Fin g) ℂ) (cuspGraphMatrix D' s₀) *
      S.map (Int.cast : ℤ → ℂ))=_
    rw [← e1,← Matrix.mul_assoc,hinv,Matrix.one_mul]
  have hdet : IsUnit S.det := by
    have := congrArg Matrix.det hSS
    rw [Matrix.det_mul,Matrix.det_one,mul_comm] at this
    exact IsUnit.of_mul_eq_one _ this
  refine ⟨S,hdet,stripExt M,fun i j => ?_,fun ζ hζ => ?_⟩
  · refine (hMd i j).congr fun ζ hζ => ?_
    have e1 := stripExt_apply M ⟨ζ,hζ⟩
    have e2 := stripExt_apply (fun s => M s i j) ⟨ζ,hζ⟩
    simp only at e1 e2
    simp only [e1,e2]
  · have e1 := stripExt_apply M ⟨ζ,hζ⟩
    simp only at e1
    rw [e1]
    exact ⟨Matrix.isUnit_det_of_right_inverse (hinv' _),hS _⟩

/-! ### Same monodromy and limit, no biholomorphism -/

private theorem strip_height_bound :
    -Real.log (1/100)/(2*Real.pi) < 100 ∧ 1/100 < -Real.log (1/100)/(2*Real.pi) := by
  have hpi := Real.pi_pos
  have hl : Real.log (1/100)=-Real.log 100 := by rw [one_div,Real.log_inv]
  have h1 : Real.log 100 ≤ 99 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 100 by norm_num)
    linarith
  have h2 : 1 ≤ Real.log 100 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  rw [hl,neg_neg]
  have hpi4 := Real.pi_lt_four
  have hpi3 := Real.pi_gt_three
  constructor
  · rw [div_lt_iff₀ (by positivity)]; nlinarith
  · rw [lt_div_iff₀ (by positivity)]; nlinarith

private theorem neg_one_map : ((-1 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℂ))=-1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The pure period data `[1, ζ]` with monodromy `-1`. -/
private def pureData : CuspPeriodData 2 where
  radius := 1/100
  positive := by norm_num
  less_one := by norm_num
  monodromy := -1
  unimodular := by simp [Matrix.det_neg]
  correction := fun _ => 0
  holomorphic := fun _ _ => analyticOnNhd_const
  nondegenerate := by
    intro s hs
    have hs0 : 0 < s.im := lt_trans (lt_trans (by norm_num) strip_height_bound.2) hs
    rw [neg_one_map,Matrix.det_fin_two,isUnit_iff_ne_zero]
    simp
    exact hs0.ne'

/-- The perturbed period data `[1, ζ + diag(q, 0)]` with monodromy `-1`. -/
private def perturbedData : CuspPeriodData 2 where
  radius := 1/100
  positive := by norm_num
  less_one := by norm_num
  monodromy := -1
  unimodular := by simp [Matrix.det_neg]
  correction := fun q => !![q,0;0,0]
  holomorphic := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact analyticOnNhd_id
    all_goals exact analyticOnNhd_const
  nondegenerate := by
    intro s hs
    have hs1 : 1/100 < s.im := lt_trans strip_height_bound.2 hs
    have hq : |(Complex.exp (2*Real.pi*Complex.I*s)).im| < 1/100 := by
      refine lt_of_le_of_lt (Complex.abs_im_le_norm _) ?_
      rw [cuspExp_norm,← Real.exp_log (show (0:ℝ) < 1/100 by norm_num),Real.exp_lt_exp]
      have hs' : -Real.log (1/100)/(2*Real.pi) < s.im := hs
      rw [div_lt_iff₀ (by positivity)] at hs'
      linarith
    rw [neg_one_map,Matrix.det_fin_two,isUnit_iff_ne_zero]
    simp
    constructor
    · have := neg_abs_le (Complex.exp (2*Real.pi*Complex.I*s)).im
      intro h
      linarith
    · linarith

theorem same_limit_counterexample :
    ∃ D₀ D₁ : CuspPeriodData 2,
      D₀.radius=D₁.radius ∧ D₀.monodromy= -1 ∧ D₁.monodromy= -1 ∧
      D₀.correction=(fun _ => 0) ∧ D₁.correction=(fun q => !![q,0;0,0]) ∧
      ¬ ∃ f : CuspLogQuotient D₀ ≃ₜ CuspLogQuotient D₁,
        Bihol (cuspLogAtlas D₀).charts (cuspLogAtlas D₁).charts f ∧
        ∀ x, logQuotientHeight D₁ (f x)=logQuotientHeight D₀ x := by
  refine ⟨pureData,perturbedData,rfl,rfl,rfl,rfl,rfl,?_⟩
  rintro ⟨f,hf,hover⟩
  obtain ⟨S,hS,L,-,hL⟩ := family_integral_period_equation pureData perturbedData rfl f hf hover
  set Sc := S.map (Int.cast : ℤ → ℂ) with hSc
  -- the block form of the frame equation
  have key : ∀ ζ ∈ logStripOpen (cuspHeight pureData),
      ζ • (Sc.toBlocks₁₁+cuspGraphMatrix perturbedData ζ * Sc.toBlocks₂₁)=
        Sc.toBlocks₁₂+cuspGraphMatrix perturbedData ζ * Sc.toBlocks₂₂ := by
    intro ζ hζ
    have h := (hL ζ hζ).2
    rw [← Matrix.fromBlocks_toBlocks Sc,Matrix.fromCols_mul_fromBlocks,Matrix.mul_fromCols,
      Matrix.fromCols_ext_iff,Matrix.mul_one,Matrix.one_mul,Matrix.one_mul] at h
    obtain ⟨h1,h2⟩ := h
    have hQ : cuspGraphMatrix pureData ζ=ζ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      change -ζ • ((-1 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℂ))+0=_
      rw [neg_one_map,add_zero,smul_neg,neg_smul,neg_neg]
    rw [hQ,Matrix.mul_smul,Matrix.mul_one,h1] at h2
    exact h2
  set A := Sc.toBlocks₁₁
  set B := Sc.toBlocks₁₂
  set C := Sc.toBlocks₂₁
  set Dm := Sc.toBlocks₂₂
  let N : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun q => !![q,0;0,0]
  have hQ1 : ∀ ζ, cuspGraphMatrix perturbedData ζ=ζ • (1 : Matrix (Fin 2) (Fin 2) ℂ)+
      N (Complex.exp (2*Real.pi*Complex.I*ζ)) := fun ζ => by
    change -ζ • ((-1 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℂ))+_=_
    rw [neg_one_map,smul_neg,neg_smul,neg_neg]
    rfl
  have key' : ∀ ζ ∈ logStripOpen (cuspHeight pureData),
      ζ • A+(ζ*ζ) • C+ζ • (N (Complex.exp (2*Real.pi*Complex.I*ζ)) * C)=
        B+ζ • Dm+N (Complex.exp (2*Real.pi*Complex.I*ζ)) * Dm := by
    intro ζ hζ
    have h := key ζ hζ
    rw [hQ1,Matrix.add_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.one_mul,
      Matrix.one_mul,smul_add,smul_add,smul_smul] at h
    convert h using 1 <;> abel
  have hmem : ∀ t : ℝ, 100 ≤ t → ∀ k : ℕ, Complex.I*t+k ∈ logStripOpen (cuspHeight pureData) := by
    intro t ht k
    change -Real.log (1/100)/(2*Real.pi) < (Complex.I*t+k).im
    have h1 : (Complex.I*t+k).im=t := by simp
    rw [h1]
    linarith [strip_height_bound.1]
  have hq : ∀ (t : ℝ) (k : ℕ), Complex.exp (2*Real.pi*Complex.I*(Complex.I*t+k))=
      Complex.exp (2*Real.pi*Complex.I*(Complex.I*t)) := fun t k => by
    have := cuspExp_add_int (Complex.I*t) k
    simpa using this
  set q₀ := Complex.exp (2*Real.pi*Complex.I*(Complex.I*(100:ℝ))) with hq₀
  have e0 := key' _ (hmem 100 le_rfl 0)
  have e1 := key' _ (hmem 100 le_rfl 1)
  have e2 := key' _ (hmem 100 le_rfl 2)
  have e3 := key' _ (hmem 200 (by norm_num) 0)
  rw [hq] at e0 e1 e2 e3
  set q₁ := Complex.exp (2*Real.pi*Complex.I*(Complex.I*(200:ℝ))) with hq₁
  simp only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,add_zero] at e0 e1 e2 e3
  set z : ℂ := Complex.I*((100:ℝ):ℂ) with hz
  set w : ℂ := Complex.I*((200:ℝ):ℂ) with hw
  have hC : C=0 := by
    have h2 : (2:ℂ) • C=0 := by
      linear_combination (norm := module) e2-(2:ℂ) • e1+e0
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  rw [hC] at e0 e1 e3
  simp only [Matrix.mul_zero,smul_zero,add_zero] at e0 e1 e3
  have hAD : A=Dm := by
    have h1 : A-Dm=0 := by linear_combination (norm := module) e1-e0
    exact sub_eq_zero.1 h1
  rw [← hAD] at e0 e3
  have hqne : q₀ ≠ q₁ := by
    intro h
    have := congrArg norm h
    rw [hq₀,hq₁,cuspExp_norm,cuspExp_norm,Real.exp_eq_exp,hz,hw] at this
    simp only [Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,one_mul,zero_add] at this
    nlinarith [Real.pi_pos]
  have hrow : ∀ j, Dm 0 j=0 := by
    have h4 : (N q₀-N q₁) * A=0 := by
      rw [Matrix.sub_mul]
      linear_combination (norm := module) e3-e0
    intro j
    have := congrFun (congrFun h4 0) j
    simp [N,Matrix.mul_apply,Fin.sum_univ_two] at this
    rw [← hAD]
    rcases this with h | h
    · exact absurd (sub_eq_zero.1 h) hqne
    · exact h
  -- the integral matrix is singular
  have hS21 : S.toBlocks₂₁=0 := by
    ext i j
    have h1 : ((S.toBlocks₂₁ i j : ℤ) : ℂ)=0 := congrFun (congrFun hC i) j
    exact_mod_cast h1
  have hS22 : ∀ j, S.toBlocks₂₂ 0 j=0 := fun j => by
    have h1 : ((S.toBlocks₂₂ 0 j : ℤ) : ℂ)=0 := hrow j
    exact_mod_cast h1
  have hdet : S.det=0 := by
    rw [← Matrix.fromBlocks_toBlocks S,hS21,Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_eq_zero_of_row_eq_zero 0 hS22,mul_zero]
  rw [hdet] at hS
  exact not_isUnit_zero hS

end ComplexGeometry.CuspFilling
