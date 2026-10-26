# C3-N18 checked prefix — 2026-10-26

Model: GPT-6 (Codex), effort xhigh. Frozen ledger: `33a44f16799ceb9ecb0168282ef1ba13e39bb803bccc2b2a042d17b3b11bedea`.
N11 is complete at `9cd60da1`. **N18 is not complete and has no implementation commit.**
This prefix is retained here so continuation requires only the branch. It is not an
alternate interface and is not imported by production modules. No return or hypothesis
has been registered.

The four recorded definitions below are textually identical to N18. The remaining
27 private declarations prove the affine generator relations, construct the action of
`Γ`, and establish its base projection, affine coefficients, nonvanishing multiplier,
holomorphic coefficients, cocycle laws, and cusp invariance. Differences of first
solutions satisfy the homogeneous condition. The code contains no proof stand-ins.

Restore the fenced source to seat scratch before continuing. The destination for the
completed boundary remains `Center/Native/Complex/CoefficientTorsor.lean`; register it
and audit all 15 outputs only when the full boundary is complete. Use the guarded
wrapper and the safe-directory environment specified in `SEAT.md`.

The next construction is the local descent in P024:

- At a regular coarse point, choose a small lift whose distinct translates are disjoint;
  transport the zero affine section and unit homogeneous frame by the checked action.
- At the two elliptic points, express the multipliers and shifts in the centered disc
  coordinate, apply `cyclic_line_eigenframe` and `cyclic_affine_invariant_section`, and
  descend invariant coefficients by `cyclic_character_descent`.
- At the cusp use the checked trivial fibre action of `a₀`, with local section zero and
  frame one, and the primitive pole coordinate to descend holomorphically.
- Choose these local data over the sphere to form the exact `LineTransition`,
  `AffineLineTorsor`, both section equivalences, the finite-frame statements, cusp frame,
  and overlap equations recorded by N18. These are still unimplemented.

`ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self` and
`exists_nhds_disjoint_image` are available in Mathlib. The landed FREE module
`Lib/Geometry/Manifold/Quotient/LocalOrbit.lean` also has local-to-global orbit quotient
maps, but it has not been used or certified as an input in this prefix. Generic new
proof helpers belong in FREE code, and native constants belong in the CHARGED module.
No code or proof from the old analytic construction was inspected or used.

Checked with `lake.sh env lean scratch/N18Prefix.lean`: exit 0.
The corresponding audit checks all 31 declarations; its result is recorded in the
main receipt. Actual supplier signatures are recorded there as well.

```lean
import Lib.Geometry.Complex.Surface.CyclicDescent
import Lib.Analysis.Complex.Cousin
import Center.Native.Complex.ScalarLift

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace Center.Native.Complex
open ComplexGeometry

def CuspRegular (f : UpperHalfPlane → ℂ) : Prop :=
  ∃ ε Y : ℝ, 0 < ε ∧ ∃ m : ℂ → ℂ, AnalyticOnNhd ℂ m (Metric.ball 0 ε) ∧
    ∀ z, Y < (cuspParameter z).im → ‖cuspExponential z‖ < ε ∧ f z=m (cuspExponential z)
def HomogeneousCondition (f : UpperHalfPlane → ℂ) : Prop :=
  Hol baseAtlas.charts complexCharts f ∧ CuspRegular f ∧
  (∀ z, f (Center.Native.a₁ • z) = -f z/scalarLift z) ∧
  (∀ z, f (Center.Native.a₂ • z) = f z/scalarLift z)
def FirstAffineCondition (f : UpperHalfPlane → ℂ) : Prop :=
  Hol baseAtlas.charts complexCharts f ∧ CuspRegular f ∧
  (∀ z, f (Center.Native.a₁ • z) = (1-f z)/scalarLift z) ∧
  (∀ z, f (Center.Native.a₂ • z) = 1+f z/scalarLift z)
def nativeEllipticCoordinate (p z : UpperHalfPlane) : ℂ := ((z:ℂ)-(p:ℂ))/((z:ℂ)-conj (p:ℂ))

private theorem scalar_ne_zero (z : UpperHalfPlane) : scalarLift z ≠ 0 := by
  intro h
  have hi := scalarLift_spec.2.1 z
  rw [h,Complex.zero_im] at hi
  exact lt_irrefl _ hi

private theorem scalar_ne_one (z : UpperHalfPlane) : scalarLift z ≠ 1 := by
  intro h
  have hi := scalarLift_spec.2.1 z
  rw [h,Complex.one_im] at hi
  exact lt_irrefl _ hi

private def firstAffineStep (p : UpperHalfPlane × ℂ) : UpperHalfPlane × ℂ :=
  (Center.Native.a₁ • p.1,(1-p.2)/scalarLift p.1)

private def secondAffineStep (p : UpperHalfPlane × ℂ) : UpperHalfPlane × ℂ :=
  (Center.Native.a₂ • p.1,1+p.2/scalarLift p.1)

private theorem firstAffineStep_cycle (p : UpperHalfPlane × ℂ) : firstAffineStep^[3] p=p := by
  apply Prod.ext
  · simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply,firstAffineStep,
      pow_succ,pow_zero,mul_one,mul_smul,one_smul] using
      congrArg (fun g : Center.Native.Γ => g • p.1) Center.Native.a₁_pow_three
  · have hn := scalar_ne_zero p.1
    have hn' : scalarLift p.1-1 ≠ 0 := sub_ne_zero.mpr (scalar_ne_one p.1)
    simp only [Function.iterate_succ_apply',Function.iterate_zero_apply,firstAffineStep,
      scalarLift_spec.2.2.2.1]
    field_simp
    ring

private theorem secondAffineStep_cycle (p : UpperHalfPlane × ℂ) : secondAffineStep^[4] p=p := by
  apply Prod.ext
  · simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply,secondAffineStep,
      pow_succ,pow_zero,mul_one,mul_smul,one_smul] using
      congrArg (fun g : Center.Native.Γ => g • p.1) Center.Native.a₂_pow_four
  · have hn := scalar_ne_zero p.1
    simp only [Function.iterate_succ_apply',Function.iterate_zero_apply,secondAffineStep,
      scalarLift_spec.2.2.2.2]
    field_simp
    ring

private def firstAffineEquiv : Equiv.Perm (UpperHalfPlane × ℂ) where
  toFun := firstAffineStep
  invFun := firstAffineStep^[2]
  left_inv p := by simpa only [Function.iterate_succ_apply] using firstAffineStep_cycle p
  right_inv p := by simpa only [Function.iterate_succ_apply'] using firstAffineStep_cycle p

private def secondAffineEquiv : Equiv.Perm (UpperHalfPlane × ℂ) where
  toFun := secondAffineStep
  invFun := secondAffineStep^[3]
  left_inv p := by simpa only [Function.iterate_succ_apply] using secondAffineStep_cycle p
  right_inv p := by simpa only [Function.iterate_succ_apply'] using secondAffineStep_cycle p

private theorem firstAffineEquiv_order : firstAffineEquiv^3=1 := by
  apply Equiv.ext
  intro p
  exact firstAffineStep_cycle p

private theorem secondAffineEquiv_order : secondAffineEquiv^4=1 := by
  apply Equiv.ext
  intro p
  exact secondAffineStep_cycle p

private def nativeAffineLineAction : Center.Native.Γ →* Equiv.Perm (UpperHalfPlane × ℂ) :=
  Center.Native.Γ.lift firstAffineEquiv secondAffineEquiv firstAffineEquiv_order secondAffineEquiv_order

private theorem nativeAffineLineAction_first (p : UpperHalfPlane × ℂ) :
    nativeAffineLineAction Center.Native.a₁ p = (Center.Native.a₁ • p.1,(1-p.2)/scalarLift p.1) := by
  rw [nativeAffineLineAction,Center.Native.Γ.lift_a₁]
  rfl

private theorem nativeAffineLineAction_second (p : UpperHalfPlane × ℂ) :
    nativeAffineLineAction Center.Native.a₂ p = (Center.Native.a₂ • p.1,1+p.2/scalarLift p.1) := by
  rw [nativeAffineLineAction,Center.Native.Γ.lift_a₂]
  rfl

private theorem nativeAffineLineAction_base (g : Center.Native.Γ) (p : UpperHalfPlane × ℂ) :
    (nativeAffineLineAction g p).1 = g • p.1 := by
  induction g using Center.Native.gamma_induction generalizing p with
  | h1 => simp
  | ha₁ => rw [nativeAffineLineAction_first]
  | ha₂ => rw [nativeAffineLineAction_second]
  | hmul a b ha hb =>
    rw [map_mul,Equiv.Perm.mul_apply,ha,hb,mul_smul]

private def nativeAffineShift (g : Center.Native.Γ) (z : UpperHalfPlane) : ℂ :=
  (nativeAffineLineAction g (z,0)).2

private def nativeAffineMultiplier (g : Center.Native.Γ) (z : UpperHalfPlane) : ℂ :=
  (nativeAffineLineAction g (z,1)).2-nativeAffineShift g z

private theorem nativeAffineLineAction_linear (g : Center.Native.Γ) (z : UpperHalfPlane) (w : ℂ) :
    (nativeAffineLineAction g (z,w)).2 = nativeAffineMultiplier g z*w+nativeAffineShift g z := by
  induction g using Center.Native.gamma_induction generalizing z w with
  | h1 => simp [nativeAffineMultiplier,nativeAffineShift]
  | ha₁ =>
    simp only [nativeAffineMultiplier,nativeAffineShift,nativeAffineLineAction_first]
    ring
  | ha₂ =>
    simp only [nativeAffineMultiplier,nativeAffineShift,nativeAffineLineAction_second]
    ring
  | hmul a b ha hb =>
    have hv (v : ℂ) : (nativeAffineLineAction (a*b) (z,v)).2 =
        nativeAffineMultiplier a (b•z)*(nativeAffineMultiplier b z*v+nativeAffineShift b z)+
          nativeAffineShift a (b•z) := by
      rw [map_mul,Equiv.Perm.mul_apply]
      have hp : nativeAffineLineAction b (z,v) =
          (b•z,nativeAffineMultiplier b z*v+nativeAffineShift b z) :=
        Prod.ext (nativeAffineLineAction_base b _) (hb z v)
      rw [hp,ha]
    simp only [nativeAffineMultiplier,nativeAffineShift,hv]
    ring

private theorem nativeAffineMultiplier_nonzero (g : Center.Native.Γ) (z : UpperHalfPlane) :
    nativeAffineMultiplier g z ≠ 0 := by
  intro h
  have he : nativeAffineLineAction g (z,0) = nativeAffineLineAction g (z,1) := by
    apply Prod.ext
    · rw [nativeAffineLineAction_base,nativeAffineLineAction_base]
    · rw [nativeAffineLineAction_linear,nativeAffineLineAction_linear,h]
      simp
  have hv := congrArg Prod.snd ((nativeAffineLineAction g).injective he)
  exact zero_ne_one hv

private theorem nativeAffineMultiplier_mul (a b : Center.Native.Γ) (z : UpperHalfPlane) :
    nativeAffineMultiplier (a*b) z=nativeAffineMultiplier a (b•z)*nativeAffineMultiplier b z := by
  have hv (v : ℂ) : (nativeAffineLineAction (a*b) (z,v)).2 =
      nativeAffineMultiplier a (b•z)*(nativeAffineMultiplier b z*v+nativeAffineShift b z)+
        nativeAffineShift a (b•z) := by
    rw [map_mul,Equiv.Perm.mul_apply]
    have hp : nativeAffineLineAction b (z,v) =
        (b•z,nativeAffineMultiplier b z*v+nativeAffineShift b z) :=
      Prod.ext (nativeAffineLineAction_base b _) (nativeAffineLineAction_linear b z v)
    rw [hp,nativeAffineLineAction_linear]
  change (nativeAffineLineAction (a*b) (z,1)).2-(nativeAffineLineAction (a*b) (z,0)).2=_
  rw [hv,hv]
  ring

private theorem nativeAffineShift_mul (a b : Center.Native.Γ) (z : UpperHalfPlane) :
    nativeAffineShift (a*b) z=nativeAffineMultiplier a (b•z)*nativeAffineShift b z+nativeAffineShift a (b•z) := by
  change (nativeAffineLineAction (a*b) (z,0)).2=_
  rw [map_mul,Equiv.Perm.mul_apply]
  have hp : nativeAffineLineAction b (z,0) = (b•z,nativeAffineShift b z) :=
    Prod.ext (nativeAffineLineAction_base b _) rfl
  rw [hp,nativeAffineLineAction_linear]

private theorem nativeAffine_coefficients_holomorphic (g : Center.Native.Γ) :
    Hol baseAtlas.charts complexCharts (nativeAffineMultiplier g) ∧
      Hol baseAtlas.charts complexCharts (nativeAffineShift g) := by
  have hinv : Hol baseAtlas.charts complexCharts (fun z => (scalarLift z)⁻¹) :=
    scalarLift_spec.1.inv₀ scalar_ne_zero
  induction g using Center.Native.gamma_induction with
  | h1 =>
    have ha : nativeAffineMultiplier 1 = fun _ => (1:ℂ) := by funext z; simp [nativeAffineMultiplier,nativeAffineShift]
    have hb : nativeAffineShift 1 = fun _ => (0:ℂ) := by funext z; simp [nativeAffineShift]
    rw [ha,hb]
    exact ⟨contMDiff_const,contMDiff_const⟩
  | ha₁ =>
    have ha : nativeAffineMultiplier Center.Native.a₁ = fun z => -(scalarLift z)⁻¹ := by
      funext z
      simp [nativeAffineMultiplier,nativeAffineShift,nativeAffineLineAction_first]
    have hb : nativeAffineShift Center.Native.a₁ = fun z => (scalarLift z)⁻¹ := by
      funext z
      simp [nativeAffineShift,nativeAffineLineAction_first]
    rw [ha,hb]
    exact ⟨hinv.neg,hinv⟩
  | ha₂ =>
    have ha : nativeAffineMultiplier Center.Native.a₂ = fun z => (scalarLift z)⁻¹ := by
      funext z
      simp [nativeAffineMultiplier,nativeAffineShift,nativeAffineLineAction_second]
    have hb : nativeAffineShift Center.Native.a₂ = fun _ => (1:ℂ) := by
      funext z
      simp [nativeAffineShift,nativeAffineLineAction_second]
    rw [ha,hb]
    exact ⟨hinv,contMDiff_const⟩
  | hmul a b ha hb =>
    have hbase : Hol baseAtlas.charts baseAtlas.charts (fun z => b•z) := nativeTriangle.holomorphic b
    constructor
    · exact ((ha.1.comp hbase).mul hb.1).congr (fun z => nativeAffineMultiplier_mul a b z)
    · exact (((ha.1.comp hbase).mul hb.2).add (ha.2.comp hbase)).congr (fun z => nativeAffineShift_mul a b z)

private theorem nativeAffineLineAction_cusp_product (z : UpperHalfPlane) (w : ℂ) :
    nativeAffineLineAction (Center.Native.a₁*Center.Native.a₂) (z,w) =
      ((Center.Native.a₁*Center.Native.a₂)•z,w) := by
  rw [map_mul,Equiv.Perm.mul_apply,nativeAffineLineAction_second,nativeAffineLineAction_first]
  apply Prod.ext
  · exact (mul_smul _ _ _).symm
  · have hn := scalar_ne_zero z
    rw [scalarLift_spec.2.2.2.2]
    field_simp
    ring


private theorem nativeAffineLineAction_cusp (z : UpperHalfPlane) (w : ℂ) :
    nativeAffineLineAction Center.Native.a₀ (z,w) = (Center.Native.a₀•z,w) := by
  apply (nativeAffineLineAction (Center.Native.a₁*Center.Native.a₂)).injective
  rw [← Equiv.Perm.mul_apply,← map_mul]
  simp only [Center.Native.a₀,mul_inv_cancel,map_one,Equiv.Perm.one_apply]
  rw [nativeAffineLineAction_cusp_product]
  simp only [smul_smul,mul_inv_cancel,one_smul]

private theorem cuspRegular_sub {f g : UpperHalfPlane → ℂ}
    (hf : CuspRegular f) (hg : CuspRegular g) : CuspRegular (fun z => f z-g z) := by
  obtain ⟨ε,Y,hε,F,hF,heF⟩ := hf
  obtain ⟨δ,Z,hδ,G,hG,heG⟩ := hg
  refine ⟨min ε δ,max Y Z,lt_min hε hδ,fun q => F q-G q,
    (hF.mono (Metric.ball_subset_ball (min_le_left _ _))).sub
      (hG.mono (Metric.ball_subset_ball (min_le_right _ _))),?_⟩
  intro z hz
  have hfz := heF z ((le_max_left _ _).trans_lt hz)
  have hgz := heG z ((le_max_right _ _).trans_lt hz)
  exact ⟨lt_min hfz.1 hgz.1,by dsimp only; rw [hfz.2,hgz.2]⟩

private theorem firstAffine_sub {f g : UpperHalfPlane → ℂ}
    (hf : FirstAffineCondition f) (hg : FirstAffineCondition g) :
    HomogeneousCondition (fun z => f z-g z) := by
  refine ⟨hf.1.sub hg.1,cuspRegular_sub hf.2.1 hg.2.1,?_,?_⟩
  · intro z
    dsimp only
    rw [hf.2.2.1,hg.2.2.1]
    ring
  · intro z
    dsimp only
    rw [hf.2.2.2,hg.2.2.2]
    ring

private theorem homogeneous_cusp_invariant {f : UpperHalfPlane → ℂ}
    (hf : HomogeneousCondition f) (z : UpperHalfPlane) : f (Center.Native.a₀•z)=f z := by
  have hp (w : UpperHalfPlane) : f ((Center.Native.a₁*Center.Native.a₂)•w)=f w := by
    have hn := scalar_ne_zero w
    rw [mul_smul,hf.2.2.1,hf.2.2.2,scalarLift_spec.2.2.2.2]
    field_simp
  have he := hp (Center.Native.a₀•z)
  simpa only [Center.Native.a₀,smul_smul,mul_inv_cancel,one_smul] using he.symm

private theorem firstAffine_cusp_invariant {f : UpperHalfPlane → ℂ}
    (hf : FirstAffineCondition f) (z : UpperHalfPlane) : f (Center.Native.a₀•z)=f z := by
  have hp (w : UpperHalfPlane) : f ((Center.Native.a₁*Center.Native.a₂)•w)=f w := by
    have hn := scalar_ne_zero w
    rw [mul_smul,hf.2.2.1,hf.2.2.2,scalarLift_spec.2.2.2.2]
    field_simp
    ring
  have he := hp (Center.Native.a₀•z)
  simpa only [Center.Native.a₀,smul_smul,mul_inv_cancel,one_smul] using he.symm

end Center.Native.Complex
end
```
