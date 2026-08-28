import HopfProblem.DegreeCollapseLowSphereAffineParameterSubmersion
import NoExoticSixSphere.AffineCompositeJetSubmersion

/-!

# Spatial-jet submersivity in actual source and target manifold charts

The sphere inclusion has injective differential, chart inverses have bijective
differential, and the constructed tubular retraction is submersive. Applying
the exact affine-composition calculation proves parameter submersivity of the
actual spatial derivative in any valid source and target charts.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Wikipedia.HopfProblem.DegreeCollapse.LowSphereAffine

open NoExoticSixSphere GLOrthonormalization RelativeDoublePointPerturbation EuclideanEmbedding

variable {d n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Vector n) M]
  (e : EuclideanEmbedding n M) (r : TubularRetraction e) (f : ℝ → Sphere d → M)

theorem surjective_fderiv_chart_spatial_parameter
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 d)) (𝓡 n) ∞ (uncurry f))
    (s : PartialDiffeomorph (𝓡 d) (𝓡 d) (Sphere d) (Vector d) ∞)
    (c : PartialDiffeomorph (𝓡 n) (𝓡 n) M (Vector n) ∞)
    (p : Parameters e d) (t : ℝ) (x : Vector d)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hx : x ∈ s.target)
    (hp : ambient e f p t (s.symm x) ∈ r.domain)
    (hc : map e r f p t (s.symm x) ∈ c.source) :
    Surjective (fderiv ℝ
      (fun q : Parameters e d ↦ fderiv ℝ (fun z : Vector d ↦ c (map e r f q t (s.symm z))) x)
      p) := by
  let : Fact (Module.finrank ℝ (Vector (d + 1)) = d + 1) :=
    ⟨by simp [GLOrthonormalization.Vector]⟩
  let g : Vector d → Vector e.ambientDimension := fun z ↦ e.toFun (f t (s.symm z))
  let i : Vector d → Vector (d + 1) := fun z ↦ (s.symm z : Vector (d + 1))
  let R : Vector e.ambientDimension → Vector n := fun y ↦ c (r.toFun y)
  let y := ambient e f p t (s.symm x)
  have hsmooth : ContMDiffAt (𝓡 d) (𝓡 d) ∞ s.symm x :=
    s.contMDiffOn_invFun.contMDiffAt (s.open_target.mem_nhds hx)
  have hslice : ContMDiff (𝓡 d) (𝓡 n) ∞ (f t) :=
    hf.comp (contMDiff_const.prodMk contMDiff_id)
  have hg : ContDiffAt ℝ ∞ g x :=
    ((e.smooth.comp hslice).contMDiffAt.comp x hsmooth).contDiffAt
  have hcoe : ContMDiff (𝓡 d) (𝓡 (d + 1)) ∞ (Subtype.val : Sphere d → Vector (d + 1)) :=
    contMDiff_coe_sphere (E := Vector (d + 1)) (n := d) (m := ∞)
  have hi : ContDiffAt ℝ ∞ i x := (hcoe.contMDiffAt.comp x hsmooth).contDiffAt
  have hsLocal : IsLocalDiffeomorphAt (𝓡 d) (𝓡 d) ∞ s.symm x :=
    ⟨s.symm, hx, fun _ _ ↦ rfl⟩
  have hsi := (hsLocal.mfderivToContinuousLinearEquiv (by simp)).injective
  change Injective (mfderiv (𝓡 d) (𝓡 d) s.symm x) at hsi
  have hii : Injective (fderiv ℝ i x) := by
    change Injective (fderiv ℝ ((Subtype.val : Sphere d → Vector (d + 1)) ∘ s.symm) x)
    rw [← mfderiv_eq_fderiv,
      mfderiv_comp x (hcoe.mdifferentiableAt (by simp)) (hsmooth.mdifferentiableAt (by simp))]
    have hinc : Injective (mfderiv (𝓡 d) (𝓡 (d + 1))
        (Subtype.val : Sphere d → Vector (d + 1)) (s.symm x)) := by
      convert! injective_mvfderiv_subtypeVal_sphere (E := Vector (d + 1))
        (n := d) (s.symm x)
    exact hinc.comp hsi
  have hrsmooth : ContMDiffAt (𝓡 e.ambientDimension) (𝓡 n) ∞ r.toFun y :=
    r.smooth.contMDiffAt (r.domain.isOpen.mem_nhds hp)
  have hcsmooth : ContMDiffAt (𝓡 n) (𝓡 n) ∞ c (r.toFun y) :=
    c.contMDiffOn_toFun.contMDiffAt (c.open_source.mem_nhds hc)
  have hR : ContDiffAt ℝ ∞ R y := (hcsmooth.comp y hrsmooth).contDiffAt
  have hcLocal : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ c (r.toFun y) :=
    ⟨c, hc, fun _ _ ↦ rfl⟩
  have hcs := (hcLocal.mfderivToContinuousLinearEquiv (by simp)).surjective
  change Surjective (mfderiv (𝓡 n) (𝓡 n) c (r.toFun y)) at hcs
  have hRs : Surjective (fderiv ℝ R y) := by
    change Surjective (fderiv ℝ (c ∘ r.toFun) y)
    rw [← mfderiv_eq_fderiv, mfderiv_comp y (hcsmooth.mdifferentiableAt (by simp))
      (hrsmooth.mdifferentiableAt (by simp))]
    exact hcs.comp (r.submersive y hp)
  change Surjective (fderiv ℝ (fun q : Parameters e d ↦
    fderiv ℝ (AffineComposite.composite g i R (cutoff t) q) x) p)
  exact AffineComposite.surjective_fderiv_spatial_parameter g i R (cutoff t)
    (cutoff_pos ht).ne' p x hg hi hR hii hRs

end Wikipedia.HopfProblem.DegreeCollapse.LowSphereAffine
