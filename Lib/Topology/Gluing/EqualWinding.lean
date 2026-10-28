/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Topology.Gluing.RadialRestriction
import Lib.Topology.MappingTorus.TranslationDefect

/-!
# Gluings along translations of equal winding

Let a space `O` be glued to a radial cap `C` over an affine mapping torus `A_{M,c}` along
`e` and `j ∘ τ_f⁻¹`, where `τ_f` is the radial family translation by `f`. If two families `f, g`
have the same integral defect at one radius, the two glued spaces are homeomorphic
(`equal_winding_gluing`). The difference `f - g` has vanishing defect, hence an exactly covariant
lift `b`; cutting `b` off near the central fibre gives a height-preserving homeomorphism `ψ` of
the cap with `ψ ∘ j ∘ τ_f⁻¹ = j ∘ τ_g⁻¹` on an annulus `r₀ < r < r₁`, and the gluings over that
annulus are compared by the identity of `O ∖ e(A × (0, r₀])` and `ψ` on `{t < r₁}`
(`equal_winding_piece_equations`).
-/

noncomputable section
set_option autoImplicit false
open Set

namespace RadialCap
section
universe u v w
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {O : Type v} [TopologicalSpace O] [T2Space O] {C : Type w} [TopologicalSpace C]

omit [FiniteDimensional ℝ E] [T2Space O] in
/-- The inverse of a radial family translation on representatives. -/
private theorem familyTranslation_symm_point (D : MappingTorus.LatticeModel.Data E) (c : E)
    (f : C(ℝ × MappingTorus.RadialTranslation.Radius,D.Fibre))
    (hf : ∀ s r, f (s+1,r) = D.fibreMonodromy (f (s,r))) (x : D.Fibre) (s : ℝ) (r : MappingTorus.RadialTranslation.Radius) :
    (MappingTorus.RadialTranslation.familyTranslation D c f hf).symm (D.point c x s, r) =
      (D.point c (x - f (s,r)) s, r) := by
  rw [Homeomorph.symm_apply_eq, MappingTorus.RadialTranslation.familyTranslation_point,
    sub_add_cancel]

/-- The pieces of the comparison of gluings along translations of equal winding. -/
theorem equal_winding_piece_equations (D : MappingTorus.LatticeModel.Data E)
    [DiscreteTopology D.lattice] [IsZLattice ℝ D.lattice] (c : E)
    (e : D.Total c × MappingTorus.RadialTranslation.Radius → O) (he : Topology.IsOpenEmbedding e)
    (cap : Data (D.Total c) C)
    (rho : ℝ) (hrho : 0 < rho) (hrho1 : rho < 1)
    (hclosed : IsClosed (e '' {z | (z.2 : ℝ) ≤ rho}))
    (f g : C(ℝ × MappingTorus.RadialTranslation.Radius,D.Fibre))
    (hf : ∀ s r, f (s+1,r) = D.fibreMonodromy (f (s,r)))
    (hg : ∀ s r, g (s+1,r) = D.fibreMonodromy (g (s,r)))
    (r : MappingTorus.RadialTranslation.Radius)
    (heq : D.defect (D.familySection f hf r) = D.defect (D.familySection g hg r)) :
    ∃ r₀ r₁ : ℝ, 0 < r₀ ∧ r₀ < r₁ ∧ r₁ < 1 ∧
    ∃ psi : C ≃ₜ C,
    ∃ H : Glue e (cap.collar ∘ (MappingTorus.RadialTranslation.familyTranslation D c f hf).symm) ≃ₜ
      Glue e (cap.collar ∘ (MappingTorus.RadialTranslation.familyTranslation D c g hg).symm),
      (∀ y, cap.height (psi y) = cap.height y) ∧
      (∃ eps : ℝ, 0 < eps ∧ ∀ y, cap.height y < eps → psi y = y) ∧
      (∀ x : O, x ∉ e '' {z | (z.2 : ℝ) ≤ r₀} →
        H (Glue.inl _ _ x) = Glue.inl _ _ x) ∧
      (∀ y : C, cap.height y < r₁ → H (Glue.inr _ _ y) = Glue.inr _ _ (psi y)) ∧
      (∀ a : D.Total c × MappingTorus.RadialTranslation.Radius,
        r₀ < (a.2 : ℝ) → (a.2 : ℝ) < r₁ →
        psi (cap.collar ((MappingTorus.RadialTranslation.familyTranslation D c f hf).symm a)) =
          cap.collar ((MappingTorus.RadialTranslation.familyTranslation D c g hg).symm a)) := by
  have : CompactSpace (D.Total c) := (D.total_topology c).2.2
  -- the difference family has vanishing defect
  let k : C(ℝ × MappingTorus.RadialTranslation.Radius, D.Fibre) := f - g
  have hk : ∀ s r, k (s+1,r) = D.fibreMonodromy (k (s,r)) := by
    intro s r
    simp only [k, ContinuousMap.sub_apply, hf, hg, map_sub]
  have hsec : D.familySection k hk r = D.familySection f hf r - D.familySection g hg r := by
    ext s
    rfl
  have hzero : D.defect (D.familySection k hk r) = 0 := by
    rw [hsec, ← D.defectHom_apply, map_sub, D.defectHom_apply, D.defectHom_apply, heq, sub_self]
  obtain ⟨b, hbk, hb⟩ := D.interval_joint_zero (Set.Ioo (0 : ℝ) 1) Set.ordConnected_Ioo r k hk
    hzero
  -- the cut-off
  let chi : C(ℝ, ℝ) := ⟨fun t => max 0 (min 1 (4 * t - 1)), by fun_prop⟩
  have hz : ∀ t, t < 1/4 → chi t = 0 := by
    intro t ht
    change max 0 (min 1 (4 * t - 1)) = 0
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  have hone : ∀ t ∈ Set.Icc (1/2 : ℝ) (3/4), chi t = 1 := by
    intro t ht
    change max 0 (min 1 (4 * t - 1)) = 1
    rw [min_eq_left (by linarith [ht.1]), max_eq_right zero_le_one]
  obtain ⟨psi, hpsi_height, hpsi_small, hpsi, -⟩ := cutoff_extension D c cap b hb chi (1/4) (1/2)
    (3/4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hz hone
  let Tf := MappingTorus.RadialTranslation.familyTranslation D c f hf
  let Tg := MappingTorus.RadialTranslation.familyTranslation D c g hg
  have htf : ∀ z, (Tf z).2 = z.2 := MappingTorus.RadialTranslation.familyTranslation_radius D c f hf
  have htg : ∀ z, (Tg z).2 = z.2 := MappingTorus.RadialTranslation.familyTranslation_radius D c g hg
  -- the annulus equation
  have hann : ∀ a : D.Total c × MappingTorus.RadialTranslation.Radius, (1/2 : ℝ) < (a.2 : ℝ) → (a.2 : ℝ) < 3/4 →
      psi (cap.collar (Tf.symm a)) = cap.collar (Tg.symm a) := by
    rintro ⟨w, ρ⟩ h0 h1
    obtain ⟨x, s, rfl⟩ := D.point_surjective c w
    simp only [Tf, Tg, familyTranslation_symm_point, hpsi]
    rw [hone ρ ⟨h0.le, h1.le⟩, one_smul, hbk]
    congr 3
    change x - f (s, ρ) + (f (s, ρ) - g (s, ρ)) = x - g (s, ρ)
    abel
  -- the comparison of the restricted gluings
  have hr₀ : (0 : ℝ) < 1/2 := by norm_num
  have hrr : (1/2 : ℝ) < 3/4 := by norm_num
  have hr₁ : (3/4 : ℝ) < 1 := by norm_num
  let Rf := restrictionHomeomorph e he cap Tf htf rho hrho hrho1 hclosed (1/2) (3/4) hr₀ hrr hr₁
  let Rg := restrictionHomeomorph e he cap Tg htg rho hrho hrho1 hclosed (1/2) (3/4) hr₀ hrr hr₁
  let psiC : capPart cap (3/4) ≃ₜ capPart cap (3/4) :=
    psi.subtype fun y => by rw [hpsi_height]
  let M := Glue.diagramHomeomorph (restrictedOpen e he.isEmbedding (1/2) (3/4))
    (restrictedCap cap Tf htf (1/2) (3/4)) (restrictedOpen e he.isEmbedding (1/2) (3/4))
    (restrictedCap cap Tg htg (1/2) (3/4)) (Equiv.refl _) (Homeomorph.refl _) psiC
    (fun _ => rfl) (fun a => Subtype.ext (hann a.1 a.2.1 a.2.2))
  refine ⟨1/2, 3/4, hr₀, hrr, hr₁, psi, Rf.symm.trans (M.trans Rg), hpsi_height,
    ⟨1/4, by norm_num, hpsi_small⟩, fun x hx => ?_, fun y hy => ?_, hann⟩
  · have h1 : Rf.symm (Glue.inl _ _ x) = Glue.inl _ _ (⟨x, hx⟩ : openPart e (1/2)) := by
      rw [Homeomorph.symm_apply_eq]
      rfl
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, h1]
    rfl
  · have h1 : Rf.symm (Glue.inr _ _ y) = Glue.inr _ _ (⟨y, hy⟩ : capPart cap (3/4)) := by
      rw [Homeomorph.symm_apply_eq]
      rfl
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, h1]
    rfl

/-- Gluings along radial family translations of equal winding are homeomorphic. -/
theorem equal_winding_gluing (D : MappingTorus.LatticeModel.Data E)
    [DiscreteTopology D.lattice] [IsZLattice ℝ D.lattice] (c : E)
    (e : D.Total c × MappingTorus.RadialTranslation.Radius → O) (he : Topology.IsOpenEmbedding e)
    (cap : Data (D.Total c) C)
    (rho : ℝ) (hrho : 0 < rho) (hrho1 : rho < 1)
    (hclosed : IsClosed (e '' {z | (z.2 : ℝ) ≤ rho}))
    (f g : C(ℝ × MappingTorus.RadialTranslation.Radius,D.Fibre))
    (hf : ∀ s r, f (s+1,r) = D.fibreMonodromy (f (s,r)))
    (hg : ∀ s r, g (s+1,r) = D.fibreMonodromy (g (s,r)))
    (r : MappingTorus.RadialTranslation.Radius)
    (heq : D.defect (D.familySection f hf r) = D.defect (D.familySection g hg r)) :
    Nonempty (Glue e (cap.collar ∘ (MappingTorus.RadialTranslation.familyTranslation D c f hf).symm) ≃ₜ
      Glue e (cap.collar ∘ (MappingTorus.RadialTranslation.familyTranslation D c g hg).symm)) := by
  obtain ⟨-, -, -, -, -, -, H, -⟩ := equal_winding_piece_equations D c e he cap rho hrho hrho1
    hclosed f g hf hg r heq
  exact ⟨H⟩

end
end RadialCap
