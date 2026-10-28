/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.Nondegeneracy

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace Center.Native.Complex
open ComplexGeometry

/-- The scalar lift, the first affine function and the normalized second affine function are
unique: any functions satisfying their defining conditions are these. -/
theorem normalized_graph_canonicity (t m b : UpperHalfPlane → ℂ)
    (ht : ScalarLiftCondition t) (hm : FirstAffineCondition m) (hb : NormalizedSecondAffineCondition b) :
    t=scalarLift ∧ m=firstAffineFunction ∧ b=secondAffineFunction :=
  ⟨(Classical.choose_spec scalarLift_exists_unique).2 t ht,
    (Classical.choose_spec firstAffine_exists_unique).2 m hm,
    (Classical.choose_spec secondAffine_exists_normalized_unique).2 b hb⟩

/-- A second affine solution with positive discriminant along the canonical graph is the shifted
second function of exactly one admissible constant, and conversely. -/
theorem graph_freedom_exact (b : UpperHalfPlane → ℂ) :
    (SecondAffineCondition b ∧ ∀ z, 0 < discriminant (scalarLift z) (firstAffineFunction z) (b z)) ↔
      ∃! c : ℂ, AdmissibleConstant c ∧ b=shiftedSecond c := by
  constructor
  · rintro ⟨hb,hd⟩
    obtain ⟨c,hc,hu⟩ := (secondAffine_constant_freedom b).mp hb
    have he : b=shiftedSecond c := funext hc
    refine ⟨c,⟨(admissibleConstant_iff c).mpr ?_,he⟩,?_⟩
    · simpa only [← he] using hd
    · intro d hd
      exact hu d (congrFun hd.2)
  · rintro ⟨c,⟨hc,rfl⟩,_⟩
    refine ⟨(secondAffine_constant_freedom (shiftedSecond c)).mpr ?_,(admissibleConstant_iff c).mp hc⟩
    refine ⟨c,fun _ => rfl,fun d hd => ?_⟩
    have h := hd UpperHalfPlane.I
    exact (add_left_cancel h).symm

end Center.Native.Complex
end
