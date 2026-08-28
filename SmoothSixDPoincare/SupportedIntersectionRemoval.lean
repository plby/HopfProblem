import SmoothSixDPoincare.SupportedDiffeomorphExtension

/-!
# Exact change of intersections under a supported bijection

Separation inside the support neighborhood removes precisely its original
intersections. A bijection fixed on the complement cannot bring another
point across that complement.
-/

open Set Filter Topology

namespace Wikipedia.SmoothSixDPoincare.SupportedDiffeomorph

/-- Local separation and a fixed exterior determine the entire new intersection set. -/
theorem image_inter_eq_diff {X : Type*} (d : X ≃ X) {S T U : Set X}
    (hfix : ∀ x ∉ U, d x = x)
    (hdisjoint : Disjoint (d '' (S ∩ U)) (T ∩ U)) :
    (d '' S) ∩ T = (S ∩ T) \ U := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, hxy⟩, hyT⟩
    have hyU : y ∉ U := by
      intro hy
      have hxU : x ∈ U := by
        by_contra hnot
        have he : x = y := (hfix x hnot).symm.trans hxy
        exact hnot (he.symm ▸ hy)
      exact Set.disjoint_left.mp hdisjoint ⟨x, ⟨hx, hxU⟩, hxy⟩ ⟨hyT, hy⟩
    have he : x = y := d.injective (hxy.trans (hfix y hyU).symm)
    exact ⟨⟨he ▸ hx, hyT⟩, hyU⟩
  · rintro ⟨⟨hyS, hyT⟩, hyU⟩
    exact ⟨⟨y, hyS, hfix y hyU⟩, hyT⟩

/-- If the remaining intersections are fixed, exact image removal also determines their
original source parameters; a different source point cannot replace a surviving crossing. -/
theorem preimage_target_eq_diff_of_relative_removal {X Y : Type*} (d : X ≃ X)
    (F : Y → X) {T R : Set X}
    (hfix : ∀ y ∈ (range F ∩ T) \ R, d y = y)
    (himage : (d '' range F) ∩ T = (range F ∩ T) \ R) :
    (d ∘ F) ⁻¹' T = (F ⁻¹' T) \ (F ⁻¹' R) := by
  ext x
  constructor
  · intro hx
    have hy : d (F x) ∈ (d '' range F) ∩ T := ⟨⟨F x, ⟨x, rfl⟩, rfl⟩, hx⟩
    rw [himage] at hy
    have heq : F x = d (F x) := d.injective (hfix _ hy).symm
    change F x ∈ T ∧ F x ∉ R
    rw [heq]
    exact ⟨hy.1.2, hy.2⟩
  · intro hx
    have hy : F x ∈ (range F ∩ T) \ R := ⟨⟨⟨x, rfl⟩, hx.1⟩, hx.2⟩
    change d (F x) ∈ T
    rw [hfix _ hy]
    exact hx.1

/-- A map fixed outside closed support preserves the whole germ of a continuous source map there. -/
theorem eventuallyEq_comp_of_fixed_off_closed {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {d : X → X} {F : Y → X} {K : Set X}
    (hK : IsClosed K) (hfix : ∀ y ∉ K, d y = y) (hF : Continuous F)
    {x : Y} (hx : F x ∉ K) : (d ∘ F) =ᶠ[𝓝 x] F := by
  filter_upwards [hF.continuousAt.preimage_mem_nhds (hK.isOpen_compl.mem_nhds hx)] with y hy
  exact hfix _ hy

end Wikipedia.SmoothSixDPoincare.SupportedDiffeomorph
