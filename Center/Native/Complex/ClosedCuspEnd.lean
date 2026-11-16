/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Center.Native.ClosedCenterData

/-!
# The closed native cusp end

The mapping torus of the affine cusp map is compact, the native cusp end is an open embedding of
`MT(g₀) × (0, 1)` into the open center lying over the base cusp end, and its truncations
`t ≤ d` are closed for every `0 < d ≤ 1/2`.
-/

open Set Topology

namespace Center.Native.Complex.CuspFilling

private theorem mappingTorus_compact : CompactSpace Center.Native.MappingTorus := by
  refine ⟨?_⟩
  have hc : IsCompact ((fun p : Center.Native.Torus 4 × ℝ => (Quotient.mk'' p : Center.Native.MappingTorus)) ''
      (univ ×ˢ Icc (0:ℝ) 1)) :=
    (isCompact_univ.prod isCompact_Icc).image continuous_quotient_mk'
  convert hc using 1
  refine (eq_univ_of_forall fun y => ?_).symm
  induction y using Quotient.inductionOn' with
  | h p =>
  let k : ℤ := -⌊p.2⌋
  refine ⟨(Center.Native.glueHomeo ^ k) p,⟨mem_univ _,?_⟩,?_⟩
  · rw [Center.Native.glueHomeo_zpow_snd]
    exact ⟨by simp only [k,Int.cast_neg]; linarith [Int.floor_le p.2],
      by simp only [k,Int.cast_neg]; linarith [Int.lt_floor_add_one p.2]⟩
  · exact Quotient.sound (MulAction.mem_orbit_iff.mpr
      ⟨⟨Center.Native.glueHomeo ^ k,⟨Multiplicative.ofAdd k,by simp [Center.Native.glueAction]⟩⟩,rfl⟩)

/-- The native cusp end is a closed open end over the base cusp end. -/
theorem compact_closed_native_end :
    CompactSpace Center.Native.MappingTorus ∧
    IsOpenEmbedding Center.Native.toricCuspCap.cuspEnd ∧
    (∀ d : ℝ, 0 < d → d ≤ 1/2 →
      IsClosed (Center.Native.toricCuspCap.cuspEnd '' {q | (q.2:ℝ) ≤ d})) ∧
    ∀ q, Center.Native.baseProjection (Center.Native.toricCuspCap.cuspEnd q)=
      Center.Native.toricCuspCap.baseEnd q := by
  have he := Center.Native.toricCuspCap.cuspEnd_isOpenEmbedding
  refine ⟨mappingTorus_compact,he,fun d _ hd => ?_,Center.Native.toricCuspCap.baseProjection_cuspEnd⟩
  let φ := he.toOpenPartialHomeomorph Center.Native.toricCuspCap.cuspEnd
  let C := Center.Native.toricCuspCap.cuspEnd '' {q | (q.2:ℝ) ≤ 1/2}
  have hC : IsClosed C := Center.Native.toricCuspCap.isClosed_inner
  have hCt : C ⊆ φ.target := by
    rintro _ ⟨q,-,rfl⟩
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact mem_range_self q
  have hcont : ContinuousOn (fun x => ((φ.symm x).2 : ℝ)) C :=
    (continuous_subtype_val.comp continuous_snd).comp_continuousOn (φ.continuousOn_symm.mono hCt)
  have heq : Center.Native.toricCuspCap.cuspEnd '' {q | (q.2:ℝ) ≤ d} =
      C ∩ (fun x => ((φ.symm x).2 : ℝ)) ⁻¹' Iic d := by
    ext x
    constructor
    · rintro ⟨q,hq,rfl⟩
      have hq' : (φ.symm (Center.Native.toricCuspCap.cuspEnd q)) = q :=
        he.toOpenPartialHomeomorph_left_inv
      refine ⟨⟨q,le_trans hq hd,rfl⟩,?_⟩
      simp only [mem_preimage,mem_Iic,hq']
      exact hq
    · rintro ⟨⟨q,-,rfl⟩,hx⟩
      have hq' : (φ.symm (Center.Native.toricCuspCap.cuspEnd q)) = q :=
        he.toOpenPartialHomeomorph_left_inv
      simp only [mem_preimage,mem_Iic,hq'] at hx
      exact ⟨q,hx,rfl⟩
  rw [heq]
  exact hcont.preimage_isClosed_of_isClosed hC isClosed_Iic

end Center.Native.Complex.CuspFilling
