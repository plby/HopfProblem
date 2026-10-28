/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Topology.MappingTorus.RadialCap
import Center.Native.ToricCap.Collar
import Center.Native.Algebra.NoetherComplement.Collar

/-!
# The toric cap as a radial cap

The modulus of the cap height and the toric collar make the toric cap a radial cap over the cusp
mapping torus (`nativeRadialCap`); the collar identifies `MT × (0, 1)` with the punctured cap
`{t ≠ 0}` (`puncturedCapHomeomorph`).
-/

noncomputable section
set_option autoImplicit false
open Set

namespace Center.Native.Algebra.NoetherComplement
section
open _root_.Center.Native Module
open scoped BigOperators ContDiff Manifold

private theorem range_collar :
    Set.range ToricCap.collar = {x : ToricCap.Cap | ToricCap.capHeight x ≠ 0} := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    exact ToricCap.capHeight_collar_ne_zero q
  · intro hp
    exact ToricCap.exists_collar_eq hp

/-- The toric cap as a radial cap: height `‖t‖`, collar the toric collar. -/
def nativeRadialCap : RadialCap.Data MappingTorus ToricCap.Cap where
  height := ⟨fun x => ‖ToricCap.capHeight x‖, ToricCap.continuous_capHeight.norm⟩
  nonneg x := norm_nonneg (ToricCap.capHeight x)
  lt_one x := ToricCap.norm_capHeight_lt_one x
  collar := ToricCap.collar
  embedding := ToricCap.collar_isOpenEmbedding
  range_collar := by
    rw [range_collar]
    ext x
    simp
  height_collar z := ToricCap.norm_capHeight_collar z

theorem nativeRadialCap_values :
    nativeRadialCap.collar = ToricCap.collar ∧
    (∀ x, nativeRadialCap.height x = ‖ToricCap.capHeight x‖) :=
  ⟨rfl, fun _ => rfl⟩

/-- The collar onto the punctured cap. -/
def puncturedCapHomeomorph : (MappingTorus × Collar) ≃ₜ {x : ToricCap.Cap // ToricCap.capHeight x ≠ 0} :=
  ToricCap.collar_isOpenEmbedding.toHomeomorph.trans (Homeomorph.setCongr range_collar)

theorem puncturedCapHomeomorph_apply (z : MappingTorus × Collar) :
    (puncturedCapHomeomorph z).1 = ToricCap.collar z :=
  rfl

end
end Center.Native.Algebra.NoetherComplement
