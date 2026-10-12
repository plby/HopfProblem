# Item 3 — the rank-`n` refactor of the torus and the open center

Seat: Claude Fable 5.1 (model ID `claude-fable-5-1`).  Branch `center/native`, base of the item `09de2dcb`.

## What changed

* `Center/Native/LatticeData.lean` (new): `structure LatticeData n` = `A₁ A₂ : Matrix (Fin n) (Fin n) ℤ`
  with `A₁³ = A₂⁴ = 1`, `v₁ v₂` with `A_i v_i = v_i`, an invariant character `charge` with
  `charge v₁ = 1`, `charge v₂ = -1`; the instances `paperData : LatticeData 4` (the matrices, vectors and
  `γ` of `Lattice.lean`) and `rankOneData : LatticeData 1` (`A_i = 1`, `v₁ = ![1]`, `v₂ = ![-1]`,
  `charge = proj 0`).
* `Center/Native/Torus.lean`: `Torus n`, `toTorus`, `intAct`, `affineCap`, `affineCap_iterate` for any
  `n`; the character on the torus `chargeTorus` with its invariance `chargeTorus_intAct` (for any
  invariant integer character) and `chargeTorus_toTorus`; **`affineCap_iterate_ne`**, Lemma 2.4's core
  in any rank (the first-coordinate argument of Stage 1 replaced by the character argument of the
  paper); `LatticeData.capMap₁/₂`, `capMap_i_iterate_ne`, `capMap₁_iterate_three`, `capMap₂_iterate_four`,
  continuity.  The rank-four names (`capMap₁`, `capMap₁_iterate_ne`, …) are kept as the `paperData`
  instances; `rankOne_capMap_i_iterate_ne` are the rank-one instances (rotations of the circle).
* `Center/Native/OpenCenter.lean`: `E n`, `Total n`, `realMat`, `realVec`, `linearHomeo`, `affineHomeo`,
  `translationHomeo` generic; `LatticeData.{shift₁, shift₂, liftHomeo₁, liftHomeo₂, generators, DeckGroup,
  OpenCenter, openCenterMk, OpenCenterHypotheses}` with the relations
  `liftHomeo_i_mul_translation`, `liftHomeo₁_pow_three`, `liftHomeo₂_pow_four` and the covering/T2
  consequences, all for any `D : LatticeData n`; the rank-four names kept as `paperData` abbreviations.
  `CuspShear.lean` uses `Torus 4` (its content is the rank-four cusp).
* `Center/Native/RankOne.lean`: `RankOneOpenCenter := rankOneData.OpenCenter` (the complement of the
  `(3,4)` torus knot as the Seifert circle bundle over `ℍ/Δ(3,4,∞)`) and its hypotheses.

No statement of Stage 3 weakened; no new placeholder.  `ClosedCenter.lean`, `NativeCircuit.lean`
unchanged (they use the rank-four abbreviations).

## Check lines (head of this item)

* `lake build Center Center.Proof.AxiomAudit W4W1` → `Build completed successfully (9583 jobs).`
* 96 probes in `Center/Proof/AxiomAudit.lean`, all `⊆ [propext, Classical.choice, Quot.sound]`
  (86 full, 8 `[propext, Quot.sound]`, 2 `[propext]`); the three native theorems standard.
