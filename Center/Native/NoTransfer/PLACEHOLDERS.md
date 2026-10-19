# Placeholder register of the seat `center/uct` (item 27)

Nothing is assumed.  Every declaration under `Center/Native/NoTransfer/`, in
`Center/Native/NoTransfer.lean` and in the four `Lib` modules of this item is proved from the
existing tree; no `sorry`, `axiom`, `opaque` or `native_decide`; no new field of any hypothesis
structure.

The theorem `Center.Native.toric_notTransfer_field` takes the field `packagingNonzero` of
`Center.Native.Placeholders` (P9 for `ℓ ≠ 0`, still a placeholder in the other seat's register) as
its only argument and has exactly the type of the field `notTransfer`; it does not assume
`notTransfer`.

| hypothesis used | status | where |
|---|---|---|
| `toricCuspCap.Packaging ℓ` for `ℓ ≠ 0` (P9) | argument of `toric_notTransfer`, not assumed here | `Center/Native/PLACEHOLDERS.md` (other seat) |
| `OpenCenterHypotheses` (Hausdorffness of `X_ℓ`) | proved: `LatticeData.openCenterHypotheses_of_baseDiscreteness paperData baseDiscreteness` | `Center/Native/BaseDiscrete.lean` |
| `LocallyContractibleSpace (X_ℓ)` | proved for every `ℓ`: `ToricCap.locallyContractibleSpace_glued` | `Center/Native/NoTransfer/LocallyContractible.lean` |
