# Hygiene pass 4 (polish-2026-11-16b): progress

Branch `seat/polish-2026-11-16b`, base center/native `b76e29e4c`. Receipt: `POLISH-2026-11-16b.md`.

## Done
- Item 1 (N15cd F3 placement, F1 line joins): the two mapping-cone lemmas, `extClass_comp_extMk`, `augmentationComplex`,
  `augmentationComplex_shortExact`, `mk₀_comp_augmentation_extClass`, `extMk_eq_of_eq_add_d` moved verbatim to
  `Lib/CategoryTheory/Abelian/Injective/ExtConnecting.lean` (+ import `ExtZeroHom`); gate green, audit messages identical.

- Item 2 (fixed-cut-C LOW 2–5): `volumeRelations_eq_bot` public and used, duplicate + `nativeCoefficientClass_one/_two/_three`
  to `Unused/Center/Native/ForwardTargets.lean`, `sectionValue_pushTransport` to `Unused/Lib/.../CutIncidence.lean`,
  recorded scope lines restored in `CutTop`/`CutPairing` (type and value hashes identical); `cutCap_contractibleSpace` is
  used by instance resolution (CutFaceEdge `cutSheetSection_cap`) and `simp only [Category.assoc]` makes no progress at the
  `comp_assoc₄` site: both listed, not applied. Gate green.

- Item 3: `ComplexBasic` drops `ContMDiff.Atlas` and `MFDeriv.FDeriv`; type hashes of its 9 declarations identical;
  `Finset.antidiagonal` in Osgood's import context still the `HasAntidiagonal` alias; Osgood and the three other importers build.

- Item 4: headers in 113 files (Lib `e746bc1f9`, Center `4cb17349f`, Shared `83f018919`, W4W1 `c1eb70f22`); the two
  append/remove-only AxiomAudit files listed. Gate and chain green.
- Commits: item 1 `c373b494c`, item 2 `2ef300d7b`, item 3 `45bfb0d5a`.
- Receipt `POLISH-2026-11-16b.md` with the final checks (closure 118944 / 0).

## In progress
- none (seat finished)

## Next
- Coordinator: merge; ledger items in the receipt.

## Blocked
- none
