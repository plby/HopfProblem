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

## In progress
- Item 4 (copyright headers).

## Next
- Items 3 (ComplexBasic imports), 4 (copyright headers), receipt.

## Blocked
- none
