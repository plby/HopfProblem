# Actual supplier signatures — recertification of 2026-10-27

Scope: recert receipt `/home/goblin/s6-notes/S6-W1-W4/RECERT_K4_K5_VS_K1_2_K3_2026-10-27.md`
§"K4: exact scope" — the supplier-only boundaries B01, B05, B06, B09, B10, B11, B12, B33, B43, B44,
B51, the rechecked B41, and the new B29 proof input `EquivariantAffine.preciseSlices_of_proper`.
Ledger SHA-256 `8f816ce3c11c121f3b656a95f2775fdeee82e5ec0323f33b0e0645c54a3b0719`; head `8cf64083`
(center/native `7c957af8` merged, amendment items 0–7 committed).

Method, two independent checks:

1. **Text.** Every declaration of every Lean block of the `signature` field of N01, N05, N06, N09,
   N10, N11, N12, N29, N33, N41, N43, N44, N51 (361 declarations) was compared, all whitespace removed
   and docstrings dropped, with the declaration of the same name in the `Lib/`, `Center/`, `Shared/`
   sources at the head: the source must begin with the record text (binders, instance arguments,
   implicitness, names, recorded bodies). Result: 361 `OK`, 0 differences, 0 missing. The 105
   `variable` statements of those blocks occur verbatim in the declarations' files, except
   `variable (D : Center.Native.CuspCapData)` (N51), which the file writes `variable (D : CuspCapData)`
   inside `namespace Center.Native` — the same constant.
2. **Elaboration.** All 373 names of the §3 output lists of those twelve boundaries, and
   `EquivariantAffine.preciseSlices_of_proper`, were resolved by `#check @` with `import Lib`,
   `import Center` (0 errors). None resolves to `Unused/` (neither `Lib` nor `Center` imports
   `Unused`), so no K4 consumer names a retired K1 or K3 form; the full build of item 0 is the
   consumer-side witness.

Differences from the ledger's supplier blocks: none, hence no Stage-5 return.

The verbatim types at the head follow.

```text
=== B01 (78)
MarkedLatticeExtension.Aut : (K : Type u_1) → [AddCommGroup K] → Type u_1
MarkedLatticeExtension.MarkedExtension : (G K L : Type u_1) →
  Type u_1 → [Group G] → [AddCommGroup K] → [AddCommGroup L] → Type u_1
MarkedLatticeExtension.Presentation : (G K : Type u_1) → Type u_1 → [Group G] → [AddCommGroup K] → Type u_1
@MarkedLatticeExtension.MarkedIso : {G K L K' L' I : Type u_1} →
  [inst : Group G] →
    [inst_1 : AddCommGroup K] →
      [inst_2 : AddCommGroup L] →
        [inst_3 : AddCommGroup K'] →
          [inst_4 : AddCommGroup L'] →
            MarkedLatticeExtension.MarkedExtension G K L I → MarkedLatticeExtension.MarkedExtension G K' L' I → Type u_1
@MarkedLatticeExtension.kernelAction : {G L : Type u_1} →
  [inst : Group G] →
    [inst_1 : AddCommGroup L] →
      (A : G →* MarkedLatticeExtension.Aut L) →
        (gamma : L →+ ℤ) → (∀ (g : G) (x : L), gamma ((A g) x) = gamma x) → G →* MarkedLatticeExtension.Aut ↥gamma.ker
@MarkedLatticeExtension.kernelAction_apply : ∀ {G L : Type u_1} [inst : Group G] [inst_1 : AddCommGroup L]
  (A : G →* MarkedLatticeExtension.Aut L) (gamma : L →+ ℤ) (h : ∀ (g : G) (x : L), gamma ((A g) x) = gamma x) (g : G)
  (k : ↥gamma.ker), ↑(((MarkedLatticeExtension.kernelAction A gamma h) g) k) = (A g) ↑k
@MarkedLatticeExtension.splitEquiv : {G K L I : Type u_1} →
  [inst : Group G] →
    [inst_1 : AddCommGroup K] →
      [inst_2 : AddCommGroup L] →
        (E : MarkedLatticeExtension.MarkedExtension G K L I) → (s : L) → E.rightHom s = 1 → K × ℤ ≃+ L
@MarkedLatticeExtension.splitEquiv_apply : ∀ {G K L I : Type u_1} [inst : Group G] [inst_1 : AddCommGroup K]
  [inst_2 : AddCommGroup L] (E : MarkedLatticeExtension.MarkedExtension G K L I) (s : L) (hs : E.rightHom s = 1) (k : K)
  (n : ℤ), (MarkedLatticeExtension.splitEquiv E s hs) (k, n) = E.inl k + n • s
@MarkedLatticeExtension.splitEquiv_symm : ∀ {G K L I : Type u_1} [inst : Group G] [inst_1 : AddCommGroup K]
  [inst_2 : AddCommGroup L] (E : MarkedLatticeExtension.MarkedExtension G K L I) (s : L) (hs : E.rightHom s = 1)
  (x : L),
  ((MarkedLatticeExtension.splitEquiv E s hs).symm x).2 = E.rightHom x ∧
    E.inl ((MarkedLatticeExtension.splitEquiv E s hs).symm x).1 = x - E.rightHom x • s
@MarkedLatticeExtension.kernel_lattice : ∀ {G K L I : Type u_1} [inst : Group G] [inst_1 : AddCommGroup K]
  [inst_2 : AddCommGroup L] (E : MarkedLatticeExtension.MarkedExtension G K L I) [Module.Free ℤ L] [Module.Finite ℤ L],
  Module.Free ℤ K ∧ Module.Finite ℤ K ∧ Module.finrank ℤ L = Module.finrank ℤ K + 1
@MarkedLatticeExtension.extract : {G K L I : Type u_1} →
  [inst : Group G] →
    [inst_1 : AddCommGroup K] →
      [inst_2 : AddCommGroup L] →
        (E : MarkedLatticeExtension.MarkedExtension G K L I) →
          (s : L) → E.rightHom s = 1 → MarkedLatticeExtension.Presentation G K I
@MarkedLatticeExtension.extract_equations : ∀ {G K L I : Type u_1} [inst : Group G] [inst_1 : AddCommGroup K]
  [inst_2 : AddCommGroup L] (E : MarkedLatticeExtension.MarkedExtension G K L I) (s : L) (hs : E.rightHom s = 1),
  (∀ (g : G), E.inl ((MarkedLatticeExtension.extract E s hs).eta g) = (E.A g) s - s) ∧
    (∀ (i : I), E.inl ((MarkedLatticeExtension.extract E s hs).mark i) = E.mark i - E.rightHom (E.mark i) • s) ∧
      (MarkedLatticeExtension.extract E s hs).eta 1 = 0 ∧
        (∀ (g : G),
            (MarkedLatticeExtension.extract E s hs).eta g⁻¹ =
              -(E.R g⁻¹) ((MarkedLatticeExtension.extract E s hs).eta g)) ∧
          ∀ (g : G) (k : K) (n : ℤ),
            (MarkedLatticeExtension.splitEquiv E s hs).symm
                ((E.A g) ((MarkedLatticeExtension.splitEquiv E s hs) (k, n))) =
              ((E.R g) k + n • (MarkedLatticeExtension.extract E s hs).eta g, n)
@MarkedLatticeExtension.extract_charge : ∀ {G K L I : Type u_1} [inst : Group G] [inst_1 : AddCommGroup K]
  [inst_2 : AddCommGroup L] (E : MarkedLatticeExtension.MarkedExtension G K L I) (s : L) (hs : E.rightHom s = 1)
  (i : I), (MarkedLatticeExtension.extract E s hs).charge i = E.rightHom (E.mark i)
@MarkedLatticeExtension.triangular : {K : Type u_1} →
  [inst : AddCommGroup K] → MarkedLatticeExtension.Aut K → K → MarkedLatticeExtension.Aut (K × ℤ)
@MarkedLatticeExtension.reconstruct : {G K I : Type u_1} →
  [inst : Group G] →
    [inst_1 : AddCommGroup K] →
      MarkedLatticeExtension.Presentation G K I → MarkedLatticeExtension.MarkedExtension G K (K × ℤ) I
@MarkedLatticeExtension.reconstruct_apply : ∀ {G K I : Type u_1} [inst : Group G] [inst_1 : AddCommGroup K]
  (P : MarkedLatticeExtension.Presentation G K I) (g : G) (x : K × ℤ),
  ((MarkedLatticeExtension.reconstruct P).A g) x = ((P.R g) x.1 + x.2 • P.eta g, x.2)
@MarkedLatticeExtension.triangular_apply : ∀ {K : Type u_1} [inst : AddCommGroup K] (A : MarkedLatticeExtension.Aut K)
  (eta : K) (x : K × ℤ), (MarkedLatticeExtension.triangular A eta) x = (A x.1 + x.2 • eta, x.2)
@MarkedLatticeExtension.triangular_symm_apply : ∀ {K : Type u_1} [inst : AddCommGroup K]
  (A : MarkedLatticeExtension.Aut K) (eta : K) (x : K × ℤ),
  (LinearEquiv.symm (MarkedLatticeExtension.triangular A eta)) x = ((LinearEquiv.symm A) (x.1 - x.2 • eta), x.2)
@MarkedLatticeExtension.reconstruct_data : ∀ {G K I : Type u_1} [inst : Group G] [inst_1 : AddCommGroup K]
  (P : MarkedLatticeExtension.Presentation G K I) (k : K) (x : K × ℤ) (i : I),
  (MarkedLatticeExtension.reconstruct P).inl k = (k, 0) ∧
    (MarkedLatticeExtension.reconstruct P).rightHom x = x.2 ∧
      (MarkedLatticeExtension.reconstruct P).mark i = (P.mark i, P.charge i)
@MarkedLatticeExtension.reconstructionIso : {G K L I : Type u_1} →
  [inst : Group G] →
    [inst_1 : AddCommGroup K] →
      [inst_2 : AddCommGroup L] →
        (E : MarkedLatticeExtension.MarkedExtension G K L I) →
          (s : L) →
            (hs : E.rightHom s = 1) →
              MarkedLatticeExtension.MarkedIso
                (MarkedLatticeExtension.reconstruct (MarkedLatticeExtension.extract E s hs)) E
@MarkedLatticeExtension.extract_reconstruct : ∀ {G K I : Type u_1} [inst : Group G] [inst_1 : AddCommGroup K]
  (P : MarkedLatticeExtension.Presentation G K I),
  MarkedLatticeExtension.extract (MarkedLatticeExtension.reconstruct P) (0, 1) ⋯ = P
@MarkedLatticeExtension.gauge : {G K I : Type u_1} →
  [inst : Group G] →
    [inst_1 : AddCommGroup K] →
      MarkedLatticeExtension.Presentation G K I → K → MarkedLatticeExtension.Presentation G K I
@MarkedLatticeExtension.gaugeMap : {K : Type u_1} → [inst : AddCommGroup K] → K → K × ℤ ≃+ K × ℤ
@MarkedLatticeExtension.gaugeIso : {G K I : Type u_1} →
  [inst : Group G] →
    [inst_1 : AddCommGroup K] →
      (P : MarkedLatticeExtension.Presentation G K I) →
        (t : K) →
          MarkedLatticeExtension.MarkedIso (MarkedLatticeExtension.reconstruct P)
            (MarkedLatticeExtension.reconstruct (MarkedLatticeExtension.gauge P t))
@MarkedLatticeExtension.splitting_change : ∀ {G K L I : Type u_1} [inst : Group G] [inst_1 : AddCommGroup K]
  [inst_2 : AddCommGroup L] (E : MarkedLatticeExtension.MarkedExtension G K L I) (s : L) (hs : E.rightHom s = 1)
  (t : K),
  ∃ (hs' : E.rightHom (s + E.inl t) = 1),
    MarkedLatticeExtension.extract E (s + E.inl t) hs' =
        MarkedLatticeExtension.gauge (MarkedLatticeExtension.extract E s hs) t ∧
      (MarkedLatticeExtension.gaugeMap t).trans (MarkedLatticeExtension.splitEquiv E (s + E.inl t) hs') =
        MarkedLatticeExtension.splitEquiv E s hs
@MarkedLatticeExtension.splitting_torsor : ∀ {G K L I : Type u_1} [inst : Group G] [inst_1 : AddCommGroup K]
  [inst_2 : AddCommGroup L] (E : MarkedLatticeExtension.MarkedExtension G K L I) (s : L),
  E.rightHom s = 1 → ∀ (s' : L), E.rightHom s' = 1 → ∃! t : K, s' = s + E.inl t
@MarkedLatticeExtension.gauge_data : ∀ {G K I : Type u_1} [inst : Group G] [inst_1 : AddCommGroup K]
  (P : MarkedLatticeExtension.Presentation G K I) (t : K) (g : G) (i : I),
  (MarkedLatticeExtension.gauge P t).R = P.R ∧
    (MarkedLatticeExtension.gauge P t).eta g = P.eta g + ((P.R g) t - t) ∧
      (MarkedLatticeExtension.gauge P t).mark i = P.mark i - P.charge i • t ∧
        (MarkedLatticeExtension.gauge P t).charge i = P.charge i
@MarkedLatticeExtension.gaugeMap_apply : ∀ {K : Type u_1} [inst : AddCommGroup K] (t : K) (x : K × ℤ),
  (MarkedLatticeExtension.gaugeMap t) x = (x.1 - x.2 • t, x.2)
@MarkedLatticeExtension.PresentationIso : {G K I : Type u_1} →
  [inst : Group G] →
    [inst_1 : AddCommGroup K] →
      {K' : Type u_1} →
        [inst_2 : AddCommGroup K'] →
          MarkedLatticeExtension.Presentation G K I → MarkedLatticeExtension.Presentation G K' I → Type u_1
@MarkedLatticeExtension.comparisonMap : {K : Type u_1} →
  [inst : AddCommGroup K] → {K' : Type u_1} → [inst_1 : AddCommGroup K'] → K ≃+ K' → K' → K × ℤ ≃+ K' × ℤ
@MarkedLatticeExtension.comparisonIso : {G K I : Type u_1} →
  [inst : Group G] →
    [inst_1 : AddCommGroup K] →
      {K' : Type u_1} →
        [inst_2 : AddCommGroup K'] →
          {P : MarkedLatticeExtension.Presentation G K I} →
            {P' : MarkedLatticeExtension.Presentation G K' I} →
              MarkedLatticeExtension.PresentationIso P P' →
                MarkedLatticeExtension.MarkedIso (MarkedLatticeExtension.reconstruct P)
                  (MarkedLatticeExtension.reconstruct P')
@MarkedLatticeExtension.comparison_coherence : ∀ {K : Type u_1} [inst : AddCommGroup K] {K' K'' : Type u_1}
  [inst_1 : AddCommGroup K'] [inst_2 : AddCommGroup K''] (f : K ≃+ K') (f' : K' ≃+ K'') (t : K') (t' : K''),
  (MarkedLatticeExtension.comparisonMap f t).trans (MarkedLatticeExtension.comparisonMap f' t') =
      MarkedLatticeExtension.comparisonMap (f.trans f') (f' t + t') ∧
    (MarkedLatticeExtension.comparisonMap f t).symm = MarkedLatticeExtension.comparisonMap f.symm (-f.symm t) ∧
      MarkedLatticeExtension.comparisonMap (AddEquiv.refl K) 0 = AddEquiv.refl (K × ℤ)
@MarkedLatticeExtension.gauge_coherence : ∀ {G K I : Type u_1} [inst : Group G] [inst_1 : AddCommGroup K]
  (P : MarkedLatticeExtension.Presentation G K I) (t t' : K),
  MarkedLatticeExtension.gauge (MarkedLatticeExtension.gauge P t) t' = MarkedLatticeExtension.gauge P (t + t') ∧
    MarkedLatticeExtension.gauge P 0 = P ∧
      (MarkedLatticeExtension.gaugeMap t).trans (MarkedLatticeExtension.gaugeMap t') =
        MarkedLatticeExtension.gaugeMap (t + t')
@MarkedLatticeExtension.comparisonMap_apply : ∀ {K : Type u_1} [inst : AddCommGroup K] {K' : Type u_1}
  [inst_1 : AddCommGroup K'] (f : K ≃+ K') (t : K') (x : K × ℤ),
  (MarkedLatticeExtension.comparisonMap f t) x = (f x.1 - x.2 • t, x.2)
MarkedLatticeExtension.PresentationObject : (G : Type u_1) → Type u_1 → [Group G] → Type (u_1 + 1)
MarkedLatticeExtension.ExtensionObject : (G : Type u_1) → Type u_1 → [Group G] → Type (u_1 + 1)
@MarkedLatticeExtension.presentationGroupoid : {G I : Type u_1} →
  [inst : Group G] → CategoryTheory.Groupoid (MarkedLatticeExtension.PresentationObject G I)
@MarkedLatticeExtension.extensionGroupoid : {G I : Type u_1} →
  [inst : Group G] → CategoryTheory.Groupoid (MarkedLatticeExtension.ExtensionObject G I)
@MarkedLatticeExtension.reconstructionFunctor : {G I : Type u_1} →
  [inst : Group G] →
    CategoryTheory.Functor (MarkedLatticeExtension.PresentationObject G I) (MarkedLatticeExtension.ExtensionObject G I)
@MarkedLatticeExtension.reconstructionEquivalence : {G I : Type u_1} →
  [inst : Group G] → MarkedLatticeExtension.PresentationObject G I ≌ MarkedLatticeExtension.ExtensionObject G I
@MarkedLatticeExtension.reconstructionEquivalence_functor : ∀ {G I : Type u_1} [inst : Group G],
  MarkedLatticeExtension.reconstructionEquivalence.functor = MarkedLatticeExtension.reconstructionFunctor
@MarkedLatticeExtension.all_isomorphisms : {G K I : Type u_1} →
  [inst : Group G] →
    [inst_1 : AddCommGroup K] →
      {K' : Type u_1} →
        [inst_2 : AddCommGroup K'] →
          (P : MarkedLatticeExtension.Presentation G K I) →
            (P' : MarkedLatticeExtension.Presentation G K' I) →
              MarkedLatticeExtension.PresentationIso P P' ≃
                MarkedLatticeExtension.MarkedIso (MarkedLatticeExtension.reconstruct P)
                  (MarkedLatticeExtension.reconstruct P')
@MarkedLatticeExtension.all_isomorphisms_apply : ∀ {G K I : Type u_1} [inst : Group G] [inst_1 : AddCommGroup K]
  {K' : Type u_1} [inst_2 : AddCommGroup K'] (P : MarkedLatticeExtension.Presentation G K I)
  (P' : MarkedLatticeExtension.Presentation G K' I) (c : MarkedLatticeExtension.PresentationIso P P'),
  (MarkedLatticeExtension.all_isomorphisms P P') c = MarkedLatticeExtension.comparisonIso c
@MarkedLatticeExtension.restrictPresentation : {G K I : Type u_1} →
  [inst : Group G] →
    [inst_1 : AddCommGroup K] →
      {G' I' : Type u_1} →
        [inst_2 : Group G'] →
          (G' →* G) → (I' → I) → MarkedLatticeExtension.Presentation G K I → MarkedLatticeExtension.Presentation G' K I'
@MarkedLatticeExtension.restrict_gauge : ∀ {G K I : Type u_1} [inst : Group G] [inst_1 : AddCommGroup K]
  {G' I' : Type u_1} [inst_2 : Group G'] (phi : G' →* G) (j : I' → I) (P : MarkedLatticeExtension.Presentation G K I)
  (t : K),
  MarkedLatticeExtension.restrictPresentation phi j (MarkedLatticeExtension.gauge P t) =
    MarkedLatticeExtension.gauge (MarkedLatticeExtension.restrictPresentation phi j P) t
@MarkedLatticeExtension.fixed_ends_iso_iff : ∀ {G K I : Type u_1} [inst : Group G] [inst_1 : AddCommGroup K]
  (P P' : MarkedLatticeExtension.Presentation G K I),
  (∃ (e :
      MarkedLatticeExtension.MarkedIso (MarkedLatticeExtension.reconstruct P) (MarkedLatticeExtension.reconstruct P')),
      e.kernelEquiv = AddEquiv.refl K) ↔
    ∃ (t : K), P' = MarkedLatticeExtension.gauge P t
@MarkedLatticeExtension.presentation_groupoid_composition : ∀ {G I : Type u_1} [inst : Group G]
  (P P' P'' : MarkedLatticeExtension.PresentationObject G I) (f : P ⟶ P') (g : P' ⟶ P''),
  (CategoryTheory.CategoryStruct.comp f g).kernelEquiv = f.kernelEquiv.trans g.kernelEquiv ∧
    (CategoryTheory.CategoryStruct.comp f g).shift = g.kernelEquiv f.shift + g.shift ∧
      (CategoryTheory.CategoryStruct.id P).kernelEquiv = AddEquiv.refl P.carrier ∧
        (CategoryTheory.CategoryStruct.id P).shift = 0
@MarkedLatticeExtension.extension_groupoid_composition : ∀ {G I : Type u_1} [inst : Group G]
  (E E' E'' : MarkedLatticeExtension.ExtensionObject G I) (f : E ⟶ E') (g : E' ⟶ E''),
  (CategoryTheory.CategoryStruct.comp f g).totalEquiv = f.totalEquiv.trans g.totalEquiv ∧
    (CategoryTheory.CategoryStruct.comp f g).kernelEquiv = f.kernelEquiv.trans g.kernelEquiv ∧
      (CategoryTheory.CategoryStruct.id E).totalEquiv = AddEquiv.refl E.total
@MarkedLatticeExtension.reconstructionFunctor_obj : ∀ {G I : Type u_1} [inst : Group G]
  (P : MarkedLatticeExtension.PresentationObject G I),
  (MarkedLatticeExtension.reconstructionFunctor.obj P).data = MarkedLatticeExtension.reconstruct P.data
@MarkedLatticeExtension.reconstructionFunctor_map : ∀ {G I : Type u_1} [inst : Group G]
  {P P' : MarkedLatticeExtension.PresentationObject G I} (f : P ⟶ P'),
  MarkedLatticeExtension.reconstructionFunctor.map f = MarkedLatticeExtension.comparisonIso f
@MarkedLatticeExtension.restrict_reconstruct_data : ∀ {G K I : Type u_1} [inst : Group G] [inst_1 : AddCommGroup K]
  {G' I' : Type u_1} [inst_2 : Group G'] (phi : G' →* G) (j : I' → I) (P : MarkedLatticeExtension.Presentation G K I)
  (g : G') (x : K × ℤ) (i : I'),
  ((MarkedLatticeExtension.reconstruct (MarkedLatticeExtension.restrictPresentation phi j P)).A g) x =
      ((MarkedLatticeExtension.reconstruct P).A (phi g)) x ∧
    (MarkedLatticeExtension.reconstruct (MarkedLatticeExtension.restrictPresentation phi j P)).mark i =
      (MarkedLatticeExtension.reconstruct P).mark (j i)
@MarkedLatticeExtension.cocycles : {G K : Type u_1} →
  [inst : Group G] → [inst_1 : AddCommGroup K] → (G →* MarkedLatticeExtension.Aut K) → AddSubgroup (G → K)
@MarkedLatticeExtension.coboundary : {G K : Type u_1} →
  [inst : Group G] →
    [inst_1 : AddCommGroup K] → (R : G →* MarkedLatticeExtension.Aut K) → K →+ ↥(MarkedLatticeExtension.cocycles R)
@MarkedLatticeExtension.H1 : {G K : Type u_1} →
  [inst : Group G] → [inst_1 : AddCommGroup K] → (G →* MarkedLatticeExtension.Aut K) → Type u_1
@MarkedLatticeExtension.markedStabilizer : {G K I : Type u_1} →
  [inst : Group G] → [inst_1 : AddCommGroup K] → MarkedLatticeExtension.Presentation G K I → AddSubgroup K
@MarkedLatticeExtension.automorphismParameters : {G K I : Type u_1} →
  [inst : Group G] →
    [inst_1 : AddCommGroup K] →
      (P : MarkedLatticeExtension.Presentation G K I) →
        { e :
            MarkedLatticeExtension.MarkedIso (MarkedLatticeExtension.reconstruct P)
              (MarkedLatticeExtension.reconstruct P) //
            e.kernelEquiv = AddEquiv.refl K } ≃
          ↥(MarkedLatticeExtension.markedStabilizer P)
@MarkedLatticeExtension.equivariant_splitting_iff : ∀ {G K L I : Type u_1} [inst : Group G] [inst_1 : AddCommGroup K]
  [inst_2 : AddCommGroup L] (E : MarkedLatticeExtension.MarkedExtension G K L I) (s : L) (hs : E.rightHom s = 1),
  (∃ (s' : L), E.rightHom s' = 1 ∧ ∀ (g : G), (E.A g) s' = s') ↔
    ∃ (t : K), ∀ (g : G), (MarkedLatticeExtension.extract E s hs).eta g = (E.R g) t - t
MarkedLatticeExtension.raw_mark_counterexample : (-0 + 1 * 0, 1) = (0, 1) ∧
  (-0 + 1 * -2, 1) ≠ (0, 1) ∧ (- -1 + 1 * -2, 1) = (-1, 1)
@MarkedLatticeExtension.unmarkedPresentation : {G K : Type u_1} →
  [inst : Group G] →
    [inst_1 : AddCommGroup K] →
      (R : G →* MarkedLatticeExtension.Aut K) →
        ↥(MarkedLatticeExtension.cocycles R) → MarkedLatticeExtension.Presentation G K PEmpty.{u_1 + 1}
@MarkedLatticeExtension.undecorated_classification : ∀ {G K : Type u_1} [inst : Group G] [inst_1 : AddCommGroup K]
  (R : G →* MarkedLatticeExtension.Aut K) (eta eta' : ↥(MarkedLatticeExtension.cocycles R)),
  (∃ (e :
      MarkedLatticeExtension.MarkedIso
        (MarkedLatticeExtension.reconstruct (MarkedLatticeExtension.unmarkedPresentation R eta))
        (MarkedLatticeExtension.reconstruct (MarkedLatticeExtension.unmarkedPresentation R eta'))),
      e.kernelEquiv = AddEquiv.refl K) ↔
    ↑eta = ↑eta'
@MarkedLatticeExtension.automorphismParameters_action : ∀ {G K I : Type u_1} [inst : Group G] [inst_1 : AddCommGroup K]
  (P : MarkedLatticeExtension.Presentation G K I)
  (e :
    { e :
      MarkedLatticeExtension.MarkedIso (MarkedLatticeExtension.reconstruct P) (MarkedLatticeExtension.reconstruct P) //
      e.kernelEquiv = AddEquiv.refl K }),
  (↑e).totalEquiv = MarkedLatticeExtension.gaugeMap ↑((MarkedLatticeExtension.automorphismParameters P) e)
@MarkedLatticeExtension.cocycles_mem : ∀ {G K : Type u_1} [inst : Group G] [inst_1 : AddCommGroup K]
  (R : G →* MarkedLatticeExtension.Aut K) (eta : G → K),
  eta ∈ MarkedLatticeExtension.cocycles R ↔ ∀ (g h : G), eta (g * h) = eta g + (R g) (eta h)
@MarkedLatticeExtension.coboundary_apply : ∀ {G K : Type u_1} [inst : Group G] [inst_1 : AddCommGroup K]
  (R : G →* MarkedLatticeExtension.Aut K) (t : K) (g : G), ↑((MarkedLatticeExtension.coboundary R) t) g = (R g) t - t
@MarkedLatticeExtension.markedStabilizer_mem : ∀ {G K I : Type u_1} [inst : Group G] [inst_1 : AddCommGroup K]
  (P : MarkedLatticeExtension.Presentation G K I) (t : K),
  t ∈ MarkedLatticeExtension.markedStabilizer P ↔ (∀ (g : G), (P.R g) t = t) ∧ ∀ (i : I), P.charge i • t = 0
MarkedLatticeExtension.signAction : Multiplicative (ZMod 2) →* MarkedLatticeExtension.Aut ℤ
MarkedLatticeExtension.signAction_generator : ∀ (k : ℤ),
  (MarkedLatticeExtension.signAction (Multiplicative.ofAdd 1)) k = -k
MarkedLatticeExtension.signPresentation : MarkedLatticeExtension.Presentation (Multiplicative (ZMod 2)) ℤ Unit
MarkedLatticeExtension.signWrongPresentation : MarkedLatticeExtension.Presentation (Multiplicative (ZMod 2)) ℤ Unit
MarkedLatticeExtension.sign_marked_counterexample : ↑⟨MarkedLatticeExtension.signPresentation.eta, ⋯⟩ =
    ↑⟨MarkedLatticeExtension.signWrongPresentation.eta, ⋯⟩ ∧
  ¬Nonempty
      (MarkedLatticeExtension.MarkedIso (MarkedLatticeExtension.reconstruct MarkedLatticeExtension.signPresentation)
        (MarkedLatticeExtension.reconstruct MarkedLatticeExtension.signWrongPresentation))
@MarkedLatticeExtension.fixed_mark_iff : ∀ {G K I : Type u_1} [inst : Group G] [inst_1 : AddCommGroup K]
  (P : MarkedLatticeExtension.Presentation G K I) (g : G) (i : I),
  ((MarkedLatticeExtension.reconstruct P).A g) ((MarkedLatticeExtension.reconstruct P).mark i) =
      (MarkedLatticeExtension.reconstruct P).mark i ↔
    (P.R g) (P.mark i) - P.mark i + P.charge i • P.eta g = 0
@MarkedLatticeExtension.cocycle_pow : ∀ {G K I : Type u_1} [inst : Group G] [inst_1 : AddCommGroup K]
  (P : MarkedLatticeExtension.Presentation G K I) (g : G) (m : ℕ),
  P.eta (g ^ m) = ∑ j ∈ Finset.range m, (P.R g ^ j) (P.eta g)
@MarkedLatticeExtension.cocycle_norm_eq_zero : ∀ {G K I : Type u_1} [inst : Group G] [inst_1 : AddCommGroup K]
  (P : MarkedLatticeExtension.Presentation G K I) (g : G) (m : ℕ),
  g ^ m = 1 → ∑ j ∈ Finset.range m, (P.R g ^ j) (P.eta g) = 0
@MarkedLatticeExtension.fixed_mark_gauge : ∀ {G K I : Type u_1} [inst : Group G] [inst_1 : AddCommGroup K]
  (P : MarkedLatticeExtension.Presentation G K I) (g : G) (i : I) (t : K),
  ((MarkedLatticeExtension.gauge P t).R g) ((MarkedLatticeExtension.gauge P t).mark i) -
        (MarkedLatticeExtension.gauge P t).mark i +
      (MarkedLatticeExtension.gauge P t).charge i • (MarkedLatticeExtension.gauge P t).eta g =
    (P.R g) (P.mark i) - P.mark i + P.charge i • P.eta g
@MarkedLatticeExtension.unit_mark_normalization : ∀ {G K L I : Type u_1} [inst : Group G] [inst_1 : AddCommGroup K]
  [inst_2 : AddCommGroup L] (E : MarkedLatticeExtension.MarkedExtension G K L I) (j : I) (eps : ℤ),
  eps = 1 ∨ eps = -1 →
    E.rightHom (E.mark j) = eps →
      ∀ (s : L) (hs : E.rightHom s = 1),
        ∃ (hstar : E.rightHom (eps • E.mark j) = 1),
          eps • E.mark j = s + E.inl (eps • (MarkedLatticeExtension.extract E s hs).mark j) ∧
            MarkedLatticeExtension.extract E (eps • E.mark j) hstar =
                MarkedLatticeExtension.gauge (MarkedLatticeExtension.extract E s hs)
                  (eps • (MarkedLatticeExtension.extract E s hs).mark j) ∧
              (MarkedLatticeExtension.extract E (eps • E.mark j) hstar).mark j = 0 ∧
                ∀ (g : G),
                  (E.A g) (E.mark j) = E.mark j → (MarkedLatticeExtension.extract E (eps • E.mark j) hstar).eta g = 0
@MarkedLatticeExtension.unit_mark_rigidity : ∀ {G K I : Type u_1} [inst : Group G] [inst_1 : AddCommGroup K]
  (P : MarkedLatticeExtension.Presentation G K I) (j : I),
  P.charge j = 1 ∨ P.charge j = -1 → ∀ (t : ↥(MarkedLatticeExtension.markedStabilizer P)), t = 0
@MarkedLatticeExtension.signed_character_unique : ∀ {G L : Type u_1} [inst : Group G] [inst_1 : AddCommGroup L]
  (A : G →* MarkedLatticeExtension.Aut L) (chi : L →+ ℤ),
  (∀ (g : G) (x : L), chi ((A g) x) = chi x) →
    (∀ (psi : L →+ ℤ), (∀ (g : G) (x : L), psi ((A g) x) = psi x) → ∃ (n : ℤ), psi = n • chi) →
      ∀ (v : L),
        chi v = 1 ∨ chi v = -1 →
          ∃! gamma : L →+ ℤ, Function.Surjective ⇑gamma ∧ (∀ (g : G) (x : L), gamma ((A g) x) = gamma x) ∧ gamma v = 1
MarkedLatticeExtension.character_counterexamples : (∃ (f : ℤ × ℤ →+ ℤ) (g : ℤ × ℤ →+ ℤ),
    f ≠ g ∧ f (1, 0) = 1 ∧ g (1, 0) = 1) ∧
  ¬∃ (s : ℤ × ℤ), 2 • s = (1, 2)
@MarkedLatticeExtension.primitive_invariant_characters : ∀ {G L : Type u_1} [inst : Group G] [inst_1 : AddCommGroup L]
  (A : G →* MarkedLatticeExtension.Aut L) (chi : L →+ ℤ),
  Function.Surjective ⇑chi →
    (∀ (psi : L →+ ℤ), (∀ (g : G) (x : L), psi ((A g) x) = psi x) → ∃ (n : ℤ), psi = n • chi) →
      ∀ (psi : L →+ ℤ), (∀ (g : G) (x : L), psi ((A g) x) = psi x) → (Function.Surjective ⇑psi ↔ psi = chi ∨ psi = -chi)
=== B05 (39)
@MarkedLatticeExtension.realCharacter : {K : Type u_1} →
  [inst : AddCommGroup K] →
    [Module.Free ℤ K] → [Module.Finite ℤ K] → (K →+ ℤ) → MarkedLatticeExtension.RealSpace K →ₗ[ℝ] ℝ
@MarkedLatticeExtension.deckCharge : {K : Type u_1} →
  [inst : AddCommGroup K] →
    [inst_1 : Module.Free ℤ K] →
      [inst_2 : Module.Finite ℤ K] →
        (D : MarkedLatticeExtension.FiniteAffineData K) →
          (gamma : K →+ ℤ) →
            (∀ (i : Fin 2) (k : K), gamma ((D.linear i) k) = gamma k) →
              MarkedLatticeExtension.Deck D →* Multiplicative ℝ
@MarkedLatticeExtension.peripheral_shift : ∀ {K : Type u_1} [inst : AddCommGroup K] [inst_1 : Module.Free ℤ K]
  [inst_2 : Module.Finite ℤ K] (D : MarkedLatticeExtension.FiniteAffineData K),
  (MarkedLatticeExtension.finiteLift D 0 * MarkedLatticeExtension.finiteLift D 1)⁻¹.shift =
    -(MarkedLatticeExtension.realAction D
          (MarkedLatticeExtension.cyclicGenerator D.order 0 * MarkedLatticeExtension.cyclicGenerator D.order 1)⁻¹)
        (MarkedLatticeExtension.affineShift D 0 +
          (MarkedLatticeExtension.realEquiv ↑(D.linear 0)) (MarkedLatticeExtension.affineShift D 1))
@MarkedLatticeExtension.deckCharge_values : ∀ {K : Type u_1} [inst : AddCommGroup K] [inst_1 : Module.Free ℤ K]
  [inst_2 : Module.Finite ℤ K] (D : MarkedLatticeExtension.FiniteAffineData K) (gamma : K →+ ℤ)
  (hinv : ∀ (i : Fin 2) (k : K), gamma ((D.linear i) k) = gamma k),
  (∀ (k : K),
      Multiplicative.toAdd
          ((MarkedLatticeExtension.deckCharge D gamma hinv)
            ((MarkedLatticeExtension.translation D) (Multiplicative.ofAdd k))) =
        ↑(gamma k)) ∧
    (∀ (i : Fin 2),
        Multiplicative.toAdd
            ((MarkedLatticeExtension.deckCharge D gamma hinv) (MarkedLatticeExtension.finiteLift D i)) =
          ↑(gamma (D.vector i)) / ↑(D.order i)) ∧
      Multiplicative.toAdd
            ((MarkedLatticeExtension.deckCharge D gamma hinv)
              (MarkedLatticeExtension.finiteLift D 0 * MarkedLatticeExtension.finiteLift D 1)⁻¹) =
          -↑(gamma (D.vector 0)) / ↑(D.order 0) - ↑(gamma (D.vector 1)) / ↑(D.order 1) ∧
        ∀ (i : Fin 2) (k : K), gamma ((MarkedLatticeExtension.norm (D.linear i) (D.order i)) k) = ↑(D.order i) * gamma k
@MarkedLatticeExtension.deckCharge_integral : ∀ {K : Type u_1} [inst : AddCommGroup K] [inst_1 : Module.Free ℤ K]
  [inst_2 : Module.Finite ℤ K] (D : MarkedLatticeExtension.FiniteAffineData K) (gamma : K →+ ℤ)
  (hinv : ∀ (i : Fin 2) (k : K), gamma ((D.linear i) k) = gamma k) (x : MarkedLatticeExtension.Deck D),
  ∃ (z : ℤ),
    ↑((D.order 0).lcm (D.order 1)) * Multiplicative.toAdd ((MarkedLatticeExtension.deckCharge D gamma hinv) x) = ↑z
@MarkedLatticeExtension.realCharacter_tmul : ∀ {K : Type u_1} [inst : AddCommGroup K] [inst_1 : Module.Free ℤ K]
  [inst_2 : Module.Finite ℤ K] (gamma : K →+ ℤ) (r : ℝ) (k : K),
  (MarkedLatticeExtension.realCharacter gamma) (r ⊗ₜ[ℤ] k) = r * ↑(gamma k)
@MarkedLatticeExtension.torusMap : {K L : Type u_1} →
  [inst : AddCommGroup K] →
    [inst_1 : AddCommGroup L] →
      [Module.Free ℤ K] →
        [Module.Finite ℤ K] →
          [Module.Free ℤ L] →
            [Module.Finite ℤ L] →
              (K →+ L) → MarkedLatticeExtension.LatticeTorus K →+ MarkedLatticeExtension.LatticeTorus L
@MarkedLatticeExtension.torusCharacter : {K : Type u_1} →
  [inst : AddCommGroup K] →
    [Module.Free ℤ K] → [Module.Finite ℤ K] → (K →+ ℤ) → MarkedLatticeExtension.LatticeTorus K →+ AddCircle 1
@MarkedLatticeExtension.torusMap_mk : ∀ {K L : Type u_1} [inst : AddCommGroup K] [inst_1 : AddCommGroup L]
  [inst_2 : Module.Free ℤ K] [inst_3 : Module.Finite ℤ K] [inst_4 : Module.Free ℤ L] [inst_5 : Module.Finite ℤ L]
  (f : K →+ L) (x : MarkedLatticeExtension.RealSpace K),
  (MarkedLatticeExtension.torusMap f) (MarkedLatticeExtension.torusMk x) =
    MarkedLatticeExtension.torusMk ((MarkedLatticeExtension.realMap f) x)
@MarkedLatticeExtension.torusCharacter_mk : ∀ {K : Type u_1} [inst : AddCommGroup K] [inst_1 : Module.Free ℤ K]
  [inst_2 : Module.Finite ℤ K] (gamma : K →+ ℤ) (x : MarkedLatticeExtension.RealSpace K),
  (MarkedLatticeExtension.torusCharacter gamma) (MarkedLatticeExtension.torusMk x) =
    ↑((MarkedLatticeExtension.realCharacter gamma) x)
@MarkedLatticeExtension.torusExactSequence : {G K L I : Type u_1} →
  [inst : Group G] →
    [inst_1 : AddCommGroup K] →
      [inst_2 : AddCommGroup L] →
        [Module.Free ℤ K] →
          [Module.Finite ℤ K] →
            [Module.Free ℤ L] →
              [Module.Finite ℤ L] →
                MarkedLatticeExtension.MarkedExtension G K L I →
                  AddGroupExtension (MarkedLatticeExtension.LatticeTorus K) (MarkedLatticeExtension.LatticeTorus L)
                    (AddCircle 1)
@MarkedLatticeExtension.torusProductHomeomorph : {G K L I : Type u_1} →
  [inst : Group G] →
    [inst_1 : AddCommGroup K] →
      [inst_2 : AddCommGroup L] →
        [Module.Free ℤ K] →
          [Module.Finite ℤ K] →
            [Module.Free ℤ L] →
              [Module.Finite ℤ L] →
                (E : MarkedLatticeExtension.MarkedExtension G K L I) →
                  (s : L) →
                    E.rightHom s = 1 →
                      MarkedLatticeExtension.LatticeTorus K × AddCircle 1 ≃ₜ MarkedLatticeExtension.LatticeTorus L
@MarkedLatticeExtension.torusProductHomeomorph_mk : ∀ {G K L I : Type u_1} [inst : Group G] [inst_1 : AddCommGroup K]
  [inst_2 : AddCommGroup L] [inst_3 : Module.Free ℤ K] [inst_4 : Module.Finite ℤ K] [inst_5 : Module.Free ℤ L]
  [inst_6 : Module.Finite ℤ L] (E : MarkedLatticeExtension.MarkedExtension G K L I) (s : L) (hs : E.rightHom s = 1)
  (y : MarkedLatticeExtension.RealSpace K) (r : ℝ),
  (MarkedLatticeExtension.torusProductHomeomorph E s hs) (MarkedLatticeExtension.torusMk y, ↑r) =
    MarkedLatticeExtension.torusMk
      ((MarkedLatticeExtension.realMap E.inl) y + r • MarkedLatticeExtension.latticeInclusion s)
@MarkedLatticeExtension.torusQuotientHomeomorph : {G K L I : Type u_1} →
  [inst : Group G] →
    [inst_1 : AddCommGroup K] →
      [inst_2 : AddCommGroup L] →
        [inst_3 : Module.Free ℤ K] →
          [inst_4 : Module.Finite ℤ K] →
            [inst_5 : Module.Free ℤ L] →
              [inst_6 : Module.Finite ℤ L] →
                (E : MarkedLatticeExtension.MarkedExtension G K L I) →
                  MarkedLatticeExtension.LatticeTorus L ⧸ (MarkedLatticeExtension.torusMap E.inl).range ≃ₜ AddCircle 1
@MarkedLatticeExtension.torus_topology : ∀ {K : Type u_1} [inst : AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K],
  CompactSpace (MarkedLatticeExtension.LatticeTorus K) ∧ T2Space (MarkedLatticeExtension.LatticeTorus K)
@MarkedLatticeExtension.torusCharacter_continuous : ∀ {K : Type u_1} [inst : AddCommGroup K] [inst_1 : Module.Free ℤ K]
  [inst_2 : Module.Finite ℤ K] (gamma : K →+ ℤ),
  Continuous ⇑(MarkedLatticeExtension.torusCharacter gamma) ∧
    IsClosed ↑(MarkedLatticeExtension.torusCharacter gamma).ker
@MarkedLatticeExtension.torusQuotientHomeomorph_mk : ∀ {G K L I : Type u_1} [inst : Group G] [inst_1 : AddCommGroup K]
  [inst_2 : AddCommGroup L] [inst_3 : Module.Free ℤ K] [inst_4 : Module.Finite ℤ K] [inst_5 : Module.Free ℤ L]
  [inst_6 : Module.Finite ℤ L] (E : MarkedLatticeExtension.MarkedExtension G K L I)
  (x : MarkedLatticeExtension.LatticeTorus L),
  (MarkedLatticeExtension.torusQuotientHomeomorph E) ↑x = (MarkedLatticeExtension.torusCharacter E.rightHom) x
@MarkedLatticeExtension.torus_splitting_shear : ∀ {G K L I : Type u_1} [inst : Group G] [inst_1 : AddCommGroup K]
  [inst_2 : AddCommGroup L] [inst_3 : Module.Free ℤ K] [inst_4 : Module.Finite ℤ K] [inst_5 : Module.Free ℤ L]
  [inst_6 : Module.Finite ℤ L] (E : MarkedLatticeExtension.MarkedExtension G K L I) (s : L) (hs : E.rightHom s = 1)
  (t : K) (hs' : E.rightHom (s + E.inl t) = 1) (y : MarkedLatticeExtension.RealSpace K) (r : ℝ),
  (MarkedLatticeExtension.torusProductHomeomorph E (s + E.inl t) hs')
      (MarkedLatticeExtension.torusMk (y - r • MarkedLatticeExtension.latticeInclusion t), ↑r) =
    (MarkedLatticeExtension.torusProductHomeomorph E s hs) (MarkedLatticeExtension.torusMk y, ↑r)
@MarkedLatticeExtension.affine_circle_action : ∀ {K : Type u_1} [inst : AddCommGroup K] [inst_1 : Module.Free ℤ K]
  [inst_2 : Module.Finite ℤ K] (D : MarkedLatticeExtension.FiniteAffineData K) (gamma : K →+ ℤ),
  (∀ (i : Fin 2) (k : K), gamma ((D.linear i) k) = gamma k) →
    ∀ (i : Fin 2) (x : MarkedLatticeExtension.LatticeTorus K),
      (MarkedLatticeExtension.torusCharacter gamma)
          (((MarkedLatticeExtension.affineTorusAction D) (MarkedLatticeExtension.cyclicGenerator D.order i)) x) =
        (MarkedLatticeExtension.torusCharacter gamma) x + ↑(↑(gamma (D.vector i)) / ↑(D.order i))
@MarkedLatticeExtension.torus_character_fibres : ∀ {K : Type u_1} [inst : AddCommGroup K] [inst_1 : Module.Free ℤ K]
  [inst_2 : Module.Finite ℤ K] (gamma : K →+ ℤ) (x y : MarkedLatticeExtension.LatticeTorus K),
  (MarkedLatticeExtension.torusCharacter gamma) x = (MarkedLatticeExtension.torusCharacter gamma) y ↔
    x - y ∈ (MarkedLatticeExtension.torusCharacter gamma).ker
@MarkedLatticeExtension.nonprimitive_kernel_components : ∀ {K : Type u_1} [inst : AddCommGroup K]
  [inst_1 : Module.Free ℤ K] [inst_2 : Module.Finite ℤ K] (gamma : K →+ ℤ),
  Function.Surjective ⇑gamma →
    ∀ (d : ℕ),
      0 < d →
        Nat.card (ConnectedComponents ↥(MarkedLatticeExtension.torusCharacter (↑d • gamma)).ker) = d ∧
          (ConnectedSpace ↥(MarkedLatticeExtension.torusCharacter (↑d • gamma)).ker ↔ d = 1)
@MarkedLatticeExtension.quotientSequence : {G K L I : Type u_1} →
  [inst : Group G] →
    [inst_1 : AddCommGroup K] →
      [inst_2 : AddCommGroup L] →
        (E : MarkedLatticeExtension.MarkedExtension G K L I) →
          (S : AddSubgroup K) → AddGroupExtension (K ⧸ S) (L ⧸ AddSubgroup.map E.inl S) ℤ
@MarkedLatticeExtension.quotientSplitEquiv : {G K L I : Type u_1} →
  [inst : Group G] →
    [inst_1 : AddCommGroup K] →
      [inst_2 : AddCommGroup L] →
        (E : MarkedLatticeExtension.MarkedExtension G K L I) →
          (S : AddSubgroup K) → (s : L) → E.rightHom s = 1 → (K ⧸ S) × ℤ ≃+ L ⧸ AddSubgroup.map E.inl S
@MarkedLatticeExtension.quotientSequence_formulas : ∀ {G K L I : Type u_1} [inst : Group G] [inst_1 : AddCommGroup K]
  [inst_2 : AddCommGroup L] (E : MarkedLatticeExtension.MarkedExtension G K L I) (S : AddSubgroup K) (s : L)
  (hs : E.rightHom s = 1),
  (∀ (x : L), (MarkedLatticeExtension.quotientSequence E S).rightHom ↑x = E.rightHom x) ∧
    (∀ (k : K), (MarkedLatticeExtension.quotientSequence E S).inl ↑k = ↑(E.inl k)) ∧
      ∀ (k : K) (n : ℤ), (MarkedLatticeExtension.quotientSplitEquiv E S s hs) (↑k, n) = ↑(E.inl k + n • s)
@MarkedLatticeExtension.quotientMarkedExtension : {G K L I : Type u_1} →
  [inst : Group G] →
    [inst_1 : AddCommGroup K] →
      [inst_2 : AddCommGroup L] →
        (E : MarkedLatticeExtension.MarkedExtension G K L I) →
          (S : AddSubgroup K) →
            (∀ (g : G), ∀ k ∈ S, (E.R g) k ∈ S) →
              MarkedLatticeExtension.MarkedExtension G (K ⧸ S) (L ⧸ AddSubgroup.map E.inl S) I
@MarkedLatticeExtension.quotient_gauge : ∀ {G K L I : Type u_1} [inst : Group G] [inst_1 : AddCommGroup K]
  [inst_2 : AddCommGroup L] (E : MarkedLatticeExtension.MarkedExtension G K L I) (S : AddSubgroup K) (s : L)
  (hs : E.rightHom s = 1) (t : K) (x : L),
  ↑(((MarkedLatticeExtension.splitEquiv E s hs).symm x).1 - E.rightHom x • t) =
    ↑((MarkedLatticeExtension.splitEquiv E s hs).symm x).1 - E.rightHom x • ↑t
@MarkedLatticeExtension.quotientModuleAction : {G K : Type u_1} →
  [inst : Group G] →
    [inst_1 : AddCommGroup K] →
      (A : G →* MarkedLatticeExtension.Aut K) →
        (S : Submodule ℤ K) → (∀ (g : G), ∀ k ∈ S, (A g) k ∈ S) → G →* MarkedLatticeExtension.Aut (K ⧸ S)
@MarkedLatticeExtension.quotientModuleAction_mk : ∀ {G K : Type u_1} [inst : Group G] [inst_1 : AddCommGroup K]
  (A : G →* MarkedLatticeExtension.Aut K) (S : Submodule ℤ K) (hS : ∀ (g : G), ∀ k ∈ S, (A g) k ∈ S) (g : G) (k : K),
  ((MarkedLatticeExtension.quotientModuleAction A S hS) g) (S.mkQ k) = S.mkQ ((A g) k)
@MarkedLatticeExtension.quotientMarkedExtension_formulas : ∀ {G K L I : Type u_1} [inst : Group G]
  [inst_1 : AddCommGroup K] [inst_2 : AddCommGroup L] (E : MarkedLatticeExtension.MarkedExtension G K L I)
  (S : AddSubgroup K) (hS : ∀ (g : G), ∀ k ∈ S, (E.R g) k ∈ S),
  (MarkedLatticeExtension.quotientMarkedExtension E S hS).toAddGroupExtension =
      MarkedLatticeExtension.quotientSequence E S ∧
    (∀ (i : I), (MarkedLatticeExtension.quotientMarkedExtension E S hS).mark i = ↑(E.mark i)) ∧
      (∀ (g : G) (x : L), ((MarkedLatticeExtension.quotientMarkedExtension E S hS).A g) ↑x = ↑((E.A g) x)) ∧
        ∀ (g : G) (k : K), ((MarkedLatticeExtension.quotientMarkedExtension E S hS).R g) ↑k = ↑((E.R g) k)
@MarkedLatticeExtension.characterKernelTranslations : {K : Type u_1} →
  [inst : AddCommGroup K] →
    [inst_1 : Module.Free ℤ K] →
      [inst_2 : Module.Finite ℤ K] →
        (D : MarkedLatticeExtension.FiniteAffineData K) → (K →+ ℤ) → Subgroup (MarkedLatticeExtension.Deck D)
@MarkedLatticeExtension.characterKernelTranslations_normal : ∀ {K : Type u_1} [inst : AddCommGroup K]
  [inst_1 : Module.Free ℤ K] [inst_2 : Module.Finite ℤ K] (D : MarkedLatticeExtension.FiniteAffineData K)
  (gamma : K →+ ℤ),
  (∀ (i : Fin 2) (k : K), gamma ((D.linear i) k) = gamma k) →
    (MarkedLatticeExtension.characterKernelTranslations D gamma).Normal
@MarkedLatticeExtension.CentralQuotient : {K : Type u_1} →
  [inst : AddCommGroup K] →
    [Module.Free ℤ K] →
      [Module.Finite ℤ K] →
        (D : MarkedLatticeExtension.FiniteAffineData K) →
          (gamma : K →+ ℤ) → (∀ (i : Fin 2) (k : K), gamma ((D.linear i) k) = gamma k) → Type u_1
@MarkedLatticeExtension.instGroupCentralQuotient : {K : Type u_1} →
  [inst : AddCommGroup K] →
    [inst_1 : Module.Free ℤ K] →
      [inst_2 : Module.Finite ℤ K] →
        (D : MarkedLatticeExtension.FiniteAffineData K) →
          (gamma : K →+ ℤ) →
            (hinv : ∀ (i : Fin 2) (k : K), gamma ((D.linear i) k) = gamma k) →
              Group (MarkedLatticeExtension.CentralQuotient D gamma hinv)
@MarkedLatticeExtension.centralDeckExtension : {K : Type u_1} →
  [inst : AddCommGroup K] →
    [inst_1 : Module.Free ℤ K] →
      [inst_2 : Module.Finite ℤ K] →
        (D : MarkedLatticeExtension.FiniteAffineData K) →
          (gamma : K →+ ℤ) →
            Function.Surjective ⇑gamma →
              (hinv : ∀ (i : Fin 2) (k : K), gamma ((D.linear i) k) = gamma k) →
                GroupExtension (Multiplicative ℤ) (MarkedLatticeExtension.CentralQuotient D gamma hinv)
                  (MarkedLatticeExtension.CyclicFreeProduct D.order)
MarkedLatticeExtension.centralRelators : (Fin 2 → ℕ) → (Fin 2 → ℤ) → Set (FreeGroup (Option (Fin 2)))
@MarkedLatticeExtension.centralPresentation : {K : Type u_1} →
  [inst : AddCommGroup K] →
    [inst_1 : Module.Free ℤ K] →
      [inst_2 : Module.Finite ℤ K] →
        (D : MarkedLatticeExtension.FiniteAffineData K) →
          (gamma : K →+ ℤ) →
            Function.Surjective ⇑gamma →
              (hinv : ∀ (i : Fin 2) (k : K), gamma ((D.linear i) k) = gamma k) →
                PresentedGroup (MarkedLatticeExtension.centralRelators D.order fun (i : Fin 2) => gamma (D.vector i)) ≃*
                  MarkedLatticeExtension.CentralQuotient D gamma hinv
@MarkedLatticeExtension.centralDeck_central : ∀ {K : Type u_1} [inst : AddCommGroup K] [inst_1 : Module.Free ℤ K]
  [inst_2 : Module.Finite ℤ K] (D : MarkedLatticeExtension.FiniteAffineData K) (gamma : K →+ ℤ)
  (hgamma : Function.Surjective ⇑gamma) (hinv : ∀ (i : Fin 2) (k : K), gamma ((D.linear i) k) = gamma k),
  (MarkedLatticeExtension.centralDeckExtension D gamma hgamma hinv).inl.range ≤
    Subgroup.center (MarkedLatticeExtension.CentralQuotient D gamma hinv)
@MarkedLatticeExtension.centralPresentation_generators : ∀ {K : Type u_1} [inst : AddCommGroup K]
  [inst_1 : Module.Free ℤ K] [inst_2 : Module.Finite ℤ K] (D : MarkedLatticeExtension.FiniteAffineData K)
  (gamma : K →+ ℤ) (hgamma : Function.Surjective ⇑gamma)
  (hinv : ∀ (i : Fin 2) (k : K), gamma ((D.linear i) k) = gamma k) (s : K),
  gamma s = 1 →
    (MarkedLatticeExtension.centralPresentation D gamma hgamma hinv) (PresentedGroup.of none) =
        ↑((MarkedLatticeExtension.translation D) (Multiplicative.ofAdd s)) ∧
      (∀ (i : Fin 2),
          (MarkedLatticeExtension.centralPresentation D gamma hgamma hinv) (PresentedGroup.of (some i)) =
            ↑(MarkedLatticeExtension.finiteLift D i)) ∧
        (∀ (k : K),
            (MarkedLatticeExtension.centralDeckExtension D gamma hgamma hinv).inl (Multiplicative.ofAdd (gamma k)) =
              ↑((MarkedLatticeExtension.translation D) (Multiplicative.ofAdd k))) ∧
          ∀ (x : MarkedLatticeExtension.Deck D),
            (MarkedLatticeExtension.centralDeckExtension D gamma hgamma hinv).rightHom ↑x = x.base
@MarkedLatticeExtension.characterKernelTranslations_mem : ∀ {K : Type u_1} [inst : AddCommGroup K]
  [inst_1 : Module.Free ℤ K] [inst_2 : Module.Finite ℤ K] (D : MarkedLatticeExtension.FiniteAffineData K)
  (gamma : K →+ ℤ) (x : MarkedLatticeExtension.Deck D),
  x ∈ MarkedLatticeExtension.characterKernelTranslations D gamma ↔
    ∃ (k : K), gamma k = 0 ∧ x = (MarkedLatticeExtension.translation D) (Multiplicative.ofAdd k)
=== B06 (36)
@MarkedLatticeExtension.squareZeroDesc : {R : Type u_2} →
  [inst : CommRing R] →
    {M : Type u_1} →
      [inst_1 : AddCommGroup M] →
        [inst_2 : Module R M] → (D : Module.End R M) → D * D = 0 → M ⧸ LinearMap.range D →ₗ[R] ↥(LinearMap.range D)
@MarkedLatticeExtension.squareZeroKernelInclusion : {R : Type u_2} →
  [inst : CommRing R] →
    {M : Type u_1} →
      [inst_1 : AddCommGroup M] →
        [inst_2 : Module R M] →
          (D : Module.End R M) →
            ↥(LinearMap.ker D) ⧸ Submodule.comap (LinearMap.ker D).subtype (LinearMap.range D) →ₗ[R]
              M ⧸ LinearMap.range D
@MarkedLatticeExtension.squareZeroDesc_mk : ∀ {R : Type u_2} [inst : CommRing R] {M : Type u_1}
  [inst_1 : AddCommGroup M] [inst_2 : Module R M] (D : Module.End R M) (hD : D * D = 0) (x : M),
  ↑((MarkedLatticeExtension.squareZeroDesc D hD) ((LinearMap.range D).mkQ x)) = D x
@MarkedLatticeExtension.squareZero_exact : ∀ {R : Type u_2} [inst : CommRing R] {M : Type u_1} [inst_1 : AddCommGroup M]
  [inst_2 : Module R M] (D : Module.End R M) (hD : D * D = 0),
  LinearMap.range D ≤ LinearMap.ker D ∧
    Function.Injective ⇑(MarkedLatticeExtension.squareZeroKernelInclusion D) ∧
      (MarkedLatticeExtension.squareZeroKernelInclusion D).range = (MarkedLatticeExtension.squareZeroDesc D hD).ker ∧
        Function.Surjective ⇑(MarkedLatticeExtension.squareZeroDesc D hD) ∧
          (Function.Bijective ⇑(MarkedLatticeExtension.squareZeroDesc D hD) ↔ LinearMap.ker D = LinearMap.range D)
@MarkedLatticeExtension.squareZeroEquiv : {R : Type u_2} →
  [inst : CommRing R] →
    {M : Type u_1} →
      [inst_1 : AddCommGroup M] →
        [inst_2 : Module R M] →
          (D : Module.End R M) →
            D * D = 0 → LinearMap.ker D = LinearMap.range D → (M ⧸ LinearMap.range D) ≃ₗ[R] ↥(LinearMap.range D)
@MarkedLatticeExtension.squareZeroEquiv_toLinearMap : ∀ {R : Type u_2} [inst : CommRing R] {M : Type u_1}
  [inst_1 : AddCommGroup M] [inst_2 : Module R M] (D : Module.End R M) (hD : D * D = 0)
  (hexact : LinearMap.ker D = LinearMap.range D),
  ↑(MarkedLatticeExtension.squareZeroEquiv D hD hexact) = MarkedLatticeExtension.squareZeroDesc D hD
@MarkedLatticeExtension.squareZeroKernelInclusion_mk : ∀ {R : Type u_2} [inst : CommRing R] {M : Type u_1}
  [inst_1 : AddCommGroup M] [inst_2 : Module R M] (D : Module.End R M) (x : ↥(LinearMap.ker D)),
  (MarkedLatticeExtension.squareZeroKernelInclusion D)
      ((Submodule.comap (LinearMap.ker D).subtype (LinearMap.range D)).mkQ x) =
    (LinearMap.range D).mkQ ↑x
@MarkedLatticeExtension.squareZeroImageMap : {R : Type u_2} →
  [inst : CommRing R] →
    {M M' : Type u_1} →
      [inst_1 : AddCommGroup M] →
        [inst_2 : AddCommGroup M'] →
          [inst_3 : Module R M] →
            [inst_4 : Module R M'] →
              (D : Module.End R M) →
                (D' : Module.End R M') →
                  (F : M →ₗ[R] M') → F ∘ₗ D = D' ∘ₗ F → ↥(LinearMap.range D) →ₗ[R] ↥(LinearMap.range D')
@MarkedLatticeExtension.squareZeroQuotientMap : {R : Type u_2} →
  [inst : CommRing R] →
    {M M' : Type u_1} →
      [inst_1 : AddCommGroup M] →
        [inst_2 : AddCommGroup M'] →
          [inst_3 : Module R M] →
            [inst_4 : Module R M'] →
              (D : Module.End R M) →
                (D' : Module.End R M') →
                  (F : M →ₗ[R] M') → F ∘ₗ D = D' ∘ₗ F → M ⧸ LinearMap.range D →ₗ[R] M' ⧸ LinearMap.range D'
@MarkedLatticeExtension.squareZero_naturality : ∀ {R : Type u_2} [inst : CommRing R] {M M' : Type u_1}
  [inst_1 : AddCommGroup M] [inst_2 : AddCommGroup M'] [inst_3 : Module R M] [inst_4 : Module R M'] (D : Module.End R M)
  (D' : Module.End R M') (hD : D * D = 0) (hD' : D' * D' = 0) (F : M →ₗ[R] M') (hF : F ∘ₗ D = D' ∘ₗ F),
  MarkedLatticeExtension.squareZeroImageMap D D' F hF ∘ₗ MarkedLatticeExtension.squareZeroDesc D hD =
      MarkedLatticeExtension.squareZeroDesc D' hD' ∘ₗ MarkedLatticeExtension.squareZeroQuotientMap D D' F hF ∧
    (∀ (x : M),
        (MarkedLatticeExtension.squareZeroQuotientMap D D' F hF) ((LinearMap.range D).mkQ x) =
          (LinearMap.range D').mkQ (F x)) ∧
      ∀ (x : ↥(LinearMap.range D)), ↑((MarkedLatticeExtension.squareZeroImageMap D D' F hF) x) = F ↑x
@MarkedLatticeExtension.squareZero_factorization : ∀ {R : Type u_2} [inst : CommRing R] {M : Type u_1}
  [inst_1 : AddCommGroup M] [inst_2 : Module R M] (D : Module.End R M) (hD : D * D = 0),
  1 + D - 1 = (LinearMap.range D).subtype ∘ₗ MarkedLatticeExtension.squareZeroDesc D hD ∘ₗ (LinearMap.range D).mkQ ∧
    1 - (1 + D) =
        -(LinearMap.range D).subtype ∘ₗ MarkedLatticeExtension.squareZeroDesc D hD ∘ₗ (LinearMap.range D).mkQ ∧
      LinearMap.dualMap (1 - D) - 1 = -LinearMap.dualMap D ∧ -LinearMap.dualMap D * -LinearMap.dualMap D = 0
@MarkedLatticeExtension.squareZeroKernelMap : {R : Type u_2} →
  [inst : CommRing R] →
    {M M' : Type u_1} →
      [inst_1 : AddCommGroup M] →
        [inst_2 : AddCommGroup M'] →
          [inst_3 : Module R M] →
            [inst_4 : Module R M'] →
              (D : Module.End R M) →
                (D' : Module.End R M') →
                  (F : M →ₗ[R] M') → F ∘ₗ D = D' ∘ₗ F → ↥(LinearMap.ker D) →ₗ[R] ↥(LinearMap.ker D')
@MarkedLatticeExtension.squareZeroKernelMap_apply : ∀ {R : Type u_2} [inst : CommRing R] {M M' : Type u_1}
  [inst_1 : AddCommGroup M] [inst_2 : AddCommGroup M'] [inst_3 : Module R M] [inst_4 : Module R M'] (D : Module.End R M)
  (D' : Module.End R M') (F : M →ₗ[R] M') (hF : F ∘ₗ D = D' ∘ₗ F) (x : ↥(LinearMap.ker D)),
  ↑((MarkedLatticeExtension.squareZeroKernelMap D D' F hF) x) = F ↑x
@MarkedLatticeExtension.squareZero_maps_comp : ∀ {R : Type u_2} [inst : CommRing R] {M M' : Type u_1}
  [inst_1 : AddCommGroup M] [inst_2 : AddCommGroup M'] [inst_3 : Module R M] [inst_4 : Module R M'] {M'' : Type u_1}
  [inst_5 : AddCommGroup M''] [inst_6 : Module R M''] (D : Module.End R M) (D' : Module.End R M')
  (D'' : Module.End R M'') (F : M →ₗ[R] M') (F' : M' →ₗ[R] M'') (hF : F ∘ₗ D = D' ∘ₗ F) (hF' : F' ∘ₗ D' = D'' ∘ₗ F')
  (hFF : (F' ∘ₗ F) ∘ₗ D = D'' ∘ₗ F' ∘ₗ F),
  MarkedLatticeExtension.squareZeroImageMap D D'' (F' ∘ₗ F) hFF =
      MarkedLatticeExtension.squareZeroImageMap D' D'' F' hF' ∘ₗ MarkedLatticeExtension.squareZeroImageMap D D' F hF ∧
    MarkedLatticeExtension.squareZeroQuotientMap D D'' (F' ∘ₗ F) hFF =
        MarkedLatticeExtension.squareZeroQuotientMap D' D'' F' hF' ∘ₗ
          MarkedLatticeExtension.squareZeroQuotientMap D D' F hF ∧
      MarkedLatticeExtension.squareZeroKernelMap D D'' (F' ∘ₗ F) hFF =
        MarkedLatticeExtension.squareZeroKernelMap D' D'' F' hF' ∘ₗ MarkedLatticeExtension.squareZeroKernelMap D D' F hF
@MarkedLatticeExtension.squareZeroKernelQuotientMap : {R : Type u_2} →
  [inst : CommRing R] →
    {M M' : Type u_1} →
      [inst_1 : AddCommGroup M] →
        [inst_2 : AddCommGroup M'] →
          [inst_3 : Module R M] →
            [inst_4 : Module R M'] →
              (D : Module.End R M) →
                (D' : Module.End R M') →
                  (F : M →ₗ[R] M') →
                    F ∘ₗ D = D' ∘ₗ F →
                      ↥(LinearMap.ker D) ⧸ Submodule.comap (LinearMap.ker D).subtype (LinearMap.range D) →ₗ[R]
                        ↥(LinearMap.ker D') ⧸ Submodule.comap (LinearMap.ker D').subtype (LinearMap.range D')
@MarkedLatticeExtension.squareZeroKernelQuotientMap_mk : ∀ {R : Type u_2} [inst : CommRing R] {M M' : Type u_1}
  [inst_1 : AddCommGroup M] [inst_2 : AddCommGroup M'] [inst_3 : Module R M] [inst_4 : Module R M'] (D : Module.End R M)
  (D' : Module.End R M') (F : M →ₗ[R] M') (hF : F ∘ₗ D = D' ∘ₗ F) (x : ↥(LinearMap.ker D)),
  (MarkedLatticeExtension.squareZeroKernelQuotientMap D D' F hF)
      ((Submodule.comap (LinearMap.ker D).subtype (LinearMap.range D)).mkQ x) =
    (Submodule.comap (LinearMap.ker D').subtype (LinearMap.range D')).mkQ
      ((MarkedLatticeExtension.squareZeroKernelMap D D' F hF) x)
@MarkedLatticeExtension.squareZeroKernelInclusion_naturality : ∀ {R : Type u_2} [inst : CommRing R] {M M' : Type u_1}
  [inst_1 : AddCommGroup M] [inst_2 : AddCommGroup M'] [inst_3 : Module R M] [inst_4 : Module R M'] (D : Module.End R M)
  (D' : Module.End R M') (F : M →ₗ[R] M') (hF : F ∘ₗ D = D' ∘ₗ F),
  MarkedLatticeExtension.squareZeroQuotientMap D D' F hF ∘ₗ MarkedLatticeExtension.squareZeroKernelInclusion D =
    MarkedLatticeExtension.squareZeroKernelInclusion D' ∘ₗ MarkedLatticeExtension.squareZeroKernelQuotientMap D D' F hF
@MarkedLatticeExtension.squareZeroKernelQuotientMap_id : ∀ {R : Type u_2} [inst : CommRing R] {M : Type u_1}
  [inst_1 : AddCommGroup M] [inst_2 : Module R M] (D : Module.End R M),
  MarkedLatticeExtension.squareZeroKernelQuotientMap D D LinearMap.id ⋯ = LinearMap.id
@MarkedLatticeExtension.squareZeroKernelQuotientMap_comp : ∀ {R : Type u_2} [inst : CommRing R] {M M' : Type u_1}
  [inst_1 : AddCommGroup M] [inst_2 : AddCommGroup M'] [inst_3 : Module R M] [inst_4 : Module R M'] {M'' : Type u_1}
  [inst_5 : AddCommGroup M''] [inst_6 : Module R M''] (D : Module.End R M) (D' : Module.End R M')
  (D'' : Module.End R M'') (F : M →ₗ[R] M') (F' : M' →ₗ[R] M'') (hF : F ∘ₗ D = D' ∘ₗ F) (hF' : F' ∘ₗ D' = D'' ∘ₗ F')
  (hFF : (F' ∘ₗ F) ∘ₗ D = D'' ∘ₗ F' ∘ₗ F),
  MarkedLatticeExtension.squareZeroKernelQuotientMap D D'' (F' ∘ₗ F) hFF =
    MarkedLatticeExtension.squareZeroKernelQuotientMap D' D'' F' hF' ∘ₗ
      MarkedLatticeExtension.squareZeroKernelQuotientMap D D' F hF
@MarkedLatticeExtension.squareZero_maps_id : ∀ {R : Type u_2} [inst : CommRing R] {M : Type u_1}
  [inst_1 : AddCommGroup M] [inst_2 : Module R M] (D : Module.End R M),
  MarkedLatticeExtension.squareZeroImageMap D D LinearMap.id ⋯ = LinearMap.id ∧
    MarkedLatticeExtension.squareZeroQuotientMap D D LinearMap.id ⋯ = LinearMap.id ∧
      MarkedLatticeExtension.squareZeroKernelMap D D LinearMap.id ⋯ = LinearMap.id
@MarkedLatticeExtension.squareZeroImageEquiv : {R : Type u_2} →
  [inst : CommRing R] →
    {M M' : Type u_1} →
      [inst_1 : AddCommGroup M] →
        [inst_2 : AddCommGroup M'] →
          [inst_3 : Module R M] →
            [inst_4 : Module R M'] →
              (D : Module.End R M) →
                (D' : Module.End R M') →
                  (F : M ≃ₗ[R] M') → ↑F ∘ₗ D = D' ∘ₗ ↑F → ↥(LinearMap.range D) ≃ₗ[R] ↥(LinearMap.range D')
@MarkedLatticeExtension.squareZeroQuotientEquiv : {R : Type u_2} →
  [inst : CommRing R] →
    {M M' : Type u_1} →
      [inst_1 : AddCommGroup M] →
        [inst_2 : AddCommGroup M'] →
          [inst_3 : Module R M] →
            [inst_4 : Module R M'] →
              (D : Module.End R M) →
                (D' : Module.End R M') →
                  (F : M ≃ₗ[R] M') → ↑F ∘ₗ D = D' ∘ₗ ↑F → (M ⧸ LinearMap.range D) ≃ₗ[R] M' ⧸ LinearMap.range D'
@MarkedLatticeExtension.squareZeroKernelEquiv : {R : Type u_2} →
  [inst : CommRing R] →
    {M M' : Type u_1} →
      [inst_1 : AddCommGroup M] →
        [inst_2 : AddCommGroup M'] →
          [inst_3 : Module R M] →
            [inst_4 : Module R M'] →
              (D : Module.End R M) →
                (D' : Module.End R M') →
                  (F : M ≃ₗ[R] M') → ↑F ∘ₗ D = D' ∘ₗ ↑F → ↥(LinearMap.ker D) ≃ₗ[R] ↥(LinearMap.ker D')
@MarkedLatticeExtension.squareZeroKernelQuotientEquiv : {R : Type u_2} →
  [inst : CommRing R] →
    {M M' : Type u_1} →
      [inst_1 : AddCommGroup M] →
        [inst_2 : AddCommGroup M'] →
          [inst_3 : Module R M] →
            [inst_4 : Module R M'] →
              (D : Module.End R M) →
                (D' : Module.End R M') →
                  (F : M ≃ₗ[R] M') →
                    ↑F ∘ₗ D = D' ∘ₗ ↑F →
                      (↥(LinearMap.ker D) ⧸ Submodule.comap (LinearMap.ker D).subtype (LinearMap.range D)) ≃ₗ[R]
                        ↥(LinearMap.ker D') ⧸ Submodule.comap (LinearMap.ker D').subtype (LinearMap.range D')
@MarkedLatticeExtension.squareZero_equivs_toLinearMap : ∀ {R : Type u_2} [inst : CommRing R] {M M' : Type u_1}
  [inst_1 : AddCommGroup M] [inst_2 : AddCommGroup M'] [inst_3 : Module R M] [inst_4 : Module R M'] (D : Module.End R M)
  (D' : Module.End R M') (F : M ≃ₗ[R] M') (hF : ↑F ∘ₗ D = D' ∘ₗ ↑F),
  ↑(MarkedLatticeExtension.squareZeroImageEquiv D D' F hF) = MarkedLatticeExtension.squareZeroImageMap D D' (↑F) hF ∧
    ↑(MarkedLatticeExtension.squareZeroQuotientEquiv D D' F hF) =
        MarkedLatticeExtension.squareZeroQuotientMap D D' (↑F) hF ∧
      ↑(MarkedLatticeExtension.squareZeroKernelEquiv D D' F hF) =
          MarkedLatticeExtension.squareZeroKernelMap D D' (↑F) hF ∧
        ↑(MarkedLatticeExtension.squareZeroKernelQuotientEquiv D D' F hF) =
          MarkedLatticeExtension.squareZeroKernelQuotientMap D D' (↑F) hF
@MarkedLatticeExtension.squareZero_integral_criterion : ∀ {K : Type u_1} [inst : AddCommGroup K] [Module.Free ℤ K]
  [Module.Finite ℤ K] (D : Module.End ℤ K),
  D * D = 0 →
    (LinearMap.ker D).toAddSubgroup.NSMulSaturated ∧
      (LinearMap.ker D = LinearMap.range D ↔
          (LinearMap.range D).toAddSubgroup.NSMulSaturated ∧
            Module.finrank ℤ K = 2 * Module.finrank ℤ ↥(LinearMap.range D)) ∧
        (LinearMap.ker D = LinearMap.range D →
          Module.Free ℤ (K ⧸ LinearMap.range D) ∧ Module.Finite ℤ (K ⧸ LinearMap.range D))
@MarkedLatticeExtension.squareZeroBlockEquiv : {K : Type u_1} →
  [inst : AddCommGroup K] →
    (D : Module.End ℤ K) →
      {r : ℕ} →
        (bq : Module.Basis (Fin r) ℤ (K ⧸ LinearMap.range D)) →
          Module.Basis (Fin r) ℤ ↥(LinearMap.range D) →
            (lifts : Fin r → K) →
              (∀ (i : Fin r), (LinearMap.range D).mkQ (lifts i) = bq i) → ((Fin r → ℤ) × (Fin r → ℤ)) ≃ₗ[ℤ] K
@MarkedLatticeExtension.squareZero_block : ∀ {K : Type u_1} [inst : AddCommGroup K] (D : Module.End ℤ K)
  (hD : D * D = 0),
  LinearMap.ker D = LinearMap.range D →
    ∀ {r : ℕ} (bq : Module.Basis (Fin r) ℤ (K ⧸ LinearMap.range D)) (bl : Module.Basis (Fin r) ℤ ↥(LinearMap.range D))
      (lifts : Fin r → K) (hlifts : ∀ (i : Fin r), (LinearMap.range D).mkQ (lifts i) = bq i),
      have B := (LinearMap.toMatrix bq bl) (MarkedLatticeExtension.squareZeroDesc D hD);
      have e := MarkedLatticeExtension.squareZeroBlockEquiv D bq bl lifts hlifts;
      IsUnit B.det ∧
        (∀ (x y : Fin r → ℤ), e.symm (D (e (x, y))) = (0, B.mulVec x)) ∧
          ∀ (x y : Fin r → ℤ), e.symm ((1 + D) (e (x, y))) = (x, B.mulVec x + y)
MarkedLatticeExtension.doubledSquareZero : Module.End ℤ (ℤ × ℤ)
MarkedLatticeExtension.doubledSquareZero_counterexample : MarkedLatticeExtension.doubledSquareZero *
      MarkedLatticeExtension.doubledSquareZero =
    0 ∧
  Module.finrank ℤ ↥(LinearMap.range MarkedLatticeExtension.doubledSquareZero) = 1 ∧
    ¬(LinearMap.range MarkedLatticeExtension.doubledSquareZero).toAddSubgroup.NSMulSaturated ∧
      Nonempty
        (↥(LinearMap.ker MarkedLatticeExtension.doubledSquareZero) ⧸
            Submodule.comap (LinearMap.ker MarkedLatticeExtension.doubledSquareZero).subtype
              (LinearMap.range MarkedLatticeExtension.doubledSquareZero) ≃+
          ZMod 2)
@MarkedLatticeExtension.squareZeroBlockEquiv_apply : ∀ {K : Type u_1} [inst : AddCommGroup K] (D : Module.End ℤ K)
  {r : ℕ} (bq : Module.Basis (Fin r) ℤ (K ⧸ LinearMap.range D)) (bl : Module.Basis (Fin r) ℤ ↥(LinearMap.range D))
  (lifts : Fin r → K) (hlifts : ∀ (i : Fin r), (LinearMap.range D).mkQ (lifts i) = bq i) (x y : Fin r → ℤ),
  (MarkedLatticeExtension.squareZeroBlockEquiv D bq bl lifts hlifts) (x, y) =
    ∑ i : Fin r, x i • lifts i + ∑ i : Fin r, y i • ↑(bl i)
@MarkedLatticeExtension.squareZeroCharacter : {K : Type u_1} →
  [inst : AddCommGroup K] → (D : Module.End ℤ K) → (gamma : K →ₗ[ℤ] ℤ) → gamma ∘ₗ D = 0 → K ⧸ LinearMap.range D →ₗ[ℤ] ℤ
@MarkedLatticeExtension.squareZeroCharacterInclusion : {K : Type u_1} →
  [inst : AddCommGroup K] →
    (D : Module.End ℤ K) →
      (gamma : K →ₗ[ℤ] ℤ) →
        ↥gamma.ker ⧸ Submodule.comap gamma.ker.subtype (LinearMap.range D) →ₗ[ℤ] K ⧸ LinearMap.range D
@MarkedLatticeExtension.squareZero_character_exact : ∀ {K : Type u_1} [inst : AddCommGroup K] (D : Module.End ℤ K)
  (gamma : K →ₗ[ℤ] ℤ),
  Function.Surjective ⇑gamma →
    ∀ (h : gamma ∘ₗ D = 0),
      LinearMap.range D ≤ gamma.ker ∧
        Function.Injective ⇑(MarkedLatticeExtension.squareZeroCharacterInclusion D gamma) ∧
          (MarkedLatticeExtension.squareZeroCharacterInclusion D gamma).range =
              (MarkedLatticeExtension.squareZeroCharacter D gamma h).ker ∧
            Function.Surjective ⇑(MarkedLatticeExtension.squareZeroCharacter D gamma h) ∧
              ∀ (x : K), (MarkedLatticeExtension.squareZeroCharacter D gamma h) ((LinearMap.range D).mkQ x) = gamma x
@MarkedLatticeExtension.squareZeroCharacterInclusion_mk : ∀ {K : Type u_1} [inst : AddCommGroup K] (D : Module.End ℤ K)
  (gamma : K →ₗ[ℤ] ℤ) (x : ↥gamma.ker),
  (MarkedLatticeExtension.squareZeroCharacterInclusion D gamma)
      ((Submodule.comap gamma.ker.subtype (LinearMap.range D)).mkQ x) =
    (LinearMap.range D).mkQ ↑x
@MarkedLatticeExtension.squareZero_character_equivariant : ∀ {G K : Type u_1} [inst : Group G] [inst_1 : AddCommGroup K]
  (D : Module.End ℤ K) (gamma : K →ₗ[ℤ] ℤ) (h : gamma ∘ₗ D = 0) (A : G →* MarkedLatticeExtension.Aut K),
  (∀ (g : G) (k : K), gamma ((A g) k) = gamma k) →
    ∀ (hstable : ∀ (g : G), ∀ k ∈ LinearMap.range D, (A g) k ∈ LinearMap.range D) (g : G) (x : K ⧸ LinearMap.range D),
      (MarkedLatticeExtension.squareZeroCharacter D gamma h)
          (((MarkedLatticeExtension.quotientModuleAction A (LinearMap.range D) hstable) g) x) =
        (MarkedLatticeExtension.squareZeroCharacter D gamma h) x
=== B09 (108)
MappingTorus.LatticeModel.Data : (E : Type u_1) → [inst : NormedAddCommGroup E] → [NormedSpace ℝ E] → Type u_1
@MappingTorus.LatticeModel.Data.image : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → (D : MappingTorus.LatticeModel.Data E) → Submodule ℤ ↥D.lattice
@MappingTorus.LatticeModel.Data.Coinvariants : {E : Type u_1} →
  [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → MappingTorus.LatticeModel.Data E → Type u_1
@MappingTorus.LatticeModel.Data.Fibre : {E : Type u_1} →
  [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → MappingTorus.LatticeModel.Data E → Type u_1
@MappingTorus.LatticeModel.Data.fibreMonodromy : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → (D : MappingTorus.LatticeModel.Data E) → D.Fibre ≃ₜ+ D.Fibre
@MappingTorus.LatticeModel.Data.fibreMonodromy_mk : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (x : E),
  D.fibreMonodromy (D.lattice.mkQ x) = D.lattice.mkQ (D.monodromy x)
@MappingTorus.LatticeModel.Data.affine : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → (D : MappingTorus.LatticeModel.Data E) → E → D.Fibre ≃ₜ D.Fibre
@MappingTorus.LatticeModel.Data.affine_apply : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (D : MappingTorus.LatticeModel.Data E) (c : E) (x : D.Fibre), (D.affine c) x = D.fibreMonodromy x + D.lattice.mkQ c
@MappingTorus.LatticeModel.Data.affine_symm_apply : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (c : E) (x : D.Fibre),
  (D.affine c).symm x = D.fibreMonodromy.symm (x - D.lattice.mkQ c)
@MappingTorus.LatticeModel.Data.positiveSetoid : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → (D : MappingTorus.LatticeModel.Data E) → E → Setoid (D.Fibre × ℝ)
@MappingTorus.LatticeModel.Data.Total : {E : Type u_1} →
  [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → MappingTorus.LatticeModel.Data E → E → Type u_1
@MappingTorus.LatticeModel.Data.point : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → (D : MappingTorus.LatticeModel.Data E) → (c : E) → D.Fibre → ℝ → D.Total c
@MappingTorus.LatticeModel.Data.mk_positive : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (D : MappingTorus.LatticeModel.Data E) (c : E) (x : D.Fibre) (s : ℝ),
  D.point c ((D.affine c) x) (s + 1) = D.point c x s
@MappingTorus.LatticeModel.Data.sectionGroup : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → (D : MappingTorus.LatticeModel.Data E) → AddSubgroup C(ℝ, D.Fibre)
@MappingTorus.LatticeModel.Data.Section : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → (D : MappingTorus.LatticeModel.Data E) → AddSubgroup C(ℝ, D.Fibre)
@MappingTorus.LatticeModel.Data.Isotopic : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → (D : MappingTorus.LatticeModel.Data E) → ↥D.Section → ↥D.Section → Prop
@MappingTorus.LatticeModel.Data.sectionGroup_carrier : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E),
  ↑D.sectionGroup = {f : C(ℝ, D.Fibre) | ∀ (s : ℝ), f (s + 1) = D.fibreMonodromy (f s)}
@MappingTorus.LatticeModel.Data.mk : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      (lattice : Submodule ℤ E) →
        (monodromy : E ≃L[ℝ] E) →
          (integral : ↥lattice ≃ₗ[ℤ] ↥lattice) →
            (∀ (x : ↥lattice), ↑(integral x) = monodromy ↑x) → MappingTorus.LatticeModel.Data E
@MappingTorus.LatticeModel.Data.lattice : {E : Type u_1} →
  [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → MappingTorus.LatticeModel.Data E → Submodule ℤ E
@MappingTorus.LatticeModel.Data.monodromy : {E : Type u_1} →
  [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → MappingTorus.LatticeModel.Data E → E ≃L[ℝ] E
@MappingTorus.LatticeModel.Data.integral : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → (self : MappingTorus.LatticeModel.Data E) → ↥self.lattice ≃ₗ[ℤ] ↥self.lattice
@MappingTorus.LatticeModel.Data.integral_apply : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (self : MappingTorus.LatticeModel.Data E) (x : ↥self.lattice),
  ↑(self.integral x) = self.monodromy ↑x
@MappingTorus.LatticeModel.Data.lattice_covering : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) [DiscreteTopology ↥D.lattice],
  IsCoveringMap ⇑D.lattice.mkQ ∧ IsOpenMap ⇑D.lattice.mkQ
@MappingTorus.LatticeModel.Data.lattice_smooth : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) [inst_2 : DiscreteTopology ↥D.lattice],
  IsManifold (modelWithCornersSelf ℝ E) (↑⊤) D.Fibre ∧
    ContMDiff (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E) ↑⊤ ⇑D.lattice.mkQ ∧
      IsLocalDiffeomorph (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E) ↑⊤ ⇑D.lattice.mkQ
@MappingTorus.LatticeModel.Data.lattice_disjoint_balls : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) [DiscreteTopology ↥D.lattice],
  ∃ (ε : ℝ), 0 < ε ∧ ∀ (l m : ↥D.lattice), l ≠ m → Disjoint (Metric.ball (↑l) ε) (Metric.ball (↑m) ε)
@MappingTorus.LatticeModel.Data.fibre_topology : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) [FiniteDimensional ℝ E]
  [inst_3 : DiscreteTopology ↥D.lattice] [IsZLattice ℝ D.lattice],
  T2Space D.Fibre ∧ SecondCountableTopology D.Fibre ∧ CompactSpace D.Fibre
@MappingTorus.LatticeModel.Data.compact_fundamental_domain : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) [FiniteDimensional ℝ E]
  [inst_3 : DiscreteTopology ↥D.lattice] [IsZLattice ℝ D.lattice],
  ∃ (K : Set E), IsCompact K ∧ ⇑D.lattice.mkQ '' K = Set.univ
@MappingTorus.LatticeModel.Data.parallelepiped_surjective : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) {ι : Type u_2} [inst_2 : Fintype ι]
  (b : Module.Basis ι ℝ E),
  Submodule.span ℤ (Set.range ⇑b) = D.lattice →
    IsCompact (parallelepiped ⇑b) ∧ ⇑D.lattice.mkQ '' parallelepiped ⇑b = Set.univ
@MappingTorus.LatticeModel.Data.total_topology : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (c : E) [FiniteDimensional ℝ E]
  [inst_3 : DiscreteTopology ↥D.lattice] [IsZLattice ℝ D.lattice],
  T2Space (D.Total c) ∧ SecondCountableTopology (D.Total c) ∧ CompactSpace (D.Total c)
@MappingTorus.LatticeModel.Data.total_covering : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (c : E) [DiscreteTopology ↥D.lattice],
  IsCoveringMap fun (p : E × ℝ) => D.point c (D.lattice.mkQ p.1) p.2
@MappingTorus.LatticeModel.Data.total_projection_surjective : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (c : E),
  Function.Surjective fun (p : E × ℝ) => D.point c (D.lattice.mkQ p.1) p.2
@MappingTorus.LatticeModel.Data.totalChartedSpace : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      (D : MappingTorus.LatticeModel.Data E) →
        (c : E) → [DiscreteTopology ↥D.lattice] → ChartedSpace (E × ℝ) (D.Total c)
@MappingTorus.LatticeModel.Data.total_smooth : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (D : MappingTorus.LatticeModel.Data E) (c : E) [inst_2 : DiscreteTopology ↥D.lattice],
  IsManifold (modelWithCornersSelf ℝ (E × ℝ)) (↑⊤) (D.Total c) ∧
    IsLocalDiffeomorph (modelWithCornersSelf ℝ (E × ℝ)) (modelWithCornersSelf ℝ (E × ℝ)) ↑⊤ fun (p : E × ℝ) =>
      D.point c (D.lattice.mkQ p.1) p.2
@MappingTorus.LatticeModel.Data.base : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → (D : MappingTorus.LatticeModel.Data E) → (c : E) → C(D.Total c, MappingTorus.Circle)
@MappingTorus.LatticeModel.Data.base_mk : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (D : MappingTorus.LatticeModel.Data E) (c : E) (x : D.Fibre) (s : ℝ), (D.base c) (D.point c x s) = ↑s
@MappingTorus.LatticeModel.Data.base_bundle : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (D : MappingTorus.LatticeModel.Data E) (c : E) (a : MappingTorus.Circle),
  ∃ (U : Set MappingTorus.Circle),
    IsOpen U ∧
      a ∈ U ∧
        ∃ (h : { z : D.Total c // (D.base c) z ∈ U } ≃ₜ ↑U × D.Fibre),
          ∀ (z : { z : D.Total c // (D.base c) z ∈ U }), ↑(h z).1 = (D.base c) ↑z
@MappingTorus.LatticeModel.Data.positive_deck_free : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (c : E) (j : ℤ) (p : D.Fibre × ℝ),
  ((D.affine c ^ j) p.1, p.2 + ↑j) = p → j = 0
@MappingTorus.LatticeModel.Data.positive_deck_proper : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (c : E) (K : Set (D.Fibre × ℝ)),
  IsCompact K → {j : ℤ | ((fun (p : D.Fibre × ℝ) => ((D.affine c ^ j) p.1, p.2 + ↑j)) '' K ∩ K).Nonempty}.Finite
@MappingTorus.LatticeModel.Data.total_dimension : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E], Module.finrank ℝ (E × ℝ) = Module.finrank ℝ E + 1
@MappingTorus.LatticeModel.Data.affineLift : {E : Type u_1} →
  [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → MappingTorus.LatticeModel.Data E → E → E ≃ₜ E
@MappingTorus.LatticeModel.Data.monodromy_mem : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) {v : E}, v ∈ D.lattice → D.monodromy v ∈ D.lattice
@MappingTorus.LatticeModel.Data.monodromy_zpow_linear : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (n : ℤ),
  ∃ (L : E →L[ℝ] E), ∀ (x : E), (D.monodromy.toHomeomorph ^ n) x = L x
@MappingTorus.LatticeModel.Data.affineLift_zpow_contDiff : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (c : E) (n : ℤ), ContDiff ℝ ↑⊤ ⇑(D.affineLift c ^ n)
@MappingTorus.LatticeModel.Data.point_eq_point_iff : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (c : E) (x y : D.Fibre) (s t : ℝ),
  D.point c x s = D.point c y t ↔ ∃ (n : ℤ), t = s + ↑n ∧ y = (D.affine c ^ n) x
@MappingTorus.LatticeModel.Data.projection : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → (D : MappingTorus.LatticeModel.Data E) → (c : E) → E × ℝ → D.Total c
@MappingTorus.LatticeModel.Data.point_surjective : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (c : E) (z : D.Total c),
  ∃ (x : D.Fibre) (s : ℝ), D.point c x s = z
@MappingTorus.LatticeModel.Data.continuous_point : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (c : E),
  Continuous fun (p : D.Fibre × ℝ) => D.point c p.1 p.2
@MappingTorus.LatticeModel.Data.isOpenMap_point : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (c : E),
  IsOpenMap fun (p : D.Fibre × ℝ) => D.point c p.1 p.2
@MappingTorus.LatticeModel.Data.deckGroup : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → MappingTorus.LatticeModel.Data E → E → Subgroup (Equiv.Perm (E × ℝ))
@MappingTorus.LatticeModel.Data.projection_isQuotientCoveringMap : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (c : E) [DiscreteTopology ↥D.lattice],
  IsQuotientCoveringMap (D.projection c) ↥(D.deckGroup c)
@MappingTorus.LatticeModel.Data.torusHomeomorph : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      (D : MappingTorus.LatticeModel.Data E) → (c : E) → D.Total c ≃ₜ MappingTorus.Torus (D.affine c).symm
@MappingTorus.LatticeModel.Data.torusHomeomorph_base : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (c : E) (z : D.Total c),
  (MappingTorus.base (D.affine c).symm) ((D.torusHomeomorph c) z) = (D.base c) z
@MappingTorus.LatticeModel.Data.lift_unique : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (D : MappingTorus.LatticeModel.Data E) [DiscreteTopology ↥D.lattice] {U : Type u_2} [inst_3 : TopologicalSpace U]
  [SimplyConnectedSpace U] [LocallyPathConnectedSpace U] (f : C(U, D.Fibre)) (a : U) (x : E),
  D.lattice.mkQ x = f a → ∃! b : C(U, E), b a = x ∧ ∀ (y : U), D.lattice.mkQ (b y) = f y
@MappingTorus.LatticeModel.Data.lifts_differ : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (D : MappingTorus.LatticeModel.Data E) [DiscreteTopology ↥D.lattice] {U : Type u_2} [inst_3 : TopologicalSpace U]
  [ConnectedSpace U] (b b' : C(U, E)),
  (∀ (y : U), D.lattice.mkQ (b y) = D.lattice.mkQ (b' y)) → ∃ (l : ↥D.lattice), ∀ (y : U), b' y = b y + ↑l
@MappingTorus.LatticeModel.Data.lift_smooth : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (D : MappingTorus.LatticeModel.Data E) [inst_2 : DiscreteTopology ↥D.lattice] {F : Type u_2}
  [inst_3 : NormedAddCommGroup F] [inst_4 : NormedSpace ℝ F] {H : Type u_3} [inst_5 : TopologicalSpace H] {U : Type u_4}
  [inst_6 : TopologicalSpace U] [inst_7 : ChartedSpace H U] (I : ModelWithCorners ℝ F H) (f : U → D.Fibre)
  (b : C(U, E)),
  ContMDiff I (modelWithCornersSelf ℝ E) (↑⊤) f →
    (∀ (y : U), D.lattice.mkQ (b y) = f y) → ContMDiff I (modelWithCornersSelf ℝ E) ↑⊤ ⇑b
@MappingTorus.LatticeModel.Data.translation : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → (D : MappingTorus.LatticeModel.Data E) → (c : E) → ↥D.Section → D.Total c ≃ₜ D.Total c
@MappingTorus.LatticeModel.Data.translation_mk : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (c : E) (f : ↥D.Section) (x : D.Fibre) (s : ℝ),
  (D.translation c f) (D.point c x s) = D.point c (x + ↑f s) s
@MappingTorus.LatticeModel.Data.translation_laws : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (c : E) (f g : ↥D.Section),
  (D.translation c f).symm = D.translation c (-f) ∧
    D.translation c (f + g) = (D.translation c g).trans (D.translation c f)
@MappingTorus.LatticeModel.Data.translation_descent_iff : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (c : E) (f : C(ℝ, D.Fibre)),
  (∃ (h : D.Total c ≃ₜ D.Total c), ∀ (x : D.Fibre) (s : ℝ), h (D.point c x s) = D.point c (x + f s) s) ↔
    ∀ (s : ℝ), f (s + 1) = D.fibreMonodromy (f s)
@MappingTorus.LatticeModel.Data.translation_joint : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (c : E) {P : Type u_2} [inst_2 : TopologicalSpace P]
  (f : P → ↥D.Section),
  (Continuous fun (z : P × ℝ) => ↑(f z.1) z.2) →
    (Continuous fun (z : P × D.Total c) => (D.translation c (f z.1)) z.2) ∧
      Continuous fun (z : P × D.Total c) => (D.translation c (f z.1)).symm z.2
@MappingTorus.LatticeModel.Data.translation_smooth : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) [inst_2 : DiscreteTopology ↥D.lattice] (c : E)
  {F : Type u_2} [inst_3 : NormedAddCommGroup F] [inst_4 : NormedSpace ℝ F] {H : Type u_3} [inst_5 : TopologicalSpace H]
  {P : Type u_4} [inst_6 : TopologicalSpace P] [inst_7 : ChartedSpace H P] (I : ModelWithCorners ℝ F H)
  (f : P → ↥D.Section),
  (ContMDiff (I.prod (modelWithCornersSelf ℝ ℝ)) (modelWithCornersSelf ℝ E) ↑⊤ fun (z : P × ℝ) => ↑(f z.1) z.2) →
    (ContMDiff (I.prod (modelWithCornersSelf ℝ (E × ℝ))) (modelWithCornersSelf ℝ (E × ℝ)) ↑⊤ fun (z : P × D.Total c) =>
        (D.translation c (f z.1)) z.2) ∧
      ContMDiff (I.prod (modelWithCornersSelf ℝ (E × ℝ))) (modelWithCornersSelf ℝ (E × ℝ)) ↑⊤ fun (z : P × D.Total c) =>
        (D.translation c (f z.1)).symm z.2
@MappingTorus.LatticeModel.Data.translation_unique : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (c : E) (h : D.Total c ≃ₜ D.Total c),
  (∀ (s : ℝ), ∃ (v : D.Fibre), ∀ (x : D.Fibre), h (D.point c x s) = D.point c (x + v) s) →
    ∃! f : ↥D.Section, h = D.translation c f
@MappingTorus.LatticeModel.Data.section_zpow : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (D : MappingTorus.LatticeModel.Data E) (f : C(ℝ, D.Fibre)),
  (∀ (s : ℝ), f (s + 1) = D.fibreMonodromy (f s)) →
    ∀ (s : ℝ) (n : ℤ), f (s + ↑n) = (D.fibreMonodromy.toHomeomorph ^ n) (f s)
@MappingTorus.LatticeModel.Data.translateMap : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      (D : MappingTorus.LatticeModel.Data E) →
        (c : E) → (f : C(ℝ, D.Fibre)) → (∀ (s : ℝ), f (s + 1) = D.fibreMonodromy (f s)) → C(D.Total c, D.Total c)
@MappingTorus.LatticeModel.Data.exists_smooth_local_lift : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) [inst_2 : DiscreteTopology ↥D.lattice]
  {F : Type u_2} [inst_3 : NormedAddCommGroup F] [inst_4 : NormedSpace ℝ F] {H : Type u_3} [inst_5 : TopologicalSpace H]
  {M : Type u_4} [inst_6 : TopologicalSpace M] [inst_7 : ChartedSpace H M] (I : ModelWithCorners ℝ F H)
  {f : M → D.Fibre} {y : M},
  ContMDiffAt I (modelWithCornersSelf ℝ E) (↑⊤) f y →
    ∃ (g : M → E),
      ContMDiffAt I (modelWithCornersSelf ℝ E) (↑⊤) g y ∧ ∀ᶠ (y' : M) in nhds y, D.lattice.mkQ (g y') = f y'
@MappingTorus.LatticeModel.Data.defect_constant : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) [DiscreteTopology ↥D.lattice] (f : ↥D.Section)
  (b : C(ℝ, E)),
  (∀ (s : ℝ), D.lattice.mkQ (b s) = ↑f s) → ∃ (d : ↥D.lattice), ∀ (s : ℝ), b (s + 1) - D.monodromy (b s) = ↑d
@MappingTorus.LatticeModel.Data.defect : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      (D : MappingTorus.LatticeModel.Data E) → [DiscreteTopology ↥D.lattice] → ↥D.Section → D.Coinvariants
@MappingTorus.LatticeModel.Data.defect_lift : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (D : MappingTorus.LatticeModel.Data E) [inst_2 : DiscreteTopology ↥D.lattice] (f : ↥D.Section) (b : C(ℝ, E)),
  (∀ (s : ℝ), D.lattice.mkQ (b s) = ↑f s) →
    ∀ (d : ↥D.lattice), (∀ (s : ℝ), b (s + 1) - D.monodromy (b s) = ↑d) → D.defect f = D.image.mkQ d
@MappingTorus.LatticeModel.Data.lift_change : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (D : MappingTorus.LatticeModel.Data E) (b : ℝ → E) (l : ↥D.lattice) (s : ℝ),
  b (s + 1) + ↑l - D.monodromy (b s + ↑l) = b (s + 1) - D.monodromy (b s) + ↑(l - D.integral l)
@MappingTorus.LatticeModel.Data.exists_lift : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (D : MappingTorus.LatticeModel.Data E) [DiscreteTopology ↥D.lattice] (f : ↥D.Section),
  ∃ (b : C(ℝ, E)), ∀ (s : ℝ), D.lattice.mkQ (b s) = ↑f s
@MappingTorus.LatticeModel.Data.defectHom : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      (D : MappingTorus.LatticeModel.Data E) → [DiscreteTopology ↥D.lattice] → ↥D.Section →+ D.Coinvariants
@MappingTorus.LatticeModel.Data.defectHom_apply : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) [inst_2 : DiscreteTopology ↥D.lattice]
  (f : ↥D.Section), D.defectHom f = D.defect f
@MappingTorus.LatticeModel.Data.defect_zero_iff : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) [inst_2 : DiscreteTopology ↥D.lattice]
  (f : ↥D.Section),
  D.defect f = 0 ↔ ∃ (b : C(ℝ, E)), (∀ (s : ℝ), D.lattice.mkQ (b s) = ↑f s) ∧ ∀ (s : ℝ), b (s + 1) = D.monodromy (b s)
@MappingTorus.LatticeModel.Data.defect_zero_smooth_iff : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) [inst_2 : DiscreteTopology ↥D.lattice]
  (f : ↥D.Section),
  ContMDiff (modelWithCornersSelf ℝ ℝ) (modelWithCornersSelf ℝ E) ↑⊤ ⇑↑f →
    (D.defect f = 0 ↔
      ∃ (b : ℝ → E),
        ContDiff ℝ (↑⊤) b ∧ (∀ (s : ℝ), D.lattice.mkQ (b s) = ↑f s) ∧ ∀ (s : ℝ), b (s + 1) = D.monodromy (b s))
@MappingTorus.LatticeModel.Data.smooth_recurrence : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (M : E ≃L[ℝ] E) (v : E),
  ∃ (b : ℝ → E), ContDiff ℝ (↑⊤) b ∧ b 0 = 0 ∧ ∀ (s : ℝ), b (s + 1) = M (b s) + v
@MappingTorus.LatticeModel.Data.defect_surjective_smooth : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) [inst_2 : DiscreteTopology ↥D.lattice]
  (d : ↥D.lattice),
  ∃ (f : ↥D.Section),
    ContMDiff (modelWithCornersSelf ℝ ℝ) (modelWithCornersSelf ℝ E) ↑⊤ ⇑↑f ∧ D.defect f = D.image.mkQ d
@MappingTorus.LatticeModel.Data.defect_isotopy : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) [inst_2 : DiscreteTopology ↥D.lattice]
  (f g : ↥D.Section), D.Isotopic f g → D.defect f = D.defect g
@MappingTorus.LatticeModel.Data.SmoothIsotopic : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      (D : MappingTorus.LatticeModel.Data E) → [DiscreteTopology ↥D.lattice] → ↥D.Section → ↥D.Section → Prop
@MappingTorus.LatticeModel.Data.isotopic_iff : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (D : MappingTorus.LatticeModel.Data E) [inst_2 : DiscreteTopology ↥D.lattice] (f g : ↥D.Section),
  D.Isotopic f g ↔ D.defect f = D.defect g
@MappingTorus.LatticeModel.Data.smoothIsotopic_iff : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) [inst_2 : DiscreteTopology ↥D.lattice]
  (f g : ↥D.Section),
  ContMDiff (modelWithCornersSelf ℝ ℝ) (modelWithCornersSelf ℝ E) ↑⊤ ⇑↑f →
    ContMDiff (modelWithCornersSelf ℝ ℝ) (modelWithCornersSelf ℝ E) ↑⊤ ⇑↑g →
      (D.SmoothIsotopic f g ↔ D.defect f = D.defect g)
@MappingTorus.LatticeModel.Data.isotopyClassEquiv : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      (D : MappingTorus.LatticeModel.Data E) →
        [inst_2 : DiscreteTopology ↥D.lattice] → ↥D.Section ⧸ D.defectHom.ker ≃+ D.Coinvariants
@MappingTorus.LatticeModel.Data.isotopyClassEquiv_mk : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) [inst_2 : DiscreteTopology ↥D.lattice]
  (f : ↥D.Section), D.isotopyClassEquiv ↑f = D.defect f
@MappingTorus.LatticeModel.Data.exists_adjust : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) [inst_2 : DiscreteTopology ↥D.lattice]
  {f g : ↥D.Section},
  D.defect f = D.defect g →
    ∀ {bf bg : C(ℝ, E)},
      (∀ (s : ℝ), D.lattice.mkQ (bf s) = ↑f s) →
        (∀ (s : ℝ), D.lattice.mkQ (bg s) = ↑g s) →
          ∀ {df dg : ↥D.lattice},
            (∀ (s : ℝ), bf (s + 1) - D.monodromy (bf s) = ↑df) →
              (∀ (s : ℝ), bg (s + 1) - D.monodromy (bg s) = ↑dg) →
                ∃ (l : ↥D.lattice), ∀ (s : ℝ), bg (s + 1) + ↑l - D.monodromy (bg s + ↑l) = ↑df
@MappingTorus.LatticeModel.Data.interpolate_covariant : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (b b' : ℝ → E) (d : ↥D.lattice),
  (∀ (s : ℝ), b (s + 1) - D.monodromy (b s) = ↑d) →
    (∀ (s : ℝ), b' (s + 1) - D.monodromy (b' s) = ↑d) →
      ∀ (t s : ℝ),
        D.lattice.mkQ ((1 - t) • b (s + 1) + t • b' (s + 1)) =
          D.fibreMonodromy (D.lattice.mkQ ((1 - t) • b s + t • b' s))
@MappingTorus.LatticeModel.Data.character : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      (D : MappingTorus.LatticeModel.Data E) →
        (g : ↥D.lattice →+ ℤ) → (∀ (l : ↥D.lattice), g (D.integral l) = g l) → D.Coinvariants →+ ℤ
@MappingTorus.LatticeModel.Data.character_mk : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (D : MappingTorus.LatticeModel.Data E) (g : ↥D.lattice →+ ℤ) (hg : ∀ (l : ↥D.lattice), g (D.integral l) = g l)
  (d : ↥D.lattice), (D.character g hg) (D.image.mkQ d) = g d
@MappingTorus.LatticeModel.Data.Intertwiner : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {E' : Type u_2} →
        [inst_2 : NormedAddCommGroup E'] →
          [inst_3 : NormedSpace ℝ E'] →
            MappingTorus.LatticeModel.Data E → MappingTorus.LatticeModel.Data E' → Type (max u_1 u_2)
@MappingTorus.LatticeModel.Data.Intertwiner.fibreMap : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {E' : Type u_2} →
        [inst_2 : NormedAddCommGroup E'] →
          [inst_3 : NormedSpace ℝ E'] →
            {D : MappingTorus.LatticeModel.Data E} →
              {D' : MappingTorus.LatticeModel.Data E'} → D.Intertwiner D' → D.Fibre ≃ₜ+ D'.Fibre
@MappingTorus.LatticeModel.Data.Intertwiner.coinvariantMap : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {E' : Type u_2} →
        [inst_2 : NormedAddCommGroup E'] →
          [inst_3 : NormedSpace ℝ E'] →
            {D : MappingTorus.LatticeModel.Data E} →
              {D' : MappingTorus.LatticeModel.Data E'} → D.Intertwiner D' → D.Coinvariants ≃+ D'.Coinvariants
@MappingTorus.LatticeModel.Data.Intertwiner.fibreMap_mk : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {E' : Type u_2} [inst_2 : NormedAddCommGroup E'] [inst_3 : NormedSpace ℝ E']
  {D : MappingTorus.LatticeModel.Data E} {D' : MappingTorus.LatticeModel.Data E'} (L : D.Intertwiner D') (x : E),
  L.fibreMap (D.lattice.mkQ x) = D'.lattice.mkQ (L.realMap x)
@MappingTorus.LatticeModel.Data.Intertwiner.coinvariantMap_mk : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {E' : Type u_2} [inst_2 : NormedAddCommGroup E'] [inst_3 : NormedSpace ℝ E']
  {D : MappingTorus.LatticeModel.Data E} {D' : MappingTorus.LatticeModel.Data E'} (L : D.Intertwiner D')
  (d : ↥D.lattice), L.coinvariantMap (D.image.mkQ d) = D'.image.mkQ (L.latticeMap d)
@MappingTorus.LatticeModel.Data.Intertwiner.sectionMap : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {E' : Type u_2} →
        [inst_2 : NormedAddCommGroup E'] →
          [inst_3 : NormedSpace ℝ E'] →
            {D : MappingTorus.LatticeModel.Data E} →
              {D' : MappingTorus.LatticeModel.Data E'} → D.Intertwiner D' → ↥D.Section → ↥D'.Section
@MappingTorus.LatticeModel.Data.Intertwiner.sectionMap_apply : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {E' : Type u_2} [inst_2 : NormedAddCommGroup E'] [inst_3 : NormedSpace ℝ E']
  {D : MappingTorus.LatticeModel.Data E} {D' : MappingTorus.LatticeModel.Data E'} (L : D.Intertwiner D')
  (f : ↥D.Section) (s : ℝ), ↑(L.sectionMap f) s = L.fibreMap (↑f s)
@MappingTorus.LatticeModel.Data.Intertwiner.defect_natural : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {E' : Type u_2} [inst_2 : NormedAddCommGroup E'] [inst_3 : NormedSpace ℝ E']
  {D : MappingTorus.LatticeModel.Data E} {D' : MappingTorus.LatticeModel.Data E'} [inst_4 : DiscreteTopology ↥D.lattice]
  [inst_5 : DiscreteTopology ↥D'.lattice] (L : D.Intertwiner D') (f : ↥D.Section),
  D'.defect (L.sectionMap f) = L.coinvariantMap (D.defect f)
@MappingTorus.LatticeModel.Data.Intertwiner.affineConjugacy : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {E' : Type u_2} →
        [inst_2 : NormedAddCommGroup E'] →
          [inst_3 : NormedSpace ℝ E'] →
            {D : MappingTorus.LatticeModel.Data E} →
              {D' : MappingTorus.LatticeModel.Data E'} →
                (L : D.Intertwiner D') →
                  (c : E) → (c' a : E') → L.realMap c + a - D'.monodromy a - c' ∈ D'.lattice → D.Total c ≃ₜ D'.Total c'
@MappingTorus.LatticeModel.Data.Intertwiner.affineConjugacy_mk : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {E' : Type u_2} [inst_2 : NormedAddCommGroup E'] [inst_3 : NormedSpace ℝ E']
  {D : MappingTorus.LatticeModel.Data E} {D' : MappingTorus.LatticeModel.Data E'} (L : D.Intertwiner D') (c : E)
  (c' a : E') (h : L.realMap c + a - D'.monodromy a - c' ∈ D'.lattice) (x : D.Fibre) (s : ℝ),
  (L.affineConjugacy c c' a h) (D.point c x s) = D'.point c' (L.fibreMap x + D'.lattice.mkQ a) s
@MappingTorus.LatticeModel.Data.Intertwiner.affineConjugacy_translation : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {E' : Type u_2} [inst_2 : NormedAddCommGroup E'] [inst_3 : NormedSpace ℝ E']
  {D : MappingTorus.LatticeModel.Data E} {D' : MappingTorus.LatticeModel.Data E'} (L : D.Intertwiner D') (c : E)
  (c' a : E') (h : L.realMap c + a - D'.monodromy a - c' ∈ D'.lattice) (f : ↥D.Section) (z : D.Total c),
  (L.affineConjugacy c c' a h) ((D.translation c f) z) =
    (D'.translation c' (L.sectionMap f)) ((L.affineConjugacy c c' a h) z)
MappingTorus.LatticeModel.Data.identity_character_not_injective : ¬Function.Injective fun (z : ℤ × ℤ) => z.1
MappingTorus.LatticeModel.Data.neg_identity_coinvariants : ℤ ⧸ (LinearMap.id - -LinearMap.id).range ≃+ ZMod 2
MappingTorus.LatticeModel.Data.neg_identity_coinvariants_mk : ∀ (z : ℤ),
  MappingTorus.LatticeModel.Data.neg_identity_coinvariants (Submodule.Quotient.mk z) = ↑z
@MappingTorus.LatticeModel.Data.Intertwiner.mk : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {E' : Type u_2} →
        [inst_2 : NormedAddCommGroup E'] →
          [inst_3 : NormedSpace ℝ E'] →
            {D : MappingTorus.LatticeModel.Data E} →
              {D' : MappingTorus.LatticeModel.Data E'} →
                (realMap : E ≃L[ℝ] E') →
                  (latticeMap : ↥D.lattice ≃ₗ[ℤ] ↥D'.lattice) →
                    (∀ (l : ↥D.lattice), ↑(latticeMap l) = realMap ↑l) →
                      (∀ (x : E), realMap (D.monodromy x) = D'.monodromy (realMap x)) → D.Intertwiner D'
@MappingTorus.LatticeModel.Data.Intertwiner.realMap : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {E' : Type u_2} →
        [inst_2 : NormedAddCommGroup E'] →
          [inst_3 : NormedSpace ℝ E'] →
            {D : MappingTorus.LatticeModel.Data E} →
              {D' : MappingTorus.LatticeModel.Data E'} → D.Intertwiner D' → E ≃L[ℝ] E'
@MappingTorus.LatticeModel.Data.Intertwiner.latticeMap : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {E' : Type u_2} →
        [inst_2 : NormedAddCommGroup E'] →
          [inst_3 : NormedSpace ℝ E'] →
            {D : MappingTorus.LatticeModel.Data E} →
              {D' : MappingTorus.LatticeModel.Data E'} → D.Intertwiner D' → ↥D.lattice ≃ₗ[ℤ] ↥D'.lattice
@MappingTorus.LatticeModel.Data.Intertwiner.latticeMap_apply : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {E' : Type u_2} [inst_2 : NormedAddCommGroup E'] [inst_3 : NormedSpace ℝ E']
  {D : MappingTorus.LatticeModel.Data E} {D' : MappingTorus.LatticeModel.Data E'} (self : D.Intertwiner D')
  (l : ↥D.lattice), ↑(self.latticeMap l) = self.realMap ↑l
@MappingTorus.LatticeModel.Data.Intertwiner.commute : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {E' : Type u_2} [inst_2 : NormedAddCommGroup E'] [inst_3 : NormedSpace ℝ E']
  {D : MappingTorus.LatticeModel.Data E} {D' : MappingTorus.LatticeModel.Data E'} (self : D.Intertwiner D') (x : E),
  self.realMap (D.monodromy x) = D'.monodromy (self.realMap x)
@MappingTorus.LatticeModel.Data.descend : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {E' : Type u_2} →
        [inst_2 : NormedAddCommGroup E'] →
          [inst_3 : NormedSpace ℝ E'] →
            (D : MappingTorus.LatticeModel.Data E) →
              (D' : MappingTorus.LatticeModel.Data E') →
                (c : E) →
                  (c' : E') →
                    (Φ : ℝ → D.Fibre ≃ₜ D'.Fibre) →
                      (Continuous fun (p : D.Fibre × ℝ) => (Φ p.2) p.1) →
                        (Continuous fun (p : D'.Fibre × ℝ) => (Φ p.2).symm p.1) →
                          (∀ (s : ℝ) (x : D.Fibre), (Φ (s + 1)) ((D.affine c) x) = (D'.affine c') ((Φ s) x)) →
                            D.Total c ≃ₜ D'.Total c'
@MappingTorus.LatticeModel.Data.Intertwiner.map_lattice : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {E' : Type u_2} [inst_2 : NormedAddCommGroup E'] [inst_3 : NormedSpace ℝ E']
  {D : MappingTorus.LatticeModel.Data E} {D' : MappingTorus.LatticeModel.Data E'} (L : D.Intertwiner D'),
  Submodule.map (↑(LinearEquiv.restrictScalars ℤ ↑L.realMap)) D.lattice = D'.lattice
@MappingTorus.LatticeModel.Data.relative_defect_laws : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) [inst_2 : DiscreteTopology ↥D.lattice]
  (f g : ↥D.Section), D.defect (-f) = -D.defect f ∧ D.defect (f + g) = D.defect f + D.defect g
=== B10 (17)
@MappingTorus.LatticeModel.Data.polynomial : {E : Type u_1} →
  [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → (E ≃L[ℝ] E) → E → ℝ → E
@MappingTorus.LatticeModel.Data.polynomial_recurrence : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (M : E ≃L[ℝ] E),
  (↑M - ContinuousLinearMap.id ℝ E) * (↑M - ContinuousLinearMap.id ℝ E) = 0 →
    ∀ (v : E),
      MappingTorus.LatticeModel.Data.polynomial M v 0 = 0 ∧
        MappingTorus.LatticeModel.Data.polynomial M v 1 = v ∧
          ∀ (s : ℝ),
            MappingTorus.LatticeModel.Data.polynomial M v (s + 1) =
              M (MappingTorus.LatticeModel.Data.polynomial M v s) + v
@MappingTorus.LatticeModel.Data.polynomial_smooth : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (M : E ≃L[ℝ] E) (v : E), ContDiff ℝ (↑⊤) (MappingTorus.LatticeModel.Data.polynomial M v)
@MappingTorus.LatticeModel.Data.monodromy_nilpotent : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (M : E ≃L[ℝ] E),
  (↑M - ContinuousLinearMap.id ℝ E) * (↑M - ContinuousLinearMap.id ℝ E) = 0 → ∀ (v : E), M (M v - v) = M v - v
@MappingTorus.LatticeModel.Data.polynomial_integer : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (M : E ≃L[ℝ] E),
  (↑M - ContinuousLinearMap.id ℝ E) * (↑M - ContinuousLinearMap.id ℝ E) = 0 →
    ∀ (v : E) (j : ℤ) (s : ℝ),
      (∀ (x : E), (M ^ j) x = x + ↑j • (M x - x)) ∧
        MappingTorus.LatticeModel.Data.polynomial M v (s + ↑j) -
              (M ^ j) (MappingTorus.LatticeModel.Data.polynomial M v s) =
            j • v + (j * (j - 1) / 2) • (M v - v) ∧
          ↑(j * (j - 1) / 2) = ↑j * (↑j - 1) / 2
@MappingTorus.LatticeModel.Data.polynomial_section : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) [inst_2 : DiscreteTopology ↥D.lattice],
  (↑D.monodromy - ContinuousLinearMap.id ℝ E) * (↑D.monodromy - ContinuousLinearMap.id ℝ E) = 0 →
    ∀ (d : ↥D.lattice),
      ∃ (f : ↥D.Section),
        (∀ (s : ℝ), ↑f s = D.lattice.mkQ (MappingTorus.LatticeModel.Data.polynomial D.monodromy (↑d) s)) ∧
          ContMDiff (modelWithCornersSelf ℝ ℝ) (modelWithCornersSelf ℝ E) ↑⊤ ⇑↑f ∧
            ∀ (l : ℤ), D.defect (l • f) = l • D.image.mkQ d
@MappingTorus.LatticeModel.Data.untwist : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      (D : MappingTorus.LatticeModel.Data E) →
        (c : E) → (k : C(ℝ, E)) → (∀ (s : ℝ), k (s + 1) = D.monodromy (k s) + c) → D.Total c ≃ₜ D.Total 0
@MappingTorus.LatticeModel.Data.untwist_mk : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  (D : MappingTorus.LatticeModel.Data E) (c : E) (k : C(ℝ, E)) (hk : ∀ (s : ℝ), k (s + 1) = D.monodromy (k s) + c)
  (x : D.Fibre) (s : ℝ), (D.untwist c k hk) (D.point c x s) = D.point 0 (x - D.lattice.mkQ (k s)) s
@MappingTorus.LatticeModel.Data.untwist_conjugacy : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (c : E) (k : C(ℝ, E))
  (hk : ∀ (s : ℝ), k (s + 1) = D.monodromy (k s) + c) (f : ↥D.Section) (z : D.Total c),
  (D.untwist c k hk) ((D.translation c f) z) = (D.translation 0 f) ((D.untwist c k hk) z)
@MappingTorus.LatticeModel.Data.polynomial_untwist : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) [inst_2 : DiscreteTopology ↥D.lattice] (c : E),
  (↑D.monodromy - ContinuousLinearMap.id ℝ E) * (↑D.monodromy - ContinuousLinearMap.id ℝ E) = 0 →
    ∃ (k : C(ℝ, E)),
      (∀ (s : ℝ), k s = MappingTorus.LatticeModel.Data.polynomial D.monodromy c s) ∧
        ∃ (hk : ∀ (s : ℝ), k (s + 1) = D.monodromy (k s) + c),
          ContMDiff (modelWithCornersSelf ℝ (E × ℝ)) (modelWithCornersSelf ℝ (E × ℝ)) ↑⊤ ⇑(D.untwist c k hk) ∧
            ContMDiff (modelWithCornersSelf ℝ (E × ℝ)) (modelWithCornersSelf ℝ (E × ℝ)) ↑⊤ ⇑(D.untwist c k hk).symm ∧
              ∀ (z : D.Total c), (D.base 0) ((D.untwist c k hk) z) = (D.base c) z
@MappingTorus.LatticeModel.Data.polynomial_natural : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {E' : Type u_2} [inst_2 : NormedAddCommGroup E'] [inst_3 : NormedSpace ℝ E']
  (D : MappingTorus.LatticeModel.Data E) (D' : MappingTorus.LatticeModel.Data E') (L : D.Intertwiner D') (v : E)
  (s : ℝ),
  L.realMap (MappingTorus.LatticeModel.Data.polynomial D.monodromy v s) =
    MappingTorus.LatticeModel.Data.polynomial D'.monodromy (L.realMap v) s
@MappingTorus.LatticeModel.Data.untwist_symm_mk : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (c : E) (k : C(ℝ, E))
  (hk : ∀ (s : ℝ), k (s + 1) = D.monodromy (k s) + c) (x : D.Fibre) (s : ℝ),
  (D.untwist c k hk).symm (D.point 0 x s) = D.point c (x + D.lattice.mkQ (k s)) s
@MappingTorus.LatticeModel.Data.contMDiff_total_of_comp : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (c : E) [inst_2 : DiscreteTopology ↥D.lattice]
  {F' : Type u_2} [inst_3 : NormedAddCommGroup F'] [inst_4 : NormedSpace ℝ F'] {H' : Type u_3}
  [inst_5 : TopologicalSpace H'] {N : Type u_4} [inst_6 : TopologicalSpace N] [inst_7 : ChartedSpace H' N]
  (J : ModelWithCorners ℝ F' H') (g : D.Total c → N),
  (ContMDiff (modelWithCornersSelf ℝ (E × ℝ)) J ↑⊤ fun (p : E × ℝ) => g (D.point c (D.lattice.mkQ p.1) p.2)) →
    ContMDiff (modelWithCornersSelf ℝ (E × ℝ)) J (↑⊤) g
@MappingTorus.LatticeModel.Data.untwist_smooth : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) [inst_2 : DiscreteTopology ↥D.lattice] (c : E)
  (k : C(ℝ, E)) (hk : ∀ (s : ℝ), k (s + 1) = D.monodromy (k s) + c),
  ContDiff ℝ ↑⊤ ⇑k →
    ContMDiff (modelWithCornersSelf ℝ (E × ℝ)) (modelWithCornersSelf ℝ (E × ℝ)) ↑⊤ ⇑(D.untwist c k hk) ∧
      ContMDiff (modelWithCornersSelf ℝ (E × ℝ)) (modelWithCornersSelf ℝ (E × ℝ)) ↑⊤ ⇑(D.untwist c k hk).symm
@MappingTorus.LatticeModel.Data.constant_conjugacy : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (c a : E),
  (∀ (x : D.Fibre), (D.affine c) (x - D.lattice.mkQ a) + D.lattice.mkQ a = D.fibreMonodromy x) ↔
    c + a - D.monodromy a ∈ D.lattice
@MappingTorus.LatticeModel.Data.constant_conjugacy_exists : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (c : E),
  (∃ (a : E), c + a - D.monodromy a ∈ D.lattice) ↔ ∃ (v : E) (l : ↥D.lattice), c = v - D.monodromy v + ↑l
@MappingTorus.LatticeModel.Data.smooth_untwist : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) [inst_2 : DiscreteTopology ↥D.lattice] (c : E),
  ∃ (k : C(ℝ, E)) (hk : ∀ (s : ℝ), k (s + 1) = D.monodromy (k s) + c),
    ContDiff ℝ ↑⊤ ⇑k ∧
      ContMDiff (modelWithCornersSelf ℝ (E × ℝ)) (modelWithCornersSelf ℝ (E × ℝ)) ↑⊤ ⇑(D.untwist c k hk) ∧
        ContMDiff (modelWithCornersSelf ℝ (E × ℝ)) (modelWithCornersSelf ℝ (E × ℝ)) ↑⊤ ⇑(D.untwist c k hk).symm
=== B11 (30)
@MappingTorus.LatticeModel.Data.conventionHomeomorph : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      (D : MappingTorus.LatticeModel.Data E) → (c : E) → D.Total c ≃ₜ MappingTorus.Torus (D.affine c).symm
@MappingTorus.LatticeModel.Data.conventionHomeomorph_mk : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (c : E) (x : D.Fibre) (s : ℝ),
  (D.conventionHomeomorph c) (D.point c x s) = MappingTorus.mk (D.affine c).symm (s, x)
@MappingTorus.LatticeModel.Data.conventionHomeomorph_base : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (c : E) (z : D.Total c),
  (MappingTorus.base (D.affine c).symm) ((D.conventionHomeomorph c) z) = (D.base c) z
@MappingTorus.LatticeModel.Data.translationCocycle : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      (D : MappingTorus.LatticeModel.Data E) → ↥D.Section → MappingTorus.TranslationCocycle D.fibreMonodromy.symm
@MappingTorus.LatticeModel.Data.translationCocycle_shift : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (f : ↥D.Section) (s : ℝ),
  (D.translationCocycle f).shift s = ↑f s
@MappingTorus.LatticeModel.Data.linearConvention : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      (D : MappingTorus.LatticeModel.Data E) → D.Total 0 ≃ₜ MappingTorus.Torus D.fibreMonodromy.symm.toHomeomorph
@MappingTorus.LatticeModel.Data.linearConvention_mk : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (x : D.Fibre) (s : ℝ),
  D.linearConvention (D.point 0 x s) = MappingTorus.mk D.fibreMonodromy.symm.toHomeomorph (s, x)
@MappingTorus.LatticeModel.Data.translation_transport : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (c : E) (k : C(ℝ, E))
  (hk : ∀ (s : ℝ), k (s + 1) = D.monodromy (k s) + c) (f : ↥D.Section) (l : ℤ) (z : D.Total c),
  D.linearConvention ((D.untwist c k hk) ((D.translation c (l • f)) z)) =
    ((D.translationCocycle f).shear l) (D.linearConvention ((D.untwist c k hk) z))
@MappingTorus.torusCongr : {X : Type u_1} →
  [inst : TopologicalSpace X] → {f g : X ≃ₜ X} → f = g → MappingTorus.Torus f ≃ₜ MappingTorus.Torus g
@MappingTorus.torusCongr_mk : ∀ {X : Type u_1} [inst : TopologicalSpace X] {f g : X ≃ₜ X} (h : f = g) (p : ℝ × X),
  (MappingTorus.torusCongr h) (MappingTorus.mk f p) = MappingTorus.mk g p
@MappingTorus.LatticeModel.Data.windingData : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      (D : MappingTorus.LatticeModel.Data E) →
        (↑D.monodromy - ContinuousLinearMap.id ℝ E) * (↑D.monodromy - ContinuousLinearMap.id ℝ E) = 0 →
          ↥D.lattice → MappingTorus.SquareZeroWinding.Data E
@MappingTorus.LatticeModel.Data.windingData_polynomial : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E)
  (hM : (↑D.monodromy - ContinuousLinearMap.id ℝ E) * (↑D.monodromy - ContinuousLinearMap.id ℝ E) = 0) (d : ↥D.lattice)
  (s : ℝ), (D.windingData hM d).windingLift s = MappingTorus.LatticeModel.Data.polynomial D.monodromy (↑d) s
@MappingTorus.LatticeModel.Data.windingData_monodromy : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E)
  (hM : (↑D.monodromy - ContinuousLinearMap.id ℝ E) * (↑D.monodromy - ContinuousLinearMap.id ℝ E) = 0) (d : ↥D.lattice)
  (x : E), (D.windingData hM d).monodromy (D.lattice.mkQ x) = D.lattice.mkQ (D.monodromy.symm x)
@MappingTorus.LatticeModel.Data.windingBridge : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      (D : MappingTorus.LatticeModel.Data E) →
        (c : E) →
          (hM : (↑D.monodromy - ContinuousLinearMap.id ℝ E) * (↑D.monodromy - ContinuousLinearMap.id ℝ E) = 0) →
            (d : ↥D.lattice) → D.Total c ≃ₜ MappingTorus.Torus (D.windingData hM d).monodromy.toHomeomorph
@MappingTorus.LatticeModel.Data.windingBridge_mk : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (c : E)
  (hM : (↑D.monodromy - ContinuousLinearMap.id ℝ E) * (↑D.monodromy - ContinuousLinearMap.id ℝ E) = 0) (d : ↥D.lattice)
  (x : D.Fibre) (s : ℝ),
  (D.windingBridge c hM d) (D.point c x s) =
    MappingTorus.mk (D.windingData hM d).monodromy.toHomeomorph
      (s, x - D.lattice.mkQ (MappingTorus.LatticeModel.Data.polynomial D.monodromy c s))
@MappingTorus.LatticeModel.Data.windingBridge_shear : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (c : E)
  (hM : (↑D.monodromy - ContinuousLinearMap.id ℝ E) * (↑D.monodromy - ContinuousLinearMap.id ℝ E) = 0) (d : ↥D.lattice)
  (f : ↥D.Section),
  (∀ (s : ℝ), ↑f s = D.lattice.mkQ (MappingTorus.LatticeModel.Data.polynomial D.monodromy (↑d) s)) →
    ∀ (l : ℤ) (z : D.Total c),
      (D.windingBridge c hM d) ((D.translation c (l • f)) z) =
        ((D.windingData hM d).shear l) ((D.windingBridge c hM d) z)
@MappingTorus.LatticeModel.Data.windingData_lattice : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E)
  (hM : (↑D.monodromy - ContinuousLinearMap.id ℝ E) * (↑D.monodromy - ContinuousLinearMap.id ℝ E) = 0) (d : ↥D.lattice),
  (D.windingData hM d).lattice = D.lattice
@MappingTorus.LatticeModel.Data.windingData_nilpotent : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E)
  (hM : (↑D.monodromy - ContinuousLinearMap.id ℝ E) * (↑D.monodromy - ContinuousLinearMap.id ℝ E) = 0) (d : ↥D.lattice),
  (D.windingData hM d).nilpotent = -(↑D.monodromy - ContinuousLinearMap.id ℝ E)
@MappingTorus.LatticeModel.Data.windingData_vector : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E)
  (hM : (↑D.monodromy - ContinuousLinearMap.id ℝ E) * (↑D.monodromy - ContinuousLinearMap.id ℝ E) = 0) (d : ↥D.lattice),
  (D.windingData hM d).vector = ↑d
@MappingTorus.LatticeModel.Data.inverseData : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → MappingTorus.LatticeModel.Data E → MappingTorus.LatticeModel.Data E
@MappingTorus.LatticeModel.Data.inverseData_lattice : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E), D.inverseData.lattice = D.lattice
@MappingTorus.LatticeModel.Data.inverseData_monodromy : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E), D.inverseData.monodromy = D.monodromy.symm
@MappingTorus.LatticeModel.Data.inverseData_integral : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E), D.inverseData.integral = D.integral.symm
@MappingTorus.LatticeModel.Data.inverse_image : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E), D.inverseData.image = D.image
@MappingTorus.LatticeModel.Data.inverseCoinvariants : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → (D : MappingTorus.LatticeModel.Data E) → D.inverseData.Coinvariants ≃+ D.Coinvariants
@MappingTorus.LatticeModel.Data.inverseCoinvariants_mk : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (d : ↥D.lattice),
  D.inverseCoinvariants (D.inverseData.image.mkQ d) = D.image.mkQ d
@MappingTorus.LatticeModel.Data.reverseSection : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → (D : MappingTorus.LatticeModel.Data E) → ↥D.Section → ↥D.inverseData.Section
@MappingTorus.LatticeModel.Data.reverseSection_apply : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (f : ↥D.Section) (s : ℝ),
  ↑(D.reverseSection f) s = ↑f (-s)
@MappingTorus.LatticeModel.Data.reverse_defect : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) [inst_2 : DiscreteTopology ↥D.lattice]
  (f : ↥D.Section), D.inverseCoinvariants (D.inverseData.defect (D.reverseSection f)) = -D.defect f
@MappingTorus.LatticeModel.Data.reverse_lift_defect : ∀ {E : Type u_1} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : MappingTorus.LatticeModel.Data E) (b : ℝ → E) (d : E),
  (∀ (s : ℝ), b (s + 1) - D.monodromy (b s) = d) →
    ∀ (s : ℝ), b (-(s + 1)) - D.monodromy.symm (b (-s)) = -D.monodromy.symm d
=== B12 (6)
@EquivariantAffine.finite_fixed : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {G : Type u_2} [inst_2 : Group G] [inst_3 : Fintype G] (R : G →* E ≃L[ℝ] E) (coc : G → E),
  (∀ (g h : G), coc (g * h) = coc g + (R g) (coc h)) →
    ∀ (g : G), (R g) ((↑(Fintype.card G))⁻¹ • ∑ h : G, coc h) + coc g = (↑(Fintype.card G))⁻¹ • ∑ h : G, coc h
@EquivariantAffine.affine_weighted_sum : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {ι : Type u_2} (s : Finset ι) (a : ι → ℝ) (x : ι → E),
  ∑ i ∈ s, a i = 1 → ∀ (R : E →L[ℝ] E) (c : E), R (∑ i ∈ s, a i • x i) + c = ∑ i ∈ s, a i • (R (x i) + c)
EquivariantAffine.PreciseSlices : (G : Type u_1) →
  [inst : Group G] → (U : Type u_2) → [TopologicalSpace U] → [MulAction G U] → Prop
@EquivariantAffine.saturation : {G : Type u_1} → [inst : Group G] → {U : Type u_2} → [MulAction G U] → Set U → Set U
@EquivariantAffine.local_section : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {G : Type u_2} [inst_2 : Group G] {U : Type u_3} [inst_3 : TopologicalSpace U] [inst_4 : MulAction G U]
  [ContinuousConstSMul G U] (x : U) [inst_6 : Fintype ↥(MulAction.stabilizer G x)] (V : Set U),
  IsOpen V →
    x ∈ V →
      (∀ (h : ↥(MulAction.stabilizer G x)), (fun (y : U) => ↑h • y) '' V = V) →
        (∀ g ∉ MulAction.stabilizer G x, Disjoint ((fun (y : U) => g • y) '' V) V) →
          ∀ (R : G →* E ≃L[ℝ] E) (coc : G → E),
            (∀ (g h : G), coc (g * h) = coc g + (R g) (coc h)) →
              ∃ (h : U → E),
                ContinuousOn h (EquivariantAffine.saturation V) ∧
                  (∀ (g : G),
                      ∀ y ∈ V,
                        h (g • y) =
                          (R g)
                              ((↑(Fintype.card ↥(MulAction.stabilizer G x)))⁻¹ •
                                ∑ k : ↥(MulAction.stabilizer G x), coc ↑k) +
                            coc g) ∧
                    ∀ (g : G), ∀ y ∈ EquivariantAffine.saturation V, h (g • y) = (R g) (h y) + coc g
@EquivariantAffine.continuous_section : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {G : Type u_2} [inst_2 : Group G] {U : Type u_3} [inst_3 : TopologicalSpace U] [inst_4 : MulAction G U]
  [ContinuousConstSMul G U] [T2Space (MulAction.orbitRel.Quotient G U)]
  [ParacompactSpace (MulAction.orbitRel.Quotient G U)],
  EquivariantAffine.PreciseSlices G U →
    ∀ (R : G →* E ≃L[ℝ] E) (coc : G → E),
      (∀ (g h : G), coc (g * h) = coc g + (R g) (coc h)) →
        ∃ (h : C(U, E)), ∀ (g : G) (x : U), h (g • x) = (R g) (h x) + coc g
=== B33 (5)
Center.Native.Algebra.nativePresentation : (s : Center.Native.Λ) →
  Center.Native.γ s = 1 → MarkedLatticeExtension.Presentation Center.Native.Γ (↥Center.Native.γ.ker) (Fin 2)
Center.Native.Algebra.nativeReconstruction : (s : Center.Native.Λ) →
  (hs : Center.Native.γ s = 1) →
    MarkedLatticeExtension.MarkedIso
      (MarkedLatticeExtension.reconstruct (Center.Native.Algebra.nativePresentation s hs))
      Center.Native.Algebra.nativeExtension
Center.Native.Algebra.native_reconstruction_equations : ∀ (s : Center.Native.Λ) (hs : Center.Native.γ s = 1),
  (∀ (k : ↥Center.Native.γ.ker) (n : ℤ),
      (Center.Native.Algebra.nativeReconstruction s hs).totalEquiv (k, n) = ↑k + n • s) ∧
    (∀ (g : Center.Native.Γ) (x : ↥Center.Native.γ.ker × ℤ),
        (Center.Native.Algebra.nativeReconstruction s hs).totalEquiv
            (((MarkedLatticeExtension.reconstruct (Center.Native.Algebra.nativePresentation s hs)).A g) x) =
          (Center.Native.Algebra.nativeAction g) ((Center.Native.Algebra.nativeReconstruction s hs).totalEquiv x)) ∧
      (∀ (x : ↥Center.Native.γ.ker × ℤ),
          Center.Native.γ ((Center.Native.Algebra.nativeReconstruction s hs).totalEquiv x) = x.2) ∧
        (∀ (k : ↥Center.Native.γ.ker), (Center.Native.Algebra.nativeReconstruction s hs).totalEquiv (k, 0) = ↑k) ∧
          ∀ (i : Fin 2),
            (Center.Native.Algebra.nativeReconstruction s hs).totalEquiv
                ((Center.Native.Algebra.nativePresentation s hs).mark i,
                  (Center.Native.Algebra.nativePresentation s hs).charge i) =
              Center.Native.Algebra.nativeExtension.mark i
Center.Native.Algebra.native_normalized_view : have P :=
  Center.Native.Algebra.nativePresentation Center.Native.eγ Center.Native.γ_eγ;
have Pstar := Center.Native.Algebra.nativePresentation Center.Native.v₁ Center.Native.γ_v₁;
Pstar = MarkedLatticeExtension.gauge P (P.mark 0) ∧
  Pstar.mark 0 = 0 ∧
    Pstar.eta Center.Native.a₁ = 0 ∧
      ↑(P.eta Center.Native.a₁) = ![0, 6, -6, -2] ∧ ↑(P.eta Center.Native.a₂) = ![0, 0, -6, 3]
Center.Native.Algebra.native_gauge_comparison : ∀ (s : Center.Native.Λ) (hs : Center.Native.γ s = 1)
  (t : ↥Center.Native.γ.ker) (hs' : Center.Native.γ (s + ↑t) = 1),
  Center.Native.Algebra.nativePresentation (s + ↑t) hs' =
      MarkedLatticeExtension.gauge (Center.Native.Algebra.nativePresentation s hs) t ∧
    (MarkedLatticeExtension.gaugeMap t).trans (Center.Native.Algebra.nativeReconstruction (s + ↑t) hs').totalEquiv =
      (Center.Native.Algebra.nativeReconstruction s hs).totalEquiv
=== B41 (8)
Center.Native.Algebra.nativeNLambda : Module.End ℤ Center.Native.Λ
Center.Native.Algebra.native_squareZero_facts : Center.Native.Algebra.nativeNLambda *
      Center.Native.Algebra.nativeNLambda =
    0 ∧
  LinearMap.ker Center.Native.Algebra.nativeNLambda = LinearMap.range Center.Native.Algebra.nativeNLambda ∧
    LinearMap.range Center.Native.Algebra.nativeNLambda = Submodule.span ℤ {Center.Native.ew, Center.Native.eδ} ∧
      Center.Native.γ ∘ₗ Center.Native.Algebra.nativeNLambda = 0
Center.Native.Algebra.nativeSquareZeroEquiv : (Center.Native.Λ ⧸
    LinearMap.range Center.Native.Algebra.nativeNLambda) ≃ₗ[ℤ]
  ↥(LinearMap.range Center.Native.Algebra.nativeNLambda)
Center.Native.Algebra.nativeQuotientCoordinates : (Center.Native.Λ ⧸
    LinearMap.range Center.Native.Algebra.nativeNLambda) ≃ₗ[ℤ]
  Fin 2 → ℤ
Center.Native.Algebra.nativeImageCoordinates : ↥(LinearMap.range Center.Native.Algebra.nativeNLambda) ≃ₗ[ℤ] Fin 2 → ℤ
Center.Native.Algebra.native_squareZero_coordinates : (∀ (x : Center.Native.Λ),
    Center.Native.Algebra.nativeQuotientCoordinates ((LinearMap.range Center.Native.Algebra.nativeNLambda).mkQ x) =
      ![x 0, x 1]) ∧
  (∀ (x : ↥(LinearMap.range Center.Native.Algebra.nativeNLambda)),
      Center.Native.Algebra.nativeImageCoordinates x = ![↑x 2, ↑x 3]) ∧
    (∀ (x : Center.Native.Λ),
        ↑(Center.Native.Algebra.nativeSquareZeroEquiv ((LinearMap.range Center.Native.Algebra.nativeNLambda).mkQ x)) =
          Center.Native.Algebra.nativeNLambda x) ∧
      ∀ (x : Center.Native.Λ ⧸ LinearMap.range Center.Native.Algebra.nativeNLambda),
        Center.Native.Algebra.nativeImageCoordinates (Center.Native.Algebra.nativeSquareZeroEquiv x) =
          Center.Native.B₀.mulVec (Center.Native.Algebra.nativeQuotientCoordinates x)
Center.Native.Algebra.nativeSquareZeroCharacter : Center.Native.Λ ⧸
    LinearMap.range Center.Native.Algebra.nativeNLambda →ₗ[ℤ]
  ℤ
Center.Native.Algebra.native_squareZero_character_exact : Function.Surjective
    ⇑Center.Native.Algebra.nativeSquareZeroCharacter ∧
  Center.Native.Algebra.nativeSquareZeroCharacter.ker =
      Submodule.map (LinearMap.range Center.Native.Algebra.nativeNLambda).mkQ Center.Native.γ.ker ∧
    ∀ (x : Center.Native.Λ),
      Center.Native.Algebra.nativeSquareZeroCharacter ((LinearMap.range Center.Native.Algebra.nativeNLambda).mkQ x) =
        Center.Native.γ x
=== B43 (21)
Center.Native.Algebra.MappingTorusTranslations.integerLattice : Submodule ℤ (Fin 4 → ℝ)
Center.Native.Algebra.MappingTorusTranslations.mem_integerLattice : ∀ (x : Fin 4 → ℝ),
  x ∈ Center.Native.Algebra.MappingTorusTranslations.integerLattice ↔ ∃ (z : Fin 4 → ℤ), ∀ (i : Fin 4), x i = ↑(z i)
Center.Native.Algebra.MappingTorusTranslations.realMonodromy : (Fin 4 → ℝ) ≃L[ℝ] Fin 4 → ℝ
Center.Native.Algebra.MappingTorusTranslations.realMonodromy_apply : ∀ (x : Fin 4 → ℝ),
  Center.Native.Algebra.MappingTorusTranslations.realMonodromy x = Center.Native.M₀ℝ.mulVec x
Center.Native.Algebra.MappingTorusTranslations.integralMonodromy : ↥Center.Native.Algebra.MappingTorusTranslations.integerLattice ≃ₗ[ℤ]
  ↥Center.Native.Algebra.MappingTorusTranslations.integerLattice
Center.Native.Algebra.MappingTorusTranslations.integralMonodromy_apply : ∀
  (x : ↥Center.Native.Algebra.MappingTorusTranslations.integerLattice),
  ↑(Center.Native.Algebra.MappingTorusTranslations.integralMonodromy x) =
    Center.Native.Algebra.MappingTorusTranslations.realMonodromy ↑x
Center.Native.Algebra.MappingTorusTranslations.nativeData : MappingTorus.LatticeModel.Data (Fin 4 → ℝ)
Center.Native.Algebra.MappingTorusTranslations.nativeDiscrete : DiscreteTopology
  ↥Center.Native.Algebra.MappingTorusTranslations.integerLattice
Center.Native.Algebra.MappingTorusTranslations.nativeFull : IsZLattice ℝ
  Center.Native.Algebra.MappingTorusTranslations.integerLattice
Center.Native.Algebra.MappingTorusTranslations.latticeCoordinates : (Fin 4 → ℤ) ≃ₗ[ℤ]
  ↥Center.Native.Algebra.MappingTorusTranslations.integerLattice
Center.Native.Algebra.MappingTorusTranslations.latticeCoordinates_apply : ∀ (z : Fin 4 → ℤ) (i : Fin 4),
  ↑(Center.Native.Algebra.MappingTorusTranslations.latticeCoordinates z) i = ↑(z i)
Center.Native.Algebra.MappingTorusTranslations.image_coordinates : ∀
  (x : ↥Center.Native.Algebra.MappingTorusTranslations.integerLattice),
  x ∈ Center.Native.Algebra.MappingTorusTranslations.nativeData.image ↔ ↑x 0 = 0 ∧ ↑x 1 = 0
Center.Native.Algebra.MappingTorusTranslations.coinvariantCoordinates : Center.Native.Algebra.MappingTorusTranslations.nativeData.Coinvariants ≃+
  ℤ × ℤ
Center.Native.Algebra.MappingTorusTranslations.coinvariantCoordinates_mk : ∀ (z : Fin 4 → ℤ),
  Center.Native.Algebra.MappingTorusTranslations.coinvariantCoordinates
      (Center.Native.Algebra.MappingTorusTranslations.nativeData.image.mkQ
        (Center.Native.Algebra.MappingTorusTranslations.latticeCoordinates z)) =
    (z 0, z 1)
Center.Native.Algebra.MappingTorusTranslations.nativeTranslation : ↥Center.Native.Algebra.MappingTorusTranslations.nativeData.Section →
  Center.Native.MappingTorus ≃ₜ Center.Native.MappingTorus
Center.Native.Algebra.MappingTorusTranslations.native_classification : ∀
  (f g : ↥Center.Native.Algebra.MappingTorusTranslations.nativeData.Section),
  Center.Native.Algebra.MappingTorusTranslations.coinvariantCoordinates
        (Center.Native.Algebra.MappingTorusTranslations.nativeData.defect f) =
      Center.Native.Algebra.MappingTorusTranslations.coinvariantCoordinates
        (Center.Native.Algebra.MappingTorusTranslations.nativeData.defect g) ↔
    Center.Native.Algebra.MappingTorusTranslations.nativeData.Isotopic (g - f) 0
Center.Native.Algebra.MappingTorusTranslations.native_smooth_classification : ∀
  (f g : ↥Center.Native.Algebra.MappingTorusTranslations.nativeData.Section),
  ContMDiff (modelWithCornersSelf ℝ ℝ) (modelWithCornersSelf ℝ (Fin 4 → ℝ)) ↑⊤ ⇑↑f →
    ContMDiff (modelWithCornersSelf ℝ ℝ) (modelWithCornersSelf ℝ (Fin 4 → ℝ)) ↑⊤ ⇑↑g →
      (Center.Native.Algebra.MappingTorusTranslations.coinvariantCoordinates
            (Center.Native.Algebra.MappingTorusTranslations.nativeData.defect f) =
          Center.Native.Algebra.MappingTorusTranslations.coinvariantCoordinates
            (Center.Native.Algebra.MappingTorusTranslations.nativeData.defect g) ↔
        Center.Native.Algebra.MappingTorusTranslations.nativeData.SmoothIsotopic (g - f) 0)
Center.Native.Algebra.MappingTorusTranslations.nativeTotalChartedSpace : ChartedSpace ((Fin 4 → ℝ) × ℝ)
  (Center.Native.Algebra.MappingTorusTranslations.nativeData.Total Center.Native.paperData.cuspShift)
Center.Native.Algebra.MappingTorusTranslations.nativeChartedSpace : ChartedSpace ((Fin 4 → ℝ) × ℝ)
  Center.Native.MappingTorus
Center.Native.Algebra.MappingTorusTranslations.native_chart_compatibility : (IsLocalDiffeomorph
    (modelWithCornersSelf ℝ ((Fin 4 → ℝ) × ℝ)) (modelWithCornersSelf ℝ ((Fin 4 → ℝ) × ℝ)) ↑⊤
    fun (p : (Fin 4 → ℝ) × ℝ) => Quotient.mk'' (Center.Native.toTorus p.1, p.2)) ∧
  ContMDiff (modelWithCornersSelf ℝ ((Fin 4 → ℝ) × ℝ)) (modelWithCornersSelf ℝ ((Fin 4 → ℝ) × ℝ)) ↑⊤
      ⇑Center.Native.Algebra.MappingTorusTranslations.nativeHomeomorph ∧
    ContMDiff (modelWithCornersSelf ℝ ((Fin 4 → ℝ) × ℝ)) (modelWithCornersSelf ℝ ((Fin 4 → ℝ) × ℝ)) ↑⊤
      ⇑Center.Native.Algebra.MappingTorusTranslations.nativeHomeomorph.symm
Center.Native.Algebra.MappingTorusTranslations.nativeTranslation_smooth : ∀
  (f : ↥Center.Native.Algebra.MappingTorusTranslations.nativeData.Section),
  ContMDiff (modelWithCornersSelf ℝ ℝ) (modelWithCornersSelf ℝ (Fin 4 → ℝ)) ↑⊤ ⇑↑f →
    ContMDiff (modelWithCornersSelf ℝ ((Fin 4 → ℝ) × ℝ)) (modelWithCornersSelf ℝ ((Fin 4 → ℝ) × ℝ)) ↑⊤
        ⇑(Center.Native.Algebra.MappingTorusTranslations.nativeTranslation f) ∧
      ContMDiff (modelWithCornersSelf ℝ ((Fin 4 → ℝ) × ℝ)) (modelWithCornersSelf ℝ ((Fin 4 → ℝ) × ℝ)) ↑⊤
        ⇑(Center.Native.Algebra.MappingTorusTranslations.nativeTranslation f).symm
=== B44 (9)
Center.Native.Algebra.MappingTorusTranslations.fibreCoordinates : Center.Native.Algebra.MappingTorusTranslations.nativeData.Fibre ≃ₜ+
  Center.Native.Torus 4
Center.Native.Algebra.MappingTorusTranslations.fibreCoordinates_mk : ∀ (x : Fin 4 → ℝ),
  Center.Native.Algebra.MappingTorusTranslations.fibreCoordinates
      (Center.Native.Algebra.MappingTorusTranslations.integerLattice.mkQ x) =
    Center.Native.toTorus x
Center.Native.Algebra.MappingTorusTranslations.nativeHomeomorph : Center.Native.Algebra.MappingTorusTranslations.nativeData.Total
    Center.Native.paperData.cuspShift ≃ₜ
  Center.Native.MappingTorus
Center.Native.Algebra.MappingTorusTranslations.nativeHomeomorph_mk : ∀
  (x : Center.Native.Algebra.MappingTorusTranslations.nativeData.Fibre) (s : ℝ),
  Center.Native.Algebra.MappingTorusTranslations.nativeHomeomorph
      (Center.Native.Algebra.MappingTorusTranslations.nativeData.point Center.Native.paperData.cuspShift x s) =
    Quotient.mk'' (Center.Native.Algebra.MappingTorusTranslations.fibreCoordinates x, s)
Center.Native.Algebra.MappingTorusTranslations.shearSection : ℤ →
  ↥Center.Native.Algebra.MappingTorusTranslations.nativeData.Section
Center.Native.Algebra.MappingTorusTranslations.shearSection_apply : ∀ (l : ℤ) (s : ℝ),
  ↑(Center.Native.Algebra.MappingTorusTranslations.shearSection l) s =
    Center.Native.Algebra.MappingTorusTranslations.integerLattice.mkQ (Center.Native.shearVector l s)
Center.Native.Algebra.MappingTorusTranslations.shear_polynomial : ∀ (l : ℤ) (s : ℝ),
  Center.Native.shearVector l s =
    MappingTorus.LatticeModel.Data.polynomial Center.Native.Algebra.MappingTorusTranslations.realMonodromy
      (fun (i : Fin 4) => ↑((l • Center.Native.eγ) i)) s
Center.Native.Algebra.MappingTorusTranslations.native_shear_agreement : ∀ (l : ℤ)
  (z : Center.Native.Algebra.MappingTorusTranslations.nativeData.Total Center.Native.paperData.cuspShift),
  Center.Native.Algebra.MappingTorusTranslations.nativeHomeomorph
      ((Center.Native.Algebra.MappingTorusTranslations.nativeData.translation Center.Native.paperData.cuspShift
          (Center.Native.Algebra.MappingTorusTranslations.shearSection l))
        z) =
    (Center.Native.cuspShearHomeo l) (Center.Native.Algebra.MappingTorusTranslations.nativeHomeomorph z)
Center.Native.Algebra.MappingTorusTranslations.shear_full_class : ∀ (l : ℤ),
  Center.Native.Algebra.MappingTorusTranslations.coinvariantCoordinates
      (Center.Native.Algebra.MappingTorusTranslations.nativeData.defect
        (Center.Native.Algebra.MappingTorusTranslations.shearSection l)) =
    (l, 0)
=== B51 (16)
@Glue.reparamHomeomorph : {B : Type u_1} →
  {O : Type u_2} →
    {C : Type u_3} →
      [inst : TopologicalSpace B] →
        [inst_1 : TopologicalSpace O] →
          [inst_2 : TopologicalSpace C] →
            (e : B → O) → (f : B → C) → (s : B ≃ₜ B) → Glue e (f ∘ ⇑s.symm) ≃ₜ Glue (e ∘ ⇑s) f
@Glue.reparam_forward : ∀ {B : Type u_1} {O : Type u_2} {C : Type u_3} [inst : TopologicalSpace B] [TopologicalSpace O]
  [TopologicalSpace C] (e : B → O) (f : B → C) (s : B ≃ₜ B) (q : B),
  Glue.inr e (f ∘ ⇑s.symm) (f q) = Glue.inl e (f ∘ ⇑s.symm) (e (s q))
@Glue.reparamHomeomorph_inl : ∀ {B : Type u_1} {O : Type u_2} {C : Type u_3} [inst : TopologicalSpace B]
  [inst_1 : TopologicalSpace O] [inst_2 : TopologicalSpace C] (e : B → O) (f : B → C) (s : B ≃ₜ B) (x : O),
  (Glue.reparamHomeomorph e f s) (Glue.inl e (f ∘ ⇑s.symm) x) = Glue.inl (e ∘ ⇑s) f x
@Glue.reparamHomeomorph_inr : ∀ {B : Type u_1} {O : Type u_2} {C : Type u_3} [inst : TopologicalSpace B]
  [inst_1 : TopologicalSpace O] [inst_2 : TopologicalSpace C] (e : B → O) (f : B → C) (s : B ≃ₜ B) (x : C),
  (Glue.reparamHomeomorph e f s) (Glue.inr e (f ∘ ⇑s.symm) x) = Glue.inr (e ∘ ⇑s) f x
Center.Native.Algebra.MappingTorusTranslations.native_untwisting_polynomial : ∀ (s : ℝ),
  Center.Native.ToricCap.isotopy s =
    -MappingTorus.LatticeModel.Data.polynomial Center.Native.Algebra.MappingTorusTranslations.realMonodromy
        Center.Native.paperData.cuspShift s
Center.Native.Algebra.MappingTorusTranslations.native_affineParam : ∀ (x : Fin 4 → ℝ) (s r : ℝ),
  Center.Native.ToricCap.affineParam (x, s, r) =
    Center.Native.ToricCap.param
      (x -
          MappingTorus.LatticeModel.Data.polynomial Center.Native.Algebra.MappingTorusTranslations.realMonodromy
            Center.Native.paperData.cuspShift s,
        s, r)
Center.Native.Algebra.MappingTorusTranslations.forward_attachment : ∀ (D : Center.Native.CuspCapData) (l : ℤ)
  (q : Center.Native.MappingTorus × ↑Center.Native.Collar),
  D.capInclusion l (D.collar q) = D.inclusion l (D.cuspEnd (Center.Native.cuspShear l q.1, q.2)) ∧
    Center.Native.Algebra.MappingTorusTranslations.coinvariantCoordinates
        (Center.Native.Algebra.MappingTorusTranslations.nativeData.defect
          (Center.Native.Algebra.MappingTorusTranslations.shearSection l)) =
      (l, 0)
Center.Native.CuspCapData.shearedCollar : (D : Center.Native.CuspCapData) →
  ℤ → Center.Native.MappingTorus × ↑Center.Native.Collar → D.Cap
Center.Native.CuspCapData.Glued : Center.Native.CuspCapData → ℤ → Type
Center.Native.CuspCapData.inclusion : (D : Center.Native.CuspCapData) → (ℓ : ℤ) → Center.Native.OpenCenter → D.Glued ℓ
Center.Native.CuspCapData.capInclusion : (D : Center.Native.CuspCapData) → (ℓ : ℤ) → D.Cap → D.Glued ℓ
Center.Native.CuspCapData.capInclusion_collar : ∀ (D : Center.Native.CuspCapData) (ℓ : ℤ)
  (q : Center.Native.MappingTorus × ↑Center.Native.Collar),
  D.capInclusion ℓ (D.collar q) = D.inclusion ℓ (D.cuspEnd (Center.Native.cuspShear ℓ q.1, q.2))
Center.Native.CuspCapData.projection : (D : Center.Native.CuspCapData) → (ℓ : ℤ) → D.Glued ℓ → Center.Native.CompactBase
Center.Native.CuspCapData.projection_inclusion : ∀ (D : Center.Native.CuspCapData) (ℓ : ℤ)
  (x : Center.Native.OpenCenter), D.projection ℓ (D.inclusion ℓ x) = ↑(Center.Native.baseProjection x)
Center.Native.CuspCapData.projection_capInclusion : ∀ (D : Center.Native.CuspCapData) (ℓ : ℤ) (y : D.Cap),
  D.projection ℓ (D.capInclusion ℓ y) = D.capProjection y
Center.Native.CuspCapData.continuous_projection : ∀ (D : Center.Native.CuspCapData) (ℓ : ℤ), Continuous (D.projection ℓ)
=== B29 (1, K3 N34 supplier)
@EquivariantAffine.preciseSlices_of_proper : ∀ {G : Type u_1} [inst : Group G] {U : Type u_2}
  [inst_1 : TopologicalSpace U] [inst_2 : MulAction G U] [inst_3 : TopologicalSpace G] [DiscreteTopology G]
  [ProperSMul G U] [T2Space U] [LocallyCompactSpace U], EquivariantAffine.PreciseSlices G U
```
