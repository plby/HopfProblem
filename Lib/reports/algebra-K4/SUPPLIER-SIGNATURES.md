# Actual supplier signatures at the implementation head

Every declaration of every external supplier record quoted in the frozen ledger
(SHA-256 `e254a2333f1f85ff67cd18701dc27abe4121434c39a8871c4bf73b68be983e91`) was elaborated from its
quoted signature as a scratch alias and its type compared, by definitional equality, with the type of
the actual constant at branch base `736d89df` (`import Lib`, `import Center`). Supplier blocks compared:
119 (K1 42, K2 36, K3 41); declarations compared: 664;
result: 664 `TYPE MATCH`, 0 `TYPE MISMATCH`, 0 elaboration errors. Structures are compared
through their constructors and projections. Supplier names quoted only in aggregate output inventories
were additionally resolved by `#check @` (all resolve).

The verbatim HEAD types follow (universe metavariables printed as `?u`).

```text
TYPE MATCH MarkedLatticeExtension.Aut : (K : Type ?u.2) → [AddCommGroup K] → Type ?u.2
TYPE MATCH MarkedLatticeExtension.kernelAction : {G L : Type ?u.2} →
  [inst : Group G] →
    [inst_1 : AddCommGroup L] →
      (A : G →* Aut L) → (gamma : L →+ ℤ) → (∀ (g : G) (x : L), gamma ((A g) x) = gamma x) → G →* Aut ↥gamma.ker
TYPE MATCH MarkedLatticeExtension.kernelAction_apply : ∀ {G L : Type ?u.2} [inst : Group G] [inst_1 : AddCommGroup L]
  (A : G →* Aut L) (gamma : L →+ ℤ) (h : ∀ (g : G) (x : L), gamma ((A g) x) = gamma x) (g : G) (k : ↥gamma.ker),
  ↑(((kernelAction A gamma h) g) k) = (A g) ↑k
TYPE MATCH MarkedLatticeExtension.splitEquiv : {G K L I : Type ?u.2} →
  [inst : Group G] →
    [inst_1 : AddCommGroup K] →
      [inst_2 : AddCommGroup L] → (E : MarkedExtension G K L I) → (s : L) → E.rightHom s = 1 → K × ℤ ≃+ L
TYPE MATCH MarkedLatticeExtension.splitEquiv_apply : ∀ {G K L I : Type ?u.2} [inst : Group G] [inst_1 : AddCommGroup K]
  [inst_2 : AddCommGroup L] (E : MarkedExtension G K L I) (s : L) (hs : E.rightHom s = 1) (k : K) (n : ℤ),
  (splitEquiv E s hs) (k, n) = E.inl k + n • s
TYPE MATCH MarkedLatticeExtension.splitEquiv_symm : ∀ {G K L I : Type ?u.2} [inst : Group G] [inst_1 : AddCommGroup K]
  [inst_2 : AddCommGroup L] (E : MarkedExtension G K L I) (s : L) (hs : E.rightHom s = 1) (x : L),
  ((splitEquiv E s hs).symm x).2 = E.rightHom x ∧ E.inl ((splitEquiv E s hs).symm x).1 = x - E.rightHom x • s
TYPE MATCH MarkedLatticeExtension.kernel_lattice : ∀ {G K L I : Type ?u.2} [inst : Group G] [inst_1 : AddCommGroup K]
  [inst_2 : AddCommGroup L] (E : MarkedExtension G K L I) [Module.Free ℤ L] [Module.Finite ℤ L],
  Module.Free ℤ K ∧ Module.Finite ℤ K ∧ Module.finrank ℤ L = Module.finrank ℤ K + 1
TYPE MATCH MarkedLatticeExtension.extract : {G K L I : Type ?u.2} →
  [inst : Group G] →
    [inst_1 : AddCommGroup K] →
      [inst_2 : AddCommGroup L] → (E : MarkedExtension G K L I) → (s : L) → E.rightHom s = 1 → Presentation G K I
TYPE MATCH MarkedLatticeExtension.extract_equations : ∀ {G K L I : Type ?u.2} [inst : Group G] [inst_1 : AddCommGroup K]
  [inst_2 : AddCommGroup L] (E : MarkedExtension G K L I) (s : L) (hs : E.rightHom s = 1),
  (∀ (g : G), E.inl ((extract E s hs).eta g) = (E.A g) s - s) ∧
    (∀ (i : I), E.inl ((extract E s hs).mark i) = E.mark i - E.rightHom (E.mark i) • s) ∧
      (extract E s hs).eta 1 = 0 ∧
        (∀ (g : G), (extract E s hs).eta g⁻¹ = -(E.R g⁻¹) ((extract E s hs).eta g)) ∧
          ∀ (g : G) (k : K) (n : ℤ),
            (splitEquiv E s hs).symm ((E.A g) ((splitEquiv E s hs) (k, n))) =
              ((E.R g) k + n • (extract E s hs).eta g, n)
TYPE MATCH MarkedLatticeExtension.extract_charge : ∀ {G K L I : Type ?u.2} [inst : Group G] [inst_1 : AddCommGroup K]
  [inst_2 : AddCommGroup L] (E : MarkedExtension G K L I) (s : L) (hs : E.rightHom s = 1) (i : I),
  (extract E s hs).charge i = E.rightHom (E.mark i)
TYPE MATCH MarkedLatticeExtension.triangular : {K : Type ?u.2} → [inst : AddCommGroup K] → Aut K → K → Aut (K × ℤ)
TYPE MATCH MarkedLatticeExtension.reconstruct : {G K I : Type ?u.2} →
  [inst : Group G] → [inst_1 : AddCommGroup K] → Presentation G K I → MarkedExtension G K (K × ℤ) I
TYPE MATCH MarkedLatticeExtension.reconstruct_apply : ∀ {G K I : Type ?u.2} [inst : Group G] [inst_1 : AddCommGroup K]
  (P : Presentation G K I) (g : G) (x : K × ℤ), ((reconstruct P).A g) x = ((P.R g) x.1 + x.2 • P.eta g, x.2)
TYPE MATCH MarkedLatticeExtension.reconstruct_lattice : ∀ {K : Type ?u.2} [inst : AddCommGroup K] [Module.Free ℤ K]
  [Module.Finite ℤ K], Module.Free ℤ (K × ℤ) ∧ Module.Finite ℤ (K × ℤ)
TYPE MATCH MarkedLatticeExtension.triangular_apply : ∀ {K : Type ?u.2} [inst : AddCommGroup K] (A : Aut K) (eta : K)
  (x : K × ℤ), (triangular A eta) x = (A x.1 + x.2 • eta, x.2)
TYPE MATCH MarkedLatticeExtension.triangular_symm_apply : ∀ {K : Type ?u.2} [inst : AddCommGroup K] (A : Aut K)
  (eta : K) (x : K × ℤ), (LinearEquiv.symm (triangular A eta)) x = ((LinearEquiv.symm A) (x.1 - x.2 • eta), x.2)
TYPE MATCH MarkedLatticeExtension.reconstruct_data : ∀ {G K I : Type ?u.2} [inst : Group G] [inst_1 : AddCommGroup K]
  (P : Presentation G K I) (k : K) (x : K × ℤ) (i : I),
  (reconstruct P).inl k = (k, 0) ∧ (reconstruct P).rightHom x = x.2 ∧ (reconstruct P).mark i = (P.mark i, P.charge i)
TYPE MATCH MarkedLatticeExtension.reconstructionIso : {G K L I : Type ?u.2} →
  [inst : Group G] →
    [inst_1 : AddCommGroup K] →
      [inst_2 : AddCommGroup L] →
        (E : MarkedExtension G K L I) → (s : L) → (hs : E.rightHom s = 1) → MarkedIso (reconstruct (extract E s hs)) E
TYPE MATCH MarkedLatticeExtension.extract_reconstruct : ∀ {G K I : Type ?u.2} [inst : Group G] [inst_1 : AddCommGroup K]
  (P : Presentation G K I), extract (reconstruct P) (0, 1) ⋯ = P
TYPE MATCH MarkedLatticeExtension.gauge : {G K I : Type ?u.2} →
  [inst : Group G] → [inst_1 : AddCommGroup K] → Presentation G K I → K → Presentation G K I
TYPE MATCH MarkedLatticeExtension.gaugeMap : {K : Type ?u.2} → [inst : AddCommGroup K] → K → K × ℤ ≃+ K × ℤ
TYPE MATCH MarkedLatticeExtension.gaugeIso : {G K I : Type ?u.2} →
  [inst : Group G] →
    [inst_1 : AddCommGroup K] → (P : Presentation G K I) → (t : K) → MarkedIso (reconstruct P) (reconstruct (gauge P t))
TYPE MATCH MarkedLatticeExtension.splitting_change : ∀ {G K L I : Type ?u.2} [inst : Group G] [inst_1 : AddCommGroup K]
  [inst_2 : AddCommGroup L] (E : MarkedExtension G K L I) (s : L) (hs : E.rightHom s = 1) (t : K),
  ∃ (hs' : E.rightHom (s + E.inl t) = 1),
    extract E (s + E.inl t) hs' = gauge (extract E s hs) t ∧
      (gaugeMap t).trans (splitEquiv E (s + E.inl t) hs') = splitEquiv E s hs
TYPE MATCH MarkedLatticeExtension.splitting_torsor : ∀ {G K L I : Type ?u.2} [inst : Group G] [inst_1 : AddCommGroup K]
  [inst_2 : AddCommGroup L] (E : MarkedExtension G K L I) (s : L),
  E.rightHom s = 1 → ∀ (s' : L), E.rightHom s' = 1 → ∃! t, s' = s + E.inl t
TYPE MATCH MarkedLatticeExtension.gauge_data : ∀ {G K I : Type ?u.2} [inst : Group G] [inst_1 : AddCommGroup K]
  (P : Presentation G K I) (t : K) (g : G) (i : I),
  (gauge P t).R = P.R ∧
    (gauge P t).eta g = P.eta g + ((P.R g) t - t) ∧
      (gauge P t).mark i = P.mark i - P.charge i • t ∧ (gauge P t).charge i = P.charge i
TYPE MATCH MarkedLatticeExtension.gaugeMap_apply : ∀ {K : Type ?u.2} [inst : AddCommGroup K] (t : K) (x : K × ℤ),
  (gaugeMap t) x = (x.1 - x.2 • t, x.2)
TYPE MATCH MarkedLatticeExtension.comparisonMap : {K : Type ?u.2} →
  [inst : AddCommGroup K] → {K' : Type ?u.2} → [inst_1 : AddCommGroup K'] → K ≃+ K' → K' → K × ℤ ≃+ K' × ℤ
TYPE MATCH MarkedLatticeExtension.comparisonIso : {G K I : Type ?u.2} →
  [inst : Group G] →
    [inst_1 : AddCommGroup K] →
      {K' : Type ?u.2} →
        [inst_2 : AddCommGroup K'] →
          {P : Presentation G K I} →
            {P' : Presentation G K' I} → PresentationIso P P' → MarkedIso (reconstruct P) (reconstruct P')
TYPE MATCH MarkedLatticeExtension.comparison_coherence : ∀ {K : Type ?u.2} [inst : AddCommGroup K] {K' K'' : Type ?u.2}
  [inst_1 : AddCommGroup K'] [inst_2 : AddCommGroup K''] (f : K ≃+ K') (f' : K' ≃+ K'') (t : K') (t' : K''),
  (comparisonMap f t).trans (comparisonMap f' t') = comparisonMap (f.trans f') (f' t + t') ∧
    (comparisonMap f t).symm = comparisonMap f.symm (-f.symm t) ∧
      comparisonMap (AddEquiv.refl K) 0 = AddEquiv.refl (K × ℤ)
TYPE MATCH MarkedLatticeExtension.gauge_coherence : ∀ {G K I : Type ?u.2} [inst : Group G] [inst_1 : AddCommGroup K]
  (P : Presentation G K I) (t t' : K),
  gauge (gauge P t) t' = gauge P (t + t') ∧ gauge P 0 = P ∧ (gaugeMap t).trans (gaugeMap t') = gaugeMap (t + t')
TYPE MATCH MarkedLatticeExtension.comparisonMap_apply : ∀ {K : Type ?u.2} [inst : AddCommGroup K] {K' : Type ?u.2}
  [inst_1 : AddCommGroup K'] (f : K ≃+ K') (t : K') (x : K × ℤ), (comparisonMap f t) x = (f x.1 - x.2 • t, x.2)
TYPE MATCH MarkedLatticeExtension.presentationGroupoid : {G I : Type ?u.3} →
  [inst : Group G] → Groupoid (PresentationObject G I)
TYPE MATCH MarkedLatticeExtension.extensionGroupoid : {G I : Type ?u.3} →
  [inst : Group G] → Groupoid (ExtensionObject G I)
TYPE MATCH MarkedLatticeExtension.reconstructionFunctor : {G I : Type ?u.2} →
  [inst : Group G] → PresentationObject G I ⥤ ExtensionObject G I
TYPE MATCH MarkedLatticeExtension.reconstructionEquivalence : {G I : Type ?u.2} →
  [inst : Group G] → PresentationObject G I ≌ ExtensionObject G I
TYPE MATCH MarkedLatticeExtension.reconstructionEquivalence_functor : ∀ {G I : Type ?u.2} [inst : Group G],
  reconstructionEquivalence.functor = reconstructionFunctor
TYPE MATCH MarkedLatticeExtension.all_isomorphisms : {G K I : Type ?u.2} →
  [inst : Group G] →
    [inst_1 : AddCommGroup K] →
      {K' : Type ?u.2} →
        [inst_2 : AddCommGroup K'] →
          (P : Presentation G K I) →
            (P' : Presentation G K' I) → PresentationIso P P' ≃ MarkedIso (reconstruct P) (reconstruct P')
TYPE MATCH MarkedLatticeExtension.all_isomorphisms_apply : ∀ {G K I : Type ?u.2} [inst : Group G]
  [inst_1 : AddCommGroup K] {K' : Type ?u.2} [inst_2 : AddCommGroup K'] (P : Presentation G K I)
  (P' : Presentation G K' I) (c : PresentationIso P P'), (all_isomorphisms P P') c = comparisonIso c
TYPE MATCH MarkedLatticeExtension.restrictPresentation : {G K I : Type ?u.2} →
  [inst : Group G] →
    [inst_1 : AddCommGroup K] →
      {G' I' : Type ?u.2} → [inst_2 : Group G'] → (G' →* G) → (I' → I) → Presentation G K I → Presentation G' K I'
TYPE MATCH MarkedLatticeExtension.restrict_gauge : ∀ {G K I : Type ?u.2} [inst : Group G] [inst_1 : AddCommGroup K]
  {G' I' : Type ?u.2} [inst_2 : Group G'] (phi : G' →* G) (j : I' → I) (P : Presentation G K I) (t : K),
  restrictPresentation phi j (gauge P t) = gauge (restrictPresentation phi j P) t
TYPE MATCH MarkedLatticeExtension.fixed_ends_iso_iff : ∀ {G K I : Type ?u.2} [inst : Group G] [inst_1 : AddCommGroup K]
  (P P' : Presentation G K I), (∃ e, e.kernelEquiv = AddEquiv.refl K) ↔ ∃ t, P' = gauge P t
TYPE MATCH MarkedLatticeExtension.presentation_groupoid_composition : ∀ {G I : Type ?u.2} [inst : Group G]
  (P P' P'' : PresentationObject G I) (f : P ⟶ P') (g : P' ⟶ P''),
  (f ≫ g).kernelEquiv = f.kernelEquiv.trans g.kernelEquiv ∧
    (f ≫ g).shift = g.kernelEquiv f.shift + g.shift ∧ (𝟙 P).kernelEquiv = AddEquiv.refl P.carrier ∧ (𝟙 P).shift = 0
TYPE MATCH MarkedLatticeExtension.extension_groupoid_composition : ∀ {G I : Type ?u.2} [inst : Group G]
  (E E' E'' : ExtensionObject G I) (f : E ⟶ E') (g : E' ⟶ E''),
  (f ≫ g).totalEquiv = f.totalEquiv.trans g.totalEquiv ∧
    (f ≫ g).kernelEquiv = f.kernelEquiv.trans g.kernelEquiv ∧ (𝟙 E).totalEquiv = AddEquiv.refl E.total
TYPE MATCH MarkedLatticeExtension.reconstructionFunctor_obj : ∀ {G I : Type ?u.2} [inst : Group G]
  (P : PresentationObject G I), (reconstructionFunctor.obj P).data = reconstruct P.data
TYPE MATCH MarkedLatticeExtension.reconstructionFunctor_map : ∀ {G I : Type ?u.2} [inst : Group G]
  {P P' : PresentationObject G I} (f : P ⟶ P'), reconstructionFunctor.map f = comparisonIso f
TYPE MATCH MarkedLatticeExtension.restrict_reconstruct_data : ∀ {G K I : Type ?u.2} [inst : Group G]
  [inst_1 : AddCommGroup K] {G' I' : Type ?u.2} [inst_2 : Group G'] (phi : G' →* G) (j : I' → I)
  (P : Presentation G K I) (g : G') (x : K × ℤ) (i : I'),
  ((reconstruct (restrictPresentation phi j P)).A g) x = ((reconstruct P).A (phi g)) x ∧
    (reconstruct (restrictPresentation phi j P)).mark i = (reconstruct P).mark (j i)
TYPE MATCH MarkedLatticeExtension.cocycles : {G K : Type ?u.2} →
  [inst : Group G] → [inst_1 : AddCommGroup K] → (G →* Aut K) → AddSubgroup (G → K)
TYPE MATCH MarkedLatticeExtension.coboundary : {G K : Type ?u.2} →
  [inst : Group G] → [inst_1 : AddCommGroup K] → (R : G →* Aut K) → K →+ ↥(cocycles R)
TYPE MATCH MarkedLatticeExtension.H1 : {G K : Type ?u.2} →
  [inst : Group G] → [inst_1 : AddCommGroup K] → (G →* Aut K) → Type ?u.2
TYPE MATCH MarkedLatticeExtension.markedStabilizer : {G K I : Type ?u.2} →
  [inst : Group G] → [inst_1 : AddCommGroup K] → Presentation G K I → AddSubgroup K
TYPE MATCH MarkedLatticeExtension.automorphismParameters : {G K I : Type ?u.2} →
  [inst : Group G] →
    [inst_1 : AddCommGroup K] →
      (P : Presentation G K I) → { e // e.kernelEquiv = AddEquiv.refl K } ≃ ↥(markedStabilizer P)
TYPE MATCH MarkedLatticeExtension.equivariant_splitting_iff : ∀ {G K L I : Type ?u.2} [inst : Group G]
  [inst_1 : AddCommGroup K] [inst_2 : AddCommGroup L] (E : MarkedExtension G K L I) (s : L) (hs : E.rightHom s = 1),
  (∃ s', E.rightHom s' = 1 ∧ ∀ (g : G), (E.A g) s' = s') ↔ ∃ t, ∀ (g : G), (extract E s hs).eta g = (E.R g) t - t
TYPE MATCH MarkedLatticeExtension.raw_mark_counterexample : (-0 + 1 * 0, 1) = (0, 1) ∧
  (-0 + 1 * -2, 1) ≠ (0, 1) ∧ (- -1 + 1 * -2, 1) = (-1, 1)
TYPE MATCH MarkedLatticeExtension.unmarkedPresentation : {G K : Type ?u.2} →
  [inst : Group G] → [inst_1 : AddCommGroup K] → (R : G →* Aut K) → ↥(cocycles R) → Presentation G K PEmpty.{?u.2 + 1}
TYPE MATCH MarkedLatticeExtension.undecorated_classification : ∀ {G K : Type ?u.2} [inst : Group G]
  [inst_1 : AddCommGroup K] (R : G →* Aut K) (eta eta' : ↥(cocycles R)),
  (∃ e, e.kernelEquiv = AddEquiv.refl K) ↔ ↑eta = ↑eta'
TYPE MATCH MarkedLatticeExtension.automorphismParameters_action : ∀ {G K I : Type ?u.2} [inst : Group G]
  [inst_1 : AddCommGroup K] (P : Presentation G K I) (e : { e // e.kernelEquiv = AddEquiv.refl K }),
  (↑e).totalEquiv = gaugeMap ↑((automorphismParameters P) e)
TYPE MATCH MarkedLatticeExtension.cocycles_mem : ∀ {G K : Type ?u.2} [inst : Group G] [inst_1 : AddCommGroup K]
  (R : G →* Aut K) (eta : G → K), eta ∈ cocycles R ↔ ∀ (g h : G), eta (g * h) = eta g + (R g) (eta h)
TYPE MATCH MarkedLatticeExtension.coboundary_apply : ∀ {G K : Type ?u.2} [inst : Group G] [inst_1 : AddCommGroup K]
  (R : G →* Aut K) (t : K) (g : G), ↑((coboundary R) t) g = (R g) t - t
TYPE MATCH MarkedLatticeExtension.markedStabilizer_mem : ∀ {G K I : Type ?u.2} [inst : Group G]
  [inst_1 : AddCommGroup K] (P : Presentation G K I) (t : K),
  t ∈ markedStabilizer P ↔ (∀ (g : G), (P.R g) t = t) ∧ ∀ (i : I), P.charge i • t = 0
TYPE MATCH MarkedLatticeExtension.signAction : Multiplicative (ZMod 2) →* Aut ℤ
TYPE MATCH MarkedLatticeExtension.signAction_generator : ∀ (k : ℤ), (signAction (Multiplicative.ofAdd 1)) k = -k
TYPE MATCH MarkedLatticeExtension.signPresentation : Presentation (Multiplicative (ZMod 2)) ℤ Unit
TYPE MATCH MarkedLatticeExtension.signWrongPresentation : Presentation (Multiplicative (ZMod 2)) ℤ Unit
TYPE MATCH MarkedLatticeExtension.sign_marked_counterexample : ↑⟨signPresentation.eta, ⋯⟩ =
    ↑⟨signWrongPresentation.eta, ⋯⟩ ∧
  ¬Nonempty (MarkedIso (reconstruct signPresentation) (reconstruct signWrongPresentation))
TYPE MATCH MarkedLatticeExtension.fixed_mark_iff : ∀ {G K I : Type ?u.2} [inst : Group G] [inst_1 : AddCommGroup K]
  (P : Presentation G K I) (g : G) (i : I),
  ((reconstruct P).A g) ((reconstruct P).mark i) = (reconstruct P).mark i ↔
    (P.R g) (P.mark i) - P.mark i + P.charge i • P.eta g = 0
TYPE MATCH MarkedLatticeExtension.cocycle_pow : ∀ {G K I : Type ?u.2} [inst : Group G] [inst_1 : AddCommGroup K]
  (P : Presentation G K I) (g : G) (m : ℕ), P.eta (g ^ m) = ∑ j ∈ Finset.range m, (P.R g ^ j) (P.eta g)
TYPE MATCH MarkedLatticeExtension.cocycle_norm_eq_zero : ∀ {G K I : Type ?u.2} [inst : Group G]
  [inst_1 : AddCommGroup K] (P : Presentation G K I) (g : G) (m : ℕ),
  g ^ m = 1 → ∑ j ∈ Finset.range m, (P.R g ^ j) (P.eta g) = 0
TYPE MATCH MarkedLatticeExtension.fixed_mark_gauge : ∀ {G K I : Type ?u.2} [inst : Group G] [inst_1 : AddCommGroup K]
  (P : Presentation G K I) (g : G) (i : I) (t : K),
  ((gauge P t).R g) ((gauge P t).mark i) - (gauge P t).mark i + (gauge P t).charge i • (gauge P t).eta g =
    (P.R g) (P.mark i) - P.mark i + P.charge i • P.eta g
TYPE MATCH MarkedLatticeExtension.unit_mark_normalization : ∀ {G K L I : Type ?u.2} [inst : Group G]
  [inst_1 : AddCommGroup K] [inst_2 : AddCommGroup L] (E : MarkedExtension G K L I) (j : I) (eps : ℤ),
  eps = 1 ∨ eps = -1 →
    E.rightHom (E.mark j) = eps →
      ∀ (s : L) (hs : E.rightHom s = 1),
        ∃ (hstar : E.rightHom (eps • E.mark j) = 1),
          eps • E.mark j = s + E.inl (eps • (extract E s hs).mark j) ∧
            extract E (eps • E.mark j) hstar = gauge (extract E s hs) (eps • (extract E s hs).mark j) ∧
              (extract E (eps • E.mark j) hstar).mark j = 0 ∧
                ∀ (g : G), (E.A g) (E.mark j) = E.mark j → (extract E (eps • E.mark j) hstar).eta g = 0
TYPE MATCH MarkedLatticeExtension.unit_mark_rigidity : ∀ {G K I : Type ?u.2} [inst : Group G] [inst_1 : AddCommGroup K]
  (P : Presentation G K I) (j : I), P.charge j = 1 ∨ P.charge j = -1 → ∀ (t : ↥(markedStabilizer P)), t = 0
TYPE MATCH MarkedLatticeExtension.signed_character_unique : ∀ {G L : Type ?u.2} [inst : Group G]
  [inst_1 : AddCommGroup L] (A : G →* Aut L) (chi : L →+ ℤ),
  (∀ (g : G) (x : L), chi ((A g) x) = chi x) →
    (∀ (psi : L →+ ℤ), (∀ (g : G) (x : L), psi ((A g) x) = psi x) → ∃ n, psi = n • chi) →
      ∀ (v : L),
        chi v = 1 ∨ chi v = -1 →
          ∃! gamma, Function.Surjective ⇑gamma ∧ (∀ (g : G) (x : L), gamma ((A g) x) = gamma x) ∧ gamma v = 1
TYPE MATCH MarkedLatticeExtension.character_counterexamples : (∃ f g, f ≠ g ∧ f (1, 0) = 1 ∧ g (1, 0) = 1) ∧
  ¬∃ s, 2 • s = (1, 2)
TYPE MATCH MarkedLatticeExtension.primitive_invariant_characters : ∀ {G L : Type ?u.2} [inst : Group G]
  [inst_1 : AddCommGroup L] (A : G →* Aut L) (chi : L →+ ℤ),
  Function.Surjective ⇑chi →
    (∀ (psi : L →+ ℤ), (∀ (g : G) (x : L), psi ((A g) x) = psi x) → ∃ n, psi = n • chi) →
      ∀ (psi : L →+ ℤ), (∀ (g : G) (x : L), psi ((A g) x) = psi x) → (Function.Surjective ⇑psi ↔ psi = chi ∨ psi = -chi)
TYPE MATCH MarkedLatticeExtension.norm : {K : Type ?u.2} → [inst : AddCommGroup K] → Aut K → ℕ → K →+ K
TYPE MATCH MarkedLatticeExtension.triangular_pow : ∀ {K : Type ?u.2} [inst : AddCommGroup K] (R : Aut K) (eta : K)
  (m : ℕ) (x : K × ℤ), (triangular R eta ^ m) x = ((R ^ m) x.1 + x.2 • (norm R m) eta, x.2)
TYPE MATCH MarkedLatticeExtension.triangular_pow_eq_one_iff : ∀ {K : Type ?u.2} [inst : AddCommGroup K] (R : Aut K)
  (eta : K) (m : ℕ), triangular R eta ^ m = 1 ↔ R ^ m = 1 ∧ (norm R m) eta = 0
TYPE MATCH MarkedLatticeExtension.norm_apply : ∀ {K : Type ?u.2} [inst : AddCommGroup K] (A : Aut K) (m : ℕ) (k : K),
  (norm A m) k = ∑ j ∈ Finset.range m, (A ^ j) k
TYPE MATCH MarkedLatticeExtension.CyclicFactors : (Fin 2 → ℕ) → Fin 2 → Type
TYPE MATCH MarkedLatticeExtension.CyclicFreeProduct : (Fin 2 → ℕ) → Type
TYPE MATCH MarkedLatticeExtension.cyclicGenerator : (m : Fin 2 → ℕ) → Fin 2 → CyclicFreeProduct m
TYPE MATCH MarkedLatticeExtension.finite_presentation_criterion : ∀ {K : Type ?u.2} [inst : AddCommGroup K]
  (m : Fin 2 → ℕ) (R : Fin 2 → Aut K) (eta : Fin 2 → K),
  (∃! A, ∀ (i : Fin 2), A (cyclicGenerator m i) = triangular (R i) (eta i)) ↔
    ∀ (i : Fin 2), R i ^ m i = 1 ∧ (norm (R i) (m i)) (eta i) = 0
TYPE MATCH MarkedLatticeExtension.norm_gauge : ∀ {K : Type ?u.2} [inst : AddCommGroup K] (R : Aut K) (eta t : K)
  (m : ℕ), R ^ m = 1 → (norm R m) (eta + (R t - t)) = (norm R m) eta
TYPE MATCH MarkedLatticeExtension.finite_coordinate_criterion : ∀ {K : Type ?u.2} [inst : AddCommGroup K] {d : ℕ}
  (b : Module.Basis (Fin d) ℤ K) (R : Aut K) (eta : K) (m : ℕ),
  R ^ m = 1 ∧ (norm R m) eta = 0 ↔ (∀ (j : Fin d), (R ^ m) (b j) = b j) ∧ ∀ (j : Fin d), (b.repr ((norm R m) eta)) j = 0
TYPE MATCH MarkedLatticeExtension.cyclic_hom_ext : ∀ {H : Type ?u.2} [inst : Group H] (n : ℕ)
  {f g : Multiplicative (ZMod n) →* H}, f (Multiplicative.ofAdd 1) = g (Multiplicative.ofAdd 1) → f = g
TYPE MATCH MarkedLatticeExtension.reducedWordEquiv : (m : Fin 2 → ℕ) →
  CyclicFreeProduct m ≃ Monoid.CoprodI.Word (CyclicFactors m)
TYPE MATCH MarkedLatticeExtension.binaryCyclicEquiv : (m n : ℕ) →
  CyclicFreeProduct ![m, n] ≃* Monoid.Coprod (Multiplicative (ZMod m)) (Multiplicative (ZMod n))
TYPE MATCH MarkedLatticeExtension.binaryCyclicEquiv_generators : ∀ (m n : ℕ),
  (binaryCyclicEquiv m n) (cyclicGenerator ![m, n] 0) = Monoid.Coprod.inl (Multiplicative.ofAdd 1) ∧
    (binaryCyclicEquiv m n) (cyclicGenerator ![m, n] 1) = Monoid.Coprod.inr (Multiplicative.ofAdd 1)
TYPE MATCH MarkedLatticeExtension.cocycle_word : ∀ {G K I : Type ?u.2} [inst : Group G] [inst_1 : AddCommGroup K]
  (P : Presentation G K I) (word : List G),
  P.eta word.prod = ∑ j ∈ Finset.range word.length, (P.R (List.take j word).prod) (P.eta (word[j]?.getD 1))
TYPE MATCH MarkedLatticeExtension.representation_word : ∀ {G K : Type ?u.2} [inst : Group G] [inst_1 : AddCommGroup K]
  (R : G →* Aut K) (word : List G), R word.prod = (List.map (⇑R) word).prod
TYPE MATCH MarkedLatticeExtension.reducedWord_product : ∀ (m : Fin 2 → ℕ) (g : CyclicFreeProduct m),
  (List.map (fun a => Monoid.CoprodI.of a.snd) ((reducedWordEquiv m) g).toList).prod = g
TYPE MATCH MarkedLatticeExtension.RealSpace : (K : Type ?u.2) → [AddCommGroup K] → Type ?u.2
TYPE MATCH MarkedLatticeExtension.realSpaceTopology : {K : Type ?u.2} →
  [inst : AddCommGroup K] → TopologicalSpace (RealSpace K)
TYPE MATCH MarkedLatticeExtension.latticeInclusion : {K : Type ?u.2} → [inst : AddCommGroup K] → K →+ RealSpace K
TYPE MATCH MarkedLatticeExtension.realMap : {K L : Type ?u.2} →
  [inst : AddCommGroup K] → [inst_1 : AddCommGroup L] → (K →+ L) → RealSpace K →ₗ[ℝ] RealSpace L
TYPE MATCH MarkedLatticeExtension.realEquiv : {K L : Type ?u.2} →
  [inst : AddCommGroup K] → [inst_1 : AddCommGroup L] → K ≃+ L → RealSpace K ≃ₗ[ℝ] RealSpace L
TYPE MATCH MarkedLatticeExtension.LatticeTorus : (K : Type ?u.2) → [AddCommGroup K] → Type ?u.2
TYPE MATCH MarkedLatticeExtension.torusMk : {K : Type ?u.2} → [inst : AddCommGroup K] → RealSpace K →+ LatticeTorus K
TYPE MATCH MarkedLatticeExtension.latticeAction : {K : Type ?u.2} →
  [inst : AddCommGroup K] →
    [Module.Free ℤ K] → [Module.Finite ℤ K] → (D : FiniteAffineData K) → CyclicFreeProduct D.order →* Aut K
TYPE MATCH MarkedLatticeExtension.realAction : {K : Type ?u.2} →
  [inst : AddCommGroup K] →
    [Module.Free ℤ K] →
      [Module.Finite ℤ K] → (D : FiniteAffineData K) → CyclicFreeProduct D.order → RealSpace K ≃ₗ[ℝ] RealSpace K
TYPE MATCH MarkedLatticeExtension.torusLinearAction : {K : Type ?u.2} →
  [inst : AddCommGroup K] →
    [Module.Free ℤ K] →
      [Module.Finite ℤ K] → (D : FiniteAffineData K) → CyclicFreeProduct D.order →* Aut (LatticeTorus K)
TYPE MATCH MarkedLatticeExtension.affineTorusAction : {K : Type ?u.2} →
  [inst : AddCommGroup K] →
    [Module.Free ℤ K] →
      [Module.Finite ℤ K] → (D : FiniteAffineData K) → CyclicFreeProduct D.order →* Equiv.Perm (LatticeTorus K)
TYPE MATCH MarkedLatticeExtension.affineCocycle : {K : Type ?u.2} →
  [inst : AddCommGroup K] →
    [Module.Free ℤ K] → [Module.Finite ℤ K] → (D : FiniteAffineData K) → CyclicFreeProduct D.order → LatticeTorus K
TYPE MATCH MarkedLatticeExtension.affineShift : {K : Type ?u.2} →
  [inst : AddCommGroup K] → [Module.Free ℤ K] → [Module.Finite ℤ K] → FiniteAffineData K → Fin 2 → RealSpace K
TYPE MATCH MarkedLatticeExtension.affine_action_formulas : ∀ {K : Type ?u.2} [inst : AddCommGroup K]
  [inst_1 : Module.Free ℤ K] [inst_2 : Module.Finite ℤ K] (D : FiniteAffineData K),
  (∀ (i : Fin 2), (latticeAction D) (cyclicGenerator D.order i) = D.linear i) ∧
    (∀ (g : CyclicFreeProduct D.order) (x : RealSpace K),
        ((torusLinearAction D) g) (torusMk x) = torusMk ((realAction D g) x)) ∧
      (∀ (i : Fin 2) (x : RealSpace K),
          ((affineTorusAction D) (cyclicGenerator D.order i)) (torusMk x) =
            torusMk ((realEquiv (D.linear i).toAddEquiv) x + affineShift D i)) ∧
        (∀ (g : CyclicFreeProduct D.order) (x : LatticeTorus K),
            ((affineTorusAction D) g) x = ((torusLinearAction D) g) x + affineCocycle D g) ∧
          ∀ (g h : CyclicFreeProduct D.order),
            affineCocycle D (g * h) = affineCocycle D g + ((torusLinearAction D) g) (affineCocycle D h)
TYPE MATCH MarkedLatticeExtension.finite_affine_iterate : ∀ {K : Type ?u.2} [inst : AddCommGroup K]
  [inst_1 : Module.Free ℤ K] [inst_2 : Module.Finite ℤ K] (D : FiniteAffineData K) (i : Fin 2) (j : ℕ)
  (x : RealSpace K),
  ((affineTorusAction D) (cyclicGenerator D.order i) ^ j) (torusMk x) =
      torusMk ((realEquiv (D.linear i ^ j).toAddEquiv) x + ↑j • affineShift D i) ∧
    (affineTorusAction D) (cyclicGenerator D.order i) ^ D.order i = 1
TYPE MATCH MarkedLatticeExtension.latticeInclusion_injective : ∀ {K : Type ?u.2} [inst : AddCommGroup K]
  [Module.Free ℤ K], Function.Injective ⇑latticeInclusion
TYPE MATCH MarkedLatticeExtension.affineShift_def : ∀ {K : Type ?u.2} [inst : AddCommGroup K] [inst_1 : Module.Free ℤ K]
  [inst_2 : Module.Finite ℤ K] (D : FiniteAffineData K) (i : Fin 2),
  affineShift D i = (↑(D.order i))⁻¹ • latticeInclusion (D.vector i)
TYPE MATCH MarkedLatticeExtension.deckGroup : {K : Type ?u.2} →
  [inst : AddCommGroup K] →
    [inst_1 : Module.Free ℤ K] → [inst_2 : Module.Finite ℤ K] → (D : FiniteAffineData K) → Group (Deck D)
TYPE MATCH MarkedLatticeExtension.deckProjection : {K : Type ?u.2} →
  [inst : AddCommGroup K] →
    [inst_1 : Module.Free ℤ K] →
      [inst_2 : Module.Finite ℤ K] → (D : FiniteAffineData K) → Deck D →* CyclicFreeProduct D.order
TYPE MATCH MarkedLatticeExtension.translation : {K : Type ?u.2} →
  [inst : AddCommGroup K] →
    [inst_1 : Module.Free ℤ K] → [inst_2 : Module.Finite ℤ K] → (D : FiniteAffineData K) → Multiplicative K →* Deck D
TYPE MATCH MarkedLatticeExtension.finiteLift : {K : Type ?u.2} →
  [inst : AddCommGroup K] →
    [inst_1 : Module.Free ℤ K] → [inst_2 : Module.Finite ℤ K] → (D : FiniteAffineData K) → Fin 2 → Deck D
TYPE MATCH MarkedLatticeExtension.deckExtension : {K : Type ?u.2} →
  [inst : AddCommGroup K] →
    [inst_1 : Module.Free ℤ K] →
      [inst_2 : Module.Finite ℤ K] →
        (D : FiniteAffineData K) → GroupExtension (Multiplicative K) (Deck D) (CyclicFreeProduct D.order)
TYPE MATCH MarkedLatticeExtension.deck_coordinate_laws : ∀ {K : Type ?u.2} [inst : AddCommGroup K]
  [inst_1 : Module.Free ℤ K] [inst_2 : Module.Finite ℤ K] (D : FiniteAffineData K) (x y : Deck D),
  (x * y).base = x.base * y.base ∧
    (x * y).shift = x.shift + (realAction D x.base) y.shift ∧
      Deck.base 1 = 1 ∧ Deck.shift 1 = 0 ∧ x⁻¹.base = x.base⁻¹ ∧ x⁻¹.shift = -(realAction D x.base⁻¹) x.shift
TYPE MATCH MarkedLatticeExtension.deck_conjugation : ∀ {K : Type ?u.2} [inst : AddCommGroup K]
  [inst_1 : Module.Free ℤ K] [inst_2 : Module.Finite ℤ K] (D : FiniteAffineData K) (x : Deck D) (k : K),
  x * (translation D) (Multiplicative.ofAdd k) * x⁻¹ =
    (translation D) (Multiplicative.ofAdd (((latticeAction D) x.base) k))
TYPE MATCH MarkedLatticeExtension.finiteLift_coordinates : ∀ {K : Type ?u.2} [inst : AddCommGroup K]
  [inst_1 : Module.Free ℤ K] [inst_2 : Module.Finite ℤ K] (D : FiniteAffineData K) (i : Fin 2),
  (finiteLift D i).base = cyclicGenerator D.order i ∧ (finiteLift D i).shift = affineShift D i
TYPE MATCH MarkedLatticeExtension.translation_coordinates : ∀ {K : Type ?u.2} [inst : AddCommGroup K]
  [inst_1 : Module.Free ℤ K] [inst_2 : Module.Finite ℤ K] (D : FiniteAffineData K) (k : K),
  ((translation D) (Multiplicative.ofAdd k)).base = 1 ∧
    ((translation D) (Multiplicative.ofAdd k)).shift = latticeInclusion k
TYPE MATCH MarkedLatticeExtension.deckProjection_apply : ∀ {K : Type ?u.2} [inst : AddCommGroup K]
  [inst_1 : Module.Free ℤ K] [inst_2 : Module.Finite ℤ K] (D : FiniteAffineData K) (x : Deck D),
  (deckProjection D) x = x.base
TYPE MATCH MarkedLatticeExtension.deckExtension_maps : ∀ {K : Type ?u.2} [inst : AddCommGroup K]
  [inst_1 : Module.Free ℤ K] [inst_2 : Module.Finite ℤ K] (D : FiniteAffineData K),
  (deckExtension D).inl = translation D ∧ (deckExtension D).rightHom = deckProjection D
TYPE MATCH MarkedLatticeExtension.realCharacter : {K : Type ?u.2} →
  [inst : AddCommGroup K] → [Module.Free ℤ K] → [Module.Finite ℤ K] → (K →+ ℤ) → RealSpace K →ₗ[ℝ] ℝ
TYPE MATCH MarkedLatticeExtension.deckCharge : {K : Type ?u.2} →
  [inst : AddCommGroup K] →
    [inst_1 : Module.Free ℤ K] →
      [inst_2 : Module.Finite ℤ K] →
        (D : FiniteAffineData K) →
          (gamma : K →+ ℤ) → (∀ (i : Fin 2) (k : K), gamma ((D.linear i) k) = gamma k) → Deck D →* Multiplicative ℝ
TYPE MATCH MarkedLatticeExtension.peripheral_shift : ∀ {K : Type ?u.2} [inst : AddCommGroup K]
  [inst_1 : Module.Free ℤ K] [inst_2 : Module.Finite ℤ K] (D : FiniteAffineData K),
  (finiteLift D 0 * finiteLift D 1)⁻¹.shift =
    -(realAction D (cyclicGenerator D.order 0 * cyclicGenerator D.order 1)⁻¹)
        (affineShift D 0 + (realEquiv ↑(D.linear 0)) (affineShift D 1))
TYPE MATCH MarkedLatticeExtension.deckCharge_values : ∀ {K : Type ?u.2} [inst : AddCommGroup K]
  [inst_1 : Module.Free ℤ K] [inst_2 : Module.Finite ℤ K] (D : FiniteAffineData K) (gamma : K →+ ℤ)
  (hinv : ∀ (i : Fin 2) (k : K), gamma ((D.linear i) k) = gamma k),
  (∀ (k : K),
      Multiplicative.toAdd ((deckCharge D gamma hinv) ((translation D) (Multiplicative.ofAdd k))) = ↑(gamma k)) ∧
    (∀ (i : Fin 2),
        Multiplicative.toAdd ((deckCharge D gamma hinv) (finiteLift D i)) = ↑(gamma (D.vector i)) / ↑(D.order i)) ∧
      Multiplicative.toAdd ((deckCharge D gamma hinv) (finiteLift D 0 * finiteLift D 1)⁻¹) =
          -↑(gamma (D.vector 0)) / ↑(D.order 0) - ↑(gamma (D.vector 1)) / ↑(D.order 1) ∧
        ∀ (i : Fin 2) (k : K), gamma ((norm (D.linear i) (D.order i)) k) = ↑(D.order i) * gamma k
TYPE MATCH MarkedLatticeExtension.deckCharge_integral : ∀ {K : Type ?u.2} [inst : AddCommGroup K]
  [inst_1 : Module.Free ℤ K] [inst_2 : Module.Finite ℤ K] (D : FiniteAffineData K) (gamma : K →+ ℤ)
  (hinv : ∀ (i : Fin 2) (k : K), gamma ((D.linear i) k) = gamma k) (x : Deck D),
  ∃ z, ↑((D.order 0).lcm (D.order 1)) * Multiplicative.toAdd ((deckCharge D gamma hinv) x) = ↑z
TYPE MATCH MarkedLatticeExtension.realCharacter_tmul : ∀ {K : Type ?u.2} [inst : AddCommGroup K]
  [inst_1 : Module.Free ℤ K] [inst_2 : Module.Finite ℤ K] (gamma : K →+ ℤ) (r : ℝ) (k : K),
  (realCharacter gamma) (r ⊗ₜ[ℤ] k) = r * ↑(gamma k)
TYPE MATCH MarkedLatticeExtension.torusMap : {K L : Type ?u.2} →
  [inst : AddCommGroup K] →
    [inst_1 : AddCommGroup L] →
      [Module.Free ℤ K] →
        [Module.Finite ℤ K] → [Module.Free ℤ L] → [Module.Finite ℤ L] → (K →+ L) → LatticeTorus K →+ LatticeTorus L
TYPE MATCH MarkedLatticeExtension.torusCharacter : {K : Type ?u.2} →
  [inst : AddCommGroup K] → [Module.Free ℤ K] → [Module.Finite ℤ K] → (K →+ ℤ) → LatticeTorus K →+ AddCircle 1
TYPE MATCH MarkedLatticeExtension.torusMap_mk : ∀ {K L : Type ?u.2} [inst : AddCommGroup K] [inst_1 : AddCommGroup L]
  [inst_2 : Module.Free ℤ K] [inst_3 : Module.Finite ℤ K] [inst_4 : Module.Free ℤ L] [inst_5 : Module.Finite ℤ L]
  (f : K →+ L) (x : RealSpace K), (torusMap f) (torusMk x) = torusMk ((realMap f) x)
TYPE MATCH MarkedLatticeExtension.torusCharacter_mk : ∀ {K : Type ?u.2} [inst : AddCommGroup K]
  [inst_1 : Module.Free ℤ K] [inst_2 : Module.Finite ℤ K] (gamma : K →+ ℤ) (x : RealSpace K),
  (torusCharacter gamma) (torusMk x) = ↑((realCharacter gamma) x)
TYPE MATCH MarkedLatticeExtension.torusExactSequence : {G K L I : Type ?u.2} →
  [inst : Group G] →
    [inst_1 : AddCommGroup K] →
      [inst_2 : AddCommGroup L] →
        [Module.Free ℤ K] →
          [Module.Finite ℤ K] →
            [Module.Free ℤ L] →
              [Module.Finite ℤ L] →
                MarkedExtension G K L I → AddGroupExtension (LatticeTorus K) (LatticeTorus L) (AddCircle 1)
TYPE MATCH MarkedLatticeExtension.torusProductHomeomorph : {G K L I : Type ?u.2} →
  [inst : Group G] →
    [inst_1 : AddCommGroup K] →
      [inst_2 : AddCommGroup L] →
        [Module.Free ℤ K] →
          [Module.Finite ℤ K] →
            [Module.Free ℤ L] →
              [Module.Finite ℤ L] →
                (E : MarkedExtension G K L I) →
                  (s : L) → E.rightHom s = 1 → LatticeTorus K × AddCircle 1 ≃ₜ LatticeTorus L
TYPE MATCH MarkedLatticeExtension.torusProductHomeomorph_mk : ∀ {G K L I : Type ?u.2} [inst : Group G]
  [inst_1 : AddCommGroup K] [inst_2 : AddCommGroup L] [inst_3 : Module.Free ℤ K] [inst_4 : Module.Finite ℤ K]
  [inst_5 : Module.Free ℤ L] [inst_6 : Module.Finite ℤ L] (E : MarkedExtension G K L I) (s : L) (hs : E.rightHom s = 1)
  (y : RealSpace K) (r : ℝ),
  (torusProductHomeomorph E s hs) (torusMk y, ↑r) = torusMk ((realMap E.inl) y + r • latticeInclusion s)
TYPE MATCH MarkedLatticeExtension.torusQuotientHomeomorph : {G K L I : Type ?u.2} →
  [inst : Group G] →
    [inst_1 : AddCommGroup K] →
      [inst_2 : AddCommGroup L] →
        [inst_3 : Module.Free ℤ K] →
          [inst_4 : Module.Finite ℤ K] →
            [inst_5 : Module.Free ℤ L] →
              [inst_6 : Module.Finite ℤ L] →
                (E : MarkedExtension G K L I) → LatticeTorus L ⧸ (torusMap E.inl).range ≃ₜ AddCircle 1
TYPE MATCH MarkedLatticeExtension.torus_topology : ∀ {K : Type ?u.2} [inst : AddCommGroup K] [Module.Free ℤ K]
  [Module.Finite ℤ K], CompactSpace (LatticeTorus K) ∧ T2Space (LatticeTorus K)
TYPE MATCH MarkedLatticeExtension.torusCharacter_continuous : ∀ {K : Type ?u.2} [inst : AddCommGroup K]
  [inst_1 : Module.Free ℤ K] [inst_2 : Module.Finite ℤ K] (gamma : K →+ ℤ),
  Continuous ⇑(torusCharacter gamma) ∧ IsClosed ↑(torusCharacter gamma).ker
TYPE MATCH MarkedLatticeExtension.torusQuotientHomeomorph_mk : ∀ {G K L I : Type ?u.2} [inst : Group G]
  [inst_1 : AddCommGroup K] [inst_2 : AddCommGroup L] [inst_3 : Module.Free ℤ K] [inst_4 : Module.Finite ℤ K]
  [inst_5 : Module.Free ℤ L] [inst_6 : Module.Finite ℤ L] (E : MarkedExtension G K L I) (x : LatticeTorus L),
  (torusQuotientHomeomorph E) ↑x = (torusCharacter E.rightHom) x
TYPE MATCH MarkedLatticeExtension.torus_splitting_shear : ∀ {G K L I : Type ?u.2} [inst : Group G]
  [inst_1 : AddCommGroup K] [inst_2 : AddCommGroup L] [inst_3 : Module.Free ℤ K] [inst_4 : Module.Finite ℤ K]
  [inst_5 : Module.Free ℤ L] [inst_6 : Module.Finite ℤ L] (E : MarkedExtension G K L I) (s : L) (hs : E.rightHom s = 1)
  (t : K) (hs' : E.rightHom (s + E.inl t) = 1) (y : RealSpace K) (r : ℝ),
  (torusProductHomeomorph E (s + E.inl t) hs') (torusMk (y - r • latticeInclusion t), ↑r) =
    (torusProductHomeomorph E s hs) (torusMk y, ↑r)
TYPE MATCH MarkedLatticeExtension.affine_circle_action : ∀ {K : Type ?u.2} [inst : AddCommGroup K]
  [inst_1 : Module.Free ℤ K] [inst_2 : Module.Finite ℤ K] (D : FiniteAffineData K) (gamma : K →+ ℤ),
  (∀ (i : Fin 2) (k : K), gamma ((D.linear i) k) = gamma k) →
    ∀ (i : Fin 2) (x : LatticeTorus K),
      (torusCharacter gamma) (((affineTorusAction D) (cyclicGenerator D.order i)) x) =
        (torusCharacter gamma) x + ↑(↑(gamma (D.vector i)) / ↑(D.order i))
TYPE MATCH MarkedLatticeExtension.torus_character_fibres : ∀ {K : Type ?u.2} [inst : AddCommGroup K]
  [inst_1 : Module.Free ℤ K] [inst_2 : Module.Finite ℤ K] (gamma : K →+ ℤ) (x y : LatticeTorus K),
  (torusCharacter gamma) x = (torusCharacter gamma) y ↔ x - y ∈ (torusCharacter gamma).ker
TYPE MATCH MarkedLatticeExtension.nonprimitive_kernel_components : ∀ {K : Type ?u.2} [inst : AddCommGroup K]
  [inst_1 : Module.Free ℤ K] [inst_2 : Module.Finite ℤ K] (gamma : K →+ ℤ),
  Function.Surjective ⇑gamma →
    ∀ (d : ℕ),
      0 < d →
        Nat.card (_root_.ConnectedComponents ↥(torusCharacter (↑d • gamma)).ker) = d ∧
          (ConnectedSpace ↥(torusCharacter (↑d • gamma)).ker ↔ d = 1)
TYPE MATCH MarkedLatticeExtension.quotientSequence : {G K L I : Type ?u.2} →
  [inst : Group G] →
    [inst_1 : AddCommGroup K] →
      [inst_2 : AddCommGroup L] →
        (E : MarkedExtension G K L I) → (S : AddSubgroup K) → AddGroupExtension (K ⧸ S) (L ⧸ AddSubgroup.map E.inl S) ℤ
TYPE MATCH MarkedLatticeExtension.quotientSplitEquiv : {G K L I : Type ?u.2} →
  [inst : Group G] →
    [inst_1 : AddCommGroup K] →
      [inst_2 : AddCommGroup L] →
        (E : MarkedExtension G K L I) →
          (S : AddSubgroup K) → (s : L) → E.rightHom s = 1 → (K ⧸ S) × ℤ ≃+ L ⧸ AddSubgroup.map E.inl S
TYPE MATCH MarkedLatticeExtension.quotientSequence_formulas : ∀ {G K L I : Type ?u.2} [inst : Group G]
  [inst_1 : AddCommGroup K] [inst_2 : AddCommGroup L] (E : MarkedExtension G K L I) (S : AddSubgroup K) (s : L)
  (hs : E.rightHom s = 1),
  (∀ (x : L), (quotientSequence E S).rightHom ↑x = E.rightHom x) ∧
    (∀ (k : K), (quotientSequence E S).inl ↑k = ↑(E.inl k)) ∧
      ∀ (k : K) (n : ℤ), (quotientSplitEquiv E S s hs) (↑k, n) = ↑(E.inl k + n • s)
TYPE MATCH MarkedLatticeExtension.quotientMarkedExtension : {G K L I : Type ?u.2} →
  [inst : Group G] →
    [inst_1 : AddCommGroup K] →
      [inst_2 : AddCommGroup L] →
        (E : MarkedExtension G K L I) →
          (S : AddSubgroup K) →
            (∀ (g : G), ∀ k ∈ S, (E.R g) k ∈ S) → MarkedExtension G (K ⧸ S) (L ⧸ AddSubgroup.map E.inl S) I
TYPE MATCH MarkedLatticeExtension.quotient_gauge : ∀ {G K L I : Type ?u.2} [inst : Group G] [inst_1 : AddCommGroup K]
  [inst_2 : AddCommGroup L] (E : MarkedExtension G K L I) (S : AddSubgroup K) (s : L) (hs : E.rightHom s = 1) (t : K)
  (x : L), ↑(((splitEquiv E s hs).symm x).1 - E.rightHom x • t) = ↑((splitEquiv E s hs).symm x).1 - E.rightHom x • ↑t
TYPE MATCH MarkedLatticeExtension.quotientModuleAction : {G K : Type ?u.2} →
  [inst : Group G] →
    [inst_1 : AddCommGroup K] →
      (A : G →* Aut K) → (S : Submodule ℤ K) → (∀ (g : G), ∀ k ∈ S, (A g) k ∈ S) → G →* Aut (K ⧸ S)
TYPE MATCH MarkedLatticeExtension.quotientModuleAction_mk : ∀ {G K : Type ?u.2} [inst : Group G]
  [inst_1 : AddCommGroup K] (A : G →* Aut K) (S : Submodule ℤ K) (hS : ∀ (g : G), ∀ k ∈ S, (A g) k ∈ S) (g : G) (k : K),
  ((quotientModuleAction A S hS) g) (S.mkQ k) = S.mkQ ((A g) k)
TYPE MATCH MarkedLatticeExtension.quotientMarkedExtension_formulas : ∀ {G K L I : Type ?u.2} [inst : Group G]
  [inst_1 : AddCommGroup K] [inst_2 : AddCommGroup L] (E : MarkedExtension G K L I) (S : AddSubgroup K)
  (hS : ∀ (g : G), ∀ k ∈ S, (E.R g) k ∈ S),
  (quotientMarkedExtension E S hS).toAddGroupExtension = quotientSequence E S ∧
    (∀ (i : I), (quotientMarkedExtension E S hS).mark i = ↑(E.mark i)) ∧
      (∀ (g : G) (x : L), ((quotientMarkedExtension E S hS).A g) ↑x = ↑((E.A g) x)) ∧
        ∀ (g : G) (k : K), ((quotientMarkedExtension E S hS).R g) ↑k = ↑((E.R g) k)
TYPE MATCH MarkedLatticeExtension.characterKernelTranslations : {K : Type ?u.2} →
  [inst : AddCommGroup K] →
    [inst_1 : Module.Free ℤ K] → [inst_2 : Module.Finite ℤ K] → (D : FiniteAffineData K) → (K →+ ℤ) → Subgroup (Deck D)
TYPE MATCH MarkedLatticeExtension.characterKernelTranslations_normal : ∀ {K : Type ?u.2} [inst : AddCommGroup K]
  [inst_1 : Module.Free ℤ K] [inst_2 : Module.Finite ℤ K] (D : FiniteAffineData K) (gamma : K →+ ℤ),
  (∀ (i : Fin 2) (k : K), gamma ((D.linear i) k) = gamma k) → (characterKernelTranslations D gamma).Normal
TYPE MATCH MarkedLatticeExtension.centralDeckExtension : {K : Type ?u.2} →
  [inst : AddCommGroup K] →
    [inst_1 : Module.Free ℤ K] →
      [inst_2 : Module.Finite ℤ K] →
        (D : FiniteAffineData K) →
          (gamma : K →+ ℤ) →
            Function.Surjective ⇑gamma →
              (hinv : ∀ (i : Fin 2) (k : K), gamma ((D.linear i) k) = gamma k) →
                GroupExtension (Multiplicative ℤ) (Deck D ⧸ characterKernelTranslations D gamma)
                  (CyclicFreeProduct D.order)
TYPE MATCH MarkedLatticeExtension.centralRelators : (Fin 2 → ℕ) → (Fin 2 → ℤ) → Set (FreeGroup (Option (Fin 2)))
TYPE MATCH MarkedLatticeExtension.centralPresentation : {K : Type ?u.2} →
  [inst : AddCommGroup K] →
    [inst_1 : Module.Free ℤ K] →
      [inst_2 : Module.Finite ℤ K] →
        (D : FiniteAffineData K) →
          (gamma : K →+ ℤ) →
            Function.Surjective ⇑gamma →
              (hinv : ∀ (i : Fin 2) (k : K), gamma ((D.linear i) k) = gamma k) →
                PresentedGroup (centralRelators D.order fun i => gamma (D.vector i)) ≃*
                  Deck D ⧸ characterKernelTranslations D gamma
TYPE MATCH MarkedLatticeExtension.centralDeck_central : ∀ {K : Type ?u.2} [inst : AddCommGroup K]
  [inst_1 : Module.Free ℤ K] [inst_2 : Module.Finite ℤ K] (D : FiniteAffineData K) (gamma : K →+ ℤ)
  (hgamma : Function.Surjective ⇑gamma) (hinv : ∀ (i : Fin 2) (k : K), gamma ((D.linear i) k) = gamma k),
  (centralDeckExtension D gamma hgamma hinv).inl.range ≤ Subgroup.center (Deck D ⧸ characterKernelTranslations D gamma)
TYPE MATCH MarkedLatticeExtension.centralPresentation_generators : ∀ {K : Type ?u.2} [inst : AddCommGroup K]
  [inst_1 : Module.Free ℤ K] [inst_2 : Module.Finite ℤ K] (D : FiniteAffineData K) (gamma : K →+ ℤ)
  (hgamma : Function.Surjective ⇑gamma) (hinv : ∀ (i : Fin 2) (k : K), gamma ((D.linear i) k) = gamma k) (s : K),
  gamma s = 1 →
    (centralPresentation D gamma hgamma hinv) (PresentedGroup.of none) = ↑((translation D) (Multiplicative.ofAdd s)) ∧
      (∀ (i : Fin 2), (centralPresentation D gamma hgamma hinv) (PresentedGroup.of (some i)) = ↑(finiteLift D i)) ∧
        (∀ (k : K),
            (centralDeckExtension D gamma hgamma hinv).inl (Multiplicative.ofAdd (gamma k)) =
              ↑((translation D) (Multiplicative.ofAdd k))) ∧
          ∀ (x : Deck D), (centralDeckExtension D gamma hgamma hinv).rightHom ↑x = x.base
TYPE MATCH MarkedLatticeExtension.characterKernelTranslations_mem : ∀ {K : Type ?u.2} [inst : AddCommGroup K]
  [inst_1 : Module.Free ℤ K] [inst_2 : Module.Finite ℤ K] (D : FiniteAffineData K) (gamma : K →+ ℤ) (x : Deck D),
  x ∈ characterKernelTranslations D gamma ↔ ∃ k, gamma k = 0 ∧ x = (translation D) (Multiplicative.ofAdd k)
TYPE MATCH MarkedLatticeExtension.squareZeroDesc : {R : Type ?u.3} →
  [inst : CommRing R] →
    {M : Type ?u.4} →
      [inst_1 : AddCommGroup M] →
        [inst_2 : Module R M] → (D : Module.End R M) → D * D = 0 → M ⧸ LinearMap.range D →ₗ[R] ↥(LinearMap.range D)
TYPE MATCH MarkedLatticeExtension.squareZeroKernelInclusion : {R : Type ?u.3} →
  [inst : CommRing R] →
    {M : Type ?u.4} →
      [inst_1 : AddCommGroup M] →
        [inst_2 : Module R M] →
          (D : Module.End R M) →
            ↥(LinearMap.ker D) ⧸ Submodule.comap (LinearMap.ker D).subtype (LinearMap.range D) →ₗ[R]
              M ⧸ LinearMap.range D
TYPE MATCH MarkedLatticeExtension.squareZeroDesc_mk : ∀ {R : Type ?u.3} [inst : CommRing R] {M : Type ?u.4}
  [inst_1 : AddCommGroup M] [inst_2 : Module R M] (D : Module.End R M) (hD : D * D = 0) (x : M),
  ↑((squareZeroDesc D hD) ((LinearMap.range D).mkQ x)) = D x
TYPE MATCH MarkedLatticeExtension.squareZero_exact : ∀ {R : Type ?u.3} [inst : CommRing R] {M : Type ?u.4}
  [inst_1 : AddCommGroup M] [inst_2 : Module R M] (D : Module.End R M) (hD : D * D = 0),
  LinearMap.range D ≤ LinearMap.ker D ∧
    Function.Injective ⇑(squareZeroKernelInclusion D) ∧
      (squareZeroKernelInclusion D).range = (squareZeroDesc D hD).ker ∧
        Function.Surjective ⇑(squareZeroDesc D hD) ∧
          (Function.Bijective ⇑(squareZeroDesc D hD) ↔ LinearMap.ker D = LinearMap.range D)
TYPE MATCH MarkedLatticeExtension.squareZeroEquiv : {R : Type ?u.3} →
  [inst : CommRing R] →
    {M : Type ?u.4} →
      [inst_1 : AddCommGroup M] →
        [inst_2 : Module R M] →
          (D : Module.End R M) →
            D * D = 0 → LinearMap.ker D = LinearMap.range D → (M ⧸ LinearMap.range D) ≃ₗ[R] ↥(LinearMap.range D)
TYPE MATCH MarkedLatticeExtension.squareZeroEquiv_toLinearMap : ∀ {R : Type ?u.3} [inst : CommRing R] {M : Type ?u.4}
  [inst_1 : AddCommGroup M] [inst_2 : Module R M] (D : Module.End R M) (hD : D * D = 0)
  (hexact : LinearMap.ker D = LinearMap.range D), ↑(squareZeroEquiv D hD hexact) = squareZeroDesc D hD
TYPE MATCH MarkedLatticeExtension.squareZeroKernelInclusion_mk : ∀ {R : Type ?u.3} [inst : CommRing R] {M : Type ?u.4}
  [inst_1 : AddCommGroup M] [inst_2 : Module R M] (D : Module.End R M) (x : ↥(LinearMap.ker D)),
  (squareZeroKernelInclusion D) ((Submodule.comap (LinearMap.ker D).subtype (LinearMap.range D)).mkQ x) =
    (LinearMap.range D).mkQ ↑x
TYPE MATCH MarkedLatticeExtension.squareZeroImageMap : {R : Type ?u.3} →
  [inst : CommRing R] →
    {M M' : Type ?u.4} →
      [inst_1 : AddCommGroup M] →
        [inst_2 : AddCommGroup M'] →
          [inst_3 : Module R M] →
            [inst_4 : Module R M'] →
              (D : Module.End R M) →
                (D' : Module.End R M') →
                  (F : M →ₗ[R] M') → F ∘ₗ D = D' ∘ₗ F → ↥(LinearMap.range D) →ₗ[R] ↥(LinearMap.range D')
TYPE MATCH MarkedLatticeExtension.squareZeroQuotientMap : {R : Type ?u.3} →
  [inst : CommRing R] →
    {M M' : Type ?u.4} →
      [inst_1 : AddCommGroup M] →
        [inst_2 : AddCommGroup M'] →
          [inst_3 : Module R M] →
            [inst_4 : Module R M'] →
              (D : Module.End R M) →
                (D' : Module.End R M') →
                  (F : M →ₗ[R] M') → F ∘ₗ D = D' ∘ₗ F → M ⧸ LinearMap.range D →ₗ[R] M' ⧸ LinearMap.range D'
TYPE MATCH MarkedLatticeExtension.squareZero_naturality : ∀ {R : Type ?u.3} [inst : CommRing R] {M M' : Type ?u.4}
  [inst_1 : AddCommGroup M] [inst_2 : AddCommGroup M'] [inst_3 : Module R M] [inst_4 : Module R M'] (D : Module.End R M)
  (D' : Module.End R M') (hD : D * D = 0) (hD' : D' * D' = 0) (F : M →ₗ[R] M') (hF : F ∘ₗ D = D' ∘ₗ F),
  squareZeroImageMap D D' F hF ∘ₗ squareZeroDesc D hD = squareZeroDesc D' hD' ∘ₗ squareZeroQuotientMap D D' F hF ∧
    (∀ (x : M), (squareZeroQuotientMap D D' F hF) ((LinearMap.range D).mkQ x) = (LinearMap.range D').mkQ (F x)) ∧
      ∀ (x : ↥(LinearMap.range D)), ↑((squareZeroImageMap D D' F hF) x) = F ↑x
TYPE MATCH MarkedLatticeExtension.squareZero_factorization : ∀ {R : Type ?u.3} [inst : CommRing R] {M : Type ?u.4}
  [inst_1 : AddCommGroup M] [inst_2 : Module R M] (D : Module.End R M) (hD : D * D = 0),
  1 + D - 1 = (LinearMap.range D).subtype ∘ₗ squareZeroDesc D hD ∘ₗ (LinearMap.range D).mkQ ∧
    1 - (1 + D) = -(LinearMap.range D).subtype ∘ₗ squareZeroDesc D hD ∘ₗ (LinearMap.range D).mkQ ∧
      LinearMap.dualMap (1 - D) - 1 = -LinearMap.dualMap D ∧ -LinearMap.dualMap D * -LinearMap.dualMap D = 0
TYPE MATCH MarkedLatticeExtension.squareZeroKernelMap : {R : Type ?u.3} →
  [inst : CommRing R] →
    {M M' : Type ?u.4} →
      [inst_1 : AddCommGroup M] →
        [inst_2 : AddCommGroup M'] →
          [inst_3 : Module R M] →
            [inst_4 : Module R M'] →
              (D : Module.End R M) →
                (D' : Module.End R M') →
                  (F : M →ₗ[R] M') → F ∘ₗ D = D' ∘ₗ F → ↥(LinearMap.ker D) →ₗ[R] ↥(LinearMap.ker D')
TYPE MATCH MarkedLatticeExtension.squareZeroKernelMap_apply : ∀ {R : Type ?u.3} [inst : CommRing R] {M M' : Type ?u.4}
  [inst_1 : AddCommGroup M] [inst_2 : AddCommGroup M'] [inst_3 : Module R M] [inst_4 : Module R M'] (D : Module.End R M)
  (D' : Module.End R M') (F : M →ₗ[R] M') (hF : F ∘ₗ D = D' ∘ₗ F) (x : ↥(LinearMap.ker D)),
  ↑((squareZeroKernelMap D D' F hF) x) = F ↑x
TYPE MATCH MarkedLatticeExtension.squareZero_maps_comp : ∀ {R : Type ?u.3} [inst : CommRing R] {M M' : Type ?u.4}
  [inst_1 : AddCommGroup M] [inst_2 : AddCommGroup M'] [inst_3 : Module R M] [inst_4 : Module R M'] {M'' : Type ?u.4}
  [inst_5 : AddCommGroup M''] [inst_6 : Module R M''] (D : Module.End R M) (D' : Module.End R M')
  (D'' : Module.End R M'') (F : M →ₗ[R] M') (F' : M' →ₗ[R] M'') (hF : F ∘ₗ D = D' ∘ₗ F) (hF' : F' ∘ₗ D' = D'' ∘ₗ F')
  (hFF : (F' ∘ₗ F) ∘ₗ D = D'' ∘ₗ F' ∘ₗ F),
  squareZeroImageMap D D'' (F' ∘ₗ F) hFF = squareZeroImageMap D' D'' F' hF' ∘ₗ squareZeroImageMap D D' F hF ∧
    squareZeroQuotientMap D D'' (F' ∘ₗ F) hFF = squareZeroQuotientMap D' D'' F' hF' ∘ₗ squareZeroQuotientMap D D' F hF ∧
      squareZeroKernelMap D D'' (F' ∘ₗ F) hFF = squareZeroKernelMap D' D'' F' hF' ∘ₗ squareZeroKernelMap D D' F hF
TYPE MATCH MarkedLatticeExtension.squareZeroKernelQuotientMap : {R : Type ?u.3} →
  [inst : CommRing R] →
    {M M' : Type ?u.4} →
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
TYPE MATCH MarkedLatticeExtension.squareZeroKernelQuotientMap_mk : ∀ {R : Type ?u.3} [inst : CommRing R]
  {M M' : Type ?u.4} [inst_1 : AddCommGroup M] [inst_2 : AddCommGroup M'] [inst_3 : Module R M] [inst_4 : Module R M']
  (D : Module.End R M) (D' : Module.End R M') (F : M →ₗ[R] M') (hF : F ∘ₗ D = D' ∘ₗ F) (x : ↥(LinearMap.ker D)),
  (squareZeroKernelQuotientMap D D' F hF) ((Submodule.comap (LinearMap.ker D).subtype (LinearMap.range D)).mkQ x) =
    (Submodule.comap (LinearMap.ker D').subtype (LinearMap.range D')).mkQ ((squareZeroKernelMap D D' F hF) x)
TYPE MATCH MarkedLatticeExtension.squareZeroKernelInclusion_naturality : ∀ {R : Type ?u.3} [inst : CommRing R]
  {M M' : Type ?u.4} [inst_1 : AddCommGroup M] [inst_2 : AddCommGroup M'] [inst_3 : Module R M] [inst_4 : Module R M']
  (D : Module.End R M) (D' : Module.End R M') (F : M →ₗ[R] M') (hF : F ∘ₗ D = D' ∘ₗ F),
  squareZeroQuotientMap D D' F hF ∘ₗ squareZeroKernelInclusion D =
    squareZeroKernelInclusion D' ∘ₗ squareZeroKernelQuotientMap D D' F hF
TYPE MATCH MarkedLatticeExtension.squareZeroKernelQuotientMap_id : ∀ {R : Type ?u.3} [inst : CommRing R] {M : Type ?u.4}
  [inst_1 : AddCommGroup M] [inst_2 : Module R M] (D : Module.End R M),
  squareZeroKernelQuotientMap D D LinearMap.id ⋯ = LinearMap.id
TYPE MATCH MarkedLatticeExtension.squareZeroKernelQuotientMap_comp : ∀ {R : Type ?u.3} [inst : CommRing R]
  {M M' : Type ?u.4} [inst_1 : AddCommGroup M] [inst_2 : AddCommGroup M'] [inst_3 : Module R M] [inst_4 : Module R M']
  {M'' : Type ?u.4} [inst_5 : AddCommGroup M''] [inst_6 : Module R M''] (D : Module.End R M) (D' : Module.End R M')
  (D'' : Module.End R M'') (F : M →ₗ[R] M') (F' : M' →ₗ[R] M'') (hF : F ∘ₗ D = D' ∘ₗ F) (hF' : F' ∘ₗ D' = D'' ∘ₗ F')
  (hFF : (F' ∘ₗ F) ∘ₗ D = D'' ∘ₗ F' ∘ₗ F),
  squareZeroKernelQuotientMap D D'' (F' ∘ₗ F) hFF =
    squareZeroKernelQuotientMap D' D'' F' hF' ∘ₗ squareZeroKernelQuotientMap D D' F hF
TYPE MATCH MarkedLatticeExtension.squareZero_maps_id : ∀ {R : Type ?u.3} [inst : CommRing R] {M : Type ?u.4}
  [inst_1 : AddCommGroup M] [inst_2 : Module R M] (D : Module.End R M),
  squareZeroImageMap D D LinearMap.id ⋯ = LinearMap.id ∧
    squareZeroQuotientMap D D LinearMap.id ⋯ = LinearMap.id ∧ squareZeroKernelMap D D LinearMap.id ⋯ = LinearMap.id
TYPE MATCH MarkedLatticeExtension.squareZeroImageEquiv : {R : Type ?u.3} →
  [inst : CommRing R] →
    {M M' : Type ?u.4} →
      [inst_1 : AddCommGroup M] →
        [inst_2 : AddCommGroup M'] →
          [inst_3 : Module R M] →
            [inst_4 : Module R M'] →
              (D : Module.End R M) →
                (D' : Module.End R M') →
                  (F : M ≃ₗ[R] M') → ↑F ∘ₗ D = D' ∘ₗ ↑F → ↥(LinearMap.range D) ≃ₗ[R] ↥(LinearMap.range D')
TYPE MATCH MarkedLatticeExtension.squareZeroQuotientEquiv : {R : Type ?u.3} →
  [inst : CommRing R] →
    {M M' : Type ?u.4} →
      [inst_1 : AddCommGroup M] →
        [inst_2 : AddCommGroup M'] →
          [inst_3 : Module R M] →
            [inst_4 : Module R M'] →
              (D : Module.End R M) →
                (D' : Module.End R M') →
                  (F : M ≃ₗ[R] M') → ↑F ∘ₗ D = D' ∘ₗ ↑F → (M ⧸ LinearMap.range D) ≃ₗ[R] M' ⧸ LinearMap.range D'
TYPE MATCH MarkedLatticeExtension.squareZeroKernelEquiv : {R : Type ?u.3} →
  [inst : CommRing R] →
    {M M' : Type ?u.4} →
      [inst_1 : AddCommGroup M] →
        [inst_2 : AddCommGroup M'] →
          [inst_3 : Module R M] →
            [inst_4 : Module R M'] →
              (D : Module.End R M) →
                (D' : Module.End R M') →
                  (F : M ≃ₗ[R] M') → ↑F ∘ₗ D = D' ∘ₗ ↑F → ↥(LinearMap.ker D) ≃ₗ[R] ↥(LinearMap.ker D')
TYPE MATCH MarkedLatticeExtension.squareZeroKernelQuotientEquiv : {R : Type ?u.3} →
  [inst : CommRing R] →
    {M M' : Type ?u.4} →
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
TYPE MATCH MarkedLatticeExtension.squareZero_equivs_toLinearMap : ∀ {R : Type ?u.3} [inst : CommRing R]
  {M M' : Type ?u.4} [inst_1 : AddCommGroup M] [inst_2 : AddCommGroup M'] [inst_3 : Module R M] [inst_4 : Module R M']
  (D : Module.End R M) (D' : Module.End R M') (F : M ≃ₗ[R] M') (hF : ↑F ∘ₗ D = D' ∘ₗ ↑F),
  ↑(squareZeroImageEquiv D D' F hF) = squareZeroImageMap D D' (↑F) hF ∧
    ↑(squareZeroQuotientEquiv D D' F hF) = squareZeroQuotientMap D D' (↑F) hF ∧
      ↑(squareZeroKernelEquiv D D' F hF) = squareZeroKernelMap D D' (↑F) hF ∧
        ↑(squareZeroKernelQuotientEquiv D D' F hF) = squareZeroKernelQuotientMap D D' (↑F) hF
TYPE MATCH MarkedLatticeExtension.squareZero_integral_criterion : ∀ {K : Type ?u.2} [inst : AddCommGroup K]
  [Module.Free ℤ K] [Module.Finite ℤ K] (D : Module.End ℤ K),
  D * D = 0 →
    (LinearMap.ker D).toAddSubgroup.NSMulSaturated ∧
      (LinearMap.ker D = LinearMap.range D ↔
          (LinearMap.range D).toAddSubgroup.NSMulSaturated ∧
            Module.finrank ℤ K = 2 * Module.finrank ℤ ↥(LinearMap.range D)) ∧
        (LinearMap.ker D = LinearMap.range D →
          Module.Free ℤ (K ⧸ LinearMap.range D) ∧ Module.Finite ℤ (K ⧸ LinearMap.range D))
TYPE MATCH MarkedLatticeExtension.squareZeroBlockEquiv : {K : Type ?u.2} →
  [inst : AddCommGroup K] →
    [Module.Free ℤ K] →
      [Module.Finite ℤ K] →
        (D : Module.End ℤ K) →
          {r : ℕ} →
            (bq : Module.Basis (Fin r) ℤ (K ⧸ LinearMap.range D)) →
              Module.Basis (Fin r) ℤ ↥(LinearMap.range D) →
                (lifts : Fin r → K) →
                  (∀ (i : Fin r), (LinearMap.range D).mkQ (lifts i) = bq i) → ((Fin r → ℤ) × (Fin r → ℤ)) ≃ₗ[ℤ] K
TYPE MATCH MarkedLatticeExtension.squareZero_block : ∀ {K : Type ?u.2} [inst : AddCommGroup K]
  [inst_1 : Module.Free ℤ K] [inst_2 : Module.Finite ℤ K] (D : Module.End ℤ K) (hD : D * D = 0),
  LinearMap.ker D = LinearMap.range D →
    ∀ {r : ℕ} (bq : Module.Basis (Fin r) ℤ (K ⧸ LinearMap.range D)) (bl : Module.Basis (Fin r) ℤ ↥(LinearMap.range D))
      (lifts : Fin r → K) (hlifts : ∀ (i : Fin r), (LinearMap.range D).mkQ (lifts i) = bq i),
      have B := (LinearMap.toMatrix bq bl) (squareZeroDesc D hD);
      have e := squareZeroBlockEquiv D bq bl lifts hlifts;
      IsUnit B.det ∧
        (∀ (x y : Fin r → ℤ), e.symm (D (e (x, y))) = (0, B.mulVec x)) ∧
          ∀ (x y : Fin r → ℤ), e.symm ((1 + D) (e (x, y))) = (x, B.mulVec x + y)
TYPE MATCH MarkedLatticeExtension.doubledSquareZero : Module.End ℤ (ℤ × ℤ)
TYPE MATCH MarkedLatticeExtension.doubledSquareZero_counterexample : doubledSquareZero * doubledSquareZero = 0 ∧
  Module.finrank ℤ ↥(LinearMap.range doubledSquareZero) = 1 ∧
    ¬(LinearMap.range doubledSquareZero).toAddSubgroup.NSMulSaturated ∧
      Nonempty
        (↥(LinearMap.ker doubledSquareZero) ⧸
            Submodule.comap (LinearMap.ker doubledSquareZero).subtype (LinearMap.range doubledSquareZero) ≃+
          ZMod 2)
TYPE MATCH MarkedLatticeExtension.squareZeroBlockEquiv_apply : ∀ {K : Type ?u.2} [inst : AddCommGroup K]
  [inst_1 : Module.Free ℤ K] [inst_2 : Module.Finite ℤ K] (D : Module.End ℤ K) {r : ℕ}
  (bq : Module.Basis (Fin r) ℤ (K ⧸ LinearMap.range D)) (bl : Module.Basis (Fin r) ℤ ↥(LinearMap.range D))
  (lifts : Fin r → K) (hlifts : ∀ (i : Fin r), (LinearMap.range D).mkQ (lifts i) = bq i) (x y : Fin r → ℤ),
  (squareZeroBlockEquiv D bq bl lifts hlifts) (x, y) = ∑ i, x i • lifts i + ∑ i, y i • ↑(bl i)
TYPE MATCH MarkedLatticeExtension.squareZeroCharacter : {K : Type ?u.2} →
  [inst : AddCommGroup K] → (D : Module.End ℤ K) → (gamma : K →ₗ[ℤ] ℤ) → gamma ∘ₗ D = 0 → K ⧸ LinearMap.range D →ₗ[ℤ] ℤ
TYPE MATCH MarkedLatticeExtension.squareZeroCharacterInclusion : {K : Type ?u.2} →
  [inst : AddCommGroup K] →
    (D : Module.End ℤ K) →
      (gamma : K →ₗ[ℤ] ℤ) →
        ↥gamma.ker ⧸ Submodule.comap gamma.ker.subtype (LinearMap.range D) →ₗ[ℤ] K ⧸ LinearMap.range D
TYPE MATCH MarkedLatticeExtension.squareZero_character_exact : ∀ {K : Type ?u.2} [inst : AddCommGroup K]
  (D : Module.End ℤ K) (gamma : K →ₗ[ℤ] ℤ),
  Function.Surjective ⇑gamma →
    ∀ (h : gamma ∘ₗ D = 0),
      LinearMap.range D ≤ gamma.ker ∧
        Function.Injective ⇑(squareZeroCharacterInclusion D gamma) ∧
          (squareZeroCharacterInclusion D gamma).range = (squareZeroCharacter D gamma h).ker ∧
            Function.Surjective ⇑(squareZeroCharacter D gamma h) ∧
              ∀ (x : K), (squareZeroCharacter D gamma h) ((LinearMap.range D).mkQ x) = gamma x
TYPE MATCH MarkedLatticeExtension.squareZeroCharacterInclusion_mk : ∀ {K : Type ?u.2} [inst : AddCommGroup K]
  (D : Module.End ℤ K) (gamma : K →ₗ[ℤ] ℤ) (x : ↥gamma.ker),
  (squareZeroCharacterInclusion D gamma) ((Submodule.comap gamma.ker.subtype (LinearMap.range D)).mkQ x) =
    (LinearMap.range D).mkQ ↑x
TYPE MATCH MarkedLatticeExtension.squareZero_character_equivariant : ∀ {G K : Type ?u.2} [inst : Group G]
  [inst_1 : AddCommGroup K] (D : Module.End ℤ K) (gamma : K →ₗ[ℤ] ℤ) (h : gamma ∘ₗ D = 0) (A : G →* Aut K),
  (∀ (g : G) (k : K), gamma ((A g) k) = gamma k) →
    ∀ (hstable : ∀ (g : G), ∀ k ∈ LinearMap.range D, (A g) k ∈ LinearMap.range D) (g : G) (x : K ⧸ LinearMap.range D),
      (squareZeroCharacter D gamma h) (((quotientModuleAction A (LinearMap.range D) hstable) g) x) =
        (squareZeroCharacter D gamma h) x
TYPE MATCH MarkedLatticeExtension.exteriorForm : {R : Type ?u.3} →
  [inst : CommRing R] →
    {M : Type ?u.4} →
      [inst_1 : AddCommGroup M] →
        [inst_2 : Module R M] →
          (n : ℕ) → Module.Basis (Fin 1) R ↥(⋀[R]^(n + 2) M) → ↥(⋀[R]^n M) →ₗ[R] M [⋀^Fin 2]→ₗ[R] R
TYPE MATCH MarkedLatticeExtension.exteriorForm_spec : ∀ {R : Type ?u.3} [inst : CommRing R] {M : Type ?u.4}
  [inst_1 : AddCommGroup M] [inst_2 : Module R M] (n : ℕ) (omega : Module.Basis (Fin 1) R ↥(⋀[R]^(n + 2) M))
  (q : ↥(⋀[R]^n M)) (x y : M),
  ((exteriorForm n omega) q) ![x, y] • ↑(omega 0) = (ExteriorAlgebra.ι R) x * (ExteriorAlgebra.ι R) y * ↑q
TYPE MATCH MarkedLatticeExtension.exteriorForm_unique : ∀ {R : Type ?u.3} [inst : CommRing R] {M : Type ?u.4}
  [inst_1 : AddCommGroup M] [inst_2 : Module R M] (n : ℕ) (omega : Module.Basis (Fin 1) R ↥(⋀[R]^(n + 2) M))
  (q : ↥(⋀[R]^n M)) (Q : M [⋀^Fin 2]→ₗ[R] R),
  (∀ (x y : M), Q ![x, y] • ↑(omega 0) = (ExteriorAlgebra.ι R) x * (ExteriorAlgebra.ι R) y * ↑q) →
    Q = (exteriorForm n omega) q
TYPE MATCH MarkedLatticeExtension.exteriorForm_alternating : ∀ {R : Type ?u.3} [inst : CommRing R] {M : Type ?u.4}
  [inst_1 : AddCommGroup M] [inst_2 : Module R M] (n : ℕ) (omega : Module.Basis (Fin 1) R ↥(⋀[R]^(n + 2) M))
  (q : ↥(⋀[R]^n M)) (x y : M),
  ((exteriorForm n omega) q) ![x, x] = 0 ∧ ((exteriorForm n omega) q) ![y, x] = -((exteriorForm n omega) q) ![x, y]
TYPE MATCH MarkedLatticeExtension.exteriorFormEquiv : {R : Type ?u.3} →
  [inst : CommRing R] →
    {M : Type ?u.4} →
      [inst_1 : AddCommGroup M] →
        [inst_2 : Module R M] →
          (n : ℕ) →
            Module.Basis (Fin (n + 2)) R M →
              Module.Basis (Fin 1) R ↥(⋀[R]^(n + 2) M) → ↥(⋀[R]^n M) ≃ₗ[R] M [⋀^Fin 2]→ₗ[R] R
TYPE MATCH MarkedLatticeExtension.exteriorFormEquiv_toLinearMap : ∀ {R : Type ?u.3} [inst : CommRing R] {M : Type ?u.4}
  [inst_1 : AddCommGroup M] [inst_2 : Module R M] (n : ℕ) (b : Module.Basis (Fin (n + 2)) R M)
  (omega : Module.Basis (Fin 1) R ↥(⋀[R]^(n + 2) M)), ↑(exteriorFormEquiv n b omega) = exteriorForm n omega
TYPE MATCH MarkedLatticeExtension.volumeEquiv : {R : Type ?u.3} →
  [inst : CommRing R] →
    {M : Type ?u.4} →
      [inst_1 : AddCommGroup M] → [inst_2 : Module R M] → {d : ℕ} → Module.Basis (Fin d) R M → ↥(⋀[R]^d M) ≃ₗ[R] R
TYPE MATCH MarkedLatticeExtension.map_top_eq_det_smul : ∀ {R : Type ?u.3} [inst : CommRing R] {M : Type ?u.4}
  [inst_1 : AddCommGroup M] [inst_2 : Module R M] {d : ℕ} (b : Module.Basis (Fin d) R M) (F : M →ₗ[R] M)
  (z : ↥(⋀[R]^d M)), (exteriorPower.map d F) z = LinearMap.det F • z
TYPE MATCH MarkedLatticeExtension.exteriorForm_naturality : ∀ {R : Type ?u.3} [inst : CommRing R] {M M' : Type ?u.4}
  [inst_1 : AddCommGroup M] [inst_2 : AddCommGroup M'] [inst_3 : Module R M] [inst_4 : Module R M'] (n : ℕ)
  (omega : Module.Basis (Fin 1) R ↥(⋀[R]^(n + 2) M)) (omega' : Module.Basis (Fin 1) R ↥(⋀[R]^(n + 2) M'))
  (F : M ≃ₗ[R] M'),
  (exteriorPower.map (n + 2) ↑F) (omega 0) = omega' 0 →
    ∀ (q : ↥(⋀[R]^n M)) (x y : M),
      ((exteriorForm n omega') ((exteriorPower.map n ↑F) q)) ![F x, F y] = ((exteriorForm n omega) q) ![x, y]
TYPE MATCH MarkedLatticeExtension.exteriorForm_determinant : ∀ {R : Type ?u.3} [inst : CommRing R] {M : Type ?u.4}
  [inst_1 : AddCommGroup M] [inst_2 : Module R M] (n : ℕ) (b : Module.Basis (Fin (n + 2)) R M)
  (omega : Module.Basis (Fin 1) R ↥(⋀[R]^(n + 2) M)) (F : M ≃ₗ[R] M) (q : ↥(⋀[R]^n M)) (x y : M),
  ((exteriorForm n omega) ((exteriorPower.map n ↑F) q)) ![F x, F y] =
    LinearMap.det ↑F * ((exteriorForm n omega) q) ![x, y]
TYPE MATCH MarkedLatticeExtension.exteriorForm_invariant_iff : ∀ {R : Type ?u.3} [inst : CommRing R] {M : Type ?u.4}
  [inst_1 : AddCommGroup M] [inst_2 : Module R M] (n : ℕ) (b : Module.Basis (Fin (n + 2)) R M)
  (omega : Module.Basis (Fin 1) R ↥(⋀[R]^(n + 2) M)) (F : M ≃ₗ[R] M),
  LinearMap.det ↑F = 1 →
    ∀ (q : ↥(⋀[R]^n M)),
      (∀ (x y : M), ((exteriorForm n omega) q) ![F x, F y] = ((exteriorForm n omega) q) ![x, y]) ↔
        (exteriorPower.map n ↑F) q = q
TYPE MATCH MarkedLatticeExtension.volumeBasisFour : {R : Type ?u.3} →
  [inst : CommRing R] →
    {M : Type ?u.4} →
      [inst_1 : AddCommGroup M] → [inst_2 : Module R M] → Module.Basis (Fin 4) R M → Module.Basis (Fin 1) R ↥(⋀[R]^4 M)
TYPE MATCH MarkedLatticeExtension.volumeBasisFour_value : ∀ {R : Type ?u.3} [inst : CommRing R] {M : Type ?u.4}
  [inst_1 : AddCommGroup M] [inst_2 : Module R M] (b : Module.Basis (Fin 4) R M),
  (volumeBasisFour b) 0 = (exteriorPower.ιMulti R 4) ⇑b
TYPE MATCH MarkedLatticeExtension.bivectorFour : {R : Type ?u.3} →
  [inst : CommRing R] →
    {M : Type ?u.4} →
      [inst_1 : AddCommGroup M] → [inst_2 : Module R M] → Module.Basis (Fin 4) R M → (Fin 6 → R) → ↥(⋀[R]^2 M)
TYPE MATCH MarkedLatticeExtension.complementaryMatrix : {R : Type ?u.2} →
  [CommRing R] → (Fin 6 → R) → Matrix (Fin 4) (Fin 4) R
TYPE MATCH MarkedLatticeExtension.pfaffianFour : {R : Type ?u.2} → [CommRing R] → (Fin 6 → R) → R
TYPE MATCH MarkedLatticeExtension.exteriorForm_coordinates_four : ∀ {R : Type ?u.3} [inst : CommRing R] {M : Type ?u.4}
  [inst_1 : AddCommGroup M] [inst_2 : Module R M] (b : Module.Basis (Fin 4) R M) (q : Fin 6 → R),
  (∀ (i j : Fin 4), ((exteriorForm 2 (volumeBasisFour b)) (bivectorFour b q)) ![b i, b j] = complementaryMatrix q i j) ∧
    ((exteriorPower.wedge R 2 2) (bivectorFour b q)) (bivectorFour b q) = (2 * pfaffianFour q) • (volumeBasisFour b) 0 ∧
      (complementaryMatrix q).det = pfaffianFour q ^ 2
TYPE MATCH MarkedLatticeExtension.two_block_determinant : ∀ (a b : ℤ),
  (complementaryMatrix ![0, 0, b, a, 0, 0]).det = (a * b) ^ 2 ∧
    (IsUnit (complementaryMatrix ![0, 0, b, a, 0, 0]).det ↔ (a * b).natAbs = 1) ∧
      ((complementaryMatrix ![0, 0, ↑b, ↑a, 0, 0]).det ≠ 0 ↔ a * b ≠ 0)
TYPE MATCH MarkedLatticeExtension.negVolume : {R : Type ?u.3} →
  [inst : CommRing R] →
    {M : Type ?u.4} →
      [inst_1 : AddCommGroup M] →
        [inst_2 : Module R M] →
          (n : ℕ) → Module.Basis (Fin 1) R ↥(⋀[R]^(n + 2) M) → Module.Basis (Fin 1) R ↥(⋀[R]^(n + 2) M)
TYPE MATCH MarkedLatticeExtension.negVolume_value : ∀ {R : Type ?u.3} [inst : CommRing R] {M : Type ?u.4}
  [inst_1 : AddCommGroup M] [inst_2 : Module R M] (n : ℕ) (omega : Module.Basis (Fin 1) R ↥(⋀[R]^(n + 2) M)),
  (negVolume n omega) 0 = -omega 0
TYPE MATCH MarkedLatticeExtension.exteriorForm_signs : ∀ {R : Type ?u.3} [inst : CommRing R] {M : Type ?u.4}
  [inst_1 : AddCommGroup M] [inst_2 : Module R M] (n : ℕ) (omega : Module.Basis (Fin 1) R ↥(⋀[R]^(n + 2) M))
  (q : ↥(⋀[R]^n M)),
  (exteriorForm n omega) (-q) = -(exteriorForm n omega) q ∧
    (exteriorForm n (negVolume n omega)) q = -(exteriorForm n omega) q ∧
      (exteriorForm n (negVolume n omega)) (-q) = (exteriorForm n omega) q
TYPE MATCH MarkedLatticeExtension.exterior_generator_sign : ∀ {K : Type ?u.2} [inst : AddCommGroup K]
  (omega : Module.Basis (Fin 1) ℤ ↥(⋀[ℤ]^4 K)) (q : ↥(⋀[ℤ]^2 K)) (x y : K),
  ((exteriorForm 2 omega) q) ![x, y] = 1 ∨ ((exteriorForm 2 omega) q) ![x, y] = -1 →
    (∃! q', (q' = q ∨ q' = -q) ∧ ((exteriorForm 2 omega) q') ![x, y] = 1) ∧
      ((exteriorPower.wedge ℤ 2 2) (-q)) (-q) = ((exteriorPower.wedge ℤ 2 2) q) q
TYPE MATCH MarkedLatticeExtension.bivectorMatrix : {R : Type ?u.2} →
  [CommRing R] → (Fin 6 → R) → Matrix (Fin 4) (Fin 4) R
TYPE MATCH MarkedLatticeExtension.bivectorMatrix_alternating : ∀ {R : Type ?u.2} [inst : CommRing R] (q : Fin 6 → R),
  (bivectorMatrix q).transpose = -bivectorMatrix q ∧ ∀ (i : Fin 4), bivectorMatrix q i i = 0
TYPE MATCH MarkedLatticeExtension.complementaryMatrix_mul_bivectorMatrix : ∀ {R : Type ?u.2} [inst : CommRing R]
  (q : Fin 6 → R), complementaryMatrix q * bivectorMatrix q = -pfaffianFour q • 1
TYPE MATCH MarkedLatticeExtension.bivectorMatrix_mul_complementaryMatrix : ∀ {R : Type ?u.2} [inst : CommRing R]
  (q : Fin 6 → R), bivectorMatrix q * complementaryMatrix q = -pfaffianFour q • 1
TYPE MATCH MarkedLatticeExtension.bivectorMatrix_invariant : ∀ (q : Fin 6 → ℤ),
  pfaffianFour q ≠ 0 →
    ∀ (T : GL (Fin 4) ℤ),
      (↑T).transpose * complementaryMatrix q * ↑T = complementaryMatrix q →
        have A := (↑T⁻¹).transpose;
        A.transpose * bivectorMatrix q * A = bivectorMatrix q
TYPE MATCH MarkedLatticeExtension.bivectorMatrix_scaled_inverse : ∀ (q : Fin 6 → ℤ),
  pfaffianFour q ≠ 0 →
    ∀ (c : ℤ),
      -↑c • ((complementaryMatrix q).map ⇑(Int.castRingHom ℚ))⁻¹ =
        (↑c / ↑(pfaffianFour q)) • (bivectorMatrix q).map ⇑(Int.castRingHom ℚ)
TYPE MATCH MarkedLatticeExtension.scaledInverse : {d : ℕ} →
  (Q : Matrix (Fin d) (Fin d) ℤ) →
    (c : ℤ) → (∀ (i j : Fin d), ∃ z, ↑z = -↑c * (Q.map ⇑(Int.castRingHom ℚ))⁻¹ i j) → Matrix (Fin d) (Fin d) ℤ
TYPE MATCH MarkedLatticeExtension.scaledInverse_spec : ∀ {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℤ) (c : ℤ)
  (hint : ∀ (i j : Fin d), ∃ z, ↑z = -↑c * (Q.map ⇑(Int.castRingHom ℚ))⁻¹ i j),
  (scaledInverse Q c hint).map ⇑(Int.castRingHom ℚ) = -↑c • (Q.map ⇑(Int.castRingHom ℚ))⁻¹
TYPE MATCH MarkedLatticeExtension.scaledInverse_alternating : ∀ {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℤ) (c : ℤ),
  Q.transpose = -Q →
    ∀ (hint : ∀ (i j : Fin d), ∃ z, ↑z = -↑c * (Q.map ⇑(Int.castRingHom ℚ))⁻¹ i j),
      (scaledInverse Q c hint).transpose = -scaledInverse Q c hint ∧ ∀ (i : Fin d), scaledInverse Q c hint i i = 0
TYPE MATCH MarkedLatticeExtension.scaledInverse_invariant : ∀ {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℤ) (c : ℤ)
  (hint : ∀ (i j : Fin d), ∃ z, ↑z = -↑c * (Q.map ⇑(Int.castRingHom ℚ))⁻¹ i j) (T : GL (Fin d) ℤ),
  (↑T).transpose * Q * ↑T = Q →
    have A := (↑T⁻¹).transpose;
    A.transpose * scaledInverse Q c hint * A = scaledInverse Q c hint
TYPE MATCH MarkedLatticeExtension.alternatingMatrix : {K : Type ?u.2} →
  [inst : AddCommGroup K] → {d : ℕ} → Module.Basis (Fin d) ℤ K → K [⋀^Fin 2]→ₗ[ℤ] ℤ → Matrix (Fin d) (Fin d) ℤ
TYPE MATCH MarkedLatticeExtension.scaledInverseDualForm : {K : Type ?u.2} →
  [inst : AddCommGroup K] →
    {d : ℕ} →
      (b : Module.Basis (Fin d) ℤ K) →
        (Q : K [⋀^Fin 2]→ₗ[ℤ] ℤ) →
          (c : ℤ) →
            (∀ (i j : Fin d), ∃ z, ↑z = -↑c * ((alternatingMatrix b Q).map ⇑(Int.castRingHom ℚ))⁻¹ i j) →
              Module.Dual ℤ K [⋀^Fin 2]→ₗ[ℤ] ℤ
TYPE MATCH MarkedLatticeExtension.scaledInverseDualForm_apply : ∀ {K : Type ?u.2} [inst : AddCommGroup K] {d : ℕ}
  (b : Module.Basis (Fin d) ℤ K) (Q : K [⋀^Fin 2]→ₗ[ℤ] ℤ) (c : ℤ)
  (hint : ∀ (i j : Fin d), ∃ z, ↑z = -↑c * ((alternatingMatrix b Q).map ⇑(Int.castRingHom ℚ))⁻¹ i j)
  (phi psi : Module.Dual ℤ K),
  (scaledInverseDualForm b Q c hint) ![phi, psi] =
    ∑ i, ∑ j, phi (b i) * scaledInverse (alternatingMatrix b Q) c hint i j * psi (b j)
TYPE MATCH MarkedLatticeExtension.scaledInverseDualForm_contragredient : ∀ {K : Type ?u.2} [inst : AddCommGroup K]
  {d : ℕ} (b : Module.Basis (Fin d) ℤ K) (Q : K [⋀^Fin 2]→ₗ[ℤ] ℤ) (c : ℤ)
  (hint : ∀ (i j : Fin d), ∃ z, ↑z = -↑c * ((alternatingMatrix b Q).map ⇑(Int.castRingHom ℚ))⁻¹ i j) (T : K ≃ₗ[ℤ] K),
  (∀ (x y : K), Q ![T x, T y] = Q ![x, y]) →
    ∀ (phi psi : Module.Dual ℤ K),
      (scaledInverseDualForm b Q c hint) ![T.symm.dualMap phi, T.symm.dualMap psi] =
        (scaledInverseDualForm b Q c hint) ![phi, psi]
TYPE MATCH ProjectorExchange.complement : {B : Type ?u.2} → [inst : Ring B] → Pair B → B
TYPE MATCH ProjectorExchange.Primitive : {E : Type ?u.2} →
  [inst : AddCommGroup E] → [inst_1 : Module ℤ E] → Submodule ℤ E → Prop
TYPE MATCH ProjectorExchange.IntegralOrientation : (E : Type ?u.2) → [inst : AddCommGroup E] → [Module ℤ E] → Type ?u.2
TYPE MATCH ProjectorExchange.complement_identities : ∀ {B : Type ?u.2} [inst : Ring B] (s : Pair B),
  complement s ^ 2 = complement s ∧
    s.P * complement s = 0 ∧
      complement s * s.P = 0 ∧
        s.P + complement s = 1 ∧
          s.F * s.P = complement s * s.F ∧ s.P * s.F = s.F * complement s ∧ s.F * complement s * s.F = s.P
TYPE MATCH ProjectorExchange.complement_range_ker : ∀ {R : Type ?u.4} [inst : CommRing R] {E : Type ?u.3}
  [inst_1 : AddCommGroup E] [inst_2 : Module R E] (s : Pair (End R E)),
  (complement s).range = LinearMap.ker s.P ∧ LinearMap.range s.P = (complement s).ker
TYPE MATCH ProjectorExchange.exchangeEquiv : {R : Type ?u.4} →
  [inst : CommRing R] →
    {E : Type ?u.3} →
      [inst_1 : AddCommGroup E] →
        [inst_2 : Module R E] → (s : Pair (End R E)) → (↥(LinearMap.range s.P) × ↥(LinearMap.range s.P)) ≃ₗ[R] E
TYPE MATCH ProjectorExchange.exchangeEquiv_apply : ∀ {R : Type ?u.4} [inst : CommRing R] {E : Type ?u.3}
  [inst_1 : AddCommGroup E] [inst_2 : Module R E] (s : Pair (End R E)) (a b : ↥(LinearMap.range s.P)),
  (exchangeEquiv s) (a, b) = ↑a + s.F ↑b
TYPE MATCH ProjectorExchange.exchangeEquiv_symm_apply : ∀ {R : Type ?u.4} [inst : CommRing R] {E : Type ?u.3}
  [inst_1 : AddCommGroup E] [inst_2 : Module R E] (s : Pair (End R E)) (x : E),
  ↑((exchangeEquiv s).symm x).1 = s.P x ∧ ↑((exchangeEquiv s).symm x).2 = s.P (s.F x)
TYPE MATCH ProjectorExchange.exchange_coordinates : ∀ {R : Type ?u.4} [inst : CommRing R] {E : Type ?u.3}
  [inst_1 : AddCommGroup E] [inst_2 : Module R E] (s : Pair (End R E)) (a b : ↥(LinearMap.range s.P)),
  s.P ((exchangeEquiv s) (a, b)) = (exchangeEquiv s) (a, 0) ∧
    s.F ((exchangeEquiv s) (a, b)) = (exchangeEquiv s) (b, a) ∧
      IsCompl (LinearMap.range s.P) (Submodule.map s.F (LinearMap.range s.P)) ∧
        Submodule.map s.F (LinearMap.range s.P) = (complement s).range
TYPE MATCH ProjectorExchange.standardPair : (R : Type ?u.4) →
  [inst : CommRing R] → (W : Type ?u.3) → [inst_1 : AddCommGroup W] → [inst_2 : Module R W] → Pair (End R (W × W))
TYPE MATCH ProjectorExchange.standardPair_apply : ∀ (R : Type ?u.4) [inst : CommRing R] (W : Type ?u.3)
  [inst_1 : AddCommGroup W] [inst_2 : Module R W] (a b : W),
  (standardPair R W).P (a, b) = (a, 0) ∧ (standardPair R W).F (a, b) = (b, a)
TYPE MATCH ProjectorExchange.Intertwines : {R : Type ?u.6} →
  [inst : CommRing R] →
    {E : Type ?u.5} →
      {E' : Type ?u.4} →
        [inst_1 : AddCommGroup E] →
          [inst_2 : Module R E] →
            [inst_3 : AddCommGroup E'] → [inst_4 : Module R E'] → Pair (End R E) → Pair (End R E') → (E →ₗ[R] E') → Prop
TYPE MATCH ProjectorExchange.diagonalIntertwiner : {R : Type ?u.6} →
  [inst : CommRing R] →
    {E : Type ?u.5} →
      {E' : Type ?u.4} →
        [inst_1 : AddCommGroup E] →
          [inst_2 : Module R E] →
            [inst_3 : AddCommGroup E'] →
              [inst_4 : Module R E'] →
                (s : Pair (End R E)) →
                  (t : Pair (End R E')) → (↥(LinearMap.range s.P) →ₗ[R] ↥(LinearMap.range t.P)) → E →ₗ[R] E'
TYPE MATCH ProjectorExchange.intertwinerEquiv : {R : Type ?u.6} →
  [inst : CommRing R] →
    {E : Type ?u.5} →
      {E' : Type ?u.4} →
        [inst_1 : AddCommGroup E] →
          [inst_2 : Module R E] →
            [inst_3 : AddCommGroup E'] →
              [inst_4 : Module R E'] →
                (s : Pair (End R E)) →
                  (t : Pair (End R E')) →
                    { h // Intertwines s t h } ≃ (↥(LinearMap.range s.P) →ₗ[R] ↥(LinearMap.range t.P))
TYPE MATCH ProjectorExchange.intertwinerEquiv_symm_apply : ∀ {R : Type ?u.6} [inst : CommRing R] {E : Type ?u.5}
  {E' : Type ?u.4} [inst_1 : AddCommGroup E] [inst_2 : Module R E] [inst_3 : AddCommGroup E'] [inst_4 : Module R E']
  (s : Pair (End R E)) (t : Pair (End R E')) (a : ↥(LinearMap.range s.P) →ₗ[R] ↥(LinearMap.range t.P)),
  ↑((intertwinerEquiv s t).symm a) = diagonalIntertwiner s t a
TYPE MATCH ProjectorExchange.diagonalIntertwiner_id : ∀ {R : Type ?u.4} [inst : CommRing R] {E : Type ?u.3}
  [inst_1 : AddCommGroup E] [inst_2 : Module R E] (s : Pair (End R E)),
  diagonalIntertwiner s s LinearMap.id = LinearMap.id
TYPE MATCH ProjectorExchange.diagonalIntertwiner_comp : ∀ {R : Type ?u.8} [inst : CommRing R] {E : Type ?u.7}
  {E' : Type ?u.6} {E'' : Type ?u.5} [inst_1 : AddCommGroup E] [inst_2 : Module R E] [inst_3 : AddCommGroup E']
  [inst_4 : Module R E'] [inst_5 : AddCommGroup E''] [inst_6 : Module R E''] (s : Pair (End R E)) (t : Pair (End R E'))
  (q : Pair (End R E'')) (a : ↥(LinearMap.range s.P) →ₗ[R] ↥(LinearMap.range t.P))
  (b : ↥(LinearMap.range t.P) →ₗ[R] ↥(LinearMap.range q.P)),
  diagonalIntertwiner s q (b ∘ₗ a) = diagonalIntertwiner t q b ∘ₗ diagonalIntertwiner s t a
TYPE MATCH ProjectorExchange.commutant : {R : Type ?u.4} →
  [inst : CommRing R] →
    {E : Type ?u.3} → [inst_1 : AddCommGroup E] → [inst_2 : Module R E] → Pair (End R E) → Subalgebra R (End R E)
TYPE MATCH ProjectorExchange.commutantEquiv : {R : Type ?u.4} →
  [inst : CommRing R] →
    {E : Type ?u.3} →
      [inst_1 : AddCommGroup E] →
        [inst_2 : Module R E] → (s : Pair (End R E)) → ↥(commutant s) ≃ₐ[R] End R ↥(LinearMap.range s.P)
TYPE MATCH ProjectorExchange.commutantEquiv_symm_apply : ∀ {R : Type ?u.4} [inst : CommRing R] {E : Type ?u.3}
  [inst_1 : AddCommGroup E] [inst_2 : Module R E] (s : Pair (End R E)) (a : End R ↥(LinearMap.range s.P)),
  ↑((commutantEquiv s).symm a) = diagonalIntertwiner s s a
TYPE MATCH ProjectorExchange.commutantUnitsEquiv : {R : Type ?u.4} →
  [inst : CommRing R] →
    {E : Type ?u.3} →
      [inst_1 : AddCommGroup E] →
        [inst_2 : Module R E] →
          (s : Pair (End R E)) → (↥(commutant s))ˣ ≃* ↥(LinearMap.range s.P) ≃ₗ[R] ↥(LinearMap.range s.P)
TYPE MATCH ProjectorExchange.commutantUnitsEquiv_apply : ∀ {R : Type ?u.4} [inst : CommRing R] {E : Type ?u.3}
  [inst_1 : AddCommGroup E] [inst_2 : Module R E] (s : Pair (End R E)) (a : (↥(commutant s))ˣ),
  ↑((commutantUnitsEquiv s) a) = (commutantEquiv s) ↑a
TYPE MATCH ProjectorExchange.matrixUnits : {B : Type ?u.2} → [inst : Ring B] → Pair B → Matrix (Fin 2) (Fin 2) B
TYPE MATCH ProjectorExchange.matrixUnits_mul : ∀ {B : Type ?u.2} [inst : Ring B] (s : Pair B) (i j k l : Fin 2),
  matrixUnits s i j * matrixUnits s k l = if j = k then matrixUnits s i l else 0
TYPE MATCH ProjectorExchange.matrixUnits_sum : ∀ {B : Type ?u.2} [inst : Ring B] (s : Pair B),
  matrixUnits s 0 0 + matrixUnits s 1 1 = 1 ∧ matrixUnits s 0 1 + matrixUnits s 1 0 = s.F
TYPE MATCH ProjectorExchange.projectorMatrix : (R : Type ?u.2) → [CommRing R] → Matrix (Fin 2) (Fin 2) R
TYPE MATCH ProjectorExchange.exchangeMatrix : (R : Type ?u.2) → [CommRing R] → Matrix (Fin 2) (Fin 2) R
TYPE MATCH ProjectorExchange.presentationRel : (R : Type ?u.2) →
  [inst : CommRing R] → FreeAlgebra R (Fin 2) → FreeAlgebra R (Fin 2) → Prop
TYPE MATCH ProjectorExchange.Universal : (R : Type ?u.2) → [CommRing R] → Type ?u.2
TYPE MATCH ProjectorExchange.presentationIdeal : (R : Type ?u.2) →
  [inst : CommRing R] → TwoSidedIdeal (FreeAlgebra R (Fin 2))
TYPE MATCH ProjectorExchange.presentationQuotientEquiv : (R : Type ?u.2) →
  [inst : CommRing R] → Universal R ≃+* (presentationIdeal R).ringCon.Quotient
TYPE MATCH ProjectorExchange.presentationQuotientEquiv_mk : ∀ (R : Type ?u.2) [inst : CommRing R]
  (a : FreeAlgebra R (Fin 2)),
  (presentationQuotientEquiv R) ((RingQuot.mkAlgHom R (presentationRel R)) a) = (presentationIdeal R).ringCon.mk' a
TYPE MATCH ProjectorExchange.universalEquivMatrix : (R : Type ?u.2) →
  [inst : CommRing R] → Universal R ≃ₐ[R] Matrix (Fin 2) (Fin 2) R
TYPE MATCH ProjectorExchange.universalEquivMatrix_generators : ∀ (R : Type ?u.2) [inst : CommRing R],
  (universalEquivMatrix R) ((RingQuot.mkAlgHom R (presentationRel R)) (FreeAlgebra.ι R 0)) = projectorMatrix R ∧
    (universalEquivMatrix R) ((RingQuot.mkAlgHom R (presentationRel R)) (FreeAlgebra.ι R 1)) = exchangeMatrix R
TYPE MATCH ProjectorExchange.evaluation : {R : Type ?u.4} →
  [inst : CommRing R] →
    {B : Type ?u.3} → [inst_1 : Ring B] → [inst_2 : Algebra R B] → Pair B → Matrix (Fin 2) (Fin 2) R →ₐ[R] B
TYPE MATCH ProjectorExchange.evaluation_apply : ∀ {R : Type ?u.4} [inst : CommRing R] {B : Type ?u.3} [inst_1 : Ring B]
  [inst_2 : Algebra R B] (s : Pair B) (A : Matrix (Fin 2) (Fin 2) R),
  (evaluation s) A = ∑ i, ∑ j, A i j • matrixUnits s i j
TYPE MATCH ProjectorExchange.evaluation_unique : ∀ {R : Type ?u.4} [inst : CommRing R] {B : Type ?u.3} [inst_1 : Ring B]
  [inst_2 : Algebra R B] (s : Pair B), ∃! φ, φ (projectorMatrix R) = s.P ∧ φ (exchangeMatrix R) = s.F
TYPE MATCH ProjectorExchange.evaluation_generators : ∀ {R : Type ?u.4} [inst : CommRing R] {B : Type ?u.3}
  [inst_1 : Ring B] [inst_2 : Algebra R B] (s : Pair B),
  (evaluation s) (projectorMatrix R) = s.P ∧ (evaluation s) (exchangeMatrix R) = s.F
TYPE MATCH ProjectorExchange.universalEquivMatrix_unique : ∀ (R : Type ?u.2) [inst : CommRing R]
  (φ : Universal R ≃ₐ[R] Matrix (Fin 2) (Fin 2) R),
  φ ((RingQuot.mkAlgHom R (presentationRel R)) (FreeAlgebra.ι R 0)) = projectorMatrix R →
    φ ((RingQuot.mkAlgHom R (presentationRel R)) (FreeAlgebra.ι R 1)) = exchangeMatrix R → φ = universalEquivMatrix R
TYPE MATCH ProjectorExchange.representation : {R : Type ?u.4} →
  [inst : CommRing R] →
    {E : Type ?u.3} →
      [inst_1 : AddCommGroup E] → [inst_2 : Module R E] → Pair (End R E) → Matrix (Fin 2) (Fin 2) R →ₐ[R] End R E
TYPE MATCH ProjectorExchange.representation_range : ∀ {R : Type ?u.4} [inst : CommRing R] {E : Type ?u.3}
  [inst_1 : AddCommGroup E] [inst_2 : Module R E] (s : Pair (End R E)), (representation s).range = R[s.P, s.F]
TYPE MATCH ProjectorExchange.representation_coordinates : ∀ {R : Type ?u.4} [inst : CommRing R] {E : Type ?u.3}
  [inst_1 : AddCommGroup E] [inst_2 : Module R E] (s : Pair (End R E)) (A : Matrix (Fin 2) (Fin 2) R)
  (a b : ↥(LinearMap.range s.P)),
  ((representation s) A) ((exchangeEquiv s) (a, b)) = (exchangeEquiv s) (A 0 0 • a + A 0 1 • b, A 1 0 • a + A 1 1 • b)
TYPE MATCH ProjectorExchange.representation_kernel : ∀ {R : Type ?u.4} [inst : CommRing R] {E : Type ?u.3}
  [inst_1 : AddCommGroup E] [inst_2 : Module R E] (s : Pair (End R E)) (A : Matrix (Fin 2) (Fin 2) R),
  (representation s) A = 0 ↔ ∀ (i j : Fin 2), A i j ∈ annihilator R ↥(LinearMap.range s.P)
TYPE MATCH ProjectorExchange.representedAlgebraEquiv : {R : Type ?u.4} →
  [inst : CommRing R] →
    {E : Type ?u.3} →
      [inst_1 : AddCommGroup E] →
        [inst_2 : Module R E] →
          (s : Pair (End R E)) →
            ↥(representation s).range ≃ₐ[R] Matrix (Fin 2) (Fin 2) (R ⧸ annihilator R ↥(LinearMap.range s.P))
TYPE MATCH ProjectorExchange.representedAlgebraEquiv_apply : ∀ {R : Type ?u.4} [inst : CommRing R] {E : Type ?u.3}
  [inst_1 : AddCommGroup E] [inst_2 : Module R E] (s : Pair (End R E)) (A : Matrix (Fin 2) (Fin 2) R),
  (representedAlgebraEquiv s) ⟨(representation s) A, ⋯⟩ =
    A.map ⇑(Ideal.Quotient.mk (annihilator R ↥(LinearMap.range s.P)))
TYPE MATCH ProjectorExchange.annihilator_eq : ∀ {R : Type ?u.4} [inst : CommRing R] {E : Type ?u.3}
  [inst_1 : AddCommGroup E] [inst_2 : Module R E] (s : Pair (End R E)),
  annihilator R E = annihilator R ↥(LinearMap.range s.P)
TYPE MATCH ProjectorExchange.representation_injective_iff : ∀ {R : Type ?u.4} [inst : CommRing R] {E : Type ?u.3}
  [inst_1 : AddCommGroup E] [inst_2 : Module R E] (s : Pair (End R E)),
  (Function.Injective ⇑(representation s) ↔ FaithfulSMul R E) ∧
    (Function.Injective ⇑(representation s) ↔ FaithfulSMul R ↥(LinearMap.range s.P))
TYPE MATCH ProjectorExchange.modTwoRepresentedAlgebraEquiv : ↥(representation (standardPair ℤ (ZMod 2))).range ≃ₐ[ℤ]
  Matrix (Fin 2) (Fin 2) (ZMod 2)
TYPE MATCH ProjectorExchange.integral_summands : ∀ {E : Type ?u.2} [inst : AddCommGroup E] [inst_1 : Module ℤ E]
  [Free ℤ E] [Module.Finite ℤ E] (s : Pair (End ℤ E)),
  Free ℤ ↥(LinearMap.range s.P) ∧
    Module.Finite ℤ ↥(LinearMap.range s.P) ∧
      Free ℤ ↥(Submodule.map s.F (LinearMap.range s.P)) ∧
        Module.Finite ℤ ↥(Submodule.map s.F (LinearMap.range s.P)) ∧
          Primitive (LinearMap.range s.P) ∧
            Primitive (Submodule.map s.F (LinearMap.range s.P)) ∧ finrank ℤ E = 2 * finrank ℤ ↥(LinearMap.range s.P)
TYPE MATCH ProjectorExchange.exchangeBasis : {E : Type ?u.2} →
  [inst : AddCommGroup E] →
    [inst_1 : Module ℤ E] → (s : Pair (End ℤ E)) → Basis (Fin 1) ℤ ↥(LinearMap.range s.P) → Basis (Fin 2) ℤ E
TYPE MATCH ProjectorExchange.exchangeBasis_apply : ∀ {E : Type ?u.2} [inst : AddCommGroup E] [inst_1 : Module ℤ E]
  (s : Pair (End ℤ E)) (b : Basis (Fin 1) ℤ ↥(LinearMap.range s.P)),
  (exchangeBasis s b) 0 = ↑(b 0) ∧ (exchangeBasis s b) 1 = s.F ↑(b 0)
TYPE MATCH ProjectorExchange.exchangeBasis_matrices : ∀ {E : Type ?u.2} [inst : AddCommGroup E] [inst_1 : Module ℤ E]
  (s : Pair (End ℤ E)) (b : Basis (Fin 1) ℤ ↥(LinearMap.range s.P)),
  (LinearMap.toMatrix (exchangeBasis s b) (exchangeBasis s b)) s.P = projectorMatrix ℤ ∧
    (LinearMap.toMatrix (exchangeBasis s b) (exchangeBasis s b)) s.F = exchangeMatrix ℤ ∧ Primitive (ℤ ∙ ↑(b 0))
TYPE MATCH ProjectorExchange.exists_range_basis : ∀ {E : Type ?u.2} [inst : AddCommGroup E] [inst_1 : Module ℤ E]
  [Free ℤ E] [Module.Finite ℤ E] (s : Pair (End ℤ E)),
  finrank ℤ E = 2 → Nonempty (Basis (Fin 1) ℤ ↥(LinearMap.range s.P))
TYPE MATCH ProjectorExchange.exchangeBasis_eq_or_neg : ∀ {E : Type ?u.2} [inst : AddCommGroup E] [inst_1 : Module ℤ E]
  (s : Pair (End ℤ E)) (b c : Basis (Fin 1) ℤ ↥(LinearMap.range s.P)),
  (∀ (i : Fin 2), (exchangeBasis s c) i = (exchangeBasis s b) i) ∨
    ∀ (i : Fin 2), (exchangeBasis s c) i = -(exchangeBasis s b) i
TYPE MATCH ProjectorExchange.coreNilpotent : {B : Type ?u.2} → [inst : Ring B] → Pair B → B
TYPE MATCH ProjectorExchange.triangleFour : {B : Type ?u.2} → [inst : Ring B] → Pair B → B
TYPE MATCH ProjectorExchange.triangleThree : {B : Type ?u.2} → [inst : Ring B] → Pair B → B
TYPE MATCH ProjectorExchange.peripheralEnd : {B : Type ?u.2} → [inst : Ring B] → Pair B → B
TYPE MATCH ProjectorExchange.coreNilpotent_eq : ∀ {B : Type ?u.2} [inst : Ring B] (s : Pair B),
  s.P * s.F * complement s = coreNilpotent s
TYPE MATCH ProjectorExchange.triangle_coordinates : ∀ {R : Type ?u.4} [inst : CommRing R] {E : Type ?u.3}
  [inst_1 : AddCommGroup E] [inst_2 : Module R E] (s : Pair (End R E)) (a b : ↥(LinearMap.range s.P)),
  (coreNilpotent s) ((exchangeEquiv s) (a, b)) = (exchangeEquiv s) (b, 0) ∧
    (triangleFour s) ((exchangeEquiv s) (a, b)) = (exchangeEquiv s) (-b, a) ∧
      (triangleThree s) ((exchangeEquiv s) (a, b)) = (exchangeEquiv s) (-a + b, -a)
TYPE MATCH ProjectorExchange.triangle_identities : ∀ {B : Type ?u.2} [inst : Ring B] (s : Pair B),
  coreNilpotent s ^ 2 = 0 ∧
    triangleFour s ^ 2 = -1 ∧
      triangleThree s ^ 2 + triangleThree s + 1 = 0 ∧
        triangleThree s ^ 3 = 1 ∧
          triangleThree s * triangleFour s = 1 + coreNilpotent s ∧
            coreNilpotent s * triangleFour s = s.P ∧
              (1 + coreNilpotent s) * peripheralEnd s = 1 ∧
                peripheralEnd s * (1 + coreNilpotent s) = 1 ∧ triangleThree s * triangleFour s * peripheralEnd s = 1
TYPE MATCH ProjectorExchange.threeUnit : {B : Type ?u.2} → [inst : Ring B] → Pair B → Bˣ
TYPE MATCH ProjectorExchange.fourUnit : {B : Type ?u.2} → [inst : Ring B] → Pair B → Bˣ
TYPE MATCH ProjectorExchange.peripheralUnit : {B : Type ?u.2} → [inst : Ring B] → Pair B → Bˣ
TYPE MATCH ProjectorExchange.triangle_unit_values : ∀ {B : Type ?u.2} [inst : Ring B] (s : Pair B),
  ↑(threeUnit s) = triangleThree s ∧ ↑(fourUnit s) = triangleFour s ∧ ↑(peripheralUnit s) = peripheralEnd s
TYPE MATCH ProjectorExchange.triangle_square_coordinates : ∀ {R : Type ?u.4} [inst : CommRing R] {E : Type ?u.3}
  [inst_1 : AddCommGroup E] [inst_2 : Module R E] (s : Pair (End R E)) (a b : ↥(LinearMap.range s.P)),
  (triangleThree s ^ 2) ((exchangeEquiv s) (a, b)) = (exchangeEquiv s) (-b, a - b) ∧
    (triangleFour s ^ 2) ((exchangeEquiv s) (a, b)) = (exchangeEquiv s) (-a, -b)
TYPE MATCH ProjectorExchange.triangle_products_coordinates : ∀ {R : Type ?u.4} [inst : CommRing R] {E : Type ?u.3}
  [inst_1 : AddCommGroup E] [inst_2 : Module R E] (s : Pair (End R E)) (a b : ↥(LinearMap.range s.P)),
  (coreNilpotent s ^ 2) ((exchangeEquiv s) (a, b)) = (exchangeEquiv s) (0, 0) ∧
    (triangleThree s * triangleFour s) ((exchangeEquiv s) (a, b)) = (exchangeEquiv s) (a + b, b) ∧
      (coreNilpotent s * triangleFour s) ((exchangeEquiv s) (a, b)) = (exchangeEquiv s) (a, 0)
TYPE MATCH ProjectorExchange.peripheral_zpow : ∀ {B : Type ?u.2} [inst : Ring B] (s : Pair B) (k : ℤ),
  ↑(peripheralUnit s ^ k) = 1 - k • coreNilpotent s
TYPE MATCH ProjectorExchange.exact_finite_orders : ∀ {E : Type ?u.2} [inst : AddCommGroup E] [inst_1 : Module ℤ E]
  [Free ℤ E] [Module.Finite ℤ E] (s : Pair (End ℤ E)),
  finrank ℤ E = 2 →
    orderOf (threeUnit s) = 3 ∧
      orderOf (fourUnit s) = 4 ∧
        LinearMap.det (triangleThree s) = 1 ∧ LinearMap.det (triangleFour s) = 1 ∧ LinearMap.det (peripheralEnd s) = 1
TYPE MATCH ProjectorExchange.triangle_matrices : ∀ {E : Type ?u.2} [inst : AddCommGroup E] [inst_1 : Module ℤ E]
  (s : Pair (End ℤ E)) (b : Basis (Fin 1) ℤ ↥(LinearMap.range s.P)),
  (LinearMap.toMatrix (exchangeBasis s b) (exchangeBasis s b)) (coreNilpotent s) = !![0, 1; 0, 0] ∧
    (LinearMap.toMatrix (exchangeBasis s b) (exchangeBasis s b)) (triangleThree s) = !![-1, 1; -1, 0] ∧
      (LinearMap.toMatrix (exchangeBasis s b) (exchangeBasis s b)) (triangleFour s) = !![0, -1; 1, 0] ∧
        (LinearMap.toMatrix (exchangeBasis s b) (exchangeBasis s b)) (peripheralEnd s) = !![1, -1; 0, 1]
TYPE MATCH ProjectorExchange.peripheral_infinite_order : ∀ {E : Type ?u.2} [inst : AddCommGroup E] [inst_1 : Module ℤ E]
  [Free ℤ E] [Module.Finite ℤ E] (s : Pair (End ℤ E)), finrank ℤ E = 2 → orderOf (peripheralUnit s) = 0
TYPE MATCH ProjectorExchange.peripheral_basis_powers : ∀ {E : Type ?u.2} [inst : AddCommGroup E] [inst_1 : Module ℤ E]
  (s : Pair (End ℤ E)) (b : Basis (Fin 1) ℤ ↥(LinearMap.range s.P)) (k : ℕ),
  0 < k → ↑(peripheralUnit s ^ k) (s.F ↑(b 0)) = s.F ↑(b 0) - k • ↑(b 0) ∧ s.F ↑(b 0) - k • ↑(b 0) ≠ s.F ↑(b 0)
TYPE MATCH ProjectorExchange.framed_nilpotent : ∀ {E : Type ?u.2} [inst : AddCommGroup E] [inst_1 : Module ℤ E]
  (s : Pair (End ℤ E)) (b : Basis (Fin 1) ℤ ↥(LinearMap.range s.P)),
  (coreNilpotent s).range = ℤ ∙ ↑(b 0) ∧
    (coreNilpotent s).ker = ℤ ∙ ↑(b 0) ∧
      IsCompl (coreNilpotent s).range (Submodule.map (triangleFour s) (coreNilpotent s).range) ∧
        (coreNilpotent s) ((triangleFour s) ↑(b 0)) = ↑(b 0)
TYPE MATCH ProjectorExchange.triangleNilpotent : {B : Type ?u.2} → [inst : Ring B] → Triangle B → B
TYPE MATCH ProjectorExchange.Framed : {E : Type ?u.2} →
  [inst : AddCommGroup E] → [inst_1 : Module ℤ E] → Triangle (End ℤ E) → Prop
TYPE MATCH ProjectorExchange.triangleGUnit : {B : Type ?u.2} → [inst : Ring B] → Triangle B → Bˣ
TYPE MATCH ProjectorExchange.triangleJUnit : {B : Type ?u.2} → [inst : Ring B] → Triangle B → Bˣ
TYPE MATCH ProjectorExchange.framedBasis : {E : Type ?u.2} →
  [inst : AddCommGroup E] →
    [inst_1 : Module ℤ E] →
      [Free ℤ E] →
        [Module.Finite ℤ E] →
          (t : Triangle (End ℤ E)) → Framed t → Basis (Fin 1) ℤ ↥(triangleNilpotent t).range → Basis (Fin 2) ℤ E
TYPE MATCH ProjectorExchange.framedBasis_apply : ∀ {E : Type ?u.2} [inst : AddCommGroup E] [inst_1 : Module ℤ E]
  [inst_2 : Free ℤ E] [inst_3 : Module.Finite ℤ E] (t : Triangle (End ℤ E)) (ht : Framed t)
  (b : Basis (Fin 1) ℤ ↥(triangleNilpotent t).range),
  (framedBasis t ht b) 0 = ↑(b 0) ∧ (framedBasis t ht b) 1 = t.J ↑(b 0)
TYPE MATCH ProjectorExchange.recovery_sign : ∀ {E : Type ?u.2} [inst : AddCommGroup E] [inst_1 : Module ℤ E]
  [inst_2 : Free ℤ E] [inst_3 : Module.Finite ℤ E] (t : Triangle (End ℤ E)) (ht : Framed t)
  (b : Basis (Fin 1) ℤ ↥(triangleNilpotent t).range),
  (triangleNilpotent t) (t.J ↑(b 0)) = ↑(b 0) ∧
    (triangleNilpotent t) (t.J (-↑(b 0))) = -↑(b 0) ∧
      (LinearMap.toMatrix (framedBasis t ht b) (framedBasis t ht b)) t.G = !![-1, 1; -1, 0] ∧
        (LinearMap.toMatrix (framedBasis t ht b) (framedBasis t ht b)) t.J = !![0, -1; 1, 0] ∧
          (LinearMap.toMatrix (framedBasis t ht b) (framedBasis t ht b)) (triangleNilpotent t) = !![0, 1; 0, 0]
TYPE MATCH ProjectorExchange.inverse_sign_calculation : ∀ (c : ℤ),
  (c = 1 → !![-c, 1; -1, 0] ^ 3 = 1) ∧
    (c = -1 → !![-c, 1; -1, 0] ^ 3 = -1) ∧ (c = 1 ∨ c = -1 → !![-c, 1; -1, 0] ^ 3 = 1 → c = 1)
TYPE MATCH ProjectorExchange.framed_coefficient_unit : ∀ {E : Type ?u.2} [inst : AddCommGroup E] [inst_1 : Module ℤ E]
  [inst_2 : Free ℤ E] [inst_3 : Module.Finite ℤ E] (t : Triangle (End ℤ E)) (ht : Framed t)
  (b : Basis (Fin 1) ℤ ↥(triangleNilpotent t).range) (c : ℤ),
  (triangleNilpotent t) (t.J ↑(b 0)) = c • ↑(b 0) →
    (c = 1 ∨ c = -1) ∧ (LinearMap.toMatrix (framedBasis t ht b) (framedBasis t ht b)) t.G = !![-c, 1; -1, 0] ∧ c = 1
TYPE MATCH ProjectorExchange.framedRecovery : {E : Type ?u.2} →
  [inst : AddCommGroup E] →
    [inst_1 : Module ℤ E] → [Free ℤ E] → [Module.Finite ℤ E] → (t : Triangle (End ℤ E)) → Framed t → Pair (End ℤ E)
TYPE MATCH ProjectorExchange.framedRecovery_spec : ∀ {E : Type ?u.2} [inst : AddCommGroup E] [inst_1 : Module ℤ E]
  [inst_2 : Free ℤ E] [inst_3 : Module.Finite ℤ E] (t : Triangle (End ℤ E)) (ht : Framed t),
  triangleThree (framedRecovery t ht) = t.G ∧
    triangleFour (framedRecovery t ht) = t.J ∧
      coreNilpotent (framedRecovery t ht) = triangleNilpotent t ∧
        (framedRecovery t ht).P =
            (triangleNilpotent t).range.projection (Submodule.map t.J (triangleNilpotent t).range) ⋯ ∧
          ↑(peripheralUnit (framedRecovery t ht)) = 1 - triangleNilpotent t ∧
            ∀ (s : Pair (End ℤ E)), triangleThree s = t.G → triangleFour s = t.J → s = framedRecovery t ht
TYPE MATCH ProjectorExchange.recover_forward : ∀ {B : Type ?u.2} [inst : Ring B] (s : Pair B),
  (triangleThree s * triangleFour s - 1) * triangleFour s = s.P ∧
    triangleFour s * (2 * ((triangleThree s * triangleFour s - 1) * triangleFour s) - 1) = s.F
TYPE MATCH ProjectorExchange.recovery_intertwines : ∀ {E : Type ?u.4} {E' : Type ?u.3} [inst : AddCommGroup E]
  [inst_1 : Module ℤ E] [inst_2 : Free ℤ E] [inst_3 : Module.Finite ℤ E] [inst_4 : AddCommGroup E']
  [inst_5 : Module ℤ E'] [inst_6 : Free ℤ E'] [inst_7 : Module.Finite ℤ E'] (t : Triangle (End ℤ E))
  (t' : Triangle (End ℤ E')) (ht : Framed t) (ht' : Framed t') (h : E →ₗ[ℤ] E'),
  h ∘ₗ t.G = t'.G ∘ₗ h → h ∘ₗ t.J = t'.J ∘ₗ h → Intertwines (framedRecovery t ht) (framedRecovery t' ht') h
TYPE MATCH ProjectorExchange.rationalMatrix : {E : Type ?u.2} →
  [inst : AddCommGroup E] → [inst_1 : Module ℤ E] → Basis (Fin 2) ℤ E → End ℤ E → Matrix (Fin 2) (Fin 2) ℚ
TYPE MATCH ProjectorExchange.rationalMatrix_baseChange : ∀ {E : Type ?u.2} [inst : AddCommGroup E] [inst_1 : Module ℤ E]
  (b : Basis (Fin 2) ℤ E) (f : End ℤ E),
  rationalMatrix b f = (LinearMap.toMatrix (Basis.baseChange ℚ b) (Basis.baseChange ℚ b)) (LinearMap.baseChange ℚ f)
TYPE MATCH ProjectorExchange.triangle_rational_invariants : ∀ {E : Type ?u.2} [inst : AddCommGroup E]
  [inst_1 : Module ℤ E] (t : Triangle (End ℤ E)) (b : Basis (Fin 2) ℤ E),
  triangleNilpotent t ≠ 0 ∧
    t.G ≠ 1 ∧
      (rationalMatrix b t.J).charpoly = Polynomial.X ^ 2 + 1 ∧
        (rationalMatrix b t.G).charpoly = Polynomial.X ^ 2 + Polynomial.X + 1 ∧
          minpoly ℚ (rationalMatrix b t.J) = Polynomial.X ^ 2 + 1 ∧
            minpoly ℚ (rationalMatrix b t.G) = Polynomial.X ^ 2 + Polynomial.X + 1 ∧
              (rationalMatrix b t.J).trace = 0 ∧
                (rationalMatrix b t.J).det = 1 ∧ (rationalMatrix b t.G).trace = -1 ∧ (rationalMatrix b t.G).det = 1
TYPE MATCH ProjectorExchange.rational_quadratics_irreducible : Irreducible (Polynomial.X ^ 2 + 1) ∧
  Irreducible (Polynomial.X ^ 2 + Polynomial.X + 1)
TYPE MATCH ProjectorExchange.primitive_kernel_completion : ∀ {E : Type ?u.2} [inst : AddCommGroup E]
  [inst_1 : Module ℤ E] [Free ℤ E] [Module.Finite ℤ E] (t : Triangle (End ℤ E)),
  finrank ℤ E = 2 →
    (LinearMap.baseChange ℚ (triangleNilpotent t)).ker = (LinearMap.baseChange ℚ (triangleNilpotent t)).range ∧
      finrank ℚ ↥(LinearMap.baseChange ℚ (triangleNilpotent t)).ker = 1 ∧
        Primitive (triangleNilpotent t).ker ∧
          finrank ℤ ↥(triangleNilpotent t).ker = 1 ∧
            ∀ (e : E),
              ℤ ∙ e = (triangleNilpotent t).ker →
                ∃ b c, b 0 = e ∧ c ≠ 0 ∧ (LinearMap.toMatrix b b) (triangleNilpotent t) = !![0, c; 0, 0]
TYPE MATCH ProjectorExchange.triangle_integral_coefficients : ∀ {E : Type ?u.2} [inst : AddCommGroup E]
  [inst_1 : Module ℤ E] (t : Triangle (End ℤ E)) (b : Basis (Fin 2) ℤ E) (a b' c d : ℤ),
  (LinearMap.toMatrix b b) (triangleNilpotent t) = !![0, c; 0, 0] →
    (LinearMap.toMatrix b b) t.J = !![a, b'; d, -a] →
      c * d = 1 ∧ (c = 1 ∧ d = 1 ∨ c = -1 ∧ d = -1) ∧ (triangleNilpotent t) (t.J (b 0)) = b 0
TYPE MATCH ProjectorExchange.automaticPrimitiveSplitting : ∀ {E : Type ?u.2} [inst : AddCommGroup E]
  [inst_1 : Module ℤ E] [Free ℤ E] [Module.Finite ℤ E] (t : Triangle (End ℤ E)),
  finrank ℤ E = 2 →
    Framed t ∧
      (triangleNilpotent t).range = (triangleNilpotent t).ker ∧
        ∀ e ∈ (triangleNilpotent t).range, (triangleNilpotent t) (t.J e) = e
TYPE MATCH ProjectorExchange.triangleEquiv : {E : Type ?u.2} →
  [inst : AddCommGroup E] →
    [inst_1 : Module ℤ E] → [Free ℤ E] → [Module.Finite ℤ E] → finrank ℤ E = 2 → Pair (End ℤ E) ≃ Triangle (End ℤ E)
TYPE MATCH ProjectorExchange.triangleEquiv_formulas : ∀ {E : Type ?u.2} [inst : AddCommGroup E] [inst_1 : Module ℤ E]
  [inst_2 : Free ℤ E] [inst_3 : Module.Finite ℤ E] (h : finrank ℤ E = 2) (s : Pair (End ℤ E)) (t : Triangle (End ℤ E)),
  ((triangleEquiv h) s).G = triangleThree s ∧
    ((triangleEquiv h) s).J = triangleFour s ∧
      ((triangleEquiv h).symm t).P = triangleNilpotent t * t.J ∧
        ((triangleEquiv h).symm t).F = t.J * (2 * (triangleNilpotent t * t.J) - 1)
TYPE MATCH ProjectorExchange.triangleEquiv_intertwines : ∀ {E : Type ?u.4} {E' : Type ?u.3} [inst : AddCommGroup E]
  [inst_1 : Module ℤ E] [inst_2 : Free ℤ E] [inst_3 : Module.Finite ℤ E] [inst_4 : AddCommGroup E']
  [inst_5 : Module ℤ E'] [inst_6 : Free ℤ E'] [inst_7 : Module.Finite ℤ E'] (hE : finrank ℤ E = 2)
  (hE' : finrank ℤ E' = 2) (s : Pair (End ℤ E)) (s' : Pair (End ℤ E')) (h : E →ₗ[ℤ] E'),
  Intertwines s s' h ↔
    h ∘ₗ ((triangleEquiv hE) s).G = ((triangleEquiv hE') s').G ∘ₗ h ∧
      h ∘ₗ ((triangleEquiv hE) s).J = ((triangleEquiv hE') s').J ∘ₗ h
TYPE MATCH ProjectorExchange.triangle_exact_orders : ∀ {E : Type ?u.2} [inst : AddCommGroup E] [inst_1 : Module ℤ E]
  [Free ℤ E] [Module.Finite ℤ E] (t : Triangle (End ℤ E)),
  finrank ℤ E = 2 →
    orderOf (triangleGUnit t) = 3 ∧ orderOf (triangleJUnit t) = 4 ∧ orderOf (triangleGUnit t * triangleJUnit t)⁻¹ = 0
TYPE MATCH ProjectorExchange.intertwiningIso : {E : Type ?u.4} →
  {E' : Type ?u.3} →
    [inst : AddCommGroup E] →
      [inst_1 : Module ℤ E] →
        [inst_2 : AddCommGroup E'] →
          [inst_3 : Module ℤ E'] →
            (s : Pair (End ℤ E)) →
              (t : Pair (End ℤ E')) →
                Basis (Fin 1) ℤ ↥(LinearMap.range s.P) → Basis (Fin 1) ℤ ↥(LinearMap.range t.P) → E ≃ₗ[ℤ] E'
TYPE MATCH ProjectorExchange.intertwiningIso_spec : ∀ {E : Type ?u.4} {E' : Type ?u.3} [inst : AddCommGroup E]
  [inst_1 : Module ℤ E] [inst_2 : AddCommGroup E'] [inst_3 : Module ℤ E'] (s : Pair (End ℤ E)) (t : Pair (End ℤ E'))
  (b : Basis (Fin 1) ℤ ↥(LinearMap.range s.P)) (c : Basis (Fin 1) ℤ ↥(LinearMap.range t.P)),
  Intertwines s t ↑(intertwiningIso s t b c) ∧
    (intertwiningIso s t b c) ↑(b 0) = ↑(c 0) ∧ (intertwiningIso s t b c) (s.F ↑(b 0)) = t.F ↑(c 0)
TYPE MATCH ProjectorExchange.exists_intertwiningIso : ∀ {E : Type ?u.4} {E' : Type ?u.3} [inst : AddCommGroup E]
  [inst_1 : Module ℤ E] [Free ℤ E] [Module.Finite ℤ E] [inst_4 : AddCommGroup E'] [inst_5 : Module ℤ E'] [Free ℤ E']
  [Module.Finite ℤ E'] (s : Pair (End ℤ E)) (t : Pair (End ℤ E')),
  finrank ℤ E = 2 → finrank ℤ E' = 2 → ∃ h, Intertwines s t ↑h
TYPE MATCH ProjectorExchange.intertwiner_eq_zsmul : ∀ {E : Type ?u.4} {E' : Type ?u.3} [inst : AddCommGroup E]
  [inst_1 : Module ℤ E] [Free ℤ E] [Module.Finite ℤ E] [inst_4 : AddCommGroup E'] [inst_5 : Module ℤ E'] [Free ℤ E']
  [Module.Finite ℤ E'] (s : Pair (End ℤ E)) (t : Pair (End ℤ E')),
  finrank ℤ E = 2 →
    finrank ℤ E' = 2 → ∀ (h : E ≃ₗ[ℤ] E'), Intertwines s t ↑h → ∀ (f : E →ₗ[ℤ] E'), Intertwines s t f ↔ ∃! k, f = k • ↑h
TYPE MATCH ProjectorExchange.zsmul_intertwiner_bijective_iff : ∀ {E : Type ?u.4} {E' : Type ?u.3}
  [inst : AddCommGroup E] [inst_1 : Module ℤ E] [Free ℤ E] [Module.Finite ℤ E] [inst_4 : AddCommGroup E']
  [inst_5 : Module ℤ E'], finrank ℤ E = 2 → ∀ (h : E ≃ₗ[ℤ] E') (k : ℤ), Function.Bijective ⇑(k • ↑h) ↔ k = 1 ∨ k = -1
TYPE MATCH ProjectorExchange.intertwiningIso_eq_pm : ∀ {E : Type ?u.4} {E' : Type ?u.3} [inst : AddCommGroup E]
  [inst_1 : Module ℤ E] [Free ℤ E] [Module.Finite ℤ E] [inst_4 : AddCommGroup E'] [inst_5 : Module ℤ E'] [Free ℤ E']
  [Module.Finite ℤ E'] (s : Pair (End ℤ E)) (t : Pair (End ℤ E')),
  finrank ℤ E = 2 →
    finrank ℤ E' = 2 →
      ∀ (h : E ≃ₗ[ℤ] E'), Intertwines s t ↑h → ∀ (f : E ≃ₗ[ℤ] E'), Intertwines s t ↑f ↔ ↑f = ↑h ∨ ↑f = -↑h
TYPE MATCH ProjectorExchange.basisVolume : {E : Type ?u.2} →
  [inst : AddCommGroup E] → [inst_1 : Module ℤ E] → Basis (Fin 2) ℤ E → ↥(⋀[ℤ]^2 E)
TYPE MATCH ProjectorExchange.orientationSign : {E : Type ?u.2} →
  [inst : AddCommGroup E] →
    [inst_1 : Module ℤ E] → IntegralOrientation E → (s : Pair (End ℤ E)) → Basis (Fin 1) ℤ ↥(LinearMap.range s.P) → ℤ
TYPE MATCH ProjectorExchange.PreservesOrientation : {E : Type ?u.4} →
  {E' : Type ?u.3} →
    [inst : AddCommGroup E] →
      [inst_1 : Module ℤ E] →
        [inst_2 : AddCommGroup E'] →
          [inst_3 : Module ℤ E'] → IntegralOrientation E → IntegralOrientation E' → (E ≃ₗ[ℤ] E') → Prop
TYPE MATCH ProjectorExchange.orientationSign_independent : ∀ {E : Type ?u.2} [inst : AddCommGroup E]
  [inst_1 : Module ℤ E] (o : IntegralOrientation E) (s : Pair (End ℤ E)) (b c : Basis (Fin 1) ℤ ↥(LinearMap.range s.P)),
  orientationSign o s b = orientationSign o s c ∧ (orientationSign o s b = 1 ∨ orientationSign o s b = -1)
TYPE MATCH ProjectorExchange.oriented_conjugacy : ∀ {E : Type ?u.4} {E' : Type ?u.3} [inst : AddCommGroup E]
  [inst_1 : Module ℤ E] [inst_2 : AddCommGroup E'] [inst_3 : Module ℤ E'] (o : IntegralOrientation E)
  (o' : IntegralOrientation E') (s : Pair (End ℤ E)) (t : Pair (End ℤ E')) (b : Basis (Fin 1) ℤ ↥(LinearMap.range s.P))
  (c : Basis (Fin 1) ℤ ↥(LinearMap.range t.P)),
  (∃ h, Intertwines s t ↑h ∧ PreservesOrientation o o' h) ↔ orientationSign o s b = orientationSign o' t c
TYPE MATCH ProjectorExchange.neg_intertwiner_det : ∀ {E : Type ?u.4} {E' : Type ?u.3} [inst : AddCommGroup E]
  [inst_1 : Module ℤ E] [inst_2 : AddCommGroup E'] [inst_3 : Module ℤ E'] (b : Basis (Fin 2) ℤ E)
  (c : Basis (Fin 2) ℤ E') (h : E →ₗ[ℤ] E'), ((LinearMap.toMatrix b c) (-h)).det = ((LinearMap.toMatrix b c) h).det
TYPE MATCH ProjectorExchange.coordinatePair : (R : Type ?u.2) → [inst : CommRing R] → Pair (End R (Fin 2 → R))
TYPE MATCH ProjectorExchange.reversePair : {B : Type ?u.2} → [inst : Ring B] → Pair B → Pair B
TYPE MATCH ProjectorExchange.orientation_reversal_matrices : have D := !![1, 0; 0, -1];
D.det = -1 ∧
  D * projectorMatrix ℤ * D = projectorMatrix ℤ ∧
    D * exchangeMatrix ℤ * D = -exchangeMatrix ℤ ∧
      D * !![0, 1; 0, 0] * D = -!![0, 1; 0, 0] ∧
        D * !![0, -1; 1, 0] * D = -!![0, -1; 1, 0] ∧
          D * !![-1, 1; -1, 0] * D = !![-1, -1; 1, 0] ∧ D * !![1, -1; 0, 1] * D = !![1, 1; 0, 1]
TYPE MATCH ProjectorExchange.both_orientation_signs : ∀ {E : Type ?u.2} [inst : AddCommGroup E] [inst_1 : Module ℤ E]
  [Free ℤ E] [Module.Finite ℤ E],
  finrank ℤ E = 2 →
    ∀ (o : IntegralOrientation E), (∃ s b, orientationSign o s b = 1) ∧ ∃ s b, orientationSign o s b = -1
TYPE MATCH ProjectorExchange.CyclicFactors : Bool → Type
TYPE MATCH ProjectorExchange.CoreGroup : Type
TYPE MATCH ProjectorExchange.generatorThree : CoreGroup
TYPE MATCH ProjectorExchange.generatorFour : CoreGroup
TYPE MATCH ProjectorExchange.peripheralWord : CoreGroup
TYPE MATCH ProjectorExchange.triangleRepresentation : {R : Type ?u.4} →
  [inst : CommRing R] →
    {E : Type ?u.3} → [inst_1 : AddCommGroup E] → [inst_2 : Module R E] → Pair (End R E) → CoreGroup →* (End R E)ˣ
TYPE MATCH ProjectorExchange.triangleRepresentation_generators : ∀ {R : Type ?u.4} [inst : CommRing R] {E : Type ?u.3}
  [inst_1 : AddCommGroup E] [inst_2 : Module R E] (s : Pair (End R E)),
  (triangleRepresentation s) generatorThree = threeUnit s ∧
    (triangleRepresentation s) generatorFour = fourUnit s ∧ (triangleRepresentation s) peripheralWord = peripheralUnit s
TYPE MATCH ProjectorExchange.triangleRepresentation_unique : ∀ {R : Type ?u.4} [inst : CommRing R] {E : Type ?u.3}
  [inst_1 : AddCommGroup E] [inst_2 : Module R E] (s : Pair (End R E)) (ρ : CoreGroup →* (End R E)ˣ),
  ρ generatorThree = threeUnit s → ρ generatorFour = fourUnit s → ρ = triangleRepresentation s
TYPE MATCH ProjectorExchange.triangleRepresentation_orders_det : ∀ {E : Type ?u.2} [inst : AddCommGroup E]
  [inst_1 : Module ℤ E] [Free ℤ E] [Module.Finite ℤ E] (s : Pair (End ℤ E)),
  finrank ℤ E = 2 →
    orderOf ((triangleRepresentation s) generatorThree) = 3 ∧
      orderOf ((triangleRepresentation s) generatorFour) = 4 ∧
        orderOf ((triangleRepresentation s) peripheralWord) = 0 ∧
          ∀ (g : CoreGroup), LinearMap.det ↑((triangleRepresentation s) g) = 1
TYPE MATCH ProjectorExchange.coreGroupEquivCoprod : CoreGroup ≃*
  Monoid.Coprod (Multiplicative (ZMod 3)) (Multiplicative (ZMod 4))
TYPE MATCH ProjectorExchange.coreGroupEquivCoprod_generators : coreGroupEquivCoprod generatorThree =
    Monoid.Coprod.inl (Multiplicative.ofAdd 1) ∧
  coreGroupEquivCoprod generatorFour = Monoid.Coprod.inr (Multiplicative.ofAdd 1) ∧
    coreGroupEquivCoprod peripheralWord =
      (Monoid.Coprod.inl (Multiplicative.ofAdd 1) * Monoid.Coprod.inr (Multiplicative.ofAdd 1))⁻¹
TYPE MATCH ProjectorExchange.coordinateRepresentation : {E : Type ?u.2} →
  [inst : AddCommGroup E] →
    [inst_1 : Module ℤ E] →
      (s : Pair (End ℤ E)) → Basis (Fin 1) ℤ ↥(LinearMap.range s.P) → CoreGroup →* Matrix.SpecialLinearGroup (Fin 2) ℤ
TYPE MATCH ProjectorExchange.coordinateRepresentation_apply : ∀ {E : Type ?u.2} [inst : AddCommGroup E]
  [inst_1 : Module ℤ E] (s : Pair (End ℤ E)) (b : Basis (Fin 1) ℤ ↥(LinearMap.range s.P)) (g : CoreGroup),
  ↑((coordinateRepresentation s b) g) =
    (LinearMap.toMatrix (exchangeBasis s b) (exchangeBasis s b)) ↑((triangleRepresentation s) g)
TYPE MATCH ProjectorExchange.coordinateRepresentation_generators : ∀ {E : Type ?u.2} [inst : AddCommGroup E]
  [inst_1 : Module ℤ E] (s : Pair (End ℤ E)) (b : Basis (Fin 1) ℤ ↥(LinearMap.range s.P)),
  (coordinateRepresentation s b) generatorFour = ModularGroup.S ∧
    (coordinateRepresentation s b) (generatorThree * generatorFour) = ModularGroup.T
TYPE MATCH ProjectorExchange.range_eq_specialLinear : ∀ {E : Type ?u.2} [inst : AddCommGroup E] [inst_1 : Module ℤ E]
  (s : Pair (End ℤ E)) (b : Basis (Fin 1) ℤ ↥(LinearMap.range s.P)),
  Function.Surjective ⇑(coordinateRepresentation s b) ∧ (coordinateRepresentation s b).range = ⊤
TYPE MATCH ProjectorExchange.killedWord : CoreGroup
TYPE MATCH ProjectorExchange.killedWord_ne_one : killedWord ≠ 1
TYPE MATCH ProjectorExchange.killedWord_mem_kernel : ∀ {R : Type ?u.4} [inst : CommRing R] {E : Type ?u.3}
  [inst_1 : AddCommGroup E] [inst_2 : Module R E] (s : Pair (End R E)),
  (triangleRepresentation s) killedWord = 1 ∧ ¬Function.Injective ⇑(triangleRepresentation s)
TYPE MATCH ProjectorExchange.nilpotent_range_ker : ∀ {R : Type ?u.4} [inst : CommRing R] {E : Type ?u.3}
  [inst_1 : AddCommGroup E] [inst_2 : Module R E] (s : Pair (End R E)),
  (coreNilpotent s).range = LinearMap.range s.P ∧
    (coreNilpotent s).ker = LinearMap.range s.P ∧
      (∀ (w : ↥(LinearMap.range s.P)), (coreNilpotent s) (s.F ↑w) = ↑w) ∧
        ∀ z ∈ Submodule.map s.F (LinearMap.range s.P), s.F ((coreNilpotent s) z) = z
TYPE MATCH ProjectorExchange.nilpotentRestrictionEquiv : {R : Type ?u.4} →
  [inst : CommRing R] →
    {E : Type ?u.3} →
      [inst_1 : AddCommGroup E] →
        [inst_2 : Module R E] →
          (s : Pair (End R E)) → ↥(Submodule.map s.F (LinearMap.range s.P)) ≃ₗ[R] ↥(LinearMap.range s.P)
TYPE MATCH ProjectorExchange.nilpotentRestrictionEquiv_apply : ∀ {R : Type ?u.4} [inst : CommRing R] {E : Type ?u.3}
  [inst_1 : AddCommGroup E] [inst_2 : Module R E] (s : Pair (End R E)) (z : ↥(Submodule.map s.F (LinearMap.range s.P)))
  (w : ↥(LinearMap.range s.P)),
  ↑((nilpotentRestrictionEquiv s) z) = (coreNilpotent s) ↑z ∧ ↑((nilpotentRestrictionEquiv s).symm w) = s.F ↑w
TYPE MATCH ProjectorExchange.rank_obstruction : ∀ {E : Type ?u.2} [inst : AddCommGroup E] [inst_1 : Module ℤ E]
  [Free ℤ E] [Module.Finite ℤ E] (s : Pair (End ℤ E)),
  Even (finrank ℤ E) ∧
    finrank ℤ ↥(coreNilpotent s).range = finrank ℤ ↥(LinearMap.range s.P) ∧
      Primitive (coreNilpotent s).range ∧
        (finrank ℤ ↥(LinearMap.range s.P) = 1 → finrank ℤ E = 2) ∧
          ∀ (r : ℕ), finrank ℤ E = 2 * r → finrank ℤ ↥(LinearMap.range s.P) = r
TYPE MATCH ProjectorExchange.rank_two_nilpotent_not_rank_one : ∀ {E : Type ?u.2} [inst : AddCommGroup E]
  [inst_1 : Module ℤ E] [Free ℤ E] [Module.Finite ℤ E] (A : End ℤ E),
  finrank ℤ ↥(LinearMap.range A) = 2 →
    ∀ (s : Pair (End ℤ E)),
      finrank ℤ ↥(LinearMap.range s.P) = 1 →
        ∀ (h : E ≃ₗ[ℤ] E), A ≠ ↑h * coreNilpotent s * ↑h.symm ∧ A ≠ -(↑h * coreNilpotent s * ↑h.symm)
TYPE MATCH ProjectorExchange.mapPair : {B : Type ?u.4} →
  {C : Type ?u.3} → [inst : Ring B] → [inst_1 : Ring C] → (B →+* C) → Pair B → Pair C
TYPE MATCH ProjectorExchange.exchange_square : ∀ {B : Type ?u.2} [inst : Ring B] (s : Pair B),
  (2 * s.P - 1) ^ 2 = 1 ∧ s.F * (2 * s.P - 1) * s.F = -(2 * s.P - 1) ∧ (s.F * (2 * s.P - 1)) ^ 2 = -1
TYPE MATCH ProjectorExchange.mapPair_four : ∀ {B : Type ?u.4} {C : Type ?u.3} [inst : Ring B] [inst_1 : Ring C]
  (φ : B →+* C) (s : Pair B), triangleFour (mapPair φ s) = φ (triangleFour s)
TYPE MATCH ProjectorExchange.conjugatePair : {R : Type ?u.6} →
  [inst : CommRing R] →
    {E : Type ?u.5} →
      {E' : Type ?u.4} →
        [inst_1 : AddCommGroup E] →
          [inst_2 : Module R E] →
            [inst_3 : AddCommGroup E'] → [inst_4 : Module R E'] → (E ≃ₗ[R] E') → Pair (End R E) → Pair (End R E')
TYPE MATCH ProjectorExchange.baseChangePair : {R : Type ?u.6} →
  [inst : CommRing R] →
    (A : Type ?u.4) →
      [inst_1 : CommRing A] →
        [inst_2 : Algebra R A] →
          {E : Type ?u.5} → [inst_3 : AddCommGroup E] → [inst_4 : Module R E] → Pair (End R E) → Pair (End A (A ⊗[R] E))
TYPE MATCH ProjectorExchange.conjugatePair_four : ∀ {R : Type ?u.6} [inst : CommRing R] {E : Type ?u.5} {E' : Type ?u.4}
  [inst_1 : AddCommGroup E] [inst_2 : Module R E] [inst_3 : AddCommGroup E'] [inst_4 : Module R E'] (h : E ≃ₗ[R] E')
  (s : Pair (End R E)), triangleFour (conjugatePair h s) = ↑h ∘ₗ triangleFour s ∘ₗ ↑h.symm
TYPE MATCH ProjectorExchange.baseChangePair_four : ∀ {R : Type ?u.6} [inst : CommRing R] (A : Type ?u.4)
  [inst_1 : CommRing A] [inst_2 : Algebra R A] {E : Type ?u.5} [inst_3 : AddCommGroup E] [inst_4 : Module R E]
  (s : Pair (End R E)), triangleFour (baseChangePair A s) = LinearMap.baseChange A (triangleFour s)
TYPE MATCH ProjectorExchange.not_conjugate_of_two_smul_ne_zero : ∀ {R : Type ?u.4} [inst : CommRing R] {E : Type ?u.3}
  [inst_1 : AddCommGroup E] [inst_2 : Module R E] (A : End R E) (v : E),
  (A ^ 2) v = v → 2 • v ≠ 0 → ¬∃ s h, A = ↑h * triangleFour s * ↑h.symm
TYPE MATCH ProjectorExchange.eigenvector_obstruction : ∀ {R : Type ?u.4} [inst : CommRing R] {E : Type ?u.3}
  [inst_1 : AddCommGroup E] [inst_2 : Module R E] (A : End R E) (v : E),
  A v = v ∨ A v = -v → 2 • v ≠ 0 → ¬∃ s h, A = ↑h * triangleFour s * ↑h.symm
TYPE MATCH ProjectorExchange.two_smul_ne_zero_of_injective : ∀ {E : Type ?u.2} [inst : AddCommGroup E],
  (Function.Injective fun x => 2 • x) → ∀ (v : E), v ≠ 0 → 2 • v ≠ 0
TYPE MATCH ProjectorExchange.two_smul_ne_zero_of_torsionFree : ∀ {E : Type ?u.2} [inst : AddCommGroup E]
  [NoZeroSMulDivisors ℤ E] (v : E), v ≠ 0 → 2 • v ≠ 0
TYPE MATCH ProjectorExchange.two_smul_ne_zero_of_field : ∀ {k : Type ?u.4} [inst : Field k] {E : Type ?u.3}
  [inst_1 : AddCommGroup E] [Module k E], 2 ≠ 0 → ∀ (v : E), v ≠ 0 → 2 • v ≠ 0
TYPE MATCH ProjectorExchange.lattice_baseChange_injective : ∀ {k : Type ?u.4} [inst : Field k] [CharZero k]
  {E : Type ?u.3} [inst_2 : AddCommGroup E] [inst_3 : Module ℤ E] [Free ℤ E] [Module.Finite ℤ E],
  Function.Injective fun x => 1 ⊗ₜ[ℤ] x
TYPE MATCH ProjectorExchange.scalarExtension_obstruction : ∀ {k : Type ?u.4} [inst : Field k] [CharZero k]
  {E : Type ?u.3} [inst_2 : AddCommGroup E] [inst_3 : Module ℤ E] [Free ℤ E] [Module.Finite ℤ E] (A : End ℤ E) (v : E),
  v ≠ 0 → A v = v ∨ A v = -v → ¬∃ s h, LinearMap.baseChange k A = ↑h * triangleFour s * ↑h.symm
TYPE MATCH ProjectorExchange.rank_four_example : finrank ℤ ((ℤ × ℤ) × ℤ × ℤ) = 4 ∧
  finrank ℤ ↥(LinearMap.range (standardPair ℤ (ℤ × ℤ)).P) = 2 ∧ triangleFour (standardPair ℤ (ℤ × ℤ)) ^ 2 = -1
TYPE MATCH ProjectorExchange.enlargedFour : (W : Type ?u.2) →
  [inst : AddCommGroup W] → [Module ℤ W] → End ℤ ((ℤ × ℤ) × W)
TYPE MATCH ProjectorExchange.trivial_summand_obstruction : ∀ {W : Type ?u.2} [inst : AddCommGroup W]
  [inst_1 : Module ℤ W] [Free ℤ W] [Module.Finite ℤ W] [Nontrivial W],
  orderOf (enlargedFour W) = 4 ∧ ¬∃ s h, enlargedFour W = ↑h * triangleFour s * ↑h.symm
TYPE MATCH ProjectorExchange.characteristic_two_squares : triangleFour (standardPair (ZMod 2) (ZMod 2)) ^ 2 = 1 ∧
  peripheralUnit (standardPair (ZMod 2) (ZMod 2)) ^ 2 = 1
TYPE MATCH ProjectorExchange.orderOnlyG : (Matrix (Fin 2) (Fin 2) ℤ)ˣ
TYPE MATCH ProjectorExchange.orderOnlyJ : (Matrix (Fin 2) (Fin 2) ℤ)ˣ
TYPE MATCH ProjectorExchange.local_orders_counterexample : orderOf orderOnlyG = 3 ∧
  orderOf orderOnlyJ = 4 ∧
    orderOf (orderOnlyG * orderOnlyJ)⁻¹ = 0 ∧
      ↑(orderOnlyG * orderOnlyJ) = !![-3, -1; -2, -1] ∧
        (↑(orderOnlyG * orderOnlyJ) - 1) ^ 2 = !![18, 6; 12, 6] ∧ !![18, 6; 12, 6] ≠ 0
TYPE MATCH ProjectorExchange.counterexample_eigenvalues : have A := !![-3, -1; -2, -1];
(∃ v, v ≠ 0 ∧ A.mulVec v = (-2 + √3) • v) ∧ (∃ v, v ≠ 0 ∧ A.mulVec v = (-2 - √3) • v) ∧ 1 < |-2 - √3|
TYPE MATCH MappingTorus.LatticeModel.Data.image : {E : Type ?u.2} →
  [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → (D : Data E) → Submodule ℤ ↥D.lattice
TYPE MATCH MappingTorus.LatticeModel.Data.Coinvariants : {E : Type ?u.2} →
  [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → Data E → Type ?u.2
TYPE MATCH MappingTorus.LatticeModel.Data.Fibre : {E : Type ?u.2} →
  [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → Data E → Type ?u.2
TYPE MATCH MappingTorus.LatticeModel.Data.fibreMonodromy : {E : Type ?u.2} →
  [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → (D : Data E) → D.Fibre ≃ₜ+ D.Fibre
TYPE MATCH MappingTorus.LatticeModel.Data.fibreMonodromy_mk : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) (x : E), D.fibreMonodromy (D.lattice.mkQ x) = D.lattice.mkQ (D.monodromy x)
TYPE MATCH MappingTorus.LatticeModel.Data.affine : {E : Type ?u.2} →
  [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → (D : Data E) → E → D.Fibre ≃ₜ D.Fibre
TYPE MATCH MappingTorus.LatticeModel.Data.affine_apply : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) (c : E) (x : D.Fibre), (D.affine c) x = D.fibreMonodromy x + D.lattice.mkQ c
TYPE MATCH MappingTorus.LatticeModel.Data.affine_symm_apply : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) (c : E) (x : D.Fibre),
  (D.affine c).symm x = D.fibreMonodromy.symm (x - D.lattice.mkQ c)
TYPE MATCH MappingTorus.LatticeModel.Data.positiveSetoid : {E : Type ?u.2} →
  [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → (D : Data E) → E → Setoid (D.Fibre × ℝ)
TYPE MATCH MappingTorus.LatticeModel.Data.Total : {E : Type ?u.2} →
  [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → Data E → E → Type ?u.2
TYPE MATCH MappingTorus.LatticeModel.Data.point : {E : Type ?u.2} →
  [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → (D : Data E) → (c : E) → D.Fibre → ℝ → D.Total c
TYPE MATCH MappingTorus.LatticeModel.Data.mk_positive : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) (c : E) (x : D.Fibre) (s : ℝ),
  D.point c ((D.affine c) x) (s + 1) = D.point c x s
TYPE MATCH MappingTorus.LatticeModel.Data.sectionGroup : {E : Type ?u.2} →
  [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → (D : Data E) → AddSubgroup C(ℝ, D.Fibre)
TYPE MATCH MappingTorus.LatticeModel.Data.Section : {E : Type ?u.2} →
  [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → (D : Data E) → AddSubgroup C(ℝ, D.Fibre)
TYPE MATCH MappingTorus.LatticeModel.Data.Isotopic : {E : Type ?u.2} →
  [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → (D : Data E) → ↥D.Section → ↥D.Section → Prop
TYPE MATCH MappingTorus.LatticeModel.Data.sectionGroup_carrier : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E), ↑D.sectionGroup = {f | ∀ (s : ℝ), f (s + 1) = D.fibreMonodromy (f s)}
TYPE MATCH MappingTorus.LatticeModel.Data.lattice_covering : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) [DiscreteTopology ↥D.lattice],
  IsCoveringMap ⇑D.lattice.mkQ ∧ IsOpenMap ⇑D.lattice.mkQ
TYPE MATCH MappingTorus.LatticeModel.Data.lattice_smooth : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) [inst_2 : DiscreteTopology ↥D.lattice],
  IsManifold 𝓘(ℝ, E) ∞ D.Fibre ∧
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ⇑D.lattice.mkQ ∧ IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ⇑D.lattice.mkQ
TYPE MATCH MappingTorus.LatticeModel.Data.lattice_disjoint_balls : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) [DiscreteTopology ↥D.lattice],
  ∃ ε, 0 < ε ∧ ∀ (l m : ↥D.lattice), l ≠ m → Disjoint (Metric.ball (↑l) ε) (Metric.ball (↑m) ε)
TYPE MATCH MappingTorus.LatticeModel.Data.fibre_topology : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) [FiniteDimensional ℝ E] [inst_3 : DiscreteTopology ↥D.lattice]
  [IsZLattice ℝ D.lattice], T2Space D.Fibre ∧ SecondCountableTopology D.Fibre ∧ CompactSpace D.Fibre
TYPE MATCH MappingTorus.LatticeModel.Data.compact_fundamental_domain : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) [FiniteDimensional ℝ E] [inst_3 : DiscreteTopology ↥D.lattice]
  [IsZLattice ℝ D.lattice], ∃ K, IsCompact K ∧ ⇑D.lattice.mkQ '' K = univ
TYPE MATCH MappingTorus.LatticeModel.Data.parallelepiped_surjective : ∀ {E : Type ?u.4} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) {ι : Type ?u.3} [inst_2 : Fintype ι] (b : Module.Basis ι ℝ E),
  Submodule.span ℤ (range ⇑b) = D.lattice → IsCompact (parallelepiped ⇑b) ∧ ⇑D.lattice.mkQ '' parallelepiped ⇑b = univ
TYPE MATCH MappingTorus.LatticeModel.Data.total_topology : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) (c : E) [FiniteDimensional ℝ E] [inst_3 : DiscreteTopology ↥D.lattice]
  [IsZLattice ℝ D.lattice], T2Space (D.Total c) ∧ SecondCountableTopology (D.Total c) ∧ CompactSpace (D.Total c)
TYPE MATCH MappingTorus.LatticeModel.Data.total_covering : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) (c : E) [DiscreteTopology ↥D.lattice],
  IsCoveringMap fun p => D.point c (D.lattice.mkQ p.1) p.2
TYPE MATCH MappingTorus.LatticeModel.Data.total_projection_surjective : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) (c : E), Surjective fun p => D.point c (D.lattice.mkQ p.1) p.2
TYPE MATCH MappingTorus.LatticeModel.Data.totalChartedSpace : {E : Type ?u.2} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      (D : Data E) → (c : E) → [DiscreteTopology ↥D.lattice] → ChartedSpace (E × ℝ) (D.Total c)
TYPE MATCH MappingTorus.LatticeModel.Data.total_smooth : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) (c : E) [inst_2 : DiscreteTopology ↥D.lattice],
  IsManifold 𝓘(ℝ, E × ℝ) ∞ (D.Total c) ∧
    IsLocalDiffeomorph 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E × ℝ) ∞ fun p => D.point c (D.lattice.mkQ p.1) p.2
TYPE MATCH MappingTorus.LatticeModel.Data.base : {E : Type ?u.2} →
  [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → (D : Data E) → (c : E) → C(D.Total c, Circle)
TYPE MATCH MappingTorus.LatticeModel.Data.base_mk : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) (c : E) (x : D.Fibre) (s : ℝ), (D.base c) (D.point c x s) = ↑s
TYPE MATCH MappingTorus.LatticeModel.Data.base_bundle : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) (c : E) (a : Circle),
  ∃ U, IsOpen U ∧ a ∈ U ∧ ∃ h, ∀ (z : { z // (D.base c) z ∈ U }), ↑(h z).1 = (D.base c) ↑z
TYPE MATCH MappingTorus.LatticeModel.Data.positive_deck_free : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) (c : E) (j : ℤ) (p : D.Fibre × ℝ),
  ((D.affine c ^ j) p.1, p.2 + ↑j) = p → j = 0
TYPE MATCH MappingTorus.LatticeModel.Data.positive_deck_proper : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) (c : E) (K : Set (D.Fibre × ℝ)),
  IsCompact K → {j | ((fun p => ((D.affine c ^ j) p.1, p.2 + ↑j)) '' K ∩ K).Nonempty}.Finite
TYPE MATCH MappingTorus.LatticeModel.Data.total_dimension : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E], Module.finrank ℝ (E × ℝ) = Module.finrank ℝ E + 1
TYPE MATCH MappingTorus.LatticeModel.Data.lift_unique : ∀ {E : Type ?u.4} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) [DiscreteTopology ↥D.lattice] {U : Type ?u.3} [inst_3 : TopologicalSpace U]
  [SimplyConnectedSpace U] [LocallyPathConnectedSpace U] (f : C(U, D.Fibre)) (a : U) (x : E),
  D.lattice.mkQ x = f a → ∃! b, b a = x ∧ ∀ (y : U), D.lattice.mkQ (b y) = f y
TYPE MATCH MappingTorus.LatticeModel.Data.lifts_differ : ∀ {E : Type ?u.4} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) [DiscreteTopology ↥D.lattice] {U : Type ?u.3} [inst_3 : TopologicalSpace U]
  [ConnectedSpace U] (b b' : C(U, E)),
  (∀ (y : U), D.lattice.mkQ (b y) = D.lattice.mkQ (b' y)) → ∃ l, ∀ (y : U), b' y = b y + ↑l
TYPE MATCH MappingTorus.LatticeModel.Data.lift_smooth : ∀ {E : Type ?u.8} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) [inst_2 : DiscreteTopology ↥D.lattice] {F : Type ?u.7}
  [inst_3 : NormedAddCommGroup F] [inst_4 : NormedSpace ℝ F] {H : Type ?u.6} [inst_5 : TopologicalSpace H]
  {U : Type ?u.5} [inst_6 : TopologicalSpace U] [inst_7 : ChartedSpace H U] (I : ModelWithCorners ℝ F H)
  (f : U → D.Fibre) (b : C(U, E)),
  ContMDiff I 𝓘(ℝ, E) ∞ f → (∀ (y : U), D.lattice.mkQ (b y) = f y) → ContMDiff I 𝓘(ℝ, E) ∞ ⇑b
TYPE MATCH MappingTorus.LatticeModel.Data.translation : {E : Type ?u.2} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → (D : Data E) → (c : E) → ↥D.Section → D.Total c ≃ₜ D.Total c
TYPE MATCH MappingTorus.LatticeModel.Data.translation_mk : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) (c : E) (f : ↥D.Section) (x : D.Fibre) (s : ℝ),
  (D.translation c f) (D.point c x s) = D.point c (x + ↑f s) s
TYPE MATCH MappingTorus.LatticeModel.Data.translation_laws : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) (c : E) (f g : ↥D.Section),
  (D.translation c f).symm = D.translation c (-f) ∧
    D.translation c (f + g) = (D.translation c g).trans (D.translation c f)
TYPE MATCH MappingTorus.LatticeModel.Data.translation_descent_iff : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) (c : E) (f : C(ℝ, D.Fibre)),
  (∃ h, ∀ (x : D.Fibre) (s : ℝ), h (D.point c x s) = D.point c (x + f s) s) ↔
    ∀ (s : ℝ), f (s + 1) = D.fibreMonodromy (f s)
TYPE MATCH MappingTorus.LatticeModel.Data.translation_joint : ∀ {E : Type ?u.4} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) (c : E) {P : Type ?u.3} [inst_2 : TopologicalSpace P] (f : P → ↥D.Section),
  (Continuous fun z => ↑(f z.1) z.2) →
    (Continuous fun z => (D.translation c (f z.1)) z.2) ∧ Continuous fun z => (D.translation c (f z.1)).symm z.2
TYPE MATCH MappingTorus.LatticeModel.Data.translation_smooth : ∀ {E : Type ?u.8} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) [inst_2 : DiscreteTopology ↥D.lattice] (c : E) {F : Type ?u.7}
  [inst_3 : NormedAddCommGroup F] [inst_4 : NormedSpace ℝ F] {H : Type ?u.6} [inst_5 : TopologicalSpace H]
  {P : Type ?u.5} [inst_6 : TopologicalSpace P] [inst_7 : ChartedSpace H P] (I : ModelWithCorners ℝ F H)
  (f : P → ↥D.Section),
  (ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞ fun z => ↑(f z.1) z.2) →
    (ContMDiff (I.prod 𝓘(ℝ, E × ℝ)) 𝓘(ℝ, E × ℝ) ∞ fun z => (D.translation c (f z.1)) z.2) ∧
      ContMDiff (I.prod 𝓘(ℝ, E × ℝ)) 𝓘(ℝ, E × ℝ) ∞ fun z => (D.translation c (f z.1)).symm z.2
TYPE MATCH MappingTorus.LatticeModel.Data.translation_unique : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) (c : E) (h : D.Total c ≃ₜ D.Total c),
  (∀ (s : ℝ), ∃ v, ∀ (x : D.Fibre), h (D.point c x s) = D.point c (x + v) s) → ∃! f, h = D.translation c f
TYPE MATCH MappingTorus.LatticeModel.Data.defect_constant : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) [DiscreteTopology ↥D.lattice] (f : ↥D.Section) (b : C(ℝ, E)),
  (∀ (s : ℝ), D.lattice.mkQ (b s) = ↑f s) → ∃ d, ∀ (s : ℝ), b (s + 1) - D.monodromy (b s) = ↑d
TYPE MATCH MappingTorus.LatticeModel.Data.defect : {E : Type ?u.2} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → (D : Data E) → [DiscreteTopology ↥D.lattice] → ↥D.Section → D.Coinvariants
TYPE MATCH MappingTorus.LatticeModel.Data.defect_lift : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) [inst_2 : DiscreteTopology ↥D.lattice] (f : ↥D.Section) (b : C(ℝ, E)),
  (∀ (s : ℝ), D.lattice.mkQ (b s) = ↑f s) →
    ∀ (d : ↥D.lattice), (∀ (s : ℝ), b (s + 1) - D.monodromy (b s) = ↑d) → D.defect f = D.image.mkQ d
TYPE MATCH MappingTorus.LatticeModel.Data.lift_change : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) (b : ℝ → E) (l : ↥D.lattice) (s : ℝ),
  b (s + 1) + ↑l - D.monodromy (b s + ↑l) = b (s + 1) - D.monodromy (b s) + ↑(l - D.integral l)
TYPE MATCH MappingTorus.LatticeModel.Data.defectHom : {E : Type ?u.2} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → (D : Data E) → [DiscreteTopology ↥D.lattice] → ↥D.Section →+ D.Coinvariants
TYPE MATCH MappingTorus.LatticeModel.Data.defectHom_apply : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) [inst_2 : DiscreteTopology ↥D.lattice] (f : ↥D.Section),
  D.defectHom f = D.defect f
TYPE MATCH MappingTorus.LatticeModel.Data.defect_zero_iff : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) [inst_2 : DiscreteTopology ↥D.lattice] (f : ↥D.Section),
  D.defect f = 0 ↔ ∃ b, (∀ (s : ℝ), D.lattice.mkQ (b s) = ↑f s) ∧ ∀ (s : ℝ), b (s + 1) = D.monodromy (b s)
TYPE MATCH MappingTorus.LatticeModel.Data.defect_zero_smooth_iff : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) [inst_2 : DiscreteTopology ↥D.lattice] (f : ↥D.Section),
  ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ ⇑↑f →
    (D.defect f = 0 ↔
      ∃ b, ContDiff ℝ ∞ b ∧ (∀ (s : ℝ), D.lattice.mkQ (b s) = ↑f s) ∧ ∀ (s : ℝ), b (s + 1) = D.monodromy (b s))
TYPE MATCH MappingTorus.LatticeModel.Data.smooth_recurrence : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (M : E ≃L[ℝ] E) (v : E), ∃ b, ContDiff ℝ ∞ b ∧ b 0 = 0 ∧ ∀ (s : ℝ), b (s + 1) = M (b s) + v
TYPE MATCH MappingTorus.LatticeModel.Data.defect_surjective_smooth : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) [inst_2 : DiscreteTopology ↥D.lattice] (d : ↥D.lattice),
  ∃ f, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ ⇑↑f ∧ D.defect f = D.image.mkQ d
TYPE MATCH MappingTorus.LatticeModel.Data.defect_isotopy : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) [inst_2 : DiscreteTopology ↥D.lattice] (f g : ↥D.Section),
  D.Isotopic f g → D.defect f = D.defect g
TYPE MATCH MappingTorus.LatticeModel.Data.SmoothIsotopic : {E : Type ?u.2} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → (D : Data E) → [DiscreteTopology ↥D.lattice] → ↥D.Section → ↥D.Section → Prop
TYPE MATCH MappingTorus.LatticeModel.Data.isotopic_iff : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) [inst_2 : DiscreteTopology ↥D.lattice] (f g : ↥D.Section),
  D.Isotopic f g ↔ D.defect f = D.defect g
TYPE MATCH MappingTorus.LatticeModel.Data.smoothIsotopic_iff : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) [inst_2 : DiscreteTopology ↥D.lattice] (f g : ↥D.Section),
  ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ ⇑↑f → ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ ⇑↑g → (D.SmoothIsotopic f g ↔ D.defect f = D.defect g)
TYPE MATCH MappingTorus.LatticeModel.Data.isotopyClassEquiv : {E : Type ?u.2} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      (D : Data E) → [inst_2 : DiscreteTopology ↥D.lattice] → ↥D.Section ⧸ D.defectHom.ker ≃+ D.Coinvariants
TYPE MATCH MappingTorus.LatticeModel.Data.isotopyClassEquiv_mk : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) [inst_2 : DiscreteTopology ↥D.lattice] (f : ↥D.Section),
  D.isotopyClassEquiv ↑f = D.defect f
TYPE MATCH MappingTorus.LatticeModel.Data.character : {E : Type ?u.2} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      (D : Data E) → (g : ↥D.lattice →+ ℤ) → (∀ (l : ↥D.lattice), g (D.integral l) = g l) → D.Coinvariants →+ ℤ
TYPE MATCH MappingTorus.LatticeModel.Data.character_mk : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) (g : ↥D.lattice →+ ℤ) (hg : ∀ (l : ↥D.lattice), g (D.integral l) = g l)
  (d : ↥D.lattice), (D.character g hg) (D.image.mkQ d) = g d
TYPE MATCH MappingTorus.LatticeModel.Data.Intertwiner.fibreMap : {E : Type ?u.4} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {E' : Type ?u.3} →
        [inst_2 : NormedAddCommGroup E'] →
          [inst_3 : NormedSpace ℝ E'] → {D : Data E} → {D' : Data E'} → D.Intertwiner D' → D.Fibre ≃ₜ+ D'.Fibre
TYPE MATCH MappingTorus.LatticeModel.Data.Intertwiner.coinvariantMap : {E : Type ?u.4} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {E' : Type ?u.3} →
        [inst_2 : NormedAddCommGroup E'] →
          [inst_3 : NormedSpace ℝ E'] →
            {D : Data E} → {D' : Data E'} → D.Intertwiner D' → D.Coinvariants ≃+ D'.Coinvariants
TYPE MATCH MappingTorus.LatticeModel.Data.Intertwiner.fibreMap_mk : ∀ {E : Type ?u.4} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {E' : Type ?u.3} [inst_2 : NormedAddCommGroup E'] [inst_3 : NormedSpace ℝ E'] {D : Data E}
  {D' : Data E'} (L : D.Intertwiner D') (x : E), L.fibreMap (D.lattice.mkQ x) = D'.lattice.mkQ (L.realMap x)
TYPE MATCH MappingTorus.LatticeModel.Data.Intertwiner.coinvariantMap_mk : ∀ {E : Type ?u.4}
  [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {E' : Type ?u.3} [inst_2 : NormedAddCommGroup E']
  [inst_3 : NormedSpace ℝ E'] {D : Data E} {D' : Data E'} (L : D.Intertwiner D') (d : ↥D.lattice),
  L.coinvariantMap (D.image.mkQ d) = D'.image.mkQ (L.latticeMap d)
TYPE MATCH MappingTorus.LatticeModel.Data.Intertwiner.sectionMap : {E : Type ?u.4} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {E' : Type ?u.3} →
        [inst_2 : NormedAddCommGroup E'] →
          [inst_3 : NormedSpace ℝ E'] → {D : Data E} → {D' : Data E'} → D.Intertwiner D' → ↥D.Section → ↥D'.Section
TYPE MATCH MappingTorus.LatticeModel.Data.Intertwiner.sectionMap_apply : ∀ {E : Type ?u.4} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {E' : Type ?u.3} [inst_2 : NormedAddCommGroup E'] [inst_3 : NormedSpace ℝ E'] {D : Data E}
  {D' : Data E'} (L : D.Intertwiner D') (f : ↥D.Section) (s : ℝ), ↑(L.sectionMap f) s = L.fibreMap (↑f s)
TYPE MATCH MappingTorus.LatticeModel.Data.Intertwiner.defect_natural : ∀ {E : Type ?u.4} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {E' : Type ?u.3} [inst_2 : NormedAddCommGroup E'] [inst_3 : NormedSpace ℝ E'] {D : Data E}
  {D' : Data E'} [inst_4 : DiscreteTopology ↥D.lattice] [inst_5 : DiscreteTopology ↥D'.lattice] (L : D.Intertwiner D')
  (f : ↥D.Section), D'.defect (L.sectionMap f) = L.coinvariantMap (D.defect f)
TYPE MATCH MappingTorus.LatticeModel.Data.Intertwiner.affineConjugacy : {E : Type ?u.4} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {E' : Type ?u.3} →
        [inst_2 : NormedAddCommGroup E'] →
          [inst_3 : NormedSpace ℝ E'] →
            {D : Data E} →
              {D' : Data E'} →
                (L : D.Intertwiner D') →
                  (c : E) → (c' a : E') → L.realMap c + a - D'.monodromy a - c' ∈ D'.lattice → D.Total c ≃ₜ D'.Total c'
TYPE MATCH MappingTorus.LatticeModel.Data.Intertwiner.affineConjugacy_mk : ∀ {E : Type ?u.4}
  [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {E' : Type ?u.3} [inst_2 : NormedAddCommGroup E']
  [inst_3 : NormedSpace ℝ E'] {D : Data E} {D' : Data E'} (L : D.Intertwiner D') (c : E) (c' a : E')
  (h : L.realMap c + a - D'.monodromy a - c' ∈ D'.lattice) (x : D.Fibre) (s : ℝ),
  (L.affineConjugacy c c' a h) (D.point c x s) = D'.point c' (L.fibreMap x + D'.lattice.mkQ a) s
TYPE MATCH MappingTorus.LatticeModel.Data.Intertwiner.affineConjugacy_translation : ∀ {E : Type ?u.4}
  [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {E' : Type ?u.3} [inst_2 : NormedAddCommGroup E']
  [inst_3 : NormedSpace ℝ E'] {D : Data E} {D' : Data E'} (L : D.Intertwiner D') (c : E) (c' a : E')
  (h : L.realMap c + a - D'.monodromy a - c' ∈ D'.lattice) (f : ↥D.Section) (z : D.Total c),
  (L.affineConjugacy c c' a h) ((D.translation c f) z) =
    (D'.translation c' (L.sectionMap f)) ((L.affineConjugacy c c' a h) z)
TYPE MATCH MappingTorus.LatticeModel.Data.identity_character_not_injective : ¬Injective fun z => z.1
TYPE MATCH MappingTorus.LatticeModel.Data.neg_identity_coinvariants : ℤ ⧸ (LinearMap.id - -LinearMap.id).range ≃+ ZMod 2
TYPE MATCH MappingTorus.LatticeModel.Data.neg_identity_coinvariants_mk : ∀ (z : ℤ),
  neg_identity_coinvariants (Submodule.Quotient.mk z) = ↑z
TYPE MATCH MappingTorus.LatticeModel.Data.relative_defect_laws : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) [inst_2 : DiscreteTopology ↥D.lattice] (f g : ↥D.Section),
  D.defect (-f) = -D.defect f ∧ D.defect (f + g) = D.defect f + D.defect g
TYPE MATCH MappingTorus.LatticeModel.Data.polynomial : {E : Type ?u.2} →
  [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → (E ≃L[ℝ] E) → E → ℝ → E
TYPE MATCH MappingTorus.LatticeModel.Data.polynomial_recurrence : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (M : E ≃L[ℝ] E),
  (↑M - ContinuousLinearMap.id ℝ E) * (↑M - ContinuousLinearMap.id ℝ E) = 0 →
    ∀ (v : E),
      polynomial M v 0 = 0 ∧ polynomial M v 1 = v ∧ ∀ (s : ℝ), polynomial M v (s + 1) = M (polynomial M v s) + v
TYPE MATCH MappingTorus.LatticeModel.Data.polynomial_smooth : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (M : E ≃L[ℝ] E) (v : E), ContDiff ℝ ∞ (polynomial M v)
TYPE MATCH MappingTorus.LatticeModel.Data.polynomial_integer : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (M : E ≃L[ℝ] E),
  (↑M - ContinuousLinearMap.id ℝ E) * (↑M - ContinuousLinearMap.id ℝ E) = 0 →
    ∀ (v : E) (j : ℤ) (s : ℝ),
      (∀ (x : E), (M ^ j) x = x + ↑j • (M x - x)) ∧
        polynomial M v (s + ↑j) - (M ^ j) (polynomial M v s) = j • v + (j * (j - 1) / 2) • (M v - v) ∧
          ↑(j * (j - 1) / 2) = ↑j * (↑j - 1) / 2
TYPE MATCH MappingTorus.LatticeModel.Data.polynomial_section : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) [inst_2 : DiscreteTopology ↥D.lattice],
  (↑D.monodromy - ContinuousLinearMap.id ℝ E) * (↑D.monodromy - ContinuousLinearMap.id ℝ E) = 0 →
    ∀ (d : ↥D.lattice),
      ∃ f,
        (∀ (s : ℝ), ↑f s = D.lattice.mkQ (polynomial D.monodromy (↑d) s)) ∧
          ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ ⇑↑f ∧ ∀ (l : ℤ), D.defect (l • f) = l • D.image.mkQ d
TYPE MATCH MappingTorus.LatticeModel.Data.untwist : {E : Type ?u.2} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      (D : Data E) → (c : E) → (k : C(ℝ, E)) → (∀ (s : ℝ), k (s + 1) = D.monodromy (k s) + c) → D.Total c ≃ₜ D.Total 0
TYPE MATCH MappingTorus.LatticeModel.Data.untwist_mk : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) (c : E) (k : C(ℝ, E)) (hk : ∀ (s : ℝ), k (s + 1) = D.monodromy (k s) + c)
  (x : D.Fibre) (s : ℝ), (D.untwist c k hk) (D.point c x s) = D.point 0 (x - D.lattice.mkQ (k s)) s
TYPE MATCH MappingTorus.LatticeModel.Data.untwist_conjugacy : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) (c : E) (k : C(ℝ, E)) (hk : ∀ (s : ℝ), k (s + 1) = D.monodromy (k s) + c)
  (f : ↥D.Section) (z : D.Total c),
  (D.untwist c k hk) ((D.translation c f) z) = (D.translation 0 f) ((D.untwist c k hk) z)
TYPE MATCH MappingTorus.LatticeModel.Data.polynomial_untwist : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) [inst_2 : DiscreteTopology ↥D.lattice] (c : E),
  (↑D.monodromy - ContinuousLinearMap.id ℝ E) * (↑D.monodromy - ContinuousLinearMap.id ℝ E) = 0 →
    ∃ k,
      (∀ (s : ℝ), k s = polynomial D.monodromy c s) ∧
        ∃ (hk : ∀ (s : ℝ), k (s + 1) = D.monodromy (k s) + c),
          ContMDiff 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E × ℝ) ∞ ⇑(D.untwist c k hk) ∧
            ContMDiff 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E × ℝ) ∞ ⇑(D.untwist c k hk).symm ∧
              ∀ (z : D.Total c), (D.base 0) ((D.untwist c k hk) z) = (D.base c) z
TYPE MATCH MappingTorus.LatticeModel.Data.polynomial_natural : ∀ {E : Type ?u.4} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {E' : Type ?u.3} [inst_2 : NormedAddCommGroup E'] [inst_3 : NormedSpace ℝ E'] (D : Data E)
  (D' : Data E') (L : D.Intertwiner D') (v : E) (s : ℝ),
  L.realMap (polynomial D.monodromy v s) = polynomial D'.monodromy (L.realMap v) s
TYPE MATCH MappingTorus.LatticeModel.Data.untwist_symm_mk : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) (c : E) (k : C(ℝ, E)) (hk : ∀ (s : ℝ), k (s + 1) = D.monodromy (k s) + c)
  (x : D.Fibre) (s : ℝ), (D.untwist c k hk).symm (D.point 0 x s) = D.point c (x + D.lattice.mkQ (k s)) s
TYPE MATCH MappingTorus.LatticeModel.Data.constant_conjugacy : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) (c a : E),
  (∀ (x : D.Fibre), (D.affine c) (x - D.lattice.mkQ a) + D.lattice.mkQ a = D.fibreMonodromy x) ↔
    c + a - D.monodromy a ∈ D.lattice
TYPE MATCH MappingTorus.LatticeModel.Data.constant_conjugacy_exists : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) (c : E),
  (∃ a, c + a - D.monodromy a ∈ D.lattice) ↔ ∃ v l, c = v - D.monodromy v + ↑l
TYPE MATCH MappingTorus.LatticeModel.Data.smooth_untwist : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) [inst_2 : DiscreteTopology ↥D.lattice] (c : E),
  ∃ k,
    ∃ (hk : ∀ (s : ℝ), k (s + 1) = D.monodromy (k s) + c),
      ContDiff ℝ ∞ ⇑k ∧
        ContMDiff 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E × ℝ) ∞ ⇑(D.untwist c k hk) ∧
          ContMDiff 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E × ℝ) ∞ ⇑(D.untwist c k hk).symm
TYPE MATCH MappingTorus.LatticeModel.Data.conventionHomeomorph : {E : Type ?u.2} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → (D : Data E) → (c : E) → D.Total c ≃ₜ Torus (D.affine c).symm
TYPE MATCH MappingTorus.LatticeModel.Data.conventionHomeomorph_mk : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) (c : E) (x : D.Fibre) (s : ℝ),
  (D.conventionHomeomorph c) (D.point c x s) = MappingTorus.mk (D.affine c).symm (s, x)
TYPE MATCH MappingTorus.LatticeModel.Data.conventionHomeomorph_base : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) (c : E) (z : D.Total c),
  (MappingTorus.base (D.affine c).symm) ((D.conventionHomeomorph c) z) = (D.base c) z
TYPE MATCH MappingTorus.LatticeModel.Data.translationCocycle : {E : Type ?u.2} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → (D : Data E) → ↥D.Section → TranslationCocycle D.fibreMonodromy.symm
TYPE MATCH MappingTorus.LatticeModel.Data.translationCocycle_shift : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) (f : ↥D.Section) (s : ℝ), (D.translationCocycle f).shift s = ↑f s
TYPE MATCH MappingTorus.LatticeModel.Data.linearConvention : {E : Type ?u.2} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → (D : Data E) → D.Total 0 ≃ₜ Torus D.fibreMonodromy.symm.toHomeomorph
TYPE MATCH MappingTorus.LatticeModel.Data.linearConvention_mk : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) (x : D.Fibre) (s : ℝ),
  D.linearConvention (D.point 0 x s) = MappingTorus.mk D.fibreMonodromy.symm.toHomeomorph (s, x)
TYPE MATCH MappingTorus.LatticeModel.Data.translation_transport : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) (c : E) (k : C(ℝ, E)) (hk : ∀ (s : ℝ), k (s + 1) = D.monodromy (k s) + c)
  (f : ↥D.Section) (l : ℤ) (z : D.Total c),
  D.linearConvention ((D.untwist c k hk) ((D.translation c (l • f)) z)) =
    ((D.translationCocycle f).shear l) (D.linearConvention ((D.untwist c k hk) z))
TYPE MATCH MappingTorus.LatticeModel.Data.windingData : {E : Type ?u.2} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      (D : Data E) →
        (↑D.monodromy - ContinuousLinearMap.id ℝ E) * (↑D.monodromy - ContinuousLinearMap.id ℝ E) = 0 →
          ↥D.lattice → SquareZeroWinding.Data E
TYPE MATCH MappingTorus.LatticeModel.Data.windingData_polynomial : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E)
  (hM : (↑D.monodromy - ContinuousLinearMap.id ℝ E) * (↑D.monodromy - ContinuousLinearMap.id ℝ E) = 0) (d : ↥D.lattice)
  (s : ℝ), (D.windingData hM d).windingLift s = polynomial D.monodromy (↑d) s
TYPE MATCH MappingTorus.LatticeModel.Data.windingData_monodromy : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E)
  (hM : (↑D.monodromy - ContinuousLinearMap.id ℝ E) * (↑D.monodromy - ContinuousLinearMap.id ℝ E) = 0) (d : ↥D.lattice)
  (x : E), (D.windingData hM d).monodromy (D.lattice.mkQ x) = D.lattice.mkQ (D.monodromy.symm x)
TYPE MATCH MappingTorus.LatticeModel.Data.windingBridge : {E : Type ?u.2} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      (D : Data E) →
        (c : E) →
          (hM : (↑D.monodromy - ContinuousLinearMap.id ℝ E) * (↑D.monodromy - ContinuousLinearMap.id ℝ E) = 0) →
            (d : ↥D.lattice) → D.Total c ≃ₜ Torus (D.windingData hM d).monodromy.toHomeomorph
TYPE MATCH MappingTorus.LatticeModel.Data.windingBridge_mk : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) (c : E)
  (hM : (↑D.monodromy - ContinuousLinearMap.id ℝ E) * (↑D.monodromy - ContinuousLinearMap.id ℝ E) = 0) (d : ↥D.lattice)
  (x : D.Fibre) (s : ℝ),
  (D.windingBridge c hM d) (D.point c x s) =
    MappingTorus.mk (D.windingData hM d).monodromy.toHomeomorph (s, x - D.lattice.mkQ (polynomial D.monodromy c s))
TYPE MATCH MappingTorus.LatticeModel.Data.windingBridge_shear : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) (c : E)
  (hM : (↑D.monodromy - ContinuousLinearMap.id ℝ E) * (↑D.monodromy - ContinuousLinearMap.id ℝ E) = 0) (d : ↥D.lattice)
  (f : ↥D.Section),
  (∀ (s : ℝ), ↑f s = D.lattice.mkQ (polynomial D.monodromy (↑d) s)) →
    ∀ (l : ℤ) (z : D.Total c),
      (D.windingBridge c hM d) ((D.translation c (l • f)) z) =
        ((D.windingData hM d).shear l) ((D.windingBridge c hM d) z)
TYPE MATCH MappingTorus.LatticeModel.Data.windingData_lattice : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E)
  (hM : (↑D.monodromy - ContinuousLinearMap.id ℝ E) * (↑D.monodromy - ContinuousLinearMap.id ℝ E) = 0) (d : ↥D.lattice),
  (D.windingData hM d).lattice = D.lattice
TYPE MATCH MappingTorus.LatticeModel.Data.windingData_nilpotent : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E)
  (hM : (↑D.monodromy - ContinuousLinearMap.id ℝ E) * (↑D.monodromy - ContinuousLinearMap.id ℝ E) = 0) (d : ↥D.lattice),
  (D.windingData hM d).nilpotent = -(↑D.monodromy - ContinuousLinearMap.id ℝ E)
TYPE MATCH MappingTorus.LatticeModel.Data.windingData_vector : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E)
  (hM : (↑D.monodromy - ContinuousLinearMap.id ℝ E) * (↑D.monodromy - ContinuousLinearMap.id ℝ E) = 0) (d : ↥D.lattice),
  (D.windingData hM d).vector = ↑d
TYPE MATCH MappingTorus.LatticeModel.Data.inverseData : {E : Type ?u.2} →
  [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → Data E → Data E
TYPE MATCH MappingTorus.LatticeModel.Data.inverseData_lattice : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E), D.inverseData.lattice = D.lattice
TYPE MATCH MappingTorus.LatticeModel.Data.inverseData_monodromy : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E), D.inverseData.monodromy = D.monodromy.symm
TYPE MATCH MappingTorus.LatticeModel.Data.inverseData_integral : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E), D.inverseData.integral = D.integral.symm
TYPE MATCH MappingTorus.LatticeModel.Data.inverse_image : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E), D.inverseData.image = D.image
TYPE MATCH MappingTorus.LatticeModel.Data.inverseCoinvariants : {E : Type ?u.2} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → (D : Data E) → D.inverseData.Coinvariants ≃+ D.Coinvariants
TYPE MATCH MappingTorus.LatticeModel.Data.inverseCoinvariants_mk : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) (d : ↥D.lattice),
  D.inverseCoinvariants (D.inverseData.image.mkQ d) = D.image.mkQ d
TYPE MATCH MappingTorus.LatticeModel.Data.reverseSection : {E : Type ?u.2} →
  [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → (D : Data E) → ↥D.Section → ↥D.inverseData.Section
TYPE MATCH MappingTorus.LatticeModel.Data.reverseSection_apply : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) (f : ↥D.Section) (s : ℝ), ↑(D.reverseSection f) s = ↑f (-s)
TYPE MATCH MappingTorus.LatticeModel.Data.reverse_defect : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) [inst_2 : DiscreteTopology ↥D.lattice] (f : ↥D.Section),
  D.inverseCoinvariants (D.inverseData.defect (D.reverseSection f)) = -D.defect f
TYPE MATCH MappingTorus.LatticeModel.Data.reverse_lift_defect : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) (b : ℝ → E) (d : E),
  (∀ (s : ℝ), b (s + 1) - D.monodromy (b s) = d) →
    ∀ (s : ℝ), b (-(s + 1)) - D.monodromy.symm (b (-s)) = -D.monodromy.symm d
TYPE MATCH EquivariantAffine.finite_fixed : ∀ {E : Type ?u.4} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {G : Type ?u.3} [inst_2 : Group G] [inst_3 : Fintype G] (R : G →* E ≃L[ℝ] E) (coc : G → E),
  (∀ (g h : G), coc (g * h) = coc g + (R g) (coc h)) →
    ∀ (g : G), (R g) ((↑(Fintype.card G))⁻¹ • ∑ h, coc h) + coc g = (↑(Fintype.card G))⁻¹ • ∑ h, coc h
TYPE MATCH EquivariantAffine.affine_weighted_sum : ∀ {E : Type ?u.4} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {ι : Type ?u.3} (s : Finset ι) (a : ι → ℝ) (x : ι → E),
  ∑ i ∈ s, a i = 1 → ∀ (R : E →L[ℝ] E) (c : E), R (∑ i ∈ s, a i • x i) + c = ∑ i ∈ s, a i • (R (x i) + c)
TYPE MATCH EquivariantAffine.PreciseSlices : (G : Type ?u.4) →
  [inst : Group G] → (U : Type ?u.3) → [TopologicalSpace U] → [MulAction G U] → Prop
TYPE MATCH EquivariantAffine.saturation : {G : Type ?u.4} →
  [inst : Group G] → {U : Type ?u.3} → [MulAction G U] → Set U → Set U
TYPE MATCH EquivariantAffine.local_section : ∀ {E : Type ?u.6} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {G : Type ?u.5} [inst_2 : Group G] {U : Type ?u.4} [inst_3 : TopologicalSpace U] [inst_4 : MulAction G U]
  [ContinuousConstSMul G U] (x : U) [inst_6 : Fintype ↥(MulAction.stabilizer G x)] (V : Set U),
  IsOpen V →
    x ∈ V →
      (∀ (h : ↥(MulAction.stabilizer G x)), (fun y => ↑h • y) '' V = V) →
        (∀ g ∉ MulAction.stabilizer G x, Disjoint ((fun y => g • y) '' V) V) →
          ∀ (R : G →* E ≃L[ℝ] E) (coc : G → E),
            (∀ (g h : G), coc (g * h) = coc g + (R g) (coc h)) →
              ∃ h,
                ContinuousOn h (saturation V) ∧
                  (∀ (g : G),
                      ∀ y ∈ V,
                        h (g • y) = (R g) ((↑(Fintype.card ↥(MulAction.stabilizer G x)))⁻¹ • ∑ k, coc ↑k) + coc g) ∧
                    ∀ (g : G), ∀ y ∈ saturation V, h (g • y) = (R g) (h y) + coc g
TYPE MATCH EquivariantAffine.continuous_section : ∀ {E : Type ?u.6} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {G : Type ?u.5} [inst_2 : Group G] {U : Type ?u.4} [inst_3 : TopologicalSpace U]
  [inst_4 : MulAction G U] [ContinuousConstSMul G U] [T2Space (MulAction.orbitRel.Quotient G U)]
  [ParacompactSpace (MulAction.orbitRel.Quotient G U)],
  PreciseSlices G U →
    ∀ (R : G →* E ≃L[ℝ] E) (coc : G → E),
      (∀ (g h : G), coc (g * h) = coc g + (R g) (coc h)) → ∃ h, ∀ (g : G) (x : U), h (g • x) = (R g) (h x) + coc g
TYPE MATCH EquivariantAffine.interpolate : ∀ {E : Type ?u.6} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {G : Type ?u.5} [inst_2 : Group G] {U : Type ?u.4} [inst_3 : TopologicalSpace U] [inst_4 : MulAction G U]
  (R : G →* E ≃L[ℝ] E) (coc : G → E) (h₀ h₁ : C(U, E)),
  (∀ (g : G) (x : U), h₀ (g • x) = (R g) (h₀ x) + coc g) →
    (∀ (g : G) (x : U), h₁ (g • x) = (R g) (h₁ x) + coc g) →
      (Continuous fun z => (1 - z.1) • h₀ z.2 + z.1 • h₁ z.2) ∧
        ∀ (t : ℝ) (g : G) (x : U), (1 - t) • h₀ (g • x) + t • h₁ (g • x) = (R g) ((1 - t) • h₀ x + t • h₁ x) + coc g
TYPE MATCH EquivariantAffine.smooth_interpolation : ∀ {E : Type ?u.8} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {U : Type ?u.7} [inst_2 : TopologicalSpace U] {F : Type ?u.6}
  [inst_3 : NormedAddCommGroup F] [inst_4 : NormedSpace ℝ F] {H : Type ?u.5} [inst_5 : TopologicalSpace H]
  [inst_6 : ChartedSpace H U] (I : ModelWithCorners ℝ F H) (h₀ h₁ : U → E),
  ContMDiff I 𝓘(ℝ, E) ∞ h₀ →
    ContMDiff I 𝓘(ℝ, E) ∞ h₁ → ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E) ∞ fun z => (1 - z.1) • h₀ z.2 + z.1 • h₁ z.2
TYPE MATCH Glue.compatibleHomeomorph : {B : Type ?u.6} →
  {O : Type ?u.5} →
    {C : Type ?u.4} →
      [inst : TopologicalSpace O] →
        [inst_1 : TopologicalSpace C] →
          (f₀ f₁ : B → O) → (i : B → C) → (K : O ≃ₜ O) → (∀ (b : B), f₁ b = K (f₀ b)) → Glue f₀ i ≃ₜ Glue f₁ i
TYPE MATCH Glue.compatibleHomeomorph_inl : ∀ {B : Type ?u.6} {O : Type ?u.5} {C : Type ?u.4} [inst : TopologicalSpace O]
  [inst_1 : TopologicalSpace C] (f₀ f₁ : B → O) (i : B → C) (K : O ≃ₜ O) (h : ∀ (b : B), f₁ b = K (f₀ b)) (x : O),
  (compatibleHomeomorph f₀ f₁ i K h) (inl f₀ i x) = inl f₁ i (K x)
TYPE MATCH Glue.compatibleHomeomorph_inr : ∀ {B : Type ?u.6} {O : Type ?u.5} {C : Type ?u.4} [inst : TopologicalSpace O]
  [inst_1 : TopologicalSpace C] (f₀ f₁ : B → O) (i : B → C) (K : O ≃ₜ O) (h : ∀ (b : B), f₁ b = K (f₀ b)) (x : C),
  (compatibleHomeomorph f₀ f₁ i K h) (inr f₀ i x) = inr f₁ i x
TYPE MATCH Glue.smooth_of_piecewise : ∀ {B : Type ?u.10} {O C : Type ?u.9} {X : Type ?u.8} [inst : TopologicalSpace O]
  [inst_1 : TopologicalSpace C] [inst_2 : TopologicalSpace X] {E : Type ?u.7} [inst_3 : NormedAddCommGroup E]
  [inst_4 : NormedSpace ℝ E] {H : Type ?u.6} [inst_5 : TopologicalSpace H] [inst_6 : ChartedSpace H O]
  [inst_7 : ChartedSpace H C] [inst_8 : ChartedSpace H X] (I : ModelWithCorners ℝ E H) (f : B → O) (i : B → C)
  [inst_9 : ChartedSpace H (Glue f i)],
  IsLocalDiffeomorph I I ∞ (inl f i) →
    IsLocalDiffeomorph I I ∞ (inr f i) →
      ∀ (h : Glue f i → X), ContMDiff I I ∞ (h ∘ inl f i) → ContMDiff I I ∞ (h ∘ inr f i) → ContMDiff I I ∞ h
TYPE MATCH Glue.emptyGlueHomeomorph : {B : Type ?u.6} →
  {O : Type ?u.5} →
    {C : Type ?u.4} →
      [IsEmpty B] →
        [inst : TopologicalSpace O] → [inst_1 : TopologicalSpace C] → (f : B → O) → (i : B → C) → O ⊕ C ≃ₜ Glue f i
TYPE MATCH Glue.emptyGlueHomeomorph_apply : ∀ {B : Type ?u.6} {O : Type ?u.5} {C : Type ?u.4} [inst : IsEmpty B]
  [inst_1 : TopologicalSpace O] [inst_2 : TopologicalSpace C] (f : B → O) (i : B → C) (x : O ⊕ C),
  (emptyGlueHomeomorph f i) x = mk f i x
TYPE MATCH Glue.gluingCharts : {H : Type ?u.8} →
  {B : Type ?u.7} →
    {O : Type ?u.6} →
      {C : Type ?u.5} →
        [inst : TopologicalSpace H] →
          [inst_1 : TopologicalSpace B] →
            [inst_2 : TopologicalSpace O] →
              [inst_3 : TopologicalSpace C] →
                [ChartedSpace H O] →
                  [ChartedSpace H C] →
                    (f : B → O) → (i : B → C) → IsOpenEmbedding f → IsOpenEmbedding i → ChartedSpace H (Glue f i)
TYPE MATCH Glue.smoothCharts : {E : Type ?u.10} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {H : Type ?u.9} →
        [inst_2 : TopologicalSpace H] →
          (I : ModelWithCorners ℝ E H) →
            {B : Type ?u.8} →
              {O : Type ?u.7} →
                {C : Type ?u.6} →
                  [inst_3 : TopologicalSpace B] →
                    [inst_4 : TopologicalSpace O] →
                      [inst_5 : TopologicalSpace C] →
                        [inst_6 : ChartedSpace H B] →
                          [inst_7 : ChartedSpace H O] →
                            [inst_8 : ChartedSpace H C] →
                              (f : B → O) →
                                (i : B → C) →
                                  IsOpenEmbedding f →
                                    IsOpenEmbedding i →
                                      IsLocalDiffeomorph I I ∞ f → IsLocalDiffeomorph I I ∞ i → SmoothCharts I f i
TYPE MATCH Glue.smoothCharts_charts : ∀ {E : Type ?u.10} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {H : Type ?u.9} [inst_2 : TopologicalSpace H] (I : ModelWithCorners ℝ E H) {B : Type ?u.8} {O : Type ?u.7}
  {C : Type ?u.6} [inst_3 : TopologicalSpace B] [inst_4 : TopologicalSpace O] [inst_5 : TopologicalSpace C]
  [inst_6 : ChartedSpace H B] [inst_7 : ChartedSpace H O] [inst_8 : ChartedSpace H C] (f : B → O) (i : B → C)
  (hf : IsOpenEmbedding f) (hi : IsOpenEmbedding i) (hfs : IsLocalDiffeomorph I I ∞ f)
  (his : IsLocalDiffeomorph I I ∞ i), (smoothCharts I f i hf hi hfs his).charts = gluingCharts f i hf hi
TYPE MATCH Glue.compatible_smooth : ∀ {E : Type ?u.10} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  {H : Type ?u.9} [inst_2 : TopologicalSpace H] (I : ModelWithCorners ℝ E H) {B : Type ?u.8} {O : Type ?u.7}
  {C : Type ?u.6} [inst_3 : TopologicalSpace O] [inst_4 : TopologicalSpace C] [inst_5 : ChartedSpace H O]
  [inst_6 : ChartedSpace H C] (f₀ f₁ : B → O) (i : B → C) (K : O ≃ₜ O) (h : ∀ (b : B), f₁ b = K (f₀ b))
  (S₀ : SmoothCharts I f₀ i) (S₁ : SmoothCharts I f₁ i),
  ContMDiff I I ∞ ⇑K →
    ContMDiff I I ∞ ⇑K.symm →
      ContMDiff I I ∞ ⇑(compatibleHomeomorph f₀ f₁ i K h) ∧ ContMDiff I I ∞ ⇑(compatibleHomeomorph f₀ f₁ i K h).symm
TYPE MATCH MappingTorus.LatticeModel.Data.interval_joint_lift : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) [DiscreteTopology ↥D.lattice] (J : Set ℝ),
  J.OrdConnected →
    J.Nonempty →
      ∀ (f : C(ℝ × ↑J, D.Fibre)),
        (∀ (s : ℝ) (r : ↑J), f (s + 1, r) = D.fibreMonodromy (f (s, r))) →
          ∃ b,
            (∀ (s : ℝ) (r : ↑J), D.lattice.mkQ (b (s, r)) = f (s, r)) ∧
              ∃ d, ∀ (s : ℝ) (r : ↑J), b (s + 1, r) - D.monodromy (b (s, r)) = ↑d
TYPE MATCH MappingTorus.LatticeModel.Data.familySection : {E : Type ?u.4} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      (D : Data E) →
        {J : Type ?u.3} →
          [inst_2 : TopologicalSpace J] →
            (f : C(ℝ × J, D.Fibre)) → (∀ (s : ℝ) (r : J), f (s + 1, r) = D.fibreMonodromy (f (s, r))) → J → ↥D.Section
TYPE MATCH MappingTorus.LatticeModel.Data.familySection_apply : ∀ {E : Type ?u.4} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) {J : Type ?u.3} [inst_2 : TopologicalSpace J] (f : C(ℝ × J, D.Fibre))
  (hf : ∀ (s : ℝ) (r : J), f (s + 1, r) = D.fibreMonodromy (f (s, r))) (r : J) (s : ℝ),
  ↑(D.familySection f hf r) s = f (s, r)
TYPE MATCH MappingTorus.LatticeModel.Data.interval_joint_zero : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) [inst_2 : DiscreteTopology ↥D.lattice] (J : Set ℝ),
  J.OrdConnected →
    ∀ (r₀ : ↑J) (f : C(ℝ × ↑J, D.Fibre)) (hf : ∀ (s : ℝ) (r : ↑J), f (s + 1, r) = D.fibreMonodromy (f (s, r))),
      D.defect (D.familySection f hf r₀) = 0 →
        ∃ b,
          (∀ (s : ℝ) (r : ↑J), D.lattice.mkQ (b (s, r)) = f (s, r)) ∧
            ∀ (s : ℝ) (r : ↑J), b (s + 1, r) = D.monodromy (b (s, r))
TYPE MATCH MappingTorus.LatticeModel.Data.interval_joint_isotopy : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) [inst_2 : DiscreteTopology ↥D.lattice] (J : Set ℝ),
  J.OrdConnected →
    ∀ (r₀ : ↑J) (f g : C(ℝ × ↑J, D.Fibre)) (hf : ∀ (s : ℝ) (r : ↑J), f (s + 1, r) = D.fibreMonodromy (f (s, r)))
      (hg : ∀ (s : ℝ) (r : ↑J), g (s + 1, r) = D.fibreMonodromy (g (s, r))),
      D.defect (D.familySection f hf r₀) = D.defect (D.familySection g hg r₀) →
        ∃ H,
          (∀ (s : ℝ) (r : ↑J), H (0, s, r) = f (s, r)) ∧
            (∀ (s : ℝ) (r : ↑J), H (1, s, r) = g (s, r)) ∧
              ∀ (t : ↑unitInterval) (s : ℝ) (r : ↑J), H (t, s + 1, r) = D.fibreMonodromy (H (t, s, r))
TYPE MATCH MappingTorus.LatticeModel.Data.interval_smooth_lift : ∀ {E : Type ?u.2} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] (D : Data E) [inst_2 : DiscreteTopology ↥D.lattice] (J : Set ℝ),
  J.OrdConnected →
    J.Nonempty →
      ∀ (f : ℝ × ℝ → D.Fibre),
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ f (univ ×ˢ J) →
          (∀ (s r : ℝ), r ∈ J → f (s + 1, r) = D.fibreMonodromy (f (s, r))) →
            ∃ b,
              ContDiffOn ℝ ∞ b (univ ×ˢ J) ∧
                (∀ (s r : ℝ), r ∈ J → D.lattice.mkQ (b (s, r)) = f (s, r)) ∧
                  ∃ d, ∀ (s r : ℝ), r ∈ J → b (s + 1, r) - D.monodromy (b (s, r)) = ↑d
TYPE MATCH MappingTorus.LatticeModel.Data.interval_joint_smooth_isotopy : ∀ {E : Type ?u.2}
  [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] (D : Data E) [inst_2 : DiscreteTopology ↥D.lattice]
  (J : Set ℝ),
  J.OrdConnected →
    ∀ (r₀ : ↑J) (f g : C(ℝ × ↑J, D.Fibre)) (hf : ∀ (s : ℝ) (r : ↑J), f (s + 1, r) = D.fibreMonodromy (f (s, r)))
      (hg : ∀ (s : ℝ) (r : ↑J), g (s + 1, r) = D.fibreMonodromy (g (s, r))) (F G : ℝ × ℝ → D.Fibre),
      (∀ (s : ℝ) (r : ↑J), F (s, ↑r) = f (s, r)) →
        (∀ (s : ℝ) (r : ↑J), G (s, ↑r) = g (s, r)) →
          ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ F (univ ×ˢ J) →
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ G (univ ×ˢ J) →
              D.defect (D.familySection f hf r₀) = D.defect (D.familySection g hg r₀) →
                ∃ H,
                  ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E) ∞ H (Icc 0 1 ×ˢ univ ×ˢ J) ∧
                    (∀ (s r : ℝ), r ∈ J → H (0, s, r) = F (s, r)) ∧
                      (∀ (s r : ℝ), r ∈ J → H (1, s, r) = G (s, r)) ∧
                        ∀ t ∈ Icc 0 1, ∀ (s r : ℝ), r ∈ J → H (t, s + 1, r) = D.fibreMonodromy (H (t, s, r))
TYPE MATCH MarkedLatticeExtension.norm_change : ∀ {K : Type ?u.2} [inst : AddCommGroup K] {J : Type ?u.2}
  [inst_1 : Group J] (t : Multiplicative K →* J) (r : J) (A : Aut K),
  (∀ (k : K), r * t (Multiplicative.ofAdd k) * r⁻¹ = t (Multiplicative.ofAdd (A k))) →
    ∀ (k : K) (j : ℕ), (t (Multiplicative.ofAdd k) * r) ^ j = t (Multiplicative.ofAdd ((norm A j) k)) * r ^ j
TYPE MATCH MarkedLatticeExtension.finite_lift_change : ∀ {K : Type ?u.2} [inst : AddCommGroup K]
  [inst_1 : Module.Free ℤ K] [inst_2 : Module.Finite ℤ K] (D : FiniteAffineData K) (i : Fin 2) (k l : K),
  ((translation D) (Multiplicative.ofAdd k) * finiteLift D i) ^ D.order i =
      (translation D) (Multiplicative.ofAdd (D.vector i + (norm (D.linear i) (D.order i)) k)) ∧
    (translation D) (Multiplicative.ofAdd l) * ((translation D) (Multiplicative.ofAdd k) * finiteLift D i) =
      (translation D) (Multiplicative.ofAdd (k + l)) * finiteLift D i
TYPE MATCH Center.Native.Algebra.nativeAction : Γ →* MarkedLatticeExtension.Aut Λ
TYPE MATCH Center.Native.Algebra.nativeAction_apply : ∀ (g : Γ) (x : Λ),
  (nativeAction g) x = (↑(homologyRep g)).mulVec x
TYPE MATCH Center.Native.Algebra.nativeExtension : MarkedExtension Γ (↥γ.ker) Λ (Fin 2)
TYPE MATCH Center.Native.Algebra.nativeAffineData : FiniteAffineData Λ
TYPE MATCH Center.Native.Algebra.nativeRealEquiv : RealSpace Λ ≃ₗ[ℝ] E 4
TYPE MATCH Center.Native.Algebra.nativeRealHomeomorph : RealSpace Λ ≃ₜ E 4
TYPE MATCH Center.Native.Algebra.nativeRealEquiv_tmul : ∀ (r : ℝ) (x : Λ), nativeRealEquiv (r ⊗ₜ[ℤ] x) = r • realVec x
TYPE MATCH Center.Native.Algebra.native_input_comparisons : Function.Surjective ⇑γ ∧
  γ v₁ = 1 ∧
    γ v₂ = -1 ∧
      (∀ (g : Γ) (x : Λ), γ ((nativeAction g) x) = γ x) ∧
        (∀ (x : RealSpace Λ), nativeRealHomeomorph x = nativeRealEquiv x) ∧
          (∀ (g : CyclicFreeProduct nativeAffineData.order) (x : RealSpace Λ),
              nativeRealEquiv ((realAction nativeAffineData g) x) =
                (realMat ↑(homologyRep ((binaryCyclicEquiv 3 4) g))).mulVec (nativeRealEquiv x)) ∧
            ∀ (g : Γ) (k : ↥γ.ker), ↑((nativeExtension.R g) k) = (nativeAction g) ↑k
TYPE MATCH Center.Native.Algebra.native_kernel_coordinates : ∀ (i : Fin 2) (k : ↥γ.ker),
  FinitePoint.Lattice.kernelCoordinates ((nativeExtension.R (![a₁, a₂] i)) k) =
    (FinitePoint.Lattice.kernelMatrix i).mulVec (FinitePoint.Lattice.kernelCoordinates k)
TYPE MATCH Center.Native.Algebra.nativeExtension_data : nativeExtension.inl = γ.ker.subtype.toAddMonoidHom ∧
  nativeExtension.rightHom = γ.toAddMonoidHom ∧ nativeExtension.A = nativeAction ∧ nativeExtension.mark = ![v₁, v₂]
TYPE MATCH Center.Native.Algebra.nativeAffineData_values : nativeAffineData.order = ![3, 4] ∧
  nativeAffineData.linear = ![nativeAction a₁, nativeAction a₂] ∧ nativeAffineData.vector = ![v₁, v₂]
TYPE MATCH Center.Native.Algebra.nativePresentation : (s : Λ) → γ s = 1 → Presentation Γ (↥γ.ker) (Fin 2)
TYPE MATCH Center.Native.Algebra.nativeReconstruction : (s : Λ) →
  (hs : γ s = 1) → MarkedIso (reconstruct (nativePresentation s hs)) nativeExtension
TYPE MATCH Center.Native.Algebra.native_reconstruction_equations : ∀ (s : Λ) (hs : γ s = 1),
  (∀ (k : ↥γ.ker) (n : ℤ), (nativeReconstruction s hs).totalEquiv (k, n) = ↑k + n • s) ∧
    (∀ (g : Γ) (x : ↥γ.ker × ℤ),
        (nativeReconstruction s hs).totalEquiv (((reconstruct (nativePresentation s hs)).A g) x) =
          (nativeAction g) ((nativeReconstruction s hs).totalEquiv x)) ∧
      (∀ (x : ↥γ.ker × ℤ), γ ((nativeReconstruction s hs).totalEquiv x) = x.2) ∧
        (∀ (k : ↥γ.ker), (nativeReconstruction s hs).totalEquiv (k, 0) = ↑k) ∧
          ∀ (i : Fin 2),
            (nativeReconstruction s hs).totalEquiv
                ((nativePresentation s hs).mark i, (nativePresentation s hs).charge i) =
              nativeExtension.mark i
TYPE MATCH Center.Native.Algebra.native_normalized_view : have P := nativePresentation eγ γ_eγ;
have Pstar := nativePresentation v₁ γ_v₁;
Pstar = MarkedLatticeExtension.gauge P (P.mark 0) ∧
  Pstar.mark 0 = 0 ∧ Pstar.eta a₁ = 0 ∧ ↑(P.eta a₁) = ![0, 6, -6, -2] ∧ ↑(P.eta a₂) = ![0, 0, -6, 3]
TYPE MATCH Center.Native.Algebra.native_gauge_comparison : ∀ (s : Λ) (hs : γ s = 1) (t : ↥γ.ker) (hs' : γ (s + ↑t) = 1),
  nativePresentation (s + ↑t) hs' = MarkedLatticeExtension.gauge (nativePresentation s hs) t ∧
    (gaugeMap t).trans (nativeReconstruction (s + ↑t) hs').totalEquiv = (nativeReconstruction s hs).totalEquiv
TYPE MATCH Center.Native.Algebra.nativeCohomologyAction : Γ →* MarkedLatticeExtension.Aut V
TYPE MATCH Center.Native.Algebra.nativeBivector : ↥(⋀[ℤ]^2 V)
TYPE MATCH Center.Native.Algebra.nativeVolume : Module.Basis (Fin 1) ℤ ↥(⋀[ℤ]^4 V)
TYPE MATCH Center.Native.Algebra.nativeQ0 : M4
TYPE MATCH Center.Native.Algebra.nativeQLambda : M4
TYPE MATCH Center.Native.Algebra.native_exterior_comparisons : (∀ (g : Γ) (x : V),
    (nativeCohomologyAction g) x = (↑(cohomologyRep g)).mulVec x) ∧
  (∀ (g : Γ), (exteriorPower.map 2 ↑(nativeCohomologyAction g)) nativeBivector = nativeBivector) ∧
    (∀ (g : Γ), (exteriorPower.map 4 ↑(nativeCohomologyAction g)) (nativeVolume 0) = nativeVolume 0) ∧
      (∀ (i j : Fin 4), ((exteriorForm 2 nativeVolume) nativeBivector) ![Pi.single i 1, Pi.single j 1] = nativeQ0 i j) ∧
        nativeQ0 0 3 = 1 ∧
          nativeQ0 1 2 = 6 ∧
            Matrix.map nativeQLambda ⇑(Int.castRingHom ℚ) = -6 • (Matrix.map nativeQ0 ⇑(Int.castRingHom ℚ))⁻¹ ∧
              (∀ (g : Γ), (↑(cohomologyRep g)).transpose * nativeQ0 * ↑(cohomologyRep g) = nativeQ0) ∧
                ∀ (g : Γ), (↑(homologyRep g)).transpose * nativeQLambda * ↑(homologyRep g) = nativeQLambda
TYPE MATCH Center.Native.Algebra.nativePairIndexEquiv : Fin 6 ≃ ↑(Set.powersetCard (Fin 4) 2)
TYPE MATCH Center.Native.Algebra.nativePairIndexEquiv_val : ∀ (j : Fin 6),
  ↑(nativePairIndexEquiv j) = {(pairIndex j).1, (pairIndex j).2}
TYPE MATCH Center.Native.Algebra.native_bivector_coordinates : ∀ (j : Fin 6),
  (exteriorPower.finCoordinates ℤ 4 2) nativeBivector (nativePairIndexEquiv j) = q j
TYPE MATCH Center.Native.Algebra.native_exterior_action_coordinates : ∀ (g : Γ) (x : ↥(⋀[ℤ]^2 V)),
  (fun j =>
      (exteriorPower.finCoordinates ℤ 4 2) ((exteriorPower.map 2 ↑(nativeCohomologyAction g)) x)
        (nativePairIndexEquiv j)) =
    (wedge2 ↑(cohomologyRep g)).mulVec fun j => (exteriorPower.finCoordinates ℤ 4 2) x (nativePairIndexEquiv j)
TYPE MATCH Center.Native.Algebra.native_pfaffian : pfaffianFour q = 6
TYPE MATCH Center.Native.Algebra.nativeQLambda_eq_bivectorMatrix : nativeQLambda = bivectorMatrix q
TYPE MATCH MarkedLatticeExtension.deckRealization : {K : Type ?u.2} →
  [inst : AddCommGroup K] →
    [inst_1 : Module.Free ℤ K] →
      [inst_2 : Module.Finite ℤ K] →
        (D : FiniteAffineData K) →
          {H : Type ?u.2} → (CyclicFreeProduct D.order →* Equiv.Perm H) → Deck D →* Equiv.Perm (H × RealSpace K)
TYPE MATCH MarkedLatticeExtension.deckRealization_apply : ∀ {K : Type ?u.2} [inst : AddCommGroup K]
  [inst_1 : Module.Free ℤ K] [inst_2 : Module.Finite ℤ K] (D : FiniteAffineData K) {H : Type ?u.2}
  (rho : CyclicFreeProduct D.order →* Equiv.Perm H) (x : Deck D) (p : H × RealSpace K),
  ((deckRealization D rho) x) p = ((rho x.base) p.1, (realAction D x.base) p.2 + x.shift)
TYPE MATCH MarkedLatticeExtension.deckRealization_faithful : ∀ {K : Type ?u.2} [inst : AddCommGroup K]
  [inst_1 : Module.Free ℤ K] [inst_2 : Module.Finite ℤ K] (D : FiniteAffineData K) {H : Type ?u.2} [Nonempty H]
  (rho : CyclicFreeProduct D.order →* Equiv.Perm H),
  Function.Injective ⇑rho → Function.Injective ⇑(deckRealization D rho)
TYPE MATCH MarkedLatticeExtension.deckRealization_range : ∀ {K : Type ?u.2} [inst : AddCommGroup K]
  [inst_1 : Module.Free ℤ K] [inst_2 : Module.Finite ℤ K] (D : FiniteAffineData K) {H : Type ?u.2}
  (rho : CyclicFreeProduct D.order →* Equiv.Perm H),
  (deckRealization D rho).range =
    Subgroup.closure
      ((Set.range fun k => (deckRealization D rho) ((translation D) (Multiplicative.ofAdd k))) ∪
        Set.range fun i => (deckRealization D rho) (finiteLift D i))
TYPE MATCH MarkedLatticeExtension.fibre_only_counterexample : ∀ (D : FiniteAffineData ℤ),
  (∀ (i : Fin 2), D.linear i = 1) → (∀ (i : Fin 2), D.vector i = 0) → ∃ x, x ≠ 1 ∧ (deckRealization D 1) x = 1
TYPE MATCH MarkedLatticeExtension.deckMap : {K L : Type ?u.2} →
  [inst : AddCommGroup K] →
    [inst_1 : AddCommGroup L] →
      [inst_2 : Module.Free ℤ K] →
        [inst_3 : Module.Finite ℤ K] →
          [inst_4 : Module.Free ℤ L] →
            [inst_5 : Module.Finite ℤ L] →
              {D : FiniteAffineData K} → {D' : FiniteAffineData L} → AffineDataIso D D' → Deck D ≃* Deck D'
TYPE MATCH MarkedLatticeExtension.deckMap_coordinates : ∀ {K L : Type ?u.2} [inst : AddCommGroup K]
  [inst_1 : AddCommGroup L] [inst_2 : Module.Free ℤ K] [inst_3 : Module.Finite ℤ K] [inst_4 : Module.Free ℤ L]
  [inst_5 : Module.Finite ℤ L] {D : FiniteAffineData K} {D' : FiniteAffineData L} (f : AffineDataIso D D') (x : Deck D),
  ((deckMap f) x).shift = (realEquiv f.lattice) x.shift ∧
    (∀ (k : K),
        (deckMap f) ((translation D) (Multiplicative.ofAdd k)) =
          (translation D') (Multiplicative.ofAdd (f.lattice k))) ∧
      ∀ (i : Fin 2), (deckMap f) (finiteLift D i) = finiteLift D' i
TYPE MATCH MarkedLatticeExtension.realHomeomorph : {K L : Type ?u.2} →
  [inst : AddCommGroup K] →
    [inst_1 : AddCommGroup L] →
      [Module.Free ℤ K] →
        [Module.Finite ℤ K] → [Module.Free ℤ L] → [Module.Finite ℤ L] → K ≃+ L → RealSpace K ≃ₜ RealSpace L
TYPE MATCH MarkedLatticeExtension.orbitRelation : {J X : Type ?u.2} → [inst : Group J] → (J →* Equiv.Perm X) → Setoid X
TYPE MATCH MarkedLatticeExtension.equivariantOrbitHomeomorph : {J J' X X' : Type ?u.2} →
  [inst : Group J] →
    [inst_1 : Group J'] →
      [inst_2 : TopologicalSpace X] →
        [inst_3 : TopologicalSpace X'] →
          (rho : J →* Equiv.Perm X) →
            (rho' : J' →* Equiv.Perm X') →
              (f : J ≃* J') →
                (h : X ≃ₜ X') →
                  (∀ (g : J) (x : X), h ((rho g) x) = (rho' (f g)) (h x)) →
                    _root_.Quotient (orbitRelation rho) ≃ₜ _root_.Quotient (orbitRelation rho')
TYPE MATCH MarkedLatticeExtension.equivariantOrbitHomeomorph_mk : ∀ {J J' X X' : Type ?u.2} [inst : Group J]
  [inst_1 : Group J'] [inst_2 : TopologicalSpace X] [inst_3 : TopologicalSpace X'] (rho : J →* Equiv.Perm X)
  (rho' : J' →* Equiv.Perm X') (f : J ≃* J') (h : X ≃ₜ X')
  (comm : ∀ (g : J) (x : X), h ((rho g) x) = (rho' (f g)) (h x)) (x : X),
  (equivariantOrbitHomeomorph rho rho' f h comm) ⟦x⟧ = ⟦h x⟧
TYPE MATCH MarkedLatticeExtension.AffineDataIso.refl : {K : Type ?u.2} →
  [inst : AddCommGroup K] →
    [inst_1 : Module.Free ℤ K] → [inst_2 : Module.Finite ℤ K] → (D : FiniteAffineData K) → AffineDataIso D D
TYPE MATCH MarkedLatticeExtension.AffineDataIso.trans : {K L : Type ?u.2} →
  [inst : AddCommGroup K] →
    [inst_1 : AddCommGroup L] →
      [inst_2 : Module.Free ℤ K] →
        [inst_3 : Module.Finite ℤ K] →
          [inst_4 : Module.Free ℤ L] →
            [inst_5 : Module.Finite ℤ L] →
              {K' : Type ?u.2} →
                [inst_6 : AddCommGroup K'] →
                  [inst_7 : Module.Free ℤ K'] →
                    [inst_8 : Module.Finite ℤ K'] →
                      {D : FiniteAffineData K} →
                        {D' : FiniteAffineData L} →
                          {D'' : FiniteAffineData K'} → AffineDataIso D D' → AffineDataIso D' D'' → AffineDataIso D D''
TYPE MATCH MarkedLatticeExtension.deckMap_coherence : ∀ {K L : Type ?u.2} [inst : AddCommGroup K]
  [inst_1 : AddCommGroup L] [inst_2 : Module.Free ℤ K] [inst_3 : Module.Finite ℤ K] [inst_4 : Module.Free ℤ L]
  [inst_5 : Module.Finite ℤ L] {K' : Type ?u.2} [inst_6 : AddCommGroup K'] [inst_7 : Module.Free ℤ K']
  [inst_8 : Module.Finite ℤ K'] {D : FiniteAffineData K} {D' : FiniteAffineData L} {D'' : FiniteAffineData K'}
  (f : AffineDataIso D D') (g : AffineDataIso D' D''),
  deckMap (f.trans g) = (deckMap f).trans (deckMap g) ∧ deckMap (AffineDataIso.refl D) = MulEquiv.refl (Deck D)
TYPE MATCH MarkedLatticeExtension.realHomeomorph_apply : ∀ {K L : Type ?u.2} [inst : AddCommGroup K]
  [inst_1 : AddCommGroup L] [inst_2 : Module.Free ℤ K] [inst_3 : Module.Finite ℤ K] [inst_4 : Module.Free ℤ L]
  [inst_5 : Module.Finite ℤ L] (f : K ≃+ L) (x : RealSpace K), (realHomeomorph f) x = (realEquiv f) x
TYPE MATCH MarkedLatticeExtension.deckMap_product_equivariant : ∀ {K L : Type ?u.2} [inst : AddCommGroup K]
  [inst_1 : AddCommGroup L] [inst_2 : Module.Free ℤ K] [inst_3 : Module.Finite ℤ K] [inst_4 : Module.Free ℤ L]
  [inst_5 : Module.Finite ℤ L] {D : FiniteAffineData K} {D' : FiniteAffineData L} (f : AffineDataIso D D')
  {H : Type ?u.2} (rho : CyclicFreeProduct D.order →* Equiv.Perm H) (rho' : CyclicFreeProduct D'.order →* Equiv.Perm H),
  (∀ (x : Deck D), rho' ((deckMap f) x).base = rho x.base) →
    ∀ (x : Deck D) (p : H × RealSpace K),
      Prod.map id (⇑(realEquiv f.lattice)) (((deckRealization D rho) x) p) =
        ((deckRealization D' rho') ((deckMap f) x)) (Prod.map id (⇑(realEquiv f.lattice)) p)
TYPE MATCH MarkedLatticeExtension.orbitRelation_rel : ∀ {J X : Type ?u.2} [inst : Group J] (rho : J →* Equiv.Perm X)
  (x y : X), (orbitRelation rho) x y ↔ ∃ g, (rho g) x = y
TYPE MATCH MarkedLatticeExtension.deckMap_base : ∀ {K L : Type ?u.2} [inst : AddCommGroup K] [inst_1 : AddCommGroup L]
  [inst_2 : Module.Free ℤ K] [inst_3 : Module.Finite ℤ K] [inst_4 : Module.Free ℤ L] [inst_5 : Module.Finite ℤ L]
  {D : FiniteAffineData K} {D' : FiniteAffineData L} (f : AffineDataIso D D') (x : Deck D),
  ((deckMap f) x).base ≍ x.base
TYPE MATCH Center.Native.Algebra.nativeProductHomeomorph : UpperHalfPlane × RealSpace Λ ≃ₜ Total 4
TYPE MATCH Center.Native.Algebra.nativeOrbitHomeomorph : _root_.Quotient
    (orbitRelation (deckRealization nativeAffineData nativeBasePerm)) ≃ₜ
  OpenCenter
TYPE MATCH Center.Native.Algebra.nativeOrbitHomeomorph_mk : ∀ (h : UpperHalfPlane) (x : RealSpace Λ),
  nativeOrbitHomeomorph ⟦(h, x)⟧ = openCenterMk (h, nativeRealEquiv x)
TYPE MATCH Center.Native.Algebra.nativeSplitAffineData : (s : Λ) → γ s = 1 → FiniteAffineData (↥γ.ker × ℤ)
TYPE MATCH Center.Native.Algebra.nativeSplitAffineIso : (s : Λ) →
  (hs : γ s = 1) → AffineDataIso (nativeSplitAffineData s hs) nativeAffineData
TYPE MATCH Center.Native.Algebra.nativeSplitOrbitHomeomorph : (s : Λ) →
  (hs : γ s = 1) →
    _root_.Quotient (orbitRelation (deckRealization (nativeSplitAffineData s hs) nativeBasePerm)) ≃ₜ OpenCenter
TYPE MATCH Center.Native.Algebra.nativeSplitOrbitHomeomorph_mk : ∀ (s : Λ) (hs : γ s = 1) (h : UpperHalfPlane)
  (x : RealSpace (↥γ.ker × ℤ)),
  (nativeSplitOrbitHomeomorph s hs) ⟦(h, x)⟧ =
    openCenterMk (h, nativeRealEquiv ((realEquiv (nativeReconstruction s hs).totalEquiv) x))
TYPE MATCH Center.Native.Algebra.native_split_gauge_quotient : ∀ (s : Λ) (hs : γ s = 1) (t : ↥γ.ker)
  (hs' : γ (s + ↑t) = 1) (h : UpperHalfPlane) (x : RealSpace (↥γ.ker × ℤ)),
  (nativeSplitOrbitHomeomorph (s + ↑t) hs') ⟦(h, (realEquiv (gaugeMap t)) x)⟧ =
    (nativeSplitOrbitHomeomorph s hs) ⟦(h, x)⟧
TYPE MATCH Center.Native.Algebra.nativeBasePerm : CyclicFreeProduct nativeAffineData.order →* Equiv.Perm UpperHalfPlane
TYPE MATCH Center.Native.Algebra.nativeBasePerm_apply : ∀ (g : CyclicFreeProduct nativeAffineData.order)
  (h : UpperHalfPlane), (nativeBasePerm g) h = (baseAction ((binaryCyclicEquiv 3 4) g)) h
TYPE MATCH Center.Native.Algebra.nativeDeckEquiv : Deck nativeAffineData ≃* ↥DeckGroup
TYPE MATCH Center.Native.Algebra.nativeDeckProjection : ↥DeckGroup →* Γ
TYPE MATCH Center.Native.Algebra.native_deck_comparisons : (∀ (x : Deck nativeAffineData) (h : UpperHalfPlane)
    (y : RealSpace Λ),
    ↑(nativeDeckEquiv x) (h, nativeRealEquiv y) =
      ((baseAction ((binaryCyclicEquiv 3 4) x.base)) h,
        nativeRealEquiv ((realAction nativeAffineData x.base) y + x.shift))) ∧
  (∀ (k : Λ), nativeDeckEquiv ((translation nativeAffineData) (Multiplicative.ofAdd k)) = dTrans k) ∧
    nativeDeckEquiv (finiteLift nativeAffineData 0) = dLift₁ ∧
      nativeDeckEquiv (finiteLift nativeAffineData 1) = dLift₂ ∧
        (∀ (x : Deck nativeAffineData), nativeDeckProjection (nativeDeckEquiv x) = (binaryCyclicEquiv 3 4) x.base) ∧
          nativeRealEquiv (affineShift nativeAffineData 0) = paperData.shift₁ ∧
            nativeRealEquiv (affineShift nativeAffineData 1) = paperData.shift₂
TYPE MATCH Center.Native.Algebra.nativeNLambda : Module.End ℤ Λ
TYPE MATCH Center.Native.Algebra.native_squareZero_facts : nativeNLambda * nativeNLambda = 0 ∧
  LinearMap.ker nativeNLambda = LinearMap.range nativeNLambda ∧
    LinearMap.range nativeNLambda = Submodule.span ℤ {ew, eδ} ∧ γ ∘ₗ nativeNLambda = 0
TYPE MATCH Center.Native.Algebra.nativeSquareZeroEquiv : (Λ ⧸ LinearMap.range nativeNLambda) ≃ₗ[ℤ]
  ↥(LinearMap.range nativeNLambda)
TYPE MATCH Center.Native.Algebra.nativeQuotientCoordinates : (Λ ⧸ LinearMap.range nativeNLambda) ≃ₗ[ℤ] Fin 2 → ℤ
TYPE MATCH Center.Native.Algebra.nativeImageCoordinates : ↥(LinearMap.range nativeNLambda) ≃ₗ[ℤ] Fin 2 → ℤ
TYPE MATCH Center.Native.Algebra.native_squareZero_coordinates : (∀ (x : Λ),
    nativeQuotientCoordinates ((LinearMap.range nativeNLambda).mkQ x) = ![x 0, x 1]) ∧
  (∀ (x : ↥(LinearMap.range nativeNLambda)), nativeImageCoordinates x = ![↑x 2, ↑x 3]) ∧
    (∀ (x : Λ), ↑(nativeSquareZeroEquiv ((LinearMap.range nativeNLambda).mkQ x)) = nativeNLambda x) ∧
      ∀ (x : Λ ⧸ LinearMap.range nativeNLambda),
        nativeImageCoordinates (nativeSquareZeroEquiv x) = B₀.mulVec (nativeQuotientCoordinates x)
TYPE MATCH Center.Native.Algebra.nativeSquareZeroCharacter : Λ ⧸ LinearMap.range nativeNLambda →ₗ[ℤ] ℤ
TYPE MATCH Center.Native.Algebra.native_squareZero_character_exact : Function.Surjective ⇑nativeSquareZeroCharacter ∧
  nativeSquareZeroCharacter.ker = Submodule.map (LinearMap.range nativeNLambda).mkQ γ.ker ∧
    ∀ (x : Λ), nativeSquareZeroCharacter ((LinearMap.range nativeNLambda).mkQ x) = γ x
TYPE MATCH Center.Native.Algebra.MappingTorusTranslations.integerLattice : Submodule ℤ (Fin 4 → ℝ)
TYPE MATCH Center.Native.Algebra.MappingTorusTranslations.mem_integerLattice : ∀ (x : Fin 4 → ℝ),
  x ∈ integerLattice ↔ ∃ z, ∀ (i : Fin 4), x i = ↑(z i)
TYPE MATCH Center.Native.Algebra.MappingTorusTranslations.realMonodromy : (Fin 4 → ℝ) ≃L[ℝ] Fin 4 → ℝ
TYPE MATCH Center.Native.Algebra.MappingTorusTranslations.realMonodromy_apply : ∀ (x : Fin 4 → ℝ),
  realMonodromy x = M₀ℝ.mulVec x
TYPE MATCH Center.Native.Algebra.MappingTorusTranslations.integralMonodromy : ↥integerLattice ≃ₗ[ℤ] ↥integerLattice
TYPE MATCH Center.Native.Algebra.MappingTorusTranslations.integralMonodromy_apply : ∀ (x : ↥integerLattice),
  ↑(integralMonodromy x) = realMonodromy ↑x
TYPE MATCH Center.Native.Algebra.MappingTorusTranslations.nativeData : Data (Fin 4 → ℝ)
TYPE MATCH Center.Native.Algebra.MappingTorusTranslations.nativeDiscrete : DiscreteTopology ↥integerLattice
TYPE MATCH Center.Native.Algebra.MappingTorusTranslations.nativeFull : IsZLattice ℝ integerLattice
TYPE MATCH Center.Native.Algebra.MappingTorusTranslations.latticeCoordinates : (Fin 4 → ℤ) ≃ₗ[ℤ] ↥integerLattice
TYPE MATCH Center.Native.Algebra.MappingTorusTranslations.latticeCoordinates_apply : ∀ (z : Fin 4 → ℤ) (i : Fin 4),
  ↑(latticeCoordinates z) i = ↑(z i)
TYPE MATCH Center.Native.Algebra.MappingTorusTranslations.image_coordinates : ∀ (x : ↥integerLattice),
  x ∈ nativeData.image ↔ ↑x 0 = 0 ∧ ↑x 1 = 0
TYPE MATCH Center.Native.Algebra.MappingTorusTranslations.coinvariantCoordinates : nativeData.Coinvariants ≃+ ℤ × ℤ
TYPE MATCH Center.Native.Algebra.MappingTorusTranslations.coinvariantCoordinates_mk : ∀ (z : Fin 4 → ℤ),
  coinvariantCoordinates (nativeData.image.mkQ (latticeCoordinates z)) = (z 0, z 1)
TYPE MATCH Center.Native.Algebra.MappingTorusTranslations.nativeTranslation : ↥nativeData.Section →
  MappingTorus ≃ₜ MappingTorus
TYPE MATCH Center.Native.Algebra.MappingTorusTranslations.native_classification : ∀ (f g : ↥nativeData.Section),
  coinvariantCoordinates (nativeData.defect f) = coinvariantCoordinates (nativeData.defect g) ↔
    nativeData.Isotopic (g - f) 0
TYPE MATCH Center.Native.Algebra.MappingTorusTranslations.native_smooth_classification : ∀ (f g : ↥nativeData.Section),
  ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 4 → ℝ) ∞ ⇑↑f →
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 4 → ℝ) ∞ ⇑↑g →
      (coinvariantCoordinates (nativeData.defect f) = coinvariantCoordinates (nativeData.defect g) ↔
        nativeData.SmoothIsotopic (g - f) 0)
TYPE MATCH Center.Native.Algebra.MappingTorusTranslations.nativeTotalChartedSpace : ChartedSpace ((Fin 4 → ℝ) × ℝ)
  (nativeData.Total paperData.cuspShift)
TYPE MATCH Center.Native.Algebra.MappingTorusTranslations.nativeChartedSpace : ChartedSpace ((Fin 4 → ℝ) × ℝ)
  MappingTorus
TYPE MATCH Center.Native.Algebra.MappingTorusTranslations.native_chart_compatibility : (IsLocalDiffeomorph
    𝓘(ℝ, (Fin 4 → ℝ) × ℝ) 𝓘(ℝ, (Fin 4 → ℝ) × ℝ) ∞ fun p => Quotient.mk'' (toTorus p.1, p.2)) ∧
  ContMDiff 𝓘(ℝ, (Fin 4 → ℝ) × ℝ) 𝓘(ℝ, (Fin 4 → ℝ) × ℝ) ∞ ⇑nativeHomeomorph ∧
    ContMDiff 𝓘(ℝ, (Fin 4 → ℝ) × ℝ) 𝓘(ℝ, (Fin 4 → ℝ) × ℝ) ∞ ⇑nativeHomeomorph.symm
TYPE MATCH Center.Native.Algebra.MappingTorusTranslations.nativeTranslation_smooth : ∀ (f : ↥nativeData.Section),
  ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 4 → ℝ) ∞ ⇑↑f →
    ContMDiff 𝓘(ℝ, (Fin 4 → ℝ) × ℝ) 𝓘(ℝ, (Fin 4 → ℝ) × ℝ) ∞ ⇑(nativeTranslation f) ∧
      ContMDiff 𝓘(ℝ, (Fin 4 → ℝ) × ℝ) 𝓘(ℝ, (Fin 4 → ℝ) × ℝ) ∞ ⇑(nativeTranslation f).symm
TYPE MATCH Center.Native.Algebra.MappingTorusTranslations.fibreCoordinates : nativeData.Fibre ≃ₜ+ Torus 4
TYPE MATCH Center.Native.Algebra.MappingTorusTranslations.fibreCoordinates_mk : ∀ (x : Fin 4 → ℝ),
  fibreCoordinates (integerLattice.mkQ x) = toTorus x
TYPE MATCH Center.Native.Algebra.MappingTorusTranslations.nativeHomeomorph : nativeData.Total paperData.cuspShift ≃ₜ
  MappingTorus
TYPE MATCH Center.Native.Algebra.MappingTorusTranslations.nativeHomeomorph_mk : ∀ (x : nativeData.Fibre) (s : ℝ),
  nativeHomeomorph (nativeData.point paperData.cuspShift x s) = Quotient.mk'' (fibreCoordinates x, s)
TYPE MATCH Center.Native.Algebra.MappingTorusTranslations.shearSection : ℤ → ↥nativeData.Section
TYPE MATCH Center.Native.Algebra.MappingTorusTranslations.shearSection_apply : ∀ (l : ℤ) (s : ℝ),
  ↑(shearSection l) s = integerLattice.mkQ (shearVector l s)
TYPE MATCH Center.Native.Algebra.MappingTorusTranslations.shear_polynomial : ∀ (l : ℤ) (s : ℝ),
  shearVector l s = polynomial realMonodromy (fun i => ↑((l • eγ) i)) s
TYPE MATCH Center.Native.Algebra.MappingTorusTranslations.native_shear_agreement : ∀ (l : ℤ)
  (z : nativeData.Total paperData.cuspShift),
  nativeHomeomorph ((nativeData.translation paperData.cuspShift (shearSection l)) z) =
    (cuspShearHomeo l) (nativeHomeomorph z)
TYPE MATCH Center.Native.Algebra.MappingTorusTranslations.shear_full_class : ∀ (l : ℤ),
  coinvariantCoordinates (nativeData.defect (shearSection l)) = (l, 0)
TYPE MATCH EquivariantTranslation.Data.Fibre : {E : Type ?u.4} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → {G : Type ?u.3} → [inst_2 : Group G] → Data E G → Type ?u.4
TYPE MATCH EquivariantTranslation.Data.fibreAction : {E : Type ?u.4} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → {G : Type ?u.3} → [inst_2 : Group G] → (D : Data E G) → G → D.Fibre ≃ₜ+ D.Fibre
TYPE MATCH EquivariantTranslation.Data.fibreAction_mk : ∀ {E : Type ?u.4} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {G : Type ?u.3} [inst_2 : Group G] (D : Data E G) (g : G) (x : E),
  (D.fibreAction g) (D.lattice.mkQ x) = D.lattice.mkQ ((D.realAction g) x)
TYPE MATCH EquivariantTranslation.Data.cocycles : {E : Type ?u.4} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → {G : Type ?u.3} → [inst_2 : Group G] → (D : Data E G) → AddSubgroup (G → ↥D.lattice)
TYPE MATCH EquivariantTranslation.Data.coboundary : {E : Type ?u.4} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → {G : Type ?u.3} → [inst_2 : Group G] → (D : Data E G) → ↥D.lattice →+ ↥D.cocycles
TYPE MATCH EquivariantTranslation.Data.coboundary_apply : ∀ {E : Type ?u.4} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {G : Type ?u.3} [inst_2 : Group G] (D : Data E G) (l : ↥D.lattice) (g : G),
  ↑(D.coboundary l) g = l - (D.integralAction g) l
TYPE MATCH EquivariantTranslation.Data.H1 : {E : Type ?u.4} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → {G : Type ?u.3} → [inst_2 : Group G] → Data E G → Type (max ?u.4 ?u.3)
TYPE MATCH EquivariantTranslation.Data.sections : {E : Type ?u.6} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {G : Type ?u.5} →
        [inst_2 : Group G] →
          (D : Data E G) → (U : Type ?u.4) → [inst_3 : TopologicalSpace U] → [MulAction G U] → AddSubgroup C(U, D.Fibre)
TYPE MATCH EquivariantTranslation.Data.lift_cocycle : ∀ {E : Type ?u.6} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {G : Type ?u.5} [inst_2 : Group G] {U : Type ?u.4} [inst_3 : TopologicalSpace U]
  [inst_4 : MulAction G U] (D : Data E G) [DiscreteTopology ↥D.lattice] [ContinuousConstSMul G U] [ConnectedSpace U]
  (f : ↥(D.sections U)) (b : C(U, E)),
  (∀ (x : U), D.lattice.mkQ (b x) = ↑f x) → ∃ d, ∀ (g : G) (x : U), b (g • x) - (D.realAction g) (b x) = ↑(↑d g)
TYPE MATCH EquivariantTranslation.Data.defectHom : {E : Type ?u.6} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {G : Type ?u.5} →
        [inst_2 : Group G] →
          {U : Type ?u.4} →
            [inst_3 : TopologicalSpace U] →
              [inst_4 : MulAction G U] →
                (D : Data E G) →
                  [DiscreteTopology ↥D.lattice] →
                    [ContinuousConstSMul G U] →
                      [SimplyConnectedSpace U] → [LocallyPathConnectedSpace U] → ↥(D.sections U) →+ D.H1
TYPE MATCH EquivariantTranslation.Data.defectHom_lift : ∀ {E : Type ?u.6} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {G : Type ?u.5} [inst_2 : Group G] {U : Type ?u.4} [inst_3 : TopologicalSpace U]
  [inst_4 : MulAction G U] (D : Data E G) [inst_5 : DiscreteTopology ↥D.lattice] [inst_6 : ContinuousConstSMul G U]
  [inst_7 : SimplyConnectedSpace U] [inst_8 : LocallyPathConnectedSpace U] (f : ↥(D.sections U)) (b : C(U, E)),
  (∀ (x : U), D.lattice.mkQ (b x) = ↑f x) →
    ∀ (d : ↥D.cocycles), (∀ (g : G) (x : U), b (g • x) - (D.realAction g) (b x) = ↑(↑d g)) → D.defectHom f = ↑d
TYPE MATCH EquivariantTranslation.Data.Homotopic : {E : Type ?u.6} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {G : Type ?u.5} →
        [inst_2 : Group G] →
          {U : Type ?u.4} →
            [inst_3 : TopologicalSpace U] →
              [inst_4 : MulAction G U] → (D : Data E G) → ↥(D.sections U) → ↥(D.sections U) → Prop
TYPE MATCH EquivariantTranslation.Data.homotopy_invariance : ∀ {E : Type ?u.6} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {G : Type ?u.5} [inst_2 : Group G] {U : Type ?u.4} [inst_3 : TopologicalSpace U]
  [inst_4 : MulAction G U] (D : Data E G) [inst_5 : DiscreteTopology ↥D.lattice] [inst_6 : ContinuousConstSMul G U]
  [inst_7 : SimplyConnectedSpace U] [inst_8 : LocallyPathConnectedSpace U] (f g : ↥(D.sections U)),
  D.Homotopic f g → D.defectHom f = D.defectHom g
TYPE MATCH EquivariantTranslation.Data.lift_change : ∀ {E : Type ?u.6} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {G : Type ?u.5} [inst_2 : Group G] {U : Type ?u.4} [TopologicalSpace U]
  [inst_4 : MulAction G U] (D : Data E G) (b : U → E) (l : ↥D.lattice) (g : G) (x : U),
  b (g • x) + ↑l - (D.realAction g) (b x + ↑l) = b (g • x) - (D.realAction g) (b x) + ↑(↑(D.coboundary l) g)
TYPE MATCH EquivariantTranslation.Data.cocycles_carrier : ∀ {E : Type ?u.4} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {G : Type ?u.3} [inst_2 : Group G] (D : Data E G),
  ↑D.cocycles = {d | ∀ (g h : G), d (g * h) = d g + (D.integralAction g) (d h)}
TYPE MATCH EquivariantTranslation.Data.sections_carrier : ∀ {E : Type ?u.6} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {G : Type ?u.5} [inst_2 : Group G] {U : Type ?u.4} [inst_3 : TopologicalSpace U]
  [inst_4 : MulAction G U] (D : Data E G),
  ↑(D.sections U) = {f | ∀ (g : G) (x : U), f (g • x) = (D.fibreAction g) (f x)}
TYPE MATCH EquivariantTranslation.Data.realize : ∀ {E : Type ?u.6} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {G : Type ?u.5} [inst_2 : Group G] {U : Type ?u.4} [inst_3 : TopologicalSpace U]
  [inst_4 : MulAction G U] (D : Data E G) [inst_5 : DiscreteTopology ↥D.lattice] [inst_6 : SimplyConnectedSpace U]
  [inst_7 : LocallyPathConnectedSpace U] [inst_8 : ContinuousConstSMul G U] [T2Space (MulAction.orbitRel.Quotient G U)]
  [ParacompactSpace (MulAction.orbitRel.Quotient G U)],
  EquivariantAffine.PreciseSlices G U → ∀ (d : ↥D.cocycles), ∃ f, D.defectHom f = ↑d
TYPE MATCH EquivariantTranslation.Data.homotopic_iff : ∀ {E : Type ?u.6} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {G : Type ?u.5} [inst_2 : Group G] {U : Type ?u.4} [inst_3 : TopologicalSpace U]
  [inst_4 : MulAction G U] (D : Data E G) [inst_5 : DiscreteTopology ↥D.lattice] [inst_6 : ContinuousConstSMul G U]
  [inst_7 : SimplyConnectedSpace U] [inst_8 : LocallyPathConnectedSpace U] (f g : ↥(D.sections U)),
  D.Homotopic f g ↔ D.defectHom f = D.defectHom g
TYPE MATCH EquivariantTranslation.Data.classification : {E : Type ?u.6} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {G : Type ?u.5} →
        [inst_2 : Group G] →
          {U : Type ?u.4} →
            [inst_3 : TopologicalSpace U] →
              [inst_4 : MulAction G U] →
                (D : Data E G) →
                  [inst_5 : DiscreteTopology ↥D.lattice] →
                    [inst_6 : SimplyConnectedSpace U] →
                      [inst_7 : LocallyPathConnectedSpace U] →
                        [inst_8 : ContinuousConstSMul G U] →
                          [T2Space (MulAction.orbitRel.Quotient G U)] →
                            [ParacompactSpace (MulAction.orbitRel.Quotient G U)] →
                              EquivariantAffine.PreciseSlices G U → ↥(D.sections U) ⧸ D.defectHom.ker ≃+ D.H1
TYPE MATCH EquivariantTranslation.Data.classification_mk : ∀ {E : Type ?u.6} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {G : Type ?u.5} [inst_2 : Group G] {U : Type ?u.4} [inst_3 : TopologicalSpace U]
  [inst_4 : MulAction G U] (D : Data E G) [inst_5 : DiscreteTopology ↥D.lattice] [inst_6 : SimplyConnectedSpace U]
  [inst_7 : LocallyPathConnectedSpace U] [inst_8 : ContinuousConstSMul G U]
  [inst_9 : T2Space (MulAction.orbitRel.Quotient G U)] [inst_10 : ParacompactSpace (MulAction.orbitRel.Quotient G U)]
  (hs : EquivariantAffine.PreciseSlices G U) (f : ↥(D.sections U)), (D.classification hs) ↑f = D.defectHom f
TYPE MATCH EquivariantTranslation.Data.SmoothHomotopic : {E : Type ?u.10} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {G : Type ?u.9} →
        [inst_2 : Group G] →
          {U : Type ?u.8} →
            [inst_3 : TopologicalSpace U] →
              [inst_4 : MulAction G U] →
                (D : Data E G) →
                  [DiscreteTopology ↥D.lattice] →
                    {F : Type ?u.7} →
                      [inst_6 : NormedAddCommGroup F] →
                        [inst_7 : NormedSpace ℝ F] →
                          {H : Type ?u.6} →
                            [inst_8 : TopologicalSpace H] →
                              [ChartedSpace H U] → ModelWithCorners ℝ F H → ↥(D.sections U) → ↥(D.sections U) → Prop
TYPE MATCH EquivariantTranslation.Data.smooth_homotopic_iff : ∀ {E : Type ?u.10} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {G : Type ?u.9} [inst_2 : Group G] {U : Type ?u.8} [inst_3 : TopologicalSpace U]
  [inst_4 : MulAction G U] (D : Data E G) [inst_5 : DiscreteTopology ↥D.lattice] [inst_6 : ContinuousConstSMul G U]
  [inst_7 : SimplyConnectedSpace U] [inst_8 : LocallyPathConnectedSpace U] {F : Type ?u.7}
  [inst_9 : NormedAddCommGroup F] [inst_10 : NormedSpace ℝ F] {H : Type ?u.6} [inst_11 : TopologicalSpace H]
  [inst_12 : ChartedSpace H U] (I : ModelWithCorners ℝ F H) (f g : ↥(D.sections U)),
  ContMDiff I 𝓘(ℝ, E) ∞ ⇑↑f → ContMDiff I 𝓘(ℝ, E) ∞ ⇑↑g → (D.SmoothHomotopic I f g ↔ D.defectHom f = D.defectHom g)
TYPE MATCH EquivariantTranslation.Data.realize_smooth : ∀ {E : Type ?u.10} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {G : Type ?u.9} [inst_2 : Group G] {U : Type ?u.8} [inst_3 : TopologicalSpace U]
  [inst_4 : MulAction G U] (D : Data E G) [inst_5 : DiscreteTopology ↥D.lattice] [inst_6 : SimplyConnectedSpace U]
  [inst_7 : LocallyPathConnectedSpace U] {F : Type ?u.7} [inst_8 : NormedAddCommGroup F] [inst_9 : NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {H : Type ?u.6} [inst_11 : TopologicalSpace H] [inst_12 : ChartedSpace H U]
  (I : ModelWithCorners ℝ F H) [IsManifold I ∞ U] [T2Space U] [SecondCountableTopology U] [inst_16 : TopologicalSpace G]
  [DiscreteTopology G] [inst_18 : ContinuousSMul G U] [ProperSMul G U] [T2Space (MulAction.orbitRel.Quotient G U)]
  [ParacompactSpace (MulAction.orbitRel.Quotient G U)],
  (∀ (a : G), ContMDiff I I ∞ fun x => a • x) → ∀ (d : ↥D.cocycles), ∃ f, ContMDiff I 𝓘(ℝ, E) ∞ ⇑↑f ∧ D.defectHom f = ↑d
TYPE MATCH EquivariantTranslation.Data.peripheralData : {E : Type ?u.4} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] → {G : Type ?u.3} → [inst_2 : Group G] → Data E G → G → MappingTorus.LatticeModel.Data E
TYPE MATCH EquivariantTranslation.Data.restriction : {E : Type ?u.6} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : NormedSpace ℝ E] →
      {G : Type ?u.5} →
        [inst_2 : Group G] →
          {U : Type ?u.4} →
            [inst_3 : TopologicalSpace U] →
              [inst_4 : MulAction G U] →
                (D : Data E G) →
                  (g : G) →
                    (η : C(ℝ, U)) → (∀ (s : ℝ), η (s + 1) = g • η s) → ↥(D.sections U) → ↥(D.peripheralData g).Section
TYPE MATCH EquivariantTranslation.Data.restriction_apply : ∀ {E : Type ?u.6} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {G : Type ?u.5} [inst_2 : Group G] {U : Type ?u.4} [inst_3 : TopologicalSpace U]
  [inst_4 : MulAction G U] (D : Data E G) (g : G) (η : C(ℝ, U)) (hη : ∀ (s : ℝ), η (s + 1) = g • η s)
  (f : ↥(D.sections U)) (s : ℝ), ↑(D.restriction g η hη f) s = ↑f (η s)
TYPE MATCH EquivariantTranslation.Data.restriction_defect : ∀ {E : Type ?u.6} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {G : Type ?u.5} [inst_2 : Group G] {U : Type ?u.4} [inst_3 : TopologicalSpace U]
  [inst_4 : MulAction G U] (D : Data E G) [inst_5 : DiscreteTopology ↥D.lattice] (g : G) (η : C(ℝ, U))
  (hη : ∀ (s : ℝ), η (s + 1) = g • η s) (f : ↥(D.sections U)) (b : C(U, E)),
  (∀ (x : U), D.lattice.mkQ (b x) = ↑f x) →
    ∀ (d : ↥D.cocycles),
      (∀ (a : G) (x : U), b (a • x) - (D.realAction a) (b x) = ↑(↑d a)) →
        (D.peripheralData g).defect (D.restriction g η hη f) = (D.peripheralData g).image.mkQ (↑d g) ∧
          ∀ (s : ℝ), b (η (s + 1)) - (D.realAction g) (b (η s)) = ↑(↑d g)
TYPE MATCH EquivariantTranslation.Data.restriction_homotopy : ∀ {E : Type ?u.6} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {G : Type ?u.5} [inst_2 : Group G] {U : Type ?u.4} [inst_3 : TopologicalSpace U]
  [inst_4 : MulAction G U] (D : Data E G) (g : G) (η : C(ℝ, U)) (hη : ∀ (s : ℝ), η (s + 1) = g • η s)
  (f₀ f₁ : ↥(D.sections U)),
  D.Homotopic f₀ f₁ → (D.peripheralData g).Isotopic (D.restriction g η hη f₀) (D.restriction g η hη f₁)
TYPE MATCH EquivariantTranslation.Data.finite_order_norm : ∀ {E : Type ?u.4} [inst : NormedAddCommGroup E]
  [inst_1 : NormedSpace ℝ E] {G : Type ?u.3} [inst_2 : Group G] (D : Data E G) (d : ↥D.cocycles) (g : G) (m : ℕ),
  g ^ m = 1 → ∑ j ∈ Finset.range m, (D.integralAction (g ^ j)) (↑d g) = 0
TYPE MATCH EquivariantTranslation.quotientTranslation : {G : Type ?u.5} →
  [inst : Group G] →
    {U : Type ?u.6} →
      {T : Type ?u.4} →
        [inst_1 : TopologicalSpace U] →
          [inst_2 : TopologicalSpace T] →
            [inst_3 : AddCommGroup T] →
              [IsTopologicalAddGroup T] →
                [inst_5 : MulAction G U] →
                  [inst_6 : MulAction G (U × T)] →
                    (R : G → T ≃ₜ+ T) →
                      (a : G → U → T) →
                        (∀ (g : G) (u : U) (x : T), g • (u, x) = (g • u, (R g) x + a g u)) →
                          (f : C(U, T)) →
                            (∀ (g : G) (u : U), f (g • u) = (R g) (f u)) →
                              MulAction.orbitRel.Quotient G (U × T) ≃ₜ MulAction.orbitRel.Quotient G (U × T)
TYPE MATCH EquivariantTranslation.quotientTranslation_mk : ∀ {G : Type ?u.5} [inst : Group G] {U : Type ?u.6}
  {T : Type ?u.4} [inst_1 : TopologicalSpace U] [inst_2 : TopologicalSpace T] [inst_3 : AddCommGroup T]
  [inst_4 : IsTopologicalAddGroup T] [inst_5 : MulAction G U] [inst_6 : MulAction G (U × T)] (R : G → T ≃ₜ+ T)
  (a : G → U → T) (ha : ∀ (g : G) (u : U) (x : T), g • (u, x) = (g • u, (R g) x + a g u)) (f : C(U, T))
  (hf : ∀ (g : G) (u : U), f (g • u) = (R g) (f u)) (u : U) (x : T),
  (quotientTranslation R a ha f hf) (Quotient.mk'' (u, x)) = Quotient.mk'' (u, x + f u)
TYPE MATCH Glue.reparamHomeomorph : {B : Type ?u.6} →
  {O : Type ?u.5} →
    {C : Type ?u.4} →
      [inst : TopologicalSpace B] →
        [inst_1 : TopologicalSpace O] →
          [inst_2 : TopologicalSpace C] →
            (e : B → O) → (f : B → C) → (s : B ≃ₜ B) → Glue e (f ∘ ⇑s.symm) ≃ₜ Glue (e ∘ ⇑s) f
TYPE MATCH Glue.reparam_forward : ∀ {B : Type ?u.6} {O : Type ?u.5} {C : Type ?u.4} [inst : TopologicalSpace B]
  [TopologicalSpace O] [TopologicalSpace C] (e : B → O) (f : B → C) (s : B ≃ₜ B) (q : B),
  inr e (f ∘ ⇑s.symm) (f q) = inl e (f ∘ ⇑s.symm) (e (s q))
TYPE MATCH Glue.reparamHomeomorph_inl : ∀ {B : Type ?u.6} {O : Type ?u.5} {C : Type ?u.4} [inst : TopologicalSpace B]
  [inst_1 : TopologicalSpace O] [inst_2 : TopologicalSpace C] (e : B → O) (f : B → C) (s : B ≃ₜ B) (x : O),
  (reparamHomeomorph e f s) (inl e (f ∘ ⇑s.symm) x) = inl (e ∘ ⇑s) f x
TYPE MATCH Glue.reparamHomeomorph_inr : ∀ {B : Type ?u.6} {O : Type ?u.5} {C : Type ?u.4} [inst : TopologicalSpace B]
  [inst_1 : TopologicalSpace O] [inst_2 : TopologicalSpace C] (e : B → O) (f : B → C) (s : B ≃ₜ B) (x : C),
  (reparamHomeomorph e f s) (inr e (f ∘ ⇑s.symm) x) = inr (e ∘ ⇑s) f x
TYPE MATCH Center.Native.Algebra.MappingTorusTranslations.native_untwisting_polynomial : ∀ (s : ℝ),
  ToricCap.isotopy s = -polynomial realMonodromy paperData.cuspShift s
TYPE MATCH Center.Native.Algebra.MappingTorusTranslations.native_affineParam : ∀ (x : Fin 4 → ℝ) (s r : ℝ),
  ToricCap.affineParam (x, s, r) = ToricCap.param (x - polynomial realMonodromy paperData.cuspShift s, s, r)
TYPE MATCH Center.Native.Algebra.MappingTorusTranslations.forward_attachment : ∀ (D : CuspCapData) (l : ℤ)
  (q : MappingTorus × ↑Collar),
  D.capInclusion l (D.collar q) = D.inclusion l (D.cuspEnd (cuspShear l q.1, q.2)) ∧
    coinvariantCoordinates (nativeData.defect (shearSection l)) = (l, 0)

```

## Section 5 supplement (K1 N21)

The same comparison for the eleven declarations of the K1 N21 contract transcribed in ledger section 5: 11 `TYPE MATCH`, 0 mismatches; the structure `FixedActionExtension` resolves.

```text
TYPE MATCH MarkedLatticeExtension.fixedExtensionSetoid : {K : Type ?u.2} →
  [inst : AddCommGroup K] →
    [inst_1 : Module.Free ℤ K] →
      [inst_2 : Module.Finite ℤ K] →
        (m : Fin 2 → ℕ) → (R : CyclicFreeProduct m →* Aut K) → Setoid (FixedActionExtension m R)
TYPE MATCH MarkedLatticeExtension.fixedSubgroup : {K : Type ?u.2} → [inst : AddCommGroup K] → Aut K → AddSubgroup K
TYPE MATCH MarkedLatticeExtension.normToFixed : {K : Type ?u.2} →
  [inst : AddCommGroup K] → (A : Aut K) → (m : ℕ) → A ^ m = 1 → K →+ ↥(fixedSubgroup A)
TYPE MATCH MarkedLatticeExtension.extensionClassEquiv : {K : Type ?u.2} →
  [inst : AddCommGroup K] →
    [inst_1 : Module.Free ℤ K] →
      [inst_2 : Module.Finite ℤ K] →
        (m : Fin 2 → ℕ) →
          (∀ (i : Fin 2), 2 ≤ m i) →
            (R : CyclicFreeProduct m →* Aut K) →
              _root_.Quotient (fixedExtensionSetoid m R) ≃
                ((i : Fin 2) →
                  ↥(fixedSubgroup (R (cyclicGenerator m i))) ⧸ (normToFixed (R (cyclicGenerator m i)) (m i) ⋯).range)
TYPE MATCH MarkedLatticeExtension.extension_equiv_iff : ∀ {K : Type ?u.2} [inst : AddCommGroup K]
  [inst_1 : Module.Free ℤ K] [inst_2 : Module.Finite ℤ K] (m : Fin 2 → ℕ),
  (∀ (i : Fin 2), 2 ≤ m i) →
    ∀ (R : CyclicFreeProduct m →* Aut K) (E E' : FixedActionExtension m R) (r : Fin 2 → E.total)
      (r' : Fin 2 → E'.total),
      (∀ (i : Fin 2), E.extension.rightHom (r i) = cyclicGenerator m i) →
        (∀ (i : Fin 2), E'.extension.rightHom (r' i) = cyclicGenerator m i) →
          ∀ (v v' : Fin 2 → K),
            (∀ (i : Fin 2), r i ^ m i = E.extension.inl (Multiplicative.ofAdd (v i))) →
              (∀ (i : Fin 2), r' i ^ m i = E'.extension.inl (Multiplicative.ofAdd (v' i))) →
                (Nonempty (E.extension.Equiv E'.extension) ↔
                  ∀ (i : Fin 2), ∃ k, v i - v' i = (norm (R (cyclicGenerator m i)) (m i)) k)
TYPE MATCH MarkedLatticeExtension.normalized_shift_counterexample : (1, 0) ≠ (1 / 2, 1 / 2) ∧
  ¬∃ z, (1, 0) - (1 / 2, 1 / 2) = (↑z.1, ↑z.2)
TYPE MATCH MarkedLatticeExtension.normToFixed_value : ∀ {K : Type ?u.2} [inst : AddCommGroup K] (A : Aut K) (m : ℕ)
  (h : A ^ m = 1) (k : K), ↑((normToFixed A m h) k) = (norm A m) k
TYPE MATCH MarkedLatticeExtension.extension_power_invariant : ∀ {K : Type ?u.2} [inst : AddCommGroup K]
  [inst_1 : Module.Free ℤ K] [inst_2 : Module.Finite ℤ K] (m : Fin 2 → ℕ) (R : CyclicFreeProduct m →* Aut K)
  (E : FixedActionExtension m R) (r : Fin 2 → E.total),
  (∀ (i : Fin 2), E.extension.rightHom (r i) = cyclicGenerator m i) →
    ∀ (v : Fin 2 → K),
      (∀ (i : Fin 2), r i ^ m i = E.extension.inl (Multiplicative.ofAdd (v i))) →
        ∀ (i : Fin 2), (R (cyclicGenerator m i)) (v i) = v i
TYPE MATCH MarkedLatticeExtension.extensionClassEquiv_power : ∀ {K : Type ?u.2} [inst : AddCommGroup K]
  [inst_1 : Module.Free ℤ K] [inst_2 : Module.Finite ℤ K] (m : Fin 2 → ℕ) (hm : ∀ (i : Fin 2), 2 ≤ m i)
  (R : CyclicFreeProduct m →* Aut K) (E : FixedActionExtension m R) (r : Fin 2 → E.total)
  (hr : ∀ (i : Fin 2), E.extension.rightHom (r i) = cyclicGenerator m i) (v : Fin 2 → K)
  (hv : ∀ (i : Fin 2), r i ^ m i = E.extension.inl (Multiplicative.ofAdd (v i))) (i : Fin 2),
  (extensionClassEquiv m hm R) ⟦E⟧ i = ↑⟨v i, ⋯⟩
TYPE MATCH MarkedLatticeExtension.fixedSubgroup_mem : ∀ {K : Type ?u.2} [inst : AddCommGroup K] (A : Aut K) (k : K),
  k ∈ fixedSubgroup A ↔ A k = k
TYPE MATCH MarkedLatticeExtension.fixedExtensionSetoid_rel : ∀ {K : Type ?u.2} [inst : AddCommGroup K]
  [inst_1 : Module.Free ℤ K] [inst_2 : Module.Finite ℤ K] (m : Fin 2 → ℕ) (A : CyclicFreeProduct m →* Aut K)
  (E E' : FixedActionExtension m A), (fixedExtensionSetoid m A) E E' ↔ Nonempty (E.extension.Equiv E'.extension)

```
