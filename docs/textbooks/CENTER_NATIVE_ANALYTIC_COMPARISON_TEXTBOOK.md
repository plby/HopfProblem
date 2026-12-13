# Native–analytic comparison — accepted canonical ordinary mathematical proof

Model: GPT-6 (Codex). Reasoning effort: xhigh.
2026-10-20. Accepted after independent mathematical review, with all listed corrections incorporated.

Reviewed draft: CENTER_NATIVE_ANALYTIC_COMPARISON_TEXTBOOK_DRAFT.md, SHA-256
`f7d4f0db1c60315c5c7ad3193a9f016d06648f3cb3daad671e824be099ff97d9`.

Independent reviews, in chronological order:

1. CENTER_NATIVE_ANALYTIC_COMPARISON_TEXTBOOK_REVIEW_1.md, SHA-256 `741cb7eb0d86057db15b4bdb8d1a1d59b6048e4f400ee019d15dc5bea0910c0b`. Verdict: REJECT to Stage 1; nine corrections, subsequently incorporated.
2. CENTER_NATIVE_ANALYTIC_COMPARISON_TEXTBOOK_REVIEW_2.md, SHA-256 `5973af31082afba3b9a25ce17155ce23769239b90d9e78c4bc5564188e6ff890`. Verdict: REJECT to Stage 1 for completion; four corrections, including the geometric proof of E, subsequently incorporated and independently checked.
3. CENTER_NATIVE_ANALYTIC_COMPARISON_TEXTBOOK_REVIEW_3.md, SHA-256 `80f01b9f382fb592bceb1a4b105614c6027465fd63cd60d1932330552cb1c2b0`. Verdict: ACCEPT WITH LISTED CORRECTIONS; the proof of E and the resulting topological comparison are confirmed.

The first review had been overwritten at its original path. Its numbered archive is recovered verbatim from the literal authoring text in the reviewer's saved log, `~/seats/review2-comparison/codex.log`; the same recovery procedure reproduces the second review byte for byte, with its recorded hash. The second numbered archive is identical to the current unnumbered review. These archives preserve the independent reviews without changing their text.

Corrections incorporated from the accepting review:

1. P021 now assumes γ∈Hom_Z(Zⁿ,Z) and applies its real-linear extension γ_R to the fixed-point equation. The actual coordinate functional already satisfies this hypothesis.
2. P027 explicitly records the established Hausdorff toric space, covering open chart embeddings and countable holomorphic atlas, and derives local compactness, second countability, holomorphic height and density. These are the structural inputs used by P044c–P044m.
3. P044g explicitly assumes smooth p and h, finite dimension, ∂M=p⁻¹({0,1}), and product charts relatively open in Rⁿ×[0,1]. Its partition-of-unity and one-sided flow proof is retained.

The review's FREE/CHARGED distinction is also retained: the uniform properness and compact-representative arguments for arbitrary correction families satisfying the displayed bounds are reusable; their substitution for these particular caps is construction-specific. P044d and P044f make that distinction explicit without altering their proofs.

Rejected corrections: none. All 95 paragraph labels and the order of the continuous proof are preserved. The complete reviewed draft follows with only the stated hypothesis/input corrections and classification clarifications. Its historical draft metadata is superseded by this acceptance header. This acceptance fixes ordinary mathematics for the topological comparison; it does not certify a formal implementation or the stronger native smooth, oriented and fully marked paper interface. No residual E hypothesis remains.

---

# The native center and the analytic threefold: a topological comparison

Model: GPT-6 (Codex). Reasoning effort: xhigh.
Date: 2026-10-20. Second revision, incorporating all four corrections of the second independent review.

**Status.** The relative filled-cusp assertion (E) is proved in P044c–P044u by a uniform deformation of the quotient action, a controlled radial and angular height lift, and an explicit boundary isotopy. Together with the regular and finite comparisons, P045–P050 give the topological comparison Φ unconditionally from the existing construction inputs. No extra cusp hypothesis remains. This does not establish compatibility with the independently specified native smooth atlas, orientation or every marking of the stronger paper interface.

**Receipt identification (names only).** The topological target is `Center.Native.ZeroIdentification`, in `Center/Native/AnalyticRealization.lean:82–96`, for `closedCenter` and `LegacyThreefold`; its consequences are `ZeroIdentification.homeomorph` and `ZeroIdentification.analyticRealization`. It requires two open embeddings, agreement on the specified zero-shear collar, coverage and exact intersection. The paper location is “Structure and declared dependencies”, “The analytic import”, Interface 2.3(vii), in `S6-three-steps-V8.tex:345–365`. The paper additionally asks for a base-preserving, orientation-compatible diffeomorphism matching monodromies, finite twists, cusp exchange, meridians and source framing. The topological receipt does not express those additional smooth and marked conditions. The named atlas consequence supplies a complex manifold atlas with C¹ transitions, with no compatibility field for the independently specified native real smooth atlas. All arguments below are in ordinary mathematics.

The identifiers P001–P050 are retained; added paragraphs have lettered suffixes. A statement about the fixed matrices, periods, markings or specified caps is CHARGED. A theorem valid for arbitrary data satisfying explicit hypotheses is FREE; substitution of the fixed data and verification of its hypotheses are CHARGED. Mixed paragraphs identify the general theorem separately from its application. Bibliographic commentary is not classified as a theorem. Existing construction-specific inputs remain CHARGED.

## Fixed objects and the regular family

**P001 (CHARGED; existing inputs and scope).** Write H={h∈C:Im h>0}, Λ=Z⁴, E=R⁴, and T=E/Λ. Products of transformations act on the rightmost argument first. The given native base action is the discrete faithful action of Γ=C₃*C₄ generated by a₁,a₂, with a₀=(a₁a₂)⁻¹. Its elliptic stabilizers are conjugates of the two indicated finite factors; the complement H° of their fixed points is connected. The given analytic construction supplies an admissible holomorphic period point p(z)=(τ(z),μ(z),β(z)) on its copy of H, the regular family, finite fillings, a corrected toric cusp quotient, and its specified overlap maps. Their existence and the holomorphic atlas of their assembled space Z are inputs, not conclusions of this note. The regular base B is the twice-cone-punctured, once-cusp-punctured compactified base, a thrice-punctured sphere. A compact pair of pants is a truncation of B; neither H nor H° is to be called the universal cover of that pair of pants without specifying the covering map.

**P002 (CHARGED; base marking).** Set w=1+√2 and s₀=√(2w). The base conjugator is the Möbius map

    c(h)=−2w/(h+w),     c represented by s₀⁻¹ [[0,−2w],[1,w]].

Let b₁(z)=−1/(z+1) and b₂(z)=(z+w+1)/(−z−w). The established identities are c a₁=b₁⁻¹ c and c a₂=b₂⁻¹ c. Consequently c induces the established homeomorphism of the orbit bases, extending over the cusp. The automorphism of Γ involved here inverts both generators. Its action on a product is obtained by substitution, not by reversing the word: c a₀ c⁻¹=b₂b₁. The equality of the two unlabelled orbit spaces therefore does not identify a native labelled generator with the same labelled analytic generator.

**P003 (CHARGED; lattice data).** In the ordered basis e₀,e₁,e₂,e₃ of Λ put

    A₁ = [[ 1, 0, 0,0],     A₂ = [[ 1,0, 0,0],
          [ 6, 0, 1,0],           [ 0,0,−1,0],
          [−6,−1,−1,0],           [−6,1, 0,0],
          [−2, 1, 0,1]],          [ 3,0, 1,1]],

    M = [[ 1,0,0,0],       B₀ = [[0,1],[−1,0]],
         [ 0,1,0,0],
         [ 0,1,1,0],
         [−1,0,0,1]].

Thus A₁³=A₂⁴=I, M=(A₁A₂)⁻¹, and (M−I)²=0. Put ε=(1,2,−4,0), ε'=(1,3,−3,0), v₁=ε, v₂=−ε', m₁=3, m₂=4, and γ(x)=x₀. Direct multiplication gives Aᵢvᵢ=vᵢ and γAᵢ=γ, with γ(v₁)=1 and γ(v₂)=−1. These are the actual matrices on both sides before the generator inversion of P002.

**P004 (CHARGED; native action).** The native group G is generated on H×E by

    t_λ(h,x)=(h,x+λ),
    ãᵢ(h,x)=(aᵢh,Aᵢx+vᵢ/mᵢ).

Its quotient is X°. The relations are ãᵢt_λãᵢ⁻¹=t_{Aᵢλ} and ãᵢ^{mᵢ}=t_{vᵢ}. The second follows by summing the shifts, since Aᵢvᵢ=vᵢ. On T write gᵢ[x]=[Aᵢx+vᵢ/mᵢ]. Its mᵢ-th power is the identity. If 0<k<mᵢ, applying γ to gᵢ^kx−x gives kγ(vᵢ)/mᵢ modulo Z, which is nonzero; thus gᵢ has exact order mᵢ and no such power fixes any point. Quotienting first by Λ gives the affine Γ-action on H×T. Freeness and proper discontinuity of the full native action, and identification of the kernel of the base projection with Λ, are existing CHARGED inputs.

**P004a (FREE; staged quotients).** For any action by homeomorphisms of a group G on a space U and normal subgroup L, the relations defining U/G and (U/L)/(G/L) are identical on representatives: equality in the second means u′=g l u for some g∈G,l∈L, equivalently u′ lies in the G-orbit of u. Every orbit map is open, since the saturation of an open set is a union of its translates. The composite of the two open quotient maps is again an open quotient map. The representative identification therefore gives inverse continuous maps of the two quotients. Applied with L=Λ this proves the asserted staged description of X°.

**P005 (CHARGED; period coordinates).** At an admissible point p define

    P_p x=(6μx₀+τx₁+x₂, βx₀+μx₁+x₃) ∈ C².

Admissibility means τ_i=Im τ>0 and β_i−6μ_i²/τ_i<0. Put Δ=6μ_i²−τ_iβ_i>0. For (u,v)∈C² the inverse is

    x₀=(μ_i Im u−τ_i Im v)/Δ,
    x₁=(−β_i Im u+6μ_i Im v)/Δ,
    x₂=Re u−6 Re μ x₀−Re τ x₁,
    x₃=Re v−Re β x₀−Re μ x₁.

The imaginary-part equations have matrix [[6μ_i,τ_i],[β_i,μ_i]] and determinant Δ; the first two equations invert it, and the last two solve the real parts. Substitution gives both inverse identities. Thus P_p and its inverse depend continuously on p. They induce E/Λ≅C²/P_pΛ. The general facts used here are FREE: continuous inversion of nonsingular finite-dimensional real matrices follows from the adjugate/determinant formula, and a real isomorphism carrying one full lattice to another induces a homeomorphism of quotients by P008. The displayed matrix, admissibility and inverse are the CHARGED application.

**P006 (CHARGED; period covariance).** The analytic period transformations are

    p₁=((τ−1)/τ,(1−μ)/τ,β+2−6(1−μ)²/τ),
    p₂=(−1/τ,1+μ/τ,β−3−6μ²/τ),
    R₁=[[-1/τ,0],[(1−μ)/τ,1]],
    R₂=[[ 1/τ,0],[−μ/τ,1]].

Here τ≠0 by τ_i>0. Regard P_p as its 2-by-4 complex matrix. Multiplication gives

    P_{p₁} A₁ = R₁ P_p
      = [[−6μ/τ, −1, −1/τ,0],
         [β+6μ(1−μ)/τ,1,(1−μ)/τ,1]],
    P_{p₂} A₂ = R₂ P_p
      = [[6μ/τ,1,1/τ,0],
         [β−6μ²/τ,0,−μ/τ,1]].

For example the lower left entry in the first product is β+2−6(1−μ)²/τ+6(1−μ)/τ−2, which simplifies as stated. The other entries are the displayed column products. These identities, together with p(bᵢz)=pᵢ(z), give covariance for words and inverse words by multiplication and inversion of real-linear isomorphisms.

**P007 (CHARGED; exact regular analytic quotient).** On the analytic H°×C² the lattice acts by (z,u)↦(z,u+P_{p(z)}λ). The lifted base generator acts by (z,u)↦(bᵢz,Rᵢ(p(z))u). By P006, the map

    F_P(z,x)=(z,P_{p(z)}x)

is a homeomorphism from H°×E onto H°×C² which conjugates translations and the LINEAR transformations (z,x)↦(bᵢz,Aᵢx) to these analytic transformations. The inverse is P005 fibre by fibre. Accordingly the regular analytic quotient is canonically

    Z_reg ≅ (H°×T)/Γ_linear.

The same assertion holds after restricting to the inverse image of any chosen pair of pants. This proves the claimed period-family quotient description with the correct linear action. It does not replace Γ_linear by the native affine action.

**P007a (CHARGED; where the finite twists occur).** The old regular action just described is linear: its canonical lifts have no fractional translation. The old order-three and order-four fillings instead use the affine actions with twists v₁=ε and v₂=−ε′, divided by their orders. Their punctured attachments use the logarithmic translations of P022. Hence the fractional twists are present in the construction, but in the fillings and the winding of their attaching maps, not in the regular generators. For an arbitrary regular lift above bᵢ⁻¹, in real period coordinates,

    Uᵢ,λ(z,y)=(bᵢ⁻¹z,Aᵢ⁻¹y+λ),       λ∈Λ,
    Uᵢ,λ^{mᵢ}=t_{Nᵢλ},   Nᵢ=Σ_{k=0}^{mᵢ−1} Aᵢ^{−k}.

Only λ=0 is asserted to have trivial power. For instance λ=e₃ gives translation by mᵢe₃. P013 uses the norm sum for every λ; it does not assume that every old lift has finite order.

**P008 (FREE; quotient comparison).** Suppose q_U:U→U/∼ and q_V:V→V/≈ have quotient topologies and f:U→V is a homeomorphism such that u∼u' iff f(u)≈f(u'). Then [u]↦[f(u)] is a homeomorphism. Both formulas are well-defined because f and f⁻¹ preserve the relations; their composites are identities. Continuity follows from the defining property of the quotient topology applied to q_V f and q_U f⁻¹. In particular no properness or smoothness theorem is needed for an already established conjugacy.

**P009 (CHARGED; inversion of the linear marking).** The integer matrix

    K=[[-1, 0, 0,0],
       [−6, 0,−1,0],
       [ 6,−1, 0,0],
       [ 0, 1, 1,1]]

has determinant 1 and satisfies K A₁=A₁⁻¹ K and K A₂=A₂⁻¹ K. These statements follow by the four-by-four products; an explicit inverse sends y to

    (−y₀, −6y₀−y₂, 6y₀−y₁, y₃+y₁+y₂).

It also satisfies Kε=−ε−2e₃ and Kε'=−ε'. Thus a lattice change is available for the generator inversion. Equality of the original Aᵢ alone is not the requisite intertwining identity. Notice γK=−γ; one must not describe this particular change as preserving the labelled character γ.

**P010 (CHARGED; check of the intertwiner).** For x=(x₀,x₁,x₂,x₃), Kx=(−x₀,−6x₀−x₂,6x₀−x₁,x₁+x₂+x₃). Substituting A₁x into this expression gives

    (−x₀,x₁+x₂,−x₂,−2x₀+x₃),

which is A₁²Kx. Substituting A₂x gives

    (−x₀,−x₁,6x₀+x₂,−3x₀+x₁+x₃),

which is A₂³Kx. The inverse formula in P009 proves unimodularity, and expanding along the last column gives determinant (−1) times the determinant of [[0,−1],[−1,0]], hence 1.

**P011 (CHARGED; common invariant covector).** The only common invariant row vectors of A₁ and A₂ over R are multiples of γ. Indeed for a row (a,b,c,d), invariance under A₁ gives b=2c and d=3c; invariance under A₂ gives b=c and d=2c. Hence b=c=d=0. If S∈GL(4,Z) intertwines Aᵢ with Aᵢ⁻¹, then γS is a common invariant primitive integral covector, so γS=γ or −γ. Primitivity follows because multiplication by S is an automorphism of the integral dual lattice.

**P012 (FREE; preservation of finite powers).** If f is a bijection and f u=v f, then f uⁿ=vⁿ f for every nonnegative integer n. This follows by induction. Consequently a nonidentity translation uⁿ cannot be conjugate to an identity vⁿ. The assertion concerns transformations of covering spaces; passage to a torus quotient can change whether the translation is the identity.

**P013 (CHARGED; obstruction to the proposed literal conjugacy).** There is no fibrewise real-affine, lattice-compatible homeomorphism of the form

    F(h,x)=(c(h),P_{p(c(h))}(Sx+d(h))),

with S∈GL(4,Z) and d:H°→E, conjugating the native generators to lifts in the actual analytic regular period group over bᵢ⁻¹. A lift in that group has, in real period coordinates, the form

    (z,y)↦(bᵢ⁻¹z,Aᵢ⁻¹y+λᵢ),   λᵢ∈Λ.

Equating linear terms requires S Aᵢ=Aᵢ⁻¹S. Taking the mᵢ-th powers requires

    S vᵢ=(I+Aᵢ⁻¹+⋯+Aᵢ^{−(mᵢ−1)})λᵢ.

The d(h) terms cancel because aᵢ^{mᵢ}h=h. Applying γ, P011 makes the left side ±γ(vᵢ), while the right side is mᵢγ(λᵢ). Already for i=1 this says ±1=3γ(λ₁), impossible. In particular setting d=0 cannot work. No regularity assumption on d rescues this equality.

**P013a (FREE; general norm obstruction).** Let A,B be lattice automorphisms with Aᵐ=Bᵐ=I, let an affine lift above a base transformation of order m have m-th power t_v, and suppose its proposed target lift has linear part B and integral translation λ. A fibrewise affine conjugacy with constant lattice isomorphism S implies Sv=(I+B+⋯+B^{m−1})λ, by iteration and cancellation of the fibre translation at the unchanged basepoint. Every B-invariant integral covector χ then gives χ(Sv)=mχ(λ). Thus nondivisibility of χ(Sv) by m excludes that conjugacy. No continuity of the fibre translation is used. P011 verifies the particular covector hypotheses and P013 supplies the numerical contradiction.

**P014 (FREE lemma; CHARGED application).** A continuous GL(n,Z)-valued function on a connected space is constant: each matrix entry is continuous and integer-valued, hence constant, because a continuous image of a connected space is connected and the only connected subsets of Z are singletons. Here a continuous fibre frame L_h:E→C² carrying Λ bijectively to P_{p(c(h))}Λ gives S_h=P_{p(c(h))}⁻¹L_h∈GL(4,Z). Connectedness of H° reduces this to P013. In particular the canonical old lift above b₁⁻¹ has cube the identity whereas ã₁³=t_ε. The proposed literal conjugacy on these particular covering spaces is false.

**P015 (CHARGED; a sufficient quotient-level approach).** We seek a fibrewise affine isomorphism of quotient torus bundles, with linear part K and a torus-valued translation δ. Such a translation need not lift to a single-valued real function on H°. This is a sufficient class of comparisons, not a characterization of every possible homeomorphism. P043 constructs members matching both finite fillings. A comparison on a common universal cover of B would be another possible approach, with its own descent and overlap checks. Neither approach is achieved merely by changing the real-linear structure of C². The later modification near the cusp in P045 is allowed to be a general fibrewise homeomorphism; it is not required to remain affine in x.

**P016 (FREE; the precise lifting distinction).** Let U be a nonempty path-connected locally path-connected space, u₀∈U, f:U→T continuous, and e₀∈E over f(u₀). Since Λ is a full discrete lattice, E→T is a covering: sufficiently small balls about lattice translates are disjoint and project homeomorphically onto the same neighbourhood. The based lifting criterion says that f has a continuous lift taking u₀ to e₀ exactly when f_*π₁(U,u₀) is contained in the image of π₁(E,e₀), which is zero. This is Hatcher, *Algebraic Topology*, Proposition 1.33, pp. 61–62. Two lifts agreeing at one point agree on a connected source, by Proposition 1.34. See [Hatcher's text](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf). On a punctured disc, z↦arg(z)/(2π) modulo Z is continuous with winding one and has no continuous lift to R. Equivalently, local values of (2πi)⁻¹log z differ by integers and define a map into C/Z; continuation around the puncture changes a local logarithm by 1.

## The finite caps and their actual overlap

**P017 (CHARGED; native elliptic neighbourhoods).** Choose invariant discs Uᵢ about the native elliptic fixed points that are precisely invariant: any group element whose translate meets Uᵢ is in its cyclic stabilizer. Proper discontinuity and the stabilizer description of P001 provide them. First choose a neighbourhood with finitely many returning elements, remove returns from elements not fixing its center by disjoint neighbourhoods, intersect the stabilizer translates, and take a sufficiently small invariant hyperbolic disc inside. Choose these discs, and slightly larger such discs, disjoint in the base from each other and from the smaller closed cusp region r≤1/2. The latter lies strictly inside the fixed cusp neighbourhood and has no finite cone point, so small discs about those points avoid it. They can also be taken as inverse images of round analytic coordinate discs. The local image in X° is (Uᵢ×T)/⟨aᵢ,gᵢ⟩.

**P017a (FREE; local orbit comparison).** If a subgroup H≤G and an open set U in a G-space satisfy gU∩U≠∅⇒g∈H, and H preserves U, two points of U have the same G-orbit precisely when they have the same H-orbit. Therefore U/H maps bijectively onto the image of U in the global quotient. That image is open, and both orbit maps are open. The bijection and its inverse are continuous by the quotient topology. Applied to Uᵢ×T this proves the local identification; its particular group and precisely invariant discs are CHARGED.

**P018 (CHARGED; rotations).** In the analytic finite-cap disc coordinate z the generator bᵢ acts by ζᵢz, with ζᵢ=exp(−2πi/mᵢ). Its torus action is gᵢ. If ψᵢ denotes the established analytic neighbourhood coordinate, then jᵢ=ψᵢc on the native disc satisfies jᵢ(aᵢh)=ζᵢ⁻¹jᵢ(h). Restrict Uᵢ to the inverse image of a round analytic subdisc, if necessary. Thus the native generator must be compared with the inverse of the analytic generator, including its affine part. Writing both disc rotations with the same positive sign would discard P002.

**P019 (CHARGED; explicit finite-cap fibre changes).** Put

    d₁=(0,−1/3,−1/3,0),   d₂=0,    fᵢ(x)=Kx+dᵢ on T.

For i=1, A₁⁻¹d₁=(0,2/3,−1/3,−2/3), and hence

    (K v₁+v₁)/3+(I−A₁⁻¹)d₁=−e₁ ∈ Λ.

For i=2, K v₂+v₂=0. Combining these equations with P009 proves on T

    fᵢ(gᵢx)=gᵢ⁻¹(fᵢx).

The integral error −e₁ in the first calculation is essential upstairs and vanishes exactly on T. Each fᵢ is a homeomorphism, with inverse y↦K⁻¹(y−dᵢ).

**P020 (CHARGED; finite local comparison).** The map (h,x)↦(jᵢ(h),fᵢ(x)) conjugates the cyclic native action on Uᵢ×T to the inverse analytic cyclic action. The inverse generator generates the same finite group. By P008 it induces a homeomorphism of the native neighbourhood onto the corresponding restricted analytic filling. It includes the central fibre, since jᵢ is defined at the center and fᵢ has no singularity. In complex covering coordinates its fibre expression is P_{p(c(h))}(Kx+dᵢ), using the local pullback period map. This proves a comparison of these local caps, not yet a global map on X°.

**P021 (FREE freeness criterion; CHARGED verification).** Let m be a positive integer, A∈GL(n,Z), Aᵐ=I, and v∈Zⁿ with Av=v. Let γ∈Hom_Z(Zⁿ,Z), write γ_R:Rⁿ→R for its real-linear extension, and assume γA=γ and gcd(m,γ(v))=1. On Rⁿ/Zⁿ put g[x]=[Ax+v/m]. Then gᵐ=id. If gᵏ[x]=[x] for 0<k<m, choose a representative x∈Rⁿ. We have Aᵏx−x+kv/m∈Zⁿ; applying γ_R gives kγ(v)/m∈Z, contradicting coprimality. Thus the cyclic action is free and g has exact order m. Here P003 gives γ(vᵢ)=±1, so the criterion applies. Away from a disc center a nontrivial rotation also has no fixed point. Finite free actions by diffeomorphisms have quotient charts obtained from sufficiently small pairwise disjoint translates; these charts justify the smooth quotient description of the two local models. Smooth compatibility of the final global comparison is a different question.

**P022 (FREE logarithmic lemma; CHARGED actual overlap).** On a punctured analytic disc let a(z) be any local branch of (2πi)⁻¹log z, and put Vᵢ(z)=P_{p(z)}vᵢ. The analytic finite-to-regular transition uses the translation

    (z,u) ↦ (z,u+a(z)Vᵢ(z)) modulo the period lattice.

Changing branch adds nVᵢ(z), a period, so this is single-valued on the torus family. Since a(ζᵢz)=a(z)−1/mᵢ+n and Vᵢ(ζᵢz)=Rᵢ(p(z))Vᵢ(z), one obtains

    Rᵢu+Vᵢ(ζᵢz)/mᵢ+a(ζᵢz)Vᵢ(ζᵢz)
      ≡ Rᵢ(u+a(z)Vᵢ(z)).

The two 1/mᵢ terms cancel and the remaining error is the period nVᵢ(ζᵢz). The inverse translation uses −a. In real coordinates this translation is P_{p(z)}⁻¹(a(z)P_{p(z)}vᵢ); it is generally NOT (Re a(z))vᵢ. Real linearity does not permit moving an arbitrary complex scalar through P_p.

**P022a (FREE; hypotheses of the logarithmic lemma).** The same proof works for any punctured coordinate disc, any positive integer m, rotation exp(−2πi/m), any continuous period family of full lattices, and a period vector V satisfying the stated covariance and representing a fixed lattice vector v. Local logarithms exist on simply connected sectors; their integer differences make the translated quotient maps agree on intersections. Their inverses agree for the same reason. The displayed rotation calculation then descends the translation to the two cyclic quotients. In the present construction the old attaching map is exactly this translation, with the CHARGED local period pullback and vᵢ; there is no replacement of the given attachment.

**P023 (CHARGED; finite boundary sections).** Let αᵢ be the actual logarithmic attachment of P022 followed by the base inclusion and regular quotient. We prescribe

    f_reg([h,x]) = αᵢ([jᵢ(h),Kx+dᵢ]).                 (Fᵢ)

On Uᵢ\{center} this is the affine fibre formula [Kx+δᵢ(h)], where

    δᵢ(h)=[dᵢ+P_{p(c(h))}⁻¹(a(jᵢ(h))P_{p(c(h))}vᵢ)] ∈ T.

Integer changes of a add vᵢ and do not change δᵢ. Under aᵢ the logarithm gains 1/mᵢ modulo Z. Covariance of P and Aᵢvᵢ=vᵢ therefore gives the difference

    δᵢ(aᵢh)−Aᵢ⁻¹δᵢ(h)+[Kvᵢ/mᵢ]
      =[(I−Aᵢ⁻¹)dᵢ+(vᵢ+Kvᵢ)/mᵢ]=0

by P019. Thus these are genuine compatible sections, including on the margins supplied by P017. The complete extension satisfying both (Fᵢ), with no prescribed third boundary value, is P043–P043f. No logarithm is extended over a disc center; P020 gives the center comparison.

## Toric charts, the corrected analytic cusp, and the native collar

**P024 (CHARGED; the common fan).** In N=Z²⊕Z take the height-one rays over every lattice point of Z². The maximal triangles have ordered vertices

    up(a,b):   (a,b),(a+1,b),(a,b+1),
    down(a,b): (a+1,b),(a,b+1),(a+1,b+1).

For a triangle σ let V_σ be the matrix whose columns are its height-one rays. Its inverse D_σ has rows the dual characters:

    D_up = [[−1,−1,1+a+b],[1,0,−a],[0,1,−b]],
    D_down = [[0,−1,b+1],[−1,0,a+1],[1,1,−1−a−b]].

Multiplication gives D_σ V_σ=V_σ D_σ=I. The toric chart is C³ with coordinates x_j=χ^{D_σ,j}; the height is t=x₀x₁x₂. A character m has value ∏_j x_j^{⟨m,V_σ,j⟩} wherever its negative powers are defined.

**P025 (CHARGED; exact chart relabelling).** The two constructions use opposite Boolean labels for these same triangles: the native “true” triangle is up, whereas the analytic “upper=true” triangle is down. Thus the correspondence keeps a,b and negates the Boolean label; it keeps the ordered chart coordinates x₀,x₁,x₂ unchanged. The matrices in P024 are then literally equal. No basis permutation or change of the fan is hidden in this relabelling.

**P026 (FREE height-one domain lemma; CHARGED application).** Consider any two unimodular ordered bases of an integral lattice whose vectors all have height one for a fixed integral linear functional. Write V_σ,V_τ for the basis matrices, D_τ=V_τ⁻¹ and A=D_τV_σ. A source zero coordinate x_j is allowed in the usual monomial domain exactly when no entry of the column Ae_j is negative. Its integer entries sum to 1, so this means Ae_j=e_i for one i; equivalently the source ray is a target ray. Conversely any shared ray has such a unit column. This proves equality of the two domain conditions, for arbitrary such bases, including zeros. P024 verifies the hypotheses for the actual triangles.

**P026a (FREE; inverse domain and character equivalence).** Put B=A⁻¹. Every permitted zero source coordinate has column Ae_j=e_i and makes the ith image coordinate zero. Every zero image coordinate arises this way, since factors from nonzero source coordinates are nonzero. Also BAe_j=e_j implies Be_i=e_j. Thus the inverse monomial map has no negative power at a zero image coordinate. The forward domain automatically maps into the inverse domain. On the dense set of points with all coordinates nonzero the monomial maps are inverses. Each permitted domain is open (only finitely many nonvanishing conditions), that dense set is dense in it, and the maps are continuous there; equality with the identity therefore holds throughout the domains. This proves the inverse identities at zeros as well.

**P026b (FREE equivalence criterion; CHARGED presentation).** In a chart, record the set of rays whose coordinates vanish and the values of all characters defined on that stratum. Equality of these invariants between two charts forces the zero rays to be shared and hence the domain condition. The target dual characters are defined at the source because their exponents on zero coordinates are nonnegative; evaluating them recovers every target coordinate, so equality of invariants forces precisely the monomial transition. Conversely this transition preserves the zero-ray set and all defined characters, by the character multiplication laws; these laws hold first on the dense torus and then by continuity where the characters are defined. The native invariant actually records all integral characters, with the totalized convention 0ⁿ=0 for n<0. If a character pairs negatively with a zero ray, its totalized value is zero. Equal zero-ray sets therefore force both values to be zero whenever that character is undefined in the usual toric sense. In every remaining case the character is defined and the preceding argument applies. Thus equality of the defined-character invariants is equivalent to equality of the actual native invariant. The analytic quotient uses the forward-and-inverse chart relation, so the two equivalence relations coincide on all strata, not merely on the dense torus.

**P027 (CHARGED comparison using FREE chart descent).** On the common domain both transition maps are

    x ↦ ( ∏_j x_j^{(D_τ V_σ)_{ij}} )_i.

The two chart gluings consequently have exactly the same identifications. The chart identity of P025 induces inverse continuous maps between the two toric spaces Y_native and Y_analytic; continuity follows chart by chart from the quotient topology. They are homeomorphisms by P008, preserve t, and send every toric stratum to the identical stratum. For a∈Z² the lattice map (y,k)↦(y+ka,k) sends a triangle σ to σ+a, leaving its chart coordinates unchanged. Thus this homeomorphism intertwines the UNTWISTED chart-translation actions. It proves the comparison of the toric spaces and their untwisted quotients over the same height domain.

The general conclusion uses only identical chart domains, transition maps and quotient topologies: the identity on the disjoint union of charts descends in both directions by P008. It needs neither a finite fan nor compactness. Identification of these particular fans and translation actions is the CHARGED application.

We also use the established topology of the toric space in the construction inputs: Y is Hausdorff, and its maps C³→Y are open embeddings covering Y, with the monomial transition domains described above. Consequently Y is locally compact. Its countable chart index set and countable Euclidean chart bases give a countable base for Y. The transitions are holomorphic: every negative integer power is evaluated on its nonvanishing domain, and all other factors are nonnegative integer powers. Thus these charts give Y a complex three-manifold structure, with holomorphic height x₀x₁x₂. The locus of nonzero height is dense because the points with all three coordinates nonzero are dense in every chart. These structural facts are part of the existing toric construction used in P044c–P044m. Hausdorffness is an established input, not a consequence of identifying two quotient presentations.

**P028 (CHARGED; what the actual analytic quotient adds).** On dense torus coordinates (u₀,u₁,t)∈(C×)³, untwisted translation by a∈Z² is

    (u,t) ↦ (u·t^a,t).

The actual analytic cusp quotient uses, for v∈Z²,

    T_v^C(u,t)=(u·t^{B₀v}·exp(2πi C(t)v),t),
    C(t)=[[6μ_c(t),h_c(t)],[b_c(t)−h_c(t),μ_c(t)]].

Here μ_c,b_c,h_c are the given holomorphic cusp germs and the exponential is coordinatewise. Away from the torus this is chart translation by B₀v followed by the torus action with multiplier exp(2πiC(t)v). Its height is still t. It is not the untwisted action unless these multipliers act trivially. Throughout this proof, ρ is the cusp radius of the base cover used in assembling Z. Equivalently it is the radius of the restricted cusp data that define the assembled cusp piece. It satisfies 0<ρ<1 and is strictly smaller than the original special cusp-germ radius. The matrix C is the restriction of those given germs to |t|<ρ. The actual analytic cap is exactly the quotient of |t|<ρ by the displayed action, with its specified open inclusion into Z. The native cap is the untwisted quotient of |t|<1. Equality of the underlying fans is therefore strictly less than comparison of the actual caps.

**P029 (CHARGED period and estimate; FREE consequences).** On a logarithmic cover write σ=(2πi)⁻¹log t. The analytic matrix is Q_C(σ)=σB₀+C(t). Exponentiation w↦exp(2πiw) kills integer translations and turns Q_C(σ)v into the action multiplier t^{B₀v}exp(2πiC(t)v). Changing σ to σ+1 adds the integer matrix B₀ and leaves Z²+Q_C(σ)Z² unchanged. The existing cusp construction supplies 0<ρ<1 and

    max_{i,j}|−2π Im Cᵢⱼ(t)| ≤ −log|t|/4     (0<|t|<ρ).

This estimate and the actual C and ρ are CHARGED inputs.

**P029a (FREE; nondegeneracy and compact fibres).** More generally let B be a real sup-norm isometry on R², ℓ<0 and a real matrix D have entries at most −ℓ/4 in absolute value. Then ‖D/ℓ‖≤1/2: each row sum has at most two terms. Hence

    ‖(B+D/ℓ)v‖ ≥ ‖v‖−‖(D/ℓ)v‖ ≥ ‖v‖/2,

so B+D/ℓ is injective and, in finite equal dimensions, invertible. Here ℓ=log|t|, D=−2π Im C(t) and

    Im Q_C = −ℓ(B₀+D/ℓ)/(2π).

It is invertible. For any complex matrix Q with invertible imaginary part, (y,z)↦y+Qz is a real isomorphism R²⊕R²→C²: its inverse is z=(Im Q)⁻¹Im w, y=Re w−(Re Q)z. It carries the discrete lattice Z⁴ to a discrete lattice, since it is a homeomorphism. Every point differs from a point of the image of [0,1]⁴ by a lattice vector, by subtracting integer parts in real coordinates. Thus the quotient is a compact real four-torus. These conclusions are only for t≠0; they provide no central-fibre extension.

**P030 (CHARGED; affine cusp shift).** On the native side put

    c₀=−M(A₁v₂/4+v₁/3)=(−1/12,1/12,−1/12,1/3).

For verification A₁ε'=(1,3,−6,1), so A₁v₂/4+v₁/3=(1/12,−1/12,1/6,−1/4); multiplication by −M gives the displayed vector. The native cusp map is g₀(x)=Mx+c₀ and γ(c₀)=−1/12. It is not translation-conjugate on T to M: a translation conjugacy would give c₀∈(M−I)E+Λ, whose γ-values are integral, whereas γ(c₀)=−1/12.

**P031 (FREE polynomial identity; CHARGED substitution).** For any real vector space, N²=0, M=I+N and vector c, put

    k(s)=−s c−s(s−1)Nc/2.

Then Mk(s)=−s c−s(s+1)Nc/2 and k(s+1)=Mk(s)−c. Consequently (Mx+c)+k(s+1)=M(x+k(s)). For any preserved full lattice this gives a homeomorphism of mapping tori

    [x,s] for (x,s)∼(Mx+c,s+1)  ↦  [x+k(s),s] for (x,s)∼(Mx,s+1).

The inverse subtracts k(s); both maps are continuous by quotient descent. This identifies mapping tori, not their monodromy maps by a constant conjugacy. In our application c=c₀ from P030; thus k(s) retains the fixed fractional translation.

**P032 (CHARGED; native collar formula).** For 0<r<1 put L=log r+2πis and write x'=(z₀,z₁,y₀,y₁)=x+k(s). The native collar is represented on the torus of Y_native by

    t=e^L,
    u₀=exp(2πiy₀−z₁L),
    u₁=exp(2πiy₁+z₀L).                            (C₀)

Equivalently u=exp(2πi(y−σB₀z)), σ=L/(2πi). This is exchange −B₀. Integer translation x↦x+λ multiplies (u₀,u₁) by t^{(−λ₁,λ₀)}, because exp(2πiλ₂)=exp(2πiλ₃)=1. Thus its deck label in the native toric quotient is −B₀(λ₀,λ₁). Using +B₀ instead would change the mapping-torus convention.

**P033 (FREE exchange-collar theorem; CHARGED conventions).** For an integral invertible exchange matrix B between two rank-two lattices, set M_B(z,y)=(z,y+Bz). With 0<r<1, σ=s+log r/(2πi), the map

    (z,y,s,r) ↦ (exp(2πi(y−σBz)), r exp(2πis))

is invariant under (z,y,s)↦(z,y+Bz,s+1). Integral translations in y do nothing; integral translations m in z act by u↦u t^{−Bm}. It therefore parametrizes the quotient of the nonzero-height torus by those deck translations. To prove it is a homeomorphism, choose t=r exp(2πis) and u_j=|u_j|exp(2πiθ_j). Set

    z=−B⁻¹ log|u|/log r,    y=θ+sBz modulo Z².

Substitution recovers u,t. Conversely starting with z,y recovers the same point modulo integral translations. Branch changes in θ add an integer to y; replacing s by s+1 changes y to y+Bz. Replacing u by u t^{−Bm} changes z to z+m, and θ to θ−sBm modulo integers, so it leaves y unchanged modulo integers. Thus the inverse is independent of every choice. Local arguments give continuous local inverse formulas and hence continuity globally. No limiting assertion at height zero is made.

**P033a (CHARGED; complete native inverse).** Apply P033 with B=B₀ and then P031 with c=c₀. For a native toric representative (u,t), recover z,y,s,r as above and set

    x=(z,y)−k(s).

This is the original affine variable, not merely x′. Replacing s by s+1 replaces (z,y) by M(z,y), and k(s+1)=Mk(s)−c₀ then replaces x by Mx+c₀. Changes of θ or toric deck representative add integral vectors to x. Thus one recovers exactly [x,s]∈MT(g₀), independently of all choices. Both inverse identities and continuity follow from the displayed formulas. The collar is consequently an open embedding with image precisely the nonzero-height part of N₀.

**P034 (CHARGED; zero shear).** The specified shear is represented on the mapping-torus cover by x↦x+ℓ(s e₀−s(s−1)e₃/2), and the gluing uses its inverse on the cap side. At ℓ=0 this is the identity. Thus the cap map in the zero gluing is exactly (C₀), with k(s) from P031 still present. The statement “zero shear” does not mean c₀=0 and does not remove k(s).

**P035 (CHARGED; cusp representative under the base comparison).** The native cusp coordinate is W(h)=−1/(h−w). It sends a₀ to W↦W+1/2. The native cusp end has

    W=s/2+iR/r,  R>0.

The representative c(h) tends to −1, rather than infinity, at this cusp. To use the analytic height chart at infinity one must first apply b₁. Direct substitution gives

    b₁(c(h))=−(h+w)/(h−w)=−1+2wW(h).

This changes the representative of the same analytic orbit. It also changes fibre coordinates by the analytic b₁-action; a base-only replacement in the total space is insufficient. Moreover b₁(ca₀c⁻¹)b₁⁻¹=b₁b₂ is translation by +w, the inverse of the labelled analytic cusp generator.

**P035a (CHARGED; the fibre representative change).** Let δ be any compatible regular gauge as in P043, and h=h(s,r) the native representative W=s/2+iR/r. The regular comparison is represented at c(h) by P_{p(c(h))}(Kx+δ(h)), with any real lift of the torus value δ(h). Applying b₁ to this representative applies R₁(p(c(h))) to its complex fibre. P006 gives exactly

    R₁(p(c(h)))P_{p(c(h))}(Kx+δ(h))
       = P_{p(b₁c(h))} A₁(Kx+δ(h)).                 (Rep)

The lift ambiguity is an old lattice period. In particular the real fibre coordinate at infinity is A₁(Kx+δ(h)), not Kx+δ(h). Put

    J=A₁K=[[-1,0,0,0],[0,−1,0,0],[6,1,1,0],[−4,1,0,1]],
    H₁=[[6,1],[−4,1]],   so J(z,y)=(−z,y+H₁z).

Multiplication gives JM=M⁻¹J. This is consistent with b₁b₂ translating the base by +w and acting linearly by A₁A₂=M⁻¹. All fibre variables in (Rep) are interpreted modulo their displayed lattices.

**P036 (CHARGED normalization; FREE radial argument).** The analytic height at infinity is q(z)=exp(2πiz/w). Substitution from P035 yields

    q(b₁c(h))=κ exp(2πis) exp(−4πR/r),
    κ=exp(−2πi/w).                                (Q)

Thus the native height t=r exp(2πis) and analytic height are related by

    q=η_R(t)=κ exp(−4πR/|t|) t/|t|  (t≠0),  η_R(0)=0.

This is a homeomorphism of the open unit disc onto the disc of radius exp(−4πR): the radial function is strictly increasing from 0 to exp(−4πR), and its inverse is r=−4πR/log|q|; the angular inverse multiplies by κ⁻¹. Continuity at zero follows from the radial formula in each direction. This base homeomorphism is not a nonsingular smooth change of coordinates at zero: its radial size decays faster than every positive power of r. The present problem asks for a homeomorphism of total spaces, so that observation is not a disproof, but it prevents an unsupported claim of a diffeomorphism from this formula.

**P036a (FREE; radial disc lemma).** If f:(0,a)→(0,b) is an increasing homeomorphism with limit 0 at 0 and ξ has modulus one, then 0↦0 and t↦ξ f(|t|)t/|t| is a disc homeomorphism. Off zero this follows from polar coordinates. At zero its norm is f(|t|); the inverse has norm f⁻¹(|q|), so both are continuous there. The formula in P036 is the substitution f(r)=exp(−4πR/r), a=1, b=exp(−4πR), ξ=κ. Strict increase follows by differentiating, or by order reversal in −1/r; the displayed inverse is obtained by taking logarithms.

**P037 (CHARGED; full radius and a fixed smaller cap).** From now on R=1/2, the fixed native depth. Write q_full=exp(−2π), let V be the image under the established compactified base homeomorphism β of the entire native cusp neighbourhood, and put Z_V=π_Z⁻¹(V). In the infinity coordinate V is |q|<q_full, including q=0, by P035–P036. If q_full>ρ then Z_V includes the regular annulus beyond the specified analytic cusp piece. We never assume q_full≤ρ and never shrink the specified native collar. This identifies the required full target independently of a chosen analytic fundamental domain.

**P037a (CHARGED; smaller radius with a proved inequality).** Put L_ρ=−log ρ>0 and fix

    r_* = min(1/2, π/L_ρ),    r_b=r_*/2,
    q_* = exp(−2π/r_*).

Then 0<r_*≤1/2<1 and 2π/r_*≥2L_ρ, so 0<q_*≤ρ²<ρ. Let N_<a be the open part of N₀ with native height modulus <a. Let Z_<q_* be the image of the restriction |q|<q_* of the actual analytic cusp piece, including its central fibre. Because q_*<ρ, this is a specified open subspace of Z, with no regular annulus needed. Formula (Q) sends the base of N_<r_* homeomorphically onto its base. The restriction r_b is strictly inside both caps and will provide the boundary for P044b. The extension in P045 supplies the rest of the full interval 0<r<1; no unproved radius inequality is left.

**P038 (FREE punctured comparison; CHARGED specialization).** At a fixed common height t, formulas P029 and P032 suggest the exact punctured comparison

    exp(2πi(y−σB₀z)) ↦ exp(2πi(y−(σB₀+C(t))z)).      (D_C)

Equivalently, on the dense torus let

    z(u,t)=−B₀⁻¹(log|u|)/(log|t|),
    D_C(u,t)=(u·exp(−2πi C(t)z(u,t)),t).

This formula is single-valued, continuous for 0<|t|<ρ, and commutes with the native translation label −B₀m and analytic label −m. Indeed z(u·t^{−B₀m},t)=z(u,t)+m, so the additional multiplier is t^{−B₀m}exp(−2πiC(t)m), exactly T^C_{−m}. It is a homeomorphism of the punctured torus spaces: given u', solve z=(2π Im Q_C)⁻¹log|u'|, then recover u by multiplying by exp(2πiC(t)z). The inverse depends continuously on t and is independent of the branch of σ because Im σ depends only on |t|. The same calculation proves descent to homeomorphisms of the punctured quotients. It does not prove extension to t=0.

**P038a (CHARGED; the actual punctured cusp expression).** For the fixed analytic germs, in their specified cusp region,

    p(z∞)=(σ_q+h_c(q), μ_c(q), b_c(q)−σ_q−h_c(q)),
    σ_q=z∞/w=s−1/w+2iR/r,     q=exp(2πiσ_q).

Thus the left two columns of P_{p(z∞)} are Q_C(σ_q), and its last two are I. Write (Z,Y)=Jx+A₁δ(h(s,r)) modulo Z⁴. Combining (Rep) with the actual analytic cusp attachment gives the point represented by

    (U,q)=(exp(2πi(Y+Q_C(σ_q)Z)), η_R(r exp(2πis))).   (Aδ)

This is an identity of points in the assembled threefold wherever |q|<ρ; the attachment uses the same complex period vector, followed by exponentiation. It is not a new choice of attachment. In the native variables x′=(z,y)=x+k(s), the exponent in (Aδ) is

    y+(H₁−Q_C(σ_q))z + (Q_C(σ_q),I)(A₁δ(h)−Jk(s)).

One must keep σ_q, κ, J and k(s). Replacing σ_q by the native logarithmic height, dropping J or dropping k(s) changes the required boundary map.

**P038b (CHARGED; well-definedness of the actual expression).** For λ∈Λ, replacing x by x+λ adds Jλ∈Λ to (Z,Y), hence adds an element of Q_C Z²+Z² to the exponent. Under (h,x,s)↦(a₀h,Mx+c₀,s+1), equivariance of δ and JM=M⁻¹J give (Z,Y)↦M⁻¹(Z,Y)=(Z,Y−B₀Z) modulo Λ. Since Q_C(σ_q+1)=Q_C(σ_q)+B₀, the exponent is unchanged modulo its period lattice. Changes in a real lift of δ also add a lattice period. Therefore (Aδ) descends with the exact native affine mapping-torus convention. At every positive r it is the already proved regular homeomorphism expressed in the cusp attachment, so it has a continuous inverse there. This proves all punctured identities; it proves no limit at a central stratum.

**P039 (FREE counterexample to a general extension rule).** Extension of (D_C) is not a general consequence of bounded holomorphic C or of the common fan. Consider the constant correction C=diag(6c,c) with c=1, which has the form P028 by taking μ_c=1 and b_c=h_c=0. Since C has integral entries, exp(2πiCv)=1 for every integral v: the corrected and uncorrected actions already coincide after the fixed exchange relabelling. Its imaginary drift is zero, and Im Q_C=(Im σ)B₀ is invertible. In the up(0,0) chart the torus coordinates are u₀=x₁, u₁=x₂, t=x₀x₁x₂. Take x₀=ε^a, x₁=ε^b, x₂=1, for a,b>0 and ε→0⁺. Then all these paths tend to the same chart point (0,0,1), while

    z=(0,−b/(a+b)),
    D_C: (x₀,x₁,x₂) ↦
      (x₀ exp(−2πi b/(a+b)), x₁, exp(2πi b/(a+b))).

The images tend to (0,0,exp(2πi b/(a+b))), which depends on a:b; for example a=b and a=3b give different limits. These are different points in the toric chart. They remain different in the analytic quotient: a deck translation equating them would have to preserve the finite zero-ray set {(0,0,1),(1,0,1)}, and hence have translation label zero; then its multiplier is the identity. Thus (D_C) need not extend even on the quotient. This example does not assert that the fixed special correction equals diag(6,1). It proves that the suggested formula cannot be extended by a generic “same toric charts” argument under the stated analytic estimates.

**P040 (FREE counterexample to uniform radial powers).** Likewise, P036 is a formula on the height disc, not yet on its toric total space. The tempting map x_j↦|x_j|^{a(t)−1}x_j in every chart, where a(t)=log|η_R(t)|/log|t|, has a(t)→∞ as t→0. Along (x₀,x₁,x₂)=(ε,1/2,1/2) it forces the last two coordinates to zero, and so cannot extend by the identity on the central chart. This disproves that proposed extension, not the existence of a different extension. A different construction must control every boundary stratum and retain the specified collar map.

Here log|η_R(t)|=−4πR/|t|, so a(t)=(4πR)/(|t|·|log|t||)→∞. Along the displayed path the image of every coordinate tends to zero. Any map equal to the identity on the central chart would instead have to converge to (0,1/2,1/2). Thus continuity with that proposed central restriction fails. This argument does not exclude a stratified radial construction that changes the nonzero coordinates differently.

**P041 (bibliographic commentary).** Mumford's *An analytic construction of degenerating abelian varieties over complete rings*, Compositio Mathematica 24 (1972), 239–272, is a source for the toroidal degeneration construction; [the original article](https://www.numdam.org/item/CM_1972__24_3_239_0/) fixes that reference. No theorem in that paper is invoked here to assert the relative, marked, topological identification (C₀) with the particular corrected cusp quotient. The term “Type III” describes a degeneration pattern and is not a uniqueness theorem with a prescribed boundary parametrization. The fan comparison P024–P027 was proved directly; no theorem number from Fulton or Bredon is attached to a different statement. A general existence theorem for a deformation of caps would still require its hypotheses, its relative boundary behavior, and its marking to be checked for these objects.

**P042 (FREE atlas transport; CHARGED smooth comparison).** If F:X→Z is a homeomorphism and {(U,φ)} is a complex manifold atlas of Z, then {(F⁻¹U,φF)} is an atlas of X: chart images are unchanged and transition maps are exactly the old ones, because F and F⁻¹ cancel. Hence holomorphic or C¹ transition regularity transports. This is a general fact. It does not compare that atlas with an independently supplied smooth atlas on X. Compatibility with the native smooth structure, orientation and labelled meridians is CHARGED and is not a consequence of topological transport. In particular γK=−γ and the radial behavior of P036 require care for the paper's stronger marked, smooth assertion. The proof below supplies the topological receipt; compatibility with the independent smooth atlas remains a separate assertion.

## The regular extension, the relative cusp theorem, and gluing

**P043 (CHARGED; the affine-isomorphism bundle).** Pull the analytic regular bundle back to B along β. A fibrewise affine map with linear part K is represented on H° by

    [x] ↦ [Kx+δ(h)].

It descends exactly when

    δ(aᵢh)=Aᵢ⁻¹δ(h)−[Kvᵢ/mᵢ] in T.                 (G)

Indeed the images of (aᵢh,Aᵢx+vᵢ/mᵢ) and (h,x) must differ by the analytic inverse generator; P009 equates the linear terms and leaves (G). The affine transformations δ↦Aᵢ⁻¹δ−[Kvᵢ/mᵢ] have mᵢ-th power translation by −Kvᵢ, hence identity on T. They define a Γ-action. Since H°→B is a covering with free Γ-action, its associated bundle I→B with this T-action is locally trivial. In local covering sections its transition maps are constant affine homeomorphisms. Sections of I are precisely continuous solutions of (G). Let 𝒜 be the set of such solutions taking the prescribed values δᵢ on all translates of the smaller punctured discs in P023. Equivariance defines these values on translates consistently: the only returns are in the cyclic stabilizer, and P023 verifies its equation. We next prove 𝒜 is nonempty.

**P043a (FREE; section extension over a relative 1-handle).** Let E→S be a locally trivial bundle with fibre T=Rⁿ/Zⁿ over a pair of pants built by joining two annuli by one rectangular 1-handle. Suppose a section is prescribed on both annuli, and the bundle is trivial over the rectangle. In one rectangle trivialization its two attaching-interval values are continuous p_−,p_+:[0,1]→T. They lift to continuous p̃_−,p̃_+:[0,1]→Rⁿ. For example this follows from P016, since an interval has trivial fundamental group; it also follows by subdividing into evenly covered neighbourhoods and choosing consecutive lifts. On rectangle coordinates (s,t)∈[0,1]² put

    p(s,t)=[(1−t)p̃_−(s)+t p̃_+(s)].

At t=0,1 it equals the prescribed endpoint-interval maps. The rectangle and annuli are glued only along those intervals, so the quotient definition, or the finite closed pasting lemma, gives a section of their union. This proves the extension with the third boundary left free. No claim with three independently prescribed boundary sections follows from this proof.

**P043b (FREE; geometry and margins in that lemma).** One may realize a pair of pants as two disjoint closed annuli joined by a narrow band along one interval on each outer boundary. The two inner boundaries remain; the two outer boundaries and the free long sides of the band form the third boundary. Cutting the pair of pants along such a band recovers the two annuli. This is the usual planar disc with two smaller open discs removed, drawn with the smaller discs side by side; thickening their circles and an arc joining them gives the described union. If the prescribed sections initially exist on open collars of two boundary circles, take the annuli inside those collars with their inner boundaries beyond the regions to be retained, using a smaller circle on each side. Their attachment intervals lie inside the available margin. Thus the construction retains the entire initially specified smaller end neighbourhoods, not just their boundary circles. For a flat bundle, extend a section on the remaining boundary over the infinite cylinder by parallel transport along each radial interval: local constant-transition trivializations make the value independent of the radial coordinate, and make these formulas agree on overlaps. It is continuous and has no restriction at the missing end.

**P043c (CHARGED; application to I).** Truncate B between the two finite ends and the cusp end. Its pair-of-pants structure is P001. The discs and larger margins of P017 supply sections δᵢ throughout the two annuli by P023. Over the rectangular handle the principal covering H°→B is trivial: lift its inclusion from the contractible rectangle, using the covering lifting criterion, and its Γ-translates are disjoint sheets. Thus I has a trivialization there. Apply P043a and P043b, then extend across the remaining cusp cylinder in the flat trivializations of I. Keep the original δᵢ on the finite ends. The pasting is continuous at the attaching intervals and circles because the formulas agree there; it is continuous on every open end by construction. We obtain a global section and hence δ∈𝒜. This proves nonemptiness, with the third-end value unconstrained.

**P043d (CHARGED; quotient homeomorphism and finite agreement).** For every δ∈𝒜, formula [h,x]↦[c(h),Kx+δ(h)] defines f_reg,δ. In each local bundle trivialization its inverse is [y]↦[K⁻¹(y−δ(h))], which is jointly continuous. It is therefore a homeomorphism onto the entire analytic regular family over β, and (F₁),(F₂) hold by the definition of 𝒜. The same proof describes the regular part over any pair-of-pants truncation. Thus the correct quotient comparison in the first part of the question is proved, although the proposed real-valued literal covering conjugacy is false by P013.

**P043e (CHARGED; extension over the finite fibers).** Glue f_reg,δ to the two local maps P020. On each punctured finite neighbourhood they agree by (Fᵢ). These open neighbourhoods together with the regular locus cover X°, and their target images cover Z minus its central cusp fibre Z_cusp. All maps are homeomorphisms onto the corresponding full base restrictions. The glued map oδ:X°→Z\Z_cusp is continuous by the open-cover criterion, is bijective since base equality reduces injectivity and surjectivity to any one local map, and has continuous inverse by the same open-cover argument. Its composite with inclusion in Z is an open embedding, because the cusp fibre is closed as the inverse image of the closed base point. Its range is exactly π_Z⁻¹(β(base without cusp)).

**P043f (CHARGED winding; FREE lifting consequence).** On a positively oriented small loop in H° about the ith removed fixed point, a local logarithm a(jᵢh) gains 1 while the period matrix returns to its starting value. Thus the real lift of δᵢ obtained by continuous continuation has endpoint difference vᵢ: applying P_p⁻¹ to the extra P_pvᵢ gives vᵢ. Since vᵢ≠0 in Λ, the loop in T is nontrivial. P016 shows that δ cannot have a global continuous lift H°→E. This explains concretely why the proved quotient comparison escapes P013. The construction establishes no prescribed cusp framing; changing its free third boundary is addressed below.

**P044 (CHARGED; objects in the relative cusp theorem).** Write A=MT(g₀), θ([x,s])=s modulo Z, e(a,r)=cuspEnd(a,r), and f(a,r)=collar(a,r). The fixed base depth is R=1/2. The open embeddings e,f have the domains A×(0,1), with f given by (C₀) and including k(s). The set 𝒜 is the nonempty family proved in P043; each δ∈𝒜 has the proved open comparison oδ. Define r_*,r_b,q_*,N_<r_* and Z_<q_* exactly as in P037a. On nonzero height the base point of e(a,r) and f(a,r) determines (θ(a),r) uniquely; on the analytic side the corresponding coordinate is η_{1/2}(r exp(2πiθ(a))). A fibre-preserving isotopy of A means a family I_u:A→A, 0≤u≤1, each a homeomorphism with θI_u=θ, such that (u,a)↦I_u(a) and (u,a)↦I_u⁻¹(a) are both continuous. This definition makes the required inverse continuity part of the hypothesis.

**P044a (CHARGED; the local boundary comparison is a defined object).** Given δ∈𝒜 and a base-preserving homeomorphism H:N_<r_*→Z_<q_*, every r∈(0,r_*) defines a homeomorphism Ψ_r of A by

    H(f(a,r)) = oδ(e(Ψ_r(a),r)).                    (B_r)

This is a definition, not an additional existence assumption: use H, then oδ⁻¹, then the inverse cusp-end coordinate at the same positive radius. The cusp end is the entire native inverse image of its base neighbourhood: for any representative over that neighbourhood, a base group element carries its H-coordinate into the horoball, and an affine lift of that group element carries the total representative there; every fibre coordinate is included in e. Precise invariance gives exactly the cusp-subgroup identifications. Thus the base formula ensures the last inverse is defined and preserves θ. These compositions and their inverses depend continuously on (a,r), since H, oδ, e and f are homeomorphisms on the indicated punctured parts. In particular Ψ_{r_b} is an actual fibre-preserving boundary homeomorphism, whose isotopy class can be tested. Formula (Aδ) gives the explicit analytic representative of the right side of (B_r).

**P044b (CHARGED; relative filled-cusp theorem E).** For the fixed native data, the fixed analytic period family and cusp germs, the actual analytic gluing, the established base homeomorphism β, and the radii P037a, there exist

    δ∈𝒜,
    a homeomorphism H:N_<r_* → Z_<q_*,
    a fibre-preserving isotopy I_u of A, 0≤u≤1,

such that

    π_Z(H(n))=β(p_N(n))                     for every n∈N_<r_*,
    I_0=id_A,
    H(f(a,r_b))=oδ(e(I_1(a),r_b))            for every a∈A.       (E)

Here p_N is the native cap projection, and Z_<q_* is included in Z in the first equality. A homeomorphism means continuity and inverse continuity on all points, including every central toric stratum. By the base equality its punctured height is exactly q=η_{1/2}(t), and its central fibre is exactly the target central fibre. The endpoint equation says I_1=Ψ_{r_b}, not just equality on homology or equality of unmarked fibre types. The theorem selects a member of the already nonempty family 𝒜 and a relative local filled comparison. Its proof follows in P044c–P044u. No fixed choice of δ is claimed to work: different handle interpolations can change the relevant boundary class. This is a sufficient, possibly stronger condition for the desired topological receipt, not a claim that every possible receipt must arise this way.

**P044c (CHARGED; deforming the action with the required marking).** Use the common toric space Y of P024–P027. Within P044c–P044n write B=B₀ for the exchange matrix. With H₁ from P035a define, for 0≤u≤1,

    C_u(q)=(1−u)H₁+uC(q),
    T_v^{C_u}(a,q)=(a·q^{Bv} exp(2πi C_u(q)v),q).

Here a∈(C×)² denotes the toric coordinate, not the deformation parameter. The second formula extends to Y by the chart translation and torus multiplication of P028. Since H₁ has integral real entries, exp(2πiH₁v)=1 for v∈Z². Thus the action at u=0 is precisely the native untwisted action with label Bv; the map v↦Bv is a bijection of Z². This identifies the quotient, including its central strata, with the native cap restricted to |q|<ρ. It does not identify its real period marking with the zero-correction marking: that distinction will produce J in P044n. Since Im C_u=u Im C, the small-drift bound P029 holds with the same constant for every u. All actions are holomorphic in the toric variables and smooth jointly in u. We prove that the family of quotients admits a relative smooth identification at common height. The counterexample P039 remains valid for the particular punctured formula D_C; we shall construct a different map.

**P044d (FREE uniform estimate; CHARGED choice of family).** Put ℓ=log|q|<0, D_u(q)=−2π Im C_u(q) and L_u(q)=B+D_u(q)/ℓ. In the sup norm P029a gives

    ‖L_u−B‖≤1/2,   ‖L_uv‖≥‖v‖/2,   ‖L_u‖≤3/2.

For a torus point define its position p=(log|a₀|,log|a₁|)/ℓ∈R². The action changes it by L_uv. We detail a bound valid near central points too. In a chart σ write a_i=∏_j x_j^{(V_σ,j)_i} and q=∏_j x_j. On the part with all x_j≠0 put α_j=log|x_j|/ℓ. If |x_j|<S with S≥1, then α_j≥−h, where h=log S/(−log ρ), and ∑α_j=1. Hence α_j≤1+2h and |α_j|≤1+2h. If m_σ is the maximum of 1 and the absolute values of the horizontal coordinates of its three rays, then

    ‖p‖≤P(σ,S):=3m_σ(1+2h).

If a translate by v carries a point of this chart neighbourhood into a bounded neighbourhood in chart τ, the lower bound for L_uv gives

    ‖v‖≤2(P(σ,S)+P(τ,S')).                 (Return)

If an intersection initially contains only a central point, it is a nonempty open intersection in Y at the fixed parameter u. The torus is dense, so it contains a point with q≠0, and the same bound applies to the same label v. Every compact subset of Y has a finite cover by such bounded chart neighbourhoods. Applied to the compact projection of a compact subset of Y×[0,1], (Return) therefore bounds all its returning labels uniformly in u. There are finitely many integer vectors in a bounded box. This proves proper discontinuity of the joint action, rather than inferring it from proper discontinuity separately in each fibre.

**P044e (FREE quotient argument; CHARGED family).** Form

    𝓧=(Y_{|q|<ρ}×[0,1])/Z²,
    v·(y,u)=(T_v^{C_u}(y),u),
    p:𝓧→[0,1],   h:𝓧→{|q|<ρ}.

The quotient is Hausdorff. Indeed, representatives of different orbits have relatively compact neighbourhoods, only finitely many translates of one can meet the other by P044d, and for each such translate the two distinct points have disjoint smaller neighbourhoods. Intersect the finitely many choices and pass to the open quotient images. Every stabilizer is finite by (Return), hence trivial because it is a subgroup of the torsion-free group Z². Around a point choose a relatively compact neighbourhood; exclude its finitely many nontrivial possible returns by shrinking, as in the Hausdorff argument. The quotient map on this neighbourhood is a diffeomorphism onto its open image. The resulting quotient charts have coordinates (x₀,x₁,x₂,u) and

    p=u,              h=x₀x₁x₂.

Their transitions are restrictions of the smooth actions, so 𝓧 is a smooth real seven-manifold with boundary p=0 or p=1. Second countability follows by taking open quotient images of a countable base of Y×[0,1]; the atlas of Y is countable. The central divisor is locally the union of the coordinate hyperplanes. Branches and their intersections are carried to branches and intersections by transitions, although global branches may be identified. All later tangency assertions are local branch assertions, so these possible global identifications cause no ambiguity.

**P044f (FREE uniform compactness; CHARGED native instance).** For 0<η<ρ a compact set of representatives can be chosen independently of u. Given a positive-height position p, solve L_u a=p over R² and take v=−⌊a⌋ componentwise. Then ‖a+v‖≤1, so ‖p+L_uv‖≤3/2≤2. A point p' of the square [−2,2]² lies in a triangle of P024 whose two integer labels are between −3 and 3: take the integer parts of its coordinates and choose the lower or upper triangle according as the fractional parts sum to at most or at least 1. Its barycentric coefficients α_j are nonnegative and sum to 1. In that toric chart the character identities give log|x_j|=α_j log|q|, so all |x_j|≤1. This proves that every positive-height orbit with |q|≤η meets

    K_η = ⋃_{|a|,|b|≤3, σ=up(a,b) or down(a,b)}
            image in Y of {x∈C³: |x_j|≤1, |x₀x₁x₂|≤η}.

Each set inside the braces is compact, there are finitely many of them, and the chart inclusions are continuous. Thus K_η is compact. Its image times [0,1] in the Hausdorff quotient is compact and closed, and contains every nonzero-height point of h⁻¹({|q|≤η}). Every central point lies in the closure of those points: in its quotient chart perturb zero coordinates to nonzero coordinates small enough that |q|<η. Consequently this same compact image is exactly h⁻¹({|q|≤η}). In particular every h-fibre, including the central fibre across all u, is compact. Taking C=0 gives the identical argument for the untwisted quotient on any disc of radius ρ'<1. Hence on the native cap N₀ every sublevel |t|≤η<1 is compact. No claim about compactness of the open cap itself is used.

**P044g (FREE; relative flow on a proper family).** Let M be a finite-dimensional, Hausdorff, second-countable smooth manifold with boundary. Let p:M→[0,1] and h:M→D be smooth maps, where D is an open disc, and assume ∂M=p⁻¹({0,1}). Suppose M has product coordinate charts, relatively open in Rⁿ×[0,1], in which p(x,u)=u and h(x,u)=h_chart(x) for a smooth function independent of u. Assume (p,h)⁻¹([0,1]×K) is compact for every compact K⊂D. Then there exists a smooth vector field V satisfying dp(V)=1 and dh(V)=0, and its forward flow from p=0 to p=1 is a diffeomorphism preserving h, with inverse the backward flow. If a specified union of local branches is given by compatible coordinate submanifolds independent of u, the field and its flow can preserve those branches and their intersections. To construct V, patch the chart fields ∂/∂u with a smooth partition of unity. The two derivative equations are affine-linear and the coefficients sum to 1, so both are preserved. Every chart field is tangent to the specified coordinate submanifolds, so their sum is tangent as well.

For precision, the standard facts invoked are existence of smooth partitions of unity and existence, uniqueness and smooth dependence of local integral curves. See Lee, *Introduction to Smooth Manifolds*, second edition, Theorem 2.23 and Theorem 9.12; Lemma 9.19 is the usual compact-escape criterion. These are general smooth-manifold facts, not assertions about a singular fibration. ([Lee, publisher edition](https://link.springer.com/book/10.1007/978-1-4419-9982-5); [text of the cited theorems](https://dokumen.pub/introduction-to-smooth-manifolds-2nd-ed-9781441999818-9781441999825-1441999817-1441999825.html).)

We give the continuation argument used here. Along an integral curve dp/ds=1 and dh/ds=0. Until the required endpoint of the parameter interval, the curve remains in the compact inverse image of [0,1]×{q}. If a maximal curve stopped sooner, finitely many local flow neighbourhoods of this compact set would supply a common positive continuation time, contradicting maximality. The same argument reaches p=1 and gives a limiting endpoint: cover the compact set by smaller flow neighbourhoods with a common time bound, take a point of the trajectory sufficiently close to its terminal time, and use its single local solution through that time. Uniqueness makes this extension independent of the chosen point. At parameter boundary points a smooth field in a half-space chart extends locally to an open Euclidean chart; its p-derivative points inwards in the direction in which it is used. The one-sided solution therefore exists. This uses only local extensions, not an extended global deformation. Backward flow gives the inverse, and local smooth dependence and finite composition give joint continuity and smooth dependence of both endpoint maps. For a coordinate branch, the tangent field restricts to that submanifold; uniqueness makes its flow remain in it. This proves the assertion also at branch intersections. In P044e–P044f every hypothesis is verified, with h=x₀x₁x₂; no submersion assertion about h at zero is needed.

**P044h (CHARGED; the common-height deformation with prescribed boundary transport).** Apply P044g to 𝓧. Its endpoint identification may be prescribed on a positive-height annulus. Specifically, about |q|=q_b, where q_b=exp(−2π/r_b), use logarithmic real period coordinates

    exp(2πi(Y+(σ_qB+C_u(q))Z)),       (Z,Y)∈R⁴/Z⁴,
    exp(2πiσ_q)=q.

They are nonsingular by P029a, uniformly for u; the imaginary-part inverse there is smooth. Changing σ_q to σ_q+1 changes (Z,Y) to (Z,Y−BZ). This transition is independent of u. Thus holding (Z,Y,q) fixed and differentiating in u defines a well-defined smooth field V_per on this annulus with dp(V_per)=1, dh(V_per)=0. Choose a smooth function χ(|q|) equal to 1 near q_b and supported in a slightly larger positive annulus contained in |q|<q_*<ρ. Replace V by (1−χ)V+χV_per there. It still has the two derivative properties, still preserves central branches, and has the same compact continuation property. On |q|=q_b it transports precisely the fixed (Z,Y) coordinates. Denote its endpoint diffeomorphism by D. It identifies the u=0 untwisted quotient with the actual corrected quotient at u=1, over the identical q, and restricts to every smaller height disc. Its construction at height zero uses quotient charts and flow, rather than a limit of the punctured period-coordinate formula.

**P044i (FREE; a controlled height-lift statement).** Let U be a complex three-manifold and t:U→{|t|<a} holomorphic, where a>0. Assume every closed smaller height sublevel is compact and every point of t⁻¹(0) has holomorphic coordinates with t=x₀x₁x₂. Assume dt≠0 on t≠0. Let F:(0,a)→(0,b) be a smooth increasing diffeomorphism with F(r)≤r and F(r)→0 as r→0, and let φ∈R. There is a homeomorphism U→t⁻¹({|t|<b}) over the height change t↦exp(iφ)F(|t|)t/|t|, equal to the identity on t⁻¹(0). Here b≤a and the target is a subspace of the same U. The statement remains valid for restrictions to a source radius a'<a and target radius F(a'), with a replaced by a'. The construction below permits prescribed smooth radial and angular lifts on any specified closed annuli away from zero. No conclusion of differentiability of this homeomorphism along t⁻¹(0) is asserted. P044j–P044l prove this statement; P044m verifies its application and the exact relative prescription.

**P044j (FREE; the normal-crossing estimate).** Choose a smooth Hermitian metric: patch the Euclidean Hermitian metrics in complex charts by a smooth partition of unity. Positivity is preserved by positive convex combinations. Its underlying Riemannian distance induces the manifold topology. Put r=|t| on the punctured part. In a chart with t=x₀x₁x₂, the three complex partial derivatives are x₁x₂,x₀x₂,x₀x₁; the product of their moduli is r². Thus one of them has modulus at least r^{2/3}. For a holomorphic function, the Euclidean norm of dr at t≠0 equals the norm of the complex differential dt: dr=Re((bar t/r)dt), and multiplication by the unit bar t/r does not change that norm. Cover the compact central fibre by finitely many smaller charts with compact closures in the displayed charts. On those closures the metric and coordinate norms are uniformly comparable. There is consequently a constant c>0 such that

    ‖grad r‖=‖dr‖≥c r^{2/3}                 (Gradient)

in their union off the central fibre. This union contains every sufficiently small height fibre. Otherwise choose points outside it with r→0; compactness of a fixed closed sublevel gives an accumulation point at t=0 outside that open neighbourhood, a contradiction. Hence (Gradient) holds uniformly for all 0<r<ε for some ε>0. This argument works at smooth points of the divisor, double curves and triple points at once.

**P044k (FREE; radial and angular lifts and their continuation).** On t≠0 set

    V_r=grad r/‖grad r‖²,             V_θ=r J_U V_r,

where J_U is the complex structure. Holomorphicity gives dt(J_U v)=i dt(v). Since dr(V_r)=1 and the radial and angular gradients are perpendicular in a Hermitian metric, dt(V_r)=t/r and dt(V_θ)=it. Thus V_r raises r at unit speed and fixes the argument; V_θ fixes r and raises the argument at unit speed. The perpendicularity also follows directly by expressing dr and darg t as the real and imaginary parts of dt/t and using that J_U is an isometry with J_U²=−I. The two norm estimates are

    ‖V_r‖≤c⁻¹r^{−2/3},             ‖V_θ‖≤c⁻¹r^{1/3}       (0<r<ε).

On each positive closed annulus its inverse image is compact; smooth local flow and the compact continuation argument in P044g therefore give all finite radial and angular intervals required while staying in that annulus. Flow V_r from r to F(r), then V_θ through angle φ. This defines a map R on the punctured part. Its inverse first flows V_θ through −φ and then V_r from radius s to F⁻¹(s). Uniqueness of integral curves proves both inverse identities; smooth dependence and smooth variable times give continuity of both maps on the punctured parts. No commutation of the two flows is assumed.

**P044l (FREE; continuity and inverse continuity on every central stratum).** For r<ε the radial path has length at most

    c⁻¹∫_{F(r)}^r s^{−2/3} ds≤3c⁻¹r^{1/3},

and the angular path has length at most |φ|c⁻¹F(r)^{1/3}. Extend R as the identity on t=0. If x approaches any central point x₀, then r(x)→0 and the displayed bound implies dist(Rx,x)→0, hence Rx→x₀. For an inverse image starting at height modulus s, put r=F⁻¹(s). Its two paths have the same length bounds with this r, which tends to zero as s→0. Therefore dist(R⁻¹y,y)→0, proving inverse continuity at every central point. These metric arguments apply to arbitrary convergent points, not just a single toric curve. On the central fibre both maps are the identity, so bijectivity there and the two inverse identities are immediate. Modifying either vector field only at radii bounded away from zero preserves all these estimates for sufficiently small r. Provided the modified fields retain dt(V_r)=t/r and dt(V_θ)=it, the same continuation and inverse arguments apply. This proves P044i and its relative version.

**P044m (CHARGED; the prescribed native height lift on the whole boundary path).** The native cap has the complex quotient atlas of P027 and P044c; its central divisor has the required local equation, and the positive-height part is the torus locus, where dt≠0. Its compact sublevels are proved in P044f. Use a Hermitian metric on N₀ and apply P044i on N_<r_* with

    F(r)=exp(−2π/r),      φ=−2π/w,      exp(iφ)=κ.

This F is smooth and strictly increasing, with range (0,q_*). It is less than r for 0<r<1, since r|log r|≤1/e<2π. On the punctured native cap use the smooth linear mapping-torus coordinates (x',s,r), where x'=x+k(s), and (x',s)∼(Mx',s+1). The canonical radial field holds x',s fixed and raises r at unit speed. The canonical angular field holds x',r fixed and raises s at speed 1/(2π). These fields descend, since M is constant and independent of s and r; they have exactly the projection equations in P044k.

Patch V_r to the canonical radial field using a smooth radius cutoff that is identically 1 on a neighbourhood of the entire closed interval [q_b,r_b], not merely near r_b. Such a cutoff has compact support in (0,r_*) because 0<q_b<r_b<r_*. Patch V_θ to the canonical angular field on a neighbourhood of q_b, with support bounded away from zero. Convex combinations retain the projection equations. Their zero-neighbourhood estimates remain those of P044k. At source radius r_b the radial trajectory therefore holds x' and s fixed all the way to q_b, and its angular trajectory holds x' fixed while changing s to s−1/w. Call the resulting filled homeomorphism R. It maps N_<r_* onto the untwisted cap restricted to |q|<q_*, covers exactly η_{1/2}, and is the identity on the central fibre of the common untwisted cap. At this boundary its formula is the specified canonical transport, with no extra monodromy ambiguity: s is followed continuously on its real cover.

**P044n (CHARGED; the filled map and its exact boundary marking).** At u=0 the action with C₀=H₁ is the native action, but its period coordinates are

    (Z,Y)=Jx'=(-z,y+H₁z),         x'=(z,y).

Indeed

    Y+(σ_q B+H₁)Z = y+H₁z−σ_q Bz−H₁z = y−σ_q Bz,

the native torus exponent at height q. Both integer lattices are respected since J∈GL(4,Z). Define H as R, then the restriction of D to |q|<q_*, then the actual cusp-piece inclusion into Z. It is a homeomorphism N_<r_*→Z_<q_* over β by P036, P044h and P044m; both directions are continuous on every central stratum. The actual inclusion is defined on the entire target since q_*≤ρ²<ρ, with ρ the assembled radius of P028. At |t|=r_b its corrected period coordinates are exactly

    (Z,Y)=J(x+k(s)),        σ_q=s−1/w+i/r_b.       (H_boundary)

Here R supplies the displayed height and angle, and D holds (Z,Y) fixed on |q|=q_b. The fixed native base depth 1/2 accounts for the imaginary part i/r_b. This proves the filled part of (E). To prove its relative endpoint statement we now choose one permitted δ and compute its boundary class.

**P044o (CHARGED; the marked real affine bundle).** Return to the regular base B of P001. Fix its usual marked cuts with based finite peripheral loops ρ₁,ρ₂ and cusp loop ρ₀=(ρ₁ρ₂)⁻¹, acting on H° by a₁,a₂,a₀ respectively. This marking can be seen in the given fundamental quadrilateral: its finite vertices are p₁=√3(1+√2)i and p₂=i and its ideal vertices are ±w; a₁ identifies the two sides at p₁ and carries −w to w, while a₂ identifies the two sides at p₂ and carries w to −w. Choose paths from an interior point of the segment p₁p₂ to the two small finite discs and a path to the cusp through the w-side. In the truncated quotient, cutting along these paths opens a disc. Reading its boundary gives ρ₁ρ₂ρ₀=1 with the rightmost-first convention P001. The finite loops rotate positively through one native sector, so their lifts end at aᵢ of the starting point. This is the marked pair-of-pants presentation already underlying the native action, not a claim that H° is simply connected. In particular π₁(B) is the free group on ρ₁,ρ₂ and its map to Γ sends them to the specified generators.

Define real affine maps on R⁴ by

    L_i(d)=A_i⁻¹d+t_i,       t_i=−Kv_i/m_i+n_i,
    n₁=−e₁=(0,−1,0,0),     n₂=0.                (Real_gauge)

There are no relations in this free fundamental group, so these two maps define a representation on R⁴ and an associated flat real affine bundle over B. Reducing modulo Z⁴ gives precisely I of P043: the integral n_i vanish, and its monodromy factors through Γ as there. A section of this real bundle is represented on the universal cover of B. It need not yield a real function on H°, and we will not assert such a function.

**P044p (CHARGED; lifting the specified finite gauges).** On the universal cover of a finite annulus, continue the local logarithm in the formula P023 and keep the real, rather than torus, value

    dᵢ+P_{p(c(h))}⁻¹(a(jᵢ(h))P_{p(c(h))}vᵢ).

One positive native sector adds exactly 1/mᵢ to the continued logarithm. The covariance calculation P023, now without reducing modulo integers, gives error

    (I−Aᵢ⁻¹)dᵢ+(vᵢ+Kvᵢ)/mᵢ = n_i.

For i=1 this is the vector −e₁ computed in P019; for i=2 it is zero. Thus continuation is exactly L_i, so these are sections of the real affine bundle on the two finite annuli, including the margins. Their reductions are the prescribed δᵢ. For a full turn upstairs in H° the resulting winding is still vᵢ as in P043f; lifting to the universal cover of B has introduced no contradictory periodicity condition.

**P044q (CHARGED application; FREE affine interpolation).** Extend those real sections over the rectangular handle of P043a. In its flat trivialization their attaching-interval values already lie in R⁴; take their affine interpolation. Because changes between flat trivializations on the connected rectangle are constant affine functions, changing the trivialization changes the interpolation by that same affine function, so the result is a well-defined section. It agrees with the two prescribed end values at both attaching intervals. The closed pasting argument of P043b glues it to the finite sections, retaining their smaller full end neighbourhoods. Extend along the remaining cusp cylinder using the constant-transition trivializations. This yields a continuous section of the real affine bundle on all of B. Reduce modulo Z⁴ to obtain a specific δ∈𝒜 and hence the already proved oδ. On the real cover of the cusp boundary write this real section as δ̃(s); its reduction is the value δ(h(s,r_b)) used in (Aδ). Choosing the lifted cusp path in P044o fixes this trivialization and its peripheral transformation L₀. This choice is the reason a boundary isotopy can now be calculated, rather than assumed for an arbitrary δ∈𝒜.

**P044r (CHARGED; the cusp error before its integral cancellation).** From ρ₀=(ρ₁ρ₂)⁻¹ and (Real_gauge), direct composition gives

    L₀=L₂⁻¹L₁⁻¹,
    L₀(d)=A₂A₁d+t₀,       t₀=−A₂A₁t₁−A₂t₂,
    δ̃(s+1)=A₂A₁δ̃(s)+t₀.

Put b(s)=A₁δ̃(s)−Jk(s). Using A₁A₂=M⁻¹, k(s+1)=Mk(s)−c₀ and JM=M⁻¹J, compute

    b(s+1)=M⁻¹b(s)+A₁t₀+Jc₀.

The fractional part cancels exactly. To check it without relying on decimal arithmetic, expand t_i and use A₁K=K A₁⁻¹ and A₂K=K A₂⁻¹:

    A₁t₀+Jc₀
      = A₁A₂A₁Kv₁/3 + A₁A₂Kv₂/4 + Jc₀
          −A₁A₂A₁n₁−A₁A₂n₂
      = −A₁A₂A₁n₁−A₁A₂n₂ =: n_c.

Indeed c₀=−M(A₁v₂/4+v₁/3) and JM=M⁻¹J; its two terms are precisely the negatives of the first two displayed terms. For the v₂ term also use A₁KA₁=K, a consequence of the same intertwining. This shows that the surviving error is an integral vector and identifies its sign and order of multiplication.

**P044s (CHARGED; the integral boundary computation).** Evaluate the remaining finite products. Since n₁=−e₁ and n₂=0,

    n_c=A₁A₂A₁e₁=(0,0,−1,1).

For example A₁e₁=(0,0,−1,1), A₂A₁e₁=(0,1,0,0)=e₁, so the last equality follows by applying A₁. Since (M−I)²=0, M⁻¹=I−(M−I). With l=(1,1,0,0) we have

    (I−M⁻¹)l=(0,0,1,−1),
    n_c+(I−M⁻¹)l=0.

Consequently b̂(s)=b(s)+l satisfies b̂(s+1)=M⁻¹b̂(s) as an equality in R⁴. This is the needed actual equivariant real lift of the torus translation. Merely knowing that b modulo Z⁴ is a section would not permit multiplication of that section by an arbitrary real parameter.

**P044t (FREE descent argument; CHARGED boundary isotopy).** Define, for 0≤u≤1,

    I_u([x,s])=[x−uJ⁻¹b̂(s),s]        on A=MT(g₀).

Adding an integer vector to x leaves this formula unchanged as a torus point. Under (x,s)↦(Mx+c₀,s+1), the new fibre coordinate is

    Mx+c₀−uJ⁻¹M⁻¹b̂(s)
      =M(x−uJ⁻¹b̂(s))+c₀,

because J⁻¹M⁻¹=MJ⁻¹. Thus the formula descends for every u. Its inverse adds uJ⁻¹b̂(s). The two representative formulas are continuous jointly in parameter and point. Their quotient maps are open, and the product with [0,1] of an open quotient map is again an open quotient map, so the descended families are jointly continuous as well. They are inverse pointwise by cancellation. Hence I is a fibre-preserving isotopy, with I₀=id and θI_u=θ. This generic descent proof applies to any affine mapping torus and equivariant real translation; the specific lift b̂ is supplied by P044s.

**P044u (CHARGED; completion of E).** At radius r_b the regular comparison oδ evaluated on e(I₁([x,s]),r_b) has real period coordinate at infinity

    J(x−J⁻¹b̂(s))+A₁δ̃(s)
      =Jx−(A₁δ̃(s)−Jk(s)+l)+A₁δ̃(s)
      =J(x+k(s))−l.

Since l∈Z⁴, this gives the identical corrected period-torus point as (H_boundary). Its base representative is exactly b₁c(h), with σ_q=s−1/w+i/r_b, by P035–P038b. The punctured attachment identifies precisely these period classes with points of the actual cusp piece, so the equality is an equality in Z:

    H(f(a,r_b))=oδ(e(I₁(a),r_b))   for every a∈A.

The base equality for H is P044n, and the required isotopy and inverse continuity are P044t. These prove every clause of (E). In particular the caps have the same toric atlas but different quotient actions; their identification has been obtained by deformation, not by asserting that their chart representatives agree. The boundary calculation incorporates the finite twists, the inverse generators, the b₁ representative change, the height normalization and the native affine polynomial k(s).

**P045 (FREE; relative collar interpolation).** We prove the topological extension principle that makes a local assertion sufficient. Let A be any space over a circle, and 0<b<d<1. Suppose Ψ_r:A→A is a fibre-preserving family of homeomorphisms for 0<r<d, with jointly continuous forward and inverse maps. Suppose a fibre-preserving isotopy I_u joins id to Ψ_b, with both maps jointly continuous. Define

    F_r = Ψ_r                          for 0<r≤b,
    F_r = I_{(d−r)/(d−b)}              for b≤r≤d,
    F_r = id                           for d≤r<1.               (S)

At r=b and r=d the formulas agree. The finite closed pasting lemma, locally in A×(0,1), proves joint continuity. Applying the same argument to the inverse families gives joint inverse continuity. Therefore (a,r)↦(F_r(a),r) is a homeomorphism of A×(0,1), preserves the circle and radial base, and equals the identity for r≥d. This elementary lemma is independent of periods and toric geometry.

**P045a (FREE; extending the modification off a collar).** Suppose e:A×(0,1)→X is an open embedding and e(A×(0,d]) is closed in X. Define a map of X by e(a,r)↦e(F_r(a),r) on the collar and by the identity outside. It is a homeomorphism. In the collar this follows from P045. Every point outside its image has an open neighbourhood in the complement of the closed set e(A×(0,d]); throughout that neighbourhood the map and its inverse are the identity. This proves continuity at all remaining points. The closedness hypothesis prevents an unjustified extension across an uncontrolled accumulation of an arbitrary open collar.

**P045b (CHARGED; correcting the open comparison using E).** Use the δ, H and I proved to exist in (E). Construct Ψ_r by P044a and apply (S) with b=r_b,d=r_*. The closedness condition in P045a holds. The native cusp-end construction proves that e(A×(0,1/2]) is closed in X°. Since r_*≤1/2 and the inverse collar radius is continuous on that closed subspace, its subset e(A×(0,r_*]) is closed there and hence in X°. Thus (S) induces a base-preserving self-homeomorphism F of X°, equal to the identity off r<r_*. Its support is disjoint from the finite neighbourhoods chosen in P017. Put

    o = oδ ∘ F.

This is an open embedding with exactly the same full range as oδ and the same finite-cap formulas. For 0<r≤r_b the definition gives

    o(e(a,r))=H(f(a,r)).                             (M_small)

For r≥r_* it equals the original regular comparison. Between these radii it uses the displayed isotopy, with no unspecified interpolation. It need not remain fibrewise affine there.

**P045c (CHARGED; full cap without a radius assumption).** Define n:N₀→Z_V by H on N_<r_b and by

    n(f(a,r))=o(e(a,r))                              (M)

on every positive-height point. P033a makes this prescription unique. On the overlap 0<r<r_b the formulas agree by (M_small). Since N_<r_b and the punctured cap form an open cover of N₀, n is continuous. It is base-preserving, and each positive fibre is mapped bijectively by o. On the central fibre H gives bijectivity; base preservation excludes equality between a central and a noncentral point. Every point of Z_V is therefore attained once. The target open cover by the small filled neighbourhood |q|<exp(−2π/r_b) and the punctured Z_V has inverses H⁻¹ and f∘e⁻¹∘o⁻¹, respectively; they agree on their overlap by the same equality. Their continuity proves n⁻¹ continuous. Thus n is a homeomorphism onto all of Z_V. If q_full>ρ, the part outside ρ is supplied by the second formula through the actual regular family. This proves the full radius extension, not an implicit shrink of N₀.

**P045d (CHARGED; exact zero-shear collar).** The construction gives (M) for every a=[x,s] and every 0<r<1, including the interpolation interval. The input f(a,r) is exactly (C₀), with x′=x+k(s). By P034 it is the prescribed sheared collar at ℓ=0. The base equality is (Q), the analytic representative of oδ used in the endpoint test is (Rep), and the boundary comparison to H uses (Aδ) through (E). There is no extra integral shear. Both sides of (M) are points of the given threefold, so all representative changes have already been accounted for. This proves the pointwise collar identity from the now proved theorem (E), including the whole interval 0<r<1. It supplies the matching condition for the actual full-cap maps.

**P046 (CHARGED; status of the comparison).** The regular comparison with both finite prescriptions is proved in P043. The relative filled-cusp theorem (E) is proved in P044c–P044u. The full-cap comparison and the exact zero-shear identity (M) follow in P045b–P045d, including the entire native radius range and any regular annulus beyond the assembled cusp radius. There is no residual geometric assertion beyond the existing construction inputs. The direct covering conjugacy demanded in the original formulation is false by P013, while the quotient comparison used here is proved. The failed formulas P039–P040 have been replaced by the uniformly proper deformation and controlled flows. The paper's stronger compatibility with the independently specified native smooth structure, orientation and full set of markings remains outside this topological theorem.

**P047 (FREE; abstract gluing, statement).** Let A,X,Y,Z be topological spaces, e:A→X and f:A→Y open embeddings, and let Q be the quotient of X⊔Y identifying e(a) with f(a). Suppose i:X→Z and j:Y→Z are open embeddings satisfying i e=j f, i(X)∪j(Y)=Z, and

    i(x)=j(y) ⇒ ∃a∈A, x=e(a) and y=f(a).

Then the induced map Φ:Q→Z is a homeomorphism. This is the entire free topological conclusion used here; the verification of its hypotheses for any specified geometric objects is charged.

**P048 (FREE; well-definedness and bijectivity).** Define Φ on representatives by i on X and j on Y. The agreement i e=j f makes it constant on each generating identification, hence on its equivalence closure. The two piece images cover Z, so Φ is onto. If two representatives from X have the same image, injectivity of i makes them equal; the same argument applies in Y. For one representative in each piece, the meeting hypothesis gives the common a, so they represent the same point of Q. Every quotient point has a representative in one of the two pieces, so this proves injectivity in all cases.

**P049 (FREE; continuity and openness).** The composite X⊔Y→Q→Z is continuous on each summand, hence continuous, so Φ is continuous by the quotient topology. If O⊂Q is open, its inverse images O_X⊂X and O_Y⊂Y are open. Then Φ(O)=i(O_X)∪j(O_Y), which is open because i and j are open maps. Thus the bijective map Φ has continuous inverse. This proof uses neither compactness nor a separation axiom. Alternatively a continuous bijection from a compact Q to a Hausdorff Z is a homeomorphism, but that is a separate sufficient argument with additional hypotheses.

**P050 (CHARGED; homeomorphism and exact intersection).** Starting from the existing construction inputs P001, use the proved theorem (E) and obtain o and n from P045. Apply P047 with overlap A×(0,1), pieces X° and N₀, maps e=cuspEnd and f=collar, and target Z. By P034 their gluing is the specified native zero center X₀. The map o is an open embedding onto Z\Z_cusp. The map n followed by inclusion is an open embedding because V is open: its disc description is P037 and π_Z is continuous. Their images cover Z since V contains the cusp and o covers every other base fibre. Their agreement is (M). If o(x)=n(y), the common base lies in V minus the cusp, so y has nonzero native height. P033a gives a unique (a,r) with y=f(a,r). Then (M) gives o(x)=o(e(a,r)); injectivity of o implies x=e(a,r). This proves the exact mixed-intersection condition with that same collar point. Conversely (M) supplies every such mixed equality. P047–P049 therefore give the continuous bijective open map Φ:X₀→Z, hence a homeomorphism. Its inverse is the direction used in the paper. This proves the named topological comparison unconditionally from the existing construction inputs. It does not claim the stronger smooth, oriented and fully marked interface of the paper.
