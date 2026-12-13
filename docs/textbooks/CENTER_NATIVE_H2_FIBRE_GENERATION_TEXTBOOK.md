# Native fibre generation after cap elimination

AUTHOR DRAFT — Stage 1 ordinary mathematics, 2026-09-20. Not independently
reviewed or accepted. Scope: packet A, R0–R2 only. The ordinary mathematical
text below ends before the provenance appendix. This is not a decomposition,
placement decision, typed ledger, or implementation authorization.

## Ordinary mathematical text

All groups are abelian and are written additively. All homology groups are
singular homology with coefficients in the integers. If u is an element of
an abelian group and z is an integer, zu denotes repeated addition when
z is positive, zero when z is zero, and the negative of (−z)u when z is
negative. No torsion-freeness is implicit in this notation.

### General algebra of decomposition and quotients

Let V, B, K and A be abelian groups, and let

    f: V → B,     κ: K → B,     j: B → A

be homomorphisms. Suppose every r in B can be written

    r = f(b) + κ(a),     b ∈ V, a ∈ K,

and suppose jκ = 0. Then the images of jf and j are equal. Indeed,
(jf)(b) is in the image of j for every b. Conversely, if x = j(r), choose
the displayed decomposition of r. Additivity gives

    x = j(f(b) + κ(a)) = j(f(b)) + j(κ(a)) = (jf)(b).

In particular, if j is surjective, jf is surjective. Conversely, if jf is
surjective, j is surjective, without any decomposition hypothesis. For the
forward implication just proved, the equality ker j = im κ is more than
is needed: its inclusion im κ ⊆ ker j suffices. Neither injectivity of f
nor surjectivity of κ is required.

One useful source of the decomposition is the following exactness data.
Let E be another abelian group, and let p: B → E be a homomorphism with
ker p = im f. Suppose pκ: K → E is surjective. Given r ∈ B, choose a ∈ K
such that p(κ(a)) = p(r). Then p(r − κ(a)) = 0, so exactness provides b ∈ V
with f(b) = r − κ(a). Adding κ(a) gives precisely r = f(b) + κ(a).
Thus surjectivity onto E removes the obstruction to being in the image of
f; it does not assert that κ maps onto B. In fact this reasoning only needs
p(r) to be in im(pκ) for every r, equivalently im p ⊆ im(pκ).

We next treat the quotient construction independently of all those
surjectivity hypotheses. Let N be a subgroup of V, let Q = V/N, and let
q: V → Q send b to its coset b+N. Explicitly, b and b′ define the same
coset exactly when b−b′ belongs to N. Assume N ⊆ ker f. There is then a
unique homomorphism i: Q → B satisfying i(q(b)) = f(b): define i(b+N)
by f(b). If b−b′ ∈ N, then f(b)−f(b′) = f(b−b′) = 0, so the definition
is independent of the representative. Addition of cosets and additivity
of f prove additivity of i. Every coset has a representative, which proves
uniqueness. No equality N = ker f is needed. If a homomorphism i with this
identity is already given, the condition N ⊆ ker f follows by applying
iq to an element of N.

Suppose, in addition, that e: Q → ℤ is an isomorphism of abelian groups.
For any homomorphism j: B → A define

    C: ℤ → A,     C(z) = j(i(e⁻¹(z))),     g = C(1).

This is a homomorphism because it is a composite of homomorphisms. For
all b ∈ V,

    (jf)(b) = j(i(q(b))) = C(e(q(b))).

The second equality follows because e⁻¹(e(q(b))) = q(b). Moreover, for
every integer z,

    C(z) = zg.

For completeness, additivity gives C(0) = 0 and C(n+1) = C(n) + C(1);
induction proves the assertion for all nonnegative integers n. Also
0 = C(z+(−z)) = C(z)+C(−z), so C(−z) = −C(z), proving it for negative
integers as well. Thus these identities require no surjectivity of j,
f, jf or C, and no hypothesis on a first homology group.

If jf is surjective, then C is surjective: for x ∈ A choose b with
(jf)(b) = x and take z = e(q(b)). The displayed identity gives C(z) = x.
Combining this with the first argument proves that a surjective j,
the decomposition of B, and jκ = 0 imply that every x ∈ A equals zg
for some integer z. No finite generation or freeness assumption on any
of A, B, K or V was used in this deduction. The quotient isomorphism
Q ≅ ℤ is an explicit extra hypothesis, not a conclusion drawn from
surjectivity. In particular, the conclusion does not say that g has
infinite order or that the integer z representing x is unique.

### The actual native spaces, maps and retained local data

Let X be the zero-framing Center: the concrete quotient of the specified
regular piece R and its three local filling pieces by their native
attachment relations. Write J: R → X for its regular-piece map. More
explicitly, include a point of R into the regular summand of the disjoint
union of pieces and then take its class in the native gluing quotient.
The retained gluing construction makes J an open embedding, in particular
a continuous map. This definition uses this quotient X itself.

Let T = ℝ⁴/ℤ⁴ be the marked real four-torus. The regular family R is the
retained quotient family obtained from the special period data over the
regular base. Let t₀ be the chosen normalized lift of the slit basepoint
(the slit basepoint has regular-plane coordinate 1/2). Fix this lift,
not merely its projection to the base. The marked fibre inclusion is

    f: T → R,     f(v) = [t₀,v],

where brackets here denote the regular-family quotient. The map v ↦ (t₀,v)
is continuous, and the regular quotient map is continuous, so f is
continuous. Put F = J ∘ f: T → X. These choices fix the fibre and its
marking throughout the argument.

We use the standard functoriality of integral singular homology: a
continuous map h induces a homomorphism h_* on homology, the identity
map induces the identity, and (h∘k)_* = h_*k_*. These statements follow
from composition of singular simplices with continuous maps, which
commutes with the boundary operator and hence induces the stated maps
on cycles modulo boundaries. They apply to the spaces just specified
without compactness, connectedness, manifold, or separation assumptions.
In degree two set V = H₂(T), B = H₂(R), A = H₂(X). In particular,

    F_* = J_* f_*.

Here are the retained local and regular inputs, with their conventions
made explicit. They are inputs about the fixed marked regular family
and its local boundaries, not conclusions about the homology of X.

The coordinate circles of T carry their positive orientations. Under
the fixed flat-torus marking, let e₀,e₁,e₂,e₃ be their degree-one basis.
Use the corresponding exterior-square coordinate isomorphism

    χ: H₂(T) → ℤ⁶,

in the order

    e₀∧e₁, e₀∧e₂, e₀∧e₃, e₁∧e₂, e₁∧e₃, e₂∧e₃.

Write χ(b) = (b₀,b₁,b₂,b₃,b₄,b₅); these are zero-based indices. The
exterior-square convention orders each wedge as displayed, so reversing
a pair changes its sign. The retained coordinate computation is for
this marking and this order, not for an arbitrary reordering or reversal
of the torus basis.

Let M₁,n and M₂,n be the automorphisms of H_n(T) induced by the two
retained triangle generators, in their given order, acting on the
marked torus. Define the source difference by

    d_n: H_n(T) ⊕ H_n(T) → H_n(T),
    d_n(u,v) = (M₁,n(u) − u) + (M₂,n(v) − v).

Thus the convention is “generator minus identity” in each summand. Put
N = im d₂, Q = H₂(T)/N, and write q: H₂(T) → Q for the coset map. Since
d₂ is a homomorphism, N is a subgroup and this quotient is defined.
The retained regular source calculation supplies a homomorphism

    i: Q → H₂(R),     i(q(b)) = f_*(b).

This equality includes the normalization of the slit calculation: its
signed coinvariant construction gives the positive marked fibre map
shown here. There is no minus sign in i(q(b)) = f_*(b). It implies that
f_* kills N, so it is precisely the quotient factorization of f_*. No
injectivity of i is needed below.

The retained degree-two coinvariant computation supplies an isomorphism

    e: Q → ℤ,     e(q(b)) = 6b₂ + b₃.

This is an input about the specified source difference and marking. In
particular it asserts that the displayed formula is well defined on
cosets and is bijective; neither property is being inferred just from
writing down a linear functional. It fixes the sign of e, and hence the
sign of the chosen generator below. One may also describe this input as
the equality im d₂ = ker( b ↦ 6b₂+b₃ ), together with the quotient
isomorphism induced by that functional. Indeed the functional is e∘q,
so its kernel is ker q = N since e is injective. It is onto because
q and e are onto (also the class with χ-coordinate b₃ = 1 and other
coordinates zero maps to 1).

For each of the three punctures i, let D_i be the integral second
homology group of the retained local mapping-torus boundary. Let
φ_i: D_i → H₂(P_i) and ρ_i: D_i → H₂(R) be its fixed local filling
and regular homology maps, where P_i is its filling piece. Define

    K_i = ker φ_i,     K = ⊕_i K_i,
    κ: K → H₂(R),     κ((a_i)_i) = Σ_i ρ_i(a_i).

There are only three indices, so elements of K may equivalently be
written as tuples. The regular sum has a positive sign. In the
Mayer–Vietoris attachment convention the full left map has components
(regular sum, negative filling tuple); that negative filling component
does not change the definition of κ on filling kernels.

To state precisely what source-map surjectivity means here, put
E = ker d₁. The retained regular source sequence supplies a homomorphism
p: H₂(R) → E with ker p = im f_*. The degree-one cap-kernel source map
is σ = pκ: K → E; its retained local calculation says that σ is onto.
These are the local inputs that give, by the subtraction argument above,

    for every r ∈ H₂(R), there exist b ∈ H₂(T), a ∈ K
    such that r = f_*(b) + κ(a).

The subtraction uses p(r−κ(a)) = p(r)−σ(a); choosing σ(a) = p(r)
therefore yields the displayed plus-sign decomposition. It is the
source map σ that is onto. We neither assume nor conclude that κ is
onto H₂(R).

Finally, there are two explicit incoming native receipts. The kernel
receipt is

    ker J_* = im κ.

Its consequence needed here is only J_*κ = 0. The conditional regular
surjectivity receipt S says

    if H₁(X;ℤ) = 0, then J_*: H₂(R) → H₂(X) is onto.

Both concern the actual J just defined and the same R and κ as in the
local data. Receipt S retains the first-homology premise for this same
X; it is not an unconditional assertion of surjectivity. The generation
assertion below assumes this premise as well as S. The coordinate
assertion below uses neither of these two native receipts.

### Coordinate identity and conditional generation

Using only the marked regular quotient data and the continuous J, define

    C: ℤ → H₂(X),     C(z) = J_*(i(e⁻¹(z))),
    g = C(1).

Then, without assuming H₁(X) = 0 or any of the surjectivities used for
generation, for every b ∈ H₂(T) and z ∈ ℤ we have

    F_*(b) = C(6b₂+b₃),     C(z) = zg.

Indeed homology functoriality and the positive fibre factorization give
F_*(b) = J_*(f_*(b)) = J_*(i(q(b))). The equality
q(b) = e⁻¹(e(q(b))) and the retained coordinate formula turn this into
C(6b₂+b₃). The assertion C(z) = zg follows from the additive argument
already proved. This also identifies the chosen generator concretely:
if b⁺ is the unique class with χ(b⁺) = (0,0,0,1,0,0), then

    g = F_*(b⁺).

In fact 6(b⁺)₂+(b⁺)₃ = 1, so the coordinate identity gives F_*(b⁺) = C(1).
Thus the choice of generator is fixed by the positive fourth entry of
the displayed six-coordinate marking; there is no subsequent sign choice.
Here “generator” names this chosen class; that it generates all of
H₂(X) is the conditional statement proved next.

Assume now H₁(X;ℤ) = 0 and the incoming receipt S, and use the kernel
receipt. Let x ∈ H₂(X). Receipt S provides r ∈ H₂(R) with J_*(r) = x.
The retained local decomposition provides b ∈ H₂(T) and a ∈ K with
r = f_*(b)+κ(a). Since κ(a) ∈ im κ = ker J_*, J_*(κ(a)) = 0. Therefore

    x = J_*(r)
      = J_*(f_*(b)+κ(a))
      = J_*(f_*(b)) + J_*(κ(a))
      = F_*(b).

This proves that F_* is onto. Applying the coordinate identity to this
b gives x = C(6b₂+b₃). Thus C is onto, and setting z = 6b₂+b₃ proves

    for every x ∈ H₂(X;ℤ), there exists z ∈ ℤ such that x = zg.

The only use of H₁(X) = 0 in this argument is to invoke S. If surjectivity
of the actual J_* is instead supplied directly, that is the sharp
replacement hypothesis and no first-homology premise is needed for this
algebraic deduction. Likewise, im κ ⊆ ker J_* suffices in place of the
full incoming kernel equality. The coordinate identities remain valid
without either replacement hypothesis.

This proves cyclic generation, not that g is zero. In particular a
surjection from ℤ may have a nonzero finite cyclic target or an infinite
cyclic target; the proof neither excludes torsion nor identifies the
kernel of C. It uses no cancellation of a nonzero integer in H₂(X), no
freeness of ambient second homology, and no surjectivity of κ. The argument
ends here, before any sweep, annihilation, second-homology vanishing,
third-homology conclusion, or analytic realization.

## Provenance and handoff appendix — outside the ordinary text

This appendix identifies the input receipts and bounded source reads; it
is not a typed correspondence or a new verification receipt. The task
ground is coordinator-provided branch center-solution at
`d335e3ff81d5005efed7359527ba08ad64f95654` plus source-frozen Pass64.
Coordinator-provided Pass64 assembly blob:
`620263d541435d6c4be333ce937c5e55fd34d464`; audit blob:
`ec2df3464c9e6adeeb24f86f0a7913249305a65f`.
No repository identity or successful gate was remeasured by this author.

Read the collaboration and Lean protocols, the sole discovered applicable
`hopf/AGENTS.md`, the live `CENTER_REDUCTION_PLAN.md` relevant current scope,
and all of `CENTER_NATIVE_H2_REMAINDER_PLAN.md`. The latter's coordinator-
matched SHA256 is
`5041fa5ee993cfb8ee668bce711d3d10605c48bfb4f85165a5ea0fa7479d8cd2`;
it is planning evidence, not mathematical certification. The assigned
packet is its lines 338–345 and R0–R2. The accepted predecessor
`CENTER_NATIVE_H2_CAP_ELIMINATION_TEXTBOOK.md`, supplied SHA256
`50081c31a6c98ad925ee6131148c449f5c666bd507f31a08efa39dac674fd446`,
was read, not re-reviewed. It explicitly ends before this argument.

Input status is deliberately not promoted by this draft:

- Native kernel equality: Pass64 SOURCE GO awaiting shipment, not claimed
  here as a newly certified or committed fact. Its mathematical statement
  is taken as an explicit receipt. Only its image-to-kernel inclusion is used.
- Native regular H2 surjectivity: incoming conditional S still has a DRAFT
  formal interface, with explicit H1 of the actual native X equal to zero.
  This author neither certifies that interface nor supplies the H1 premise.
- The retained local source surjectivity, decomposition, source quotient
  factorization and coordinate isomorphism are used as the released local
  mathematical inputs. Their large geometric derivations were not re-audited.

Bounded definition checks in the production tree:

- `W4W1/CenterChargedAssembly.lean` lines 18–24 identify D, Space and patches;
  lines 1551–1558 display the kernel receipt for the continuous map with
  function `(D 0).inclusion Option.none`. This is J. The carrier is the
  actual `CenterFamily.CenterSpace 0`, equivalently assembly `Space 0`.
- `Hopf/Proof/LCP/IntegralHomology.lean` lines 464–486 define local kernels
  and their positive regular sum; 6464–6484 identify the source map as
  source projection after that sum. Lines 11837–11898 supply the named
  retained source surjectivity and fibre-plus-cap decomposition, for
  regularData of the special period map and normalizedSlitBaseLift.
- The path of `BoundaryTopology.lean` was discovered rather than assumed:
  the relevant file is `Hopf/Proof/LCP/BoundaryTopology.lean`. Lines
  13702–13711 give the normalized lift; 14265–14276 give the ordered
  generator source difference; 16002–16006 give f(v) as the regular
  quotient of the chosen lift and v. Lines 16172–16200 give
  sourceCoinvariantInclusion and its positive fibre representative
  equation. The explicit minus in its construction is already accounted
  for by that equation, not propagated as a new minus in C.
- The same file, 16418–16423 and 16454–16467, fixes the flat-torus H2
  coordinate equivalence. Lines 17067–17108 supply cokernelTwoEquiv and
  its representative formula 6*b_2+b_3. The marking order is confirmed by
  `Hopf/Proof/LCP/Specialization.lean` 3684–3707 and
  `Hopf/Proof/FiniteCore.lean` 391–392. The latter's 199–212 confirms the
  generator-minus-identity convention for the source difference.
- `IntegralHomology.lean` 11920–12056 was read only as a model of the
  quotient algebra, not as native premises. Its old ambient inclusion,
  fibre map, surjectivity, cyclic map and vanishing consequences are not
  used. No old H1/H2/H3, ambient comparison, downstream sphere or atlas,
  or cap-regular-map surjectivity derived from old H2 is an input here.

No unresolved Stage-1 marking or implication gap was found relative to the
explicit retained inputs. This is an author assessment only, ready for a
DIFFERENT ordinary mathematical reviewer. No independent acceptance or
formal-interface certification is claimed. No decomposition, placement,
or typed ledger has been produced.

Slice handoff: only this new prose artifact was written. No compiler,
probe, dependency executable, production edit, staging, commit, child,
process polling, or verification command was run. There are no active
commands, PIDs, compiler logs, or handles to transfer. No gates were run
or repeated. The exact next action is a separate ordinary mathematical
review of this draft, with special attention to the fixed marking and
sign, the distinction between σ-surjectivity and κ-surjectivity, and the
explicit dependence of generation (but not coordinates) on S and H1-zero.
STOP AUTHOR DRAFT; no mathematical GO authority.

## Canonical integration metadata — outside the ordinary text

Current status: ordinary mathematical GO, no mathematical corrections. Publisher d2eb4136 under root d84b3a preserves the complete preceding draft verbatim, including historical provenance. AUTHOR DRAFT and awaiting-review wording above is historical and superseded here.

Author e84042b0; different reviewer60e57871. Source: CENTER_NATIVE_H2_FIBRE_GENERATION_TEXTBOOK_DRAFT.md, SHA256 90ec9123025391b565f92e5ff063272a5743f78c82b2e2634d3d426d79b5fd81. Review: CENTER_NATIVE_H2_FIBRE_GENERATION_TEXTBOOK_REVIEW.md, SHA256 98e8bd7646464ce42070ee3bd2f166b0385b92fa508cd79b8d4c5aee7d75c830. Coordinator fully read and hash-accepted this ordinary GO.

Editorial update to historical lines 304–306: the kernel is now Pass64 committed FINAL GO, 03de2e9fcca66d1cde242b64a04328e40b0d7c73, with the same reviewed source. Only J_*κ=0 is used. Conditional S remains DRAFT formally and H1(X;ℤ)=0 remains explicit. Generation remains conditional, not H2 vanishing or a certified Lean interface. No later axis is released. Publication hashes and preservation checks: CENTER_NATIVE_H1_H2_CANONICAL_RECEIPT.md.
